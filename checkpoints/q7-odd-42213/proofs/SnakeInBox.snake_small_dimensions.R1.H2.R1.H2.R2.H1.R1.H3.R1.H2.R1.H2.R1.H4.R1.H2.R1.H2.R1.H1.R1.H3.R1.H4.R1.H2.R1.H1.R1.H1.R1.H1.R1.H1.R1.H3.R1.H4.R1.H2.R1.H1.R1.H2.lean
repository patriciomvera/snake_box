import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2617527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 6509830161) (lf 127008023044231) (lf 843877)) (node (node (lf 1155085) (lf 86871619387416) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 13893165199) (lf 7583965233)) (node (node (lf 83418980732527781374738436) (lf 15436374118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 122609976631495) (lf 8255168575)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 95509714816837451367415836) (lf 6376087583) (lf 3326247))) (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 417827) (lf 876621) (lf 925737)) (node (node (lf 113810124972175) (lf 138548666662936) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 101553901350691461298487312) (lf 1007667)) (node (node (lf 7822230218758660702340) (lf 123156577386536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 136903762026649) (lf 3195139)) (node (node (lf 103914386186389) (lf 15301697636) (lf 103914386186389) (lf 103914386186389)) (lf 516143) (lf 53332690051153) (lf 3391797))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 5839151123) (lf 2040055)) (node (node (lf 10268893319) (lf 15772057652) (lf 10268893319) (lf 10268893319)) (lf 2039977) (lf 1126021967331868826) (lf 3211535)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 680003) (lf 141302345441441) (lf 3408201))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 15503581351) (lf 1695823) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719377) (lf 119311307415701) (lf 16846119099)) (node (node (lf 1261021641035644936) (lf 1597547) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 68725718491165) (lf 3490073)) (node (lf 1318945) (lf 954875284410613892) (lf 129757741859012) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (lf 88521357598865) (lf 5436399685) (lf 7584145449)) (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 8781650092566125265038) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 1925283) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 9076798002144061571222) (lf 210014103650366)) (node (node (lf 837756402579759250) (lf 15772336214) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3522857))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (lf 1466531) (lf 876635) (lf 876643)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 132506252353741) (lf 2023651)) (node (node (lf 17044108140551) (lf 15771959336) (lf 17044108140551) (lf 17044108140551)) (lf 103915996881045) (lf 1117015867454570648) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819226783) (lf 1585320401457348640) (lf 3277117))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 6641602578041397330052) (lf 5436448781) (lf 139104396091597)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14698602707) (lf 2039929)) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (lf 16711491737) (lf 68725718605909) (lf 3178773)) (node (lf 122606352326807) (lf 1728707) (lf 1153045214564843680) (lf 3539273))) (node (node (node (lf 22541666164741) (lf 92368640737296) (lf 22541666164741) (lf 22541666164741)) (lf 3288670245) (lf 6375989319) (lf 7449731119)) (node (node (lf 46730922074131) (lf 1597475) (lf 46730922074131) (lf 46730922074131)) (lf 7583703085) (lf 117112082825364) (lf 1711436586065690716)) (node (node (lf 14563877015) (lf 16644595832) (lf 14563877015) (lf 14563877015)) (lf 4094124085) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 2214846489) (lf 5839118407) (lf 129757741613220) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 5436399625) (lf 8121098341)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 1053944579064430754) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 16644333688) (lf 99516339658901) (lf 99516339658901)) (lf 1532083) (lf 123709622509781) (lf 141304224686305)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 851282596235411612) (lf 123710025162911) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 29139809902597) (lf 1794253) (lf 1925347)) (node (node (lf 82209907429036952849072136) (lf 116558702215196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 1080987069898670284) (lf 2056403)) (node (node (lf 47830836371463) (lf 12080144436) (lf 47830836371463) (lf 47830836371463)) (lf 1564839) (lf 6241869907) (lf 3350935)) (node (node (lf 846763051944411276) (lf 136354877866086) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441185969645944864) (lf 123710025179345) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 100344827939109294114897932) (lf 139104127590573)) (node (node (lf 3422740499) (lf 123155906297886) (lf 3422740499) (lf 3422740499)) (lf 11745419407) (lf 1744981) (lf 2056315)) (node (node (lf 14429708439) (lf 15033172035) (lf 14429708439) (lf 14429708439)) (lf 4228341787) (lf 68725987057749) (lf 3211543)) (node (lf 122608365592731) (lf 6778691653) (lf 6913040483) (lf 3260747))) (node (node (node (lf 2751602697) (lf 123154966773776) (lf 2751602697) (lf 2751602697)) (lf 11342766245) (lf 7449731087) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 14228414548) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 52232641372183) (lf 141304224768237)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 4094074909) (lf 53332690034719) (lf 3440925)) (node (lf 18143888220177) (lf 6912794631) (lf 1108016365720846534) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 1008894837687255184) (lf 565257) (lf 8120999977)) (node (node (lf 87420906365063) (lf 10201423896) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 7584096337) (lf 9445818464107209818288)) (node (node (lf 117108525670533) (lf 11274838056) (lf 117108525670533) (lf 117108525670533)) (lf 29140480991253) (lf 123709622509721) (lf 141304157569248)) (node (node (lf 85837127663781805736230924) (lf 131956428636256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 1008928926708973774) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 1925327) (lf 68727060930637)) (node (node (lf 97316510998665) (lf 126454307012636) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 5839167571) (lf 1728691)) (node (node (lf 10268893331) (lf 123157382692916) (lf 10268893331) (lf 10268893331)) (lf 1482921) (lf 16846151899) (lf 3514795)) (node (node (lf 52231030431767) (lf 16643981419) (lf 52231030431767) (lf 52231030431767)) (lf 175925887369248) (lf 123710025113761) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 1531270608053633044) (lf 1007707)) (node (node (lf 18143619768341) (lf 15435874371) (lf 18143619768341) (lf 18143619768341)) (lf 16845873339) (lf 68725987057693) (lf 3375385)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 1876069) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 131951059927056) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 16040730831) (lf 1974385)) (node (node (lf 46732801155093) (lf 15033720928) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 1540282755446259734) (lf 140754468946156)) (node (node (lf 87421711769747) (lf 15772319828) (lf 87421711769747) (lf 87421711769747)) (lf 8389107741) (lf 6510338127) (lf 3522847)) (node (lf 6509830173) (lf 98531217821735768159698950) (lf 1108016365720617126) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 88521357631641) (lf 1035945575865442498) (lf 6913040425)) (node (node (lf 42333143965709) (lf 10200834072) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 83418980840616371454885892) (lf 876579) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1080961229026328744) (lf 122609976533143) (lf 210014909087838)) (node (node (lf 102815008776339) (lf 125358687682646) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 6376054863) (lf 3424553))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (lf 811043) (lf 647235) (lf 991273)) (node (node (lf 96217938911367) (lf 86871887822876) (lf 96217938911367) (lf 96217938911367)) (lf 11879686309) (lf 132506252353743) (lf 679987)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 103915996995749) (lf 136904298930329) (lf 3219847)) (node (node (lf 103914386186381) (lf 15772450916) (lf 103914386186381) (lf 103914386186381)) (lf 516127) (lf 53332690051105) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 125906229502117) (lf 5436448837) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 14430150867) (lf 16577781975)) (node (node (lf 118207768879239) (lf 131953475846196) (lf 118207768879239) (lf 118207768879239)) (lf 2039961) (lf 53332555817045) (lf 3244303)) (node (node (lf 88521357615247) (lf 138554572243056) (lf 88521357615247) (lf 88521357615247)) (lf 811075) (lf 1153045214564909264) (lf 3424585))) (node (node (node (lf 22541666164743) (lf 85771570872336) (lf 22541666164743) (lf 22541666164743)) (lf 15503515783) (lf 5436465223) (lf 7584210991)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 7583703087) (lf 118761551708356) (lf 1135045110511911098)) (node (node (lf 1261025489527685128) (lf 16107044931) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845856923) (lf 105180088500219139439820828) (lf 3522841)) (node (lf 18144022470681) (lf 1026932878448541828) (lf 129757741858980) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 581701) (lf 991335)) (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 1712209) (lf 141303419363537)) (node (node (lf 117108525670547) (lf 16107044899) (lf 117108525670547) (lf 117108525670547)) (lf 11289668610479358230546) (lf 9076770979996205891734) (lf 1720442135247568958)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 123710025195735) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (lf 1859747) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 123709085556881) (lf 2023635)) (node (node (lf 47830836387863) (lf 131952670539816) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 1117015867454554264) (lf 3293443)) (node (node (lf 720662262378037388) (lf 15435915366) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015844126878) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3416479) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8412526040113757855906) (lf 6241755205) (lf 139104396091565)) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 14430134419) (lf 3080313)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 136351522816152) (lf 51133398294557) (lf 3277077)) (node (lf 87421577519247) (lf 1859779) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 1677795333) (lf 98965710602256) (lf 1677795333) (lf 1677795333)) (lf 2751766537) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 29139004465171) (lf 1335363) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 118761551593620) (lf 1711436586065690684)) (node (node (lf 10268876937) (lf 16912449603) (lf 10268876937) (lf 10268876937)) (lf 8389107771) (lf 1826911) (lf 3293467)) (node (lf 53328528793625) (lf 6912860231) (lf 1892455) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 581641) (lf 925797)) (node (node (lf 9961448981879765196806) (lf 123155503644696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 1417261) (lf 53331750412305) (lf 1153054011731837136)) (node (node (lf 117108525703317) (lf 16912449571) (lf 117108525703317) (lf 117108525703317)) (lf 1466515) (lf 136903762043093) (lf 141303956250849)) (node (node (lf 85835946946058649289785356) (lf 126458870415456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1135011022429913260) (lf 123710025097375) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 1925325) (lf 2056427)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 1008921229322190992) (lf 2056371)) (node (node (lf 10256524826167014998022) (lf 13087703092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564823) (lf 6241869851) (lf 3416479)) (node (node (lf 846764701413179532) (lf 138553901154406) (lf 846764701413179532) (lf 846764701413179532)) (lf 175926021685296) (lf 141302345490649) (lf 3473729))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (lf 10847144907794593103878) (lf 14027432133) (lf 139104127393965)) (node (node (lf 5570224147) (lf 125354929586206) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 51132995510293) (lf 1024123)) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (lf 12819341499) (lf 53332555767837) (lf 3227927)) (node (lf 122608365592719) (lf 5704818693) (lf 106993846205060452603936802) (lf 3293515))) (node (node (node (lf 2751668233) (lf 125353990062096) (lf 2751668233) (lf 2751668233)) (lf 11879653541) (lf 100949364644900102929432590) (lf 131407143362735)) (node (node (lf 46731190542357) (lf 14362001443) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 1540282755446358086) (lf 141304224768189)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107765) (lf 53332690001999) (lf 3490077)) (node (lf 2214830105) (lf 56630687948871) (lf 1108016365720846502) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 663561) (lf 827433)) (node (node (lf 96216999387271) (lf 15771828248) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 6510223377) (lf 1153054011731607728)) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125476) (lf 136903762043033) (lf 141303889133792)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (lf 4228341791) (lf 1008928926708908190) (lf 3227955))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 1794243) (lf 68727060930605)) (node (node (lf 114908697043081) (lf 10469859356) (lf 114908697043081) (lf 114908697043081)) (lf 4228259887) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 87421443301511) (lf 125356405981236) (lf 87421443301511) (lf 87421443301511)) (lf 1482905) (lf 14967070875) (lf 3547567)) (node (node (lf 86441664234464075638292494) (lf 16644923512) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1597507) (lf 141302345490593) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 15503532199) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 12544200348022960848916) (lf 1007675)) (node (node (lf 13745439023113) (lf 15436636262) (lf 13745439023113) (lf 13745439023113)) (lf 12819325107) (lf 68725718556749) (lf 3408153)) (node (lf 8191210140627843104910) (lf 117111747289221) (lf 7315693605) (lf 3457359))) (node (node (node (lf 92918464454789) (lf 136349106503696) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 14027448463) (lf 62129856946257)) (node (node (lf 29139004465157) (lf 15301640227) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 119311441748167) (lf 140754468946108)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 53332689936415) (lf 3227941)) (node (lf 2214797329) (lf 127008023109831) (lf 9076870067985174806694) (lf 3277149))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (lf 88521357631633) (lf 963883583311200390) (lf 8121098343)) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 14966972559) (lf 141303419363565)) (node (node (lf 86321931657363) (lf 1925155) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 9076798002144061571270) (lf 210014909087806)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 6376054815) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 1351843) (lf 745551) (lf 893035)) (node (node (lf 113811198828687) (lf 10469269532) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 123709085573265) (lf 1666398938913718322)) (node (node (lf 17044108140563) (lf 126455112319016) (lf 17044108140563) (lf 17044108140563)) (lf 12685058213) (lf 1008925627905638552) (lf 3227907)) (node (node (lf 103914654638229) (lf 131956697071716) (lf 103914654638229) (lf 103914654638229)) (lf 4228341791) (lf 53332689952801) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 125905692565637) (lf 6241787981) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 14698586323) (lf 2023655)) (node (node (lf 14429659287) (lf 136351522422836) (lf 14429659287) (lf 14429659287)) (lf 12148088985) (lf 68725987057755) (lf 3457297)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (lf 1614019) (lf 1013431976446263456) (lf 3457353))) (node (node (node (lf 1677795335) (lf 86871082516496) (lf 1677795335) (lf 1677795335)) (lf 8486285992611741450374) (lf 6376005711) (lf 7449927759)) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (lf 3288703017) (lf 118761551708308) (lf 2072701)) (node (node (lf 1261025489527668744) (lf 16107724912) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9224227824150620029082) (lf 105181121531399715726983196) (lf 3195163)) (node (lf 2214846493) (lf 1026937276495052932) (lf 125909249589412) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 123705863954577) (lf 4765294601) (lf 8121016361)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 1925295) (lf 6510223439) (lf 132507191877809)) (node (node (lf 117110136283283) (lf 16107462768) (lf 117110136283283) (lf 117110136283283)) (lf 1482931) (lf 9076798002144061472918) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 123710025195679) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 1695949) (lf 1941739)) (node (node (lf 44533509398537) (lf 10469531676) (lf 44533509398537) (lf 44533509398537)) (lf 11611185293) (lf 132505178579089) (lf 2023603)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 1466535) (lf 1794139) (lf 3318163)) (node (node (lf 846764701413228692) (lf 15772467302) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228358177) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (lf 8412490009117514285188) (lf 7315497029) (lf 132507057627309)) (node (node (lf 1812111379) (lf 116558836432926) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 14698569875) (lf 17249018073)) (node (node (lf 10671546503) (lf 14362001475) (lf 10671546503) (lf 10671546503)) (lf 4228358203) (lf 68725718605853) (lf 3326229)) (node (lf 122606218076311) (lf 1613893) (lf 1153045214162190496) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 5302181903) (lf 132507192058063)) (node (node (lf 46732801122323) (lf 1597603) (lf 46732801122323) (lf 46732801122323)) (lf 7583703081) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 14563877013) (lf 16913031292) (lf 14563877013) (lf 14563877013)) (lf 68723570860085) (lf 53332690034775) (lf 3326235)) (node (lf 2214846481) (lf 6912925767) (lf 127008828350631) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 663621) (lf 7584129065)) (node (node (lf 9961593105863934074886) (lf 125354526933016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703013) (lf 6510223437) (lf 1153054011731837104)) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 119311441764505) (lf 141304157634800)) (node (node (lf 85837127537679366701088780) (lf 15033262176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1135011022429913244) (lf 122610245099679) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 55528894341157) (lf 1695939) (lf 1941613)) (node (node (lf 114908697059469) (lf 123155772080156) (lf 114908697059469) (lf 114908697059469)) (lf 15906218125) (lf 1080978823360118928) (lf 1859795)) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1368215) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 175926021685280) (lf 123710025179297) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 11745435815) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 1531274456545771588) (lf 8389615707)) (node (node (lf 7895918115861830975622) (lf 15301640259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 68725987057741) (lf 3277079)) (node (lf 7010483411371519295630) (lf 55531042086981) (lf 15504023779) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 11342749833) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 29138736029701) (lf 14362632278) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849705) (lf 1540282755446358038) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 126458065109076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094009373) (lf 6510338135) (lf 3522845)) (node (lf 53328528777241) (lf 47834057990151) (lf 1071983720075411622) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 303139) (lf 1477224662940811272) (lf 991345)) (node (node (lf 113809185431687) (lf 131951596797976) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 7583965201) (lf 1153054011597390000)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136125460) (lf 136904298930389) (lf 3162371)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (lf 516155) (lf 1004422578034032798) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 1925339) (lf 68726792429645)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 5704933395) (lf 16712130791)) (node (node (lf 10671562903) (lf 126455917625396) (lf 10671562903) (lf 10671562903)) (lf 2039989) (lf 14698569883) (lf 3358983)) (node (node (lf 86441664369572614550798358) (lf 16912449643) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 141302345441489) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 15906480269) (lf 1957999)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 10330320810210796666888) (lf 876611) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325083) (lf 51132995575837) (lf 3424537)) (node (lf 8191210140627843072142) (lf 125907840311429) (lf 13134568224772871192612) (lf 3178833))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 368675) (lf 14966972615) (lf 62129856946225)) (node (node (lf 46732801187861) (lf 15302156388) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 122610110881991) (lf 139105000063164)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 6510338079) (lf 3309861)) (node (lf 53328528744465) (lf 118211393151111) (lf 7584145509) (lf 3293533))))) (node (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (lf 123705863954589) (lf 1035941177349128326) (lf 925799)) (node (node (lf 95117487743109) (lf 92369177608216) (lf 95117487743109) (lf 95117487743109)) (lf 1925293) (lf 16040714383) (lf 132507192107217)) (node (node (lf 117108257235091) (lf 1335403) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 8191327264458147414166) (lf 210014908956734)) (node (node (lf 120409073901723) (lf 14362173526) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 6375989279) (lf 3506473))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 1368227) (lf 876623) (lf 909419)) (node (node (lf 927837190414786694) (lf 10940022812) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686285) (lf 132505178595473) (lf 2056439)) (node (node (lf 47830433718291) (lf 11275165736) (lf 47830433718291) (lf 47830433718291)) (lf 12148056213) (lf 1117012018962530456) (lf 3252619)) (node (node (lf 103914386137229) (lf 136354743648356) (lf 103914386137229) (lf 103914386137229)) (lf 12819325087) (lf 1585320401457348688) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 125906229436549) (lf 7315529805) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 92369580261406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 14295916691) (lf 2023639)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (lf 16711590041) (lf 53332555816989) (lf 3522833)) (node (lf 122606352326811) (lf 1630403) (lf 1153045214564909216) (lf 3490121))) (node (node (node (lf 13745036271621) (lf 9663963152) (lf 13745036271621) (lf 13745036271621)) (lf 1384489) (lf 7449747535) (lf 7449927727)) (node (node (lf 29138736029715) (lf 548899) (lf 29138736029715) (lf 29138736029715)) (lf 3288702993) (lf 972894631594852500) (lf 68726792364093)) (node (node (lf 10805780631) (lf 16643981379) (lf 10805780631) (lf 10805780631)) (lf 1548349) (lf 105181121531399715726917660) (lf 3244315)) (node (lf 18144022437905) (lf 1630279) (lf 1062975421309026468) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 663623) (lf 843817)) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532067) (lf 7583965263) (lf 141303419347121)) (node (node (lf 86321931657349) (lf 16643981347) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 9076798001593970114710) (lf 141304224751841)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 123710025162959) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 1679555) (lf 1958123)) (node (node (lf 82208726765350394861289480) (lf 13087506460) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906218149) (lf 132506252353681) (lf 2056419)) (node (node (lf 47830836371475) (lf 138549740404776) (lf 47830836371475) (lf 47830836371475)) (lf 1466519) (lf 6376104027) (lf 3326211)) (node (node (lf 846764701413228684) (lf 131956831289446) (lf 846764701413228684) (lf 846764701413228684)) (lf 4094042145) (lf 1585320401323032608) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (lf 8412526040113556504708) (lf 7315628109) (lf 139104127590605)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 8043744303020015894674) (lf 140754200477912)) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (lf 4228341811) (lf 53332555767885) (lf 3162391)) (node (lf 122606218076303) (lf 5704884293) (lf 1859683) (lf 3244363))) (node (node (node (lf 1677860873) (lf 117657408552976) (lf 1677860873) (lf 1677860873)) (lf 10920688686960707141640) (lf 7449862223) (lf 132507192058031)) (node (node (lf 15944596496389) (lf 14227767331) (lf 15944596496389) (lf 15944596496389)) (lf 7583703057) (lf 52232641470487) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 117661971955796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074925) (lf 6510338139) (lf 3391773)) (node (lf 6509830175) (lf 5839052807) (lf 131407143297191) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 725166411895472272) (lf 5436383241) (lf 991333)) (node (node (lf 9961593105864873598982) (lf 126454038577176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094042157) (lf 62128917192781) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 136904298930391) (lf 141304157634784)) (node (node (lf 85837127663781805736280084) (lf 15772418144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022027194524) (lf 122609976598687) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 1794255) (lf 68727060930661)) (node (node (lf 114910844559503) (lf 125354795368476) (lf 114910844559503) (lf 114910844559503)) (lf 8707709976289488437388) (lf 1728595) (lf 1859763)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 1107989973884518550) (lf 14967070931) (lf 3482023)) (node (node (lf 52231030448159) (lf 16108052592) (lf 52231030448159) (lf 52231030448159)) (lf 175926021586976) (lf 141302345490641) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 14027432077) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1531274456545771540) (lf 8389615675)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 53332555702301) (lf 3326231)) (node (lf 8191075032088930599054) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3490125))) (node (node (node (lf 92918464454791) (lf 9664552976) (lf 92918464454791) (lf 92918464454791)) (lf 11879653513) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 46730922074117) (lf 15033172003) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849681) (lf 1540278906820018198) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 14227955796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8389107757) (lf 53332690001951) (lf 3359007)) (node (lf 2214830097) (lf 56630687883271) (lf 1108012517094375590) (lf 3178845)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 319523) (lf 647245) (lf 8121098281)) (node (node (lf 96217938927759) (lf 136349643374616) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 62128917192721) (lf 1007699)) (node (node (lf 6641530511650192507012) (lf 117659019165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 123709622493337) (lf 3187075)) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (lf 4228243487) (lf 1843297) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 6107619411) (lf 16712130775)) (node (node (lf 118208171548823) (lf 12080472116) (lf 118208171548823) (lf 118208171548823)) (lf 1384601) (lf 16846119067) (lf 3383707)) (node (node (lf 86441664369572614550798350) (lf 16913358972) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 581699) (lf 123709622460577) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419399) (lf 1062963875027648652) (lf 7584211047)) (node (node (lf 14161240211) (lf 11274616867) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 119311307530437) (lf 16980598971)) (node (node (lf 1261025489527685140) (lf 1925187) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845889723) (lf 68725718556701) (lf 3473689)) (node (lf 8191210140077751713934) (lf 125908377182341) (lf 130307497435301) (lf 3375445))) (node (node (node (lf 756688309476966532) (lf 85772107743256) (lf 756688309476966532) (lf 756688309476966532)) (lf 876603) (lf 16040714439) (lf 62129856716849)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 132503030800529) (lf 119311441649815) (lf 140754468831420)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 6376087639) (lf 3309863)) (node (lf 6509830169) (lf 127007486173319) (lf 8121016421) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca4e3c3ed09e5 0x1bf24e4c3f30ae6 0x20ec40449cb86ce 0x273e2d489cd8eba) (w 0x13d24e8c6d30e0d 0xab40d449d38972 0x1a7c26a41a98556 0x1a7c38349d58dd2)) (q (w 0x205e425881693af 0x1d6439f87e909f1 0x15dc4edc16313b3 0x277e2bb84f893bb) (w 0x1fa24f0c0f90639 0x212c42449e390aa 0x1ba44f3c80713cb 0x15544f5c5a913d3))) (q (q (w 0x1a400549ed8c7a 0x1adc2f949ef80c6 0x197c38246ad8d5a 0x190c01e83e293e3) (w 0x1b7437c84e309ca 0x35c0c449f3898a 0xd5c0c649f58336 0x1d624fbc1ab0366)) (q (w 0x27ee27a89f993c6 0x27f62c9858d087d 0x7a4ffc6a309e9 0x138c272803d0216) (w 0x1be435884e49403 0x281625c84d69407 0x141c28486c3080d 0x282642a8852940f)))) (q (q (q (w 0x1bb43838a0b908e 0x1432506c6d30b0a 0xc72283c5070d56 0x283e1b8850d81e2) (w 0xc440c54a118d46 0x4ac4ef4a138626 0x1cfc429870893bf 0x251c321893a942b)) (q (w 0x190c4b94a179286 0x1be250cc97b12fe 0x212c3b74a1b8d4e 0x20d250ec8070edf) (w 0x287e365885310aa 0x1dc2510c11709c9 0x1eba511c7a31076 0x21143e64a259096))) (q (q (w 0x247428f8920944f 0x28ae42a88049453 0x28be2d68a2d90a6 0x20be39f882f0d49) (w 0xd1e1a283471259 0x1eb439f88530e0d 0x28ce41d87a29463 0x201c51ac84b0fc1)) (q (w 0x28e632185e0946f 0x28ee39a88390d95 0x13cc515ca2b0fd1 0x285650a8804947b) (w 0x1ed451fc80f1019 0x1e82521c5ad1483 0x1b4c3814a45944a 0x292641d87e2948f))))) (q (q (q (q (w 0x136e0cc84db0ee2 0x1c0a3b8c5910a11 0x29362798a4b8d3e 0x1f8439988070b5d) (w 0x294651d8808949f 0x201a529ca2f0e0d 0x1b4c3824a559096 0x245c1a4894494af)) (q (w 0x1ebc1dc4347868e 0x296e52183b894b3 0x1b2a52ec8550f59 0x29863998a5f906e) (w 0xedc531ca3b0f61 0x1cfc3d683b694cb 0x1d440994a6790a6 0x29a610181d48ea3))) (q (q (w 0xec43d88a330641 0x298653087a094d7 0x80c0eb4a6d863e 0x65450e85ae94df) (w 0x1a8438141958aa6 0x247408b8916943b 0x29c632186fe822f 0x1dca539ca3d0b59)) (q (w 0x29442d647738e72 0x1e4c40187d294eb 0x293253bc2810856 0x1bea236c46d08e2) (w 0x1cc43ca4a7986ce 0xe3437d47958502 0x29f636f829094f7 0x1d4a53fc20302dd)))) (q (q (q (w 0x80c46347539066 0x2a0e19f89169503 0x1cc43ab4a858676 0x2a1e42587a08eaf) (w 0x25a64888969003d 0x1bfa544c33f124d 0x203c3d24a8b8c92 0x29744294a8d8fca)) (q (w 0x2a3e533870894bb 0x1372548ca450771 0x203c3f24a4f949e 0x84410188d09527) (w 0x2a5e41d8838952b 0x28d441b4a998f62 0x12e454dc6cb09b2 0x2a7e108816e953b))) (q (q (w 0x1c1a550c5910a0d 0x190c3494aa38db2 0x2a9e3508706954b 0x1362554c6dd0a81) (w 0x1e4c1404aab8d46 0x13340c08540955b 0x1c1c350831e955f 0x1cfc39988530f42)) (q (w 0x1a72558c7ad0f5e 0x13d2559c64b05f6 0x15640cc4ab593ae 0x28ce519884c956f) (w 0x15641bf86ed063a 0x20ec4264ab981e2 0x2af651986ec9577 0x8cc1768a910641)))))) (q (q (q (q (q (w 0x2afe2ac86ec9523 0x2b0608a8107003d 0x1baa561c6d30dd9 0x2b1e31a8ac58da6) (w 0x1392564c2eb10c9 0x178c4b94ac19582 0x2b062618ac09597 0x2b361a1833d1111)) (q (w 0x2252560c2271581 0x122c11986970c8a 0xee42d5832105ba 0x1cd43d788070f46) (w 0x10fc424884d0e66 0x1b4437680e30e32 0x15642b584e50a72 0x21fc50386bb03f2))) (q (q (w 0x28041b98335065a 0x130c560889b1142 0x16ae56682270b3e 0x2252560c343111d) (w 0x2a462718a9107b2 0x221a567c7ad0769 0x28944244ad184b6 0x1662569c3b5144b)) (q (w 0x75423e8ad58a76 0x1b8435d4ad783ba 0x156455e831a95b3 0x2b6e3698abd86fe) (w 0xc7256ec57509e5 0xcb435d4adf8d46 0x227438688a095c3 0xee42d482ed0ab2)))) (q (q (q (w 0x1fa439f87ad100a 0x221c0fc857509e6 0xf9c57084b70682 0x1e841904ae38d9e) (w 0x201c2f18733045a 0x126401e85ad07c6 0x38c27181f90aea 0x1c3427286f1113a)) (q (w 0x2b9635886cf06e2 0xcc4573c1df1101 0xc7435184f30aee 0x35406b87e90f46) (w 0x213400f873f0e6a 0x1bb401e80e3108e 0x22842ac84e309ca 0x2b8c35886d115ca))) (q (q (w 0x13b4202848108fa 0x17411383e7078e 0x35400f4ae386e2 0x138c2728509007a) (w 0x2b84572c4c30a72 0x22441fd84c3087e 0x17411383c715c6 0x222435e889b0bda)) (q (w 0x1c34548889c95c7 0x139407181f90b56 0x130c21686cf06e2 0x2b8c216840515a2) (w 0x17b42f7805d078e 0x22022d5c8890d7a 0x1ac45004a9183de 0x21fc02e8227078e))))) (q (q (q (q (w 0x289c41045ab8b56 0xe84513c66b0856 0x1c0c2aa854515c7 0x211c42c86ed13a2) (w 0x1fa43f6873f0e6a 0x15d4369867909e6 0x224420284610e32 0xcb435d84b70986)) (q (w 0x167c1f383c706e6 0x2284445889900ba 0x130c5004ae99112 0x17411383c7080a) (w 0x2bb6310889c95d7 0x17b42f58ae90e1a 0x2b442d586bd0d9e 0x2ba641d87ec8b57))) (q (q (w 0xc545664aef90b2 0xdc41dc45ab8b56 0x77410281e110fe 0x7bc1d183b695e3) (w 0x2bc6578888115e7 0x1aec1d1836315cd 0x214c27984b713ae 0x2bc43d6873f0fd2)) (q (w 0xb7415482910602 0x15d444d869b0d26 0x1f0e41d87c295cf 0xcb44438ae715d9) (w 0xcd41a082610662 0x1b3411386bd159a 0x2bc6310888695cf 0x1e3c57ac8330e49)))) (q (q (q (w 0x178444a4af78016 0x1794157865895f3 0xe2c1484afb8bc2 0x2bd43e74afd870a) (w 0x19aa57ac42b0016 0x1b4c4e887030742 0x2c061b186e295ff 0x120423a847d15cd)) (q (w 0x144c44883c7080a 0x1742f785ed0b56 0x27a42d345ab87ce 0x27a634f86390aaa) (w 0x2b9e39988490dd9 0x16bc581c9e70dd9 0x2c1e1ef8afa960b 0xf341e8863515f1))) (q (q (w 0x1f7c42384d50dd2 0x1b4c27987e90e7e 0x22842a884b90aea 0x2bc257cc3e7111e) (w 0x1c34584c89d0682 0x2be62d585ed15f2 0x2b42585c17d0a81 0x1c34568c89d0c42)) (q (w 0x2c3e32785e2961b 0x2c461c3838f0521 0x294a589ca2d0e0d 0x1cba529c3a30afa) (w 0xc3c070472f8e62 0x2c562cf87188e63 0x22040a886cd140d 0x1c8c4108aff0afa))))))) (q (q (q (q (q (q (w 0x12dc25d842b0f9a 0x222c44c85eb09aa 0x2c5e42b86790aa2 0x1aea58cc3731599) (w 0x2c763708b1b8622 0x10fc1488b1f8992 0x22542f086450c8e 0x2c8644d83cd07a2)) (q (w 0x1ccc24a848d162d 0x213439a87e31092 0x15443698b190dda 0x9ac18d8acc962f) (w 0x13543518b17083a 0x1f043d187e31642 0x212442687330e6a 0xf9c1e38b190dda))) (q (q (w 0x17b402e82270d7a 0x223c2a8889107f6 0x2be412d88870b56 0x98458688a10da6) (w 0x9ae12d888715da 0x1fba57cc9e3108d 0x185444a47ef901e 0x1bb41d689d0961b)) (q (w 0x201442388590b52 0x1fa43f6873f0e6a 0x154436984b909e6 0x2c5e58c86ec8fdb) (w 0x3340b94b19908e 0x12ec29a84d7019b 0x1d943e687e30856 0x208442687230e6a)))) (q (q (q (w 0x7e41d68aff0dda 0x1b4c2d385a9091a 0x27441d1839d0aa2 0x1ccc4248b1682e7) (w 0x10fc2208173100e 0x27441d188810b2a 0x15ac44588991136 0x1fcc42985510da6)) (q (w 0x1fb44488b190e7e 0x1c3445086d30aa2 0x17ac1f383c70cf2 0x11f42b585ab111e) (w 0x1b4c374417384d6 0x5ce0b98ad084d7 0x135a391c6dd0d75 0xa423b2c55301fa))) (q (q (w 0x1b7436f843f0ca6 0x2b4658886ff0df6 0x2c5e44d822704c2 0x1af458cc5250d9d) (w 0x13b40b9859f1643 0x2b4443f4b238b56 0x226c1b983711142 0x295652a87a0964b)) (q (w 0x2252593c22d063d 0x279c2d74b298c36 0x22842a886e913cf 0x115431a843f0dba) (w 0x226c34d86950916 0x2c5c4504b2b8da2 0x16bc2a9855110fe 0x1b7c4504b17878e))))) (q (q (q (q (w 0x18d415486eb0522 0x203458b848b0d26 0x1ed439987391092 0x2cac16e83b90f5e) (w 0x226c2f78621113a 0x96c44385ab111e 0xfec5668261164a 0x1aec36883c7044e)) (q (w 0x5cc36784fb065a 0x17b459188910d7a 0x5f40bd86e28b57 0x21fc44081d915a2) (w 0x16ac0f081f903de 0x984198832d0d76 0x1b3c27d84ff09fa 0x17b411386bd078e))) (q (q (w 0x22441fd81731136 0x28f42d441739646 0x28f651b85a88b57 0xed258bcad30dd9) (w 0x16ba591c31d148a 0x193421f4b258932 0xf1c34d869508ea 0x2cb658185a89657)) (q (w 0x2cbe46c89df1315 0x2cc634d82a90d25 0x196a599c5130d9d 0x1baa59ac6931662) (w 0xdcc1dc8b37944a 0xcf449b81ff1673 0x1a6c34982dd0c6a 0x2cf6310891e9677)))) (q (q (q (w 0x2cec59fc98b04b6 0x18844c54b3b8da6 0x2d0e34d8b41923e 0xf1c20284751675) (w 0x245a59dc5ef00ba 0x18ec3754b458c42 0xa045a4c373168f 0x77a5a5c8c31192)) (q (w 0x1cb43c98b4b0902 0x10ac37187d306c6 0xe741d086270d76 0xf0425b84bf13d2) (w 0x212427989d10e06 0x1cfc39987e910a6 0x118423e8805100e 0x294c2d684370872))) (q (q (w 0xf1c0ff8499080a 0x15d436986e507ce 0x1e4e09589dc8e5b 0x5ec43c8b310521) (w 0xb741dc49dd840a 0x22f41b989e98d36 0x126c2ac89dd1156 0x1eb440285ad0b52)) (q (w 0x2c0658086ba9697 0x1cfc3f484f3096e 0x11d423e81df1696 0xf1c20284370872) (w 0x167c56b86e507ce 0x2d3603987929697 0x2cba5a7c9171192 0x1eb4349873f0fd2)))))) (q (q (q (q (q (w 0x7fc59c83b90c6a 0x2d3446c4b2f86e6 0x2cbc16e869b1256 0x2d2a597c1ff169e) (w 0x101423a8b2f0902 0xcb419e872d03fe 0x15d41308331066a 0x89c1f383c70da6)) (q (w 0x1af459d85ed00ba 0x203c3e3472d8bde 0x1cb612d872c8f8f 0x14fc597c20503b1) (w 0x294c21f84b3119a 0x1a6c34a848b08aa 0x2b2a59dc9790b3e 0x1e8418d822d0466))) (q (q (w 0xee431a87af0e66 0x6c25a5c3731672 0x224159816501c6 0x14fc39982910eb6) (w 0x1bac21f88490dc2 0x1a54436863508aa 0x2d2c16e82eb0d36 0x7fc4bc8ab91162)) (q (w 0x1cec3b14ab986e6 0x21445a6c1650ec7 0x18d445886eb01e2 0x7fc36986951676) (w 0xc641374b3b86e6 0x1cd43ae878302ca 0x2cec16e83b90f62 0x1aec49a83731572)))) (q (q (q (w 0x984198832d067a 0xf1c0ff862112f6 0x17bc12882270d7a 0x247403986d30bda) (w 0x13ec27e84ff04b6 0x1b3c39683fb1666 0x137218cc1730d7a 0xf4426a472d87a2)) (q (w 0x2cee07988aa9573 0x13745a8ca491099 0x179431a83cd0dd2 0x1a7c26b4b538bc6) (w 0x1ce442687e50dda 0x1ce63d187a50e6a 0x1c9c3d1c7250015 0x1cd43f184d68fcb))) (q (q (w 0x1bb418e884d0d46 0x1d6c0b24b558e72 0x10fc370829096af 0x1a6c34a84550c8e) (w 0x273e4e7816496b3 0x15445adc37316a9 0x1b4c18c817301f2 0x21342ed86e896bb)) (q (w 0xf4426e87e30e6a 0x176e1168b531246 0x2d6a3f1c3730dd9 0x2d8607c8b5f8da6) (w 0x14fc0704b638aa2 0x2d9e19e891696cb 0x1cdc16e878504dd 0x5944a1875f16b2))))) (q (q (q (q (w 0x1aec4a081ff0c42 0x1cc130832d067a 0x149427d83fb16ce 0x167c35e83c70d9e) (w 0x17b42f78251044e 0x5cc18c825b09a2 0x186c49d473796ba 0xcf45acc9170f0b)) (q (w 0x248c31089a496d3 0x184c30d892a96d7 0x1cdc5b44b6d96d6 0x2d4a39bcb5d04b6) (w 0x5925a9c5510da6 0x2dbe039875b03fe 0x176a5b8c33d1275 0x1f843998b6f0da6))) (q (q (w 0x2d4c5b883d109ba 0x15442f68737045a 0x2d740b9831904b6 0x10c414286e28bb7) (w 0xf8435d89410492 0x178401f832d067a 0x1b4c37486350bc6 0x134442486e5044e)) (q (w 0x5ec0ec47378aa2 0x2324148820516a7 0x126c2be8b3110d6 0x16bc2d489430916) (w 0x250445581ff0c42 0x89c130833d0662 0x201c2ed80f30aa2 0x13f427f87370e66)))) (q (q (q (w 0x1344367852509f6 0x96c5ae8b690b3e 0x17bc2f6831902e6 0x2d745b383c70d7a) (w 0x1b40b1431984b6 0x15d42be88ce8bb7 0xfc22983e08e6f 0x2b625aec5e30d2e)) (q (w 0xa4421f8b698992 0x2dbe31686470c8a 0x2dbc5aecb5d0bc1 0x13441138261065a) (w 0xa8c01f824896e3 0x1a3c2f185e1067a 0x1c6411386bd16e2 0x2d6a347c59f0dca))) (q (q (w 0x2d6e2a88b5901f2 0x1a5a5b8c795104d 0x2dd62458b738c6a 0xf1c347833d16b5) (w 0xfec36985ed0bde 0x1a3e12d831902e6 0x1a5a226c44d0dd1 0x1cc4544b5b8916)) (q (w 0x1e2639d878896ef 0x250a5bcc2570521 0x2df648b8b7b8c42 0x1e9a5bfc3990e09) (w 0x2bdc140473b8e76 0x1a8439c831c95ef 0x2e065b089168e73 0x135a5c1c78f0501)))))))) (q (q (q (q (q (q (q (w 0x26925c2c6e916a2 0x2e263108b878c36 0xa425c5c7cf0855 0x1bba1c1c3890706) (w 0x1a7c3764389944a 0x1ccc3f0884909aa 0x1264039892a971b 0x20a64158828971f)) (q (w 0x2c6a5c8c6131245 0x2cc416382910dbe 0xcaa5c9c2270d36 0x1840b24b958d66) (w 0x1e84425875a972f 0xc9415582489733 0x2e6e2f0803f0dfe 0x188437f8649170d))) (q (q (w 0x2e6e3278b9a970f 0x2dac5c386131255 0x92a5c3c6490dea 0x2e1c37f83250556) (w 0x1b74319843f1736 0x89c1e3832d0d76 0x1af436784fb04e2 0x24aa125c3fb0bda)) (q (w 0x2aac18f4b879712 0x1ccc5cdc7a10fc2 0x3e40b2875b173b 0x201a5cfc07316f6) (w 0x126407c85ad173a 0xf345cf892b122e 0x281c2b58b6d0bc2 0x17b402e833d066a)))) (q (q (q (w 0x5cc116827103fe 0x2daa5cfc3c707f6 0x1b345cf4ba18c36 0x2db25cfc24b0e1a) (w 0x132c00f803f0bc2 0x17411383c7173e 0x92c38682710bda 0x10fc3278b6c973f)) (q (w 0x18b437886bb0992 0xf1c138832d173e 0x1c341fd85ed0d7a 0xcc03f424b8496) (w 0x2e7e07c831e80ff 0x2cea3e2c82b0f89 0xd6c0ef4b3b81f2 0xd6e36f86bb06c2))) (q (q (w 0x6ca5d1c6131275 0x1f8426e4ba5810a 0x179440383cd0e66 0x154c0798b910b5e) (w 0x12640ff86211152 0x2e463d883b68fc3 0x132421f8b0f16d9 0x2e9e49483c70cf2)) (q (w 0x1aec37885e316d9 0x984568832d174e 0xfec11386bd078e 0x24a42f687e10cf2) (w 0x96c12581730c42 0x1cc03788688fc3 0x2e9e4e685ae95a3 0x19442f14ba982ca))))) (q (q (q (q (w 0x2eb61e684d89757 0x194c59582a50dfd 0xa445878b871657 0x18cc36e86df087e) (w 0xf1c366832d0d76 0x1af41e38a07044e 0xfec2f685ef00ba 0x2c3c5c44baf84c2)) (q (w 0x1c344db892b087e 0xf1c26484fb0d9e 0x1bc42f18b889763 0x1c34196892b0d76) (w 0x13fc5d74bb38d9e 0x1af45d88bb309fa 0x96c3f083fb0bda 0x28d43ad424b8496))) (q (q (w 0x2a5d7c4d90fc3 0x178a38ec71f0e3a 0x2e6c4d4822d16de 0x1c7e07c83c70c36) (w 0xf444d48b6f0bc1 0x1d6c399871f079a 0xcb44a380f902ca 0x1cc11383c7067a)) (q (w 0x2e6e30d89a88e3f 0x96c130871f125d 0xfec2f686bd03fe 0x1884497471f9386) (w 0x92c38f825b1763 0x1e7a125c1730d1e 0xf9c56e468f93c6 0x2ece03981648e3f)))) (q (q (q (w 0x1c7c3f4873f0eb2 0x12e412d892f03fe 0x263c19e894701f2 0x26a25dac1730496) (w 0x2ede11682330bca 0x16a25dcc4b915b9 0x7d42d44bbb8aa6 0x1fb62ba87ec977b)) (q (w 0x57a5dfc12309f1 0x1fb25e0c4d70fc2 0x8845cf4bc387ce 0x2d8c0b94bc5843a) (w 0x2f1c19e8936978f 0x2ed61258bb51786 0x2f0e39988491585 0x16b25e3c1eb0f25))) (q (q (w 0x20140b284d9082e 0x1fa439f87590fbe 0xf9c25c857515ba 0x10fa5e4c0f903fe) (w 0x20ec3ae4bcb82fa 0x2cfa5e6c7b11077 0x2d1259fc70d1792 0x2cfc19e894304b6)) (q (w 0x5cc1258bb50e1a 0x2ed62ba85aa967f 0x13441258b3f1631 0x1012125c59f0d7a) (w 0xfec5a14b3f878e 0xacc1c84b4388ea 0x1be458883571793 0xe745b84bcf8df6)))))) (q (q (q (q (q (w 0x1c0c38382c50cd6 0x126c4ee88bc96e3 0x20140b285ad01e2 0x2dc4429873f0eb2) (w 0x1b4436f82910526 0x23640ee81df179e 0x24ac2ba80730f26 0x1a6c4da890b1286)) (q (w 0x1184240847508fa 0xf9c1e384050872 0xcd419e84ed0bd6 0x17411382610662) (w 0x27760b981ff0bde 0x20145e8c4990b59 0x2f56035816497a7 0x1cd4005875d01ea))) (q (q (w 0x16b439388090e4a 0x245c14084990f1e 0xa44149862111be 0xe8431986df0c4e) (w 0x4b435d8703073a 0x12dc34f84c113ae 0x214c27984f90782 0x15d45e9873f0fd2)) (q (w 0xcb419e85ed07ce 0x5cc0ff86bd044e 0x277613089dd17af 0x2e825ebc26117ad) (w 0x2e8618182a31756 0x1cc3c9861b11a5 0x2f6e0788a6a97b3 0x1ac45e781df17b1)))) (q (q (q (w 0x2e843498b930c86 0x7fc1138331066a 0x1cfc3d683b89743 0x2b7437d87e906ce) (w 0x24ac5c984b70d62 0x120423a847d1742 0xf9c1e384050872 0x7fc16e805d09da)) (q (w 0x98419e81730bda 0x2f5c4ee86bd0bde 0x2cac14849dd84b6 0x25ec36e86df087e) (w 0xfec27d86210d76 0xf1c4bc891d0a4a 0xcb42f685ef0b3e 0xe8c5ed44fb844e))) (q (q (w 0x2c4411988cf1166 0x1bec4c181df06ce 0x1a4c3588643179e 0x188416e898b1726) (w 0x120423a847d1686 0x2cfc4c4893703fe 0xcc427d8513123e 0x277412d833d066a)) (q (w 0x17bc02e822704c2 0x1b3c12581730bda 0x188448e44fb8d7a 0x2cae4bd825b13bb) (w 0x2d0e12584fb0e1a 0x2d041fd84c3140d 0x96c02e83c7066a 0x2e4c2898b409727))))) (q (q (q (q (w 0x1c342b5857504b6 0x22410281b29743 0x126c45e88791622 0x5942d680e301e2) (w 0x2dc25e7c759100a 0x1fa44298add0d3e 0x2f3e1498bcf0e7e 0x2f3a5ebc6cd09f5)) (q (w 0x1e4c46c890b136a 0x2d343f84bcf83fe 0x12dc45e8add01e2 0x2f3c148835b02f6) (w 0x7fc3c988d903be 0xd6e495894300e6 0x284425b8a011151 0x1ccc3f487a115ba))) (q (q (w 0x16b440288070e7e 0x7fc31089170932 0x11f41ad83c707ce 0x101421c84610902) (w 0x17ac1f383c709da 0x138c1ec8b6c86b7 0x1aec31986dd087e 0x2e4c5a0847d0a02)) (q (w 0x17411383c706b6 0x2d0c5d0870d0bda 0x98412d817309f6 0x2f5c1968331066a) (w 0x17921adc33d0d7a 0x6740ef44fb87be 0x2d0e26184e48a03 0x2f340b14b938a26)))) (q (q (q (w 0x2f3e03981629743 0x2caa565c22d1595 0x592595c6790496 0x27bc3ae8bd781ea) (w 0x202439287350016 0x119c3c785ad0e4e 0x2d2c1728b710502 0x2744381839d0742)) (q (w 0x25dc4a488ef0bd6 0x2dd2393c6d303fe 0xee42d686eb05ba 0x1d763d68805108e) (w 0x1a8c260812d0e4d 0x1fa442984f309f2 0x1b4c2ba875d0e7e 0x2cac4bd81ff06e6))) (q (q (w 0x17bc1f3825b123a 0xcf449a81730bda 0x1c9e1ad824b12fe 0xf1c5ae861b12e5) (w 0x25cc1968b6e8f1f 0x98411386bd0c36 0x186c565826e93df 0xee43d887350f06)) (q (w 0xdcc4f7878f05ba 0x1cc310897b03fe 0x17b42f78251078e 0x25fc19e893502e6) (w 0x1c9c4b783fb06b6 0x96c48e47278496 0x2cfa125c24b0e4e 0x5e40d6472780ba))))))) (q (q (q (q (q (q (w 0xc7435086ec8e6b 0x1ccc3d088490f07 0x1c9c2898aea8f1f 0x2b2e51585ac93df) (w 0xbf40614aeb89f2 0x2d2e1ef84ea9657 0x59430d80e31352 0x7c3f4873f0eb2)) (q (w 0xf1c25b84c715ba 0x77c580807307ce 0x48c3668331065a 0x1e4c2ba88dd13b6) (w 0x10dc240847d00e6 0x17411386bd07ce 0x5cc0ff824b0bda 0x263c12d892f137e))) (q (q (w 0x284456e4b0186b6 0x1cfc39987e90f42 0x10125aec7590eb6 0x2c0602e83c71602) (w 0x186c5db83d91351 0x10fc39987a10642 0x1aec0b28ae50eb6 0x2304196837101e2)) (q (w 0x144c26189ef00e6 0x26fc4978b0107f6 0x17411386bd078e 0x96c125835b0bda) (w 0x22da399c17303fe 0x22a41ec89bf8c36 0x10fc596855909c6 0x18cc3688ae513de)))) (q (q (q (w 0xcb428486bb0ad6 0xfec28984c3066a 0x17411386bd078e 0x7fc12d824b0bda) (w 0x2b96399837302e6 0x2c0623e85390b31 0x1e4c06b81df1145 0x22a401e8073003e)) (q (w 0xf1c50084e51166 0x138c02e822707ce 0x1b340ff83350662 0x12042cf8b010d62) (w 0x92c12d8ae50e4e 0x6c4451472782e6 0x1b8c142865a9403 0x7a32dc6330d2e))) (q (q (w 0x1b8c1ef836301c2 0x1acc35886330cb6 0xe8c2be89d08cb7 0x12dc5704b01919e) (w 0x1fa44298b0115ba 0x1a5a580c5ed07ce 0x211c1dc82dd158e 0x2c0439f8ac78f5a)) (q (w 0x11d41b981ff0bde 0x2b1e1b98ac68e7f 0x772580c0f11765 0x1cc10281630246) (w 0x13a25b7c86f1166 0x1a8c25b831d01c6 0x1ee43d38add16eb 0x2dbc39f4bb790a2))))) (q (q (q (q (w 0x1af41758b010e4e 0x7fc1fd848108fa 0x2124425875b02e6 0xb7434b86350dd6) (w 0x11d42cf835b0e32 0x1ccc36983730bde 0x18d43758bb7123e 0xee41cc82dd0d2e)) (q (w 0x21543f48373076a 0x1c6436981ff158e 0x11d41fd859f06b6 0xf9c2f781730496) (w 0x18fc5b8473f8e66 0x237c48f89230aea 0x260a580c6250da6 0x2dd456e8b6f8c36))) (q (q (w 0x1bac31a85e11602 0x1ebc42587a11092 0x1fa442986d30e7e 0x1c64563867910aa) (w 0x17bc2f683e70bd6 0x1184125835b0b3e 0x5cc0ff83fb08ea 0x247a39fc73306e6)) (q (w 0x30443947a18aea 0x7c1ef80350072 0xc6c18286bb098e 0x48c07182690cb6) (w 0x1cc30d816302ca 0x1ee43d387a105d6 0x1a5c31a86ef10a2 0xee42d482dd0e32)))) (q (q (q (w 0x89c3d7875b100e 0x17b402e83c70d7a 0x92c1ad859f0bde 0x120423a8437085a) (w 0xdcc0b981ff07f6 0xdcc5e1873f0e66 0xc4c35d42698e66 0x4b43d1465b898e)) (q (w 0x1f3c4ed8833024e 0x26844c1842b0aea 0x1cc30d88fb12aa 0x20844298afe8f47) (w 0x1f343ae884510aa 0x249c3d0842b0da6 0xf7c01087a31232 0x2c5433c865b003e))) (q (q (w 0x15642aa85450e4e 0x1ccc1b9873f04d2 0xf9c35e85eb044e 0x17bc2f6805d078e) (w 0xfec230824b06b6 0x2ed2134c17303fe 0x2dc22f6c545097e 0x2cb4407837710ba)) (q (w 0x15d436985a9101a 0x42c0bc80e08e4f 0x1cfe26383130e67 0x1c940058021003e) (w 0x22ac21587cf1066 0x17b439385590aaa 0x276c0918127025a 0x2d3c31080730aea)))))) (q (q (q (q (q (w 0x238c498893f122e 0x7fc1348937128e 0xf1c1f385eb044e 0xcf41ad817300ba) (w 0x96c1fd84610496 0x1c961a08bb084d3 0x23040788b5d02c9 0xc0446e81dd040a)) (q (w 0x7fc34d8b310f26 0x1c9449789c300e6 0xd041308331066a 0x9a418c8947131e) (w 0x11f423a848107f6 0xd6c0b985ef07ce 0x2ccc2024269867a 0x2d344084319878e))) (q (q (w 0x13942d480e30e4f 0x245c50380730ad6 0x144c2618341066a 0x156402e83c7080a) (w 0x251c4f788ab03ea 0x5cc1e3840515ca 0x9a418c833d06b6 0x5ce35e805d0496)) (q (w 0x92e42787a50f05 0x2f4062808b0961 0x29042d74269841e 0x5ce1a1817286b7) (w 0x12c23aecb9b125d 0x1e0e06280bd08ae 0x10123c9c17d0359 0x130c284440588fa)))) (q (q (q (w 0xd8c1b086ba8f47 0xf1c281840486c3 0x10161ab839286c7 0x13da281c2d1014d) (w 0xbac1dc47a78246 0x1fa617788648f9f 0xe561ca8285072d 0x25cc1cbc61b1239)) (q (w 0x212629086ce901b 0x2f2a429c51b0d9d 0x27f40ee81d90902 0x11642f149ef878e) (w 0x11d42e24a078bca 0x2b9626184e6958f 0x2bfe1bc81f30771 0xe9c0a3818303bd))) (q (q (w 0x16141d187068307 0xdfc2af8b549603 0x2d3e5a886ec962b 0xdfc07e855f140a) (w 0x3cc2af8a0496a3 0x157c5a784d696bb 0x2dd604f80c4969f 0xeaa5dac65f0e05)) (q (w 0x2f2e1418bb7850a 0x2f6635e85d50bed 0x2f6e007800d02a9 0x14125eec58f0a09) (w 0x142a5efc4c90b16 0x2f86363814b0996 0x19d25f1c14b12d1 0xab40d94be588fe))))) (q (q (q (q (w 0x19943338a7697cf 0x2fae2ea85f297d3 0x24cc4a089fd1191 0x27f62c885ca9283) (w 0x2fb6251858f0b95 0x1baa5f7c58b0b8d 0xf9c2fd4bf18c6e 0x27c16d4bf38cba)) (q (w 0x2fde1f385f697eb 0x1bb441ccabb1071 0x2fe64f188349577 0x2fee31a83cd08bd) (w 0x1e8a5fec17b06c9 0x19742f84bff8a22 0x300e0bd81ac9803 0x1792602c0510bed))) (q (q (w 0x11542e64c07806a 0x1cbe397800a9813 0x302e2ea86c30bed 0x303630f86191349) (w 0x2832607c09f03b9 0xd6435d4a0d8746 0x1ede3dc87b69823 0x1bf2609c4af018d)) (q (w 0x2bbc27a4c158da2 0x30662c28b01182f 0xa8c1814c1b8da6 0x30061f38c00983b) (w 0x17c260fc6091361 0x1b4c5a84c218baa 0x1de63dc87789847 0x2992612c6d31601)))) (q (q (q (w 0xe8c5334c278746 0x1abc2f34a67984a 0x932615c6f91853 0x140a616c037055a) (w 0x894616405580aa 0x18ce31986e28a07 0x100a33bc62f0ced 0xf1c2034403878e)) (q (w 0x175e1e585d6880f 0xf82267c3c9099d 0xf141f143e1878a 0xf961e283e487c7) (w 0x19d2132c22704c9 0x18b432b46758c5e 0x196631686588caf 0x93232ac62d0ca9))) (q (q (w 0x894124424d844a 0x93e112824e8493 0x2f92371c6bf1665 0x18943204b338c5e) (w 0x87e10f82528c83 0xf5a129c2210615 0xefc1fc430b877a 0xfe6313866a87af)) (q (w 0x8e22e9c6290ba5 0x3f458a4239843a 0x27be10389ee8cd7 0x11b24f9c43b13e5) (w 0x189c5f4446d8b06 0x1cae395800a962b 0x2a390c7210015 0x1cf4025400b8e52))))))))) (q (q (q (q (q (q (q (q (w 0x1ca63c582808097 0xa0239ec78d0501 0x1e6c12942818f22 0x94e3ce82528f17) (w 0x10aa3c6c7cb0855 0x1f4421547918f9a 0x1e763e9842a8f37 0x1142215c7d50855)) (q (w 0x1f6423944518fae 0x11ce3ed84728f97 0x14d23e6c7f30a69 0x20542e945358fea) (w 0x174e40985d28fa3 0x1dda352c8310d49 0x2154025477790aa 0x1f2e42a87ca8097))) (q (q (w 0x14d23e6c8550f99 0x212c35245359096 0x1d1641587448d4b 0x1d82239c82b08e5) (w 0x203c2284761901e 0x1dd63dc877488a3 0x1d3a3a3c7b90e8d 0x210c394474f9086)) (q (w 0x1e36421878c8e53 0x1c823dcc8450ff1 0x211439e4721908a 0x1e4642287908e7b) (w 0x1e2a3bdc8330ef5 0x2094005478b9066 0xa0641282808017 0x1daa3cdc8250f35)))) (q (q (q (w 0x200c3fe476b9006 0x1cae401872a8fa7 0x1db23cec8030f39 0x1eac3c0476d8f56) (w 0x1d363d5874c8f03 0x7a21ac435003d 0xf1400f43c98792 0x1eae474801e878b)) (q (w 0x7a3eac961003d 0xf1c00f43bb8776 0xf2e1e5801e878f 0x7a217c42f003d) (w 0x246c00f443b8876 0x1f664ab801e8faf 0x7a3edc94b003d 0x259400f47f392da))) (q (q (w 0x1fe64a7801e8feb 0x7a3fec95b003d 0x254c00f4803911a 0x204e499801e901f) (w 0x10fa00fc8af003d 0x23b421f401d803a 0x4e009843e902b 0x205200cc019087d)) (q (w 0x8ac2eb443f9212 0x1eae10d87aa8baf 0xeea3eac9070fa9 0x8ac1e543bb91d6) (w 0x1f4611187d08797 0x1f5a2e9c2230ba5 0x23f43ec47d791c2 0x1f6e47887da8fb3))))) (q (q (q (q (w 0x1fd23f9c9150fe5 0x23d43fc47f5921a 0x1ff648087fc8ff3 0x203a401c8851005) (w 0x2394409480f91f2 0x7e453801e9027 0x294a40ac43113e5 0xc1c57b482583de)) (q (w 0xc74118882b8612 0x744b448318642 0x20ce4dd80130032 0x210e0a081390789) (w 0x21160a0813912d1 0x96c425c6c50bed 0x1b7c17d839090ab 0x190c37f86f90d3a))) (q (q (w 0x19142548692911b 0x195c15986fa915f 0x13ac22c86b111d3 0xed2476ca0309ca) (w 0x24261d186cb1532 0x246e08381150fad 0x1f92499c3711211 0x13d427c84c107de)) (q (w 0x250c308893a9297 0x254e30b88d2929f 0x26ba4abc61712e5 0x22aa4adc5ff0c22) (w 0x1be24b0c37306f2 0x128c2e148e991d2 0x25b630b893a92cb 0x17ca4f9c6171351)))) (q (q (q (w 0x19743824a0384b6 0x2a660ff8b2494a7 0x2bd625e84bb15e9 0x137257bc0f309b9) (w 0x2f960b287e18fc2 0x2a1c51a8aab0639 0x1bec1548a7c9557 0x1ce45aa42a98dfe)) (q (w 0x29f62b78aa28e73 0x2a8e24884970855 0x5925aac6b10a15 0x15c42d44be981de) (w 0x30b617683b88ae3 0x1b742ca84c91615 0x132c0a480e0985f 0xc3e0848179061e))) (q (q (w 0x1d5609a800b0ea9 0x16a2618c54309a9 0x30d62a18c338ade 0x57a2b8c5430ae1) (w 0x1bea61bc0e9024a 0xa043d44c398dbe 0x2c3a542818702 0xe062a38c328017)) (q (w 0x20ca3a5c11b09c9 0x1caa3d4c5970b2a 0x22405e4c3381ca 0x125c2d74c3b8132) (w 0xe961d28706892f 0x30f6031812902c5 0x26f261fc5510b5d 0x3106312862b0dd6)))))) (q (q (q (q (q (w 0xf8a621c6d317e1 0x6cc274845b0072 0x18ac3744c458236 0x31262cb8506988f) (w 0x9aa36bc6d70dd9 0x53c4b44c4b93ca 0x54c5f14c4d8292 0xaec15f870497c7)) (q (w 0xaec15f8708989f 0x314e071816498a3 0x1c0a62ac30d0655 0x1e343ee4c5787f2) (w 0x2fd61d48bf48fbb 0x2e0a3abc7570855 0x1fca1a7c34f0f16 0x311a3c5c1530296))) (q (q (w 0x17443524c478c4a 0x316614b86ee8ba3 0x40a36bc36b0dad 0x3dc0b2400b8016) (w 0x12c3ac410380d2 0x316e3b188408097 0x2e2a62ec175037d 0x3942b44c5f891a)) (q (w 0x1e6c3f287fb01d2 0x1acc37d4c619716 0x189c3814c638656 0x1b6c3834c658c56) (w 0x130c2744c67873a 0x31ae233870298d3 0xed2636c5790b5a 0x32c0054c6f873a)))) (q (q (q (w 0x31c601f83c48017 0x31ce1b5839b0769 0xcda15ec2bd18b9 0x34c26b4c5d84c2) (w 0x643ec40d381d2 0x1ba263ac013003a 0xa6c62c4c778c82 0x31e61e68c6898b3)) (q (w 0x1c1a63dc76102bd 0x8946384c7d8732 0x31fe0a8833698e3 0xeda411c82307f1) (w 0x1b6c3824c81873e 0x28425380c29907 0x2dfe32e8b7e990b 0x321e221844713a9))) (q (q (w 0x32263ce881d0c81 0x58a645c82707f1 0xdac6374c8d939a 0xb7c1728aac98df) (w 0x19bc13085f2991f 0x4c00c87f89923 0x31ba4c4c989003a 0x186c4d34c938f6e)) (q (w 0x142264bc623192b 0xed264cc6c717c6 0x28c41da4c9b8f6e 0x327e6338a76993b) (w 0xed2650c4bb09a9 0x592651c83b0f62 0x1d8c0814ca5979a 0x32a636f86fc994f))))) (q (q (q (q (w 0x1c0a655c6dd1065 0xb4c1484cad8cba 0x1abc36f85f70be2 0x32be37f86fb0c96) (w 0x2b0a658c6031361 0x1c343714ad395a6 0x32d633785f89967 0x1f9265bcca5076d)) (q (w 0x30f661e8c370206 0x2cb264bc33d192d 0x646384cb98da6 0x32f600983e29977) (w 0x2c5e2ac8379162d 0x1e7259bcb370769 0x2e2a65fc5790ade 0x30c2660c5790ade))) (q (q (w 0x28243824c318976 0x57641d815c9987 0x16a2662c5510b51 0x27342d64cc78ab2) (w 0x1ad42fb4cc982ca 0x47400f4ccb8a1e 0xe241dc411d8236 0x289651283b88713)) (q (w 0x2e4208ec10d0239 0x18c42eb4b919076 0x333630a89ae8baf 0x333e1d1857d151d) (w 0x16a451bca3709ad 0x334e26583c899a3 0x28b62d48a2d0e05 0x30a66ac08b0365)))) (q (q (q (w 0x336617b8cd7813e 0x2a3a66dc0990179 0x1ae41954cdd8746 0x11e433a4cdf8a06) (w 0x338e22c83e299c3 0x2752672c3e70839 0x279451a863d07aa 0x339e030827893ab)) (q (w 0x30a20bc41702c9 0xee2674c0c50062 0x15ec2d64ceb85ce 0x33b61b986ea8af7) (w 0x16b21b1c05b06c5 0x23a677c1fd0936 0xc606180c50062 0x1f5a5ddc1f91775))) (q (q (w 0x1be2678c1370276 0x190c37c4cf38e22 0x33de0bc87d699eb 0x101a67cc475167d) (w 0x4fc3b84cfb80a2 0x13c6024cfd8a32 0x33fe4f184f4980b 0x1a7c27a4d01900a)) (q (w 0x340668085a89a07 0x24aa682c1450a11 0x215a683c9230c22 0x2cb2573c6d315ce) (w 0x17bc1324d098d3e 0x101a685c05d05a6 0x142c686c50908fa 0x2492687c6bf0996))))))) (q (q (q (q (q (q (w 0x279c3774d118c16 0x344e2ba892093cf 0x178a68ac4c509d1 0x24aa68bc6470486) (w 0x43c3eb4d198c3a 0x5cc2f94d1b820a 0x15dc2d64d1d8be2 0x17542f14d1f83de)) (q (w 0x348e1f687ec9a43 0x1f5a692c5d50bc1 0x142a693c147029a 0x98c5ec4d298986) (w 0x2bde1e88af69a57 0x3472589cb130b51 0x1c0a696c6bd0baa 0x4b43974d2f8cc2))) (q (q (w 0x2e2c215894b024e 0xfa423687ca9a63 0x11b650489e30cc2 0x9923e5c0370179) (w 0x54c6944d33858e 0x34de15280bc9a6b 0x7260e481cd0355 0x15142b684bf1a01)) (q (w 0xddc62c83b8839b 0x1b4c50f870498b3 0x2fe65fc86ca9a73 0xef41e080f91535) (w 0x34ee2ea86ba9537 0x139263dcc7b0f49 0x57a69ec4e3007a 0x3c40af4d3f8fc2)))) (q (q (q (w 0x3cc2a984dc9a83 0x35162ba8bba9a87 0x7726a3ca8d0639 0x185c4aa4d4985b2) (w 0x288628f8a209a97 0x353638884af0b91 0x25626a7c0a503b9 0x163c5634d518c16)) (q (w 0x7400983ba958f 0x2f0e5e188368777 0xc726a9c47b03b9 0x20fc3654d5581fa) (w 0x35665fc84f69aaf 0x24626adc6c30a15 0xabc1244d5d8c46 0x177e2ef84e89abf))) (q (q (w 0x353a6b0c3df09d1 0x2f0c3654d4f8b26 0x172e25285ca9787 0x358e284847d0a15) (w 0x359635f85130a11 0x288e18e8a23032d 0x359e417879f0639 0x1dc26b4c4ad0d39)) (q (w 0x1af436747718a2e 0x35b628e84e49ad7 0x16a26b7c8511585 0x16c2844d7183de) (w 0xff42834d738a0a 0x130c2898d729aeb 0x53c2874d778d7e 0x145c38986ce9af3))))) (q (q (q (q (w 0x190c2f14d7b8d7e 0x35fe1f085e49afb 0x171a6c0c0590a15 0x3e426c4d83840e) (w 0x178a6c2c3bd0782 0x1aac3674d87864a 0x19241f14d899ada 0x1bc0b14d8b8c86)) (q (w 0xf041df8adc9b1b 0xe6404881dc9b1f 0x36461fe850e8123 0x14546c9c11309c9) (w 0x7ac2d44d958986 0x1a9c3588d729b2f 0x302660486fe9b33 0x302a6cdc1f30769))) (q (q (w 0x355a6cec40104ba 0x36860b18d9f8ec2 0x1a4a6d1c1e90769 0x131c2724da5859a) (w 0xeee00c83ba9b4f 0xeea531ca630771 0x50c6ba43bb92be 0x36a62ea85e49aeb)) (q (w 0x13626d5c58b1551 0x1ac437c4d479a8e 0x36b6229845509c6 0x1b3a5a3c377168d) (w 0x1b4c3354daf8e1e 0x36ce1b9831a9b63 0x2e4a6daca2f0e11 0x22c0634db78226)))) (q (q (q (w 0x8b42f44db9895a 0x36f633886949b77 0x14126dfc1f90769 0x13242844dc1880e) (w 0x17946af85e09b87 0x35726e2c6b51abf 0x371e1a18967067e 0x29c26e4c58509e5)) (q (w 0x1b1c19b4dcb8e22 0x373e218859a9b9b 0xf041df857709e5 0x1e8e36387a29ba3) (w 0x24ca6e9c3050639 0xab4124493383ca 0x375e6c7894c9bab 0x22b26ecc25b1aa1))) (q (q (w 0x15c0ee8207141e 0x17cc2fb847f167e 0xc1435b860b12b2 0x15ac6e3888b066e) (w 0x1b146a848ad9bb2 0x178c3238b32941f 0x25642ea85f30bee 0xe9c148823d0c16)) (q (w 0x376450788ad0752 0x375c4a886231232 0x210439d895f11d6 0x4ac465812309e6) (w 0x1b2c41a89e309ee 0x371c44583bf0782 0x3572456cd4b129a 0x22b4507c9310672)))))) (q (q (q (q (q (w 0xeec370865a915b 0x8f41ec8c710522 0x257c47585e30bc2 0xa4458e83ba9abb) (w 0x19bc6ae86470c8a 0x302c2f983fb0802 0x1b1c4af88eb0baa 0x24646a5825b0986)) (q (w 0x18744b18d510c46 0x2a6c50743bb915a 0x371c44583bb1292 0x22b61b983b48777) (w 0x64009801d0fb5 0x100466948eb92f2 0x257e36185070a12 0x19d24bcc08b0355))) (q (q (w 0xbd434a4a0f859a 0x2c7637f8b110cde 0x10aa605c4b91ab1 0x2c6a6a5c44f0a5e) (w 0x14743674b1b8d8a 0x154436989ea9aa3 0x357601f82489ab3 0x178c6ebc5e10556)) (q (w 0x29c437c86af1bb3 0x21526edc70d0c86 0x1b4c5164ddd8baa 0x7fc5484ddf8aa2) (w 0xa445888ca89523 0x3b407f872e9953 0x378e2a88b8c9bc3 0x4c00c801d1005)))) (q (q (q (w 0x13246d548039136 0x36ae30e89ae9137 0xd4c1484de58c16 0x1bec37c82b31bcf) (w 0x35060f18d409bd3 0x29fa415c82b0639 0xdfc55f4a7f8276 0xdf43764abf8da6)) (q (w 0xfec242850e9bd7 0x10242d34485814e 0x2e344f18a3f09e6 0x1b2c41b8835107e) (w 0x9e25c6c4b90aa2 0x37b603d823b05f2 0x36ce10e82211b65 0x37be3cf8a091849))) (q (q (w 0x2fe427a8a1f13ad 0x2cb25fcc5850746 0x242a6f8c55906f2 0x12e460d4df38c42) (w 0x328e651815e9beb 0x32da6fbc60f11fd 0x59265bc06d05d6 0x37e63658c5b98b6)) (q (w 0x2fe26fdcd9f02bd 0x7941da4bf98256 0x37fe50489d69bfb 0x237a5f5c26117d5) (w 0x243c19c8e018c46 0x292c27a4e03867a 0x381603681649497 0x8fc703c6431a41))))) (q (q (q (q (w 0x6400e87aa9c13 0x38044874e0b8026 0x38361218baa9c03 0x19d2707c6cb121d) (w 0x11641f04e11890e 0x1b4c2ba87029c27 0x385e2a88a049c2b 0x32d270cc49b0b5d)) (q (w 0x7c40b24cb584ae 0x386e23f8b3e83e3 0x2a1c6d94e1d8be6 0x238a70fce0311c6) (w 0x23fa710ce031b66 0x387442a4e238c0a 0x389e311890e9c4b 0xfa42c18c6b0839))) (q (q (w 0x2064692878d079a 0x188447d864111fe 0x9f4039861b0c1e 0x113c31a890311ce) (w 0x2b0c41786eb0a62 0x1f0411182210da6 0x21443cf837310ae 0x238c70f8db30e76)) (q (w 0x243c1a088df1c06 0x9f670f88370d96 0x9f444183431c1d 0x1e9a13ece1f106e) (w 0x29845e247a787ce 0x195a635ce0311c6 0x237a6d9c45d056a 0x125a70fc61f067e)))) (q (q (q (w 0xcfc70044978a9e 0x243c63588831c03 0x8741108a6c98d7 0x169a536ce0311c6) (w 0x190c4854e298aea 0x1be41e8862111f6 0x20bc54986d109b2 0x3e45e2879f0f4a)) (q (w 0x88c11083431106 0x244c1a088df0972 0x380c4718c6b04fa 0x2f141a188829c57) (w 0x237a716ce0311c6 0x1c346f98e2f8682 0x31ac715827d1226 0x23ec6ed890a98d7))) (q (q (w 0x237c701861b0c42 0x38ae13e89130682 0x2dd2718c6b109d1 0x38ac7074e3385e6) (w 0x18d42ee88fa9c6b 0x13a437f8a71079a 0x88c10e8a790d62 0x244c63588ef06ce)) (q (w 0x243a71bc0e304fa 0x38dc4858e2b0c3a 0x1cec40b831b063e 0x88471a8841106e) (w 0x38d670188e3043a 0xed271bc4770b99 0x298418d4e398746 0x1c4470f890a9c77)))))))) (q (q (q (q (q (q (q (w 0x38ac487827d1226 0x1a9270fce351106 0x88c11084bf0db2 0xeb40998ab49c6b) (w 0x142d68d1f156b 0x15a271ec5750012 0x7bc55a4e3f888a 0x38d471e8e3f0b52)) (q (w 0x1d343a787ff0aea 0xc6c1b881010e92 0x1cec4f18a09147e 0x210441b8835107e) (w 0x387c47b8a6d0d96 0x2400280030442 0x243c635827d043a 0xe70188e31c56))) (q (q (w 0x162ba81ff0b51 0x23fc4f786c51841 0xf8c3d5860b029a 0xe6432e803908b6) (w 0x12dc4eb870309d2 0x38ac48789050d3e 0x31ac47788351412 0x237c6ee8e228013)) (q (w 0xad448586570c3e 0x29e437e871108ba 0x1a9427986d107ce 0x278c41b82230012) (w 0x6b40bc81b3106a 0x38c13e8913040e 0x210439d831b06ce 0x2294110821d0d96)))) (q (q (q (w 0x380c4718a6d01e2 0x38ac4878bf91186 0x5340ee40098006 0x219c042809f0f56) (w 0x242c14882ef0752 0x1bf45328711056a 0x86c368870114f2 0x5ec0bc81b3120a)) (q (w 0x29b40718207035a 0x210439d831b06ce 0x87470188e30d96 0x3772380c56b0442) (w 0x6447f88df07fe 0xf8c3d5860b00e6 0x13a40b1803908b6 0x1c0441784b709de))) (q (q (w 0x1d8c41a8223120a 0x6b40be81790366 0x244c63588ef040e 0xc6c1b380e304fa) (w 0x87436588410e76 0x29b407888a50442 0x2fe44618e0311c6 0x240018e2b121e)) (q (w 0x26c1d481dc89df 0x2243d58291029a 0x13bc0fd8867010a 0x5e40bd80090ad6) (w 0x23dc10381b3035a 0x28fc18d8367000a 0x210441f88a50e76 0x1b2c46180e301e2))))) (q (q (q (q (w 0x86c1108bf914da 0x380c471821d120a 0x26e715890f0006 0x31b4231869f15b9) (w 0x11143fb878d0e03 0x28fc0ff85ad1c7e 0x20fc71a89e31412 0x1b2c0788837106a)) (q (w 0x240c473857514da 0x380c4718c6b04fa 0x26c715890f0006 0x1d3e3628bea8e9b) (w 0x5ec47d88ff0522 0x1844302865d0112 0x111434181b3035a 0x242c1b383af089e))) (q (q (w 0x1fdc6a6831b0f1a 0x1594433873b1052 0x38c420883d114a 0x15fc0f081f303f6) (w 0x1b2c461856b0b06 0x2fe400484ef14da 0x88404d874d11ee 0x239c10e89050436)) (q (w 0x31ac13e89131206 0x243c0018e0311c6 0xc445fe40039c56 0x13e45f98a4a8013) (w 0x3e40ff8bb28137 0x145c28d88f71106 0x380c471800311e6 0x1afc3d287610d9e)))) (q (q (q (w 0xd0446f800311e6 0x2f14429888284fb 0xc47986bf04fa 0x35ba13ece0311c6) (w 0x23dc39d83730aa2 0x1c343898e2d1226 0x9f670188e304fa 0x1eac69a84011bed)) (q (w 0x22945c98d3d0216 0x244c47b86d3157a 0x874110870d0e26 0x23bc28984c30d7e) (w 0x238c00188f304fa 0x9f447786e31c06 0x37cc717800311e6 0x154439c427d9c5e))) (q (q (w 0x13be4828e0a875f 0x389a3a6c27d1c1d 0x27f23d5c8df04fa 0x9f4700483d895e) (w 0x219e01f83e090a7 0x1a74338845309dd 0xfc12482f50d2a 0xe3c58885e30bc2)) (q (w 0x33d453886af0dba 0x380c482821b0c86 0x8841b38e3a9187 0x238c13e890f043a) (w 0x19cc2f848e79c06 0x193c14884ef07f6 0x23fc47386ff0ca2 0x1abc36f86dd0c0e)))))) (q (q (q (q (q (w 0x23cc482821b0d4e 0x86e461890b0006 0x86e10d88e70df5 0x130c27483cd0bb9) (w 0x3e441b88ef102e 0x87453686cb01c6 0x243c00188f30446 0x18d470188e304fa)) (q (w 0x86c47d88e70dfe 0x1a7210dc8531106 0x243a111c6490952 0x29b22eec27d14da) (w 0x220c10d88a501e2 0x238c13e890f10a6 0x1444272421b9c06 0x86c48948178986))) (q (q (w 0x243c5308e208437 0x377210dc21b04fa 0x1b741ec84ef07f6 0x23cc32186fd18d2) (w 0x23fc47d87170006 0x187430586171216 0x1444071831b06ce 0xc4798bc511de)) (q (w 0x1d34420873b063e 0x243c10d862311be 0x238c10e822104fa 0x19745ad421b9c06) (w 0x86c4298882843b 0x238c07c85dc8437 0x86c27242219c06 0x23cc11088ef0986)))) (q (q (q (w 0x38c19f88830006 0x1eac13e890f14da 0x86e6e3888a8007 0x1f42110c3c30ba5) (w 0x130c6b2427d8786 0x174e6c2821a89df 0x86a2eec6bd1a39 0x1afc3b8474d9536)) (q (w 0x1eae35e8d3a8ee3 0x25e23e8c6c71a69 0x18946a548538426 0x222e2ad89d49107) (w 0x2c5a452c0151a1d 0x7bc66748c383f2 0x238e0fd8cb691bf 0x11b2242c6c30909))) (q (q (w 0x1aa42fc446d8b06 0x156c64345f58bea 0x11b6247846c8bf3 0x239e3068619133d) (w 0x23be2a1854f0855 0x3be00180ef1865 0x1bfc63186b10bbd 0x23ce08d838d0df6)) (q (w 0x338a47bc01d1975 0x1bfc35884e9007e 0x46c1c68a7b18c6 0x23fe3118d1091f7) (w 0x1bfc481cdb30365 0x192c17e869c920b 0x243e54683209217 0x6cc00782070319))))) (q (q (q (q (w 0x936281824d0362 0x1bfa489c6dd14f5 0x49c27b497988b2 0x171a4eac3ed0982) (w 0x27e44e949fd8a4e 0xb3467049f982be 0x29b64d18c7494c3 0xe2e325838b0dfd)) (q (w 0x13da54dc12709e9 0x113426a4ab587da 0x11364f28a350ab6 0x269255ec61d1385) (w 0x26ca58bc61d0c2e 0x100c02f4b5b8c16 0x13e2201c2d90ce2 0x185c4c84a2b9456))) (q (q (w 0x2fae71b85c6978b 0x34ba5f9c4a90b91 0x14442714bfd8d3e 0x2aee55d86ca9867) (w 0x33aa635c3770dd9 0xac46f34c7583f6 0x29bc0d581ad05aa 0x1742834a6f83b2)) (q (w 0x15fc381405980b2 0x8340eb4c878db2 0x4ac2c28a4a996f 0x15fc2c18a769977) (w 0xc1c4f04ccf8006 0x12ac252801299d7 0x23a432886f89a1f 0x347635a84e89a23)))) (q (q (q (w 0x34be09581e902c5 0x11162d684450b51 0x34d635f870d0d9d 0x2c525b8c00316e1) (w 0xc4184b158006 0x1c76001871c9063 0x2bd2390c0030e41 0xc3974af58006)) (q (w 0x1f9600187e48e5f 0x2ab2395c0030e55 0xc3ca4aad8006 0x2e0e0018b828f2b) (w 0x1cf2394c0030e51 0xc4a5473d8006 0x1d5600187549297 0x29da64fc003193d))) (q (q (w 0xc1a74a778006 0x323e0018c8e869f 0x30f2140c0030501 0xc6304c3d8006) (w 0x2e001800a98c3 0x20aa698c0031a61 0xc6f0482b8006 0x352e2468a768007)) (q (w 0x2b0a6b2c3a31b45 0x14544c64d6f86e6 0x14844484d85913e 0x223a6c2cd850a26) (w 0x25a26d1c96f0a36 0x2c8a6d9c105021e 0xe8c2be8aa703de 0x378619f88a09b8f))))))) (q (q (q (q (q (q (w 0x38fc6f3c79b0ff5 0x6fc023872e9be7 0x3ec0c880eb037a 0x6f402381be9bef) (w 0x3b400181751c03 0x1db43fb8df71c7e 0x1114233842b0f1a 0x1ddc31385a90b5a)) (q (w 0x5d63da8a3f0f5a 0x1ec454b86cb12ce 0x274438481ef076a 0x15f438386db14fa) (w 0x368a3b6cdc70746 0x25226d1c6c91b0a 0x37442e9894d1726 0x1ebc0ba89e3146a))) (q (q (w 0x38c3b683b50f5a 0x29f438386db1b8e 0xe8c38481ef13a2 0x3e459141758afa) (w 0x371e2ea8a028edb 0x217a6e8c6770d2d 0xe8c0ba8c9b9936 0x190c38d417583de)) (q (w 0xdc0c681b09bef 0x1a5a0c6c00f0076 0x1df2701c2af0546 0xaf2705c2390e56) (w 0x1cac3f28aad0ece 0x15b42a18cd0857b 0x4c00c880e8ecf 0x10aa707c997003a)))) (q (q (q (w 0x7e46634e1f8e5e 0x1b1c0a58508998f 0x71c0d94e218996 0x1acc37c41c78362) (w 0xad415981b29c47 0x2de61138b78856b 0x5143d14e278bea 0x1e343fb85628f47)) (q (w 0xc740168e0a8fef 0xfa42794e2b8636 0x1c843a84e2d8b06 0x38be09589f88ea3) (w 0xa2c1c84e3583d2 0x10042fb4e378506 0x2e2a71ec6c304ba 0x171271fc5730ada))) (q (q (w 0xdc46aa4e4188aa 0x390e1e78e1e9aab 0x39162c2812b09e9 0x2cfa723c6c51b8d) (w 0x1b145014e4980a2 0x392e1f385f49407 0x39362f9805d0be1 0x29b26bcc4011af1)) (q (w 0x10f421c84330bfe 0x10f636989f08867 0x1d8c0b04e4f9412 0x394e30489b69ca3) (w 0x24a272ac63b14ed 0xf9c5df4e578c06 0x1b142fd8e59866e 0x397601e83e09cb7))))) (q (q (q (q (w 0x397e2f18d5d0bc1 0x3986318862d050e 0x265c38984af0d25 0x18c4316862f0bba) (w 0x26ec31189289cc7 0xa1c18083031cc6 0x18bc5014287851a 0x145c59f428d8c62)) (q (w 0x30ce2618c329407 0xeda731c4c31a79 0xa1a732c3a303d2 0x9cc2f14287851a) (w 0x26b421986310c5a 0xdbc3ca4273850e 0x275c4e3443386d2 0x26ea733c9e31412))) (q (q (w 0x26b2139c2730682 0x9cc49482870c1e 0xa1e1bb8a7684e7 0x39a61cc8123066d) (w 0x2e0a735c1ff076d 0x4ac4ed4e6d8ef6 0x39c6182831a9cdf 0x33ee2858cfb02dd)) (q (w 0x26b26c0c05d1b01 0x1742034e738c16 0x24a430489ac9ceb 0x265c50186ce9cef) (w 0x39dc2ee82630be2 0xd0436086310872 0x18bc1398695136e 0x1a5472944398c5a)))) (q (q (q (w 0x24a4316862f04e6 0x10e42f989ad0682 0x9ce360862f0c62 0x265c3898613136d) (w 0x26b41a08e568873 0x18b631786310bba 0x3982317c5451629 0x18c64d1833d0682)) (q (w 0x18c413984390c5a 0x10e6116832084e7 0x2aaa316c4991c51 0x32941dc463181f2) (w 0x268e119831a932f 0xeca393c7271649 0x101a4d6c43d14ba 0xf4426c49b780ae))) (q (q (w 0x38a6183831a964b 0x394e2bc86650e05 0x395e07c83d11555 0x39862c885110b89) (w 0x32861e885491941 0x128273bc7291031 0xe6445644a18fba 0xc4c0a387328fbb)) (q (w 0x188c4dd4733898e 0x1e62494c92904e6 0xbc403580650e42 0x320e1ce8c829cf3) (w 0x1cba73dc4c10fc9 0x2cfa73ec127025a 0x1b4c5da4e7f80b6 0x3a0e1e68a9c9d03)))))) (q (q (q (q (q (w 0x2ef2456c1ff1159 0x153c2d74bbd8ab2 0xe841ce8aac9d0b 0x113625c844c9d0f) (w 0x2d2a744c03509d5 0x1d453f4e8b8232 0x3a3614a831a94ff 0x1d92747c46714ed)) (q (w 0x9e2748cd550d46 0xa347394e93849e 0x9ce49482731376 0xa36031812d02c1) (w 0x291a494c72b1d0d 0x160c27989bb88d6 0x1e6c3fd85669ce7 0x11a623489ba8ff7))) (q (q (w 0x1c0a4ddc63f0dd5 0x58274ac6fd0da2 0x12e426c84f7081a 0x18943158cec9d2f) (w 0x94e39582529d33 0xefc73e83e90855 0xdbc11a83209d37 0x26ee1bb89ba9d3b)) (q (w 0x3a7e1e983e91c3d 0x23ba750c6b7066d 0x98c2fb4ea38e5e 0x3a9e19d88a09d4b) (w 0x20be3158629105d 0x3aa6117836f0641 0x10aa1d2c6db0749 0x198c3844eab8db2)))) (q (q (q (w 0x3abe04c805e9d5b 0x1b6e36d834d0e0d 0x2e2a110c79d0441 0x17a2758c55b0a92) (w 0xdb47144eb38c86 0xe6c1cf8b829c53 0x25e16180969d6b 0x29c41b384391855)) (q (w 0xfbc74f4eb78c86 0x82c4514e9f879e 0x375601b8dd49d73 0xdee117837b0641) (w 0x250a75dc3090e5d 0x178275ec9390e22 0x19441244ebf8d5e 0x24f450b8d249d83))) (q (q (w 0x9cc1484a179276 0x2c1e1398b068523 0xe0a588c2731621 0x9cc57d438384e6) (w 0x27be13989ee95f7 0x2bf259ac2731669 0x9cc0094afd84e6 0xaa613982a88027)) (q (w 0x7200cc2730031 0x9cc657401d84e6 0x32f61398cbc995f 0x2c726f4c2731bd1) (w 0x9cc6544b1d84e6 0x343e1398d0e9953 0x23da537c27314dd 0x9cc71348f784e6))))) (q (q (q (q (w 0x9ce1398b789c4f 0x1d4610d80cb0ea1 0x2fd25bcc0131025 0x98417b8ec38cde) (w 0x3b1e325871a9d8b 0x1ff2764c01d0fe5 0x3b2e009801d0032 0x2de600e801916f1)) (q (w 0x3b3611e86470bc5 0x3b3e11e86470bd1 0x3b46009801d0fad 0x3b4e44080f91191) (w 0x13da76ac3730ddd 0x1a8418d4ed7808a 0x4c00c8ec89db3 0xda41b78aac9d93))) (q (q (w 0x3b761bc88a89db7 0x3b7e44980f91271 0x13da770ced90dd9 0x3e44a14ee387de) (w 0x3f44444ee5913a 0x225259dcb3b10fe 0x22a2773c93b01f2 0x3ae445a4ee99d22)) (q (w 0x8244314a95952a 0x83c4324eb98406 0x1bfa75cceb91146 0xdbc53b4eeb9622) (w 0x2a0654088a89ddb 0x2f2777c23f1b51 0x6cc0e58b1105e6 0xa42778c0850356)))) (q (q (q (w 0x3502779c2f505f6 0x5ec1484d418256 0x2c440d981ad0112 0x3bde0988ee29deb) (w 0x3be61d483a70521 0x1bf277dc0ff0ea1 0xaac37f4efd856a 0x29be0bc8a6e9dff)) (q (w 0xc6a29ac6d50a69 0x3b4211ac36f046a 0xdbc7054ed18032 0x300c1484e0b805e) (w 0x118c2154c039622 0x16b461a84451cfa 0xefc2ba815901ee 0x3c0e06a88129e03))) (q (q (w 0x390a537c13714dd 0x5344074e4387a6 0x3dc3974f05828e 0x198c3824f0781d2) (w 0x29be00d8a6e9e13 0x1b146ee8b331b8d 0x16342c98b789b8f 0x3c3634385f49e17)) (q (w 0x1722787c29f0635 0xa42788c7110946 0xeca5a9cef916a6 0x2c4477e4f13989e) (w 0x1adc19b83a91df2 0xea46a44efd8d5e 0x352642a85f31666 0x3b407f87e51d61)))))))))) (q (q (w 0x3afa78ac4d909aa 0x13ca78bccf50c86 0x51c4b44e9b9d36 0x38742fb4f19829a) (w 0x3c6e59985f29c3b 0x3c7645f80f3113d 0x28fc4e98f0109e5 0x306a780c4b90fde)) (q (w 0x112c3fd4f1f8256 0x35142a98a368ff7 0xde45a74a378972 0x20c26d4b4f8da6) (w 0x41c55d07aa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1585320401323089945),(4,9224227824150619873437),(5,207993875794555024665588318212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,515044718053547161499015979150),(37,84929621543246900267909127),(42,113260906021007),(44,999917878961823879),(63,756695457309204614),(65,2048733844561317598386226358026257),(72,8191075032088661450767),(75,9961593115210722435078),(77,7748727293939270622022410609287190),(102,10404224882845128286229),(105,12544200348019135275027),(119,14942159953224739758086),(129,10330559509787811454981),(139,6198795141428650868776),(142,959366236432547868),(174,15532302638996890222600),(185,1121523314164293729),(186,53330340913183),(193,999901932284960910),(198,65893393982529255817584773),(202,240186060246653767126660317196),(212,6383316631413488566420),(227,8228094621026117386380),(228,8227964015537009361036),(230,4612122917624860639254),(248,10330307299411780313096),(269,548888),(270,1085497264380436561),(271,1324114368627269638),(272,262474119626695511910847709250),(273,9445872508951267483824),(282,1387164214124494893),(284,10773348923201055662084),(292,810742502202318980),(293,15790975927630359339028),(294,37887561961829607508515083702670434452),(295,1026919682631049348),(297,19949416080169151068422148),(306,1035923583082487942),(308,4868332964280174423327107244474504),(309,208915598770268),(313,1040433780048076967),(318,224307217989731),(320,307041168527758110209454997532),(323,2535563670948496279326199804018734),(326,10330568516986596392967),(328,102266259734690),(340,9445872479810987868322),(346,1067448230181314708),(350,1753254225954763819422961832527388271059811970501207703556),(389,11953940565911115702276),(391,968373436358566035),(396,77380440041887594685456518),(419,84120693014568),(423,32038858743756181790359570),(429,1445708812874547232),(432,1108009767241474203),(433,14966907031),(445,11363433064927097757716),(448,1585320401255530525),(449,851279847053607069),(452,4612172457768705720352),(453,1153060609002479789),(458,138551150149788),(459,116559507660884),(466,210013029621791),(471,4612122914324513988628),(477,991299),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(491,12027736550504854511622),(496,116561924366468),(497,125358017388676),(498,125358554259588),(508,13503521126143398363182),(513,4888652519339961606468618897391751),(514,1135011022027194523),(515,126457663250566),(523,10330541510782464761876),(533,15053020595190753755202),(535,923326993851793540),(537,1842030525804879918),(538,932334193106534532),(540,1387199398966370324),(541,986377388634980484),(542,1720443784716410942),(543,119860593524899),(546,1585320401457225760),(550,15385147574503235821645),(552,129661279064764051601522700),(564,210015110160455),(566,227056735150159),(569,128452427041132916653998094),(578,571993285661066193087746924678),(587,12987016787981436035104),(592,2271892347914856037619194541916176),(615,981902380739747986),(631,1121518367436087446),(637,1031448573777313925),(640,549702808392734963764938588302),(641,125355601207437),(643,999917878962077846),(646,11363464594523139842073),(666,126035128804232467466305562),(696,12986944727088862855199),(701,12986944721041146249247),(725,29319919527919614859722784),(741,77379554490087314904318097),(744,15385134053259932745778),(745,186922681524277),(747,15436906723),(749,10330361346455935041553),(750,1121527164602957921),(751,8744788132365077880980),(758,4612122917624860950560),(762,130857387475110),(764,14021056788617746849869),(790,1585329197751697495),(791,2535576054278599099717986134999084),(792,15384967400829514850329),(793,138555311210682),(800,13429734148748914294828),(810,1135039063399366828),(811,1080994217999302828),(812,1135039063399170220),(813,1126035161941188755),(821,563017029335293981),(826,131957436039342),(827,131407076245678),(839,2810165),(850,1878068121400131634),(854,130857387319462),(875,208915598639163),(877,210013029638203),(881,140754200223957),(896,945892588104166460805685567520),(910,1751936540138848260),(911,1540340480477945938),(912,1769950938648330244),(913,9335160511064878760114),(914,138555176222833),(915,34155733486812333420478472),(916,1751958533056086060),(917,1823994134176776196),(918,1531279404817883156),(919,1842008532686258180),(920,7748447747163028619411),(921,117108659953811),(922,6936696435076882399379),(923,117658348167263),(924,4612100396326377136148),(925,3547445),(926,1769972931565568044),(927,959354142341644435),(930,3481873),(931,3547409),(933,972894631594729629),(934,66526158282805),(935,130857387729071),(936,1106912743459423043588),(937,3252503),(938,25994340227052891329839108),(939,10293760624173689438274),(942,138553767297148),(944,3514649),(945,3547417),(946,12544222866021097578525),(947,29319808824936074953621524),(949,3318043),(950,25691961333321128002977817),(951,3416349),(952,9187491976835109216406),(953,3514653),(954,3547421),(955,3383583),(956,3547423),(957,3252517),(960,3350823),(961,594278926303732231058777817224),(962,125356405588009),(964,3547433),(965,1135025313731870844),(966,14352044320389790793794),(967,15385147558008749203476),(968,14499618272979467206722),(969,8080520668986331078804),(970,1842030525603495980),(973,14794766178158820032578),(974,14942340130748496445506),(976,963862685744357416),(977,999917878962200729),(979,1540340484101824594),(980,9150589481488032718968),(981,9224493560170953719986),(987,3547457),(988,3219805),(993,3449161),(994,3481929),(995,3514697),(997,53198824209243672341971077),(998,124826092304153396034289690),(999,1441184868859117585),(1000,972895731307823239),(1001,3318109),(1002,80273342496875),(1003,756685010740740136),(1004,1026900988382969956),(1005,954843394345042004),(1006,1441256892508053536),(1008,1265562078530797588),(1009,1711436586065559605),(1010,1787965337157812228),(1012,711647913545441310),(1014,563003285574426694),(1015,3514711),(1017,1134987379439861884),(1018,1080944183911415920),(1019,2150173130585465956269840052797468),(1020,963850593599782998),(1021,2515281263158786803703399991230492),(1022,1035908187637710950),(1025,981897982155882520),(1030,125358554021972),(1031,1008886589873487968),(1033,810728206269186100),(1034,9445872508950864920789),(1035,123709488275604),(1041,14610325770565971460142),(1042,67076719509535),(1044,3481969),(1045,51177427936563469212387987540404125700),(1047,227056332455986),(1048,51177427936563469212387987541813526534),(1049,1117012568181407864),(1052,3121529),(1053,3449113),(1054,633898146196754211053176610961),(1057,887298197302730884),(1058,1116976830361927800),(1060,1153058410315030681),(1061,127008761233574),(1065,8301958157414907936913),(1066,127008761233577),(1075,116561924366501),(1089,15053034108739421585474),(1093,1878069770868924493),(1094,633901773564567408247613759644),(1101,1139534415481462938),(1106,9187514495383337353363),(1110,11806479210458009477145),(1111,9445818464106740195533),(1121,563017030140674077),(1135,60479649480735),(1137,279245718563225617),(1139,126459139006505),(1140,9445872513900076630220),(1141,981901280825409620),(1142,77380587588826833606058132),(1143,123314344747336099095494722),(1145,9445872502353392214173),(1147,981897982156251301),(1149,9445872501803636400285),(1151,15436415097),(1153,72544293960492768682025108),(1154,633901773527669405504108732564),(1156,66524480274463),(1157,9445872508950126370961),(1159,1535760461839237140),(1161,1153060607526084765),(1165,7859069664260307075112),(1172,32038969473756369778688004),(1177,66524010504221),(1184,8302039248048467902494),(1189,119998505593084561080893444),(1191,1080989266975072308),(1193,125354929758238),(1195,125358553636948),(1197,131956831363173),(1199,69823657410009289765077124),(1200,98966516506685),(1202,9445818456959444779215),(1204,1116972980930379896),(1206,125356406153268),(1212,1153060606586691772),(1220,981902380337037398),(1227,2213825479221123907592),(1233,11363649245956354228265),(1238,4612194981814290841648),(1243,126457663250575),(1245,1711436586065633325),(1247,125354794885148),(1251,1540287703718486098),(1252,12618036870511105556559),(1253,139105000063037),(1254,2892057),(1255,29319919527889374464344072),(1256,210015110283326),(1257,1540282755446382614),(1258,1540287703248216083),(1259,210013029818430),(1260,1265563178176659478),(1261,28412966809682178847457288),(1262,116559507759188),(1263,12618009843414641926169),(1264,11363577188362316300313),(1265,3383639),(1266,3416445),(1267,37782916796576829731733536),(1268,96723511387634439306051616),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,68009604521225754697244822),(1272,1720442135448969278),(1273,138553766936697),(1274,837758051981418645),(1275,65892360838755939798630540),(1276,28412966877236173258014740),(1277,1265563178176757782),(1278,633900261816965557705730424984),(1279,1540282755446104086),(1280,56825343386650579300499484),(1281,9187491977934352736390),(1282,1531274456680013844),(1283,125909249663140),(1284,3383679),(1285,3137917),(1286,563000536795152415),(1287,131957436039345),(1288,1387154318519672857),(1289,119858781192347),(1290,194071185047614),(1291,59244006547491298290204724),(1292,8744711522236567945300),(1293,140754468921580),(1294,210014103650355),(1295,3137657),(1296,1013427028241064089),(1297,227799103071384259407772860436),(1298,209460992016416),(1299,2271904730338006202848682145497134),(1300,8006643616846426308648),(1301,1589822351347335190),(1302,4501501003276764282912),(1303,1724931989905735712),(1304,176479804309566),(1305,3121461),(1306,3416405),(1307,436896998315237396),(1308,1139543212245663940),(1309,3448953),(1310,1535780805556273184),(1311,3514721),(1312,2892097),(1313,1445708813008764960),(1314,2629941),(1315,210015110414430),(1316,3449173),(1317,14094852763866106617878),(1318,14094852763866106617926),(1319,29319845709414273399390228),(1320,2891897),(1321,210022760923198),(1322,2892085),(1323,210015110414398),(1324,228702445502496),(1325,3579091732649117876256),(1326,3137857),(1327,3407993),(1328,131957436063921),(1329,66524480405536),(1330,66524614623264),(1331,562997785398607903),(1332,57429843203460139597349006),(1333,18740564052032768300023828),(1334,1026940575633997924),(1335,67101286662874168936267923),(1336,1153060609002873020),(1337,29319919505398867809583136),(1338,544988887534665760),(1339,262470492037476332793191841836),(1340,140754468945981),(1341,1153060609606459549),(1342,210013231210558),(1343,65287861030954679141539975),(1344,6198831172421740118044),(1345,98966314582056),(1346,10268082216),(1347,3416373),(1348,10268532776),(1349,1153060609002676412),(1350,2793781),(1351,495447640218402848),(1352,86871619936289),(1353,3514709),(1354,725163659088871452),(1355,3449209),(1356,1585329197751697433),(1357,12617996332616565071891),(1358,544983389372448788),(1359,68010047053911997807755400),(1360,8302007728899599098006),(1361,123314603042287727034376258),(1362,9445872508952140095696),(1363,210013029646387),(1364,1139532766213980314),(1365,15384967400829514850324),(1366,1819512527466643500),(1367,1126021967331434643),(1368,11843233067774922489876),(1369,9445872508950126370985),(1370,1540287703248683030),(1371,703187724824897537175839735820),(1372,1531279404817883218),(1373,563017031751532604),(1374,138554572243065),(1375,1711436584387518493),(1376,136903425425432),(1377,208915598639164),(1378,208915598770236),(1379,8302007728900203405472),(1380,711647909250408478),(1381,1544788004810915872),(1382,16710533144),(1383,226503556562976),(1384,92368640614409),(1385,563000535117430816),(1386,1008928926440472731),(1387,554661822473859659052858130574),(1388,9076816018191502762162),(1389,4612122896731656716317),(1390,1540284404713799750),(1391,1387154318989631508),(1392,1126035161941164199),(1393,2271904730338006202848682145497151),(1394,972895731307806868),(1395,210564866080828),(1396,3449175),(1397,29319919505397767626555414),(1398,131951596216344),(1399,3137879),(1400,92369178206232),(1401,175928370397215),(1402,262468981064678267941168398340),(1403,12544240884268098887705),(1404,3121495),(1405,9298240002969432588484),(1406,1139514621721690274),(1407,1441220603456757785),(1408,210014908899359),(1409,1589839396126556220),(1410,37783433305410893599178784),(1411,76171182104325592368906373),(1412,136905305030680),(1413,9224371956382669463709),(1414,1026904285507821592),(1415,1139536614974398628),(1416,1139514621251829917),(1417,4501442454832206561312),(1418,33551491928950896100589612),(1419,16107995257),(1420,77380440041893642536386712),(1421,1126026915603955899),(1422,633901773564598946088650817693),(1423,1108009767845683387),(1424,77380439974339648125829272),(1425,2287666510258040471572),(1426,1531279404348096532),(1427,1387199398496583700),(1428,125354526449688),(1429,72845455256526777146785932),(1430,37783433305411993916112928),(1431,67102393467518591576490129),(1432,1153054011731607725),(1433,131957435981998),(1434,77380550699847784177729740),(1435,4612235516959716245536),(1436,4612235516959112167456),(1437,810733705034899477),(1438,117659019386966),(1439,117661570228358),(1440,131955758006358),(1441,118761685950612),(1442,98967321714740),(1443,1711436586065731629),(1444,14020088513050473570349),(1445,1031443076219043973),(1446,1950076232515354632),(1447,562996688168656916),(1448,4612235505416387600413),(1449,549697972062271710891632468118),(1450,9261373529272213880982),(1451,1873515038850056200),(1452,125356406538292),(1453,138553901154425),(1454,12544348967910376710169),(1455,563000536660877332),(1456,563000536660877337),(1457,563003285439946777),(1458,75868175800576053846638739),(1459,136900472373288),(1460,9076816018191838306482),(1461,131956697530468),(1462,16107995304),(1463,125358687567913),(1464,945823066384076886365602168876),(1465,1085498366040080493),(1466,62870636662092569238446216),(1467,756690501184462857),(1468,981897982156111924),(1469,131953475354665),(1470,131953476304948),(1471,210022761488506),(1472,54407860551667615931891737),(1473,1783483730447679532),(1474,37783433354950489835978772),(1475,131956697530480),(1476,16107995177),(1477,14610298737421724516418),(1478,37783396411923846161670204),(1479,8855193813449732988937),(1480,154485544845344),(1481,136903627808916),(1482,1130506872711053460),(1483,1261083214357930004),(1484,2531609),(1485,138553766936617),(1486,15384967400829044949012),(1487,11363577184513824161817),(1488,1445673074249875464),(1489,125356406087732),(1490,6936696433976766767237),(1491,1265564827779727392),(1492,29319845686869884097691656),(1493,1139536614974136484),(1494,1531332180906229780),(1495,1265558230038773780),(1496,138549740404849),(1497,1261030437799796756),(1498,1720442135448969310),(1499,105015038812318),(1500,1540284404713824326),(1501,1585320401457291293),(1502,12987070831177568067609),(1503,1540314091997552710),(1504,27808430166941764950343700),(1505,68727597662268),(1506,125359358943328),(1507,3579060201952221798408),(1508,1067457028019355804),(1509,12819210398),(1510,2629913),(1511,1261030437799796758),(1512,1585329197751713824),(1513,1855545175393943584),(1514,1261025489527668741),(1515,10330415389651463372805),(1516,1121523316177813670),(1517,963857191877664901),(1518,74357239914028594649227462),(1519,9076811514592278274246),(1520,118761685827731),(1521,1117010915222388856),(1522,27808430103891370167140360),(1523,6936754985170774499476),(1524,10330320812410021150725),(1525,1153045214162182304),(1526,77380144799408473029337248),(1527,9445746396066469306528),(1528,14020088513050473963580),(1529,9445818456959444689056),(1530,8781442908838572581009),(1531,1108012517094113351),(1532,66526292205593),(1533,936861431831044165),(1534,1720437186371412047),(1535,9076811516241478590614),(1536,1108012517093662791),(1537,626450254497965287935378170004),(1538,1108012517093875847),(1539,1031448570488758405),(1540,77380587521266241387331744),(1541,544983389372465174),(1542,131956697145385),(1543,67102393539577835217404049),(1544,9076816013242291151026),(1545,72846082459336082153635976),(1546,139104060145787),(1547,1724930340168548374),(1548,549486988798189590),(1549,562997787680301078),(1550,1080961229026295973),(1551,1117019159479066665),(1552,1108016365720871110),(1553,562997787881807901),(1554,210015110225951),(1555,66523674968095),(1556,1130533264211607716),(1557,9445872506202756776100),(1558,1441214007192395808),(1559,1139531116677685405),(1560,1531277205727518788),(1561,123709488275652),(1562,1585320401255964704),(1563,10330559504839942021139),(1564,140754468438203),(1565,435807185773826451725500874887),(1566,983009019136208714960300400665),(1567,12987070831176964505632),(1568,208924121587772),(1569,1711436585461653564),(1570,68916630976868551216070813),(1571,208915598762076),(1572,7969961827575153287318),(1573,229256563884124),(1574,9150553421901131186296),(1575,210014908588079),(1576,210013029539887),(1577,1261089811427696648),(1578,103366241058964),(1579,945896811228035281817214500910),(1580,14020966716625668907040),(1581,1697874653382606856),(1582,9076838520244573429910),(1583,119687567288490562035482690),(1584,168797668150216573936684183442075429158916),(1585,9445872479811256221844),(1586,25636462686),(1587,25636356155),(1588,118211795779732),(1589,1711436586065559597),(1590,14094897806459651350560),(1591,175930249535520),(1592,108312969494662),(1593,1441220604194979871),(1594,1441184869127495697),(1595,7708216907519667890909368912805932),(1596,118211795386437),(1597,1391629878721429524),(1598,210019539697758),(1599,9076766462650535428255),(1600,1441178272192004127),(1601,25636487227),(1602,72845418376549429549342860),(1603,210014103625815),(1604,2271899778577775274351287710793772),(1605,15053047628335000698926),(1606,1589788262325731336),(1607,1819512527466668073),(1608,1108018014988288175),(1609,238052656504864),(1610,136354743648297),(1611,15302303785),(1612,74961592143371466978656376),(1613,210560637960224),(1614,549490835746947104),(1615,7748142940296344128765738736795692),(1616,1531292599561445461),(1617,2287666498711490576404),(1618,1445673074249859080),(1619,15975263196342934249477),(1620,9335115446478148223133),(1621,9335183041156771053688),(1622,210022760923230),(1623,633901773749088904825829556386),(1624,1117019159478968361),(1625,1139547611097391317),(1626,9076883578782177681577),(1627,68010268423848631332905102),(1628,4612122919274463854624),(1629,14094852763865636397081),(1630,1026940575633998021),(1631,14942340134597927993410),(1632,14610298741271156064322),(1633,227057339318334),(1634,12987070831177568526368),(1635,1585335794821480477),(1636,29319919473846178935898120),(1637,74357461301979076122427542),(1638,1080990361252044841),(1639,262472003526792244406432153644),(1640,29319919527918515347783700),(1641,968389929234120836),(1642,7564011834922329342097),(1643,62870636662092569238446220),(1644,72845455265533977341075596),(1645,53198639737299335484866695),(1646,495447639278747679),(1647,68916557090809215412502669),(1648,131957436063918),(1649,130307430326404),(1650,1477290084553752584),(1651,792726454291169289),(1652,7674638256168252850309),(1653,11363577188362718978073),(1654,1711436586065690677),(1655,1585320401456799761),(1656,6198822165229935296552),(1657,1139548160853377249),(1658,1153060609606951141),(1659,50780751195580227617062952),(1660,117661771554950),(1661,40878426359450087458638480498427609236),(1662,9076811512392851906713),(1663,1860038328989663254),(1664,29319919527919614859411478),(1665,1540298698834763798),(1666,9076798002144061571225),(1667,1080989266169765928),(1668,37782510954696409440813088),(1669,131404995559591),(1670,609136020532996765652402487430),(1671,1013429776952729733),(1672,9445872513900076433581),(1673,1008898681883779112),(1674,120410819035284),(1675,1085493419445756077),(1676,131952670613544),(1677,6198813158030546354216),(1678,124808865546388),(1679,1585320400987488287),(1680,129757876101284),(1681,563006584780415061),(1682,129757876101316),(1683,756692158707171368),(1684,9076770979996407218326),(1685,1121523316177813639),(1686,1121527164602982497),(1687,1261055726500126728),(1688,56826646987983072070380302455355416580),(1689,1035925232349929606),(1690,1139547611097399511),(1691,57128128270896396512624776),(1692,68727597809726),(1693,9224480049372071608498),(1694,118761551708293),(1695,27808430103891370167156756),(1696,10330568523584068886553),(1697,12544222866020157857817),(1699,25692699239116721896177684),(1700,40878629220687650142463296329965887638),(1701,2150175605558518084890695901233196),(1702,9335137992517187010705),(1703,68009715161149554038136982),(1704,1153058410315129045),(1705,67103094659984316997820566),(1706,1387155418031472669),(1707,3506297),(1708,4612172460519766794272),(1709,8523368657784919343254),(1710,887308094182588581),(1711,8449626707038980866180),(1712,1031441426750275717),(1713,9076770979996205965462),(1714,175925887229977),(1715,36875853429412795251048468),(1716,9445818463005617553553),(1717,140754200355032),(1718,1121520016569286804),(1719,208915598639157),(1720,1585320401457348639),(1721,9076798002144061571207),(1722,8191327264457945718919),(1723,1121518367436087431),(1724,74357461301979076927676551),(1725,136905372737751),(1726,1139543212245663908),(1727,8449626715836684468356),(1728,9076770979996205637767),(1729,9445746397715736289437),(1730,977398225181523992),(1731,1062975421308969141),(1732,9445854485756061065364),(1733,1139543212782297220),(1734,1261025489527685137),(1735,188022998622275),(1736,74357129229057803783684231),(1737,972894631594533017),(1738,118211795460249),(1739,12986944728738600050713),(1740,1130525566757953671),(1741,1441185969645789209),(1742,1040457422433755271),(1743,2302073),(1744,544953148775776264),(1745,1121515609998917656),(1746,9445818463005818888367),(1747,118761551200403),(1748,127008962543780),(1749,131956831363174),(1750,9445872495206566863053),(1751,1139547611433017560),(1752,68725181423645),(1753,9150292209824074612856),(1754,4058720597062372016160),(1755,1121514519010713753),(1756,72845344589573134576918664),(1757,129757741613093),(1758,9445818463005751771311),(1759,1441205211233746973),(1760,609136020754362200886062203014),(1761,9076798003793396162710),(1762,8449559153044570308740),(1763,1080990919531282601),(1764,1540278906820018207),(1765,1139543212245655740),(1766,968378385436033174),(1767,1008928925903593630),(1768,72846488530926476014780590),(1769,1387207095547764756),(1770,98967322140813),(1771,71335072983966311997833381),(1772,8707894651363075195048),(1773,9335174030110768922792),(1774,127008962560169),(1775,4612181467719021535264),(1776,138549807513624),(1777,15385147560759206117436),(1778,16108011641),(1779,12876304794493026664514),(1780,9445872513896787853474),(1781,14020088513049064284205),(1782,779215655408902277),(1783,169882935812127),(1784,4612235510914549547037),(1785,20605184100368234344513846969725632540),(1786,562997787881627670),(1787,9482766000947782787296),(1788,544953148775759880),(1789,544953148775776276),(1790,1441185969645805597),(1791,227055460048958),(1792,86441664369572614550798343),(1793,1085498366040055973),(1794,10330361346455935025169),(1795,1139543212379906212),(1796,9335137995816191828137),(1797,2028411816040115190003808122060806),(1798,1139536614974202029),(1799,1008926177124515936),(1800,131957435777167),(1801,130306356584580),(1802,1720443784515035223),(1803,12544348973408069525524),(1804,1585320401322639377),(1805,131406002446470),(1806,9076838540038198575238),(1807,262470492037476332790507159556),(1808,122060287959187),(1809,140754468831411),(1810,74357461319992922929938566),(1811,8781690619463803961513),(1812,1387177408666705956),(1813,51177306242105847302383458256748167174),(1814,188022327492687),(1815,28412966877236173660692500),(1816,138003005079700),(1817,62870599741582824055120008),(1818,3468379745756301697044),(1819,103915929854108),(1820,175925887238175),(1821,544968543817842724),(1822,1040455773166313607),(1823,119687567288493311217205314),(1824,8744770122914773704864),(1825,262470492295739758674184388614),(1826,1540278906819698713),(1827,130857387729065),(1828,117661570228361),(1829,130857387212871),(1830,1108016365720846471),(1831,1860055373164896318),(1832,1950072384023330824),(1833,1720442134777831503),(1834,20771479616327491572077834781940203566),(1835,15385039467769401614361),(1836,846825343151766330858523050071),(1837,6937173413731375992848760355668055),(1838,116561924366485),(1839,8707894651362471149736),(1840,8302003224201131196575),(1841,118761685950597),(1842,175925081923609),(1843,1860043277261791294),(1844,1107983376008601623),(1845,1441205211233648665),(1846,1319612968828518444),(1847,28412966809682179250135048),(1848,1387207095547764772),(1849,14094852772111974023247),(1850,126457663250599),(1851,1643872141999194156),(1852,18610530701354691351287750754771795977),(1853,14647106653327127003140),(1854,15089828501747556081668),(1855,117661570228375),(1856,1720443784716410974),(1857,887275652884635668),(1858,12986944723789992796192),(1859,222108462866476),(1860,972894627433619589),(1861,1031443076219117701),(1862,11363464594523140005933),(1863,2251609936497483573855380341899308),(1864,12545173132139743846429),(1865,564555066070044689668406050948),(1866,14094452012774811615326),(1867,846853755896435892686703214612),(1868,208915598762037),(1869,56826646987983072070398316851113418756),(1870,1387164214124453908),(1871,262470492369558261266127536146),(1872,1108010315654938774),(1873,2150175606465360032561454028734468),(1874,1108012517094375559),(1875,138550612819992),(1876,1387137825308483604),(1877,15053097165180512075842),(1878,1720437186371239983),(1879,59847953106111429574983815),(1880,119688268305299409180672066),(1881,1139543212245418148),(1882,1783483730783207455),(1883,762648444787387580319506276372),(1884,725163654659670032),(1885,15089733919010300411908),(1886,9482765963555997745204),(1887,138004548853956),(1888,76473302878739515617616004),(1889,72846303820273214414905489),(1890,1085494515534651537),(1891,9482766000947782746285),(1892,1135026966690889852),(1893,1035947774888738918),(1894,1085493419445690537),(1895,1085493417432424617),(1896,981897982156013608),(1897,6641539518845151330325),(1898,1711436585126035509),(1899,12617964804666367746055),(1900,1387176309222187044),(1901,1819512527668027438),(1902,756690507694317608),(1903,8264952076524132671509),(1904,114859316620739711664037924),(1905,1540278906819624967),(1906,8855247886883912065045),(1907,8412526029114077519893),(1908,841892320200977537018154623016),(1909,9445872506199065510045),(1910,2150158270771006118243477641142318),(1911,1040457421158785193),(1912,344393838551547226037486413458092099436677),(1913,1085469776657326242),(1914,626450254129021398712042291345),(1915,1540278906819698695),(1916,105014904504479),(1917,25691629156803867679301638),(1918,42041825401535417026049584464120692884),(1919,1153060608666869925),(1920,1062184593820167800035664404501),(1921,6641507992001781465140),(1922,1008893737839919200),(1923,15089819494548301324294),(1924,1720442135448633391),(1925,8302039248048468779060),(1926,8892398123647311069350),(1927,11363685274753373192237),(1928,9335137992517187395744),(1929,14094753691269226528815),(1930,56494725384528362084999568864028565510),(1931,1153060609002873028),(1932,1116980128896811128),(1933,74357793383910846921818278),(1934,9150287705672744869909),(1935,562997787680301081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2617527,get4 s2617527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2617527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bea1eace4309b1 0x8f45d544db8e1e 0x3c86037887a9a8b 0x20ca791c66f0be5) (w 0x3862792c4a50956 0x12bc2e64e198402 0x164c4194f278e22 0x3cae30089b09e53)) (q (w 0x30ea796c5931e21 0x1c4467a4c3b80ee 0x3cc632882909e5f 0x234a799c4310b39) (w 0x178a09bc7d9026e 0x1f9471f4f359c26 0x20b63db882c9e6f 0x3ce6382865d0be5))) (q (q (w 0xf8279dc607133d 0x39443f84f3d961e 0x178c01e8e129ca3 0xbe461d4e138bca) (w 0x2f062a88bc09877 0x93a31cc6391ca9 0x5f44194e55801a 0x2e465c881629e7f)) (q (w 0x2bea7a0c5831c85 0xe847894f4387c2 0x3a7411b882b1e27 0x215c3f3873b0642) (w 0x3d1626c8aab0f5e 0x3d1e096806502c1 0xf4472b8f450eb6 0x19742fa4f458972)))) (q (q (q (w 0x1d845498e969e93 0x3d2e3cf87a513c6 0x274a7a6c02f1555 0x15442ba8ac315f2) (w 0x35c62bb8d7095f3 0xc7251bc0fd146d 0x152453b4f4b9e96 0x39dc3204f4f8ab6)) (q (w 0x154c0fa8a3c9cef 0x3a7c78a4a3d8eca 0x28d457484f307d2 0x4c442b88590a92) (w 0x30942c28a0d025e 0x12a41f0412f9836 0x3c5625188329837 0x265a7a8c7e51d69))) (q (q (w 0x3d4e0fd806f05de 0xea419b4f5590f6 0x3d6612d8dc71eaf 0x20cc7adc4a90b99) (w 0x3d762e3858d0b26 0x57a7afcca50769 0x2d343f34f6183d2 0x3d960be81aa9ec7)) (q (w 0x12e46a386a11e89 0xfcc70f4f4581f2 0x2ccc42a43f787ee 0x3d261f38f489c3f) (w 0x8e27b3c2f30521 0x3b5c0b04e6d9cda 0x3b5e096875b0fd6 0x1fee26c87fb09ad))))) (q (q (q (q (w 0x3e418e8e0b173d 0x3d663628f589c17 0x3da607c81ff13f1 0x5945dc84110b59) (w 0x28d43b189e3100e 0xcda7b5c7e70fbe 0x32a435486b704aa 0xf3476785e11df2)) (q (w 0x12e43218f6b09b2 0x201c5e84f6d9222 0x2a8c5654f6f946a 0xa42068e7d09e6) (w 0x278c74f84f29547 0x12e455181650eb2 0x1c6a551c12712ce 0x167c07c81ff1eda))) (q (q (w 0x269c25c8a3d117e 0x3da409588db0246 0x2b2e2c288da947b 0x3db679786af1af9) (w 0x3d7610385271eb9 0x236c71ac5851c69 0x1e5417083b09ee3 0x1ed474e8ceb1d0e)) (q (w 0x3e43ad8761150e 0x39f2170c1f306e2 0xb840af816500ce 0x12e4041842b0f3a) (w 0x160c0f9837101f2 0x8344fe40678afe 0x15ac033887b0107 0x55c4b384ed09a2)))) (q (q (q (w 0x1bc5ab4067917e 0xdc407c83d10c62 0x3c8c14842e183e6 0x3be419b86b70622) (w 0x12a447b4b578d8a 0x223478b86dd0946 0x2eb2446cf2f1eda 0x2eb625c8f171ed6)) (q (w 0x27047b78aa309b1 0x3e425c8767175a 0x15d44d38f6903fe 0x11b42e983d49547) (w 0x16b44038805146a 0xf5625c87670932 0x2eb665a8b11195d 0xf4c1e8872f04f9))) (q (q (w 0xf52657cd471ace 0x7fc4fc8127025a 0x32d60958f6087ab 0x24327b0cb110df5) (w 0x17727b4c2251afa 0x11d42e44f6f995a 0x15c59f4f7388fa 0x2cfc1698bd89eeb)) (q (w 0x2ccc6954f778cea 0x176e0fe85da9ef3 0x2ad27bdce5113a5 0xd9c1904e519ca2) (w 0x3dfe1de8e429efb 0x17721bdc37b1061 0x1cc7bd4f818cba 0xc827c1c0f90aea)))))) (q (q (q (q (q (w 0x140c5ca4f858e76 0x18c2488c60972b 0x34042d68497186a 0x1d8c07b84b902c6) (w 0x274c4f188050fe2 0x134458c44978aea 0x58258cc59f09da 0x181c4954f879732)) (q (w 0x3e2e30389429f13 0x2b5a7c6c66d0d35 0x3b042f24f8f85b2 0x184c4e04ec18bc2) (w 0x35f447e4f91934e 0x89411588e10c32 0x30366068d069f27 0x245a683c4390bc9))) (q (q (w 0x169a7cac93b0c32 0x17a44d34f97900e 0x3e6e30389c09f33 0x17da7cec2cd0e9d) (w 0x2fdc2794f9f9e36 0x7542c68a1297ef 0x3e3c2fb4fa183ba 0xc4419686ad0522)) (q (w 0x17f62fe89a69f1f 0x187c1338f931219 0x355e7808d569f27 0x267a5cccb990641) (w 0x26c2302c9a50c0a 0x18844e04fa38c1e 0x3e9e30389b09f4b 0x20fa7d4c6490d39)))) (q (q (q (w 0x192c1484fab9e02 0x1b7c64886ff1f5b 0x1a527d7c6fb0d5e 0x2dd27d8c64b054a) (w 0x53459f4b7585ee 0x98479685f516ae 0x1a527d9cb11040e 0x3ede7918fb5858e)) (q (w 0x1a6a7dcc0090521 0x3be419b82d3058e 0xd0c58c4fbb8522 0x3ed258cc70d0d82) (w 0x29745534fb585a6 0x3efe151869c9f7b 0x178a7e0c2ab0bc5 0x178a7dfce5f1f7e))) (q (q (w 0xcda7e1ce5f0546 0x1b7437e4fc5827a 0x3f2616386969f8f 0x1b3c7e5c3430a49) (w 0x32441484fcd8d82 0x39427e7c6af0dbe 0x3f3c4cf8fbb0246 0x128c36f86b311fa)) (q (w 0x1b74325864914da 0x1cc46986fb0dfe 0xd0c44a8ee71c6a 0x1c3425c861b1322) (w 0x37244404fbb8d82 0x19bc2fa8fb307ce 0x221458884ed04c2 0xae45884dc9871e))))) (q (q (q (q (w 0x3aa40f98831116e 0x1d8c39d8ed702ca 0x26841b387e7146a 0x3eca418c95511fa) (w 0x3ece588838f0cde 0x13dc279812d1e81 0xc247a0ce9f0972 0x1d6454389e3063a)) (q (w 0x7cc2a581650eb6 0x88c2548da49fa3 0x159c2968a6d0c92 0x267c7288e7d0ffe) (w 0x255437284ed1f66 0x81c79688fd1622 0xf4c7e88991116e 0x20c426b84d90896))) (q (q (w 0x3b9c71a807311a6 0x26844aa8343112a 0x12e47dd83670c36 0x112e3c28b190e1a) (w 0x112a418cef903b9 0xafc385444b9bb6 0x3534743856b0762 0x21a4395882b041a)) (q (w 0x7cc3508309046e 0x22a46a3832105c2 0x13b47d78fb306ce 0x1edc48c88e1124e) (w 0x1cec74e87df1412 0x1d8c65a8ed7118e 0x3e426c8a350fce 0x180449284b907a2)))) (q (q (q (w 0x2c644908343110e 0xb8648b870d0d82 0x112c1708ddb1245 0xec609e816e85c3) (w 0x3b41f783e91d45 0x136426a8add01fe 0x215c42c8a3515d2 0x114c34b865d1d2a)) (q (w 0xe3c1e6803f07c2 0x397c2f085e31f86 0x190c25c84d10baa 0x28dc45f8fa30aea) (w 0x269c4b389b91336 0xb844a2892d0c36 0x186c53889a68897 0x1abc72f470b8e22))) (q (q (w 0x190c1c78cf51633 0x1c2c388861b134e 0x3696170892d0896 0x1abc36f8fc10721) (w 0x186c4d3864319ea 0x112c6d2870b0e22 0x267a170c2e1125a 0x264a225c9a50c12)) (q (w 0x3be462e470b8c12 0x1abc3688f6e9b4b 0x3be435b8f8e9ca3 0x3b5e3d783b29d47) (w 0x3ee2798c6df1e61 0x3dbe37e86511df2 0x3a1a7c7c64f0df1 0x2c6437c4fb98f3a))))))) (q (q (q (q (q (q (w 0x4b40318f7a9633 0xc240938f4a9f77 0x3f0650e831a9e97 0x58a3fdca350ff5) (w 0x182410f4fd380c6 0x1dfc743829d04de 0xedc1dc872b0742 0x1ed43c3812d02b6)) (q (w 0x3c0407480f7092e 0x15d417686e503fe 0x7fc0398cc8853b 0x1dfe1838a76892f) (w 0x3127eac45511d1 0xf846e24fd78426 0x3f6611480110f56 0x3f6e29182110b99))) (q (q (w 0x2c4437d8f310dfd 0x3f567ea86f89e63 0x3f327eec499092d 0x27ba7e6c4ed09a2) (w 0x19cc5ec8f7700b6 0x1d3c130864f1fbf 0xa0c46c8b191df2 0x269444e8f311c6a)) (q (w 0x17da7f0c4ed121a 0x27c05f86b71c92 0x3d4c1308873066e 0x10b422e84551df2) (w 0x23a415983671622 0x23f435e86f90df6 0xe644714fe3840e 0x129423d887303ba)))) (q (q (q (w 0x1bfa7f2c5930b92 0x194e58882910ca6 0x194c7abc2611ead 0x1b7436f8fe514da) (w 0x23f435e8fe30d66 0x15fc3fd4653840e 0x5847bd875b0b06 0x38d446986530246)) (q (w 0x26844aa889500e6 0x12e430d86e509da 0x1d3a329c18f0b3e 0x2c4477c82611fbe) (w 0x3e3c37d8fd91a22 0x19cc0a68f768ff7 0x9841d4874f066e 0x3cf47604d118d7a))) (q (q (w 0x3b0279ec011044a 0x2cfc0068ec187c2 0x2c645ec86730c9e 0x3cc414182610e9e) (w 0x3f8432985d51e7a 0x3f3430d84ed09a2 0x2c662918d6a8ca7 0x265a329cfcd0ca6)) (q (w 0x281279ec07303e6 0x1d6c51a8aab1fa2 0xdc403981f302ca 0x26d44b188bd113a) (w 0x2cfa502c5230c42 0x3dde2f985f104c6 0x3c7604f7b8cea 0x2c6c7bd8437099e))))) (q (q (q (q (w 0x19443278e370722 0x3f462ea86f90df6 0x3bfe3288eff1755 0x3f343298a051ad5) (w 0x188430789ae8ca7 0x3b92329c653140b 0x194e32983430c42 0x2c8627684d11641)) (q (w 0x3cc468886b30ff5 0x13b426886131246 0x221c71a88c711c2 0x1fee329892b1642) (w 0xa42590c3d11e89 0x3bfc35986df1a22 0x248c2ea86bd1fa2 0x1fec45483711642))) (q (q (w 0x13444438e35118e 0x2464470892709da 0x2c647e647fb8ca6 0x24923fdc7fb1633) (w 0x24ac3fd8b218c0e 0x2c6444347fb8ca6 0x24ac3fd8b2101f2 0x390c5d746538ca6)) (q (w 0x1d9c0b2848d024e 0x7fc24b8f831f76 0x1d9e25c857500e6 0x26643b383431139) (w 0x3b923b3c9b512c6 0x194c38787670686 0x15d41ea47678c42 0x1fee1718eda87ab)))) (q (q (q (w 0xf5458cc343110d 0x249c495870f1242 0x2c621eac7670ca6 0x2df43b383d501f2) (w 0x80452d43d585c2 0x1d9e7518da48ca7 0x1b142ea8eff1e62 0x3be462e8ca894b7)) (q (w 0x43c5d24c5d8d8a 0x24b430a89c0974b 0x2c8a688c3d505c2 0xeb42d44da59f7a) (w 0x3a8e3628f569c87 0x37e06f853d099d 0x28245438aa70639 0x14f61d987ad0f5e))) (q (q (w 0xc4458d80df06c9 0x3d5e1e68aaa9e8b 0x27047c1c6211259 0x3ef617083d51f77) (w 0x3eea7e6c07512d1 0x14543d14fd185c2 0x398e2888e628f47 0x3982111c7110445)) (q (w 0x8ac7b44e61840e 0x32463628c909ed3 0x332a57ac3c115e9 0x1b9450b4ccb8d86) (w 0x3bee07c8efa942f 0x18e274fc3bf1d3d 0xefc1fb46398c4a 0x100e337840287ef)))))) (q (q (q (q (q (w 0x3bf25b8cc6516e1 0x447784efd8d52 0x23ce47988fa9de3 0x29ba47dc2051875) (w 0xb4c2014a6f820a 0x30ee5888f6e8807 0x3bc277ec22b1df9 0x18244cc4ef1840a)) (q (w 0x3f6630788969edf 0x3eb21eac33d07a9 0x2c4437d86ff0dbe 0x1b7c6a282909f5b) (w 0x5927efcc3b0d5e 0x35327f0c1fb00de 0xbd434e4fe3841a 0x3f9e1a083d49fcb))) (q (q (w 0x352238fc71f10a9 0xcda6a4c25b0d8a 0x3ca27f4c6a70d66 0x29479f4f298b1a) (w 0x193c79481dd03b2 0x9541d48fe90dfa 0xdc445f82071fbe 0x2a8a052c91106ce)) (q (w 0x15d47b58b25147a 0x251425c899b03fe 0x3f9c4dc889f1f7a 0x27e40918b56947b) (w 0x19c257890b03e6 0x3f847ae887b117e 0x27043b1825b0e22 0x180430987e71362)))) (q (q (q (w 0x12e427684d1164a 0x3f9c4dc889f1222 0x1b643478f4080cf 0xc146578d47063a) (w 0x53405283371e96 0x351459f8ef90082 0x377472385d508fe 0x13b42f586c504b6)) (q (w 0x26e448889670972 0x2232347cfe7134e 0x181c4e087111eba 0x19c4d3868f1362) (w 0x251427684d1147a 0x3dc47f3889f1f7a 0x3ef419f8fe7113e 0x1a3e23f8e7e80cf))) (q (q (w 0x3f3c77c8f450521 0x1b147518e0d15fa 0x1bf24fcc30d0baa 0x26c251ec3cd1d7e) (w 0xce40334aa393f2 0x351e5d9892c995f 0x32bc75fc61b1259 0x48c5514caf9fce)) (q (w 0x134427684f5138e 0x27e2551c9110972 0x26c469082471e32 0x24b471a88db0c1e) (w 0x19c48884d109da 0x227c65789a70c86 0x19c19c833b1fce 0x3be46078b5293f3))))) (q (q (q (q (w 0x19c19c8f82981f 0x19e7f389f91382 0x25e4349866f15f9 0x178412383e10952) (w 0x190c38885d51a42 0x32be30089a693f3 0x7cc0af4e359362 0x3d060be81d89e7f)) (q (w 0x1c226d2cda50769 0x7fc43f4c019802 0x2c344434f4b83f2 0x7ec5c84b0d913a) (w 0x18044c94b9180da 0x186c4cf4f5d9322 0x3dc630089229ed7 0x1b6c1404f83924a))) (q (q (w 0x39ac1da82df05ca 0x323c137428183fe 0xcdc395825104df 0x946091815b025a) (w 0x6cc2ed820510f5 0x176e27a87f10ec6 0x176c12886c51961 0x26e407189a70a06)) (q (w 0x946116892d12ce 0x16a473e848d11dd 0x1d8c40281630b5a 0x1cc55187f113c6) (w 0xe7446d830d04a2 0x315414083990746 0x1e1c42e838d1382 0x3c044a2829d0f6a)))) (q (q (q (w 0x3e40ff80f301d2 0x1b9444f8f1d01ee 0x26e403380e30972 0x9462ba892d12ce) (w 0x3f42140cebf134d 0xf544cd82510676 0xa7603c816e84a3 0x318c36f82af0499)) (q (w 0x22a2126c9130dfe 0x1722281c88701e6 0x12942e445db840e 0x244e30488bc8f0f) (w 0x269a547c663151d 0x29ea551c3d51a22 0x1bf2126c38d049a 0xe3448181b3172a))) (q (q (w 0x2e4253dc24d0e22 0x21ec09582ed0746 0x84410988db113e 0x1c444e08a7b040e) (w 0x94403380e3049a 0x93655183d5125a 0x93478e833b1545 0x1722126c3d500ce)) (q (w 0x306253dc2071e52 0x27e47d14aa38256 0x24b448884d105c2 0x3e941ea8251049a) (w 0x35aa126c3d5125a 0xce412642518e1a 0xba4171879485c3 0x227c19f824c87ab)))))))) (q (q (q (q (q (q (q (w 0x19e7f3806701f2 0x3f9c03382e11289 0x248c2ff892480cf 0x28f454e424d91ce) (w 0x3f3c37e42e180ce 0x17546908e0d064a 0x248c49586430d8a 0x185c31188ff11c2)) (q (w 0x19c364834b0c3a 0x188c30b89228bff 0x34624fcc06711cf 0x3e4c4704a3d8c46) (w 0x3a542358b709723 0x1b4425c857515ba 0x2a540d94b958dfa 0x2e5449c80fd116a))) (q (q (w 0x1c4437e86d11602 0x38c4f18a0914e2 0xab43658a9d106a 0xcec72f82930556) (w 0x34842f586790bfe 0x190c2ea85e1079a 0xf822ffc06713f2 0x17fc47f49f988a6)) (q (w 0x187c4da45ff80ce 0x19c2ff8a3c972b 0x30663538f228bff 0x348262ac6231241) (w 0x13ca631c5d51bae 0x30061d185851802 0x215409183e71815 0x1502658c25b16ae)))) (q (q (q (w 0x185c0334d11830e 0xcdc1cc87089baf 0x17dc2fa86b70cba 0x2b7427a83e70246) (w 0x15d436289e31412 0x185c41a89911d7f 0x17fc25c825b0d96 0x8347934f0180ce)) (q (w 0x3e42938fe110e6 0x225278ec4d102ae 0x13b478e8f93867e 0x1d8c78085ff0d92) (w 0x375c49d86cb1082 0x2fe47c94f0180ce 0x17fc7808dd711a6 0x182c4cf4f0180ce))) (q (q (w 0x19c7808dd71e3b 0x3da46a28cb09baf 0x375c2ff85d50cf2 0x30044684cb180ce) (w 0x278c362825b1d7e 0x12e436588351412 0x375c2ea85ff1962 0x190c58e4cb180ce)) (q (w 0x3c0638886791ed2 0x32c43888fbd911a 0x3aca658cdd70bfe 0xf341908eb3845a) (w 0x12e417084d906ce 0x28d4420873b0c86 0xb8603386cb106e 0x225a7e8c60b1279))))) (q (q (q (q (w 0x3e43058fdf867e 0x375c2ff806705c2 0x19c6588fd11962 0x5942068adc85c3) (w 0x210441a876313c6 0x12e40ff86cb153a 0xb8419c85fe881b 0x2bf461c829085c3)) (q (w 0x32c630b8f1c9873 0x23f26ebc6171129 0x256c3024f1d8c2e 0x256e35786fa8c0b) (w 0x3f9e45b86111179 0x3fae1708b1700cd 0x17fa7f6c2d71b8d 0x3fb419b4fef867e))) (q (q (w 0x36a4116831f060a 0x391c1708a9d079a 0x302c091825b0d8a 0x3fac2ff8ddd07ce) (w 0x19c36588410e76 0x3fac30e8ee49fd7 0x3fae0338fef05c2 0x3fac7f7c61d1285)) (q (w 0xb846f282e100ce 0xb862ff833900ce 0x3fae65a812b13f5 0x15d4209841b14e5) (w 0x2b7420785ac94e7 0x1d643b189e31022 0x29ce2ba8a7302ca 0xcdc1f389e3177d)))) (q (q (q (w 0x1adc2fa83990f3e 0x19bc1308da5063a 0x3ebc7d683671922 0x28445bb4bbf8d8a) (w 0x2dde3b1873b02ca 0x275c3818c6d15c5 0x217c2228c6515c7 0x2efc5bb8ff19022)) (q (w 0x1a8c34f83c1097e 0x19e42f58b5914e6 0x3fc2539c57503fe 0xa025bbc3c10d3e) (w 0x2642539ca730e1a 0x3fc64908bbf8c36 0x3ebc1198a871ef9 0x351c49689a70eb6))) (q (q (w 0x351e7f886c51aa2 0x351c4a28d511271 0x351e36282e1101a 0x22c47becfb31f5d) (w 0x3fc63628971119a 0x21c445a8ec51f59 0x3df445f4ff391a2 0x3fc47f98d5111b6)) (q (w 0x1b140f481fb03e6 0xb842768d471feb 0x1c34388899a9a8f 0x23f2539ca731a8e) (w 0x29cc6a3c8e10c36 0x3fde594888694e7 0x27ec0af4a7394e6 0x39aa7fcc12313f7)))))) (q (q (q (q (q (w 0x31ec18f4ab19562 0x2dc263dc309024e 0xc7c3508ffb98da 0x2a1c50488111d52) (w 0x8cc3ad87590ec6 0x323c7438ab09ffb 0x2ac6119836906de 0xe745438c8f14b1)) (q (w 0x1cac5588da50642 0x3ff40b2828d00d2 0x31ec2ba8963136a 0xa3630a81ff0466) (w 0x29667438a8f1559 0x27ee260812713f5 0x29661b4836f14b1 0x20aa4ecc9d902bd))) (q (q (w 0x2a3e74e8321046e 0x13d252cc7fb14b1 0x3f744d24ab1825a 0xed2146c575051a) (w 0x1cac52c8fdd9d0e 0x59474e812d00d6 0x1edc3b1873b02be 0x1e844fd85ad1022)) (q (w 0x249c48c81ff09da 0xa34491892b0932 0xa365398b590bd6 0x26647fec70f1aa1) (w 0x26427ffc9c112f6 0x40064d389731ffa 0x1b1480086151ffd 0x3ff4490500385c2)))) (q (q (q (w 0x400c802c92d123a 0x1b1453982e1051a 0x3ee2146ca73161a 0x1c242228a73891a) (w 0x28242ba8c87092e 0x5943b188110eb2 0x3aa4586c1ff00e6 0x1cc0b2875b150e)) (q (w 0x19740ff8963136a 0x3ee66ed86211a5a 0x3ee46ed86211ffd 0x3ee614686bd05c2) (w 0x15d4586821d092d 0x26e42ea86431f86 0x2a1c7548fa512ce 0x7fc03981650eb6))) (q (q (w 0x190c6318dca843b 0x8744cd8fa5161b 0xc7210ec28d1f72 0x1a841d0872b1db6) (w 0x1c0c384812d00d6 0x1cec504815f02ca 0x27ec40888050ec6 0x246427687a10b5a)) (q (w 0x24ac24c81ff124e 0x40142ee8ddb0cba 0xb8410e892d0d7a 0x2dea10ec28d0baa) (w 0x8744a289171bb6 0x376c576421d851a 0xa3410e889f110e 0xa3636e865a843b))))) (q (q (q (q (w 0x57a576c10b1b4d 0x19bc34d49cd939a 0x1cc24c8cc89b4f 0x13ec01d84ea9f73) (w 0x1b241a54fff87be 0x4ac6fd421d843a 0x401e25f8adca007 0x1ac24684111a62)) (q (w 0x402e38085aca013 0xeda806c305066d 0xeda807ce87191e 0x3a1c3fdc3b50ff6) (w 0x404e3118916a023 0x405604281190365 0x405e2c980a103b9 0x31280cc5270b99))) (q (q (w 0x406e05081dd08ee 0x34f480ec11f09c9 0x407e36e84c50cb6 0xc74351841309ed) (w 0x1614681441386ce 0xe648064d039602 0x1edc4e5831d076a 0x2f42810c25b0d8a)) (q (w 0x21744e09023947e 0x7fc77c87070c96 0xe641a0891111b6 0x96c091812b1fd2) (w 0x282404d50258da2 0x7fc0af875913c6 0x1bfc37d8575204a 0x26e12d86c512b6)))) (q (q (q (w 0x1cac11b8df7134d 0x3b1c14882b91db6 0xc4437e831f063a 0x1b1419b8fe9060a) (w 0x37de48889671372 0x1c7c15b86a3164d 0x21644198ae9011a 0x21542f9870708fe)) (q (w 0x22fc35786d10dba 0x192c77983710dfa 0xe9c38d85751b4a 0x236c6fb83991df2) (w 0x48c0958127025a 0x244404d825b0d8a 0x12fc5bb471f83fe 0x15d427a8679164f))) (q (q (w 0x1d643b189e30e36 0xd040ff871f02be 0x1c7e10e85eb0136 0xcdc5bbc3991b49) (w 0xc7418286a31ff2 0x3b1e50782789bef 0x37da7fcc2c90521 0x7fc12d86c50aea)) (q (w 0x1c7e10e871f06ce 0xa441c882051c65 0xcdc1888e230566 0xed4056839910f6) (w 0x122c04d83670772 0x16b446d80610246 0x7fc65a816502be 0x1b142ba83411222))))))) (q (q (q (q (q (q (w 0x2c9c75f409b84b6 0x96c2f5871b0cf2 0x26c1a081ff0aea 0x1cec3b08a3f0f5e) (w 0x1c7c3cf87a5150e 0xd044cd409b843a 0x251204dc21d0136 0x87404d871f8682)) (q (w 0x88c2518caa8137 0xacc17d8ab30df2 0x96c3628faf16ae 0x2cca593c3411222) (w 0x1acc2f988551d46 0x96c36286fb12b6 0x96c3628df69957 0x1ac1748928a04b))) (q (q (w 0x1ebc0b283b9076a 0x24a63d28a870ec2 0x1abc2ea84ab11d1 0x409e1068d490b92) (w 0x259c4dc89292049 0xd044e0812d024e 0x22c1798cd6a04b 0x335e0f988bf1622)) (q (w 0x15ac79484ab204a 0x3d4c43d820d204e 0x2c9c4e08cab06ce 0x236c09189451222) (w 0x3b8a593c3410256 0x2a1c4f18a8f1422 0x1d6c3ac83a1134e 0x57c651888d117e)))) (q (q (q (w 0x3ebc1b38ff51f66 0x26e4362859f09da 0x2c9c4a2891112ce 0x37da771c2e10682) (w 0x37de0af875b150e 0x15ac79484ab19ae 0x3d4c43d820d204e 0x96c3628cab06ce)) (q (w 0x335e1a089c11222 0x389612d86c51c49 0x1754813c613134d 0x40ae0a68e252053) (w 0x13b477189c119ae 0x2c9e5938341128a 0x3ebc66bc3671ac9 0x2c02771c9110d8a))) (q (q (w 0x335c37d902d8da2 0x1d643b08a090f6a 0x2c9c46d4cd7996a 0x3692593c34119ae) (w 0x3bf47124cd78746 0x3bf612d800d0232 0x27044a280a5204d 0x38cc7bd40a58682)) (q (w 0xcdc80b85b70d6e 0x23ec03b8ef9181e 0x1b1439f8efd12d2 0x834388891104b6) (w 0x15ac8148d488b6f 0x16dc45f81f3204a 0x2947a9887b041a 0x27044be84ed0246))))) (q (q (q (q (w 0xb841a089450e22 0x175448189ca8e7f 0x81c71281190d5e 0x29445f814d1e32) (w 0x2961a0894506e2 0x15ac19b86b71a91 0x7cc6518df70732 0x1b1427685b7117e)) (q (w 0x21ec106897d04b6 0xd0438889c11ea6 0x2cfc2fa48fb85c2 0x16f42168e330cea) (w 0x175437e8d3d0cae 0x37b403d86af0d6a 0x23ec0a68f191c4a 0x2947a9887b041a))) (q (q (w 0x25f412d84ed0e7e 0xd0438889c1128a 0x33842f940a585c2 0x1a8442f8f088e7f) (w 0x2a3c18e90210742 0x7cc6e38929134e 0x49c09688bf1c6e 0x26e427688fb0b6e)) (q (w 0x21ec37986f712ce 0x1c444e0897d1ea6 0xd040528367128a 0x2704276902b05c2) (w 0x38c2052c3410e22 0x240c0d986fd0072 0x3bc22dbc2070232 0x37fc3ac46f38232)))) (q (q (q (w 0xe8c2c28cb51fd6 0xd0459380a511b6 0x23ee35e8ffc814b 0x26e10e80a50135) (w 0xc7463683a11dd9 0x1a8c34f84bf13ae 0x15d475f8c67088a 0x20d450488410e76)) (q (w 0x296365883f147e 0x3892494c97103fe 0x2c9e7d7895b002e 0xed2670c6c509da) (w 0x37de0f98f3f1cd2 0xee40b282dd19cd 0x7ec47c8ff299cf 0x8b46fb8ce703fe))) (q (q (w 0x1cec18e8321060a 0x1b2c42087b70ec6 0x37ea6ffc25b0d8a 0x2acc5ab8e338246) (w 0x15d452885ad0916 0x37fc472893903fe 0x32d2776c1b504b6 0x1b2c6ff88410ec6)) (q (w 0x23240ff90029bff 0xd9c7768dff1272 0xeb43824ce199c2 0xb5c7f4812302be) (w 0x17cc42a865d1666 0x1b1437d895b0da2 0x2824420876304b6 0x32aa6ffc6cb106a)))))) (q (q (q (q (q (w 0x23444ad88550f4e 0x1a8c1168ce703fe 0x96c6ff831d0642 0x20d44f1873b0f6e) (w 0x1b2c4208763196a 0x9e403d8f048f4f 0x21c458882f31d46 0x7ec47c88b511a2)) (q (w 0x8b46fb8ce703fe 0xd9c18e8321060a 0x1d8c39d8cb50f4e 0x1b1436588410f6e) (w 0xba474347a784b6 0x15d45288bd09bff 0x1e9c49c894303fe 0x25dc49447a799c2))) (q (q (w 0x292494c2e11292 0x15d46328ebf0782 0x7fc36588351412 0x10e467340a584b6) (w 0x3fa45bf85f28873 0x192c37e86af0da2 0x21c25e8c6c516ae 0x4640fd80611de2)) (q (w 0x48c782815f02c2 0x20d450488b517a2 0x234447c825b1252 0x21043b18cb5014a) (w 0x374c6fb40a58d96 0x1cec052892986e2 0x1b2c42087b70ec6 0x3b0a052c6c504b6)))) (q (q (q (w 0x22d44388b1105fe 0x7fc0fd88f911a2 0xd9c190822d19ce 0x1cec65a8929014a) (w 0x1b2c42087b70ec6 0x2b8a052c25b0d8a 0x282475f869f097e 0x294422286cb106a)) (q (w 0x24c449c81ff0aea 0x17ac33c80a5127e 0x90427d40a584b6 0x29438d4ae38baa) (w 0x87404d87a70d92 0x17d43568e58814b 0x275c38183990cba 0x1b142ba8ebf0d3e))) (q (q (w 0x2c9a3d3ca0913c6 0x215416b8b330d8a 0x1bec4ad8fe90be6 0x1caa593c25b0d8a) (w 0x25dc4bd901100d6 0x1abc6a44ce19292 0xabc0d786fd03a2 0xb7413c824f055a)) (q (w 0x3d641cc85b7076e 0x81c12d86c5066e 0x8b423f8ec6849f 0x1adc356831f10aa) (w 0x3f9a6e9c25b060a 0x374c6708f59049e 0x1594228424f80c2 0xa4011867f0cfa))))) (q (q (q (q (w 0x1cac3828ccf0afe 0xb8c3508aa70fa6 0x232c46b831f2022 0x9e4127822d11b2) (w 0xcdc1cc83b705ba 0xda459387111ba6 0x18421c836706de 0x5940918127025a)) (q (w 0xb8437284ed02be 0x20d4504883f0b3e 0x1edc3b18929196a 0x96c36588410e76) (w 0x16c712424f8d8a 0x13b4593895b10aa 0x23ac2c689fc8873 0x1abc1158de888a3))) (q (q (w 0xcdc75183991e72 0x29822b2c25b0d8a 0x9e42e485f50d1a 0x13dc030856b07ce) (w 0x19fe351816113fe 0xb5c5478e4711a5 0x235c1d583b3189e 0x15941cc83531196)) (q (w 0x19fc091812d066e 0xc8418286a1045a 0x32d421c8367063a 0x1cfa1d5c6c504b6) (w 0xab437e80c70d5e 0x96c3628279055e 0x3d6458b443985f2 0x19fe70f85f28acb)))) (q (q (q (w 0x1adc6e98c051c49 0x1cec2b2868d8d8a 0x159627686cb1082 0x6bc13c817b1ecd) (w 0x37b477880850076 0x22c443688f10fb6 0xf2c1e388548e7f 0x343c22e80be93fb)) (q (w 0x1bf40c381cb0cae 0x9e20e5c6df06ca 0xa44179809f0f96 0x16dc4318ded0396) (w 0x53412d89fd15c6 0xa2433f41cb828e 0x19fe12d86c50456 0x53412d81cb0e7d))) (q (q (w 0x1842098333028e 0xb842b2812302c2 0x1d8c494883513c6 0x1a34362825b0f6e) (w 0x13b436588410e76 0x3fb472341cb8cfe 0x104c30888d28827 0x21043b18cb511b2)) (q (w 0x14c05f45658d96 0x3740cf845502aa 0x1b7c1b289030cae 0x19fc21c82911952) (w 0x14e362825b066e 0xa0c21cc2f31d25 0x96c19b8bdb00a6 0x1a3c72340538d8a))))))))) (q (q (q (q (q (q (q (q (w 0x10e458846119bba 0x1843088053071e 0xcdc0918bdb02c2 0x72c45188650aca) (w 0xeac388868d0cfe 0x13b412781e103f6 0x32d441a8a0913c6 0x1cec3db87631252)) (q (w 0x1b1412d86cb1082 0x3f84257886a80a7 0x239412d8b571566 0x3ecc45541cb8e22) (w 0x3ebc0e581231e7e 0x72e47286c50e22 0x75422c81a109d1 0x388c42a82d913de))) (q (q (w 0x3a8c35b86b90d5a 0x81c1c78b111df2 0xaac148424f84b6 0x7cc6fb8ce70622) (w 0xd9c12788ab1c6e 0x239412d86c51956 0x22ac379886a8757 0x3cfc0fd881300c2)) (q (w 0x38cc0a6814702c2 0x3d644a744398246 0x3c2c22c84e28acb 0x1ae437e8d490b66) (w 0x81c2b286b30d6e 0x7540d084e48c23 0x1ab46a482d90b66 0x3be462e86b70d72)))) (q (q (q (w 0x184437b838f1622 0x686472825b040e 0x17040ef901f0315 0xea416c8fa10b76) (w 0xc4c35688551666 0x96c36286b70622 0x10e41d581a10aca 0x21043db87630396)) (q (w 0x14c49a84ed0d96 0x367c65a418b85c2 0x14e029818b1192 0x2d5c19b8b7f1f61) (w 0x14c04d418b8d8a 0x1142029c0a5043a 0x23c43888b1d0c92 0xc2418e409b840e))) (q (q (w 0xed46ff83b8814b 0x72e22983e28343 0x40440d0827b1db5 0x227213dc72b0343) (w 0x7dc43043ab8c3a 0x37242b5887f1a9a 0x278c18e86a313fe 0x1b2c42088350e76)) (q (w 0xeac3888faf06ce 0x10e6362888503c2 0x2252228c0530755 0x13dc7b683ef151e) (w 0xc841d086a3045a 0x1cec4f183b5063a 0x1b2c42088350f6e 0x3ebc1b388990436))))) (q (q (q (q (w 0x1b1444284510e22 0x10e602988890872 0x1a84580818b1101 0x1cec504831d060a) (w 0xd9c4428841106a 0x11443888faf0d96 0x87412d86c5110a 0x10e409180531112)) (q (w 0x10e612d87a68317 0x20d2228c3070639 0x224c27bc6cb0872 0x62e029821d0316) (w 0x14c0c58341113d 0x42c4094053843a 0x87608587348317 0x292a2b2cf1b17b1))) (q (q (w 0xa541dc45bb9e92 0xf8a2e0c36f0642 0x114c23a84b51a1e 0x184c30b89c08c23) (w 0x1abc3688f388cff 0x39242fa468d8d4e 0x3c44348868704f2 0x3bcc111468f8b92)) (q (w 0x2cfc65e80170de7 0x17cc2fb84e90cda 0x1abc35886df0dba 0x185c45f47358d4e) (w 0x32f423c85fa8e7f 0xe3c229861104e6 0x236a308c9050b92 0x215610387cb92a6)))) (q (q (q (w 0x395459f473f8e7e 0x17247868f110d1e 0x1be4159873f0d1f 0x19fc12d87350df6) (w 0x15ac07880e309da 0x13a233fc5d90b0a 0x1abc35886dd0c22 0x17244828fd5070e)) (q (w 0x234c36282070c23 0x6459f473f916e 0xf642fb847510c7 0x1b7c36e84e904e6) (w 0x253e2ea86a70d62 0x93a530ce371b8d 0x236c4888ae31e32 0x389402d8d48849f))) (q (q (w 0x2364559c5d51bba 0x1bec530824f0c3a 0x175477f85c9129e 0x17cc23f8862929f) (w 0x13a413983d90bee 0x1a9c35886df0dba 0x1fa446c48638baa 0x81c10987e994c6)) (q (w 0x1bec1b38a61049e 0x3bfc4a781e110c6 0x3df2127c73f0baa 0x23f445b88d30d8a) (w 0x38c276824f1f7a 0x16142b5805301e2 0x23b2127c0530cfe 0x33e233fc4ed0a52)))))) (q (q (q (q (q (w 0x19bc5ab869b029a 0x2eb47d6838f05ea 0x1cfe12d86c51f5e 0xb64655850114b5) (w 0x391c6e384131e0a 0x234439f867f15c6 0x161412788f9116a 0x3c407184ed0ad6)) (q (w 0x32b472d424f80a6 0x104e35786b30da2 0x19d468e83111cb5 0x38dc21684590722) (w 0x1bec37c88e90566 0x1b446f445018826 0x14041cc83a90e0e 0x228c41a89e31412))) (q (q (w 0x229c12d8bf90d96 0x21543084501917e 0xbbc531467f8d4e 0x84c3f488da90ab) (w 0xd9c2e481e1040e 0x19fe33f86fb1faa 0x278c5048c7d0825 0xf6c78c44138da2)) (q (w 0x244446d8f2918ba 0x1acc20988350d96 0xe3c35886f509d2 0x1ae40e883368fd3) (w 0x13a40e481ab0d56 0x10c422c845d0b3a 0x1fa437c88e9085a 0x24141c7838704e6)))) (q (q (q (w 0x23b4276867f0b6a 0x1b2c79041d181c6 0x19fe3ac883502c6 0x1aae4f18a091a05) (w 0x18440f082130cfe 0x19fa308c12b0d4e 0x78410984b719fe 0x3f5422c85c909d2)) (q (w 0x4ac30886f911d2 0x120c23e85fa8c23 0x1a9c35786dd0b3a 0x23a42168f328cff) (w 0xe3c1c382730cfe 0x6d430885b5120a 0x1764476850103a2 0x140607880e309da))) (q (q (w 0x269c45b8bf903a1 0x218c37d41d181e2 0x16d62ea8eff14c2 0x391c1f3865d1499) (w 0x13142ef46119bba 0xb34602801904f2 0x391c6e38e2508fe 0x9cc2ea86c51bba)) (q (w 0x1bec37c8f8f070e 0x175477f85b510c6 0x38c276850103a2 0x16ec27c41d180a6) (w 0x192c5ab81230a03 0x278c50484130df2 0x1b2c5fc88351146 0x1cfa2dac8bf114e))))) (q (q (q (q (w 0x3cb4347858d087e 0x192437d838f040e 0x13b43e587350df2 0x19741f38e268b77) (w 0x278c5048cbb09f2 0x1eb46b245df8256 0xe3c1c385bb0bbe 0x13b439a86fb06ce)) (q (w 0x74412d85b51e02 0x74602980f101c6 0x13a468e84b717ed 0x184437c88e908b2) (w 0x278c50484130e7e 0x1b2c5fc883511a2 0x23e445a86c504b6 0x38c27681d11336))) (q (q (w 0x746127805301e2 0xf12127c2131a99 0xf6421f8019003a 0xf2427445b587be) (w 0x640098cbd003a 0x9847d645bb887e 0x7460e8834a8bbf 0x3a8a33fc5271b05)) (q (w 0x115422b8e230392 0x3e3c4828b112032 0x164c2c6841311d6 0x23c4276867f0ad6) (w 0x25f45fc88cd040e 0x26a0e4c25b05c2 0x81c27681c91e5a 0xb844be8bf9119a)))) (q (q (q (w 0x22c436588350696 0xb840e8897d12e2 0x26e02980f101c6 0x270421c81ff17a5) (w 0x236a0e4c57509ee 0x244445f873f1dc6 0x10e43d688350d96 0x14c07884ed0392)) (q (w 0x89c2ef409b8136 0x26e04d834a8393 0x1b2c41a84390695 0x4b40ac827a83a3) (w 0x22f2209c0e701ea 0x1a3e078867f8c3a 0x23437e83e31c61 0x300c2db89030366))) (q (q (w 0x2c5a2dbc2071622 0x1a3c10384ed1566 0x56428047cb8ad6 0x11427c450184b6) (w 0x3d4209872b02c6 0x6844f1876301ce 0x282463288410f6e 0x13ca022c6cb106a)) (q (w 0x208a3f4c3bf0782 0x13e4525894b08d6 0xc1411a8aac9047 0x48c0968ea30e56) (w 0x26942db82b91046 0x1404022890d0c22 0x39c07a85eb18ce 0x282463288410e76))))))) (q (q (q (q (q (q (w 0x20d44f180e30fd2 0x11634787cb0d96 0x161411ac61d11b1 0x184430988d28a03) (w 0x278c5048bf911b2 0x11428086cb106a 0x116029809b0e36 0x236c1038ab3204d)) (q (w 0x2704276856b0b0a 0x13aa280c0f1117e 0xffc2d9858d0b6a 0x17546ee8ab31c4a) (w 0x22fc27682071f22 0x276a2dbc0e301e2 0x1eb2308c06507de 0x184439581a10d56))) (q (q (w 0x16dc46d812b03d2 0x26e44b389c10a02 0x14c07380f5008a 0x3eea022c09b0e36) (w 0x1160228501947a 0x25f42dbc61d12f5 0x187c48e468f85c2 0x116022868e8c3f)) (q (w 0x3894588814d17a1 0x14a427286b51e46 0x2d5a347c25b0d8a 0x1aae12d8bd1071e) (w 0x25c447c84ed0d1d 0x188c4cd468f85c2 0x2344504868f1242 0x22d43658bf9106a)))) (q (q (q (w 0x38c02287111336 0x11604d805301e2 0x17cc58886850df9 0x1a3e35886b51e46) (w 0x22fc347852909c9 0x96c41a86cb1222 0x167c27686c50872 0x167c38d80f101c6)) (q (w 0x1a3c27b897c8d1f 0x26c022834b05c2 0x1d1c408404580a6 0x3fbc4a2409b8166) (w 0xfc13c468f808a 0x389440980611a3a 0x48c0a6814702c6 0x298c3b18b5705ba))) (q (q (w 0x33cc1b388410566 0x223439a8faf0d96 0x7cc36288e504b6 0x2c347ca47359156) (w 0x38c276868f0e6a 0x25145fc88c900a6 0x1cd61708045126a 0x1a3c39fc73f0695)) (q (w 0x232447284ed0e6a 0x1cd6022894517f2 0x24e40e8c1d11289 0x3f4a39ac0450e6a) (w 0x4b43084747825a 0x19e40e88ebc8f97 0x11602287350d1e 0x292c27a82c513ad))))) (q (q (q (q (w 0x131458541d19046 0x29ea39ac6dd0d1f 0x408c3da47e99e2a 0x218e1a080449047) (w 0x2664453c6211241 0x218c02288fb11d3 0x376c30d900091db 0x1b2417088ed200a)) (q (w 0x23b643180450d7a 0x292c32e8d2d16d9 0x240e50489e30aea 0x246449588230825) (w 0x30ea209c1590aea 0x2e243d38e5104c2 0x188448688bd11b2 0x4ac504857501e2))) (q (q (w 0x15d45048c650826 0x2e3c2d644139206 0x20143ac81ff02c6 0x1d9a411c4130aea) (w 0x21e41028ef50506 0x1af448688bd11b2 0x5642d6849b0932 0x201441181230256)) (q (w 0x3c407184ed0826 0x11402985750b3e 0x22a2209c8ed10c6 0x89c1308f61137e) (w 0x3c450487a71ca2 0x217462b47678aea 0x1fbc41086d90572 0x13e43908c611f5a)))) (q (q (q (w 0x246449388e11152 0x1cc2088611091a 0x39c07a80f10dca 0x11140b186790aea) (w 0x15d42f585a90b5a 0x7244858b568823 0x22a443488c70c23 0x184443946d991c2)) (q (w 0x186c47e88b711a6 0x48c0958cef0db2 0x7fc2d684110916 0x376c3b38759100a) (w 0x23b42ba84130e1a 0x218c02980f1008a 0xb844ee897a8823 0x276c3378e4a8827))) (q (q (w 0x3eb40e4812b0b0a 0x13b47fa8ff100e6 0x72617088b111e2 0x11438685df0f4d) (w 0x19bc1b389e88bbf 0x16b42458fad1f5e 0x7fc2ef87ad100a 0x104c38681c90aea)) (q (w 0x104447888b1123a 0x11435e86c905c2 0x726431805301e2 0x7464f18a0903a1) (w 0x1e12208c3411689 0x323a209c9171bb6 0x177e1dc83b5073a 0x10444a183410825)))))) (q (q (q (q (q (w 0x72022c1c9008a 0xd405f41c9955e 0xeac44f44138072 0x12fc27a4611808a) (w 0x223444346d98afe 0x1cfc30b8623112a 0x11444f888509da 0x11444986110e22)) (q (w 0x1c743a481008c23 0x1141d541018436 0x404016831a8e7f 0x1b44065813114f2) (w 0x28245808d03154e 0x210441a873b13c6 0xb8436589330746 0x1cfc38885851112))) (q (q (w 0x14c44986111102 0x3bd2029c045113e 0xe0462f4131840a 0x227a308c4450b5a) (w 0x20d421c88870c46 0x14c022889f0d96 0x10e60228b0900a7 0xd044438ddb1651)) (q (w 0x14e0298439008a 0x27da21cc6a11e25 0xec601c80350762 0x1cfe17682ef10d1) (w 0xcfc7dd833f1479 0x1be41888bc88e93 0x1d9e7f483370df6 0x14a411c61d1331)))) (q (q (q (w 0x121c02f47498e92 0x2992243c3ff0bf6 0x2fa431c3a303ca 0x11e42f8488d8132) (w 0x12a430b8a6c91db 0x147c2e68beb102a 0x24cc46349038e22 0x40b454a49059152)) (q (w 0x24ce1b383710df6 0x24cc71c8ac914c5 0x282442087b7120a 0x8440f086cb106a) (w 0x2c3448182150416 0x1d243888053067e 0xf241e284e29207 0x64009801d087e))) (q (q (w 0x17345f588150952 0x269a499c7110a3e 0xcfc797892d1346 0x2a1c5808aa70da2) (w 0xed43d687af1412 0x22fc1d1858506e2 0x82c0f0890311b6 0x14c3a489330422)) (q (w 0x14c19f8c549207 0x253e3ca8c8a9297 0x240e481894b1335 0x21ac43182eb1505) (w 0x22ac10588c9042a 0x251402989330422 0x1d263a489031272 0x23ec4cc8349114d))))) (q (q (q (q (w 0x14c3a4852104a2 0x25f419f861e8e93 0x14c3a482e112f6 0x186458689728c3f) (w 0x14c30f833f123a 0xb843a4897d12e2 0x55c17087491582 0x2a1c508461f80a6)) (q (w 0x3c46a08feb0eb6 0x278c4ff831c8e93 0x218e3ad8759150e 0x57a453c603134d) (w 0x190c631486390c6 0x75456a81dc91f7 0x1a62481c09f2036 0x2b724a5c64b054a))) (q (q (w 0x2e640b249dd8d46 0x27fe1b880f113d3 0x33d478b86dd0b69 0x13a40718eb69497) (w 0x3c442418698949b 0x36f41484a5b8946 0x1abc36f8d451de6 0x292e5258a618c86)) (q (w 0x27fa541c0d5023d 0x361a54ac1f30466 0x33d45388ddb0d5e 0x1a9c7fe4aa78c86) (w 0x3622564ccf51567 0x10fc1e44ad58a3a 0x2ace55986fa9613 0x2c365028b211255)))) (q (q (q (w 0x10aa58ec38b1871 0xc2593c495091a 0x16ba018c28305ee 0xeda5a2c4950aae) (w 0x1a6216fc3a105be 0x16b4531848b05ba 0x218409e81dc96ff 0x11ec23b84a710ca)) (q (w 0x21947e28860971f 0x23125ccc2c705ee 0x3cc411388851f8a 0x252c34c83911732) (w 0x7840ff8201171e 0x1c0c1cc865d16fe 0x16d42ba870702ea 0x1cec5048a3f149a))) (q (q (w 0x1b2c4208835107e 0x1a9c3218e23062a 0x1b7436f86d10d62 0x2316538836719ea) (w 0xca6615832909d1 0x16d43388fb711fd 0x238448b8b1d0652 0x1ac435786a70c86)) (q (w 0x23145388cf50dba 0x23ec306893c949b 0x231652688c514e2 0x23fc58e866d1f6d) (w 0x231419485b51722 0x1a9c35786b10dba 0x239c3218cf514e2 0x231617b82908653)))))))) (q (q (q (q (q (q (w 0xc82194c32918a9 0xca451e4a4d81c6 0x2dfe36285f08653 0x1c048048be91a61) (w 0x1e841c084450b5a 0x1d8c493891909da 0x20d450489e31082 0x1c060fc883f147e)) (q (w 0x1d400c84a70189 0x8740be87d70116 0x44c0d68ba50366 0x311466f81b2971f) (w 0x2eb66f385689733 0x2fa25e4c0691cf9 0x1a45eb4bd180d2 0x28244f1900a97a7))) (q (q (w 0x20fc51f883517b7 0x2ba456e4be98d96 0x16b4636846310b2 0x15d45f44bf78aea) (w 0xdd417283b897d3 0x300e32e869686eb 0x175447d8fc31d2a 0xb141fc4c3b8c86)) (q (w 0x1a7c4eb83f98e06 0x15b42a385a893af 0x249419d8c3a988b 0x1d2c35886fc9877) (w 0xbdc481474b871a 0x24164828a8498af 0x190c690832518c5 0xc4701829098bb)))) (q (q (q (w 0x16d405084a70cda 0x317437e86df0dba 0x17841ec8d210412 0x126c43486430baa) (w 0x23fc4828a510b5a 0x22a40fc88e71722 0x282481640318c46 0x1b2c47d88350dfa)) (q (w 0x30ea482c6430676 0x103c25f84f315de 0x16b4222848b1be6 0xb843728be90b52) (w 0x2bbe49381570436 0xbdc72f838d171d 0x21a40988283013e 0x231c5288aef0402))) (q (q (w 0x63c5c889051502 0x44c47f85d50bd6 0x188c47386430062 0x1c043654031947a) (w 0x188c01888871152 0x14a43a5805285ef 0xbdc36484ed11fe 0xc4473859f0c86)) (q (w 0x167c19486c90e36 0x18044d540318aea 0x3d4073872e85ef 0x1c065eb872a8653) (w 0x17823a5c053112d 0x12c4482c45508a6 0x2e3e74683b895df 0x1a5261dc617116d))))) (q (q (q (q (w 0xbd46d34c5d8cee 0x3c44944c5f963a 0x103c8038df29253 0x2fa42d485ad088a) (w 0xcfc018440f8aea 0xa5432e8fc098c3 0x122c16e8e870d2e 0x111453183b50f3a)) (q (w 0xdc46228be90b5a 0x210439d87b703f2 0x278c6c7883f147e 0x1b2c41a8a0918ca) (w 0x363c2074be98aea 0x225a207c57518ca 0x103c0ff8c458c16 0x278c5048a3f17d2))) (q (q (w 0x1b2c41a883f18c2 0x190c17086e51fa2 0x13dc01883391962 0x35c08f440f8062) (w 0x103e2078de497d3 0xc620784f70061 0x30aa207c6670e09 0x53419b4667879a)) (q (w 0x31861b88dfc9857 0x3cba54dc4c11535 0x1c4433c8f691496 0x23fc6f28cb11497) (w 0x31f630580311326 0x2f12645c0310c3e 0x2f543954bc58062 0x98c6154bd581de)))) (q (q (q (w 0xa3c1458b1c9857 0x392419282788517 0x3bcc33784a30bea 0x2214147cb1d18be) (w 0xa2c13986fb068a 0x30e262fc7110716 0x1ac47918a21110a 0x9cc62f86a70d5e)) (q (w 0x2886388838b0516 0xe2c1458273051d 0x1a9c2f9428f8e22 0xa3c33786fb12b6) (w 0x2884645428f963a 0x2c5c5e28c7d09da 0x3c741474a2191ce 0x1141c5828b04e6))) (q (q (w 0x1c444738a2102ae 0x2f1463e84ed162e 0x9ce37b8dd8808b 0x208a145c03118a9) (w 0xc41458c8b1c12 0x28f2018cc7d008a 0x3ed460c428b9b96 0x1c442ea8f2f0c86)) (q (w 0x11463e8afd147a 0xc414580311916 0x322a018cb91008a 0x26c2018c0310672) (w 0x183c48b40459f36 0xbc439487968517 0x3e0c3078f6a851f 0x1bde2468c9e8717)))))) (q (q (q (q (q (w 0xa02510c39d14ed 0x3b1409842818062 0x212419e80529723 0xa04386838b0d7a) (w 0x1a9c7e7428196da 0x212630e89b48717 0x2cda5b6c2130b91 0x743ea4bc586e6)) (q (w 0x33b260cc0190026 0x28ec4264c399072 0x317e676893e9477 0x319263ec623124d) (w 0x188c5444c8b943e 0x25da544c3431372 0x32ae07180f9102e 0x21dc45d80f31fc1))) (q (q (w 0xe8c46b820d040e 0x20d43b18a090e0a 0x26e44bb86cb1082 0x18ac2e185170a22) (w 0x261c54488990c4e 0x21de78884a30e22 0x26e2656c12302c1 0x145c6d74cbd8c3a)) (q (w 0x32f4670c6c719bf 0x21de4c38877136a 0x17541fd866d0bf5 0x249c4d589a104b6) (w 0x1b1c311860b0c2e 0x32f63368c208bf7 0x17ee30e85fb1369 0x2794676833d127d)))) (q (q (q (w 0x235c1d1870510ae 0x26ac1fd850702a2 0x189c31586250c0e 0x26f42fd89b90a2e) (w 0x128c38985c299cf 0x145c67389b519f3 0x261c43b85fb1372 0x21de69e87d48bf7)) (q (w 0x339e28b84c31aee 0x186c67fc341124d 0xcf41b9893e9a07 0xe8c0f48b369a83) (w 0x26f431586251a82 0x35165058cec9a83 0x373449f83990e0a 0x1646b986b9067a))) (q (q (w 0x18ac31287d502a6 0x16671086c70c4e 0xcf449f80f91a0d 0x33b41b988510e76) (w 0x30641ee833d127e 0x5443b88dc30d6a 0x268402c8d4111ae 0x388467389771a06)) (q (w 0x1b1c31586250a2e 0xce463e4059937a 0x6dc0dc815e8fab 0x3a643ea893e8373) (w 0x26f4365883713ca 0x2a2444c80591372 0x143a02cc5fb130e 0x1c4458e45fb880e))))) (q (q (w 0xe6419b8261172a 0x1b2c41a8a090e0a 0x1b1c313862b120e 0x330c41a4b95861a) (w 0x54446b86cb0746 0x26aa60cc6270c56 0x249c60c8b950c1a 0x6dc6324b958672)) (w 0x1d8c504815f0e0a 0x235c3658841106a 0x189c315812302a2 0x36f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1585320401323089945),(4,9224227824150619873437),(5,207993875794555024665588318212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,139102516093015),(34,136355549855864),(37,84929621543246900267909127),(41,1139537711398584407),(42,113260906021007),(44,1135030816054534230),(51,139096274690133),(63,756695457309204614),(65,5192910944804581848725343574360209),(72,8191075032088661450767),(75,9961593115210722435078),(77,106690655276233193636855816),(82,1387141674135879699),(102,10404224882845128286229),(105,12544200348019135275027),(111,117661972979867),(119,14942159953224739758086),(128,25388475337673277540712452),(129,10330559509787811454981),(139,6198795141428650868776),(142,959366236432547868),(151,2535563670042060196053857553784863),(152,76470978287233507569860753),(155,68914417101837637952241694),(174,15532302638996890222600),(185,1121523314164293729),(186,53330340913183),(193,999901932284960910),(197,64381941429492603098791988),(198,65893393982529255817584773),(202,240186060246653767126660317196),(208,14906410425567597207584),(212,6383316631413488566420),(219,7932780061766474473492),(220,10330604557878645956628),(227,8228094621026117386380),(228,9224371949235441213587),(229,125358352932996),(230,4612122917624860639254),(232,1022572326136232493918474911748),(248,10330307299411780313096),(269,548888),(270,7859159740101816459411),(271,1324114368627269638),(272,262474119626695511910847709250),(273,1139543211977056432),(282,131951999524894),(284,10773348923201055662084),(292,810742502202318980),(293,15790975927630359339028),(294,126459139391609),(295,9335137992517186986129),(296,1139547611097522392),(297,19949416080169151068422148),(306,1035923583082487942),(308,4868332964280174423327107244474504),(309,208915598770268),(311,1000345016164209719624771862536),(313,77682818994189793674821800),(317,6490650879656382460319024048816132),(318,224307217989731),(320,1139536064345866327),(323,2535563670948496279326199804018734),(325,98967321632820),(326,9335160511064878784659),(327,277330607474187983474303238160),(328,102266259734690),(334,65287897906426778783719557),(340,9445872479810987868322),(346,1067448230181314708),(350,1753254225954763819422961832527388271059811970501207703556),(367,175925014896672),(368,16979255381),(379,15435915365),(389,11953940565911115702276),(391,968373436358566035),(396,77380440041887594685456518),(404,15089733919008555704326),(419,84120693014568),(423,32038858743756181790359570),(429,1445708812874547232),(432,1108009767241474203),(433,14966907031),(442,1441176622521909277),(445,51177427936563469212387985891740778502),(448,1585320401255530525),(449,851279847053607069),(452,4612172457768705720352),(453,9335183037310157815970),(458,138551150149788),(459,116559507660884),(466,210013029621791),(469,131951596871704),(471,4612122914324513988628),(472,4422100143238535717972595182813317),(477,991299),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(490,1842034377115516977),(491,12027736550504854511622),(496,116561924366468),(497,125358017388676),(498,125358554259588),(507,262474421489161483201370275844),(508,945896811228035281817214500927),(513,72846599139315178533879943),(514,1135011022027194523),(515,126457663250566),(518,4464548962836026695700),(519,1720442134777544751),(520,136901278179380),(521,7674732831760427630725),(523,10330541510782464761876),(533,15053020595190753755202),(535,923326993851793540),(537,1842030525804879918),(538,932334193106534532),(540,1720550983542923311),(541,986377388634980484),(542,1720443784716410942),(543,119860593524899),(546,1585320401457225760),(549,1080990369707753513),(550,15385147574503235821645),(552,1387141674538803220),(564,210015110160455),(566,227056735150159),(569,128452427041132916653998094),(578,571993285661066193087746924678),(579,609136323133350497794323972231),(587,3579091732647842619412),(592,2271892347914856037619194541916176),(615,981902380739747986),(621,1139548161390158012),(631,1121518367436087446),(635,1040424430776098903),(637,1031448573777313925),(640,16644964520),(641,6198808653876867432469),(643,999917878962077846),(646,11363464594523139842073),(666,126035128804232467466305562),(670,3468267142023198670868),(690,616568497357503289397765062822),(696,12986944727088862855199),(701,12986944721041146249247),(725,29319919527919614859722784),(730,1031444175731146949),(731,131955623403604),(733,8412697199442136760468),(736,11807303344999421444116),(741,77379554490087314904318097),(744,15385134053259932745778),(745,186922681524277),(747,15436906723),(749,9445746397715199418525),(750,1121527164602957921),(751,14906410421716219404320),(758,4612122917624860950560),(762,130857387475110),(764,14021056788617746849869),(765,609136020754357694537386868870),(766,1117018059967438951),(767,139099495915605),(770,131956832239737),(776,980554900497293909559236362269),(783,1139537711398125655),(790,1585329197751697495),(791,2535576054278599099717986134999084),(792,15384967400829514850329),(793,138555311210682),(796,309519165997544756919495245870),(800,13429734148748914294828),(809,3579091732649117876241),(810,1135039063399366828),(811,1080994217999302828),(812,1135039063399170220),(813,1126035161941188755),(819,9445872506202756513861),(821,563017029335293981),(826,131957436039342),(827,131407076245678),(831,131951865307164),(838,1720513061868322878),(839,9224371956382870790301),(850,1878068121400131634),(853,7748506939101120293107818676068502),(854,130857387319462),(875,208915598639163),(876,188022595969046),(877,210013029638203),(881,140754200223957),(889,76473450434691451887886498),(891,63472786974336500707125209276466184236),(896,8215069155850157857294708054753286),(901,1035951067181613097),(910,1751936540138848260),(911,98967388880948),(912,1769950938648330244),(913,9335160511064878760114),(914,138555176222833),(915,34155733486812333420478472),(916,1751958533056086060),(917,1823994134176776196),(918,1531279404817883156),(919,1842008532686258180),(920,7748447747163028619411),(921,117108659953811),(922,9335052420825128099997),(923,117658348167263),(924,4612100396326377136148),(925,3547445),(926,1769972931565568044),(927,92368641335345),(930,3481873),(931,10330568516987066195975),(932,3468379728164115685401),(933,9334863232799689334808),(934,66526158282805),(935,130857387729071),(936,1106912743459423043588),(937,3252503),(938,25994340227052891329839108),(939,10293760624173689438274),(942,138553767297148),(944,3514649),(945,3547417),(946,12544222866021097578525),(947,633901773748859193205139406998),(949,3318043),(950,25691961333321128002977817),(951,3416349),(952,9187491976835109216406),(953,3514653),(954,3547421),(955,3383583),(956,3547423),(957,3252517),(959,2150158270771006118239079124811820),(960,3350823),(961,594278926303732231058777817224),(962,125356405588009),(963,9445746397715132317841),(964,3547433),(965,1135025313731870844),(966,14352044320389790793794),(967,15385147558008749203476),(968,14499618272979467206722),(969,8080520668986331078804),(970,1842030525603495980),(973,14794766178158820032578),(974,14942340130748496445506),(976,963862685744357416),(977,122060220833945),(979,1860113650837889111),(980,9150589481488032718968),(981,9224493560170953719986),(987,3547457),(988,3219805),(993,3449161),(994,3481929),(995,3514697),(997,423386195876323335),(998,124826092304153396034289690),(999,1441184868859117585),(1000,972895731307823239),(1001,3318109),(1002,12147695723),(1003,756685010740740136),(1004,1026900988382969956),(1005,954843394345042004),(1006,1441256892508053536),(1008,1265562078530797588),(1009,1711436586065559605),(1010,1787965337157812228),(1012,5192910949640395825658302993506424),(1014,563003285574426694),(1015,3514711),(1017,1134987379439861884),(1018,1080944183911415920),(1019,2150173130585465956269840052797468),(1020,963850593599782998),(1021,122113314206249756928679968),(1022,1035908187637710950),(1025,981897982155882520),(1030,125358554021972),(1031,1008886589873487968),(1033,810728206269186100),(1034,9445872508950864920789),(1035,123709488275604),(1041,131956428709984),(1042,67076719509535),(1044,3481969),(1045,51177427936563469212387987540404125700),(1046,3023169),(1047,227056332455986),(1048,67101729398244386517729422),(1049,1117012568181407864),(1052,3121529),(1053,3449113),(1054,633898146196754211053176610961),(1057,887298197302730884),(1058,1116976830361927800),(1060,16107118699),(1061,127008761233574),(1065,8301958157414907936913),(1066,544997681345593361),(1073,232759023736076107084845989908),(1075,116561924366501),(1083,7969952822021676122219),(1089,15053034108739421585474),(1093,1878069770868924493),(1094,62870046294216368882516103),(1101,1139534415481462938),(1106,9187514495383337353363),(1107,1117018059967356969),(1110,11806479210458009477145),(1111,9445818464106740195533),(1121,563017030140674077),(1122,8892168410377017901201),(1135,60479649480735),(1137,279245718563225617),(1139,15302197369),(1140,131956429095008),(1141,981901280825409620),(1142,9076838540037863366854),(1143,123314344747336099095494722),(1145,1153060607123431581),(1147,981897982156251301),(1149,76473450461726243993059496),(1151,15436415097),(1153,37222724788103240020365959704943403144),(1154,125909249695949),(1156,66524480274463),(1157,9445872508950126370961),(1159,1535760461839237140),(1161,1080949679388434460),(1165,7859069664260307075112),(1172,792374722762038360430596038681),(1177,9335137992516583030937),(1184,8302039248048467902494),(1189,77380587593335930254500013),(1191,277332120402588641210264829996),(1193,125354929758238),(1195,125358553636948),(1197,140754468757692),(1199,69823657410009289765077124),(1200,98966516506685),(1202,9445818456959444779215),(1204,1116972980930379896),(1206,125356406153268),(1212,1153060606586691772),(1220,981902380337037398),(1227,2213825479221123907592),(1233,11363649245956354228265),(1238,4612194981814290841648),(1243,126457663250575),(1245,1711436586065633325),(1247,125354794885148),(1251,1540287703718486098),(1252,12618036870511105556559),(1253,139105000063037),(1254,1589788262325731348),(1255,29319919527889374464344072),(1256,210015110283326),(1257,1540282755446382614),(1258,1540287703248216083),(1259,115465919294318281243648078),(1260,28412966809682178847457300),(1261,28412966809682178847457288),(1262,1540284404713701427),(1263,12618009843414641926169),(1264,11363577188362316300313),(1265,3383639),(1266,3416445),(1267,37782916796576829731733536),(1268,18135842811238431282331656),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,68009604521225754697244822),(1272,1720442135448969278),(1273,138553766936697),(1274,837758051981418645),(1275,65892360838755939798630540),(1276,116562259910788),(1277,3468379716618840866835),(1278,8523156959461079302276),(1279,1955517018993930215432),(1280,56825343386650579300499484),(1281,9187491977934352736390),(1282,16108011561),(1283,125909249663140),(1284,3383679),(1285,3137917),(1286,563000536795152415),(1287,131957436039345),(1288,1387154318519672857),(1289,119858781192347),(1290,194071185047614),(1291,76471790025011701868167220),(1292,8744711522236567945300),(1293,140754468921580),(1294,210014103650355),(1295,3137657),(1296,262470492037476332793527386156),(1297,227799103071384259407772860436),(1298,209460992016416),(1299,2271904730338006202848682145497134),(1300,8006643616846426308648),(1301,1589822351347335190),(1302,4501501003276764282912),(1303,1724931989905735712),(1304,176479804309566),(1305,3121461),(1306,3416405),(1307,436896998315434013),(1308,1139543212245663940),(1309,3121273),(1310,16107503737),(1311,3514721),(1312,2892097),(1313,1445708813008764960),(1314,2629941),(1315,210015110414430),(1316,3449173),(1317,9335137994716412027049),(1318,1387190602873348132),(1319,29319845709414273399390228),(1320,2891897),(1321,210022760923198),(1322,2892085),(1323,210015110414398),(1324,122105677222671446645841952),(1325,633901773564598942792666185888),(1326,3137857),(1327,3407993),(1328,633901773933556344464017268898),(1329,66524480405536),(1330,66524614623264),(1331,562997785398607903),(1332,57429843203460139597349006),(1333,18740564052032768300023828),(1334,1026940575633997924),(1335,8191075032089131950227),(1336,1153060609002873020),(1337,262472608100405039659508817964),(1338,544988887534665760),(1339,262470492037476332793191841836),(1340,140754468945981),(1341,633900261816902501809832304760),(1342,210013231210558),(1343,65287861030954679141539975),(1344,6198831172421740118044),(1345,6641530511650326749316),(1346,10268082216),(1347,3416373),(1348,1253483),(1349,1153060609002676412),(1350,2793781),(1351,6247244631740855176926266120110086),(1352,86871619936289),(1353,3514709),(1354,3726481016211514793992),(1355,3449209),(1356,1585329197751697433),(1357,1540282755445891091),(1358,544983389372448788),(1359,68010047053911997807755400),(1360,8302007728899599098006),(1361,549486988798189593),(1362,9445872508952140095696),(1363,9445872513350387933352),(1364,1139532766213980314),(1365,15384967400829514850324),(1366,1819512527466643500),(1367,1126021967331434643),(1368,12617996332616565071879),(1369,9445872513349314060476),(1370,1540287703248683030),(1371,703187724824897537175839735820),(1372,1531279404817883218),(1373,563017031751532604),(1374,138554572243065),(1375,1711436584387518493),(1376,136903425425432),(1377,208915598639164),(1378,208915598770236),(1379,8302007728900203405472),(1380,77380587629366377950486741),(1381,1116979577060319319),(1382,16710533144),(1383,226503556562976),(1384,92368640614409),(1385,563000535117430816),(1386,1153058408905744532),(1387,554661822473859659052858130574),(1388,9076816018191502762162),(1389,4612122896731656716317),(1390,1540284404713799750),(1391,1387154318989631508),(1392,1126035161941164199),(1393,1040457422299537541),(1394,972895731307806868),(1395,210564866080828),(1396,3449175),(1397,29319919505397767626555414),(1398,118761551274131),(1399,8855468603955100655822),(1400,92369178206232),(1401,175928370397215),(1402,32039670540121858879045636),(1403,12544240884268098887705),(1404,4612122915425703395350),(1405,9298240002969432588484),(1406,1139514621721690274),(1407,1441220603456757785),(1408,210014908899359),(1409,1589839396126556220),(1410,37783433305410893599178784),(1411,76171182104325592368906373),(1412,65894242622850078675615876),(1413,9224371956382669463709),(1414,16108011688),(1415,1139536614974398628),(1416,1139514621251829917),(1417,4501442454832206561312),(1418,33551491928950896100589612),(1419,16107995257),(1420,136900472274968),(1421,1126026915603955899),(1422,9445872508948314439842),(1423,1108009767845683387),(1424,126455112409128),(1425,2287666510258040471572),(1426,1531279404348096532),(1427,15053020599039849799746),(1428,125354526449688),(1429,72845455256526777146785932),(1430,37783433305411993916112928),(1431,67102393467518591576490129),(1432,1153054011731607725),(1433,131957435981998),(1434,77380550699847784177729740),(1435,4612235516959716245536),(1436,4612235516959112167456),(1437,810733705034899477),(1438,117659019386966),(1439,117661570228358),(1440,131955758006358),(1441,118761685950612),(1442,1585320400316006429),(1443,1711436586065731629),(1444,14020088513050473570349),(1445,1031443076219043973),(1446,1950076232515354632),(1447,562996688168656916),(1448,4612235505416387600413),(1449,549697972062271710891632468118),(1450,9261373529272213880982),(1451,72846303802253867834663062),(1452,125356406538292),(1453,138553901154425),(1454,12544348967910376710169),(1455,563000536660877332),(1456,563000536660877337),(1457,563003285439946777),(1458,75868175800576053846638739),(1459,136900472373288),(1460,9076816018191838306482),(1461,131956697530468),(1462,9445746397715199402129),(1463,125358687567913),(1464,115456917283210310982418476),(1465,1085498366040080493),(1466,72845455265533977341075592),(1467,7047079607510927409172),(1468,981897982156111924),(1469,131953475354665),(1470,131953476304948),(1471,130857387704518),(1472,54407860551667615931891737),(1473,1783483730447679532),(1474,37783433354950489835978772),(1475,131956697530480),(1476,16107995177),(1477,14610298737421724516418),(1478,37783396411923846161670204),(1479,96725429033764857116467232),(1480,626470506182159633121891483793),(1481,136903627808916),(1482,9335065929422839160939),(1483,1261083214357930004),(1484,564565040150818899974614655124),(1485,138553766936617),(1486,15384967400829044949012),(1487,11363577184513824161817),(1488,1445673074249875464),(1489,125356406087732),(1490,6936696433977102311557),(1491,1265564827779727392),(1492,29319845686869884097691656),(1493,1139536614974136484),(1494,2515281262251981731506388558430236),(1495,1265558230038773780),(1496,138549740404849),(1497,1261030437799796756),(1498,1720442135448969310),(1499,105015038812318),(1500,1540284404713824326),(1501,1585320401457291293),(1502,12987070831177568067609),(1503,125359358738473),(1504,309514329408786528776199782420),(1505,68727597662268),(1506,4612235516959716188192),(1507,3579060201952221798408),(1508,123615875086324775648419849),(1509,12819210398),(1510,2629913),(1511,1261030437799796758),(1512,10330361346456203501573),(1513,10330415394599735599109),(1514,1002816059063645395572853194758),(1515,10330415389651463372805),(1516,1121523316177813670),(1517,124834577819939200553312288),(1518,74357239914028594649227462),(1519,9076811514592278274246),(1520,118761685827731),(1521,1117010915222388856),(1522,27808430103891370167140360),(1523,6936754985170774499476),(1524,6641530513299661299844),(1525,1153045214162182304),(1526,77380144799408473029337248),(1527,9445746396066469306528),(1528,14020088513050473963580),(1529,9445818456959444689056),(1530,8781442908838572581009),(1531,106389973568538350619058208),(1532,66526292205593),(1533,936861431831044165),(1534,1720437186371412047),(1535,9076811516241478590614),(1536,945889562248446120847043346463),(1537,1085497266528452719),(1538,1108012517093875847),(1539,1031448570488758405),(1540,77380587521266241387331744),(1541,544983389372465174),(1542,131956697530489),(1543,549697367230418014353709252753),(1544,9076816013242291151026),(1545,72846082459336082153635976),(1546,139104060145787),(1547,1724930340168548374),(1549,8892344070006422151300),(1550,1080961229026295973),(1551,1117019159479066665),(1552,1108016365720871110),(1553,562997787881807901),(1554,210015110225951),(1555,66523674968095),(1556,1130533264211607716),(1557,9076838520244573298823),(1558,1441214007192395808),(1559,1139531116677685405),(1560,1531277205727518788),(1561,123709488275652),(1562,1585320401255964704),(1563,10330559504839942021139),(1564,1697925787183579189),(1565,125354795540508),(1566,983009019136208714960300400665),(1567,12987070831176964505632),(1568,208924121587772),(1569,1711436585461653564),(1570,126454038732824),(1571,208915598762076),(1572,7969961827575153287318),(1573,229256563884124),(1574,9150553421901131186296),(1575,210014908588079),(1576,210013029539887),(1577,1261089811427696648),(1578,123156577591392),(1579,40047537162667575893057693577821429896),(1580,14020966716625668907040),(1581,1697874653382606856),(1582,77380144848955764907573422),(1583,14020336212679850819691),(1584,1441185969176043549),(1585,8707903660211597377704),(1586,25636462686),(1587,25636356155),(1588,118211795779732),(1589,1711436586065559597),(1590,14094897806459651350560),(1591,175930249535520),(1592,108312969494662),(1593,1441220604194979871),(1594,1441184869127495697),(1595,7708216907519667890909368912805932),(1596,118211795386437),(1597,26296092093637178211598355),(1598,11275280491),(1599,9076766462650535428255),(1600,1441178272192004127),(1601,25636487227),(1602,72845418376549429549342860),(1603,210014103625815),(1604,2271899778577775274351287710793772),(1605,8121049182),(1606,1589788262325731336),(1607,1819512527466668073),(1608,132506655146159),(1609,238052656504864),(1610,136354743648297),(1611,15302303785),(1612,74961592143371466978656376),(1613,210560637960224),(1614,549490835746947104),(1615,7748142940296344128765738736795692),(1616,1531292599561445461),(1617,2287666498711490576404),(1618,1445673074249859080),(1619,15975263196342934249477),(1620,9335115446478148223133),(1621,8302003165916611944469),(1622,1261090910469521416),(1623,136354743648359),(1624,15436906617),(1625,1139547611097391317),(1626,1261055726500126740),(1627,68010268423848631332905102),(1628,4612122919274463854624),(1629,14094852763865636397081),(1630,9076883578784258318534),(1631,14942340134597927993410),(1632,14610298741271156064322),(1634,12987070831177568526368),(1635,1585335794821480477),(1636,29319919473846178935898120),(1637,8523395679381877997718),(1638,1080990361252044841),(1639,262472003526792244406432153644),(1640,29319919527918515347783700),(1641,968389929234120836),(1642,7564011834922329342097),(1643,3468258130974243807252),(1644,72845455265533977341075596),(1645,53198639737299335484866695),(1646,495447639278747679),(1647,1139547611433017559),(1648,139104932864215),(1649,130307430326404),(1650,1477290084553752584),(1652,7674638256168252850309),(1653,11363577188362718978073),(1654,1711436586065690677),(1655,1585320401456799761),(1656,6198822165229935296552),(1657,1139548160853377249),(1658,1153060609606951141),(1659,50780751195580227617062952),(1660,9187564039927511056591),(1661,40878426359450087458638480498427609236),(1662,9076811512392851906713),(1663,16710983720),(1664,29319919527919614859411478),(1666,9076798002144061571225),(1668,37782510954696409440813088),(1669,131404995559591),(1670,609136020532996765652402487430),(1671,1013429776952729733),(1672,9224371956382669693087),(1673,1008898681883779112),(1674,120410819035284),(1675,1085493419445756077),(1676,131952670613544),(1677,6198813158030546354216),(1678,124808865546388),(1679,1585320400987488287),(1680,129757876101284),(1681,563006584780415061),(1682,129757876101316),(1683,756692158707171368),(1684,9076770979996407218326),(1685,1121523316177813639),(1686,1121527164602982497),(1687,1261055726500126728),(1688,56826646987983072070380302455355416580),(1689,1035925232349929606),(1690,1139547611097399511),(1691,57128128270896396512624776),(1692,68727597809726),(1693,9224480049372071608498),(1694,118761551708293),(1695,27808430103891370167156756),(1696,1135044002475925529),(1697,12544222866020157857817),(1698,1724947384947802165),(1699,15302197411),(1701,2150175605558518084890695901233196),(1703,68009715161149554038136982),(1704,1153058410315129045),(1705,67103094659984316997820566),(1706,1387155418031472669),(1707,299613529620373550697803882517),(1708,4612172460519766794272),(1709,8523368657784919343254),(1710,887308094182588581),(1711,8449626707038980866180),(1712,1031441426750275717),(1713,9076770979996205965462),(1714,175925887229977),(1715,36875853429412795251048468),(1716,9445818463005617553553),(1717,140754200355032),(1718,1121520016569286804),(1719,208915598639157),(1720,1585320401323089951),(1721,9076798002144061571207),(1722,8191327264457945718919),(1723,1121518367436087431),(1724,74357461301979076927676551),(1725,136905372737751),(1726,1139543212245663908),(1727,8449626715836684468356),(1728,9076770979996205637767),(1729,9445746397715736289437),(1730,977398225181523992),(1733,1139543212782297220),(1734,1261025489527685137),(1735,188022998622275),(1736,74357129229057803783684231),(1737,972894631594533017),(1738,118211795460249),(1739,12986944728738600050713),(1740,1130525566757953671),(1741,1441185969645789209),(1742,1040457422433755271),(1744,544953148775776264),(1745,1121515609998917656),(1746,3468267142023198539796),(1748,127008962543780),(1749,131956831363174),(1750,9445872495206566863053),(1752,68725181423645),(1753,9150292209824074612856),(1754,4058720597062372016160),(1755,1121514519010713753),(1756,72845344589573134576918664),(1757,129757741613093),(1759,1441205211233746973),(1760,609136020754362200886062203014),(1761,9076798003793396162710),(1762,8449559153044570308740),(1765,1139543212245655740),(1766,968378385436033174),(1767,1008928925903593630),(1768,72846488530926476014780590),(1770,98967322140813),(1771,125354527105048),(1773,9335174030110768922792),(1774,127008962560169),(1775,4612181467719021535264),(1776,138549807513624),(1777,15385147560759206117436),(1778,16108011641),(1781,14020088513049064284205),(1783,169882935812127),(1784,4612235510914549547037),(1786,562997787881627670),(1788,544953148775759880),(1789,544953148775776276),(1792,86441664369572614550798343),(1793,1085498366040055973),(1794,10330361346455935025169),(1795,1139543212379906212),(1797,419244493120719170420333786172812253347846),(1798,1139536614974202029),(1799,1008926177124515936),(1800,131957435777167),(1801,1031448573710205077),(1802,1720443784515035223),(1803,12544348973408069525524),(1804,193520556802065),(1805,131406002446470),(1806,9076838540038198575238),(1808,122060287959187),(1809,140754468831411),(1810,1040455773099204742),(1812,1387177408666705956),(1813,51177306242105847302383458256748167174),(1814,188022327492687),(1815,28412966877236173660692500),(1818,136354878750840),(1819,103915929854108),(1820,175925887238175),(1821,544968543817842724),(1822,1040455773166313607),(1823,119687567288493311217205314),(1824,8744770122914773704864),(1825,12986944728738600312893),(1826,1540278906819698713),(1827,130857387729065),(1828,117661570228361),(1830,1108016365720846471),(1831,1860055373164896318),(1833,1720442134777831503),(1835,15385039467769401614361),(1838,116561924366485),(1839,8707894651362471149736),(1840,8302003224201131188381),(1841,123709488275589),(1842,175925081923609),(1843,1860043277261791294),(1844,1107983376008601623),(1845,1441205211233648665),(1846,262473513614020486333089488900),(1847,28412966809682179250135048),(1848,1387207095547764772),(1849,14094852772111974023247),(1850,126457663250599),(1851,277331515939669825596911108140),(1852,18610530701354691351287750754771795977),(1853,14647106653327127003140),(1854,15089828501747556081668),(1855,117661570228375),(1856,1720443784716410974),(1857,887275652884635668),(1858,12986944723789992796192),(1859,222108462866476),(1860,972894627433619589),(1861,1031443076219117701),(1863,2251609936497483573855380341899308),(1864,12545173132139743846429),(1866,14094452012774811615326),(1867,846853755896435892686703214612),(1868,208915598762037),(1869,56826646987983072070398316851113418756),(1870,1387164214124453908),(1871,32039855025580842439712786),(1872,1108010315654938774),(1873,1040429382202810518),(1874,1108012517094375559),(1875,138550612819992),(1876,1387137825308483604),(1877,15053097165180512075842),(1878,1720437186371239983),(1879,59847953106111429574983815),(1880,119688268305299409180672066),(1881,1139543212245418021),(1882,1783483730783207455),(1884,725163654659670032),(1885,15089733919010300411908),(1888,626466879220458553219195666564),(1892,1135026966690889852),(1893,1035947774888738918),(1894,1085493419445690537),(1895,1085493417432424617),(1896,981897982156013608),(1897,6641539518845151330325),(1898,1711436585126035509),(1899,228702579818544),(1900,1387176309222187044),(1901,1819512527668027438),(1902,756690507694317608),(1903,8264952076524132671509),(1904,114859316620739711664037924),(1906,8855247886883912065045),(1907,8412526029114077519893),(1908,841892320200977537018154623016),(1909,9445872506199065510045),(1911,1040457421158785193),(1913,1085469776657326242),(1915,1540278906819698695),(1916,105014904504479),(1917,3136185199805092503558),(1919,1153060608197542061),(1921,6641507992001781465140),(1922,1008893737839919200),(1923,15089819494548301324294),(1924,1720442135448633391),(1927,11363685274753373192237),(1928,9335137992517187395744),(1929,1720550987703746607),(1932,1116980128896811128),(1934,15302156409),(1935,562997787680301081),(1936,1116971880478351369),(1937,9076883578784056729766),(1938,9150598490336890331256),(1939,9335137992516784357521),(1940,9150598493085333971064),(1941,136354877866085),(1942,9335137992516180377759),(1943,1139548160853319905),(1944,9445872502350774812829),(1946,8449626715836214706308),(1947,2150175607069896720337864199553028),(1949,126459138941028),(1950,2213825484169194709012),(1951,1261023840260243476),(1952,67103463518288104782012566),(1953,76171182104325592301797508),(1954,619039843447665090482360778939),(1955,1261055726097432583),(1956,127004733988935),(1957,85772108308513),(1958,126033652911562739270451205),(1959,2535563671855448907461402672087084),(1960,262463237929012188374643032068),(1961,508939744919584785),(1962,74958714018894318900813844),(1963,15385471813333629181972),(1964,72544072604061986840633494),(1965,9445818456959042035872),(1966,126459139850336),(1967,2287666498711490560008),(1969,1535745066797269000),(1970,8080394567646874599564),(1972,139103590178928),(1973,126459138850857),(1975,1080987062784229417),(1976,125355600699432),(1977,1153045213558136992),(1978,117661570228367),(1979,9076870067985174937806),(1980,75264487784653366614147207),(1983,32039855016569794759639046),(1984,1121523315975774305),(1986,1950091627557322772),(1987,1391626030229389320),(1988,131952670466088),(1989,131953475772468),(1990,9445818460257040064688),(1991,1153060609606852813),(1992,136355549839480),(1993,125355667783704),(1995,1873550777609060432),(1996,9150648017835143397476),(1998,127008962388143),(1999,9076879075184429351078),(2001,136354877866025),(2002,136355548954665),(2003,136354877866097),(2004,9445872508950126633136),(2005,933438829734488251446155485205),(2006,9445872508947844579485),(2012,34155733495824480947347476),(2015,633898146602641133520477913256),(2017,8707894651362471190696),(2019,139104060399804),(2020,8892402629995650212007),(2021,1121519467081941204),(2022,74959046177398833338679416),(2023,76473819464168312482922658),(2024,126455917781044),(2027,68009751991577410062631048),(2028,126454038077464),(2029,9445854485755523735705),(2030,14906410421716219428896),(2031,126455179427864),(2032,153933305774097),(2033,9335137992517187002513),(2034,9445818463005818871977),(2036,138001461330070),(2039,131953475919924),(2043,125355601100824),(2044,860289795288826018),(2045,7748752015258965038000574357143584),(2047,1031448573979041925),(2054,1107989973079081011),(2055,122113314174698170049962016),(2057,98967321780276),(2058,7859159740101682143365),(2061,512564606734553706001419346056),(2062,534854480019622002423021846660),(2067,136354743648369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2617527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306636482670695 0x5941e980430ea9 0x159c1d684dd02be 0x1a946aa831d097a) (w 0x25743148421060a 0x20dc51a873b0dca 0x6e42c488010f72 0x1d8c313862b0e0a)) (q (w 0x319421384291082 0x25dc36588351412 0x1b1c65581b717fe 0x226402c8b95127e) (w 0x6e62cf89871512 0x108612d860b1355 0x306449381b9066e 0x20d450487050732))) (q (q (w 0x24fc65581b70d96 0x1b1c313862b172a 0x1644c38a891132 0x6dc66f89b8836f) (w 0x1664c386c700b2 0x26e438786c70d9d 0xe8c5e241b79916 0x6dc6a041b983d2)) (q (w 0x287c52344279132 0x6dc4de84271372 0x322c4dc41b78c4e 0x164446b81b70a2e) (w 0x261c54480590ad6 0xcf43ea89b880b3 0x26ac3558848836f 0x28444de88bb0c16)))) (q (q (q (w 0x373418286a519da 0x18a448386250842 0x20dc4f288410e76 0x189c31587050732) (w 0x31942be88d702a2 0x226436588351412 0x6dc49f8c7d132a 0x10864c38a8900b2)) (q (w 0x144c5f087d110ed 0x376c4de44278986 0x159e3128d590853 0x12dc26b85510851) (w 0x15f446b81510a1e 0x18844da85670ad6 0x7fc0b2875b146a 0x25dc07c861b1342))) (q (q (w 0xd044938073084e 0x109e4dc893f0d8e 0x2682214cadf09ad 0xd04493861b1bb6) (w 0x26d43108cfe8acf 0x25dc5b189bd0ace 0x15f446b815109de 0x26d22c4c93f0ad6)) (q (w 0xd044938ddb0c42 0x26f46a28c648d57 0x24fc31586250d56 0xf1420082f68d57) (w 0x2e4c69e84e30216 0x25dc45d84c30a26 0x18944f58d590ab2 0x26d217bc62b120e))))) (q (q (q (q (w 0xbdc4de85670c26 0x7fc2c486ab1342 0x57a17bc9b9084e 0x108417b442781f2) (w 0x226402c8995036e 0x2cb202cc9871512 0x33b20dbc55906fe 0x153408044218c6a)) (q (w 0x86c3f28b8b1d62 0x267438989c28203 0x16262c685c48acf 0x1aae2c98d530b89) (w 0x16b23dcc145066d 0x165c20347d58402 0x3a5a400c5090a16 0x1fbe3b08a930fde))) (q (q (w 0x3741ab819d0311 0x205425a48498382 0x25f443bc431086e 0x3cbc3618e349177) (w 0x226c0e084b51b86 0x10dc45d82e1131a 0x8342e186dd0862 0x18044c148bb8b8e)) (q (w 0x9447978d35130a 0x1b742188437096a 0x20b6416868291af 0x94450c860112e9) (w 0x10dc25a88770cf2 0x235c03386e50862 0x170c36e88bb0df2 0x255a033c5c7041a)))) (q (q (q (w 0xc425a88bb9e5e 0x1b74218843705c2 0x12d443b88ba920f 0x1b74218843710ef) (w 0x215642a898a9177 0xa424aec6171305 0x39d420382db002e 0x10dc6e185070d86)) (q (w 0x3cbc348868712ba 0x7040e281c3096a 0x241c2188437030e 0x170c2e3820d00ce) (w 0x1b7437c86fb0566 0x2154797895c8383 0xd9c0e0889b10de 0x19c48386dd0df6))) (q (q (w 0x170c2e3820d03c2 0x141c00a840680cf 0x1bec1ab88490312 0x1b0c0a28dc28313) (w 0x844033889b0312 0x257436e84370b8e 0x10dc10a84b51e5e 0x171c2e186dd0862)) (q (w 0x67437d41c185c2 0x67636e85c71136 0x85c0ce82e112b9 0x3cbc0e080670b8e) (w 0x7062e184af0dba 0x262a0e1c3350be5 0x1bea10bc2e10c3a 0x6243618dc31092)))))) (q (q (q (q (q (w 0x84c10b889b0313 0x10c421b81c1096a 0x19c2e385c30dba 0x1b7421b81888383) (w 0x67444d80670b8e 0x67625788d68313 0x262c6b586071309 0x170c0c4898d033a)) (q (w 0x21da0cec1c105c2 0x1b742188437042a 0x7060ce85c30b8e 0x24dc2a0838513e9) (w 0x1b7401884c509ca 0x223c5fc896e842f 0x1b7437d8217119a 0x6242e380670382))) (q (q (w 0x2fa42a04189833a 0x16dc26284e51a7a 0x12bc1098189062a 0x170c36e81c11176) (w 0x27d20c4c19d0b8e 0x1314272854106ae 0x1b0436741c18dba 0x62437d81c112fa)) (q (w 0x67403385c70dba 0x6260f4890880cf 0x21920cec04302c9 0xcda0e0c1fb03d2) (w 0x2bc444e421780ba 0x16de809894486af 0x1a4649a82e1126d 0x212601882e10fb5)))) (q (q (q (w 0x130c2888e632039 0x219623f869890ab 0x397a43bc623123d 0x101a156c5e3055a) (w 0x30ca44dc4750032 0x6400e843f078a 0x10fe2558d0f11d6 0x19a2e5c58f0b95)) (q (w 0x1a9c5aa40678b16 0x54c0a583c49177 0x291c7a484f291af 0x241e35e8c2091d7) (w 0x10aa4aec5b509c5 0x15d400284450a8a 0x7fc3ca86d318da 0xc4c0a580e093d7))) (q (q (w 0x7fc53249f58996 0xf1c1e485049433 0x20f6106883c943f 0x291a544c37102e9) (w 0xdcc0ba4b559f02 0x2f163078974972b 0xe5a4d6c2ed1359 0x1f3a1cbc9730682)) (q (w 0x15ac5234be183f6 0x1a8421085e897d3 0xdcc190831d045a 0x10b42298dd08843) (w 0x278c5088ab49833 0x3cfc3ad8759150e 0xdcc71d4c2181e2 0x89c11585f698fb))))) (q (q (q (q (w 0x32ae3898d6a9917 0x2442661c6030fb1 0x3c72673c8850686 0xa241128b331c0e) (w 0x1fe436185f30bee 0x6c00889151092 0x2126113822b002e 0x1b0c11483990f71)) (q (w 0x197469c47b9844e 0x89c11586c30be6 0x1ee648088490f72 0x8ac11380171c39) (w 0x24043dc86c51093 0x33fe22787f68f73 0x340e11582250bc5 0x339c442860b0f71))) (q (q (w 0x89432185e68f73 0x125453b48858456 0x341e25e84d699cf 0x281a6a0c475080d) (w 0x3a1a503c22b044a 0x18744b44d45997e 0x353630387fc9a93 0xcaa6a9ce4f0f59)) (q (w 0x20da08ec8e5023a 0x1af42b24c4b9896 0x89c33c8f9e8acb 0x8ae35e82890456) (w 0xa264bc81a50b99 0xf8422d8453018d 0xdcc1bc811c92f3 0x89400b822906ce)))) (q (q (q (w 0x6c1158d4c823b 0x19d2114c0170022 0x7ec1dc422b885a 0x7ec7024d8785de) (w 0x441148d489b13 0x2ac2114c0170036 0x158c39584bf0afe 0x3d407c80f101ce)) (q (w 0x3dcc59f4ab18fa6 0x369e0a88c0e9b3f 0x36be35f85170a09 0x2a8628c813f1541) (w 0x36f607480f70e55 0x17dc2f882d30ce9 0x139e28984e685a7 0xf2c33c86bd05a5))) (q (q (w 0x35341148435078e 0x179c1558be69a9b 0x35346a445e7856a 0x352628f84ea97cf) (w 0x35ca6a6c58f1ae5 0x7b45334dc78b16 0x3a1c7568aac9b93 0x1c8607387209ba3)) (q (w 0x3b823e7c2010f9d 0x31ea6e9ca8713ca 0x29da63dc0e70466 0xfa44ed4dd98ac2) (w 0xfec65e4ddb8ae6 0x27fe0f989fe9bcf 0x11ee063847b0179 0x370a6f4c6450bc1))))))) (q (q (q (q (q (q (w 0xd6c3e74ded8b2a 0x1234575435b8936 0xec2734aeb8ae6 0x3732273c4c3007e) (w 0x196c12d829106be 0x1b0c0a58c910626 0x17c424185049be7 0x120c2834df78d86)) (q (w 0x1acc0704dfd88fe 0x1b0c1fd8bdc9bff 0xa8414d8a6297bb 0x38262ea884a9c0b) (w 0x29ba70ec7951105 0x10140d94a6f8406 0x7dc1dc44058356 0x162c6e14e1f86f2))) (q (q (w 0x1cec4f284209c4f 0x16d2718c841106e 0x44c6a44e338b2a 0x240c1638eae9a93) (w 0xc82481c09915ae 0x24ba71ac297052a 0x18344d94e3b8c1e 0x278c5048c009c97)) (q (w 0x29dc6478c809803 0x15c424a848d0f3a 0x204436b8c590b5e 0x1d843b189e50f6a) (w 0x1902640c5510eb6 0x328436a86e918d6 0x125424c848d1716 0x279451a881b0aa2)))) (q (q (q (w 0x316475a83b69943 0x32842d788110f6e 0x15444f286d7191e 0x16bc2b88b269943) (w 0x1cac3978ca1100e 0x30dc0818bcf0252 0x15440ff8c81187a 0x294652885ae8207)) (q (w 0x25122fcc5510bf2 0x32fc5564b278d96 0x15d465c4c8185be 0x187438f89169943) (w 0x183c49e471f8c42 0x59c23a85069973 0x59e2c78beb0b86 0x2b4a727c6b919f9))) (q (q (w 0xbac6e44e518746 0x14c2908d6a9b93 0x396616b82909cab 0x24f472a870d16f5) (w 0x13b434889170516 0x3362145c341128e 0x396e0458e55895a 0x3f82746c4ad1f51)) (q (w 0x250a5d3c49b174e 0x15f46da4e938e3e 0x53c0a48a1e9d2f 0xf3450b414992be) (w 0x3d8c2a98d4315ee 0xd0448b8073128e 0x245c33c860f03ea 0x22ac0ab8b3b0682))))) (q (q (q (q (w 0x3ab439389429d5b 0x1cc0ab8b3b0aa6 0x22ac0fa8341122e 0x3ab61a08b7c8e4f) (w 0x3ab2758c00d023d 0x1c9c49a85131a6a 0x1c9e4a3828b126e 0x245a75aca8309c9)) (q (w 0x2dea75bc3411972 0x222428d8eb704a2 0xa2c49b89470e4e 0x3eb2128c341122e) (w 0x2d62145c8e50cde 0xa2c69687278682 0x251c1288ead0e1a 0x9461a089171972))) (q (q (w 0x3e2a145c2970769 0x251c38786911592 0x180449d82511272 0x1afc28b86ce9593) (w 0x94449c870f1592 0x145c6b54ac9928e 0x2b2449e8053126e 0x94449c83430e1e)) (q (w 0x180449d4251928e 0x2d667e889449593 0x1a7434d82b31cb1 0x5445ff4b7b86a6) (w 0x10043e84e598d8e 0x154458185a68fa3 0x3af606f83609607 0x367a75fc17d03b5)))) (q (q (q (w 0x175448385f300ba 0x35427249078d7a 0x2b8c409895d1c4e 0x17545ee89171c7a) (w 0x3f444b686230d86 0x1aea761c4c30a22 0x35406c85090a72 0x175436184c309ca)) (q (w 0x379e3618de69d8b 0x3b1e2da86451a49 0x204c7628de716f2 0x245c4a18e3d15c6) (w 0x3f44311861d0baa 0x27364e685ae9dc3 0xcda770cee112d9 0x32441898df3176e))) (q (q (w 0x1b0c47281b504b6 0x6146ff8540976f 0x130c27085b50b2a 0x1d8c62984e88a83) (w 0x23242a086cb1082 0x204c6f384c3176e 0x17544a18e3d15c6 0x29d25dbc5151112)) (q (w 0x204c0a58bb70836 0x188c48b8e3d15c6 0x25b47e885d50c3a 0x42c4554a759dc2) (w 0x2794374855909d2 0x18d436586d3106e 0x285e50b85e1128e 0x23242be81eb14e9)))))) (q (q (q (q (q (w 0x185c2618a170a82 0x204c0a58de70c16 0x188c48b8e3d15c6 0x3f442ea861d1286) (w 0x3b8428a888912da 0x150476189388a83 0x139469e8f028a83 0x2f744ae8e271b8e)) (q (w 0x285e28886c30986 0x29d60a886c70a1d 0x2b8e03580650fc9 0x75a5dbc6c71a09) (w 0x35ac49e4bdd8132 0x34160a888c898a7 0x1afc28d813f1b85 0x144c26185049be7))) (q (q (w 0x1b4c2264dff8d7e 0x3b864e48a769d87 0x2512771c341122d 0x1a1437d4eed8a82) (w 0xe8c3844ef18dfa 0x165c5bc4ef58afa 0x7ac2d64efd8b2a 0x10b46e74f018afa)) (q (w 0xfe61fc87069b9f 0x369a781c0751119 0x12342d34da7840a 0x2bd426a4f0b8af2) (w 0x10046ad4af581ee 0x271c73d8b8a9ab7 0x3a2273dc5750cca 0x338c6794e89822a)))) (q (q (q (w 0x2a7e0898a9e9e1b 0x15062a083431289 0x1b8c38c8a171745 0x285e12889430dca) (w 0x285e50b8f8b1279 0x24f20c5c1190315 0x3541e34ac99592 0x2e8e6ff8d7709de)) (q (w 0x1d8c0b280731dc5 0x37fe0ff85a91022 0xa5c092806b0579 0x39946b2815f02ca) (w 0x1edc3b1877918de 0x1c1c0c5885f0082 0x15642a283a31156 0x15ac77e8dff1192))) (q (q (w 0x138c5d180e307b2 0x24c45648d3d1726 0x1b4c26188e5127e 0x1c4c49c81ff04a2) (w 0x150444486e3142e 0x2f646e783e2857b 0x356c2008d81029e 0x130c2718d3d0d7e)) (q (w 0x22ac2ac8dfe9593 0x15044448ac90316 0x1b8c389893904a2 0x15ac0718a17057a) (w 0x328c1d18d04857b 0x13bc0c5812312c2 0x94407182bd1aee 0x1b8c389893903fe))))) (q (q (q (q (w 0x139450b85411112 0x15f46cb418b8986 0xb1436d8286857b 0xa1e3698707148e) (w 0x3bb22a0c0151d61 0x7f46c6418b8316 0x62c2898eec8db7 0x285e1ef8c688317)) (q (w 0x144c69e8ba31725 0x84c2e24ac98986 0x15ee246857a9747 0x6da16ac2d50151) (w 0x2b7c3b241b78da6 0x28d4408873b01fa 0x36142724765900e 0x341616b867495bf))) (q (q (w 0x35de01c845b07c1 0x160c743844f0f39 0x291c38286eb0dda 0x1cec5048851190e) (w 0x1c826c6c6d30f3e 0x15d45ed472181ea 0x50409c87da97b7 0xd4c1528ff89b2f)) (q (w 0xcdc02a81d4854b 0x37c26e7c31102f6 0x4a47a84df183f2 0x4a43f24dff824a) (w 0xe6c3944eb1824a 0x133456c439b873e 0x133619a8730873f 0x9843a782d7066d)))) (q (q (q (w 0x386c42547318d8a 0x2b6626580150baa 0x3d141928f350bc9 0x131c358800f0baa) (w 0x2b642f943258996 0x175436283250662 0x2b660a58b3e864b 0x212c2f9833708fe)) (q (w 0xc9435d835f002a 0x386e36285d5061a 0x133408683271c25 0x1b1419283611c36) (w 0x43470943258baa 0x90c2f182b30656 0xc342ea82610522 0x3412086c3250036))) (q (q (w 0xa4419385e30c8e 0xc3406a8731066e 0x212c23f83250036 0x1b142ea810d0be6) (w 0x178c159832a864f 0x2b6439844cd8486 0x11fc19384cd0522 0xc94086884b0be6)) (q (w 0x175436280150036 0x133c608410d861a 0x191c21b832b0522 0x91c2f18b3f1c26) (w 0x3f3c7784325801a 0xffc398867515fa 0x98c42585f300b6 0x1754706830d0d8a)))))))) (q (q (q (q (q (q (q (w 0x1f6c2ff87f8864f 0xc9e19c810d064e 0x8941148e071219 0x282470a8c548bff) (w 0x1f6e19c86cb106a 0x227c2ba81ff1bbd 0xcec3ed897d1336 0x27942fc8a768fb7)) (q (w 0x15e441b8377146a 0xe741d08abb0ade 0x34e42a88ddf0d96 0x25bc4a6898103fe) (w 0x1f6c4488987131a 0x24522fcc33b0da6 0x2cfc42547db8bfe 0x2bf4130874f0ce6))) (q (q (w 0x341238e130656 0xc9e18685d5064e 0x3a9c3658fab0819 0x263c4ce8575137a) (w 0x1f6c19389c512fe 0xe14148440d8bf2 0xf74266832b0cb2 0xc942f285e31c26)) (q (w 0x89c13183c7048e 0x1b142f985f10e9e 0xc96086830d0baa 0x17541218e130999) (w 0x1a1c2e14243861a 0x10c41f085e10d0a 0xd7c35d84cf0a6e 0xcec19b8527081a)))) (q (q (q (w 0x212c02d8b33067a 0xc342ea86c504c6 0x1336192865d021a 0xcf42fcc62312d1) (w 0x13344fe89878fae 0x13361218291021a 0x1aec00985370b85 0xd6433686850d0e)) (q (w 0xcac20685270cb2 0x178c709833d07ba 0x133419d82470bca 0xc342ea86c50522) (w 0x90c19383250cba 0x1cc473f884a864f 0x175419382610ce6 0x302a193c325061a))) (q (q (w 0xcf44888d391cd2 0x23c464587db07ce 0x1974193822711ea 0x89e18686c5064a) (w 0x13142da8de90031 0x16c19b835f0d76 0xa4418685ef167e 0x21242ea8c911a2e)) (q (w 0xc9633686c5044e 0x98c12385f90fad 0x179427d83c4864f 0x377419e8326881b) (w 0xc942fb8263081a 0x89c42485d5021a 0x91c20643258d8a 0x17cc2f88263078e))))) (q (q (q (q (w 0x89c424810d0baa 0x2f9c3fa43278d8a 0x17be2068247099b 0x212c02d87311665) (w 0xc342ea85ef04c6 0x1b141138849021a 0x89e1938325064e 0x8fc192c247130d)) (q (w 0xc9e2ea810d081a 0x244431183390fad 0x4341938011067a 0x1b142008ea4864f) (w 0xe143368658881b 0xf7419585e30026 0x17541e2803d18e2 0x17be62586ca870b))) (q (q (w 0x2da41c283250bc9 0x322c13082430522 0x1b142fb8ddd0be2 0x1034193810d061a) (w 0x1962192c5d5044e 0x1aec1308f230dea 0x4c5b484c90522 0x178c70983dd0656)) (q (w 0x90c1e382470bca 0xc9c086830d0d8a 0xc941fd85d5081a 0x281c6bf410d844e) (w 0xc9c0868011044a 0x4362ea8227081a 0x1c8a113c2291219 0x12ac7eb42438992)))) (q (q (q (w 0x5f42c68cb6848f 0x18cc21b8674864b 0xcae5fc88a0864f 0x2e821c2c6c51855) (w 0x247a2fcce6503d2 0x302339c91d05c2 0x178237ac0a1094a 0xb844c647238b6a)) (q (w 0x116c69247db92fa 0x152429a445d88ba 0xc341a545358976 0x14bc513430d866e) (w 0x1c1415f867d08de 0x21043db83b30e0e 0x1b9462088351412 0x2b0c3698ced089e))) (q (q (w 0x1fd641b89e506e6 0x29da486c2eb1c3d 0xed437782bb088e 0x1bbe62c86d70772) (w 0x16620f8c0f103e1 0x1f922ccc42d0862 0x3da24c3cbd10e8e 0x12bc5b642298452)) (q (w 0x16b42a28d4a93fb 0x137256cc4450b52 0x389c6874af595ea 0xecc14d86ea95fb) (w 0xb145234b6d86ee 0x13625d0c9d1058b 0x794533490f921e 0x89e442822694cf)))))) (q (q (q (q (q (w 0x37ca442c5911cb1 0x83c5d24be78b2a 0x2b563878ad4974b 0x371a608c70f1565) (w 0x1b1c63f4c2b8992 0x2a7e28f8a9e9897 0x10fa114c22914c1 0xfec6fb443f894a)) (q (w 0x59e28c816694c3 0x2dea0a4c6c30291 0x189c4a74b7b854a 0x303e1028c0e929f) (w 0x159252dc71114b5 0x116460c45658baa 0x2bae1f48aea9833 0x33ea0fec1fd174d))) (q (q (w 0xf41d84ba79ac6 0x2e6608d8b988763 0x382a1adc20106b5 0x31941434c55877a) (w 0x1bbe62386ee850f 0x31c05f82cb0151 0x228407c89468597 0x1b2c7418e30988f)) (q (w 0x374c31a8dba98cb 0x27941e684d31daa 0xaac0d944d386e6 0x1a92155cdd5080a) (w 0x20dc1cc8123201a 0x1b2c3698d391816 0x2d5c46e4c7f8972 0xf34091812b1d9e)))) (q (q (q (w 0xf9c12d8a9d1816 0x322e17089151bba 0x113431483c30441 0x321c41b86d318fe) (w 0x278c27985831412 0x18a625c86cb106a 0x176a62fc62518bd 0xce462345db8b1a)) (q (w 0x31d61bb8c7498ff 0x39f4129882f0855 0x9fc676812d024e 0x39f421586250c56) (w 0x9fe30588b884a7 0x5e4315c0130999 0x8843524cfb82fa 0x13b47124221905e))) (q (q (w 0x2c5c2ea8501105f 0x3cd2687c6c91bca 0x345e2ea8eef047e 0x884182814d1eb1) (w 0x8d468b8fef0e9a 0x97447585850afe 0x28247398d0f001a 0x20dc41a844d13c6)) (q (w 0x17642f586d30d96 0x140458b8de5157a 0x12e436482e109a2 0x378463f8c8a9a1f) (w 0xf9c32e833f0c52 0xb846ee8e470d8a 0x97468785d90bd6 0x31fe311892e8c53))))) (q (q (q (q (w 0x188c645c10d122d 0xb846328c7e9a2f 0x31042154c659a2e 0xfe4352857f062e) (w 0x1d34001882704fa 0x28247398d1718ca 0x20d44f2844d13c6 0x12e436986cb106e)) (q (w 0x1042f58d0f0cf2 0xb843148c7f0bb2 0xe643fa896c84fb 0x239c2f583850672) (w 0x2554110830512aa 0x20dc22685eb0c2e 0x254c2bf8e730da6 0x28244f188eb0b0a))) (q (q (w 0x27cc25c86cb106a 0x9f4473825d05c2 0x239c1a2896c84fb 0x9ac6f58640862f) (w 0x3b40018101103e 0xc5c001c6d301fe 0x11344f28d0f0cf2 0x282473986d3106e)) (q (w 0x27cc365883513c6 0x25544d084b905c2 0x3dfa076c617112a 0x1524605822101a2) (w 0x12e454e84d70816 0x34630b844d146a 0x209c215857f07f1 0x34478380ec8443)))) (q (q (q (w 0x185c4d089550442 0x282425c89e31ce6 0x1b2c41b844d106a 0x17ac17089f30da6) (w 0x3e4a076cd0f0cf2 0x3b41f78c0b025a 0x20ba076c8e70c2e 0x9ae07685d504fa)) (q (w 0x2d4c149864119d9 0x19ac64888191152 0x345c463820b0f1a 0x9ac44388e1124e) (w 0x1b4c739857f089a 0x17542ec8d0f0cf2 0x282441b89e501da 0x15ac60581230c46))) (q (q (w 0x20d44f184b909e6 0x12e41f78ef70d96 0x1b2c41a89e3000e 0x4b41f78c0a800f) (w 0x38944934007800e 0x2a741de80d084d7 0x278c73986d3106e 0x12e436588351412)) (q (w 0xc5e7128d1681a3 0x13b413580d101f2 0x9f431185d50bd6 0xc5a1a2c00701da) (w 0x13b413580d10006 0x17542ec85eb0cf2 0x39cc31189e50436 0x12e441a8a0913c6))))))) (q (q (q (q (q (q (w 0x1b2c41b86d3089a 0x3b41a2800704fa 0x3aac11040039a1e 0x13b47128c7e800f) (w 0xc13e80ed0baa 0x3f7c47f400385c2 0x342076c0030c16 0x3b407c87ef025a)) (q (w 0x182c4d583391fa2 0x2d6c365883f11fe 0x2aea001c00305c2 0x14bc37640d18aa2) (w 0x128c53640ed8daa 0x29746b242218952 0x2db463b426b984a 0x217c3db85510da6))) (q (q (w 0x3a1213ec85713ca 0x193422f4317892a 0x52c2fd4345811a 0x6ca1dec6c7002a) (w 0xdfc286444d871a 0x17ee38886fe8a1b 0x2fac2e284a30e29 0x282452986968c53)) (q (w 0xed459b87ad0c6a 0x12ac765478d8da6 0x2fbc2e585cd0fdf 0x354240fc2130a2e) (w 0xb844ba88278d82 0x207e387881f130a 0x20be170803112e9 0x84c2e68bef087d)))) (q (q (q (w 0x84c7938de4887f 0x2db66f289b094a7 0x3c9c5f78c0b8e1e 0x319610982e1130a) (w 0x17323f7c4a50fdd 0x3c9c63287ef1816 0x113449e47ef8426 0x2db2226c0e301f2)) (q (w 0xb844c287ef0a2e 0xd9c0c488d496db 0x1c441278a8b0b22 0x225c28b89b116da) (w 0xb844c287ef0a32 0x2db65718b828313 0x3792605c179196d 0x3b2c2c78c65849e))) (q (q (w 0x1fbc28b89b10312 0x31920c4c2e1130a 0x145c4d881890b16 0x62617089850fde) (w 0x10fc3878a531361 0x10fe0c489750a22 0x2614018881f1361 0x6260c48975087e)) (q (w 0xd9c0f680e319ad 0x14dc37d88d51ada 0x3b2c2b586dd0b1a 0x62443a8beb0b8e) (w 0x1c3c479893d0a3a 0xb844ba882f1362 0x694608443f930a 0x1c3c6d6843f15aa))))) (q (q (q (q (w 0x25d441789b10a3a 0x2aca21fc98505c2 0x1c3c21f85cd034a 0x25d441789b10a3a) (w 0x26c456a898505c2 0x2614170882f12ea 0x3b2c6d68288887f 0x30cc5648b930b1e)) (q (w 0x145c38780671202 0x28c47324289887e 0x26bc2e182ef0ad6 0xe8c387864908aa) (w 0x170c44d8dae8df7 0x1bec3f7cecb0b1e 0x136c37f86b10da2 0x8440d288d5112e))) (q (q (w 0x19c0c48875040e 0x207e387843f0a2e 0xbbc29ec3a30a79 0xd9c1c689af127a) (w 0x164460484a911aa 0x2fac2e38ecb0ad6 0x21d4071881f0b9a 0x145c38780670312)) (q (w 0x374452481f887e 0x16442dc89f70356 0x101c6d748f38a2e 0x1be435888f31b32) (w 0x1c3c033845508ae 0x2352479c42d0a2e 0x81c2b580f919ae 0x17342e1889703c2)))) (q (q (q (w 0x10fc38785171fb6 0x25d41c6893d06ce 0x48c2fc42898512 0x23542fcc06f05de) (w 0x225c6c189af0a0e 0x59c2c78cf908ea 0x21d414488f31d96 0x145c38780670312)) (q (w 0x1fba0b3c81f087e 0x1bec44b42898a2e 0x3024103821111aa 0x1bfc35886d10512) (w 0x145c033816709b6 0x10fc0c488750e1e 0x2a2c327860482cf 0xa260b389b10dfe))) (q (q (w 0x1a9c2168d991b81 0x28c471c44db8d62 0xd9c0f686fb8746 0x15ac2c888d50512) (w 0x62443a86d109b6 0x1bcc12644db887e 0x240414483870c0a 0x136c0b389b11f1e)) (q (w 0x225c2fc89ae849b 0x84425188d50a0e 0x2fac2e18d831136 0x19c1268ecb0b1e) (w 0x93621f818910ea 0x26c4144c7111bc9 0x3d4a126c24d02ce 0x1bfc22689af06ce)))))) (q (q (q (q (q (w 0x21d422a84570952 0x16f428889750312 0x10fc1268519112e 0x3b2c7888daa870f) (w 0x10fe0b389b1070e 0x1b7425a8f2f1961 0x17241c3843f086e 0x6240b389b10512)) (q (w 0x3cc43218fe48313 0xe1e6588de511fe 0x93414489010b7e 0xe1a21fc1671362) (w 0xa2421f81890b62 0x24040b389b1049a 0x626766829082cf 0x622126c37314c5))) (q (q (w 0x1bf20c4c6b70622 0xc448e42899622 0x80c7a04387925e 0x113625c8b24887f) (w 0x26ca22bc341125d 0x2e6c22b44db8c1e 0x16c408684da8b63 0x115a2d8c45704a2)) (q (w 0x91c76444db89b6 0x16c2f98325141e 0x280c724826300ae 0x136c2ea86c105a6) (w 0x19147df42478a2e 0x1c4c25785db1d92 0xc5422b8267048e 0x91e2d884db0baa)))) (q (q (q (w 0x2cc42f98335181d 0x164c36087130cda 0x104c1f04325894a 0x1294050832515f6) (w 0x230446e8247085a 0x7ec0f981e910fa 0x14741a188a1122a 0x91e0f084db0baa)) (q (w 0x81c3d5853f0319 0x6c415580df06c2 0xc1446083670076 0xc7c4ff83210492) (w 0x34941168dd5055e 0x28d426c83cd1b52 0x91c0b2875b150e 0x1b0413384db0baa))) (q (q (w 0x263c25c845700e6 0x228407c83150a2e 0x14744bf85b10686 0xb4a0c6c4571736) (w 0x159c3674247967e 0x1b042cf818d0e4a 0x1d8c4088bda831b 0xc4e243258eb2)) (q (w 0x26f46ab4413831a 0x104c4ce89c50aea 0x278c2058bb888af 0x27143658a9d106a) (w 0x102e22b8413133a 0x104c4ce84f71389 0x24ba22bc9c518fe 0x22844e2860d067e))))) (q (q (q (q (w 0x102e22b89b30816 0x115e73e8ca70fcd 0x125c0b28415175d 0x228462381ff00e6) (w 0x12e44d4810d0686 0x26cc2ba892f0816 0x186c209899d1c76 0x3e47174413925e)) (q (w 0x104c1a0840a882b 0x13242ca8a748817 0x12ec25e8f7e8827 0x128226dc4dd09ae) (w 0x273a250c5490ab6 0x12c3a344f780e6 0x3dc7838e7d00c6 0x135c22b8bc08097))) (q (q (w 0x39ac16082c30096 0x10ac3ce8a77191e 0x15b42b984b903fe 0x18e2ba8cc48097) (w 0xb060ff8a35100e 0x110c61f8ec3100d 0x12e40ff82c109aa 0x24d449b86910816)) (q (w 0x1d1c6de900e8583 0x24fc3db876318b2 0x12e426b81ff1262 0x1a4449a840b0dae) (w 0x20440314443926e 0x1a4420581ff0886 0x3312031c935126e 0x1d8c51f87471e6e)))) (q (q (q (w 0x3dc0318851109e 0x24c449f84d701d2 0x1a4420584b903fe 0x18e1608935126e) (w 0x13c42158f0702bd 0x1b5c02585730ada 0x213c62c8747198a 0x2a4c3db8763100e)) (q (w 0xb0403187e7146a 0x24fc49a86910816 0x12e49b81ff1262 0x18e0af8bc902c9) (w 0xb941bb863f0711 0xb060c5893481d3 0x2f7a1c4c5751741 0xbbc70f4443880e))) (q (q (w 0x13442a8804a88af 0x13c60ff8c3e8097 0x13aa160c5510581 0x258479e456787b6) (w 0x222412888ab1676 0x16f617e88c48b63 0x83432289410b91 0x24d425c8aa31192)) (q (w 0x1b4c38986c11aa2 0x12bc1a1888904a2 0x12bc7df84111286 0x10444a183410e26) (w 0x3e345bc45f98baa 0x3efc32386450602 0x6ca302c5d50bb6 0x349463182ad1cba))))))))) (q (q (q (q (q (q (q (q (w 0x181425489070d0e 0x21ac17585b1040e 0x24ec2ea8c910bf2 0x12e455188c90c36) (w 0x9446a889350da6 0x1c4c27683431112 0xd0448b84111286 0x24da208ceb70d82)) (q (w 0xd045be84111af6 0x7bc2be8b128823 0x24e416082508bf3 0xe8c2fc42c18822) (w 0x2ed438c8c528bf3 0x104437286410cf2 0x110430d82510da6 0x30f440c88c91dfa))) (q (q (w 0xdac16f8b830e52 0xa843db87631412 0x35644088805165a 0x24fc44481ff198a) (w 0xb0420889391262 0x1b4c2b58341122e 0x1816128818b126a 0x12ec29a80cd19a1)) (q (w 0xddc7438b150ed6 0x2c4c6ef880706d6 0x1b4c2d48b2d1be2 0x14d61a18604819b) (w 0x3202302c6d30bf1 0x331418b86d718b2 0x2a4c3db8807109e 0x7fc16087e7146a)))) (q (q (q (w 0x24c449f818b126a 0x2b3412884111272 0x32e2306c341122e 0x91477c833702e6) (w 0x13541e68dc50bca 0x1ae425b86b50c1a 0x1c9c0a885090a0e 0x62c49a81031192)) (q (w 0xd0448b8535159a 0x24fc47286bf0582 0x94420889391262 0x253c1a785d08207) (w 0xe84093880708d6 0x34042d485ab06d6 0x28b40748ca11626 0x3a62ba86d303fe))) (q (q (w 0xb7c4dd8e73193d 0x1edc4f289e31412 0x1b4c4088807100a 0x29dc649885e8317) (w 0x28944dd4245993e 0xb7a1a7c37705ca 0x3a1c12289d114ba 0x15140c58bf70f3a)) (q (w 0x27b4498893f01d2 0x7fc369834f0aea 0x3a612884111272 0x11ae16f8a5d0711) (w 0x1eb43da8a3f17b5 0x174607184e48a6b 0x2e0c3f2806902ca 0xc943a3853518de))))) (q (q (q (q (w 0x12fc260846b048a 0x27b41a780e9096e 0x24c449f86d30aea 0x3ab433c893703fe) (w 0xd0448b804b126a 0x94420889390206 0x19746968cb881d3 0x282449b8575148e)) (q (w 0xd0448b80e91276 0x104449c82510206 0x24f43368d2c848b 0x204c26280190c1e) (w 0x8457684e507b2 0x38c00588ab09d6 0x1d1c0b18165198e 0x24c41228759100a))) (q (q (w 0x3a449d857503fe 0x245c02589351d5a 0x104449c82510682 0x245c0398103126e) (w 0x1c646b5400b8682 0x2e0058acc8097 0x3a62bb8a2b1ae1 0x31bc016821f04dd)) (q (w 0x1e040ff806308d6 0x34c45718ee30002 0x1234215879d1716 0x2ba451f8a9b0b5a) (w 0x15543db87630f12 0x217c42c885d0a8a 0x177432e8e15145a 0x24fc49b86d30aea)))) (q (q (q (w 0x22240ff82511262 0x62f584111272 0x33144028a0916a9 0x24d4208893903fe) (w 0x201c18b402d84a2 0x40e2ec872680c7 0x9f44f28c6b1d0d 0x87e40e86d310ae)) (q (w 0xddc6d3835b10d5 0x323c74385b10526 0x32fc10f8c830e0a 0xb04498893f11ca) (w 0x1b4c0058513126a 0x15f4464856b04a2 0x87e48b84111272 0x202420987c319c9))) (q (q (w 0x12541e7831716f2 0x24d420889390882 0x1cc10f800b0a26 0x15f446481ff122e) (w 0x22240058513005a 0x104449c8d2d0cba 0x40c49d8de70cf2 0x60008ead0682)) (q (w 0xd0c00085d50e4d 0x2e44580628003 0x3222000c0011d6d 0x2a4c42786e918d6) (w 0x10240668af50ade 0xfac1f881ff092a 0x2ab2016c6d30bf2 0x136c6de8e87081e)))))) (q (q (q (q (q (w 0xdac1bb8a351412 0x13c45828807100a 0xb2031c6d303fe 0xfac1f880630932) (w 0x3367028ac4805b 0x11144f58545050e 0x31bc1c48c6d0b52 0x1edc4f28a09147e)) (q (w 0x210441b8835107e 0x15d436986cb03fe 0x87e0008b268207 0x251c498893f0205) (w 0x44a2815700a6 0x91600085b68207 0x91412d86ad066d 0xe6432e84f90246))) (q (q (w 0x28244e88a4708d2 0x251c362883513c6 0x1b2c2c1815700a6 0x2582122c001128a) (w 0x18f45bc8ac50d1e 0x2324743879d0882 0x1c14149893b0ad6 0x6245238c871976)) (q (w 0x3c8c32e866d0522 0x1acc35b83110d5a 0x1b14498893f11ca 0x279412d82450da6) (w 0x20d450489e3106e 0x251c0018935043e 0x44a2815700a6 0xe641c28e24848b)))) (q (q (q (w 0x1b142f9865d0e0a 0x2512128c25b09da 0x942137c00112da 0x2fe4464826f0baa) (w 0x87c41a8a090da6 0x25140ab8053128e 0x87e4a182450002 0x404a122c0891655)) (q (w 0x44a28939043e 0x9ba081c1030e3e 0xd7c35d421f8bb2 0x132c0a58313066e) (w 0x90411e88130522 0x624625425191ca 0x34e41cc83a31192 0x19741288e07128e))) (q (q (w 0x17547238d9d1e46 0x96c749821f1276 0x40c49b86c511ca 0x2512081c001128a) (w 0x40c49d80011a2e 0x251408189170c32 0x345c3c241038002 0x2a14000894504ce)) (q (w 0x3c1a081c1031112 0x2b8c0b281630252 0x62661b842b1716 0x62210fc48d0b59) (w 0x6262b883170af6 0x2d62128c10f0539 0x16ba000c1030002 0x40e2ac83790dde))))) (q (q (q (q (w 0x15542d384470dd1 0x6260f5818884df 0x289a13ec12b09f1 0x7e408142878a8a) (w 0xd7e47d8a708583 0x2a921b5c481136d 0xa5c74743778e22 0x29f41d284450b5a)) (q (w 0x28fc71c8ef518a2 0x20d441f87b71412 0xe8c0f78a651082 0x30ac6a68018852f) (w 0xfae2888bee874b 0x4da1f8c7110b85 0x3be209bc1b50276 0xd54070413b91fa))) (q (q (w 0x29b414887d9098a 0x754050809f0132 0x5343ec435591fa 0x269a207c7330813) (w 0x103c1aa44118d96 0x8140448085034e 0x29b20d3c08b0346 0x29b21aac58d0b26)) (q (w 0x69a223c5970b2a 0x69e04488fd1df2 0x17c05dc0bb0911 0x7741fe82cf05ae) (w 0x1f640be814f0032 0x214102821d035a 0x22c223809f034e 0x1226042840e87fb)))) (q (q (q (w 0x31205dc0510175 0xb2405d805f08ea 0x12240ee82cf05ae 0x6b43ec817d0032) (w 0x2140458205043a 0x240a05dc09f034e 0x21410282c9081e 0x2e40278bf48593)) (q (w 0x13c16480c4809f 0x120c1aa83fd013e 0x69c3c98a6d08ee 0x13e05d808b040a) (w 0x21402787330fb1 0x2e620781d4809f 0x13c148817b0276 0x284042808911fa))) (q (q (w 0x8140d3879314da 0x81405c404f8116 0x42c3ec8099033e 0x23f477c8085009e) (w 0xcf4208404f8112 0x33140008809152e 0x26a42b581ff16c6 0x2644223898305c2)) (q (w 0x13c4b9808b06aa 0x41b98b8c8173 0x26a44c889a70676 0xd0c4b9898305c2) (w 0x111c1aa856b009e 0x13e05c88950116 0xa443ec86e1155d 0x28404f809914da))))))) (q (q (q (q (q (q (w 0x214045808911fa 0x5e420440b9809e 0x81405c81db03ba 0x22477c804f010a) (w 0xd4c0d7404f91fa 0x13c10288fd0522 0x8b415b40b9813e 0x313c2378f4e8177)) (q (w 0x28241d989d10e0a 0x67e42888470f6e 0x11bc53b8f091911 0x32220d3c9d10e0a) (w 0x274a0edca7705c6 0x260c0ed85831d36 0xbc36589a70ee2 0x2aac54b8ae90766))) (q (q (w 0x217c42b88590f6e 0x1a8c0cf8ced034e 0x25544d08ceb063a 0x2d842ad8b631322) (w 0x11bc33e8c88805f 0x274438283b319da 0x1cec50487af10a2 0xc820cfc79f150e)) (q (w 0x2d842ad819f005e 0xd9c017c9551342 0x7240d789a90da2 0x14b405c82931552) (w 0x5e4027820514da 0x38c0e980a10732 0x2254085897301b6 0x2e60848001020a)))) (q (q (q (w 0xa4415983e508bd 0x36e25581af06a6 0x6ba0cfcb630001 0x26440cf89a91622) (w 0x25cc44a80b901b6 0x23f408581050212 0x27c0bc804f040a 0x5e402782050356)) (q (w 0x36e0ff8cc88173 0x36c4c884ab06a9 0x2f406180610916 0x41444a81af054a) (w 0x75c2b581ab01c6 0x13c10288fd0172 0x243a05cc14702f2 0x3a7c3ce8e87045e))) (q (q (w 0x28242798e7313a2 0x136206dc4b913c6 0x211c3ef8ced17f6 0x15241a0892301b6) (w 0xc3698b61134e 0x260c22084ab0972 0x2d8c4c8859106aa 0x42c0828973112a)) (q (w 0x44d481ab01c6 0x15ac04f83831622 0x26840a381d903aa 0x13c102895511fa) (w 0xd9c05c81790192 0x13c1028179035e 0x12641b98b028173 0x1952084c6d30ad6))))) (q (q (q (q (w 0x3c0c22f8121056a 0xf9408489910956 0x2e43ec804f040a 0x19e4372831509a2) (w 0x28d433d8f968213 0x67e2a884d7170a 0x3b9c78184770961 0x26444c18e15033e)) (q (w 0x19e40848355088e 0x2e43ec804f040a 0x67e36983150ad6 0xbf40bd813b03a9) (w 0x4dc03a80bd0b7a 0x264027820511fa 0x225209bc0b90fb2 0x101209bc13716c6))) (q (q (w 0xf941a2813b8242 0x7261aa84af1e06 0x67c4d281371322 0x2e43ec804f040a) (w 0x4de372831509a2 0x1f6402782050391 0x15443f1419f8172 0xc54268819f1322)) (q (w 0x18b20cfc6d30dca 0x111c4c889830aa2 0x67c4d2810906aa 0x215c42e89e5147e) (w 0x13f402f4109826e 0x1d413482c702de 0x23f40718ee70262 0x16440a785970132)))) (q (q (q (w 0x4de1708983040a 0x22540cfc343134d 0x201c2d681ff0c3a 0x22520e4c499146a) (w 0xb1c77541d383fe 0x13f428d805f0e36 0x22ec163828883af 0x100479d405f80be)) (q (w 0x1d413481d700be 0x165c04c88fd03a6 0x2e43ec8679029e 0x67a02fc5911322) (w 0x1704415419f8c3a 0x6cc09883670572 0x1edc39d819f0242 0xf4c02f85ad1022))) (q (q (w 0x268422a81c909b2 0x104027895511fa 0x111c24c84d10ad6 0x260c2c88991040a) (w 0x26a433c813705c2 0x2e43ec83150212 0x74c0308cc88393 0x74e781888d112a)) (q (w 0x19e424c81370392 0x81418a856b009e 0x16444c880b90fb2 0x4244d482e11306) (w 0x12b4324845e8393 0xf940e489a503af 0x26a41708983088e 0x426268804f0212)))))) (q (q (q (q (q (w 0x1f64027820503a5 0x3dfc55541c98172 0x28240d98bfd06ce 0x67c40388050242) (w 0x72422a805f0b5a 0x75c4d281370932 0x15ac020804f1342 0xf9425e84bb062a)) (q (w 0x1f64102844709a2 0x260c2c889910172 0x136a02fc1090972 0x28d450480e317fa) (w 0xd9c4038805038e 0x15ac24c8b030b4e 0x4ea09bc5510d3e 0x269425683451e06))) (q (q (w 0x10402789a1026e 0xf942c88991062a 0x42425c8983088e 0x134405c87d9040a) (w 0x259a02fc05f1352 0x356c26640b98776 0x398c08384cc8213 0x356a09bc4c309ca)) (q (w 0x42c266413b8286 0x3e41d7419f8232 0x7263448fc2838f 0x25ea0e9c58d1615) (w 0x13320edc03105c2 0x316a0a9c1530296 0x21bc36580f300da 0x1b64b7891f1166)))) (q (q (q (w 0xdf4562829f0641 0x9a6417898481e7 0x196215ac5550c5d 0x17546d485e307b2) (w 0x33b45198320858f 0xb1e12482c68593 0x772167c03f1835 0x20b41dc435380b6)) (q (w 0x2ba44ee831a8707 0x385442f88590e76 0xf9610282aa875f 0x320453b848d092d) (w 0x33aa1fec1ff05be 0x30d41fe840986d2 0x1ed44088ea9062e 0x1d6c3b08763150e))) (q (q (w 0x1cc0ff80f902ca 0x320c16f879487fb 0x28243da80071d52 0x1d841928495150e) (w 0x59424b875b0eb2 0x103e2ba807303fe 0x104616f8edb0bbd 0x282451f8445000d)) (q (w 0x10443d687b50a6a 0x3d4073872b0e5e 0x263c2ba87cb081e 0x25ac1fe897f0a26) (w 0x2284003c1ff137a 0xd046b5892f0686 0x197408680010bd6 0x111e2ea86790bba))))) (q (q (q (q (w 0x31c4207840d131d 0x13142728aed01c6 0xff4460897f0e46 0x17ac039800713fe) (w 0x25ac33686790cba 0x17842f1822d137a 0x17542ee84470d0a 0xd04497810d0002)) (q (w 0x2802003c3431142 0x51c06e87371be2 0x196a06ec14b01aa 0x23dc27084df16ca) (w 0x1b4c5ca80dd07c2 0xab401f8c7108a6 0x1af42f1869d18c6 0xd040e480010cda))) (q (q (w 0x3762ea85dd021a 0x14921cfc39f0039 0xf141ef801316d2 0x191c3228291073e) (w 0x32442cf86bd01ba 0x55c2ea85dd0cda 0x6c41d788b281bb 0x178c63182ad045a)) (q (w 0x14fc59b88c30c6a 0x137c2da8d3b0da2 0x14941f3839909c2 0x1034695805b066e) (w 0x167c35e80dd04c6 0xd041b9866d0cba 0x7fc0ab85d50bba 0x376366810d0002)))) (q (q (q (w 0x13145048e1512dd 0x1b8467686bb108e 0x4c14886d316d2 0x357c6f486350c8e) (w 0x197435e80dd1a4a 0x17741a0866d1922 0x4340008b630baa 0x22cc10288ce81bb)) (q (w 0xebc5ca8adb017a 0x12cc2068c0500ae 0xab4638822d08a6 0xf9c2f085e30d3a) (w 0xcb41488bd90c8e 0x37418283130622 0x19742cf86bd0d9a 0x7241b9866d1922))) (q (q (w 0x42ea85dd0682 0x144c4244057821a 0x1af45b1805711e2 0xaaa02bc10d0002) (w 0x8142f085e309c2 0x1f3c67688610c6a 0x37c43db89e510fe 0x15d4440885f10ae)) (q (w 0x221c3698b951c2a 0x2b0400083730a42 0x2b9c70a40dd9b46 0xdcc2ea85dd0cba) (w 0x7262a8810d0002 0x175463182ad0365 0x369c2ca8802855b 0x81415686470c8a)))))))) (q (q (q (q (q (q (w 0x2e54440835b10c2 0x19b4443887f1122 0x1ce40718db10f72 0x72400083730aa2) (w 0x15c086865d01ba 0x1c2ea85dd0682 0x2fa40a440578686 0x374c42b8e151122)) (q (w 0x7265ca888106e6 0x38c4488d8d0641 0x131463884e5081a 0x223c43f87230e66) (w 0x22040e485510ab2 0xdcc10d8899172a 0x8b4112810d0002 0x7262ea85e3007e))) (q (q (w 0x1bac2d684631911 0x15544f28a3f1882 0x215c42e83bf0a8a 0x38542ba83af1942) (w 0x38c4f442ad8da6 0x1c8c262807309ca 0x178c116896f123e 0x14e4319439f83fe)) (q (w 0x132c3d58509081f 0x103446b8c710626 0x2d8c0ff82ad073e 0xfc14282930392) (w 0x178c72f8225045a 0xd0c6b586850bc2 0x1c1b980570682 0x176435e86790cda)))) (q (q (q (w 0x177432e810d0002 0xbb41c140078baa 0xf7c48e897b0932 0x7262ea8ffe80af) (w 0x89618e80e71c55 0x1af432d81c90999 0x167c02541c98baa 0x134406e404b800e)) (q (w 0x17542ee865d021a 0x12c2cf8fcb0096 0x3741a188a081bb 0xc9c32d40dd8682) (w 0xa1414185d50d7a 0x1332156c10d058e 0xb1c14182ad1ef2 0xd0406e81570a4a))) (q (q (w 0x17542ee859f021a 0x397a06ec04b000e 0x8ac7a142ad8cb2 0x54c26683130e62) (w 0x177406e8513081a 0x37602580070baa 0x8ae4e18b6312f5 0x7fc163c6d31671)) (q (w 0xd5c115873f1762 0x19d450782d90182 0x12c2ee851b0a26 0x167c2168aef08ba) (w 0x349431a80070baa 0xf746d482410066 0x91c086800101ba 0x1c2ea86bd085a))))) (q (q (q (q (w 0x1772025c0dd001a 0x12c21abc5d51c22 0xd5c060439f88f2 0x167c2ea85dd073e) (w 0x8ae115889c86af 0x2ec41b98b6300ad 0x19741158af103fe 0x178c31a8b070bba)) (q (w 0x12c57d8c710682 0x3400780070baa 0xd0c086800101ba 0x12e53c8382800f) (w 0x7847a58b531521 0xd5c39f84990096 0x37540198c1d00af 0x34946d486350ca2))) (q (q (w 0x3b042ff85dd0cba 0x17540038341021a 0x18d418180568067 0xd401c85e31756) (w 0x1ac4265803318e2 0x120c2878ec10d9a 0x98419a842d1bfa 0x197435e85f705a6)) (q (w 0xd0400385ff0bba 0xce2ea840d021a 0x15e0f081dd1521 0x3a5a06ecc2f0ecd) (w 0x12c17688c70746 0x13f402b80dd0932 0x231a025c6dd0d9a 0x20a434182ed1dea)))) (q (q (q (w 0x16b4402880b1412 0x37b42b58a910932 0x90c197804b1b86 0x18d43278ec10026) (w 0x341414182d91cbe 0xcc1fd8d0b1666 0x17542ee865d0d7a 0xce0868341000e)) (q (w 0xd0401986210ce5 0xff44954033800e 0x43400089630682 0x15e19a8dfc8097) (w 0xcc44e804b12f5 0x1c086805300b2 0xd0459e40338686 0x196c7ff84cc8097))) (q (q (w 0x19d41418e5f0de2 0x1b8c20684c314c2 0x175408683410a26 0x12c4c540dd8d7a) (w 0x374086800700a6 0x17542ee80330686 0xd045534033800e 0x1e00380330e1a)) (q (w 0x19141888b690025 0xce72f82910492 0x31c418984cb0f55 0x142a025c5d5081a) (w 0x3c7a140dd866a 0x34123422b899e 0x2bec1578249085a 0x175435e8d251b52)))))) (q (q (w 0xc0e28b88e8848f 0xdcc164c6d30591 0xd5e000897b1dca 0xe0e1b980f90591) (w 0x139c0c6862106ad 0x36a411682af0492 0x4341a18d250c6a 0x221c1c1891c86af)) (q (w 0x35ac38c818d06ae 0x18d400083430606 0xabc12484e7045a 0xd5e6d4810d1a4a) (w 0x23a4387851700cd 0xabc124864f0026 0xfec6d4810d1a4a 0x35786ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,123703179010133),(2,1585320401323089945),(3,136904701681761),(4,9224227824150619873437),(5,4612140935321771155488),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,20771337624603172408548354283484495897),(23,1397793088451081704531771511207795797147905559130196353044),(24,139102516093015),(25,2743319729674714167377797394079860918104400034),(34,136355549855864),(37,75567051244920453209825445),(39,8412431456273702166628),(41,1139537711398584407),(42,113260906021007),(43,1076479072627450023),(44,876630),(47,4624941558950696396677753244131381),(49,170158797820741759219176854559187347382278),(51,9445872500154771898583),(54,4340960592538754928511564288098329),(63,756695457309204614),(65,5192910944804581848725343574360209),(72,8191075032088661450767),(75,9961593115210722435078),(77,106690655276233193636855816),(82,1387141674135879699),(92,2031683),(93,8707709976289488240677),(102,14020088512497160921120),(104,4612235524108890841148),(105,12544200348019135275027),(109,309054709387052511798391878326865205290713811744096274),(110,9076770979996205891751),(111,117661972979867),(116,3579082729298824781846),(118,1711436584253612092),(119,14942159953224739758086),(121,14020912673427523215380),(128,20771337599837721755763337266649415684),(129,63145470000283397004500115044417404957),(132,594281042293027106007618306180),(134,15504023733),(139,6198795141428650868776),(142,117108928127037),(151,2535563670042060196053857553784863),(152,76470978287233507569860753),(155,72543851184606651088052358),(157,8523368657784918974599),(164,69823657410009289765150852),(169,131955824976004),(174,15532302638996890222600),(179,1139537164662710374),(185,1121523314164293729),(186,53330340913183),(193,999901932284960910),(196,871594416375427377095166386201),(197,3936251686338435153992821523810040529249706016),(198,138555177050236),(202,240186060246653767126660317196),(206,10330320810210863775751),(207,1080981019094589574),(208,14906410425567597207584),(211,4259612494375747470105333765986047986839797804),(212,6383316631413488566420),(219,4612122919271846379549),(220,4612235516959112028185),(224,86871082541081),(225,1108016365720846487),(227,4612122914324513988633),(228,619045284130438760918773571718),(229,125358352932996),(230,4612122917624860639254),(232,1022572326136232493918474911748),(233,9224385467181551575197),(235,9335137981520325779596),(237,1139542655241158743),(248,10330415388002196004872),(254,436899743067701265),(267,9076694405056497369223),(269,548888),(270,7859159740101816459411),(271,1585320401457242144),(272,8892357587952733921380),(273,1139543211977056432),(274,51177306242105847302383458256748224518),(275,139103590449315),(276,77380587638373577205080233),(277,5111761500558420012527876612710604),(282,131951999524894),(284,10773348923201055662084),(289,9335160511064878801074),(290,72845455256526777952116878),(291,5111783786803857670293386949984424),(292,810742502202318980),(293,15790975927630359339028),(294,563016477431955488),(295,9335137992517186986129),(296,65287897924442826694860933),(297,4605621133465306571621582010157976594623422468),(306,1035923583082487942),(308,1139537163924217958),(309,562997786203906073),(311,114860939934234693262360653),(313,77682818994189793674821800),(317,6490650879656382460319024048816132),(318,12617996332615759814681),(319,126454307168284),(320,1139536064345866327),(323,170159794904020160678759362092146545410094),(324,9335178530957926088861),(325,1441185968907722784),(326,9335160511064878784659),(327,277330607474187983474303238160),(328,102266259734690),(331,113945723088179530551541791),(334,65287897906426778783719557),(338,105016045478050),(340,9445872479810987868322),(341,76168968220283631291310228),(342,623994323798635247736668389544),(346,309518561313305554164122075180),(350,1585320401322631193),(352,7708187255893969360900892949757981),(354,1720443783441014831),(355,563009330606374944),(356,4612172440176049815572),(357,515045321926098099812703469702),(359,8892344070006422151333),(361,9076879075184429613254),(362,927846537203146886),(367,175925014896672),(368,16979255381),(379,7932910665605912993817),(385,9187559531929367019616),(389,11953940565911115702276),(390,74962477469967573249622166),(391,968373436358566035),(395,1585320400853245984),(396,77380440041887594685456518),(402,1265564827444174880),(403,9298289548613519884462),(404,15089733919008555704326),(405,9297843628470816137247),(418,8892267504963593543837),(419,84120693014568),(423,4612235513110284541984),(425,67102725648525156399825031),(426,8412728730136951906404),(427,5050914272352038578008745410101344),(429,436899745416683537),(431,77380587593332083373015208),(432,1108009767241474203),(433,14966907031),(437,15436669071),(442,1441176622521909277),(443,9335137999664482885840),(445,51177427936563469212387985891740778502),(448,1585320401255530525),(450,1040435979473903751),(451,6198664521646495924264),(452,1720443783642538031),(453,9335183037310157815970),(458,138551150149788),(459,136904500215892),(461,1751958533391613983),(466,74357239914028594649202823),(469,131951596871704),(471,309518258860444672981253660708),(472,539807146391422817135326544005),(477,991299),(478,8486502191235264528531),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(490,1842034377115516977),(491,12027736550504854511622),(496,116561924366468),(497,125358017388676),(498,623976187660563506988657574033),(501,9445746396066402181280),(504,9335137992517187469520),(507,262474421489161483201370275844),(508,115465919339359775612452942),(510,32040113270980228550041625),(513,72846599139315178533879943),(514,76168968238295280820322444),(515,126457663250566),(516,1387155418434150425),(517,138546787311701),(518,127008761372807),(519,138555311251642),(520,14906410421715749642272),(521,120410953269407),(522,28412966877247718599942169),(523,10330541510782464761876),(528,114859317089171251877290004),(531,10330559516384881221654),(532,102770058275970783923052564),(533,15053020595190753755202),(535,923326993851793540),(537,1842030525804879918),(538,932334193106534532),(540,1720550983542923311),(541,986377388634980484),(542,1720443784716410942),(543,67103463518287554891948182),(545,609136020865056176677292982406),(546,1585320401457225760),(549,1080990369707753513),(550,1531279404482338836),(552,1387141674538803220),(555,1441220607818833937),(564,210015110160455),(565,4612122915423153102880),(566,227056735150159),(569,128452427041132916653998094),(573,7637744768020833730696),(578,571993285661066193087746924678),(579,609136323133350497794323972231),(587,3579091732647842619412),(592,20771459326487225480858085001590751248),(614,131951194325124),(615,981902380739747986),(617,126038965866607537734197269),(631,1121518367436087446),(635,29319919527894322736472084),(637,1031448573777313925),(640,16644964520),(641,6198808653876867432469),(643,999917878962077846),(646,11363757328498918924313),(666,1445708812538994720),(670,3468258130975317549076),(672,810733705035423879),(690,9187559539626887987366),(691,972894631258914949),(708,8302021240248908120223),(716,123160269340877),(725,29319919527919614859722784),(730,1031444175731146949),(733,8412697199442136760468),(734,1085469776657268881),(736,11807303344999421444116),(741,77379554463065167384281233),(744,118761551708181),(745,186922681524277),(747,15436906723),(749,9445746396065931976861),(755,69219341984059482428383380),(758,4612122917624860950560),(759,68727597793372),(762,130857387475110),(765,1139543212715417788),(766,1117018059967438951),(770,68725987049503),(776,980554900497293909559236362269),(783,1139537711398125655),(788,76171477234214174390345888),(789,8855419053362740609158),(792,15384967400829514850329),(793,138555311210682),(796,309519165997544756919495245870),(800,13429734148748914294828),(809,3579091732649117876241),(811,1080994217999302828),(819,9445872506202756513861),(821,563017029335293981),(825,1139528367697362984),(826,131957436039342),(827,131407076245678),(831,131951865307164),(838,1720513061868322878),(839,9224371956382870790301),(850,1878068121400131634),(853,68010047279112320812572822),(876,188022595969046),(877,1261061223655587857),(881,140754200223957),(890,68009715098090362155139208),(891,63472786974336500707125209276466184236),(893,549490835612499999),(896,8215069155850157857294708054753286),(901,1035951067181613097),(910,1751936540138848260),(912,14499438108649850052614),(913,8707894651365021622478),(916,1751958533056086060),(917,1823994134176776196),(918,1531279404817883156),(919,1842008532686258180),(920,1040457419950776470),(921,117108659953811),(922,9335052420825128099997),(925,3547445),(926,1769972931565568044),(930,3481873),(931,10330568516987066195975),(932,3468379728164115685401),(933,9334863232799689334808),(934,66526158282805),(935,130857387729071),(936,1106912743459423043588),(937,3252503),(938,25994340227052891329839108),(939,10293760624173689438274),(942,138553767297148),(944,3514649),(945,3547417),(946,13023838211936069525533),(947,633901773748859193205139406998),(949,3318043),(950,25691961333321128002977817),(951,3416349),(952,9187491976835109216406),(953,3514653),(954,3547421),(955,3383583),(956,3547423),(957,3252517),(959,2150158270771006118239079124811820),(961,594278926303732231058777817224),(963,9445746397715132317841),(965,1135025313731870844),(966,72845455270018329004703776),(967,15385147558008749203476),(968,14499618272979467206722),(969,8080520668986331078804),(970,1842030525603495980),(973,14794766178158820032578),(974,14942340130748496445506),(976,963862685744357416),(977,122060220833945),(979,1860113650837889111),(980,9150589481488032718968),(981,9224493560170953719986),(987,3547457),(993,3449161),(994,3481929),(995,3514697),(997,423386195876323335),(998,124826092304153396034289690),(999,1441205211099373585),(1000,1040450275608535175),(1001,3318109),(1002,1585320401457250321),(1003,756685010740740136),(1004,1026900988382969956),(1005,1139547059529613432),(1006,1441256892508053536),(1008,1265562078530797588),(1010,1787965337157812228),(1012,5192910949640395825658302993506424),(1014,563003285574426694),(1017,1134987379439861884),(1018,13909408037609945940021),(1019,2150173130585465956269840052797468),(1020,963850593599782998),(1021,122113314206249756928679968),(1022,1035908187637710950),(1024,609136020532996765649718132870),(1030,125358554021972),(1031,1008886589873487968),(1034,9445872508950864920789),(1035,123709488275604),(1041,131956428709984),(1042,67076719509535),(1043,140754200305877),(1045,51177427936563469212387987540404125700),(1048,67101729398244386517729422),(1049,1117012568181407864),(1052,3121529),(1053,3449113),(1054,77380144799408473028944017),(1057,887298197302730884),(1058,1116976830361927800),(1060,135255434117283),(1061,127008761233574),(1065,8301958157414907936913),(1066,68010010412640273331060882),(1073,232759023736076107084845989908),(1074,77380144848943670346965168),(1075,116561924366501),(1083,117659019452502),(1089,15053034108739421585474),(1090,123709488275615),(1094,62870046294216368882516103),(1101,1035947775090065607),(1106,9187514495383337353363),(1107,1117018059967356969),(1110,11806479210458009477145),(1111,9445818464106740195533),(1117,1130522268155822230),(1131,968382232652865668),(1135,60479649480735),(1137,279245718563225617),(1139,15302197369),(1140,131956429095008),(1141,945889561694751009135110316114),(1142,9076838540037863366854),(1143,123314344747336099095494722),(1149,76473450461726243993059496),(1151,15436415097),(1154,125909249695949),(1155,633900564528076347923328843936),(1156,66524480274463),(1157,9445872508950126370961),(1158,1441220602986995729),(1159,25692699239116721896062996),(1161,1080949679388434460),(1165,7859069664260307075112),(1172,792374722762038360430596038681),(1177,9335137992516583030937),(1189,77380587593335930254500013),(1191,33854018585804027250196524),(1193,125354929758238),(1195,125358553636948),(1197,140754468757692),(1198,8449590689239293116622),(1199,69823657410009289765077124),(1202,9445818456959444779215),(1204,1116972980930379896),(1212,64080337249461892902092932),(1219,8052809885368284702762095335383058),(1220,981902380337037398),(1227,2213825479221123907592),(1233,11363649245956354228265),(1238,4612194981814290841641),(1245,1711436586065633325),(1247,125354794885148),(1251,1540287703718486098),(1252,12618036870511105556559),(1253,139105000063037),(1254,29319845686869884097708052),(1256,210015110283326),(1258,1540287703248216083),(1259,115465919294318281243648078),(1260,28412966809682178847457300),(1261,28412966809682178847457288),(1263,12618009843414641926169),(1264,11363577188362316300313),(1265,3383639),(1266,3416445),(1267,37782916796576829731733536),(1268,18135842811238431282331656),(1270,37783433323428041827393568),(1271,68009604521225754697244822),(1272,1720442135448969278),(1273,138553766936697),(1274,118207835963539),(1275,65892360838755939798630540),(1276,116562259910788),(1277,3468379716618840866835),(1278,9445818456959444295825),(1279,238710573406298120),(1281,9187491977934352736390),(1282,16108011561),(1283,15369609379),(1284,3383679),(1285,3137917),(1286,563000536795152415),(1288,1387154318519672857),(1289,119858781192347),(1290,194071185047614),(1291,1031442526463230085),(1292,544988885386919961),(1293,140754468921580),(1294,210014103650355),(1295,609133602681357510002217107588),(1296,262470492037476332793527386156),(1297,227799103071384259407772860436),(1299,2271904730338006202848682145497134),(1300,8006643616846426308648),(1303,1724931989905735712),(1305,3121461),(1306,3416405),(1307,436896998315434013),(1308,1139543212245663940),(1309,3121273),(1310,16107503737),(1311,3514721),(1312,2892097),(1313,1445708813008764960),(1314,2629941),(1315,210015110414430),(1316,3449173),(1317,9335137994716412027049),(1318,1387190602873348132),(1319,29319845709414273399390228),(1320,544988887400448032),(1322,2892085),(1323,210015110414398),(1324,122105677222671446645841952),(1325,76473450484242044314583200),(1326,3137857),(1327,3407993),(1329,66524480405536),(1330,66524614623264),(1331,562997785398599709),(1332,57429843203460139597349006),(1333,18740564052032768300023828),(1334,1026940575633997924),(1335,999886538988003475),(1336,1153060609002873020),(1337,262472608100405039659508817964),(1338,999917328870719647),(1339,262470492037476332793191841836),(1341,633900261816902501809832304760),(1342,210013231210558),(1343,65287861030954679141539975),(1344,6198831172421740118044),(1345,6641530511650326749316),(1346,10268082216),(1347,3416373),(1348,53329870970909),(1349,1153060609002676412),(1350,2793781),(1351,6247244631740855176926266120110086),(1352,86871619936289),(1353,3514709),(1354,3726481016211514793992),(1355,3449209),(1356,1585329197751697433),(1357,1540282755445891091),(1359,8301994186211859808392),(1360,1013428126947205273),(1361,549486988798189593),(1363,9445872513350387933352),(1364,1139532766213980314),(1365,15384967400829514850324),(1366,1819512527466643500),(1367,1126021967331434643),(1368,67299104108408413215215053980158861333),(1370,1540287703248683030),(1371,703187724824897537175839735820),(1372,1531279404817883218),(1373,563017031751532604),(1374,138554572243065),(1375,1711436584387518493),(1376,136903425425432),(1377,208915598639164),(1378,208915598770236),(1379,8302007728900203405472),(1380,1121518367436087458),(1381,1116979577060319319),(1383,226503556562976),(1384,92368640614409),(1385,563000535117430816),(1387,554661822473859659052858130574),(1388,58488567378209363114481932416573603872),(1390,1540284404713799750),(1391,7859258812693931016216),(1392,1126035161941164199),(1393,1787965337627672585),(1394,972895731307806868),(1396,3449175),(1397,436896997912608790),(1398,118761551274131),(1401,175928370397215),(1403,12544240884268098887705),(1404,4612122915425703395350),(1405,9298240002969432588484),(1406,609134509375722246812889915525),(1407,1441220603456757785),(1408,210014908899359),(1410,37783433305410893599178784),(1412,65894242622850078675615876),(1414,16108011688),(1415,1139536614974398628),(1416,1139514621251829917),(1418,33551491928950896100589612),(1419,16107995257),(1420,136900472274968),(1421,1126026915603955899),(1422,9445872508948314439842),(1423,1108009767845683387),(1424,126455112409128),(1425,2287666510258040471572),(1428,125354526449688),(1430,37783433305411993916112928),(1431,67102393467518591576490129),(1432,1153054011731607725),(1433,131957435981998),(1434,77380550699847784177729740),(1435,4612235516959716245536),(1436,4612235516959112167456),(1437,810733705034899477),(1439,117661570228358),(1440,131955758006358),(1441,118761685950612),(1442,1585320400316006429),(1443,1711436586065731629),(1444,14020088513050473570349),(1445,1031443076219043973),(1446,1950076232515354632),(1447,562996688168656916),(1448,4612235505416387600413),(1449,549697972062271710891632468118),(1451,72846303802253867834663062),(1453,138553901154425),(1454,12544348967910376710169),(1455,563000536660877332),(1456,563000536660877337),(1457,563003285439946777),(1459,136900472373288),(1460,9076816018191838306482),(1461,131956697530468),(1462,262463237744553761984097697801),(1463,125358687567913),(1464,115456917283210310982418476),(1465,1085498366040080493),(1466,72845455265533977341075592),(1467,7047079607510927409172),(1469,9445818447611515347106),(1471,130857387704518),(1472,54407860551667615931891737),(1473,1783483730447679532),(1475,131956697530480),(1476,16107995177),(1477,14610298737421724516418),(1479,96725429033764857116467232),(1480,626470506182159633121891483793),(1481,136903627808916),(1482,68725986730015),(1483,1261083214357930004),(1484,68916630877785510250807453),(1485,138553766936617),(1486,15384967400829044949012),(1487,11363577184513824161817),(1488,210015110283311),(1489,8302034751047790207121),(1490,846763051877277829),(1491,4990042280206309504203040901742740),(1492,29319845686869884097691656),(1494,2515281262251981731506388558430236),(1497,1261030437799796756),(1499,999917878962176153),(1501,1585320401457291293),(1502,12987070831177568067609),(1503,125359358738473),(1505,68727597662268),(1506,126458064961577),(1507,3579060201952221798408),(1509,12819210398),(1510,2629913),(1511,1261030437799796758),(1512,10330361346456203501573),(1513,10330415394599735599109),(1514,1002816059063645395572853194758),(1515,10330415389651463372805),(1516,1121523316177813670),(1517,15238595925285077114912),(1518,67101286662872519467475079),(1519,9076811514592278274246),(1520,1441184868859060241),(1521,1117010915222388856),(1522,27808430103891370167140360),(1523,1121516718168203417),(1526,77380144799408473029337248),(1527,9445746396066469306528),(1528,14020088513050473963580),(1529,9445818456959444689056),(1531,106389973568538350619058208),(1532,66526292205593),(1535,9076811516241478590614),(1536,124830667713750491963473951),(1537,1085497266528452719),(1539,1031448570488758405),(1541,557140118928181498678174949518),(1542,131956697530489),(1543,67101729398243836627697809),(1545,72846082459336082153635976),(1546,139104060145787),(1547,1724930340168548374),(1548,8892366584155462828206),(1551,1117019159479066665),(1552,3800421121490753363990),(1553,562997787881807901),(1554,210015110225951),(1555,66523674968095),(1556,1130533264211607716),(1557,9076811514592278274183),(1558,1441214007192395808),(1559,1139531116677685405),(1560,1531277205727518788),(1561,123709488275652),(1562,1585320401255964704),(1563,10330559504839942021139),(1564,1697925787183579189),(1565,125354795540508),(1569,1711436585461653564),(1570,126454038732824),(1571,9297969744653746610197),(1572,7969961827575153287318),(1573,968378385436033183),(1574,9150553421901131186296),(1578,51177306289150288878322039418528088070),(1579,40047537162667575893057693577821429896),(1580,14020966716625668907040),(1582,77380144848955764907573422),(1583,1711466822836895851),(1584,1441185969176043549),(1587,25636356155),(1588,118211795779732),(1590,14094897806459651350560),(1591,175930249535520),(1592,108312969494662),(1593,1441220604194979871),(1594,1441220603255398417),(1596,118211795386437),(1597,30528586917451534510006291),(1598,563016477431971876),(1601,25636487227),(1602,72845418376549429549342860),(1603,210014103625815),(1604,2271899778577775274351287710793772),(1605,1040457419278680104),(1606,1589788262325731336),(1607,1819512527466668073),(1608,132506655146159),(1610,136354743648297),(1611,15302303785),(1612,74961592143371466978656376),(1613,210560637960224),(1614,549490835746947104),(1616,4612122918174616682528),(1617,2287666498711490576404),(1618,1445673074249859080),(1620,9335115446478148223133),(1621,1121528813870391512),(1622,1261090910469521416),(1623,136354743648359),(1624,15436906617),(1625,1139547611097391317),(1626,1261055726500126740),(1629,14094852763865636397081),(1630,9076883578784258318534),(1631,14942340134597927993410),(1632,14610298741271156064322),(1633,8412372896833289904169),(1634,12987070831177568526368),(1635,1585335794821480477),(1636,29319919473846178935898120),(1637,8523395679381877997718),(1638,1080990361252044841),(1639,262472003526792244406432153644),(1641,968389929234120836),(1642,7564011834922329342097),(1643,3468258130974243807252),(1644,72845455265533977341075596),(1645,53198639737299335484866695),(1646,495447639278747679),(1647,1139547611433017559),(1648,139104932864215),(1649,130307430326404),(1651,2150175605558518093897895155974188),(1652,7674638256168252850309),(1654,1711436586065690677),(1655,1585320401456799761),(1656,6198822165229935296552),(1657,1139548160853377249),(1658,1153060609606951141),(1659,50780751195580227617062952),(1660,9187564039927511056591),(1661,72543150154257864512987270),(1662,9076811512392851906713),(1663,2211045119104011747347490360803356),(1664,29319919527919614859411478),(1665,15839568035),(1666,131957436039359),(1667,1531274456545263635),(1668,37782510954696409440813088),(1670,609136020532996765652402487430),(1672,9224371956382669693087),(1673,1008898681883779112),(1674,120410819035284),(1675,1040457419279245364),(1676,131952670613544),(1677,6198813158030546354216),(1678,124808865546388),(1679,1585320400987488287),(1680,129757876101284),(1681,563006584780415061),(1682,129757876101316),(1683,756692158707171368),(1684,9076770979996407218326),(1685,1121523316177813639),(1687,1261055726500126728),(1688,56826646987983072070380302455355416580),(1689,1035925232349929606),(1690,1139547611097399511),(1691,57128128270896396512624776),(1693,9224480049372071608498),(1694,118761551708293),(1695,27808430103891370167156756),(1696,126457864577158),(1697,12544222866020157857817),(1698,32040113316021723254480940),(1699,15302197411),(1700,1013427027301343385),(1703,68009715161149554038136982),(1704,1153058410315129045),(1705,1445724207446810686),(1706,1387155418031472669),(1710,887308094182588581),(1711,8449626707038980866180),(1712,1031441426750275717),(1713,9076770979996205965462),(1714,175925887229977),(1715,36875853429412795251048468),(1716,9445818463005617553553),(1717,140754200355032),(1719,208915598639157),(1721,9076798002144061571207),(1722,8191327264457945718919),(1723,14228693133),(1724,74357461301979076927676551),(1725,136905372737751),(1726,1139543212245663908),(1728,9076770979996205637767),(1730,977398225181523992),(1731,1441214007192264721),(1732,1261030437329993745),(1733,1139543212782297220),(1734,765084727268989092659156451372),(1735,188022998622275),(1736,74357129229057803783684231),(1737,972894631594533017),(1738,118211795460249),(1739,954847243776589908),(1741,1441185969645789209),(1743,9445746393316548935814),(1744,544953148775776264),(1746,3468267142023198539796),(1747,67103315863271821324558481),(1748,127008962543780),(1752,68725181423645),(1753,9150292209824074612856),(1754,4058720597062372016160),(1755,1121514519010713753),(1756,72845344589573134576918664),(1758,14942245541958624911366),(1759,1441205211233746973),(1761,9076798003793396162710),(1764,562997784928837649),(1765,1139543212245655740),(1766,968378385436033174),(1767,4989982851225372735606097517396112),(1768,122115601602514899060604972),(1770,98967322140813),(1771,125354527105048),(1772,20771337599841348607198328976205774877),(1773,29319661214925547374821384),(1777,15385147560759206117436),(1778,16108011641),(1779,1085494519158989007),(1782,9076784491345179041942),(1783,169882935812127),(1784,563017030140936221),(1786,562997787881627670),(1788,544953148775759880),(1789,544953148775776276),(1790,1076479072627450006),(1791,262463237929012188375112933380),(1792,86441664369572614550798343),(1793,1085498366040055973),(1794,66527768715296),(1795,1139543212379906212),(1796,127008962560166),(1799,1008926177124515936),(1801,1031448573710205077),(1802,1720443784515035223),(1803,12544348973408069525524),(1804,193520556802065),(1806,2211045118801780238390740591689772),(1808,122060287959187),(1809,140754468831411),(1811,9076811514592278274198),(1812,1387177408666705956),(1814,188022327492687),(1816,13909876463652198326292),(1817,69219231389185426411004063),(1818,1387137825576951828),(1819,103915929854108),(1822,1040455773166313607),(1823,119687567288493311217205314),(1824,8744770122914773704864),(1825,12986944728738600312893),(1826,1540278906819698713),(1829,1135033558257049641),(1830,1108016365720846471),(1831,9076811512390771531929),(1832,563000534982983711),(1833,1720442134777831503),(1834,72845344585069535083765900),(1835,15385039467769401614361),(1837,72845344585069535083864209),(1838,116561924366485),(1839,8707894651362471149736),(1840,8302003224201131188381),(1841,123709488275589),(1842,175925081923609),(1843,1860043277261791294),(1845,1441205211233648665),(1846,262473513614020486333089488900),(1847,28412966809682179250135048),(1848,1387207095547764772),(1849,14094852772111974023247),(1850,126457663250599),(1851,277331515939669825596911108140),(1852,18610530701354691351287750754771795977),(1853,465524723136475796680574788007636817199108),(1854,15089828501747556081668),(1856,1720443784716410974),(1859,222108462866476),(1860,972894627769163909),(1861,1031443076219117701),(1862,9445872508949925068945),(1864,12545173132139743846429),(1866,14094452012774811615326),(1868,208915598762037),(1870,1387164214124453908),(1872,1108010315654938774),(1873,1040429382202810518),(1876,1387137825308483604),(1879,59847953106111429574983815),(1880,14647012049144898576388),(1881,1139543212245418021),(1882,534854480019622002423021887620),(1884,725163654659670032),(1885,15089733919010300411908),(1886,9076816015442857910427),(1887,67103463518288104782012558),(1890,69823915677937673894011027),(1891,72846304058987637320040653),(1893,1035947774888738918),(1896,981897982156013608),(1897,6641539518845151330325),(1898,1711436585126035509),(1899,228702579818544),(1900,1387176309222187044),(1901,1819512527668027438),(1902,756690507694317608),(1903,8264952076524132671509),(1904,3813571725788089097428966604677465285943738412),(1908,841892320200977537018154623016),(1913,1085469776657326242),(1914,210014103674911),(1916,105014904504479),(1917,3136185199805092503558),(1919,1153060608197542061),(1920,1585320400517324825),(1921,62870046294220767264604295),(1922,1008893737839919200),(1924,1720442135448633391),(1925,193520556802127),(1926,76473782548155019698937988),(1927,11363685274753373192237),(1928,9335137992517187395744),(1929,1720550987703746607),(1932,1116980128896811128),(1934,15302156409),(1935,562997787680301081),(1936,1116971880478351369),(1937,9076883578784056729766),(1938,9150598490336890331256),(1940,9150598493085333971064),(1941,136354877866085),(1942,9335137992516180377759),(1944,9445872502350774812829),(1951,1261023840260243476),(1952,67103463518288104782012566),(1953,76171182104325592301797508),(1954,619039843447665090482360778939),(1955,1261055726097432583),(1958,126033652911562739270451205),(1959,2535563671855448907461402672087084),(1961,508939744919584785),(1962,74958714018894318900813844),(1963,15385471813333629181972),(1965,9445818456959042035872),(1966,126459139850336),(1967,2287666498711490560008),(1970,8080394567646874599564),(1973,126459138850857),(1975,1080987062784229417),(1976,125355600699432),(1978,117661570228367),(1979,9076870067985174937806),(1983,32039855016569794759639046),(1986,1950091627557322772),(1987,1391626030229389320),(1988,131952670466088),(1991,1153060609606852813),(1992,136355549839480),(1996,9150648017835143397476),(1998,127008962388143),(1999,9076879075184429351078),(2001,136354877866025),(2002,136355548954665),(2003,136354877866097),(2006,9445872508947844579485),(2012,34155733495824480947347476),(2015,633898146602641133520477913256),(2017,8707894651362471190696),(2019,139104060399804),(2020,8892402629995650212007),(2022,74959046177398833338679416),(2028,126454038077464),(2029,9445854485755523735705),(2030,14906410421716219428896),(2032,153933305774097),(2033,9335137992517187002513),(2036,138001461330070),(2043,125355601100824),(2045,7748752015258965038000574357143584),(2047,1031448573979041925),(2058,7859159740101682143365),(2061,512564606734553706001419346056),(2067,136354743648369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2617527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c4169830300ad 0x175435e83570bee 0x2ccc14182ac80af 0x2f641fd80130486) (w 0x175435e832f066a 0xf740e18153021a 0x15c2ea86bd02a6 0x90c71387188387)) (q (w 0xe0e1ee801286af 0xa14319870f11d1 0x132c22c86bb1cbe 0x16d41c184cd07c2) (w 0x10346b5832d06ae 0x17cc0e18057021a 0x175435e85f107f6 0x2ccc45d43578606))) (q (q (w 0x178c72f804b0506 0x33721cfc10d0baa 0x37b42b588d103d2 0x224c1768e0f1b86) (w 0x2cca223c9211332 0x1c3c15682d30506 0x37f41cf8459088e 0xd5c32e83031ad6)) (q (w 0x1af41a180570386 0x15e003810d0baa 0x70e0e4822b0d75 0xc9c695832d086e) (w 0xa1459985650cea 0x1af438782ad0506 0x8ae6b5810d0baa 0xc0e4c080530e31)))) (q (q (q (w 0x3d0a115c4590455 0xc9c695842d0392 0xa0c1428b330cea 0x8ac2f18e5f007e) (w 0x35ac2ea83030e1e 0x33b20e4c10d0686 0xc7431a822b8d42 0x8b439d884f0bc6)) (q (w 0x136448787e71526 0xc0e1b980f90972 0x26021abc10d048d 0x23321cfc0530e1e) (w 0x18cc0e1444784d6 0x10b421b82ad050a 0x17c4131832d167e 0xe7c1ab81c90be6))) (q (q (w 0x175435e83431ad6 0x18cc57041c3821a 0xab40078285099e 0x91c216843707c2) (w 0x17c4086851d1406 0x175435e85f304c6 0x1eac14286328393 0x10b421b84df055a)) (q (w 0x175435e8319048e 0x72438c832d0a4a 0x98c2f8810d0386 0x7262ea86bd0be6) (w 0x280a18cc18d1339 0xcb43d5435788fe 0xa140078327099e 0x10b421b82ad1e86))))) (q (q (q (q (w 0x1af42fb82d304c2 0xe7e28e810d0baa 0xa0c72f84590559 0x1754123839f1666) (w 0x1164123439f821a 0x2ccc1418e5f055a 0x137c35d42478baa 0xa14181832712e2)) (q (w 0x10b457d82ad079a 0x17dc1698261065a 0x7241cf8893048e 0xc640e185d50d7a) (w 0x1c02b810d0002 0x70e1a180571682 0x70c1a180531681 0x2a9a02bc10d00ae))) (q (q (w 0xf9445a41c38e1a 0x19b411684b313fe 0x3f0c34a85e31f7e 0x248403980010baa) (w 0x98c07083c48393 0xa445ab831106c2 0x1b340e442479922 0xf7c78282470c8e)) (q (w 0x1af41ec84e109be 0x175413588d111f2 0x144c4c083731126 0x41a181c30632) (w 0x10120e4c51d021a 0x1edc5f08871040a 0x33b44ff8851116a 0x191c1168dd50076)))) (q (q (q (w 0x34946d48d5f0c6a 0x9ac03988d10392 0x224c4c083730da6 0xd0c28e85131242) (w 0xc642ea810d0002 0xd0c76f41c98386 0x33b4428873b0642 0x44b883730da6)) (q (w 0x33b46008846848f 0xdcc18d86a10d46 0x1b4c0dc43279bde 0xc9e19388910373) (w 0xb22196ca3319d9 0xdcc19388cd1da6 0x1b847a243278002 0xdcc59d82c8873f))) (q (q (w 0x81c20242c98002 0x247403989fe87cb 0xf9416488b1111e 0x91c2918517064e) (w 0x191c1168dd50076 0x34946d48d5f0c6a 0x175408680010d7a 0x91e0e481c30632)) (q (w 0xb262f182cf1f7d 0x145c2df8687120d 0xcc41cf42cf8e26 0xe5424185f70026) (w 0x10142e489071b3e 0x3408685d50d7a 0x223c223896e864f 0x1d6c5688164873f)))))) (q (q (q (q (q (w 0x21821f2c0f91556 0x221c44888811b92 0x81c109839f07ca 0x7840008367072a) (w 0x1a6c16e8b38873f 0x1b4437083830cda 0x2f621f2c10d0002 0x133c19884371406)) (q (w 0xe7c1f287ab06ca 0xf340e1832703c2 0x397431a8d770a46 0xf84006800f0622) (w 0xa4475e82cf0c8a 0x43438982c90c8e 0x175428b88491922 0xd0c44942c98d7a))) (q (q (w 0x17544b889810606 0x91c1e681c90592 0x43400081c30632 0x384c3238404859f) (w 0x1fc4bc43278bc6 0xc9c6ae803f0546 0x2f840b2887103c2 0x2aac03987af0eb6)) (q (w 0x10344498edf1aee 0x36c445a82cf0686 0xb24490897106e6 0x40e48247079a) (w 0x70c18c85d5021a 0x235c207895e80ff 0x17842f1803f0096 0x12e2ea82850c8e)))) (q (q (q (w 0x19141888b691c1d 0x379c0258e5f0522 0x1754648810d0d7a 0x1fc65588f90386) (w 0x14dc60783948097 0x61c3708b1b06ca 0x3af20c3c3111df2 0x60c0ef880f1ffe)) (q (w 0x61c707847d0902 0xcd43db8be110e2 0x17cc2f8838510a2 0x1914342831119da) (w 0x397c1488ef90c6a 0x248447c85d51922 0x60e086800106e6 0x19742728d8d1499))) (q (q (w 0xffc00c85f3098a 0x2bb440782631a56 0xf6403989ff116a 0x8b401f830312e2) (w 0x191c2f085e3079a 0x35ac35e81830526 0x1b4c490899512a2 0x12c4c0826b11a2)) (q (w 0xc641b985d51126 0x43400083430386 0x1c02b807f1956 0x28542d440078682) (w 0x234c25c8f1e8097 0x3d1c54740579306 0x60e54d898680ff 0x2daa0c3c4ab0b99))))) (q (q (q (q (w 0x7261a080070c26 0x1712115c22b0639 0x91e2c8815115fa 0x2e1a142cb6f0ce5) (w 0x7261a080070392 0x2e2a084c1530211 0x39c0ad8ae315d6 0x15f45218af28547)) (q (w 0x325c00042c983de 0xc0e0038bbe859f 0xc0e18183411241 0x2cd2193c33d0001) (w 0xcc6501842d0946 0x291a1b2c66b137d 0x4c5f9856b182e 0x19b435786b503a6))) (q (q (w 0x81c2fa884b0cba 0x1c4c1ab8330872b 0x12e46cf83948663 0x5541cb820716de) (w 0xcd4006800f0246 0x7243898d510686 0x7246bd80070d7a 0x1c1b2839686af)) (q (w 0x436986bd1aa2 0xd5c0e48713067a 0xcf40298b6e86af 0xd5c0c68d7b0686) (w 0x19ca1abc1c9000e 0x1c4c6a88d7b0682 0xe54454439f8d7a 0x247c0aa866b0972)))) (q (q (q (w 0x1c6b58d7b0662 0x1b4c006800f0246 0xcd41a1833d0002 0x1af43898d51123a) (w 0xd5c1cf818d0682 0x16c19841558392 0xd5e30d80568663 0x247c463837304d5)) (q (w 0x37d4440435786ae 0xe141abc3571122 0x1b94198884b0796 0xcf400081550246) (w 0xccc19783410686 0x35ec1cb8d6b066a 0x1af40e487131aa2 0x14c1424155800e))) (q (q (w 0x5540a38356850b 0x35ec1cb8285031a 0x354400383430682 0xcf400081230d7a) (w 0x231a0aac1c90e26 0x2dbc48f432f8c36 0x5560aa83028663 0x1cec03f84390639)) (q (w 0x1f9c3d7875b10ae 0x2464491844d1cae 0xdcc07c891f124e 0x37c5bd81ae8667) (w 0x21cc01784af0112 0xe6477c88e30526 0x1524369837301f2 0xbe02b820716c2))))))) (q (q (q (q (q (q (w 0x291c1a28f5710ad 0x172432e856b06aa 0x3d0206fc2071662 0x81c254822106aa) (w 0x211c18480da8443 0x18d42e78ced1ace 0xd64267845f1636 0x214c0d7800f007a)) (q (w 0x5ec6e7804f00be 0xd545ab82610522 0x176c06f856b0b26 0x81c01782210b92) (w 0x3e44aa89a100ae 0x1b4c1b284b906e6 0x2dbc5b0855b0a92 0x6341cb80010666))) (q (q (w 0x5541a18341050a 0x7243898d51067a 0x186c18180070d7a 0xe5c142818d0666) (w 0x1af46a88343000e 0xc0c389833d0002 0x335a017c3410392 0x35ec017403d83d2)) (q (w 0x2ca2017c1c90606 0xd041a18887000e 0xd046a3802f00af 0x62c5fb402f800e) (w 0x2a3c52a8ad880bf 0xdcc6d283a1073a 0x3a1c29a88ac81b7 0x39c397872b0856)))) (q (q (q (w 0x1b4c4f680db01ea 0x32842a285750f96 0xa1a06dc37303fe 0xe245ed85a913da) (w 0x282436985751c2a 0x26ec4278a3f108e 0x37206dc1ff01b6 0x37601786bd02e6)) (q (w 0x2a2406fcfad1151 0x154c06f415591c2 0x369c45440df91c2 0x16a4184856b1aaa) (w 0x1cec403890b0eaa 0x21a403580650916 0x2f9452787e7146a 0x37c3968d3f03fa))) (q (q (w 0x3e42768155065e 0x246447083d103fe 0xd9c4ad40df8c36 0x13fc751832f02ea) (w 0x19bc13086b70bea 0x248a06fc0df1922 0x16406f895507fa 0x35ac0178ff709da)) (q (w 0xcf400083430682 0x1d7440680070392 0x1c1a08d6b0a26 0x1c029833081bf) (w 0x5561a18341067a 0xd0449780071735 0x37e06f815502e7 0x5561a080070661))))) (q (q (q (q (w 0x5542898b631019 0x35ac1a0802f000e 0x3fdc19e800101be 0x5561a18341000e) (w 0x62e40388571ff5 0x29dc07a83f50e55 0x38a41908c5f155a 0x15140c58a8713ca)) (q (w 0x2cb41a7846b13da 0x1b4c1b981ff18f6 0xefc00082330aea 0x1a8c211805e831b) (w 0x2a1c71489a3129e 0xd3c4f686270316 0x11ac119818d075e 0xdcc0ff8b2d0a8a))) (q (q (w 0x17e2ba80010da6 0x289c2088a5d1c29 0x10420c5c46b0f3a 0xc9424b80cb0e02) (w 0x62c2468ddb0a6a 0x25544d085550a8a 0x7fc02f8b2d0f96 0x15d4369800106e6)) (q (w 0x1c2f5805f80e6 0x37c0aa80570cf2 0x32e0e4802f067a 0x246406dc0db1245) (w 0x19e400385eb124e 0x55402b86d30682 0xbc19e800101be 0x17d2065c0cb0392)))) (q (q (q (w 0xb3a06fc66d07f6 0xcf45c0415596c6 0x154430d818b910e 0x55444a418d805e) (w 0xd0c1a0818d1246 0x29ca0aac007005e 0x2cb424b8da50a8a 0x15ac149844101c6)) (q (w 0x14245ab8a6d09ca 0x54406e8ded1ac6 0x25cc46985130986 0xdcc30d895511fa) (w 0x1af464b8001172a 0x1b4c02c81c9000e 0x37601781ff02aa 0x22a43998119078d))) (q (q (w 0x142c272856b1be2 0x2e54463815109de 0x130c19e87d10002 0x374470891d0a26) (w 0x554369802f0d7a 0x1c19880071fee 0x1c340b983410686 0x5ca06ec1c90196)) (q (w 0x32e0e480cb0e1a 0x2464369892701b5 0x1c2f5805f0682 0xc5406581c90cf2) (w 0xc9c02b802f01ba 0xbe52e89d0800f 0x17e2ba8057915a 0x102a065c3731941)))))) (q (q (q (q (q (w 0x40a06dc2e11c2e 0xd4453b40dd81da 0x94403a83c88207 0x28469b415582de) (w 0x144c271416f880a 0x159c00941738986 0x6cc0e281b0831b 0xbbc32941b1811a)) (q (w 0x72609f8c48838b 0x3c0a0fec4c509c9 0x17645c442218412 0xa1608988a884a3) (w 0x131469d83230df9 0x4c58442878dba 0xc8e76e892e8607 0x23a197c47511d9))) (q (q (w 0x23e06280bf054e 0xcc600e80190c55 0xcc20c3c213030d 0x84c0c38bef0b96) (w 0x6ac04284b48667 0xc0a19ac00d19f6 0x198431c43038032 0xd163db8e6a867b)) (q (w 0x2c8a1a7c6691b69 0x2b8c0b1435586d2 0xdf478786ea86af 0xe565058c4286cb) (w 0x16444c143979d02 0xf34210439f91a6 0xe8c6a98d64877f 0xf9635f8bde878f)))) (q (q (q (w 0x2c321fac7131619 0x1c59043fd800e 0x108e2228b14881f 0x10e626485951a21) (w 0x1e82223c4af10d1 0x2cb448e856b1592 0x71e36988e1038e 0x113603580f502c1)) (q (w 0x239a22cc0671da1 0x2dca22ec8ff1bce 0x20841fc44638cba 0x11ae24685a10f22) (w 0x87680a821d0fad 0x3a1a14bc57d052d 0x3d942dd40cd819a 0x2146348a1707b6))) (q (q (w 0x105c2d7446f840a 0x55c2a985031a86 0x1c49644179152 0x9346454477924a) (w 0x24b433c8681181a 0x333a23ec1ff000e 0x1fdc0fb8c6f1c0a 0x24b2241c44f0b06)) (q (w 0xa1444344898d96 0x46e08d8000850b 0x12ce372832306e6 0x12d65f68f5b1da1) (w 0xfc225dc58f19f1 0xf6449143f18952 0x1c0c15a81731376 0x2464428885f1586))))) (q (q (q (q (w 0xe743698007124a 0x544277856b1b4a 0x38c1b98b95118e 0x130628984c309ca) (w 0xc741828e751b99 0x36941cc84c10e76 0x54469484ef0ad6 0xdcc35f842d000e)) (q (w 0x38c4978b95118e 0x130628984c309ca 0x13040fc81ff0509 0xa1628984c309ca) (w 0xa1448e8b631631 0x3dc2142cb67125e 0x12dc27484c187b2 0x108226dcab5099f))) (q (q (w 0x8dc543892307b2 0x3d45eb89e90eb6 0x10ac5c58e7d15c6 0xdcc22089271232) (w 0x8dc26789c8846f 0x24944ea81ff09b6 0x2b8c5eb4421800e 0x133e2158b8b1cfa)) (q (w 0xd5a26dc573043d 0x28fc26d8b8b099e 0x1084428884f0ec6 0x1104493891913aa) (w 0x24940ff83ed0bda 0xa8c0b14357800e 0x49c11b442182be 0x279440284db0842)))) (q (q (q (w 0x1fc43f589e30ec6 0x24641f685ed06ae 0x1c4928441124e 0x8c3f2423783fe) (w 0x2adc09681271c7e 0x1dcc0af8165177a 0x1e3c125875b100e 0x2b8a1abc55901e2)) (q (w 0x81444644219232 0x122c05688690116 0x24642108e3f0b5a 0x231c0938441124e) (w 0x94a056c0610256 0x151435180271392 0x27943c7831d0642 0x1eb43d789e3150e))) (q (q (w 0xc1c5c1425386e6 0x204439d831d1c6a 0xee415d80ad0842 0x1c4928253115a) (w 0xdcc0ff83571152 0x49c48c89270882 0xc1c15d8ee0815b 0x151445683b90d46)) (q (w 0x278c3da831d0b82 0x1d643b08a870f1e 0x10860ff83730eb6 0x10840af80ad02c9) (w 0x38c08c810b0fae 0x7fc1ab88a9046e 0x1c49289271232 0x40a056c3730882)))))))) (q (q (q (q (q (q (q (w 0xaec2b685730532 0xee46638ab7032e 0x1ebc4038773076a 0xdcc2ac878f0496) (w 0x42e26084ea8207 0x246408188a90226 0x1c4928441124e 0x8de05688870a42)) (q (w 0x1c49280e30215 0x8dc05688870a42 0x33c40aa410b923e 0x44c0c684e515da) (w 0x80446388a910d2 0x42c0f081ef03f2 0x2d9c05688870a42 0x10c4216892f11c2))) (q (q (w 0x378a056c285123e 0x348c492410b89a6 0xa1448f818d800e 0x2b649780ad123a) (w 0x201c0ff87a11989 0x8de48f80db146a 0xc8c0fc80dd198d 0x2d7c00081111152)) (q (w 0x278c403884f1392 0x1f7c51a8a930f6e 0x12e42a880db0fce 0x1c492892f1232) (w 0x11240cc40db81c6 0x92c40387730b5e 0x15640fc81030f1e 0x45c25981131152)))) (q (q (q (w 0x249c48c80db123a 0x231a06dc0e3125e 0x358c7688595172a 0x130c48d8d730286) (w 0x2d9a06ec91d022e 0x146c06e855116be 0x24bc06d891f0d7e 0x2d9a06dc0e3015a)) (q (w 0x221c49780dd96c6 0xe8c017410381b6 0x3b442ca88c71aca 0x1afc2778d630ad6) (w 0x15f401741118986 0x231a017cd650746 0x12cc088802f02a2 0x2b44978103123a))) (q (q (w 0x772017c0db110e 0x1e3a081c1df0336 0x4463ad84210aaa 0x2494493891916ce) (w 0x2474259891f000e 0x170208bc0e3046e 0xeba0a1c29b065a 0xad439583f3004e)) (q (w 0xee40a18e8714ee 0xe842a2855504a6 0xc9c02f8ca1073a 0x59409681270da6) (w 0x2474259811702be 0x249c48c891f046e 0x7fc0718007124a 0x221c06e891c822f))))) (q (q (q (q (w 0x221c08b802f0a26 0x18a017c92f01b6 0x2494493891900ca 0x1072031c551000e) (w 0x20243e18063005a 0x2c1e78317092a 0x1c49289271232 0x24bc58c8551083e)) (q (w 0x22940aa8ba68017 0x21a4443813f0a36 0x8040ff88c71152 0x23840f081ef03f2) (w 0xa72016c6bf000e 0x1f741a340638412 0x1b5464440db83ba 0xc8c22b8b0513ce))) (q (q (w 0x316406d82031502 0x1edc51a89e51572 0x126c70c8811100e 0xdac3eb806310d2) (w 0x358c0e48d75096e 0x3b4445284610b2e 0x24640da8be7027e 0x1afc00386c9124e)) (q (w 0xb4005892f0aa2 0x2e28d80ad005e 0x15440058605118d 0x15440c5891d125e) (w 0x3b42005c91d125e 0x2e4c005402d8b2e 0x34242d5400b805e 0x7fc1a3888680c7)))) (q (q (q (w 0xa8c43140db8d92 0x276a06ecbc70256 0x59208bc8630546 0x10720c5c1ff0842) (w 0x202430087c30616 0x1eec215848d09b6 0x62c07a871d0e5e 0x155408b81270f96)) (q (w 0xfb40ff85ed00c6 0x278c73d419b86e6 0x24c402880b08e6 0x2e2c15d848d09b6) (w 0x2b8c45683b90e86 0x1ac0ad825300de 0x37408b81270336 0x17b403187cb0aaa))) (q (q (w 0x148444383ed03fe 0x1c49289271232 0x18e1b984d10ad6 0x62c12981430771) (w 0x29dc2158e7d01ea 0xe741d085450aaa 0x24640e386d300be 0xdcc0038925124e)) (q (w 0x45a02fc1ff08c2 0x39c07a855507ee 0x17c0e688631a02 0x2494493891903fe) (w 0x17e1b9856b000e 0xaec2e0877f0639 0x2cb2049c3b50772 0x2c6206ec6d50a8a)))))) (q (q (q (q (q (w 0x247c27284b700be 0x18c27284c51da2 0xbc056892f16ce 0x247202fc00b123e) (w 0x247c497805f031a 0x2e545b3405f8016 0x399c5674063918e 0x271c35183648287)) (q (w 0x1ebc4f18a8713ca 0x33a4693415b8f5a 0x81405084a7181e 0xee416e82e710d2) (w 0x1e74743829302b6 0x2384493891908c2 0x156445485550a8a 0x50c303892b0da6))) (q (q (w 0x2cba0adc007124a 0x66c08b8ad10246 0x7f40be8521110e 0x50c1cc815b1da2) (w 0x18c49389190f42 0x156445485550a8a 0x24941f68551123a 0x2b45b3891f000e)) (q (w 0x24bc017800b00be 0x45c1b98b66822f 0xe40b74117925e 0x1f5c10e8ed11d12) (w 0x29bc53f84eb03fa 0x21a444383150a42 0x78410081ff01b6 0x156448e88a9022e)))) (q (q (q (w 0x17c03180ad0aa2 0x2c62017c92f005e 0x24bc01780cb03fe 0xbe5b3800b123e) (w 0x170201cc7131aa1 0x3b6202fc1f301e2 0x38141dc8ced052a 0xc5408f406386de)) (q (w 0x32e18a8120815b 0x206dc3390001 0xc541c841178676 0x48611f8000823f) (w 0x9220a1c3150695 0xc541c9415b862a 0x62e1c6800082df 0x20c6c3151701))) (q (q (w 0xc5471b419b861e 0x72618a8ede838f 0x23ea10ec3151cbd 0xc543b34237862a) (w 0x92618a861e847f 0x2129c3150e95 0xc5413942859732 0xa6658e800084e7)) (q (w 0x14a14ec31505ed 0xc545414053862a 0xad618a88548547 0x3ad217bc3150809) (w 0xc54155430b862a 0xc3e18a8c468557 0x218bc3150a81 0xc541af410d821a))))) (q (q (q (q (w 0xce18a8032865b 0x2156c3150559 0x1a8c5cf4001850e 0xa4013828789b2) (w 0x25f400389748053 0x3fc7a68320862b 0x3fe420873b106e 0xce60a681470ff1)) (q (w 0xc7a0f8c06f03e1 0xb844c2433b81c6 0x130c4ae4347862a 0x2441db434b8a22) (w 0x4545a540918162 0x278c41d81828163 0x3a1a0c1c7ad0f62 0x2e2c0c18dbf06ea))) (q (q (w 0x151c2ba81f90f3a 0x3bc4fd41838aae 0x3a1c5c187470fca 0xdd416f8bd1073a) (w 0x60c29a83251b7e 0x27ea077c57503f2 0x279411540e581ca 0xf444f4183950e)) (q (w 0x81c5f9422b91b6 0xd5e3fa86ca864b 0x17ec7318d8b1865 0xe36170840a86bf) (w 0x1b1c6258e4f0619 0x358c71385b48723 0xe4e26185111866 0x10a21d7cc230719)))) (q (q (q (w 0x10ba1e7ca87146a 0x1902082c10f020a 0xdcc3768ced089e 0xfce65f8ad8821f) (w 0xfde003860f1309 0x10f2202cc6d14ed 0xdcc0854395872a 0x2882085c55116be)) (q (w 0x7e46df82df06ea 0x102e14b86ca86eb 0xc0e26384c50605 0x270210bc05b042d) (w 0x1c6c7984421983e 0x64c01583208853 0x24b2015c76f150e 0x2bfc3fb4193881e))) (q (q (w 0x248464480030536 0x249c2ba858301da 0x113c42087b71232 0x1b2c41b89e5158a) (w 0xe1a207c6d31576 0x17ac47f4387871a 0x2b147028e1c887b 0x22a419181f31576)) (q (w 0x1b4c3728919124e 0xe84365883713ca 0x322c1424449873a 0x24941c3836706e6) (w 0x185c2074285887a 0x231c1c38207050a 0x15d4490867917f2 0xc8c2248d9a881f))))))) (q (q (q (q (q (q (w 0x1b942c1840f1152 0xe1c36588410f6e 0x20dc4f280cc881f 0x1b2c42087b7076a) (w 0xde43e58bd5019b 0x1d8c48c892703e6 0x20d44f18a9b1082 0x3dda1bcc3870d96)) (q (w 0x23fc47386c50baa 0x231c09e820b0d56 0x2744612865d0732 0x20d450484ed148e) (w 0x28a449083870d96 0xde44438cc709a2 0xe1c365883f147e 0x3b1c76843799152))) (q (q (w 0x112647f88e708ba 0x115e2c085870fed 0x34f427280d5143d 0x1b0c7138c2b0b16) (w 0x238447f8a3d0892 0x171206ac5110986 0x81c314445d841a 0x1b4c58088c70b26)) (q (w 0x1b2436588351412 0x35448f83870062 0xe8c16e878c8983 0x15343ce44c594ce) (w 0x78455d80cd0ac2 0xe1c3698919124e 0x231c0f284c4819b 0xc8c06685c50b26)))) (q (q (q (w 0x247c01883870946 0x1304454846101aa 0x3b1c47340cd947a 0x334768843d124a) (w 0x44c7f08886819b 0x12bc0fe886901c6 0x231c10380cd0b12 0x20d43b18a091602)) (q (w 0xe1c36986cb1082 0xde2066c0d5123e 0x130606a891f0b0a 0x3c4c257848310d1) (w 0x279450485c5158a 0x20dc41a820b0f6e 0x1b2c55d88871082 0xde42b5857f081e))) (q (q (w 0x33419184c1118e 0x134448c89270da6 0x247c1c380310b3e 0xde2066ca3d01aa) (w 0x147c4438a3d081e 0xde606a891f019a 0x348469284e10555 0x322c4638635040e)) (q (w 0x27940188c25158a 0x1b2c41a8a09106e 0xde406a891f070e 0x103e06688e711fe) (w 0x84c4638ad11a5d 0xa142074483840e 0x21043b183790906 0x33428f88870d96))))) (q (q (q (q (w 0x289a066c0d5123e 0x319c2a28a77168e 0x249c2348005087a 0x28241c48e151232) (w 0x27942ba826f106a 0x1b2c41f8a3f106e 0xe1c36980cd1242 0x249423e8a26800b)) (q (w 0x7fc21e8bdb0b5a 0xe2470a8919124e 0x15d413788351412 0x20fc51f883713ca) (w 0x12fc1c386d30d96 0x20d44f1800515ba 0x1606689210d96 0x3560028a85110d))) (q (q (w 0x289a142c49b0fa9 0x28fc13789270c16 0x2b0c2a2833d107e 0x20dc4f28ced06e6) (w 0xe2463380d50da6 0x1b2c41a8a091c2a 0x24641c380cd1242 0x249469088e686f3)) (q (w 0x18d415583791ca6 0x80c3d086d319da 0x27941c3803109da 0x1b2c41a8a09106e) (w 0x44c06a80cd1242 0x1600288871152 0x29dc249849105e1 0x31cc1cd82bb0f2e)))) (q (q (q (w 0x9341da844501ba 0xdcc0f78d1f00c6 0x249c00288c70aee 0x1cec3db83871232) (w 0x28fc41b89e51082 0x33449086cb107e 0x279406a8abf01aa 0x24841c386cb106e)) (q (w 0x31bc2024005819a 0x298c2aa85450536 0x2b0c67681ff1e26 0x21043db86d306e6) (w 0x20fc51f88351412 0xb1453e40d58d96 0x20746448729197e 0x1b9c3208f0b1032))) (q (q (w 0xb62ca802c849b 0xaae0028449123d 0x248448c892701a9 0x44c5a142c5819a) (w 0x247c44385151152 0x3344908abf000a 0xde608b82c5858a 0x104a155c2ab1479)) (q (w 0x2b4424d841d07ce 0x2484002891f10d2 0x53c5ee4387819a 0xe1c102846f0fae) (w 0xf34365883f0f8e 0x10dc2ca817d1a2a 0x1448f819b0556 0xb1408d8379110e)))))) (q (q (q (q (q (w 0x46c20588c68237 0x3344908919124e 0xb042328cc68237 0x210441f87b7147e) (w 0x1bb436a86cb14a2 0x46c45483230ab2 0x24641bc888703fe 0x28ec37280cd1242)) (q (w 0x231c61782aa8237 0x24bc48c8927052e 0x2484002891f0236 0x1d520cdc6cb019a) (w 0x1ac032873b014a 0x1b2c6fc8dfb1082 0xdc407881f51512 0x66c45480051232))) (q (q (w 0x381a052c0cd1242 0xaac32186c30002 0x46c49788e711fe 0x247c30e892b014a) (w 0x9cc00040a5800a 0x175436e88150dfa 0xaac32186c31c0e 0x24bc4738a3d11fe)) (q (w 0x29444385150236 0x36d2000c005123e 0xff449640058932 0x24b42898d350002) (w 0x12cc1ca40a58002 0x257427283a31246 0x16442c7858b118e 0x144c2618007124a)))) (q (q (q (w 0x24846bd892b125e 0x449680a50016 0x449688e11592 0x3360008192814b) (w 0x1cec6c688511691 0xe8c64d411b8da6 0x7d60f2819b984a 0x24b406681c31255)) (q (w 0x29448f82810002 0x3361a1892c814b 0x29401788271241 0x3e22139c001125a) (w 0xbc49082730e26 0x24b40038925014a 0x17ac58640018002 0x2a5c24440a58cf2))) (q (q (w 0x39d2139c9d110b2 0x82c55083910d56 0xe641d18145118e 0xc48f851904e6) (w 0x9ce4968001123a 0x282451f8e430e0d 0x15443658835107e 0x1b4c139892101a2)) (q (w 0x9ce000891d125a 0xeb474a8c350845 0x24aa155c36706de 0xb0616e848b1806) (w 0x1a8418d82951cd9 0x16b453182c10e06 0xb214acc67124e 0xe3c5888c0f1cb6))))) (q (q (q (q (w 0xe3448f892f11c2 0x3602016c001123a 0x996098826502da 0x27c12f8cf714d1) (w 0x2e943588fe904ca 0x804434802d0dfa 0x45c15580ff052a 0x23841cc83a10d8e)) (q (w 0x231c09f892f1256 0x282463388410e76 0x2eec54088a9106a 0x247c365883f147e) (w 0x247420585eb071a 0x3fe49389190002 0xed4100802d10d1 0x1c1c36886fd06ce))) (q (q (w 0x2eec4548a8101fe 0x4fc3db8a09147e 0x231c4208835107e 0x2464493840b0d96) (w 0x247c49788871256 0xb6000891d071a 0x33f40f086fb118d 0xd9c35886d1096a)) (q (w 0x33cc28c80671436 0xb449087111b96 0xe34497891f0c86 0x221c1a1892d04e6) (w 0x17ac2ec8001123a 0x2482016c0a51256 0x271a005cd7b0016 0x70c005891f0972)))) (q (q (q (w 0x2a5c57486cb125a 0x2944958001123a 0x31d4223869281ff 0x6346768f4f0c6a) (w 0x19944908713064e 0x291c1ce802f0cba 0x2e844e8892d0da6 0x247c339843d071a)) (q (w 0x448e8919124e 0x2c47f892c822f 0x213442c81170bd6 0x24ac01680ff0f62) (w 0x3f24654418d814a 0x238432e8b150526 0x111461a8c670c86 0x16b42458bbb1152))) (q (q (w 0x544186880903fe 0x2474496840b118e 0xe6449389190002 0x213442c81170d8e) (w 0xb40ab80ff0f62 0x294495818d0386 0xd9c4f0818a84bf 0x62e3818e950d42)) (q (w 0x2c5412f828b1431 0x30d422288a90316 0x1ec448c81ff1776 0x216463386431012) (w 0x1b2c420873b01fe 0x24ac0c681c3125a 0x448e802d014a 0x3504699869884bf))))))))) (q (q (q (q (q (q (q (q (w 0x5446e6850f00ba 0x231c1cc865d0b22 0x1b446b287070e06 0x388c50d83670d62) (w 0x24843888dcb19e6 0x45c0c6864304be 0x3fc3d8884d10b2 0x29449585eb005a)) (q (w 0xd34150824c805b 0x3442a885ef04de 0x3f8202ec6d313a2 0xefc31840a581f2) (w 0x3464f2837301f2 0x249407fc0070a01 0x1c442e44117805a 0x11ac5888c14831b))) (q (q (w 0x16a42d6841719b2 0x33bc0ff8c3110d2 0x238449389210b36 0x21043b186791232) (w 0x20d45048837146a 0x24b4365883f147e 0x448e8925000e 0xcb41668298849b)) (q (w 0x2414388822306ee 0x814126425f8baa 0x231c43484170292 0x14ac0c48cef03fe) (w 0x10c4482825f1242 0x1d8c51a8a3f0882 0x210441b883f07c2 0x1b2c1e68d77007e)))) (q (q (q (w 0x190c7038de71a4a 0x246447089270ce6 0x2474003892d0baa 0x249408b88870002) (w 0xe8c4e84117805a 0x231c36588351412 0x2474001891f0b22 0x344645424d8002)) (q (w 0x1b2c42088370e76 0x448e8007125a 0x24944438117125e 0x91c0534117805a) (w 0x1034105814903ba 0xe8c4638c91028a 0x23844e8824d0732 0x1b2c41a8a090baa))) (q (q (w 0x247c28c8de70d86 0x24b4000891d0006 0x45c0168925000e 0x1c4412f8458814f) (w 0x379c28c80a7125e 0x24744708003123e 0x2494003892d0002 0x4c2053c117005a)) (q (w 0x24141108cd91a36 0x22a46bb803f07c2 0x349446388691d72 0x381c14b82851776) (w 0x248402e892f0c86 0x27945048a3f014e 0x1b2c41b8835107e 0x176448c88e1124e))))) (q (q (q (q (w 0x2474003892d0baa 0x249433c81170002 0x24940038501005a 0x42c52f402d805a) (w 0x1c496810d00bb 0x29e4978001123a 0xf5c287804119a5 0x1b0c2f584ed07ce)) (q (w 0x29bc7748d16822f 0x231c2b5804118e2 0x210439d802d0afa 0x24b43658837146a) (w 0x91e000891d000e 0x8c01281f90329 0x29bc0bb87e51152 0x448e89190192))) (q (q (w 0x10343eb4023918e 0x1f1c20e82470046 0x20d45048c83107e 0x1e6c3b48b8b079a) (w 0x11043c887bd022e 0x524295813f07c2 0xfc2be88c70b3e 0x24ac32185e11c0e)) (q (w 0x249c48c856f0c3a 0x1c49680010d96 0x15ac2bc80a70baa 0xca011c8e1005a) (w 0x1c14743810d0526 0x8c2d084d50d3e 0xf341f08441197e 0x190c70385e1007e)))) (q (q (q (w 0x18744958de70cde 0x20dc41a8a351412 0x246447089270d96 0x247449686c3005a) (w 0x1754053865d0002 0x3f40864023800e 0x29bc454855309ba 0xfc63881490a56)) (q (w 0x23842f085e3079a 0x231c2ea8e4d0ad6 0x20dc51a802d0afa 0x1b0c2cf80230d96) (w 0x448e8007125a 0x8c3218d188047 0x8e003892d014e 0x17543a78b1f0521))) (q (q (w 0x191c3228ed10d86 0x17c41fd88e101fe 0x3462012c6c30baa 0x27e4086821d1c06) (w 0x942f085e3007e 0x17540008007125a 0xce28c8bb6804b 0x210441b873b01a1)) (q (w 0x19d414182ac814f 0x171c23c89050d16 0x3fe28c82110b8a 0x1cec07f80d1110d) (w 0x22a43658841106e 0xb42b586e51b62 0x2474003892d0baa 0x9401189210002)))))) (q (q (q (q (q (w 0x3fe11b8dca804b 0x178c1e6822d050d 0x140208bc0f90bc2 0x1c012892f01fe) (w 0x8e64580231242 0x145c1f28c2b080d 0x8c59040258d7e 0x2e0e1800a81ff)) (q (w 0x24ac005860b1259 0x2e011892501fe 0x247c01680031a25 0x8e000891d0016) (w 0x8c0c940cd819a 0x1d6c54380d081ff 0x27f41938869014a 0x221c07f892b0e26))) (q (q (w 0x24741c6856b019a 0x8c496802f1242 0x2c48f80010ce6 0xfd42e340cd805a) (w 0x2d7444385230416 0x157c376884d1492 0x231c06688a90646 0xbc49085850da6)) (q (w 0xe34011892d000e 0x15ac005891f0ce6 0x6000891d005a 0x2e00384370049) (w 0x1b1c265814b0a1d 0x967438dbe8047 0x248c473860108ed 0x164c3c340018002)))) (q (q (q (w 0x20cc0038eca805b 0x3363078314805f 0x20ca068c9330fb5 0x192434c40ff8b16) (w 0x65603e82808327 0x5a628281690a1d 0x70e30d8e3d0001 0x8765e9872b0821)) (q (w 0x403d807712d1 0x91e08c846e846f 0x2126c6f70b59 0xd5c086425f8682) (w 0x2254622821b0bd6 0x2132c3990c2e 0x154418a40db81b6 0x9be2f58007138a))) (q (q (w 0x4be25c8373025d 0x27a2024c0490ea9 0x97a034c0f500d2 0x22bc4c4427387ee) (w 0xe8c32e88cf1e5a 0x1b4436e87070e06 0x1b2c41a8a0919ea 0x15ac139898d0e22)) (q (w 0xb7461388ce8503 0x9cc4c68a5b1e5a 0xa040c642878c86 0xa1c4c4818d8952) (w 0xa063888cf50dba 0x21ba143ca4b10ed 0x3cb42de88cf03da 0x1b7c0c6898914b6))))) (q (q (q (q (w 0x1c4447a8cf50dba 0x24220c6c2810c86 0x26340c681e106ce 0xa1c4c6428184e6) (w 0x88c4c4428784e6 0x224403682291de6 0x233c105820d040e 0x1b7436f82870502)) (q (w 0x23d40c681e119ea 0x372c139898d0e22 0x486090800080db 0x20ca0c6c6170fb1) (w 0x1c385420b894e 0xa0630389988453 0x383a143cac112f9 0x1e52145c5970b2a))) (q (q (w 0xed41dc839d05ca 0x270214ac2df0866 0x1b44c14005800a 0x1b630e86171316) (w 0xed402f82bb1055 0x210402187b70e76 0x1b2c6fc8dfb14c6 0x26c214cc0f106e2)) (q (w 0x365a150c6070c3a 0x50400f88431a92 0x7a4449401f8272 0x227a09cca9111a2) (w 0x227a0a0c8db03d2 0x2a2a155c8bf03e6 0x30a437e42ad8e22 0xb1621889f68583)))) (q (q (q (w 0x1ff2186c6770d25 0xc6e48880070c02 0xf12191ca0707c1 0x1f641e2831b1e3a) (w 0x279408e8ac4865b 0x35f43f986cb106e 0x18d426683cb18e2 0x47619683c51a06)) (q (w 0x1c3fe860f04bd 0xf1408e89110683 0xcb419183c4823b 0x89c78e411d823a) (w 0x1f6418d87f3023a 0x89e3f9811d044e 0x4741e58a390999 0xba18dc7f3031a))) (q (q (w 0x10bc21d831b0c02 0x28e43ec8227086a 0x1fcc08e83cb099a 0x89e00d8226805f) (w 0xce218dc6e10871 0x9a41a3432382a2 0xa2e2c8828a865b 0x229219cc7ed0719)) (q (w 0x10b47634347800e 0xb6106802c869b 0xef21abcb510719 0x147c09b43778996) (w 0xde63128e76826f 0x32221c3c627144d 0x198c19e43898c4a 0x60e1b98182867b))))))) (q (q (q (q (q (q (w 0xec2015c0fb0055 0xe9c6e7400f801e 0xe562a884a08723 0x5521cdc6d31e25) (w 0x127c0e24155841e 0xa607b8028838b 0x207bc3490001 0xbec00042f985f2)) (q (w 0x8ee11d800085f7 0x217fc2ff0001 0xbd4000427784ee 0xbce179800085eb) (w 0x203ec07d0001 0x1dc000407b80f6 0xcfe19f800080ef 0x212ac2550001))) (q (q (w 0x974000425784ae 0x96e12d800084bb 0x211ec23d0001 0x9c400042418482) (w 0x9d613a800084e3 0x212cc2590001 0x99c0ad400184f2 0x9e6133830082b7)) (q (w 0x4420a1c2670285 0x18940d3411186e6 0x99e09085e4834f 0x17842f282af02b5) (w 0xc0612d85f6855f 0x31f436586a11871 0xeb613387d88693 0xd2611686350691)))) (q (q (q (w 0xf2c08e85e50bc2 0xeb2017c18d005e 0x188c1e5811d0c2e 0x1b14180418d805e) (w 0xabe1578cc28603 0xeb6365883901a9 0xec60fd8c751fb9 0x1c3fe82af04bd)) (q (w 0xf2c08e802f12d2 0x4761a08968805f 0x84c609418d831a 0xd0604282ff055f) (w 0xbfc1dec25b0001 0x133408c8334877f 0x1bd406380990956 0x38245ad40bd817a))) (q (q (w 0x98c725433593e6 0x8f400043c584b2 0xcfc19543cb85f6 0x263c1e58b5711ba) (w 0x188c200805b00a2 0xf144f98b5b066a 0x27d2195c915157a 0x1c140c686a10676)) (q (w 0x1cec504822d0482 0xb7442088350002 0x22840f48a650d96 0x237419f839906ba) (w 0x19740868b57066e 0xf2c14883110be6 0x245436285d51e46 0xb740e08c268677))))) (q (q (q (q (w 0x23741208001077e 0x5140a8878b1142 0x79c6d041c18676 0x228446e807b10fa) (w 0x48c0a281510f16 0x15ac5ff41e780c2 0xc3c504897f0e12 0x1b2c6fc899d106a)) (q (w 0x25ac45081e90816 0x3482187c3a3137a 0x23745ab833b8c8e 0x79c13a833f061e) (w 0x11fc59f81c100c2 0x4342ea85f30cba 0x2d6c19a86230d8a 0x70648a8abd13e6))) (q (q (w 0x21c17c807b018d 0x21040138f84810f 0xdc436582991bf2 0xcac0e0402781e2) (w 0x9a0f3c25b0383 0x25ac4de829983e6 0x36f4683872a861f 0x16b42bc88ee8657)) (q (w 0xbd414843358b5e 0xfb413e435d85f6 0xdcc115427d931a 0x163c07f43c5938a) (w 0xf6c08c84e881ff 0xf6e4be83d78986 0x23321f2c5170975 0x17a21fac96f0b22)))) (q (q (q (w 0x99a1fbc64507b2 0x99e2f085e50692 0x34740718e310d95 0x4841348b5b0e46) (w 0x10b41fb834d0c8a 0x182c1ec8c330862 0x99c4e143498c46 0x262c4d780310baa)) (q (w 0x182c30e86230692 0x85a133c3d91866 0x1974682811b1ce2 0x1b141808f77167e) (w 0x8b409089c506e6 0x17842f286210c9e 0x10b41a685d51382 0x30cc4c689b90862))) (q (q (w 0x1474133896707b2 0xb6416b81de842f 0x1a7433b80d70b66 0xbfc05682a30d2e) (w 0x3f8446d887b0116 0xc843d28761196a 0x12a444f842d06e6 0x347467989c501c6)) (q (w 0x90409087230d5e 0xfdc322845f045a 0xa8430789c10952 0x99c4c682171362) (w 0xf646198431085a 0x30a06bc51d0a3e 0x56a026c0c7009a 0x5fc0c64037806e)))))) (q (q (q (q (q (w 0x48613082630522 0x13b402980310659 0x2c3c11e8ca88063 0xc2418f417f8c9e) (w 0x3434694421781ce 0x175412084fa84c3 0xc7e1ef8ae484cf 0x3da130c4c304c1)) (q (w 0x3de00389930c1e 0xde2196c36d08a1 0x96c7044349889e 0xf7e03b8cda86db) (w 0x303c08e82f90112 0xc821fec2050e66 0x11d4432440f9f0e 0x4400b82268827))) (q (q (w 0x105e12b8f22844f 0x4c00c801d0319 0x35f411188668027 0xd64357835d0bc2) (w 0x1b941138a7119ea 0x163c4b240198c86 0x252c13c8698803b 0xfc0ad42278cee)) (q (w 0xd66615844284f3 0x2fb41f58f5b0025 0x8f419d43eb8a22 0x22417c82b68677) (w 0x8f42f14423847a 0x1fea218c651085f 0xf5421544358e56 0x21403d80be87ab)))) (q (q (q (w 0x8e43bd881a817f 0x228418788c08873 0x10ee0b388b8861f 0x314045809d0661) (w 0x1294198409d809a 0x37fa04ec09d0956 0x43a198c2e900d6 0x284009410f8872)) (q (w 0x108e32884228873 0x6c00880170319 0xadc22a84b08023 0x5e04480c708f6) (w 0x31a00dc4a90025 0xade102808905f2 0x97403b814f1d5d 0x83c66a425d8802))) (q (q (w 0xde2221c105087b 0x111e37686eb0ab6 0x3b5a224c0e305ed 0x3642228c10b06e6) (w 0x1bc73c414f829e 0x1dc03d84cc88ab 0x6ac0bc802e88b3 0x36e4045807700f6)) (q (w 0x22c1ef402f85fe 0x91e1238013031a 0xd4c2034469840a 0x46450b446b86d6) (w 0x11de2da8c6888df 0x31223cc40d1889 0x3161028db90872 0x36e406284a70025))))) (q (q (q (q (w 0x54444040c585fe 0x7040bf80128873 0x1754648805d1bda 0x1b1c0a8825b1bce) (w 0xeac6228dd71102 0x1b24205833f0a56 0x86c27680590b3e 0x10c4654405d8022)) (q (w 0x12f420c84d882ff 0x1cec51a80290eaa 0x210441b82970086 0x1b2c3a68dfb1bf2) (w 0x3e4276805903fe 0xcfc43f402980ba 0x20dc39d8a351d22 0x45a02ec6cb1082))) (q (q (w 0x28d408bc6430baa 0x19fc61d827f0e76 0x1d340138841106e 0x7fc5b1830f0d96) (w 0x13b402c805d02ae 0x10c45ab40298052 0x354466897f02a2 0x17544a48977052e)) (q (w 0x1b2c41b89e504b6 0x25d4008833f111e 0x255c30e860b12f6 0x395400940298052) (w 0x369c0ea85970346 0x2c441c783a9013e 0x44617820502a2 0x9142cb883080bb)))) (q (q (q (w 0x8140a884a70142 0xa5447741a38022 0x10aa13fc5790b46 0x15bc24a85a5052a) (w 0x179c01b82c0861f 0x1bf40d986af1aee 0x373435c8168806f 0xea40ee82d106d6)) (q (w 0x6ca0b4c1450d8e 0x10346bb8b11020a 0x19242ea8d251922 0x219c69241058022) (w 0x4167038643020a 0x13c00982210885 0x234c0d1805d185e 0x227a027c011020a))) (q (q (w 0xd5202ec25f067e 0x28fc0c442c1860e 0x6263d887b51076 0x17020a2c1450871) (w 0x312168c7b70e76 0x10660308355840a 0x4432185d502fd 0x1f461780c482ff)) (q (w 0x8040f7887b11b6 0x106443d443983c2 0x3aca20ccfe102ca 0x2aac19089a7079a) (w 0x110e54380f91cae 0x29dc3ca848d0669 0x2a1c3da88110b82 0x10643ad87610ec6)))))))) (q (q (q (q (q (w 0xe741d188db185e 0xcd607c89671372 0x11f61da84430f5d 0x1bc40882f10689) (w 0x12343cc8cc90b5a 0x3b6c53b873d197e 0xcd4160847d06de 0x3e44b389b90cf2)) (q (w 0x12343328db485e3 0x1acc37e43358af2 0x7fc21c889e868b 0x4d441d819c8873) (w 0xed465183090f62 0xbc402e41359646 0x67621c854f0a86 0x1bf465486af0861))) (q (q (w 0x4458889a70c86 0x23405d8b9c85e3 0x20cc17d864b0eb6 0x5446178b570832) (w 0x4407c825b01be 0x217c20d8b4c811b 0x399415f8ef51b6a 0x23446d857d0312)) (q (w 0x259c4dc805d01f2 0xf4458883a10872 0xae417886011362 0x3e3a02ec011033a) (w 0x30bc41981511fd2 0x142be808d91b6 0x232002c59f0e36 0x197468280050746)))) (q (q (q (w 0x95c2fb85f307f6 0x17542cf871b1e62 0x270415086c31f22 0x10a2002c01100ba) (w 0x1f43c1408d8022 0xb3416c887b113e 0x78410081ff07f6 0x95c00285f70be6)) (q (w 0xa842ea86c3011a 0x1744e0859f1f22 0xcd43ab8134800b 0x1202ec17500b2) (w 0xa4c5ab400584be 0xed446d8e8702a2 0x1f600889b902ea 0xdbc2198e87069d))) (q (q (w 0xa3a03ec25b00fa 0xedc142836f06d2 0x21743db8a3f076a 0x2ee2b78a7d10be) (w 0x1ccc17f81a308d1 0x67615f894e8313 0xb246da836f06d2 0x236c2be83a302ea)) (q (w 0x28742198b8e851f 0xcd433283a11d0e 0x2824408873b0f6e 0x12342bc85ad100a) (w 0xb3403e89b0859b 0x1f4c2d688110f6e 0x15a42bc848d0ffe 0x1f64b389b9175a))))) (q (q (q (q (w 0x5d441286d11395 0x19c423a8696859b 0x5443d488330a1e 0xbd416688db185e) (w 0x18044d382f10c86 0xa3a166c6c70986 0x96c06f8833185e 0x110424a82cd1362)) (q (w 0x227c0ff8679083e 0xa3e002897d1b2a 0x126c391842d0599 0x624625887b0d6e) (w 0x2ec1cc83a311b6 0xbc432182b904aa 0x19e44dc8601134e 0x14b46ca889f03fe))) (q (q (w 0xe2c5e58fe88177 0x440da81751396 0x70c3578288859b 0x1ccc5ab818d0506) (w 0x2f8c4d382cd11b6 0x20cc32483db069a 0x2ec4d8825b01be 0x1b94147807d0a5a)) (q (w 0x365444f81ff031e 0x1f6008800512fa 0x11dc0c084fd1551 0x10040cf811d09ca) (w 0x1b0c12b85f707f6 0xa8413385d5011a 0x130c03e89c11f22 0x97c002859f12fa)))) (q (q (q (w 0x96c5bb8c4a800b 0xa4412a8dcc80fb 0x77c1498a1306c2 0x175c02e83991d0e) (w 0x3c40fc837109da 0x2a2446d81510d8e 0x1e7421b89b1117e 0x444dc896708c2)) (q (w 0xbec10c8830811b 0x1a5a05dc01105fe 0x350423f808d0c86 0x236c53a836b080e) (w 0x11aa046c8bf1512 0x17406083990432 0x167c0e583e308b6 0x236c0fc837112ce))) (q (q (w 0x26c445f80f11512 0x47c37e40c186d6 0x11dc1e586dd0636 0x14463480c10c86) (w 0x3418b814f04b2 0x13b41b580bb011a 0x29d40a886c70b3e 0x22fc54488db0986)) (w 0xa3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792724804889280552),(1,123703179010133),(2,626462645434024829849736486952),(3,2040039),(4,9224227824150619873437),(5,136904298946775),(7,65894427049734230607339653),(8,163),(9,14631420108),(11,39881383598817348051967330852317307016),(12,77380587593330983593213992),(13,1085491219885859022),(14,9445818456959042117839),(15,68008054787536537946587164),(17,122060220711059),(18,122113314174719611600470045),(19,36573917050352873572114457),(20,7933054781343073214504),(21,126032730542822310992363525),(22,1153045213557809297),(23,4888568318259059134431117915365416),(24,9334737114967692730421),(25,1013431976379170969),(27,42041622582405044272643125059493732393),(28,1121531563320549589),(30,3468258130974176649236),(34,136355549855864),(36,25994524856627063637032964),(37,4058720597063177322528),(38,7674638256168252833927),(39,2821372338201655233386724697136609604922015774),(40,12706374328357802422997929151572502611540511632713489041391641),(41,1139537709519003701),(42,113260906021007),(43,4612122919272450531353),(44,876630),(46,1148620422238251843905966429281316458270498836),(47,11807303344999421419545),(49,940931155286215545139826630688),(51,9445872500154771898583),(52,18135842833758628912242693),(54,1139534415145148502),(59,79723788034088),(61,79723788017704),(62,38385819537108943194421767873184923668),(63,419274401176634167214013678438018506235924),(65,5192910944804581848725343574360209),(67,7674624745369370665000),(71,515044717463179285298995593348),(72,435606627913749041256376095974953524011016),(73,435612607086797223265232412327411653541908),(75,9961593115210722435078),(77,106690655276233193636855816),(78,4868335443787030466444542472159367),(82,1261054628464893969),(83,13909876424616851185689),(86,5756068780064155664437),(88,1031443076219084933),(92,2031683),(94,326708461102071424518298853211619086925960),(95,62870046285209169761968168),(98,596752991296396552040602468392),(101,7822104116319625445429),(102,116556286296105),(104,626472622171562597210433724536),(105,12544200348019135275027),(106,940872213253341466814000308249),(107,1031448024290336973),(109,426024),(110,4612122919274396745760),(111,1085494518219399334),(114,3468379716619109343251),(116,3579082729298824781846),(118,1711436584253612092),(119,2150175606465433765491256347303961),(121,14020912673427523215380),(123,136904231297120),(127,9150598493086072537208),(128,20771337599837721755763337266649415684),(129,67102393467518591308046478),(130,5132046386646723830472228623065241),(132,72544072545535535401287812),(133,15385615950514420883509),(134,15504023604),(135,63140865403075183619903355176106631172),(136,46691668915620048241965111133295812628),(139,6896781912779218200117640310464537),(141,6267574086694400671307309401997365),(142,80273342496888),(144,69821812514896399675121796),(151,37782842964560689389543455),(152,76470978287233507569860753),(154,5638722814242485515288590311170068),(155,8855450583508538564742),(156,123155906756641),(157,8523368657784918974599),(160,1116979579208007713),(161,136349642825769),(162,118207633670168),(164,69823657410009289765150852),(169,131955824976004),(170,4381522934052627903213456376086673),(173,774709854475821097),(174,15532302638996890222600),(179,1139537164662710374),(180,69521425950580042477330585),(183,1135011022429847605),(185,136903627808964),(186,53330340913183),(191,76473450461726242986237992),(193,1878069771338424340),(195,9445746394416463192209),(196,596752993325781595628848160808),(197,7748643116132403557150895005933593),(198,9798992004),(201,77380587593335930254631088),(202,76472970765273749857050711),(205,562997786203914271),(206,33854018585804027250221100),(207,1080981019094589574),(208,14906410425567597207584),(209,8892299031258013606033),(211,519972228317351984283084773371408185507884),(212,6383316631413488566420),(216,61964495758257750625460372),(219,4612122919271846379549),(220,563009330606235673),(224,138549606187129),(226,508960090515537937),(227,103915594154037),(228,8264825944947502260245),(229,125358352932996),(230,4612122917624860639254),(232,1022572326136232493918474911748),(233,9224385467181551575197),(235,9335137981520325779596),(237,1139542655241158743),(243,1135034108012863528),(248,1261037034668236817),(250,562997786203906077),(254,120411020501140),(261,74962293128650168258928760),(267,1387137824704372755),(269,548888),(270,53174799168548894943934784293369430022),(271,1585320401457242144),(272,7674561691126296838279),(273,1139543211977056432),(274,51177306242105847302383458256748224518),(275,348491185451052776250480853790731445338153),(276,1121519460101652521),(277,614066017663774076246428131348),(282,131951999524894),(283,9150242665829321605160),(284,10773348923201055662084),(285,95118829854760),(286,125905692565544),(287,633901773748859185507886874677),(288,125905155432488),(289,9335160511064878801074),(290,72845455256526777952116878),(291,296761951278108389826778061775202835111976),(292,1139537705760907317),(293,15790975927630359339028),(294,520009944837184115238220113565045204811808),(295,9335137992517186986129),(296,16106954793),(297,9334737104521325355032),(298,11745419304),(301,15503515688),(302,8523364123394603802664),(303,2039848),(304,74357424381469331945603206),(306,860271100101074968),(307,1040457422299242536),(308,1139537163924217958),(309,562997786203906073),(311,9298199461219823001693),(312,11208532008),(313,16711860310),(314,11074084904),(315,11879391272),(316,887303695665373225),(317,6490650879656382460319024048816132),(318,846825948167763167173962620953),(319,6490633545776819462191660346548265),(320,131956428562528),(322,193520556818449),(323,116556286296088),(324,9335178530957926088861),(325,1004420928095117408),(326,9335160511064878784659),(328,102266259734690),(330,15090877862452845158432),(331,13909390025412540121119),(332,4464589483685653487641),(334,7932640442480773734425),(336,16644882545),(337,5756068781163868618805),(338,105016045478050),(340,9445872479810987868322),(341,1116978479696379937),(342,1139543211977056444),(343,72846082459334432886194312),(346,68010010412627078923042869),(347,62870525909568882736169000),(350,1585320401322631193),(352,279255616047022100),(354,61963351925008394980835468),(355,563009330606374944),(356,53331683049503),(357,515045321926098099812703469702),(359,15301247017),(360,1950087778729721876),(361,9076879075184429613254),(362,927846537203146886),(367,175925014896672),(368,16979255381),(376,626472622171332882290671648808),(377,97318524297256),(378,132503030849576),(379,76168673036345256067563573),(380,97318390079528),(381,132503030833192),(383,132503030603816),(384,127008761233448),(385,117112150016204),(389,534854480019513913832874475573),(390,77380144848955765042036910),(391,6490633545776819408144616527405097),(394,116556286443604),(395,702645114753835061),(396,138555176222816),(399,8449581681490282053765),(401,87421308928086),(402,77380144799411770892738717),(403,2039860),(404,15089733919008555704326),(405,1002834193910409017964586123268),(406,1387177408666705940),(407,1108012517094465743),(408,2292174748450567792612412645105673),(409,77380107905920325609824401),(410,463924093235216416),(412,53332153114694),(413,1085494519158644776),(414,37783101327077308130410554),(415,1253416),(416,72846082373759442292351016),(418,139104060145843),(419,1121515068900688019),(420,33853944789828779494457388),(421,8449622215536330580174),(422,8892371100950639321293),(425,67102725648525156399825031),(426,72845824128356207287140392),(427,549486988999696413),(428,74357424422003927817052366),(429,436899745416683537),(430,1085469776657268776),(431,9335137992516717682876),(433,14966907031),(434,114859316620756203868667949),(437,15436669071),(438,127008962560040),(442,53171270007002193323556708664991883293),(443,1035949974515990675),(444,33853944789819433645621292),(445,51177427936563469212387985891740778502),(448,1585320401255530525),(449,1031444175261311109),(450,1040435979473903751),(451,277332120254960645426268094510),(452,277331515718263861816842534956),(453,9335183037310157815970),(454,8322211925),(456,609128765907920195582329798800),(457,9076829532289255514262),(458,2535578531065224425210870703341584),(459,4612194981816908365884),(461,1720550987905073199),(463,8412728730129971986462),(466,74357239914028594649202823),(469,131951596871704),(470,37783396452457890665898009),(471,47834460495901),(472,122113314260292952322678801),(477,991299),(478,1040428281952796712),(479,8892371065211611840552),(482,623996739030503505970575351828),(483,4612194981814156386329),(484,950348591616016516),(487,15384998935372755279892),(490,279806488733480985624857493553),(491,968391031631618181),(495,53198639737299335484858408),(496,116561924366468),(497,125358017388676),(498,1121528813467656399),(501,9445818456958974992544),(504,9335137992517187469517),(505,551315922979298520173117263185227532304416),(506,8302039252440206442526),(507,1085493418573537444),(508,115465919339359775612452942),(510,36890397437417626601627096076671451176),(513,72846599139315178533879943),(514,4259921470764850812715404016878568210239422496),(515,126457663250566),(516,1387155418434150425),(517,544993835538202655),(518,127008761372807),(519,18135842811234582790307848),(520,14906410421715749642272),(521,9445818463005751959728),(522,28412966877247718599942169),(523,9076883578784056729640),(528,1117024664419237929),(529,76473007546182902513541160),(531,10330559516384881221654),(533,15053020595190753755202),(535,1062975421308837928),(536,1139536614974136360),(538,53171412006145085447069421624235180036),(541,1139537164662259740),(542,7564011833272793464977),(543,67103463518287554891948182),(545,8458391277344917656434328134393881),(546,1585320401457225760),(547,63140865403075183620047479161483542572),(548,76168673036345255529979925),(549,1080990369707753513),(550,1261037034399776773),(552,69215615295851844900134960),(554,2271793298505211346592743012057097),(555,2150173131190039546540496714457116),(556,1080944184649654312),(558,8302034751047790223505),(561,1085481871217647725),(565,69521425910060841983803551),(566,227056735150159),(567,1031442526463303813),(569,128452427041132916653998094),(571,8449590688689537269908),(572,8338896678808546385944),(573,7637744768020833730696),(578,571993285661066193087746924678),(579,609136323133350497794323972231),(587,3579091732647842619412),(621,1585320400987480096),(631,1121518367436087446),(635,29319919527894322736472084),(643,999917878962077846),(646,11363757328498918924313),(666,1445708812538994720),(670,3468258130975317549076),(708,8302021240248908120223),(716,123160269340877),(730,1031444175731146949),(736,11807303344999421444116),(744,118761551708181),(745,186922681524277),(749,9445746396065931976861),(758,4612122917624860950560),(766,1117018059967438951),(776,980554900497293909559236362269),(792,15384967400829514850329),(811,1080994217999302828),(819,9445872506202756513861),(826,131957436039342),(827,131407076245678),(838,1720513061868322878),(839,9224371956382870790301),(850,1878068121400131634),(853,68010047279112320812572822),(876,188022595969046),(877,1261061223655587857),(881,140754200223957),(912,14499438108649850052614),(913,8707894651365021622478),(917,1823994134176776196),(918,1531279404817883156),(920,1040457419950776470),(921,117108659953811),(922,9335052420825128099997),(925,3547445),(930,3481873),(932,3468379728164115685401),(936,1106912743459423043588),(937,3252503),(938,25994340227052891329839108),(944,3514649),(945,3547417),(946,13023838211936069525533),(949,3318043),(950,25691961333321128002977817),(952,9187491976835109216406),(953,3514653),(954,3547421),(955,3383583),(956,3547423),(967,15385147558008749203476),(968,14499618272979467206722),(969,8080520668986331078804),(970,1842030525603495980),(974,14942340130748496445506),(977,122060220833945),(979,1860113650837889111),(980,9150589481488032718968),(987,3547457),(993,3449161),(994,3481929),(997,423386195876323335),(998,124826092304153396034289690),(999,1441205211099373585),(1001,3318109),(1005,1139547059529613432),(1008,1265562078530797588),(1010,1787965337157812228),(1012,5192910949640395825658302993506424),(1018,13909408037609945940021),(1019,2150173130585465956269840052797468),(1024,609136020532996765649718132870),(1035,123709488275604),(1041,131956428709984),(1045,51177427936563469212387987540404125700),(1049,1117012568181407864),(1053,3449113),(1054,77380144799408473028944017),(1058,1116976830361927800),(1065,8301958157414907936913),(1073,232759023736076107084845989908),(1089,15053034108739421585474),(1090,123709488275615),(1101,1035947775090065607),(1107,1117018059967356969),(1110,11806479210458009477145),(1135,60479649480735),(1141,945889561694751009135110316114),(1154,125909249695949),(1158,1441220602986995729),(1161,1080949679388434460),(1172,792374722762038360430596038681),(1193,125354929758238),(1195,125358553636948),(1197,140754468757692),(1199,69823657410009289765077124),(1204,1116972980930379896),(1227,2213825479221123907592),(1238,4612194981814290841641),(1245,1711436586065633325),(1251,1540287703718486098),(1254,29319845686869884097708052),(1256,210015110283326),(1259,115465919294318281243648078),(1260,28412966809682178847457300),(1261,28412966809682178847457288),(1263,12618009843414641926169),(1265,3383639),(1266,3416445),(1268,18135842811238431282331656),(1271,68009604521225754697244822),(1272,1720442135448969278),(1273,138553766936697),(1276,116562259910788),(1282,16108011561),(1284,3383679),(1286,563000536795152415),(1288,1387154318519672857),(1291,1031442526463230085),(1297,227799103071384259407772860436),(1303,1724931989905735712),(1306,3416405),(1307,436896998315434013),(1311,3514721),(1312,2892097),(1313,1445708813008764960),(1314,2629941),(1315,210015110414430),(1319,29319845709414273399390228),(1323,210015110414398),(1324,122105677222671446645841952),(1326,3137857),(1332,57429843203460139597349006),(1333,18740564052032768300023828),(1335,999886538988003475),(1338,999917328870719647),(1339,262470492037476332793191841836),(1341,633900261816902501809832304760),(1347,3416373),(1348,53329870970909),(1350,2793781),(1351,6247244631740855176926266120110086),(1354,3726481016211514793992),(1356,1585329197751697433),(1359,8301994186211859808392),(1360,1013428126947205273),(1361,549486988798189593),(1365,15384967400829514850324),(1366,1819512527466643500),(1367,1126021967331434643),(1368,67299104108408413215215053980158861333),(1377,208915598639164),(1378,208915598770236),(1379,8302007728900203405472),(1380,1121518367436087458),(1381,1116979577060319319),(1385,563000535117430816),(1387,554661822473859659052858130574),(1388,58488567378209363114481932416573603872),(1390,1540284404713799750),(1391,7859258812693931016216),(1393,1787965337627672585),(1396,3449175),(1397,436896997912608790),(1398,118761551274131),(1403,12544240884268098887705),(1404,4612122915425703395350),(1410,37783433305410893599178784),(1416,1139514621251829917),(1418,33551491928950896100589612),(1419,16107995257),(1421,1126026915603955899),(1425,2287666510258040471572),(1430,37783433305411993916112928),(1435,4612235516959716245536),(1439,117661570228358),(1442,1585320400316006429),(1443,1711436586065731629),(1447,562996688168656916),(1449,549697972062271710891632468118),(1451,72846303802253867834663062),(1453,138553901154425),(1455,563000536660877332),(1456,563000536660877337),(1457,563003285439946777),(1462,262463237744553761984097697801),(1464,115456917283210310982418476),(1466,72845455265533977341075592),(1471,130857387704518),(1473,1783483730447679532),(1477,14610298737421724516418),(1480,626470506182159633121891483793),(1481,136903627808916),(1482,68725986730015),(1483,1261083214357930004),(1486,15384967400829044949012),(1489,8302034751047790207121),(1490,846763051877277829),(1492,29319845686869884097691656),(1494,2515281262251981731506388558430236),(1497,1261030437799796756),(1499,999917878962176153),(1503,125359358738473),(1505,68727597662268),(1506,126458064961577),(1507,3579060201952221798408),(1510,2629913),(1511,1261030437799796758),(1513,10330415394599735599109),(1514,1002816059063645395572853194758),(1515,10330415389651463372805),(1520,1441184868859060241),(1522,27808430103891370167140360),(1528,14020088513050473963580),(1532,66526292205593),(1539,1031448570488758405),(1541,557140118928181498678174949518),(1543,67101729398243836627697809),(1548,8892366584155462828206),(1552,3800421121490753363990),(1554,210015110225951),(1558,1441214007192395808),(1559,1139531116677685405),(1561,123709488275652),(1563,10330559504839942021139),(1565,125354795540508),(1569,1711436585461653564),(1573,968378385436033183),(1574,9150553421901131186296),(1578,51177306289150288878322039418528088070),(1579,40047537162667575893057693577821429896),(1582,77380144848955764907573422),(1584,1441185969176043549),(1588,118211795779732),(1591,175930249535520),(1594,1441220603255398417),(1596,118211795386437),(1602,72845418376549429549342860),(1603,210014103625815),(1606,1589788262325731336),(1607,1819512527466668073),(1608,132506655146159),(1610,136354743648297),(1612,74961592143371466978656376),(1614,549490835746947104),(1616,4612122918174616682528),(1618,1445673074249859080),(1620,9335115446478148223133),(1622,1261090910469521416),(1623,136354743648359),(1624,15436906617),(1625,1139547611097391317),(1629,14094852763865636397081),(1630,9076883578784258318534),(1631,14942340134597927993410),(1632,14610298741271156064322),(1636,29319919473846178935898120),(1637,8523395679381877997718),(1638,1080990361252044841),(1642,7564011834922329342097),(1644,72845455265533977341075596),(1646,495447639278747679),(1647,1139547611433017559),(1648,139104932864215),(1649,130307430326404),(1651,2150175605558518093897895155974188),(1654,1711436586065690677),(1657,1139548160853377249),(1658,1153060609606951141),(1663,2211045119104011747347490360803356),(1666,131957436039359),(1678,124808865546388),(1680,129757876101284),(1682,129757876101316),(1688,56826646987983072070380302455355416580),(1690,1139547611097399511),(1694,118761551708293),(1695,27808430103891370167156756),(1698,32040113316021723254480940),(1700,1013427027301343385),(1703,68009715161149554038136982),(1712,1031441426750275717),(1714,175925887229977),(1716,9445818463005617553553),(1719,208915598639157),(1721,9076798002144061571207),(1724,74357461301979076927676551),(1725,136905372737751),(1726,1139543212245663908),(1730,977398225181523992),(1731,1441214007192264721),(1732,1261030437329993745),(1735,188022998622275),(1737,972894631594533017),(1738,118211795460249),(1746,3468267142023198539796),(1747,67103315863271821324558481),(1752,68725181423645),(1753,9150292209824074612856),(1754,4058720597062372016160),(1755,1121514519010713753),(1756,72845344589573134576918664),(1759,1441205211233746973),(1764,562997784928837649),(1765,1139543212245655740),(1766,968378385436033174),(1768,122115601602514899060604972),(1771,125354527105048),(1772,20771337599841348607198328976205774877),(1778,16108011641),(1779,1085494519158989007),(1782,9076784491345179041942),(1789,544953148775776276),(1792,86441664369572614550798343),(1793,1085498366040055973),(1795,1139543212379906212),(1796,127008962560166),(1801,1031448573710205077),(1804,193520556802065),(1808,122060287959187),(1811,9076811514592278274198),(1812,1387177408666705956),(1814,188022327492687),(1817,69219231389185426411004063),(1824,8744770122914773704864),(1826,1540278906819698713),(1832,563000534982983711),(1833,1720442134777831503),(1835,15385039467769401614361),(1840,8302003224201131188381),(1841,123709488275589),(1842,175925081923609),(1843,1860043277261791294),(1847,28412966809682179250135048),(1849,14094852772111974023247),(1854,15089828501747556081668),(1859,222108462866476),(1861,1031443076219117701),(1862,9445872508949925068945),(1868,208915598762037),(1870,1387164214124453908),(1872,1108010315654938774),(1873,1040429382202810518),(1876,1387137825308483604),(1879,59847953106111429574983815),(1880,14647012049144898576388),(1884,725163654659670032),(1885,15089733919010300411908),(1887,67103463518288104782012558),(1890,69823915677937673894011027),(1898,1711436585126035509),(1901,1819512527668027438),(1914,210014103674911),(1916,105014904504479),(1917,3136185199805092503558),(1919,1153060608197542061),(1920,1585320400517324825),(1922,1008893737839919200),(1924,1720442135448633391),(1925,193520556802127),(1926,76473782548155019698937988),(1928,9335137992517187395744),(1932,1116980128896811128),(1936,1116971880478351369),(1938,9150598490336890331256),(1940,9150598493085333971064),(1941,136354877866085),(1951,1261023840260243476),(1961,508939744919584785),(1962,74958714018894318900813844),(1965,9445818456959042035872),(1966,126459139850336),(1967,2287666498711490560008),(1970,8080394567646874599564),(1973,126459138850857),(1975,1080987062784229417),(1978,117661570228367),(1979,9076870067985174937806),(1983,32039855016569794759639046),(1992,136355549839480),(1996,9150648017835143397476),(1998,127008962388143),(1999,9076879075184429351078),(2001,136354877866025),(2002,136355548954665),(2003,136354877866097),(2006,9445872508947844579485),(2012,34155733495824480947347476),(2019,139104060399804),(2022,74959046177398833338679416),(2028,126454038077464),(2029,9445854485755523735705),(2032,153933305774097),(2033,9335137992517187002513),(2036,138001461330070),(2061,512564606734553706001419346056),(2067,136354743648369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2617527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330474387530269 0x1cec494408d997e 0x265a05dc7b70ec6 0xc241838ae307aa) (w 0x1adc62540c19716 0x26c41cc825b0602 0x312a08fc6011b4a 0x8f435b8ef904e2)) (q (w 0x47c4d383f70e46 0x13f42ca85970c92 0x47e008856b0f52 0x204442f83a10499) (w 0xa4c04680bb1b4a 0x47c028825b16ae 0x145407886c702a2 0x259c4dc84ed1b0a))) (q (q (w 0x2a2446d81f906e2 0x1f2028c011117e 0x1b1c71088010ad6 0x236c26181f906e2) (w 0x2b418b80d91512 0x139462680e3067e 0x2a2446d80511a7a 0x8fa028c4c3117e)) (q (w 0x236c6268ef904b6 0x1754218871b1512 0xa847c886c304ce 0x444e088bf0b3e) (w 0x41c09d811c80fb 0x14403e408d8986 0x154c2ab854712fa 0x1612f8005117e)))) (q (q (q (w 0x146151831704c1 0x1f644f8d851b25 0x11da056c4c309da 0x180466489a701c6) (w 0x62443d8f210936 0x26c42b585970b2a 0x2e5446d80ad03fe 0xa4c300838881b3)) (q (w 0xe6477c8335166e 0x440ff86d306e6 0x104c0208406823f 0x39c5c586350fca) (w 0x17419a8b3701ea 0x1760ff86d306e6 0x28244058c750809 0x1f243df87c50f6e))) (q (q (w 0xe8463483cd083a 0x3c8424d805d073a 0x5ec102835d10f6 0x47c0ef81dd0206) (w 0x36428783e706d6 0x2b40ff86c702a2 0x259c4dc84ed1362 0x236c36986790986)) (q (w 0x31a202ec011172a 0x12b47908cc901c6 0x193434e848b08a6 0x31a206cc56b0f52) (w 0x46411d83bd006a 0xbec06c8d79023a 0x96c399815116ae 0x17436180ad03fe))))) (q (q (q (q (w 0x445ca88db0986 0x15542cf8717006b 0x25f42ac88bf0a8a 0x17600289c50aa2) (w 0x47206cc3d71065 0x7141eb887b04ba 0x632081c56b0f52 0x35e434783fb01b2)) (q (w 0x130c7f4810314ea 0x96c0a887330d8e 0x269c2ea842e81b3 0x3be459b86350c6e) (w 0x3e9c00880d90732 0x7fc5ca88db0da6 0x27044be8373015a 0x15442ac88bf00ba))) (q (q (w 0x1612f8005138a 0x1766f3834d1065 0x47430d8a17134d 0x38c07387550082) (w 0x20ec5e98bcf02ca 0x366039896709da 0x104416f82e507e5 0x1ec44048c6f0772)) (q (w 0x2e5446d873301b2 0x259c4dc837303fe 0x22fc26184ed00fa 0xe240c1407d92fa) (w 0x12343ad822f0466 0x3ee424b816513d2 0x38c5ca88cb00e6 0xdcc5648b930ad6)))) (q (q (q (w 0x40e066801103fe 0x1ed44d089550125 0x1d6c3b08233150e 0x125c0b289e9091a) (w 0x38c2da81ff00e6 0x2e4c2b585970b2a 0x441b98ac902e6 0x151403e8103019a)) (q (w 0x142a885590aaa 0x22e408988968127 0x225408988b6819b 0x4662cb8e328207) (w 0x46444081131145 0x3343018103172a 0x1c56481731726 0x1f404982870022))) (q (q (w 0x142a885590aaa 0x1f4c64782c880fb 0x24e5d68569091a 0x36d416486210339) (w 0x3361d1841f092a 0x18844d3805d1381 0x236c61781038c36 0x24c2968102823f)) (q (w 0x5d41b78369019a 0x259c4dc807d0afa 0x144d884d103fe 0x271400289b1023e) (w 0x872049c8bf00fa 0x12066c7b70ec6 0x24e04981038c1e 0x381c3da8c2d1381)))))) (q (q (q (q (q (w 0x59411689a70ec2 0x7fc03989e9152a 0x24c7d180f106e2 0x24e03e89c5000a) (w 0x2a1c51a81171f49 0x2ecc30d875b134e 0x25f44d880f903fe 0x1403e89c50126)) (q (w 0x2c5413f818a823f 0x1ed432184091d52 0x27044d38a871412 0x186c3ad87590ec2) (w 0x259c4dc8bb30c12 0x3e42a7854303fe 0x25f408f8553117e 0x1403e89c50126))) (q (q (w 0x236c08c8bb68127 0x180c4d384c31512 0x2344d88d95117e 0x361456f8d3d09c6) (w 0x14276897d0986 0x1208fc093113e 0x237a09ac9c10c42 0x380c43d865d05d6)) (q (w 0x56c1b3843d120a 0x349401f817507c2 0x269c2ea8e070c86 0x38c26889c50c36) (w 0xfc1c7815a829f 0x381c3218d25006e 0x236c101861b134e 0x38c26889c5029e)))) (q (q (q (w 0x24c44f807d000a 0xde08f8553117e 0x21ec77a820f009d 0x380c13f82850cba) (w 0x1ebc4038857120a 0xfc5ce83e102b6 0x190c692822d079a 0x186c4d385d51c0e)) (q (w 0x27144b389b9000a 0x1344049889f00fa 0xdc08f8553117e 0xde08189b1026a) (w 0xdc0038a050009 0x35f413c85e0807f 0x13e3218cf50d5e 0x3eb4141861b133e))) (q (q (w 0x32cc18a85531172 0x144d9803f0e1a 0x4401b800700fa 0xfe304897a806f) (w 0x16002860f006d 0x144c5c98d3d00a1 0xde35f80070986 0x264a027c70d009d)) (q (w 0x35ec4b8405182ce 0x24e38686e300fb 0x197c09c8cdd11a1 0x26444cc811905da) (w 0x5cc371856b0e1e 0x4400380511592 0x180c0038051007e 0xfa081c00700a2))))) (q (q (q (q (w 0x1c02881031b6e 0x24e002809304be 0x264401e811911a1 0x40e2b583731126) (w 0x47e1cf803d1129 0x264a09acd7b0205 0x38c09a86031af6 0x1c56481731726)) (q (w 0x6a03ec07d0022 0xf943898fdb0016 0x97a005cdb712e2 0x14f2005c00b00fa) (w 0xe5c081401b86e6 0xdcc00389931332 0x47a03ec56b0632 0x2362081c56b06e6))) (q (q (w 0x235208fc89d007a 0x47c1cb8897007a 0x16d42b583730206 0x1f42c7858b0b22) (w 0x2b240b98b9301c6 0x4418c800709da 0x1aac235850680fb 0x23341cc820702a2)) (q (w 0x13b41e389ad07ea 0x25ec28b8373000e 0xc544b8825f111e 0xd0c18c800b00fa) (w 0x2efa005c0050126 0xa0c12f807d809e 0x337c008870d1f5a 0x2f3473240938d7e)))) (q (q (q (w 0x14404982808207 0xe3c2114051800e 0x63401d80168127 0x6bc1ef817908b2) (w 0xe3c14182050262 0x5e008808905f2 0x1afc66f800500a1 0xbf406582f68077)) (q (w 0x336422f8c1907ba 0x4c32284ad0116 0x2f82028c1a3040a 0x4d6052811f979a) (w 0x5441a38ded00a1 0x3592028c6bf000e 0x4e64688139194a 0x264409a887100a2))) (q (q (w 0xdcc268861b00e6 0x14618c88930392 0xc3208fc11f1b11 0x12b4045864519b2) (w 0x191c62e4135840a 0xa2c6d3828305fa 0x1b3400881a3026a 0x47c4388139000e)) (q (w 0x1cc0e4831906e6 0x224c028861b1322 0x43e1e9810e80a3 0x97a09cc7b50b82) (w 0x97a028c99900a2 0x2c01d80510452 0x14600280f7000a 0x141c35a89051135))))))) (q (q (q (q (q (q (w 0x1c0a887711c4e 0x164428b85c50d7e 0x1294255801281ef 0x1c07b844a829f) (w 0x26b207bc20704a2 0x59e44e88810746 0x7a46b280731949 0x59c07c860911b2)) (q (w 0x69a0c0c0f706e6 0xb043d6863b1412 0x7a41d18e650372 0x26bc46a80f905da) (w 0x17640c08959112e 0x60636980f7000e 0x94446983c71349 0x267a0b3c37302ce))) (q (q (w 0x1c0c08167199a 0x156c2a48d7b01ee 0x2c002803b0632 0x2e12f834300a2) (w 0x25c412f8d7b007d 0x3bfa01bc037062a 0x192c4c886f90d5e 0xee386807d0c36)) (q (w 0xfe00389931ede 0xf42c380c11645 0xfc12f40518746 0xfe45a855f0632) (w 0x1f601f8ce10631 0x1c45c8d7b1225 0x97c01f807d0abe 0xd0c0058005006e)))) (q (q (q (w 0x1c440d283ea8017 0x115a01bc81706be 0xe8c0dc8c9d089e 0x259c4dc88db0282) (w 0xfe3698373113e 0x398c57680370211 0x266c4be85110986 0x17f203ec0050016)) (q (w 0x398c36381530726 0x1f415040f79382 0x266c4be80371382 0x1a3a03ec00b000a) (w 0x128c41983590d4e 0xfc2c88e610952 0x25f4288818f0bd6 0x1f44e280051336))) (q (q (w 0x34f40a441538016 0x54c4d8803f0b22 0x25f428884c3031e 0x1f44e280051336) (w 0xe9201fc0110016 0x30cc08e83d90d8e 0x18dc4d38e8b15da 0x21ec0fd82ef058e)) (q (w 0xfc4e087150666 0x25f428884c3113e 0x1f44e280051336 0x3c44009403f8016) (w 0x1c442c88207064a 0x8b4333863080fb 0x5040b289e90eb6 0x190c1b386dd00fa))))) (q (q (q (q (w 0x186c4d38dcb19ea 0x1c4444f80f900e6 0x36e40a08b9680fb 0x84c17f859101fe) (w 0x3e4052887b049e 0x105c7d64149913e 0x18044ad89b10d86 0x5243ad844306ce)) (q (w 0x1c4403e8019134e 0x1f600884d1113e 0x266c01f81539f4a 0x2420b3c00b000a) (w 0x1d843a287b502a2 0xd8c39840918ebe 0x17541a28f9f05a6 0xd9c7c8825b0c9e))) (q (q (w 0x15ac2c780ff1b4a 0xe8c07c80051336 0x20c0c00b0d8e 0x4747ce8241180e) (w 0x1b1c2ea840d1f3e 0x62e7c8800184b6 0x6320cec69f13e1 0x2fe05f8c4d1816)) (q (w 0x11ec04e80850239 0x11204ec4590426 0x144cd803f00fa 0x164405f40458016) (w 0xadc14840bf840e 0x6bc0bc817b08b2 0x28458880130116 0x97479280bf013e)))) (q (q (q (w 0x27e0088c2f040e 0xbbc052849d0121 0x27c43d8f2103f6 0x2464e08591040e) (w 0xbcc17c86571951 0xfec011809d0002 0x32a011c0111066 0x116416282cb001a)) (q (w 0x30a006c08b085a 0xb2c19b827705aa 0x3400a814b0626 0x3c94011842d0116) (w 0x36109825b0d86 0x60436e8aaf0315 0x114048814111b6 0x266c44f807d02ce))) (q (q (w 0x56005803f000a 0x21ec17781030149 0x5040c08015001a 0x59c022809111b6) (w 0x144cd807d1382 0x2c44f803f09a2 0x560058142801b 0xadc04380770319)) (q (w 0x440d18da706ee 0x8e1038591095e 0x27943188e570271 0x27a43ad8761150e) (w 0x21ec79081fb014a 0x8c022c37301f2 0x5433c80051336 0xfc00689c50da6)))))) (q (q (q (q (q (w 0xe52011c00b113e 0x215c20e870908ca 0x1de1b986310f82 0x1dc1e683d11f31) (w 0xe6415986970cba 0xc4c0bc8c4b035e 0x9d4030818d07ce 0xadc04380891996)) (q (w 0x26e40a88da704b6 0x12bc055859112ce 0x114011825d05fe 0x19e4002899b040e) (w 0xfc00689c50da6 0x4400a800b113e 0xa7c72b83888047 0x161c3d78a870642))) (q (q (w 0x236c11581b91aca 0x3e44b386790046 0x156c2a48373113e 0x2c00689c5007e) (w 0x1abc70981aa8047 0x74c0be8089047a 0x21ec7928da70992 0x17243098f53134e)) (q (w 0x144cd8591040e 0x227c01f80f909a2 0x270400a89c506e6 0x2c00680230e2a) (w 0x282452b40458022 0x359416087ad067a 0x236c0a083a30372 0x152401189c1008a)))) (q (q (q (w 0x259c00689c506e6 0x2c44f803f01f2 0x57c1988164801b 0x1ebc3ad83b50772) (w 0x389c35381d28047 0x3a8c0b4403f8992 0x1ae438a86fd1622 0x4409f8bb70d62)) (q (w 0xfc00984a91c82 0x4fc2e385c5158e 0x84428c85911542 0x21ec0f68c9c807f) (w 0x171c25480fe808b 0xbda03bc7110b9a 0x30c0b580a90506 0x1360458db9009a))) (q (q (w 0xb7417e84490035 0x271446d808b009a 0x12a436983a3008a 0x236c2b5858f01fe) (w 0x1dc4e28373007e 0xca00dc5190422 0x128c25488330992 0x1464108801b0b8a)) (q (w 0x144cd800d0037 0xcfc0058fa50016 0x96c19b400d801a 0x164401e88da8067) (w 0x227c07883710ad6 0x22144be403f917e 0x22fc002899b0abe 0x4a022c00b001a))))) (q (q (q (q (w 0x1c441f88067003a 0x1ec4091815c803b 0x236c3638d650a12 0x3c41558371008a) (w 0x144cd803f113e 0x22fc2af897d0986 0x10aa026c00b001a 0xe8c2c38b231d76)) (q (w 0x1ac03288db078a 0x15342b0804d008a 0x259c4dc801d138a 0x227c07882ab06e2) (w 0x266c006803f117e 0x3592022c00b000a 0xdc44e284430f5e 0x29443d8fe311b6))) (q (q (w 0x157c4e284430eb6 0xdc4022851112fa 0x3401f88bf113e 0x11600580051336) (w 0x1362e28f251ea9 0x361c3d8883b0149 0x389c026820d10f6 0x22144be86c702a2)) (q (w 0x22fc44f80f106e2 0x44d3404d807e 0x27c453b89b11d3a 0x1db420486a11e12) (w 0x388415a897d0aba 0x14bc2c38a09150e 0x359401e87ad0f5e 0x26e402688db0746)))) (q (q (q (w 0x3c4155837112ce 0x3401f88bf113e 0x270400a80051336 0x3e7a01ec00b008a) (w 0x42ea83130e62 0x1b1c4d38fa704b6 0x236a026c9c102a2 0x1574309804d00a2)) (q (w 0xf4288897d0a96 0xaac1b889671372 0x3445f889f01e2 0x1144e080051336) (w 0xc3200ac0150016 0x25f440b8e63011a 0x1dc2dc858f0e22 0x146400e80ff0c92))) (q (q (w 0x8cc70389a6807b 0xbac1138a6b045a 0xf419f80fd10f6 0x192415683a3038e) (w 0x78410a85b911b6 0x1c442c7859101fe 0x22fc1b8801d00ee 0x4ec7d3403d8a32)) (q (w 0x14644be84c3026e 0xcfa022c03d1382 0xf4026c9c10c42 0x266c00a800d007b) (w 0x402028c0050016 0x6fc700870908e2 0x6443d687771412 0x369463080eb01f6)))))))) (q (q (q (q (q (q (q (w 0x164446d81e50746 0x26e4002899b0ad6 0x158400a815706e2 0x3445f8051138a) (w 0x25f400a87a30016 0x22fc02889c50abe 0x632002c00b001a 0x1754206819f142e)) (q (w 0x36133818c8017 0x562468a2f1ca5 0x1462c5858f0695 0x130c288846f1931) (w 0x3c8424d8ba880cf 0x3214419407790f6 0xd440678b6c813b 0xee44e681650576))) (q (q (w 0x3c46df805f032e 0xaa204fc1ff06e2 0x165c12382f31622 0x81461780171b4e) (w 0x35bc4e240178022 0x32409288db002e 0x26e40d0871b0e56 0x20443db81ff12ce)) (q (w 0x270454c880713ca 0x10c03580051336 0x7fc03b89cd02ca 0x1cec3ba809f117e) (w 0x2a6440887b70ec6 0x259c4cd89c10932 0x47200bc0051372 0x1ccc4d38fa704ce)))) (q (q (q (w 0x58c09488db0c26 0x39c13d804100ca 0x22fc0ff801701ea 0x1d8c39d8775013e) (w 0x126454c88110f6e 0x26e44b3899b1382 0x1a8c62a4017800a 0x1cb40b2804301a6)) (q (w 0x3e4527842709ae 0x1cec51a801712fa 0x2a6440888070ec6 0x27040ff80050932) (w 0x351200bc89f1336 0x17c6df85a9168a 0x1d8c54387b51022 0xdc40ff875b0ec2))) (q (q (w 0xc240678a22813f 0x594021806b0eaa 0x7fc544809f1e7e 0x1427680f106e2) (w 0x227c45f89671372 0x30bc0c440439336 0xafc0928454813f 0x1d8c1db815f02ca)) (q (w 0xdbc02588110f6e 0x5d41d1857d057a 0x15e467340a183fe 0xe841ce82d10ade) (w 0x2b4c4288b2d160a 0x27141b98ac30da6 0x1dc05088db013e 0x7fc4b389b9000a))))) (q (q (q (q (w 0x12420e40a98cf2 0x20243b187c30db6 0x3c8470c849b1022 0x13b40da809f10f6) (w 0x3ac40b1404992ce 0x399415f84551706 0x12c40887b70ec6 0x15f415e836f06d2)) (q (w 0x2ae0ff81750746 0xd2024cc790091 0x2cb4582856f092a 0x271438b83730da6) (w 0x39c05588db0092 0x1405480e301ea 0x266c0ff89671372 0xf340eb40358cf2))) (q (q (w 0x20cc030808b17ca 0x37b410281a3018a 0x271405088db02a2 0x14ac07c8b6300ee) (w 0x259c002803512fa 0x1b1c33c899b03fe 0x5e44f80170086 0xd62d7848d061d)) (q (w 0x1d843b187b51022 0x1cc024c4f702ca 0x259c4dc800500ef 0x5c4cd889f03fe) (w 0x7ac64682bc8143 0x202401a85a88153 0x1439980d90f62 0x6d40ff89671372)))) (q (q (q (w 0x12343db830e806b 0x2b0c5828b2d10a2 0x332055c3730da6 0xaf405488110252) (w 0x1cc01a88db03fe 0x39c4b389b9000a 0x266c44f80430142 0x26e403b4035802e)) (q (w 0x140ff80f912ce 0x266c44f803512fa 0x441484017802e 0x10e0088b10806b) (w 0x257a03bc0110791 0x4465440a18022 0x2fe0088ef88153 0x2d5a062c01116a5))) (q (q (w 0x441c540cb8022 0x33e0088fac819b 0x4c2069c011181d 0x445c840d98022) (w 0x3fe0088da681f7 0xa22080c0110549 0x440aa41038022 0x7e008801e8263)) (q (w 0xd7209bc01107f9 0x4409041398022 0x398c15183928023 0x2a341954121902e) (w 0xee417482e31056 0x1ac1e787af0342 0xf3c3ad816500ca 0x14363812112fa)))))) (q (q (q (q (q (w 0x270400b89671372 0xdc444f80f10556 0xfc2844121917e 0x130c2888e630616) (w 0x409a0a5c01712fa 0xa82090c9c10242 0x1440cf8d730d86 0x25f42618511102e)) (q (w 0x3fa0aac0171382 0x236c049815d8b22 0xf3c7a9802310f6 0x5c4b389b9000a) (w 0xa82011c89f01f2 0x5c090889f0122 0x67426b40919382 0x1d6c3ac8a351412))) (q (q (w 0x161c7bf8b9c82cf 0x296411c87af0b02 0x1ac395877d0342 0x3e40b28c3700ca) (w 0x1a3435d416986de 0x175412d84b70626 0x28244d884d70002 0x1d6c3ac8167146a)) (q (w 0x24446d83a302d2 0x26e400286c70046 0x3e42ec89c112ce 0x5040908155113e) (w 0x609081550122 0x2bb408480f71361 0x5c26185111cc6 0x49403584348047)))) (q (q (q (w 0x34fc5f287b70252 0x236c0a087e70746 0x3e41e8809109ba 0x26e4002802312fa) (w 0x4844e0889f12ce 0x25f2000c001134e 0x144033402396c2 0x1c541994067802e)) (q (w 0x21443db8d8710f6 0x19c4d386371daa 0x27141b980230a22 0x144e081210002) (w 0x72000c89f002e 0x64028c51100a2 0x24600080170e22 0x394407bc88511b5))) (q (q (w 0xdc41558017000a 0x27140118121917e 0x24644f80050122 0x398c61986a71e19) (w 0x49600b897d0296 0xbfc11683bd1e55 0x1cec0308f210642 0x2bdc1e887e717ca)) (q (w 0x4a61b8889f01e2 0x494090c1211389 0x2444d3812912fa 0x400288bf0556) (w 0x6638880188123 0x19c0114125806e 0x5c0028125138a 0x19e0488001113e))))) (q (q (q (q (w 0x3e41e887e10291 0x227c002803712fa 0x359407b4125802e 0x1456188510f6e) (w 0x8c1b9889f002e 0x269c09280f7938a 0x14000809100ce 0xf3c3ad4001913e)) (q (w 0x1082033c97d1766 0xa8c01f80a1003a 0x5c28888171cc6 0x3c41b880670242) (w 0x400288bf0556 0x54c0aa401d913e 0x32540008017003a 0x1f44be40018002))) (q (q (w 0x7400b8001006e 0x644f800501ee 0x23200bcec50239 0xc7a00ec4e51a7a) (w 0x1d942d74037822a 0x19e19f8000807f 0x7203ec9c10c42 0x13b40ab8d850986)) (q (w 0x17401b8016803b 0x13b40ab8d850276 0x11400040178986 0x464453403789a2) (w 0x138c544833f11b6 0x55c6c284c3117e 0x43d184ed0002 0xc3a022c99b1362)))) (q (q (q (w 0xfc2d48f0b0f5e 0x7e41b88765079e 0x26e419f803f81fa 0x266c022897d12ce) (w 0x1160028001117e 0x1401f801d12f9 0x266c45f89b912ce 0x760008067008a)) (q (w 0x236c4e281e51ca1 0xdc40028885006e 0x7201bc01d117e 0x271200ec001007a) (w 0xdc4be801d1b62 0x10fc419401d917e 0x183c03340378f52 0x190c7e3403d9362))) (q (q (w 0x4fc01b403f934e 0xf408289a6806f 0x746ca820300fa 0x186c03340458002) (w 0x2b2022c04500bb 0x9b420e408d82ae 0x1a741f383cd0916 0x191c0d4850f0bd2)) (q (w 0x20cc06984c902fa 0x35a2048c2dd0f52 0x24616e80910c8a 0x197407f856b0e05) (w 0x12b434e869305fa 0x11441cc80370c8a 0x1b0c36987170122 0x1f046f3813f0406))))))) (q (q (q (q (q (q (w 0xd6c43d810b10ae 0x266c5af80e306e6 0x74046897d000a 0x269c01e89c50002) (w 0x1f4033804500ba 0xf400b8c94806f 0x5e033807d0002 0x2a41c189f91c05)) (q (w 0x190c01f8c911a4a 0x27141b3865d1c0e 0xe8c5ca81750096 0x269c2ea81ef0afa) (w 0x5c02e89a71bce 0x266c01e801d000a 0x5e01b88db00fa 0x400b801b00f9))) (q (q (w 0x281412f8001803a 0xc6200bc001000e 0x2ac4d9401b96c2 0xde307801d92b2) (w 0x1642898d35000e 0xf612f81ff09da 0x544277811902e5 0x21443db8d6511a2)) (q (w 0xc6436983730dda 0x35ec2898d35007a 0x25d407c8048807b 0xfe03981ff12b2) (w 0x11603981ff0091 0x16401fc60f007d 0xf412f800709da 0x6c6bd803a8093)))) (q (q (q (w 0x35ec01e804912e2 0x1c12f8fd904be 0x34d428b8f5c8037 0x5a01dc01b000e) (w 0xf600085131a6a 0x1c002829d006d 0x97c01e800103fe 0xa7401f40378002)) (q (w 0xdc002825f000e 0x221446a40378002 0x3594307803f9326 0xdcc56188510f6e) (w 0x1c002803d0632 0xdc000825f0002 0x21b441e88cc807b 0x2efc28b871316c2))) (q (q (w 0x21443db8be11aca 0xec18c83731586 0x97c00d8037007a 0x3f640028001002e) (w 0x16000800704be 0x5e4ba8b631365 0x600083430009 0x19d416c8353167d)) (q (w 0xcbc7bb82d31a0a 0x171c4828f28800b 0x14c7d3401b8b9a 0x44c68037938a) (w 0x3c4060850c8077 0x68201ec37303e6 0x1fdc0f9803d148a 0x1abc002403d8f3a))))) (q (q (q (q (w 0x1b1418181d3000b 0x361c43d802d1e4a 0x21441038a7b0f6e 0x113c2b08ced117e) (w 0x15d44cd803d0882 0x26e44b3856b0a5e 0x1b9438a86d31382 0x26341b9826b11b6)) (q (w 0x682024c97d0002 0xf424c81ff1486 0x2d405e403d8f3a 0x3c9422c8ebf016e) (w 0x2744310887b0732 0x29ec3db8a091b0e 0x211c79482070e66 0x33b44cd88bf10a2))) (q (q (w 0x110422785550ac2 0x9ac46d86d31382 0x12e000898d06e6 0x6c1ff80d71065) (w 0x17541338e0912d2 0x2824475401b84b6 0x269c621884713c6 0x1c544e0825b0036)) (q (w 0x236c39982070dca 0x266c45f814304d6 0x14b42a2854d0a62 0x25f4024804b007a) (w 0x26341b989b912ce 0x1c547d3889f0002 0x6e4e0803b0dca 0x21ec04181871e51)))) (q (q (q (w 0x149c7a9899b117e 0x134407c8b6306ae 0x1b9438a86d30036 0x26341b9826b11b6) (w 0x270401d889f0002 0x1a8c31082248037 0x11cc27c84f3008e 0x26344b383e9091e)) (q (w 0x2ba45a38bf10002 0x215c42c885b13ca 0x19842c1811b148e 0xec1b986d30036) (w 0x270444f89b912ce 0x117200dc001131a 0xdc4e0403b9e52 0x1a3a01bc001131a))) (q (q (w 0x22fc2e4814f000a 0x1b9438a825b0176 0x266c10680230d8a 0x21ec4278a3f1532) (w 0x2b0c42887b71b0e 0x26341b98a0d11b6 0x270431089c10002 0x3d474e89a6800b)) (q (w 0x34c43ce8dd101ae 0x3c94220839d0b9a 0x15ac2c68f2913a2 0x1c544dc8967000a) (w 0x28244f1873b0dca 0x834423846d0046 0x213c51f8a991336 0x21443db8d8710f6)))))) (q (q (q (q (q (w 0x283446d89c11586 0x16000898d06e6 0x2dfc30a86b70065 0x3ca42e680d7134e) (w 0x48c1cc83e703b2 0x2744279865d02e2 0x321c3e686d91e4a 0x14296857f097e)) (q (w 0x8c54c899b041a 0x236c37287150da6 0x211c50489e3141a 0x361c43d884f147e) (w 0x214436289c10f6e 0x44c683731586 0xdc00d89c10542 0xca44314005913e))) (q (q (w 0x6e3e58aeb0856 0xce2ea825b0be5 0xde21684a314f5 0x3c40f1837f10c5) (w 0x28444e3403d8256 0x1d6c3ac8a8713c6 0xb447438e66808f 0x2b8c3088811100a)) (q (w 0x15d4023816517aa 0x49c09680f103fe 0x227c4dc89671842 0x3a82023c001131a) (w 0x100c13a8d7d0d52 0xea412a80a305b6 0x3a2c1788f19031a 0x32bc3ed8aed0bb2)))) (q (q (q (w 0x1b7c1d380088093 0x12417a81390086 0x4445eb4009938a 0x6c73e832900d6) (w 0x543e585550856 0x7fc36985751942 0x8dc1aa401586e6 0x242f680148087)) (q (w 0x26e44b38047117e 0x266c0ff8529000a 0x26344d883ed113e 0xb0c04a40098002) (w 0x2eb429981bb037a 0x259c57580e9088a 0x6a00ac5771372 0x541b981cd088a))) (q (q (w 0x1c843bc88050e82 0x27643f889e300de 0x277c5e387cb082a 0x236c09585770e92) (w 0x259c4d883ed0012 0x7fc000898d1372 0x2b62004c89f1336 0x48c40280cb0526)) (q (w 0x155412d801b0f4e 0x15c1d0839d01ba 0x26e44b385751942 0xdcc002889f03fe) (w 0x44c68053138a 0x11e0cd88da802b 0x14c4e28373002a 0x7fc000898d0012))))) (q (q (q (q (w 0x260a1889f1336 0x1dac39581770055 0x17c743857f073a 0x1d6c3b08a870f6a) (w 0x7c47af812d024e 0x259c1b880f11842 0x263402989b11372 0x21ec0fd8f21036a)) (q (w 0x24000856b1fc6 0x1fa200ac89f000a 0x5445f8735064a 0x2438880010fb6) (w 0x2714565856b000a 0x13ca00ac001131a 0x1d6454389e31422 0x64c794402b8eb6))) (q (q (w 0xbfc7f18b750cee 0x18410684af005a 0xac0f8816510f6 0x227c45f82ab01e2) (w 0xfb400280090e22 0x26344e280531362 0x20ca024c0150002 0x88c025cf290e6a)) (q (w 0x124067803705ea 0x1400487110fb6 0x3592024c001138a 0x1edc39582b91db6) (w 0x1fc403580e7019e 0x1f2c4ed89d9117e 0x504095874904fa 0x26e44b3804911b6)))) (q (q (q (w 0x140048711113e 0x271402989b107da 0x12600a8001131a 0xaac078802b02c9) (w 0x227c000898d117e 0x3d6c06b8cae8057 0x1c4410380370096 0x236c0a08e6e806f)) (q (w 0x124039802b006e 0x1f6c4d883ed002a 0x144c689c500a6 0x56004889f0002) (w 0x2b0c1cd805f1bb1 0x27941b9857f0b06 0x1d843da87591412 0x1d6c54380f1065a))) (q (q (w 0x263445f89b912ce 0xde00a889f0002 0x158412587730331 0xdcc2bf85831716) (w 0xbfc57180c70102 0x49c030820d095e 0x7c40af816510f6 0x144dc8967006e)) (q (w 0x263445f80f10012 0x5444f80010556 0x44c682ab008e 0x1e5201bc01506e6) (w 0x11e1dc88830536 0x1e4c37082b102dd 0x353a024c68f1eca 0x220c59b404b8752))))))))) (q (q (q (q (q (q (q (w 0x3141498e8715a6 0x110402488330096 0x39f44be872b0856 0x3e40738123025a) (w 0x5940b18bd701c6 0x1b9444f89b912ce 0x15ac004820706e6 0x160c2bf80150da6)) (q (w 0x11a025c001131a 0x2b0c3758c6f0736 0x1d844f28a090f6a 0x160c025875b0eb2) (w 0x26344dc89670da6 0x11e00a83730002 0xadc5ba8f190189 0x3c841a084af0097))) (q (q (w 0x1444f804700c2 0x2401b82070ad6 0x1ccc0248042808f 0x227c07180f912fa) (w 0xe6c3ca4043800a 0x1ed41968883053e 0x2a1c3c781831412 0x103c3ad87590ec2)) (q (w 0x1712024c37302c2 0x34c04381370a4e 0x10c024812300a7 0x26344dc89670b06) (w 0x15ac00a86e50002 0x242578037040e 0x227c02381fb10f6 0xd040254049800a)))) (q (q (q (w 0x21ec257804900c2 0x227c103804703f6 0xdc2b58009000a 0x236c0a0819a806f) (w 0x44c68037008f 0x1baa01bc01506e6 0x1263698ac319fe 0x2dc201bc143006d)) (q (w 0x96c1f480cb0526 0x271c35089b10056 0x278c5048a110a1a 0x48c3ad8759150e) (w 0xf4431816511b6 0x263445f82ab01e2 0x227c00080050cf2 0xae01b801506e6))) (q (q (w 0x1ed42e08a8f0691 0x1d84543878f0306 0xf61b981650eb6 0x2bc0598467012d) (w 0x1ecc5048745148e 0x2ab41d882e70f5a 0x1b4c64e839d0742 0x10c0178f288097)) (q (w 0xbdc040804b10f6 0x1cac3a08aad0526 0x38c07a80e70e42 0x32741d0839d007a) (w 0x19e44dc89670f96 0x6d41b986e5000a 0x1b4c004802b040e 0x263444f8015006e))))) (q (q (q (q (w 0x8dc1a0402f8002 0x14a01ec1471e32 0xa7c0874043840e 0x60c5558e570642) (w 0x12e1b98a8713ca 0x271c7398387148d 0x1ebc3f588570736 0x14c071804a80a7)) (q (w 0x25f401184b90a92 0x8dc0e787330356 0x11040458db90186 0xbfc01e80431e52) (w 0xbc0fd887b095e 0x19e44c689670da6 0xdcc44f8001000a 0xac1038037002a))) (q (q (w 0x44c680470012 0x8e0a1801506e6 0x217c3758463148d 0x1cac74382d110a2) (w 0xaac07880e5193a 0xdcc4dc8967117e 0x12bc0358065006e 0x1479082ff0012)) (q (w 0x263444f802300e6 0xae00a86d30002 0xadc01e858d01a5 0x9ac46d802b06aa) (w 0x541b98001131a 0x3c84257807300c2 0x14004889f0046 0x2612d80ca800b)))) (q (q (q (w 0x5656b84811ee9 0x12011c04d0009 0x82c047402b867e 0x7740ea85990a76) (w 0x41c08a89690132 0x183c015402f8412 0xe0426d842a806f 0x1eb44028295168a)) (q (w 0x29043e7403d83f2 0x3ac0994043850a 0x13d435083ef063a 0x275c1fc8a8715ba) (w 0x1d4c1ba88210f5e 0x18441c084db0f22 0xdc40fc8575168a 0xf450489e31512))) (q (q (w 0x1363a8837a808f 0x186c25b8d61134d 0x74402683ef09e6 0x278c16f873b0042) (w 0x36fc1cc818f005e 0x11c40887b7027a 0x8c33c803d006e 0x21ec4b389b902ae)) (q (w 0x236c01583710086 0x28dc4be80051512 0x26342ba859f03f2 0x98c75740218002) (w 0x6142da8c94807b 0x131c18980e109d2 0x406c010803d031a 0x28dc4be818f005e)))))) (q (q (q (q (q (w 0x7e41dc82dd1362 0x1edc6df8399002a 0x19e401b80471022 0x259c4dc81570046) (w 0x10c43d8209027a 0x26342ba802b06e2 0x167c0028a8911b6 0xa340c640218002)) (q (w 0x34942ea8cbd0b6a 0x65403c80750c86 0x36fc1cc80150042 0x82402388110f6e) (w 0x26c4362804310f6 0x25f44e2813d006e 0x2a2451b81b711b6 0x26e44b381f906e2))) (q (q (w 0x26342ba800502ae 0x8c33c859f0002 0x1e47e640218056 0xfbc77d8b5e805f) (w 0xe3457c833904de 0x44c6897d0fb6 0x36e404e403782ea 0x44c7b282f705fa)) (q (w 0x5401e4047800a 0x2140448969017e 0x1ccc07d802f008e 0x22fc01180370226) (w 0xac0218eb910f6 0x44c685750b3e 0x5d446d813d0042 0xea462b4015800a)))) (q (q (q (w 0x2640bd8a68806f 0x2244b480bf006a 0xdc06c8047010a 0x25f40898733005e) (w 0x544d883ed0672 0x236c43d8eb9027a 0x15d400281750086 0x8c2cf8001131a)) (q (w 0x5601088bf0056 0x80414282eb0135 0x21ec04080710936 0xde10180fb0366) (w 0xf624d82eb0591 0x131c181848700ed 0x6541f184e91a3a 0x2240ad80111c0e))) (q (q (w 0x2e940d681b3108a 0xf443d820f19aa 0x15d4362803711b6 0x26341b3802b0046) (w 0xdcc4e287db0226 0x8445f8001002a 0x460158fa3000a 0x4ba00ac16d0009)) (q (w 0x26341c689b912ce 0xebc4be40218002 0x14000898d0a3e 0xaa01bc0111336) (w 0xe840d3403d9f46 0x56c714829306f2 0x15840588d21045a 0x186c56189a70a9a))))) (q (q (q (q (w 0x25f45048a8713ca 0xebc3d687af0c6a 0xbac0fb890d058e 0xac002896710f6) (w 0xdfc01b80230cf2 0x4412489c50da6 0x3252021c001131a 0x162401d8047869a)) (q (w 0x12bc1bf81f511b6 0x271401183af12fa 0x44c6802b0492 0xf40218215006e) (w 0x14008899b117e 0x2bb409884e4806f 0x63c21b800f003e 0x352428f84d10422))) (q (q (w 0xbc54f400f8226 0x167200fc13d0e66 0x44c007801f03fa 0x1401b851f1746) (w 0x444cd84af0002 0xbf4157400f8046 0x29bc069802f0112 0x4040d9401f827a)) (q (w 0x5434b89ef054e 0xdc1088cbd0c8e 0x10b4002813d0d8a 0x19b4008899b0946) (w 0x128c2e2803d0046 0x8c2ea8c91018a 0x266c01b8211007a 0x56002813d0022)))) (q (q (q (w 0xbe1d98a5d14ad 0x7747ba80551c11 0x3ddc32e802f0732 0x186c4d385d5002a) (w 0xbac01e86c506e6 0x21ec6e488db027a 0x84406889c5131a 0xac01180370002)) (q (w 0x5600280111336 0x3ca42c680470079 0x27144c68dc911b6 0xdc000821101a2) (w 0x266c01580050046 0x2794223403b8022 0x291c1d0839d10ae 0xd432e8293005e))) (q (q (w 0x269c2ea8c911eee 0xe4401d897d0c36 0xdcc33c856b0b26 0xbac01e86c50da6) (w 0x21ec6e488db027a 0x84406889c5131a 0xac01180370002 0x5400280111336)) (q (w 0xbdc0e78244802b 0x22c1108db310a6 0x8446d801f1e52 0x844068800f12fa) (w 0x12bc0008005006e 0x8c008899b002a 0x3e1188068800b 0x140038a0504bd))))))) (q (q (q (q (q (q (w 0x5600b89928023 0x6002800104e5 0x183c00bc25f0009 0xdc40778044803f) (w 0x13c7b5402181e2 0x4438680cf0506 0x25644d580211172 0x140038001002e)) (q (w 0x1cac29a84108043 0x6c73e81270856 0xdcc2aa8545001e 0x1f2c01089b3003a) (w 0x256400b81ff0aea 0x400280071356 0x3c01c8992801f 0x143608011000e))) (q (q (w 0x1c5e2400f803e 0x6e00b800f000a 0x12bc09a85db0025 0x235443a8713005a) (w 0x1c00a8f6b1172 0xb840078011000a 0x1b4c25c8aa3169e 0xe3407c8373023e)) (q (w 0x183c00b80010036 0xc4401a4001802e 0x40038fd8801f 0x141a18017000a) (w 0xa4189800a8003 0x236445e898b1896 0x9c7cf87a705ae 0x96c2ea80330816)))) (q (q (q (w 0x2c5c4b189b50d8a 0x20d40ff861d1bca 0x441180010d96 0x431180010756) (w 0x1e13489b2800b 0x2005c5d31291 0x3f8443a40118c3a 0x5e14c8000802b)) (q (w 0x395c46c888512f5 0x21043db88371aca 0x42200dc0010d96 0x14442618e6315da) (w 0x3e440b897a803b 0x30dc22a401f81c6 0x7a473285c102ca 0x3e7c4bd82350572))) (q (q (w 0x24c12d801d02ba 0x3f8443c8b170baa 0x270c00b88bd003e 0x1b0c4da8963000a) (w 0x1cec3b187b7135e 0x400886cb1082 0x2694053897a803b 0x359446c801b110a)) (q (w 0x1edc002801d06e6 0x400886cb1082 0x6c31180008037 0x26941cd807e8037) (w 0xc8431a822d1a42 0x1d8c3db89af0306 0x282441b88410e76 0x258c4da86cb106a))))) (q (q (q (q (w 0x40ed89c306e6 0xdb41c28b3e803b 0x21e44d28305005a 0x3a1c1d8863f06ca) (w 0x23641cc844f1562 0x1fd45e18ac50e2a 0x167c36486d317f2 0x210439d87b7135e)) (q (w 0x20d44f1883713ca 0x76c4e183730d96 0x44c58963136a 0x6c4c58005003a) (w 0x1600086230022 0x12008c0f90095 0x41d580010c16 0x264c0148984800b))) (q (q (w 0xa44b7401b8002 0x3fa200ec00112e2 0xe3c08180130362 0x7e1418151185e) (w 0x39c36d80410ea9 0x5443a818d01ea 0x22e4237809f0e66 0x6c205801711aa)) (q (w 0x1b2c42087631326 0x26144ac80011962 0x5400b843a802b 0x560008b5b12b2) (w 0x8b413383bf10e5 0x1d540648217031a 0x15ac28783bb0802 0x106c09185ad1e02)))) (q (q (q (w 0x37ec030806500d6 0x1cec30b81ff02ca 0x130c361883f147e 0x1b2c42087631fc2) (w 0x32440bf401b8002 0x864c888b50baa 0x11dc648800f0485 0x37c36185d50676)) (q (w 0x192400f400f84b6 0x30bc0a880130012 0x102c0078c3b12a6 0x8400d80e30776) (w 0x96c0e080df0176 0x1b2c42086170d86 0x3e00280150002 0x19b401a83031635))) (q (q (w 0x1b140198c91019a 0x190c19d8d2507b2 0x3c4c789830baa 0x1400a80010c2e) (w 0x267408b8990801f 0x263c08b89828037 0x3c00e801b0052 0x28d4420873b0c2e)) (q (w 0x5400086cb106e 0x1b7c09c400f800a 0x338c0e58cf30d3a 0x1c446198e6300a2) (w 0x40f3801b80da 0x3a342c58012803b 0x22dc43982ff049e 0x96c06f80bb014a)))))) (q (q (q (q (q (w 0x1c44361801912ae 0x21043b1861700da 0x740f380010d96 0x140008015001e) (w 0x2446e400f80b2 0x19b459f8cbb00b6 0x1b14019836d0cba 0x20d450489e30676)) (q (w 0x427680070d96 0x3c002803113e6 0x1e00086230002 0x2b12007c44d03a1) (w 0xeb2009c37d0c7e 0x232a00ac00100b2 0x22b45ca83991896 0x2534352825b060a))) (q (q (w 0x541e083c312b2 0x21043db88370da6 0xde200ac0010d96 0x24149801d8c2e) (w 0x2f0c468844f02a2 0xe8c1d0839d19da 0x264c4c083730fea 0x1433c801512a2)) (q (w 0x20dc4f280070da6 0x431180010d96 0x37345718cac802b 0xc745c183050612) (w 0x210439d876301e6 0x4365883713ca 0x1fd41cc839d0ba2 0x2214288825b1196)))) (q (q (q (w 0xe6c2cf803f0986 0x1edc6b288351412 0x41b986cb1082 0x20dc36980108043) (w 0x36e2008c0010d96 0x27bc242818d00f6 0xbec35c83130802 0x312c66581dd0506)) (q (w 0x96c0a882070196 0x25d446683f51162 0x2c3fa80170732 0x16441b8a350042) (w 0x21043db83731aca 0x19e400880010d96 0x1cec079801c8017 0x282442087b70736))) (q (q (w 0x1b4c676844f106a 0x2f0c365883713ca 0x22010c00106e6 0x8e19d82670646) (w 0x158c21280ed16e1 0x260c4dd87950ffe 0x1fd400b839d0046 0x25bc4a68985119e)) (q (w 0x359422780110016 0xdcc6768bc30736 0x1b4c002867900b2 0x279442087b7000e) (w 0x1b2c41a8a09106e 0x188c00a859f0002 0x1614007400b8002 0x21043b188350256))))) (q (q (q (q (w 0x39141e080010d96 0x4365883513c6 0x1cec1968020801f 0x5600086cb1082) (w 0x32c4c882671e09 0x3a1c12d82931376 0x2ac44c988d112e2 0x20d44f187f501aa)) (q (w 0xdcc5e1844f1d32 0x20dc4f286d319da 0x2542011c0010d96 0x278c00a80231b1e) (w 0x3c00086cb106a 0x122007c6790022 0x56435186d91c5a 0x2ac4743806306ca))) (q (q (w 0x1fd400b839d0042 0x278c420873b0f6e 0x2f0c2278e99106a 0x27943698ced06e6) (w 0x2e400086cb106e 0x1b24008800f0b3e 0x2c31180010cf2 0x182c0038001000a)) (q (w 0x87c3ce40078002 0x7e45a28381197e 0xc140a28dcc8017 0x1fd4132831d0746) (w 0x1cec000821b06e6 0x132c58d400f9082 0x9040668035031a 0x3c4508e070862)))) (q (q (w 0x105c365825b08f2 0x140008dd70baa 0x1c44b88910d86 0xdc40058024801f) (w 0x24325801f10fe 0x220412d814501be 0x86c40b8893052e 0x224400288971132)) (w 0x400780e3000e 0x20fc51f88410f6e 0x17 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,983093),(1,123703179010133),(2,16107372597),(3,10200981529),(4,8892371069610597990440),(5,7647094882617466316339068497395752),(6,8523427203476268040232),(7,5608269612852252573716),(9,1711436584655953965),(12,9335137994716412018728),(13,76473450434695845571641384),(14,36574138604949188192354348),(20,7933054781343073214504),(109,426024),(134,15504023604),(162,118207633670168),(186,53330340913183),(228,8264825944947502260245),(269,548888),(297,9334737104521325355032),(301,15503515688),(359,15301247017),(403,2039860),(415,1253416),(420,33853944789828779494457388),(461,1720550987905073199),(979,1860113650837889111),(987,3547457),(1018,13909408037609945940021),(1266,3416445),(1284,3383679),(1378,208915598770236),(1505,68727597662268),(1554,210015110225951),(1654,1711436586065690677),(1771,125354527105048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2617527 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x4644081450011 0x223c01480190391 0x224400286cb0016 0x40038dd7001e) (w 0xe741a48cec8017 0xdcc5e187f50742 0x19e400588a10da6 0x20dc4f286170436)) (q (w 0x1c00080050d96 0x228400d80188017 0xe8c0ba87f51126 0x2c149836f0022) (w 0x44488dd70d96 0x1c44b821b000a 0x5340a3800c8017 0xa4c0098009112a))) (q (q (w 0x224c001888f003a 0x113c440825b0f4e 0x2b14612839b073a 0x86c33c87f51786) (w 0x22841b98005112e 0x21043db800704a6 0x20d4504883713ca 0x182c000800b0d96)) (q (w 0xcfc00086230002 0x36c000c0010c46 0x1600083268007 0x432003c001059d) (w 0x188c00140018002 0x26c430780028013 0x600280090002 0x80070005)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h91 h92 h100 h110 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2617527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z797 32),Z1811,(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨Z247,Z3919,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u52 Z2878 52)⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,(R Z1229 u96 96),Z2207,(R u63 Z3227 63)⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1525,(R u63 Z2398 63),Z3506⟩⟩,⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1876 37),(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨Z335,Z3938,Z335,Z335⟩,(R u21 Z1085 21),Z2035,(R u57 Z2925 57)⟩,⟨⟨Z509,Z4025,Z509,Z509⟩,(R (R Z1314 u28 28) u58 58),Z2265,Z3319⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,(R u63 (R u32 Z1562 32) 63),Z2437,Z3564⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z925,Z1905,Z2776⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4045,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u92 (R u91 Z1429 91) 92),(R Z2325 u110 110),Z3384⟩,⟨⟨Z751,Z4162,Z751,Z751⟩,(R u37 (R u1 Z1677 1) 37),Z2480,Z3653⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,(R u91 Z980 91),Z1958,(R u63 Z2814 63)⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,(R u32 Z1190 32),Z2158,(R u121 Z3150 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4093,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2349,Z3437⟩,⟨Z777,(R Z1760 u100 100),(R (R Z2588 u116 116) u122 122),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,(R u36 Z1819 36),(R u52 Z2654 52)⟩,⟨⟨Z287,Z3923,Z287,Z287⟩,(R u85 Z1065 85),Z2009,Z2889⟩,⟨⟨Z491,Z4008,Z491,Z491⟩,(R u57 Z1245 57),Z2219,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1543,Z2404,Z3515⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),Z2051,(R u121 Z2936 121)⟩,⟨⟨Z517,Z4029,Z517,Z517⟩,Z1331,(R Z2274 u100 100),Z3323⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,(R u91 Z1596 91),(R (R Z2458 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,Z930,(R u37 Z1909 37),Z2793⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3052⟩,⟨⟨Z551,Z4081,Z551,Z551⟩,(R u92 Z1440 92),Z2335,Z3412⟩,⟨Z757,(R u101 (R u65 Z1703 65) 101),(R Z2485 u110 110),Z3660⟩⟩,⟨⟨⟨Z155,Z3900,Z155,Z155⟩,(R u52 Z1002 52),(R u37 Z1969 37),(R u63 Z2826 63)⟩,⟨⟨Z463,Z3990,Z463,Z463⟩,(R u32 Z1197 32),(R (R Z2168 u110 110) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u92 Z601 92),Z4098,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u32 Z1501 32),Z2354,Z3446⟩,⟨(R u32 Z783 32),(R u36 Z1770 36),(R (R Z2593 u116 116) u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,Z816,(R u36 Z1825 36),(R u52 Z2658 52)⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z2901⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,(R u121 (R u91 Z1274 91) 121),Z2250,Z3304⟩,⟨⟨Z678,Z4133,Z678,Z678⟩,(R Z1547 u96 96),Z2415,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,(R u85 Z1110 85),(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z530,Z4036,Z530,Z530⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2281 37),Z3328⟩,⟨⟨(R Z722 u110 110),Z4151,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u32 (R Z1627 u28 28) 32),Z2466,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1931,Z2797⟩,⟨⟨(R u1 Z420 1),Z3972,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1167 85),Z2117,Z3105⟩,⟨⟨(R u91 Z557 91),Z4085,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u21 Z1461 21),Z2341,Z3424⟩,⟨Z766,(R u36 Z1726 36),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3909,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u92 Z1017 92),(R u37 Z1974 37),Z2842⟩,⟨⟨Z471,Z3996,Z471,Z471⟩,Z1205,Z2188,Z3186⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u32 Z1512 32),Z2386,Z3454⟩,⟨Z788,(R u36 Z1775 36),(R Z2641 u116 116),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z829 u96 96),(R u52 (R u36 Z1834 36) 52),(R u52 Z2662 52)⟩,⟨⟨Z331,Z3934,Z331,Z331⟩,(R u21 Z1079 21),(R u36 Z2028 36),Z2909⟩,⟨⟨Z503,Z4020,Z503,Z503⟩,Z1296,Z2256,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z697,Z4137,Z697,Z697⟩,Z1553,(R Z2429 u127 127),Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u101 Z1896 101),Z2767⟩,⟨⟨Z391,Z3954,Z391,Z391⟩,Z1129,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u91 Z541 91),Z4041,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u92 (R u91 Z1422 91) 92),(R u101 Z2316 101),Z3337⟩,⟨⟨Z743,Z4156,Z743,Z743⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2470,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z970 91),(R u101 Z1937 101),Z2803⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z566,Z4089,Z566,Z566⟩,(R u85 Z1482 85),Z2345,Z3432⟩,⟨Z773,Z1755,Z2541,Z3680⟩⟩,⟨⟨⟨Z178,Z3914,Z178,Z178⟩,(R Z1038 u116 116),(R u101 Z1987 101),Z2859⟩,⟨⟨Z475,Z4000,Z475,Z475⟩,Z1220,(R (R Z2195 u44 44) u59 59),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,(R u32 Z1516 32),(R u63 Z2390 63),Z3467⟩,⟨(R u32 Z793 32),Z1791,(R Z2645 u116 116),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R Z1812 u100 100),(R u52 Z2651 52)⟩,⟨⟨Z262,Z3920,Z262,Z262⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R Z2883 u64 64)⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,(R Z1230 u96 96),Z2214,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z656,Z4125,Z656,Z656⟩,Z1532,(R u63 Z2399 63),Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z343,Z3940,Z343,Z343⟩,(R u85 Z1103 85),Z2045,(R u57 Z2928 57)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,Z1319,Z2268,Z3320⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,(R u63 (R u32 Z1563 32) 63),Z2439,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,Z927,(R u37 Z1906 37),Z2790⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,(R u21 Z1143 21),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,(R u92 (R u91 Z1430 91) 92),Z2330,Z3385⟩,⟨⟨Z752,Z4163,Z752,Z752⟩,(R u37 (R u1 Z1678 1) 37),(R Z2482 u110 110),Z3654⟩⟩,⟨⟨⟨Z149,Z3896,Z149,Z149⟩,(R u91 Z982 91),(R u37 Z1959 37),(R u63 Z2815 63)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R u32 Z1191 32),(R (R Z2164 u110 110) u122 122),(R Z3155 u127 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4095,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2351,Z3439⟩,⟨Z778,(R Z1761 u100 100),(R (R Z2589 u116 116) u122 122),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z288,Z3926,Z288,Z288⟩,(R u85 Z1066 85),Z2011,Z2893⟩,⟨⟨Z492,Z4009,Z492,Z492⟩,(R Z1256 u27 27),Z2220,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,Z2409,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,(R u85 Z1107 85),Z2052,(R u121 Z2937 121)⟩,⟨⟨Z519,Z4030,Z519,Z519⟩,(R Z1339 u122 122),(R Z2275 u100 100),Z3325⟩,⟨⟨(R Z719 u110 110),Z4148,(R Z719 u110 110),(R Z719 u110 110)⟩,(R (R Z1603 u96 96) u127 127),(R Z2459 u64 64),Z3613⟩⟩,⟨⟨⟨Z113,Z3875,Z113,Z113⟩,Z931,(R u37 Z1910 37),Z2794⟩,⟨⟨(R u1 Z408 1),Z3967,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u121 Z2106 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4082,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u92 Z1446 92) u96 96),Z2336,Z3417⟩,⟨Z761,(R u101 (R u65 Z1704 65) 101),Z2486,Z3661⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3901,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u52 Z1005 52),(R u37 Z1970 37),Z2829⟩,⟨⟨Z465,Z3991,Z465,Z465⟩,(R u32 Z1199 32),(R (R Z2169 u110 110) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u92 Z605 92),Z4099,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u32 Z1504 32),Z2382,Z3447⟩,⟨Z784,(R u36 Z1771 36),Z2594,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,Z818,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨(R Z321 u5 5),Z3931,(R Z321 u5 5),(R Z321 u5 5)⟩,Z1076,Z2020,(R Z2906 u116 116)⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,(R u121 (R u91 Z1277 91) 121),Z2252,Z3307⟩,⟨⟨Z692,Z4134,Z692,Z692⟩,(R Z1548 u96 96),Z2417,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,(R u85 Z1111 85),(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨⟨(R Z533 u27 27),Z4037,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2285 37),Z3331⟩,⟨⟨(R Z723 u110 110),Z4152,(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2467,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z962 u27 27),(R u101 Z1932 101),Z2799⟩,⟨⟨(R u1 Z421 1),Z3973,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1168 85),Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u91 Z558 91),Z4086,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1475 85),Z2342,Z3425⟩,⟨Z770,(R u36 Z1727 36),Z2511,Z3668⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3910,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u92 Z1026 92),Z1983,Z2851⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,Z1214,(R (R Z2191 u44 44) u59 59),Z3188⟩,⟨⟨(R Z639 u5 5),Z4116,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1513 32),Z2387,Z3456⟩,⟨(R u32 Z789 32),Z1782,(R Z2642 u116 116),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,Z830,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z332,Z3935,Z332,Z332⟩,(R u21 Z1080 21),(R u36 Z2029 36),(R Z2910 u116 116)⟩,⟨⟨Z504,Z4021,Z504,Z504⟩,(R (R Z1310 u28 28) u58 58),Z2259,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z698,Z4138,Z698,Z698⟩,(R u32 Z1556 32),(R Z2432 u127 127),Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,(R u101 Z1898 101),Z2768⟩,⟨⟨Z392,Z3955,Z392,Z392⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,(R u92 (R u91 Z1423 91) 92),(R u101 Z2317 101),Z3339⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,Z1659,Z2471,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z971 91),(R u101 Z1938 101),Z2804⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R Z2142 u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z567,Z4090,Z567,Z567⟩,(R u85 Z1484 85),Z2346,Z3433⟩,⟨Z774,Z1756,(R u52 Z2554 52),Z3684⟩⟩,⟨⟨⟨Z179,Z3915,Z179,Z179⟩,(R u21 Z1044 21),(R u101 Z1988 101),Z2862⟩,⟨⟨Z476,Z4001,Z476,Z476⟩,Z1221,Z2198,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,Z1517,Z2391,Z3491⟩,⟨(R u32 Z794 32),Z1808,Z2646,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,Z805,(R Z1813 u100 100),(R u52 Z2652 52)⟩,⟨⟨Z284,Z3921,Z284,Z284⟩,(R u85 Z1062 85),(R u101 Z1999 101),Z2887⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,Z1235,Z2217,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z657,Z4126,Z657,Z657⟩,Z1533,(R u63 Z2401 63),Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z346,Z3941,Z346,Z346⟩,(R u85 Z1104 85),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,(R u92 Z1325 92),(R Z2271 u100 100),Z3321⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,(R u63 Z1569 63),Z2444,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,Z928,(R u37 Z1907 37),Z2791⟩,⟨⟨Z404,Z3962,Z404,Z404⟩,(R u21 Z1144 21),(R u121 Z2096 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4047,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u92 Z1434 92),Z2332,Z3395⟩,⟨⟨Z753,Z4165,Z753,Z753⟩,(R u101 (R u65 Z1692 65) 101),(R Z2483 u110 110),Z3656⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3897,(R u36 Z150 36),(R u36 Z150 36)⟩,Z985,(R u37 Z1960 37),(R u63 Z2823 63)⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u32 Z1193 32),(R (R Z2166 u110 110) u122 122),Z3158⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4096,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1496,Z2352,Z3443⟩,⟨(R u32 Z780 32),(R Z1762 u100 100),(R (R Z2591 u116 116) u122 122),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,Z812,(R u36 Z1822 36),(R u52 Z2656 52)⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,(R u85 Z1068 85),(R u36 Z2016 36),Z2895⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,(R u121 (R u91 Z1265 91) 121),Z2221,Z3301⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1545,Z2412,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z372,Z3947,Z372,Z372⟩,(R u85 Z1108 85),Z2053,(R u121 Z2938 121)⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,(R u92 (R u91 Z1369 91) 92),Z2276,Z3326⟩,⟨⟨(R Z720 u110 110),Z4149,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u32 Z1609 32),(R (R Z2460 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,Z932,(R u37 Z1911 37),Z2795⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),(R u121 Z2109 121),(R u92 Z3097 92)⟩,⟨⟨(R u91 Z555 91),Z4083,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u21 Z1449 21),Z2339,Z3420⟩,⟨Z763,Z1712,(R Z2487 u110 110),Z3663⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R u52 Z1008 52),(R u37 Z1971 37),Z2838⟩,⟨⟨Z469,Z3992,Z469,Z469⟩,(R u32 Z1200 32),Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u92 Z607 92),Z4100,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1507,Z2383,Z3449⟩,⟨(R u32 Z785 32),(R u36 Z1773 36),Z2636,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R u52 (R u36 Z1830 36) 52),(R u52 Z2660 52)⟩,⟨⟨(R Z323 u5 5),Z3932,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1077 21),(R u36 Z2022 36),(R Z2907 u116 116)⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,Z1288,Z2253,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z693,Z4135,Z693,Z693⟩,(R Z1549 u96 96),Z2421,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,(R u101 Z1894 101),Z2753⟩,⟨⟨Z383,Z3952,Z383,Z383⟩,(R u85 Z1112 85),(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨⟨(R Z538 u27 27),Z4039,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 (R u91 Z1375 91) 92),Z2299,Z3333⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2468,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z967 91),(R u101 Z1934 101),Z2801⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z560,Z4087,Z560,Z560⟩,(R u85 Z1478 85),Z2343,Z3427⟩,⟨Z771,Z1729,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨Z172,Z3911,Z172,Z172⟩,(R u92 Z1029 92),(R u101 Z1985 101),(R Z2856 u127 127)⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,Z1215,(R (R Z2193 u44 44) u59 59),Z3193⟩,⟨⟨(R Z643 u5 5),Z4117,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1514 32),(R u63 Z2388 63),Z3458⟩,⟨Z790,Z1783,(R Z2643 u116 116),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),(R (R u36 Z1840 36) u44 44),(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z333,Z3936,Z333,Z333⟩,(R u21 Z1081 21),(R u36 Z2030 36),(R Z2911 u116 116)⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,(R (R Z1311 u28 28) u58 58),Z2261,Z3317⟩,⟨⟨Z700,Z4139,Z700,Z700⟩,(R u63 (R u32 Z1557 32) 63),(R Z2434 u127 127),Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R u101 Z1901 101),Z2770⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,(R u21 Z1132 21),(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨⟨(R u91 Z544 91),Z4043,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2320 101),Z3340⟩,⟨⟨Z747,Z4158,Z747,Z747⟩,(R u37 (R u1 Z1666 1) 37),Z2478,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,(R u101 Z1941 101),Z2806⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R Z586 u28 28),Z4091,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1487 85),Z2347,Z3434⟩,⟨Z775,Z1757,(R Z2566 u58 58),Z3689⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,(R u21 Z1045 21),(R u101 Z1995 101),Z2863⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,Z1224,Z2201,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z648,Z4121,Z648,Z648⟩,Z1518,(R u63 Z2392 63),Z3495⟩,⟨Z795,Z1809,(R u52 Z2648 52),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,Z807,(R Z1814 u100 100),(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨Z285,Z3922,Z285,Z285⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z2888⟩,⟨⟨Z489,Z4007,Z489,Z489⟩,(R u57 Z1242 57),Z2218,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,Z1536,(R u63 Z2402 63),Z3514⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3942,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1105 85),Z2047,(R u121 Z2935 121)⟩,⟨⟨Z516,Z4028,Z516,Z516⟩,(R u92 Z1328 92),(R Z2273 u100 100),Z3322⟩,⟨⟨Z714,Z4145,Z714,Z714⟩,(R u91 Z1591 91),(R (R Z2456 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,Z929,(R u37 Z1908 37),Z2792⟩,⟨⟨Z405,Z3963,Z405,Z405⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4048,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 Z1436 92),Z2333,Z3399⟩,⟨Z754,(R u101 (R u65 Z1698 65) 101),(R Z2484 u110 110),Z3658⟩⟩,⟨⟨⟨Z152,Z3898,Z152,Z152⟩,Z989,(R u37 Z1961 37),(R u63 Z2824 63)⟩,⟨⟨Z462,Z3989,Z462,Z462⟩,(R u32 Z1196 32),(R Z2167 u122 122),Z3178⟩,⟨⟨(R u92 Z597 92),Z4097,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1500,Z2353,Z3445⟩,⟨Z782,Z1765,(R Z2592 u122 122),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z814,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨(R Z298 u69 69),Z3929,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1069 85),(R u36 Z2017 36),Z2900⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R u121 Z1271 121),Z2222,Z3302⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1546,Z2413,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z374,Z3948,Z374,Z374⟩,(R u85 Z1109 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨Z525,Z4032,Z525,Z525⟩,(R u92 (R u91 Z1370 91) 92),(R u37 Z2278 37),Z3327⟩,⟨⟨(R Z721 u110 110),Z4150,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u32 Z1620 32),(R (R Z2461 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,(R u37 Z1913 37),Z2796⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),Z2112,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,(R u21 Z1458 21),Z2340,Z3422⟩,⟨Z765,(R u36 Z1723 36),Z2488,Z3665⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3908,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1010 u28 28),(R u37 Z1972 37),Z2839⟩,⟨⟨Z470,Z3995,Z470,Z470⟩,(R u32 Z1202 32),Z2183,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,(R u32 Z1511 32),(R u63 Z2385 63),Z3452⟩,⟨(R u32 Z787 32),(R u36 Z1774 36),Z2639,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z824 u96 96),(R u36 Z1831 36),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨(R Z326 u5 5),Z3933,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1078 21),Z2025,(R Z2908 u116 116)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,Z1294,Z2255,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,(R Z1552 u96 96),Z2426,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,(R u101 Z1895 101),Z2764⟩,⟨⟨Z389,Z3953,Z389,Z389⟩,Z1128,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,(R u91 Z1393 91),(R u101 Z2313 101),Z3335⟩,⟨⟨Z734,Z4155,Z734,Z734⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2469,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,(R u101 Z1935 101),Z2802⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,(R u85 Z1481 85),Z2344,Z3430⟩,⟨Z772,Z1737,Z2537,Z3677⟩⟩,⟨⟨⟨Z173,Z3912,Z173,Z173⟩,(R u92 Z1032 92),(R u101 Z1986 101),(R Z2858 u127 127)⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,Z1218,(R (R Z2194 u44 44) u59 59),Z3199⟩,⟨⟨(R Z644 u5 5),Z4118,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1515 32),Z2389,Z3460⟩,⟨(R u32 Z791 32),Z1785,(R Z2644 u116 116),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u52 Z2665 52)⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,(R u21 Z1083 21),Z2031,(R u57 Z2924 57)⟩,⟨⟨Z506,Z4024,Z506,Z506⟩,(R (R Z1312 u28 28) u58 58),Z2262,Z3318⟩,⟨⟨Z702,Z4141,Z702,Z702⟩,(R u32 Z1561 32),Z2435,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,(R u92 (R u91 Z1428 91) 92),(R u101 Z2322 101),Z3341⟩,⟨⟨Z748,Z4159,Z748,Z748⟩,(R u37 (R u1 Z1672 1) 37),Z2479,Z3652⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,(R u91 Z979 91),(R Z1957 u110 110),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1187 32),Z2145,(R u121 Z3138 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4092,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2348,Z3436⟩,⟨Z776,Z1758,Z2586,Z3707⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3918,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1057 21),(R u101 Z1996 101),Z2869⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,Z1227,Z2205,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z650,Z4122,Z650,Z650⟩,Z1519,(R u63 Z2394 63),Z3505⟩,⟨(R u32 Z796 32),Z1810,(R u52 Z2649 52),Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

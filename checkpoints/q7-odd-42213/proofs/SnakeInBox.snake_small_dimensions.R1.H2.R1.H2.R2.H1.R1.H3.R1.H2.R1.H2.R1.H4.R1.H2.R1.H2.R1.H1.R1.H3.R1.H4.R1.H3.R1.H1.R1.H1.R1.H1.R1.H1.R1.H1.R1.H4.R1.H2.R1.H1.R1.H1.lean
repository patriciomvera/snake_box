import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 155655) (lf 114362699792580) (lf 3375425) (lf 155655)) (node (lf 99516071190675) (lf 1540282755446259734) (lf 131951059927056) (lf 99516071190675)) (node (lf 127004935774343) (lf 6912794663) (lf 139651399532616) (lf 127004935774343)) (node (lf 1396146124410372118) (lf 8523833435) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 2617319431) (lf 15906513101) (lf 3424597) (lf 2617319431)) (node (lf 47832446984199) (lf 6510321741) (lf 98966515908636) (lf 47832446984199)) (node (lf 1532079) (lf 991345) (lf 139653412798566) (lf 1532079)) (node (lf 1116994424628740248) (lf 141304358969585) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 110511187370117) (lf 62127843434513) (lf 3244399) (lf 110511187370117)) (node (lf 1261021641035644936) (lf 69825498701911) (lf 1884262) (lf 1261021641035644936)) (node (lf 11745419407) (lf 69826438291535) (lf 11745419407) (lf 11745419407)) (node (lf 2621502) (lf 3449251) (lf 2621502) (lf 2621502))) (node (node (lf 1220629) (lf 8855446076609906966672) (lf 3391869) (lf 1220629)) (node (lf 123705863938193) (lf 1843297) (lf 123157382692916) (lf 123705863938193)) (node (lf 132503030800529) (lf 1153054011731607728) (lf 132503030800529) (lf 132503030800529)) (node (lf 56630687899719) (lf 3195179) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 9798992004) (lf 114362699776136) (lf 3522881) (lf 9798992004)) (node (lf 99516339658901) (lf 6376104027) (lf 98966247473176) (lf 99516339658901)) (node (lf 1384489) (lf 15973802150) (lf 131955623329876) (lf 1384489)) (node (lf 101717107859607) (lf 25502253148) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10134560903) (lf 6376005711) (lf 3424599) (lf 10134560903)) (node (lf 118207768879251) (lf 6241755165) (lf 123155772080156) (lf 118207768879251)) (node (lf 7315234853) (lf 991273) (lf 7315234853) (lf 7315234853)) (node (lf 103916332548268) (lf 141304291852528) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 110512261177481) (lf 101553901283135817486237712) (lf 3391859) (lf 110512261177481)) (node (lf 101715631349911) (lf 12913153249393756520526) (lf 98967321215016) (lf 101715631349911)) (node (lf 1450033) (lf 132507192058063) (lf 1450033) (lf 1450033)) (node (lf 1613893) (lf 3178773) (lf 1613893) (lf 1613893))) (node (node (lf 46732801122323) (lf 5839151123) (lf 3539325) (lf 46732801122323)) (node (lf 1351717) (lf 193520556802128) (lf 116560447045686) (lf 1351717)) (node (lf 3959873587) (lf 679987) (lf 3959873587) (lf 3959873587)) (node (lf 12027736546106405347334) (lf 3211569) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 4630683653) (lf 1794253) (lf 3342663) (lf 4630683653)) (node (lf 6641530511650192507012) (lf 122060556427418) (lf 117657945423896) (lf 6641530511650192507012)) (node (lf 6789194545579406164104) (lf 925799) (lf 126458199326806) (lf 6789194545579406164104)) (node (lf 101167352037526) (lf 1720444884831944766) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11208417415) (lf 7449862223) (lf 3342685) (lf 11208417415)) (node (lf 118209782145171) (lf 121510733455517) (lf 139648446742556) (lf 118209782145171)) (node (lf 4228259887) (lf 1941613) (lf 4228259887) (lf 4228259887)) (node (lf 4228309039) (lf 3195139) (lf 4228309039) (lf 4228309039))) (node (node (lf 113261375774854) (lf 123709085556937) (lf 3408249) (lf 113261375774854)) (node (lf 828746454143238280) (lf 140202833862875) (lf 117659019165736) (lf 828746454143238280)) (node (lf 3288702993) (lf 1974385) (lf 3288702993) (lf 3288702993)) (node (lf 5704818693) (lf 3408153) (lf 5704818693) (lf 5704818693))) (node (node (lf 46730922074117) (lf 1531270608053633044) (lf 3441023) (lf 46730922074117)) (node (lf 99517413531813) (lf 1153045214564843680) (lf 131953610063926) (lf 99517413531813)) (node (lf 169328347856916) (lf 1745077) (lf 169328347856916) (lf 169328347856916)) (node (lf 118210990497927) (lf 3506485) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13221601413) (lf 7315529805) (lf 3293515) (lf 13221601413)) (node (lf 30238247673863) (lf 6241869853) (lf 136349643374616) (lf 30238247673863)) (node (lf 828759099802157192) (lf 8121098343) (lf 131956428636256) (lf 828759099802157192)) (node (lf 136901614297241) (lf 140754603065566) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13745036271623) (lf 16040714439) (lf 3408225) (lf 13745036271623)) (node (lf 963870386017198214) (lf 121510330736797) (lf 1638472) (lf 963870386017198214)) (node (lf 11879702695) (lf 892973) (lf 11879702695) (lf 11879702695)) (node (lf 140200551833775) (lf 3293443) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1543675923) (lf 123709085556881) (lf 3539321) (lf 1543675923)) (node (lf 102265051635858) (lf 140202699612375) (lf 100067638165556) (lf 102265051635858)) (node (lf 7583703057) (lf 141303419363537) (lf 7583703057) (lf 7583703057)) (node (lf 117111747289221) (lf 3211559) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 46732801122309) (lf 1761367) (lf 100065222246416) (lf 46732801122309)) (node (lf 10847144907794660253702) (lf 892997) (lf 117661166649416) (lf 10847144907794660253702)) (node (lf 846777897163456660) (lf 17181909176) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 963883583378350214) (lf 3424567) (lf 963883583378350214) (lf 963883583378350214))))) (node (node (node (node (lf 141838207991812) (lf 936859236700815496) (lf 3408193) (lf 141838207991812)) (node (lf 117108257235091) (lf 14899929286) (lf 85772107743256) (lf 117108257235091)) (node (lf 819750800968704134) (lf 61029808136231) (lf 117661971955796) (lf 819750800968704134)) (node (lf 1396149973036613654) (lf 208915397443676) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 4764803079) (lf 14832738501) (lf 3490133) (lf 4764803079)) (node (lf 10256632912558071889926) (lf 6510321693) (lf 109961632350236) (lf 10256632912558071889926)) (node (lf 12483674284) (lf 925769) (lf 136355548954736) (lf 12483674284)) (node (lf 11585104751532957909018) (lf 141304358969569) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 110512261111941) (lf 62128917192781) (lf 3285391) (lf 110512261111941)) (node (lf 153933305790472) (lf 69825498701903) (lf 1966192) (lf 153933305790472)) (node (lf 16040452263) (lf 69826438291503) (lf 16040452263) (lf 16040452263)) (node (lf 21475344432) (lf 3514795) (lf 21475344432) (lf 21475344432))) (node (node (lf 29138736029715) (lf 5839167571) (lf 3416479) (lf 29138736029715)) (node (lf 123705863905425) (lf 1585320401457348688) (lf 131953475846196) (lf 123705863905425)) (node (lf 3691421747) (lf 1153054011597390000) (lf 3691421747) (lf 3691421747)) (node (lf 47833655336967) (lf 3244331) (lf 47833655336967) (lf 47833655336967)))) (node (node (node (lf 2483101701) (lf 745551) (lf 3547567) (lf 2483101701)) (node (lf 99516071190661) (lf 6376087579) (lf 100065759117336) (lf 99516071190661)) (node (lf 26940786663461) (lf 130857387475110) (lf 136353669906516) (lf 26940786663461)) (node (lf 105015642742935) (lf 2089087) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 11208302727) (lf 7449747535) (lf 3490135) (lf 11208302727)) (node (lf 100615582834823) (lf 105180088500219139439820828) (lf 126454307012636) (lf 100615582834823)) (node (lf 11879686309) (lf 598057) (lf 11879686309) (lf 11879686309)) (node (lf 1564735) (lf 141304291786976) (lf 1564735) (lf 1564735))) (node (node (lf 110512261243017) (lf 123709085573321) (lf 3539315) (lf 110512261243017)) (node (lf 101715094462601) (lf 12913288357932669026382) (lf 100066832859176) (lf 101715094462601)) (node (lf 3288719401) (lf 140203907735759) (lf 3288719401) (lf 3288719401)) (node (lf 46734412161093) (lf 3211543) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 29139004497941) (lf 1744981) (lf 3359103) (lf 29139004497941)) (node (lf 3557105701) (lf 1153045214564942032) (lf 117659958689846) (lf 3557105701)) (node (lf 3691405331) (lf 1666398938913718322) (lf 3691405331) (lf 3691405331)) (node (lf 118211393167559) (lf 3375413) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 10000343173) (lf 1794255) (lf 3162443) (lf 10000343173)) (node (lf 1237015) (lf 1810525) (lf 123155503644696) (lf 1237015)) (node (lf 828759099802173604) (lf 991335) (lf 131955757547606) (lf 828759099802173604)) (node (lf 101717107974313) (lf 1720444884026638398) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 13355901063) (lf 14966989007) (lf 3211615) (lf 13355901063)) (node (lf 118209782145159) (lf 123709890928845) (lf 1376296) (lf 118209782145159)) (node (lf 7449485359) (lf 925805) (lf 7449485359) (lf 7449485359)) (node (lf 8523341879) (lf 3227907) (lf 8523341879) (lf 8523341879))) (node (node (lf 97317584773257) (lf 132505178579145) (lf 3424633) (lf 97317584773257)) (node (lf 828750302635278472) (lf 123710025162959) (lf 123156577386536) (lf 828750302635278472)) (node (lf 7583703085) (lf 62129856946225) (lf 7583703085) (lf 7583703085)) (node (lf 117111747322053) (lf 3424537) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 46732801155093) (lf 12544200348022960848916) (lf 3506559) (lf 46732801155093)) (node (lf 99517145063557) (lf 1153045214430625952) (lf 136351656640566) (lf 99517145063557)) (node (lf 1387137825643986964) (lf 2039929) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 127007083520135) (lf 3522869) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 13221666949) (lf 7315628109) (lf 3342667) (lf 13221666949)) (node (lf 47830433718279) (lf 53332555767885) (lf 139648178307096) (lf 47830433718279)) (node (lf 163831125229612) (lf 7584145449) (lf 139653010145376) (lf 163831125229612)) (node (lf 101716973658265) (lf 140754603065534) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 92919001325703) (lf 16040845519) (lf 3490145) (lf 92919001325703)) (node (lf 1253401) (lf 1826911) (lf 1736788) (lf 1253401)) (node (lf 12819243183) (lf 15906472108) (lf 12819243183) (lf 12819243183)) (node (lf 105015844192430) (lf 3326211) (lf 105015844192430) (lf 105015844192430))) (node (node (lf 10134659219) (lf 132506252353737) (lf 3187075) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 140202699579599) (lf 109963242962996) (lf 8117414157133615939732)) (node (lf 91882494582086001678942224) (lf 141303419363505) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112163609419908) (lf 3227943) (lf 112163609419908) (lf 112163609419908))) (node (node (lf 83417800140907063963435012) (lf 1540282755446358086) (lf 109960827043856) (lf 83417800140907063963435012)) (node (lf 127005338443943) (lf 565285) (lf 123158724870216) (lf 127005338443943)) (node (lf 1499191) (lf 1040507) (lf 1499191) (lf 1499191)) (node (lf 1035941177416278150) (lf 3506487) (lf 1035941177416278150) (lf 1035941177416278150))))) (node (node (node (node (lf 1106053) (lf 110514207752328) (lf 3440961) (lf 1106053)) (node (lf 117108525670547) (lf 14899929238) (lf 1245208) (lf 117108525670547)) (node (lf 1035923583082487942) (lf 131407143297191) (lf 123159530176596) (lf 1035923583082487942)) (node (lf 105015777091751) (lf 25502367852) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 2617434119) (lf 13758931085) (lf 3539285) (lf 2617434119)) (node (lf 10256777027746147745798) (lf 6241820749) (lf 116558702215196) (lf 10256777027746147745798)) (node (lf 3288703013) (lf 925737) (lf 139654083887216) (lf 3288703013)) (node (lf 12819341499) (lf 141304358904033) (lf 12819341499) (lf 12819341499))) (node (node (lf 92919001391241) (lf 62128917192777) (lf 3342703) (lf 92919001391241)) (node (lf 153933305774088) (lf 69825364451415) (lf 2031736) (lf 153933305774088)) (node (lf 12819226767) (lf 13503521126143398363182) (lf 12819226767) (lf 12819226767)) (node (lf 21475344432) (lf 3547567) (lf 21475344432) (lf 21475344432))) (node (node (lf 46730922074131) (lf 6107603027) (lf 3441021) (lf 46730922074131)) (node (lf 88521156264080) (lf 193520556818524) (lf 139650057355316) (lf 88521156264080)) (node (lf 3959857203) (lf 1007699) (lf 3959857203) (lf 3959857203)) (node (lf 56630687948871) (lf 3309867) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 4630585349) (lf 181425459019852) (lf 3227975) (lf 4630585349)) (node (lf 117108257235077) (lf 14967087323) (lf 109961363914776) (lf 117108257235077)) (node (lf 101716705222823) (lf 15503769766) (lf 139652204838996) (lf 101716705222823)) (node (lf 104465954168998) (lf 1720444884832075870) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 13355786375) (lf 6375989319) (lf 3539287) (lf 13355786375)) (node (lf 118207768879239) (lf 123709890978005) (lf 131951865233436) (lf 118207768879239)) (node (lf 12685025453) (lf 8121098313) (lf 12685025453) (lf 12685025453)) (node (lf 4228341815) (lf 3162371) (lf 4228341815) (lf 4228341815))) (node (node (lf 6198790635083801870468) (lf 132505178595529) (lf 3252619) (lf 6198790635083801870468)) (node (lf 720660063086346376) (lf 12913288357382577635406) (lf 109962437656616) (lf 720660063086346376)) (node (lf 3288719377) (lf 1080995317645164718) (lf 3288719377) (lf 3288719377)) (node (lf 5704851525) (lf 3277079) (lf 5704851525) (lf 5704851525))) (node (node (lf 46731190542357) (lf 1531274456545771588) (lf 3383707) (lf 46731190542357)) (node (lf 3557138469) (lf 1013431976714698912) (lf 123157516910646) (lf 3557138469)) (node (lf 1482805) (lf 2040021) (lf 1482805) (lf 1482805)) (node (lf 127007486189767) (lf 3391797) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11074084997) (lf 14631420108) (lf 3195211) (lf 11074084997)) (node (lf 30238247673875) (lf 6510321755) (lf 126454038577176) (lf 30238247673875)) (node (lf 828755251310133384) (lf 843849) (lf 139652339056726) (lf 828755251310133384)) (node (lf 101717107875993) (lf 141304358887647) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 13356032135) (lf 16040730831) (lf 3318163) (lf 13356032135)) (node (lf 819738705199775878) (lf 123709890928797) (lf 1474612) (lf 819738705199775878)) (node (lf 4228243495) (lf 7584194605) (lf 4228243495) (lf 4228243495)) (node (lf 8523341871) (lf 3252619) (lf 8523341871) (lf 8523341871))) (node (node (lf 7674638247921714299016) (lf 114912724066449) (lf 3449251) (lf 7674638247921714299016)) (node (lf 828750302635262088) (lf 140202833862871) (lf 131952670539816) (lf 828750302635262088)) (node (lf 3288670225) (lf 62129722499121) (lf 3288670225) (lf 3288670225)) (node (lf 112713432342661) (lf 3490073) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 29139004465157) (lf 1531274456545656852) (lf 3539327) (lf 29139004465157)) (node (lf 98967590576260) (lf 893027) (lf 139650191573046) (lf 98967590576260)) (node (lf 1387137825643986964) (lf 3080313) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 127008023109831) (lf 3359031) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13221798021) (lf 14027432133) (lf 3178833) (lf 13221798021)) (node (lf 47832447000599) (lf 6510321749) (lf 1277980) (lf 47832447000599)) (node (lf 1433773) (lf 8121016393) (lf 131956831289446) (lf 1433773)) (node (lf 136901614182553) (lf 140754602934462) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 110512261111943) (lf 1712209) (lf 3514795) (lf 110512261111943)) (node (lf 1261021641035644936) (lf 53332690034775) (lf 1753174) (lf 1261021641035644936)) (node (lf 16040468655) (lf 1957999) (lf 16040468655) (lf 16040468655)) (node (lf 21475344432) (lf 3350935) (lf 21475344432) (lf 21475344432))) (node (node (lf 10403111059) (lf 123709085524113) (lf 3219847) (lf 10403111059)) (node (lf 88521223381137) (lf 1144037465621479630) (lf 116560312827956) (lf 88521223381137)) (node (lf 132503030849705) (lf 1153054011731837136) (lf 132503030849705) (lf 132503030849705)) (node (lf 116561924366468) (lf 3309863) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 83418980732527781374738436) (lf 1540282755446358038) (lf 117657408552976) (lf 83418980732527781374738436)) (node (lf 100616656707719) (lf 7315431461) (lf 126457259802696) (lf 100616656707719)) (node (lf 1396149973036711974) (lf 1007707) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1646665) (lf 3522871) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1204357) (lf 114362699792520) (lf 3506497) (lf 1204357)) (node (lf 86321931657349) (lf 14430027926) (lf 92369177608216) (lf 86321931657349)) (node (lf 1035927981531652230) (lf 15973802182) (lf 126458065109076) (lf 1035927981531652230)) (node (lf 105015777091735) (lf 25502367836) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 4765048839) (lf 5436465223) (lf 3359063) (lf 4765048839)) (node (lf 100615582834835) (lf 6241820701) (lf 117658213859356) (lf 100615582834835)) (node (lf 7315267629) (lf 991305) (lf 139654620758136) (lf 7315267629)) (node (lf 12819325083) (lf 141303956250849) (lf 12819325083) (lf 12819325083))) (node (node (lf 110511187435657) (lf 62128917192721) (lf 3539313) (lf 110511187435657)) (node (lf 88520954929301) (lf 69825364418639) (lf 2080894) (lf 88520954929301)) (node (lf 16040583343) (lf 140203907735783) (lf 16040583343) (lf 16040583343)) (node (lf 2621488) (lf 3383707) (lf 2621488) (lf 2621488))) (node (node (lf 29139004465171) (lf 6107619411) (lf 3506557) (lf 29139004465171)) (node (lf 123156108116112) (lf 193520556818512) (lf 109963377180726) (lf 123156108116112)) (node (lf 3557187603) (lf 1007667) (lf 3557187603) (lf 3557187603)) (node (lf 56630687883271) (lf 3326251) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 2483200005) (lf 1695949) (lf 3293511) (lf 2483200005)) (node (lf 117108525670533) (lf 14967070875) (lf 116558433779736) (lf 117108525670533)) (node (lf 101716168335497) (lf 130857387475110) (lf 123159664394326) (lf 101716168335497)) (node (lf 104465954168982) (lf 1720444884832075838) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 10134610055) (lf 7449731143) (lf 3293533) (lf 10134610055)) (node (lf 118209782161559) (lf 123709890977949) (lf 136349911810076) (lf 118209782161559)) (node (lf 15906250925) (lf 8121098281) (lf 15906250925) (lf 15906250925)) (node (lf 8523341883) (lf 3187075) (lf 8523341883) (lf 8523341883))) (node (node (lf 918828892453707908) (lf 132506252353743) (lf 3375481) (lf 918828892453707908)) (node (lf 828750302635278484) (lf 123710025195735) (lf 116559507521576) (lf 828750302635278484)) (node (lf 7583703087) (lf 1144046262788145326) (lf 7583703087) (lf 7583703087)) (node (lf 5704884293) (lf 3375385) (lf 5704884293) (lf 5704884293))) (node (node (lf 29138736029701) (lf 1531274456545771540) (lf 3408255) (lf 29138736029701)) (node (lf 3557072901) (lf 1153045214564941984) (lf 126456051843126) (lf 3557072901)) (node (lf 169328347856932) (lf 2039989) (lf 169328347856932) (lf 169328347856932)) (node (lf 127008023060679) (lf 3424565) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13221568645) (lf 1679437) (lf 3244363) (lf 13221568645)) (node (lf 47830433718291) (lf 6241869909) (lf 131951596797976) (lf 47830433718291)) (node (lf 828759099802173576) (lf 843817) (lf 126458870415456) (lf 828759099802173576)) (node (lf 136901614297257) (lf 141304358887615) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1122313) (lf 14966972615) (lf 3375457) (lf 1122313)) (node (lf 963853893275631750) (lf 123709890863261) (lf 1490998) (lf 963853893275631750)) (node (lf 7449600047) (lf 893005) (lf 7449600047) (lf 7449600047)) (node (lf 140200551866551) (lf 3260675) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 7674638256168252850312) (lf 132506252353741) (lf 3506553) (lf 7674638256168252850312)) (node (lf 120407060603027) (lf 140202833862863) (lf 139649252048936) (lf 120407060603027)) (node (lf 7583703081) (lf 13577312605488510795824) (lf 7583703081) (lf 7583703081)) (node (lf 117111478853765) (lf 3522841) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 46732801187861) (lf 120960574849172) (lf 1179664) (lf 46732801187861)) (node (lf 1368103) (lf 811045) (lf 116561655005256) (lf 1368103)) (node (lf 169328347742228) (lf 17249018041) (lf 169328347742228) (lf 169328347742228)) (node (lf 127008023044231) (lf 3408183) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1543577607) (lf 14832771277) (lf 3391829) (lf 1543577607)) (node (lf 47832446984211) (lf 53332555767837) (lf 92369446043676) (lf 47832446984211)) (node (lf 1532077) (lf 6912811049) (lf 136354877866086) (lf 1532077)) (node (lf 833265998702641304) (lf 140203706269886) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 92919001325701) (lf 62128917192783) (lf 3211631) (lf 92919001325701)) (node (lf 153933305790484) (lf 53332690001999) (lf 1835104) (lf 153933305790484)) (node (lf 12819226791) (lf 69826572574823) (lf 12819226791) (lf 12819226791)) (node (lf 21475344432) (lf 3416479) (lf 21475344432) (lf 21475344432))) (node (node (lf 84672462880915) (lf 132506252353681) (lf 3375485) (lf 84672462880915)) (node (lf 123705863938201) (lf 1144036915530088654) (lf 117659824472116) (lf 123705863938201)) (node (lf 132503030833321) (lf 1153054011731837104) (lf 132503030833321) (lf 132503030833321)) (node (lf 1630279) (lf 3162411) (lf 1630279) (lf 1630279))) (node (node (lf 86321931657363) (lf 1540278906820018198) (lf 123154966773776) (lf 86321931657363)) (node (lf 127005875314855) (lf 1892455) (lf 131954818023496) (lf 127005875314855)) (node (lf 1396149973036711958) (lf 1007675) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 114912455598217) (lf 3359035) (lf 114912455598217) (lf 114912455598217))))))
set_option maxRecDepth 65536 in
private def p2751072 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a60f282bf04f5 0x9f2295c37b0721 0xd94136452d84c6 0xd941c8452f8706) (w 0xf1c21382808a63 0x5c2299c0c3079e 0xa0a29ac16300e6 0x11b4213453785b6)) (q (w 0xfd623683f48a73 0x58c05f817f079e 0x118c230453b80e6 0x2fa29fc4390a7b) (w 0xcfc1c74541813a 0x151629c83ce8a87 0xfec1c8836702fd 0x10ac1e083c308e2))) (q (q (w 0xda413e45478852 0xb5c16882148a93 0x152e0b1817e85af 0x11aa2a6c26304dd) (w 0x1ac0b8454f88da 0x154e23184028aa3 0x10da2aac45d0829 0x11541f7455788da)) (q (w 0x156e1a3839a8ab3 0x10e42aec463083d 0x155e2ab84268abf 0xc322b0c0ff0619) (w 0x10f421d456383de 0x159e2a983ec8acb 0x7bc14341bd837a 0x15ae22a84208ad3)))) (q (q (q (w 0xe422b6c3650719 0x11b4200456f8366 0x28e1e580a28ae3 0x5da1e5c3f50801) (w 0x9da2b9c4050ab2 0x58c0b9457583a6 0xf9421a841882e7 0x222bbc11b041a)) (q (w 0xef41f3457983e2 0x7c414343e78236 0xfb423184508af7 0x5cc2bfc3750afb) (w 0x16060d581c482e7 0x160e102821d040d 0xfc22c2c46307d9 0xba22c3c423087a))) (q (q (w 0x21413b455f8abe 0x125a2c4c1d30572 0x6dc091458b8642 0x11ae2b8846a8b1b) (w 0x108a2b8c567038d 0x37c25f458f887a 0x101422a84528b23 0x9c42ae84508b27)) (q (w 0x9c22cac26306ea 0xf9408d459786d2 0x166607f819087cb 0x8dc14682230429) (w 0xa42111c2f105e6 0x11ac2a140d781ae 0x2b405480088a87 0x2ac05380088b37))))) (q (q (q (q (w 0x7d40f684f88157 0xf2e1e581c08b3b 0x11922acc55908c9 0x15641c3459f88aa) (w 0x144c1d085148b43 0xdec23283868b47 0xe6c1f785150782 0x3ac0b1813f02de)) (q (w 0xddc26884eb0206 0xdbc26f819d0332 0x13461b68503053a 0xe241bd83330b45) (w 0x5240e345a3870e 0x5f41fa845e8b4b 0x169e1bd81b3070e 0x21c2d4c07f0011))) (q (q (w 0x6cc1e5817c8b57 0x16be2a984608b5b 0x5640e345b18382 0x16d604380d48b67) (w 0x125a2dbc109033d 0x155421f45b9864a 0x10a221fc345041a 0x10a613d847108aa)) (q (w 0xfe6238845507f1 0xeca238c39102fa 0xc1f185bb889a 0xc2dd84168b7b) (w 0x11841c345bb841a 0x14fc1c345bf877e 0x170e0b1816e8b83 0xeea2e2c16302f9)))) (q (q (q (w 0x10f421543bb877a 0xb922e3c3fb077b 0x172614e8437886e 0x17241e3842704f5) (w 0xf1c21b45c984c6 0x17121e3c27b084e 0x1dc13744278366 0xdec1c3429f853e)) (q (w 0x14fe29f82e8886f 0x10ac1e183fb0b89 0x12d2215c1ab04f6 0xfc429a45cb86de) (w 0x173e21183c30b9b 0x7022e8c5b1070d 0x174e0b885678ace 0xe6a2e0c5c105c9))) (q (q (w 0x4bc1ae4185830a 0xdb425d412f86c2 0xd74097833a8bab 0x4e408681028baf) (w 0x16be2d78384821b 0x58c2d645d9838e 0x171e2e381808bb7 0x177604e81630502)) (q (w 0xe1219ac3350709 0xf141eb45df86a6 0x17860e6826c87af 0x1192036c06d0941) (w 0xd9413744a18ad6 0xf0c2328423070e 0xf0e1f783f10782 0xece1da83b30005)))))) (q (q (q (q (q (w 0x9ba1dac0eb02ed 0x11941b483c10842 0xf061e1838702e2 0xd7c1b082210675) (w 0xfbe19584d48677 0xf022e4c2c10b91 0xf141fe45e380e6 0xfbe1f784fe87fb)) (q (w 0x46a1e2c3c507e5 0xf0c0b843f38b7a 0x1cc2f2c3670b7b 0x179e14e85e38bc6) (w 0x17a614e85e30909 0x9ba1f1c3e30235 0x105c10644a18942 0x140419584d6882f))) (q (q (w 0x17b608f81ba8bd7 0xf422f7c0370189 0x139a2f8c3ed08c6 0x1cc03645f38646) (w 0x17d62ae83d080db 0xa14dc29b04d9 0x9fa1d6c3af075a 0x98c04e85410a8a)) (q (w 0x15062e3827e875f 0x171e1b785e70969 0x17d613785f5017d 0x12122d1c4610b45) (w 0x11541e945c78b8e 0x27425e43d3880a 0x107e2a9841e880b 0x154e0e383d30185)))) (q (q (q (w 0x17461bd81b30ba1 0x12ea2fbc3330709 0xddc0c745f98b8e 0x17ee03780c486ef) (w 0x17e22fec3230a11 0xd9c1c345f986da 0xfb423085ff82e2 0x155c17343bf877e)) (q (w 0xcac27c43ed8502 0x119c1f885fe88c3 0xfbe19283ee8aaf 0xde2300c3250a11) (w 0x1dc2de4603833a 0xa742d384c68b7b 0x12dc07b81630baa 0x159e2b3816e8c0b))) (q (q (w 0x12f2303c37b0b81 0x182e05786098b92 0x12f2306c29d0c0d 0x183415d82c1050a) (w 0x181426384bb0c16 0x18162fc81df06da 0x155a305c1630b4d 0x1dc211c423087a)) (q (w 0xd540e3429f853e 0x155421943558712 0x9941668555841a 0x11540e4842104da) (w 0xd5402384650412 0x91412384f908fa 0xba411e82290486 0x100c21c829d05ca))))) (q (q (q (q (w 0xa7428985a308c6 0xb3602580d4847b 0x16ac06d4355833a 0xe7c146828f093a) (w 0x6a402b8255042a 0x48409c8141027e 0x40a02bc047023a 0x36e1aa80d50332)) (q (w 0x36c030842304dd 0xd40f6804700ae 0xa740b685f9060a 0x11e131829d053e) (w 0x11c06e829f0939 0x11e131829d0bf2 0x11c26183230971 0x18141c583a1047a))) (q (q (w 0x5540e340478bf2 0xba4123847680af 0x11da06dc29d0876 0xe7c0d581c302b2) (w 0x10f420383c70576 0x77c02384c301b6 0x8f4131829d060a 0x17e4302838b0742)) (q (w 0xd9413d40478baa 0x24c1e5818281b7 0x5061cf81ab050a 0x17ca0aac0af0509) (w 0x5042788285015e 0x130a0a0c0f702aa 0x10f423383890666 0xa741d082e50876)))) (q (q (q (w 0x12ec1d081410576 0x181402381ef06da 0x11e2e585f9060a 0x17e401a86030205) (w 0xcac2674141808e 0x17e40cc83788353 0xdec2b7423d808e 0xdb419d8600851f)) (q (w 0x132a14fc36d099e 0x7bc1f784c90c16 0xdbc19d85c909a2 0xa740ef80f706f2) (w 0x4e407d8035053e 0x11c11e8141023a 0x149214fc3050bf2 0x135c1e3c33b064a))) (q (q (w 0x4fc07d839b053e 0x8f40a0811d0272 0xf1a023c305008e 0x43408184d7023a) (w 0x5061bc8199033a 0xde40cc819d0205 0xd40a0839b027e 0x40c09f839a8283)) (q (w 0x107c0e2423d806a 0x11e4131815904e2 0x10aa14fc4e909e2 0xa7c2ee848f04c6) (w 0xd942ec429f8356 0x173c199815904e2 0x140c28984eb08fa 0x137a14fc29f0922))))))) (q (q (q (q (q (q (w 0x122426e84d9075e 0x15402f8061053e 0x7240ea82250012 0xcec16b82510412) (w 0x6ec028811f034e 0xe6c0ef80f70172 0x8dc0fc836d0576 0xdbc07d810f0732)) (q (w 0xd4182810d047a 0x143c2ee84e080bf 0xaec02f849309da 0xdbc0ef80f70732) (w 0x12fa02fc305008e 0xc1402f839905aa 0xde41828185008e 0x17e1828141098e))) (q (q (w 0x146205cc36d0a19 0xa9c2de40fb864a 0x131c1d184be821b 0xd7a02fc04700be) (w 0x15320a0c3610442 0xcfc1c64185854e 0x6ee153826e834f 0xa0a0eac2d30505)) (q (w 0x2c41434221859e 0x9be0588008847b 0xd3a14fc4a1070d 0xd0c2bb42d78472) (w 0x1042da433b8682 0xaec0d5852a8083 0x34c00980ce867f 0xd7e1d383788687)))) (q (q (q (w 0x63e0d58093031d 0xe1c1e3c59f08a5 0x107e29c844e87df 0x1086009801502f1) (w 0xa211c02d0619 0x6e42c643bb8776 0x10ae16a82848373 0x70c204c40b0811)) (q (w 0x102e12d82068387 0x102a0ddc0770375 0x164c0e2443b83e6 0xee4001445386ea) (w 0xec61d880028773 0x46a001c3b70005 0xf8408d43b787be 0x68e1ff81a28237))) (q (q (w 0x8321efc4130419 0x106410643e1882a 0x83620d820c87ff 0xdaa209c44906d5) (w 0x11b40d1436b8896 0x104e23184128347 0xeda1eac43d07a9 0x116c1ef43b788b6)) (q (w 0xec622e83b087bf 0xf8208dc45d0235 0x11341ed43e188ba 0x1036226840c87b7) (w 0x103a001c4430005 0x10d4217440f886a 0xee621a83b8882b 0xfca1ffc43507fd))))) (q (q (q (q (w 0x5fa0b3c16702ca 0x70220cc47507fa 0x2220dc3750b26 0xeca217c083011a) (w 0x9f4140826903c6 0x10f60e68500886b 0x13c2221c32109c5 0xc9c28044498642)) (q (w 0x113619384b88897 0x13da22ac32709cd 0xc8428e445b864e 0x164c1ba445d8626) (w 0xd1c07f830888c7 0x11b62b8816e88cf 0x16142ae859702e1 0xf062f283c088f3))) (q (q (w 0x83204ac0950765 0xf3211fc23f0486 0x5ac0bf40038006 0x13e112804e8487) (w 0x252112c1eb0a6d 0xdec2fb40958132 0xf361bf83868133 0xe3a247c0b304dd)) (q (w 0x1072250c1310266 0xa0a124c24907be 0xf5c22c43df83de 0xd861a38360883b) (w 0xe32264c1ef060d 0x8ae16182e70456 0x702268c3390709 0x49c1c444d9835e)))) (q (q (q (w 0x1106220834489bb 0xc221a2c4450689 0x153c1c84445868e 0x2cc14344df8802) (w 0x137c0e044e183e2 0xf4e1e980c489bf 0x10da271c1ef040d 0xd1c1cc45718b62)) (q (w 0x164e2d781c08b1b 0x165e1a4859d061d 0xb922cfc32b0971 0xa8c17245a3853a) (w 0x16c60f582148b5f 0x5fa2dac3250985 0x8122dec40107ea 0x40a2e7c58303ba))) (q (q (w 0x40e18683070286 0x5e10380170401 0xd322eec1dd0401 0x17961ce8399028e) (w 0x7161bd85430389 0x175a2a1c37b0719 0x73c297434b8696 0x14be29e855d066e)) (q (w 0xc222ebc2d90505 0xe2c2f9c30700be 0xae01584228bf3 0x11ba211c32109a9) (w 0x170226ac37b0b7e 0x10e42ae81bb06ca 0xa1a21cc29d05ca 0x14fc1c445bf815e)))))) (q (q (q (q (q (w 0x11c1844247848e 0x96c1b1453f860e 0x137626e81c686c7 0x9fa302c25b05e1) (w 0x107c1ba460b813a 0xdd41fa844e8c1b 0x18460b1860f82fe 0x1742309c16302e1)) (q (w 0x15741364615854e 0xb040d985468c2f 0x177e2ef838e8c33 0x9da30dc25b05d5) (w 0x15c2047c08f03ae 0x183413f4571854e 0xdd430b84508c1b 0x187603b81708c2f))) (q (q (w 0x177230fc04b01a1 0x151405f45dd802e 0x1cc1d7454584fe 0x18862de81c0875f) (w 0xe3a311c1ef0b05 0xcc14246258366 0xf1429a46278506 0x7dc01882868c53)) (q (w 0xcf4187462b861a 0x58c0d9817e861f 0x183e1b3860e8c5b 0x104a317c1010619) (w 0x7dc317441382c6 0x18c622b83748c5f 0xbaa319c54f051d 0x118c0e3463585aa)))) (q (q (q (w 0x18de04e862c88c7 0x18ae0f7862b0205 0xa0a31cc3470a7d 0x6cc20d463b83f6) (w 0x18f612d82088837 0x82231fc3a50b19 0x16fa320c25b0096 0x93c1a5402d805a)) (q (w 0xd3a1a5c3a5041e 0x98c306413d827a 0x86c144820c8c1b 0x191612882148c87) (w 0xcb428e424b8496 0x59c0b8431d863a 0x604013827e82cf 0x116422783fd0a72))) (q (q (w 0x6ac229432d8142 0xdd420e80c48c8f 0x18c61ea8630883b 0x15b413e4649817e) (w 0x6cc1fc838e8adb 0xdec160838c8c97 0x153614e854c8c9b 0x193e184823903f1)) (q (w 0xd1c2fc46518ac2 0x194607f86508ca7 0x3322bfc57f02dd 0x8cc17940cd8096) (w 0x19562d283628467 0x195e1bd8469070d 0xbba32cc1df0409 0x2a42b4465b85aa))))) (q (q (q (q (w 0x14be152852e8cbb 0x6e102801b0b9d 0x135a2c3c58702ed 0x10cc165465f8652) (w 0x5ac0c043e187c2 0xf2403d416b813e 0xc9c27f407b875a 0x8cc17746618642)) (q (w 0x27c050807a8467 0xfbc1ba407b813a 0x58c2de81be87df 0x9405245bd8366) (w 0x882052c17f02fa 0xb141c6417d83de 0x183c1c743818702 0x198e20881e88c1f))) (q (q (w 0x3e20e1c1c308d1 0xb72332c3b907ba 0x5442bb4667851a 0x1cc2e941518492) (w 0x45c00a81128cd3 0x28e1d880a2802b 0x19ae15f82bd082d 0x161415380770bfd)) (q (w 0x6e41cf45ff8a7a 0x75c0468276873f 0x9dc00982028cdb 0x2740bf466f83ae) (w 0x10340f4467182c6 0x2bc0c8440d882e 0x23604680d48ce7 0x182a331c3bb0cc5)))) (q (q (q (w 0x9f233ac18106d2 0x97c1ae4677813e 0xd76049819084bf 0x160231dc6270c75) (w 0xd40fd45818292 0xf2e1e586708cf3 0xe4a33dc37b0709 0x6cc30c85490832)) (q (w 0x26230cc2c1013a 0x109a04cc46f0a7a 0x98c136467d81ee 0x151c2a484188cff) (w 0x10660d9809d051e 0x17da2a3c0eb02dd 0x2541f141c38386 0xb0c1a0838c812b))) (q (q (w 0x1cc0e684788587 0x3c02c83f287c7 0x17de12e82ec87e7 0xb941738295047d) (w 0x25c04d83ba85cb 0xb9e1bf8384812f 0x6fa0d3c37b034d 0x8433a415382a6)) (q (w 0xf921ddc09d0046 0x171233ac1b5035e 0x292085c1bf0216 0x8bc2a140038006) (w 0xfba052c2c704f6 0x60a340c29706fa 0xb2c0d9860f0606 0x8b41d886630866)))))))) (q (q (q (q (q (q (q (w 0x8e01180c28307 0x5da165c0730969 0xa5c20b430381da 0x27c12143b1854a) (w 0x28e02c80a28487 0xcb2219c22d07c1 0xb2c242460f82c6 0x1a0e1b3816e8597)) (q (w 0xe1a342c0df0599 0x12c20546878d06 0x120c03b84888d13 0x196413f406d80da) (w 0x164424e44838126 0x127406e84768913 0x11602280d481bb 0xe6201cc0390185))) (q (q (w 0x4940e343998472 0x3e609a80f88b23 0x9c209ac16b0486 0x12840df41cd839a) (w 0x5407a81128943 0x1a1604486848cb3 0x852327c64f0619 0x9142af468b856e)) (q (w 0x102422342458bc2 0x91614e8244888f 0x3d22afc0270cc5 0x45c095864f000a) (w 0xabc34540f5822a 0x3061dd80c08257 0x14ea0dac1b50941 0x157a1ddc1b3013a)))) (q (q (q (w 0x9fc2968181045a 0x4e408344a184c6 0x18742ac8388820f 0xf4c0e04139854e) (w 0x14ee0ce835e87a7 0xbac0b882bb0a91 0xf3c14985850a72 0x152605f85f507a2)) (q (w 0x3fc328802b01e9 0x27425b40f5832e 0xf6e1ed866a8abf 0x79e0f381e50b75) (w 0x1502187c1df061d 0xc2418380f703be 0x16ee1e281768a83 0x14b2211c3290845))) (q (q (w 0x107e04e8375083e 0x11e42f0c2fb02ed 0x17d618b852088f3 0xe441c681af0675) (w 0xe36192851c8677 0x34a327c1b3096d 0x10602086518156 0xbca335c1650aed)) (q (w 0x6f40b8468b81be 0x13a346c1630366 0x64c2cc40198032 0x16660cd8684809f) (w 0x120a09ac0010269 0xc7c24a44838196 0xca4259431f891a 0x1a3e19484868d0b))))) (q (q (q (q (w 0x1252348c3130a2d 0xc4c27e46938626 0xc842564695864e 0x13fc18c84fc8d2f) (w 0x1a6e04d827c8d33 0x13a209dc13b0245 0x5940b8469d86da 0xa04187856c8d3f)) (q (w 0x822187c5390a9e 0xf1430946a184ba 0x22351c37508b2 0x16440bb4085810a) (w 0x10d411784408b23 0x14c2117c2810ada 0x8bc2b6827d026e 0x12e419584b2826f))) (q (q (w 0x14e42a78136845f 0xb14133827c826f 0xeb41e4807c886b 0x9a61348676875b) (w 0x110610e82350429 0x151a1a2c3e70689 0x17c430941bd837a 0x4742f64531817e)) (q (w 0x6600c80548a8f 0x24202ac31d0d31 0x74c10a409180b6 0x15b60d6811a863b) (w 0x17da1eec40f07b9 0x1641d6440f81c2 0x1994077816e8bdb 0x1714121817f0142)))) (q (q (q (w 0x2860b183fd078a 0x44a077c0af0ad1 0x61c1ce45f78326 0xf7a0c3c2d506f2) (w 0xa741f7467785aa 0xec414c83ac8d33 0x177a14cc3b3082e 0xfac1e2854f08d2)) (q (w 0xdec0b181710d1a 0x98c2c781cc875b 0xd5e2238356839b 0xa0a1d8c32709f1) (w 0x15a2223c2d303d6 0x53c12445df816a 0xdec0e1414d829a 0xdbc07a41c38366))) (q (q (w 0xa1c023819081eb 0x92602d80b6808f 0xc5428380f50351 0xb2207ac27903fa) (w 0x1e400141a98aaa 0x1a6a001c16300d2 0xaac1dc8267058a 0x1bc039806b00c6)) (q (w 0xa5c1c342c9882a 0x15560b18620882b 0xc341838143069d 0x1a3616a82828287) (w 0xcd619a80ed0d05 0x189a34dc36707dd 0xb3c31346a585a6 0x1a9e1b2827e8c4f)))))) (q (q (q (q (q (w 0x8cc17982d10c89 0x1492119c3a305de 0x7b42ee431b8636 0x191629e86868a4b) (w 0x5d41b38369053d 0x161432241758786 0x4d41ed8268853f 0x9a615082e8826b)) (q (w 0x2742e185f10185 0xc1c11d82828787 0xae415882148477 0xf6e16782848573) (w 0x10322f8c12708c5 0x58c2bf440d845a 0x26c01c815a8aff 0xf9408d83b907d2))) (q (q (w 0xe60e381c10262 0x46e12783a705d5 0x165422c83c50bc1 0x56e039852706ea) (w 0x93e0b1806b0ba5 0xa641478231071d 0x3c03380250a9e 0x174c31082a90802)) (q (w 0x16b42e881c10ace 0x6cc127837b02c6 0xa661d28360849f 0x61e1d181870855) (w 0x1492154c2c10c0d 0xc1c0a1820f046a 0x7160d981c486c3 0x19621dcc2570429)))) (q (q (q (w 0x18c4061411d823a 0x7d60fa823a87cb 0x9dc10e81ff03b5 0x7fe1bd83ee83b7) (w 0xa6a10ec5290aed 0x7dc14341cb8396 0x2c6058819083ef 0x822028c14500a1)) (q (w 0x51c1a741458026 0x8ee2478568828f 0x224246429b83ae 0xffa1a7c4db0946) (w 0xe1c16386750436 0xe042a1838f070a 0xfac1e2854f08d2 0x4b409d438186f6))) (q (q (w 0x2c0b9412d834a 0xc3209dc5fb00de 0xa2421f41738066 0xe3c09983530462) (w 0x116420481bf0722 0xe1410d844f0a9e 0x114429e843706f6 0x74c1298208834b)) (q (w 0x4c410c85768723 0xf340e381c10712 0xf7407c421989ba 0x1ac06243cd83d2) (w 0x5fc07c818087bb 0x9c62c3827081f3 0x5421e6c0270799 0xc4c260414d829a))))) (q (q (q (q (w 0x1e4307818282a3 0xa24221844900d2 0x14b40e4859504da 0x65404984830c1a) (w 0x98c17082cd019a 0x157422c83fd03fa 0x113c2a7853908a2 0x1a6211859906ea)) (q (w 0x72410281f308b9 0x1fc04385950012 0x108c025806900c2 0x3340e4848280d3) (w 0xa9c030826d059a 0x11442ae8263030a 0x108c1ba844f0a72 0x12d2034c0690d2e))) (q (q (w 0x24c30f807f8336 0x72410281df04fe 0x614153806104da 0x11442ae82630bfe) (w 0x12c1ba844f0a72 0x37c34b40878846 0x1652034c069010e 0x162c039817705f6)) (q (w 0x1a41ba8459078a 0x2740278448810f 0x1924027c45d0126 0x1a42c580870886) (w 0x8c33140cd8846 0x8b4066807100ca 0xbfc027860d0a5a 0x7f42c5845d0886)))) (q (q (q (w 0x113c29c845907ae 0x21c211806906ea 0x13e168863e8047 0xa9c170848905d9) (w 0x9ec13682bb0526 0x1a2432081df0392 0x1574011825b04c6 0xdd4227853908a2)) (q (w 0xe1419c867480cb 0x114429e81a500d3 0x98c05283ff06f6 0x153c29c815105fe) (w 0x11442978681089e 0x191c1cd407186ea 0xd1c1d282990292 0x1c424d408784b6))) (q (q (w 0x1940118151010e 0x157c29640658d0a 0x16341cd82bb0372 0x1940118347074a) (w 0x5441ba844f0a72 0x182a043c071098e 0xb8427a841f0866 0x113c29c806504c6)) (q (w 0x1144038852f0d02 0x3c42fb40a586ea 0x57c07f815b09ca 0x8c1b9865f014a) (w 0x21c038806502a2 0xd1c1d2812e80cb 0x96c0a8808700ca 0xe1a011c44d0046))))))) (q (q (q (q (q (q (w 0xe7a032c37d0512 0x1c608f8121069a 0x9f2043c19906bd 0x29604e860b081a) (w 0x112066c3010941 0xcf4312404581c6 0x88c31e40e38612 0x48615a808e823f)) (q (w 0x42e1fe84090215 0xc041e681cb0269 0x27c0b582430c1a 0x8fc134409f84c6) (w 0xb9415f82bd041a 0x4d61d2861a825f 0x9da0adc1690c41 0xa7433f416983b2))) (q (q (w 0x60e10c82e882d7 0x17920c2c1b1076d 0x1a9410a419b8426 0x42c2e141cb8c4e) (w 0xa6c102410b878a 0x5a6159816883b3 0xaa20fbc0ad03ed 0x35c2bc4219853a)) (q (w 0xbf41c440d785b2 0x114430b853d053e 0xa7434c837506ca 0x8b615385a08447) (w 0x1a6a11fc2b30ae9 0xf72121c5510546 0x15f412142698c62 0x5140b4424386ea)))) (q (q (q (w 0x5a0a2c1d704a2 0xa34179416983de 0x8c252426d85e2 0xb3c30d427d894e) (w 0x1444011850684ff 0x4a609481768533 0xa6e1c2855902ed 0x71a14fc4290a85)) (q (w 0x10e425842b586ae 0x1cc1bd829a857b 0xe1214dc4f70a02 0x15641c242cd86ce) (w 0xde41cb814685a3 0x6342b083090472 0x13da0a3c0ff032e 0x51c25b423981ea))) (q (q (w 0x96612c82f2828f 0x12ca172c16d033d 0x5c20a3c325028e 0x51c26142cd859a) (w 0xe540f78360828f 0x7bc29f828306f2 0x15cc02b42ed86da 0x8e4281405780e6)) (q (w 0xbce1af81468473 0x2da17dc05708ed 0x6642cf825b02d2 0x14003814705e6) (w 0x47e12d811e816f 0x32408f832b09cd 0x40c1bc85b70196 0x51c1d380b706de))))) (q (q (q (q (w 0x12ca05bc109000a 0xd7c05b80c9832e 0x14ec05a40cb828e 0x51c05b80cb0996) (w 0xd7a05bc005000e 0x32e32984d7032e 0x47e0a38653098d 0x4ac25d806d0781)) (q (w 0xdbc1758293096a 0x7e412d8199074e 0x2f4242412b8066 0xe14036846907ae) (w 0x3841b183310976 0x82401b804d00a6 0xb7c108826d03ba 0x24c0fc825b0256))) (q (q (w 0x6641d3836f0716 0x9bc1bd8033032e 0xc3418480330692 0x51c08f80b706da) (w 0x51c25b835f0312 0xd7c25f4033897e 0x194c2f5404d828e 0xcf412f4053828e)) (q (w 0xcc419c838108f6 0x3ac14d817700ae 0x1184029838b0656 0xdb411c80730966) (w 0x12fc1d3836f096a 0x14e0268197028e 0x11a41c283310ca9 0xdec2c283c50806)))) (q (q (q (w 0x12d403984ba80db 0x5dc07584b2816f 0xdb425a806d016e 0x17ba05bc147074e) (w 0x7241f8820907aa 0x1cc131827102ee 0x32c286851501d6 0x14c12d8653016e)) (q (w 0x12fc1b784b506da 0x14e0268197028e 0xcc0298569045d 0x121a019c04d032e) (w 0x12fc04381970656 0x5da029c04d028e 0x14c246806d0596 0x12ec07586530936))) (q (q (w 0xdb40438033090e 0x12fc1d3836f096a 0x12dc0268197028e 0x1361b7819e8067) (w 0xde40cc85e90975 0xdb425b836f096a 0x2bc02340538066 0x12f425b81990066)) (q (w 0x11c2e38032808f 0xdb407a40478baa 0xcc02384b70bce 0x1e40518136810f) (w 0xe1c1e081e308be 0xdb425d829d0b92 0x51c1a882ff010e 0xcc1bd80470582)))))) (q (q (q (q (q (w 0x14aa023c5cb0972 0x12f203cc1c108d6 0xe1c22f854f0c9a 0x12ec19e837b053a) (w 0xcc29f823b06da 0x1822043c4b7008e 0x21c0b4801703be 0xd641b680470976)) (q (w 0x14c0a380330a7e 0x11e2f384ba8067 0x131a043c5e70171 0x51c02983a10066) (w 0x1cc0e685cc8067 0xf5406080a480a7 0xa9414b83f50a72 0x14d42f183eb07e2))) (q (q (w 0x28e131809d00e6 0x4941f3812f0071 0x1594200816f038e 0xfec1fa858507aa) (w 0x296037806307ee 0xf9c1c28643070d 0xafc29e85390d4e 0x14cc1e883cf024a)) (q (w 0x9c06183c30aa6 0x2940c086650042 0x2741e581b1035a 0x424037806302c6) (w 0x274298803305fe 0x6b40ad40218066 0x2963018484804f 0x2de05283a10985)))) (q (q (q (w 0x8141858441040d 0x3dc2a780e2817b 0xdec21b85a708be 0x6741af84c28183) (w 0x11bc0da80a08197 0x58c209836b0806 0x2860d9837b04c6 0xbdc17a82d10b85)) (q (w 0x286263837b0142 0x32e25f80cb0909 0xde41d180c1098d 0x292060c03302c6) (w 0x42417f80a10746 0x28625a80330baa 0x564030804508f9 0x131c0d981c3075a))) (q (q (w 0x12440ce86030746 0x32c25f80a10066 0x372022c36f096a 0xccc25c8355048e) (w 0x4341e08061048a 0x2dc131829d02c6 0x12d417080330756 0x12f40ce837906de)) (q (w 0x19f2030c0450baa 0x77c23a830d07fa 0x194c26385c90c9a 0x12d419e84bd00c2) (w 0x1754019836f0a7e 0x940014045808a 0x11602284848007 0x24c1c983f90c59))))) (q (q (q (q (w 0x6cc14182870576 0x28614e85d480c3 0x18b2052c0f70b59 0x10dc23483fd0006) (w 0x11b2001c1b30bb6 0x5408a814901d2 0x17c0548009007e 0x17e41ca8283050a)) (q (w 0xde40198163098e 0x47202fc62f033a 0x2de16b813d060a 0x18941a98231087d) (w 0x11d41c281bf036a 0xfd41fe853d0802 0x3dc213847107ee 0xa9414b80b70612))) (q (q (w 0x50c1d580c106f6 0xde425a816305fe 0x2de01981b30716 0x17c0b180a50611) (w 0xf140b740a58066 0xa1415d839308ea 0x5407480090152 0xd6c03083050226)) (q (w 0x6cc05b80a5067a 0xde431781f500be 0x12d40b18485033a 0x1142ea803306de) (w 0x5ec0268378802b 0x124c00a83a70066 0x11600a84870b72 0x13601981b3098d)))) (q (q (q (w 0x194c02fc5b50965 0x13600a804d014b 0x54269865301f5 0x134c0ab81c2816f) (w 0x2dc2638033002a 0x10fc0a581bc8183 0xe3c144821b0462 0x11d421b8385051e)) (q (w 0x58c065c10b08d2 0x13417f836f096a 0xdec019801509a6 0x2de06080b7098e) (w 0x3060b1837b0195 0xd1421f828b0345 0x29426340cb8462 0xcc02680150182))) (q (q (w 0x172c00a84b305fe 0x3761998592814b 0x38e02680a506f6 0x5c40a7802507e5) (w 0x54c2e2817f02de 0x10241fe83c5037e 0x4e424f40f582c6 0xdb411984cf01be)) (q (w 0xe241498323099a 0x3741bf80f508d2 0xdbc25a81630666 0x38c26383250066) (w 0x2dc00a804d014a 0xdc425a4045808a 0x29606084b2809b 0xcc0d98639098d))))))))) (q (q (q (q (q (q (q (q (w 0x5402f4045808a 0x131a05bc65300bf 0xdbc25a80b7014a 0xd44019801505fe) (w 0x82200ac05f008a 0x92c00b404584aa 0x7cc0158204802f 0xa401880bc8057)) (q (w 0x17e07082588063 0x29627d83230a31 0x2de28280a30a1d 0x131c2f386190a05) (w 0x2f62e580150066 0x5401085e70a05 0xcc17f80b70b96 0x1772010c5cb002a))) (q (q (w 0xaa060c30706b2 0x982002c00503ba 0x43c02483790182 0xc1c2ee8235061a) (w 0x5ec1b680050206 0x177c010402b8066 0x40c01585cf000e 0x5405d803302f6)) (q (w 0x161b6800503fa 0x1502010c1fd0041 0x143c282809d04c6 0xcc2e581630a7e) (w 0xebc282402b802a 0x194c30040c18a1e 0xcf401080bd099e 0x304015c5e70056)))) (q (q (q (w 0x542e581df03de 0x161b680050066 0xb7205ec395098d 0x7bc17682830ca6) (w 0x844107836d0042 0x43c31140c1800a 0xdb401080dd8ac6 0x18b2010c0c1000a)) (q (w 0x112060c37b0c96 0xcd42bb40458092 0xdf412085850a7a 0x16cc2ec82b50806) (w 0x194c28c833302b2 0x172c01980c1098e 0x6cc19e85f281c3 0x188401381b101c2))) (q (q (w 0x2dc0e9804508fe 0x7f42e5816305fe 0x143c04e8005042e 0x8601980150042) (w 0xcf414180610179 0x7bc06e84c906f2 0x142e580330042 0x18ac1b680b6800b)) (q (w 0x54019817b05fe 0xac00281fd0b96 0xcc0bd836d0c56 0x1600a80050b96) (w 0xcc17f80a30975 0x12f42e581fd002a 0xd7c0a1402186da 0xc340fa868d021e))))) (q (q (q (q (w 0x5c1b685cf0c56 0x5ec01081ef02fa 0x52002c0050066 0x862ea85cb0bce) (w 0x6d426880cb0c49 0x1552013c28f054a 0x116049802b8366 0xf8c2374061850a)) (q (w 0xaec25d84b90ade 0x54019837b00c2 0x13da05bc0050b96 0xe740d586690bfa) (w 0x131c1d182d50ca6 0xcc2e58163016e 0x2de1b68005002a 0x9a052c0050149))) (q (q (w 0xf04201846f08d2 0x14d41f183eb078a 0xd441b6850500e6 0x131c1bd81b3014a) (w 0x54019816305fe 0x9e2e5800509f6 0x13ec19186530a31 0x8405b8027000a)) (q (w 0x1425c4021897a 0x86c21b40278646 0x4cc29e843f070a 0x3041fb82c5058e) (w 0x2742de86370832 0xcc2e582ff06f6 0x842638015004e 0x142205bc653014b)))) (q (q (q (w 0x8405b836d00a6 0x172c0138033002a 0x5432984fe802b 0x160028027014a) (w 0xb5414183990c75 0x8604c81a6802b 0x1426183110981 0xce0d68184804f)) (q (w 0x105a029c2b700bd 0x1d419683b3066e 0xe241b2837d00ce 0xf140b183ef0c26) (w 0x17e228853d08b2 0x17c1f7822701b5 0xe0a033c44f0a72 0x60203ac53d05f2))) (q (q (w 0x4403a8367019a 0x5ac2a6809f0c1a 0x157422c83fd053a 0xdd4227853908a2) (w 0x5e0be80168023 0x87203ac2d30235 0x71c1b481650262 0x5c42c882950382)) (q (w 0x16141df8539080e 0x2661e883cf07aa 0xefa044c0890969 0x2661e880990542) (w 0x4c42c8866b02e1 0x170204fc1c1038e 0x1642052c37d052a 0x49434140b780d6)))))) (q (q (q (q (q (w 0x2f62f881c7070a 0x12d2056c0ad0ad1 0x5e425a40c181e2 0x20604084b48197) (w 0x12d2045c08b0969 0x64c25a40cd81e6 0x3760b681a081b7 0x242070c4210969)) (q (w 0x8c40d4409182da 0x38e1bd838f0a56 0x17e151805f06e9 0x17c15f806705c5) (w 0xa8c1ba84570aca 0x19e1b684c480bf 0x1814125817d0335 0x802078c2d505e2))) (q (q (w 0x23c04240f383e2 0x3d61d2855a810b 0x92a07bc2d50269 0x131207dc66f0442) (w 0x8f40f7836d02a2 0x13840a280088207 0xea4177410d8206 0x96c12e807101ca)) (q (w 0xa4400980d90412 0x75c10a8277059e 0x111c1b681210cda 0x1384004810d0206) (w 0x5f410a40138206 0x4e223810d0026 0x13bc07b802b0a41 0x24c22e801302fa)))) (q (q (q (w 0xdb428f8285009a 0x111c10a817d059e 0x80c014800880e3 0x15a40f780fb00b6) (w 0x9440e9823f0982 0xc4c291402980e2 0x1c61b680290622 0x36633680830011)) (q (w 0xfaa014c3130051 0x12bc0b185510c66 0x126429384f3010a 0x1341b680130052) (w 0x3cc06c807101ee 0xa611f825103a6 0xaec142805b0169 0x8fc07980d90052))) (q (q (w 0xa6009825103a6 0x1c61ed85b1050d 0xa400981cb016a 0xa402d80708027) (w 0x72c00440138026 0x4c041866d0052 0x1c60eb80088027 0xa400981cb04ee)) (q (w 0xa1402e82908027 0x111c0098215059e 0x16c40ea40138052 0x4c15982ad042a) (w 0xa60d283748027 0x15da02ec27d095d 0xc1e040838456 0x22406a4003853a))))) (q (q (q (q (w 0x157c20284ea8113 0x49c26c8082816b 0x6d423182a1052a 0x10241bd8437070a) (w 0x1594227854f08b2 0x7ea041c37508ae 0x1410982210c4e 0x1714012854a81b3)) (q (w 0x8542d88536804b 0x42079c2b7055e 0x14e403d852d057e 0x11442ae854d089e) (w 0x8b430e401186ea 0x163c139836906ca 0x6c42b6407b8aae 0x16407c854b07b2))) (q (q (w 0x1a4a000c1630002 0xa60d5802905fe 0x1a3a02cc37d0829 0xa424d869308ce) (w 0x692014c321092e 0x13aa07bc3750366 0x3e627684e90046 0x60a03dc07700f5)) (q (w 0x114429e84590812 0x12ca07dc4570aca 0xc9c25141038232 0xee01d84b2821b) (w 0x22087c1150965 0x6b404a41158cba 0x16040a040958362 0x160c10a41198736)))) (q (q (q (w 0x2dc09881668237 0x7c20483c50382 0x1074324846308b2 0x17b200fc06b06ea) (w 0x963088025001e 0x14205bc3a50c69 0xb6c1ef402f805e 0x4761bd81b480a3)) (q (w 0xde408fc19d0965 0x49e0af84b28243 0x12ca060c0c10965 0x574259412b82c2) (w 0x12602484b28263 0x12ca025c04b0965 0xf4259403f807e 0x33606684b2807b))) (q (q (w 0x12ca099c1950965 0x40425940db81b6 0x3fe07f84b28203 0x12ca021c0430965) (w 0x1fc25940fd81fa 0x44e08984b280ff 0x12ca088c1110965 0x4240824117822e)) (q (w 0x42608482e4820b 0xd7a09ac0ff0619 0xf1c0414137823e 0x19407d408386ea) (w 0xba411484510a7a 0x22032c4570aca 0x2c6099803f0162 0x35415c812b01cd))))))) (q (q (q (q (q (q (w 0x4cc33681170c7a 0x12c08740d583ae 0x96c27140e78266 0x4e6099867281f7) (w 0x107422c800b0b75 0x7e0358375003e 0x1ae09381310245 0x81a091c0ff022d)) (q (w 0xaec03041278096 0xc3a030c5cb051e 0x16a2098c0ff06ba 0x2bc06980cf005a) (w 0x16c13b402d8686 0x10c10a8009051a 0x814129824d007a 0xae4047405b8402))) (q (q (w 0x175c15880d6811f 0x46a069c225011e 0x7bc028c0510bae 0xcbc18c804b0a2e) (w 0x46e07f813881af 0x4f6068857b0b55 0x4820a0c3150a2d 0x7bc0ec41438742)) (q (w 0xa0c18e805a828b 0x16e11285d7050e 0x19e2046c08d0ca1 0x55409c85bf046e) (w 0x3340654139800a 0x3fc05841478116 0x41609f81048163 0x4fe27d80050281)))) (q (q (q (w 0x41e0818107021d 0x6420a5c0ff0889 0x4b4089415381fe 0xfc0044113831a) (w 0x2cc0c8403b8076 0x1142059c0db01fa 0x3f622c83c508f2 0x15942d1829d00c9)) (q (w 0x56625f837508ae 0x37c02581330081 0xe94079861a8083 0x37c04440f385aa) (w 0x56e025807f0113 0x4460c5812d0221 0xd60878035020d 0x1460f7804b00a1))) (q (q (w 0x19dc083c3210a25 0x4b601181510cc2 0x6dc01d806b0245 0x4cc0c8818d014e) (w 0x4b40ac403b81fe 0x1164204811880d7 0xd2c10a8375074a 0x5440358347009e)) (q (w 0xcc1e4406b82b2 0x11641fe807d004a 0xb9a007c00f06ea 0x2f40a783e70666) (w 0xf142048463025e 0x1594228853d08b2 0x3a012c37508ae 0x3e07680018002))))) (q (q (q (q (w 0x192019c06b0975 0x115c2b285af0546 0x15e42c485b080cb 0x1ae112808f01a6) (w 0x15fc03280010c25 0x622c83c507fa 0x1ac12183130955 0x23e1ef844c80fb)) (q (w 0x15fc23181250001 0x542000c48b06ea 0x4d4000408f811e 0xbfc330805103de) (w 0x6019826b08ba 0x12e4028c04b0721 0xb6c16c82150066 0x1a4a053c327011e))) (q (q (w 0x74c129820103de 0xcc00080a7091a 0x23c16d82d9042a 0xcc0268329064e) (w 0x76c04280908003 0x8040188043043e 0x74c0f78569040a 0x94c03e82008063)) (q (w 0x11340e9803108ba 0xb6c16c82150066 0xca400080bb011e 0x12a2000c033009a) (w 0xe44035803704d2 0x13ec028805b0926 0x85416a83270002 0xcc04782db05b2)))) (q (q (q (w 0x1a4406b803080b7 0xb6410a805b0a32 0xc9c00084fb05b6 0xca4019808f05aa) (w 0x152000c033009a 0x88c25d40318236 0x16e00284c080ab 0xf542c28407013d)) (q (w 0x1614181406b87a2 0x13a4064837880fb 0x23e05084c4810b 0xb605781990059) (w 0x2461d3827f01b1 0x1d41d3868b0772 0x130c01084c0813f 0xe8c32d40218576))) (q (q (w 0x23e04784be8143 0x47c09c804b0279 0x11409e40a7815e 0x50c28d813f0096) (w 0x11605384ed023e 0x14c07582fb0909 0x1d41d38091042a 0x103c24040538526)) (q (w 0x125c195805709fe 0x8402bc0eb064a 0xb5402b4021800a 0x14c010838d0636) (w 0x23c2ea80050526 0x55c0e284b68043 0xb400284c10986 0xb6149809f01be)))))) (q (q (q (q (q (w 0x37c01680a1098d 0x8604782930042 0x131c1bd864f09bd 0x95c05b82eb0576) (w 0x2441bc82150192 0x840138075074e 0x1272010c293011e 0x131401085d5054e)) (q (w 0xb601f859a8043 0x54a00bc1ef002d 0x7ac09340538266 0x178c2824057849a) (w 0x6cc085865680eb 0x24602486a0811f 0x141a013c0270989 0xc54002809f8bce))) (q (q (w 0x2842f384f68143 0x50427d40a186da 0xe9c0308084814f 0x153c2f180618a0a) (w 0x13d2042c43708be 0x9d406484250c52 0xe9c039843d06f2 0xdb4042851b0a1a)) (q (w 0xc5424a40858142 0x216042848d000a 0x8403385e30975 0x140108085063e) (w 0x1312042c027098a 0x1400a40a18142 0x28400280a70742 0x12142628027010a)))) (q (q (q (w 0x11e1b68046802b 0x178c28684d500c1 0x12fa030c04706da 0x1cc1da40858026) (w 0x17d41d3806d0976 0x184023808500ea 0x9c00a80050042 0x1312030c485098a)) (q (w 0x640484047808e 0xbc2a380490256 0x10ac1ce80e50212 0x96c16a80f1030e) (w 0x8941d0837901e6 0xbe02384be8033 0x9c00a80610032 0x12da00ac485098a))) (q (q (w 0x131c00cc4bb0006 0x2ec13c836d0272 0x93c27640478b3e 0x146c02281390952) (w 0x11e2cf8047026e 0x50c002832b09f9 0xc5c0a14049808e 0x1432023c049008e)) (q (w 0x5ec05d82790032 0x12400184c68093 0xe1b680bb04f2 0xdb405d82790031) (w 0xddc19f81548033 0x117c2a78019015e 0xaf200cc121086e 0x55406882bb0b56))))) (q (q (q (q (w 0x6427a80af09c2 0x47c1b680030976 0x64200cc0470096 0xde42bd8377020a) (w 0x12600280af0332 0x12da030c08f098d 0x11c00c80490006 0x3b415d833a8007)) (q (w 0x5d413281cf02aa 0x1dc0dd827509da 0x12a42a7856b049e 0x10dc022845f08ca) (w 0x146c28b850506f6 0xc002813706da 0x13ba00cc0610007 0xc0248019062e))) (q (q (w 0x1302001c047000a 0x540018143062e 0x842628005004e 0x5604c80be8007) (w 0x79429c83e10a59 0x6629a83af07d6 0xf4c1e8807d0ce9 0x9c2010c073018a)) (q (w 0x2fc04b800b001a 0x98c039802100d6 0x178c152820d07fe 0x3609981308017) (w 0x12f2010c2a700f5 0xf400440458006 0x274015403d8086 0x11e11c84e88057)))) (q (q (q (w 0x1312024c09f0a2d 0x19c25d406180b6 0xa9404e801880d7 0xac00cc5e3052e) (w 0x179c13584ed0092 0x1b62628005008a 0x1ac02283bb096d 0x73400c80a280ef)) (q (w 0x179c039853507e2 0x78405a85448033 0x13bc03982630006 0x11403580050032) (w 0x152203dc4c500ee 0x1ec273825b0abe 0x1b40398263004e 0x1dc022806b0032))) (q (q (w 0x7040c780be8033 0xba03bc40307a2 0x6401380c906be 0xac34e4019898a) (w 0x9c00c83a700da 0x1b405c84c5008a 0x131400c83a70742 0xf8c03b402b804e)) (q (w 0x7f4033804700e6 0xac064817b0006 0xdb4024402f898a 0xb0c0a64005800a) (w 0xef42048473038e 0x79c1f68281085a 0xdec00a806f00c6 0x6bc15482a1014a)))))))) (q (q (q (q (q (q (w 0x1e40c782c100f2 0x11406483510582 0xe9c015802f000a 0x5626280270032) (w 0xb1c1a081e5053d 0x1d413182970016 0x1400a836d0a0a 0x9c2628019074e)) (q (w 0x21c28d4005808a 0x641d08005074e 0x16a002c4c5004e 0x1314002800b862e) (w 0x86425f4005890a 0x131c00184bd00d6 0x131400280270286 0x182001c4c50016))) (q (q (w 0x140018137062e 0x7c001c027098a 0x2e1938002800b 0x56275800109e9) (w 0x6629080010a21 0x7e25e8001098d 0x9e28780010a35 0x138a015c1290599)) (q (w 0x123a017c17d0496 0x10e2b481450086 0x1402022c0830005 0x30a023c4f90002) (w 0xdc0e0813b012a 0x494081840907ae 0x118c07484590292 0x5ec2bf837501ba)))) (q (q (q (w 0x1432024c00306e6 0x41a021c0010086 0x5402185150296 0x6402385e70092) (w 0x5602280030016 0xe2021c0330a19 0x4ec0d68063004a 0x2f40e083d70d46)) (q (w 0x10241e284510a7a 0xe6001837508b2 0x94023c14b0985 0xe426084c7096e) (w 0xc4c0018045002a 0xf1401540158006 0x96228853d08b2 0x7a2015c0130975))) (q (q (w 0x99c21a827b0136 0xa01cc20b058a 0xb2403440458642 0xdec2278539034a) (w 0x114429e867b0436 0x12600181ff06ea 0x104421880390555 0x12434f802507ce)) (q (w 0x47429c83c50046 0x1164204844f0a9e 0x114429e867b0436 0x1400181ff06ea) (w 0x11c2634005897e 0x3d2012c4b70982 0x131c26186710356 0x11641fe80250982))))) (q (q (q (q (w 0x1425f800306ea 0x160058015008a 0x1417f81510005 0x12e401584bc800b) (w 0x1cc002800b004b 0xdd2015c015097e 0x14012800301fa 0x5425f802b0016)) (q (w 0x2e1948002800b 0x1c2002c485000a 0x5601e863d0876 0x2ac063859701a9) (w 0x3bc04681910a26 0x3fc09981fd0096 0xc08d83b0804b 0x14012802b800a))) (q (q (w 0x14440098694804b 0x9600180250a2e 0x144c055801d0c79 0x3bc0738191097e) (w 0x4cc07f802b0096 0x724010401d800a 0x104025863d0956 0x145c28386950a3a)) (q (w 0x140018025003a 0x3dc28a401d808a 0x167410a804f0043 0xc25f84eb0816) (w 0x7f4028804b003a 0x199c3364025800a 0xf7c07d8057022a 0x12c0018001015a)))) (q (q (q (w 0x13aa012c025000a 0x8600180330042 0x3ec01380f709d9 0x94002804b0042) (w 0x1462010c01d0006 0x12c0108513005e 0x3dc22a4021800a 0x7400180010896)) (q (w 0x600180210762 0x13bc010c0f70005 0x7400180010032 0x12c07d4001808a) (w 0x1405580528033 0x113400a8007096e 0x12ec26184bf0006 0xc00084bf0046))) (q (q (w 0x131a003c0450042 0x131a00ac0050076 0x1440f68215009e 0x8c021804b0816) (w 0xc2268003000a 0x130c00084bf000e 0x4040b94001808a 0x600084c0800f)) (q (w 0x4cc05780b101a1 0x12f40fb842f096e 0x1984001401d800a 0x115200ac4b7002a) (w 0x1400a82c1001a 0xbfc0008375089e 0x45a006c003003a 0x12dc09980ff0b4a)))))) (q (q (q (q (q (w 0xc1ba84590812 0x3600680050096 0x15fc02f800f0c25 0xf141fe80050176) (w 0xc000837508b2 0x7c006826b05fe 0x106c00140058006 0x402a8005001a)) (q (w 0xc0a8800305fe 0xe02680018016 0x32a002c0010b95 0x4040400b8002) (w 0x3e000808a801b 0xd3a00ac00101c1 0x403f401d8002 0x4600080108043))) (q (q (w 0x36a012c0010199 0x406040278002 0xbe00081468057 0x22201cc00102b5) (w 0x4059403b8002 0xf6021850a8003 0x10601980230a35 0x37c01d802d019d)) (q (w 0xee00184ba805b 0x3400785790035 0x2200dc04b01a2 0x12c068800d001e) (w 0x60008027015e 0x12fa006c11b0d2a 0x22007c4c50106 0x140074009804a)))) (q (q (q (w 0x10e01280aa801f 0x7c401a80a90011 0x96c093804b0036 0x2600c80210026) (w 0x185400e802d0219 0x5ec004845b064e 0x1152009c00f0042 0x3c009800d0012)) (q (w 0x15c402e40098006 0x3c0d983b10072 0x642006c50306e6 0xa6407f80e70086) (w 0x3407c83130762 0xc00782e10012 0xe433040098042 0x3c2848615095a))) (q (q (w 0x13c40008030801b 0xc0048513001a 0x1312000c4850652 0x38a000c001000a) (w 0x14f4297854f00b2 0xb841ba8451089e 0x2601d81b3001e 0x12dc0a880170475)) (q (w 0x362268009001e 0x114c01b81490245 0x6ac0c8809307ca 0x4e01380ff031a) (w 0x418983290a22 0x1314006800909d6 0x8c01d4001800a 0x142628001001e))))) (q (q (q (w 0x2601281108003 0x1426283210001 0x3600180328003 0x7a007c3130989) (w 0xc01e40178002 0x74400840198002 0xdd414e80650c2e 0x9ac1318041064e)) (q (w 0x13d400b80190002 0x46262800d0002 0x36000800d0a41 0x2ac01f8009005d) (w 0x3fc0c8818d0052 0x52004c027001a 0x9c012810f0226 0x4c006401581fe))) (q (q (w 0x26008800f0012 0x2ac01f8111005d 0x54247400d804e 0x9c28f80ff0322) (w 0x2c00382488027 0x6e4015800d0026 0x3fc0c8818d0a4e 0x2400880270a3e)) (q (w 0xac0898001001e 0x147c07f818d0372 0x4401380090a4e 0x1e0028001001e) (w 0x400383290a4d 0x401984c48003 0x50006 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2751072 : (runProg 5 (evenMask 217) (s2751072,get4 s2751072 0) p2751072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h30 h32 h44 h52 h58 h59 h62 h64 h79 h108 h114 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1865 u108 108) u116 116),Z3614,(R u1 Z9 1)⟩,⟨Z488,(R (R Z2195 u44 44) u59 59),Z3914,Z488⟩,⟨Z972,(R u52 Z2604 52),Z4113,Z972⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z3117 57),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1934 101),Z3710,(R u1 Z91 1)⟩,⟨Z532,(R u62 Z2343 62),Z3944,Z532⟩,⟨(R u85 Z1066 85),(R u52 (R u50 Z2658 50) 52),Z4153,(R u85 Z1066 85)⟩,⟨(R Z1443 u96 96),Z3295,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨Z182,Z2021,Z3821,Z182⟩,⟨(R (R Z589 u28 28) u44 44),Z2388,(R (R Z3974 u15 15) u79 79),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1167 85),Z2823,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z3333,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z459,Z2061,Z3874,Z459⟩,⟨Z818,Z2435,Z4041,Z818⟩,⟨Z1227,(R Z2910 u116 116),Z1227,Z1227⟩,⟨Z1773,Z3519,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1870 u108 108) u116 116),Z3619,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z497,(R u37 Z2278 37),Z3923,Z497⟩,⟨Z989,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4120,Z989⟩,⟨Z1375,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1960 37),Z3719,(R u65 Z116 65)⟩,⟨Z542,(R u62 Z2349 62),Z3952,Z542⟩,⟨(R u21 Z1083 21),(R u52 (R u50 Z2662 50) 52),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z3312 u96 96) u126 126),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨Z186,Z2034,Z3835,Z186⟩,⟨Z597,(R Z2404 u15 15),Z4017,Z597⟩,⟨Z1182,Z2838,Z1182,Z1182⟩,⟨Z1712,Z3412,Z1712,Z1712⟩⟩,⟨⟨Z469,(R u57 Z2080 57),Z3879,Z469⟩,⟨Z883,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4054,Z883⟩,⟨(R u57 Z1248 57),(R u57 Z2928 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1788 u33 33),Z3546,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1891 101),Z3651,(R u1 Z44 1)⟩,⟨Z506,(R (R Z2325 u105 105) u125 125),Z3930,Z506⟩,⟨Z1036,(R u52 (R u50 Z2648 50) 52),Z4126,Z1036⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z3234 u59 59) u64 64),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1972 37),Z3749,(R u65 Z128 65)⟩,⟨Z554,Z2362,Z3960,Z554⟩,⟨(R u21 Z1131 21),Z2753,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u32 Z1558 32),Z3319,(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2048,Z3859,(R (R Z352 u69 69) u79 79)⟩,⟨(R Z615 u108 108),Z2411,Z4024,(R Z615 u108 108)⟩,⟨(R u32 Z1196 32),Z2859,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u50 Z1732 50),Z3433,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨Z474,(R (R Z2141 u44 44) u58 58),Z3883,Z474⟩,⟨Z920,(R Z2486 u108 108),Z4061,Z920⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u122 (R u121 Z2982 121) 122),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1800,Z3569,Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1908 37),Z3668,(R u65 Z68 65)⟩,⟨Z520,(R u62 Z2339 62),Z3937,Z520⟩,⟨(R Z1041 u116 116),(R u52 Z2652 52),Z4137,(R Z1041 u116 116)⟩,⟨Z1430,(R (R Z3258 u123 123) u125 125),Z1430,Z1430⟩⟩,⟨⟨Z146,(R u101 Z1996 101),Z3759,Z146⟩,⟨(R Z563 u79 79),Z2373,(R (R Z3969 u15 15) u79 79),(R Z563 u79 79)⟩,⟨(R u85 Z1156 85),(R u62 (R u50 Z2771 50) 62),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1597,Z3325,Z1597,Z1597⟩⟩,⟨⟨(R u1 Z408 1),Z2052,Z3864,(R u1 Z408 1)⟩,⟨(R (R Z665 u69 69) u79 79),Z2420,Z4034,(R (R Z665 u69 69) u79 79)⟩,⟨(R u32 Z1202 32),Z2893,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1756,Z3500,Z1756,Z1756⟩⟩,⟨⟨Z479,Z2170,Z3902,Z479⟩,⟨(R Z959 u17 17),(R u52 (R u50 Z2553 50) 52),Z4104,(R Z959 u17 17)⟩,⟨(R Z1335 u89 89),(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R Z1813 u97 97),Z3575,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1866 u108 108),Z3615,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z489,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3918,Z489⟩,⟨(R Z983 u81 81),Z2613,Z4114,(R Z983 u81 81)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1936 101),Z3713,(R u1 Z92 1)⟩,⟨(R Z533 u15 15),(R u62 Z2345 62),Z3949,(R Z533 u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u52 (R u50 Z2659 50) 52),Z4162,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1470 u30 30),Z3296,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z183,Z2025,Z3823,Z183⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2390,(R (R Z3977 u15 15) u79 79),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1168 85),Z2824,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z3337,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩⟩,⟨⟨Z462,(R u57 Z2067 57),Z3875,Z462⟩,⟨Z821,(R (R Z2456 u44 44) u64 64),Z4046,Z821⟩,⟨(R u57 Z1239 57),(R Z2911 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1774,Z3521,Z1774,Z1774⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1879 37),Z3620,(R u1 Z38 1)⟩,⟨Z499,(R u37 Z2291 37),Z3924,Z499⟩,⟨Z990,(R (R Z2643 u113 113) u116 116),Z4121,Z990⟩,⟨Z1384,Z3211,Z1384,Z1384⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1961 37),Z3722,(R u65 Z117 65)⟩,⟨Z546,Z2351,Z3954,Z546⟩,⟨(R u85 Z1103 85),(R u52 (R u50 Z2663 50) 52),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1553,(R (R Z3314 u96 96) u126 126),Z1553,Z1553⟩⟩,⟨⟨Z187,Z2042,Z3841,Z187⟩,⟨Z599,(R Z2406 u15 15),Z4018,Z599⟩,⟨(R u32 Z1187 32),Z2840,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1723,Z3424,Z1723,Z1723⟩⟩,⟨⟨Z471,Z2117,Z3880,Z471⟩,⟨(R u50 Z898 50),(R Z2482 u108 108),Z4055,(R u50 Z898 50)⟩,⟨(R u57 Z1251 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1796,Z3563,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1895 101),Z3661,(R u65 Z63 65)⟩,⟨Z512,Z2329,Z3931,Z512⟩,⟨(R Z1037 u116 116),(R u52 (R u50 Z2649 50) 52),Z4129,(R Z1037 u116 116)⟩,⟨Z1422,(R (R Z3236 u59 59) u64 64),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1986 101),Z3752,(R u65 Z129 65)⟩,⟨Z558,Z2366,(R (R Z3963 u15 15) u79 79),Z558⟩,⟨(R u21 Z1133 21),(R u62 (R u50 Z2764 50) 62),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u32 Z1560 32),Z3321,(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z396,Z2049,Z3860,Z396⟩,⟨(R Z616 u108 108),Z2413,Z4025,(R Z616 u108 108)⟩,⟨(R u32 Z1197 32),Z2863,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1749,Z3434,Z1749,Z1749⟩⟩,⟨⟨Z475,(R Z2142 u58 58),Z3885,Z475⟩,⟨Z923,(R Z2487 u108 108),Z4062,Z923⟩,⟨(R (R Z1312 u28 28) u58 58),Z3052,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1801,Z3570,Z1801,Z1801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1913 37),Z3670,(R u65 Z70 65)⟩,⟨Z521,Z2340,Z3939,Z521⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u52 Z2654 52),Z4140,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1434,(R (R Z3259 u123 123) u125 125),Z1434,Z1434⟩⟩,⟨⟨Z175,(R u101 Z1998 101),Z3762,Z175⟩,⟨Z565,Z2382,(R (R Z3970 u15 15) u79 79),Z565⟩,⟨(R u85 Z1157 85),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1600 u79 79) u96 96),Z3327,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2054,Z3866,(R u65 Z434 65)⟩,⟨Z720,Z2425,Z4038,Z720⟩,⟨Z1205,Z2894,Z1205,Z1205⟩,⟨(R (R Z1761 u97 97) u114 114),Z3501,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩⟩,⟨⟨Z480,(R (R Z2191 u44 44) u59 59),Z3906,Z480⟩,⟨Z969,(R u52 (R u50 Z2557 50) 52),Z4105,Z969⟩,⟨Z1341,(R u62 (R u57 Z3106 57) 62),Z1341,Z1341⟩,⟨(R Z1814 u97 97),Z3578,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1868 u108 108) u116 116),Z3616,(R u65 Z19 65)⟩,⟨Z492,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3919 u15 15) u79 79),Z492⟩,⟨(R Z985 u81 81),Z2639,Z4115,(R Z985 u81 81)⟩,⟨Z1372,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z1372,Z1372⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1938 101),Z3715,(R u1 Z102 1)⟩,⟨(R Z534 u15 15),(R u62 Z2346 62),Z3950,(R Z534 u15 15)⟩,⟨(R u21 Z1077 21),(R u52 (R u50 Z2660 50) 52),Z4164,(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),Z3298,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z184,Z2028,Z3825,Z184⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2394,(R (R Z3978 u15 15) u79 79),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1169 85),(R Z2829 u53 53),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3339,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z463,(R u57 Z2070 57),Z3876,Z463⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4049,(R (R Z824 u79 79) u96 96)⟩,⟨(R u57 Z1242 57),(R u57 Z2924 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1782,Z3524,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3645,(R u1 Z39 1)⟩,⟨Z500,(R u101 Z2304 101),Z3928,Z500⟩,⟨Z1020,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4123,Z1020⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z3232 u59 59) u64 64),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1969 37),Z3724,(R u65 Z118 65)⟩,⟨Z547,Z2356,Z3957,Z547⟩,⟨(R u85 Z1104 85),(R u52 Z2664 52),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u32 Z1554 32),Z3317,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z188,Z2043,Z3854,Z188⟩,⟨(R Z613 u108 108),(R Z2408 u15 15),Z4022,(R Z613 u108 108)⟩,⟨(R u32 Z1190 32),(R Z2855 u117 117),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u50 Z1726 50),Z3427,(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩,⟨⟨Z472,(R (R Z2138 u44 44) u58 58),Z3881,Z472⟩,⟨(R u50 Z901 50),(R Z2483 u108 108),Z4056,(R u50 Z901 50)⟩,⟨Z1288,(R u122 (R u121 Z2975 121) 122),Z1288,Z1288⟩,⟨Z1797,Z3564,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3663,(R u65 Z64 65)⟩,⟨Z515,(R u62 Z2332 62),Z3933,Z515⟩,⟨(R Z1039 u116 116),(R u52 (R u50 Z2650 50) 52),Z4132,(R Z1039 u116 116)⟩,⟨Z1428,Z3245,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1987 101),Z3756,(R u65 Z130 65)⟩,⟨(R Z559 u79 79),Z2368,(R (R Z3964 u15 15) u79 79),(R Z559 u79 79)⟩,⟨(R u21 Z1140 21),(R u62 Z2768 62),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u32 Z1562 32),Z3322,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z402,Z2050,Z3861,Z402⟩,⟨(R Z617 u108 108),Z2414,Z4030,(R Z617 u108 108)⟩,⟨(R u32 Z1199 32),Z2875,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1751,Z3437,Z1751,Z1751⟩⟩,⟨⟨Z476,(R (R Z2143 u44 44) u58 58),Z3886,Z476⟩,⟨(R (R Z934 u81 81) u114 114),(R u52 (R u50 Z2542 50) 52),Z4064,(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1808,Z3572,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1932 101),Z3689,(R u65 Z71 65)⟩,⟨Z522,(R u62 Z2341 62),(R (R Z3940 u15 15) u79 79),Z522⟩,⟨(R u85 Z1060 85),(R u52 Z2655 52),Z4150,(R u85 Z1060 85)⟩,⟨Z1440,(R (R Z3260 u123 123) u125 125),Z1440,Z1440⟩⟩,⟨⟨Z177,Z2011,Z3763,Z177⟩,⟨(R (R Z586 u16 16) u28 28),Z2383,(R (R Z3971 u15 15) u79 79),(R (R Z586 u16 16) u28 28)⟩,⟨(R u85 Z1159 85),Z2806,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z3328,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32)⟩⟩,⟨⟨(R u65 Z443 65),Z2055,Z3868,(R u65 Z443 65)⟩,⟨Z814,(R Z2432 u79 79),Z4039,Z814⟩,⟨Z1215,(R Z2906 u116 116),Z1215,Z1215⟩,⟨(R (R Z1763 u97 97) u114 114),Z3505,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩⟩,⟨⟨Z481,(R (R Z2193 u44 44) u59 59),Z3908,Z481⟩,⟨Z970,(R u50 Z2560 50),Z4107,Z970⟩,⟨(R (R Z1363 u28 28) u59 59),(R u62 (R u57 Z3111 57) 62),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1818,Z3579,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1869 u108 108) u116 116),Z3618,(R u65 Z21 65)⟩,⟨Z496,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3922,Z496⟩,⟨(R Z988 u81 81),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4117,(R Z988 u81 81)⟩,⟨Z1373,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z1373,Z1373⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1959 37),Z3716,(R u1 Z104 1)⟩,⟨Z541,(R u62 Z2348 62),Z3951,Z541⟩,⟨(R u21 Z1080 21),(R u52 (R u50 Z2661 50) 52),Z4166,(R u21 Z1080 21)⟩,⟨(R u85 Z1487 85),Z3307,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z185,Z2031,Z3832,Z185⟩,⟨Z592,Z2399,(R (R Z3980 u15 15) u79 79),Z592⟩,⟨(R u85 Z1170 85),Z2837,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z3341,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z465,(R u57 Z2076 57),Z3878,Z465⟩,⟨(R (R Z827 u79 79) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4053,(R (R Z827 u79 79) u96 96)⟩,⟨(R u57 Z1245 57),(R u57 Z2925 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1785,Z3525,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1889 101),Z3649,(R u1 Z43 1)⟩,⟨Z503,(R u101 Z2317 101),Z3929,Z503⟩,⟨Z1023,(R (R Z2645 u116 116) u123 123),Z4124,Z1023⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z3233 u59 59) u64 64),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1970 37),Z3747,(R u65 Z125 65)⟩,⟨Z548,Z2359,Z3958,Z548⟩,⟨(R u85 Z1106 85),(R u52 Z2665 52),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u32 Z1557 32),Z3318,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R Z298 u69 69),Z2045,Z3858,(R Z298 u69 69)⟩,⟨(R Z614 u108 108),Z2409,Z4023,(R Z614 u108 108)⟩,⟨(R u32 Z1191 32),(R Z2856 u117 117),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u50 Z1729 50),Z3432,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨Z473,(R (R Z2140 u44 44) u58 58),Z3882,Z473⟩,⟨(R u50 Z903 50),(R Z2484 u108 108),Z4058,(R u50 Z903 50)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u122 (R u121 Z2976 121) 122),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1799,Z3566,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1905,Z3665,(R u65 Z65 65)⟩,⟨Z516,(R u62 Z2335 62),Z3936,Z516⟩,⟨(R Z1040 u116 116),(R u52 (R u50 Z2651 50) 52),Z4134,(R Z1040 u116 116)⟩,⟨Z1429,Z3246,Z1429,Z1429⟩⟩,⟨⟨Z141,(R u101 Z1995 101),Z3758,Z141⟩,⟨(R Z560 u79 79),Z2370,(R (R Z3965 u15 15) u79 79),(R Z560 u79 79)⟩,⟨(R u21 Z1144 21),(R u62 (R u50 Z2770 50) 62),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1592,Z3323,Z1592,Z1592⟩⟩,⟨⟨Z404,Z2051,Z3863,Z404⟩,⟨Z651,Z2416,Z4033,Z651⟩,⟨(R u32 Z1200 32),(R Z2883 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1753,Z3439,Z1753,Z1753⟩⟩,⟨⟨Z478,(R (R Z2165 u105 105) u108 108),(R (R Z3897 u15 15) u79 79),Z478⟩,⟨Z936,(R u52 (R u50 Z2545 50) 52),Z4103,Z936⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u122 Z3091 122),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z1811,Z3574,Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u101 Z1933 101),Z3708,(R u1 Z90 1)⟩,⟨Z528,Z2342,Z3943,Z528⟩,⟨(R u85 Z1062 85),(R u52 Z2657 52),Z4151,(R u85 Z1062 85)⟩,⟨(R Z1441 u96 96),(R (R Z3263 u123 123) u125 125),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z181,Z2019,Z3820,Z181⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2387,(R (R Z3972 u15 15) u79 79),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1166 85),Z2811,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3331,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2057,Z3873,(R (R Z455 u89 89) u105 105)⟩,⟨Z816,(R Z2434 u79 79),Z4040,Z816⟩,⟨Z1221,(R Z2907 u116 116),Z1221,Z1221⟩,⟨Z1765,Z3517,Z1765,Z1765⟩⟩,⟨⟨Z486,(R (R Z2194 u44 44) u59 59),Z3909,Z486⟩,⟨Z971,Z2594,Z4110,Z971⟩,⟨(R (R Z1364 u28 28) u59 59),(R u62 (R u57 Z3112 57) 62),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1857,Z3589,Z1857,Z1857⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2751072 ok2751072)

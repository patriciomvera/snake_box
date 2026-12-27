import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2753174 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341883) (lf 130307430383788) (lf 3391869)) (node (lf 29139004465157) (lf 6241755149) (lf 2089087) (lf 29139004465157)) (node (lf 1026915284316102788) (lf 6376087579) (lf 3309863) (lf 1026915284316102788)) (node (lf 3288703017) (lf 9445746397716005191840) (lf 3359063) (lf 3288703017))) (node (node (lf 1105927) (lf 21475344416) (lf 7449747505) (lf 1277980)) (node (lf 47832446984199) (lf 1712209) (lf 3162371) (lf 47832446984199)) (node (lf 127004935774343) (lf 51132995575837) (lf 3375413) (lf 127004935774343)) (node (lf 1482805) (lf 130307766132933) (lf 3375457) (lf 1482805))) (node (node (lf 11342585993) (lf 1630279) (lf 2039991) (lf 136349911810076)) (node (lf 10478164982626875768844) (lf 1744981) (lf 3178761) (lf 10478164982626875768844)) (node (lf 1532079) (lf 121510330736797) (lf 3375425) (lf 1532079)) (node (lf 34638307680295) (lf 1908841) (lf 3457383) (lf 34638307680295))) (node (node (lf 7674566190327676371080) (lf 1044953874766020744) (lf 8389615707) (lf 138552693194836)) (node (lf 55528357437477) (lf 1540282755446358038) (lf 3244315) (lf 55528357437477)) (node (lf 4228243495) (lf 14967070935) (lf 3293511) (lf 4228243495)) (node (lf 4228341811) (lf 16712016101) (lf 3359091) (lf 4228341811)))) (node (node (node (lf 9798992004) (lf 69823216705591) (lf 7449927759) (lf 3506557)) (node (lf 10182836931262867980292) (lf 15906611405) (lf 1720444884832075838) (lf 10182836931262867980292)) (node (lf 30239321546759) (lf 53332555817045) (lf 3424553) (lf 30239321546759)) (node (lf 401449) (lf 6913040483) (lf 3490135) (lf 401449))) (node (node (lf 2617434119) (lf 1613893) (lf 1657385142991847472) (lf 1736788)) (node (lf 12282159239) (lf 6510223377) (lf 3227907) (lf 12282159239)) (node (lf 10920940892388331929636) (lf 105181121517887267174711324) (lf 3506485) (lf 10920940892388331929636)) (node (lf 1387137825643986964) (lf 129757741613220) (lf 3514795) (lf 1387137825643986964))) (node (node (lf 112710479126669) (lf 1468220762757849094) (lf 1892567) (lf 126455112319016)) (node (lf 999903581619568790) (lf 1531270608053633044) (lf 3522833) (lf 999903581619568790)) (node (lf 3020201997) (lf 53332690034775) (lf 3506497) (lf 3020201997)) (node (lf 1396149973036711958) (lf 8121032807) (lf 3244397) (lf 1396149973036711958))) (node (node (lf 1204243) (lf 745551) (lf 13946306041455445753914) (lf 136354475212896)) (node (lf 55528894341157) (lf 14564384981) (lf 3178785) (lf 55528894341157)) (node (lf 7449600047) (lf 1843297) (lf 3244363) (lf 7449600047)) (node (lf 12819325083) (lf 1117020816129425576) (lf 3252619) (lf 12819325083)))) (node (node (node (lf 4630585349) (lf 17114325179) (lf 69826438291535) (lf 3408255)) (node (lf 117110136283283) (lf 7449747535) (lf 1153061708313116862) (lf 117110136283283)) (node (lf 56628540137479) (lf 51133398294557) (lf 3195179) (lf 56628540137479)) (node (lf 97318457409704) (lf 59930162520101) (lf 3244381) (lf 97318457409704))) (node (node (lf 7305658333200028598407) (lf 1459221259950268420) (lf 1007667) (lf 1884262)) (node (lf 1270064576834273307) (lf 15101206733) (lf 3318163) (lf 1270064576834273307)) (node (lf 8560118009301034123428) (lf 121510733455517) (lf 3424567) (lf 8560118009301034123428)) (node (lf 103916265447573) (lf 61029808365639) (lf 3375461) (lf 103916265447573))) (node (node (lf 113809185431687) (lf 13893165191) (lf 25233924200) (lf 139650057355316)) (node (lf 6509830173) (lf 120960776315028) (lf 3277077) (lf 6509830173)) (node (lf 12684992677) (lf 69825498701903) (lf 3227973) (lf 12684992677)) (node (lf 855785096552431766) (lf 7047258153) (lf 3342703) (lf 855785096552431766))) (node (node (lf 3422740499) (lf 1679437) (lf 208915598884972) (lf 139653278580836)) (node (lf 10773348927599370608644) (lf 16711885013) (lf 3195173) (lf 10773348927599370608644)) (node (lf 16040468655) (lf 53332555735073) (lf 3211601) (lf 16040468655)) (node (lf 139100906021021) (lf 7315693613) (lf 3449251) (lf 139100906021021)))) (node (node (node (lf 4630814725) (lf 1144019321196298414) (lf 140203773255855) (lf 3539327)) (node (lf 117110136283269) (lf 6375989263) (lf 141304224751841) (lf 117110136283269)) (node (lf 100617059377319) (lf 68725987057741) (lf 3326251) (lf 100617059377319)) (node (lf 3959873587) (lf 13134568226422340206660) (lf 3244383) (lf 3959873587))) (node (node (lf 9731907719) (lf 14295801989) (lf 1666398938913718322) (lf 92369446043676)) (node (lf 14698127515) (lf 6107603027) (lf 3449251) (lf 14698127515)) (node (lf 8560118009301034107016) (lf 123709890928797) (lf 3277119) (lf 8560118009301034107016)) (node (lf 101167217803412) (lf 13208364209916567371814) (lf 3539301) (lf 101167217803412))) (node (node (lf 13892706439) (lf 1044953874766020804) (lf 25233924200) (lf 136351656640566)) (node (lf 15100813469) (lf 1761367) (lf 3227927) (lf 15100813469)) (node (lf 1433647) (lf 15101321435) (lf 3162439) (lf 1433647)) (node (lf 136901614280873) (lf 136904835916005) (lf 3457393) (lf 136901614280873))) (node (node (lf 1220629) (lf 6241755205) (lf 140754468831452) (lf 1220629)) (node (lf 125906229469349) (lf 6376104027) (lf 3326245) (lf 125906229469349)) (node (lf 1450033) (lf 1585320401457250336) (lf 3424597) (lf 1450033)) (node (lf 139100905906333) (lf 68726792429613) (lf 3187075) (lf 139100905906333))))) (node (node (node (node (lf 155653) (lf 4228309039) (lf 138554371571884) (lf 3416479)) (node (lf 46731190509573) (lf 15906513101) (lf 69827243532351) (lf 46731190509573)) (node (lf 1368103) (lf 104576584825608357357961242) (lf 3326247) (lf 1368103)) (node (lf 26941055115281) (lf 9445746397716005126304) (lf 3408215) (lf 26941055115281))) (node (node (lf 1543577607) (lf 175926021586976) (lf 1657385143260479568) (lf 1376296)) (node (lf 1252030384766599174) (lf 6510223439) (lf 3187075) (lf 1252030384766599174)) (node (lf 1384489) (lf 68725718556701) (lf 3391797) (lf 1384489)) (node (lf 29140480991253) (lf 129757943210180) (lf 3408225) (lf 29140480991253))) (node (node (lf 9887797121270329483268) (lf 56630687948871) (lf 2089191) (lf 139648446742556)) (node (lf 8117414157133615939732) (lf 51132995510293) (lf 3293449) (lf 8117414157133615939732)) (node (lf 12483674284) (lf 139103053717661) (lf 3408193) (lf 12483674284)) (node (lf 34638307680279) (lf 7047274597) (lf 3506535) (lf 34638307680279))) (node (node (lf 7674638256168252850316) (lf 1044953874766004360) (lf 8389615675) (lf 139652204838996)) (node (lf 29139809902597) (lf 1540278906820018198) (lf 3277083) (lf 29139809902597)) (node (lf 3154436111) (lf 17114587355) (lf 3342663) (lf 3154436111)) (node (lf 4228341787) (lf 136904835899561) (lf 3391859) (lf 4228341787)))) (node (node (node (lf 1089541) (lf 69823216672815) (lf 7449927727) (lf 3539325)) (node (lf 10182981046450943836164) (lf 15906480269) (lf 1720444884831944766) (lf 10182981046450943836164)) (node (lf 56628540153895) (lf 68725987057755) (lf 3457321) (lf 56628540153895)) (node (lf 401425) (lf 194620404039779) (lf 3539287) (lf 401425))) (node (node (lf 4764917767) (lf 55531042086981) (lf 1657384043480219696) (lf 1753174)) (node (lf 14429642887) (lf 12396644407632502292496) (lf 3252619) (lf 14429642887)) (node (lf 10920940888539839889416) (lf 123709890978005) (lf 3522869) (lf 10920940888539839889416)) (node (lf 1387137825643986964) (lf 1062977070777794724) (lf 3228003) (lf 1387137825643986964))) (node (node (lf 918828891648401540) (lf 1468229558850871302) (lf 1892535) (lf 139649252048936)) (node (lf 999903581619536014) (lf 12544200348022960848916) (lf 3490067) (lf 999903581619536014)) (node (lf 7315234853) (lf 69825498701915) (lf 3522881) (lf 7315234853)) (node (lf 1396146124410372118) (lf 7047274537) (lf 3309933) (lf 1396146124410372118))) (node (node (lf 1543675923) (lf 181425459019852) (lf 2072701) (lf 139653010145376)) (node (lf 55528894275589) (lf 15101272279) (lf 3244321) (lf 55528894275589)) (node (lf 91277957943850287122137102) (lf 53332690051153) (lf 3260747) (lf 91277957943850287122137102)) (node (lf 104466222637210) (lf 1941613) (lf 3375481) (lf 104466222637210)))) (node (node (node (lf 2483134469) (lf 12819292335) (lf 69826438291503) (lf 3441023)) (node (lf 99516339626117) (lf 6375989319) (lf 141304359002361) (lf 99516339626117)) (node (lf 10846928735012546469894) (lf 53332555767885) (lf 3244331) (lf 10846928735012546469894)) (node (lf 3691421747) (lf 55531981545509) (lf 3277149) (lf 3691421747))) (node (node (lf 1122313) (lf 14295867589) (lf 811091) (lf 2031736)) (node (lf 1270064576834265106) (lf 14027432081) (lf 3326211) (lf 1270064576834265106)) (node (lf 8560081976655523119240) (lf 139103053766813) (lf 3473719) (lf 8560081976655523119240)) (node (lf 101716973625493) (lf 56631493189671) (lf 3391845) (lf 101716973625493))) (node (node (lf 11745239183) (lf 15503909063) (lf 25233924200) (lf 116560447045686)) (node (lf 6509830161) (lf 118761551593620) (lf 3293461) (lf 6509830161)) (node (lf 15906218149) (lf 69825364451415) (lf 3260741) (lf 15906218149)) (node (lf 101717107974313) (lf 66527500738601) (lf 3375473) (lf 101717107974313))) (node (node (lf 82814444134824463330082835) (lf 5436448837) (lf 208915598884956) (lf 138553901154406)) (node (lf 99517413531813) (lf 16711950553) (lf 3227941) (lf 99517413531813)) (node (lf 11745419407) (lf 1585320401457348688) (lf 3244369) (lf 11745419407)) (node (lf 103915996946589) (lf 8389501005) (lf 3473785) (lf 103915996946589)))) (node (node (node (lf 11074084997) (lf 4228259873) (lf 131407076245678) (lf 1179664)) (node (lf 954848892909928580) (lf 16040730831) (lf 141304291885280) (lf 954848892909928580)) (node (lf 96218610196615) (lf 53332555702301) (lf 3457327) (lf 96218610196615)) (node (lf 3691405331) (lf 13134568226422340206628) (lf 3277151) (lf 3691405331))) (node (node (lf 11342520455) (lf 15369543813) (lf 2089209) (lf 100066027552796)) (node (lf 1286173) (lf 5704933395) (lf 3514795) (lf 1286173)) (node (lf 385069) (lf 139103322218701) (lf 3309887) (lf 385069)) (node (lf 103366241058964) (lf 13208337187768711561254) (lf 3359079) (lf 103366241058964))) (node (node (lf 26940249612297) (lf 972891882010476680) (lf 141303956054201) (lf 138550679928886)) (node (lf 15100813457) (lf 47834326425623) (lf 3277079) (lf 15100813457)) (node (lf 3288719399) (lf 15101321431) (lf 3211591) (lf 3288719399)) (node (lf 101717040857256) (lf 15638257893) (lf 3482023) (lf 101717040857256))) (node (node (lf 29139004465171) (lf 7315497029) (lf 140754468831420) (lf 29139004465171)) (node (lf 125905424130181) (lf 8255152219) (lf 3162407) (lf 125905424130181)) (node (lf 3288719401) (lf 1585320401323032608) (lf 3473749) (lf 3288719401)) (node (lf 851282596235411612) (lf 13429788191944442740780) (lf 3219847) (lf 851282596235411612))))) (node (node (node (node (lf 155655) (lf 8523341879) (lf 1957999) (lf 3441021)) (node (lf 46732801187861) (lf 15906480325) (lf 69826438225983) (lf 46732801187861)) (node (lf 30239724216359) (lf 122060556427418) (lf 3375401) (lf 30239724216359)) (node (lf 401453) (lf 9445746397715736690848) (lf 3424599) (lf 401453))) (node (node (lf 2617319431) (lf 175926021586976) (lf 1657385143260479536) (lf 1474612)) (node (lf 12282159251) (lf 6510223437) (lf 3195139) (lf 12282159251)) (node (lf 26940786663461) (lf 68725718491165) (lf 3424565) (lf 26940786663461)) (node (lf 169328347856932) (lf 129757943210148) (lf 3473761) (lf 169328347856932))) (node (node (lf 86321394720901) (lf 47834057990151) (lf 2089175) (lf 100066832859176)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 3326217) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 139103053652125) (lf 3440961) (lf 3288703013)) (node (lf 34638307581975) (lf 66527500755045) (lf 3539303) (lf 34638307581975))) (node (node (lf 7674638256168252850312) (lf 647245) (lf 8523833435) (lf 125359358771296)) (node (lf 55528894308389) (lf 1540282755446259734) (lf 3326235) (lf 55528894308389)) (node (lf 7449468967) (lf 14967038159) (lf 3162443) (lf 7449468967)) (node (lf 8254906427) (lf 15638241449) (lf 3424627) (lf 8254906427)))) (node (node (node (lf 1409359877) (lf 11732696719070832541742) (lf 8523735119) (lf 3359103)) (node (lf 99516339626131) (lf 5436465223) (lf 1720444884026638398) (lf 99516339626131)) (node (lf 56627600613383) (lf 53332555816989) (lf 3522857) (lf 56627600613383)) (node (lf 97318524493969) (lf 1876069) (lf 3391835) (lf 97318524493969))) (node (node (lf 4765048839) (lf 55531042021381) (lf 1007715) (lf 1835104)) (node (lf 14429905047) (lf 15101206735) (lf 3260675) (lf 14429905047)) (node (lf 10920940892388331929608) (lf 123709890977949) (lf 3359031) (lf 10920940892388331929608)) (node (lf 169328347742228) (lf 1892455) (lf 3309923) (lf 169328347742228))) (node (node (lf 918828892453707908) (lf 14430101703) (lf 1761463) (lf 100067638165556)) (node (lf 1318945) (lf 1531274456545656852) (lf 3178773) (lf 1318945)) (node (lf 11879686285) (lf 53332690001999) (lf 3547567) (lf 11879686285)) (node (lf 1396149973036613654) (lf 66527500754985) (lf 3285391) (lf 1396149973036613654))) (node (node (lf 3422724115) (lf 1695949) (lf 68727732019293) (lf 126459138850916)) (node (lf 10773132750418941878276) (lf 15101272277) (lf 3326241) (lf 10773132750418941878276)) (node (lf 11879702695) (lf 53332690051105) (lf 3293515) (lf 11879702695)) (node (lf 103916399665309) (lf 8389501029) (lf 3408249) (lf 103916399665309)))) (node (node (node (lf 2483200005) (lf 17114325175) (lf 13503584176538181550126) (lf 3473791)) (node (lf 117108525670533) (lf 7449731143) (lf 141304359002337) (lf 117108525670533)) (node (lf 10847144907794660253702) (lf 68725987057749) (lf 3260715) (lf 10847144907794660253702)) (node (lf 3959857203) (lf 57731139018789) (lf 3342685) (lf 3959857203))) (node (node (lf 1188959098322862084) (lf 15369609413) (lf 811059) (lf 2064508)) (node (lf 10537361555) (lf 15101206673) (lf 3350935) (lf 10537361555)) (node (lf 8560118005452542083208) (lf 123709890928845) (lf 3506487) (lf 8560118005452542083208)) (node (lf 103366442524836) (lf 61029808136231) (lf 3424613) (lf 103366442524836))) (node (node (lf 13892722831) (lf 14430036103) (lf 3080313) (lf 125356540198966)) (node (lf 1297089471455658000) (lf 120960574849172) (lf 3326229) (lf 1297089471455658000)) (node (lf 15906349229) (lf 69825364418639) (lf 3293509) (lf 15906349229)) (node (lf 136901614297269) (lf 8121032745) (lf 3408241) (lf 136901614297269))) (node (node (lf 10134659219) (lf 6241787981) (lf 1711436586065690716) (lf 138555109113976)) (node (lf 125905692598437) (lf 1117015867454570708) (lf 3260709) (lf 125905692598437)) (node (lf 16040452239) (lf 1585320401457348640) (lf 3375445) (lf 16040452239)) (node (lf 139100905971885) (lf 8389500973) (lf 3506553) (lf 139100905971885)))) (node (node (node (lf 13221601413) (lf 175926021586976) (lf 139654017433774) (lf 125353990062096)) (node (lf 1237015) (lf 16040714383) (lf 141304291852512) (lf 1237015)) (node (lf 127005338443943) (lf 68725987057693) (lf 3522863) (lf 127005338443943)) (node (lf 3959840787) (lf 13134550210374361710628) (lf 3318163) (lf 3959840787))) (node (node (lf 9731907717) (lf 125908377182341) (lf 2040039) (lf 125354795368476)) (node (lf 51129505521685) (lf 6107619411) (lf 3547567) (lf 51129505521685)) (node (lf 163831125229612) (lf 139103322218653) (lf 3326271) (lf 163831125229612)) (node (lf 846777897163456660) (lf 13208364209916567142438) (lf 3408231) (lf 846777897163456660))) (node (node (lf 44532435656713) (lf 1044949476048404616) (lf 1153058409375531192) (lf 126458065109076)) (node (lf 1351717) (lf 52232641372183) (lf 3293463) (lf 1351717)) (node (lf 4228259887) (lf 15101321423) (lf 3227975) (lf 4228259887)) (node (lf 136351858475176) (lf 128108608659625) (lf 3506545) (lf 136351858475176))) (node (node (lf 46731190509587) (lf 5167947789) (lf 140754468700348) (lf 46731190509587)) (node (lf 125906229436549) (lf 6376087635) (lf 3211559) (lf 125906229436549)) (node (lf 26941189333009) (lf 9445746397716005191888) (lf 3490133) (lf 26941189333009)) (node (lf 1564735) (lf 139104127590605) (lf 3309947) (lf 1564735))))) (node (node (node (node (lf 141838207991812) (lf 8523341871) (lf 8523735143) (lf 3473789)) (node (lf 46732801122309) (lf 13758931085) (lf 1720444884832075870) (lf 46732801122309)) (node (lf 56628003282983) (lf 1810525) (lf 3408169) (lf 56628003282983)) (node (lf 3288670225) (lf 9445746396616225063072) (lf 3473751) (lf 3288670225))) (node (node (lf 4764803079) (lf 21475229728) (lf 1657385143260282928) (lf 1490998)) (node (lf 14429642899) (lf 53331750395921) (lf 3219847) (lf 14429642899)) (node (lf 26940786663433) (lf 105181121531399715726917660) (lf 3473717) (lf 26940786663433)) (node (lf 169328347856916) (lf 127558718357668) (lf 3490145) (lf 169328347856916))) (node (node (lf 95118293082253) (lf 56630687883271) (lf 2089143) (lf 125355600674856)) (node (lf 999887088542466190) (lf 1531274456545771540) (lf 3326221) (lf 999887088542466190)) (node (lf 7315267629) (lf 1826911) (lf 3473729) (lf 7315267629)) (node (lf 1396149973036711974) (lf 57731273498665) (lf 3342697) (lf 1396149973036711974))) (node (node (lf 7674638256168252833928) (lf 745549) (lf 8523833403) (lf 126458870415456)) (node (lf 55528088969221) (lf 999917878962077846) (lf 3522845) (lf 55528088969221)) (node (lf 4228243471) (lf 17114587343) (lf 3195211) (lf 4228243471)) (node (lf 12819341499) (lf 16712016041) (lf 3539315) (lf 12819341499)))) (node (node (node (lf 2483101701) (lf 12819325111) (lf 8523735087) (lf 3383707)) (node (lf 117108525670547) (lf 6376005711) (lf 14093884496544365527102) (lf 117108525670547)) (node (lf 56628540203047) (lf 68725718605909) (lf 3162411) (lf 56628540203047)) (node (lf 97318390276241) (lf 59930162520133) (lf 3178845) (lf 97318390276241))) (node (node (lf 13355786375) (lf 1459212463857246212) (lf 1007699) (lf 1867876)) (node (lf 1270046982634954770) (lf 14027448465) (lf 3293443) (lf 1270046982634954770)) (node (lf 10920940892388331913224) (lf 139103053766869) (lf 3408183) (lf 10920940892388331913224)) (node (lf 103916265447589) (lf 57731273252903) (lf 3342691) (lf 103916265447589))) (node (node (lf 9731956871) (lf 15503843527) (lf 2039929) (lf 138550545711156)) (node (lf 2214830097) (lf 120960776315076) (lf 3227925) (lf 2214830097)) (node (lf 15906250925) (lf 69825498701911) (lf 3178821) (lf 15906250925)) (node (lf 11437260579116744491030) (lf 8121032805) (lf 3309935) (lf 11437260579116744491030))) (node (node (lf 5570207763) (lf 14631420108) (lf 1711436586065690716) (lf 136354743648356)) (node (lf 10773348923201055662084) (lf 136904298930389) (lf 3178789) (lf 10773348923201055662084)) (node (lf 11879702671) (lf 53332689952801) (lf 3342667) (lf 11879702671)) (node (lf 139100906021045) (lf 7315693645) (lf 3424633) (lf 139100906021045)))) (node (node (node (lf 4630683653) (lf 17114325167) (lf 140203773452463) (lf 3506559)) (node (lf 117110136348821) (lf 7449862223) (lf 141304358969569) (lf 117110136348821)) (node (lf 10847144912193109417990) (lf 53332555767837) (lf 3309867) (lf 10847144912193109417990)) (node (lf 3557187603) (lf 59930162274341) (lf 3211615) (lf 3557187603))) (node (node (lf 1188972292462395396) (lf 15369674949) (lf 679987) (lf 2080894)) (node (lf 12550643867) (lf 5839167571) (lf 3416479) (lf 12550643867)) (node (lf 8560118009301034123400) (lf 139103322218709) (lf 3522871) (lf 8560118009301034123400)) (node (lf 103366442524820) (lf 13208364209916567371846) (lf 3457381) (lf 103366442524820))) (node (node (lf 11745222791) (lf 15503777927) (lf 25233924200) (lf 126456051843126)) (node (lf 10805813393) (lf 990910679573102740) (lf 3211543) (lf 10805813393)) (node (lf 15906218125) (lf 12913288357932669026382) (lf 3342661) (lf 15906218125)) (node (lf 136901614297257) (lf 13282196222757368004648) (lf 3441009) (lf 136901614297257))) (node (node (lf 84672462880915) (lf 7315529805) (lf 208915598770268) (lf 84672462880915)) (node (lf 99517145063557) (lf 1794139) (lf 3309861) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 12986944728738600452128) (lf 3391829) (lf 8781505959783715618958)) (node (lf 139100905971869) (lf 68726792429645) (lf 3539321) (lf 139100905971869)))) (node (node (node (lf 11074183301) (lf 21475344432) (lf 7449976881) (lf 126453501706256)) (node (lf 47832446984211) (lf 8781650092566125265038) (lf 141304157634784) (lf 47832446984211)) (node (lf 100616656707719) (lf 68725718556749) (lf 3309875) (lf 100616656707719)) (node (lf 11289668611578937106450) (lf 13134568226422339960868) (lf 3342687) (lf 11289668611578937106450))) (node (node (lf 11342520453) (lf 1026937276964839556) (lf 2040023) (lf 126454307012636)) (node (lf 10478164982626875817996) (lf 5839151123) (lf 3383707) (lf 10478164982626875817996)) (node (lf 1433773) (lf 139103053717709) (lf 3350935) (lf 1433773)) (node (lf 1499191) (lf 1071984270166769830) (lf 3424615) (lf 1499191))) (node (node (lf 82209907429028706310520840) (lf 1044953874094915720) (lf 8523849851) (lf 136353669906516)) (node (lf 29140078370853) (lf 1540282755446358086) (lf 3326231) (lf 29140078370853)) (node (lf 7449485359) (lf 17114603743) (lf 3260743) (lf 7449485359)) (node (lf 136351858458792) (lf 15638257833) (lf 3539313) (lf 136351858458792))) (node (node (lf 46732801122323) (lf 7315628109) (lf 139104060407996) (lf 46732801122323)) (node (lf 810742502202318980) (lf 8255168603) (lf 3227943) (lf 810742502202318980)) (node (lf 401455) (lf 8302034753247350751392) (lf 3539285) (lf 401455)) (node (lf 4228341815) (lf 139104127590573) (lf 3375485) (lf 4228341815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19de121834d05bd 0x6f604980f70379 0xb8233cc45f0915 0x10bc245467b856e) (w 0x19fe1ef825c8cfb 0x1754340c6030b65 0x1a1630785808d07 0x1a1e1dd84350395)) (q (w 0x1802344c60f0a59 0x4140e3468b8c06 0x144c077813d0416 0x12a425184ab09de) (w 0x1222346c0070942 0x10c40e4468f880e 0x12ec30985350916 0x1a462c285890972))) (q (q (w 0x722349c43705c1 0x183c30646958326 0x1a6611c82d28d2f 0xe241db469b8132) (w 0x18cc17886288d3b 0x18cc179862c8d3f 0x183430785ea8d43 0x1172352c4550d47)) (q (w 0x183c2ba46a787ce 0x180c2a146a98b02 0x168630785a08d57 0x1abe1bc86ad8c1a) (w 0x178625f85e10871 0x1ac624a81f508f9 0x19a6333843d0cd1 0x161a359c2550061)))) (q (q (q (w 0x15da35ac5c10bb6 0x1ae62d186b78c06 0x1aee31783e10c65 0x169a35ec5a10b01) (w 0x15262a485a78b52 0x1aac29146bf86f2 0x1b0e2f885788d83 0x11ca362c42f090d)) (q (w 0x8cc16746c78c12 0x95612a82e68d93 0x1502365c2050915 0x125423e46cd8c1e) (w 0x1b4626b80a28d9f 0x58e0b38163038d 0x6a20b3c23305ad 0xfac23f42338326))) (q (q (w 0x121c10646d3860e 0x174a36ac431032a 0x12c426e46d78c1e 0x137630185d48963) (w 0x9ac28b859d0ad9 0x24400446d9827a 0x4f425a85188db7 0x148c30185ec8a33)) (q (w 0x8cc36fc4550dbb 0x1b8e21a839c8dc3 0x1362372c1f708f9 0xd0413744d98bd2) (w 0x12d426f46e78662 0x1ba6301852289bf 0x1bae2be85a90a51 0x1bb62db85db0af5))))) (q (q (q (q (w 0x18ba377c6b906f5 0x7dc0db46f1879e 0x46608c81d08de7 0x89a366c6cd0c19) (w 0x3e40dd46f58d82 0x1be62d4857c8def 0x17ba37dc3150c69 0x1bfe2a286fd8be2)) (q (w 0x1adc2f6470188a6 0xadc22a82c90e07 0x1c1e30785ba8e0b 0xb22384c4650915) (w 0x145c09e470b886e 0x183636b860c8a2f 0x48409b46d78912 0xcf4372413787be))) (q (q (w 0x1c3638184508dcb 0x1b6a387c5f10c09 0x1bd40d647118132 0x59a37ac0e50312) (w 0x62411341678682 0x1c4e06682268683 0x189a38ac30708e5 0x71a0eac62503aa)) (q (w 0x1aac3004717840a 0x141a38cc2210d57 0x69409485230c06 0x1c6e072818907a2) (w 0x4a238ec237074d 0x17c42c2471f81ba 0x184c2f885308b0b 0x1c8624581c70a63)))) (q (q (q (w 0x144c391c5e90951 0x54c2014725800e 0x50a393c3a3074e 0x17c4284472983ea) (w 0x7be0f787288a13 0x9ac00387230ad1 0x1ca61f584708e47 0x1b42395c0190255)) (q (w 0x129e00384a5094e 0x1b4625b860108e5 0x692296c5a10a59 0x17a42b445a18326) (w 0x1cbe216839a8e5b 0xc12398c34f05bd 0xe8a199c0b90666 0xff41d2473387fa))) (q (q (w 0x1cde21a81c68e6b 0x50a39cc193038d 0x8620f8c1f103f2 0x31e06580c703d2) (w 0xe620f4c4b50965 0x15dc2d982c50866 0x23400441f9896e 0x169c1b940938126)) (q (w 0x12ce34285fe8433 0x14d425ac5a90b11 0x1cee04681b68b67 0xf4439ec0e50251) (w 0x12fc2ff84728e7f 0x117c15b82df0b02 0x117c23744bf862a 0x1d0e10287388e83)))))) (q (q (q (q (q (w 0x1d1618b8085058d 0x15261ba85490441 0x19523a3c1d90c49 0xadc16f474987da) (w 0x1c6638c84728e97 0x1d360d386c10441 0x72a3a7c6bd06e9 0xfd423847518b66)) (q (w 0x1d5620f84708ea7 0x11ba3abc2a906f1 0x1b0c302475987da 0x11cc21782c68eb7) (w 0x12ec302857d0ebb 0x12ee29285290972 0x12a625584a9000d 0x12ae25c8579058d))) (q (q (w 0x11cc0d38605086e 0x1aa439844b98976 0x12fa292c2b7058e 0x9ec23744bf869e) (w 0x143625e850c8af3 0x14aa29bc4bd0a6d 0x1c9409e44bd897a 0x10c425d81a68afb)) (q (w 0x144e289813c8e4b 0x11bc3afc75b058d 0x1d8e21683988ec3 0x50a2b4c56904d5) (w 0x11da0f6c1f303da 0x10bc23941f38d56 0x12dc2bb8601058a 0x17662ed85d88ecb)))) (q (q (q (w 0x2e418245a58b4a 0x1cfa3b3c363060b 0x5440db47698312 0x7ae05b81ea82a3) (w 0x122a3b5c3ff0749 0x1dbe38b876d8862 0x1a3b8c3130589 0xb1a250c4a30942)) (q (w 0x142a251c4b70aee 0xc5c1ba450b8bb6 0x1dd63a882e28ee7 0x1d3e1a7874f0e61) (w 0x72a3bbc2b70e61 0x8f41d347798326 0x12dc300846e847b 0x1df621884728ef7))) (q (q (w 0x12dc2918601034e 0x14163078504896f 0xadc18b86ef0e89 0x73c2d982e28a47) (w 0x16ce21782de839f 0x1092300c6090eb1 0x1b2a304c4870c1a 0x8a416b460f88be)) (q (w 0x1d6628681288ddf 0xe6a00dc01b04c5 0x1e060d4877f886a 0x15342f8852b0b6a) (w 0x1092295c60b0c0a 0x10b424746d78dae 0x53c23d448f876e 0x1e0e2038486829f))))) (q (q (q (q (w 0x10a23c2c323058d 0x17c430947878c1a 0x1e2e38785b48f13 0xb1a2c0c5050b01) (w 0x11ca354c67b0d52 0x104c36c475f8ebe 0x10cc1dd478d8822 0x10942f885d68867)) (q (w 0x10922ebc3b90b7e 0x170c1dd46838d06 0x16262c484350b52 0x73a2e1c42d076d) (w 0xe1a0e7c2e30b12 0x11d219dc33b0562 0x8ac1fb82cb0eb6 0x11d62f885b48597))) (q (q (w 0x16fa2c4c6ed0731 0x176c2e045b58f12 0x141628285ba8b83 0x16da2ddc3ed08e1) (w 0xc1c16b45b78bb6 0x17be38785ee8ddb 0x1d6e228870f88e6 0x17aa219c43305c5)) (q (w 0x1a8c22847898d0a 0x11443c482e08d47 0x1a8c33c478f856e 0x1e4e05b80c28f23) (w 0x1c0e2288703058d 0x1920f4c1e9000d 0x1b342464795856a 0xee2111c2230d9b)))) (q (q (q (w 0x1c343c247978712 0x13742bb4799856e 0x6e226ec2c7084a 0x7f40e8415182a2) (w 0x1e6e24685778206 0x152a3cec4070849 0x5cc065454b8a9a 0xeea0b9c21303a2)) (q (w 0x117c239479f8712 0xa7e02a829e8f43 0x16fa3d1c5b50919 0xcdc16845bf8be2) (w 0x1e1604287848f4b 0x1222354c2b70d51 0x1bfc11247a788be 0x1cb42a847a988aa))) (q (q (w 0xfcc396c23104d6 0xec09b47ab87da 0x53e0fa814e826f 0x1b52165c31f0595) (w 0x12bc00346d58326 0x12962528006895f 0x1ca003c4ad000d 0x143c09e40738996)) (q (w 0x132e288813c895b 0x5aa09ec5150279 0x14740b5450f8a36 0x67e28f819e82d7) (w 0x9aa288c56504d5 0x15ac13545158ace 0x14762b6826a8a37 0xc0a135c56f04d5))))))) (q (q (q (q (q (q (w 0x16ac1c543038b1a 0x15962d7838a8a3f 0x10e21c5c5ad0715 0x179421c45678bc6) (w 0x10e62f384388ad7 0xc0a234c5fd08d1 0x180c2b343038c06 0x143e2ed850e8acf)) (q (w 0x1ca2b5c5f10ad5 0x153427340738b52 0x13262a684c889cf 0x13ea0b5c54d02d5) (w 0x17e42ac44fb8bf2 0x12b62fc84ac8a9b 0x13c2288c5f90a21 0x17ec25244f18bf6))) (q (q (w 0x132e2fd84ca894b 0x133a28ac5fb0a29 0x17a427944cf8bd2 0x13fe2f484fe89e7) (w 0x15722a8c5e90aa1 0x17a428f45598bd2 0x13d62e684f48a3f 0x157a2a9c5cd0aa5)) (q (w 0x1734003455d8b9a 0x4f62e6813c800f 0x130a28dc5cd0a35 0x167426944c38b3a) (w 0x15562ce855489a7 0x12ba2afc59d0ac1 0x167428e44af8b3a 0x14f629f853c8a3b)))) (q (q (q (w 0x139227cc53f09f1 0x14fc28144e58a7e 0x131629f84c48a07 0x131a26ac53f09a9) (w 0x14fc27644c78a7e 0x14fe072878089db 0x6922b0c701044d 0x15f22b6c0e50dc6)) (q (w 0x38c2b7c197032a 0x15b22c6c1ad034e 0x150a2b6c6e90d02 0xc8c113859d896e) (w 0x1dfc0d245a9810a 0x182c30284bd08ea 0x3941e883ed08e2 0x16ae29b81c888eb))) (q (q (w 0x16b6203879b0f2d 0x10042d7c15508f9 0x114c36e81a68b9b 0x3e40dc45db8326) (w 0x114c37f82208bc7 0x6e607b81b88bcb 0xa142e6c5cd08f1 0x179e19b8479059e)) (q (w 0x11522f4c6910cf5 0x16dc1cd45f18dfe 0x11d40d2842d0a4e 0x10c41f680e507a2) (w 0x119c365447588ea 0x7e00f81b48bf3 0x11ba117c54f045d 0x1c8a2fdc39b085a))))) (q (q (q (q (w 0x69a2fec2bb0572 0x180e37486b70e16 0x15f225cc7250971 0xee236ec107021a) (w 0x1b8e1c484070216 0x9aa37fc34b0e11 0x1e5a380c2a3054a 0x1b4c21547098216)) (q (w 0xd8419946d386f6 0x2d405380768667 0xfea046c08d00ef 0xdd22e5c51d0b96) (w 0xc241a586ff0d5a 0x1c2e0cd81c88d5b 0x19be1ea83d10cdd 0x4a2392c34b06e9))) (q (q (w 0x10023bfc393022e 0x101421447818512 0x1eb61c785e08f37 0x132392c30d0e49) (w 0xba4168404d850e 0x1ebe08583ba850f 0xb423d8c25104b5 0x1b223d9c343012e)) (q (w 0xd8413747b5867e 0xe2420383b68f6f 0x1eee21881c68f73 0x19a3dec1090395) (w 0xdea01ec045007a 0xa5c2114045854a 0x95605582548f7f 0x12223e0c46308e5)))) (q (q (q (w 0x1eec3e1c15d02be 0x71a3ddc15d02b6 0xeea3e2c1990412 0x56c0e647c7886a) (w 0x8ac0fc47c982ba 0xac1dd47cb87ee 0x57c0ad87968f9b 0x1f462db85f28f9f)) (q (w 0x1f4e1c484570736 0xb1c166822b0bf9 0x17f601487cc859b 0xe7a3e6c3890731) (w 0x122a3eac27904fe 0x1f6610087d788ce 0x17f23edc27f0731 0xfac23c47dd8712))) (q (q (w 0xde414884868fbf 0xe442f047e186a2 0x1d8c23847e388da 0x1f961c485e08ec7) (w 0x11da3f3c0150255 0xd1c17347e9828e 0x9cc13b81f88fd7 0x1fae12087ea83f3)) (q (w 0x12223f6c39708ed 0xa8413047ef88ce 0x5ec0c085168fe3 0x14e629c820c8fe7) (w 0xe623fac2b90589 0x9cc237878b8f16 0xa541dd47f787ee 0x42c1c483c70e12)))))) (q (q (q (q (q (w 0x1c6618e87188ff3 0xd2e1a8834b0a39 0x10923b7c6970edd 0xfb421547fb882a) (w 0xa9e153837a8ffb 0x9ba3ffc31d06e9 0x1184237424d849a 0xfd40f982269003)) (q (w 0x200e04882d283e7 0xb1a284c5090e3d 0x1c7e1ba86b98d72 0x1dc200fc01f036d) (w 0x117c24347718d6e 0x1e6e3cd8490900b 0x1072403c5bf0a89 0xb4124429b8536))) (q (q (w 0x80c08781c68493 0x202e08881ca9013 0x1d6a406c14b01d9 0x1bf4228475b885e) (w 0x203e2d385f48dfb 0x1dca080c2370201 0xab41c2477381a2 0x117c304435d86ba)) (q (w 0x117c36b4609880e 0xadc38146d787da 0x20460a9847a8e07 0x108a1d0c3a10b99) (w 0x185c24648138bb2 0x205e2ec8428902b 0x1e2e1f6878b08ed 0x20661ba86bd05c1)))) (q (q (q (w 0x1842323c3cf0c8d 0xaa4215481b8da2 0x10e2638042903b 0x402263c4070919) (w 0x153c11841018472 0xa54125481f8942 0x205625a88149043 0xe8a411c5eb08a1)) (q (w 0x40416b43d987b2 0x209620684868203 0x209e17286b5076d 0xb3a306c60d0845) (w 0x20ae1768829846e 0xe6a080c2ed0201 0x89a416c3890786 0x1a9424447e98fd2))) (q (q (w 0xbf4163482f88be 0x1e2422a42fd85f2 0x20c63e884508f13 0x72422a86890bd5) (w 0x69a41ac1931067 0x1adc16248378326 0xd3c10286909073 0x87c3aa84888d23)) (q (w 0x20ee1a787728eab 0x32a41ec6eb034d 0xb5a41fc49102ea 0xe62420c0950472) (w 0xb8a3e8c4530fa2 0xf4c22947898f12 0x115441c85ec9087 0x211611b82d29073))))) (q (q (q (q (w 0x1242423c085034d 0x16ac2c5484986be 0x212e17787a48b57 0x1172426c2050911) (w 0xa14200484f85e6 0x214e06c838090a3 0x64c42ac2050391 0x216629b871690af)) (q (w 0x1e4169485b8b8a 0xba43da485d834e 0x20ce218883290bf 0x1b2a430c36504a9) (w 0x89a352c45f0d4a 0x20f416445f18be2 0x218e102821e907b 0x10a2432c1550805))) (q (q (w 0x1abc24648678312 0x4c608181308d5f 0x882434c0d10ac1 0x1c34162486b81a2) (w 0x87a437c31510db 0x34c2b048718312 0xcdc24a847890e7 0x21de0f2821e90eb)) (q (w 0x6da43cc4ff022d 0x74c2f1487b83a6 0x21fe34981ca90fb 0x15f2440c21103d5) (w 0x20240e581ff00d6 0x5c420e4883838e 0x221607c81b4883b 0x1e22443c2430eed)))) (q (q (q (w 0xbe41354789856e 0x594089488984fe 0x1a9a1ddc3b70776 0xfb43e8488b83ae) (w 0xa7e157829e8fa3 0x223603f808703d1 0x9ba3b2c3150ec9 0x69a447c2ad0562)) (q (w 0x64253456f8ade 0x69c0d68193032e 0x1ef407748918586 0x144c25784f30142) (w 0x52c23b48938a2e 0x5d414e841a912b 0x1ba444a81a482eb 0xb4171429d8d16))) (q (q (w 0x17ac29b86850396 0x92a44ac0a10bee 0x14742344897851a 0x15ac309848a9133) (w 0x226e1f6839a8ad7 0x6e244ec4610bc1 0xba434d489f8132 0x1b1636282e08d37)) (q (w 0x21120eec12303b9 0x62c43948a185d2 0x1e8e3d183b89147 0x229622f834f0f05) (w 0x114a453c23705a9 0xa0c1d148a987aa 0x11618980449157 0x692377c0790ddd)))))))) (q (q (q (q (q (q (q (w 0x11942b346df8dbe 0xa342178730915b 0x16d43c147e18fc2 0x20a617488288b6b) (w 0x1e7a457c1d30371 0xf143cb479f878a 0x1f761e287dc9163 0x1b8a3d2c2ed0f49)) (q (w 0xf0c3dc46e38796 0x1f4e1e287d28f73 0x1c622f3c4950bcd 0x9d43fb471981a2) (w 0x1f461e787d08fef 0x1c220f9c18503e5 0xc7c3e54709878e 0x7e613a81f88f97))) (q (q (w 0x9aa370c0e50dc1 0x11f2459c3090626 0x69245ac1f70686 0xe6a45bc193097a) (w 0x1c2445b85b9083e 0xe2408583c70252 0x22ee07581a89173 0x22f616386eb0359)) (q (w 0x21fa45fc479060e 0xee243fc6890d0a 0x57c0ae87378e6e 0x1144407837a82bf) (w 0x14542cb8356901f 0x9ac18782c49183 0x72a461c1e9103e 0xb12462c09f0336)))) (q (q (q (w 0x1a2c35b831f0af2 0x231e0b284148af3 0x232625084cd0111 0x16ea465c14501e1) (w 0x1af433d472f8e5e 0x232235ec31506e6 0x10a2466c09f0142 0x2092467c15b02ca)) (q (w 0x51c2e54825885e 0x1152468c4230852 0x1e1c246470f8e1e 0x9ec1f886d88f0f) (w 0x121a469c39d0736 0x122246ac46506a6 0x158c12548339066 0xd4c1aa86d891af))) (q (q (w 0xde413a837491b3 0x12bc280811491b7 0x237e28d859291bb 0xe2420383c30f45) (w 0x238e25084c091c3 0x3bc472c4af09ed 0x144c27f811291cf 0x23ae1aa848c91d3)) (q (w 0x159c16682fb1131 0xc2438f42cd8d6e 0xd3c246471f8692 0xac14687229133) (w 0xdcc00b822b00d6 0xb1c16282df0cf6 0x185c35b85850b4e 0xd3c15b86110c26))))) (q (q (q (q (w 0x89c0ff87f291db 0x3443ff48ef8442 0x55c0aa80c48fff 0x69c00a88e682ab) (w 0x5040fd4157834a 0x4f429c413f827e 0x14e60e981b48283 0x15a2473c06b1191)) (q (w 0x227a478c34d0692 0x1564125489f83a6 0x1d642fb48f38ad2 0x42c39c47599086) (w 0x23de22f868e91eb 0x1b6247cc4070dad 0xf8442748fb87ea 0x86610c85dc909f))) (q (q (w 0x16822eec10b0259 0x23f607285070dd2 0xb8246bc1e911ad 0x129c17148ff813e) (w 0x17ac29b876e9203 0xb740e6476f8bee 0x241611487d09207 0x23e2360c6c1043d)) (q (w 0x1f1c38b48f98786 0x1c1c2fb85370216 0x238c01a47c78bd6 0x91c050843291c7) (w 0x64609181908867 0x129a424c1fd1091 0x14dc481490780fe 0x8142fb87c70ede)))) (q (q (q (w 0x14642e847c78216 0x242647883729207 0x141639e85050f2d 0x55a39ec45f08e1) (w 0x23d40d381c900d6 0x1d4c2dd81110326 0x12f429b845f0e86 0x23dc308868b0c32)) (q (w 0x1a2c2dd490b840a 0x1b62486c45f0b7a 0x692487c3f107de 0x39444d491181ca) (w 0x6540d2489b8712 0x3840c0812e9227 0x39c116839c922b 0x434123879e922f))) (q (q (w 0x246610087ee8f3f 0x2096146882505bd 0x10aa48dc40d0851 0xbe4237491d8312) (w 0x118c238491f88c2 0x248e1cb81a49243 0x87a492c45f0f05 0x8a43824927830a)) (q (w 0x24ae176837e9253 0x10aa058c1e30161 0x9d421141e384ea 0x17b434583f308de) (w 0x20ba237c5f30bb2 0xfb4211492d880e 0x81c1008516925f 0x170e2e1868e9263)))))) (q (q (q (q (q (w 0x1f743c4468f880e 0x15e615b85789267 0x24d60d680df0b19 0x69249bc29504d5) (w 0xee249cc157028a 0x101c3c1893b885a 0xa9e18c82a6927b 0x21fc49fc0a10951)) (q (w 0x7fc289487f918a 0x87c09287389283 0x10ce08884329287 0x25160b081690771) (w 0x10a245bc0e5116d 0x38428b4947852a 0x4b24a5c51d1293 0x25361258027005a))) (q (q (w 0x253e14b828f0851 0xb7c4a8c02b11cd 0x17ac34282b70f1e 0xfc446c495388ae) (w 0x1214214842503f2 0x4ba0fcc201040e 0x1dfa4aac00d01ce 0x119446a85e1081e)) (q (w 0x129428a850300e2 0x1a5c4a6855b0ac6 0x20944a3477f8056 0x1a1416f86970efe) (w 0x255e47982e28eff 0x158c4a68897128d 0x1e3c16f802b03d2 0x1a142fb850d056e)))) (q (q (q (w 0x115c2f985d90bd6 0xb124a3c78f013e 0xbe43fa4959903e 0x1fd62ab826b0462) (w 0x91c09680230f11 0x115c2fb850d021a 0x67c0f0821e8f13 0x8ac3ed82c492b7)) (q (w 0x24ce12389328fb7 0x257628d8593064d 0xb7a4afc269064d 0x11843874897912e) (w 0xc242b44961861e 0xb7c46d8375051a 0x1c8a4b1c2b706f2 0x67a4b2c10b118a))) (q (q (w 0x56c08b41e183c2 0x4aa4b3c12b025e 0x163c1934969805a 0x640c4812e8b1f) (w 0x45a4b6c01112d7 0x232c078812d0276 0x42446b496f92ce 0x14dc10287c7039a)) (q (w 0x1a1417182930bee 0x25c615b84570bd6 0x42c2ee88cb0255 0x25ce25788d709ee) (w 0x25d609588cb0259 0x207a4bbc279103d 0xed40e649798022 0x165c1ab82051066))))) (q (q (q (q (w 0x25ee14984a511ae 0x25f63ec87f30ac1 0x194632684470ca1 0x1b624bfc0e50359) (w 0x9aa4c0c805052a 0xd4c1aa845f0af2 0x261607481ac9307 0x122c24682fb126d)) (q (w 0x261e25789379262 0x20143c881691301 0x157c3f9877e8f23 0x1c42f083890496) (w 0x1a5c3ec86cb094e 0x9a434282df0056 0x1e3c2f582b705f6 0x17cc2ec85f70a1a))) (q (q (w 0x2606116827908ae 0xd410f89151261 0x13143f9897d019e 0x163c3ec826b0a3a) (w 0x384094458f8a22 0x140449b87f3022e 0x6243bf49378fb2 0xa5412188eb040a)) (q (w 0x1f94125458f8b1e 0x15a40f4855900e2 0x201422f829504d6 0x26042c7802b0d2e) (w 0x1a5c2fb850d0a96 0xb1c13c85f30bb2 0x17ac34282df0056 0x1adc164822d0f1e)))) (q (q (q (w 0x163e15b84570bda 0x188431a84950dc9 0x1dfe312862d0c6e 0x1c4257818912b5) (w 0x87a3f2c3890bc2 0x61c094811702c2 0x13141c98967006a 0x1c42b185e10a06)) (q (w 0xac3f288d70496 0x256e34282df0fcb 0x70c0cc87f3043d 0x12bc46b83890bc2) (w 0xb7c015895b013e 0xadc13482fb0d0a 0x14342a585eb0f1e 0x256e11684570bee))) (q (q (w 0x27c4c0c4470c4d 0x262e22186309313 0x26240f4826b0486 0x263615b82df0056) (w 0x178416681e510e1 0x1564038824b0712 0x152c135856903d2 0xb1c13c85eb0bee)) (q (w 0x1adc164822d0056 0xb3615b84570bda 0x115c2f985d910cd 0x256c1668295051a) (w 0x17b435b82c70592 0x1a1416f878f0b1e 0xb3615b84570bd6 0x263e146829510cd))))))) (q (q (q (q (q (q (w 0x83408381690f2d 0x178423187f3043e 0x147429e81e900e2 0x1c1c1c4824304d6) (w 0xa54497420d8056 0x2594106453d851a 0x23ca106c02b0486 0x256c166820d0a7a)) (q (w 0x17dc29b854b0b1e 0xb1c13c85f30bb2 0x17ac34282df0056 0x1adc164822d0f1e) (w 0x83615b84570bda 0x235412583b10bc1 0xb3634b826905f6 0x25f44b780cf0069))) (q (q (w 0xb3439683270486 0x153427c84c50b22 0x155c2aa855109f6 0x207c11880710a9e) (w 0xb7c01582790d2e 0x27c40f42cd8d0a 0x9e42fb850d059a 0x17ac34282df0056)) (q (w 0x25b43c782b708ae 0xb3622b85f70a1a 0x140c09483b5022d 0xa54238826b0296) (w 0x183c22f813b0302 0xb341878791100a 0x1a2c2fb850d0fb2 0xac13c86970bda)))) (q (q (q (w 0x115c2f5868505be 0x263208bc78f056e 0x2624188897912d6 0x9e42fb850d0efe) (w 0x17ac34282df0056 0x18dc3c782b708ae 0x263c3964117822e 0x143408b830f12da)) (q (w 0xb7c2f985d90bee 0xb2413c85eb0d0a 0x115c2f686b7058e 0x20842464117856e) (w 0xbee25880a2859b 0x25e4085872b103d 0x45e106811689f7 0x23aa106c1e9130d))) (q (q (w 0xa3414a83790436 0x140e3ec817b0db2 0x154612181070db1 0x23ac10388790a25) (w 0x4b42a888f3052a 0x163e3ec89150a06 0x71428b80e10255 0xa54475820b0412)) (q (w 0x27c0f484af1166 0x1a5c2fb850d0b1e 0xb7c01585f50b4e 0xadc22b85eb0d0a) (w 0x140a2c7c3090f1e 0x21cc01a45038302 0x1cae12188b3098a 0xd426284c3126d))))) (q (q (q (q (w 0xde447580d3040e 0x1cac479828d052a 0x1a5c2fb850d0a06 0xb7c01585f50b4e) (w 0xadc22b85eb0d0a 0xd62c783090f1e 0x130e28980e10eb1 0x16c1058209038a)) (q (w 0xa3414a837911d6 0x238c0f484a91166 0x1a5c2c78035013e 0xb7c01585f50b4e) (w 0xadc22b85eb0d0a 0xd611682790f1e 0x14743f2887708d1 0x19dc4a3405b931e))) (q (q (w 0x16c04f81e91166 0x152c11680350312 0x17cc2ec85f70a1a 0x1a1416f802b04f2) (w 0x1e3c15b84570bd6 0x28a01ac3150612 0x22cc39684df0006 0x13ea02dc30904f2)) (q (w 0x1cb4479805b0006 0x17dc2868035131e 0xac13c85f30bb2 0x115c2f5868505be) (w 0x45c184878f056e 0x17b435b82c70592 0x131a01ac2b708ae 0x1c8a08bc93d0aee)))) (q (q (q (w 0x131604183110642 0x4ba26fc00d0fcd 0x62427dc00d002a 0x13142bbc9530a07) (w 0x1ac102848d052a 0xb7c01585f70a1a 0x1a5c3c782b70d0a 0x1fca2c7c4570bd6)) (q (w 0x1ac27d82fb85f6 0x163c395c4a70056 0x143401a806b0fb2 0xb7c01586970bee) (w 0xadc22b85eb0d0a 0x14342bb47918f1e 0x129a2bbc4570bee 0xac03585770106))) (q (q (w 0x115c2f5868505be 0x15923f2c78f056e 0x131428980e10486 0x71423481290bc2) (w 0x8740ff82030386 0xc8c18880bd056e 0x20c25784a903d2 0x6240e1c02b00d6)) (q (w 0xd43c887e50aee 0x17dc286854b0f1e 0x115c2f5868505be 0xa54211421d856e) (w 0xac2534311851a 0x1a143f3c2df0f23 0x5f60be85129043 0x6b2439c0df0359)))))) (q (q (q (q (q (w 0x21c48348778032 0x9e443b820c90f3 0x218a106c2c910e6 0x1caa43bc4af0fe6) (w 0x1cae3ec806b0056 0xb1414a801711ad 0x8143e3858f091a 0x143401a806b0e56)) (q (w 0x1a5c2f686b70bee 0x17ac34282df0056 0x163e3c782b708ae 0x122c14a846504d5) (w 0x2354396472b891a 0x207a3e3c243080e 0x12f404f823301ca 0x1a1416f802b0bee))) (q (q (w 0xb2413c878f0bd6 0x17b435b82b7058e 0x1f6443b48eb88ae 0xb7c01585f70a96) (w 0x1a5c3c782b70d0a 0x1fc04384570bd6 0x38c47547d98b1e 0x20842f548778466)) (q (w 0x20863c782b708ae 0x3940c980df0d19 0x23ae0cb81a68d1b 0x17dc25e80e31042) (w 0x65c106482188ae 0x17dc25e88210352 0x1a1416f802b0d2e 0xadc163878f0bd6)))) (q (q (q (w 0x83622b85ed0d6e 0x834410c02b10f1 0x1e3c15b868505be 0x21da106c4570bd6) (w 0x1f6422b85f7097a 0xc2106c58f041a 0xa5428e458f809e 0x10c43b6848703c2)) (q (w 0xac07184a683c3 0x4417d812e8edb 0x1db40d481950f22 0x12f428682fb8056) (w 0x17b435b82c90bee 0x115c2f5868505be 0x8c23b6c78f056e 0x9e419385930aa6))) (q (q (w 0x12f4475876c8aa7 0x1db601a84570bee 0x1e4618f830f0ad1 0x4aa0bec18302f9) (w 0x144c0be815b11c6 0x9944af41838952 0x1b740c181288fb3 0xb7c410876c8dbb)) (q (w 0xadc22885eb0d0a 0x1ac25348778f1e 0x21dc3f2876c920f 0x1f961da84228edb) (w 0x21de16389770591 0x2562441c10b1105 0x8ca48ac2650fb2 0x21da119c08701c6))))) (q (q (q (q (w 0x1b8611982b70dc2 0x24560f485951229 0x144a49bc0e50b41 0x178410f81e50406) (w 0x220c06a838b030e 0x64c2d080df11de 0x12bc15b88ef89d6 0x1b8449b80850952)) (q (w 0x152c050809f0466 0x1adc2fb84bd0a6e 0x251e22b85eb0bda 0x2cc47180cf017d) (w 0x207c132826712e6 0x17ac15b81c3058a 0x17dc273850d0a96 0x138422b85ed0d6e))) (q (q (w 0x2ce050809f0952 0x71e0e381e50bc1 0x2ca0f2c1c5043d 0xb140ff881f04fa) (w 0x17ac15b81c3043e 0x1adc2fb850d0a96 0x28404f84570bda 0x115c2f5868505be)) (q (w 0x6243c78953056e 0x1db43c78947006a 0x7fc26140b3841a 0x152c10f81c50406) (w 0x115c05984a90bee 0x1db43c7809f0142 0x20c2bb40b38312 0x1e3c4a380350166)))) (q (q (q (w 0x23ac17d40b38eda 0xb7c2fb84bd0a1a 0xadc22b85eb0d0a 0x1b820e1c2c30f1e) (w 0x1e3c0e1802b013e 0x17b435b85f7097a 0x115c2f5868505be 0x4b20e1c2c3056e)) (q (w 0x34c25388e303ca 0x17dc286854b12c6 0x21c25485f50b4e 0x1a1416f802b00d6) (w 0x1e3c15b84570bd6 0xadc0e182c90312 0x4b622b85ed0d6e 0x21c40f827306e5))) (q (q (w 0x4b416382c500d6 0x17b435b85f50b4e 0x17ac34282df0056 0x2cc3c782b708ae) (w 0x254a0e1c21d025b 0xb141ba801701a2 0x17b42fa86b70b4e 0x2542106c2b708aa)) (q (w 0x1a1416282df002e 0x1e3c2f685eb0d6e 0x83210ec2b708a2 0x2cc09680350386) (w 0x12f42d084a6825b 0x1a1416f802b0bee 0x1e3c15b84570bd6 0x12f44bf808700fe))))))))) (q (q (q (q (q (q (q (q (w 0x4b422b80e50bee 0x254c0c489548387 0xd409680b3062e 0x115c2fb850d0386) (w 0x4b410680b2825b 0x1fca01ac1c3006a 0x9c4b440b3832a 0xa4011812a825b)) (q (w 0x87a096c12d05c6 0x164c19388470166 0x2ce28e851b1262 0x87c110818701a9) (w 0x17220e1c0df1262 0x2cc1ab420d8952 0x1454215859706d6 0xbf443982790b96))) (q (q (w 0x6244a782c70592 0x9f613d842a8167 0x130e39682fb84e6 0x78e4ae827f03c5) (w 0x78a270c9810c6d 0x9aa0f1c94f05f2 0x172a13ec70104fa 0x15841b7842b04f6)) (q (w 0x9f4446812d01be 0x253c2f586850a1a 0x17cc2ec80b30312 0x152c25e85ed0d6e) (w 0xd2415b84570bee 0xb141b685608a37 0x17b435b81890a36 0x87a28dc2b708ae)))) (q (q (q (w 0x12160c48867090a 0x13b444681c30259 0x1214139826b0a3a 0x78c27082c506a6) (w 0x253c05980850a36 0x152c01a82b70312 0x1adc2fb84bd0a1a 0x17642f586850bda)) (q (w 0x7a2059c4570be6 0x6a41168889032e 0x39416382c90a7e 0x13b61498900890b) (w 0x6a4242822d032e 0x121607282b70592 0xfc429fc1950db9 0xe243e982ff0bc2))) (q (q (w 0xb8c14988d704d6 0x1fc043822b094e 0x1adc3408485111a 0x39409684bd0bda) (w 0x17dc28685eb0d0a 0xc9a2bbc2b708ae 0xb143ea82f911e2 0x223425485950aee)) (q (w 0x1214042808700fe 0xadc05980e5025a 0x17dc25e850d006a 0x1a142f686810d6e) (w 0x1ca059c4570bd6 0x12f441b4073813e 0x24541ab43278bee 0x17840e182ff0b3e))))) (q (q (q (q (w 0x168406f88830aca 0x17b435b85370a96 0x12bc44680850bd6 0x176c03f84a109d2) (w 0x8cc15b8193112a 0xd422b85f7097a 0x24dc01a851b0166 0x115c2fb84bd0166)) (q (w 0x70e4a7826a8167 0x13a6147829710cd 0x6b4071851b8e5a 0xb1c16482fd063e) (w 0x17cc2ec85f7097a 0xadc22b85ed0d6e 0x12a427687908aef 0x1fc04382b7025a))) (q (q (w 0x11dc13d81c289db 0x1a2c3e087f312c2 0x115c2f985d90bda 0x11dc13d851a8387) (w 0x17642f6868b12c2 0x21c16184570be6 0x146e01a80b30aee 0x164e14980a305c5)) (q (w 0x2234003826b09b6 0x1e03f8087056e 0x62410f893106ad 0xc5428e85150b2e) (w 0x152c274831f05f2 0x115c2f985d90bee 0x146c16284ed01be 0x17dc28680350aee)))) (q (q (q (w 0x1adc05985eb0d0a 0x136e15b84570bda 0x1f4c2f083f90a7d 0xbfc17188d70712) (w 0x1fc00384a704d2 0x1f2c0968485010e 0xd415b84db01ca 0x1adc2fb84bd0a1a)) (q (w 0x17ac34285ed0d02 0x23ba134c0b308ae 0x1e1429b854b062a 0x12bc2f585ed0d6e) (w 0x22542ed807f0952 0x12f411982b70326 0xb12242c4570bee 0x223425784850386))) (q (q (w 0x2cc01a85db00fe 0x12f411985ed0d6e 0x115c0c988950bee 0x64c4888269056e) (w 0x115c2fb84bd04d2 0x70e13c88c08167 0x70a119c18903c5 0x24c43f741c389d2)) (q (w 0xb8c0c087f3076a 0x28c4b3812f0256 0x140400180190022 0x147428a84d70e5a) (w 0x17dc28681c306aa 0x17642f586970d0a 0x9e401a82fd0be6 0x17b435b82c70592)))))) (q (q (q (q (q (w 0x13da0c0c2b708ae 0xa44ba82310aaa 0x414982e30046 0x9a6000872d0387) (w 0xb2417e82790302 0x143435b8685058e 0x115c2fb85ed0bd6 0x6060598035056e)) (q (w 0xdb4242c1890ac1 0x17b435b82c709af 0xd40c082b708ae 0x136e19081e28303) (w 0x8cc276c0bd0ac1 0x115c2f985d90312 0x195c3c4881e8467 0x111c31d807d0886))) (q (q (w 0x5c31684950dca 0x19440c4863705f6 0x1adc15b8233058a 0x115c2f985d90bda) (w 0x13ec26142338c6a 0xb1427681e285f7 0x1cb2261c18905f6 0x1f426244ed802e)) (q (w 0x143415b84c2898b 0x17642f686b70bee 0xd541a984570be6 0x60405980350466) (w 0xd340c482fa8467 0x135c16242fb8692 0x17cc2ec82b705f6 0x17dc28685ed0d6e)))) (q (q (q (w 0xd40c0823308ae 0x8ce27488c08303 0x7a217dc09f0e15 0xd54134826b12da) (w 0x14dc119820505f6 0x17ac34285f70a1a 0x4aa261c5f30bb2 0x23140f480190022)) (q (w 0x9e417e84c289af 0x1adc15b82c70592 0x8ca261c4570bda 0x25d228dc5f30bb2) (w 0x14fe0848027804e 0x284084802705c5 0x92a013c4f1094a 0x135c2a684f18216))) (q (q (w 0x8c427c854f0a7e 0x143429b82670fea 0x115c2f686b70bee 0x28440f453f802e) (w 0x99c29f82e300d6 0x1a140598035056e 0x14fe00b84570bd6 0x27c46284f105c5)) (q (w 0x166c013855d000a 0xadc29f83570b2e 0x143429b80b3006a 0x115c2f586850bee) (w 0x1ac40f44f1802e 0x99414981c305c6 0x143415b801709e2 0x115c2f586850bee))))) (q (q (q (q (w 0xd405981810986 0x62426d88c08987 0xb142f985d905f2 0xadc22b85ed0d6e) (w 0x17cc2ec84c309d2 0x25c2261c03508ae 0x17dc29b820505f6 0x152c43844db88ae)) (q (w 0x13c622b85f7040a 0x88229fc20510e1 0x13c426140bd817a 0x6642f044c38302) (w 0x49c3e2817c8a9b 0x71a093c4a911c6 0x137c044417d8332 0x9cc1bd41c7918a))) (q (q (w 0x23240f480d104d6 0x52c078455d802e 0xa4011897481e3 0x92c171402385c6) (w 0x13d414980228aef 0x22426684d10a22 0x8e34280050002 0xb8c2e4c29311e5)) (q (w 0x164a328c685120e 0x13f428085150962 0xc006801512ce 0x12c601186850ca2) (w 0x232a2a6c4630a99 0x1344096878909ea 0x2cc15b80891192 0x17ac34285f70a1a)))) (q (q (q (w 0x241c17144d188ae 0x70e13282930386 0x74227ac3150e05 0x9ec23b45938152) (w 0xd241a684ed0ca3 0x17b43458315006a 0x1b7615b886f08ae 0x11dc13d8269103d)) (q (w 0x20c19182c512c2 0x2cc01a82b700fa 0x1a2c35b85f70a1a 0x115c2f586850bda) (w 0x1b9632888c08dc3 0xb1434586dd006a 0xadc22b85ed0d6e 0x1c2c17f84728e17))) (q (q (w 0x115c2f6868b006a 0xadc16280170386 0x17dc28680b3006a 0x17ac34285ed0d6e) (w 0xa4c46041c388ae 0xadc473870b85c6 0x115c2f586850166 0xc7c01a82f90dba)) (q (w 0xbe418f80230a06 0x2cc01a82b70386 0x115c2f585f70a1a 0x71409441c38dc2) (w 0x13bc3f980f1043e 0xa4c25084af05c6 0x165c2188357112a 0x9c4b0847308ee))))))) (q (q (q (q (q (q (w 0x1f404183230f82 0x152c0598035056e 0x17b434585f70a1a 0x1b7422b85eb0d0a) (w 0x258437240278386 0xb8c149868b0dba 0x1adc1628017119a 0x70c01380b30bda)) (q (w 0xadc22b85eb0d0a 0x233438540f1806a 0x17ac34280b3056e 0x9c0e186dd08ae) (w 0x3c418f803505f2 0x115c2fb850d0a06 0x20bc3a98930804f 0x1b417185e10762))) (q (q (w 0x1a1434584d111ce 0x12c41aa851d0046 0x17dc286845f0af2 0x2cc1a986e10bd6) (w 0x17b401a8027056e 0x17dc286850308ae 0x8e01384f108ae 0x13d401a82fd0a35)) (q (w 0xadc01182c7063e 0x9e22b85ed0d6e 0x1adc011896d0591 0x115c2fb850d0bda) (w 0xd5439640f1856e 0xbf416480f1004e 0x8c163831f006a 0x115c2f686b7056e)))) (q (q (q (w 0x9e10185168047 0x9cc03e82690ab9 0xc5c1bd82c7058a 0x143405982b701a2) (w 0x1a142f686b70bee 0x115c2fa85a70bd6 0x130c01a8349069a 0x13b416240f18046)) (q (w 0x17b435b82b7058e 0x130c01a8349069a 0x24720e1c02308ae 0xb140e1827304f6) (w 0x17642f686b7056e 0x23420e1c4570be6 0x14742e7810b118e 0xb2413484d6838b))) (q (q (w 0x22cc26a81c5038e 0x3c40e1836b0626 0x130c1a6834f0692 0x1a142ec80230302) (w 0x17cc29b850d0d6e 0x115c2fb85ed0bd6 0x8e0598035056e 0x3c62a887cf0251)) (q (w 0xb8c14988f30db2 0xe5c1fc812d11ce 0x2584239847708c6 0x17dc28680b3006a) (w 0x1c1c34287cb0d16 0x1adc162822d0bd6 0x8c15b84510bda 0x245c1c489668303))))) (q (q (q (q (w 0x224000800d002a 0x67407885168003 0xe6c23683f90bc2 0x1eb2006c3890e0e) (w 0x60427a40f188da 0x60438141c3862a 0x71617c88c08303 0x9a61478297125d)) (q (w 0x17b43e58035038a 0x70c22b85f30bb2 0xe620e1c0230302 0x7161c4800d0fc6) (w 0x626784ff0001 0x1428e800d11e5 0x1c40788470801b 0x117c342800d05c6))) (q (q (w 0x1c43c68956801b 0x24c42b38489033a 0xadc00680e10726 0x1a2c34085f70a1a) (w 0x117c2f586970d0a 0x17b43e583550a3a 0xd417c802308ae 0x714479400d800a)) (q (w 0xb24035806d05c6 0x143415b8005001a 0x1a1434086b70bee 0x1f2c1aa851d0bd6) (w 0x70c0c082f90046 0x3622b85ed006a 0x12a4096839708e1 0x3400082c9045a)))) (q (q (q (w 0x70c1aa845f0ad2 0xd415b818105f2 0x1adc2fb850d0166 0x17b43e5868b0d02) (w 0x115c2f586850046 0x4a40b085128003 0x4b40c184a9043e 0x1f4041839707f2)) (q (w 0x1f043cc82c508ee 0x8c15b80010646 0x1adc2fb850d0a96 0x17ac34285ed0d16) (w 0x42c2e4400188ae 0x1404f88c505c6 0x1f2c2fb8537056e 0x210c2f586850bda))) (q (q (w 0xd417c80230002 0x144c0828758801b 0xe3c1fc854d0306 0x210c2fb850d0bd6) (w 0x4b42fd80f18952 0x1a2c34085f70a1a 0x210c2f586850bda 0x60403e80830fda)) (q (w 0x1adc15b82c7058a 0x442185ed0d16 0x4b407841818046 0x1a142fb850d072e) (w 0x1cba078c8430bd6 0x17b40c1c68b0d02 0x80c0b5419d9086 0x1fcc14c8297020a)))))) (q (q (q (q (q (w 0x12a425787910a26 0x28426d870a820b 0x3841c9854d020a 0xadc11680f1033a) (w 0x1a142f687cb0bee 0x8c00088430bd6 0x3401a82f9062a 0xfb401140018302)) (q (w 0x1a2c34080010ec6 0x601188430bda 0x1404f89650aed 0x25340ae8516801b) (w 0xb8c0cc81cd01c2 0x2254084812d0f3e 0x156400684a90142 0xd341a488f10a3a))) (q (q (w 0x1a142fb850d0a6e 0x3642185eb0e0e 0x1e7c3ed891712c9 0x14dc15b83890ff2) (w 0x17b434086b70bee 0x8c42185eb0e0e 0xa2c0aa840081e3 0x4160fb80c508fe)) (q (w 0x5ae01a834f09c1 0xb14116822b0019 0x1adc0118035056e 0x6060b584570bda) (w 0xd415b822d0019 0x604189816b0046 0x71c4638866801b 0x13542e7800d0592)))) (q (q (q (w 0xdac18988b30a3a 0x5ac0788181062e 0xadc1a6834f0692 0x143429b80b3006a) (w 0x17642f686b70bee 0x18d2006c4570be6 0x7e410f40f18002 0x17b401180350312)) (q (w 0x17cc2ec85f70a96 0x166a0b5c4e108ae 0xd5c10181ff027a 0xb2421a88cd0392) (w 0x8ac3ed80e701c2 0x2cc15b895d0faa 0x17dc29b80010046 0x115c2f686810d6e))) (q (q (w 0xd417c816b001a 0x101438486308003 0x6ea073c4910886 0x8440f781431022) (w 0x18dc24a80e7042e 0xd1c05986250c5a 0x17ac3838023006a 0x1e4078816b001a)) (q (w 0x17b435b82b7058e 0x12bc4a4402388ae 0x39e19082328167 0x2078c2830b99) (w 0x115c2f985d909d2 0x3407380350046 0x8c17c85f30bb2 0x5ac29f803508ae))))) (q (q (q (q (w 0x622b85f70a96 0x10412d400d8c46 0xd634584768047 0x17b2073c32d04dd) (w 0x5ae1f68451006a 0x1efa0c0c1931129 0xfb448f88c1051e 0x70e0c0888c833b)) (q (w 0x17d42d380450e59 0xa740ab41c588a2 0x55c0a2827c838f 0x64c0c081a5111a) (w 0x17dc25e8001056e 0x1fc22885f30bb2 0x8ce2ec842483f3 0x70a13ec3890735))) (q (q (w 0x2843e441c3856e 0x80c17d87a90952 0x1f043f485168533 0x1572196c29905fb) (w 0x1006171806b0142 0x159c23483f908ed 0x4541d9851709da 0xbec462820303fe)) (q (w 0x13fc04480050336 0xd34478851d099e 0x34400b868b0692 0x15840ae82208113) (w 0xfe632d819b85fa 0x70c14c82fd0c9d 0x17dc29b854b07f2 0x1adc16280170d16)))) (q (q (q (w 0x1c0c15b84510bda 0x233404482e28533 0x196a1fcc1c305fb 0x11dc327446988ee) (w 0x1adc162827b0d16 0x34417e446d856e 0x147431a8627065a 0x1a2c1a4834d11e2)) (q (w 0xadc35b82c5002e 0xb1413d803485fb 0xe9a01ac2b70d6e 0x692196c0f907ca) (w 0x11cc07784b18862 0x196c23483ed07ea 0x18d21fcc3f90c9a 0xd431a44c388e6))) (q (q (w 0x152c00081a105fa 0x17ac34285f70a6e 0xd638184510bda 0x13cc14c80d107f1) (w 0x4478826b0a3a 0x12f429b8349069a 0x17ac342868b0bee 0x17b435b82c5002e)) (q (w 0xd438182b708a2 0x11a40fc846c8533 0xd414c822b04f6 0xb143458349069a) (w 0xadc22885ed0d6e 0x74c00640358e06 0xbf622386368533 0x5ac3174035806a)))))))) (q (q (q (q (q (q (q (w 0x11a64b088c087f3 0x12842a7819d0461 0xa4c171806b0142 0x17642f586850d16) (w 0x1adc16280170be6 0x1c0c15b84510bda 0x194401a862708d2 0x17b435b82c50d16)) (q (w 0xe9a234c2b708a2 0x91c4bd446d87ba 0x11a62348634899f 0x6940ab8145043d) (w 0x13561d9811489a3 0x1e4006887d07f1 0x11da1fcc4690e06 0x189421884699246))) (q (q (w 0x9a446044db8986 0x17cc2ec80350456 0x11442f686b7058a 0xf743184269856e) (w 0xa5c06e83b70756 0x23041f581a50526 0x18bc218842d08ee 0x12f401a84c30c4a)) (q (w 0x17ac383868b0bee 0x17b435b82c50452 0x341fc82b708a2 0xb14345865104d2) (w 0xadc22885ed0d6e 0xd417f84c2806b 0xd622885ed0d16 0x18d2134c4b108e5)))) (q (q (q (w 0x228c30d4035806a 0x203c150825b0082 0x8a40d082410112 0xd341a482f50802) (w 0x68422782d906d2 0xa5c34e898a8113 0x5640f743f98526 0xfac1f8847b0a2e)) (q (w 0x10ac06782aa8803 0x3b40a48145017e 0x15cc27784010736 0x12a425084af0332) (w 0x41c489330ace 0x1a042fb84e70342 0x17cc2ec85eb0e0e 0x1f4162822b002e))) (q (q (w 0x115c2f686b7058e 0xc042218631056e 0x12541fc88c105fe 0xb04044862d0efe) (w 0xd40d0846b0002 0x17dc29b8637001a 0x169c2f587070d0a 0xb1411582c70bea)) (q (w 0xadc22b85ed0d6e 0x7dc0dd40898c4e 0xd40e280d10c42 0x34044862f01f2) (w 0xb14163801700f2 0xadc22b85ed0d6e 0x262a05fc349069a 0x1a5c2fb8537099e))))) (q (q (q (q (w 0xb1416380170bd6 0xadc22b85ed0d6e 0x207a0ccc2dd0c6e 0x99c2218631048e) (w 0xb1c00b86370332 0x115c2f686b7058a 0xff41374199856e 0x85c24884190752)) (q (w 0xd5c17b81bb03de 0xb8c05084a90b32 0x17ac34283470332 0x18b424a801700f2) (w 0x2fc3bf807d0c6e 0x18bc07c82c50452 0xd4235800d0112 0x17b435b82c70342))) (q (q (w 0x66615b862708ae 0x614050820d07f5 0xa5c4a782e30846 0x6641328293051e) (w 0x5c05f877f00fa 0x1a142ec82c7058a 0x17b42f585f30d6e 0x11ac15b862708ae)) (q (w 0xbf404481a1006a 0x2fe15a83848113 0x84424881750195 0x20fa065c1430886) (w 0x85c2484175842e 0x9ac11581f88333 0xd341a486250386 0x1adc1638627058a)))) (q (q (q (w 0x71615b84570bda 0x7e631080850c49 0x108c202819903e1 0x125406c83830542) (w 0x1b3c23c83eb067a 0x12542f985d9068e 0x71431681f9067a 0x17b435b82c70c6e)) (q (w 0xd415b808908ae 0xabc127867e806b 0x32e0ba80ca8113 0xd20ccc1f108f9) (w 0x179201ac637088e 0x5fc0c2851903fe 0x189c31081f70da6 0xdac18b83150c6a))) (q (q (w 0x17642fa85a706da 0xd3445984510be6 0xe920e2c447006a 0x18bc1f580f907ca) (w 0xa3c006819d0846 0x17642f6868b052e 0xbe446084570be6 0x83631a8035063e)) (q (w 0x17ca108c46b0efd 0x11e422b83eb1026 0xa3c14b862d092a 0xc1c10883211182) (w 0x714106803505f2 0x8361f6839e838b 0x1892108c0f908d9 0x12540cc41c5838a)))))) (q (q (q (q (q (w 0xbec05880728333 0x6a416480190952 0xadc0c081930386 0x17dc25e85370bea) (w 0x1ce27285ed0d6e 0x23c41a688b31302 0xbe418b84510626 0x2c631681c5006a)) (q (w 0x30c02380b70285 0xb22127c1f1018a 0xd5c13c859f111a 0x1642132c2f91182) (w 0x9943ec859500e6 0x1adc15b818105f2 0x24e44a740738bda 0xa4c171809f033a))) (q (q (w 0xbe446085eb0d0a 0x17cc2ec8035063e 0x17dc25e85ed0d16 0xadc22981810326) (w 0x714058836909c2 0x1f8c3b1419d8002 0x99e26a85e084cb 0xda401a819d00e5)) (q (w 0x71427084530162 0x64c2fb84bd108e 0xd60e284e108a6 0x50a039c0f90a71) (w 0xeea058c213041e 0xd431b419d8712 0xdd4068821c806b 0xa7a0e2c2b7058e)))) (q (q (q (w 0x50c13783670832 0x55414580b70172 0x11fc03c80c50186 0xc5431a81f7060e) (w 0xc5c31080d70c4a 0x8b443f8568816f 0x18bc3188409076a 0xa841f283df0846)) (q (w 0x8a4020825b04be 0xfac30d80b70e0a 0x18840fb847f1146 0xc5418b83130c6a) (w 0x18940e283070612 0x113c16c82f5001a 0x17dc29b83690582 0x17d42d385ed0d6e))) (q (q (w 0xb7c12085f30bb2 0x260422b85eb0d0a 0x186a05bc035056e 0x8a406982a10046) (w 0xadc162837506e6 0xb0422782d905ea 0x262a011c24106d2 0xadc0e188b30cee)) (q (w 0x8c2ed85eb0d0a 0x1a142d382df016e 0x17b42f585f50d6e 0xadc006898108ae) (w 0x15c0184023806a 0x34c3ab40318236 0x2de41082de80af 0x19c062818d03e1))))) (q (q (q (q (w 0x188208dc2b30092 0x118418141c58126 0x84e14c8626841f 0x8b4254853d0f21) (w 0x15840c5861a84bf 0x32c14bc0cd01b6 0xc1c24a835f0d62 0x10433f8630853f)) (q (w 0x15a430d8243056a 0x11dc0cd827b019e 0x8a44b084a9095e 0xb1c162821d0106) (w 0x1adc2fb854b001a 0xb7c12085ed0d16 0xadc22b85eb0d0a 0x32410b81ec8337))) (q (q (w 0x6ea064c0b50376 0xec018821d83da 0x3e4064800901f2 0x2c00a820d0c5e) (w 0x189403c82c311ce 0xc8c31080d9013a 0xcb431740c986be 0xb24114825f05eb)) (q (w 0x1894006819b0192 0x1a0435b80a1013e 0x1e3c2f985d90bda 0xb7c12080230c5a) (w 0x260422b85eb0d0a 0x6ea064c035056e 0x5d406581ef01e6 0xadc1638079052e)))) (q (q (q (w 0x115c2f686b7001a 0xa7c24a862506be 0x27431280c90c6a 0x8c01a862d0f1e) (w 0x8e011862c8193 0x8c2065c0e90349 0xb1426d847704f6 0x66e23581a1056e)) (q (w 0x97e2f58685016d 0x99407783f50621 0x66c0d282c30f22 0x176434586810002) (w 0x17dc25e81930be6 0x13bc44685570952 0xb7c01580870942 0x1adc15b85eb0d0a))) (q (q (w 0x138404f84570bda 0x66e01a80c90f1e 0x125419e81750331 0xd7c04e819b0c6a) (w 0x64c423862101b2 0x8c22b85f7097a 0xd427080c90f1e 0x12f42708193034e)) (q (w 0x8e06484570bee 0x1c8a01ac05f01a9 0x8c31b405f845a 0x7c43c981428047) (w 0x45206ac1590193 0x3cc0da417582c2 0x66608f859281e7 0x72c241820b04cd))))))) (q (q (q (q (q (w 0x2c408c419b8392 0x4520fac1f503de 0x157c125426582ca 0xb4133c1150a02) (w 0x20cc0e683b502ca 0x1a5c34282b705c6 0x14dc10283550bd6 0x401184510bee)) (q (w 0xed40b28266839b 0x814246876f052a 0xb7c01586970002 0x11442f58685056e) (w 0x18b2133c0230f1e 0x1e5214bc023069e 0xa7e0208053031a 0xe3c2f0806d033d))) (q (q (w 0xb0c39687c10e82 0x1b628e845f002e 0x29400681b90011 0x189c14c86270152) (w 0xe6400a880c833f 0x18bc3188389073a 0x17ac00082b700da 0xd541a9868b0d02)) (q (w 0x260c27c845f0af2 0x21f401184510bda 0x6da036c00d0896 0x188406c817303da) (w 0xa5c1a3806d0f32 0x1b63138299033e 0x464052c0a50011 0x5440f780b10332)))) (q (q (q (w 0x54631a88af10f6 0x3403686270532 0x18c43ee819c80db 0x834317419d8c5e) (w 0x11c40a38862833f 0x56410e41b988be 0x23dc1c5854d11b2 0x18840cf838d01f2)) (q (w 0xadc00b8083002a 0x342f586970d02 0x81417d898303d2 0x14740e680a10a6e) (w 0xd541a9845f0af2 0x17b4345806d0372 0x8c22885f70a96 0x6e611682f4833f))) (q (q (w 0x7a40cf82c90452 0x17b435b82b71306 0x14dc10282fb001a 0x28401184510bee) (w 0xbd20cfc06d039a 0x5c0f4826b0456 0xc4063420d8452 0x2402c82510076)) (q (w 0x30c05c80b504de 0x3640fb82710016 0x1314310895d119a 0xadc10682c5060e) (w 0x342f686b70902 0xd541a9834f068e 0x81417d81bf052e 0x27422885f70a6e))))) (q (q (q (w 0x67c31a80230142 0x7a2018c06d039a 0x9e413580598372 0xc438182c90452) (w 0x81417d81cd0142 0x17dc29b82b700da 0x3422885ed0d6e 0xc6011835506a6)) (q (w 0x5cc05881ed01e5 0xa640cc80a901b2 0x18b431381c50c42 0x1e41a783470f32) (w 0x101c458406d8046 0x7c0f781590226 0x92c0f480690136 0x1474280826b0e5a))) (w 0x34c5150ab6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(3,56826423871573004819561890274923945990),(6,756671264831758421),(13,8560262142083107954821),(15,103366442524805),(17,567520080482197589),(19,1819488887966720044),(24,448179028941213893224546607156),(26,47857724901377832509113738444490768392),(30,7674638256169058181253),(33,15089778950056423038980),(34,1585320400853245984),(38,887303695062114436),(43,193520556818449),(44,1012694196179084691450802356230),(45,2028481148843450010019422204518406),(47,250091091902885959773685170182),(52,1206561702165334292481934133881988208787561021473266386809577917169668),(54,30077211500800653860237053337558229046),(57,1031427681043259561),(59,118208037290131),(68,8523328114940160647304),(70,118209647976595),(73,99516339626118),(82,100615448477828),(88,12819292332),(89,250081419057316350360830394372),(91,6936816843473529828917215964094485),(94,1441203012210237461),(95,9445746397715736297617),(99,76774980719648480066453646),(100,76472675441738631404036244),(101,1387164214124494893),(106,76472675432724834878128175),(115,1013431426019328157),(120,9445872506752445677777),(128,68010194880076613185478804),(130,76472970796814341418229908),(139,7748766889280406320438367570681950),(140,7010591510958125162646),(141,5131994385304842159988531197517960),(147,6287861430526534303291327895355396),(150,846840451219166216171825692679),(152,8560118009301034106919),(155,1040432680804884615),(158,220455974060076),(159,103915929854108),(160,4648863265240792809516),(167,1153060604975915181),(168,6789226077374068719740),(170,8744747577974843482260),(171,762601289300864691053749485574),(175,886458763716739078921877053478),(177,1396146124410445839),(179,972894631258988692),(181,563016480854941788),(186,10847144917140509089798),(190,124833028297934009629335590),(192,13909236889828251312135),(193,15385147566807795408932),(200,97318457409577),(204,855785096552456327),(205,4605525882483260588770535562383588875435163654),(206,59488916409319790211123445441468104727),(222,6936804533563372576901),(225,123626574292487310632460309),(226,99515802632220),(227,69292256571961900950876581057941094406),(230,36573843393999663182307350),(231,2109625640725028670359478737354774),(234,136901613240372),(238,136351858475049),(240,63473212897509327714118333734465200146),(241,911161349451803100959029461020),(242,1441182120549867543),(244,224851335888900),(245,104466222637213),(246,103915996954781),(247,139100905971886),(248,139100905914525),(249,68725651120160),(250,76471531788648106408878230),(252,98966516178965),(263,126035128804232467466305562),(264,1040457421158785193),(265,55919497423524017543487542),(268,1661881595122647120),(273,4685968442362444513312),(279,1747442840008957956),(281,1914090322020597808),(286,1044961021926867077),(292,1468220762757849127),(294,119861197504711),(295,76472675441732034132869265),(298,122060287959175),(303,7646701179601338293755369759105045),(306,10847185470977632165894),(307,4464580491881843695671),(308,14020912673430140526628),(309,224306412503116),(318,13134568226422474448932),(323,120960709206164),(332,55919571480725637013626965),(333,139654017458350),(334,15385147558008279416877),(335,1013406134768500881),(339,12987070831176427241489),(357,37783433323421443952320532),(358,945884722154261535866699104262),(381,1396163717401862163),(382,1499262),(386,122060556427421),(392,1657384043480211527),(403,207261633257492),(409,139102919516317),(413,9445872500154570481824),(416,21475172384),(421,1824027674583752780),(430,1153045214162182304),(453,222108194734179),(464,77380587575318783771377861),(492,1121526065091354820),(526,139654017433777),(537,108211478896886720403791879),(540,1945622115810689074),(564,940927521757140267941704933426),(566,1040457421158686884),(567,13909408048608015351885),(570,68726255165481),(578,66527433138208),(583,7748766872050519959116362566647870),(592,213856219611140),(593,1878051627853299732),(594,216055242866692),(595,243207025469734916),(596,218254266122244),(597,1896066026362781716),(598,213858904293420),(599,222652312633348),(600,169333045501988),(601,3121495),(602,3514711),(603,1878069770264682516),(604,563000536660877332),(605,1391681010508931092),(606,3547445),(607,4686035998007800537158),(611,1720444883556876350),(612,3547409),(613,216057927548972),(616,6491133674458167455261598349934598),(617,3318037),(619,67963069564372894558337910142627266566),(620,3252503),(622,272379453477250400697576718356),(623,10920940888539839766533),(624,1032246),(627,3547421),(633,3252517),(637,10920940892388331790341),(639,3252519),(642,272378244514577812723161440294),(644,15532901661179784798246),(645,3481897),(646,3547433),(647,128452426897000134244352014),(648,213861052039244),(649,217707194990636),(650,216060075294796),(651,222105241501740),(652,224854020571180),(654,222657145061452),(655,218259904036963),(657,29319661241973535297241117),(658,38386973855493776128655380),(661,115154169283443240294711316),(662,2892087),(664,3137847),(667,3547447),(676,436900847075967008),(677,3547457),(680,2089311044680134223620899460161575),(681,307039356430458420304583819268),(682,3318085),(687,3318087),(688,66527433195552),(690,224307217989731),(691,1878068121400131634),(692,217709342736460),(693,38387896219722907459764274),(694,15385052987364913618985),(695,93089243672388033121927172),(700,15385147574503235821645),(702,2140029502323630850052),(704,2810153),(706,3449175),(708,12581165904211053658180),(710,93089243672388034531328006),(711,7305658333200229924999),(718,1445724206037114900),(720,169328482099236),(722,3023201),(723,3514721),(724,4612068853535994019869),(725,1544768760739938326),(726,63477898356985088577031107139026591838),(727,1153060608734363821),(729,1540298698834763846),(730,1616862093402497118),(731,3481957),(733,208915598884965),(735,3449191),(736,3481959),(737,945894393560854487196821405758),(741,37480722248671019093557292),(742,1153060608130384076),(747,33249445004553216239992870),(748,3481969),(749,544992733207896084),(750,89464348038150891925479432),(752,1860053722890649650),(753,1031425481885687956),(754,66527433310240),(755,9408979013657022890197),(756,38386863152510234679238678),(759,3121529),(760,8120565792),(764,1720444882952609847),(766,13208337187768711176199),(768,1927609368179417180),(769,1878047778421514260),(772,38388006945228844958466096),(774,1724939137671037008),(775,1720444885033271351),(803,1026913082138239016),(820,123153356210272),(823,136354743525417),(827,12618036870511105556559),(828,1720444885033271358),(829,1540282755446382614),(830,1720444882952806462),(831,8523332619641111781512),(832,3416421),(833,1607845547359404080),(834,3383639),(835,886458763716739087168616841238),(836,3383607),(837,3416445),(838,51510160846302823079829717666335080452),(839,115465624213968196416880702),(840,12655038445049581330454),(841,1540282755446104086),(842,1396149973036736534),(843,3383679),(844,118761551200389),(845,118211795656837),(846,13208364209916567396422),(847,14563606612),(848,14563606624),(849,25703686248),(850,572025880273731639),(851,1153058408301527209),(852,3468402264857574031380),(853,3121473),(854,4685909893919564873760),(855,38387453493361538668937248),(856,9408979012007419617453),(857,7932847631706153353351),(858,2941271),(859,3416405),(860,1589821251701587988),(861,15637348452),(862,37782510954693660796125206),(863,1445708813008764960),(864,20737146928),(865,3449173),(866,115465033918161135642271766),(867,235303877951580),(868,120960776315085),(869,1720444884831944759),(870,1445725306757038142),(871,1148557008301686972),(872,229256563998812),(874,945882303675396962261567692846),(875,38388006954236044078727216),(876,3320765255823988736044),(877,959366236432547972),(879,66524010659876),(881,13208440770560342286377),(883,121510330744989),(884,3416373),(885,2793781),(886,972894630654935133),(887,990910679572062229),(888,15301812329),(889,1139511872942481556),(890,454892702174281748),(891,1031427680908943508),(892,3514709),(893,138544975421525),(894,28253823080),(895,1720444883154198590),(896,224306882363473),(897,4464580490782332067860),(898,544983389372448788),(899,3383655),(900,13208364209366676987945),(902,22885113960),(903,68727665008732),(904,117110136283270),(905,21476155440),(906,208922041360506),(907,1396185707164614694),(908,563017030140674077),(909,454892702778335270),(910,127558718496932),(911,29319808824936074953621524),(912,38387896201690914952200230),(913,3320765255821304053764),(914,12987079838376621506589),(915,1135034664815788228),(916,208923115102330),(917,123324527485173324740878398),(918,3689754181594427990020),(920,12618144956902162448454),(921,1139538264443166916),(922,1139538264443166884),(923,886458763938104537795170590758),(924,1396149973036736550),(925,846777897163399315),(926,208915733127276),(927,10920927384338698674214),(928,1711437685778645084),(929,1396185707164639270),(930,12544222866021097578525),(931,136901614182452),(932,1026920778988101686),(933,1540282755446382662),(934,279252317310812180),(935,38386973855493775927328800),(936,1544764912113598486),(937,208915598884909),(938,115466436739914813580197950),(941,563016480854868051),(942,14021056788618216644628),(943,4612235508165166907412),(944,37783433354950489835978772),(945,114861087508179586827198532),(946,1878069770600489028),(947,140202498285725),(948,1333121018595975206),(949,1139538264442904740),(951,13909417040410885677094),(952,15385021453372368724036),(953,1585320401457291293),(954,26297162157928486757777430),(955,12618144956902162473030),(956,1396146124611698710),(957,1878069772278399068),(958,208915598639155),(960,130307430523052),(961,1720444884832018526),(962,12544348966810663952413),(963,38387453524886736060530736),(965,4612154448320549060676),(967,4464580491881843695638),(968,1783494178157273166),(971,13208364209916567396390),(973,911201249575334599762668814384),(974,13577375654783514107952),(976,208915733127260),(977,314470019275912684102266372134),(978,139103322153108),(979,1720444885033402430),(980,66524614623264),(981,4612176960270029594628),(983,108202698242201285109932073),(984,7969930302377627287687),(985,1139529467276206237),(986,139102718173389),(987,122609976590540),(988,1612358492500041798),(989,14094708658021262041135),(990,11437229051169969717255),(992,208915598639163),(993,1720444884831576111),(995,7748194936498446184284071316201476),(998,13134568226422474448964),(1000,563016480653590596),(1003,1720444882952634427),(1005,881516070503235683983752314957),(1007,140754468700269),(1008,7748752081750438496603893685411872),(1010,111225160369696796800770087),(1011,846779399838063845499870527492),(1012,14020966716625668907040),(1013,972895727079120967),(1015,1720444884026376251),(1016,1044953874094424145),(1019,37783433336941040001228877),(1021,7464832944337719897384996473012270),(1022,13577366645385034596400),(1023,1585335794821480477),(1024,1711436585126035547),(1025,972894630655205523),(1026,1720444885033402462),(1027,2941249),(1028,1396172513025081391),(1029,11437445226701466550279),(1034,1544804498559189054),(1035,1914090321751965744),(1036,29319919527919614859411478),(1037,210564866326620),(1038,13577290084191100600337),(1039,3689691126247949647876),(1041,27649843304),(1042,115465033918152339079438415),(1043,272378244514564324466885181462),(1044,125908847091925),(1045,125909182677205),(1046,1603340847884836900),(1048,23958855784),(1049,115457101791187840623108118),(1050,544969643463712790),(1051,169328482099220),(1052,544986138151632964),(1053,12987079838376353505309),(1054,3136315825087020679188),(1056,990910679572783237),(1058,125908578640020),(1059,1387155418031472669),(1060,1153061708313141311),(1061,1139547610023633044),(1062,1720444884832075831),(1063,1153058409174278328),(1064,130307430326444),(1065,9445746397716005191837),(1066,1396185707164614678),(1067,1396185707164639254),(1068,1950128461331185702),(1069,1616862088905768998),(1070,11364167244035737952306),(1071,139102651064525),(1072,118761685901447),(1073,175930383720496),(1074,138554371571901),(1075,1657385142991847465),(1076,544992736026427421),(1077,175928370511901),(1078,4464580490782197825604),(1080,21475344425),(1081,1387137825308483604),(1082,1148557009039925461),(1083,841829452995864751357164568580),(1084,3136189716049103593478),(1086,1031424932129874068),(1088,140200350539933),(1090,1031427681110368425),(1091,103367843513969610435764303),(1092,1837528577726980174),(1093,1153058408301519017),(1094,1842018980395655174),(1095,15101280465),(1096,93090719587568061463584774),(1097,421966752096624259329823143097241952206852),(1098,13909236889828251287559),(1099,846849518089057877544720277510),(1100,14093884489946423287870),(1101,107599010100151416810545193),(1102,15237573608719688286258),(1103,959367338091946117),(1104,125908511531156),(1105,66527433596945),(1106,14093884498193163231319),(1107,125908847075476),(1108,25233924137),(1109,1044961021658767556),(1110,15385156568508619440178),(1113,1837521980522930254),(1114,1153060607123431581),(1115,1950114167680049193),(1116,886454532439467932373360123940),(1117,11363649242107861958661),(1118,3394583760614417793044),(1119,633901773379451379886420426772),(1121,56494725369673081613575009960063975428),(1122,1396163716931960851),(1124,1918587496001439842308),(1127,1657381842846081063),(1129,7220795340957158942497085518626852),(1130,1720444884026613847),(1131,3763487110841554223108),(1132,38386900045993434027507756),(1133,1585320401457225760),(1134,30829305680793252013326340),(1135,191870819483724),(1136,4685936921015491215398),(1137,81073589989720068),(1138,161079661477892),(1140,17531416839961858464342022),(1142,948300457214053257685785829461),(1144,1783478785128718412),(1145,3763541157889266212870),(1146,11437445230550093045801),(1147,1720444885033345086),(1148,4686036001307274756144),(1149,37782953658532082909397038),(1150,1337624618357661737),(1151,12617996332616565317651),(1153,201764276387884),(1154,887277854189723746),(1155,243207025671061508),(1156,119696643086575927049191500),(1157,572025879065452597),(1158,197370861035621),(1159,4021845121114304888878),(1160,1387164214124494889),(1161,169328750534692),(1163,107598235323386772274356229),(1164,210015244632123),(1165,13577375652582880043056),(1166,1657384043480219689),(1168,208915598770235),(1170,1720444885033345118),(1171,21475344429),(1172,887275652884635668),(1173,8302034753247149424800),(1174,572025880273805374),(1176,222109872152620),(1177,108203325431501441643225095),(1178,11363433065476853497862),(1181,13208422760010325221414),(1182,115465624213968196417077286),(1183,14647106637931078631428),(1184,1783460090746355756),(1185,96725502829749450922336293),(1186,13208337187768711503919),(1189,250091091644622525645348741157),(1191,1657381843852976176),(1198,37480242601799905253621788),(1215,1387164214124421140),(1216,2089014),(1217,126045569810015116986081365),(1218,1387164214124453908),(1221,2089062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753174,get4 s2753174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4054c1f500e5 0x2c116809b0c5e 0x91c318400b8582 0xd541a980690896) (w 0xadc16082e30c4e 0x189c00587070d0a 0x112c054819c80d3 0xa64034809d05ba)) (q (w 0x1c1c00086270c6a 0xd541a9851d0a02 0x1b44ae80bb0046 0x1c0c13c834f0bd6) (w 0x1e4164835506a6 0x11442f686b7056e 0x28402c40698046 0x1a410281cd05f6))) (q (q (w 0xb24114827904d6 0xadc01880790e06 0x17b435b85f70a6e 0xd541a9800d08a2) (w 0x1e4436840318046 0x17b422f80a309b2 0x1a1415b82df0056 0x8c3c784510bd6)) (q (w 0x1adc15b82c900d6 0x1663c784510bda 0x189c034c44b0c61 0x201414a805880db) (w 0x1a1415b82df0d2e 0x16601184510bd6 0xadc164807902a1 0x1d622885ed0d6e)))) (q (q (q (w 0x1a0435b83890fb5 0x189c14c80748137 0x1660188059001a 0x78203ac2c30da1) (w 0x23cc1d8856700e2 0xa5403a8703061e 0x17b422f88050af2 0xadc16f802b0d2e)) (q (w 0x1e3c22885eb0d0a 0x5c48340718046 0x1a1415b82df0056 0x1643c784510bd6) (w 0x54400640758062 0x189c02c803100e2 0x2c0fb80728147 0x2e11686350c5e))) (q (q (w 0x1ce4ae84650f05 0x17ac34282b70fcd 0x28c00586268153 0x1e3c03880a9001a) (w 0x2e02c84510062 0x2a006c24300e5 0x16b4313400b8426 0x189c03682990f8e)) (q (w 0x1a5c383800b0006 0x1a1415b82df013a 0xc43c784510bd6 0x8c03a870304f2) (w 0x1894018826700b2 0x122420f821e8007 0x11c43a989310017 0xd5428e803188be))))) (q (q (q (q (w 0x1a2c2fb854b06a6 0x11442f586970bda 0x1a202cc31f0046 0x9d4036c423080e) (w 0xb24042895d04fe 0x17b42f986b70bb2 0xd3c00182b708a2 0x164011835506a6)) (q (w 0x16631382b710da 0x2364038c7c3043d 0xc2039c9851262 0x1a5c34585f70a96) (w 0x17b42bc851d0bd6 0xd4c1aa845f08a2 0x103c21240318046 0x64039823080eb))) (q (q (w 0x211c0d68431032a 0x17ac2a584bd0d2e 0xb0c00184510bee 0x9e4288854f0a3a) (w 0x2574011835306aa 0xd541a9834f04f2 0xc601880590046 0x1b6139827b00d9)) (q (w 0x1c396893300d1 0x1a1402c835506a6 0x21c22b85eb0e0e 0xc01180310e06) (w 0x115c2f985d900da 0x1e31380590046 0x1fc04384a90f21 0xb22018c2c9058a)))) (q (q (q (w 0x17ac35b8685016e 0xadc228878f0bda 0xa02cc0070006 0xac2fb84bd1122) (w 0x11442f5868505be 0x1b6003878f056e 0x162039c31111ad 0x13fc2b4405980da)) (q (w 0x97c3c7406d8226 0x1c34163800708a2 0x1e0018059056e 0x157c2b383b30495) (w 0x72c0e485010906 0x1661aa82dd0336 0x1eec0b180350f51 0x26c2684035840a))) (q (q (w 0x13f401b8035022a 0x9d414084eb0982 0x257425484a1094a 0x152c1648031010e) (w 0x1a5c2f686b70992 0x81429b87430bd6 0x114c2fb84bd108e 0xd4c25e88910326)) (q (w 0x164171809f06aa 0x6042f685f70a6e 0x1a1400080230326 0xadc00184530bd6) (w 0x9942464031800e 0xd6413740358e72 0x8c1a78030806f 0x1342018c00704ce)))))) (q (q (q (q (q (w 0x9ac1158193040a 0x152c000835306aa 0xb1401185f7097a 0xb1c03f81810386) (w 0x17b435b82b70062 0x99c001800708a6 0xe4c40f4001800e 0xb240d482790032)) (q (w 0x1e17986a68007 0x16942144023892e 0x16600086328063 0xadc41d83170d71) (w 0x2a622080588147 0x12d42e086171279 0x3d43b540b58b0e 0x2e64408142816f))) (q (q (w 0xe0a061c22b12b9 0xd7c2e684790506 0xd8c13740f3892a 0x1a043ed872a81eb) (w 0x168c21681e90d6e 0x23b43a7848b0106 0x28c41d86ad069e 0x34418b82b7040a)) (q (w 0xd3c348867a8107 0x5b40f788848227 0x2e209ac1350272 0x10cc0f440b983da) (w 0x4d209cc67704d6 0x704244413581f2 0x1c1c34b85e10772 0xe24203882d0b62)))) (q (q (q (w 0x5ce01688d682a3 0x4c20cdc52f0391 0x5441dc817901ba 0xfb448682050dae) (w 0x18c422f84070712 0x189c31786350c6e 0x91c08881ce8263 0x724218848882a3)) (q (w 0x4c20cec5370d2e 0x8c21e80070932 0x1641f380a9056e 0x117c40d860e8047) (w 0x2a43138131869e 0x8c3168635062a 0x18dc21d8058833f 0x28440c419f833e))) (q (q (w 0xc5c03e80d10106 0x188203ec34f056e 0x19fa03ec07d0de6 0x107414d826d047e) (w 0x4dc12b83bf02e2 0x6da041c03b0242 0x7dc0de8083038a 0x1e403e40838c42)) (q (w 0x8b404f813880fb 0xb1c164867b0612 0x1adc04d85850b7e 0x1f426386110c26) (w 0xd3c31782b7040a 0x18da03ec43d0c62 0x67c03e81718876 0x16405486270c5a))))) (q (q (q (q (w 0x8d443240238046 0x67e1d3807d874a 0x6e607c83e7036a 0x6f6205810f0771) (w 0x11840e0c3f311f5 0x1620e6c4730387 0x1a0dcc0230372 0xc5c2a441cf8932)) (q (w 0x814067862d069e 0x18dc30d85e3038a 0x1040e781c58c4e 0x6e409a843b0076) (w 0x16405483e70046 0x73e2c482c48373 0x73c37c842d0c01 0x7861f681cf858a))) (q (q (w 0x12220dcc1b90c49 0xa44212416582ca 0x8ac0e741ed8856 0x4416441cf87ee) (w 0x6e40ec86328023 0xcf442941b98002 0x6e60dc862483eb 0x12d42e08617091d)) (q (w 0xd5420882df0b0e 0xd9c07a420d8486 0x15bc103807081eb 0x12f40d6898501d6) (w 0x180c2a186110afe 0x21c03940718592 0xb8c1c4802d00fe 0x17842ec81cb034e)))) (q (q (q (w 0x181c29b84bd0d0a 0xadc2dd860b0bfe 0x1d2039c19307da 0x91416f407582fe) (w 0x1d42b788d90db2 0x189a109c1a7032a 0x8fe039821d8882 0xac122c7b90c61)) (q (w 0x18dc31388790896 0x242c05088dc8497 0x92c0c9825f8e2e 0x21c31b8075047e) (w 0x14dc1f6812300fe 0x17642ff87070c16 0x8fe0dc85bb0c0e 0xc3c11682130c6d))) (q (q (w 0x1d8416582c9130a 0x1a1436185d9047e 0x17fc3028607097a 0xfb415b85bb0c16) (w 0x117c31b423f8372 0x1ca11fc497047e 0x21c313819304be 0x182c29b812300fe)) (q (w 0x16ec30385d900ea 0x1ce1f681b908be 0x261418780eb0425 0x1cc25c82cb0a56) (w 0x181c25e86850bb2 0x117c2dd860b0bfe 0x1ce1f681b9056e 0x209a03ac405077d))))))) (q (q (q (q (q (q (w 0x18d2109c3550486 0x8fe3178059047e 0x224a0e3c6e9038d 0x7240d287c10406) (w 0x14dc25e868b053a 0x92e0c9858b0b06 0x97e2a584bd09a1 0x69c1c584331119)) (q (w 0x15e42e084b50a3a 0xd4c37489830ace 0x14bc299853506aa 0x117c10281c90bd2) (w 0x189c132c193056e 0x159421c4267871a 0x242c050825f111a 0x1fc3138193040a))) (q (q (w 0x1d52139c45f056e 0x1ba430586190a86 0x28404f81a704be 0x9d622f8193040a) (w 0x48c13382730c4e 0x110431b81b9071a 0x18d402c8497047e 0x1a2c2348764847f)) (q (w 0x99e0c983150dd2 0x19ec0e5829302e5 0x127a0b9c2b705c6 0x12cc33d4279847e) (w 0x9ee18a834f0f42 0x12aa0b9c19302e5 0x1e84015860510f2 0xa0618a82b7097e)))) (q (q (q (w 0x159c0d2839108e1 0x18b2148c6e90d16 0xa0413d423f847e 0x6e413dc1bf05fa) (w 0x12a438089088503 0x4e40b980a1111a 0x6941c985e108c2 0x11dc30585ff097a)) (q (w 0x1fc04383ed03c2 0x14bc2c185a30b7a 0x189c0c982670972 0xc540e781b90502) (w 0x78611f862f056e 0x211a140c0850145 0x78431a42958dd6 0x6e413d823e83c3))) (q (q (w 0x72c1f987e484f7 0x14bc2ea870104d6 0x48c12381c7111a 0x6e403f8193062a) (w 0x1d943d58476852f 0x1fc0b9852f0d16 0xd3418a84b9010e 0x18620b9c67b0692)) (q (w 0xd2414b429984be 0xadc12582e30cf6 0xc5425c808700fe 0x1184363424b8372) (w 0x223446187010df2 0xa94151824b0142 0x12e4043807f056e 0x92a14bc1b9062a))))) (q (q (q (q (w 0x97a125c6bd069a 0x11dc215860b0436 0xdec1b988f107e6 0x71c25485a30baa) (w 0x64c091824b0142 0xc5425c808700fe 0x18c20e3c2970372 0x189c0e3824b887a)) (q (w 0xe3413c827b047e 0x14ba0f0c63503c2 0xadc13281c90522 0x8fe102819308be) (w 0x9960c982950f09 0x1a13cc89706e5 0x1e02c81e103ae 0x189c11f807304e5))) (q (q (w 0x75e0dc81230c6e 0x75c11f807304e9 0x6e409186370c4e 0xe0415880e680e7) (w 0xd7c06c835d070a 0x18841b480010d42 0x6e40f082b704ca 0x18d400380730c4e)) (q (w 0x4e444e85fe800f 0x16f403f808708ee 0x73c25c83ed0b06 0xc540c982670712) (w 0xadc31686270c62 0x23c413c40738372 0x2840f484a90ac6 0x168c03f808702e6)))) (q (q (q (w 0x99c0e784b90b06 0xeb43168627062a 0x1ce0dc82b700e6 0x18b431381c70c61) (w 0x1c02c843d00e6 0x1c8a003c6350152 0x1d2039c2470486 0x3a446940758482)) (q (w 0x147423381bd0a2e 0xc2434085670b82 0x84c2c185870626 0xd3c15b867b0d52) (w 0x39e20383890326 0x16fc45d84650271 0x12f404d85670b0a 0x131c30c86110c26))) (q (q (w 0xe240c9834f056e 0x10a2073c0e7013e 0x6416441398552 0x1ba435b81a910ee) (w 0x71e0c5822482e7 0x1ba40d341cf81a6 0x15403241d78326 0x18542ec88ce83c3)) (q (w 0x8143a1803511ba 0xb1a109c4a509fa 0x1adc42382c90186 0x8ac02f40c38dd2) (w 0xb1c00c855280bf 0x1adc42381a90592 0xadc0e4852f0dd2 0x22b4308423f8326)))))) (q (q (q (q (q (w 0xe2410684c704d6 0x1ddc189872a84cb 0x1adc25a8619058a 0xadc29785350a6e) (w 0x9ae2d5867a84cf 0xaa406986bf039d 0x17c218807084e7 0x17c41e4071832e)) (q (w 0x24c42b5405f80e2 0x12bc16389850006 0x66a001c2c9045a 0xd541a982050186) (w 0x1dd2038c193056e 0x2072088c111048e 0x26c308419b8316 0x8b615b84c704ca))) (q (q (w 0xb0c38082670425 0x21c03f81230612 0x9960dc888d040a 0x9a08dc3450235) (w 0x81411f402783fe 0x1264316423f86a6 0x9e602c800704eb 0x18da038c071047d)) (q (w 0x9e41a7823f8926 0x189a13dc00700b2 0xc402b40a98152 0x215a018c2a90316) (w 0x9ec33d858b0a6e 0x1842148c1b90152 0xadc26380e702e6 0xd2073c2050326)))) (q (q (q (w 0xb1413385750d2e 0xdca01ac205056e 0xbdc38082130a5a 0xd4114808904de) (w 0x2234091863104ca 0x21c01ac4af0a02 0x10408d809f0142 0x9cc30d829101ae)) (q (w 0x1e4054820504f6 0x6e413c82810c42 0x8b414c4089800e 0x22340448213898e) (w 0x2840c9827b0246 0x8140dc8291013e 0x39c12540898152 0x9e402c808901cf))) (q (q (w 0x27c05081b904f6 0x124c31b80a90522 0x1882044c059000e 0xd3c350862d03ea) (w 0x2240038001068e 0x8b2132c1b9010a 0x28430c825f111a 0x814318826b098e)) (q (w 0x222c313843d0326 0x16409180010d42 0x9940dc807f0112 0x44c05080348113) (w 0x10408d807f010e 0x814139861b01ae 0x224220862704ca 0x214310807900b2))))) (q (q (q (q (w 0x223410980070372 0x64c10281130142 0x99404484410c4e 0x1640dc812300fe) (w 0x10f43478630806b 0x17c0b985bd0c22 0x1c4050809f05ba 0x11ac15b835506a6)) (q (w 0x64c01a800700b2 0x17e05482050372 0x5cc00184650185 0x186430884bd0d6e) (w 0x27c12584c7041a 0xadc02f826b0142 0xd4003805908d6 0x2a410281b90326))) (q (q (w 0x28404f80e68007 0x2a4001834f0226 0x5c402c81b9006a 0x1c1c45c400380b2) (w 0x39447e81a90a42 0x38c34640078326 0x17e3a882e080b3 0x42038c0a10221)) (q (w 0x4ac29481270df2 0x82402c81a90252 0x5cc297850711ea 0x1e003810b0326) (w 0x26c2b3846500e5 0xadc33d88270b06 0x27408b40118712 0x1a14383869705c2)))) (q (q (q (w 0x26e344817c8113 0x17a054c3950591 0x191a02fc0a10212 0xf5431140c387aa) (w 0x4261ea864881cf 0x44611d80fb08d9 0x14cc28585c11171 0x1a24462411781ca)) (q (w 0x1c40d380070a42 0x1e15b810b0326 0x1cca093c3c90cd9 0x7ac0a1412b846a) (w 0x5f617986668287 0x45e102811711e9 0xfac2db83c704f9 0x3940d688bf0a4e))) (q (q (w 0x17f435a873083d7 0x1d2109c9070056 0x9447140758206 0x34c2868769025e) (w 0x39416f874f0b16 0x961e88189069e 0xac39f858105c1 0x62401288d7005a)) (q (w 0x394317422d869e 0xb1c2bf84bd035a 0x15fc25e897e8477 0x8ea132c2c704bf) (w 0xadc45e423b856e 0x19ec2c0812e84cf 0xc4123821311c6 0x45c0c48407004a)))))))) (q (q (q (q (q (q (q (w 0xd3c31883c70712 0x39403f8087056e 0x10ec33841178c5a 0x5c408b862e8427) (w 0x9ce183843d0476 0x39432a84470ce1 0x9e60d381ad0326 0xf4437a83711239)) (q (w 0x19aa13dc47907d6 0x149c2ec827b0886 0x110c338427984f2 0xdc448d427984f2) (w 0x6241e886f511e6 0xc24398867b0056 0x18b41d682b7069e 0x176437c82c90456))) (q (q (w 0x148429385290d0a 0x18bc15b80e5035a 0x8ee139823b04f2 0x149c2ec827b04c9) (w 0x199a13cc0e5035a 0x9e615b827903d6 0x84a13dc02b0cf5 0x1034487421384f2)) (q (w 0x804103891d0852 0xf4437a821f06e2 0x149c2ec83090312 0x1be416386e90a86) (w 0xadc07281ad0a52 0x1ee40f1800c84fb 0x9f4333818907a2 0x1be416382c90456)))) (q (q (q (w 0x14a438386970bb2 0x3940d685210a4e 0x1632006c46b056e 0x15fc06f802b097a) (w 0xb1c13385250d52 0x1cb2015c34f056e 0x1a140978019110e 0x174c019850d0c06)) (q (w 0x109403085df0baa 0x17341f5828b0506 0xc430e818908f2 0xc241a783cb080e) (w 0x564029802b0626 0x187406b847d03e2 0xd3c1e584070062 0x84c00686650cda))) (q (q (w 0x3613980bb0476 0xa8c20682190851 0xd3c1e88189045a 0x4bc02b88e28177) (w 0x141c2c185a3025a 0x21c15b834f0ada 0xf440c480e500fe 0x18bc08b82c30c5a)) (q (w 0x36006843d02e2 0x18f40c480d1044d 0x15fc2a5825f0cca 0x19a43a2862080af) (w 0x45e15b8057075a 0x78e33287450c79 0x9e208bc00d022d 0x15c16381e3060e))))) (q (q (q (q (w 0x7e40068117056e 0xadc0f5400d801a 0xd7419d803680af 0xbcc01bc0d903ea) (w 0x187a0f1c00d022f 0x3340678387056a 0x15c31f817d0dea 0xda415b8265060e)) (q (w 0x340f1843d0c5e 0x15e341882c801b 0x3600681e303f1 0x188a0bec2a306f1) (w 0x9f4317400d801a 0x3424c823f0c5a 0x150c0f2867a83c7 0x1c6c29086e90d0a))) (q (q (w 0x64c0728189034a 0x103440b858683cb 0x21e4459870105c2 0xc241a782b7111a) (w 0x141c2c1812c83d7 0xadc16181eb0ada 0xf4407281e50312 0x65428b41eb869e)) (q (w 0x21e408383f10022 0x91c2828057095e 0x7ac05d8025080e 0x21c15b834f03ca) (w 0xf440c480e500fe 0x8fc31784990c5a 0x36311800d03c6 0x11fc1ff80b10285)))) (q (q (q (w 0x96203824a8023 0x189c31883cb000d 0x1e3118441087a 0xb7a02bc44103b5) (w 0xf2c0868247016a 0xf8402b845c8163 0x1c0b840578d42 0xb844988814800f)) (q (w 0x21c15b8879095e 0x69205ac34f00fe 0x12f430b821f0daa 0x37c2c584b50a96) (w 0x2d4170853b0276 0x21c15b8879095e 0x92a05ac34f00fe 0x9405a80b18162))) (q (q (w 0x6241a782b7037e 0x23d41668730816b 0x158c34486850d2e 0x17c10f888d0a82) (w 0x2d43138193040a 0x188c1a782b70312 0x2ee02c81a4816b 0x3400380b500ad)) (q (w 0xf64318400782e2 0x16c213888707d6 0x19ec02bc3710452 0x16142ec82c70592) (w 0x184430986150d6e 0xe3415b8223091a 0x1cc202dc025069e 0x16c309858504f6)))))) (q (q (q (q (q (w 0x941a782b7091a 0xb2402b822680b7 0x176437c85430cf6 0x149c29486e90d0a) (w 0xd3c15b89350a42 0x16c103802b004a 0xadc058838d0312 0xdc4251402b869e)) (q (w 0x131c3c382230c22 0x15e0c483cb080e 0x27c0b98543043d 0x64c102811300be) (w 0xe3415b81890056 0x12643168623069e 0x1c24c862d016a 0x1e312800d02e2))) (q (q (w 0x6f448b80b30251 0x10d442c400d8866 0xae24687a30c32 0x11e202dc1e703f5) (w 0x37c0d2405f81e2 0x2ce48c85508163 0x64c10286c1034d 0x7600e804c816b)) (q (w 0x1772026c3c90f39 0xf0c44d40f1879a 0x4ee0508150821b 0x1c7a0a1c10f02bd) (w 0x10408d4151857a 0x57e14788248237 0x6da0edc1f70e75 0x11720f1c1f7012e)))) (q (q (q (w 0xbbc16782850742 0x79624c833708f2 0x5aa008c1f10021 0x2314006416b879e) (w 0x1a14383809b0b6e 0x15d42bd85370a1a 0xe2408582b70afe 0x151c1f58232801b)) (q (w 0x135c444409b874a 0xb1c16485370a1a 0x4ec00685c50bae 0x1b8c20388e1041a) (w 0x42c1c483c70312 0x81415b86310c5e 0xadc1a78056801b 0xae203802a80af))) (q (q (w 0x11f41f5830709b9 0x26c10f413b88f6 0x117409d809b835e 0x62420380570d42) (w 0x81415b86310796 0x189c21e800d07c2 0x3600381710882 0x126431880570c59)) (q (w 0x189c102843d001a 0x3631181710882 0x1a5c0f4872b0e95 0x1504050809f0d0a) (w 0x15e102821f0bd2 0x18c209dc8e501d9 0x10f439c8731075e 0xc0eb852f0b06))))) (q (q (q (q (w 0x6a20d7c205056e 0x12f435b81730152 0x5ca054c58b0b06 0xebc39c852f0786) (w 0x9ac04f80a90e96 0xadc0c980710006 0x33405f861a80e3 0xd1c05a874d0316)) (q (w 0x126421e863100e2 0x6bc0c982050c5a 0x2a613a845c80e3 0x8740d786a100e1) (w 0x1c6312800d02e2 0x18c205ac03b0389 0x6e41e180a30106 0x10ec0d082c10c5e))) (q (q (w 0x10405a408383b2 0xf9c21d8083026a 0x2a2041c36903b2 0x6fc0b880830d42) (w 0xf9c03881d9043a 0x238a006c633001a 0xf2c0944071801e 0x28e48184148107)) (q (w 0x13ea054c0d10c41 0x232428686310796 0x12340688619087a 0x6240d080250446) (w 0x2840358205069e 0x188c31386370226 0x3400384410c5a 0x96319843b0c66)))) (q (q (q (w 0x6243718807043d 0x10f43178631016b 0x87431b82050c46 0x151428481ba817f) (w 0xf2c203821f0136 0x213c318810b0312 0x126403c86bb087a 0x18dc3118205071a)) (q (w 0x1c012800d043a 0x1e319843b017e 0x15c2a1822b0ee1 0x8141a782b7043e) (w 0x4542338720804b 0x940c2817f0a26 0x12a425785010786 0x189401a80870326))) (q (q (w 0x48c089806b0142 0x189c102834f0c5e 0x5c400680070882 0xa6426340258c5a) (w 0x28444685c707ae 0x48c0c982050226 0x1894006807f000e 0xc31b821d069e)) (q (w 0x94003838d0876 0x45c0fc40038c5a 0xe00680030932 0x178c31783c30045) (w 0x3403c81d90496 0xe31980070006 0x1342003c1ef036d 0x14bc34486e90a82))))))) (q (q (q (q (q (q (w 0x8140c988dd0e86 0x1dbc03a848c801b 0x1a5c342834f0e62 0x2011c2050bd6) (w 0xd6001802581ce 0x134202bc0d901a9 0x152c10281930302 0x1d622a85f7097a)) (q (w 0xadc22a80230c4d 0x49a04dc0010782 0x1bc400040bf879e 0x18c2089c00301ab) (w 0x45e22581158792 0x18da093c0030002 0x49c04d81738886 0x204dc62d0006))) (q (q (w 0xc04d817f822a 0x11b406e81ac8137 0x44c01a87050452 0xc22a85f7097a) (w 0xcf402b800c8353 0x189c0fc86370302 0x26c1c68123056e 0x2dc1d6812708aa)) (q (w 0x41e08113006a 0x21c03f80790006 0x45431284430352 0x842006c0030002) (w 0x44c00680031252 0x21f43134057806a 0xa7c025408780f2 0x36406481f7018a)))) (q (q (q (w 0x26c10280bd0c42 0x3e41e08735016e 0xb1418385f70a96 0x1e422a85ed0d6e) (w 0x21c1088229056e 0xc000800d00ae 0x5cc01a81130222 0x189a001c00302fe)) (q (w 0xcfc137400d8896 0x16bc23c4035865e 0x188c07384848097 0x21e1ed871c80af) (w 0x26e0a581450855 0x88411381851261 0x2f60ca81a6816f 0x18ba062c2b504c5))) (q (q (w 0xc9c22a40c9810e 0x39e312800d0c66 0x2840e5802d05c9 0x39e21e80e6805b) (w 0x224a088c3430609 0x37e0c980e501be 0x39c03c82ed05a1 0xc314862d066e)) (q (w 0x1284266808a8227 0x49c00a81a4824f 0x1c94151851c82ff 0x34405b88db06f2) (w 0xbec016817e8353 0x112c3138193040a 0x12f434285a70352 0x17ac2fa854b0a6e))))) (q (q (q (q (w 0xc07384550bee 0x44c1a786250c66 0x39406440e78c6e 0xafc47f40c981ba) (w 0x6a606b824e8227 0x49c48382bf05c1 0x39e21e80e6835f 0x62443441b78886)) (q (w 0xfac150891c8373 0x1820e2c479070e 0x2843de41d7809e 0x15b437781ac83b3) (w 0x7a619782ce83cf 0x188c31780e51059 0x16c20d849083d7 0xac41be405b827e))) (q (q (w 0xcdc23e413f85da 0x7c618d837a83df 0x7d632184470c75 0x18840fcc8b50c49) (w 0x44c10480ba83f7 0x16205dc19303b2 0x2ec0d281d90fae 0x129a02cc1930226)) (q (w 0x65c3498017025a 0x39448881ad086e 0x188a02cc0590ada 0x17dc2a582270312) (w 0x18c205dc0c308b2 0xfac0db862503d6 0x11642f6868108f2 0x22d4310412d8186)))) (q (q (q (w 0x2ee05d80d1025a 0x111c36c81ff0c89 0x5743258185054a 0xdec1a683490312) (w 0x152c113822106ea 0x11642fa85a70bee 0x1c2431f412d8186 0x7f42488443080a)) (q (w 0xd9c0fa8189043e 0xd431c863d0c86 0xc1c1a1812d01a2 0x1c1c2fb854b0176) (w 0x2ee06184590bd6 0x1084096c8d50a39 0x236c3f08227016e 0x169c2fb854b06f2))) (q (q (w 0x1a5c1a786850bea 0x65e06184590bd6 0xd3c0fd80590c5d 0x143429b85ed01a2) (w 0x1a140cb8697097a 0x11642fb86230bd6 0x49a02cc0bb0186 0x64c0ec810b118a)) (q (w 0x2ee08585db09be 0x2220cbc113024d 0x15820f5c783085e 0x12420fac18907aa) (w 0xff4212840501ea 0x18841a1847907d6 0x17cc2ec80d10c6e 0x17dc2a5821f03fa)))))) (q (q (q (q (q (w 0x3d60c483d508b2 0x10cc09488c500e1 0x18c2038c10b01e2 0x22d407381df03d6) (w 0xd3c43186210c4e 0x152c34b80f50902 0xf5422c85f70bd6 0x15c06886230312)) (q (w 0x1663168059089e 0x17cc2ec87df0099 0x22416d86c481cf 0x1c1c34284070f72) (w 0x61401340898d2e 0x7c207ac2270442 0x25c0824129854a 0x237c19441858686))) (q (q (w 0x6560ca891083bf 0x7ae20482430d39 0x1a5c34287e106f1 0x7c62fa85a70bd6) (w 0x243a0fdc37103e9 0x24743b488cf032a 0x188c06881f4832b 0xdd40fd837883eb)) (q (w 0x82622a85f50b4e 0x61431288b71301 0x17dc10480cd0c42 0x1274311845503ea) (w 0x8261b48059089e 0x18840ca81850c49 0xf4c02b80cd06de 0x7d42fb84bd0a1a)))) (q (q (q (w 0x188c22a85f30bb2 0x18bc1048349069a 0xacc157826e832b 0xd24186837483eb) (w 0x8361a188a68413 0x21cc01081590b19 0x4405d86268043 0x6dc31286310042)) (q (w 0x25404b808f0012 0x18841a1820d00f2 0x14dc0ca80030c46 0x11642fb84bd0a1a) (w 0x422008c05701a2 0x113c1e4849d0886 0x46008836900b2 0x15f2010c17f0bb5))) (q (q (w 0x540ae814503fe 0x176c0d285610442 0x11642fb84bd0a96 0x147407a40578326) (w 0x2ee04085da80b3 0x132a04fc09f127d 0x4a402c40f583fe 0x514219857c8213)) (q (w 0x18c403d820303fe 0x2ec2ed85e5034a 0x17dc25e80d10ac2 0x11642f587070d0a) (w 0x44c02b40bb8326 0x17ac38386850866 0x6840db84590c62 0x10415781e080af))))) (q (q (q (q (w 0x228c0bc861b01ae 0x9c413f826f0856 0xc235837b03be 0x17cc2ec85f50b4e) (w 0x1620acc62108b2 0xd240888159054a 0x188402b8347069a 0x11642fb854b0022)) (q (w 0x15e0d081b70176 0x44c010c1930041 0x1a1421984bd0006 0x17dc31885eb0e0e) (w 0x6840db80bb08b2 0x14c20c81768227 0x40c0fe826f031a 0x231417d811b0352))) (q (q (w 0x4442ed802100f2 0x10cc1a18113068e 0x34c31886210c36 0x6dc05d8057019a) (w 0x14dc00880030342 0x1c1c34285f7097a 0x422010c4590bd6 0x1bdc08240578412)) (q (w 0x2ee04b81f701ae 0xa8c30d80570c42 0xde41ba83070552 0x169c2fb854b0022) (w 0x8431284590bea 0x18841a180ba820b 0xd3445180570c36 0x152c0088625020a)))) (q (q (q (w 0x11642fa85a70bee 0x7dc37b40578042 0x18943108185012e 0x8402b80cd01a2) (w 0xf7c01140218022 0x123416f83b50c62 0xd3c102876f0cfa 0x1a1401080110c6e)) (q (w 0x8622c85eb0d2e 0x101c09640239302 0x8c31b81f1016e 0x152c34b85a711b6) (w 0x17dc2f585f50c62 0x15e0d08459036e 0x1a05bc3e50269 0x74408c811f0db6))) (q (q (w 0x292003c89f03a6 0x227c0e980070332 0x18bc0448822800f 0xc430d8041016e) (w 0x18dc03481d3080e 0x4402b86250046 0x18da02bc0210c4e 0x15e02b834f0046)) (q (w 0x1274263821b01cd 0x17ac34b80230c6e 0x113c0db863108b2 0x344310834306d2) (w 0x74c0f1402380ae 0x8c1a782fc8113 0x15c06886210112 0x8601080110c4e))))))))) (q (q (q (q (q (q (q (q (w 0x18c2011c0f9010d 0x8c3784057836e 0x840088115036e 0x21c07c81b68023) (w 0x62438981c48043 0x87c20288488047 0x18dc43a83eb084a 0x17cc2ec85f70a96)) (q (w 0x17409740898312 0x15c40a582ab044e 0x9dc0af85150b96 0x176446a804d10ce) (w 0x152c28686850d2e 0x11642fb85eb0be6 0x251202ec4070312 0x4431640a5886a))) (q (q (w 0x152c2ec8022816f 0xbb422985f70be6 0x188c05b83c9066e 0xfc41f780b28047) (w 0x1343dc879711aa 0x1a5c2ec8637080e 0x114c2f585f30e0e 0x62405b84950792)) (q (w 0x136011862f0c46 0x2ce131802f04b1 0x44235805d0c6d 0x8c24a838d0792) (w 0x18c431180b7009a 0x233c1f7806c8023 0xb7441940238846 0x12bc04f880a809b)))) (q (q (q (w 0x1760ff80270a26 0x215c3dc82dd098d 0x134263406d840a 0x16a026c4070f72) (w 0xd7c2e680d904da 0x1254367804b01e6 0x1b431b404b866e 0x12e31781a10096)) (q (w 0x12541af813f0b99 0x16e19b82050c6e 0x87c0a280190275 0x21d41f5882d0f9a) (w 0x1b4026863680db 0x18bc025805b05f6 0x1a1438386970866 0x17ac2a585370d02))) (q (q (w 0x48c22c85f70bda 0x1384025c0b70022 0x234c0748624809b 0x804103800711d2) (w 0x1e313812303fa 0x33406d81c70c35 0x1c263834706fe 0x235412380230542)) (q (w 0x17643dc81eb0f2e 0x152c34087070d2e 0x17dc2f685eb0be6 0xe2419b812308a2) (w 0x13431782ed080e 0x2fc05b80110096 0x2dc19b882a800f 0x6dc003c631000e))))) (q (q (q (q (w 0x18dc24a80888023 0x53400e40238c46 0xe4032806104b6 0x33c30d82b5009e) (w 0x3200ec621019a 0x95c00e8225040a 0x24404c80970012 0x17dc011854b0f4a)) (q (w 0xbb4311818908a6 0x7605b8011000e 0x107409b81b30265 0x9841df82ad0bce) (w 0x2412b81210076 0xf7c3d280910132 0x4400e802385da 0x30a00ec0b7000e))) (q (q (w 0x2dc008801d0046 0x1ac093401d800e 0x223c12b82588047 0x4040f480910012) (w 0x3f405b833705da 0xe8c01083ff0022 0x74043823707b6 0x116c3d94007800e)) (q (w 0x3ac0d2401183c6 0xbec0e480a111ba 0x64c29b84bd0e72 0x862f78452803b) (w 0x12e2f6868b08e1 0x1092026c3150e1d 0x1d9a02dc3ed07a2 0x65c0d740618662)))) (q (q (q (w 0x1814418876280db 0x1f040e640898dfa 0x118c0e14099863a 0x10c439483aa813f) (w 0x2de0d681a701ba 0x2ee22f86a30911 0x2fe16b830708ed 0x2fa061c3c90001)) (q (w 0xb1a05fc229072e 0x9241db40db8576 0xc2c40040e78772 0x2261f6808881d3) (w 0xb3a075c0790dd9 0x22ac39340f385e2 0x41601c81d68203 0x42623b86ab0681))) (q (q (w 0x1d7a088c68b04d1 0x12ec0d58431086e 0x1a2c3be89108227 0x1ba408841198dd2) (w 0x46e08587788223 0x16ea041c1890105 0x12f430381a50862 0xfb441685b90b6e)) (q (w 0x4860a385f0823f 0x89a096c1930dbd 0x1a2c05b40cf819e 0x2de2fb85ed097a) (w 0x2112097c33105a1 0xce4495413385e2 0x4de48687b8826b 0xf2c102810b0055)))))) (q (q (q (q (q (w 0x1ed441585cc8057 0x14dc2df87368277 0xfb41e187cc827f 0x186409f8612828f) (w 0x117c387413f8912 0x1c1c34b85c2829b 0x23c16a4159880e 0x13c031415f846e)) (q (w 0x1a043458762809f 0x1d4c21880b080c7 0x416159810482f3 0x2407e823d0011) (w 0x11542f7874081fb 0x18a4001862a82ff 0xae4187820e830b 0x17dc2a5800a832b))) (q (q (w 0x117c23885eb0d2e 0x33a005c5ed0d16 0x9dc36c4187830e 0x89c110847702ba) (w 0x72a0aec7e90f82 0x7ba0bac1c902ea 0x5c431941978932 0xf0449480b68333)) (q (w 0x18d20d2c4550002 0x1d40b941a98006 0x69403f844b0c4e 0x940d48123056e) (w 0x1bc40008115071a 0x3640aa40758002 0x1e418383230c42 0x8d438282c50806)))) (q (q (q (w 0x3e410883a50452 0xf0415b81150c4a 0x11542f686b70002 0x1d401281a90006) (w 0x52c2d0402581aa 0x1a2c2fb84bd0e7a 0xbe423940758bda 0x12408240d588c2)) (q (w 0x52e102813e820b 0xef20aac08f05a1 0x21020b0c16102d2 0x1c1c34341698672) (w 0x5ce2fb85eb0a6e 0x250a0d2c32b1055 0x1720d5c5370a96 0x944130405d9012))) (q (q (w 0x33e0c580ce835b 0xee20d7c511045d 0x21aa083c40b020e 0x5741bd41b3840a) (w 0x6de10184ac82bb 0x4d20e1c34f0d49 0xeda06cc35f01b2 0x80c4a041358526)) (q (w 0x13cc269808b05f6 0x3be00a80ef09ee 0x1682016c02d00d9 0x4120d5c4bd0356) (w 0x25434c410581ae 0x1de0478076812b 0x95403b80950011 0x50c287407785d2))))) (q (q (q (q (w 0x82c0b18413021e 0x256147837a811f 0x18aa010c0210e79 0x11c2087c629004a) (w 0x55400441438862 0x50c0d341639082 0x39437481e68287 0x7141838118838b)) (q (w 0x60e1f681828233 0x7202dc18900b5 0xc54098401d82b6 0x81410180a28263) (w 0x18c05f81828147 0x252a031c68b07da 0x10b4215839b054a 0x1bfc36585f9121e))) (q (q (w 0x103434b86810bb2 0x15042a18547081e 0x8140c482250446 0x56e22f8718817f) (w 0x4ea0e2c40d0381 0x18ac0018629066e 0xe241e1878a8277 0x55619c8154838f)) (q (w 0x6b6137888f0359 0x6da041c10b0105 0xfdc2b441b783fe 0x20444a84a902ae) (w 0x11dc217846100f6 0x64c14e870f106e 0x17b434585f7097a 0x1c3c14685b282af)))) (q (q (q (w 0x7262f5868502ae 0x2200fc01f0c49 0x223c1bf41cb84aa 0xb9a0e6c1a505da) (w 0x6742f540a7814e 0x18920cec2050bee 0x10c43a64097812e 0x10a20e8c71901a2)) (q (w 0x12c20e9c40f0f86 0x4841138471028a 0x15fc305875c83af 0x77c27380c083bf) (w 0x6d431240c18646 0x6ee0dd8624836b 0x1892048c0910c49 0x3dc31241b18362))) (q (q (w 0x3e607c862481ef 0x189207fc1a101fd 0x1ac431241df83ee 0x53e0a7862483c3) (w 0x1892046c08d0c49 0x1c4431241e38d36 0x2e605c862483cf 0x18920f7c73b0c49)) (q (w 0x68402b41db83b6 0x46008862480af 0x18920d0c8030c49 0x24c31240fd81fa) (w 0x197c21e865c8127 0xc740ab845483e3 0xd340e4837282af 0x11542fa85a702ae))))))) (q (q (q (q (q (q (w 0x1bc40444157863a 0x10ec31940898c5e 0x7de2ce83408393 0x964131802f01f9) (w 0x1a2c0a1402f8342 0x81405a40fd8dd2 0x10c442d893a816b 0x4fc2e0893a8287)) (q (w 0x8143a184070a66 0x52e085814a827f 0x1ec20d0c31d096d 0x95c12e4201855e) (w 0xde415388f0841b 0xe4100420f8952 0x78c04880088403 0xd340be42119142))) (q (q (w 0x5160a285a082fb 0x132c216855b01cd 0x1a52073c7ef0912 0x6a2014c7390052) (w 0x80c07a41318262 0x1ac0ba869509fa 0x1ee2002c193000a 0x1e0423e406b8b6a)) (q (w 0x59439c40f588f6 0x59610586890d2e 0x7e0f7801f0011 0x11bc48c820711b1) (w 0x1a5c20388f7124a 0x17b434587530bd6 0x114c034817588be 0x1a631a8637022e)))) (q (q (q (w 0xb6403480070309 0x45c005845280d3 0x85431b400b83fa 0x1dec2f6400b8016) (w 0x45e41c8455085e 0x5720f7c60d0911 0x17b434585f70a96 0x188a0aec5f50b4e)) (q (w 0xf5400040f981f2 0x81e18e847683fb 0x159c22f809f0ff5 0x231428f85d1024a) (w 0x64c06f85130a32 0x1ce204fc0e501c6 0x8a00ec537003a 0x20d40148023802a))) (q (q (w 0x38e176816881bf 0x18b2072c2ed02a9 0x111c03441258152 0x18b2034c44d0c56) (w 0x1104319415581a6 0x186a034c06902d3 0xf0c0f5415582aa 0x4600881f883d7)) (q (w 0x712083c3cb020d 0x63c31141c5881e 0x7e61f18622831f 0x188a105c3e70c45) (w 0xf94311421387ba 0x8661ef8622842b 0x188a0c6c18d0c45 0xec31140418082))))) (q (q (q (q (w 0x3de07b86228077 0x188a08ec11d0c45 0xfc31140fb81f6 0x86e3a38622807f) (w 0xfa207fc12301fd 0x54c07f41238246 0x12a07fc3a3074e 0xfac36f84550862)) (q (w 0x114c08c85ec8097 0x1d6c18e81268233 0x3540ae406f80de 0xdec14785ed0d16) (w 0x1b6206ac5f50b4e 0xc641a8836b03a6 0xfb4118412788be 0x182c2aa847707e6))) (q (q (w 0x7cc3a684bd004e 0x18a2013c193106e 0x4620a9c635000e 0x3ec11e411987a6) (w 0x40401740fb8426 0x57611b83e1005f 0x1a5c26387eb02b1 0x202400e84d082b3)) (q (w 0x6ac014821f05f6 0x14dc2a582030326 0xa4c170401d897a 0x42c09f402985c6) (w 0x8dc079413f8796 0x2407b81ba81e7 0x24e04680ab0126 0x9ba07bc0690c4d)))) (q (q (q (w 0x13c032804900a2 0x13e0c581388093 0xa72028c0010c55 0x12f42a581d706da) (w 0x1962f6868b0bee 0x2f40d380a50281 0x3bc032802c814b 0x64c2f586850a6e)) (q (w 0x12f441b812d002a 0x142016c4550bee 0x822028c115088a 0x144314406581a2) (w 0x111431540518886 0xfac114811681df 0x45e07c83a5074e 0xfe01d803f0011))) (q (q (w 0xc5c3b9809500b1 0x19a022c621008a 0x11e06b8047031e 0x18aa033c213022d) (w 0x6dc26640958352 0x17dc29b808b01be 0x28a045c01508aa 0xde44a781ff0242)) (q (w 0xaa40e7819b009e 0x17dc2a580d30316 0x17cc2ec85f50b4e 0x5f402c404f88aa) (w 0x16606880650252 0x5da002c0050115 0x47410b8053031a 0x1fc06d4053882e)))))) (q (q (q (q (q (w 0x136231804c80cb 0x7fc1a6811b013d 0x1b40378023003a 0x4b402c8871002a) (w 0x152c2f683d5106e 0x17d42d385eb0d0a 0x14dc0ec85f30bb2 0x11542fb84bd0162)) (q (w 0x62403840158326 0x1a142fb850d0a6e 0xf5422c85eb0e0e 0x34c154820e803b) (w 0x3c400e88c5001e 0x62408584330106 0x1a142fb850d0a6e 0x17d42d385eb0e0e))) (q (q (w 0x35200ec3d508b2 0x17d42d387ff063a 0x1441b405981a2 0x12f429b812d00b2) (w 0x8140d540058bee 0x1c6095826e80df 0x18ca03fc0410c35 0x92c319408b887e)) (q (w 0x2c64858626813f 0x18a2069c40703dd 0x82c22e40d58df6 0x31602080c481b7) (w 0x117c121835500d5 0x18444780d880d7 0x37e045862a81b3 0x19ca08bc34f0c6d)))) (q (q (q (w 0x15e319843d00ae 0x101c10286cd0365 0x37c08b80570c6e 0x15e0b481c90c4e) (w 0x1c0400981490085 0x30408982a9054a 0xc74042852302a2 0xaa403f82628027)) (q (w 0x26410340438542 0x12f41bb860b069a 0x74441b85a30406 0x4ca03fc31d0342) (w 0x8dc021807f00f2 0x17443540438416 0x9c2a5853700f6 0x47c10380190c16))) (q (q (w 0x10c31783ed038e 0x7cc31386310326 0x1a7c314831d087a 0x1d22009c0130c66) (w 0x4cc1e580730f5e 0x9e1f9843d0c62 0x197432981071125 0x68c2168461004e)) (q (w 0x1a2c08884730f82 0x15042a186890e0e 0x16a403c807b0102 0x42423a834103e6) (w 0x4c21e818903ee 0x18cc06f8057063a 0x18b4310816901a2 0x22c179813a8027))))) (q (q (q (q (w 0x4c31a86330932 0x10ec48586368027 0x4c319824b0c4e 0x804137401382d2) (w 0x14c444c402783d2 0x101c0c9820510aa 0x9043dc862e8087 0x414013858f046e)) (q (w 0x73c38b861b0206 0x184c2a585370b7e 0x10c44c809d0c32 0x64c31b8407040a) (w 0x11040b1803b0c4e 0x6a41a1869f0876 0x18cc009862b0496 0x9e31a808b0c5a))) (q (q (w 0x27c319813f0439 0x55437a4043804e 0x173403c862f020a 0x3cc31b849305a2) (w 0x6a434f804302c6 0x18ac01380130686 0x9e31a808b0c66 0x6a401381850cc1)) (q (w 0xda013c08b0c56 0x61431a849905de 0x18cc04580270c6a 0xdbc3cd40138026) (w 0x2c41254027868e 0x4c31981990882 0x10341a884868027 0x2f407587c0806f)))) (q (q (q (w 0x17b434585f7097a 0x15e0a288628087 0x1760bd8161043d 0x1ce07d815f0011) (w 0x39c246842d0269 0x23c2038205109a 0xe4024405780ae 0x5fa01ec03d0012)) (q (w 0x19e437f81c5024e 0x17642f586970f4e 0x198a024c4550be6 0xf3c010407b80a2) (w 0xfac1d4402187da 0x12f4489892101ba 0x1fe2f6868b0bee 0x21c1ed801b01fd))) (q (q (w 0xf60fa803c8037 0xd9443080a70011 0xcbc01a8239049a 0x206174828705a6) (w 0x9ba042c44d0c55 0xd941b086e70d92 0x65203bc2e900ee 0x704271834b015e)) (q (w 0x19409e83f30a2e 0x1d43a08165006e 0x1adc22f8315009a 0x17ac34b85ed0d16) (w 0x18aa01bc01308aa 0x45402b404d8892 0x1c1c34b804d0c62 0x17cc2a58537097a)))))))) (q (q (q (q (q (q (w 0x64c22a85f70bd6 0x111431b80850c4e 0x12026c0130c56 0x11542fb84bd0196) (w 0x1631381930026 0xfb4031807901f9 0x2dc03c884480af 0xbb402b862f046e)) (q (w 0x940a982d9021e 0x4c02684530bda 0x18ba032c11500c7 0x20aa02bc21500ae) (w 0x1c11b8727066a 0x4c02682d9021e 0x1bc403140758432 0x18e009821900ea))) (q (q (w 0x18b403180650025 0x45422985ed00ae 0x94176815300c6 0x13416c862d021e) (w 0xec10640258026 0xa24103862100e6 0xe8c393810107d6 0x11542f6868b046e)) (q (w 0x8642358013004a 0x60401180288077 0x5c2178319035e 0x16842dd84770112) (w 0x1a142fb84bd0bb6 0x3a410386f10bd6 0x11542f6868b07da 0x1200bc62f0026)))) (q (q (q (w 0xb0401d862f0896 0x32002c3ad004a 0x18a431b8281006e 0x134012800500a2) (w 0x229417e40058026 0x9422a85eb0d2e 0x4c02680050c62 0x30c1c68016801b)) (q (w 0x30c01640178026 0x34313801702ae 0x9400286310026 0x6a40a94005809a) (w 0x4c0268005001b 0x114c03785f6800b 0x189c009800507aa 0x5e2228637089a))) (q (q (w 0x69444782370035 0x1417681190c5e 0x5c087862b001a 0x5d200dc62d0026) (w 0x18ac00688a907aa 0x18c40098017000a 0x10b438a40238036 0x5041af8107039a)) (q (w 0x1a2c0bc85eb0e0e 0x8dc02184bd0bda 0x18c417681190c5e 0x21c401186370036) (w 0x17dc2a58341019a 0x43c002800d1152 0x4c00b862b0c5a 0x6c0c9885c8037))))) (q (q (q (q (w 0x17dc31784bd046e 0x3417688a90232 0x18b400b862b021e 0x20200bc013000a) (w 0x11d4006401b90be 0x8e0028013009a 0xf6c11b804b0745 0x18a406480230c5e)) (q (w 0x134006800503fa 0x91c02e40238026 0x13ec03f806d0282 0x127c1a080a5004e) (w 0x113c0c488710372 0x14342a5846b06d2 0x17cc2ec87070d0a 0x17dc25e868b02f2))) (q (q (w 0x229431b800b037e 0x8dc00b85eb0d2e 0x8c318810d0c5e 0xf5422985ed0d02) (w 0x1340fe8629001a 0x189a005c0050026 0x340fe800b002a 0x4c0028017009a)) (q (w 0xbb41ed802e800b 0x562005c005046e 0x8142f5819d013a 0x5622c8013880e) (w 0x3e411b8215074d 0x218401a4017800a 0x18d4414821105d2 0x1c3154023800a)))) (q (q (q (w 0x9631980230c6a 0x1407c81f90e39 0xd3c015821c804f 0x65a014c43d0c62) (w 0x1442581e50362 0x18ac01480268057 0x18d4012802b0c5a 0x8e01281710046)) (q (w 0x81449680870c61 0x1407c80230c66 0x9e203814a804b 0x9c014c4490c61) (w 0x8c22f862b07aa 0x9c00586308057 0xac0e1862d07aa 0x8c22f846b0c66))) (q (q (w 0x744c54025804a 0x18dc222862b0c5a 0x18cc00b8023004a 0x5cc05088e2803b) (w 0x96c3108241030e 0x3c4019800f01b2 0x152c17681890106 0x17dc29b88c50a1a)) (q (w 0x1114315810b1152 0x454447800f8c6e 0x8dc00581a50c62 0x5c00e802308d6) (w 0x2e07b80250c66 0x5e31380270c61 0x2c011846b02b9 0x2e00582f1000a)))))) (q (q (q (q (q (w 0xd9402a818d018d 0x35c0498071007a 0x8540ef8333011a 0x2a4022401d800a) (w 0x18cc028801c8047 0x24b4318401d8016 0x7431a80d500ce 0x73c37f861b0046)) (q (w 0x17d42a586970b4e 0x115410285f70bd6 0x189c31480510c6e 0x14005862b0c66) (w 0x18dc06a814c803b 0x9600580510c6a 0x1aca015c0d10c7d 0x5b40b780ab0072))) (q (q (w 0xf400f814f0322 0x5540ed833303be 0x8143d480cd0152 0x940ee86370312) (w 0x2c028849d003a 0x71200ec00506d2 0xc543a080bb0f82 0x189c00e862a803f)) (q (w 0x961e58026803b 0x9408583cb0285 0x743194027880e 0x18dc0e1800c803b) (w 0x7400580510c4e 0x2c314401d8c66 0xbe21f862a805b 0xce21f81310c55)))) (q (q (q (w 0xb401981710039 0x6d200ec627003a 0x1404b402d800a 0xd600280908067) (w 0x77a01bc00501d9 0x140f04039800a 0x10e00281d48077 0x232022c005029d)) (q (w 0x140f1404b800a 0x15600280b8809b 0x79a008c0050021 0x1410d4057800a) (w 0x1600280f880bb 0x18b2031c19f0059 0x45400a401d803a 0x22c00e82eb0c62))) (q (q (w 0x2c08740158892 0x1f2032c015003a 0x11741d3802d0932 0x197c10a82f300ba) (w 0x18a016c0050016 0x18cc10a800500ba 0xb400a862b0006 0x7c2001c01d00ca)) (q (w 0x18ca002c00b004e 0x117c012824b00ca 0x1940018005012a 0x1ec32f4003802a) (w 0x560288636800b 0x2e00186330016 0x18da00ac0150c65 0x189c005843b0006))))) (q (w 0xba40e5400380d2 0x21843db400b809a 0x217c01a80570016 0x19d2005c01b05d2) (w 0x1dc005864102b6 0x12200dc659040a 0x761f689271242 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,229),(2,136353669955668),(3,139102516093015),(5,16980304085),(6,8322490455),(7,37388858049738635088223684833741037609),(8,139104932765853),(9,113949228460462388095541303),(10,16644735102),(11,8486321998865751670825),(13,74961333875425488650829921),(14,7708107969400784408251530908278846),(15,7707630123941009691140472888270910),(16,69827377963109),(17,106397278744909415711416375),(20,1761382),(21,1035913683048079393),(23,2039894),(24,495453140125728785),(25,14295474325),(27,1315075283132653572),(28,16980091037),(29,1148557008301686957),(30,8043573137643249221777),(31,9799016488),(32,9731907624),(33,16711622710),(34,140754468348077),(35,7674624743720103247912),(37,14429692051),(39,4464580496280561049617),(40,17114497145),(41,1148544910317723688),(42,140199410892957),(43,14295408774),(44,207266331238429),(45,1657393389731881001),(46,16711622696),(47,1153060608130384081),(48,140202431127709),(52,183),(53,4686036001307274960975),(68,125352715165764),(77,1657381842846064677),(81,33551454981412405790564396),(89,1044953874766004359),(90,572013784303329321),(95,314468205776475773916842106912),(98,8560302678877800636456),(103,21475074065),(105,38387896264764402701041726),(109,1153058408301527080),(113,123709353599109),(114,123709353599123),(116,1711436585126076507),(119,2089046),(122,1153060608130121900),(123,54),(145,1117020816129425449),(146,15033663521),(151,986407079945412756),(152,572010484829167671),(155,572025879065829446),(163,1603350193733673028),(179,972894631258988692),(181,68727597736028),(193,1878069771070382116),(212,8322211925),(214,70125999554385141145075847),(215,3320792278522472734724),(222,13208337187768711438383),(228,2089080),(231,175928370511889),(242,1139547610023633080),(245,1612345298226176079),(246,1657384043480211504),(250,14631444625),(253,544988887467565097),(261,16712015912),(268,15638257704),(270,2039862),(290,1612415118959484998),(293,2039910),(381,1396163717401862163),(409,139102919516317),(594,216055242866692),(598,213858904293420),(611,1720444883556876350),(667,3547447),(677,3547457),(723,3514721),(733,208915598884965),(735,3449191),(748,3481969),(772,38388006945228844958466096),(823,136354743525417),(832,3416421),(837,3416445),(843,3383679),(847,14563606612),(855,38387453493361538668937248),(888,15301812329),(895,1720444883154198590),(899,3383655),(932,1026920778988101686),(978,139103322153108),(988,1612358492500041798),(1000,563016480653590596),(1016,1044953874094424145),(1019,37783433336941040001228877),(1022,13577366645385034596400),(1046,1603340847884836900),(1062,1720444884832075831),(1064,130307430326444),(1082,1148557009039925461),(1108,25233924137),(1148,4686036001307274756144),(1154,887277854189723746),(1166,1657384043480219689),(1168,208915598770235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753174 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1a2c00e800b0c69 0x114c2fb85ed0a96 0x189c378862f040a 0x18ac314801b0006) (w 0x2e315844d0c5a 0xe401e804501e9 0x35c31a83330006 0x8c30d801f0096)) (q (w 0x8140e786ff0de2 0x17dc2a58481093a 0x17d42d385ed0d16 0x2c22a85eb0d2e) (w 0x18cc31686270006 0x6e001862e8017 0xbc315844d0015 0x18bc05a86308017))) (q (q (w 0x4c4314401d8006 0x8e0068632803f 0x8431940258016 0x2fa012c0250036) (w 0x9e1e880b50056 0x82c35780410fe1 0x1ee412081250c36 0x1a7c01886130b7e)) (q (w 0xd3c1e18407098e 0x44160844f0016 0x6c21e8631040a 0x6a015c0250c6a) (w 0xd3c31a8011004e 0xac012843d0016 0x36a008c025043a 0x174160844f0d3e)))) (q (q (q (w 0x9421e801d004f 0x1204008846b0936 0x1d241e086088057 0x110422e81890cae) (w 0xd3c021869f004e 0xc160844f087a 0x1204235849b0056 0x4600580250022)) (q (w 0x3dc008801f0015 0x15c3d2400b8c5a 0x7e175862a8023 0xf3c22980130051) (w 0x7c315862f0c66 0x4e31380030016 0xb9c12082530489 0x18bc315800b003e))) (q (q (w 0x1c1c056835b0006 0x18cc1e784530bd6 0x4c005862b0c5e 0xda009c02f0006) (w 0x4a00fc4ad09de 0x3600d8021001a 0x18ca010c05d0c65 0x2c006802103ca)) (q (w 0x15c400c84a48043 0xaac17d81470736 0x62c3fb85370d02 0x23e406986190c22) (w 0x2c1b48205109a 0x101c03583ed08be 0x4c09b82470712 0x18d400d8627004b))))) (q (q (q (q (w 0x3431940218042 0x92c1e18020801b 0x92010c01b001a 0x7402140258786) (w 0x117c00b401d887a 0x10f400e81e50c6a 0x841e8800b001a 0x6a4314400b8036)) (q (w 0x9431840138026 0x189c21e80130036 0x32005c00d0016 0x18da005c00b0882) (w 0x36005862b088a 0xa9404d40138046 0x248400c81af003e 0x1f4441681bd01d2))) (q (q (w 0x41c483ed03d6 0x1c1c2f6868b0d02 0x114c2f985d90bd6 0x241416b4017878a) (w 0x5c31682ed0672 0x1401980130712 0x3400d83c50002 0xc940d740058016)) (q (w 0x16ec23b801908c2 0x2241f681eb105a 0x1a2c34080010c42 0x114c2f587070bda) (w 0x4c0028003078a 0x18cc313801b001a 0x2c31b400180d2 0xfc0d68008800b)))) (q (q (q (w 0x394097816701c6 0x18c431082190066 0x14c02380548013 0x186a009c04103ea) (w 0x18400986f1009e 0x4e001863100a2 0x4c31682ed0011 0x2602880010c42)) (q (w 0x33c11480c50c35 0x18b42a582ed0112 0x86422a80590bee 0x18d400480010c62) (w 0x189c0018051000e 0x1a43198005001a 0x2621d80048003 0x7ec0b540018002))) (q (q (w 0x18d40c4862f0ffa 0x11642f985d9000e 0xc000862d07aa 0x140e4800501de) (w 0xf2c21e866c8027 0xc000866f07a2 0x1e003800c802f 0x2ca006c0130c51)) (q (w 0x4401d805f10a2 0xbb424a833710ea 0xa8400740118006 0xfb40a3891d0452) (w 0x1a042ec862f0c4e 0x18d445485ed0be6 0xeb409180170022 0xc0058001089e)))))) (q (q (w 0x36006800500d2 0x60c10f80e10145 0xfb402d892103da 0x1a2c2ec862f0c4e) (w 0x17dc2f685f30a96 0x18d40c480171152 0x1a40018001000e 0x7240024001801a)) (q (w 0x616086290002 0x24000800b0029 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h30 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2753174 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1557 32),(R (R Z2802 u117 117) u120 120),Z3874⟩,⟨Z476,(R u37 Z1914 37),Z3211,Z476⟩,⟨(R Z932 u81 81),(R u37 Z2291 37),Z3505,(R Z932 u81 81)⟩,⟨(R u32 Z1193 32),Z2484,Z3716,(R u32 Z1193 32)⟩⟩,⟨⟨Z88,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u56 Z2869 56),(R (R Z3918 u12 12) u76 76)⟩,⟨Z532,Z2011,Z3317,Z532⟩,⟨Z972,Z2347,Z3563,Z972⟩,⟨Z1288,Z2579,Z3758,Z1288⟩⟩,⟨⟨(R u100 Z186 100),Z1765,(R u123 (R u121 Z3029 121) 123),Z3958⟩,⟨(R Z697 u30 30),Z2117,Z3351,(R Z697 u30 30)⟩,⟨(R u85 Z1066 85),Z2373,Z3614,(R u85 Z1066 85)⟩,⟨Z1352,Z2647,Z3789,Z1352⟩⟩,⟨⟨Z401,(R u100 Z1869 100),(R u57 Z3111 57),Z4122⟩,⟨Z896,(R (R Z2193 u44 44) u59 59),Z3445,Z896⟩,⟨(R u21 Z1140 21),(R u79 Z2421 79),Z3649,(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),(R u100 Z2687 100),Z3833,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1566,(R u56 Z2812 56),Z3878⟩,⟨(R Z480 u12 12),(R u101 Z1939 101),(R (R Z3233 u59 59) u64 64),(R Z480 u12 12)⟩,⟨Z944,Z2330,Z3510,Z944⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u57 Z2490 57),Z3722,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u1 Z102 1),Z1712,(R (R u56 Z2884 56) u64 64),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u79 Z555 79),(R u56 Z2031 56),Z3321,(R u79 Z555 79)⟩,⟨(R Z1011 u28 28),Z2354,Z3569,(R Z1011 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2592 u113 113) u122 122),Z3763,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z288,(R (R Z1787 u33 33) u36 36),(R u123 (R u121 Z3039 121) 123),Z4027⟩,⟨(R u79 Z773 79),(R (R Z2141 u44 44) u58 58),Z3399,(R u79 Z773 79)⟩,⟨(R u21 Z1082 21),Z2383,Z3618,(R u21 Z1082 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u56 Z2652 56),Z3813,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z406,(R u37 Z1879 37),(R Z3129 u53 53),Z4138⟩,⟨Z901,(R u100 Z2251 100),Z3469,Z901⟩,⟨(R u21 Z1144 21),Z2435,Z3665,(R u21 Z1144 21)⟩,⟨(R u85 Z1487 85),(R Z2695 u120 120),Z3854,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u79 Z1595 79),Z2823,Z3882⟩,⟨Z495,(R u37 Z1961 37),(R Z3261 u125 125),Z495⟩,⟨Z956,Z2336,Z3519,Z956⟩,⟨(R (R Z1230 u96 96) u120 120),Z2548,Z3745,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z139,(R (R Z1735 u33 33) u36 36),(R u57 Z2925 57),(R (R Z3933 u12 12) u76 76)⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z2048 100),Z3326,(R (R Z642 u5 5) u15 15)⟩,⟨Z1037,Z2362,Z3575,Z1037⟩,⟨Z1326,Z2606,Z3775,Z1326⟩⟩,⟨⟨Z333,(R u100 Z1798 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4049⟩,⟨(R u32 Z793 32),(R (R Z2166 u105 105) u122 122),Z3417,(R u32 Z793 32)⟩,⟨(R u85 Z1107 85),Z2390,Z3635,(R u85 Z1107 85)⟩,⟨(R Z1388 u89 89),(R u56 Z2660 56),Z3825,(R Z1388 u89 89)⟩⟩,⟨⟨(R u1 Z420 1),Z1905,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4147⟩,⟨(R Z908 u17 17),(R u100 Z2263 100),Z3489,(R Z908 u17 17)⟩,⟨(R u85 Z1159 85),Z2450,Z3690,(R u85 Z1159 85)⟩,⟨Z1536,(R u56 Z2766 56),Z3861,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1601 u96 96),Z2852,Z3886⟩,⟨Z505,(R u37 Z1973 37),Z3302,Z505⟩,⟨Z967,Z2343,Z3525,Z967⟩,⟨(R u57 Z1248 57),(R Z2562 u58 58),Z3753,(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1753 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩,⟨(R u79 Z648 79),(R u57 Z2070 57),Z3333,(R u79 Z648 79)⟩,⟨Z1041,Z2368,Z3610,Z1041⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z2616 u59 59),Z3783,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R u100 Z1865 100),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4062⟩,⟨(R u79 Z807 79),Z2170,Z3425,(R u79 Z807 79)⟩,⟨Z1129,(R u79 Z2412 79),Z3642,Z1129⟩,⟨Z1435,Z2675,Z3829,Z1435⟩⟩,⟨⟨Z459,(R u37 Z1910 37),(R (R Z3205 u122 122) u125 125),Z459⟩,⟨Z924,(R u37 Z2278 37),Z3496,Z924⟩,⟨Z1182,(R (R Z2460 u44 44) u64 64),Z3710,Z1182⟩,⟨Z1546,Z2771,Z3866,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1558 32),(R (R Z2803 u117 117) u120 120),Z3875⟩,⟨Z477,(R u101 Z1934 101),Z3227,Z477⟩,⟨Z936,Z2299,Z3506,Z936⟩,⟨Z1194,Z2485,Z3718,Z1194⟩⟩,⟨⟨(R u1 Z90 1),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u56 Z2880 56) u64 64),(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R Z533 u12 12) u15 15),(R u56 Z2019 56),Z3318,(R (R Z533 u12 12) u15 15)⟩,⟨Z989,Z2348,Z3564,Z989⟩,⟨Z1296,(R (R Z2588 u113 113) u122 122),Z3759,Z1296⟩⟩,⟨⟨(R Z270 u5 5),Z1782,(R u123 (R u121 Z3036 121) 123),Z3960⟩,⟨Z720,Z2135,Z3357,Z720⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2374,Z3615,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1353,(R u56 Z2648 56),Z3791,Z1353⟩⟩,⟨⟨Z403,(R u100 Z1870 100),(R u57 Z3112 57),Z4123⟩,⟨Z897,(R (R Z2194 u44 44) u59 59),Z3446,Z897⟩,⟨(R u21 Z1141 21),(R u79 Z2424 79),Z3651,(R u21 Z1141 21)⟩,⟨(R u21 Z1461 21),Z2688,Z3835,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨Z35,Z1571,(R u56 Z2813 56),Z3879⟩,⟨(R Z481 u12 12),(R u101 Z1941 101),(R (R Z3234 u59 59) u64 64),(R Z481 u12 12)⟩,⟨Z945,Z2332,Z3512,Z945⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3724,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z103 1),Z1729,(R (R u56 Z2885 56) u64 64),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u79 Z556 79),(R Z2033 u36 36),Z3322,(R u79 Z556 79)⟩,⟨(R Z1013 u28 28),Z2356,Z3570,(R Z1013 u28 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z2593 u122 122),Z3769,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1788 u33 33) u36 36),(R u123 (R u121 Z3040 121) 123),Z4033⟩,⟨(R u79 Z775 79),(R Z2142 u58 58),Z3408,(R u79 Z775 79)⟩,⟨(R u21 Z1083 21),Z2385,Z3619,(R u21 Z1083 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u56 Z2654 56),Z3816,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,Z4140⟩,⟨Z903,(R u100 Z2254 100),Z3471,Z903⟩,⟨Z1154,Z2437,Z3666,Z1154⟩,⟨(R (R Z1496 u89 89) u125 125),Z2753,Z3858,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u79 Z1596 79),Z2824,Z3883⟩,⟨Z502,(R u37 Z1969 37),Z3291,Z502⟩,⟨(R Z957 u17 17),Z2340,Z3521,(R Z957 u17 17)⟩,⟨(R u57 Z1239 57),Z2551,Z3746,(R u57 Z1239 57)⟩⟩,⟨⟨Z141,(R u100 Z1749 100),(R u57 Z2926 57),(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z2050 100),Z3327,(R (R Z644 u5 5) u15 15)⟩,⟨Z1038,Z2365,Z3577,Z1038⟩,⟨Z1328,Z2610,Z3776,Z1328⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1799 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4054⟩,⟨(R u32 Z797 32),(R (R Z2167 u105 105) u122 122),Z3418,(R u32 Z797 32)⟩,⟨(R u85 Z1109 85),Z2394,Z3637,(R u85 Z1109 85)⟩,⟨Z1422,Z2662,Z3826,Z1422⟩⟩,⟨⟨Z429,(R u37 Z1906 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4152⟩,⟨Z920,(R u100 Z2266 100),Z3491,Z920⟩,⟨(R u85 Z1167 85),(R (R Z2456 u44 44) u64 64),Z3691,(R u85 Z1167 85)⟩,⟨Z1543,(R u56 Z2767 56),Z3862,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1614 32),(R (R Z2855 u117 117) u120 120),(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z507 u76 76),(R u101 Z1987 101),(R (R Z3314 u96 96) u120 120),(R Z507 u76 76)⟩,⟨Z968,Z2344,Z3540,Z968⟩,⟨(R u57 Z1251 57),(R Z2563 u58 58),Z3754,(R u57 Z1251 57)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1754 100),(R u123 (R u121 Z3026 121) 123),Z3945⟩,⟨Z671,(R u57 Z2074 57),Z3337,Z671⟩,⟨(R u21 Z1044 21),Z2369,Z3611,(R u21 Z1044 21)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z2618 u59 59),Z3784,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z370,(R u100 Z1866 100),Z3097,Z4063⟩,⟨(R u79 Z812 79),Z2185,Z3427,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),(R u79 Z2415 79),Z3644,(R u21 Z1130 21)⟩,⟨(R (R Z1441 u76 76) u96 96),(R u100 Z2676 100),Z3830,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z465,(R u37 Z1911 37),(R (R Z3206 u122 122) u125 125),Z465⟩,⟨Z925,(R u37 Z2284 37),Z3498,Z925⟩,⟨(R u32 Z1187 32),(R (R Z2461 u44 44) u64 64),Z3712,(R u32 Z1187 32)⟩,⟨(R Z1547 u96 96),(R Z2778 u53 53),Z3868,(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1560 32),Z2806,Z3876⟩,⟨Z478,(R u101 Z1937 101),Z3231,Z478⟩,⟨Z941,(R (R Z2325 u105 105) u125 125),Z3508,Z941⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2486,Z3719,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u56 Z2881 56) u64 64),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u79 Z550 79),(R u56 Z2025 56),Z3319,(R u79 Z550 79)⟩,⟨Z990,Z2349,Z3566,Z990⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2589 u113 113) u122 122),Z3761,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z284,Z1783,(R u123 (R u121 Z3037 121) 123),Z4018⟩,⟨Z723,(R (R Z2138 u44 44) u58 58),Z3359,Z723⟩,⟨(R u21 Z1077 21),Z2375,Z3616,(R u21 Z1077 21)⟩,⟨Z1358,Z2649,Z3792,Z1358⟩⟩,⟨⟨Z404,(R u37 Z1873 37),(R u57 Z3117 57),Z4133⟩,⟨Z898,(R (R Z2195 u44 44) u59 59),Z3449,Z898⟩,⟨(R u21 Z1142 21),(R u79 Z2426 79),Z3661,(R u21 Z1142 21)⟩,⟨(R u21 Z1462 21),(R u100 Z2689 100),Z3837,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1579 u15 15),(R u56 Z2814 56),Z3880⟩,⟨Z491,(R u37 Z1959 37),(R (R Z3236 u59 59) u64 64),Z491⟩,⟨Z946,Z2333,Z3515,Z946⟩,⟨Z1214,Z2541,Z3735,Z1214⟩⟩,⟨⟨(R u1 Z104 1),Z1732,(R u57 Z2923 57),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u79 Z557 79),(R u100 Z2042 100),Z3323,(R u79 Z557 79)⟩,⟨(R Z1014 u28 28),Z2359,Z3572,(R Z1014 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2594,Z3773,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1796 100),(R u123 (R u121 Z3041 121) 123),Z4034⟩,⟨Z777,(R (R Z2143 u44 44) u58 58),Z3412,Z777⟩,⟨(R u85 Z1105 85),Z2387,Z3620,(R u85 Z1105 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2656,Z3823,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1889 101),Z3166,Z4141⟩,⟨(R Z904 u17 17),(R u100 Z2260 100),Z3475,(R Z904 u17 17)⟩,⟨(R u85 Z1156 85),Z2439,Z3668,(R u85 Z1156 85)⟩,⟨Z1532,(R u56 Z2764 56),Z3859,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1598 79),(R Z2832 u53 53),Z3884⟩,⟨Z503,(R u37 Z1970 37),Z3293,Z503⟩,⟨(R Z959 u17 17),Z2341,Z3522,(R Z959 u17 17)⟩,⟨(R u57 Z1242 57),Z2557,Z3749,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u100 Z1750 100),(R u57 Z2927 57),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u79 Z645 79),(R u100 Z2055 100),Z3328,(R u79 Z645 79)⟩,⟨Z1039,Z2366,Z3578,Z1039⟩,⟨(R (R Z1336 u89 89) u122 122),Z2613,Z3778,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1800 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4057⟩,⟨(R (R Z799 u12 12) u15 15),(R (R Z2168 u105 105) u122 122),Z3420,(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1111 85),Z2399,Z3639,(R u85 Z1111 85)⟩,⟨Z1424,(R u56 Z2665 56),Z3827,Z1424⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1907 37),(R (R Z3183 u30 30) u58 58),Z4165⟩,⟨Z922,(R Z2272 u76 76),Z3493,Z922⟩,⟨(R u85 Z1171 85),(R (R Z2458 u44 44) u64 64),Z3707,(R u85 Z1171 85)⟩,⟨Z1544,(R u56 Z2768 56),Z3863,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z2856 u117 117) u120 120),Z3910⟩,⟨Z512,(R u101 Z2000 101),(R (R Z3315 u96 96) u120 120),Z512⟩,⟨Z969,Z2345,Z3543,Z969⟩,⟨(R u57 Z1254 57),(R Z2565 u58 58),Z3756,(R u57 Z1254 57)⟩⟩,⟨⟨(R u100 Z180 100),Z1758,(R u123 (R u121 Z3027 121) 123),Z3953⟩,⟨Z684,(R u57 Z2076 57),Z3339,Z684⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2371,Z3612,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1340 u122 122),(R Z2619 u59 59),Z3786,(R Z1340 u122 122)⟩⟩,⟨⟨Z371,(R u100 Z1867 100),(R Z3104 u122 122),Z4117⟩,⟨Z883,Z2188,Z3428,Z883⟩,⟨(R u21 Z1131 21),(R u79 Z2417 79),Z3645,(R u21 Z1131 21)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2677,Z3831,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z466,(R u37 Z1912 37),(R (R Z3207 u122 122) u125 125),Z466⟩,⟨Z929,(R u37 Z2287 37),Z3500,Z929⟩,⟨Z1188,Z2482,Z3713,Z1188⟩,⟨Z1553,Z2796,Z3871,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1562 32),(R u56 Z2811 56),Z3877⟩,⟨Z479,(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64),Z479⟩,⟨Z943,Z2329,Z3509,Z943⟩,⟨(R u32 Z1199 32),Z2487,Z3721,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u56 Z2883 56) u64 64),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u79 Z551 79),Z2026,Z3320,(R u79 Z551 79)⟩,⟨Z995,Z2353,Z3568,Z995⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2591 u113 113) u122 122),Z3762,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z287,Z1785,(R u123 (R u121 Z3038 121) 123),Z4026⟩,⟨(R u79 Z772 79),(R (R Z2140 u44 44) u58 58),Z3380,(R u79 Z772 79)⟩,⟨(R u21 Z1080 21),Z2382,Z3617,(R u21 Z1080 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2651,Z3800,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z405,(R u37 Z1875 37),(R u57 Z3118 57),Z4134⟩,⟨Z899,(R Z2218 u105 105),Z3458,Z899⟩,⟨(R u21 Z1143 21),(R u79 Z2428 79),Z3663,(R u21 Z1143 21)⟩,⟨(R u85 Z1475 85),(R u100 Z2693 100),Z3841,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1591 79),(R u56 Z2815 56),Z3881⟩,⟨Z492,(R u37 Z1960 37),(R Z3237 u59 59),Z492⟩,⟨Z954,Z2335,Z3517,Z954⟩,⟨Z1220,Z2547,Z3742,Z1220⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1734 u33 33) u36 36),(R u57 Z2924 57),(R (R Z3932 u12 12) u76 76)⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z2044 100),Z3325,(R (R Z639 u5 5) u15 15)⟩,⟨(R Z1015 u28 28),Z2361,Z3574,(R Z1015 u28 28)⟩,⟨Z1325,Z2604,Z3774,Z1325⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1797 100),Z3052,Z4048⟩,⟨(R u32 Z791 32),(R (R Z2164 u105 105) u122 122),Z3415,(R u32 Z791 32)⟩,⟨(R u85 Z1106 85),Z2388,Z3632,(R u85 Z1106 85)⟩,⟨(R Z1367 u59 59),(R u56 Z2658 56),Z3824,(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z415 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3179 u58 58) u64 64),Z4145⟩,⟨(R Z906 u17 17),Z2261,Z3488,(R Z906 u17 17)⟩,⟨(R u85 Z1158 85),Z2444,Z3670,(R u85 Z1158 85)⟩,⟨Z1533,(R u56 Z2765 56),Z3860,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u79 Z1599 79),Z2850,Z3885⟩,⟨Z504,(R u37 Z1972 37),Z3296,Z504⟩,⟨(R Z962 u17 17),Z2342,Z3524,(R Z962 u17 17)⟩,⟨(R u57 Z1245 57),Z2560,Z3752,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u100 Z1752 100),(R u57 Z2928 57),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u79 Z647 79),(R u57 Z2067 57),Z3331,(R u79 Z647 79)⟩,⟨Z1040,Z2367,Z3579,Z1040⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2615 u59 59),Z3780,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),(R u100 Z1801 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4058⟩,⟨(R u79 Z805 79),(R Z2169 u122 122),Z3424,(R u79 Z805 79)⟩,⟨(R u85 Z1112 85),(R Z2406 u15 15),Z3641,(R u85 Z1112 85)⟩,⟨Z1429,(R Z2671 u36 36),Z3828,Z1429⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1908 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨Z923,Z2276,Z3495,Z923⟩,⟨Z1180,(R Z2459 u64 64),Z3708,Z1180⟩,⟨Z1545,Z2770,Z3864,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u56 Z2863 56),Z3911⟩,⟨Z528,Z2009,(R (R Z3316 u96 96) u120 120),Z528⟩,⟨Z970,Z2346,Z3560,Z970⟩,⟨(R Z1256 u17 17),(R Z2567 u58 58),Z3757,(R Z1256 u17 17)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1763 u97 97),(R u123 (R u121 Z3028 121) 123),Z3954⟩,⟨(R Z695 u30 30),(R u57 Z2080 57),Z3341,(R Z695 u30 30)⟩,⟨(R u85 Z1060 85),Z2372,Z3613,(R u85 Z1060 85)⟩,⟨Z1341,(R Z2643 u113 113),Z3787,Z1341⟩⟩,⟨⟨Z376,(R u100 Z1868 100),(R u57 Z3106 57),Z4121⟩,⟨Z894,(R (R Z2191 u44 44) u59 59),Z3430,Z894⟩,⟨(R u21 Z1133 21),(R u79 Z2418 79),Z3647,(R u21 Z1133 21)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u100 Z2683 100),Z3832,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z469,(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125),Z469⟩,⟨(R Z930 u81 81),(R u37 Z2290 37),Z3501,(R Z930 u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2483,Z3715,(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u32 Z1554 32),Z2797,Z3873,(R u32 Z1554 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

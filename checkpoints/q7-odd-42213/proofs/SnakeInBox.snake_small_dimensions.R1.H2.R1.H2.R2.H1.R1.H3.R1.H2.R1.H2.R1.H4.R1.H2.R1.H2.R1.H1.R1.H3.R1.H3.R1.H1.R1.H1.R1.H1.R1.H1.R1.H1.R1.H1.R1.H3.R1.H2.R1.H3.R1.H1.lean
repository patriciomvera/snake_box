import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 9224371956933029675162) (lf 3473749)) (node (lf 9887797121270329483268) (lf 16845889723) (lf 128108474179749) (lf 109960827043856)) (node (lf 1212552) (lf 117111747322053) (lf 202317387923504) (lf 2064419)) (node (lf 8412526040113556504708) (lf 5302181903) (lf 3178765) (lf 15772221512))) (node (node (lf 2483200005) (lf 11215841098488869093392) (lf 139103322218709) (lf 3490145)) (node (lf 1187857) (lf 16980091053) (lf 8781695141208057757862) (lf 117658213859356)) (node (lf 85837127663780156267462668) (lf 56630687883271) (lf 1859763) (lf 100067638165556)) (node (lf 127005875364007) (lf 6510223433) (lf 3211559) (lf 16644751446))) (node (node (lf 4764803079) (lf 12550856883) (lf 6510338079) (lf 3539303)) (node (lf 46732801122323) (lf 12819292319) (lf 1117020816129196200) (lf 116558836432926)) (node (lf 53328528777233) (lf 128106595147913) (lf 16980598971) (lf 116560447045686)) (node (lf 1044928033423917192) (lf 6107619411) (lf 3375413) (lf 2031723))) (node (node (lf 11342520455) (lf 1499191) (lf 1585320401457250336) (lf 3219847)) (node (lf 14295670933) (lf 680003) (lf 1067481769849749676) (lf 13422362659)) (node (lf 55528894341157) (lf 6241755205) (lf 17249050849) (lf 15033983072)) (node (lf 3020201997) (lf 120960574849172) (lf 3227973) (lf 3020201997)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 51133398294557) (lf 3408215)) (node (lf 95118293049477) (lf 33539064504349) (lf 1044961022799544484) (lf 125353990062096)) (node (lf 10404369013426501156891) (lf 117111478853765) (lf 811091) (lf 11274838056)) (node (lf 30239321546759) (lf 14966989007) (lf 3522835) (lf 123159530176596))) (node (node (lf 10000343173) (lf 11879686289) (lf 139103053717709) (lf 3342691)) (node (lf 936828446616682632) (lf 139100905971869) (lf 136904835916005) (lf 10469859356)) (node (lf 121508719730837) (lf 113812943986823) (lf 16712130743) (lf 116560312827956)) (node (lf 1384489) (lf 123709085573321) (lf 3375401) (lf 15033262176))) (node (node (lf 13355786375) (lf 29140480991253) (lf 123710025195735) (lf 3375473)) (node (lf 46732801122309) (lf 17248542909) (lf 876643) (lf 126454441230366)) (node (lf 319523) (lf 936859236700815496) (lf 1153060609606910140) (lf 126456051843126)) (node (lf 1433773) (lf 14295916691) (lf 3506485) (lf 2064632))) (node (node (lf 110510650499205) (lf 1396149973103861798) (lf 140752589652176) (lf 3441023)) (node (lf 1302675) (lf 1728707) (lf 909391) (lf 14362001443)) (node (lf 99517413531813) (lf 14832771277) (lf 3187075) (lf 15436636262)) (node (lf 11879686285) (lf 188022327492678) (lf 3408201) (lf 11879686285)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 51132995575837) (lf 3539287)) (node (lf 25840603766799) (lf 12685107357) (lf 1612349146651181126) (lf 86871887822876)) (node (lf 981886983818403986) (lf 8412634141899923931268) (lf 2056439) (lf 117659019165736)) (node (lf 56628540137479) (lf 14966972559) (lf 3440925) (lf 15772319828))) (node (node (lf 11074117765) (lf 3691421747) (lf 9298154428528259072156) (lf 3457381)) (node (lf 10109185075051814354963) (lf 4228341815) (lf 136904835915945) (lf 10603487262)) (node (lf 1302559) (lf 7896134315035445444742) (lf 140754200477928) (lf 126455917625396)) (node (lf 26940786663433) (lf 123709085556881) (lf 3522857) (lf 126459138850916))) (node (node (lf 13356032135) (lf 11363446580124630417428) (lf 1008928926708973726) (lf 3482023)) (node (lf 14295408787) (lf 140750240579760) (lf 2056427) (lf 11275624488)) (node (lf 1368227) (lf 12175328519692063703106) (lf 7449862207) (lf 16912924726)) (node (lf 1925295) (lf 1531270608053633044) (lf 3424567) (lf 1925295))) (node (node (lf 11342585993) (lf 31339772813353) (lf 1876069) (lf 85771570872336)) (node (lf 1499295) (lf 55530505183301) (lf 131407344877742) (lf 15302156388)) (node (lf 125906229469349) (lf 15906480325) (lf 3293443) (lf 2031811)) (node (lf 15906218149) (lf 1108007568553951430) (lf 3244363) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 123709890977949) (lf 3375457)) (node (lf 96217938927759) (lf 12685058221) (lf 13208364209366475784230) (lf 98966515908636)) (node (lf 51129505521685) (lf 56630687899719) (lf 2056419) (lf 11275165736)) (node (lf 96218610196615) (lf 5436465225) (lf 3211553) (lf 125358687682646))) (node (node (lf 13221798021) (lf 3691405331) (lf 53332690001999) (lf 3408231)) (node (lf 12013756563) (lf 4228243487) (lf 128108474212521) (lf 100066161770526)) (node (lf 999903581552459918) (lf 1477224663142154308) (lf 2056315) (lf 16912908340)) (node (lf 10920724719606218129416) (lf 1728595) (lf 3260715) (lf 15435915366))) (node (node (lf 9740061023700435124228) (lf 103366241173668) (lf 1843297) (lf 3539315)) (node (lf 12147990677) (lf 17181409456) (lf 7315497005) (lf 12215148598)) (node (lf 29140078370853) (lf 1695939) (lf 210014103650366) (lf 14228676692)) (node (lf 3288703013) (lf 120960574963908) (lf 3277117) (lf 3288703013))) (node (node (lf 15944059559941) (lf 8254890043) (lf 1603336999258325028) (lf 98965710602256)) (node (lf 1761463) (lf 55531042086981) (lf 202317522370640) (lf 1335403)) (node (lf 125906229436549) (lf 15906480269) (lf 3514795) (lf 117661166649416)) (node (lf 1433647) (lf 14832853147) (lf 3359055) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 1810525) (lf 3490133)) (node (lf 86321394720901) (lf 12550824091) (lf 130307497435301) (lf 116557896908816)) (node (lf 17044376608787) (lf 125907840344261) (lf 1007715) (lf 2064547)) (node (lf 1368103) (lf 7449731087) (lf 3490065) (lf 16644636744))) (node (node (lf 4630683653) (lf 11879702697) (lf 139103322218701) (lf 3514795)) (node (lf 26940249612297) (lf 16980091037) (lf 9076843046387410583718) (lf 123155772080156)) (node (lf 85837127663781805736230924) (lf 98531217785703672605851654) (lf 1728691) (lf 12080144436)) (node (lf 127005338427527) (lf 53331750363153) (lf 3227943) (lf 16913186902))) (node (node (lf 4765048839) (lf 12550824083) (lf 6376087639) (lf 3178861)) (node (lf 29139004465157) (lf 12819226783) (lf 1117020815994978472) (lf 117658348077086)) (node (lf 1297054836638056464) (lf 128106595131529) (lf 141304224653533) (lf 117659958689846)) (node (lf 1044931881915957384) (lf 5839151123) (lf 3391797) (lf 2031851))) (node (node (lf 13490004103) (lf 11437260579666835947558) (lf 1585320401323032608) (lf 3416479)) (node (lf 99516339626117) (lf 811075) (lf 1135037413930401964) (lf 13423108168)) (node (lf 55528357404677) (lf 7315497029) (lf 17249018081) (lf 15301640259)) (node (lf 7315365933) (lf 1761367) (lf 3162439) (lf 7315365933)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 53332555767885) (lf 3424599)) (node (lf 918828891648401540) (lf 33538661785629) (lf 1062975421309026468) (lf 126453501706256)) (node (lf 102815008792731) (lf 125907571875973) (lf 811059) (lf 13087604776)) (node (lf 56628540153895) (lf 16040730831) (lf 3178773) (lf 125358553464916))) (node (node (lf 11074084997) (lf 11879653521) (lf 139103053717661) (lf 3375461)) (node (lf 936845489248256136) (lf 139100905906333) (lf 128108608659657) (lf 15771861020)) (node (lf 990895282651873428) (lf 127008023060679) (lf 16577781975) (lf 117659824472116)) (node (lf 26940786663461) (lf 114912858284177) (lf 3408169) (lf 15772418144))) (node (node (lf 1171591) (lf 31339638464533) (lf 123710025195679) (lf 3408241)) (node (lf 10182981046450943836164) (lf 17248542897) (lf 1007723) (lf 16644292638)) (node (lf 417827) (lf 1044945627757707400) (lf 1153060609606779068) (lf 12214689846)) (node (lf 1532077) (lf 1744981) (lf 3522869) (lf 1532077))) (node (node (lf 11342520453) (lf 1396149973036711974) (lf 6913040483) (lf 3473791)) (node (lf 1499283) (lf 1859779) (lf 909359) (lf 14362632278)) (node (lf 95119098552453) (lf 15906513101) (lf 3195139) (lf 1925187)) (node (lf 15906250925) (lf 188022797295686) (lf 3424585) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 12839352759550854397980) (lf 3359067)) (node (lf 87420906365063) (lf 16980091067) (lf 1612349146651181094) (lf 10469269532)) (node (lf 981886983952621714) (lf 8412670172895966150788) (lf 2023651) (lf 123156577386536)) (node (lf 88858040197222780681601030) (lf 8781650092566125265038) (lf 3522845) (lf 16644735060))) (node (node (lf 13221601413) (lf 3959857203) (lf 1826911) (lf 3506533)) (node (lf 1220755) (lf 4228341791) (lf 128108608430249) (lf 10940039198)) (node (lf 10551960982613844549658) (lf 8486466157489704943750) (lf 17181909238) (lf 12080472116)) (node (lf 10920724719606218145828) (lf 123709085524113) (lf 3162411) (lf 15772450916))) (node (node (lf 1122313) (lf 11363464594523139899412) (lf 1008928926708908190) (lf 3539313)) (node (lf 99516339626131) (lf 17181425852) (lf 1941613) (lf 12080021539)) (node (lf 1466531) (lf 1695949) (lf 210014909087838) (lf 13422362691)) (node (lf 1532067) (lf 12544200348022960848916) (lf 3473719) (lf 1532067))) (node (node (lf 13490069641) (lf 1531963) (lf 59930162274341) (lf 86871082516496)) (node (lf 1761439) (lf 55531042054213) (lf 131407344681134) (lf 15435874339)) (node (lf 125905424130181) (lf 13758931085) (lf 3326211) (lf 2064451)) (node (lf 12684992653) (lf 6241869851) (lf 3260747) (lf 12684992653)))) (node (node (node (lf 1089541) (lf 26941055115281) (lf 139103053766869) (lf 3408225)) (node (lf 113810124972175) (lf 12685058205) (lf 128108608413863) (lf 100066027552796)) (node (lf 51131384602653) (lf 47833655336967) (lf 2056403) (lf 15771959336)) (node (lf 127005338443943) (lf 6510223439) (lf 3244321) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 12282405043) (lf 6510338135) (lf 3424615)) (node (lf 1220629) (lf 12819325111) (lf 136904835670185) (lf 10603749406)) (node (lf 18144022470673) (lf 1477220814650114056) (lf 1007707) (lf 12214362166)) (node (lf 128104984289417) (lf 5839167571) (lf 3309867) (lf 15772467302))) (node (node (lf 9740205138888510980100) (lf 103366241173652) (lf 1585320401457348688) (lf 3252619)) (node (lf 14295474325) (lf 1597507) (lf 13429720636300764741676) (lf 1597475)) (node (lf 55528357437477) (lf 1794255) (lf 1720442135247568958) (lf 14362001475)) (node (lf 4094042157) (lf 120960574963860) (lf 3350935) (lf 4094042157))) (node (node (lf 24740957921293) (lf 12819341499) (lf 1603340847750348836) (lf 100065222246416)) (node (lf 14429905043) (lf 55531042021381) (lf 202317522370608) (lf 1925283)) (node (lf 6641602578041397330052) (lf 1695823) (lf 3547567) (lf 123158724870216)) (node (lf 3288719399) (lf 14967070875) (lf 3375445) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 53332555817045) (lf 3539285)) (node (lf 95118293082253) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 117657408552976)) (node (lf 32437673631771) (lf 112713432342661) (lf 1007699) (lf 98967321215016)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 3391763) (lf 16913072200))) (node (node (lf 4630814725) (lf 11879702673) (lf 123709890863261) (lf 3539297)) (node (lf 82209907429036952849055752) (lf 103915996946589) (lf 9076870068535266164902) (lf 125354795368476)) (node (lf 103914386186389) (lf 98531217821735768159698950) (lf 16712130791) (lf 13087703092)) (node (lf 6715398561535624495238) (lf 5436416017) (lf 3309863) (lf 125359358771296))) (node (node (lf 1122439) (lf 6863008549520194945170) (lf 6376054863) (lf 3309933)) (node (lf 46731190509573) (lf 105015642808479) (lf 893035) (lf 123155906297886)) (node (lf 1335331) (lf 128107132035209) (lf 139104127525053) (lf 123157516910646)) (node (lf 1044931881915941000) (lf 14430150867) (lf 3424565) (lf 2064491))) (node (node (lf 110512261111943) (lf 1396149973103861810) (lf 140752589668572) (lf 3359103)) (node (lf 117110136283269) (lf 1614019) (lf 1957999) (lf 14227767331)) (node (lf 55528894275589) (lf 7315628109) (lf 141304157634784) (lf 15302418532)) (node (lf 11879686309) (lf 1540282755446358086) (lf 3342663) (lf 11879686309)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 53332555767837) (lf 3473751)) (node (lf 918828892453707908) (lf 1423171021246398492) (lf 1062977070777794724) (lf 16644177936)) (node (lf 102815008776339) (lf 125908377182341) (lf 679987) (lf 109962437656616)) (node (lf 56627600613383) (lf 16040714439) (lf 3277083) (lf 126458065109076))) (node (node (lf 13221568645) (lf 797232803100295312) (lf 139103053652125) (lf 3391845)) (node (lf 936845489248239752) (lf 9298010295745849426076) (lf 128108608659625) (lf 16644276252)) (node (lf 990895282651873420) (lf 127007083520135) (lf 16577781943) (lf 123157382692916)) (node (lf 22542605918217) (lf 123709085573265) (lf 3457321) (lf 16644833376))) (node (node (lf 1368199) (lf 11363464596172608782372) (lf 123710025162959) (lf 3441009)) (node (lf 10537312403) (lf 17248526513) (lf 1941739) (lf 16912728094)) (node (lf 811043) (lf 1044949476249747592) (lf 1139548160517701820) (lf 15772074038)) (node (lf 1433763) (lf 1531274456545771588) (lf 3359031) (lf 1433763))) (node (node (lf 13490004101) (lf 16577454263) (lf 106993846205060452603936802) (lf 3506559)) (node (lf 1761427) (lf 1613893) (lf 7449927759) (lf 15033720928)) (node (lf 125905692598437) (lf 14027432077) (lf 3227907) (lf 1925315)) (node (lf 12684992677) (lf 1540282755446358086) (lf 3457353) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 1450033) (lf 123709890978005) (lf 3277149)) (node (lf 96216999387271) (lf 139100906021045) (lf 1612345298024710182) (lf 10940022812)) (node (lf 51129505521691) (lf 1630279) (lf 2023635) (lf 125355600674856)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3359007) (lf 16913170516))) (node (node (lf 11074183301) (lf 3557187603) (lf 53332690034775) (lf 3539301)) (node (lf 10403094675) (lf 4228309039) (lf 136904835899593) (lf 92369580261406)) (node (lf 10551960982613844549646) (lf 1646665) (lf 16712122600) (lf 15772057652)) (node (lf 10920724715757726105608) (lf 1008921229322191048) (lf 3195179) (lf 16644866148))) (node (node (lf 40134925950981) (lf 11363464596172608667668) (lf 1008928926440472734) (lf 3359091)) (node (lf 117110136283283) (lf 140750240579760) (lf 7315693645) (lf 12080930868)) (node (lf 1859747) (lf 1679555) (lf 210014909087806) (lf 13423370312)) (node (lf 1053944579064430754) (lf 1531274456545656852) (lf 3506487) (lf 1053944579064430754))) (node (node (lf 13490266249) (lf 4228358203) (lf 1603340847750594628) (lf 10939924496)) (node (lf 1499271) (lf 46734143692805) (lf 7449976913) (lf 15436374118)) (node (lf 99517413499013) (lf 15906611405) (lf 3350935) (lf 2064579)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3293515) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 139103053766813) (lf 3440993)) (node (lf 783713206245908614) (lf 16980091061) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 33537050976269) (lf 56629748359175) (lf 2056371) (lf 16644374568)) (node (lf 127005875314855) (lf 5436448841) (lf 3178789) (lf 14362173526))) (node (node (lf 1105927) (lf 12550840499) (lf 53332690001951) (lf 3457383)) (node (lf 29139004465171) (lf 12819325087) (lf 1117020816129425608) (lf 13087522846)) (node (lf 53328528793629) (lf 1477224663142154248) (lf 1007675) (lf 13087719478)) (node (lf 792726454291169416) (lf 6107603027) (lf 3326251) (lf 16644882534))) (node (node (lf 9731907719) (lf 99517749035156) (lf 1585320401457348640) (lf 3449251)) (node (lf 12147925125) (lf 565315) (lf 139104127590605) (lf 1335363)) (node (lf 29139809902597) (lf 1794243) (lf 141304224751841) (lf 14362894422)) (node (lf 7315267629) (lf 117112082825364) (lf 3547567) (lf 7315267629))) (node (node (lf 42333143965709) (lf 12685107355) (lf 130307766132933) (lf 9664225296)) (node (lf 963870386419810438) (lf 97926681079912863791333380) (lf 1657385143260282928) (lf 2031651)) (node (lf 8412526040113757855906) (lf 6375989319) (lf 3383707) (lf 125357748158536)) (node (lf 4228259887) (lf 14698569883) (lf 3391829) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 53332555816989) (lf 3359063)) (node (lf 112710479126669) (lf 1548349) (lf 1062977070778040484) (lf 123154966773776)) (node (lf 50029859676187) (lf 125908377215173) (lf 1007667) (lf 100066832859176)) (node (lf 56628003282983) (lf 14027448519) (lf 3424531) (lf 117661971955796))) (node (node (lf 9463472261) (lf 11879686313) (lf 139103322218653) (lf 3228003)) (node (lf 792713258540826760) (lf 139100905971885) (lf 9076870067985174806694) (lf 126454307012636)) (node (lf 121506572181645) (lf 127007486189767) (lf 16712130775) (lf 109963242962996)) (node (lf 8486322024707295297670) (lf 6510223377) (lf 3326247) (lf 126458870415456))) (node (node (lf 11208302727) (lf 1482805) (lf 6376054815) (lf 3285391)) (node (lf 46732801187861) (lf 860289795624386718) (lf 909419) (lf 125354929586206)) (node (lf 303139) (lf 1044949476249747652) (lf 1153060609606910172) (lf 125356540198966)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 3473717) (lf 2064619))) (node (node (lf 9731907717) (lf 1396146674501828646) (lf 140752589668560) (lf 3383707)) (node (lf 7822230220957683957892) (lf 1630403) (lf 909415) (lf 14228414548)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 3162371) (lf 15435874371)) (node (lf 12685025453) (lf 188022797295698) (lf 3375433) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 53332555702301) (lf 3490135)) (node (lf 17043571204103) (lf 12685107381) (lf 1892455) (lf 16912613392)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 1666398938913718322) (lf 116559507521576)) (node (lf 56628540203047) (lf 13893165199) (lf 3375389) (lf 14227955796))) (node (node (lf 10000375941) (lf 1466419) (lf 9298167940976811278492) (lf 3424613)) (node (lf 1204243) (lf 1564735) (lf 136904835915977) (lf 16912711708)) (node (lf 990895282651824268) (lf 127007486173319) (lf 140754200477928) (lf 125356405981236)) (node (lf 31339370061863) (lf 123709085556937) (lf 3506473) (lf 16913268832))) (node (node (lf 1630343) (lf 11363464596172608782356) (lf 123710025097375) (lf 3457393)) (node (lf 12147925139) (lf 12752224432) (lf 1958123) (lf 11274616867)) (node (lf 1351843) (lf 1044949476249731208) (lf 1153060608667254972) (lf 16644489270)) (node (lf 1532079) (lf 1531274456545771540) (lf 3408183) (lf 1532079))) (node (node (lf 110512261111941) (lf 1107989974220161190) (lf 15504023779) (lf 3539327)) (node (lf 1302663) (lf 46734412161093) (lf 131407344877774) (lf 15301640227)) (node (lf 99517145063557) (lf 14832738501) (lf 3252619) (lf 2031683)) (node (lf 11611185293) (lf 14967038151) (lf 3490121) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 26941189333009) (lf 139103322218715) (lf 3318163)) (node (lf 113809185431687) (lf 139100906021021) (lf 1612349146650951718) (lf 92369446043676)) (node (lf 51131384569883) (lf 47834058006599) (lf 2023603) (lf 126455112319016)) (node (lf 100617059377319) (lf 53331750412361) (lf 3522847) (lf 123159664394326))) (node (node (lf 13221666949) (lf 3959873587) (lf 6510338139) (lf 3359079)) (node (lf 1269907) (lf 4228309023) (lf 136904835899561) (lf 98966650126366)) (node (lf 12819095707) (lf 44535120453701) (lf 17181909224) (lf 16644472884)) (node (lf 10920724719606218145800) (lf 941365585509941392) (lf 3244331) (lf 16913301604))) (node (node (lf 40134926016521) (lf 103915996881045) (lf 1004422578034032798) (lf 3391859)) (node (lf 10537312389) (lf 17181425840) (lf 7315693613) (lf 12214255651)) (node (lf 1351717) (lf 1794253) (lf 210014908956734) (lf 14227767363)) (node (lf 1417261) (lf 121510330671253) (lf 3522871) (lf 1417261))) (node (node (lf 7379454313395251101828) (lf 4094124083) (lf 1603340847750594596) (lf 92368640737296)) (node (lf 1761415) (lf 55530236715013) (lf 7449976881) (lf 1925155)) (node (lf 125906229502117) (lf 14832738445) (lf 3449251) (lf 116561655005256)) (node (lf 15906218125) (lf 14967087323) (lf 3342667) (lf 15906218125)))) (node (node (node (lf 4630618117) (lf 3288670225) (lf 123709890928845) (lf 3473761)) (node (lf 927837191354310790) (lf 12684992669) (lf 9076870068535266394278) (lf 109961632350236)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 1859795) (lf 16912810024)) (node (lf 127004935774343) (lf 6510223437) (lf 3227941) (lf 15772336214))) (node (node (lf 2617319431) (lf 12148170899) (lf 6510338127) (lf 3506535)) (node (lf 46731190509587) (lf 12819292335) (lf 1049465172316979368) (lf 109961766567966)) (node (lf 53328528793617) (lf 1477224663142137864) (lf 16980599003) (lf 109963377180726)) (node (lf 1044931881915957412) (lf 5704933395) (lf 3178801) (lf 16913317990))) (node (node (lf 110510650499207) (lf 103366241058964) (lf 12986944728738600452128) (lf 3187075)) (node (lf 14295408773) (lf 581699) (lf 139104127590573) (lf 1597603)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 17249050873) (lf 15033172035)) (node (lf 4094009381) (lf 990909030104334484) (lf 3178821) (lf 4094009381))) (node (node (lf 42334217805837) (lf 12819325083) (lf 130307766132901) (lf 13087408144)) (node (lf 1220745) (lf 97926681115943859833552900) (lf 202317522141232) (lf 2031779)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 3178761) (lf 126457259802696)) (node (lf 7449485359) (lf 16846119067) (lf 3424597) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x623e5c31907c9 0x97a3e6c05d00ce 0x5d60718175054a 0xa96071816f04bd) (w 0x155a3e7c3bb07cd 0x1b400c47d18a0a 0x198c31647d380c6 0x1f5e14d825a8fab)) (q (w 0x179c3ecc6670c0d 0x1f7633385cc8fb7 0x71c15a818504c5 0x15bc2ce85b702ce) (w 0x142b3856d0ad2 0x145c290849e8b3b 0x155c28382648fbf 0x15e433485d50fc3))) (q (q (w 0x15de305860f0aee 0x15e6227844b06bd 0xf6a3f1c50d07cd 0x9923f2c5470a36) (w 0xeec1e747e78462 0x33c06e80188fd3 0x1fb633386648fd7 0x1fbe07480ef0031)) (q (w 0xf9a3f8c3bb07d1 0x1fce1dd84470aee 0x396072830907b9 0x1cdc39c855f0a8d) (w 0xa742af85488feb 0x1eba3fbc7930f2a 0x151a3fcc55f0ac6 0x157c29987fb8a22)))) (q (q (q (w 0xaf416181d48ffb 0x200623584908fff 0x17ea401c0e107b5 0x1862402c6070cce) (w 0x202633288078cce 0x1954287480b88c2 0x19742e246558afa 0x18f4328860c8b8b)) (q (w 0x203e3ee85c0901b 0x1cfc408c4bb0a6d 0x205628484789027 0x186c40bc6630bf9) (w 0x206e25c84849033 0xf94403c8070c0d 0x207e2be85c0903b 0x1882410c32b0945))) (q (q (w 0x19b422f86218c46 0x17fe32e85fe9047 0x209609183d30b22 0xf94413c5050aa5) (w 0xc0618083d89053 0x1532415c22703a9 0x199c324482d86f2 0x14d2418c637105f)) (q (w 0x3843c948338a52 0xa240e348358e6e 0x38439c48378516 0x185c2fa48398f2a) (w 0x20ee0e383510b76 0x14ca41ec5270a65 0x8fc12d483f8a52 0xe041c188289083))))) (q (q (q (q (w 0xe0e25d85348703 0x16f2414c29d0a95 0xf4a2dec1c70aea 0xf141ed48438fa2) (w 0x211e154854a908b 0xf6a424c54103a9 0x8ec12d484b8856 0xd2c1b3834c909b)) (q (w 0x21460f281d4909f 0x62429c6630b85 0x172242ac6ff0ee2 0x94442bc6030c46) (w 0x180242dc3d110b3 0xf4442ec6310ca2 0x2064231485f88f2 0x218e154825a90c3))) (q (q (w 0x180a430c86107a9 0x5440e046038c46 0x10541af4865829e 0x7ac0ea4867883e) (w 0x18da161c2c3057a 0x21ae31588698cce 0x71a436c53b0aad 0x20bc332486f8b76)) (q (w 0x21c62ac84ff105f 0xf9a423c427108d 0x181c33288738fa2 0x1af400c457d8afa) (w 0x3cc07b80ed0d66 0x1d743f786c28d67 0x218a35ec6b30dd6 0x3ac00c48638476)))) (q (q (q (w 0xa8c16c487581ea 0x21e62af87a290ef 0x117a43dc0530201 0x198c2d5487d8282) (w 0x35c08045c38b86 0x22061b884e290ff 0x93a441c3070911 0x197430548858a1a)) (q (w 0x17aa443c3e50cd2 0x222e30e88898cba 0x1746334865d0ba1 0x71a446c55704c6) (w 0x15b215cc2b30572 0x142db888f8cb6 0x12240f884e29123 0x7c40e24893890a))) (q (q (w 0x75244ac4e303d6 0x17c214ac295054e 0x223e1a88005111e 0x17c244bc2310499) (w 0x8ec12e48998cb6 0x227621d83e49137 0x227e2fe86630bd1 0x121a450c4dd0909)) (q (w 0x8c413148a389ba 0xa5c15581d4914b 0xaae0af8478852f 0x15ca453c8090aad) (w 0x7ac44045738aea 0x5c424381c50912 0x2206310845a8aeb 0x183a454c2ed0909)))))) (q (q (q (q (q (w 0x22b62ea88ab8c46 0x155a069c0d31081 0xf3a420c2af0a72 0x1172457c40d018e) (w 0x206422e481d903a 0xb5614382d49163 0x99a459c3bb07c9 0x188c2f748b5915a)) (q (w 0x1ffa45bc5af0bdf 0x22e616c82d7053e 0x7543ff829105a5 0x118245dc8b9044e) (w 0xbcc1e648bd874e 0x15bc2b68004917f 0xf3c402889c8adf 0xbcc39748c18776))) (q (q (w 0xbcc39f48c38e4e 0x8ec12c48c58e8e 0x16c62bd85b0918f 0x15ec2eb48c9836e) (w 0x232e0cd81d48baf 0x71a2bdc57b0b95 0xe8419c45cb9122 0x16de2db81c69123)) (q (w 0xd42466c50b04c5 0xa3c0ea48cf8be2 0x234e328864e91a3 0x118c28088d58c3e) (w 0x2366179833891af 0x96a46dc7d50b55 0x7b412d48dd806a 0x17b632885ec91bf)))) (q (q (q (w 0xf4205cc0b90489 0xe9c3404245913e 0x2386041812e8d03 0x155a471c4df090d) (w 0x159c00248e58a0e 0x10341e745678ad2 0x16b632885ac8ad3 0x239e10a8287059d)) (q (w 0x2072474c8b507d1 0x8c413348eb8876 0x23be186848891db 0x23c61f5880708c1) (w 0x1c42479c30d07c1 0x149429a48f58876 0x21c1da449b8936 0x230247bc0a70156))) (q (q (w 0xed2460c0c7081a 0xdb605580a706da 0x17341dac6670b51 0x1fce15b87f28b9b) (w 0xf3a47cc0f30d99 0x1d408048fb8176 0x9ac45683e891fb 0x23fe28283e4915b)) (q (w 0x4e609c80e90221 0x93a468c29911a1 0xf141ee480f901e 0x240e333862a9203) (w 0x2416128850b08ed 0x96c483c29d0ea1 0x242636c817f006a 0x2424485c1e505b1))))) (q (q (q (q (w 0x5fa483c90704b2 0x242612d80351216 0x242e24885030ab5 0x24361f485090921) (w 0xb5c169822511a1 0x14cc28a83d8921f 0x11fc12c49118842 0x14cc28885170a92)) (q (w 0x79412c447f8a6e 0x244e0f585490a3a 0x20ea48ac4e70aa5 0x19a248bc105020e) (w 0x11bc25149198cba 0xcfa48dc5250952 0x158c41e489f913e 0x231a48fc72b123b))) (q (q (w 0x181a46ec23b11ba 0x20141e74921876a 0x1f1c46849238f9e 0xa7c0ea4925853a) (w 0x20341f4429f8522 0x5fc12c4927892e 0x962494c1cb047a 0x198c31c492b9212)) (q (w 0x24be1c684f2925b 0x127a498c5090929 0x12bc29a493388de 0x193632e864c926b) (w 0xc643f4880507d1 0xac12e49378776 0x1fbc49cc0dd0202 0x9ac28683ec9277)))) (q (q (q (w 0x9aa49ec5d30c1a 0x19a42e9855b0a0e 0x18ec31e865d0ca2 0x188c31f84948a0f) (w 0x14da307c60f0a16 0xafc14f493f8ac6 0x12424a0c2d705b2 0x183c45649438a06)) (q (w 0x111c49e460f87d2 0x111c28348ad856e 0x24ec366893d856e 0x12d43db846b0926) (w 0x251628b87850eea 0x251e14e870309ce 0x252621183af08d1 0xb5c10385790271))) (q (q (w 0x1ada09cc1d50ffe 0x1fd420b8139127a 0xa8c149894909c2 0x11ac24987390542) (w 0x1cd439384b50e5e 0x158c4a386d50e4a 0x1382103c4e70a22 0x1ce42a4894903d6)) (q (w 0x144439a8727096a 0x242423f8944927b 0xb6449e8259029e 0x145c2b184e7040e) (w 0x24262838492840f 0x18ba1fac10707e9 0x4ec040493d8cba 0x48408f83d3003e))))))) (q (q (q (q (q (q (w 0x24aa00fc58f0bf6 0xa7423f8259029e 0x6a418c82068103 0x11fc49541218316) (w 0x1cac3d18947853a 0x158c0d481210dd6 0x11d2090c5270a2e 0x9c4090485d90ba)) (q (w 0x41c08f4121927e 0x16ec2f8883706a2 0x15c42b686170cb6 0x2bc33d80050276) (w 0xbec1a487d300e6 0x31c1e982ed05f2 0x1ae43a0869b0776 0x15e42018421084e))) (q (q (w 0x61c1ca846708d2 0x180424984fd0e42 0x18e43258591120e 0x18c4331865d0ca2) (w 0x1cf40d4862d0c5e 0x1d2c36b874d0db2 0x2524273874708d6 0x15b614e892a815f)) (q (w 0x57c23580af08ed 0x6a436c856d0e42 0x207c33240af8e8e 0x14f4119855b04a6) (w 0x7a15cc1c70572 0x41c1fa86130cce 0x16042fa83510a76 0x16cc2dd865f0c2e)))) (q (q (q (w 0x31c35c84470572 0x105c3a081390776 0x1ff40fc84030842 0xa4c270869b03aa) (w 0x158c14382a10546 0x1b6439e85270e86 0x14a43a586d70e9a 0x41e2698548803f)) (q (w 0x2bc26a84d7003e 0x139c29387430a22 0x15b4390815f1292 0x6a42b185170db2) (w 0x12d43a885290e8e 0xc7c18c83210e7e 0xb7c18a81210e86 0x2be2948527127e))) (q (q (w 0x6a4390856d0ea1 0x48623886d90ac6 0xd7a15cc9190c75 0x1ff400f841706f6) (w 0x134c26a84d70a92 0x18dc333862b08ee 0x12fc27389490922 0x11ac090815f0ea2)) (q (w 0x24fc2b181a908e2 0x1cf405785170a22 0x7e294873b0e9a 0x11fa090c0c7126d) (w 0x48439083f5853a 0x108421387410d36 0x1d0c3a884030ac6 0x14a425a873f0a4e))))) (q (q (q (q (w 0x160630683e48adb 0x193c3a086510776 0x134c23e84fd1222 0x10cc1ca87510ffa) (w 0x139c2b6846508d2 0x158c3a1801f0e8e 0x2bc2948527127e 0x1e8c45987f6803f)) (q (w 0x14443fa87fd1006 0x194430685270a2a 0x15b627384970c7a 0x1dd4456893b0d99) (w 0x16ee3d187390e06 0xa7448f88b30e51 0x15b42dd84210a92 0x149c28b85110ac6))) (q (q (w 0x134c31e86510c1a 0x199c324839509fa 0x15b627384970c6e 0x247c09c88ad0d6d) (w 0xa4c36a87250e6a 0x105c2a4829d0542 0x11942dd8369084e 0x13f4269856d0866)) (q (w 0x145c2888563072a 0x192431e86510a4e 0x139c24b86370cce 0x1cd42bc86b68273) (w 0xcd425f83f50e4a 0x19442b18207115a 0x81e27384970c7a 0x81c37589470e55)))) (q (q (q (w 0x149c28b85630846 0x4e423384690b76 0x139c24b863d0ca2 0x4e629385170ac6) (w 0x20628b85630101 0x17f2103c6510c79 0x9c409c43f5925a 0x6a4057801f0316)) (q (w 0x1064232401f927e 0x4e61da8636815f 0x1c1a483ef0665 0x39c1a98355060a) (w 0xfdc05981290862 0x1cc23384690202 0x1b443f43058766 0x197430583e6876b))) (q (q (w 0x23c04885ca87df 0x4cc09a81050206 0x19b42ac408f8276 0x158c00f85328123) (w 0x4d61f78668803f 0x20439882710e91 0x7c3df85330a52 0x1b3200fc1a90ac6)) (q (w 0x14ca040c7a3088e 0xfde29283ef8ac6 0x14d220cc6510c61 0x97a218c5250952) (w 0xfdc00f456d81b2 0xfde32685ea803f 0x15c1d2833f0a02 0x16ee10182d68af3)))))) (q (q (q (q (q (w 0x17ae14c88d10ffe 0xb4c16c82290ffd 0x89404c82128be3 0xa6446885eb0ffe) (w 0x7ac16c42138be2 0x17f60d0826e8bd7 0x97a305c2bb03a9 0x21d2309c0290056)) (q (w 0x181a316c76d1272 0xbcc1f484791206 0x211a317c46b0632 0x81442846318ac2) (w 0x12602484a28c6f 0x96c12f823d0c6d 0x3841ee464d85b2 0x8b41d680a88c9f))) (q (q (w 0x1fac1af808d0096 0x105c10281eb01fe 0xb64169864d0846 0xa74318854b0a92) (w 0x244c0ea82810ac2 0x193416c80dd040a 0x1dc43e4829d05a6 0x18c600f87c30352)) (q (w 0x18c4332c5610f91 0x20143e74631803e 0x1f4e29082588edb 0x11a2104c20905ad) (w 0x15cc00247f586d6 0x48c03d89168ae7 0x1db203dc13b023e 0xcfa08fc7e9088e)))) (q (q (q (w 0xabc169476d80ae 0xafc2dd826e8fef 0x1fac3e681009007 0x23423e6c0f501d6) (w 0x18b416c82d7057e 0x87c341462d8476 0x87c3e6868e8fd7 0x85431685610eea)) (q (w 0x87c346462d8c62 0x141c18c84968f9b 0x2043df84e7128a 0x14cc3ff87a30a4a) (w 0x1f243e38537107a 0xa7414c82af0ea2 0x6bc10a82d905ae 0x199214cc62d0c62))) (q (q (w 0x2aa14cc2990ac6 0xfdc19e40938126 0xfde1d284e709fe 0xd32283c46b0925) (w 0x237c12e462d865a 0x2400380fc8c63 0x7c421184e0900b 0x14442a4854b08fe)) (q (w 0x207e299851704b2 0xfda41bc4e709f5 0x11ac24a43f78632 0xc6449348478632) (w 0xc1c0bf485189ce 0x1a3a46fc25d07ba 0x1ffc16b4903843e 0xae615c8558920f))))) (q (q (q (q (w 0x1c0a31dc65d0c75 0x53c0a98259053a 0x10841ed42998532 0x24662198464922f) (w 0x249e150829303a9 0x11a426983950a01 0x19241e784030a8e 0x1f3c30386670bf6)) (q (w 0x1ab406384470776 0xa6439b86cb0546 0x1474303c2150f92 0x249c15f880305ae) (w 0x24ae07887c30f92 0xab60e481cf0559 0x165433385fb079d 0x109c35680c7011e))) (q (q (w 0x1dbc3e0854f0806 0x1a343e483bb0dfa 0x7540eb822903d6 0xb4c15782bb057e) (w 0x1f0c223892b05b2 0x3c436582990e6e 0x19943b888750036 0xf8421087c88b2b)) (q (w 0x1e4c06f8101005a 0x16563b888750b2a 0x181a491c3bb1245 0xb4c16b80f10a22) (w 0xf72136c59504da 0x37c0808607805a 0x1994136492b8a2a 0x1dc443a892b0f26)))) (q (q (q (w 0x3e43d0426d8b2a 0x165a136c26d0b2b 0x20fc13645978bba 0xfba136c26d0ac6) (w 0x9c43a743ef8a52 0x249a3b8c7370ccb 0xecc18280ab041e 0xb6416b84af00e6)) (q (w 0x1cc2182c5630a6e 0x158c299852510a2 0xf2c1dd83050e4e 0x87c33c82150e6a) (w 0x9b43b8801f035e 0xe4443348758532 0xecc23484670156 0x1fbc35b486780e6))) (q (q (w 0x125c31e8651115a 0x139c43387270632 0x14cc292892b0e62 0x87c33c88750e52) (w 0x6bc10a87350e4a 0x1dc43908563003e 0x1dc448f829904da 0x246231ec29904da)) (q (w 0x21443a446518806 0xc1439f85330a4a 0x6bc3a683cb0776 0x87c33d8563042a) (w 0x9b414c8771003e 0x151a0d7c63d04e2 0x1d44210891108fa 0x14cc2888525097e)))))))) (q (q (q (q (q (q (q (w 0x6a40d7874110ce 0x85429b874d0e7a 0x7c10f867b0ac6 0x9c413682990ee2) (w 0x20f43a1401f8c7a 0x18f41388563003e 0x7e14c826d0ee2 0x9c437f83ef0db1)) (q (w 0x7e14c801f0daa 0xbf41a888990bc1 0x9b628c848a835f 0x13342a442998a8e) (w 0xb4c12d864d0a3a 0xbcc3db4305853a 0x8fc07e45e18f0a 0x7bc0bf463d8476))) (q (q (w 0x13ba0f7c14f0062 0xb9c19944ef899e 0x13c626784f08667 0xc4a198c2e70661) (w 0xb94187431385ca 0xc461728310861f 0x69a0d2c1510349 0x133c27941a782a2)) (q (w 0x138626684e089e7 0x5fa271c4cd09c5 0x53c0bd417f829e 0x6060a7818082f7) (w 0x2e20bec14f02f9 0x53c31b40b98506 0x133e267892e8507 0x136a31bc0d90fad)))) (q (q (q (w 0x145c12d44db898a 0x64e0a481928c9b 0xbfa0cac1490329 0xb7417e42ff85ba) (w 0xc9616f832485fb 0x11b2191c2df0645 0x51c0b3446d8992 0x19e6292893482cf)) (q (w 0x244a3ebc55d1221 0x133444a42a7854e 0x74e0e989288fdf 0x15e21c0c4450701) (w 0x51c2ce4579843e 0x15c62b880048b3b 0x2c2002c56b0009 0x161c058456b8b0a))) (q (q (w 0x2c62c480b08b0b 0x71a2c3c5b3038d 0x16e40e345898b6a 0x16ce2f98350838f) (w 0xd422dac5f506a1 0x17e41c243518bee 0x16e6313846c870b 0x143a236c62908d9)) (q (w 0x196428745f38cae 0xe1633383848a1f 0x17ca2b5c6630ad5 0x19742c245f38cc6) (w 0x160e31185828b0b 0x2c22c9c5dd0b25 0x197c2f140b18bba 0x161e32f85868bbb))))) (q (q (q (q (w 0x1622002c6610009 0x196c2cf45898cc2 0x168e32d85a28b3f 0x71a2dcc65b0b71) (w 0x191c2d941c78c8e 0x15c630b85708b67 0x169a2dac6170b69 0xd6400c45a78bb6)) (q (w 0xba6174801886b3 0x62172c2e50031 0xb6c00c45db8db6 0xb9e173801885b7) (w 0x62175c2eb0031 0xd7400c435586aa 0x178e385801886bb 0x622fac7650031))) (q (q (w 0x1d6400c45f78eaa 0x185e3ba80188bf3 0x62311c75d0031 0x1da400c46278e7a) (w 0x191e3b080188c53 0x6232bc7250031 0x5c1af40198cfe 0x196636f835e802f)) (q (w 0xd7a006c00d06bd 0x1bec32c40138026 0x2e60a980b886bf 0xb6a2edc1450bb5) (w 0x55417542db8dba 0x11b60a6846c85d7 0x178a2dcc14d0b71 0x1bc42fa45e38da2)))) (q (q (q (w 0x17de37185f68beb 0x185a2fcc6e70bf1 0x1bac31146178e06 0x189e36c86268c47) (w 0x191a314c6f50c51 0x1b5432b46478dda 0x6633a80188caf 0x24122bac4b70ae9)) (q (w 0xac0bf465982be 0x215232dc25d0c62 0x1f0c0068013002e 0x3d407582e48cbb) (w 0x3d407588548cbf 0x198e2eb82648cc3 0x7d42a546678cde 0xdc428d81f589c2))) (q (q (w 0x10843f283db07c2 0x7040f281808ceb 0x34406f85e28cff 0x1c9c18c87308db7) (w 0xf0c18d856e8dbf 0x1cc237dc3e707d6 0x7d42a3470b89ce 0x1c961ec837103eb)) (q (w 0x1e617d80791049 0xbee118880f0fcd 0x1cf607a80eb0bc5 0x195a3aac5770f9d) (w 0x182a3acc0f501d6 0xb6416982250452 0x1d7615f82d68c17 0x1d863058927044a)))))) (q (q (q (q (q (w 0x2b23b2c40308bd 0x83c0534769872a 0xd412c4775840a 0x74e0e9823d101f) (w 0xb4c153820503aa 0x4ba412c30505b2 0x223a433c25f03de 0xcfa43ac3bf077a)) (q (w 0x7c4270488f8742 0x15242a5825906ea 0x212244ac5110a2e 0x21262a7854b03d6) (w 0x61e0c3818d0b95 0x96a2e5c29d1049 0x7520e9c23d03a6 0x124a412c229044a))) (q (q (w 0x226623584e70316 0xd42482c43710d9 0x13e2488c39b073e 0x62c283491389aa) (w 0x5240a381b28a0f 0x1f0c412868c9233 0x191426d491f8dfe 0x202422e46458b6a)) (q (w 0x20262028437120a 0x205c3f687d1079d 0x24a622e861b0c32 0x1562496c18b0929) (w 0xd22497c2b70882 0x10a4180493b8652 0x25160c482668603 0x251e04180690159)))) (q (q (q (w 0x1242049c05f0125 0x155a4a5c46b09ce 0x44c09642b38566 0x175c3f687e0825b) (w 0xc423f0c6250c32 0x21521b9c3730066 0x1552049c9470126 0x15624a3c1fd03fe)) (q (w 0x98a0ffc1fd03fe 0x11da4a6c2370562 0x142c24a494f8992 0x254e0fe826292a3) (w 0x231a426c29d1099 0x131c2a94955853a 0xd9423a44c78996 0x255e195849c86cb))) (q (q (w 0x253a4acc4d30a8d 0xe4172494f898a 0x5c00985f492b7 0x1c0c492495d801a) (w 0x53c4ad495f853a 0x258629e855492b7 0x5c00680130c45 0x222c19f49638f3e)) (q (w 0x237a445c461067f 0x39411f80d50c62 0x237e2a0854c81cb 0x6da4b2c2b90a0d) (w 0x236c0da49678272 0x236e235818b08f2 0xf6c1ee836f0621 0x35600480d512d3))))) (q (q (q (q (w 0x19024b5c4410d99 0x10dc467496d8bae 0x844468496f887e 0x8462f88213121e) (w 0x84e0a9814f04b1 0x97a19fc33f08b5 0x235422f48d18536 0x25ce02f834c92e3)) (q (w 0x213e42783130695 0x128c24e820d0349 0xd34016834692eb 0x117440c83ce868f) (w 0x203e407825a869b 0x13ea083c287020d 0xb142fe41ab8356 0xb7419c8752858b))) (q (q (w 0x65c13745fd85be 0x25de05b8112832f 0x96a4bcc3a108b5 0xa7412d497b81c2) (w 0x25fe1d4846692fb 0x105c38f4981889e 0xebc006844b08ca 0x12bc4c083330692)) (q (w 0x40401b85630a6e 0x3bc07985e300da 0x48a4c1c71b01d2 0x164c047807b00fe) (w 0x161203fc13b0b2e 0x1ec2b985910206 0xf4c29d82f906a2 0x64403f86050a1e)))) (q (q (q (w 0x31c1dd890900f2 0x139c1bd8231056e 0x105c22b87070e1e 0x14a438884030842) (w 0x1384299883d0ffa 0x1a5c156813b1292 0x1ad438c87090d9e 0x1c5c2358287048e)) (q (w 0x14dc25a8715095e 0x1c7a03cc1f90866 0x19dc11680790546 0x158c16982d703ce) (w 0x894493871e80ff 0xb4c368871b00fe 0x39a03fc56305ae 0xab42108417001a))) (q (q (w 0x8b408081290166 0xecc1d483af068a 0x79c03f846708ca 0x158c169853705ae) (w 0x14ca03fc2470e36 0x260c03f408f8aba 0x12d42e5871e80ff 0x1c14368871b0a6e)) (q (w 0x1c7a03fc56300fe 0x27a094c529011e 0x27e1c8820f0096 0xbc1bb81270119) (w 0x49e05480ab03d2 0x119c2348101013e 0xb6204fc3b300e6 0x79e0e5827b045a))))))) (q (q (q (q (q (q (w 0x27c0f38129058d 0x201407341298ac6 0xd141d480170202 0x1e4210841708ce) (w 0x138441e87050ffa 0x1c7c4a485cb10ee 0x72410282bf05b2 0x12d404f86770252)) (q (w 0x260c03f85630a6e 0x8b203cc6d10e36 0xa7416c8205054e 0x1b406e810080ff) (w 0x4a62b08304813f 0x23a03cc0790e39 0x10841f041e78a52 0x25c1d6812684f7))) (q (q (w 0x178c03f801300ba 0xa7406780dd05a6 0x1584368871b0252 0x1c5a03fc423082e) (w 0x20f42928711126e 0x1c14063871d011e 0x100c213869700fe 0x1fe2b080790e1a)) (q (w 0x19b416b82af1215 0x18344558825040e 0x22cc1db829309ce 0x10cc1c4854b0632) (w 0x1444388836b0e2e 0x1ff4292846908ca 0x1b4438d808f107a 0x1fc38e85610e1a)))) (q (q (q (w 0x11f40fa407980f2 0x1f5c288836b00ff 0x1c7404785370ffa 0x1e4387842108d2) (w 0x11c02440798ac2 0x12603c871e808f 0x24bc09e83951045 0x100c1eb86b50692)) (q (w 0x7d4077804f09ce 0x1b6c1808063096a 0x1c5c28880db0d2e 0x242a03cc5330a4a) (w 0xadc103866d09ce 0xfac35a860d1156 0x1e4386831901de 0x1c4447a85250e2e))) (q (q (w 0x1c7c2af883d0a66 0x1b6c02487130e3a 0x25e2af871e80f3 0x1c7428a81278a66) (w 0x1cf4383407980f2 0x14da03cc0df00f2 0x1e438e8097812e 0xab6495812680f3)) (q (w 0x100c38683a1067d 0xf741ed82ed0686 0x178c07683c911ea 0x11438e8097055a) (w 0x1c4c03c810100a6 0x201c1f340798092 0x14ca156c45d012f 0x1034491433f8abe))))) (q (q (q (q (w 0xe46033810086ef 0x1522287c7d907cd 0x22e415182d30586 0x161606383768587) (w 0xcfc28882c30d2e 0x1c6c47a871f0abe 0x124389871d0da2 0x19de38880790e1e)) (q (w 0x85438b84d3106d 0x21dc28885250a92 0x1c7c2af833f0546 0x205c46988af0d2e) (w 0x10f41f386090c1a 0x1c441dd86770d6a 0x1e438780490e26 0x18c17440498e3a))) (q (q (w 0x19de25a853480f3 0x1c740248527024d 0x49e27385588093 0xcfc14e847f1129) (w 0x1c7438f86b58abe 0x25f2024c0490e0a 0x100c15646d18a2e 0x12040bf46db8772)) (q (w 0x11408047138072 0x1cf601681008e33 0xbf62b385df05f9 0x1ff60a083a708c5) (w 0x20ea411c817115d 0x155c1bf84eb0a7a 0x1f643f683e50ab2 0x20de29e855686ff)))) (q (q (q (w 0x2aa47ac5250a61 0x25e204cc099072a 0x31c49149798c42 0x260e3ec87ce92fb) (w 0x26161e8824b08f1 0x126e24e849b093d 0x1f2c27388ab0121 0x205c3ea89848123)) (q (w 0xa4441288b8930b 0x229e453845c8523 0x1494254846f0935 0x149425485308937) (w 0x26262748552930f 0x13a418b83810709 0x12421c0c7ed0fb2 0x262e1f58385901a))) (q (q (w 0xf62417c82f09f1 0xa442f8498d878a 0x1c4e31887128523 0xf624c7c2f310bd) (w 0x21a44864991860e 0xaec141490d8fb2 0x179c19e48c7918e 0x45e08b81329327)) (q (w 0xf5242ec85d07a1 0x11ac23b43d585e6 0x5240a58262932b 0xb4c13f8282932f) (w 0x158c232499985b2 0xf6401b83da9337 0xfe41fd899a933b 0x149c19f8772933f)))))) (q (q (q (q (q (w 0x21fe035887e9343 0x97c12d823f12b5 0xfb24d1c3df12b7 0xb6a4d2c4470aee) (w 0xb7c44840b5816a 0x26a62f689a785ba 0x267405a49ab8c1a 0x2d61fc83fd07b6)) (q (w 0x11921fec55f0ee5 0x157c41449ad8aba 0x1c8c460869c935f 0x157c2a589af0546) (w 0x1d5c4cd875f0ee6 0xb7c4d0875b016a 0x2d61fc83fb07fe 0x22f21ffc857049d))) (q (q (w 0x4f415648bd827e 0x2d43b7499b887a 0xb8416f89a4816b 0x5c00682da9343) (w 0xb8c16e82aa934b 0x26be0f8817a8557 0x153a4d8c9a70ea5 0x1b408049b38546)) (q (w 0xb8c16f892c936b 0x26664cc825e925b 0x15324dbc30707b9 0xabc13249b98856) (w 0x26f633186109377 0xaac3b184b51361 0xf3430085ed0832 0x1952155c2dd05c2)))) (q (q (q (w 0x26c617182e10a72 0x157c05c80e31331 0xaac29840b98546 0x22ec16187090a22) (w 0xb4c13f82050226 0x10ac3af875705b2 0x1dac36e8403084e 0x2122071c2a30abe)) (q (w 0x44c45c82d3040a 0x1b74071854b0a82 0x1c8c151855f0ed6 0x1dac15180b9101e) (w 0x2e63b782db016a 0x18d2071c3ad08cd 0x14541ee41138af6 0x9f413f82d28557))) (q (q (w 0x2d42af80b90222 0x157c16940b58ede 0xb0e2e0824e8173 0x20f216dc511067d) (w 0x2dc05a46dd8abe 0xf6c1b783dc816b 0x22ee03581009173 0xb5a05ac0b50ee5)) (q (w 0x26fe10a8999855e 0x2d24e0c04f07e1 0xf144e049c381ee 0xc3c24449c18a4e) (w 0x26a42c048a39146 0xb8416f84af0ea6 0x1606292843b0a6a 0x16062c085630ebd))))) (q (q (q (q (w 0x16044d4c5250a65 0x207a2c0c9c30eb6 0x1d7c2b1876b053a 0xc441b88546903f) (w 0x108429987d70a22 0x99a3ebc563066a 0x271e32089c58bae 0x1c240c5892d003e)) (q (w 0x8c400387d7096e 0x1d9c3af881f0e46 0x4441fd89ac8faf 0x14442a5827d024a) (w 0x158c00787d70a5e 0x14ba088c75f0842 0x1f9413d851508fa 0x158c08889170cea))) (q (q (w 0x152a088c75f0842 0xf4409285fb1362 0xb7417080bb01ce 0x49639187570462) (w 0xb7c45984331359 0x1c24030810084fb 0x9f43068207125a 0x158c003800f024a)) (q (w 0x49640f87570ebe 0x100c21381210d39 0x1c8c0888757024a 0x4463af8767103e) (w 0x11a41fd838908ad 0x4443b9412188ca 0x4843af41118eb6 0x43c21387728243)))) (q (q (q (w 0x1d7c007812107f2 0x4a087c75f0ac6 0x1dcc4c08949133e 0x1d4c2b1810f0ed6) (w 0x270c2c0875f0222 0x2d2087c73b016a 0x81c49640b581de 0xb8421e83ed0c1a)) (q (w 0x2044384411185be 0x1d6c05a86bb0222 0x16043b3873b1386 0xb7c44e40b5821e) (w 0x1d4c088c9ab05c2 0x43c4e1875b016a 0x212a05ac76f07fa 0x4861e2810f81b6))) (q (q (w 0xd2a092c7ff059d 0x1584232427d865a 0xfe63fa854e85bb 0xf821fdc2310be5) (w 0x269223ec0e1060e 0x82c16b45818026 0x1dac2c041bf837e 0x1a761e489b68b03)) (q (w 0xf423abc46f0911 0x11342c043ff87fe 0x146c2a3476b8892 0x1f5e1b3836b07b2) (w 0x252a3f2c4bb127d 0x24b43b3481f840e 0x119c21983ec9097 0x18fc455883d0eb6))))))))) (q (q (q (q (q (q (q (q (w 0xb8416f84e70922 0x1d9a4cfc76f05c6 0x158c3b7899f1352 0x23c3b9499f8ede) (w 0x13f24d5c76f134b 0x87c273892d1062 0x134c2c083ad0cfa 0x2d439d85470802)) (q (w 0x2d63b7855d072a 0x87c496805712cd 0xea41d687530cfa 0x62c05a84170b02) (w 0x144428a85250ece 0x1dbc39d87731356 0x268205ac01f133e 0x160422586bb056e))) (q (q (w 0x2d43b583890eb6 0x2d64cf873b003e 0x17f2200c4b10a69 0xcd4248863f0bde) (w 0x1d9c27382e305be 0x20443a945818a4a 0x1c244cf83950b02 0x158c3b789ab016a)) (q (w 0x16044d240b58ede 0xebc3a983950ede 0x238a05ac99f016a 0x269c3af458183ca) (w 0x1c222f7c5ed016a 0x1d4c25d84af1096 0x17be39d82070bde 0x183441e889d0eb5)))) (q (q (q (w 0x1d7c17082df0bde 0x17f205ac537016a 0x1d4c1d087cb0fb6 0x202c2ac45ef85c2) (w 0x2d61fe80b48bfb 0x1dba1fec2b70d79 0x19f607c80b5816a 0x147c24489af0909)) (q (w 0x1c260ce81c08d77 0x1dba34ec0d10d39 0x17ba39dc0b51066 0x2d40f3875f0876) (w 0x3e43ad45ef8ee6 0x10c425a87670bde 0x26d22f7c73b016a 0x17bc3b7473b81be))) (q (q (w 0x1dae40f860c8bdf 0x14d4257889d0ece 0x14a43b182e105be 0x17bc0888753016a) (w 0x100c4ac41118ede 0x9242f945ef88ea 0x44433e875a8ea7 0x1d7c0f387728223)) (q (w 0x4463b780b50222 0x97233ec42107b1 0xd5c229475f81c2 0xb401b81008ec7) (w 0x1f6e294833e8ecf 0x207e0b880cf04b9 0xd22086c10d0509 0x1f8c133406980d2))))) (q (q (q (q (w 0x3400b85f89063 0x962425c7910026 0x20aa496c171047a 0x14b4137482b8446) (w 0xdc1eb831292b3 0x22bc09e88b087af 0x6b419d48b1881a 0x20ea0d6c8470632)) (q (w 0x237a19dc2b1056a 0x15ca14bc1d5052e 0x4a46fc0c10192 0x6f24b3c3a9075e) (w 0xf724cfc0350052 0xc124d0c51501a2 0x4fc23049a58abe 0xa8c2a449a78746))) (q (q (w 0x25140b349ab8a32 0x21bc2db85710b3e 0x175445587ce935b 0x157c38047e78fce) (w 0x18be1dd862e935f 0x65a4d8c4031245 0xc6424a49b5857e 0x124a4e1c14d0292)) (q (w 0xbcc23c49c989ce 0x27360a681471397 0x33c06e80f50bb5 0x24ca2edc701109a) (w 0xafc13749338342 0xf9a4e7c52d0342 0x5244e44827904e 0x13842a449c9829a)))) (q (q (q (w 0x26fc48c49d18846 0x175c2d889bf932e 0x27560bb88e293a7 0xb6416982a70ffd) (w 0x51614e86f7028a 0x1b5c0a282b70d61 0x225429941458bb6 0x26a437946b1896a)) (q (w 0x81c35886e11386 0xa740a2826b0ba6 0x176c36b814b0292 0x20f437441458a6e) (w 0x255a0a2c6fd028a 0x157c0a245db88de 0xae424941458dfa 0x5160a287008573))) (q (q (w 0x1ac629289c90de5 0x1bde0a581491389 0x3924abc0e111f9 0xdc43f740e58792) (w 0x24b23f7c4870912 0x1d40e2428f851e 0x127c1c6833093af 0x276e143825293b3)) (q (w 0x13824eec2a305a5 0x1bba0fbc37903ee 0x12bc25486e1139a 0x18e431589c90de6) (w 0x52c29c85f30caa 0x1f6c3804379829a 0x23a24f0c6fd13bf 0x1b3c18c89e384e2)))))) (q (q (q (q (q (w 0x52425484b70de6 0x51436983bb0296 0xa8c34949e58dfa 0xf4420180c70a96) (w 0xbcc3198603117e 0x1a4e0a286d3139a 0xde434989e50ddd 0xde638083bb0dfa)) (q (w 0x934157821505a9 0x16c42bd89971232 0x9c40a3814b0bae 0x272216ac1450da6) (w 0x1b3c37982d50c82 0xde437084bb095e 0x1b5c37e85370dfa 0x1c0437e855f13c2))) (q (q (w 0xde6213854a85ab 0x1c04349c55f0a6d 0x265e28d83de9233 0xf742a480bb13b5) (w 0x11e423b82ed09a6 0x190431c857b0faa 0x1bbc28885150d62 0x1b3c2af84b70a66)) (q (w 0x5340a3814b04e2 0x14ca358c1450da6 0x2ec4d782ed0556 0x15ec3ea825108f2) (w 0x1bcc42386410c72 0x12dc25886e10dde 0x51c0a581490976 0x1ac40a286d3029a)))) (q (q (q (w 0x1b9448c89df0dae 0x1bda0a4c70105aa 0x24644ef86d70d62 0xaae16a86e50e02) (w 0x1c042af85150a65 0x1f742d689be8def 0x2ec12885c10b8e 0x11e417686f707ba)) (q (w 0x51c0a582ab0c6a 0xb5437286b1029a 0x1b5c0a486cf0abe 0x1b4c48c870113be) (w 0x274c3204145828a 0x12d437986e11386 0x157c0a286ef0952 0x1b5c35881490d9e))) (q (q (w 0x1b94380891913be 0xe24234414585aa 0x5262968932828f 0x1bf20a5c04f0661) (w 0x215c1e74145828a 0x51436e86e8829b 0x85416c41458e02 0x51437e42ab850e)) (q (w 0xb5621183f8828b 0xb62198c2870499 0xb8c2dc4389850e 0xb8e171846c87f3) (w 0xb121b7c36f07ad 0xda43eb42c58a5a 0x39600a80e487af 0x6fa236c4c50c89))))) (q (q (q (q (w 0x15843b041bf8446 0xe0622283808b73 0x1146228835b08a9 0x115625085130949) (w 0x352250c23f103d 0x10ec04840d58792 0xe061cc83808123 0xde1a58037109d)) (q (w 0x19638e806510a9 0xe66202840b06a1 0x4ba252c75307a1 0x19162a781f783ee) (w 0x1ac60c582311389 0x8c42d487dd04cd 0x13dc23b46cf8316 0x6cc27bc6b10c6a))) (q (q (w 0x57c235818b0d9e 0x13dc28346358a0e 0x13de235818b0366 0x942283c50f0bf5) (w 0x227c1e646b182ca 0x1b4e1dd82f30d9f 0x14c217ec14505f9 0x215c12a46d78a52)) (q (w 0x15242018287079e 0x6b423c46e18a8e 0x180443485ed0832 0x11ac1dd88bf0bf6) (w 0x193c389875e835b 0x38429985150a2e 0x1f743ec88308dcb 0xf4446f83988dd3)))) (q (q (q (w 0x11e2377c145117e 0x124a379c2510226 0x120418846f7919a 0xc6424840398072) (w 0x257237ec46b0903 0x1c07347018f66 0xc641f4400f801e 0xbc426a84748e27)) (q (w 0x8e413342f18a12 0x1d4e06e83908473 0x1d7e220843b0d85 0x1d8622382b710e5) (w 0x1a423ebc4a101a9 0x19c2339c6730282 0x19c6339813d027e 0x1f3a0a3c14708c9))) (q (q (w 0x13fa339c45b100e 0x26220fdc1fb0402 0x77423642018a0a 0x2452236c4f909fe) (w 0x135c41d480b9016 0x51423c847706c6 0x9a615b8268903f 0x154a034c30900d1)) (q (w 0xc8a29dc53b0886 0xeb400643238bca 0x137c2a345e58762 0x51403d483183ea) (w 0x61e0a2818680f7 0x122b3c1450acd 0x51443a4005828a 0x15ce0a28572908f))))))) (q (q (q (q (q (q (w 0x15c22b7c1450add 0x5144374571828a 0x16f60a285bc90df 0x161a2dbc1450b6d) (w 0x5142c44587828a 0x71e0a281c68b13 0x20ea37dc1450df5 0x5141bf483b828a)) (q (w 0xcee0a2833a86ff 0x26b243ac14511bd 0x35c42a4145828a 0x16940ca489f819a) (w 0x16cc30a45a58ae2 0x176e25585da8b67 0x6f230ac4bb13ad 0xe8c34748cd80e2))) (q (q (w 0x139c15c48df8f0a 0x159c2bf42b988d6 0x16dc2d181929233 0x168e1d084fe8327) (w 0x1bf417989850c71 0x10ec2ac493388d6 0x261643f866092bb 0x191a4c4c46b131d)) (q (w 0x1eac00b800d0026 0x263e2b983508c8f 0x26b61cb83170671 0x127a4d7c15f04a1) (w 0x26fe29085170966 0x263a465c1511195 0x1d9c18749c385de 0xc2406f83e08ecf)))) (q (q (q (w 0x149419f87c6938b 0x133426885489393 0x274e0af81b8939b 0x96c4ad85230c9d) (w 0x4024adc0e10e32 0x17340db49d78166 0x277e201893693b7 0x1f1a4f0c18b1149)) (q (w 0x149c33b49e58abe 0x279e25a85368cef 0x93c4f4c50b0901 0x18142fd857b10d2) (w 0x1e041dd80c7079e 0xa1c21089e70f22 0x13342a38403139a 0xd0c08049eb89a2))) (q (q (w 0x21a431a49ed86de 0x257c4e649ef8b52 0x4020e8c1d10f8e 0x27bc0d9495f81be) (w 0x6e42e1824c93e3 0x27ce0af82310b87 0x122191c5730645 0x1340d249f5803e)) (q (w 0x27de1e2867c834b 0x168a199c04f0665 0x57c4f849f989ce 0x246402d49f18316) (w 0x98e4a8826280b7 0x57c4ca886b0c69 0x21ae4f285368c6b 0x18fa48cc0750695))))) (q (q (q (q (w 0xc644a583a11102 0x220621d88110f02 0x17044a8c8691131 0x220438d815f049a) (w 0x180c3f449958462 0x27ee063824f0b92 0x26543d584210f22 0x26a43dd86ab0806)) (q (w 0x13342a382a3050e 0x8c4293879f09a2 0x1cd419f85290e9a 0x26562af89cd053a) (w 0x1eac31f843b12f1 0x139c18c89eb092e 0x12d438d87810316 0x151c201886b096e))) (q (q (w 0x1eca4bcc4d1099a 0x1d343cf8979132a 0x1eec19f85290a4e 0xa7435587351352) (w 0x1aae2af89cd0546 0x1f1a4bcc3191295 0x22043cf46ab8d56 0x13442a3883d0806)) (q (w 0x1ecc4e487bb099a 0x22063e3886b096e 0x1e4427383bb1265 0x1cd441e84210f3e) (w 0x13443e381d10a8e 0x27243dd86ab099a 0x12ec3c084b70f66 0x133644087ab10d6)))) (q (q (q (w 0x1cd4138883f0e99 0x1aac266871b03a2 0x10ec22d41d193ca 0x6e2268c3a1099b) (w 0x135441d46ab82ae 0x1f8c333471b89ae 0x1cd644389148ccf 0x19a4284863b0901)) (q (w 0xc6427389150e6a 0x1cd60af824c8903 0x13fa321c5870c85 0x6242b7474d89d2) (w 0x13ac2db47818b6e 0x16262c485a08f23 0xb41f045a1832a 0x7460e887c2805b))) (q (q (w 0x1e7e2b084271365 0x24543d5c5030925 0xe9c02d47b389ce 0x78e0f185008f77) (w 0xf323e1c2f31029 0xf321b2c2f906ca 0x71c2ec47c785f2 0xa6c433428d851a)) (q (w 0x364431429b81b2 0xbd418b898e8bb3 0xa742b082d8902b 0x9e613c865490c7) (w 0xb4a433c29b0d5d 0x1952420c54b1082 0x16da32ac4cb0992 0x14f41594217842e)))))) (q (q (q (q (q (w 0x21ae16082d28567 0x167241bc2b1106d 0x16760af823102b2 0x16da440c2a30d35) (w 0x85a443c21d0432 0x109c34f42178436 0xd8417e421b8ef6 0x122a17ec3cf07a2)) (q (w 0xc6c40a49338a8a 0xd8c280481585de 0x9ba1b1c91106a2 0x1b320a9c15302a2) (w 0xa2c12a499581e2 0x87c0a149b382b2 0x27360c584969393 0xc8a4f2c0f50c2d))) (q (q (w 0x5ea40ac023102a 0x7440ea49eb89be 0x1ffe0e887fe83ab 0x224a2bac1d10ae9) (w 0x74414f489383a2 0x25060e88940853f 0x17c2141c1d10505 0x74448345f183a2)) (q (w 0x249e0e88926920f 0x243a14ac1d10529 0x744006490f83a2 0x172e0e885ca801b) (w 0x2122305c1d10c15 0x744412484983a2 0x4e0e88012904b 0x84200bc1d1002d)))) (q (q (q (w 0x744148421183a2 0x16e60e885b88523 0x20aa463c1d1118d 0x7444b3482b83a2) (w 0xa5e0e8829692cf 0x4922f2c1d10bc9 0x744465412583a2 0x6c44a6821683a3)) (q (w 0x16e088856f00b6 0x185a0d8c23704f1 0x3432b421781d2 0x9e610985ca846f) (w 0x27c30b48cb853a 0x27f61518644929b 0x344ffc0170c2d 0x28061d783a912ce))) (q (q (w 0x8da058c1030161 0xb3a081c0170026 0x274211bc7ff1056 0x20ac424828f0a82) (w 0xa744318223054e 0xb4c15d882a851f 0x20ac3ae49d185b2 0x1d764e88293124e)) (q (w 0x27fa3abc4ad0ead 0x13824ffc00d0026 0x4bc2a68085010e 0x280e1fa86fc810f) (w 0x97c28e8171010d 0x116a043c2a904b6 0x27943a84a05874e 0x2c611a80b093cb))))) (q (q (q (q (w 0x752066c0cd0259 0x1474416412d8576 0x96c04381690116 0x21e152825f025e) (w 0x89c095810b046d 0x1584147408b859e 0x8d60c187b28217 0x11b211bc18304d5)) (q (w 0x3bc30b428f866e 0xb6411387fe854b 0x20ac483433785a6 0x11b619b82a10526) (w 0xafc096482d8ac2 0xafe109810a825b 0x20ac0cc80610379 0x270e17a89c28333))) (q (q (w 0x15522d3c5a70329 0x11ac1b24a0789d6 0x40a1b2c7d5102e 0xa7a504c44b089e) (w 0xa7e4e889410446 0x274625889d90945 0xa1224fc4cf093d 0x20343894285816e)) (q (w 0x1cc436f8801101b 0x235427f49d9866a 0x8e011888e9417 0x185a506c84d0f91) (w 0x5bc07a80eb109a 0x1d6244dc0bb1136 0x1d6605d889b1176 0xf4244dc9b51249)))) (q (q (q (w 0x37442a49b59386 0x270e50680b301ea 0x18c4492812d032d 0x65e294823b04b6) (w 0x185a318c23b1135 0x3d431888dd067e 0x270c29481970166 0x84c1648532832f)) (q (w 0x270c294819702a6 0x81c33687b282a7 0xde20cbc60d1156 0x205c4da42c98aba) (w 0x18c61fa894a86f3 0x1b5439c855f053d 0x1c9c50183d0853f 0x12dc25d872f1186))) (q (q (w 0x1ce42af86d70e16 0x226e39b83bb0e62 0x158c396843b06ed 0x1cdc44d84b10dae) (w 0x54c39b829f0d32 0x12c447a41538eb2 0x3a40778854853f 0xeb41d8865c86ef)) (q (w 0x226e4cd86ca8eb3 0x237612f816f06ed 0x249637f810b0f59 0x21e14e80d9010d) (w 0x13ac13585a70731 0x1564472812709d2 0x103404386ac8b4f 0x2ac34640878806)))))))) (q (q (q (q (q (q (q (w 0xe9c41580610096 0x116c11e863d072a 0x2ec30c825b11ba 0xf8c3e789230fb2) (w 0x21c14e843b0dfe 0x15b2043c7c9124a 0x139c4a142a98552 0x1f4c47181d48adb)) (q (w 0x7141018295125a 0x3a431342958382 0x364468463d81de 0x1d8407786cc8fa7) (w 0x185c2fd87d90fda 0x2ec06780dd07a2 0x1fe429948d18776 0x234412e851711bb))) (q (q (w 0x234622c84710bc2 0x85a472c7ff05a5 0x1fe447a421781de 0x1e1431787bf0962) (w 0x11643a888d102ae 0x185a468c08702a6 0x70c492c06b00c2 0x8f411f81d11056)) (q (w 0x18bc3df84b10c6e 0x1c0c3e9815702d2 0x103426841d18f0a 0x103445f88170c36) (w 0x1e143d781d10d5e 0x74604383bb11a2 0x12dc29a85130ae9 0x7443db84a1124a)))) (q (q (q (w 0xc4c1a741d1810e 0xdc02881a68627 0x18540e0825d0406 0x149428b80750976) (w 0xe1c18940518706 0x213c199884f06a6 0x15d4028c05102de 0xe0c03a85130a4a)) (q (w 0xf8c1e581d10976 0xf420e8c08702a6 0x1d2446283190c62 0x151a189c3bb0e7e) (w 0x1b222bac1f50fea 0x1c4a30ac62901de 0x3bc35f46318776 0x1d8430a86310bee))) (q (q (w 0x13d419c43138626 0x1fb4189447588ea 0x100c1e785fb0fb2 0xcfc28885250aea) (w 0xb62189c3bb0aba 0x84c12c823d1056 0x269212cc29d0abe 0x21c0e88259029e)) (q (w 0x18c640c88be8c2b 0x22fc3e9c81909a1 0x1afc2af88e48feb 0x1a7c3bd840d1336) (w 0x155c2af87f69033 0x140c2fd843b0fda 0x262442f83d10f4e 0x206429283bb05e6))))) (q (q (q (q (w 0x33c12b8313067e 0xeec30a80bb01b2 0x5bc0b48157029e 0x54c04381d104b2) (w 0x1344403889c82d3 0xc4e2ae889482df 0xc4c3d2840d02dd 0x1b4406c82570d4a)) (q (w 0xcfc29287b10632 0xeec12c81690efa 0xa520b4c1d1010e 0x228a12bc17110ca) (w 0x95c035806105d6 0x5a425b81710942 0x1860e880870796 0x1d433c825700a1))) (q (q (w 0xf2c0e880610976 0x146043815307c6 0xc8a030c5d71375 0x149420040878086) (w 0x5a60ec84fa82a7 0x5c619081910c1d 0x23c20e8c1570381 0x76621c839b063e)) (q (w 0x1ce212bc55d1021 0x12dc49f425980a2 0xc4e33f81c2852b 0x252c20183f50799) (w 0x12dc2ba872f1186 0xeec19f85370a22 0x157414f86df0e62 0x11d44ec425784ae)))) (q (q (q (w 0xeec39788c308d6 0xfd636f87310e4e 0x14439b825704b1 0x10062af829e84af) (w 0x18343ea85ed07ea 0x1cdc12c87cf0c12 0x14412b872d0876 0xfd6281881e84af)) (q (w 0x11d61c085e71359 0x95c250c4bb0d25 0x95e02882590e6e 0x1cdc12b84b70d25) (w 0xf32028c05104b2 0x741e842578bde 0x9661878892803b 0x22ac103866d1215))) (q (q (w 0x111427683e50c1a 0x27a4132430f863e 0x184430685d7040e 0xca400944ed8e26) (w 0x105c211810289f7 0xb4c26f87fe8bdf 0x205c252460f8a92 0xeec389862f0c12)) (q (w 0x11e2252c46b05e6 0x1f542f983d10492 0x139422a4249902e 0x111418f898a88f3) (w 0x1c6407585f48be7 0x2ec06386a510fe 0x18be02786168c2b 0x21a33fc5130911)))))) (q (q (q (q (q (w 0xfa43e7826706fa 0x35c31740878776 0x12ec47e80b3006e 0x80c0d3403780ea) (w 0x4aa0d3c1c50382 0x1fba045c08b026e 0x12b4384413788de 0xc64486899286fb)) (q (w 0x12dc29a462f89ce 0x1b463fc87c88d27 0x1b7e36884590ac9 0x10f445889850d59) (w 0x1c261dd80f10d96 0x12dc0b98137034d 0x3ac43f89e4826f 0x10437747ef84c2))) (q (q (w 0x1edc23a888f0672 0x182440b83bb0bc2 0xe8419a860d0bda 0x249409b8616900f) (w 0x1efa09bc0ef01d2 0x24bc04884e50936 0x201c09b86cd056e 0x22ac33680510776)) (q (w 0xadc09348198ea2 0x4dc3df86cd109f 0x20643c280370862 0x22bc35787ef0ea2) (w 0x182445588170cda 0x1441dd83cb0f9e 0x1b4421d86df0222 0x1f2c2818384806f)))) (q (q (q (w 0x10ec09bc4810632 0x14f4321438589ce 0x154c0ee81ff09b6 0x139420585a309f2) (w 0x19b4238849b09a2 0x22ac40388d30c32 0xe8421d860d0fb2 0x1f3c1dd83850f7e)) (q (w 0x1ab20eec43b0222 0x12dc36b44db92fa 0x1b4629289d08c87 0x14da36fc8110ef9) (w 0x1b7e36f877d896e 0x1efc3db880d12f1 0xeec49f84b1096e 0x7743d747ef8f0a))) (q (q (w 0x14440887850fde 0x7763e48037806e 0x1fbe190831f131d 0x1eb223cc31508f1) (w 0x14438481dd0ac2 0x182441186ac900f 0xeec1bb87cf10fe 0x2ec122888e901b)) (q (w 0x158438487ac848b 0x20662b081dc8e13 0x169c18d803f0679 0x1864336826b09a2) (w 0x1f6445585d70bda 0xadc3e786110c1a 0x10ec1d0880d0d96 0x1dbc0d488190f5a))))) (q (q (q (q (w 0x1c243a782310f06 0x24a2d3c05103ba 0xe541d3868d0456 0x35c045840308b6) (w 0x22e37f837701d2 0x60c40f84b303a1 0x13a427587bd0a06 0x49c2ab890504d6)) (q (w 0x1b2c15b892f0566 0x22bc35682a30116 0x205c3ea86190cda 0x18243ec88ab0bae) (w 0x7741dd87cf0c22 0x8c421d80750ede 0x1eb4403874f00a2 0x8d43de40939032))) (q (q (w 0x19840b9837d0382 0xb2c142882a83a3 0x11540e1804f05ce 0x60c3de8539137e) (w 0x9ac093855709ca 0x201411882b7125e 0x22c36581d10e9e 0x19b445786ad0546)) (q (w 0x175c40b82070c32 0x182430687d91156 0xeec1f187cf0c22 0x10ec25c80750dfe) (w 0xf42045c5610f5a 0x205c12882fd004a 0x22c3da41d190a6 0x22e0ee80510126)))) (q (q (q (w 0xf3c001840b035d 0x24e40b81d107a2 0x1402045c08b0b4d 0x26f43e7423591a6) (w 0x158421d87ac850b 0xbf607886ca8597 0xdf642f850b04a5 0x169e20b84230cb9)) (q (w 0x1bfc41684470d95 0xf4442b837c8e13 0x260420b865c86fb 0x201e3c1894908ca) (w 0x20360ee87090f59 0xc860c8832111d1 0x1e0a406c43b1019 0x27f240cc7ad1292))) (q (q (w 0x2ec06386ad084e 0x197429f85749047 0x100c1798819028e 0x205c411892307a2) (w 0x1441dd87cf0c12 0x2034238808b03ba 0x112c32e48578f5a 0x22f436548939302)) (q (w 0xa8c11583370d1a 0x186445786ad10ee 0x1f3c30487d9102e 0x14419bc6ff0776) (w 0x215c406808b03ba 0x201e40387ac901b 0x1e0c40388191125 0x88c42448078f5a))))))) (q (q (q (q (q (q (w 0x45a40cc8770546 0x1fbc48541178236 0x943ab87bd09ce 0xbb408b825302ae) (w 0x248c1e883610812 0x206435680c70162 0x20343da876f0776 0x165c15b80510462)) (q (w 0x182440b86110af6 0x22ac336860d040e 0x22c3ae874f0f9e 0x1c2437f882d0d96) (w 0x136a012c1dd0f5a 0x1c240128403084e 0x960ee80510f5a 0x144012843b066d))) (q (q (w 0xa32012c08b03ba 0xc6c19c408b83be 0x77e267849a822f 0x7760ee855f0049) (w 0xcde3a481e70f4d 0xcda09bc4e7026d 0x14442ba4339853e 0x14cc3bd821b08e2)) (q (w 0x1bba10dc8110dbe 0x183440b85ed022e 0x45e17983bb0c12 0x1dfa171c57305c5) (w 0x20fc40944cf9022 0x205c3ea825689b7 0x1c4c25286090a72 0x129623582f30776)))) (q (q (q (w 0x1f54124853904ad 0x190c30a4249902e 0x236427a880084af 0x217412485e90c72) (w 0x1182124c2f308d6 0x1d1227ac4f911aa 0x95c14ac747052a 0x14a414a4257894a)) (q (w 0xeec12b8249067e 0x92626d83390632 0x1d7212bc3bb0709 0xa7c12b87490dea) (w 0x92602881dd0492 0x1b5c25d86e30eb9 0x9260ee82491026 0x21dc11588bd0d15))) (q (q (w 0x205c30c88af0d4e 0x10f41f386090fb2 0x95c37a846d0d92 0x77414f80510776) (w 0x22ac336884e84af 0x11b435f843d07ce 0xa561dd88110dc6 0xce621d8135125d)) (q (w 0xa7c12b8295099d 0x1afa12bc24903ba 0x11b40638403023e 0x1dec371821b0aea) (w 0x14cc40884710a22 0x2c41bc421b8dbe 0xc3c30886090812 0xadc3f8893702e2))))) (q (q (q (q (w 0xb642a0882a82e3 0x15d214ac2a30592 0x1a9428880c713be 0xc3e25287a5067e) (w 0x11b406381710d89 0x12dc49f86ed0d46 0x1440ee83bb061e 0x95c10d83190222)) (q (w 0x5c602881dd0492 0x183426988d309f9 0x1fc41d284e70a92 0xa5441586870a82) (w 0x8ac10a82a30632 0x1444164424990ee 0xa8c12486ed067e 0x77412b821b02e2))) (q (q (w 0x31c4d8417180a2 0x1b243538575088e 0x20b414a84b70a22 0x1e9c37a8537067e) (w 0x77414f805102e2 0x21a427b417184ae 0x57c4f782510b82 0x926138821b8462)) (q (w 0xf9a12bc15d0b39 0xc3e1388295916a 0xf440018361035d 0x110c40b81d1079e) (w 0x23a414a85cf063e 0xeec124832104ce 0x9c40c582310222 0x1a441508906835f)))) (q (q (q (w 0x85443b82d90d2a 0x174c22385ad036e 0x4040298267052a 0x9c40d780bb018e) (w 0x5c41dd80490316 0xb6c2a541af8462 0x93c1e782870806 0xc7e102884885b7)) (q (w 0x62c4f1437985a6 0xeec0d783190092 0xcfa0d7c23102e2 0x133e38b84a58a4a) (w 0x136e0af82f310b5 0x16763d389870f49 0xf9c30ac651079d 0x17042e487d90c06))) (q (q (w 0x18416946438776 0x93c16d82870c0a 0x9c411883bb0c86 0xeec26d859d099e) (w 0x18626782710462 0x1a9c328c2a30591 0x1a4619f85110a4a 0xabc1e686630c09)) (q (w 0xa8c32282d30806 0x1674351847105e6 0x9c411883bb0d22 0x133c03080c70176) (w 0x11d408b83e680c3 0x1c5417983a10cc7 0xeec38b88f50952 0x95a34ac43b0222)))))) (q (q (q (q (q (w 0x18142fd85d70362 0x22c12841b184e2 0xad4308857b049e 0xa143e7840d0562) (w 0x9c421d82311246 0x1a9c4c386a48117 0xb4c12b83308d7f 0x18440c485d70af6)) (q (w 0x1f3c14a82af0562 0x9c404580c1050a 0xeec030843b0d2a 0x6bc118811102e2) (w 0x57c42c83ce80c3 0x7d406387b10806 0x1dfc4a4869113ce 0x9c428885250f4e))) (q (q (w 0x22e11884cf0a66 0xcc638b86790e19 0x9440ae82e30361 0x8c4302857b049e) (w 0x19e435341b184e2 0xabc4ee82e38d3e 0x8c44918285081a 0xa1234ac2710876)) (q (w 0xb8c15182d3055e 0xcc41388695018e 0x6bc030808b0876 0x18611881710776) (w 0x172402d86030039 0x95c12881b3036a 0x173c2d589e10562 0x62c118811103a2)))) (q (q (q (w 0x12bc297401d8492 0x14a43a4405b8a4a 0x1cfa045c53111ea 0x6be3ed874900b6) (w 0x13420dac63108b5 0x21d440b83990c36 0x45c44e831b0dde 0xbcc1dd83a108ea)) (q (w 0x1d1a0e8c1af022f 0x2052171c7490952 0x13a418d86cf1012 0x21c40b78057027e) (w 0x182c1d084030d12 0xeec37886c70c8a 0xabc21d80bb0222 0x5be15182d30582))) (q (q (w 0x122c198c2ed0d9d 0x100c02b89ab0a5f 0x21241d0868b09be 0x12a437a860b025a) (w 0xb8c15d828302de 0x21dc10a82d3040a 0x22c0e886bf0546 0x18406380c1035e)) (q (w 0x1c520b7c3bb0222 0x5bc38b84a9022e 0x5c40458111035e 0xe94369416f80c2) (w 0x182c201868700ae 0x12a4151877b0c8a 0x1bb43a2859d00b6 0x5bc26787a70d46))))) (q (q (q (w 0x22c05d80c70d22 0xf42045c06102e2 0x10ec1dd82f30a0e 0x1f4c1e7416f835e) (w 0x134c11a41d18776 0x100c420854f0cd6 0x21dc10a83a103a2 0x8d621d86bf0546)) (q (w 0x8d40e8c40d03a1 0xcda0b7c1af02de 0x184045816f094a 0x11441c980168117) (w 0x27420e842d09e2 0xd041a280730c4e 0x1c6432282050c7a 0x21dc16983b50202))) (q (w 0x14dc34d88810e7e 0x1a0427f409d8fb6 0x143c10a860b0c92 0x1a7c27382a310ee) (w 0x27425a873f0dc6 0x116424783e30a6e 0x1841dd83850876 0x27606380bb0116))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(7,954862087519248519),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,1182079705982005244230863213316264561955979270),(15,15099961385),(17,12101501001650904563717),(18,1116985623434682453),(22,990909025943101573),(27,9298280502372676067413),(28,1049450876786745509),(35,9076843046387410083975),(36,1376296),(40,92914571714612),(45,140754200355017),(48,633901773859161304145970257973),(50,9150490364358582894632),(52,7859249834636969386117),(60,7785431311700773118084),(61,3166850113202627131669033295454382120826470417),(63,633901773896644844117984641221),(64,138552827691103),(67,3813849396033140247262067262476668246255878148),(69,633901773859161312392441929781),(71,139104933036257),(72,3800466176182281904190),(73,2556281889916630780480948368009141069831023164741094899718),(75,194070111248466),(76,6494042131301458313297),(78,5192923331454249448600886151913493),(79,13490364549),(87,1153045214564933789),(88,130869245478019521155596307),(90,1491011),(92,139104932577468),(102,544759510679549846363074371724),(105,103366241001619),(106,1026937826452086931),(113,1153045214564835473),(114,959377233696587923),(129,981897982156111924),(131,1153060609605869629),(133,1139534412930949282),(134,75564874335441879278280851),(135,139102516822173),(136,67),(137,2924853),(139,2150185511194673953723626138542101),(143,414379000178401300),(144,139102651064477),(146,846773498512949407),(147,210013633888318),(148,1139534412930891924),(150,105015642783906),(154,210562785665106),(155,463922444504809545),(156,2941225),(162,28317776298905680239081928889019481727974089310212),(163,140752589652175),(164,8781695141208258961583),(165,117661570236615),(166,1391662868097286164),(169,16711999657),(179,10773348923201055662084),(180,1657385143259996197),(184,9335173990520095170645),(186,99517413433477),(189,810742502202318980),(190,1026919682631073957),(191,1026915284316102788),(192,1026919682631049348),(195,2150190453584585897409895756611588),(201,262460819745340580137078677510),(202,10847144907794660253702),(203,188573157146662),(204,6862977018274482765959),(210,100067236446375),(211,70126183859670450447646854),(213,13577299093585620426789),(214,255046176864326375480163336233),(216,3802421353022731113800506731092599344665346054),(218,250093207855174734044971270217),(223,1153049059701104804),(227,1806001728584532012),(232,3579060210201377611796),(233,1026924081684324520),(234,102266259734690),(236,463924093772226592),(238,1157518020081016917),(239,1121523316177821870),(241,1657368647431487533),(243,139104932864183),(247,125355601207437),(250,9445872513899271258316),(251,8744783632612264747156),(253,202315508604967),(255,210013029539887),(256,210013029818447),(259,3481959),(260,140753528930479),(264,1153021021282099345),(265,12617949347),(267,16912736388),(269,31133566349611409837727764),(283,1396207697866973234),(284,1396146674501730323),(290,45036065831846289613553672),(292,3800484172986658922516),(299,421967748591690496642458695917587398803462),(300,623991905946996022877976330372),(305,886458763679696975835515248678),(308,1396146674501730335),(310,1130533264211607716),(316,9445872501801958678696),(317,1139534415078654100),(318,8560329692229227577479),(321,105015844151461),(322,28412966877252668013076530),(326,3910984495092619116572),(327,61146719118777743403373532314102964290),(328,1153010575720292497),(330,28412966863738570528931878),(331,76473265944715673285705885),(332,77380587570812985120686244),(333,1026941673467609245),(335,140754200354985),(338,138549136605316),(339,1153060604975915181),(340,139100368961693),(341,17180368945),(342,3579091739247999860768),(345,210013029621791),(348,463926293265104934),(351,1139534413400809641),(353,15200387363504195518484),(354,1040432131183337631),(356,9335178538108174434461),(357,1157564209098907735),(362,1153060607928934588),(365,462835199483237361024770880457776923295764),(366,139103322226908),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(376,1603336998251765833),(381,2287666511907643629588),(382,16644497438),(383,11953940565911115702276),(384,1139527817807634633),(386,1153060604975792276),(391,232759024547741865073870970918),(392,1026932878649892996),(393,70126110063686956488917124),(399,77380587498734498214191266),(400,31133049957871486172020743),(401,252563344724350999821138575364),(402,12027736550504854511622),(408,59542991199781103084314632),(409,126458200178887),(412,4058720593214215479327),(413,262470492037476332793527459884),(415,16980582646),(419,1044949476249747589),(422,29319919527918515347783700),(424,15053020595190753755202),(426,923326993851793540),(428,932334193106534532),(430,986377388634980484),(431,119860593524899),(433,8276134274198908866357629110730800),(434,15385048483766427336781),(438,67707446857794294348103816),(439,125359158239381),(441,125357748953229),(443,16644300932),(444,9445872497403912134818),(446,250089580634885932251519156244),(447,68623545450574200442419604513853259820),(448,227054990254153),(449,136905708085417),(450,463924093772251209),(452,17181311037),(456,9933299845),(460,123314344747336099095494722),(490,12544240884268099248148),(491,1153060607123661005),(503,16711950519),(506,59153140811283822525892697686089777188),(507,3800421132487144644616),(508,218259904036963),(509,15385134050509878386741),(510,72573539311671),(511,210474592166844187422956601364),(512,139104932913321),(524,3481957),(536,16711999717),(554,1071984270166769830),(566,1153060604170485919),(570,436896997912944708),(572,1044962118283944007),(574,1031445275242733749),(575,9445872513349582291125),(576,549495785696976969),(589,136905171460325),(591,74357498236005667568992422),(592,139104932667561),(594,16980582631),(611,25636462686),(614,1585320401323090000),(616,1585320401323089993),(621,2048733844561170006430784453681172),(624,130307430383788),(625,138554371571884),(630,272377941692741541310297997367),(631,16040902862),(633,16040706222),(634,4058770138308480204832),(635,7261835529744121306507266079662116),(637,981896882443313287),(643,187473041481810),(647,227055460081746),(663,39216871107052721593369236865611800584),(669,210014103625815),(691,1751936540138848260),(692,12544222866021097381908),(693,15384953880132746117139),(694,196820836606022),(695,1787965337157812228),(696,1823994134176776196),(697,1842008532686258180),(698,9445872513899271299292),(699,1544786353395793975),(700,486428896494166033),(701,3547445),(702,227055460081726),(704,9335097462319832506541),(705,3514641),(706,3579091736499086336029),(707,1751958533056086060),(708,1328620168083259436),(713,3547421),(714,16644497494),(715,3547423),(719,3252517),(720,262474118076930293647676858374),(721,1657385142522028080),(722,252559716987521837668862312452),(723,1139547060267884750),(726,3481897),(728,3547433),(729,12876304794493026664514),(730,14942340130748496445506),(731,1783483730447679532),(732,1139534413065109649),(733,140750240473255),(734,1842030525603495980),(737,148569731631300315981952614408),(738,3449141),(741,9445872501801488810146),(742,2548009),(744,3137847),(747,3547447),(748,139100503318685),(749,9076870067985376272585),(750,3187015),(752,1135032463845400645),(753,756685010740740136),(754,1013429776952729733),(757,140753394696365),(758,3481929),(759,9335065932723052249140),(760,1153024869572796561),(761,495452590436966479),(762,1026900988382969956),(763,900800198816596040),(764,954843394345042004),(766,4058720597062372016160),(767,3449173),(769,3514709),(771,959382179284066437),(773,1153024870982107281),(775,77380587633863377756111007),(777,103366240837765),(778,102768140413571367806058516),(779,138548264091780),(784,3514721),(785,963850593599782998),(787,819735405523927094),(788,1035908187637710950),(790,8560329696077853819015),(791,463918595744276488),(794,32644797613768524266119209),(795,12148162717),(797,3449191),(801,11401240882758007037972),(803,1008926177124515936),(806,135802303979668),(807,117112082825397),(808,1139548161390157981),(810,227056332455986),(811,810728206269186100),(812,881506399244252696448139075604),(813,8412530547011919970441),(814,136354073264332),(815,108314177585284),(816,16644497540),(817,1182076985717155296462740022719612139399036981),(818,1116992766971650089),(819,115767265224433358701264951),(824,711654512695975969),(825,3579091739247999885392),(826,9445872501804441968788),(827,136904567349449),(828,16711999689),(830,1139534415078768836),(831,1112516666678870180),(841,136905708314793),(846,125908377215123),(853,10921215616364117827592),(856,93091014604860055328292869),(857,14429487134),(858,16980582581),(861,70126147096801536703266948),(862,8859074590),(871,27808430166968156451012616),(872,616563963369094323334083297414),(873,30528771538038851413549064),(877,8154411193433619882016),(878,16980582615),(880,42540427933788381207902303644366962708),(882,9445854490153905987752),(884,15237433991081576816678),(889,250093509127236798688449036308),(891,886458763938100011655152197670),(893,119998505593084561551015940),(894,13208364209366677250121),(896,1026940575633997924),(901,126455917699124),(905,1540287703248683081),(908,1212551),(909,269902968825080357342314709038),(914,633901773896644841369205645522),(922,93091014622876103306788905),(925,14295834757),(926,13221658757),(934,202315508867120),(937,12147892357),(938,3468379745758382325815),(939,1040457421158686884),(940,1117016417277452433),(942,1153060605110067362),(943,117658348167263),(944,1720563079982800927),(945,1008928925903593630),(946,12987503176741796053024),(947,116561924391109),(948,792713258406576209),(949,188573157204038),(950,12101424440460393652241),(952,1116992775226073129),(954,860283745827127432),(958,140754200338601),(960,17613609726801645310645872814238875652),(968,1783486482448072748),(975,139104060448925),(981,1612356293946564646),(985,1720571877149884454),(989,240184851025839363657008463876),(993,13134536690778379984932),(995,12544240884268099321933),(997,12618036868861838114889),(998,136349105922089),(999,188022797295701),(1000,210013029818430),(1002,3416421),(1003,959376683940782227),(1004,3383639),(1005,16980582583),(1006,3383607),(1007,1071984270166614182),(1008,1589822349669498935),(1009,188022797295667),(1010,136904298799273),(1011,28412966877252668013076533),(1012,1531274456680013844),(1013,954842291477291049),(1014,3383679),(1015,2150190460839210870385628521054212),(1017,391859900583960607),(1018,30528956027998686493163593),(1019,17181409343),(1020,17249017952),(1021,1153060609405583580),(1022,1585320401322614801),(1023,105014904504479),(1025,1153056756819443887),(1026,117659959279749),(1027,9445872512795128102984),(1028,436899197338763296),(1029,4501469478079372591136),(1031,103366241173637),(1032,140754200109225),(1035,3416405),(1037,8707894651363880632489),(1038,29319919527919614859722784),(1039,59152795997940253360276976861945643044),(1040,74357498236005668642955430),(1041,633901773822817331019392655381),(1042,102266460979345),(1043,1720563081526624343),(1044,1153060609606779061),(1045,102266461036706),(1046,1139534412125585567),(1047,210563859578960),(1048,9445872513898734256301),(1049,16712007863),(1050,136349441753140),(1051,210013029621815),(1052,138548465008692),(1053,262470492037476332793191841836),(1054,17181909207),(1055,17181909175),(1057,945888952177100037259702812692),(1058,120960709206164),(1059,262468981064678267941168398340),(1060,77380587498732848208527522),(1061,981901280825409620),(1062,139100503318676),(1064,463918595878494246),(1065,3416373),(1066,136349240836228),(1068,12580931688989460824084),(1069,210474592166826171374978236436),(1071,30528992889958886600376340),(1072,29319845709414273399390228),(1073,139103321890992),(1074,127554691555464),(1075,9298185954823081623580),(1076,3383655),(1077,140750106321055),(1078,210013029883966),(1079,1819512527466643500),(1080,495447641426477104),(1081,1720563080452825150),(1082,15089819494550180372486),(1083,140754468339869),(1084,141303956029526),(1085,1212425),(1086,106389051217826614903808017),(1087,11342684293),(1088,1139514621787815964),(1089,8560320698775009566884),(1090,11363568181163262910484),(1091,1783483730447704105),(1092,3449161),(1093,29319919473868721810046984),(1094,36875705765386014138187814),(1095,1477234008990973960),(1096,1477234008990990404),(1098,9445872512250003554485),(1099,11363464596172743024676),(1100,1612345298225913897),(1101,74959230424134048279052317),(1102,1540284404713799750),(1103,136349979156614),(1104,9335097462319832735940),(1106,11437260579666835972134),(1107,4501442454832206561312),(1108,1062977070778040389),(1109,3514711),(1110,15643230826159879274527),(1111,12544222866021097578525),(1112,29319919496391666742583325),(1113,1540282755446382662),(1115,2695465),(1116,117112082899092),(1117,11342610565),(1118,1585320401456848913),(1120,3579060210201176481821),(1121,8412616116498780954676),(1123,860290895203180721),(1124,15975132595802635288584),(1125,1153060608130064552),(1126,792726454291169425),(1127,14610298737421724516418),(1129,3481969),(1131,3984933619668022067232),(1132,12101519022650443767878),(1133,255046175978743031858834210824),(1134,16712122464),(1135,1135017066924613713),(1136,8117414155483744444549),(1137,9335097462319832473764),(1138,1153024870243909791),(1139,12751183921),(1140,26297162157929036849233958),(1141,3579082729299630407712),(1142,1396146674501853222),(1143,8560320698775009263749),(1144,3579091736498750930976),(1145,1031445275242299525),(1147,554659404659050865896937603208),(1148,16913195038),(1149,1531305793096949842),(1151,1540298698834763846),(1152,118211795779732),(1153,138548129177641),(1154,210013231210558),(1155,1153018273174143135),(1156,33249260510085931162066982),(1159,1153025970359517329),(1160,15053020599039849799746),(1161,1657385142790520909),(1162,210014909030494),(1163,1139534415078768788),(1164,1044945627757707433),(1165,1121523316177813670),(1166,16711950551),(1167,136351925542928),(1168,2810153),(1169,423388948346871828),(1170,138549807693961),(1171,139100905914530),(1172,29319919527918514005606420),(1173,16577634437),(1175,1720435537305067551),(1176,1612345297018077222),(1177,76473007717346079250292900),(1178,136905708331209),(1180,12148162693),(1181,7674777890300112208007),(1182,3449189),(1183,16712007905),(1184,1153022121733275805),(1186,11437233557518980292615),(1187,210014908588079),(1188,1153060607928934601),(1190,1135017619163857030),(1191,195720251220004),(1192,1860043277731291177),(1193,93693817303195487094300710),(1194,139100503318692),(1195,117111478722729),(1196,1040435979809603750),(1197,14295728309),(1198,1720435537305329726),(1199,14295302277),(1200,210014103388219),(1201,981902380337037398),(1202,33249260523596730044178473),(1203,1013429776953188487),(1204,8412674679794329354372),(1205,138549069095007),(1206,2941239),(1207,14610298741271156064322),(1208,13614134027244725207072),(1209,8560226109437932347527),(1210,609136625549358428175966994566),(1211,119859250970779),(1212,1612345298226176073),(1213,117110606307506),(1214,3468402264857574285341),(1215,1153045214564835529),(1216,1153045213558153375),(1217,227055460081749),(1219,140754200355045),(1222,120960709206212),(1224,1031445275242807497),(1226,16912932894),(1227,1130524467044843668),(1228,17181311039),(1229,3579082729299630088221),(1230,120960574963845),(1231,792726454291046533),(1232,135803981824147),(1233,66498779337639292866560134),(1234,1139547607070425236),(1235,12986944728737324982289),(1236,17181909223),(1239,93091014604860055328464916),(1240,995347200534552596),(1241,93089354384378223936118804),(1243,1031441426750709908),(1244,9335178530960543547549),(1248,1121518367436087431),(1250,120960574890117),(1251,1616823056242982950),(1252,10625545285380646092828),(1253,13134536697925339783204),(1254,13208364209364596613161),(1255,127005875388591),(1257,89464237146016167670128648),(1258,9335097462319832539309),(1259,1204360),(1261,11474127041817504694280),(1264,93695551328666912121331753),(1266,138548264075318),(1267,140754200338633),(1269,76473302878739515617616004),(1270,1049464072335597765),(1272,31133566349611409837785129),(1273,250082023889224098342498541576),(1274,15100870713),(1275,1139534415213011140),(1276,1657381294231330864),(1277,227807264501303328064137478173),(1279,138553096519884),(1280,1135030815786934473),(1282,1585320401457348625),(1283,210014908694575),(1284,8302039248048468779060),(1285,194071184932912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1434d88810591 0x27419f85110a52 0x212204ec061018e 0xb4c0b7c2051362) (w 0x1b6434d888110ee 0x1d1a0d7c43b0fb6 0x22ba11ac73f096a 0x10ec1dd81af0a0e)) (q (w 0x17aa0d7c09d00c2 0x1b842ba84e10a8a 0x57c00f84b51292 0x1c1c3a2873f046a) (w 0x14dc19f85110a52 0x142c24842358776 0x15ec40b820705b6 0x1c4c30886090c1a))) (q (q (w 0x1c1c3a2801f09ce 0x1f6c11a83190776 0x5c4045809d035e 0x57c1be406180c2) (w 0x17ac270408b85e6 0xdd429b84b5013b 0x96c2a585490e4e 0x227429d87ee835f)) (q (w 0x9a44c086b6846b 0x1cb400f85750bde 0xd94455866b046a 0x18e431f82070bae) (w 0xeec0c588990c82 0x12d4382870b0e5e 0x1c9c05f80c50a6e 0xa7434c87210e62)))) (q (q (q (w 0x149429481af0546 0x2ec19f85110a2e 0x2fe030811102e2 0x1cc41e789510bf5) (w 0x225439787050e42 0x152c20185290a4a 0x11fc39340c58a22 0xcfc1dd80c513ce)) (q (w 0x10342ba872c818b 0x18e440b83cf0806 0x1cbc235870b0926 0x1cc4393818b13ce) (w 0xa7434c87050e42 0x149429480c50546 0xeec05f833f0a22 0x1fd205fc06102e2))) (q (q (w 0x62c42840c58776 0x6be38287310e42 0xa9c3ff4235853a 0x1cc2134c86305a6) (w 0x1cbc4618705035a 0x6ba0d6c335112a 0x152c20181ad08fe 0x14a429285110776)) (q (w 0x14942948235067e 0x5c41dd80bf067e 0x2164457406180c2 0x31c0e840bf818e) (w 0x1862af806082e3 0x136c0d6c50b10bd 0x6540b08588835f 0x57c17981ae832b))))) (q (q (q (q (w 0x111c15b8284835f 0x1f54269865883a3 0x1844304854f0af6 0xeec49183e70806) (w 0x18442bd8254846b 0x57c11a87cf050e 0xa1630483e6846b 0x205c28b88fb04b5)) (q (w 0x1ccc4148403053a 0x1324294874b07f6 0x157c28883bb0996 0x96e1dd843b050a) (w 0x195414285fb0c29 0xeec11883fb018e 0x9e2142c4c90996 0xa742af810b08fe))) (q (q (w 0x1aa414287330217 0x1d2c12d87a90ca2 0x157c19f85110a52 0x5ea030c0610df2) (w 0x1864502417b83da 0x20742cc87d90286 0xeec19180051166 0x1ac2002c43b0222)) (q (w 0x120a6c0c9029a 0xa5449180c10312 0xdec002c2310776 0x1074216814d0cba) (w 0x8c405f86ad0806 0x53603083bb02be 0x135c28087bb0371 0x15c42b7886f110e)))) (q (q (q (w 0x234c12880c90182 0x18340c485b10af6 0xa5415882b50c22 0x4441dd875507ce) (w 0x120f6c15f0462 0x32443a81110732 0x6c41e7425b8222 0x10b432e837b04b6)) (q (w 0x4441dd8403083a 0x1fcc21d80250e3a 0x4ba0d8c0610d5a 0x122424280310a86) (w 0x1544222828e850b 0xeec13287cf07d2 0x40d8428f85de 0x8c40e880050006))) (q (q (w 0x9438e843b0b0a 0x1972000c40300c2 0x10b420e800106f6 0x62414a400180c2) (w 0x94427481aa8007 0x10142bd88d30126 0x248c30886090c1a 0x8c400187cf052a)) (q (w 0x5342a740058776 0x10ec36587ff03d6 0xb4c43b86ff03a2 0x8c405f86ad0546) (w 0x1841dd827102be 0x205c3e3837e8127 0x153c30d86190806 0x75c0f5880908c2)))))) (q (q (q (q (q (w 0xabc096813f074e 0x21dc30582d30d1a 0x1b2c21d86ff0776 0x22c4356414d90d6) (w 0x21ac0a686cb0313 0x1ab20d5c43b0776 0xb2615181b18b0a 0x24c3a7843b0356)) (q (w 0x184012871d0222 0x6ae2e587368127 0x18437f80250126 0x1734132409388e2) (w 0x85415780530372 0xa8c43b82d30202 0x136c05f80bb0d5a 0x57c1dd823104e2))) (q (q (w 0x5340b886ac817f 0x45c143808a85b7 0xeec05f874f05b6 0x24c0d580250e3a) (w 0x18401286ff0222 0x8c40e8408b88e2 0x1ab406382348127 0x4b40f5879f017f)) (q (w 0x1bfc00f82d305b2 0x45c15180be822f 0x1b2c049874f088e 0x2fe3d6801f100e) (w 0x1cdc05f8823035d 0x22c3d6801f0b96 0x1c7437f83bb08e2 0x6c2045c061004a)))) (q (q (q (w 0x1c74138843b0002 0x21da000c061004a 0x161435682a306f2 0x22c21d86ff0002) (w 0x1604096400180c2 0x1ab443b82d3017f 0x1bfc43586cb1162 0xeec000874f0592)) (q (w 0x1e0c255843b08de 0x1843de808b0f6a 0x6ae06c83048003 0xb6415387ff1135) (w 0x6be14e86ff05a6 0x103437f81ab0d5a 0x439b81ab0d5a 0x603086ff0776))) (q (q (w 0x2124201809708b5 0xa8c43b82d3040a 0xeec0b883a10d5a 0x6ba0d8c43b0dfe) (w 0x6ac356840d0776 0x6c439b81ab8dfe 0xb62000c0610002 0x52205fc2d3017e)) (q (w 0xa84493812d0412 0x5ba05fc46f017e 0x218c09482d30176 0x1d3c0498737053a) (w 0x12ac3658447017e 0x1eb437f8783100e 0xe942018330817f 0x1a34424848b00ae))))) (q (q (q (q (w 0x17c410284df03ca 0x1bfc16982d911ca 0x1fa4204828e8293 0x1f743ec88d30c06) (w 0xffc2e085c70b92 0xa8c35680c7049e 0x8c43658149050e 0x7c3da83bb0126)) (q (w 0x14ba0a4c0250e3a 0x212426f81e50806 0xb4c16c8205025a 0x1704223898282df) (w 0x3c4117824f0d96 0x249c3568803018e 0xe940b782870546 0x16e4296868d00ae))) (q (q (w 0x1bfc1dd81490e9e 0x1c7400f87b508de 0x100c08f4149804a 0x81447288490d96) (w 0x4a416982a70176 0x52439b829d10c6 0x43d6801f017e 0x1bfc088808b0f6a)) (q (w 0x184012871d0f7a 0x15840f687ac8003 0x9438e82710596 0x13fa045c0610002) (w 0x96c46984e90736 0x24c3e789230c1a 0xeec13882310006 0x2fe012871d0b0a)))) (q (q (q (w 0x21d412d89110e99 0x8c400180930222 0x22a208fc3bb04e2 0x47c00283d109a6) (w 0x1824306881711a6 0x161413883bb0f9e 0x85405f84050222 0x11bc012871d059e)) (q (w 0x1ef43c187b50956 0x141578754800b 0x22c2c286ad0546 0xb2c012871d04e2) (w 0x18400085610f5a 0x22e275883a800b 0x24142ac82f90736 0x19b41e6845b0566))) (q (q (w 0x1f6445588170c32 0x13a41fa40bf8c12 0xacc2ac855709d6 0x20c0be803a823f) (w 0x4fc176868d0452 0x1ab412382ad079a 0x182440b83bb1162 0x22f4346403b8f9e)) (q (w 0xec201812f0106 0x1b406b87d90c32 0x1ab416786610f9e 0xeec07886cb1162) (w 0x1064482811e8077 0x5262fd86010fda 0x2fe1dd80bf07cd 0xdfc3158135023d))))))) (q (q (q (q (q (q (w 0x75c05f840b080a 0x1b2c01d82af025a 0x1eb437f83bb01e2 0x1c740af84710f06) (w 0xb243d6403b804a 0x35c14240bf8ac2 0x1ab433081358616 0x1b2c23784ab1162)) (q (w 0x2fc01d80f10f6a 0x4441dd80050e9e 0x15843d682cb0f7a 0x1603087830002) (w 0x100c206829b0d59 0x2fe1d386728077 0x5d41bb416f923e 0x1cc0f7876882eb))) (q (q (w 0x1864346825f08b6 0x248c3ec81410176 0x1ab41dd87cf055a 0xec37f812502ea) (w 0xaa2092c7ad08e2 0x266c3ba86ad03de 0xf3a0bac6cb058e 0x255405d81570292)) (q (w 0x4943658175109a 0x74c1dd82cf055e 0x1eb4238803b053a 0x2fc3468073004a) (w 0x11c40e9803b02de 0xa743c187ad004a 0xa7409a8376817f 0x1152092c4ab08de)))) (q (q (q (w 0x5dc272822d0406 0x134c469848709fe 0x23ac46b861f062a 0x2841d3814108b6) (w 0xdda0a4c21508de 0x52448f823d101e 0x15843d681250d5a 0xab2092c4ab053a)) (q (w 0x18dc11e891f027e 0x5244cd86ac8293 0x15843d681250d96 0x8bc11b87de824b) (w 0x1ab430886370bae 0xce44cd87cf09ca 0x4b43ff874f0d96 0x52637f83bb055e))) (q (q (w 0x52414e8125059d 0x27542b087ad0776 0x128a092c46f0956 0x21540ea832d0346) (w 0x34c09a8517047a 0x49420686ad0c6e 0x1ed423784ab13aa 0x1439b829d017e)) (q (w 0x1bfc01281110f06 0x15843d682cb0f7a 0x198a002c0610002 0x2fe1d083bb05e6) (w 0xeec04bc09709a1 0xb141fd874e824b 0xa5c1fc851d0a72 0x13a426988cf0a9a))))) (q (q (q (q (w 0x183446985a30a02 0xe843de86ff0c12 0x1ab408883bb07ce 0x1014205840302e2) (w 0x91209ac0610d96 0x122c097805705da 0x137c0f281e9123e 0xa5a0a4c2a30396)) (q (w 0x269c269868d044a 0x1f6446986190a02 0x8541d086ff0c1a 0x8540a4813507ce) (w 0x1ab415180250e3a 0x2fc3da846f02e2 0x49420187bd0222 0x15843d680050776))) (q (q (w 0x4d603080010596 0x91c3a787710ea9 0x214066812e8293 0x186429f89a70d1a) (w 0x137c365837f0a9a 0x4b416082bb03ae 0x4d416782af0292 0x494201840b080a)) (q (w 0x1ab415180bf0f6a 0x1bfc08883bb02e2 0x1eb416580250e3a 0x1840008561000a) (w 0x11c401d80c4817f 0x1c640bc88548077 0x1ab406c82a901a6 0x1ed414e8125081a)))) (q (q (q (w 0x1405f87370076 0x42b082cb0f5a 0x1222000c061004a 0x2192002c48513d6) (w 0x201dc6e300ea 0x27c2000c0610f82 0x53410a874f0ee2 0x2fe12387c110ee)) (q (w 0x174c2d6820709ed 0x1fdc4f040c582be 0x2232066c271018a 0x183c21d82af0a72) (w 0x24c365880705a6 0x9c43da82310dfe 0x9438e818b019a 0x2fc0c440cd8f82))) (q (q (w 0x45c3d640bf8776 0x9438e8111017e 0x21ac36584470f82 0x197a05fc0cd0e9e) (w 0x152428c848b0616 0xaec096828309be 0x2fc3da82d305b2 0x3343a787830dfe)) (q (w 0xadc2858908817f 0x27d436581d1088e 0x62c0d587ad100e 0x1cdc3e080250e3a) (w 0xb4a066c4e7017e 0x9e4069c177025a 0x1d3a08bc6ff12aa 0x2fc39b8117019a)))))) (q (q (q (q (q (w 0x18400087c1004a 0x62c118830e817f 0x1f04012871d0776 0x45e17e874e819b) (w 0x248c1e6887506c5 0xb3c2f98403042a 0x6341578503025e 0x14ec2a980d70106)) (q (w 0x19b433087b3024e 0x1f3c30688ab040e 0x1f04012871d09ce 0x17ec45786ad0c92) (w 0x22f434683bb0a1e 0x1d3c2878619022e 0x1eb408883bb019a 0x1fb43d940838ac2))) (q (q (w 0x65c1f340cd90d2 0x9438e83bb0316 0x17ec2b441178f82 0x176428780bb0d5a) (w 0x1cdc08b874f109a 0x15843d683bb0106 0x403080bf0596 0x17043ee82388107)) (q (w 0x8c4190824f003a 0x761dd818b04e2 0x8cc0c387ef0931 0x93c05882070a16) (w 0x183420884091366 0x248c321801b0c22 0x1eb44fa86610f9e 0x3c436584471162)))) (q (q (q (w 0xeec273801d0e9e 0x9438e80c70222 0x1ab414380010f82 0x20c14e87370546) (w 0x1cc04c401d80c2 0x50430d868d08b6 0x22bc365834d102e 0xb343d688b1081a)) (q (w 0x31c00e85610596 0x1e0c3568737124e 0xa8c03083bb0dfe 0x1ea00ec083053a) (w 0x1f9a03dc12300fa 0x4b4365874f088e 0x1f615786ff0ffe 0x1b4c176848d0f69))) (q (q (w 0x15c1d284030d9e 0x7940f5891f0a9e 0x1eb44fa807d0396 0xb6415784c10122) (w 0xcd424783bb05a6 0x9438e40838352 0x740008083004b 0x1d3a041c0610f82)) (q (w 0xb4c46382af09da 0xe143d6886313ea 0x2460d483bb09ce 0x1cdc04880510e39) (w 0x18400e80010106 0x15c1d2862e80a3 0x27d403e82d7123e 0x6a418c88c10f5a))))) (q (q (q (q (w 0xa7435680250e6e 0x14415082930546 0x1843e0801d0002 0x15841c287ac804b) (w 0x403083bb004a 0x127c2514001803a 0x3400985f6803b 0xc0c4504025802e)) (q (w 0x1860c1847880a3 0x1f64f085d1024d 0x20e2a3836b03e9 0x2382048c8b7111d) (w 0x149c047409981ae 0x2fe29585da811f 0x27c208bc2e1108d 0x2f4058412584e2))) (q (q (w 0x4d622088bc8163 0x3120a4c4c50e35 0x57c27b40c584e2 0x5be1388256829b) (w 0x21a0b8c94f103d 0x1fc29b40878222 0x151c28a83d906e2 0x157429985110842)) (q (w 0x5d613889e080ff 0x5320bbc29d057d 0x9c403e414d84e2 0x14fc20b857480fb) (w 0x21a42d6814c82f3 0x27604e8548829b 0x12520a5c38d0295 0xdbc1a4417d92da)))) (q (q (q (w 0x2440dc41878202 0x1c84063869a8123 0x1a7c06387268313 0x1cc406386a6831b) (w 0x1cbc06386a4832f 0x175c10382628347 0x174a0d5c6110c1a 0x112c23241af91a6)) (q (w 0x14fc0fa41b1882e 0x74e505846083a3 0x212a0ebc36105fd 0xb620f2c4170846) (w 0x19720f5c2d3063e 0x13e20f6c41b0852 0x14ec1a884d5073a 0xa24145886e83df))) (q (q (w 0xf0417888ce8407 0xe04104c3e70df6 0x2562114c7d90876 0x139415784a70a42) (w 0xfac41387d1062a 0x14b43ec87ed07ce 0x1860308826845f 0x8ce16f82e107c9)) (q (w 0x5160af81590289 0xa8c11ac56103d5 0x2d41188144846f 0x10a4081414584c2) (w 0xf041f342398836 0x32a122c443047b 0x32e08885670b16 0x140427f84d90f21)))))))) (q (q (q (q (q (q (q (w 0x4464678887073a 0x229212bc3c307cd 0x198212dc2b5030a 0x10cc16e426381be) (w 0x9ec39e866084f3 0x29a131c7ad04c6 0xa1c17d4095812a 0x1d3c3658235056e)) (q (w 0x37c42a801101de 0x29e21080bb01a2 0x21542b0830d0ce9 0x9ee48b83c904f6) (w 0x1d3c36582b70aed 0x9ec077827907ce 0x98c05389170772 0x89416b40a78842))) (q (q (w 0x3fc1db8775044b 0x43c4c88927011a 0x20142a58831122e 0x282429f83c702f2) (w 0x11a40a383d70206 0x29c36a856105ba 0x1eb413183e30842 0x12b424181be814f)) (q (w 0xf1c0bc85470cfa 0xf5c493865d0a7e 0x15842348235028e 0x1dc402484210dfe) (w 0x29e13180a70f5a 0x2f605e80c30ae1 0x29a0dfc3110cf9 0x2f410140a7894a)))) (q (q (q (w 0x40538792817b 0x8c439a40a7894a 0xb64105892684c7 0x1b9429b427985ae) (w 0x7240e582c684f7 0xa0e13880488393 0x8c431a81070e69 0x99c284817c820f)) (q (w 0x251405e417d91d2 0x10844ce81be850b 0x4c17283d8837f 0x37c06883d706be) (w 0x19d423481790a36 0x2520bcc4210aea 0x51a04ac35d00ba 0x51c0bc428f8842))) (q (q (w 0x23fc2ad41798842 0xf5c28d81be852f 0xba20dfc4210106 0x3a4172429b86be) (w 0xaa64e283e101de 0xadc2bb866710e5 0x36c21582a88577 0xafe41282d68553)) (q (w 0x892160c825120d 0x14142874225825a 0x141409b42c5922a 0x62c06641378902) (w 0x84e10986d4858f 0x43a162c7ed0589 0x36c0fb89b90a36 0x104a164c2a30856))))) (q (q (q (q (w 0x46412a42cd8b66 0xbdc44742db8236 0x7dc4dc42df80aa 0xb7c11442e38856) (w 0x131c3ec823305ef 0x13ec1a442f98fda 0x123423784c085f7 0xbb426981570916)) (q (w 0x15c3b685010372 0x166a17fc335043e 0x249a0a1c1430ade 0x2ac16c82d7041e) (w 0x822181c22b00e2 0x233400c4209862e 0x2c008814f02a2 0xd6c47b4019802a))) (q (q (w 0xc1625c8882829f 0x1aea187c00d05d1 0x15840bc431f81be 0x82610483ea82f3) (w 0x1e0a190c8251331 0xb2c09b43238a6e 0xb2e2af87830f7a 0x2f64d780bd0e69)) (q (w 0x1ef4198c43b026d 0xb2c19185370f5a 0x161c2df42cb897e 0xb2e0bc82ca8647) (w 0xe8426882db08c1 0x1f5411442db8876 0x100c268861b0c32 0x148c003801b1346)))) (q (q (q (w 0xb7c2b981ee8453 0x222446984e504ae 0x187c24e87d90fda 0xdec19786190c3a) (w 0x153420181ed09a2 0x21540bf803d03e2 0x1c743da87c10ede 0x148411f82290876)) (q (w 0x25ec326825f0a3a 0x1f043b78001106a 0x1eb414e82470f6a 0x1f5444482f6807b) (w 0x1dbc30d86190c3a 0x4f417e417f8f82 0x10ec1d0817f08c2 0x17b420c82f882ff))) (q (q (w 0x7c621d85c10b8e 0x18942eb825b0509 0x7c416d8735135e 0x1d3c3b881f18462) (w 0x1eb416486ad02fe 0x1cdc0af87c10ede 0xb2c261803d0f6a 0x47a01ec7830e3a)) (q (w 0x129401e411f90da 0x5fe03f803d8596 0xaea01ec1790079 0x143442f4179888e) (w 0x8a60af82f30de6 0xf3a11fc3c507e1 0x6143c0425f910a 0xf8418f83d8850b)))))) (q (q (q (q (q (w 0x82e10585ba8577 0xb261ab835b076d 0x14fc16489910105 0x20e3c983c7082e) (w 0xb26224841705b9 0xb2e39480010e55 0xb6e16481e70f41 0x1bfc0418225124d)) (q (w 0x152c150883f08d2 0x105c2b082db0002 0x437340838a7e 0x34a16dc6eb044b) (w 0x25fa069c955053a 0x79c3c942dd889a 0x79c2ca42df8842 0x39a16fc2df0002))) (q (q (w 0x43d042f7802e 0x258a17ec79305f3 0x19f4425800101f2 0x5c00682e505d2) (w 0x252416f814706be 0xb7e041856101ea 0x51c07880f908ad 0x20e041856108ca)) (q (w 0xc7e4b180011095 0xbe2197c0f905b5 0x34c46541e783ce 0x20c210832f0eba) (w 0xfdc3c640d38ac2 0x1fac3418057014e 0x29e00087770e1e 0x34c05381e70f0d)))) (q (q (q (w 0xcbc2b0875d0b72 0x116416f80830842 0x1dc080408381f2 0x82c0d240a781ce) (w 0xfc428f84a681a7 0x9243da41a58a56 0x1c7439b87bd0e9e 0x92628f848903cf)) (q (w 0x9241f8867f03cd 0x147c1f841e78982 0x1d02124c4890cfe 0x1fac394878d024a) (w 0x79a16fc78b0e1e 0x236a17cc0bb006a 0x1cdc063869702be 0x6340d1819705e6))) (q (q (w 0x92416f81e70312 0xbe408080530056 0xe2c06981a50982 0x342268467070e) (w 0x1d9c07b80ed014e 0x27d40418561011e 0x29e20b84270846 0x1e2c14c81570b85)) (q (w 0x8c414387eb13e6 0xb541b5836700ae 0x1c3c34187290e82 0x27d404187771096) (w 0x1194224814708d2 0x16b435540d38ac2 0x93c3da85c70532 0x1ab410f80c713e6))))) (q (q (q (q (w 0xd9c02b82870546 0x1a343c182d506d6 0x27d4118871d0cba 0x11240a38469107a) (w 0x1d3c069856108ca 0x6262b0883d0106 0x158441e80a70e6e 0x11a408183b1031b)) (q (w 0x15842328449028e 0x40c3ac81888207 0x20f423484650892 0x169a081c3cb0ac2) (w 0x11342d34189875a 0x65e2b0883d08ce 0x158441e8189014d 0x40c0cb81030796))) (q (q (w 0x1134071818c814f 0x29c2b0842103ca 0xd7c17289f68207 0x17944258013002e) (w 0xf5c1db41898762 0x51c224818901a6 0x29c081846908ca 0x113407140a78ac2)) (q (w 0x7ac102822d0b4e 0xa7410982a705a6 0x20f4053824710c6 0x267c04640a78ac2) (w 0xc0c13c87750762 0x21dc08082a1124e 0x1c416c82d70032 0x662b080a10456)))) (q (q (q (w 0x11a4210841705ed 0x21dc00c8177076e 0x2862b080a70446 0x11a41eb80ed01cd) (w 0x21dc0bb80a10846 0x28605385610446 0x1c64069c0ed10a9 0x2862b0883d0142)) (q (w 0x82c050899f1175 0x28605385610446 0x20f416a86ff124d 0x20f4050865d0ac2) (w 0x2c2050c5610592 0x1ec1018571077e 0x134c27e86530b26 0x139c0c781910a92))) (q (q (w 0x1f040c181a50f7a 0x139c27e40b18276 0x1d5c2a487bd09a6 0x38c0d7826a81c7) (w 0x1b2c35682310162 0x2d43c9874f0d1a 0x20f40418737055e 0x100c1bd801902ee)) (q (w 0x51c2108767084e 0xb4c079838b072a 0x29c04e82d9042a 0x1134233838706a6) (w 0x2ec14085610142 0x6c45d80351056 0x249c1ac82d905a6 0x158407680f7014e))))))) (q (q (q (q (q (q (w 0x82c0de40198142 0x1ac45d80350446 0x3b437f83590032 0x20f405380a101ee) (w 0x252432e40198ac2 0x20f400c82dd0592 0x58c23b40198ac2 0x1504149810c8143)) (q (w 0x72c0e7822c814f 0xb9c17483f08163 0x39e1d282fe81c7 0x1e52081c39f1225) (w 0x1a1a086c529067e 0xb6a0b1c4ff074a 0x16920c4c07f011e 0x77c48d418d8042))) (q (q (w 0x125a0cbc1cd02a2 0x1af20c8c191063a 0xcc437641a38016 0x1c0a0d2c93f0076) (w 0x62619886ed0312 0x1bfc0d284bb0bee 0x4400580150506 0x62c4e38898834b)) (q (w 0x12d425d85f50bc6 0x2c00a81890dc6 0x5442a82310022 0x68c0d280110016) (w 0x68e2af87028313 0x6260c486ff0a6e 0xee19a84bb0075 0x149c0d2c33f0e05)))) (q (q (q (w 0x22ac33787608397 0x72c2ea85d70dd6 0x2c00a85e302ea 0xfaa0e7c2b70022) (w 0x111c18c85f50ed6 0x20f429b86eb096e 0x73c01d85f70346 0x624008800b002a)) (q (w 0x4400a800b10aa 0x189c29481a48077 0x215400a80110016 0xec00880150016) (w 0x1b5414e82128077 0xee01d87030313 0x8920d1c3310c51 0x44368870302fe))) (q (q (w 0xf8c19a815502a2 0x18a20bfc6ff08e2 0x540bf81a58076 0x6920bfc0110016) (w 0x440058015032e 0x5442a817f0de2 0x8820bfc0110016 0x72c37f41978646)) (q (w 0x2c00a817f0c46 0x540d2417f8022 0x25820d2c0110016 0x149400e41cb8562) (w 0x54401d86f5095e 0x215200ec1cd02aa 0x2e00880150016 0x171a008c2470311))))) (q (q (q (q (w 0x2a00ac5c1029a 0x2e0bf86e3003a 0x119200ec2b700f9 0x1774192403b882a) (w 0x127410684f2829b 0x19bc3d941518946 0x5562e985d7040e 0x247422981310d65)) (q (w 0x38c005835d06b2 0x38e42a800b0a4e 0xb9430b867d063d 0xd541ac80e305d2) (w 0x185a0bfc00b06ba 0xd541ac80e3063e 0x189a0e6c00b06ba 0x77e13881cf8fb6))) (q (q (w 0x77c4d78231039d 0x18a444c8626839f 0x21a419f85250a52 0x120e7c1cf0b82) (w 0x185c0e78701096a 0xbac0e683dd0176 0x6a412382e905ca 0x2c1ae835506b2)) (q (w 0xd641ae802510aa 0x2462002c00b06aa 0x142f1865d0976 0xd7401282e705ca) (w 0x16005835506b2 0xb9430b864f063d 0xd641ae80e305d2 0x1432b800b06aa)))) (q (q (q (w 0x258c0008616800b 0xd741aa835901c6 0x19f432340258016 0x258c0a981a2839b) (w 0xd741aa835901c6 0x185c0e680050016 0xd541ac82e506ba 0x942fc800b05d2)) (q (w 0x12a401e86168347 0xcc4314852502a2 0x17e419a82e705d6 0x38c4b181a3004a) (w 0xd541ac817f0c8e 0x2154002800b06ba 0x9606f83dc800b 0x38e06780dd0c45))) (q (q (w 0x5fe033805d0c45 0xe645c803907b9 0x205c3ea87c30799 0x7360c588ec8347) (w 0x5f60c5831902f9 0x73e21c839711e1 0x69a01ac0351175 0x920d3c1c1009a)) (q (w 0x24c41f640258612 0x62c45681ab040e 0xc6422389f50e3e 0x6dc09c89cc8357) (w 0x3144f387b68273 0x1c7c0d582650f0a 0x31615b823113ea 0x81c455866b052d)))))) (q (q (q (q (q (w 0xc644bc84e70c7e 0x1f943be87850f6e 0x1b3404082b7018a 0x1e8c29287bf01de) (w 0x11643fc883d0a66 0x34430b83cb1072 0x1ce20d5c07f01be 0x12dc12e86cd018a)) (q (w 0xb944b4803901d2 0x1efc08087190686 0x145c29281ab07ba 0x1e8c3a8892b0a2a) (w 0x20f441f893f0a66 0x116403f87030ff2 0x1ce441e82cb0073 0x1b7439c40c58ac6))) (q (q (w 0x56e0ad81708357 0x1ce41e586dd0595 0x316062872c83bf 0x19ac29d815b0675) (w 0xad4158837b0206 0x8e43158649040e 0xb1c23588990572 0x62c21d872f03ea)) (q (w 0x1cac25a870b0602 0x14dc28885150e42 0x157c19f883f0356 0x1cb438287330e46) (w 0x19e4398873900fe 0x40e39381df0e52 0x1c9c08184a10e71 0xcc421887308207)))) (q (q (q (w 0xcc4398415b8206 0xf20efc10302a6 0x40c19a81df02b6 0x40e39c83e30596) (w 0x40e08181ab0e55 0x1bda0adc59f12dd 0x3120d5c5d70c76 0x6ac33440c58206)) (q (w 0x8fa081c5550cde 0xe9c43e41ab8a4e 0x12ac10684a283bf 0x13cc295832b08de) (w 0x1b403c41e789de 0x7ae1a9876280f3 0x7d621f839708b5 0x18620f9c1f30119))) (q (q (w 0x37c303420b819a 0xb607f802c841b 0x6ac4e080b305cd 0x3fe0f583108167) (w 0xf144ce80b31089 0x6ae214854c8167 0x7ae06880df06b1 0x84e14e856104d1)) (q (w 0x26920f2c42103c9 0x4408542218022 0x29e15e80a68023 0x8da085c27104b5) (w 0x9c44f94225884e 0x73e18b81ce846f 0x1bea0d1c2f30345 0x9c408342398466))))) (q (q (q (q (w 0x1ee09d807a820f 0x82209dc2710289 0x253c08f41458466 0x39e0d480e6823f) (w 0x17f2104c00d0009 0x6ca119c441056e 0x9d413241b392a6 0x12ac410423f84ee)) (q (w 0x225a124c52b08de 0xea00ac15f002a 0x1bf43db403b8896 0x774306877d040e) (w 0x139c1dd87c50e26 0x1e143d180390f2a 0x1c7c14f87bf1022 0x20f20eec4590ff2))) (q (q (w 0x77622c81dd0ff2 0x6da12dc4310f7d 0x9a60c587cb1242 0x1d4413489a90f7d) (w 0x119402b843301e2 0xec41b489030d1e 0x1e541dd81dd003e 0x3cc3d187850072)) (q (w 0x139c18c813884eb 0x20fc3df87510316 0x15c36987b7130e 0x51c481868f0806) (w 0x1e5413a89ff075a 0x7c50087850072 0xe5407987a303ba 0xa1c11889fa8273)))) (q (q (q (w 0xedc10885f10e72 0x1e8c0ee801f0e06 0x1abc1ab835b01e6 0x100c01d8795015e) (w 0xee09c844b08ca 0x494077894d0189 0xd143db87bf13ae 0x14dc4f3805b1206)) (q (w 0xee0ee803b0766 0xee01d80f10ea1 0x3cc3d1897d0e71 0x107c3ca84030866) (w 0x113c4ff84250d5e 0xec23484670896 0x279c067865a80b7 0x9a2057c0770c2e))) (q (q (w 0x2bc03187851206 0x77400f81a900a6 0x107c3ca83bb0866 0x119c225844f13fe) (w 0x3cc3d1803b08d2 0x145c49c80f10ea2 0x16c29985250f7e 0x2bc4eb82a4815f)) (q (w 0x16c29985171272 0x100c219897c80b7 0x1e8c3ca84250d5e 0x113c4ff841f01e6) (w 0xec23484670896 0xec10880c48077 0x1d5201dc05b0e06 0x20fc3668751056e))))))))) (q (q (q (q (q (q (q (q (w 0x77400f87a30102 0x20f401c87950076 0x216a00fc4590ff2 0x10544c8403b835a) (w 0x7c3e4405b878e 0x37406786168103 0x33e21887c8815f 0x25d41a9800704b1)) (q (w 0xe6209cc46f02a2 0x216c43a81b508ea 0x1f143c285e10742 0x1ebc21d83bb0ee6) (w 0x13fa0a8c7b70102 0x186432484611392 0x1f743ec8086835b 0x3042b7859b035a))) (q (q (w 0x10ec00180930192 0x244420682310776 0x21e1cc84e9080a 0x6b64d789830b81) (w 0x21e21d8231010e 0xeec00188750359 0x10ec4c141ad8462 0x3041d3814283bb)) (q (w 0x22bc266845d0192 0x17042fd8619135e 0xcd40d6808703ba 0x33c3db815f02a2) (w 0x24c3df87730f8a 0x2043d7843b0006 0xa0c118871f0776 0x10ec14a40038e72)))) (q (q (q (w 0x1ebc11882830316 0xc38f83bb0102 0x103443340038e72 0xe840da40878806) (w 0x24c49a87848127 0x1edc3df85250776 0x2043d787c90876 0xc04087af010e)) (q (w 0x19e40a581388007 0x149413083cb07c6 0x1f24001849b0952 0x62c3d940038f7e) (w 0x19b430682070e3e 0x10ec00187cf1156 0x1a3a001c0810f5e 0x1abc09a80d70722))) (q (q (w 0x1b343ec88b10c32 0x3c407589e50f9e 0x10ec00187510776 0x1b32043c0810f5e) (w 0x1abc20680f11336 0xeec062823b0c6e 0x21c04087af0f92 0xda001c0030ea2)) (q (w 0xe3e480030f8a 0x40201bc0eb13c9 0xc3ca87d7124a 0x206001879512ae) (w 0x21e10685231271 0x185a01bc0370ea1 0x24e072809f0e32 0x354291820d0c2d))))) (q (q (q (q (w 0x4dc3df84310cb6 0x1fe408087190876 0x24c3c287c904f6 0x20604080030f2a) (w 0x176033805d0c2d 0x24e07b80ed0c2d 0x21c04980810f45 0x16da040c0e10202)) (q (w 0x96c2f040878472 0x1104119888b09ce 0x1e143e4801f0f5e 0x1a3c46f8053027e) (w 0x2bc04f87530202 0x3dc04986cd0ea2 0x7c3d780f301f2 0x1e5400187a30f92))) (q (q (w 0x1fb408f40818102 0x27e30d86190faa 0x25ca057c0db0201 0x13c00240c1865a) (w 0x31606287368193 0x281a067c9d701f9 0x1af206ac83b0676 0x24a206bc1310ea6)) (q (w 0x103415780bb0ebe 0x1b0c09e80e10f0e 0x364350879701ae 0x35c008808081af) (w 0x243c2af808081af 0x2e206bc6eb01ae 0x16c40d940b9853a 0x258a06cc1850bae)))) (q (q (q (w 0x312072c4170846 0x80419d4137853a 0x15b448a41398fa2 0x8541c480148287) (w 0x3a4002414b824a 0xc3ca40e981de 0x141445341518f46 0x120c2c43b055a)) (q (w 0x6ce07681ad81ee 0x1eba0dac0eb0009 0x12c441941dd803e 0x80420087508403) (w 0xe00080028403 0x1d0c108c6dd0ea1 0xf43a8423b8006 0x80421882110e86))) (q (q (w 0x84611d87410cf2 0x19c002423b87de 0x96607c821080cf 0x96e000803d0219) (w 0x40438c80eb00cd 0x8a4284803a80cf 0x8a619f87a28077 0xb4106813f0db5)) (q (w 0x37c03381010d1e 0x5444ca8037087a 0x804108825b04b2 0x149411440378862) (w 0xde33c8259006e 0x1ebc00086dd0f2d 0x1e5c01e81dc80cf 0x19c3c4867904b2)))))) (q (q (q (q (q (w 0xdc11d84310402 0xbcc0af803a806f 0x19e21a823c8077 0x1e5a100c31b07d5) (w 0x149446e4211927e 0x10840df84688477 0x8f620c811e837f 0x267406880f705c9)) (q (w 0x9661e28845131a 0x15ec06c89450179 0x8c413080b50bae 0x17448140bd82be) (w 0x21ec07680910202 0x1e5401d85e10176 0x1e14005840304b2 0x31421887b702be))) (q (q (w 0x223a02ec6dd0102 0xec2f480bb10f6 0x57c3c285e10346 0x834049403b8f6e) (w 0x2461e280db0202 0x1abc09e809f08bd 0x25ac36682b70122 0x17401d879501e6)) (q (w 0xe84062815f0506 0x1e1438f80810f6e 0x2d436e86790862 0x8ec0a9803704c2) (w 0x1e1414181f08077 0x1edc33c80c502be 0x1c7c04087c50d5e 0x149419f84310f46)))) (q (q (q (w 0x54c01b8261016a 0x2f202ec03b0476 0xee404b40938506 0x85c016820d0806) (w 0xa0c21d81790d9a 0x36c06287850202 0x5443d180810cf2 0xdc292805d067e)) (q (w 0xb601d823b02a6 0x2634059899d01fd 0xee023862c806f 0xebc1d48967061d) (w 0x176006829a808f 0x2ac05481e90119 0x5c0098208811b 0x25e27485fc802f))) (q (q (w 0x5a009c01300b9 0x5a02ec41b0852 0x43bc409f875e 0x7c03f808f0eee) (w 0x157c0a8407f8fca 0x1eda047c8110cee 0xc4a054c8110abe 0xadc15c8183006a)) (q (w 0x25ac3668751034e 0x20403a80f301f2 0xb405487bf02a2 0x20442af808f0976) (w 0x14d201ac8110ff2 0xc1c25a83dd0a2a 0x2a61ab81d0811f 0x2a2055c95b0189))))) (q (q (q (q (w 0x139c11940a98836 0x135c0b484768167 0x36618382ba817b 0x3fe275894709fd) (w 0x3120a9c6370189 0x384062416984ba 0x37606e80c481c3 0x3120c0c2470301)) (q (w 0xa9c06241a38c26 0x74623e80c4834f 0x1aea0f4c2210189 0x91c00741f1848e) (w 0x5de0bb80c4801f 0x312094c1290189 0x91c0bd40118022 0x82610980c482f7))) (q (q (w 0x312106c2470625 0x38c06240818102 0x35e06b80c481c7 0x31205cc0b90189) (w 0x91c06c40c58d6a 0x1e4c016878c81b3 0x1e1c0bc86c08427 0x3e0078718842f)) (q (w 0x49a0b7c2b102dd 0x11a42198395105e 0x1e8a110c4e708ca 0x842119c7970106) (w 0x8943d1423b896e 0x1b0a123c6eb0d42 0x27a12cc6c10002 0x276c133409f8752)))) (q (q (q (w 0x97621d80cc84b7 0x147c06f817b0915 0x23ca134c3d907c2 0x1841f5427581be) (w 0x1863f687d90dd2 0x5a2062c0c50f25 0xadc15c41698a2e 0xc2ca42778882)) (q (w 0x205c12f42798e9e 0x5a4299425f90a6 0x8c410f825a82d3 0x158c3a181690316) (w 0x1c444fa86850466 0xa4015806b02fe 0xb43cd879700a6 0x183c3d140098012))) (q (q (w 0x173c429824f050e 0x1c44288818b04ce 0x1e6c375877d0a66 0x1e8a014c231005a) (w 0x86c388802b905a 0x1e6c37580290f32 0x8cc3a18563005a 0xac141402988b2)) (q (w 0x201405d80e30052 0x1bac11987430202 0x1164004800708b2 0x2600887a2800f) (w 0xa638889f50295 0x94c1788165022d 0x171449e819107a6 0x163c2c888690bfe))))))) (q (q (q (q (q (q (w 0x100c072837b00f6 0xa1c49381f90aea 0x1c40dd868505b2 0xbcc31180c713ae) (w 0x3c12385110d86 0xcfc112882d0f0e 0x1fc27387a30072 0x1e7400482310052)) (q (w 0xb43cd875b0dd6 0x1d0c2b18799000e 0x1e8422c82110466 0x29c15082c08013) (w 0xaac0db40298be2 0x174c42985ad049e 0x1b0c15b81750b9e 0x275c02980770052))) (q (q (w 0x3c11880c70c46 0x441128787048e 0x62c28b87a30072 0x158c3a189e70a66) (w 0xb43cd86eb0466 0x1e84004800708b2 0x1eaa003c9f50e22 0x3e2e98103040e)) (q (w 0x1164004823b000d 0x8a43d040078f42 0x4f43b285468013 0x21dc27c86a109a6) (w 0x19b410a88d30c42 0xe8409388710cd6 0x1444016879b09ce 0x1e5c3af88110ef2)))) (q (q (q (w 0x11b436182b7000e 0x14a43a186eb0abe 0x263d187a10012 0x69c10280b103a9) (w 0x2e409b80d705b2 0x2437581e90abe 0x5d2008c7a30f42 0xff4007c18b001e)) (q (w 0x24ac3a1828309ce 0x1e1c3d1833f0fb6 0x24388802d0f36 0x192a014c0110f42) (w 0x85414385a304be 0x1e8c2af82d705a6 0xae016879b09ce 0xac3bc887913cd))) (q (q (w 0x1e640038797081a 0x4406382830436 0x1e6c01480090e22 0x1de2015c7a1005a) (w 0xb644f3821513f2 0x234c127828710f2 0x5d42e785d310a6 0x86c3cc802b055e)) (q (w 0x1c3cb82310506 0x1c440088029018e 0x1e84016879b0012 0x1e8c3ed87a08053) (w 0xa601487430057 0xa435088770f45 0x194c02b88c880ef 0x1de414885a30d0a))))) (q (q (q (q (w 0x1e6415b89e70d86 0x1bac2738125001e 0xa435080070f2e 0xb43cd87110316) (w 0x85400482830f42 0x443d0887900ee 0x26da004c02b0e86 0x7ac080401181b6)) (q (w 0x1a7403c83490652 0x12ac199800b060e 0xf14183834f0692 0xa634e800b00f2) (w 0x1f22015c369085d 0x11c01580d9096a 0x2c34e83c70052 0x5b41b584e280ef))) (q (q (w 0x147c18383051036 0x2bc03b407b8052 0x1ec34e800b00f2 0x361c3800c80ef) (w 0xd2c1b583870025 0x147c18384b91036 0x1a740058079078e 0x144006407b8052)) (q (w 0x3628f834b03e2 0x1741b582690355 0x1461e3851b0026 0x13fa057c2690a99) (w 0x87c273843b12e2 0x1a3435681410163 0x2438e87ad0f7a 0x10ac20183c50173)))) (q (q (q (w 0x1d3a057c51b015e 0x60c0c582af04de 0x1454273825d12ba 0x140432487ed0a46) (w 0x1eb43de868d043e 0x2bc26980090e3a 0x12d425580510756 0xf141838077001a)) (q (w 0xa4023839500f2 0x1ec34e83c70016 0x100c21580b8801b 0x1440a9802a80a3) (w 0xe1c1a584ab072a 0xda404780130756 0x1ec00681d101c2 0xf1403c8029008e))) (q (q (w 0xc1c0058523078e 0x259c17d400d8d3a 0x2644183805b083e 0x9434e800500c6) (w 0xeac49d4029801a 0x11e255827c8057 0x18c25c804f0695 0x34012869d000a)) (q (w 0x1a74064404f860e 0x1f22028c00d004a 0xeac05c405b80ba 0x1441a584b500b6) (w 0x18c0238403072a 0x1a74002802901ee 0x340088991004a 0x16a008c04f060e)))))) (q (q (q (q (q (w 0xd3c1a484b50652 0x1a7400280630022 0x344c88025060e 0xf241e38012801b) (w 0x4e02f802a8023 0xa63ec87ed104d 0x1fb43ec843b104d 0x11e21d82c48057)) (q (w 0x64a027c4410565 0x2a400b40438086 0x2524210800d028e 0x88410940518ac2) (w 0x4003405b8ac2 0x134c15b805a8003 0x14fc0d8854704b2 0x42b08469013e))) (q (q (w 0x1fc17e400780a2 0xadc062807d0092 0x260423382590866 0x84c00381e50752) (w 0x419a856100a2 0x72416840078032 0x16e2b0828e80a3 0x2f40e585bd03dd)) (q (w 0x1f54324866b03f2 0x18e44348207124e 0x11c437e846b013a 0xdec1a98261016a) (w 0x271c4e6405f89ce 0x1df402489f50316 0x1444273805f0f16 0x84c3c7833f0632)))) (q (q (q (w 0x2417e87770dce 0x1c2b080190002 0x8d202dc05b0462 0x6400081e50016) (w 0xc84110405f80b6 0x2c2ba84dd076e 0x1fec26984690a22 0x6400081e5067e)) (q (w 0x1c10982fd0ac2 0xa4c00c800100b6 0x34404a407780be 0x5c0088825122e) (w 0x9d41eb83b703e6 0x249c03b81bf08d2 0x79402f82930546 0x16c00580190002))) (q (q (w 0x85a003c0070ac2 0x27d4104812901c2 0x64000818902ee 0x20c3a74001800e) (w 0x1c4039803c800f 0x16e0e280488023 0x20202fc0dd0201 0x17c0d18073826e)) (q (w 0x1de076800480bf 0x2407b800900be 0x1e6293869280bf 0x1d3a03dc0f701a5) (w 0x2ac062407f81f2 0x1cc040805f0006 0x1ce198874880bf 0x23e2040c87f0009))))) (q (q (q (q (w 0x20e00180090dba 0x12435780f70101 0xadc059807d027a 0xe8407680f90ea2) (w 0x110401687bf00be 0x2436e81dd0106 0xadc4b240818006 0xd43db87510092)) (q (w 0x2043c2867701f2 0x7741e580830882 0x2436e87bf09ce 0xda040c02d0006) (w 0x188403c845f0806 0x24bc00e866d0092 0x1e141d080f90ea2 0x139c00f81a500be))) (q (q (w 0x1b3409e896b0f7e 0x24435783c501e6 0x1b74040879503ba 0x743a8401f805a) (w 0x7c1c1804901f2 0x77407986cd12d6 0x17c29386dd0f7e 0xabc473401f805a)) (q (w 0xa0c03e8125002a 0x1b3200ac05f0092 0x8340c1827701d2 0x12ec03a8515004a) (w 0x10ec02f80150706 0xcc43c2800d0f6e 0x77401687bf0012 0x279200ac01f02a2)))) (q (q (q (w 0x543a880eb0e76 0xb43df83310f0a 0x77400f800902a2 0x10ec0aa8266802b) (w 0xde02f818b0462 0x21a4412864902c5 0xb4c4e682150526 0xdc3bd831905ae)) (q (w 0x694273800f055e 0x17c1418009005a 0xe400a855f0092 0x24cc1ec4037803e) (w 0x50402b888b05da 0x5ec3ff82bf0d16 0x183c49582a10526 0x10ec1d081790d92))) (q (q (w 0xdc3d3877f0d4e 0x17c0248283007a 0x7c004802d034a 0x43c28985110072) (w 0x542af833f0a2a 0xf63928546806f 0x14203cc8050621 0x1462a284e1044e)) (q (w 0xa4c49381810331 0x7ac02885490542 0x10a403c83dd01be 0x11b43be803d00ba) (w 0x7c01681a500be 0x1454288855f107e 0x1d12028c015067e 0x14401b873f00e6)))))))) (q (q (q (q (q (q (w 0xe400f8009005a 0xde00a855f107e 0xd2433d83950161 0x189c03183290026) (w 0x14601687491342 0x189c09e80ef0d71 0x1a6c4f689a100a2 0x20fc01c80090e8a)) (q (w 0x1240128537021e 0x2a418080171022 0xdc006803d0806 0x157c19f85110a2a) (w 0x117a028c015003e 0xd2433883950416 0x3bc19480130ebe 0x43c4d0800500c6))) (q (q (w 0x2a41808017004a 0x1454006803d0806 0x62c00f833f0a22 0xdc408804900a2) (w 0x14dc4f680150abe 0x144428a800d007a 0x542af8037067e 0x226404986408027)) (q (w 0x4c3d287a90d46 0x1454087803900be 0x2044024800d067e 0x14400a855f006e) (w 0x2341c781868027 0x77c34580110756 0x1a9c21d80930c4a 0x4c3dc87a70f62)))) (q (q (q (w 0x12400b840300a2 0x9418080a9007a 0x43c01b800d1022 0xe419f85110a2a) (w 0x7c004802d00be 0x1702009c0150abe 0x1242888107058e 0x279c01a833f0f16)) (q (w 0x17c21d83310eee 0x84c2af801f0012 0x4343a080010f12 0x4e0408013002a) (w 0x2200ac0f50009 0x122004c43b01f2 0x3dc44f40178382 0xb6136854c803f))) (q (q (w 0x98a01ac243014d 0x9c4007403784e2 0xe60ae813a801f 0x12201ec2e10271) (w 0x5ac0244051844e 0x1e6111804880e7 0x12203ec22b0091 0x12cc0244081895a)) (q (w 0x1c603880488107 0x12203ac0750091 0x66c024406b80d6 0x2460cf8048811f) (w 0x122049c19d0091 0x1bc024409582e6 0x2760de804880df 0x8b2024c1c30091))))) (q (q (q (q (w 0x6a4261409f8352 0x2a603a834a814f 0x5c4ac80730259 0x50408e80a480e7) (w 0x135c11f828c814b 0x26bc05285010216 0x214c3ee85830ca6 0x16ac2d485af0b62)) (q (w 0x1f0410f89d3046e 0xe8c02b82710462 0x19b431f814280af 0x564eb8014814b) (w 0x12055c093045d 0x79c1c5803b068e 0x14ac05f84ab08de 0x1ac080403b8656))) (q (q (w 0x11bc04a88ee815f 0xc3448040958102 0x75412080728163 0x5c02880790302) (w 0x12604180930092 0x5201dc0ed0075 0x55c00b401592be 0xf1401281b2802f)) (q (w 0x1ce0ed81e2804b 0x1da03cc07d059d 0xcac04180a90616 0xdb203bc2490122) (w 0x272022c04b008a 0xa8c167404b8302 0x13ac10c85a28127 0x22c21f8096813b)))) (q (q (q (w 0x7ec021408b8bfa 0x2d606881ac812f 0x10e06680430149 0x29402780bd012d) (w 0x1104273846b019a 0x1bc032404f8fda 0x126005804901f6 0x14f426b81fd0085)) (q (w 0x74c2fe86190c42 0x139c230880b09ea 0x600080068087 0x2c4a080510259) (w 0xf6c4ce80b4800f 0x1ea028c793078a 0x19600f810100d6 0x7636584410039))) (q (q (w 0x1ab2035c40300a1 0x1ea00fc40d003e 0x7c0978101004e 0x1ab43e482a30806) (w 0x7e3d6806b081a 0xadc013c0f30d95 0x3e43a784e7001e 0x6600c87c8801f)) (q (w 0x2cc021401f803e 0x4c00f40438882 0x1ae00581d4803f 0x4b2037c00b124d) (w 0x2c15440978016 0x2e00581ea814b 0x25a2058c0b100f5 0x17400580b1015e)))))) (q (q (q (w 0x1e4c02883c501ee 0xf40ad81668017 0x8c4129812303c2 0xf421f80d480a3) (w 0xef4028828b0512 0x205c3f683cf0a0a 0x186c30c857b0b26 0x118c17a82ef0c4a)) (q (w 0xf606383a110c2 0x1d3c01e813d004d 0x1ab43b787c1003e 0x3e423887830f5a) (w 0x123c0a6403d8016 0x16c02c84bd0afe 0x104029815702ca 0xa2407f81488083))) (q (q (w 0x272c129847b0a06 0x10dc346807d0082 0xf8c22d87fd03ea 0x18142bd82310ede) (w 0x234c20c85fb0fda 0xe8446c88170c36 0xf5430085ed111e 0x1ed417980c7003e)) (q (w 0x3e43a7803d0f06 0x2e3d686ad0016 0xadc09e87e108bd 0x9c407986cb0882) (w 0x1eb43c183a1003e 0x3d80fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980574433),(1,712789),(2,9798992004),(3,1153026520249507880),(4,12281716831),(5,626472621544328255011184615464),(6,15369674953),(7,1117010912000516137),(8,9335079439119793856599),(9,249),(10,14295687304),(11,1044926382142193701),(12,16644841687),(14,74959230451158392674623529),(15,1761373),(17,12101501001650904563717),(18,14430150857),(19,16644759582),(20,227056533880919),(21,227056533905495),(22,76473265985273360310304932),(26,139100771573907),(27,11363649245956488470569),(28,6287809437951800097018229366759442),(29,127008962699465),(30,74961665925835905315446813),(33,262474421895034891016197111839),(34,8265069196508092571783),(35,227056064143447),(36,614088083364315043229445038120),(37,564553856996624082707566469160),(39,4772921680107415349029737248479167654855507999),(43,614048788441491029049204875281),(47,52),(48,124830151204843860328382519),(50,136353871536168),(51,188022998655063),(52,7859249834636969386117),(53,12483674284),(55,16980091054),(56,9731907624),(57,202315508719661),(58,13490004008),(59,1040457422434017320),(60,104466222293032),(61,16644759684),(62,11879456808),(63,16644759606),(64,128108608659496),(65,128108608430120),(67,6936846556150166608815511344349188),(69,144295842370696156745078775175650589638688),(70,62871669594184056575164548),(71,127005338427432),(72,127004801294376),(73,139100973039773),(74,1040457422299242536),(75,12819292332),(76,990895282651799685),(78,1657377994085621801),(79,797232803100098601),(80,13134568224772871004165),(82,1139527817203277981),(83,1117020815994978345),(84,1044945627757707304),(85,15238051037009635106856),(94,13578406980197492211757),(96,8560329696077853892743),(101,3099179116718851145732),(103,963870386419728518),(115,7464738912279247193380491765293073),(133,1396146124611772457),(135,139102516822173),(136,8032745358954830512807285652668457),(137,2924853),(143,945893788138641909561826770975),(144,139102651064477),(147,210013633888318),(154,193520556302353),(162,881516675039932465394288762884),(164,32946955232168386186657838),(167,554663333667964613441755398280),(183,51509734935510604948797150121458548742),(184,7220787912409933663549492291813412),(188,47832514355231),(190,31133049917339089525686313),(194,436899747228794912),(198,2068969201561778894193766430818310),(202,17614340000011127101951973209923690502),(203,32038674262801896899411984),(215,3023159),(218,12282019972),(227,1806001728584532012),(228,105015575683230),(230,11437445227251558162473),(231,436896997912944672),(235,11953940570859454898180),(236,463924093772226592),(239,12986944728738600034321),(246,1139547059999383758),(251,8744783632612264747156),(255,210013029539887),(256,1540282755446284295),(257,14905446626656480772125),(279,15238051037014467002455),(283,30527590802285351592599560),(284,14648255077280830267396),(286,1052364489535012108292787044383),(290,22951977047),(299,188022797295635),(316,16643694646),(322,2150098843603716459575852614696964),(326,3910984495092619116572),(330,28412966863738570528931878),(345,210013029621791),(348,463926293265104934),(353,15200387363504195518484),(358,262471399174598936929398964252),(369,76473782489599975722557588),(382,139104865665236),(408,56631359103049),(412,4058720593214215479327),(413,262470492037476332793527459884),(441,125357748953229),(443,16644300932),(448,227054990254153),(524,3481957),(554,1071984270166769830),(572,1044962118283944007),(616,1585320401323089993),(691,1751936540138848260),(693,15384953880132746117139),(695,1787965337157812228),(696,1823994134176776196),(699,1544786353395793975),(700,486428896494166033),(701,3547445),(702,227055460081726),(715,3547423),(720,262474118076930293647676858374),(722,252559716987521837668862312452),(726,3481897),(728,3547433),(730,14942340130748496445506),(731,1783483730447679532),(747,3547447),(758,3481929),(784,3514721),(816,16644497540),(818,1116992766971650089),(884,15237433991081576816678),(922,93091014622876103306788905),(944,1720563079982800927),(998,136349105922089),(1000,210013029818430),(1002,3416421),(1004,3383639),(1006,3383607),(1008,1589822349669498935),(1009,188022797295667),(1014,3383679),(1026,117659959279749),(1035,3416405),(1051,210013029621815),(1053,262470492037476332793191841836),(1057,945888952177100037259702812692),(1066,136349240836228),(1079,1819512527466643500),(1080,495447641426477104),(1081,1720563080452825150),(1092,3449161),(1095,1477234008990973960),(1096,1477234008990990404),(1099,11363464596172743024676),(1109,3514711),(1129,3481969),(1137,9335097462319832473764),(1144,3579091736498750930976),(1167,136351925542928),(1175,1720435537305067551),(1211,119859250970779),(1227,1130524467044843668),(1239,93091014604860055328464916),(1244,9335178530960543547549),(1250,120960574890117),(1255,127005875388591),(1259,1204360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x10608581af0139 0x1f24356803d0015 0x9601287928017 0x1ef4273892f00fd) (w 0x1fb407986cb00ee 0x24bc027403d8c32 0x210a027c7ed09ce 0x2a43a782ed056e)) (q (w 0x1ef419580830092 0x234c01e87b5009e 0x188440b87d50fda 0x117c30d86190c3e) (w 0x110401287c1003e 0x1ea01ec0f30d96 0x1f40568101005e 0x1d41ca83a70d1a))) (q (q (w 0x4f401280c7007a 0x1eb435680f30d96 0x743a7402f8016 0xbc3de80f901e6) (w 0x1104013401d8f5a 0x8c413889ae804f 0x171c3f6823c807b 0x1d3c15b803d0b82)) (q (w 0x9c07986cb01f2 0x1dbc01d87b502be 0x1eb40178025018e 0x64005801d0d5a) (w 0x3c00ec0650017 0x1f8422d400f8f7a 0x9e415b844104e2 0x4843e440258742)))) (q (q (q (w 0x94365400b8016 0x7c005879301e6 0x6400e87ad0f06 0x1f54337811e8017) (w 0x7e13285cf0bae 0x9c15b87b502be 0x1eb4007876f0076 0x1d3c118801d0cca)) (q (w 0x3cc365800b01f2 0x1ba2005c0130032 0x93c12683c3031a 0x1f8c1f3874f09d6) (w 0x15ec3ec80ab0052 0x118418d86250c32 0xcc421d87bd11e2 0xe8400587a10ede))) (q (q (w 0x1bc167400f8f06 0x8bc13981a1123e 0x15bc3a780e70b6e 0x5bc3da802102b2) (w 0x93c12683c3055e 0xf9c43984eb0e6a 0xa444488d30fc6 0x16c42bd87d90fda)) (q (w 0x186430e861f0bae 0x23c4230831b0c4a 0x1dbc198843b0f7a 0x2c3d087c90f82) (w 0x3e00787830742 0x24403580350009 0x11bc22a88e3011e 0x512002c081012a))))) (q (q (q (q (w 0x55c00287b502ca 0x2c17e87a10f82 0x6604a8376800b 0x1400c81710f69) (w 0xac43b086cb003b 0x1394275874f0a12 0x2ac12283e710e6 0x1f543ec87ed0052)) (q (w 0x118418a861b0c32 0xcc421d87bd11e2 0x73c1d082fd0ede 0x1f243c1800b0f42) (w 0x8e400d8660804b 0x3c436582b30222 0x1e0c3e0876f048a 0x9e46987ed0fb2))) (q (q (w 0x2423086190c3e 0x73c00780250cca 0x1e0c1d0800b0f42 0x20403082c28013) (w 0x140b8400f8462 0x20dc27284eb0a12 0xa420c824507ce 0x17042e387d90fda)) (q (w 0x1dbc00787b5049e 0xc5411883310f7a 0x1e0c00587a1062e 0x3e00c82fc800b) (w 0x1e8419887bd0f92 0x44c44b40198016 0x16942d081650142 0x20dc27581490a12)))) (q (q (q (w 0x1ba412283e704ae 0x963ec87ed0052 0xad415885a10529 0x51406585770786) (w 0x134401081610232 0x170430c862b049a 0x1400c87b5004a 0x1f043b783170636)) (q (w 0xcc43e4843b0006 0x8c43c1800b0f42 0x93401f8194800b 0x99c00c87b5067a) (w 0x15ec2f682b50562 0x184430685770bae 0x1f04118800507d6 0x1e84198843b0742))) (q (q (w 0x1d3a002c7830016 0x16002802181e2 0xa8c21580990cc1 0x4fc3a786ad0d1a) (w 0x143658179027a 0x2c3d087c905fa 0x5840b28086800b 0x94c0898170804b)) (q (w 0x20dc2758509004a 0x1fb4014824507ce 0x422012c2310fb2 0xf0c2b5811507e6) (w 0x71c437858d0ae2 0xad40ff8870805f 0x19b441b802f09d6 0x5940a286091156)))))) (q (q (q (q (q (w 0x18ac12984d102c2 0x1ed401285c10c32 0xe843e0876f0032 0xc5c11881310876) (w 0x9600587a10636 0x1ab2007c00b001d 0x140408c82150126 0x1f54310864b09a2)) (q (w 0x142415781710c66 0x21cc41b84eb0292 0x1fb4014824507ce 0xbe1d0876f0fb2) (w 0x4bc4dc8373132d 0x46435682a303ee 0xbc30c84d10806 0x2ec125800f0f6a))) (q (q (w 0x1421d8317004a 0x1f2417e83310f7a 0x163c1800b0f42 0x65a007c0190f05) (w 0x13e428084eb0146 0xb8a00cc16108e6 0x4644cb86ad0546 0xbb400c82530176)) (q (w 0x3c3da833d1122 0x19b426888370806 0x15ec2f688d30c32 0x184430687d91156) (w 0x1f04118800507d6 0x1e8421d87830742 0x1f2400582fd0012 0xd6c02240058042)))) (q (q (q (w 0x9fc05b897710aa 0x4ac04c807d00f2 0x1a3406d82a30856 0x1b2c09e813f0d5a) (w 0x1f2417e8459000a 0xa12002c0090016 0x1fb43748257106e 0x5640ae82c30fb2)) (q (w 0xcea007c43b0462 0x6e4447821d06c2 0x1344088823900aa 0x18841328245106e) (w 0x1fb42d685ed11a6 0x171c2e487dd0fb2 0xc5c00782550b82 0x95200cc43b0462))) (q (q (w 0xfac308857b001e 0xdda007c43b0032 0x46435682a30132 0x39c268868d0806) (w 0x16a42f386190c92 0x8e402a80228033 0x171c2f688d30222 0x95c41b816f112e)) (q (w 0x1f643f68265048a 0xc5c18d80190fba 0x8e007843b0462 0x29c01b80610b81) (w 0x9c401140258f6a 0x1f0400587a10f92 0x1f6400c40238ede 0x3c21d802307d6))))) (q (q (q (q (w 0x1e843e4878304e2 0x943b787c10016 0x8c40be87bd0876 0x1e0c00587a104e2) (w 0x3e01080050012 0x1d3a00cc27102f1 0x10ac04c80190cc2 0x4fc356868d0546)) (q (w 0x1400786cb027a 0x1f2417e87a10012 0x37c1bb40058016 0x41416640098202) (w 0x165c1e081331076 0x192419c80bd031e 0xae4337839f0c56 0x10c0ec804709ce))) (q (q (w 0x1dbc3de846b024e 0xadc0c280030f82 0xe5406080ce801f 0x186409a84610d1a) (w 0x1ed400780830afa 0x9843d0843b001a 0x1d400486cb056e 0xfb2010c7c905fa)) (q (w 0x1f442ac818308f2 0x1f743ec87ed04d6 0x24400b82528047 0x40440288550176) (w 0x20c01185c113ae 0x8c413087a10876 0x1d400486cb056e 0x2c3e482fd000a)))) (q (q (q (w 0xee408786ac802f 0x1f240078339027a 0x1ed400b87bd09ce 0x1b2c3d0843b001a) (w 0xbf400280750012 0x1d3a007c00b0f92 0x8e03a8017802a 0x1403a800f002d)) (q (w 0x3e00587c905fa 0x23200bc9c506ed 0x1a34012c0690136 0x117c0ef8327072a) (w 0x5c20181ed0852 0x8da017c0a50d5a 0x1e8402980110f9a 0x463da800b05fa))) (q (q (w 0xc9c34683ab0049 0xbc0f684290282 0x1b2c05286ad002e 0x1ef4008843b056e) (w 0x1f7431081cd04ca 0x9c401b85c10b92 0x343da87a10462 0x2c3e482fd000a)) (q (w 0x18c0da400f801e 0x1f2417e801500da 0x3c3a780118016 0x1b41bb4005800a) (w 0x75c2bc40098012 0x159c01685df09a6 0x3e00d8031061a 0x234c15880730519))))))) (q (q (q (q (q (w 0xa3200ac60d0aee 0xa1401c82510186 0x234c158825700e6 0x175c2bd87d90dd2) (w 0x189430c861f0fc2 0x186200bc2310876 0x101c23085b50702 0x10ec08d8203081e)) (q (w 0x3c346401b8742 0x100c3c9876f0132 0x15c346400f8f6a 0x4bc3c18099001e) (w 0x14143879301b6 0xad4045400f8806 0x6c08d840f080e 0xe8421d82890516))) (q (q (w 0xcc4cb82e2804b 0x53a016c12f012a 0x9fc0358977041e 0x1c403e8079010a) (w 0x1a3430c8134805f 0x1b2c15b802f0afa 0x4bc095802d06ee 0x100c01286ad01b6)) (q (w 0x1414387c10ede 0xc3c9843b08b2 0x2c3d083310f7a 0xc5400e402f8f06) (w 0xfac15a84e50a12 0x15f4015806707ce 0x1ef400187930ede 0x20dc3c183810662)))) (q (q (q (w 0x1fb43b086cb0876 0x1f543ec800b0f42 0xbc26886190c36 0x1f2400587a10f06) (w 0x36c0168660803b 0x1c169402b85fa 0x46c356802b0aca 0x186426884610806)) (q (w 0xe8419887bd0156 0x10ec22c8783050e 0x1400e874f0f42 0x3c1bb40078016) (w 0x10ec00a82570402 0x1f2402083a104e2 0x1dbc3e080250d5a 0x1400380190d96))) (q (q (w 0x2c3d087830006 0xc00b84d08007 0x1e8400287c10ede 0x1041d082710016) (w 0x1862001c783000e 0x6c23084eb0052 0x3e1d0843b0236 0xb3c29189cf013d)) (q (w 0x224019809707be 0x36c09786610132 0x1dbc201800f0d5a 0x1c00282870f82) (w 0xcc43de80030e9e 0x1e843e482fd0f06 0xe04013400f8016 0x3c26886190c3e))))) (q (q (q (w 0x2c3d080070876 0xe001874f0f06 0x1e005843b0f41 0x1f2417e80090005) (w 0x8c17e40098016 0x3e001800b0f92 0x1b2c346813f0041 0x3c001800b0012)) (q (w 0x724026804a802b 0x20144eb82cf01fa 0x3c130801500fa 0x24002828700ea) (w 0x2c3e482fd001a 0x4400140058006 0x8c415b801e801f 0x57c007874f0cca))) (q (w 0x1b2c003876f000a 0xbf400687b50012 0xe001800b0f92 0xc3d680010f91) (w 0x5f0026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h52 h56 h58 h59 h60 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),Z2325,Z3712⟩,⟨(R Z270 u5 5),(R u85 Z1488 85),Z2583,Z3906⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1749,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z4013 u62 62)⟩,⟨Z934,(R u37 Z1971 37),Z3372,Z4109⟩⟩,⟨⟨(R u1 Z43 1),(R Z1203 u32 32),Z2367,Z3762⟩,⟨Z353,(R u96 Z1541 96),Z2643,Z3951⟩,⟨Z696,Z1785,(R u121 Z2943 121),Z4034⟩,⟨Z980,(R u56 Z2028 56),Z3500,(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),(R u63 Z2392 63),Z3792⟩,⟨Z469,(R u96 Z1585 96),(R Z2698 u120 120),Z3970⟩,⟨Z792,Z1854,(R u121 Z3138 121),Z4054⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),Z3563,(R Z4156 u60 60)⟩⟩,⟨⟨(R u76 Z175 76),Z1341,(R (R Z2460 u44 44) u64 64),Z3868⟩,⟨(R u76 Z501 76),(R u37 (R u1 Z1677 1) 37),(R Z2802 u120 120),Z3993⟩,⟨Z901,(R u37 Z1910 37),(R u96 Z3306 96),Z4086⟩,⟨(R u21 Z1082 21),(R (R Z2169 u108 108) u122 122),Z3635,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2336,Z3718⟩,⟨Z290,Z1506,(R Z2591 u122 122),Z3910⟩,⟨(R Z642 u5 5),Z1753,(R u57 Z2926 57),Z4020⟩,⟨Z944,(R u101 Z1986 101),Z3410,Z4115⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1222 96),Z2372,Z3774⟩,⟨(R Z401 u80 80),Z1545,Z2675,Z3955⟩,⟨Z716,Z1798,(R u121 Z3029 121),Z4039⟩,⟨Z989,Z2042,Z3508,Z4135⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2409,Z3826⟩,⟨Z479,(R u96 Z1636 96),(R u37 (R u21 Z2719 21) 37),Z3974⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1866 u108 108),(R Z3206 u122 122),Z4058⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3569,(R (R Z4165 u60 60) u62 62)⟩⟩,⟨⟨Z180,(R (R Z1366 u11 11) u59 59),(R (R Z2487 u80 80) u108 108),Z3883⟩,⟨(R u76 (R u75 Z539 75) 76),(R u101 (R u65 Z1703 65) 101),(R u63 (R u56 Z2814 56) 63),Z3997⟩,⟨Z920,(R u101 Z1933 101),Z3318,Z4090⟩,⟨(R u85 Z1105 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3653,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),Z2347,Z3724⟩,⟨Z308,(R u96 Z1529 96),(R (R Z2615 u52 52) u59 59),Z3940⟩,⟨(R Z669 u69 69),Z1761,(R u121 Z2935 121),Z4024⟩,⟨Z956,(R u101 Z1999 101),Z3454,Z4119⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2380,Z3780⟩,⟨(R Z429 u11 11),(R u63 Z1566 63),Z2682,Z3961⟩,⟨Z724,Z1813,(R (R Z3100 u92 92) u122 122),Z4043⟩,⟨Z995,Z2052,Z3515,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R Z1312 u58 58),(R Z2431 u127 127),Z3830⟩,⟨(R u76 Z489 76),(R u96 (R Z1654 u92 92) 96),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u63 Z3231 63),(R Z4063 u62 62)⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3575,(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1396,Z2541,Z3896⟩,⟨(R u76 (R u75 Z544 75) 76),Z1724,(R (R Z2854 u120 120) u127 127),Z4002⟩,⟨Z924,(R u101 Z1937 101),Z3325,(R Z4098 u60 60)⟩,⟨(R u85 Z1109 85),(R Z2217 u108 108),Z3665,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z1189 56),Z2359,Z3758⟩,⟨Z334,(R u96 Z1537 96),(R Z2620 u59 59),Z3944⟩,⟨Z684,Z1773,(R u121 Z2939 121),Z4028⟩,⟨Z968,(R u56 Z2017 56),Z3470,Z4125⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2387,Z3786⟩,⟨(R u65 Z449 65),(R u63 Z1573 63),Z2689,Z3965⟩,⟨(R Z774 u80 80),(R (R Z1839 u44 44) u52 52),Z3105,(R Z4048 u62 62)⟩,⟨(R Z1015 u52 52),Z2064,Z3522,Z4148⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1336 u92 92) u122 122),Z2435,Z3841⟩,⟨(R u76 Z497 76),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u56 Z2769 56),Z3986⟩,⟨Z894,(R u101 Z1894 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4082⟩,⟨(R u21 Z1077 21),(R (R Z2164 u108 108) u122 122),Z3602,(R u21 Z1077 21)⟩⟩,⟨⟨Z258,(R u21 Z1456 21),(R (R Z2565 u52 52) u58 58),Z3901⟩,⟨(R u76 (R u75 Z548 75) 76),Z1729,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4007⟩,⟨Z929,(R u101 Z1941 101),Z3337,Z4104⟩,⟨Z1129,(R u101 Z2311 101),Z3680,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),Z2329,Z3713⟩,⟨Z284,(R u85 Z1490 85),Z2586,Z3907⟩,⟨Z619,Z1750,(R u57 Z2923 57),(R Z4014 u62 62)⟩,⟨Z936,(R u37 Z1974 37),Z3397,(R Z4111 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1213 96),Z2369,Z3763⟩,⟨Z370,(R u96 Z1542 96),Z2644,Z3952⟩,⟨Z697,Z1788,(R u121 Z2944 121),Z4036⟩,⟨Z981,Z2029,Z3501,(R Z4131 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),(R u63 Z2394 63),Z3810⟩,⟨Z476,(R u96 Z1587 96),(R Z2699 u120 120),Z3971⟩,⟨(R (R Z798 u12 12) u32 32),Z1860,Z3198,Z4055⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),Z3564,(R Z4157 u60 60)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1363 u59 59),(R (R Z2461 u44 44) u64 64),Z3875⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R Z2803 u120 120),Z3994⟩,⟨Z902,(R u37 Z1911 37),(R u96 Z3309 96),Z4087⟩,⟨(R u21 Z1085 21),Z2170,Z3642,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),Z2340,Z3719⟩,⟨(R Z296 u69 69),Z1517,(R Z2592 u122 122),Z3911⟩,⟨Z647,Z1754,(R u57 Z2927 57),Z4021⟩,⟨Z945,(R u101 Z1987 101),Z3412,Z4116⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1225 96),Z2374,Z3775⟩,⟨(R Z404 u80 80),Z1546,Z2676,Z3956⟩,⟨(R Z720 u80 80),Z1799,(R u121 Z3039 121),Z4040⟩,⟨Z990,Z2044,Z3509,Z4136⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1302,Z2412,Z3827⟩,⟨(R Z481 u12 12),(R u96 Z1641 96),(R u37 (R u21 Z2720 21) 37),(R Z3978 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),(R Z3207 u122 122),Z4059⟩,⟨(R u85 Z1062 85),Z2117,Z3570,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1367 u11 11) u59 59),(R u57 Z2490 57),Z3884⟩,⟨(R u76 (R u75 Z541 75) 76),(R u101 (R u65 Z1704 65) 101),(R u63 (R u56 Z2815 56) 63),Z3998⟩,⟨Z921,(R u101 Z1934 101),Z3319,Z4092⟩,⟨(R u85 Z1106 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3654,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,(R Z2354 u62 62),Z3733⟩,⟨Z331,(R u96 Z1530 96),(R (R Z2616 u52 52) u59 59),Z3941⟩,⟨(R Z670 u69 69),Z1763,(R u121 Z2936 121),Z4025⟩,⟨Z957,Z2009,Z3458,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2382,Z3782⟩,⟨(R u75 (R u65 Z434 65) 75),(R u63 Z1569 63),Z2683,Z3962⟩,⟨(R Z747 u11 11),Z1817,(R (R (R Z3101 u92 92) u108 108) u122 122),Z4044⟩,⟨(R Z1011 u52 52),Z2055,Z3517,Z4143⟩⟩,⟨⟨Z141,(R Z1313 u58 58),(R Z2432 u127 127),Z3832⟩,⟨Z491,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2753,Z3983⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4079⟩,⟨(R u85 Z1069 85),(R Z2142 u58 58),Z3577,(R u85 Z1069 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1447,Z2560,Z3897⟩,⟨(R u76 (R u75 Z545 75) 76),Z1726,(R (R Z2856 u120 120) u127 127),Z4003⟩,⟨Z925,(R u101 Z1938 101),Z3327,(R Z4099 u62 62)⟩,⟨(R u85 Z1110 85),(R u37 Z2285 37),Z3666,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z35,Z1194,Z2361,Z3759⟩,⟨Z335,(R u96 Z1538 96),Z2630,Z3945⟩,⟨Z687,Z1774,(R u121 Z2940 121),Z4029⟩,⟨Z969,(R u56 Z2019 56),Z3471,Z4126⟩⟩,⟨⟨Z87,(R u121 Z1265 121),(R u63 Z2388 63),Z3787⟩,⟨Z459,(R u96 Z1580 96),Z2693,Z3967⟩,⟨Z779,(R (R Z1842 u44 44) u52 52),(R u63 (R u57 Z3117 57) 63),Z4051⟩,⟨Z1034,(R u57 Z2067 57),Z3524,Z4149⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1337 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3854⟩,⟨(R u76 Z498 76),Z1659,(R Z2778 u62 62),Z3990⟩,⟨Z896,(R u101 Z1895 101),(R u63 (R Z3237 u59 59) 63),Z4083⟩,⟨(R u21 Z1078 21),(R (R Z2166 u108 108) u122 122),Z3613,(R u21 Z1078 21)⟩⟩,⟨⟨Z261,(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3902⟩,⟨(R u75 Z554 75),Z1732,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4008⟩,⟨Z930,Z1958,Z3339,Z4105⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3707,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),Z2330,Z3715⟩,⟨Z287,Z1496,(R Z2588 u122 122),Z3908⟩,⟨Z621,Z1751,(R u57 Z2924 57),Z4017⟩,⟨Z941,Z1983,Z3403,(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1216 96),Z2370,Z3764⟩,⟨Z379,Z1543,Z2645,Z3953⟩,⟨Z703,Z1791,(R u121 Z3027 121),Z4037⟩,⟨Z983,(R u56 Z2030 56),Z3505,Z4133⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1282,(R u63 Z2399 63),Z3816⟩,⟨Z477,Z1596,(R u37 (R u21 Z2710 21) 37),Z3972⟩,⟨Z830,Z1863,Z3204,Z4056⟩,⟨(R Z1041 u92 92),(R u121 Z2093 121),Z3566,(R Z4158 u62 62)⟩⟩,⟨⟨Z177,(R (R Z1364 u11 11) u59 59),(R (R Z2484 u80 80) u108 108),Z3880⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2806,Z3995⟩,⟨Z903,(R u37 Z1913 37),(R (R Z3311 u120 120) u127 127),Z4088⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3651,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),Z2342,Z3721⟩,⟨(R Z298 u69 69),(R (R Z1524 u32 32) u62 62),(R Z2593 u122 122),(R Z3915 u60 60)⟩,⟨Z656,Z1758,(R u57 Z2928 57),Z4022⟩,⟨Z946,(R u101 Z1996 101),Z3446,Z4117⟩⟩,⟨⟨(R u65 Z65 65),(R Z1231 u120 120),Z2375,Z3776⟩,⟨(R Z405 u80 80),Z1551,Z2677,(R Z3958 u60 60)⟩,⟨(R Z721 u80 80),Z1801,(R u121 Z3040 121),Z4041⟩,⟨Z992,Z2046,Z3512,(R Z4138 u60 60)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1310 u58 58),Z2413,Z3828⟩,⟨(R u76 Z486 76),(R u96 Z1647 96),(R u101 (R u85 Z2736 85) 101),(R Z3979 u62 62)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),(R Z3209 u122 122),Z4060⟩,⟨(R u85 Z1065 85),(R (R Z2138 u44 44) u58 58),Z3572,(R u85 Z1065 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u75 Z1386 75),Z2511,Z3885⟩,⟨(R u76 (R u75 Z542 75) 76),Z1712,(R u63 Z2823 63),Z4000⟩,⟨Z922,(R u101 Z1935 101),Z3321,Z4094⟩,⟨(R u85 Z1107 85),(R (R Z2196 u11 11) u59 59),Z3656,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2356,Z3746⟩,⟨Z332,Z1533,(R (R Z2618 u52 52) u59 59),Z3942⟩,⟨Z675,Z1765,(R u121 Z2937 121),Z4026⟩,⟨Z959,Z2011,Z3460,(R Z4122 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2383,Z3783⟩,⟨(R u65 Z437 65),(R u63 Z1571 63),Z2687,Z3963⟩,⟨(R Z749 u11 11),Z1818,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4045⟩,⟨(R Z1013 u52 52),(R Z2058 u120 120),Z3519,(R Z4145 u60 60)⟩⟩,⟨⟨Z157,(R Z1314 u58 58),(R Z2433 u127 127),Z3833⟩,⟨Z495,(R u96 (R Z1656 u80 80) 96),(R u56 Z2765 56),Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4080⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2143 u44 44) u58 58),Z3578,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u21 Z1449 21),(R (R Z2562 u52 52) u58 58),Z3899⟩,⟨(R u76 (R u75 Z546 75) 76),Z1727,(R u56 Z2862 56),Z4004⟩,⟨Z926,(R u101 Z1939 101),Z3328,(R Z4100 u62 62)⟩,⟨(R u85 Z1111 85),Z2299,Z3668,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1195 56),Z2365,Z3760⟩,⟨(R Z347 u69 69),(R u96 Z1539 96),Z2641,Z3947⟩,⟨Z688,Z1775,(R u121 Z2941 121),(R Z4031 u60 60)⟩,⟨Z971,(R u56 Z2023 56),Z3488,Z4127⟩⟩,⟨⟨Z88,(R u121 Z1268 121),Z2389,Z3789⟩,⟨Z465,(R u96 Z1582 96),(R Z2694 u120 120),Z3968⟩,⟨Z781,(R (R Z1843 u44 44) u52 52),(R u63 (R u57 Z3118 57) 63),Z4052⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),Z3525,(R Z4151 u60 60)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1338 u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3861⟩,⟨(R u76 Z499 76),(R u37 (R u1 Z1666 1) 37),Z2796,Z3991⟩,⟨Z897,(R u101 Z1898 101),Z3302,Z4084⟩,⟨(R u21 Z1080 21),(R (R Z2167 u108 108) u122 122),Z3620,(R u21 Z1080 21)⟩⟩,⟨⟨Z262,(R u85 Z1481 85),Z2579,Z3904⟩,⟨(R u75 Z564 75),Z1735,(R u56 (R Z2882 u52 52) 56),(R Z4011 u60 60)⟩,⟨Z931,(R u37 Z1969 37),Z3341,Z4106⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3708,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),Z2333,Z3716⟩,⟨Z288,Z1500,(R Z2589 u122 122),Z3909⟩,⟨Z622,Z1752,(R u57 Z2925 57),Z4018⟩,⟨Z943,(R u101 Z1985 101),Z3405,Z4114⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1219 96),Z2371,Z3769⟩,⟨(R Z400 u80 80),Z1544,Z2646,Z3954⟩,⟨Z715,Z1797,(R u121 Z3028 121),Z4038⟩,⟨Z988,(R u56 Z2031 56),Z3506,Z4134⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u63 Z2401 63),Z3823⟩,⟨Z478,(R Z1605 u127 127),(R u37 (R u21 Z2716 21) 37),Z3973⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u108 108),(R Z3205 u122 122),Z4057⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z3568,(R Z4159 u62 62)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1365 u11 11) u59 59),(R (R Z2486 u80 80) u108 108),Z3881⟩,⟨Z510,(R u101 (R u65 Z1698 65) 101),(R u63 (R u56 Z2811 56) 63),Z3996⟩,⟨Z906,(R u101 Z1932 101),Z3317,Z4089⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3652,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),Z2344,Z3722⟩,⟨Z305,(R u96 Z1527 96),Z2594,(R Z3916 u62 62)⟩,⟨(R Z666 u69 69),Z1760,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4023⟩,⟨Z954,(R u101 Z1997 101),Z3451,Z4118⟩⟩,⟨⟨(R u65 Z66 65),Z1235,Z2379,Z3778⟩,⟨Z406,Z1553,Z2681,(R Z3959 u62 62)⟩,⟨(R Z723 u80 80),Z1810,(R (R Z3099 u108 108) u122 122),Z4042⟩,⟨Z994,Z2048,Z3514,(R Z4139 u62 62)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1311 u58 58),Z2417,Z3829⟩,⟨(R u76 Z488 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),(R Z3210 u122 122),(R Z4062 u60 60)⟩,⟨(R u85 Z1066 85),(R (R Z2140 u44 44) u58 58),Z3574,(R u85 Z1066 85)⟩⟩,⟨⟨Z183,(R Z1389 u92 92),(R u121 Z2516 121),Z3886⟩,⟨(R u76 (R u75 Z543 75) 76),Z1723,(R (R Z2853 u120 120) u127 127),Z4001⟩,⟨Z923,(R u101 Z1936 101),Z3322,(R Z4097 u60 60)⟩,⟨(R u85 Z1108 85),(R u75 Z2214 75),Z3658,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1188,Z2358,Z3756⟩,⟨Z333,Z1536,(R (R Z2619 u52 52) u59 59),Z3943⟩,⟨Z681,Z1770,(R u121 Z2938 121),Z4027⟩,⟨Z967,Z2016,Z3467,Z4124⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u63 Z2385 63),Z3784⟩,⟨(R u75 (R u65 Z443 65) 75),(R u63 Z1572 63),Z2688,Z3964⟩,⟨(R u75 Z762 75),Z1819,(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4047 u60 60)⟩,⟨(R Z1014 u52 52),(R Z2060 u120 120),Z3521,(R Z4146 u62 62)⟩⟩,⟨⟨Z160,Z1331,(R Z2434 u127 127),Z3835⟩,⟨(R u76 Z496 76),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2766 56),Z3985⟩,⟨Z883,(R u101 Z1891 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4081⟩,⟨Z1076,Z2161,Z3579,Z1076⟩⟩,⟨⟨Z190,(R u21 Z1452 21),(R (R Z2563 u52 52) u58 58),Z3900⟩,⟨(R u76 (R u75 Z547 75) 76),Z1728,(R u56 Z2863 56),Z4006⟩,⟨Z927,(R u101 Z1940 101),Z3333,Z4103⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3670,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z1201 56),Z2366,Z3761⟩,⟨(R Z352 u69 69),(R u96 Z1540 96),Z2642,Z3949⟩,⟨Z694,Z1782,(R u121 Z2942 121),(R Z4032 u62 62)⟩,⟨Z972,(R u56 Z2025 56),Z3491,Z4128⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R u63 Z2390 63),Z3791⟩,⟨Z466,(R u96 Z1584 96),(R Z2696 u120 120),Z3969⟩,⟨Z786,(R (R Z1844 u44 44) u52 52),(R u121 Z3137 121),Z4053⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),Z3545,(R Z4152 u62 62)⟩⟩,⟨⟨Z174,(R (R Z1340 u92 92) u122 122),(R Z2459 u64 64),Z3866⟩,⟨(R u76 Z500 76),(R u37 (R u1 Z1672 1) 37),Z2797,Z3992⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u96 Z3303 96),Z4085⟩,⟨(R u21 Z1081 21),(R Z2168 u122 122),Z3632,(R u21 Z1081 21)⟩⟩,⟨⟨Z267,(R u85 Z1487 85),Z2580,Z3905⟩,⟨(R u76 (R u75 Z593 75) 76),Z1737,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4012 u60 60)⟩,⟨Z932,(R u37 Z1970 37),Z3351,Z4107⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3710,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

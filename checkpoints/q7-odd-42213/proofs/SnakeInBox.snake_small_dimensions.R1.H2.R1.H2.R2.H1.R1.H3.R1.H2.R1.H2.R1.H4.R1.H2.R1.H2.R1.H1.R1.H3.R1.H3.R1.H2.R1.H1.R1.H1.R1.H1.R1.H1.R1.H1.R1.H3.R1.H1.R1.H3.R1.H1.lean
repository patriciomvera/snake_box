import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2611892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048269376) (lf 57349) (lf 57349)) (lf 15906349229) (lf 16040730831) (lf 811091)) (node (lf 110511187370117) (lf 1482805) (lf 990910679573217476) (lf 9445881521099734106302)) (node (lf 100615582834823) (lf 16980091061) (lf 15101305051) (lf 3195179)) (node (lf 99517413531813) (lf 56630687899719) (lf 1892553) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 44535388905489) (lf 16712130775)) (node (lf 113811198713999) (lf 4161200166) (lf 9076798002144061472918) (lf 141304224686305)) (node (lf 119307817394313) (lf 11732696719070832541742) (lf 123710025162959) (lf 3211583)) (node (lf 56628540203047) (lf 127008023044231) (lf 1639371844329504812) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 114912724066449) (lf 8523833403)) (node (lf 14161207443) (lf 12685107355) (lf 136903762026649) (lf 3252619)) (node (lf 12684894357) (lf 35738289143856) (lf 141302345490593) (lf 3244363)) (node (lf 26940786663461) (lf 647245) (lf 69826572574799) (lf 1884262))) (node (node (lf 40133852209157) (lf 132504104607913) (lf 5839151123) (lf 139104127525053)) (node (lf 117108257235091) (lf 11658900736126696767532) (lf 14698569883) (lf 3211553)) (node (lf 12953329817) (lf 1459212463857246212) (lf 1613989) (lf 3342691)) (node (lf 1532077) (lf 14027432077) (lf 140203773255855) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 13893165199) (lf 2056439)) (node (lf 7379454313395251101828) (lf 29140413874196) (lf 990910679573102740) (lf 9408965512754617893054)) (node (lf 118209782145159) (lf 35738356244535) (lf 123709890928845) (lf 3326251)) (node (lf 99517413499013) (lf 56630151012359) (lf 2040049) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 62127843385361) (lf 17114783927)) (node (lf 44533509529617) (lf 1107989974220161190) (lf 136903762043093) (lf 141303956250817)) (node (lf 972861642219094152) (lf 140200686117047) (lf 140202699579599) (lf 3350935)) (node (lf 10847144912193109417990) (lf 1035945575865442438) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 91882494649641645491191824) (lf 132506252353737) (lf 17114816731)) (node (lf 1220629) (lf 12550824091) (lf 9150562459341049888920) (lf 3350935)) (node (lf 990895282853200020) (lf 141300197744801) (lf 141302345441489) (lf 3178833)) (node (lf 22542538801160) (lf 1794255) (lf 69826438291503) (lf 2080894))) (node (node (lf 40134926016521) (lf 1466419) (lf 14295916691) (lf 1139548160517701820)) (node (lf 10268876933) (lf 139101174472891) (lf 53332555817045) (lf 3326241)) (node (lf 15101075617) (lf 14295834821) (lf 61029808136231) (lf 3342701)) (node (lf 3288703013) (lf 15906611405) (lf 62129856946257) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 8781650092566125265038) (lf 2056419)) (node (lf 11611021453) (lf 99517749035156) (lf 5839142982) (lf 141304359002305)) (node (lf 1253401) (lf 69823350956079) (lf 15101305037) (lf 3260721)) (node (lf 810742502202318980) (lf 12027736550504854511622) (lf 2039977) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 123159664394326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 123709085573321) (lf 2039929)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 123709622509721) (lf 9482770506747171700928)) (node (lf 155037179789339) (lf 864796144299327662) (lf 53332555735073) (lf 3293509)) (node (lf 127005875314855) (lf 44535120453641) (lf 16980484269) (lf 1376296))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 8855378520966094717072) (lf 68727731888189)) (node (lf 29138736029701) (lf 35738222026805) (lf 6241869907) (lf 3277077)) (node (lf 1318945) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3178845)) (node (lf 11342766217) (lf 6241787981) (lf 13503584176538181550126) (lf 109962437656616))) (node (node (lf 79791760605864921497911300) (lf 3959873587) (lf 1744981) (lf 69827176546366)) (node (lf 117108257235077) (lf 106115557138605) (lf 68725987057749) (lf 3309861)) (node (lf 123708011454609) (lf 117111747289221) (lf 60480052314150) (lf 3285391)) (node (lf 7315234853) (lf 5436465223) (lf 508967238280806448) (lf 116560447045686)))) (node (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 62128917192783) (lf 1859763)) (node (lf 13758734477) (lf 34638307680295) (lf 9076798002144061571270) (lf 141304358904001)) (node (lf 2147688456) (lf 96114251527134608856891438) (lf 16980353237) (lf 3277117)) (node (lf 56628003282983) (lf 118210990497927) (lf 1941613) (lf 1245208))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 123709085573265) (lf 8523849851)) (node (lf 369322658980069395) (lf 8254890043) (lf 136904298930389) (lf 3162371)) (node (lf 119859250946194) (lf 35738356260913) (lf 53332488618016) (lf 3293511)) (node (lf 127005875298439) (lf 43985364631560) (lf 1957999) (lf 1638472))) (node (node (lf 40133852209159) (lf 106114751766673) (lf 5839167571) (lf 68727664771132)) (node (lf 10182981044251920580612) (lf 68723839311925) (lf 16846135515) (lf 3277083)) (node (lf 53330676293649) (lf 46734412161093) (lf 23757373539) (lf 3318163)) (node (lf 483373) (lf 7315628109) (lf 132507191861423) (lf 126455112319016))) (node (node (lf 110511187370119) (lf 12148170899) (lf 50583239802900) (lf 140204578824415)) (node (lf 14295670933) (lf 139101174472877) (lf 12839492374438441861196) (lf 3227943)) (node (lf 29139809902597) (lf 1630279) (lf 131407143297191) (lf 3187075)) (node (lf 15906250925) (lf 7449731087) (lf 9445818464107209818288) (lf 131953610063926))))) (node (node (node (node (node (lf 155655) (lf 116561118134336) (lf 155655) (lf 155655)) (lf 15906218125) (lf 14027448463) (lf 811059)) (node (lf 92919001391241) (lf 33538661720085) (lf 990910679573217428) (lf 9445881521099733975230)) (node (lf 118207768879239) (lf 16980091053) (lf 139103053766869) (lf 3244331)) (node (lf 11611218085) (lf 47833655336967) (lf 1892521) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 62128917192781) (lf 16712130743)) (node (lf 113261375774854) (lf 100617327796375) (lf 9076798001593970114710) (lf 141304224686273)) (node (lf 720660063086346376) (lf 106115691405495) (lf 140202833862871) (lf 3277119)) (node (lf 56628540137479) (lf 963883583378350214) (lf 1639378441399271468) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 139653010145376) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 132506252353741) (lf 17114833147)) (node (lf 12013756563) (lf 16845873339) (lf 123709622395033) (lf 3260675)) (node (lf 12684796045) (lf 35738289143840) (lf 141302345474265) (lf 3260747)) (node (lf 22542605918217) (lf 181425459019852) (lf 69826572574767) (lf 1966192))) (node (node (lf 40134925950981) (lf 132504104607889) (lf 12470404365078758055954) (lf 1153060609606910172)) (node (lf 12147925139) (lf 11658900734477227950124) (lf 16846119067) (lf 3244321)) (node (lf 15100813465) (lf 117111747322053) (lf 15906414757) (lf 3178861)) (node (lf 1532079) (lf 14832738501) (lf 1080995317645164718) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 16040845519) (lf 2023651)) (node (lf 7379454317793297612932) (lf 32988905898004) (lf 1761367) (lf 141304359002361)) (node (lf 819738705199775878) (lf 69823350956091) (lf 139103322218709) (lf 3178801)) (node (lf 12148121765) (lf 56630687883271) (lf 1974473) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 136353669906516) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 62128917192721) (lf 16577781975)) (node (lf 114910844559501) (lf 1107989974220161174) (lf 119311441764505) (lf 141303956119745)) (node (lf 972865490711134344) (lf 140200686117039) (lf 1008928926708973774) (lf 3178821)) (node (lf 100617059377319) (lf 1646665) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 123709085524113) (lf 17114816699)) (node (lf 29138736029715) (lf 16845856923) (lf 9150593986187843141784) (lf 3178761)) (node (lf 990895282853200012) (lf 869299194305052832) (lf 9445746397716005191888) (lf 3211601)) (node (lf 26391030841352) (lf 14631420108) (lf 69826438094895) (lf 98967321215016))) (node (node (lf 40134926082057) (lf 3691421747) (lf 14698602707) (lf 1153060608667254972)) (node (lf 12147957909) (lf 12685107381) (lf 68725987057755) (lf 3178789)) (node (lf 106113677861009) (lf 117111478853765) (lf 60480052543558) (lf 3162479)) (node (lf 4094042157) (lf 15906480269) (lf 62129856946225) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 4228243471) (lf 1712209) (lf 2056403)) (node (lf 13758505101) (lf 846776247694688404) (lf 712774) (lf 141304358969569)) (node (lf 18143619751945) (lf 69823216705591) (lf 16980386013) (lf 3326257)) (node (lf 1368103) (lf 118211393167559) (lf 1646761) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 132505178595529) (lf 17249018073)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 119311441666201) (lf 9482770506746634698944)) (node (lf 12550627475) (lf 1144019871287689390) (lf 6510313552) (lf 3342661)) (node (lf 100617059360903) (lf 44535120437257) (lf 15906480301) (lf 1474612))) (node (node (node (lf 22541129293831) (lf 138555109113976) (lf 22541129293831) (lf 22541129293831)) (lf 132503030849681) (lf 8855446076609906933904) (lf 68726792364093)) (node (lf 46730922074117) (lf 68723839311931) (lf 6241869851) (lf 3293461)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3277149)) (node (lf 97318121808009) (lf 7315529805) (lf 140203907735783) (lf 116559507521576))) (node (node (lf 84122371432583) (lf 3691405331) (lf 51132995625029) (lf 8523825214)) (node (lf 117110136316053) (lf 12953559221) (lf 68725987057741) (lf 3326245)) (node (lf 1351717) (lf 13758931077) (lf 16040911047) (lf 3309935)) (node (lf 7315365933) (lf 7449747535) (lf 62129789599792) (lf 117659958689846)))) (node (node (node (node (lf 4630814725) (lf 131954818023496) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 53331750412305) (lf 1728691)) (node (lf 918828891648401540) (lf 34088551858214) (lf 8191327264458147414166) (lf 141304358772929)) (node (lf 17593863929864) (lf 11732696719620923932726) (lf 16980353229) (lf 3309885)) (node (lf 30239321546759) (lf 127008023109831) (lf 68727060930637) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 139652339056726) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 132505178595473) (lf 8389615707)) (node (lf 10134659219) (lf 8254906427) (lf 123709622493337) (lf 3187075)) (node (lf 10805797013) (lf 35738356260897) (lf 123710025212065) (lf 3342663)) (node (lf 819750800968704134) (lf 43985364615176) (lf 69826572574823) (lf 1736788))) (node (node (lf 40134925950983) (lf 132504104607917) (lf 6107603027) (lf 68726725247036)) (node (lf 10182981059645083369476) (lf 68723839311917) (lf 14832853147) (lf 3293467)) (node (lf 1297071879269580816) (lf 42336097181701) (lf 1892579) (lf 3162467)) (node (lf 483375) (lf 14027432133) (lf 140203773452495) (lf 131952670539816))) (node (node (lf 84122371432581) (lf 12550856883) (lf 46734747664404) (lf 140204578824383)) (node (lf 117110136283269) (lf 16980123837) (lf 12839492372788973043788) (lf 3309863)) (node (lf 29140078338053) (lf 47834058006599) (lf 9076870067985174806694) (lf 3219847)) (node (lf 12684992677) (lf 495439944778039310) (lf 1007715) (lf 136351656640566))))) (node (node (node (node (node (lf 141838207991812) (lf 117660629778496) (lf 141838207991812) (lf 141838207991812)) (lf 8707709976289488437388) (lf 14966972615) (lf 679987)) (node (lf 110511187435657) (lf 32988906012708) (lf 972894631594852500) (lf 9445881521099197104318)) (node (lf 118209782161559) (lf 9298023808194401697964) (lf 14832853205) (lf 3260715)) (node (lf 99517145063557) (lf 56629748359175) (lf 16175128777) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 62128917192777) (lf 17114783975)) (node (lf 1187857) (lf 105015642742935) (lf 123709622509781) (lf 141304224555201)) (node (lf 7969714099905612644488) (lf 140200686117051) (lf 140202833862863) (lf 3309887)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 16980517101) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 16980599003)) (node (lf 14161240211) (lf 12819325083) (lf 136904298930329) (lf 3293443)) (node (lf 846764701211852940) (lf 35738289045536) (lf 123709890961569) (lf 3293515)) (node (lf 26940786647049) (lf 1695949) (lf 62129856700463) (lf 2031736))) (node (node (lf 22541666230281) (lf 8855301943827497320616) (lf 14430150867) (lf 1153060609606910140)) (node (lf 14295408787) (lf 106115557187765) (lf 9224371956933029675162) (lf 3277089)) (node (lf 12953329809) (lf 13758963909) (lf 129757540286628) (lf 3195245)) (node (lf 12483674284) (lf 15906480325) (lf 1144046262788145326) (lf 116560312827956)))) (node (node (node (node (lf 9798992004) (lf 136352327729216) (lf 9798992004) (lf 9798992004)) (lf 4228243495) (lf 14966972559) (lf 2023635)) (node (lf 9731940485) (lf 103366241173668) (lf 5839142982) (lf 141304359002353)) (node (lf 963853893275631750) (lf 35738356211759) (lf 15101305045) (lf 3211569)) (node (lf 11611185285) (lf 12027664488512367419398) (lf 1974441) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 101553310987325458780586000) (lf 16577781943)) (node (lf 6493974569610265067656) (lf 1107986125593821334) (lf 123709622509769) (lf 141303419248833)) (node (lf 972865490711117960) (lf 140200551866551) (lf 1144037465621479630) (lf 3195205)) (node (lf 96218610196615) (lf 44535120453701) (lf 132507057627309) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 132506252353681) (lf 1144052860663316666)) (node (lf 46730922074131) (lf 9224227824150620029082) (lf 9150593986187708924056) (lf 3211529)) (node (lf 990895282450497676) (lf 1153027620231151792) (lf 8302034753247350751392) (lf 3293521)) (node (lf 26391030824968) (lf 1679437) (lf 13503521126143398363182) (lf 100066832859176))) (node (node (lf 79790579942186610048679940) (lf 3959857203) (lf 14430134419) (lf 2089087)) (node (lf 14295441557) (lf 139100906021045) (lf 68725718605909) (lf 3195173)) (node (lf 123705863905425) (lf 13490495621) (lf 60480052543526) (lf 3211631)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 62129789829200) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 53331750412361) (lf 2056371)) (node (lf 112711552868493) (lf 103366241058964) (lf 122610110881943) (lf 141304358969537)) (node (lf 2147688468) (lf 69823216672815) (lf 139103053717709) (lf 3178813)) (node (lf 30239724216359) (lf 113812943986823) (lf 16174882985) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 114912858284177) (lf 140754200477912)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 136903762043033) (lf 9482770504547611443392)) (node (lf 14698111123) (lf 1144019321196298414) (lf 6510313504) (lf 3162439)) (node (lf 127005875364007) (lf 43985364631620) (lf 139104127393965) (lf 1490998))) (node (node (node (lf 40133315338247) (lf 139654620758136) (lf 40133315338247) (lf 40133315338247)) (lf 106114751766697) (lf 8855446076609772716176) (lf 68727664902236)) (node (lf 46732801155093) (lf 68723570860085) (lf 549489738181656602) (lf 3326229)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 9445746396616225063072) (lf 3293533)) (node (lf 792726454291169416) (lf 6241755205) (lf 140203907735759) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 12282405043) (lf 51132995510293) (lf 8523726910)) (node (lf 12147925125) (lf 139101174472885) (lf 68725718556749) (lf 3162407)) (node (lf 29140078370853) (lf 14295801989) (lf 16040911015) (lf 3342703)) (node (lf 11879686309) (lf 7449731143) (lf 62129655382064) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 136352864600136) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 53331750395977) (lf 1126035161941164210)) (node (lf 96216999387271) (lf 4161200178) (lf 9076798002144061571222) (lf 141304224751841)) (node (lf 119307280507017) (lf 11732696719620923932718) (lf 123710025195735) (lf 3326269)) (node (lf 56628540153895) (lf 118211393151111) (lf 68727060930605) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 35737416572945) (lf 123709085556937) (lf 8389615675)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 136903762026697) (lf 3195139)) (node (lf 12684894363) (lf 35738356162593) (lf 141302345490649) (lf 3162443)) (node (lf 1035923583082487942) (lf 13490512009) (lf 62129856897103) (lf 1753174))) (node (node (lf 40133315338245) (lf 132503030833297) (lf 5704933395) (lf 141304224768189)) (node (lf 10268876947) (lf 68723570810925) (lf 14967070931) (lf 3326235)) (node (lf 1297089473536073744) (lf 46734143692805) (lf 1941701) (lf 3195235)) (node (lf 163831125229612) (lf 14832771277) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 92918464454789) (lf 12282388627) (lf 50583239688212) (lf 140203773386943)) (node (lf 100615582834835) (lf 12685058221) (lf 123709890978005) (lf 3326247)) (node (lf 1315075283132653572) (lf 56630151028807) (lf 1974503) (lf 83572547584016)) (node (lf 11611185293) (lf 14027448519) (lf 1007699) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 16040714439) (lf 67076786634802)) (node (lf 110512261243017) (lf 32988906012692) (lf 990909030104334484) (lf 9445881518900173848766)) (node (lf 118209782145171) (lf 1564735) (lf 16980353243) (lf 3309867)) (node (lf 12148088997) (lf 56630687948871) (lf 15503794345) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 53331750363153) (lf 17114783959)) (node (lf 44532435656713) (lf 855784546461073558) (lf 119311441764553) (lf 141303956250849)) (node (lf 972865490711134356) (lf 106115691372719) (lf 140202699612375) (lf 3326271)) (node (lf 10847144907794660253702) (lf 1035945575462789254) (lf 16175177901) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 9150593986187843240136) (lf 3326211)) (node (lf 990879889287708812) (lf 35738154827808) (lf 141302345474257) (lf 3342667)) (node (lf 26391030841380) (lf 1794253) (lf 69826438291535) (lf 2064508))) (node (node (lf 40133852274697) (lf 8855234388183685070992) (lf 14698586323) (lf 1153060609606779068)) (node (lf 117110136283283) (lf 12953559227) (lf 1810525) (lf 3293473)) (node (lf 15100813457) (lf 112713432342661) (lf 1892455) (lf 3309933)) (node (lf 1417261) (lf 13758931085) (lf 1974385) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 16040714383) (lf 2023603)) (node (lf 95117487743109) (lf 103366241173652) (lf 712786) (lf 141304359002337)) (node (lf 963870385950048390) (lf 69823350956087) (lf 139103322218701) (lf 3244337)) (node (lf 12148056197) (lf 12027736546106405347334) (lf 2040009) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 16577650871)) (node (lf 7674566190327676371080) (lf 1107989974220062870) (lf 136904298930391) (lf 9482770506747171700960)) (node (lf 155035032051730) (lf 140200551833775) (lf 1843297) (lf 3227973)) (node (lf 100616656707719) (lf 40136939708425) (lf 16980484301) (lf 139648178307096))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 8855446076609906966728) (lf 2072701)) (node (lf 46732801122323) (lf 1548349) (lf 1794139) (lf 3178773)) (node (lf 990895282853150860) (lf 1153027620231151776) (lf 9445746397716005191840) (lf 3162451)) (node (lf 11879653543) (lf 5436448837) (lf 13503584177088541343790) (lf 105564391079976))) (node (node (lf 79791760533807327459983364) (lf 3557187603) (lf 14698569875) (lf 8523825262)) (node (lf 99516071190661) (lf 16980091067) (lf 53332555767885) (lf 3227941)) (node (lf 123708011454617) (lf 14295867589) (lf 56631426072614) (lf 3244399)) (node (lf 4094009381) (lf 1695823) (lf 62129789829168) (lf 109963377180726)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 4058562945784431820814) (lf 62127843434569) (lf 1859795)) (node (lf 13758472325) (lf 1499191) (lf 119311441649815) (lf 141304358904033)) (node (lf 1677885448) (lf 11732417495893935570990) (lf 14832804045) (lf 3244349)) (node (lf 25841275035655) (lf 127008023060679) (lf 1117024664419893416) (lf 139647641436176))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 132506252353743) (lf 2056315)) (node (lf 5570207763) (lf 4094124059) (lf 123709622493385) (lf 9482761497348356702400)) (node (lf 14698373275) (lf 1581121) (lf 6510215200) (lf 3211591)) (node (lf 127005338427527) (lf 40136872591368) (lf 1135039063399170220) (lf 1572928))) (node (node (node (lf 22541666164743) (lf 139654889193596) (lf 22541666164743) (lf 22541666164743)) (lf 97318390276241) (lf 1728595) (lf 68727664902204)) (node (lf 46732801122309) (lf 35738221977645) (lf 14967087323) (lf 3244315)) (node (lf 53330676293657) (lf 1613893) (lf 1859683) (lf 3342685)) (node (lf 385069) (lf 7315497029) (lf 140203907735727) (lf 123156577386536))) (node (node (lf 92919001325703) (lf 12550840499) (lf 50583239802948) (lf 141304358756543)) (node (lf 14295408773) (lf 12953559213) (lf 12839366271999406669900) (lf 3211559)) (node (lf 24741763391493) (lf 954875284611965060) (lf 15503777959) (lf 3252619)) (node (lf 12685025453) (lf 5302181903) (lf 17248952559) (lf 126456051843126)))) (node (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 62127843418185) (lf 17114800375)) (node (lf 113809185431687) (lf 3691397158) (lf 9076770979996205891734) (lf 141304224751809)) (node (lf 119307280490633) (lf 11732696719620923899950) (lf 140202833862875) (lf 3162431)) (node (lf 56627600613383) (lf 127007486173319) (lf 62129722466349) (lf 109961363914776))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 132505178579145) (lf 8523833435)) (node (lf 10403111059) (lf 12819341499) (lf 119311307448473) (lf 3227907)) (node (lf 10403094669) (lf 35738221944865) (lf 123710025179297) (lf 3195211)) (node (lf 1384489) (lf 7969930299079227113608) (lf 62129856897071) (lf 1835104))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 6107619411) (lf 139105067180253)) (node (lf 99516071190675) (lf 11658630518499585720364) (lf 14967070875) (lf 3178785)) (node (lf 10805780625) (lf 1459208065542299652) (lf 1941669) (lf 3228003)) (node (lf 1433773) (lf 15906513101) (lf 131407143362735) (lf 139649252048936))) (node (node (lf 92919001325701) (lf 837769598330101906) (lf 121510330785941) (lf 9445881521099734106334)) (node (lf 118207768879251) (lf 139100905971885) (lf 139103322218715) (lf 3162411)) (node (lf 1315079681447600132) (lf 43435608825863) (lf 2040039) (lf 1179664)) (node (lf 15906218149) (lf 14966989007) (lf 1007667) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123242cc3810919 0x183c157485b870e 0xbf414a42a7854e 0xaaa157c0f50312) (w 0x61414a485d84ea 0x18e4339485f81ea 0x116622c848e90c3 0x218e0fd81fd0289)) (q (w 0x219632a85fd08ed 0xc96192832b03c9 0x32433c5fd0ce5 0x26a434c0790102) (w 0x354143486b87ce 0xa3a437c26b10db 0x14a424c487185e6 0x180c14f48738c4e))) (q (q (w 0xe0424948758ade 0x21e606a811490ef 0x77418a81950535 0x1b04375870302fa) (w 0x1435c86bf0d76 0x21f62dd867090f7 0x21fe30686130cfd 0x1914440c5a50cc5)) (q (w 0x53c16081389107 0x18142474885828e 0x2226072800c910f 0x222e33186130905) (w 0x198a446c26b0539 0x189c24e488f8c86 0x126c30684a09123 0x128629083930937)))) (q (q (q (w 0x3ec449c36b0909 0x190c3488666912b 0x22660798482912f 0x226e34a868b101d) (w 0x226c42b869f1021 0x22763bd873e9137 0x199a44fc16f0f7d 0xbd444b48a18c86)) (q (w 0x229634d854e9147 0x229e40b84b31061 0x229c25884c31029 0x22a61cc804e914f) (w 0x22ae3e785931001 0x19ba456c397093d 0x22c624688af8bfa 0x126a459c6430cc9))) (q (q (w 0xc3c33948b58732 0x22e634788a0916f 0x1eca45dc1610f6d 0x183c14748bd81d6) (w 0x230612a81e4917f 0x83e109820f0535 0x1552109c3630911 0x9ac14448c38892)) (q (w 0x231e2d2866a918b 0x1fae3f580f3105d 0xf0c38387590e89 0x188431a48c983ba) (w 0x233631186349197 0x39c467c279051d 0x234e073800c91a3 0xfde1fb83f91161))))) (q (q (q (q (w 0xa521fcc3990019 0xbd433348b18302 0x774364870891ab 0x235e23284828e13) (w 0x199a46cc6290555 0x191c0f248db8602 0x237e183834491bb 0x1f9607580ed0fc9)) (q (w 0xf2a470c5190905 0x792471c5050a2e 0x16a433548e583ea 0x39424448e78a36) (w 0x32474c3630a2e 0xc0414748eb84fa 0x23be19681e491db 0x22d2478c1630f7d))) (q (q (w 0x58c09248b58a3a 0x23d631f867291e7 0x23de306861b0559 0xab247cc64509c9) (w 0x141c1e548fb8c52 0x23fe302847a91fb 0x18d2383c70703b9 0x144c46d49018c3e)) (q (w 0x23ae47582ac91b7 0x4d6237813509c9 0x32237c867091d 0x4b2481c10301fe) (w 0xab2482c16101d6 0x9d447649078c5e 0x40407e800c91db 0x58417d83549213)))) (q (q (q (w 0x234e07d88d29217 0xf2a486c36f0795 0x145c109490f87d2 0x244e1b484849223) (w 0x3c448ac0e10019 0x24660428124922f 0xd1a48dc23f0689 0xdd4242491d82a2)) (q (w 0x248631c8658923f 0xf2c491c36f0901 0x249e187829a924b 0x24a611082190695) (w 0x3a4495c0dd0019 0x24be16c8920925b 0xa1a498c0e90259 0x2ec00649338c0a))) (q (q (w 0x248e28a8922926b 0x17341e1889d0ed9 0x249c2ff88b6913b 0x24e6321867e926f) (w 0x1afa49dc0690ef9 0x14381893d8eee 0x25063958360927f 0x250e1e1873d0d76)) (q (w 0x121a4a2c2ff03c9 0xbb44a2494789ce 0x1449e8740928b 0x9ac142493d8786) (w 0x252e13a82909293 0x2ba4a6c26b0535 0xc0c0f2494f8126 0x146c47e42ef85de)))))) (q (q (q (q (q (w 0x254611180a291fb 0x31a363c6c90d8d 0x38c00646c984f2 0x9ec30e495381ea) (w 0x1aec395835e92ab 0x25661e1873d12af 0x792467c0e3119d 0x3d4476495b84f6)) (q (w 0x257e31c865492bb 0x18724b0c60108f5 0x16bc1e549638c8a 0x259e191834e92cb) (w 0x19624b4c1570a69 0x109429c496b85b2 0x25be16c834292db 0xd1a4b8c64b03c9))) (q (q (w 0x25d60ab897385b2 0xee24bbc23f0395 0x25ee0358979884a 0x195a4bec26b053d) (w 0x109429b497f8b3a 0x260e2f586569303 0x19524c2c42b0a6d 0x1afc00249878b32)) (q (w 0x181423c46bf8d82 0x1c243ba46c18512 0x262e1eb86549313 0x1aec4c6c7630b41) (w 0xaaa4c7c3c30e7a 0xa324adc1b512b6 0x354462499184ea 0x24fe49f81dc9327)))) (q (q (q (w 0x14e24cac18b1321 0x3543604997884e 0x266e2ff82869333 0x25ae4b582d901aa) (w 0xb644cec26b050d 0x268621283b4933f 0xa6a381c70303b9 0x17f432a49a38c06)) (q (w 0x1ac1db49a588f2 0x26a60a8811a934f 0x7923a0c7410785 0xbac0f249ab85ca) (w 0x17f432c49ad85fa 0x6424d8c477135f 0x23fc14449b383f6 0x26de0fd828e936b))) (q (q (w 0x1aec4dcc6eb02f9 0x1eda4ddc0050d72 0x30c13f49bd82ae 0x109421587888187) (w 0x26fe046814e84ff 0x1e024e0c5b10cd1 0x11ea3c0c06b00ce 0x17fc33949c386ae)) (q (w 0x271e2778476938b 0x1aee35d86b90009 0x1ae600289570d71 0x1a024abc721062d) (w 0xc2c4c449c98c86 0x19bc33982150b9a 0x2736068811a9397 0x3244e7c4e70905))))) (q (q (q (q (w 0x145428183ca93a3 0x2756234800c93a7 0x12444ebc605053d 0xbe017800c93b3) (w 0x276e14385ff0cb1 0x12224eec2690555 0xda424049df86ea 0xa1c064848693c3)) (q (w 0x11a413e861c93c7 0x2cc049844e93cb 0x1ec05749e7815a 0x27ae10085b693d3) (w 0x12724f6c9890b99 0xb2430e49ef88ca 0xb7432b49f18596 0x2344f449f38b3a))) (q (q (w 0xb06160830493d3 0x192c0dd832d0d11 0x5643bf430583c6 0x27de11e834693eb) (w 0x14ca4fcc4250f85 0xbc44d549fb884a 0x27f60c782909357 0x27fe27381510aa1)) (q (w 0xa2a500c5230f7d 0xd5c2444a0382e6 0x281e2328484940b 0x15aa504c06b0395) (w 0x17ca505c4910c02 0x9641924a0d8b76 0x283e179834f06aa 0xa32465c4af1195)))) (q (q (q (w 0x7e4332861503ea 0x284e21483b89423 0x18d250ac5bb0cdd 0xc9c0f24a178972) (w 0x1c0864a198646 0x17740f24a1b8012 0x87c0fb8266943b 0x232a50fc353069e)) (q (w 0x148424c4a218d56 0x11ac28e84989447 0x41c236849e944b 0x41c0064a278c5e) (w 0xd540fa82949453 0xca4291868283eb 0x1943c44a2b8c5e 0xbdc0f24a2d80d6))) (q (q (w 0x1dec3964a2f85ce 0x28c60b483548e5b 0x28ce025804d0559 0x28d62e385c91191) (w 0x6f251bc6010add 0x6742b84a398442 0x28f601f812a9477 0xab41558a331471)) (q (w 0xa4251cc105093e 0x28fe077812d0042 0x28ba520c25106a5 0x290e1a98355064e) (w 0x9440f28a2f12cd 0x15aa4b3ca4304b6 0x10f42aa4a458bf6 0x18e43374a478a1e))))))) (q (q (q (q (q (q (w 0x292e21b85529493 0x293621b85210aa5 0x293e28e85010a9d 0xaac10c81010379) (w 0x2044984a518552 0x15862b0848494a7 0x29562dc83790af5 0x295e095801f024d)) (q (w 0xa5252cc4e70911 0x10a41dd4a5b81d6 0xd4a52fc06914bb 0x96c0f24a618432) (w 0xd3c1aa8323064e 0x29960da82a894c7 0x792533ca370921 0xca415443238646))) (q (q (w 0x12944f74a698c52 0x7c010829494d7 0x28ae34d8a2a94db 0x88415280490375) (w 0xa962d286648377 0x9dc472c21b11c9 0x29be1aa828f052a 0x2922538c0f30909)) (q (w 0x18641464a738b76 0x29de1ab83ba94eb 0x1552538c46514e1 0x1b1c0024a7987be) (w 0x29ee03483ba8d8f 0xaa253ec2511355 0xab253fc32714c2 0xc9c4d54a818372)))) (q (q (q (w 0x2a161aa83531507 0x2a1e42882410f2d 0xcca544c44b0165 0xcbc4774333857e) (w 0x2a2e11282a891df 0x18a4321832f0d02 0x217411082ac951b 0x10a45064a8f84ea)) (q (w 0x29963168a649523 0xcca549c62d10b9 0xa42199c85d151e 0x148c44849b7936e) (w 0x24003810e952b 0x2a6618382a6952f 0x16ec2f74a9b8326 0x8fc11e8792953b))) (q (q (w 0x2a8618382a8953f 0x19a2551c8ef10b9 0xa3a552c5990c6e 0x2a8a199c2750666) (w 0x7fc3354aa38c52 0x9d45468944954f 0x2aa635588cc951b 0x2aae01f80450159)) (q (w 0x120a556c0490551 0xba40f24aaf8a16 0x18543404ab185f2 0x2ad601184849567) (w 0x2ade3c382411015 0x25c255cc6390ce1 0x2aee34386830bae 0x222a55ec59b12b1))))) (q (q (q (q (w 0x29f4531488b8b4a 0x96c1aa4a7d950a 0x18442b24a8585e2 0xd3a560c663157f) (w 0x1a1a537c2f514de 0x43a342c6850c12 0x21aa087c27504f2 0x1144a846878052)) (q (w 0x128625684a090d7 0x30a4a8c62310b9 0x12ac53840c38592 0x21c607588708593) (w 0x28424f4c15f13d1 0x18b44ad4a1185fe 0x1b16362800492b7 0x1235ec6bd0009))) (q (q (w 0x1bfc0ee40058d86 0x1bfe38081dc8d87 0xf0a0eec70503b9 0x1cfc1e147018e7a) (w 0x1cf63a183c28e0b 0xf0a39fc7450785 0x1d3c23143c38e8e 0x1d0e3af855888c7)) (q (w 0x15623a2c7610ab1 0x1d6c2ac47478eba 0x1c7e3bc871e8ab3 0x1cd237ac7790de9) (w 0x1de43b547358ef2 0x1b0e3bc86c28e9f 0x118a380c7790e01 0x1de42ac44638ef2)))) (q (q (q (w 0x1bb63bd86ec8ab3 0x1af23adc77b0ec9 0x1dec37f46bd8ef6 0x1c163bd87048dff) (w 0x1bba3a3c77b0e8d 0x1ddc37c46ef8eee 0x1cbe3bb872e8df3 0x1c423a1c7770e85)) (q (w 0x1dc400247118ee2 0x7763b881dc800b 0x1b4a39ec7710e79 0x1d6436d46d38eb2) (w 0x1b9e3ac86e68db7 0x1ce2398c7590e61 0x1d643a647398eb2 0x1d563ac87548e9b))) (q (q (w 0x1cfa362c7590d89 0x1ca4393473f8eb2 0x1bce39486f28e4f 0x1bf236ec7290db9) (w 0x1ca436a46fd8e52 0x1c76394871c8dab 0x1c4a374c7290dd1 0x256c15347138e52)) (q (w 0x1d663178a388e53 0x1d76137826d127d 0x1d7e145828702f2 0x1d8628f85250795) (w 0xa423b2c2010ccd 0x23623b5c18704f2 0xe043f3477191de 0xe0c35f47778fc6)))))) (q (q (q (q (q (w 0x123c24984610ef3 0x1f9e12183448ef7 0xa424adc1010019 0x152a51cc275030a) (w 0x17d2538c525086e 0xcac1a94ac38852 0x93c12c8322958b 0xd4a191c355069e)) (q (w 0xd5c2434ac7864e 0x2b2e0ab896c9593 0x2b3610d82270159 0x24f2567c02b0519) (w 0xeea568c45d08b6 0x23fc1434ad3884a 0x199c0fc88dc95ab 0x67c49f41f98cd6))) (q (q (w 0x190c34148dd8332 0x96412781e495af 0x2b6e183834a95b3 0x2b7620c84230785) (w 0x168a56fc23f068d 0xa72570c73f0ece 0x54408a4ae384e6 0x2b9e274847695cb)) (q (w 0x2b5a574c4e90a69 0x76c18f4aeb8c4e 0xca43e4431b8636 0x149c1e5431f8f6a) (w 0x2bbe302829c95db 0x199a578c1730525 0x77438c4af38c8e 0x1b4257ac2e30e33)))) (q (q (q (w 0x6742b74005800a 0x146407c84828da3 0x2be61c9887295ef 0x2a962f68aa50cdd) (w 0x2b5a57dc19b053d 0x16ec2b54afd8d22 0x2c0606d811695ff 0x251a581c06b0231)) (q (w 0x16ec2f649478192 0x2c1e0b2877e960b 0x1c56361871505bd 0xca435742b98572) (w 0x1c8a584c3550696 0x2c3618e8b0b83ba 0x3242414b0f8566 0x196c15c86549623))) (q (q (w 0x2c4e18383508573 0x1a2258ac63d0cb1 0x4245144b178c4e 0x82410586709453) (w 0x82410586749633 0x2c7634888b29637 0x92458fc6c30e15 0x1d2638087489643)) (q (w 0x1262591c3130535 0x2c8a592c62b072e 0x9d41474b2384e2 0x1194253849c964f) (w 0x2cae34689389653 0x2aea596c68d15d5 0x1a64194834d05e2 0x2cc6301856e965f))))) (q (q (q (q (w 0xa82599c7130785 0xa6a59ac209040e 0x7ac32d4b378412 0x2cee1698b149673) (w 0x46a002c00501b5 0x2c9a06dc05f01a6 0xc1c14d4b3d85ea 0x1fb435187f8967f)) (q (w 0xc5c3384b418ffa 0xa4c30a86669687 0x19ca5a3c2f5168b 0x2d2e1858b498c82) (w 0x2d3634686911015 0x2d3440886a310a1 0x203c34c8856969b 0x1a125a6cb4d109e))) (q (q (w 0x11942434b4f8ba6 0x2d4e2cc866296a3 0x19ba5aac06b0771 0xd0a5abc53707e6) (w 0x10541dc4b598616 0x2d76035811a96b7 0x7225afc0570231 0x7b459c4b61802e)) (q (w 0x2d8e317885c9673 0x121a5b2c69906a1 0x19ca5b3c46501f2 0x1dbc2e64b69860e) (w 0x2db6320867096d7 0x2dbe17f85ab1165 0x2dc61e783d310c9 0x2d625b9c63b0cb1)))) (q (q (q (w 0x8dc3834b5985a6 0x1a345b74b75845e 0x2cbc12d8aba96ef 0x2cbe34c86290652) (w 0x1a22190c7230641 0x28a424e4b798c22 0x42424f4b7b8c5e 0x1a0a5bec62f0732)) (q (w 0x190c3468b6f11de 0x2dfe5a588c896df 0x2aea5c0c6470cd1 0x2c9a5c1c699064a) (w 0x7225c2c2f301f2 0x11945924b87833a 0x16e43374b25894e 0x10cc21f83ca9713))) (q (q (w 0x2e2e3238664887f 0x120a573c45b15cd 0x22ca5c6c4650952 0x17442f74b8f8d16) (w 0x2e4e20386889723 0x7925cac4f10a69 0xa425cbc25b04a2 0x13c43fe4b998c2a)) (q (w 0x2e7617982949737 0x22525cfc3930795 0xb6c1a3489588ca 0x2e8e1cb849a9743) (w 0x71a567cacf051d 0x8a42f14ba5833a 0x2bae5758939174f 0x126a5d4c03d077d)))))))) (q (q (q (q (q (q (q (w 0x325d5c3990212 0x24c0a74bad88da 0x16a428a888e975f 0x3e44d6828e9763) (w 0x91e59982469767 0xe32599c4150a6d 0x1cc43b34bb58072 0x2ee62d08bb786be)) (q (w 0x2eee18681a10535 0x1c1c36281a3053d 0xfcc1f8856a977b 0x1d403e800c977f) (w 0x2cc00e80b080fb 0x2f0e0d582a89783 0x15b25e2c5270931 0x18dc2fd86890b72))) (q (q (w 0xb6432b4bc78cb2 0x2f2e20383a49793 0x13f41e545738ae6 0x2fc09c4bcd8a12) (w 0x188425a8634979f 0x2636361898c97a3 0x2f4e0aa84270a6d 0x154a5eac30f0685)) (q (w 0x1a7431a4bd78862 0x2f6e349890097b3 0x7d25eec0790019 0x7d634d832505e2) (w 0x27225efc6a514dd 0x188c5ec4be18c52 0x142c2444be3898a 0x2ac45cb8ac697cb)))) (q (q (q (w 0x2a02531ca6305d2 0x4140934a818c5a 0x2f9e02083a4958f 0x2fa624e849f0a42) (w 0x2402262c4c517b5 0xfc09449018d2a 0x41424e4bdb855a 0x2fb634889c897d7)) (q (w 0x4b2531c6a314c5 0x2fc60748bef80f6 0x127a5f9c69f0c69 0xe9247bc10511ee) (w 0x127c24e8bf5880a 0x15aa5fbc62108da 0x19d25fcc5bd06fa 0xc941a74bfb8b76))) (q (q (w 0x4b25ffca8517fb 0x2162600c127007a 0x158c2434a37946e 0x185430d86691807) (w 0x1ec0914c05851e 0x8a45454c0781d2 0x302607d89fc9517 0x1222605c465093d)) (q (w 0x2ab44a84c0d86d2 0x6f2556c2750c46 0x146444b4c0f8092 0x1240064c1185f6) (w 0x30562e0866e9827 0xfea60bc77b0e81 0x17041bd83f787ee 0x3066377874087f7))))) (q (q (q (q (w 0x120260dc3570901 0x3d44fe4c1d88ca 0x278625b89e0983f 0x235a610c4b71819) (w 0x19c52e4c23894a 0x309610c81bc94bb 0x284a613c50b0cd5 0xbf44ca4a1380ce)) (q (w 0x30ae0848c0a9853 0xd1a616c4eb0a69 0x154a617c2db1672 0x2392618c4ad0892) (w 0x30ce1aa834f058a 0x120a61ac55b0c39 0xba61bc481005a 0x30e614a828f04f2))) (q (q (w 0x19c261dc1570229 0x1a7c46a49839306 0x226625d8898987b 0x112622484ad0a95) (w 0xdae07b836b0911 0xa5261fc44d0aa1 0x174c33f4c41830e 0x25c4424c438c4a)) (q (w 0x311e2928684988b 0x18ac24f4c498baa 0x313617d866a9897 0x18ac4564c4f8b4a) (w 0x314617d8666915b 0x19a2619cc330529 0xbe43324c538a32 0x5f262ac5b10c86)))) (q (q (q (w 0x16bc3344c578dde 0x53c00e812498b3 0x10e42a9401d81d2 0x1274202849e98b7) (w 0x1884254849c98bb 0x31862d7866a98bf 0x318e24183e30909 0x15aa632c39b10e5)) (q (w 0xb143414c678b72 0x18e445b42cb8596 0x31ae135860698d3 0x1222636c1690aa1) (w 0x12c24e4c6f8a12 0xe7424d4c718932 0x11942548c7098e7 0x2e9c3414c758c42))) (q (q (w 0x31de30f8ba78cfe 0x238249bc19d126d 0x31e623284ab01da 0x31c263dc0931109) (w 0x19aa63ec6090c26 0x14346104a7994f2 0x320621e854c98ff 0x320e21e8365077d)) (q (w 0x3032642c5bb1571 0x22d41e54c0d81e6 0x11a424148b58942 0x2e2e2d28b8a990f) (w 0x31ca644c21b0bf1 0x22d2639c5210206 0x1e408183991906 0x320e10185b6916b)))))) (q (q (q (q (q (w 0x23e2645c4691225 0x1a9446a48f98a3a 0x323e1878340991b 0x324628f864909c9) (w 0x324e1ff84010d09 0x198a64acc710019 0x2041df4c978c26 0x25fe16d897e9933)) (q (w 0x9ac64dc30f0539 0x327e2358c70993b 0x22b2650c23f0be5 0x24c05a4ca388da) (w 0x329e18088c6994b 0x32a632183010549 0x126c03c83ff077d 0x3c448f4cab8206))) (q (q (w 0x32b61d28498923f 0x522649cc930bf1 0x3032657c16101d6 0x12ac46b4c0d897e) (w 0xda460e4cb181e6 0x32ce18382b0983b 0x322a65ac46b0939 0x1e40954c8b81c2)) (q (w 0x2f6e0808bda996f 0x231a65cc5990be9 0x18bc1584cbb8d42 0x16943468662997b) (w 0x1a2c31a4cbf8c86 0x330e19482a69983 0x223a662c50b0901 0xa42663c50b0d1e)))) (q (q (q (w 0x10447b4cc981e6 0x27ba665c62f007e 0x139c33449ef8c5e 0x333e043812a999b) (w 0x642668c6f90351 0x221c14f4cd383fa 0x12741d08bac99ab 0x51a5d6c62b0936)) (q (w 0xa3266bc5110126 0x230266cc18704ee 0x18b415448c18496 0x2556316895499b7) (w 0x337618983151191 0x15ac2b782110349 0x9d407c829099bf 0x338e0ab879899c3))) (q (q (w 0x339617d86a30cd5 0x2e060f282ef1701 0x339e06780d70d8d 0x1b22674c4f11361) (w 0x23e2364c46901ce 0xf2a47cc4ff08d6 0x2f82675c431087a 0x221c14e4be191de)) (q (w 0x80415f81e499db 0xa1a677c6670cc6 0x11ac5e2475d8eba 0xb7432c4bc58c4e) (w 0x49c04284c699e3 0x12c424d4cf38246 0x16cc2b24cf5820a 0x1bbc57d817c99ef))))) (q (q (q (q (w 0x33e638387030d8a 0x178a67dc1f10cb5 0xa1267ec22b081e 0x29fa67fc2dd19f6) (w 0xe42484d018c2a 0xc3c2374d03853e 0x2256253889488df 0x123a682c52319e9)) (q (w 0x19408d48af915e 0x332e665812a9a0f 0x342623284a71225 0x342e2e986251391) (w 0x139c2cc82cf0cd1 0x56429c85f5068e 0xed2686c2430856 0xbc41924d0f87ae))) (q (q (w 0x33661728cd89a23 0x2902689c1510a69 0x2ffc54289ab064a 0x2a1625f89129483) (w 0x121a5ffc0770245 0x1c9c1e14d1586d2 0x130e26188c29a2f 0xa92461c6a11101)) (q (w 0x14643334d198d1a 0x34761ff85549a37 0x123268fc3d109f5 0x34865ab83f10bfa) (w 0x4b2691c4f113b5 0x3fc6514d2580fe 0x22b625988ac9947 0x154a53cc50f14f1)))) (q (q (q (w 0x2aba693c16d089a 0x120a694c465094a 0xfac6414d2b8a1a 0x317e2328c5e9907) (w 0x342a62ac69118a9 0x187c6604d0b8d1a 0x30762538c1c9983 0x328a645c4bf1915)) (q (w 0x1a5c5384ca38966 0x30ae3178c2a94e3 0x32ba654c68d1951 0x59c66b4caf85e6) (w 0x220e281888299af 0x2fda47bc62f11ed 0x12cc45a4bf78016 0x2dbe3148b6e916b))) (q (q (w 0x2902575c62715d5 0xf142294a418d32 0x13d45b8445388aa 0xfee20b83fa88ab) (w 0x2dc627484ef0785 0x300a653c513194d 0x199c3358b450c26 0x3e41808519168b)) (q (w 0x28b449d879e9807 0x67c02b81c89277 0x34b63478938945b 0x19aa61fc697187d) (w 0x1ac08b4d2f87ca 0x34ce23084909a63 0x34d615982b50535 0x8244d1c9a30ad9))))))) (q (q (q (q (q (q (w 0xe042b54d378416 0x2b2622b8ac89a73 0x349a69dc48d076a 0x1242693c5230962) (w 0x180423c4d3d8706 0x35061c3893c9a7f 0x350e313846b0945 0x11da6a2c273053d)) (q (w 0x5fa6a3c4f51316 0x1bac0bf4d4983d2 0x2fbe0778bee9a97 0x353607f80df024d) (w 0x353e25d816f0259 0x28763128a1d0af5 0x354621584271035 0x2b4268ecd1d0a9d))) (q (q (w 0x166c23c847d06ba 0x148c2514ad18ca6 0x14442a84d538c4e 0x13442994d558886) (w 0x81c10885f29aaf 0x356e2fe8c149ab3 0x2b826aec4a51989 0x357e2f685f303da)) (q (w 0x126a6b0c2db0cb1 0x126a6b1c049009a 0x28926b2c03d0082 0x19ba6b3c62b072e) (w 0x1cec1c74d698c7e 0x1cee136886c871f 0x21b622284390795 0x14d26b5c617090d)))) (q (q (q (w 0x23226b6c53707a2 0x12ac41b4d6f882a 0x13043d14d718f56 0x1e826b8cd710952) (w 0x69a6b9c823096a 0x1d4a37dc6c50df6 0x347e68f8d758e7a 0x15ba6bbc4d70a59)) (q (w 0x35c46b94d79870a 0x109440a4d718c62 0x9c09c814c9ae7 0x1b2a6bdc0090056) (w 0x1c603886cb8d76 0x69638186f90349 0x17ca6bec4af17b1 0xdec1da4d7f884a))) (q (q (w 0x28bc5184d81882a 0x360e0b283509463 0xa7c6c2c6030ad9 0x31541924d87833a) (w 0x18bc083849c98ab 0xf8c6974d8988da 0x5bc25885549a5f 0x40c6b281249b17)) (q (w 0x183408282aa9b1b 0x4144f74d8f8c36 0x1c043a884f693df 0x26ea269c4d31b23) (w 0x364e1428287002e 0x1ec56c808f0159 0xc860ee83209b2b 0x27f248cc4b31231))))) (q (q (q (q (w 0x23bc3444d9781de 0x366e1ac893c9b33 0x1d026cec4bf0911 0x4141564d9f8e86) (w 0x368e0ce894c9b43 0x23226d2c0d5022d 0x6740e54da78b3a 0xaa460782aa9b53)) (q (w 0x353e0788d4e981f 0x1a026d5c3810769 0x1940e54dad8c4a 0x36c60358a769b5f) (w 0x124a1c7c6c7071d 0x36ce316857b06f2 0x181a6dac02d06ed 0x1d0c3034db788c2))) (q (q (w 0x36ee07481229b73 0x28f25f6c62517d9 0x4140954a3d8092 0x57c49681249b7b) (w 0x370628685509b7f 0x35726e1c9c50535 0x119461b4d5d88ca 0x13c44b54dc58a16)) (q (w 0x37260ab83449b8f 0x372e0ce8b31124d 0x1ba51bc381146d 0xe2c533406f8d96) (w 0x299e37787028d97 0x373631d84ed0ca9 0x2cc60ce8b310535 0xa826e7c60f0519)))) (q (q (q (w 0x1ac0e64dd1833a 0x127c5f381249ba7 0x375e02683a49bab 0xd1a6ecc5bf1191) (w 0x18e432b4ddb8506 0x377e1878c849bbb 0x49a6f0c0d515a9 0x107c2fa4de381da)) (q (w 0x379e039812a9bcb 0x6426f4c0cb1779 0x9b41424deb8056 0x37be138829a9bdb) (w 0x19ba591cb231641 0x1d242174df18b8e 0x1d260668116885f 0x10741dd83d50a71))) (q (q (w 0x37d61858b6c9be7 0x37de1f88d5b0919 0x5726fcc1930551 0x8346d74dfb8dce) (w 0xf0c374815c9b5f 0x37f6032842c8dd3 0x15326ffc06b0775 0x8340e5444b8896)) (q (w 0x1c0c0cd86be9c03 0x381611f83409c07 0x14d429b84eb15b9 0x18f416a86569c0f) (w 0x382e1e985a29c13 0xd02706c5c30e05 0x17b2707c2db0476 0x14e2708c5f303da)))))) (q (q (q (q (q (w 0xd44ec4e1389de 0x1bfc37b49d9806e 0x19541e885ec9c2b 0x38540d34e178b36) (w 0x2b742cd85ec834f 0xc4418587069c2b 0x386e01184889c33 0x387635285131899)) (q (w 0x15b24efc0f713bd 0x16ec50a8e1f8bf6 0x388e0ce8a369c43 0x1c0a712c2150be5) (w 0x68c3654c5798ae 0x83410a856c8d97 0x38a607881289c4f 0xa12715c19f1af1))) (q (q (w 0x38b61a0894d0382 0x333a717c1f30be9 0x5846f14ccf8966 0x38c60be88c49bc7) (w 0x45a719c0d70d7d 0xe40e54e3580ae 0x38e600d81cc9c6f 0x17d271dc68f15ad)) (q (w 0xfd45244e3d8b36 0x13e2720c48d1c7f 0x71a27cc73d0ea6 0x13b45b94753841a) (w 0x73410381a89c87 0x14441e54e458392 0x1a846534e478a02 0x1fe465487fe994f)))) (q (q (q (w 0x392631e86569953 0x72a725c1690f7d 0x1ae26a4c1c91a92 0xc721d7c015075e) (w 0x1c8438d82df03ae 0xb82726c6bd0d8a 0x3543d947198e32 0x29e42d284509c9f)) (q (w 0x394e28f83ca9ca3 0x71a476c0eb11d9 0x392272ac20d02fe 0x168c2f64e4985a6) (w 0x1a941aa4e578472 0x34441a94e5985ea 0x33443814d1186aa 0x396e47687fe99a3))) (q (q (w 0xaaa71cc0151c71 0x2a6c5fd4e5d8652 0x2da41554a9b9c42 0xaaa72fc6090c6e) (w 0x395c2f94e619432 0x445b04e5787ea 0x4400b81cc96c3 0x399634788da9cc7)) (q (w 0x1dfa733c27511f5 0x396c3d7416d82da 0x39a60b78e589cb7 0x39ae0ba82d70515) (w 0x19cc1fa863f0785 0x7b40e64e6d8cea 0x2d261898b489cdf 0x39c6135817510f5))))) (q (q (q (q (w 0x1592739c6370ccd 0xacc3394e758b62 0x8442f84e778c82 0x39722f8c2330396) (w 0x58c2614e5d8c52 0x39e631482b08987 0x39ee11c82330e05 0x39f627a84ed0e81)) (q (w 0x37b273fc513102d 0x1bf40d44ded85aa 0x1bf61bd83810786 0x1ae2740c1c30775) (w 0x1ae623c847b07aa 0x2312741c5130f8d 0x196a742c0d702f2 0x17fc32a4e8787ae))) (q (q (w 0x3a2e0b089669d13 0x231c1678a031581 0x144c2614a038b4a 0x11ec1ea84f88987) (w 0x169467244f988f2 0x3a361eb85f499cb 0xf0a669c02719a5 0x2bf2746cadd1d1a)) (q (w 0x1ed257ec6290652 0x174c6d64e8f8c52 0x18a419486829b5b 0xe0c02d83b69d23) (w 0x3a5635087c29d27 0xd3a74bc7310de1 0x17d20fac16f03ea 0x2cfc3424e99847e)))) (q (q (q (w 0x28ec2b785b90c06 0x13fc1e54e9b833a 0x228c3d94e9d8a1e 0x3a7e0f8817e9147) (w 0x17b42e882330be9 0x3a8e44f87989d43 0x18a41948a7f181d 0x8b41a54a7f84ea)) (q (w 0x3a961868706981f 0x2ff2681c26b1a05 0x344412582551356 0x393e72787989a23) (w 0xd3c1aa82550649 0x15602a83b89d4f 0x3aa631488ef1575 0x3aae19288c106a5))) (q (q (w 0x3964756ccd91181 0x3abe59a83449cb3 0xa12758c2d90cb5 0xb5c3834eb38bfe) (w 0x3acc32c4eb585a2 0x3ae62c587c29d6f 0x57c3bf4ebb8f72 0x3afe2c987b89d7b)) (q (w 0x2642450c2ef1141 0x23bc5e14ec1830e 0x23bc4d688b09787 0x6bc47d48b1865e) (w 0xb9c17b8eaa91f7 0x2282753c69b1d4e 0xa0472748a18d1e 0x3aae0b487b69c9f))))))))) (q (q (q (q (q (q (q (q (w 0x1ae2761cafd0f6d 0x13c43e34ec58036 0x3b260ac89849d8f 0x23ea765c3c106bd) (w 0x160c3e048fb84ea 0x11141e54ecd8702 0x3b16762828a9d9f 0xd12768c5bf0be5)) (q (w 0x32769c30d046a 0x1dc0ea4ed5817e 0x18b45474ed7835a 0x3b6e4a289909db3) (w 0x1b1a6cdc35d1b35 0xa4a76ec0cd01a6 0x170c3384edf935a 0x3b8e1e883ba9dc3))) (q (q (w 0x1542772c1f10509 0x1ab44b34ee7886e 0x3bae58c83409dd3 0xed24abc6ff12ad) (w 0x39841994eed87a2 0x1c52777c275136e 0x3bce10a8ef183e6 0x265a77ac1e71191)) (q (w 0x11342aa499782b2 0x17642fc4ef78d42 0x3bee1e983b49df3 0x39a277ec5bb1489) (w 0x296a77fccd91182 0x16c40f24a5b8602 0x3c0e0b2834a9e03 0xa52782c4f108f1)))) (q (q (q (w 0xf0a783c0eb135a 0x166c6d34f099dba 0x1f82785c63b1b4f 0x8443384f0d85f6) (w 0x17d41f985ee9e1f 0x3c4e11482ee9e23 0x2f22775c3111dd5 0x45a78ac2d91336)) (q (w 0x32743da4f1780b2 0x3c6e00d8ad49e33 0x3278ec4f1125d 0xd42b74f1f9466) (w 0xe045054f21876e 0x13b44644f238b76 0xb3c56d4f2589ea 0x3c9e1068b0e95b7))) (q (q (w 0x3cae4468f29853e 0x3cb60aa842b0a71 0x3cbe2ea85a70bf1 0xab2798c4430aa9) (w 0x5a47534f3381fa 0x58451783549d4f 0x3cde725834e9e6b 0x24fa6a0c38b1a81)) (q (w 0x18fc50a4f398346 0x3cf621585f29e77 0xa1c14482d702f9 0x3d0620983b49e7f) (w 0x2282752c3091d49 0x110c1e548a18a26 0x2b567628ad49e87 0xacc762c1ef0e31))))) (q (q (q (q (w 0x3d1e1878bfa9e8b 0x199a7a4c33f0be9 0x5e47384f4b85de 0x3d360ce897c9ce3) (w 0xd541a7821b03f1 0x3d4611681cc9e9f 0x29ea7a9c0270289 0x31543414f55884e)) (q (w 0x1a042058ad69eaf 0x163c3dc4ad78c86 0x3d6e17a87b29eb3 0x3352683c1551a0d) (w 0x70c08b4f5d833a 0x3d7e135829f1326 0x8941534f6181aa 0x3d9611285e29ec7))) (q (q (w 0x2a861348aa11389 0x19ba7b3c9651165 0x2e2c5cb4e739ce6 0x2ac42ee8bec9ed3) (w 0x1a443e44bed98aa 0x3db635187c29ed7 0x2f82459c5af1165 0x3dbe17783030bae)) (q (w 0x19a27b8c5890f89 0x22e2283c6450a0e 0x17741774f738a26 0x17745f04f7597c2) (w 0x106e20d853697c3 0x3dde03281530235 0x198a780c6471e01 0x153a7bcc5af0a36)))) (q (q (q (w 0x368a729cd1d1ca6 0xc443af4f7b861e 0x3dfe0ab8b5c9efb 0x19aa7c0c1670165) (w 0x3c0617786671e02 0x19aa7c1c2291141 0x16d617781e50b6a 0x15927c2c86d1781)) (q (w 0x57c0914f8783f6 0x3e2e02d89789f13 0x1f027c6c23f1afd 0x8d475a4f8f8afe) (w 0x3e4e2898f009f23 0xfb26ecc5bd1bb1 0xd9428d84410126 0x5d414243658b5e))) (q (q (w 0x26fe07489be87db 0x72a7cac4df0271 0x1cc0064f9780b6 0x359e2568d669f33) (w 0x35f26a1c5271a85 0x12ac4f74d7d8c42 0x365e13a8d9693df 0x349a6e2c4a51b89)) (q (w 0x1a842614d278d2e 0x36663148d988987 0x3dba774c1691dd1 0x1a6c0fa4f6f8d1a) (w 0x34de0d08d3683eb 0x1bf272fc6151cbd 0xacc72646fd8706 0x233e18088ce9c9b)))))) (q (q (q (q (q (w 0x3e414a85191809 0x15742404c058602 0x142c33184b90c1a 0x285e34e8a170c12) (w 0x36521d7c037075d 0x3de41e54d9582d6 0x107c031893c9f37 0x3e7611f87c2927b)) (q (w 0x46a7cfce9d197d 0x3e8e0a98fa180ce 0x3e9630486150561 0x3e9e2e085bb071d) (w 0xeda7d4c1f30bdd 0x4c249ec3b5127a 0x26242e842b7856e 0x3eae0bc82889313))) (q (q (w 0x2f5a7d6c9090255 0x3ebe7298e9d0a4a 0x1f027d8c07b0249 0x2f8c3da4fb3833a) (w 0x8ec11a87089f6b 0x266e19d899a9f6f 0x3ee630586190555 0x2bce4a28af303c9)) (q (w 0x123a7ddc26f0511 0x3ef620c873f09a2 0x1f127dfc4590f75 0x14646264fc18afe) (w 0x225e5f68896989b 0x7e61a8824f03f1 0x1d963218765111d 0x3f0e3c982fb03f1)))) (q (q (q (w 0x14da4eec30713b9 0xfd41c74d219a42 0x124c7d388ae9f8b 0x3f1e0da81e49f4f) (w 0x38641a18f910689 0x1d7c1838ee09f23 0x39160bc8e449f93 0x1ac7e5c5810f71)) (q (w 0x23407b814e9f9b 0x1ec47e681169f9f 0x3f460bc86c49f9b 0x3f4e0f881e90be9) (w 0x7927e6cfcd0f31 0x190c68d4fd58436 0x3f5e11d8e189a37 0x1a3c33182011ee9))) (q (q (w 0x80628588b90c86 0x3dd61a18fd7068d 0x3f327ebc26f0171 0x75c75a4fcd8b06) (w 0x1b147bacf911eea 0x3f6613682869f23 0xc1c2bd861919b5 0x22bc43383790b72)) (q (w 0x3f6e316848f0926 0x31427eec4610df5 0x3f7e28589e10c26 0x335424783151fb9) (w 0x7a41a34ced99da 0xf2a7eec2d70516 0xe42494fe1948e 0x1afa7f2c29f1fc7))))) (q (q (q (q (w 0x14647a54fe780c6 0x3fa61fe83ca9e97 0x3fae2858c210f71 0x184431b8b891b65) (w 0x3e4c0da8fda9713 0x15c7c84db38f6a 0x3e4606580d10226 0x3dd26d9cdb30f7d)) (q (w 0x3c027bacd6d1f7a 0x3dd43e14f93836a 0x1edc0ab89690a6e 0x222e265888a92d3) (w 0x222a7bac1570685 0x14bc24585190b0a 0x36cc7e680c912d2 0xeda445c4590f76))) (q (q (w 0xfd45b549699592 0x2b2624988af0ef6 0x8fc50481931fb5 0x1edc3d887c30f72) (w 0x1dec3f74b6b8b02 0xc4418585810e06 0x73414181750682 0x1fe43e6823f1f22)) (q (w 0x3f340688b6b0fda 0x1a843df4b6b8b06 0x123a5b5c88b16d6 0x132c4708db388ae) (w 0x3ef6064848b1f23 0x14bc35a85850a5e 0x222c5b587bb0cda 0x121a2c2cfcd08b2)))) (q (q (q (w 0x313433386130aba 0x3d3a445c2fb0a32 0x3244454b6b82d2 0x3452445c5851f9a) (w 0x1eea7f6c48f08ae 0x3ef2445c4591116 0x1a9428c80c91fda 0x1aec1ea89409f7b)) (q (w 0x10944fd83831bfe 0x250606580d112f6 0x3f3422c8fbd0f75 0x28122c2c5851116) (w 0xeac0358ad30996 0x1ac02b8fc49117 0x281608c8493115e 0x219a2c2c5850f65))) (q (q (w 0x2b24457848f042a 0xc547f186fa9593 0x3ef6135888d053e 0x39ec0e681131409) (w 0x202c0cd8e710d7e 0x223464e829f0626 0x32c068826b1f7a 0x12502c57d0ace)) (q (w 0xa845718e630336 0x1fa42c187cb047e 0x1f842be830f08b2 0x1f2e2c28fcd140a) (w 0x3cda502c17519f1 0x33e63df852f0d4a 0x33b41c789411591 0x124c4578fe507ea))))))) (q (q (q (q (q (q (w 0x223418382fb19f2 0x32c068826b08b2 0xbec3528b6a871f 0x1f2c2b3838e9283) (w 0xe3e3d98fcd0b0a 0xe3a2c2cddb0399 0xc2c5ba438f8afe 0x1f223e5c3470686)) (q (w 0x1ed41c787bf0402 0x28161358a048403 0x1bec681838312d1 0x44c19d8285140a) (w 0xa7c06580d10192 0x2234186830904d6 0x1ac02c86fa92d3 0xa7c18689690232))) (q (q (w 0x32c0688811111a 0x17744504ac984d6 0x1a3c44683071392 0x159c28c8ac90c4a) (w 0xc3403586fa9143 0x34f4446829f0232 0x201c470896908ae 0x122c28c88a10996)) (q (w 0x3441c780c90ace 0x9ac1d58fcd0196 0x14644a088429143 0xe3c10088a11822) (w 0x3d2a100c4590f76 0x190c28c876517c2 0x228609a83ca8ecb 0x3241008feb0f7d)))) (q (q (q (w 0x80622c87bb1f9a 0x239a470c38f0f91 0xeac7c848e79ede 0x80429780c90916) (w 0x1d4c75a49419f9a 0x37241a386c50506 0x1ee23a9c23f00ae 0x1d4c3d849698b0e)) (q (w 0x32c06881570232 0x25044b487c30f6e 0x23847e682011822 0x1d92100c4590f76) (w 0x8041c787c90d1a 0xc1c44687b48ea7 0xe3c3a987c91a16 0x80622c87bb0402))) (q (q (w 0xe3e1e283c70a55 0x1ecc100c57f0401 0xa401180ae8ea7 0xa140ba87028ecb) (w 0x156214805491c3 0x3624a0c45f091d 0x3832367c6bb0d9e 0x107c2fa85f30b3e)) (q (w 0xa122cfc7411cf6 0x1e624b4c6cf002e 0x118424747538ea6 0x2dae30282849593) (w 0x1b3a5f0c3830925 0x398c5f08ced9592 0x6544a64cf9847e 0x104c74c4d03862a))))) (q (q (q (q (w 0x376e33185550b32 0x38367358f7d0681 0x13a73dc0291109 0x3cde1cf857b081e) (w 0x12ec0768db3155d 0xc4c14e4f4b8ea6 0x39c61358afb1ce2 0x3d0a7a5cf4b0f7d)) (q (w 0x142c2aa8d1d1106 0x220e0b186a10976 0x26727beca190e51 0x2e224b4c26b12d2) (w 0x2e2628c86671f26 0x33e473180351f4d 0xa2c0e681c704de 0x12027c8c23f050a))) (q (q (w 0x2b5a7c9c50308ce 0x324c2954ad798aa 0x32fc34285030cc2 0x180424645038bae) (w 0xc945cb85028a57 0x122c17c82e91562 0x109c3dc45038a5e 0x140c1524c558efe)) (q (w 0x60414645038c86 0x77c0f083349927 0x2fce2608bf2866b 0x31427d3c4670c39) (w 0x184c2404fbd8a32 0x121c0648a029f8b 0x15946f584869f9b 0x2ac45cb8ef89fd7)))) (q (q (q (w 0x147c62142e985d2 0x3be6079828e9887 0x3fb62f0832b188d 0x177c0db839f0af5) (w 0x61c30a828c836f 0x152a1cfc2f511aa 0x3312218c4b70862 0x309c333855d0c26)) (q (w 0x14944b24c278a16 0x325c6624cc7998e 0x325e285890d12ca 0x45a613c4b9184d) (w 0xc4c3834cc58192 0x3fc60b58a629fdf 0x1eda7f9c22f0689 0xc447f945038a06))) (q (q (w 0x140e28187c89fe7 0x313440488771001 0x16947e6857d06d2 0x3d02626c8810c26) (w 0xd5c2fc87e30eee 0x15f47f58b970b16 0x231c2d282f505f2 0x220432386130c22)) (q (w 0xbe460187e085f3 0x18dc33785b9189a 0x274a17cc5031102 0x3da42fc42e985d2) (w 0xa9431b866f0b72 0x104c3db85a505d2 0x140c17c84e70a66 0x1f6443b87d085d3)))))) (q (q (q (q (q (w 0x21640e18b6a85f3 0x20841c083b7146e 0x8b42fc45039096 0x1dde29b83470826) (w 0x1dfa21dc43b0efd 0x10ec2fc8f0104a6 0x19bc2dc877702b2 0xda448682f90a06)) (q (w 0x32fc2be8fcd06ae 0x191431b86130b4a 0x1ecc46382cf1102 0x1efc17485191806) (w 0x7e60b581f884a7 0x1f0a174cc030fd1 0xbd43db42f984a6 0x140e17d87b68877))) (q (q (w 0x346a3bbc3011e19 0xc5a3f0c7c90a06 0xaee5fd8a150576 0x123a440c63716a5) (w 0x2d4e50a8a378bfa 0x2dae1b484bf0901 0xc1c0fc87931aa2 0x199c30986370ce6)) (q (w 0x313629a853709ce 0x206c2658b1116b9 0x3f0a68dc7a90c62 0x34540648d07160e) (w 0x16c43098a191a36 0x1fe4273866b0cce 0x8044228f4d0a6a 0xba43d4848b0502)))) (q (q (q (w 0x1f8428187b1189a 0x7e43c4420184a6 0x7e6333861316d6 0x7e43e08c030ea5) (w 0x18dc50a8673060e 0x14d44c284e70cce 0x140c3f082011302 0x8060dc8cda83f3)) (q (w 0x94e0a885191e9d 0x2c4a174cfc50ccd 0x6dc1e547e1845a 0x6747104985801a) (w 0x7e428182529627 0x3f4414241f98f6e 0x3a94564826b1fca 0x7e456f87b084a7))) (q (q (w 0xfb2281c2f9059e 0x2722129c25304d6 0x16642f785b91d1e 0x146411f87c9111e) (w 0x8fc1a0830704a6 0x94e60182cf0f66 0x16ec54e8e0b0be5 0x2f8467c8e0c9393)) (q (w 0x3f2c3e04b6b847e 0x1da44e48b6b189b 0x193c7c881750e12 0x94c1888b4b08b2) (w 0x55c3d8823f0682 0x7e416782f90a06 0xc82129cc030f66 0x190c3e44503842a))))) (q (q (q (q (w 0x272612985190cce 0x22dc3da8b890f81 0x199c73986370b76 0x94c17c89c90a32) (w 0x2a720fcc7bf03f2 0x13ea129ca151102 0x17c4e642f99aea 0x22de3a988089103)) (q (w 0x38845fd820d0575 0x272635187b68577 0x173633782150b99 0xd825b5c5fd10ce) (w 0x10944bc83b500c6 0x17440eb8ae092f3 0x1db44bc83811d42 0x357c38087050e56))) (q (q (w 0x3dac3db45d1884a 0x25e64fc85368edb 0x12fc4fcc0ed0911 0x33e64a08d1e9713) (w 0x14d429b876d1a42 0x14bc0fc84590c9e 0x1dec3b7476d9ada 0xf645698ea100c6)) (q (w 0x117c24385d106ae 0x34ec1c0837b08ae 0x123c212853309ce 0x174622c864f01da) (w 0x56a3b7c0f30f65 0x297c03186bf0dc6 0xbe41ea8e9315a6 0x165a3bdc45f08c2)))) (q (q (q (w 0x5cc52fc5650ab6 0x17d40e683570b32 0xeac120806914f6 0xfec3bd848e94f7) (w 0x3db421285330ba2 0x4443b684590c9e 0x123e29781f90f62 0x174638086df02b5)) (q (w 0xeda247c48f0f6d 0x21641c084571836 0x1d4c6d98af68edb 0x14643b688450ef7) (w 0x132c3ed87a900d6 0xeac2458631091e 0x1f6e29781f90d46 0x1f6643b877b0fb1))) (q (q (w 0x212c60dc0f90ea5 0x122c3d788771116 0x109429984e70a5e 0x12242ae8c529a0f) (w 0x1d4c57b80f90c26 0x165a2aec7a705f6 0x3c8c2ae888b1836 0x1a8c29984e71a0e)) (q (w 0x7e434887d9084a 0x14bc24586310996 0x157624787db0756 0x1db43ecc57d1011) (w 0x22da3b6c5191016 0x25ec445838101f2 0x1e7403585190eda 0x123c265855d0f9e)))))))) (q (q (q (q (q (q (q (w 0x14bc318848b0756 0x35a468b82ba891f 0x15762dd8b1310b6 0xda425f851913f1) (w 0x1ee23edc8210edb 0x15923b6c48f0eda 0x17f42ae485b8c2e 0x108c552455d942a)) (q (w 0x20622aec5bb0aba 0x146417d855d0ef6 0x1f44410881b0996 0x1a8c34886310916) (w 0x7e23bdc52f03f2 0x7e2445c52f1eda 0x1f0245bc52f1ed6 0x36cc24349f98ea6))) (q (q (w 0xbec2ae89f901f2 0x222c45b83690f62 0x14643b6848f0ef6 0x2f741df448f8f6e) (w 0x1db64c087b88abb 0x348420a858b1041 0x14dc22c864f05f2 0x1a3429a89411ada)) (q (w 0x7e629781f90f86 0x35b40fc841919f1 0x116432785350a6e 0x118402d86ba83f3) (w 0x1d4424683b9002a 0xbe427d837b1b02 0x1dee2be87c089f7 0xf541da888b8702)))) (q (q (q (w 0x1164327853309f6 0x3f9c1db48b78f62 0x118424383571d26 0x3b4445848d08ae) (w 0x22dc20a841d0e82 0x1ee428c89410f62 0x13ea445c7c30b16 0x14cc74c83d91282)) (q (w 0x13ee22c864f084a 0x1ee445bc3691b39 0x1ec444584fb01da 0x7e46718519091e) (w 0x242409441f9891e 0x13ee2c681f8891f 0x34ea445cc410f65 0x14cc27380ed1d9a))) (q (q (w 0x7e427d87c3084a 0x7e675f81f889f7 0x139c29c44fb89f6 0x2a9660287b293f3) (w 0xee41da801506c1 0x2f7676187b495ef 0x1b43668d330d79 0x1b2c1da83b9002a)) (q (w 0x18442bd4c1b8702 0x314e00b817c9883 0x33e606880cb0d8d 0x27640088ac90009) (w 0x2512683cc3b0232 0x18a413a82ff1786 0x1f0443b81f89787 0x303a0fcc4fb0ea6))))) (q (q (q (q (w 0x30140fc44fb85f6 0x1ee471187c083f3 0x34561c089a6981f 0x1ee268bc1f90f7d) (w 0x3faa68ac3571a2a 0x34543e04d1b9f0e 0x184c3d887991a36 0x169465d88c30c22)) (q (w 0x300c68b850b1106 0x18462c58d170d42 0x66432082391615 0x388450a82530576) (w 0x18c4308859684a7 0x220e35287b68577 0x732601c1511e9d 0x7c42168347014e))) (q (q (w 0x1c14570874b03e6 0x2a7465083d31bee 0x29e2dd823f1ad2 0x389a68ac0ed0905) (w 0x37f40e64d1b8c06 0x2b8438281f10e96 0x2a742f983d31bee 0x94a3a5c5bb1ad2)) (q (w 0x10c41e542539626 0x12dc1b48f93198e 0x278430986630b5e 0x2042663c50b0863) (w 0x1f0c66382531f7a 0x220c28589e10c26 0x8fc48e8dda84a7 0xda417482cf0f86)))) (q (q (q (w 0x142c4f08613096e 0xaec3d88d1704a6 0x2e243d442e98c22 0x1f6c3d7491d86d2) (w 0x7ec6f547db8756 0x2a742cc85650cd2 0x8fc1b482810fb6 0x29c3f587ae83f7)) (q (w 0x1164327891d03f6 0x184c61083ab03f2 0x94c28589e10c2e 0x8fc3a587c8814f) (w 0xba434780a70f86 0x193c3d88d1704a6 0xaec1d5861103f2 0x7ee01f82b0814f))) (q (q (w 0x2162053c0a70f81 0x7a454e425395de 0xba606581148577 0x112a308c38b0925) (w 0xe2c505444b82ce 0x1d2e2fd8d388717 0xe043e185bb1415 0x3bfc40547db8f72)) (q (w 0x2d4c3e147e98fd2 0x24418182048fd7 0x1a3c21887b8923b 0x1f2468b88770a16) (w 0xb5c7728a9c8863 0x1fac2184aef8476 0x1eca053c0a70b1a 0x29c3e04187830e)))))) (q (q (q (q (q (w 0x10c61888340814f 0x2a9e4a28aa715e5 0x158e33485630525 0x7e605381f91e95) (w 0x7e4285843b1689 0x10ee68b88831a2e 0x792579c3750ac9 0x19142d785b1130a)) (q (w 0x323433586090c8e 0x220c3db855b05ea 0x142c21d80e701f6 0x10ee0538d1703f2) (w 0x158c00681b71289 0x11a42338375121a 0x2f9430686130c36 0x156c25d80f31132))) (q (q (w 0x63c57940f38a16 0x158e18081f8836f 0x1e640358f9d0399 0x32ec14a81730f62) (w 0x7e4079850b0ac6 0x3e40538d170876 0x29c2c187b903f2 0x178a053c0a70b02)) (q (w 0x8942bc80f3880e 0x1a143098fa50946 0x22b20fcc6290d06 0x12b424c443b820a) (w 0x59c2a845638a46 0x22b66eb82a69107 0x2a344c8855f171d 0x11942528498930b)))) (q (q (q (w 0x2d1625a8cc095e7 0x11e25c7c46d17d1 0x34435f49339266 0x2fa60ca8e0297cb) (w 0x323635f8e7d0d9d 0x207a660c9210f91 0xf5c2d04cc78b16 0x14ae2958bbe9a2f)) (q (w 0xa7a5dfc1590a6d 0x9ac06580d117d2 0x29861108a609a3f 0x199a690c68f15d5) (w 0x1ef209ec8f9027a 0x191409e88f988b2 0x201209ec4ff0a9e 0x1392699c803014e))) (q (q (w 0x19142338aaf0276 0x13fc2a787bb09fe 0x29c3dd413b827a 0x2b52272c7bd027b) (w 0x1dfa56ac60504de 0x35a63db8d3982a6 0x4f26bac04d0561 0x13fc6284d9d88b2)) (q (w 0x1f12628c6a50c8a 0x285c3e24ddb8972 0x12626f5c7bb014e 0x148464b4df78726) (w 0x11942528dc516f6 0x1eec3528c510f7a 0x387c3384b7b9bd6 0x2dea6f5c5bb192f))))) (q (q (q (q (w 0x12b46fb4b7b91f2 0x31441e54df78a42 0x26a6fece1d0b5e 0x2f3c0a58149004a) (w 0x154421c83fd0946 0x184c3238dfd0a42 0x5a433385af0b62 0x314435282fb1c3a)) (q (w 0x15ea012cb7b0c5e 0x1f425bdc55b1f8e 0x1ee23c0c7811276 0x923e8c11700d6) (w 0x14845eb40258a26 0x185c2bd4bcf895a 0x34b25ebc62b0932 0x5cc0e64c518c4e))) (q (q (w 0xf7c1ed8ac09c07 0x9ac14281730796 0x394433543db859e 0x362c3528d1d07b6) (w 0x5bc258854f0a3a 0x29ec3fc43db8d4a 0x1fbc3e687850886 0x2f4401283db0796)) (q (w 0x14746c584131a3a 0x1a940b784b10a9e 0x11141edc5130f66 0x147468e8d8b0796) (w 0x1a940b784b10a9e 0x2b0621c8e9c8f9b 0x5bc2a985210795 0x13fc28786a50962)))) (q (q (q (w 0x1f3456083da89ff 0x316a1edc7cd09fe 0x99c74e84ff8a42 0x3da41a78f4f0436) (w 0xf6c73482f51422 0xf6e35284b102de 0x1f36352825f1215 0xf6c352824b1215)) (q (w 0x2b0628e813a9423 0x1a942588ab114f1 0x2b0450883cb02de 0x1992508c4b10d4a) (w 0x1e143fc8ac30b32 0x316e183888d0fde 0x1f8c3f48ac30f05 0x3964012833718b6))) (q (q (w 0xd54116834f0f9a 0x19942cc8a4d07b6 0x1a942588a1102de 0xd541a788c1058e) (w 0x5bc35283db1562 0x92c53081d4858f 0xb1c03f8d250056 0x126c08180ff001a)) (q (w 0x2844290855307fa 0x1a94258816f07b6 0x12c45608fe08057 0x1a940b7802b179e) (w 0xb1e56083ca8057 0x158a1edca47179e 0x2b945e745638c4e 0x127c26e852c8f07))))))) (q (q (q (q (q (q (w 0x170433a44dd8936 0x125e24b83a68f9b 0x1f8e08c80110229 0x38ea3f4c2371741) (w 0x1ad2508c6270a46 0x298633586690c86 0xf0a1f6c2dd07d9 0x3e46114ac389d6)) (q (w 0x9f408380c695cb 0xd449f40c788da 0xa843f1811904e2 0x1f8e5718eaf053a) (w 0x34cc49fc4591009 0x308e2148a7a9743 0x316e38487690b45 0xa0416787e5051d))) (q (q (w 0x34ce31e8f0a9a4b 0x17b2705c2d90681 0x2ec0864e0d9bb2 0x38860a989f69c3b) (w 0x209271dc45f10b1 0xa12728c459014e 0x3ab40ea4e6985b2 0x39f62948aec9ce7)) (q (w 0x3a3e291887f0ac5 0x1232756c4b10aa5 0xf547764eaf88be 0x31462918c509d7f) (w 0x4144f78bf5093d 0x2fd625584650c5e 0x3462761c5af0ac9 0x14446404d198c86)))) (q (q (q (w 0x316628d8c589903 0x15c2719c0cf1c65 0x11e2766c1a3070a 0x3bfe0678eed88ba) (w 0x11e2785c3a50945 0x148c7564f0d935e 0x29dc5a84ead8d36 0x91253bc0c90226)) (q (w 0xc4c5b64b1f963e 0xd642cd88649e83 0x3d3e08584a29e97 0x3dae29a84e71839) (w 0x2ed62b68bb50ad5 0x19462ff8651050d 0x29aa7b6c50d0911 0x42c24e4a6b8a46))) (q (q (w 0x90c0a983469f0f 0x2b962868ae49f23 0x18e41878983191d 0x3544a084f69307) (w 0xca434247558eaa 0x189c1d28f87080e 0x45a7c3c69b0a46 0x12bc24c4035806a)) (q (w 0x13d47a54f938c42 0x33406986c49e97 0x3f0e25284849f7b 0xd527e2c06b1b49) (w 0x14ca7e3c34f11ca 0x148c7c94fcd89e2 0x29660648a589f27 0x3db27e8ca8b16f5))))) (q (q (q (q (w 0x14846384f6d8976 0x3f9e28e8c709fc3 0xf2a452c16f1149 0x156c1cd861d09c6) (w 0x3fd613a89fc9fd7 0x3fde364846913e1 0x4ea7fcc6491f4d 0x1704524413b8d1e)) (q (w 0x3fc48f800c9ff7 0x247e255849d18e2 0x1af247dc10111f5 0x5644fb4ffd8196) (w 0x3ffe278885693ef 0x197630a865d051d 0x14e2800c37b0e7d 0x2b2801c41d09e6))) (q (q (w 0x594802c0b50806 0x40261278a2ea00f 0x382a805c23f038d 0x14247f4500d847e) (w 0x403e2a7855309fa 0x126a808c57d1095 0x2e1a809c4070816 0x32c5f2501580d6)) (q (w 0x18ac1cd8a2297cb 0x3cc62848f309447 0x405e0f981ed068d 0x223280cc0590231) (w 0x2fc0a2501b860e 0x136c09c501d8176 0x407e16a8be889b7 0xc82810c26b1cd1)))) (q (q (q (w 0x12dc2a65023841a 0x51c160814ea04b 0xf3e1e783608583 0x32d2813c0ed1a55) (w 0x1a9c2a550298a3a 0x1414241502b886e 0x3db60768f6ca05b 0x120a812c50d2049)) (q (w 0xa2a817c46901ce 0x2752818c1eb03d2 0x300409684830046 0x27560b1850d1eda) (w 0x120a819c0bb1a11 0x40d623884e70fca 0x3112637c36f18dd 0x492622c3c70a22))) (q (q (w 0x8ac051503781d2 0x287e50f86808457 0x1c12204c40913d1 0x3e4a4f4c7371e76) (w 0x15ce3098c7d0ae6 0x3cd279dc27117d1 0x1c527c9c161158a 0x17d281cc313062a)) (q (w 0x4024191503b8472 0x2ac47b443239486 0x327c1d2425184a2 0x103c1154a43978a) (w 0x18402c86be8457 0x11942558498881f 0x2fae3178bea9563 0x40e2439c87f10e5)))))) (q (q (q (q (q (w 0xff44394f69861e 0x1cbc57b43fd8802 0x946351825090e7 0x3d5a56bc62715ad) (w 0x2b5a7abc6910c4e 0xa8c2514ad78d22 0x2be44e942a38c36 0x3482804c465183a)) (q (w 0x189c5954d218a46 0x360e1318d829657 0x2cae2ea85291655 0x5fc1ae801708f5) (w 0x271e1ac89c6a073 0xed22e6c5cd0ce5 0x40f620a866f07ea 0xed41dd80370721))) (q (q (w 0x410620a8532a07f 0xacc32a8ef31491 0x3bce31c88611242 0x312a821c6271705) (w 0x55c5ea4c4b8742 0x9f408382ac97ab 0x3c455a50458c5e 0x386e0788e1a956b)) (q (w 0x2d24efc50d13bd 0x23ca823c16b04c6 0x18ac24e48f381da 0x412e07b8888a093) (w 0x24d663a893518bd 0x3bca62fc5090795 0xd82779c53502ae 0x7ac1a2504d8e5e)))) (q (q (q (w 0x55c18787e317aa 0xee41e783b68fc7 0x2e9e3248ba6a09f 0x2d3a828c37516a1) (w 0x244424b4f8d32 0x2ec63468bb0a0a7 0x1a0c67782291271 0x24d45c64cef8c86)) (q (w 0x24d623284a9186e 0x33ba82ac1670a99 0x1a40ad50578d1a 0x416e1878deaa0b3) (w 0x311282ec2290bc9 0x417e0b1800901d2 0x2a8c06f818b1295 0xa41f38376a0c3))) (q (q (w 0xdde0688ffc8053 0x18a434486150551 0xfc61f8852a87cf 0x75415f81f71fa9) (w 0x127c1de8be6857f 0x118449e43bd98ba 0x17fc1f6452b88be 0x4c462493d92fe)) (q (w 0x45a4e6c9cd01a2 0x331c42747818f02 0xe8c2028b9297cf 0x2e4e11482b08747) (w 0x1f0a663ca8b03c9 0x11ac4b14fd58afa 0xf2c1b98ec292c7 0x11147c04ec3831e))))) (q (q (q (q (w 0x3ff6822800c9f03 0x9d48228c1f1e3d 0xab2831c5770c5a 0x9d43168a33021a) (w 0x1cac75787009467 0x6c1e7841f082e 0x8fc4d38dd316aa 0x286405d89b6a0cb)) (q (w 0x200c5198cdb055a 0x9d431687a120ca 0xab2833c82306f2 0x204c8338d971212) (w 0x160413a862d0fa6 0x419e83185770b06 0x9d46cb8f331e3d 0x1e8c6e988149e67))) (q (q (w 0x419a834c4590faa 0x2052833d06311f2 0x41ae3ea87a3134e 0x20a4836c4591069) (w 0x418e2be906320ce 0x28cc4688a8319b5 0x41943dc4a3384ea 0x160c2c087990f62)) (q (w 0x3ccc831847106f2 0x2a0e31685771faa 0x8440d480031601 0x166437a86d50bde) (w 0xf3c2b2872b0e66 0x374c5aa81730036 0x8fc03583571412 0x1f543d1881520d6)))) (q (q (q (w 0x156c2b382971506 0xde42c185810502 0x18b4799906308e2 0x28cc3db8fd50aee) (w 0x418c31685771e66 0x6dc26c890e8007 0x145c24341a9a0a2 0x1b247f583cf86de)) (q (w 0x18740d4800d020e 0xe841cd846511a6 0x156c31690630006 0x11941e7400384ea) (w 0x2cf428c8a608353 0x2dec32683030b62 0x6a41e5840b0a52 0x289c25184e3094a))) (q (q (w 0x15f408386c91fee 0x119430e80030afe 0x6a6316855b04ea 0xa4c32f83e913d5) (w 0xf3e828818f036e 0x32f4205867920b9 0x4240dc84a30af6 0x3ec1e744878c5a)) (q (w 0x3407381a8879f 0x119430e8487079e 0x15f413a855b0c5a 0x6d45c941a98006) (w 0x9d431681e516f6 0x3f444d543cf8006 0x18b459389b705ca 0x792243c00304ea)))))))))) (q (q (q (q (q (q (q (w 0x26dc16184d99fa2 0x39c001827511a2 0x15de2ad862d13ca 0x136232fc5150cd1) (w 0x136600182750c5a 0x8fc0e681731dbd 0x1f0c3cc87b900d6 0x160413a87b10f6e)) (q (w 0x13640f185830afa 0x1b260c58cf68cf3 0x23bc73c81010cf1 0x18b40dc857b0bca) (w 0xf14001857d04ea 0xdbc36484d903c6 0x17ba26cc4870ab6 0x365c33c46d5847e))) (q (q (w 0x15dc24384d9001a 0x13662ad836f0d92 0x78c2f288ef0551 0x17960dc82750c5a) (w 0x331a33ccd690229 0x340dc857b0bca 0x9d431684d901f6 0xf142bb80030afa)) (q (w 0x13662ad836f0d92 0x26522f2c8ef20b9 0xf2a37aca191356 0x20442ed867b1f4e) (w 0x20345d0880f1572 0x4172468c3070b72 0x210a487c3cb1ff2 0x1ac421281511b82)))) (q (q (q (w 0x20840538ca11606 0x19d441d87df10a2 0x301455c8852932b 0x176c200899510aa) (w 0x1bd4468890f0816 0x160c13a83070452 0x15ec2dc84d90afa 0xc2ad862d0372)) (q (w 0xaa42c0857f0352 0x1e6431681b904ea 0x102e0808a808353 0x3fd20d4c2750352) (w 0x15dc0d4800d01f6 0x80454586f48353 0x18b40dc857b04ea 0x1bd2100c0030ab6))) (q (q (w 0x13663168a93151e 0xb944d582f11fa1 0x136405d800d159e 0x9d431684870402) (w 0x42454042018006 0x138c6a9864c85cb 0x31c30e84cd13e2 0x26b2243c46d144e)) (q (w 0xa4c2bd82b10452 0x41a450481730326 0x9d431684870f46 0x1ef2243c23f08b2) (w 0x121e22c8487020e 0x121c07e90610665 0x15fc2c0855b0c5a 0x8040d480030b06))))) (q (q (q (q (w 0x102c00644879faa 0x41a2205c2751b2e 0x27f40b9800d0212 0x8fc2c082750522) (w 0x121c20585831faa 0x15ec2f282b089b3 0x3402881931e6e 0x63c0c581cd038e)) (q (w 0x9d42ad862d02e6 0x13644a580030afa 0x3f2c7ea823f090e 0x26dc3b88332890f) (w 0x148c35b44d984ea 0x15d40dc83050d02 0xf3c477864b197a 0x160c2bf82750c5a))) (q (q (w 0x1ec2182c2010afa 0x1eea243c583090e 0x2b42243c4870352 0x32842f78341082e) (w 0x15ec15885b9060e 0x1eb44a980330372 0x32413a862d1a62 0x15de3dd87b9047e)) (q (w 0x270a2f2c0df0815 0xf2c30e86c908ae 0x350c18285db0cf6 0x16e41838ab90fbe) (w 0x254c0dc857b0562 0x1f4c3ee84590faa 0x9d42ad862d0aee 0x3f540d480030b02)))) (q (q (q (w 0x121c2f280c90b06 0x1e8c0848952860b 0x15de06484590fa2 0x15dc4098d310f41) (w 0x3242f283050f62 0x6a42c18581090e 0xc1410087b6860b 0x41842f28332860b)) (q (w 0x18b46cb89090816 0x6d476d44878402 0x177c4a2828c8aef 0x63c76185770af6) (w 0x18b44b18109001a 0xc1400182750ab6 0x1e8422c87a28aef 0x374c1808af08bcb))) (q (q (w 0x116441a8815047e 0x9d43e887bb0192 0x11643ea464d8bca 0x19365d0864d0fa6) (w 0x15f42c0840b0aee 0xc1410081a90b06 0x3f4326440b9f82 0x15f42c0840b020e)) (q (w 0xc1410081a90b06 0x23e43dd440b9f82 0xbfc69786c88aef 0x14f429083cf0796) (w 0x187425184cd0c8e 0x15dc4b1846d144e 0xc0d4840b090e 0x9d418285810afe)))))) (q (q (q (q (q (w 0xac21e7c62d0ab6 0x340dc857b20ba 0x102c2bb89631d86 0xc142be80030352) (w 0xf3c316855b04ea 0x191e0c58e748c3b 0x193640886d510a1 0x13e441486d51005)) (q (w 0x13e632686710c7e 0x150e33285430cd1 0xa4c06484f90f61 0xc1c2a185990abe) (w 0x15d42ef82b1128a 0xfbc32782750b72 0x128c22b86130a5e 0x1874290849b0c5a))) (q (q (w 0x804182840b0aee 0x160c001857d0352 0x13e654f8ab68403 0x6e44a28acf0019) (w 0x8042a1c57b036a 0x156c13a83050006 0x150a100c3cf0c5a 0x187410084cd2026)) (q (w 0x6a420584870aee 0xc142c0857f0006 0xf3c316855b04ea 0x15ec33e82b08403) (w 0x3b0c00681b90a87 0x102c2bb89630a52 0x9d418280030352 0x8041e7862d0ab6)))) (q (q (q (w 0x126c73284cc879f 0x15dc1008643079e 0x6a4182840b090e 0xe2c0857f0006) (w 0x345a0d4c3290695 0x3543dd42018ed2 0x8241e988c8860b 0x2cec1a383430cb6)) (q (w 0xacc77843cf985e 0x17fc493440b8cb2 0x15d63028d3c890f 0x30fa2efc44d1105) (w 0x2b943d9461d82ce 0x1ecc57287be8c9b 0x19f63138a6a8cf7 0x14d429b84eb1add))) (q (q (w 0x1a3c67746c99ada 0x17ec63386888dab 0xd6c77d47d18c6e 0x1c1c75f86c512be) (w 0x195a1adc5c9146a 0x220e16d834103da 0x2b2442c845f06b5 0xe0436582530626)) (q (w 0x1cfc1fd85a084a7 0x257c1e98d0e86b7 0x117c1ad46cb9d7e 0x1c1c3848769091a) (w 0x218410a8a4886b7 0x234634d8fec90b3 0x125a487c69f17a1 0x147c09d44978096))))) (q (q (q (q (w 0x258e0f08d948277 0x324a4cac15f137d 0x1a7461349bf85e2 0x270e0b78eac8d3b) (w 0x3f0a4f2c46b1fcd 0x14a41fe49eb88ca 0x23ce25d88f287fb 0x16d2193c3270de9)) (q (w 0x1a2c4c245b58a36 0x26160048c448deb 0x3162519c1011995 0xdec2494a6b8c86) (w 0x2a0e0658fba9503 0x37523c0c1110f01 0xb473d4a9398ba 0xe9e7c383a6805b))) (q (q (w 0x28a55bc1bf1845 0x87605a80af043a 0x310a160c6870581 0x31b2343c6970c92) (w 0x367c3034ae58d36 0x2c06784811695e3 0xb746ee81f11291 0x369c27b895e964f)) (q (w 0x19623a8c7010ea2 0x148c36a4b3d89e2 0x2dee20e8e128dab 0x36625c9cedd0229) (w 0x2e860f081e30bc6 0x18bc00581071e15 0x144c180814e980b 0x309e50c82a89847)))) (q (q (q (w 0x71a49fc93f1005 0x40c0064b37966e 0xad4159829c985f 0x310e0778294987f) (w 0x1a8c2d28abf0549 0x189c2918c70988b 0x319e0728c8698b3 0x293c27f8ecf0aa9)) (q (w 0x1164053882689ff 0x10e4290854c98db 0x126421e83a4990f 0x18241e2854b18fa) (w 0x14741e5443d8c26 0xfce1f98a489927 0x1f4a65ec71d0785 0x15c23e9c7dd014e))) (q (q (w 0x154a3eec20d042a 0x17744b84cc787fa 0x336e0ce905a9997 0x27aa67bc081206d) (w 0x67443a4d0f86ea 0x35be6408b9e9a7b 0x2e8a1d1c3a31439 0x34041334ba38966)) (q (w 0xd4c1a781f7143e 0x5e436341f78652 0x287e7358ae084cf 0x32001c0030f65) (w 0x13f444c4d019802 0x37c78f489988ce 0x366a6cac27501de 0x11f423c845b08ba))))))) (q (q (q (q (q (w 0x40c2598cb69b3f 0x241e13a8906996f 0x12c407f846d1529 0x13b427a842e9b83) (w 0x384e1d28a249bab 0x39962df81990ad9 0x12225adc37b16b5 0x3ef4383437186e2)) (q (w 0xe640428dbe9ceb 0x13c44b64dbf8936 0x3ab6279873e9cf7 0x1a22100c7090401) (w 0x3732761c5e312e2 0x3b3e3b483c30b42 0x102e31c840b12bd 0x3b6e1cd852119e9))) (q (q (w 0x25526a7ce1b1a9d 0x1c024aac1e512e2 0x386e6e685ed082e 0x15e625185790d11) (w 0x36fa76fc6430d6d 0x3a47d84dbf8966 0x3bee1f883c29de3 0x274a1e7c3cf0a71)) (q (w 0x15c2784d0571656 0xd142b8c2070416 0xf4c32a4f0b8fba 0x2c2799c4f30a66) (w 0x1c247674f378126 0x3a9c19181f69d9f 0xc3436141f78d36 0x3e1e2ce903a9d4f)))) (q (q (q (w 0x17f44e34fa799ba 0x3eee03083ba9f63 0x195a7e0c50d20a9 0x3d2620f859b1e92) (w 0x2c7a5d3c3c9174d 0x2c7e2f685f303da 0x3f0e13c80df051d 0x292a59bc195166d)) (q (w 0x291c7d74a4b8a4a 0x290652087b2948f 0x2292773c5251dcd 0x1eca7d7c4fd0a3e) (w 0x33643d949ab9356 0x262e1ea898a99b3 0xc3c0ce84870ce1 0x3f4605387c6890f))) (q (q (w 0x3f564f28fe10795 0x3f86178825906a1 0x3f9e31286490d05 0x190413883130579) (w 0x15d62ba8afa857b 0x33b27f5c60d09b1 0xb0c0f24fe59fca 0x3fb60ab83468587)) (q (w 0x29561da8a550be5 0x28527facc4b0019 0x371448a4efd9dfa 0x312a48ac465155e) (w 0x9cc79d4c4b8206 0x332613a8cc89e77 0xbd617a825106a9 0x2e9a7fbc5690925))))) (q (q (q (q (w 0x3dc4494ff98a4e 0x348e06a8d229127 0x2632809cd1708f9 0x19241e5503787da) (w 0x415e2c487c2a0ab 0x2c9c4308f3319b9 0x34dc10b505b8c72 0xc5410785c90342)) (q (w 0x29c22c8828841f 0x149c09a83f8842f 0xb5458a41358c92 0x5a4286854ea0bb) (w 0x30fc1068ec4a0c3 0x2ee2831c29f053a 0x3104344506587ae 0x328c1cb855c9883))) (q (q (w 0x83479c455d8966 0x3ce6135888d053e 0x32d631385271969 0x20d2109c5090425) (w 0x11b43ac50679a12 0x295c006827d1946 0x4142598cb7199e 0x5e44c58bb88eb3)) (q (w 0x33fc32a86c108fa 0x3c1427886050bfa 0x2ee61378db68d83 0x20ba65bc5231d51) (w 0x20ba667c7af1b4a 0x41a641d8db788b2 0x1eca774cee90f85 0xf41534a7d94fa)))) (q (q (w 0x40a41e5506b807e 0x41c628e8448a0df 0x209a109c4b70425 0x3552839c83308b2) (w 0x2cbc3d9507582d2 0x51426d814e965f 0x1eca83cc2f720ef 0x7c41454b85970a)) (w 0x41f616e8ddd20f7 0x310a360c0d50d81 0xc438312 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15503646772),(2,3099287203109908037636),(14,66498889919009148279898245),(18,139103321989303),(20,116561655931021),(21,1139534415212847257),(22,8117549285463603429509),(23,108312969494662),(26,21442154627079),(42,508946894765039623),(55,21761550277852453192908804),(56,21762140573662811898560516),(62,92918531629193),(83,139102516093015),(97,100067639189659),(99,968374535534575763),(109,382828510462550021),(121,1080995317645107374),(135,963869838073323654),(154,77077138554231571474866308),(157,1148557008301678808),(158,139096341798996),(182,123705863905296),(195,11342749748),(210,17531416839961858464342022),(211,30829748429675369062522886),(212,9408708775686329204896),(219,1062973771169046661),(221,105014636109975),(238,220455974060076),(250,77077322904563873509220500),(251,77078097879504493567467680),(252,633902377990552206066352316566),(253,74355948493304302285168775),(256,4132561602807366795308),(263,572013781216280623),(265,1013427027905683604),(267,1139542655241158743),(270,62871743399174749788635270),(277,16040190086),(291,2271852728392916064217720206721040),(296,139104395731121),(297,314474553005990649944881946668),(307,15089675365617135403014),(319,900799097895395409),(337,74357129229051205103542439),(338,1153060609606951100),(339,104465886920854),(343,12148121733),(347,155037179813915),(348,37782916774043436552929324),(349,4685981960860659458085),(350,571990141984759834),(351,7047507509406495703176),(352,5111711973284187490642955926143120),(353,138001394286764),(355,77380587521266242058567884),(356,968391031027835033),(357,9445881518899099820187),(370,1040449723704950919),(372,29139205824531),(375,16980091054),(378,9445872508949119803552),(380,4575211414528975290444),(386,116551789518869),(397,1432213955031851062),(399,106115690905654),(400,4648863265240792809516),(401,1153027619761160337),(402,140200686117036),(403,106115691372725),(409,76775866208404963610247316),(410,139650796011693),(429,2576135916889267167259876921819180),(434,139101979877521),(437,990910679573143685),(440,8117540287063461625989),(443,1769943792292634630),(453,60480052453383),(455,123160269340877),(463,9445872497404247711913),(465,2843685336058022055627456749924779373289062534),(467,347126234128313063458570337420229009883270),(471,342312608973602825),(478,74357424381469331744276617),(481,224306412503116),(487,309514329667076999896604573728),(493,77380587521266242058526880),(499,9408911456361728368806),(502,562979093835259945),(504,56630687965263),(505,69827377635407),(507,4685968438515362029638),(508,968384434159108228),(509,572019280922140745),(510,9445881502405955821775),(516,7674777889197714972805),(517,38388006873149258003284014),(519,1787969185918369801),(525,53331615809553),(535,33853465129440271045066768),(536,571992890830880815),(541,8523364151435908800665),(542,5192918373956085552022920585994445),(543,132505782591689),(548,77380144799411771899830473),(549,8302034753247350694033),(553,1080987069898621072),(554,68725181653069),(556,712789),(561,14351972260597132320786),(567,69824827367479),(579,4685968447310448222249),(583,7969817682696907849860),(587,1035947224730230935),(589,999917878962077846),(592,1013428127551529110),(609,1139543211977023641),(610,140204444491929),(617,3542193743102302847003),(620,9076662876011016405140),(621,121508518387858),(622,628947897159993720095716720790),(626,139102583201876),(636,1080969473349263401),(637,1139516821348810801),(639,77379554481080116186448017),(641,4649079440771954163756),(643,139104060399804),(661,2292127711867563191954186176897030),(673,42374132410403302446526724839958691990),(684,26106183779),(686,69823399119555766512722052),(688,972894631594598548),(689,9408852905719624179910),(696,56629546852399),(697,5172635970095348047114424175747272),(698,391853303446970375),(699,1753300),(700,42374213577181429352227435052864430230),(706,19647000139804861551255560),(719,980486898678163469707078221865),(730,1153060606586601646),(742,13503588686185794158670),(744,27203708975713413387976720),(751,9445818456959444811921),(754,117661972496408),(760,4169450593401734242312),(776,6912925703),(782,9408924968812025708689),(803,1139534963693494445),(806,123709488275508),(808,563017579627978772),(814,1157564209300938900),(815,9335178530960543686844),(828,105562780147732),(829,118211794960436),(830,1148541614467752086),(834,1153061708313116862),(835,1148550411634614491),(846,1139547610023633084),(860,25692699257109127823933444),(861,213856219611140),(862,216055242866692),(863,218254266122244),(864,309518863323345474195628040217),(865,213858904293420),(866,222652312633348),(867,224851335888900),(868,37782510860102123085201440),(869,572025877320769606),(871,3099161102320341663748),(872,463924642386993193),(873,3318037),(874,9408979023552627572951),(877,3318043),(878,3350811),(883,3318049),(884,29017540436006924584230928),(886,3219749),(887,3252517),(889,3350821),(890,1148557009911996597),(892,3252519),(893,30829305680793252013326340),(894,222855504012178968679329153063),(895,216057927548972),(896,213861052039244),(897,217707194990636),(898,216060075294796),(899,222105241501740),(900,224854020571180),(904,3285297),(905,3350833),(906,2361457992901419450412),(908,4575080794195117850668),(910,3350845),(911,3187007),(915,3350847),(916,1040435979809554582),(918,3219781),(919,3252549),(920,3318085),(922,3187015),(924,3318087),(925,382838957635182617),(926,220458121805900),(927,222657145061452),(928,217709342736460),(929,26643054691),(930,27381252195),(931,26374619235),(932,46730922057736),(933,554003234219024457),(934,3318097),(935,3187055),(936,21104030014089462360109902238228889646),(937,1139537711398584407),(938,1002760449472315026431040233493),(940,968384433085481113),(941,3219821),(942,18135842856281024290144260),(943,18135842856281025699545094),(944,140202833862860),(946,7674732831760427630725),(949,99517144924307),(950,109958746873888),(951,117108257234996),(952,1148518522240204950),(955,139100905013300),(956,14647106647829904506884),(957,1974374),(960,900812294114713620),(961,77379554458557169306640404),(997,14905541204448148529184),(998,69826572312638),(1000,77078097798420454123036742),(1001,6198664521646495924264),(1004,132504036884544),(1005,1080973870255366231),(1006,56629546967087),(1008,9445602263832203878449),(1009,572010483352526873),(1010,84122639433780),(1011,508942496181780497),(1012,562985690569449504),(1013,131949919002711),(1068,8523849775),(1069,129756533653668),(1070,1107989974220185750),(1071,103366241099909),(1072,8523849790),(1073,779213455983067284),(1074,563009333223923780),(1075,8523505726),(1076,110511187443849),(1077,13825794191),(1078,123709689569425),(1079,382838957366747161),(1080,106115020243097),(1081,14647093140879649087558),(1082,56629546901542),(1083,6912925769),(1084,46732801212441),(1085,2576009637332894140240437096529924),(1086,572024230469492798),(1087,1153061708313116883),(1088,238713322386694149),(1089,563017027993190445),(1090,8117549265121833009292),(1091,712755),(1092,117107988676740),(1093,103365435621428),(1094,4161200181),(1095,1153061709319864540),(1096,9408839395470833500310),(1097,972894631594893445),(1098,968391031363379333),(1099,1148557008704340161),(1100,1013430326977274009),(1101,1157562001888608320),(1102,33854018585810625662386222),(1103,106113677860960),(1104,9224371956932157210771),(1105,1148557007965921332),(1106,77077323035185857238147225),(1107,977365238222078024),(1108,64987179143083960426365063),(1109,105557948629032),(1110,69520835587228885514117270),(1111,8523726935),(1112,9408699765738161119380),(1113,1153061709319610556),(1114,1013428127148482695),(1115,990909029500002452),(1116,1148557008301686972),(1117,10805780544),(1118,10268876852),(1119,135802303979668),(1120,106115355779241),(1121,1139548160853287132),(1122,30240126828564),(1123,1153060609002799292),(1124,3320765255823988736044),(1125,140754200305879),(1126,140754200232119),(1127,16980025491),(1128,1148541613930717359),(1129,117110136283270),(1130,9445872513898734166197),(1131,990910679707459732),(1132,1148522370866495638),(1133,1153060609606820021),(1134,31131979875570177766735876),(1135,105007722922016),(1136,119685870012375052243550249),(1137,14832804046),(1138,105015844151461),(1139,9445881522748665733303),(1140,972894631259349139),(1141,9076622334266440728708),(1142,139100503318681),(1143,140200551833772),(1144,10805780576),(1145,1013427024415604872),(1146,8523571262),(1147,7969961822626344386713),(1148,1753173),(1149,9408663735840825090183),(1150,16980353230),(1151,46733808001044),(1152,140204444418241),(1153,118207768879236),(1154,972883634532065416),(1155,968374537346662550),(1156,100615582834820),(1157,1153060605781213337),(1158,119861063303365),(1159,1139547609352380569),(1160,972894631259349140),(1161,972894631594893460),(1162,76472860098354195905847430),(1163,117108257235078),(1164,64987179116064012466552977),(1165,508942496181854240),(1166,9335115447577726976145),(1167,9076798001594171539609),(1168,69827377725500),(1169,1139529467276443853),(1170,8117549295912521187534),(1171,571992890495352870),(1172,869298093920936096),(1173,84122639843460),(1174,10268876934),(1175,572025878327337013),(1176,972865490711019653),(1177,414377898989232148),(1178,1121518367771648213),(1179,572013781887410217),(1180,9445881522749001547998),(1181,900803498021822473),(1182,4612194960922965811241),(1183,117661972824128),(1184,745559),(1185,3320792278522472734724),(1186,139100905971886),(1187,959382182504931349),(1188,32989040255012),(1189,100617461989524),(1190,34088551882790),(1191,7674768860557446594696),(1192,1121500773102297238),(1193,12147925126),(1194,77077544414123640489361580),(1195,2361467000100808409132),(1196,3320765255824928448516),(1197,824242854582960260),(1198,139100503318661),(1199,69827377856604),(1200,54431530385428),(1201,7121222419309793493125),(1202,139104127500494),(1203,1153054008711504032),(1204,25389656068923175989297158),(1205,4612100396326712680473),(1206,508960090381426720),(1207,562985691710398496),(1208,140204578291884),(1209,562985691106377760),(1210,4612122903328927907865),(1211,508942494772543496),(1212,131947905490976),(1213,4169401049959085973529),(1214,3691421734),(1215,563017031214440493),(1216,62128917127200),(1217,4686036006802416959543),(1218,1013422626838839429),(1219,130300517498972),(1220,38085258954455229361668140),(1221,68727664648261),(1222,4132561606655657492524),(1223,4132561614353581309996),(1224,103366375415972),(1225,382836208453320729),(1226,990895282383364229),(1227,436899746289295377),(1228,414377898519330841),(1229,4538191810746502094868),(1230,32989040254996),(1231,562985691240636436),(1232,508960089106333764),(1233,495452588020785190),(1234,563009333223923732),(1235,328801260268757017),(1236,88512363921416),(1237,106115557081140),(1238,12685058222),(1239,68725651431484),(1240,563000536661000252),(1241,851279296895164548),(1242,382843355278901268),(1243,99517749108884),(1244,1747420847360221188),(1245,1623493642813708484612),(1246,105559626096665),(1247,869294245831614633),(1248,1139548159443697837),(1249,9408852905719489896601),(1250,8523333683),(1251,436895898602676297),(1252,141304224686144),(1253,38387896282777700021051436),(1254,247727118711201797),(1255,972894631594459229),(1256,972894631594008597),(1257,139103053717710),(1258,1013428677709602964),(1259,5570486310),(1260,47832446869511),(1261,563000534983155732),(1262,1107986123713929267),(1263,123709555384453),(1264,1013430876733325513),(1265,66498779337643682792120370),(1266,9076811514592278274183),(1267,4868332964281059952614886513688712),(1268,12064742643488042631244),(1269,1013428127954141332),(1270,33854018585804027250196524),(1271,999917329071923353),(1272,1108009767241474203),(1273,563017031214342189),(1274,79171347292193),(1275,436884902009708561),(1276,121502545084448),(1277,62128917282889),(1278,99517748904069),(1279,9445746397715198877729),(1280,140202699579488),(1281,77380587593326033843429396),(1282,143617669242685872977993678852),(1283,972895731307806868),(1284,328789163828887577),(1285,60480052453446),(1286,572019281995890736),(1287,9445881489759289999505),(1288,1148557008301646014),(1289,508946894765105169),(1290,69827176570983),(1291,139104932864213),(1292,106115691372716),(1293,117657945956485),(1294,77077544414117043620905126),(1295,2515288688985080321183351654653972),(1296,136904298913985),(1297,8523409190731657134287),(1298,9076811514592278274246),(1299,972895730301067411),(1300,118209782145156),(1301,9408965501208202059959),(1302,463893304023654407),(1303,12953559214),(1304,1153045212618424494),(1305,7969961814378463568007),(1306,38387490413869084560539692),(1307,1007703),(1308,824258248953725061),(1309,495452588557656105),(1310,972869339471618183),(1311,7969808689242353901701),(1312,1148550409083945012),(1313,5172623584951930333818784113606856),(1314,67627347927110),(1315,77380661434348274332541088),(1316,8523849838),(1317,77380661380305078804144288),(1318,77380144799408473029337248),(1319,9445746396066469306528),(1320,609136019573621941037767655577),(1321,972888031169290373),(1322,4990044759106894406187790411268144),(1323,972865490711134341),(1324,972894630654484501),(1325,139100368961689),(1326,508946894630887441),(1327,74962256316221865793487012),(1328,626472622134718654160500687036),(1329,1139543209829392544),(1330,1040435979809603759),(1331,161082346160172),(1332,1148524020133937318),(1333,140204712763580),(1334,103366240837765),(1335,9445872482560035258516),(1336,9408924968811891458255),(1337,69827377897575),(1338,124807187701924),(1339,544758604907044910778602954773),(1340,77380587521266241387331744),(1341,614090801233340453610114588689),(1342,9445818439364641030196),(1343,633902377621486702610177392800),(1344,5839118409),(1345,29139474259987),(1346,959382182840967316),(1347,9372026932528314458153),(1348,68009493737162027396350088),(1349,1108016912255041711),(1350,9445881522745175892149),(1351,1107986125795221654),(1352,4685981958109867147281),(1353,40878426359450087458611458900663386260),(1354,9408852906269715611798),(1355,117659959222405),(1356,100616455241791),(1357,824241203704635495),(1358,572019282331623472),(1359,1080943079768596521),(1360,1107986124788195379),(1361,1148518522441531542),(1362,16980287540),(1363,9445872497403442348197),(1364,1121520016770474167),(1365,6494006103054195196039),(1366,1121500773102297223),(1367,9335065929974743187604),(1368,9076798001594171441305),(1369,9445881518900173586611),(1370,7969952822022145908869),(1371,9150665986597812772881),(1372,69827377872958),(1373,77380661402831873436532908),(1374,309519165997544756919897989124),(1375,138004548583588),(1376,9445872500154771898583),(1377,15053106167432971141196),(1378,9445881489758954578080),(1379,7969961814378463568020),(1380,712723),(1381,4169401060404647960601),(1382,7047444454062500708488),(1383,103366241173637),(1384,2535581007851702181247616450461702),(1385,508960089106317320),(1386,25692330268202602261020678),(1387,1148557007630491841),(1388,106115355779217),(1389,869291495843684413),(1390,1837530776884428881),(1391,508942496047636512),(1392,4575283472122610548780),(1393,4161200147),(1394,9408852909568586023105),(1395,53332421550148),(1396,53332421550112),(1397,633902378470248625024578281678),(1398,1148540514956067020),(1399,38387564200831633959829549),(1400,36876001039406278252265522),(1401,9076811516241478590662),(1402,4575067281746565644332),(1403,11953868506118054551622),(1404,9408812373322977894601),(1405,30239925542919),(1406,1148557008100139191),(1407,572019281996038214),(1408,27203967239144241109204998),(1409,40134926139417),(1410,572019282331623504),(1411,12953329680),(1412,5111781310923520682971924109066400),(1413,175375997321260),(1414,4648867771589467684908),(1415,4648867771589669011500),(1416,990910679573217301),(1417,572019281995685929),(1418,68725651243067),(1419,9408965508355497582782),(1420,69827176046639),(1421,8523227183),(1422,1148557009039663292),(1423,279807697290302658488111005712),(1424,33852284393686771224117264),(1425,2576143337577404545406726624821264),(1426,1040453574143418569),(1427,572025875844210733),(1428,9076798001594171465878),(1429,1148557009375387855),(1430,9408979020803647135934),(1431,9408924967160811806772),(1432,463909248687333417),(1433,53331616145440),(1434,3691388975),(1435,247725470450524196),(1436,68725651152941),(1437,68725651284027),(1438,563017030140862524),(1439,105007051849766),(1440,9482446177196128600118),(1441,787368252881775604444546121774),(1442,1148557009912258713),(1443,77380587498735597255950484),(1444,8523309111),(1445,8523358267),(1446,1157494381789184064),(1447,9408924972110560370878),(1448,990910129817288852),(1449,69826572509271),(1450,360328107062009881),(1451,572024229395554336),(1452,572025876515348512),(1453,436896997912944648),(1454,328785314934104084),(1455,22542136057863),(1456,22542538678277),(1457,968378385771700374),(1458,77077913200375332196450464),(1459,990910129817288885),(1460,12818833530),(1461,13503588680687564775502),(1462,69826370846779),(1463,9408979020803646873781),(1464,1837521980522930254),(1465,68725651497020),(1466,1819489987478298665),(1467,1148557009375109293),(1468,9408947493957323702462),(1469,436895898267099168),(1470,7969961829224622252167),(1471,38386715538020300755419180),(1472,1139540462862188716),(1473,9408947495606255362220),(1474,117110941868084),(1475,463901000940683272),(1476,990909029500354713),(1477,1153060609002537147),(1478,1121517267924459668),(1479,4990042282926429514364092131991689),(1480,906210194089666827543604756526),(1481,1842018978986401798),(1482,68725986992160),(1483,132504104681649),(1484,138000857333908),(1485,9297978721614351212598),(1486,106115020128404),(1487,981902929958609095),(1488,631424986754742959876469121207),(1489,8523395679382079217814),(1490,463901001410486308),(1491,77380661402831324217852123),(1492,65289669010057028514799751),(1493,8191327264457543311495),(1494,8523395679932774531204),(1495,8117490733720645304465),(1496,1148557009375371469),(1497,117110136520878),(1498,98531513046213137300832328),(1499,1643855650264489988),(1500,549493036447866899),(1501,463906499438460975),(1502,255033179546539802133392408580),(1503,53331683188753),(1504,7674638256168252850309),(1505,9408978992213727289513),(1506,1148538315999994054),(1507,5172623582532897679568312717508646),(1508,563017030878896181),(1509,1076486768202145926),(1510,123709890928846),(1511,9445746393866841956512),(1512,140754200223897),(1513,53331213099025),(1514,4685909879624235933721),(1515,71939609662750368669941926),(1516,1139547611433017560),(1517,74356907723996135383269511),(1518,1148557008099082294),(1519,9335065917328211574932),(1520,5839069191),(1521,1139547610023387289),(1522,1787958190802116614),(1523,138546787516488),(1524,17531453724441157293981700),(1525,8191327264458147291289),(1526,1148557008704118973),(1527,7969808679346279424133),(1528,972865490711093381),(1529,9335174032858474356889),(1530,69521167687169556727668870),(1531,75264118746180302954217619),(1532,508963389319012425),(1533,69826572509246),(1534,9445881489759759859872),(1535,6235720156976914792583),(1536,972865490711117959),(1537,9445872497404247769121),(1538,569519521387309359252769267859),(1539,720660063086321797),(1540,117110136520837),(1541,9076770979996407218326),(1542,990909029500231833),(1543,1035937871296913449),(1544,140204712829121),(1545,91819355553924),(1546,69827176570959),(1547,3320805789321354878980),(1548,161084493905996),(1549,255041945181172799619350069264),(1550,120960709206217),(1551,12148162693),(1552,1013430876733251732),(1553,9335065910729732423820),(1554,1035925232349929606),(1555,9076667379610442629286),(1556,12282405037),(1557,7969961830873688367239),(1558,68725987041312),(1559,968358042658816132),(1560,77380144799411771564171424),(1561,77378373745324965554774164),(1562,1126035162276708530),(1563,990910679573217413),(1564,887312492832915590),(1565,53330676228116),(1566,9335178538107838931125),(1567,4094124087),(1568,631423777755140872551546732710),(1569,846776247359053957),(1570,9335137976572322480292),(1571,9445881514501254799550),(1572,9445881516150522241214),(1573,8523368657784918974599),(1574,835656),(1575,1153060609002799297),(1576,1148557009174143191),(1577,1315075283132653589),(1578,109960827248721),(1579,2140029502325107499012),(1580,9408852906269715611783),(1581,4575283464424686731308),(1582,9076770979996205965462),(1583,1013431426824708302),(1584,1153060607593390268),(1585,972894631594926228),(1586,9408879927867479834831),(1587,120960776315027),(1588,69827377504311),(1589,549493036112338997),(1590,1139537157682937943),(1591,1013428677710028948),(1592,9076798002144061571207),(1593,8302007728900203028615),(1594,1121518367436087431),(1595,633902378359608698477062373582),(1596,139102651064473),(1597,66498963782546636447826065),(1598,1130525566757953671),(1599,123709353959572),(1600,8302034751047589240992),(1601,138554573168781),(1602,572025879736934462),(1603,68010194893611054184792209),(1604,77380144857966262831538351),(1605,117111478493331),(1606,309513120224451282288920018948),(1607,571992890830938160),(1608,9408852908469007302810),(1609,1013432526134952140),(1610,74357129233564152391417988),(1611,572017632728301606),(1612,65289669010057028514816133),(1613,69823350890546),(1614,69823350890549),(1615,9076798003793396162695),(1616,508967236401635369),(1617,1040449724912705683),(1618,7674768869354546274440),(1619,139104395993269),(1620,9334872255943473496118),(1621,534855084371945943980223701127),(1622,4990042282019735149658621567631494),(1623,990898033041555609),(1624,990910129817165977),(1625,9076622340864584368191),(1626,1148538315999994006),(1627,77380661380305078736838828),(1628,130299711848496),(1629,1139543211977179324),(1630,174278633439308),(1631,140204713058524),(1632,139646366089276),(1633,1148524020133838998),(1634,9999425544),(1635,633902377437149884406499500192),(1636,959367338091905177),(1637,1148555909729673388),(1638,1139548160517439581),(1639,9371900836136794628104),(1640,30829748465705265861550086),(1641,98967322140813),(1642,5838921766),(1643,1013422626436186257),(1644,106115422822452),(1645,4685981958109330333737),(1646,38386715538020300621275180),(1647,88859848212345678522023942),(1648,117110270763172),(1649,83569393803297),(1650,139104395952321),(1651,1842018980395655174),(1652,563003285440069692),(1653,123709689569481),(1654,3210111784389709971460),(1655,9445881522749001416924),(1656,563017029805056045),(1657,5030592243528567605032049909596305),(1658,8302034750497363517593),(1659,7969898751338826875013),(1660,1842001386330562566),(1661,563000534983090213),(1662,131957436235919),(1663,563000534513369133),(1664,7969714099905478410372),(1665,571987392802971689),(1666,9408852905718818726041),(1667,240186664857286160114023399449),(1668,118211795820692),(1669,1148557009375518910),(1670,9335178463332792803345),(1671,1013428127953748101),(1672,9445881489759290073248),(1673,10805321820),(1674,990910679573217433),(1675,1639371844329447468),(1676,140204713058492),(1677,56629077106735),(1678,9445746396616225054880),(1679,17531453764975203342032917),(1680,77078356133924276428005582),(1681,4612122914324513988633),(1682,815249399357276221),(1683,9408924968811555397777),(1684,1139534415213011092),(1685,1013428677710069908),(1686,9408979023553500029150),(1687,1153060606586691772),(1688,40134926082068),(1689,4612240023311276949550),(1690,33539064520742),(1691,56628540219439),(1692,79169199546393),(1693,66498779058360583853776966),(1694,56629546901545),(1695,54432000286740),(1696,31133160660864922755940356),(1697,1148538315932745878),(1698,3691298835),(1699,563017029335531597),(1700,10773132748769539981316),(1701,1747425245675167748),(1702,7969961813278951940243),(1703,68010194893609953733582981),(1704,1080973868241920017),(1705,9408852905719624155286),(1706,9445818456959444689056),(1707,53332421533776),(1708,62127776063527),(1709,69826572345423),(1710,1139534415213011140),(1711,37480869867659605177909324),(1712,563017029805154349),(1713,999917878961823879),(1714,999917878961578119),(1715,1040455223679312073),(1716,105562780213273),(1717,1022438075987951764),(1718,6510190624),(1719,557140121105163047491669123232),(1720,1121515609998917656),(1721,7896107245602079424593),(1722,74356280566225577106915463),(1723,1144037465621504206),(1724,463924642588180487),(1725,8117549280517546090629),(1726,139104932864215),(1727,508967237542551600),(1728,436896997912944708),(1729,9445818439365111021713),(1730,60480052158502),(1731,60480052191273),(1732,999917878961954963),(1733,77379554481079565961142425),(1734,67103352950413652806238343),(1735,968389931113570457),(1736,3542193746401240399948),(1737,18135842874295424141901830),(1738,9076694401208408023189),(1739,100617461899397),(1740,9408965508355497320620),(1741,27203967239142594794635270),(1742,16979533911),(1743,3394583758416736583686),(1744,9076766458802244731033),(1745,463904850171043881),(1746,46732801155080),(1747,37783101318059662709833774),(1748,463901001410486280),(1749,463918595744276548),(1750,9445881521099398504638),(1751,2324505951910792208401),(1752,887253111956381721),(1753,1728599),(1754,954875284611965077),(1755,139652204838999),(1756,1787996129121157170),(1757,720660063086248069),(1758,7969961814378463568008),(1759,8191322753158113050769),(1760,1148541614467260563),(1761,69823149563942),(1762,1139534415213011077),(1763,4612122914324849532953),(1764,436884902143983641),(1765,4685936903971114770473),(1766,68726725238869),(1767,135802303979684),(1768,56629010030633),(1769,328789163828871193),(1770,309518863286488021993932832784),(1771,1035941177416278183),(1772,34156250045217882449068076),(1773,123709622493304),(1774,69827377856572),(1775,4686036006804967137335),(1776,382843355748802585),(1777,972894630453649558),(1778,508966136688746544),(1779,7969714099905612619911),(1780,17114986961677228093904426061900455940),(1781,572019281995743270),(1782,68723436593188),(1783,34088820334630),(1784,69827176489039),(1785,436891499951816712),(1786,69826370871355),(1787,9076811512392852299977),(1788,1107989974220161063),(1789,1824010629938421776),(1790,139103322095809),(1791,360328106927792153),(1792,283753167957860360),(1793,90712930852872),(1794,508942496182009897),(1795,1837537375027994656),(1796,68726724976693),(1797,562985691710398512),(1798,279807093676060184251115978796),(1799,563012080190865453),(1800,62129789599789),(1801,4990042282926540199340384112410758),(1802,123315045795677840750624845),(1803,563017031214809165),(1804,1819524072808636460),(1805,963155133665348427029930410057),(1806,963853893275656326),(1807,67627347927078),(1808,292766963879583761),(1809,463918595274367017),(1810,508950742586228783),(1811,56631426015279),(1812,7969952790685863182469),(1813,463924642588205063),(1814,19647332235249081842548777),(1815,508950742452011053),(1816,88253614212431009995194372),(1817,1787975784867209222),(1818,22541666254855),(1819,319781964573900807),(1820,37936372719621),(1821,56630956449865),(1822,563012081197621296),(1823,69827377619015),(1824,572025877991931983),(1825,68725584339004),(1826,727939572700690847966047551493),(1827,15101305038),(1828,68726725025851),(1829,12953329760),(1830,311980235037594164794558038020),(1831,83568588398613),(1832,1139533859148005463),(1833,77380661308244735987122336),(1834,722976025442998593239973699588),(1835,901257829469489385695336783913),(1836,9335065917328211648672),(1837,9372085499664435429400),(1838,1148524020133937302),(1839,138000991436927),(1840,9076667379610442629270),(1841,26391030702085),(1842,508963389318750249),(1843,1148518522441482390),(1844,562985691106394148),(1845,292763115857453076),(1846,1837538472056381502),(1847,490917101146767368),(1848,4685720721841541390354),(1849,7121258456904314945672),(1850,25691813696313194063241222),(1851,8523325499),(1852,9408695262138332397718),(1853,4612194978517299568672),(1854,140202699579596),(1855,1139532215182164040),(1856,2951807851952473432101),(1857,15101304956),(1858,382836208453361669),(1859,563000536124137532),(1860,68726725247027),(1861,1153054008711504025),(1862,123314603001751481291939888),(1863,77380661366794279854874822),(1864,9445881521098123124919),(1865,391853304319385607),(1866,141304224555120),(1867,2662693),(1868,508966136890007593),(1869,77380661294669605875671081),(1870,139103322218702),(1871,1315111018065862660),(1872,906210194089666827543739220009),(1873,106113677393944),(1874,1819489987813892140),(1875,14351859657960319279148),(1876,9445881516150320717996),(1877,15100813376),(1878,14942425702990713929806),(1879,6107619398),(1880,563009333223759925),(1881,67623992074276),(1882,1819489987679658030),(1883,563000534983155748),(1884,1646704),(1885,917576),(1886,10805780496),(1887,51132458672198),(1888,103366375415977),(1889,5172623587974540044265836049186988),(1890,4575080794195117850661),(1891,138544975421525),(1892,62128917061649),(1893,1459209714809741316),(1894,495452588758982663),(1895,309518862880592093428566048812),(1896,508963388110798895),(1897,508942495712141344),(1898,85222285688964),(1899,6494042136800291659911),(1900,1040432131384664214),(1901,8523409190181364228249),(1902,1842018978516606982),(1903,77682892880257378365997248),(1904,572024230469156911),(1905,418877101442629640),(1906,490925348289396781),(1907,77380661380305079072579744),(1908,123708011634800),(1909,572024227247915055),(1910,50583239294995),(1911,9372053975570247237780),(1912,7969714099905612619909),(1913,4686035998008135811097),(1914,6382978816356022435886),(1915,76473450434699700238286993),(1916,959370086871089305),(1917,15053007084392475664460),(1918,69826572509254),(1919,50583239565331),(1920,140754468700334),(1921,869299194305052817),(1922,563003285440184340),(1923,99517480599705),(1924,77078356160951921304854741),(1925,463909248888594464),(1926,563000536660934676),(1927,572024227046481959),(1928,62129655373872),(1929,139104261497021),(1930,563009331411722260),(1931,40133852299271),(1932,100064081485877),(1933,3136216737647807332357),(1934,4686035998007666155573),(1935,9076694401208206639236),(1936,3800470672084522532871),(1937,572019281995948105),(1938,37782363340203724858834988),(1939,4648867771589668995111),(1940,38083524784862569146236972),(1941,38083524775852071222394924),(1942,508960090381033489),(1943,77380661380295732351074477),(1944,77380144799408472895103136),(1945,68727664812109),(1946,1153027619291512985),(1947,7674768869354546274446),(1948,31131979925116371073122308),(1949,2029371555881054167044),(1950,508967237542346769),(1951,88253983147315782721110020),(1952,69826370822199),(1953,1085491219885859022),(1954,4575080795294830805029),(1955,572019281995767863),(1956,37783433377460240830177313),(1957,563012081533165641),(1958,56628540252201),(1959,4990022472863264961743147158880390),(1960,97309530816520),(1961,6936718953624573739141),(1962,436889300593090577),(1963,9408979025751449460929),(1964,2039880),(1965,139101174472756),(1966,56630687752233),(1967,3136194219649938956308),(1968,382836208453361689),(1969,1076464776828543126),(1970,1080995317645164711),(1971,9445881522747122237628),(1972,4685756755037546512428),(1973,968391031362691104),(1974,123709353918617),(1975,1148557009375174839),(1976,1974392),(1977,140204712927420),(1978,436884902144081945),(1979,292756517445337105),(1980,140754468946125),(1981,4685936901221664596009),(1982,1040437629076996246),(1983,3578997148809330630676),(1984,8301958167859664371848),(1985,1148557009241252031),(1986,68010120926460533521105029),(1987,563012081197359145),(1988,689133216293068936),(1989,4169401049959085973511),(1990,4169459609948582846505),(1991,2039910),(1992,508942496047505425),(1993,1153061705292841113),(1994,122608030015634),(1995,328789163828887559),(1996,689131017068421252),(1997,1153060609606762702),(1998,131945757810729),(1999,1148557009375469774),(2000,328780366661976081),(2001,328798508603834385),(2002,1130507972356915350),(2003,21104030014087648602418576122127507497),(2004,508967235126427693),(2005,238718270792957957),(2006,7969817686545534091396),(2007,77077323021672859131453593),(2008,553996086185402441),(2009,126447528517671),(2010,1139547610023141430),(2011,1842034374364053553),(2012,124807321936022),(2013,360328106927661061),(2014,1824004580007124998),(2015,1736791),(2016,8302034751048126169233),(2017,103366240968851),(2018,382846104058011673),(2019,9445602263833949544608),(2020,31737894567476054181607139032082579462),(2021,1892424),(2022,68725986992208),(2023,8117526762517664243845),(2024,117106310848599),(2025,62127776047141),(2026,74357239914028594649202823),(2027,369324308247511059),(2028,32989308690452),(2029,1040432130377637975),(2030,292763115857379348),(2031,9445872500154369122497),(2032,77378373754332165681971345),(2033,5838790663),(2034,26297235877348036661387268),(2035,9445881510652762874046),(2036,119860794851527),(2037,7785390790851347792020),(2038,436884902009765913),(2039,14905541203348301398060),(2040,9335137974922383663249),(2041,571992889958408224),(2042,69823436044574056038678660),(2043,61029808267303),(2044,77380661402831324217827543),(2045,69827377897551),(2046,968374536339767428),(2047,9372080965826292457557),(2048,14942268071505056833607),(2049,563003284903239712),(2050,7637744768020833730696),(2051,7637821338010592051336),(2052,9408979007059282010313),(2053,508942494772543524),(2054,4612194960923569856553),(2055,77379554490087315307290784),(2056,139654150996070),(2057,110016382146546708460699668),(2058,3800358072196287201305),(2059,59927746158624),(2060,40134322102279),(2061,12818243637),(2062,846764701010518156),(2063,2535452245765937192140834678652932),(2064,562985691240636452),(2065,4648863265240792793127),(2066,8302034749398523125920),(2067,1013428677710069913),(2068,9076811514592278274198),(2069,75264524615086170844102863),(2070,986407079945846932),(2071,990910679572979859),(2072,29140346839060),(2073,968391031363133587),(2074,7969952822022145548340),(2075,2535578531971291479010751478612009),(2076,88254721147695765486141477),(2077,508966136889843753),(2078,4686022487208381456452),(2079,98531217821736868141146180),(2080,53332488609865),(2081,9408924967162288283820),(2082,118209782268051),(2083,72845455346594921403482248),(2084,8523395679932775022742),(2085,14295408774),(2086,1787975236655292420),(2087,11953868502269360668676),(2088,990910129816895621),(2089,8117549265121832960133),(2090,140204578554060),(2091,2039920),(2092,87045352525140980528250889),(2093,38388006895681550797955125),(2094,68725651234869),(2095,123708816695429),(2096,9445746397715736731841),(2097,4575080794194916556837),(2098,4132561604457372418052),(2099,8855396532612066312278),(2100,139652339761278),(2101,104465886683271),(2102,131955757547605),(2103,74357239914028594380767382),(2104,77380144799410672321093833),(2105,126458200227942),(2106,9445818456959444689089),(2107,6936813529216345849996),(2108,58337533764411984031400076),(2109,490925348289355796),(2110,572025875709927444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611892,get4 s2611892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2482438c8710f65 0x3256dc86115b6 0x31b4419507f803e 0x39467288830a103) (w 0x32841c58b0f71 0x1cea099c1e50266 0x3ad43e5508585a2 0x32c6c947cb9fe6)) (q (w 0x371c4144d93850e 0x10042275087909e 0x421e84387a8889f 0x1efa4bac23f12e9) (w 0xb6456f5089895e 0x423628f8fe6a117 0x15521f0c3e1089d 0xb6c384444f888a))) (q (q (w 0x7de0b481f6a11f 0x299225cc4b91551 0x28a47fa4aa9865e 0x424628c8b8c9feb) (w 0x53a849c4db0289 0x238c61b5095935a 0x426622a88c8a12f 0x426e13c80e70525)) (q (w 0x3e660928ef11f31 0x427623284a90901 0x2e763d980f91739 0xdc61e588e306e1) (w 0xa8284fc4eb0a65 0x311a850c29d1e76 0x9ac7164c478bb6 0x2eb2851c2d91c5b)))) (q (q (q (w 0x391c2a74c2f985e 0xb7480f454f82c6 0x30bc07f8baca03f 0x35345368d00975b) (w 0x58448280eb05e6 0x40b6233902c985f 0x3402147c28f0f65 0x12d46a680eb17de)) (q (w 0x2fbe28d888481d7 0x1eca680c68b19dd 0x113a075c15f01d6 0x59c27f444f82ce) (w 0x429611f8dc889ff 0x24e2210c4210785 0x1e4a49cc5db0a52 0x34d457a47939aa2))) (q (q (w 0x429e1e683ca9aa3 0x2052854c5c11b4d 0x2e4a25ec4bd0952 0x274c44b4b9396be) (w 0x46c0338b06a157 0x11142a850ad82a2 0x113e2278e52a15f 0x394e16e8ee50cad)) (q (w 0x9ac1f68d1f1339 0x1a0c2b986849dcb 0x148c25786930c3e 0x17d41e88dd88ae7) (w 0x58c2a943d18bde 0x42ce49787c6a163 0x402a633c50d18cd 0xc24753500b833a))))) (q (q (q (q (w 0x28963108a249d4f 0x1eca85ac627174d 0x147c5d342f385e6 0x2f0285bc57f0c3e) (w 0xdd450350b9843e 0x42f620c8532a177 0x19fc2fc8637130d 0x5941318ca4930f)) (q (w 0x2a160768a84994b 0x1eca59acb351c49 0x184c2424acf959e 0x18406881169c4b) (w 0x6840d18e74a17f 0x32ae1c98caa9ceb 0x43062e18b1b0be5 0x430e0598bc10115))) (q (q (w 0x2ee23e9c4590fa5 0x3e43d950c58c7a 0x175c6448680a18f 0x145c1b784889913) (w 0x276a865c0ed2193 0x25443d950cd85b2 0xf242938a4292a3 0x9e613c87b29487)) (q (w 0x4252729c6051ca5 0x2c642f940f981f2 0x9b46c950958b86 0x18e44f982d5219f) (w 0x318663083caa1a3 0x3aca869c1f11539 0x405c1a38bc903d2 0x10947c34eb385ae)))) (q (q (q (w 0xeea80bc8c90ea2 0x124286ac98b083e 0x42541d883b30a56 0xec602d83fb0c72) (w 0x1c5438487451771 0x107c2dd903b1d32 0x167c80b86bf1c2e 0x18e41d88da71bba)) (q (w 0x2504031805b07f6 0x270c34d83fc8763 0x2f405d8a948923 0xbf617e87b2817b) (w 0x1eca0c4c1890f65 0xa343d941818302 0xa4614887b2851b 0x1eca157c2af0f65))) (q (q (w 0xbc43d9452b90ba 0xa4e14987b285e3 0x1eca14ac2950f65 0x3d43d9459f90be) (w 0x38e07187b281eb 0x1eca06fc0df0f65 0x3bc3d940e781ce 0x3ee07d87b281df)) (q (w 0x1eca0c2c1850f65 0x9dc3d9427584ea 0xbae17587b284ef 0x1eca176c2ed0f65) (w 0x63c3d9418b8316 0x6461408190831f 0x1eca180c3010f65 0x24143d942ff85fe)))))) (q (q (q (q (q (w 0x21764c887b28e2b 0x1eca42fc95d0f65 0x252c3d94905935a 0x30e14080c29297) (w 0x1eca4aeca6d0f65 0x26dc3d942c98592 0x25164a287b29323 0x1eca199c3330f65)) (q (w 0x2a8c3d949ad951a 0x29b654787b2936f 0x1eca51fca3f0f65 0x29d43d949fd93fa) (w 0x28e651c87b294eb 0x1eca537ca6f0f65 0x1dac3d9410f821e 0x2a365b187b28ed7))) (q (q (w 0x1eca547cb6f0f65 0x2d9c3d94aa396ee 0x2d1e5a387b296c7 0x1eca469c8d30f65) (w 0x236c3d94b679766 0x2ab655687b291b7 0x1eca5b7cc0d0f65 0x30a43d9495392a6)) (q (w 0x2ece61c87b296ef 0x1eca606cc330f65 0x30f43d948d591aa 0x307e60f87b29853) (w 0x1eca619ccaf0f65 0x32c43d94895912a 0x30f667087b29873 0x1eca653cca70f65)))) (q (q (q (w 0x373c3d94caf9a9a 0x33866cb87b29963 0x1eca654cca90f65 0x23b43d94d4d9cb6) (w 0x7d60fa87b291db 0x1eca6cbce670f65 0x29fc3d94dcf9dde 0x385e76c87b294ff)) (q (w 0x1eca72dcec10f65 0x39643d94d119a22 0x2f7e5ef87b29cb3 0x1eca458c8b10f65) (w 0x3c1c3d948bf917e 0x296e52d87b29ccf 0x1eca467c8cf0f65 0xe7c3d94ec19df2))) (q (q (w 0x26fe4df87b2873f 0x1eca5e1cbc30f65 0x6dc3d94aa7954e 0x349669287b2836f) (w 0x1eca739ce730f65 0xa043a946f58dea 0x3b6681787b28ea7 0x1eca4d9c2811365)) (q (w 0x19743d948fb91f6 0x334e1408cd28cbb 0x1eca193c3270f65 0xa0416044d989b2) (w 0xb0660487b28503 0x1eca323c6470f65 0x308c3d948999132 0x241e48387b29813))))) (q (q (q (q (w 0x1eca5cccb990f65 0x33243d94c239b2a 0xbd617a87b29993 0x1eca6cacfe10f65) (w 0x426c3d94eef9fd6 0x310e62187b29df3 0x1eca783cfc30f65 0x283c3d94c2f985e)) (q (w 0x3e607c87b2941f 0x1ece415857f104d 0x2302415c4b11485 0x38fc1dc4fc399b2) (w 0x3c6c1454fe187e6 0x18c455b4f1b81ae 0x3e545d34feb8bce 0x3447d550178272))) (q (q (w 0x28f40e881bc9f57 0x1a12817c12b055a 0x3b7e31286891dbe 0x1ece3d984591065) (w 0x3e0e5088f8318a1 0xaa42cf80bf1825 0x18a445882750a56 0x9dc17582928b3f)) (q (w 0x33ac6b390b49827 0x154e29185531862 0x249625284651249 0x24224eac4bb13a9) (w 0x2ec64a4c3199c2 0x189c2328dc5155e 0x2ee252867d0a46 0x1572557c2d3211d)))) (q (q (q (w 0x1a222aec3971932 0x176c2c38bd70376 0x18ac24c86130936 0x3e5c36241bb872e) (w 0x299c74f4bd797d2 0xdac4444a678b3a 0x147c280861c9113 0x11942538af8992b)) (q (w 0x3c44d9856495f3 0x26ce24084890c2e 0x12825d4cba91815 0x142427e83cb2066) (w 0x359483f4c99983a 0x11941b48913077e 0xf2c6758b9f0a42 0x307428484fd095a))) (q (q (w 0xd2434449139932 0x149c33f4c998cfe 0x377274fc6270c92 0x5d416e81c703da) (w 0x18546da8292a067 0xa942c58c4507c6 0x31167ad86a3118e 0x1efc3da80250f6d)) (q (w 0x36d618883150f8e 0x357462e90291219 0x2f4281dc465094a 0x414777507f8d4e) (w 0x183c1484eef97d6 0x331e2918cc6a11f 0x128a83cc1e120f1 0x430a29ec49f0a7a))))))) (q (q (q (q (q (q (w 0x5d4737509b889a 0x270c1ee88a49cdf 0x40c09248a58a46 0x1da285ac0790966) (w 0x9c04d50c38e3a 0xb6428c8838a1af 0x436e1ec85a0a1b3 0x437616c86591792)) (q (w 0x73286fcb571191 0x5ac1a550e180ae 0x3a9c4dc424f849e 0x43960c38a5aa1c7) (w 0xa3a873c5bb1941 0x2532874c301117a 0x315a875c211042a 0x315e32c8cff0c7a))) (q (q (w 0x43b611990eb0be5 0x16da6b9cd730a71 0x37444f646618cc2 0x436c70450ef861e) (w 0x2a5c09450db83b2 0x15941018030952f 0x366454b50f1831a 0x1f7c49787d2952f)) (q (w 0x2bfa3e7c7d50f9e 0xa145f388490c06 0x16dc2b281731d6e 0x2bbc62d47d3814e) (w 0x180c54e831107a6 0x38144908ca11bea 0x20142dd856b047e 0x1f4e3e98833106a)))) (q (q (q (w 0x1f4c24690d91009 0x139c3e787c909ce 0x162c22b83ab0f8a 0x2a5c45b83c506f2) (w 0x245c006861721e2 0x16042038395080a 0x164c1b483bf0b1e 0x184c2328c8b10d2)) (q (w 0x58409647cf897e 0xe5448b87cf0fa7 0x322c43484bf077e 0x198414947cf86d2) (w 0x43c43e7818f036e 0xe5448b800d116e 0xefc30b861b078a 0x322c43484bf0b16))) (q (q (w 0x11fc09441b786d2 0x11941d4804b097e 0x12fc1b483bf0b02 0x6de64581b710d2) (w 0x2e221cac5ff0cad 0x20320dbc369036e 0xea675b82d90fa6 0x1a2435b834920f1)) (q (w 0x2c1442a83498cfe 0x15942cc85b70406 0x160442383a902e6 0x214c20083ff109a) (w 0x163c27383cb087e 0xda40768b891222 0x185c309860d097e 0x6dc675841310d2))))) (q (q (q (q (w 0x1f4a101cc8b08ce 0x19fc3e443a9897e 0x1adc27c85f30b76 0x1f0c31888ab1012) (w 0xeac75b82d90752 0x16dc2b287c702e6 0x21a4309860d21e2 0x33ac23f84e70826)) (q (w 0x185c1ff84350802 0xf2c219858106d2 0x6dc645846707ba 0x54460043a98406) (w 0xd240c8443f8a72 0x16ec2b287c919a6 0x9042fa85f30b32 0x1f5c41e883f0f1e))) (q (q (w 0x16041d4800d087e 0x10cc200843507fe 0x139c23f83dd0796 0x184c30684bf06d2) (w 0x6dc67584130c2e 0x80c3188c8b08ce 0x180c732875c8323 0xa2c143817502f2)) (q (w 0xd261198ed08407 0x6461b481911711 0x274c1ef89b30cbd 0xea623386130796) (w 0x184c28c89b30cd1 0x1e3412085f4887f 0x1f1405387d5106a 0xea421a843f0b32)))) (q (q (q (w 0xda40c8858f0b16 0x6dc2098465097e 0x13e450641918b26 0x1f5c41e883f1086) (w 0x139c20988710a66 0x29c43886b68753 0x1f141d4867f0f7a 0x100421a83ff0b02)) (q (w 0xf742c783cb0866 0x33ac2c9819116de 0x186c2338465036e 0x646542860d0c26) (w 0x1e320dbc50b1ca1 0x12c6ba43a982aa 0x10ce3058b7887ff 0x3221ac0a70f79))) (q (q (w 0x28a4546443f81ce 0x342444a843e88cf 0x19642f48a44887f 0x2d7c67c447f8cb6) (w 0x282a305ce07022a 0x5f2330c5bd070e 0x119481347cf9832 0x1f5634b8c488fa7)) (q (w 0x1b1a3ebc9411139 0x62414947df806e 0x109c5df418985fa 0x7b45ac90de901b) (w 0x3bac1a384f309d6 0xb644908bc902ae 0x5947e741ed8c72 0x3402429c51905f6)))))) (q (q (q (q (q (w 0x7c42f748958c3e 0x22ae16b823b050a 0x3f620d2c0390349 0x3c945b948b785a2) (w 0x3547d1492f9192 0x37742ce892e9367 0x23407a814e941b 0x2a5e2128fcc950b)) (q (w 0x17b2577c1e91291 0x105c2f64aff884a 0x2dbe2588bea960b 0x2dce03981030245) (w 0x12bc51289e50749 0x356470f4a258c42 0x3fa25bcc5bb212a 0x184c24c854b087a))) (q (q (w 0x17ec39b8bb4887b 0x2e265b686710dfe 0x2c6658c82071c3d 0x28962bf83c91449) (w 0x32dc4778a2903f1 0x367a5dac18f0316 0x172455c4bbf8066 0x11b408384a297cf)) (q (w 0x307c0064c498c5e 0x116c1ac8c189917 0x11e423e801b02fa 0x1c0260cc0d51332) (w 0x271c0be86eb2082 0x2cf42fe863b1d6e 0x271e86680d705b2 0x2cf44e385ff19fd)))) (q (q (q (w 0x38cc6cf49c785b2 0x1b34406806c99a7 0x19aa036c0cf0d7a 0x1a3c6288a111e26) (w 0xdc03646cd8a26 0x1b62128ad3076a 0x4f21edc4ad07b5 0x15da67fc7bd11f2)) (q (w 0x1262680c7990322 0x19ac30486130a76 0x3a8c1ed453b8cca 0xf6e352852f1a02) (w 0xb1e35284ad058d 0x16bc1638169179d 0x21bc3dd4d018d4a 0x14ec6bac2cf1eb6))) (q (q (w 0xf6c3528393179e 0x14ee68084ad1226 0xb1c2878d750cd5 0x1a944898d010a76) (w 0x1a947ef857707b6 0x142c0b48d1c858f 0x10d46ed83db8d4a 0x33fa1edc3db094a)) (q (w 0x1eaa287c7990056 0x143c1ed85e51afa 0x143c01585768a1f 0x3e3c3e2450f87b6) (w 0xf6e1ed87ba8a77 0x10e43bf80671b49 0x193c74185210aa2 0xf6c47c86a50a1e))))) (q (q (q (q (w 0x5c47d0877e8bcb 0xf6c06a85e502a2 0x37f416387b90a1e 0x23e43f28bde87b7) (w 0x143e1ed802b02de 0x1ef4053869d0f89 0x17963dd83db1eb6 0x34bc76c8fd50019)) (q (w 0x17946ae8dc5094a 0x142c46a86090c26 0xf6c7ad86a50f76 0x1484511843c8a17) (w 0x31822f2c6130c12 0x17941ed8f5b0d4a 0x1a9456083db11aa 0x9e47ad828e8bcb))) (q (q (w 0x1eae0c282948d3b 0x1e7c3d48ab70ef9 0x179628985e48fcb 0x1a9472c8545073d) (w 0x10421cfc5e507b6 0x2f5c38345458b72 0x19147ad8c608bcb 0x1a941ed851311aa)) (q (w 0x10e404d814e91ab 0x7fc0c781690aa2 0x3d6c33580c9168e 0xf1435283db0a26) (w 0x1f920ffc8d50a42 0x5a42a884390f02 0x144c163850f1442 0x14841cf87b10d4a)))) (q (q (q (w 0x144c65d81ff11aa 0x142a0ffc3db1eb6 0x17920ffc1ff11f2 0x3a6a163c30d0612) (w 0x3c3c4a6439f8702 0x1b143e543c5862a 0x1f43d843db9102 0x142e09c814a80fb)) (q (w 0x1e743d4908b0f59 0x6fc3188a7a8a1f 0x60451487708d4b 0x9d45e1885d159e) (w 0x18a445882a88f03 0xafc15447cb84ea 0x1d042178872857f 0xfcc2e383f6885f))) (q (q (w 0x1f966b7849a87ef 0x19622c1c5830f61 0x12b4225487393a2 0x235672d87b09103) (w 0xb4c59d84751fb1 0x80c46e8d7893a3 0x180c136826f02f2 0x1f7a101c2870516)) (q (w 0x1f7e1dd83b50022 0x26e24d2c4f11349 0xb647348ea71e36 0x2c9c7f749b984d6) (w 0x2e6c3f84a7b862a 0x2d1e843880a9583 0x2e6e3f884590fe5 0x22aa5e1c4b10a9d)))))))) (q (q (q (q (q (q (q (w 0x26e434487c30b72 0x22ae135829d060e 0x1fca0c3c1870f61 0x25424dcc1ff004a) (w 0x2eca5e7caad1c3a 0x2ece3b782c905e6 0x12ac5ebc1031bc5 0x63c14a4bdf9766)) (q (w 0xbcc4ae4c6181de 0x5bc258812d1977 0x33fe3de80ef0f7e 0x29ba3b5c76b0f61) (w 0xbcc14a4d018d46 0x34be783800c9a3b 0x2e9a67fc2f319fe 0x357631390431fce))) (q (q (w 0x3b3a6b7c32708cd 0xfa458e4d759a8e 0xefa1f4cf5b1146 0x1fd21efc3e507be) (w 0x186414748a3864e 0xd2c0b98f50963b 0x1dc3d882f3052a 0xa326bcc12300a2)) (q (w 0x22f46bc4ddb82e6 0x19dc19a4d798206 0x39cc30d804d0946 0x7940c089bf1962) (w 0x1dc7e1835519b2 0x21c219ac2970206 0x1ec40ce829b04d2 0x20fa19ac307066a)))) (q (q (q (w 0x8b41208f350bee 0x14401f81cd0af6 0x48c58e81730f1e 0x40c45e8e6716e6) (w 0xcd441e83a10c56 0xcd441e85831af2 0x47c24f43359af2 0x15ec0278617163a)) (q (w 0x47e081862b0742 0x14403b8b870f61 0xde459881868bef 0x17de0b985f7009e) (w 0x67414d82690519 0x20f42fb8ed70f62 0x8a4113821b023e 0xc1c08183351252))) (q (q (w 0x227c6bc88a31af2 0x47e17987bd19fe 0x300210dcda90f81 0x5bc2588227917a) (w 0x47e3de8cff023e 0x2a4006807b0f2d 0x8b429a853315b6 0xcd627887ba8453)) (q (w 0x32bc1138bb30452 0x3413c8870844f 0xcd456d42299976 0x227e21385328bef) (w 0x20bc410879709e2 0x12ac11480730bee 0x89e0b0822d044e 0xd2c14a818b0649))))) (q (q (q (q (w 0x89c0b088bd05e6 0x12cc6174227845a 0x47c3de82270453 0x37c13c8290844f) (w 0x17de49787ba8523 0x5cc451c8bd1a39 0x89c02887b1039a 0x4141938a8c844f)) (q (w 0x26fe1788c429253 0x89c3de84b30e29 0x2a360818ed48e2b 0x297a598cbdf0f75) (w 0x26c432d83570b32 0x29040c78295059e 0x3d4a4d8c4f10c62 0x1abc17988a3181a))) (q (q (w 0x290632786310a5e 0xa7c490819d2021 0x27f414a8269059e 0x344d88a41031e) (w 0x3fc08184f10f62 0x1e4a4d8cb310246 0x315429c427f84fe 0x13c44d8815102d6)) (q (w 0x10943fc47939662 0x5ac09181050fde 0x24a43da49b184fe 0x89c38a88bd0f26) (w 0x26a113c11f0f7a 0x139c334814f0b5e 0x63c0c5827f0a66 0x296c5378d010cba)))) (q (q (q (w 0x47c7ad88bd02c2 0xbd204dc2270f8e 0x37c34e42f58d46 0xd2c56681e48cbb) (w 0x2b644ae89bf004e 0x296c5b98277001a 0x26c0b588bd21d2 0x1f1c32e8f5b0f7a)) (q (w 0x9e3de8229044e 0x192c1668a8d0245 0xd2c46081d304ee 0x228c3d58181064a) (w 0x26e45e82f302c2 0x1ef20e9c27f0a71 0x9a04dc0270136 0x303461942278b1a))) (q (q (w 0x1abc45e82f302c2 0x2ffa114c4e70a5e 0x3d6c3d5800d0206 0x4394114465d8cba) (w 0x5ac0e942298c62 0x164c11481d382a2 0x1a7445e865c8d3b 0x74e0e983548cbb)) (q (w 0x3f0c0e982cf1981 0x18c429786af0452 0x89c2c9865d0f8e 0x47c3de80270136) (w 0x9dc47240278f8a 0x21c404dc355069e 0x29b208fc1611146 0x9dc16641d3820a)))))) (q (q (q (q (q (w 0x9c25a8c2e844f 0x2f2c34440278f7a 0xb360b58de68453 0x1ee21a7c615051d) (w 0x2b6486b465d8322 0x3e541a5814510c6 0xe3e7e38677071e 0x1a2419281fd20f1)) (q (w 0x9c2458161071e 0xa540fa834f117e 0x7d6147827904ee 0x1ec43da8fb3053d) (w 0x9a40f285dd1116 0x7d4147827504ee 0x1ec20fac2950316 0x18cc60041fd8b22))) (q (q (w 0x1abc7838c61001a 0x47e08f816103ea 0x47c22c8aa50f75 0x3efc013411f804e) (w 0x49c087828e871f 0x5bc013848b1802 0x12ec1c7410f823e 0x2182087c11f021e)) (q (w 0x2e5c1a5811f860e 0x131c76087c904ee 0x1f1c0fa848b071f 0x131e013810f05ea) (w 0x842638c011a5d 0x1aa404d44c7852a 0xe3c096409b851e 0xbd43e3809b098e)))) (q (q (q (w 0x7d414a80270916 0xa92013c161021e 0x2e5204dc7c70d46 0x9dc43842a582a2) (w 0x2da41a542f5972e 0xa9631c82a505ea 0x1efc15281910f75 0x7d43e4810f004e)) (q (w 0x9e087834f0136 0x1ab47e38277051d 0xa54087802702de 0x26e2c58816804f) (w 0x34ea013c2f3004d 0x344453f410f87e6 0x22f401341f58d36 0x1de03b87b0804f))) (q (q (w 0x32152c6950c69 0x4145198bf714ae 0x1a46d487fe85eb 0x12d42bf82f48697) (w 0x1ec4543834a85eb 0x1e5c42585e70b22 0x15fc0b082f5054a 0x11643de8621096a)) (q (w 0x2142152cf590756 0x1ef425a89010b12 0x32152c2a508b2 0x15fc5fb8a57059a) (w 0x240a166c16b096a 0x12d4166c2cd17e2 0x3d641d584590f7a 0x28a152c2a502d6))))) (q (q (q (q (w 0x9644b180b50806 0xbd603d816b03be 0xd2e28884431b15 0x12d42bf80ff17ed) (w 0xfce53987c0871f 0x1f043bf82411521 0xb32120c7b10afe 0x12d42c8824102d6)) (q (w 0x415c1d584590f7a 0x1f1a0b5cf59054a 0x3c8c3dc4241921e 0x1ef42c487da854b) (w 0x2fcc30f87c90482 0x6442bf87c10f8e 0x1eea120c16b0f76 0x21cc4ce416b82d6))) (q (q (w 0x9065398240859b 0x3e3a201c1910fdd 0x2752120d0570482 0x9043e444c781da) (w 0x5ae0b584c11202 0x5e4120d01f12f9 0x40041db459188c2 0x1c1c031801921aa)) (q (w 0x16444628b370d9e 0x118422f896905aa 0x9ac1f68afb0bfa 0x181c31d873e8b23) (w 0xeec3a2837b083e 0x2d8400c819d076e 0x2b2435f463380c6 0x1c0c38387090c66)))) (q (q (q (w 0x2bec4628b371bda 0x2e42319c26b07da 0x70430386391a66 0x1c246a287430eea) (w 0x5e41358a050e06 0x1a761598b6c8383 0x1242354c25b0409 0x36d477044918962)) (q (w 0x25140d582be8e2b 0x9d451c8acf003e 0x6ac48242bf830a 0x1f1a3c9c2750552) (w 0x2b23d5c7c910c2 0x88c006808d00f6 0x2944154810101fa 0x241447789b70f26))) (q (q (w 0xa3c314827505fa 0x338c45e877f04ea 0x3cda3edc15102b2 0x138c3444863888a) (w 0x178c1e587610296 0x97421c84451c8e 0xfc0488aab015e 0x253c1e5425d808a)) (q (w 0x2e9a438c7d5089a 0x11341e5902d0a92 0x3e0405987610872 0x87c2718d9890e7) (w 0x51c442876103be 0x2c055844501f2 0x3662055d0c70a1a 0x99410f841120aa))))))) (q (q (q (q (q (q (w 0x24404987610c3a 0x431c43980ab015e 0x41da055c6290a1a 0x78417e8091203a) (w 0x138e0778a38843f 0x3f406f862909b1 0x23ec19b84e3001a 0x12ec2bb44e38f32)) (q (w 0x13451e8d0510e7 0x18a45368d97037a 0x1f6c0a887bf1862 0x2a22026c4e30f32) (w 0x28240e587b900a2 0x1a1434b87c3047e 0x149443183ca89c7 0x88c11284e30a3e))) (q (q (w 0x64c0de8c25065e 0x254c0a744e38f62 0x54427182ac8fb7 0x13413a8d390c52) (w 0x218e472885c89c7 0xf2c21c809f0162 0x24417e85010a22 0x10402380ae9117)) (q (w 0x1ef46388d430a92 0x18745d384e108b2 0x52c3dd8f950272 0xbf4048888b01f2) (w 0x18a4477832d065e 0x99405940478016 0x350c341854910e2 0x25c43de85231ac6)))) (q (q (q (w 0x24143dd825d08b2 0xfc02281b30156 0x138c02382b107fe 0x54419b82751a72) (w 0x32023c04d0c52 0x22c40d782af01c6 0x11c29582ad136e 0x55c3df862904ea)) (q (w 0x40947df4047809a 0x17842a68411092e 0x241429284390142 0x335c0a48c910796) (w 0x3470e80bf0182 0x3efa060c7bd1436 0xffc021803d0156 0x1ef431482750182))) (q (q (w 0x24443180ac8157 0xf4477832d05fa 0x2ae06080ab0086 0x1f2a060c50d1f7d) (w 0x1eec8638b670356 0x1ef406080ab08b2 0x42e2055c33704ea 0x290c34485490456)) (q (w 0x241417590170c92 0x220430e8147110a 0x23407a8523150a 0x10cc01085648183) (w 0x2842f08765015e 0x2f02010c8ef0a46 0x1a242cf822b04ca 0x844828971028a))))) (q (q (q (q (w 0x391c43687d50b6e 0x302447780c10a02 0x3d4046821f130a 0x148c0838109001a) (w 0x1efc3148d390156 0x1340888157008e 0x1efa010c33702a2 0x136082804799c6)) (q (w 0x1e2a050c0030041 0x21ca055c78d08b2 0x22f40a881270962 0x9d451f800c8183) (w 0x30408080fd023a 0x30c409140c182a2 0x30645e81510182 0x373a071c9f50f7d))) (q (q (w 0x3043df40f98c46 0x218419e81cc823b 0x51e02880830f62 0x1e443c488770f19) (w 0x1f1c0918159028e 0x49c25f84ab11da 0x33240b987c902a2 0x30c413a8b671c2e)) (q (w 0x47608e88bd0142 0x3e4679862f0665 0x54445e811d01c6 0x30c406083370142) (w 0x2a9c6f58e948183 0x14ac5368193060e 0x42431787c1120e 0x2174006857705ca)))) (q (q (q (w 0x233c42f8aa50602 0x3e613a87c71d06 0x1f24084811f0a55 0xc1c32787aa823b) (w 0x51e05087c901f2 0x51c29581071915 0x9d422c87bd023a 0x47605087c901f2)) (q (w 0x30845a9909b0f85 0x12411182190f82 0x5441548a650f26 0x2d9c28687c91a72) (w 0x431c1998275051e 0x19343de80a1066e 0x3043cc811d0f76 0x2843e480f9023e))) (q (q (w 0xfdc7578d90823b 0x24846ee838107b2 0x22fc25b82cf0f72 0x1eec28690c70906) (w 0x18bc3e087bd08b2 0x3e408e860d0c5a 0x11c29780a10f92 0xdec08740a18182)) (q (w 0x3dcc07c87c88183 0x37aa07cc7c70602 0x241c2958193060e 0x1e0415f87c91452) (w 0x28a4295410f8c5e 0xb3c6e48acf060e 0x43c3d88adf047e 0x28413a80030f82)))))) (q (q (q (q (q (w 0x3e343dc410f8c5e 0x1efa08ec5bb0b1e 0x3e63e380f9021e 0x285c3df89811eb1) (w 0x1ef42bb8d9d0f8a 0x3e63e380a101f2 0x452087cd290f75 0x27f451441478142)) (q (w 0x9d40a380c909b2 0x36743de862f066e 0x3e43e185890f8a 0x103c1dc40f98f8e) (w 0x6ce2078116828f 0x32ca10cc3c717dd 0x16543d842238c5e 0x97601387988457))) (q (q (w 0x1eca132c693216d 0x183c151428fa102 0xabe0af8ef08547 0x3fe215fc15f180d) (w 0x1a5c77342e58c4e 0xcb607b837085d7 0x32aa199c6251271 0x189c52143718966)) (q (w 0x10ce2238ca48823 0x154a0ddc5290375 0x12c44524439895a 0x13862bf8c76897f) (w 0x3d5a191c1650645 0x9d461344e38c86 0x154e2368c048a9b 0x24522cac697196d)))) (q (q (q (w 0x189c415459f8976 0x17863118bda8b6f 0x3bba2aec4b30ab9 0x1c17a460f804e) (w 0x187616c8d2485eb 0x113a316c6270da9 0x82c58c444f82ce 0x1d962bf8ede8dab)) (q (w 0x35723c0c5c32151 0x24016478b864a 0x15e63128578805b 0x3baa3c6c4f11ba9) (w 0x57c7cc47938c72 0xe1e1c383f68f57 0x10f21fbc1791409 0xb0c1a7443d8c12))) (q (q (w 0x1ec2161c6151322 0x95c3d8425584aa 0x6060c087b084af 0x1ec2125c24b0f61) (w 0x9843d8425f84be 0x16362c687b084c3 0x1ec22c9c5930f61 0x9343d845878b0e)) (q (w 0x73e0e787b0849b 0x1ec2041c0830f61 0x1fc3d84087810e 0x1d603a87b080ff) (w 0x1ec20c2c1850f61 0x6ac3d841d183a2 0x6b60d687b08357 0x1ec20d8c1b10f61))))) (q (q (q (q (w 0x6bc3d841838306 0x7560ea87b0835f 0x165a0dec1bf0379 0x6fc0444597837e) (w 0x22e0df808a8113 0x2ada0dfc00b0a15 0x179c352450b8bce 0x1a9613890ee8c13)) (q (w 0x1ec616e8e6f1bb9 0x1ece40081911005 0xaa23e5c1af0019 0xa2a415c6291566) (w 0x278a42fceb7128e 0x196c32b84e70bfe 0x217c0b985650b32 0x218e13a8ec090bf))) (q (q (w 0x2bca438c1b1054d 0x11943138523074e 0x255a1d3c4a51226 0xfd43eb4873a0fa) (w 0x29243ebc4931e66 0x203a445c63910b2 0x572451c84f1942 0x4c14448a58dc2)) (q (w 0x3ff2458c0d1022e 0x18bc6d048bf80fe 0x397430a85789183 0x6222bccd8f1986) (w 0x1b120c4c61501ea 0x3ac247dcfbd1dda 0x6bc47b490189e2 0x414094892d0732)))) (q (q (q (w 0x23aa47bc0870966 0x74603f807703a2 0x2982473c68d11cd 0x6c453445af8b5e) (w 0x243e045821c91d7 0x2c248ac5bd1609 0x1a0a01dc0b50076 0x22a494c6851996)) (q (w 0x166c6f2401f803e 0x1d5c38584f7048a 0x36e2045c7090d86 0xb54241870308ae) (w 0xaf41d8858289ef 0x166c2f484d30776 0x1f0427b8ddd1242 0xd5c1fd83c50b76))) (q (q (w 0x14340768b271492 0x1ee431c84bb1eda 0x11643e387c30f76 0x49a15ec26b0a5e) (w 0x3247e440e181c2 0xcc600807720d6 0x38607e80e089a7 0x353c7d684d30019)) (q (w 0x3860b784bb01c2 0x378c09680231211 0x12ec0b78f6d01da 0x134e6b585648047) (w 0x4ce0da81b90265 0x4068875f21a1 0x305c46484f785aa 0x22a3abc63913e6))))))))) (q (q (q (q (q (q (q (q (w 0x38245e4806b00ce 0x166c79990d50caa 0x18e44f983fb0eae 0x1f1c3dc894110b2) (w 0x19e22c8d9d0f32 0x22e3d680a70f41 0x122c3a980a7051d 0x1d4e0d88fda851f)) (q (w 0xec40e5838319a1 0xc2c11f859b06b6 0x21845e48793127a 0x1f1c3db863905b2) (w 0x255c430435b9b3a 0x1abc191877e8763 0x248427380e10a16 0x27cc2f3866d0c62))) (q (q (w 0xec2070c7c70c72 0x38416a875790b2 0x1f1c3dd863913e6 0x1d4c1ad83371b3a) (w 0x13ac82d40e1852e 0x1ed415e87bf13f6 0x19c2f38d9d0f8e 0x116403380e107f6)) (q (w 0x204a033c7c10f72 0xa9403340e1814e 0x37b4629828680cf 0x1bb437f82d504da) (w 0x295c519892a854b 0x4140b082bd958e 0x6bc08482a686b7 0x302c62e88ac8ddb)))) (q (q (q (w 0x27aa456c62f08ca 0x943cd49398192 0x253e01b8116928f 0x4d21b5c8e306d5) (w 0x2be41b58bc50a0a 0x185c2a1849a826b 0x189c21d83970c36 0x19dc31a443b820a)) (q (w 0x2fac24f8dd7054e 0x317430f857f020a 0x19dc6b181bc8a0b 0xab446c81fd065e) (w 0x187c2bf8105119a 0x3546848824855b 0x41445645438192 0x11a42f0800c8c3f))) (q (q (w 0x2cfc58b45e18c36 0x28ec36885b90c06 0x1fc71446d1833a 0x25a61ba82c892bb) (w 0x120a233c32908cd 0x10146eb49b79aee 0x3bc0c28294880b 0x33242f08560937f)) (q (w 0x30ac00645e18ede 0x146460e49d59e3e 0xf40208c0a93c7 0xaac11081bc93d7) (w 0x88613e8107208a 0x245a2f0cce10bc1 0x2816093812b00ee 0x49c09580771259))))) (q (q (q (q (w 0xa9c0d581e4942f 0x286e3b888ef04f6 0x94e1c082531415 0x79251cc1871295) (w 0x23c17a4a3b8496 0xbd613e8e5c811f 0x28f600d80191189 0xfda319c5910c65)) (q (w 0xfde462899d05aa 0xf0a51fc2d51fb1 0x369c2cd8ded04ce 0x3e1c4c485ec84cf) (w 0xbd607e82f49483 0x8dc5ba8ea51bdd 0x29461ec898c9487 0x28413a861d15bd))) (q (q (w 0x297e1888be68c3b 0x1532485c2611215 0x153617889ab0356 0x198c4a283dd1911) (w 0xf7632185a91166 0x16a659588fd197d 0x26ea331c3290dd9 0x6ac41549ab86ba)) (q (w 0x240c448482b8bae 0x5cc46248918956 0x10146c449bb83aa 0x48445f800d144e) (w 0x1992090c07700fe 0x259444744059eb6 0x2b5c27189d30a4e 0x223e19990aa8ccb)))) (q (q (q (w 0x3e7a45fc19d1345 0x8f46d449659656 0x308c30749a380d2 0x7fc01287ee8c1f) (w 0x7fc01287f094cb 0x3a746774a6d9006 0x29be29186270666 0x280c16783571bc1)) (q (w 0x1e6c501c0d5118e 0x2a1621b90b094ff 0x189c2918c591959 0xfbc6988c18950f) (w 0x35449982dd1c8e 0x22d40064a8989ce 0x2e7c2ea8e8e916b 0x112428885010796))) (q (q (w 0x12fc1e544498a46 0x5c45074a8d85ca 0x1144047878a9523 0x270c25f8bad0796) (w 0x23e29184910962 0x2afa228c1711b29 0x6362d9818d06e6 0x32621b9c4911519)) (q (w 0x234c80788d10586 0x2bcc5438c59080e 0x148c3138465094a 0x1a142038a868587) (w 0x148c23284a515e6 0x1f5482a8682897f 0x1e2e21b8f2e8b67 0xf2a43fc87f1aa5)))))) (q (q (q (q (q (w 0x12ec0b78f311f5e 0x13f428f855091a3 0x120429f835289fb 0x142422185f907ca) (w 0x184c32583cb172e 0x1a1c5a78dad188e 0xffc6a943538ba6 0x384a284c00d0212)) (q (w 0x153446a451f93ca 0x293c1a583ca8a7f 0x2b21a5c16f149a 0x17cc11680b307c2) (w 0xd0a1f0c5b919fa 0x19a4167828713ba 0x9fc071853909ce 0x19a412b891c8cd3))) (q (q (w 0x1edc50d86430c4e 0x16c40c180c90f7e 0x41450d81d10246 0x18c435b86270f6a) (w 0x7440c38a5a83a3 0x15ba0e8c6310d6e 0x19dc0c984a306f2 0x185c2ab8fb91182)) (q (w 0x155e08286270c32 0x1dc30bc07f0019 0x14e41818ccc80ef 0x57c2d8815104fe) (w 0x286c31886b70c86 0x73c54c4669820a 0xc0c3c782050fce 0x19a4403883f02be)))) (q (q (q (w 0x16c40c185650052 0x41450d86310d6e 0x7443e0855702a2 0x21720c1c5770f6a) (w 0x37c26c41818302 0x3bc3e540df81fa 0x18a406f84d91b2e 0x338c43c879881fb)) (q (w 0x73e3df87b70f76 0x42448341838306 0xbfc0c041af835e 0x6ac4a288d48303) (w 0x9d40c088ef0552 0x1adc3da86290306 0x25e43dc41818c62 0x24480283ca8307))) (q (q (w 0x38c2da808304ae 0x60c0f081df02a2 0x1ed40828a1b0f6e 0x15dc3df818105ca) (w 0x1f1c27889c683a3 0x7443db87bb0f72 0x26b446a42ff8f7e 0x1ed408280fc8aaf)) (q (w 0x35cc41a40fd85fe 0x1efc3dd845909e2 0x24fc5cd85658142 0xbfc0e887c701fa) (w 0x3edc1e140fd839e 0x6bc4a98a38839f 0x24fa0e8c7b501fa 0x155c0e887c70aca))))) (q (q (q (q (w 0x3f60c087b501fa 0x1b20c0c33b1119 0x3c6c299806d88ea 0x1ee42128181133a) (w 0x1eec08881830f86 0x33c23a87de8303 0xbfe0f58e2e83a3 0x1efc07e81810f6d)) (q (w 0x6060c381d481fb 0x139c2abc30114c1 0xcf42fa85330b32 0x322b2c4250c62) (w 0xc044678b73137e 0x26040a8877f117a 0x1f0c3e386431a1a 0x16d65cc867e8b63))) (q (q (w 0x16c4334ca970f85 0x1eec3dc84590f7a 0x3f63df87b701fa 0x3f42d8c0471301) (w 0x18dc59e40fd8f86 0x19de183833b0d06 0x260207ec0fd0f71 0x3f43db468782ae)) (q (w 0x31f45e5849881fb 0x189c34186850c26 0x163407e87be8f1f 0x55c050879a81fb) (w 0x25bc75990e28f97 0x1f7e4cf9021002e 0x1f9e08281630255 0x1ef442ecf830f8d)))) (q (q (q (w 0x1ed2460c0fd08b2 0x1dc25881631b7a 0x18dc45549079b82 0xc2479c87c313e6) (w 0x267c0678627111a 0x3c6c29189070f82 0x230407e88f905b2 0x1f9e25887e69157)) (q (w 0x68c1f78c8d18ad 0x25f444683cb041a 0x33c6c6800d20be 0x3c6c4a4899d0192) (w 0x241e13584b10222 0x5f46ec8e1b0dd5 0x23142768653147a 0x115c064847908f6))) (q (q (w 0x1dc2588a95024a 0xb5416e8f4b1b82 0x1bac7198e30923b 0x68c00786c30e06) (w 0x25f4446800d041a 0xb7416a891d0206 0x1f9c3f68163120e 0x148c6e085b700ee)) (q (w 0x22ac49f88091016 0x15423f3c0fd1182 0x348462885130802 0x3f2455c5230d1e) (w 0x144c22748c190ba 0x1f1c4d980ab0d1e 0x18c446084c90f46 0x2ae3f380fd08b2))))))) (q (q (q (q (q (q (w 0x1c043b48bf921b9 0x180c0be86eb0de6 0xa1c14584f503e2 0x3544b58f150ca2) (w 0xb647218f1b0f32 0x8d42e285f28993 0x1bac38086c3082e 0x3c5414581f102fa)) (q (w 0x1e9c7a580d5210a 0x132416c8e43108a 0x1f9c05582d91e36 0x27cc5fc87ce8157) (w 0xa1c14585ff0c06 0x13267a58f1b1c86 0x34fa18ccb0b0631 0x17165fc89150ca6))) (q (q (w 0x15c41d689610ad9 0x37641e885ed040e 0x306427686531e4a 0x28fc26482dd0b8a) (w 0x3547c1880f1e96 0x24fc404880b0f3a 0x2ae07e87e70156 0x207c2978e7f0c59)) (q (w 0x1fba316c459102a 0x58c03b8dbd120e 0x14bc4538dc10b6e 0x206422c88150a46) (w 0xe242b545b785b2 0x2af43018ad51bb2 0xa1c14584f503e2 0x42144b58de11e2a)))) (q (q (q (w 0x3c6c2db879f01aa 0x206416c8e431036 0x3f405588010c5a 0x1a3c32188da8157) (w 0x2ac07e87c70713 0x363430b812c8b6f 0x370425888bd02c6 0x4b607e80ab0a46)) (q (w 0x50c04e80750159 0xf2a056c90512a6 0xec0598093013e 0x2740f2409f90da) (w 0x152401d80b30122 0x27c1e482e50a3e 0x3d3a28fc62700ea 0x192423583a51142))) (q (q (w 0xf1e31383c9078e 0x2fc062853d0aa1 0x261466b8445001a 0x1ed205fc3cb074a) (w 0x1ed2062c953035e 0x89a062c0c51472 0x147c04f864b026e 0x254c03a8167015a)) (q (w 0x178c20080ae815b 0x89c58b813f19fa 0x93448281e512e2 0x59c03a80ad04ae) (w 0x2b63bf89530a46 0x27c162846b1921 0xa7204fc0750a3e 0xdf40a340af84e2))))) (q (q (q (q (w 0x1e4409bcd370e06 0x27c05781cf082e 0xd045718151045a 0x2b41838e0f0686) (w 0x3244a98f0d09ce 0x3e447a580c51c86 0x95c12681e4813f 0x1dfc0c38c130a3e)) (q (w 0x4fe0b3877e815b 0x376449784170be5 0xa7a0a3cf4b1c86 0x17fc3e885ef0ad2) (w 0xc1c0a3897f0b3a 0x4da0a3c30d0612 0x3e443bf4137882e 0x391c1e380be844f))) (q (q (w 0x1f040a381cf07de 0xa5c72186270a46 0x4fc11383091e96 0x4fc04f80ad1f22) (w 0x27e3cc80c51f22 0x3d2c0578137125d 0xd0411a8ae31c1e 0x1e64062809f0f82)) (q (w 0x194c23b409f8f86 0x17cc2f78601075a 0xc842df8e271e16 0xb4c16d833b0672) (w 0xb3c46a87b4815b 0x3a947de8114815f 0x46a05fc33b2032 0x1c1c3818fbd081e)))) (q (q (q (w 0xf42062ced32032 0x17145688d9f1b9a 0x39d415041379e2e 0x2b8c062833f026e) (w 0x1f0416d82d3017e 0x1e6404f87c3015e 0x16dc05580fd025a 0x1eec3dc87b711f2)) (q (w 0xb2c198409f8b1a 0x140474f8c910bae 0x189c291869708d6 0x139c2ea89868157) (w 0x35a47d040af8796 0x35454485df0f0e 0x31612a8bfc817f 0x1a447c982fb02c2))) (q (q (w 0x36ea07ec7c7013e 0x4b6082800d00ee 0x4de3dc86690f7d 0x189c29f40fd81fa) (w 0x190c56b8f9a839f 0x27c20887c70d22 0x4dc31880fd099a 0x4de2d487c681fb)) (q (w 0x3f2113c82b145d 0x251c3d640fd8b1a 0x93650887c6846b 0x1e6a12bc66d063e) (w 0x104c2f642cb83ee 0x13b43298ae51bb2 0xb742e28c1909ce 0x28fc3fc8f4b0992)))))) (q (q (q (q (q (w 0x148c31381f701aa 0xcc40fb87f68663 0xdcc31382570596 0x3141aa41f78d36) (w 0x31634d816905e6 0x7fc3e341f783ee 0x192c12a8a3a84af 0x3062165c68306a2)) (q (w 0x1f040d085c51e4a 0xb2c183894d0f86 0xb3c16e82d5215a 0x1a6c3cc886f01aa) (w 0x189c0fb8257018a 0x3f434d83730a46 0x1eec2c687b9013e 0x3162dc8b16813f))) (q (q (w 0x2b4c00980111189 0x194c7064011947a 0x126207ec4eb09e6 0x58449841a18c26) (w 0x1eec04f88f883ef 0x95e1ef8a60813f 0x3aa2121c2431e79 0xf2c33585270b56)) (q (w 0x3dbc3468b2b11fa 0x164c04f42cb91ce 0xcc634b8448813f 0x391c23c84571bed) (w 0x112c33c437389ce 0x37a21d6c523095a 0x3fb44ce83090476 0x2734769826b1eea)))) (q (q (q (w 0x263478a423b82ae 0x346c19043c7947e 0x1f0a1f7ca3f050e 0x183c68244018456) (w 0x17d2222c5230c4e 0x11266e68f112132 0x5840fb8903142d 0x3e6a043c4b3010e)) (q (w 0x1a443218ad705ca 0x2b5c1728f668897 0x5a421c446b8d22 0x147e12f8f028993) (w 0x27a235cf5b08d5 0x1a3c537409f8b06 0xccc47e88968a7b 0x3544d243338d22))) (q (q (w 0x152600187b48a7f 0x77c1978f631b31 0x2c5c07982a283bf 0x3e5a079c2a711b2) (w 0x38cc735419f833e 0x67c2de8ae10e82 0x14cc3e084e909de 0x8fc2128d7f0bea)) (q (w 0x1efc3e187b90c9e 0x35ec01842a3813e 0x2e841b38097059e 0x21a449683470a36) (w 0x2a7c5cf839307f2 0x36fc6c4849b1756 0x12cc65a8643013e 0x4146df80e3020a))))) (q (q (q (q (w 0x106457083d0812f 0x14dc16b82d109d2 0x8fc3278adf0a6a 0xcbc1b289f4865f) (w 0x25c29483cb079a 0x27c3da8105196a 0x25e3e082a30966 0xa8e3cc804710f1)) (q (w 0xa8a079c1df01e5 0x1ef43df87c3012e 0x32448c409788b2 0x1e640a8804d13ea) (w 0x13c46e38b95219a 0x165c026c7c70f6a 0x389c19041df8c62 0x41b422c900d1066))) (q (q (w 0x19640ba85fb0c7a 0x1f1c27882d91d6e 0x25c04f866d03be 0xf044c440978f7e) (w 0x3d343e041df98b6 0x25e04f80970547 0x3e2a197cf4d1079 0x25c3db4367870a)) (q (w 0x116422587bc812f 0x2a5c3dc4393812e 0x185407943d18f8e 0x126e1c983d081e7) (w 0x146e259835b0f69 0x5e422d84191579 0x2664782847d0a66 0x1e6472784f10a7e)))) (q (q (q (w 0x126c1d5851b0f8e 0x1ef404b809f0726 0x3d3404f409788b2 0x1efc3e187c1012e) (w 0x6f21c9c85d012f 0xffc3448e79044a 0x1edc183900c844b 0x414309861b044a)) (q (w 0x189c3da8d0516de 0x27c1c980970a46 0x124434d8a8c844b 0x1b32112c097044a) (w 0x34b42dc85ef0b32 0x8fc3e385230c4e 0xe4e04b87b7013e 0x24f48068e4f07dd))) (q (q (w 0xe4c3db866d05b2 0x1df21c9c225013e 0x24ec6d2879f1fd6 0x5c456c8f8487df) (w 0x5c426483ee82e3 0x7e43428a2919fa 0x148c51583290c96 0xe4c04b869b05ca)) (q (w 0x3d343da809f044a 0x23e43e087c3013e 0x1a3c6638d20812f 0x8962cc8a6082e3) (w 0x1d942dc8d7f0f7d 0xe4e11f8e05060e 0x166453084e70a65 0x2bf431884251d32)))))))) (q (q (q (q (q (q (q (w 0xe4c3df82cf013e 0x27c3da8afd012e 0x1ed457e87b70f72 0x1ed408280971746) (w 0xa1c064821887df 0x2eba10cc26904fa 0xbbc49683ff82be 0x86473c81b50372)) (q (w 0x5444fa83070126 0x3a6210ccadf1c0a 0xcdc3188425044a 0x21a412b42258f7e) (w 0x1ee41cb84b31946 0x23f410c82cf044a 0x25c31883370f7e 0xf2c3da8105013e))) (q (q (w 0x8661f785290a4e 0x1edc5f686911165 0x14a429383cb0432 0x15e210cc09707de) (w 0x8643e342578652 0x1adc18381f88433 0x7e63278337201a 0x7e43db810504ad)) (q (w 0xf420fcc1050c62 0x38cc3ae404d809a 0x16c1bf83b884af 0x1343df43ef882e) (w 0x6e410e404d8c9e 0x24c25980850876 0x3221dc8010f0e 0x6e4435827f12c6)))) (q (q (q (w 0xbd46618f7d0eb2 0x104c21581510876 0x13c454b85330a6a 0x3e540a2442b820a) (w 0x9ec17b8099125a 0x330c72e8f7d0372 0x10ac403816105ea 0x14a429383cb009a)) (q (w 0x1ed4082821903f2 0x3a62026c09f012e 0xb5c16890ed03be 0x19b41c984251afe) (w 0xcdc02680970ace 0x2e8c3dc809f047e 0x26543bf41df812e 0x177412188fd05de))) (q (q (w 0xc1c3b285b90bb6 0x25c0ef8903111a 0x23120efc04d066e 0x77c3e341c38386) (w 0x19dc3df41df8f7e 0x193c80689730d6e 0x25c312863103be 0x77e04f823f066e)) (q (w 0xa14184817518b5 0x43b474c82cf1c0a 0xf341358425044a 0x25c3e388fd1f96) (w 0x27c29385290796 0xd7c67441f98f7e 0x3a9416387310f7e 0xb6480680cf01ae))))) (q (q (q (q (w 0xf340fc899f07da 0x77c29485270796 0x134135809f047e 0xa1423a8e8083bf) (w 0x350c1d0800c83f3 0xf2c32483cb1142 0x89619987b68433 0x2c3a0efc1df012e)) (q (w 0x77c3e3424385fe 0xb1e31e8b3c83bf 0x2fa44be42d185aa 0x13c477f82d105df) (w 0x3a1413581df07da 0x1c0a026c09f009a 0x3bfc0efc6bf20ba 0x13602687be85eb))) (q (q (w 0x3f2a199c2250f8d 0xccc02680970b62 0x16041e8404d812e 0x25c026864f0667) (w 0x23a026c7c30f7e 0x23e34d816f0872 0x41465a905f0795 0x1ee21c9c4b11db6)) (q (w 0x33c184830d0bca 0x23c44ce8e2d14a6 0x1edc11f82d9127a 0x23c3e383930f6a) (w 0x14f42588bad001e 0x134291852f012e 0x14f404b4393813e 0x1ee2215c7c7009a)))) (q (q (q (w 0xc84440820d1412 0x34e44b5873b09ce 0x24f48068adf0f32 0x148c336823f05b2) (w 0x3f143dc443b813e 0x14bc72584390923 0x10ec3db87990d36 0xe4c04f804d0856)) (q (w 0x33c18482ee8877 0xb644cf900d1e36 0x10ec135842b07da 0xdcc1d6442b813e) (w 0x1e7406a8fc51002 0x10e4248879886e7 0x10ac1b9869b1c96 0x25c312809f0726))) (q (q (w 0x1ef43e1804d0a5e 0x237c46c404d88b2 0x25e13a80a1020a 0x15940f88d511c09) (w 0x10944c083491d32 0x1f043dc900b033a 0x8fc04b87b5004e 0xdce02687c7013e)) (q (w 0xdc14f827300dd 0xf2a01bc19d0da2 0xdc294852706ca 0x1dfc8058da90026) (w 0xeac11f86430f82 0x25c3da811106e6 0x190c04f8d0d047e 0xde3df804d0f8e)))))) (q (q (q (q (q (w 0x27c11f80970f69 0x64c150406f809a 0xf2c1cd8b1d0af6 0xc0445e8a6b0a0e) (w 0x3a642dc85650b32 0x189c2128d7f1302 0x25e3e3823f004e 0x11042ae83e30aad)) (q (w 0x2145e283cb07be 0x1ee41cb84b30376 0x9c318877f012e 0x27c3e386431a1a) (w 0x1efc026803700de 0x361c18380c4806f 0x1eda037c19d0542 0xde0268027006e))) (q (q (w 0x3b4c3cc80f90f69 0x16e42f781f315ea 0xd1418382b3162e 0x25e11f804715be) (w 0x7cc2d190c305c5 0x27c01b8096818b 0x31204bc643009a 0x16e42f985ef07a6)) (q (w 0xd1418382b3162e 0x16ba062c23f15be 0x18c4171c53509ce 0xc0656f82cf066e) (w 0x1efa1b2cf110859 0x25c73e80470602 0x2b9a180c09f006e 0x7cc57085a3176e)))) (q (q (q (w 0x17cc6bf85ef0832 0xc0618087c686e7 0xc04026846b0f6d 0x9cc35c43018f8e) (w 0x17c02b8113053e 0x15e0ce8da91412 0x25e18080970449 0x11c56f82cf05c5)) (q (w 0x39f41f487b70c62 0xdc026809f012e 0x1f0201bc7c70f7e 0x28433b87b51ba2) (w 0x112204bcb950c4e 0x16fc009822594ce 0x8fc45f900b1b52 0x1adc04b42e39c1e))) (q (q (w 0xdc3278631066e 0x87204bc09f009a 0x110404288bd216a 0xf4402380e30126) (w 0x54404b85291cfa 0xdc327804d172a 0x25e01387b6810b 0x361a10ec085009a)) (q (w 0x2d844ac8dcd0bd2 0x6744eb8f0508ee 0xc06211842509e2 0x8e46c385eb0571) (w 0x9d460f84668727 0x1edc02683978f6a 0x106418043ad810a 0xd241c980568603))))) (q (q (q (q (w 0x13c40ce830113ae 0x2e541d687990f82 0xdc026809f043a 0x2843da4085810a) (w 0x193c1998084843b 0xb4c1124037806e 0x8fc56f8ed305b6 0x381416982e2810b)) (q (w 0x216042900a844b 0x15a01bc0370f7d 0x194c47d4057847e 0xb6c1698ea50892) (w 0x8fc7698adf068a 0xa4a171c0db16be 0x2e7c13b83bf005e 0x514280854709b6))) (q (q (w 0xb1458b4301829e 0x391c26d85db0c96 0x1c29187db028a 0x288c1e54007811a) (w 0x2c5a0a2c6130c92 0x1c48285dd159a 0x3704291807b011a 0x12c482f814501de)) (q (w 0x359c0dd83ca80f7 0x12c422287b481df 0x5c20a2c04d006e 0x184c2b141718a7a) (w 0x148c69e806f06f2 0xb1602d81c88377 0x894042833b028d 0x1f043dc87b7047e)))) (q (q (q (w 0x27c0a280270c4e 0x3400781710f8e 0x12c402688bd1b1a 0x3e01b8dc10a46) (w 0x1ee403d8feb0efd 0x3634006809f001e 0x148c258804d117a 0x158a007c0371b82)) (q (w 0xc41bc8c8310b6 0x6741b6818f10ea 0x320404080ef0f82 0x22f46c6800d001e) (w 0x5146e08523013e 0x13401b84b102e2 0x1f92007c03702c6 0x21fa018c523196a))) (q (q (w 0x1ee29185db0736 0x87a042c3251251 0x32040774145998a 0x2b456f40ef895a) (w 0x2843e087b9068a 0x134336823f0f6a 0x27c01b88ab0f8e 0x1ed40fa87b6815b)) (q (w 0x2b601b804d015a 0x194180808d0efd 0x2b7c08c82cf00a2 0x2846c48a2912a6) (w 0x1a6c3db87b51756 0x12b421c8c810062 0x27c0268799015a 0x152400780370a46))))))) (q (q (q (q (q (w 0x2b643be4031809a 0x1a0c1a8850b0c96 0x1e9c3cf8dd1060e 0x18c404f85230c4e) (w 0x3c3cc40658d36 0x207c0358da8815b 0x1ac10d41479092 0x2b404f8031047e)) (q (w 0x6744eb805682e3 0x51c17181711032 0x22ac04f8031047e 0x15e3db80ad006e) (w 0x6746e887e11411 0x19434d87c10f72 0x3c026805705e6 0x15e01b809f0062))) (q (q (w 0xc402b81bb0f81 0x86202bc09f006e 0x148c03d8e47215e 0x1ac662829480cb) (w 0x1ee11f8dd302e6 0xc1c58b8cc51731 0xb3c4828e050bba 0x1ac6e9817300f6)) (q (w 0x15c01b8523009a 0x2b43dc809f047e 0x3d4003407b8f6e 0xd7447f40078012) (w 0x87c850829d0192 0xc1c0f3800700ca 0x1e7c7f5877d08a2 0x192004c2f30d36)))) (q (q (q (w 0x3fac3bf8007028a 0x1ee4179869b00d6 0x1ec34d80850012 0xc400785230c4e) (w 0x13401b8057013e 0x15c01b852301de 0x59c49d8118800f 0x3c003879902a2)) (q (w 0x203a004c09f006e 0xc82007c7fd01f2 0xb4c16d813f1b5e 0x5443368adf068a) (w 0xe2427c800f1d56 0x2b4003804d02ce 0x2122007c09f006e 0x5447c1880905c6))) (q (q (w 0x2b400481bb000e 0x1604007809f006e 0xdc00381690012 0xde40d040078f86) (w 0x263138e9b00de 0x2d72007c4b10889 0xa82018cb5f1f7a 0x28245218031067a)) (q (w 0x1c47c4037833a 0x9cc22e8606800f 0x15e3478a46809b 0x105c1dc83f51941) (w 0x1c3dd406580d6 0x1d1405b8606800f 0x1a0c38480d90c6e 0xc241868e630da6))))) (q (q (q (w 0x267c7a68ea5060e 0x189c135893d201a 0x427c37e407b847e 0x1aea042c4251ab2) (w 0x1cac3618559218a 0x724119817906c2 0x3e1c03580851412 0x2161c18381084a)) (q (w 0x3824056c5f11481 0x2d6c1c080850b36 0x1094035897b1bfe 0x2bec36783f6810b) (w 0x398c72a40b784d6 0x45416d86f3155e 0x37240ab8fed1c0e 0x118457840d9847e))) (q (w 0x65479d83d71a66 0x17d4731800516b6 0x15d45048dff1f0e 0x25042128d3100d6) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15503646772),(2,1393950399487636765947656400258181032044732441),(3,140203840405625),(4,633902377326442397809204715561),(7,9408852905717811847220),(8,4169401049958079438853),(14,66498889919009148279898245),(15,7379382258549992243241),(16,9408875406115842981921),(17,1013427027100229785),(18,139103321989303),(19,12953264180),(20,116561655931021),(21,1139534415212847257),(22,990911778010693765),(23,108312969494662),(24,14942245545807989440537),(26,21442154627079),(27,31132976130367742489731097),(29,7674638256168252833927),(35,123155503390753),(38,549493036313665555),(42,508946894765039623),(43,9408979012007151345824),(50,4169319985165457760281),(51,7379269653164534194229),(54,153823748624187642601982668702929125548036),(55,77078245372386786352226345),(56,21762140573662811898560516),(58,79723788034088),(59,84122438541352),(61,2854842510316617029964670238315315856224362520),(62,80274080735272),(63,84121834528808),(65,84122371432488),(66,171523084407739596773551004225328808009753),(67,968384433756512296),(68,7379346223155702169641),(69,5608368711287790272536),(71,77077876478043213882990745),(75,10268180532),(77,132506184319048),(79,140201960611880),(80,100609676443681),(83,139102516093015),(85,631422266118196961304408219830),(86,20937876514619975096159613612529623048),(87,348491517859476147480728315835282764464253),(91,2535509191007744328640678286475268),(93,1148557008301646037),(94,9408852906269715112083),(95,348489191284505871409286789794740914528281),(96,544757998046270071655186948169),(97,100067571884085),(98,42374213517755468147229438008088666144),(99,968374535534575763),(108,37783101264002721541070873),(109,382828510462550021),(111,9076662876009137332276),(112,9334953287748799856712),(113,123154966519841),(115,117107988783156),(117,1121514514984083508),(121,5172608729671458891226791015768214),(124,824226905892225049),(125,117107988668468),(126,2535581006038756241241284419207212),(135,1139534415212478548),(142,75260318252968777603358761),(143,12818833533),(144,569517405213601089508321861672),(150,64986515033277358654144552),(153,8523220015354830086276),(154,9408825884671951413449),(155,140203907539068),(157,1148557008301678808),(158,139096341798996),(181,16711688345),(182,123705863905296),(192,792724803009544232),(193,131954817900576),(194,90718635196456),(195,11073388584),(196,138000320208948),(197,11611185204),(198,138002468020357),(199,11074052148),(200,14295834777),(207,463910897015136263),(210,21460573363691889757585447),(211,30829748429675369062522886),(212,9408708775686329204896),(213,100617059360808),(214,96218475716648),(215,968374534258720808),(216,127005875298344),(217,1787969185918386194),(219,9335047914476721348704),(222,1035923583015108649),(223,66498963705999737238945927),(224,1393950399487332507512822236145684633853698085),(225,2029380561430907093001),(231,9408807857626909409320),(232,123616096532843496781291541),(233,9076766458802043297844),(234,792724804889280552),(238,220455974060076),(239,309512817070758266782334631940),(246,4686035998006323879961),(251,972883632652877957),(252,15453999653908428810209610674355888149),(253,74355948493304302285168775),(254,2039848),(255,139103321989175),(256,4132561602807366795308),(257,279805581411845898707698786324),(263,572013781216280623),(265,1013427027905683604),(267,1139542655241158743),(270,35737752207393),(272,74357424376948135702872105),(273,7932924208294592167999),(275,633902378027315076080615219240),(276,5172633493308243056726681073467526),(277,16174882856),(282,8301904111468586385432),(285,279805582297312136092923109401),(288,37781182613461273589989380),(289,38085332642344636151996462),(291,2271852728392916064217720206721040),(293,106114751782952),(294,1148541614467563644),(295,7121298999746925633681),(296,139104395731121),(297,38388006922701498959192108),(298,106114751766568),(299,982950083080106754056984248324),(302,12952436760),(303,106114751537192),(304,132504104607784),(306,1148554810285105371),(307,20771479616322655425964912011175411718),(314,12282388532),(315,12550823988),(316,12013690932),(319,1080973871396167761),(320,5111711973284187454607561032073269),(326,103366039732276),(327,9334737114967692730421),(328,90170222338100),(329,846774597487591476),(330,103365100077108),(337,126447528615977),(338,14499703821029274386472),(339,104465886920854),(342,77078208451877046538616985),(343,972861642219069573),(347,155037179813915),(348,37782916774043436552929324),(349,4685981960860659458085),(350,7969961814378463568022),(351,84122707042437),(352,117109934825524),(353,5192928277476399803536073022775348),(354,328785315336847367),(355,563003285440004155),(356,968391031027605556),(357,1148557009375387831),(358,534854480019374285745644036149),(360,563003285439995957),(370,9445881515601102069975),(372,29139205824531),(373,9408924968811891384480),(374,139100906020916),(375,17531453764975203341975556),(376,106115557072948),(377,12953559092),(378,309512818251381413798393987076),(380,4575211414528975290444),(382,12684992564),(383,62127776178221),(386,116551789518869),(396,38083524784860919811653676),(397,1432213955031851062),(399,106115690905654),(400,4648863265240792809516),(401,140750441865361),(402,140200686117036),(403,106115691372596),(406,981903480318443653),(407,8486511133003174289449),(408,1148550411231879369),(410,116556621946973),(420,508963388110790697),(421,77380144799408473029222553),(423,138001326964788),(425,633902378027486232109519478974),(429,972895729965523097),(434,6815169433920379027678899676250128),(435,4169428084751191056391),(437,972894631326457989),(440,7933032307332046069895),(441,2515298598550724719111942181355524),(443,1769943792292634630),(451,572025879065714767),(453,60480052453383),(455,1121514518138265747),(458,68726724984883),(459,1148536115431915572),(463,633902377325933420680554405929),(465,2843685336058022055627456749924779373289062534),(467,5172583969359257645680422563233926),(468,7895855035226115022873),(471,342312608973602825),(472,38388006747045169297997868),(478,74357424381469331744276617),(481,224306412503116),(482,572024226576769071),(483,309518862548492140661449261076),(487,309514329667076999896604573728),(493,314456416978594864540265103366),(494,77380661434359820882386996),(496,39881687938962874232937166036769054800),(499,9408911456361728368806),(502,562979093835259945),(503,508950193501446151),(504,56630687965263),(505,126452361044081),(507,37780961243521341529948178),(508,968384434159108228),(509,572019280922140745),(510,9445881502405955821775),(511,8117490733720175542417),(512,13489799208),(513,959366786456289334),(514,9445872513899807907892),(516,7674777889197714972805),(517,38388006873149258003284014),(519,1787969185918369801),(520,9408875425917187055816),(525,53331615809553),(528,15052948532648913477649),(535,2271867587300460226150969687719952),(536,571992890830880815),(537,1085480223091335304),(538,139102583955577),(542,5192918373956085552022920720220375),(543,968391031362994228),(549,9408979020254428192961),(551,9445881507354093748369),(553,1080987069898621072),(554,68725181653069),(556,712789),(561,14351972260597132320786),(563,9408807857626910064692),(567,69824827367479),(575,37783101291039164658663484),(579,4685968447310448222249),(583,7969817682696907849860),(587,1035947224730230935),(592,1013428127551529110),(604,1121520016569147575),(606,1121515618521759816),(607,5192928282312287594472423474921662),(609,1139543211977023641),(610,140204444491929),(611,15101239449),(617,8707854111820072910996),(620,9076662876008936013876),(622,628947897159993720095716720790),(624,77380661420850671200747726),(625,1148557008100319425),(626,139102583201876),(635,2576175538827914847540069577990149),(637,1139516821348810801),(638,77380661308244186030014624),(639,9445746396616225120401),(641,4649079440771954163756),(642,42374193294767291970456515718109405334),(644,42374132395544696949446846597471289476),(645,1116954834894135313),(647,623994322433242836887278977048),(655,869299194304798760),(661,1107989974219931700),(669,983142),(671,4612172460519162552345),(673,67707778903647234107318293),(674,8191291231262276173935),(678,9076667382909312073768),(679,9445746397715736674457),(681,69521425950597087592112275),(684,26106183779),(688,972894631594598548),(696,56629546852399),(697,9408960997608574746814),(699,1753300),(705,1892392),(706,19647000139804861551255560),(707,15503794216),(710,1974312),(712,20771479561851480493236275650102632472),(713,1646632),(714,9408924968811555643564),(715,1117024664419893289),(719,9335065929424986906758),(724,140204713058519),(728,8264825954294156566593),(729,633902378211998708843492769982),(730,633902378211985196391450443828),(742,13503588686185794158670),(744,27203708975713413387976720),(751,9445818456959444811921),(752,9187451443337139265588),(763,524924358466898575778549973036),(772,4464621016580968751121),(773,37783101263996123733032985),(776,6912925703),(782,453132300403244411548143616041),(783,569517707998593444808683348121),(793,20771479561851480124220328282301956120),(803,1139534963693428788),(806,123709488275508),(814,14295441480),(815,9335178530960543686844),(816,62129319895119),(817,9408807857626910089256),(818,9445881522746920968385),(820,1080932636555911241),(829,118211794960436),(830,1148541614467752086),(834,1153061708313116862),(835,508960089106292761),(846,69826370838587),(850,21103766337807413642596781072987815977),(852,72846488364282292471103628),(861,213856219611140),(862,216055242866692),(863,218254266122244),(864,309518863323345474195628040217),(865,213858904293420),(866,222652312633348),(867,224851335888900),(868,37782510860102123085201440),(869,572025877320769606),(874,69825900978223),(877,3318043),(878,3350811),(883,3318049),(884,29017540436006924584230928),(886,968378385771323432),(887,3252517),(889,3350821),(890,1148557009911996468),(892,3252519),(893,30829305680793252013326340),(894,222855504012178968679329153063),(895,216057927548972),(897,217707194990636),(898,216060075294796),(899,222105241501740),(900,224854020571180),(904,3285297),(905,3350833),(906,4686031508153813434415),(908,4575080794195117850668),(910,3350845),(911,3187007),(915,3350847),(916,1040435979809554582),(918,3219781),(919,3252549),(920,3318085),(922,3187015),(924,3318087),(925,382838957635182617),(926,220458121805900),(927,222657145061452),(928,217709342736460),(929,26643054691),(930,27381252195),(931,26374619235),(932,46730922057736),(933,554003234219024457),(934,3318097),(935,3187055),(936,21104030014089462360109902238228889646),(937,1040432127760064552),(938,1002760449472315026431040233493),(939,4686035979863912267820),(941,3219821),(943,18135842856281025699545094),(944,140202833862860),(949,81373725884456),(950,109958746873888),(951,117108257234996),(952,1148518522240204950),(955,139100905013300),(956,14647106647829904506884),(957,1974374),(960,38388006967750691788636218),(961,77379554458557169306640404),(965,77380661380305078199910573),(966,37783064352511172675223568),(967,633902377621617325143594959038),(969,572025876515356719),(981,7969682573058819375249),(984,4686035973815725793288),(985,864775246732394560),(997,5608247083309310836769),(998,69826572312638),(1001,1013428677844312217),(1002,1148550411231813822),(1003,309521886191413943065790570542),(1004,132504036884544),(1006,56629546967087),(1007,4611978782643293847584),(1009,572010483352526873),(1012,562985690569449504),(1013,131949919002711),(1030,53331213426705),(1065,1139527816666292357),(1068,8523849775),(1071,68312168067065630916313141),(1072,8523849790),(1073,959370087005102132),(1074,563009333223923780),(1075,8523505726),(1076,110511187443849),(1077,13825794191),(1078,123709689569425),(1079,382838957366747161),(1080,1040435979809374248),(1081,2576175524018721153735848651767828),(1083,6912925769),(1084,46732801212441),(1085,2576009637332894140240437096529924),(1086,572024230469492798),(1089,563017027993190445),(1090,8117549265121833009292),(1091,712755),(1092,8117540287063193198726),(1093,4686036006255144476759),(1094,4161200181),(1095,77380661434351572800413889),(1096,77077212323192368895565956),(1097,972894631594893445),(1098,1148557009912316124),(1100,1013430326977044532),(1101,1157562001888608320),(1102,33854018585810625662386222),(1103,53332488560657),(1105,76171181937636324149952553),(1106,1765463834782605328),(1108,64987179143083960426365063),(1110,569517707998593444808683348118),(1111,8523726935),(1112,29140413784069),(1114,8302003217600370327684),(1115,35738087759892),(1116,1148557008301686972),(1117,10805780544),(1118,10268876852),(1121,1139548160853287132),(1122,30240126828564),(1123,1153060609002799292),(1124,3320765255823988736044),(1125,140754200305879),(1126,140754200232119),(1127,16979746868),(1128,633902378027459203914215727257),(1129,117107988676660),(1130,103366374359080),(1131,990910679707459732),(1132,1148522370866495638),(1134,31131979875570177766735876),(1136,119685870012375052243550249),(1137,14832804046),(1138,105015844151461),(1140,972894631259349139),(1141,9408879915220948369448),(1142,139100503089204),(1143,140200551833772),(1144,10805780576),(1145,1013427024415604872),(1146,8523571262),(1147,968384433085423656),(1148,1753173),(1149,14942277077601376845828),(1152,4612172460519162650677),(1153,118207768879236),(1156,100615582834820),(1157,9445872508949119574056),(1158,119861063303365),(1159,34564106562010543295006309156171841577),(1160,972894631259349140),(1161,123709488275657),(1163,117108257235078),(1165,508942496181854240),(1167,9076798001594171539609),(1168,69827377725500),(1169,1139529467276443853),(1170,8302025744948517314766),(1171,571992890495352870),(1173,84122639843460),(1174,10268876934),(1177,414377898989232148),(1178,1121518367771648213),(1179,572013781887410217),(1180,1013428127954141205),(1181,900803498021822473),(1183,117661972824128),(1184,745559),(1185,3320792278522472734724),(1188,32989040255012),(1189,100616321007668),(1191,39034340671495),(1192,1121500773102043188),(1193,10000318516),(1194,77077544414123640489361580),(1195,2361467000100808409132),(1197,824242854582960260),(1198,7969952790685863157800),(1199,69827377856604),(1202,1148557009375469783),(1203,1153054008711504032),(1204,968391028141760564),(1205,4612100396326712680473),(1206,508960090381426720),(1209,562985691106377760),(1210,37783101264002721608179737),(1211,508942494772543496),(1212,131947905490976),(1213,4169401049959085973529),(1214,3691421734),(1215,563017031214440493),(1216,62128917127200),(1217,4686036006802416959543),(1219,42540468488705584999568901700238418012),(1221,68727664648261),(1222,4132561606655657492524),(1223,4132561614353581309996),(1224,97868145918004),(1225,382836208453320729),(1226,990895282383364229),(1227,436899746289295377),(1228,414377898519330841),(1229,4538191810746502094868),(1230,32989040254996),(1231,562985691240636436),(1232,508960089106333764),(1233,3800358077694784905233),(1234,563009333559468052),(1235,328801260268757017),(1236,88512363921416),(1237,210471872120571476263527661574),(1239,68725651431484),(1240,39881201086846613326574170358040633398),(1242,382843355278901268),(1243,628941248031092350388593606804),(1244,1139534415145738326),(1245,53198860994595944707457044),(1246,105559626096665),(1248,1139548159443697837),(1250,8523333683),(1252,141304224686144),(1253,38387896282777700021051436),(1255,972894631594459229),(1256,4612068862333228113973),(1257,139103053717710),(1258,609131789255725604258800877700),(1260,47832446869511),(1261,563000534983155732),(1263,123709555384453),(1264,1013430876733325513),(1265,139102651064521),(1267,4868332964281059952614886513688712),(1268,12064742643488042631244),(1269,9076770979996406718599),(1270,33854018585804027250196524),(1271,999917329071923353),(1272,1108009767241474203),(1273,563017031214342189),(1275,436884902009708561),(1276,121502545084448),(1277,62128917282889),(1278,97866468073524),(1279,9445746397715198877729),(1280,140202699579488),(1281,77380587593326026394345497),(1282,7969952794534355320872),(1283,972895731307806868),(1284,328789163828887577),(1285,60480052453446),(1286,2576175538828874190838386907365422),(1287,9445881489757880590388),(1288,1148557008301646014),(1289,508946894765105169),(1290,69827176570983),(1291,972865490711134248),(1292,106115691372716),(1294,77077544414117043620905126),(1295,2515288688985080321183351654653972),(1296,136904298913985),(1297,8523409190731657134287),(1298,1121520016971981000),(1299,972895730301067411),(1300,118209782145156),(1302,463893304023654407),(1303,12953559214),(1304,1153045212618424494),(1305,7969961814378463568007),(1306,38387490413869084560539692),(1307,1007703),(1308,100615246479400),(1310,37936842579973),(1311,68723436593172),(1314,67627347927110),(1316,8523849838),(1317,77380661380305078804144288),(1320,4132561616001506328620),(1322,4990044759106894406187790411268144),(1323,972865490711134341),(1324,972894630654484501),(1325,139099228020788),(1326,508946894630887441),(1327,572025879065534511),(1329,1139543209829392544),(1330,1139534414206214216),(1332,1148524020133937318),(1334,1139534415010627648),(1336,9408924968811891458255),(1337,69827377897575),(1338,124807187562548),(1339,544758604907044910778602954773),(1340,77380587521266241387331744),(1341,14905541237433698803765),(1342,9445818439364641030196),(1343,5192923329040604049862136034672693),(1344,5839118409),(1345,29139474259987),(1346,77380144799411771631329433),(1347,631418941572179510276503748808),(1349,1108016912255041711),(1351,9408979020803646873652),(1352,9445881507352281227316),(1353,40878426359450087458611458900663386260),(1355,563012082338537545),(1357,824241203704635495),(1358,572019282331623472),(1359,1080943079768596521),(1360,1107986124788195379),(1361,1148557009375043636),(1362,16980287540),(1364,1148544910854865071),(1365,6494006103054195196039),(1366,1121500773101920308),(1368,9076798001594171441305),(1370,7969952822022145908869),(1372,69827377872958),(1373,77380661402831873436532908),(1375,138004548583588),(1376,9298113876332685008950),(1377,15053106167432971141196),(1378,9445881489758954578080),(1380,712723),(1381,4169401060404647960601),(1385,508960089106317320),(1387,1148557007630491841),(1389,7121235933955758202972),(1390,1837530776884428881),(1391,508942496047636512),(1392,4575283472122610548780),(1393,4161200147),(1395,53332421550148),(1396,53332421550112),(1397,633902378470248625024578281678),(1398,1148540514956067020),(1399,270246217769164845),(1400,36876001039406278252265522),(1401,9076811516241478590662),(1402,4575067281746565644332),(1403,11953868506118054551622),(1404,1148536116775346377),(1406,1148557008100139191),(1407,508967238280945737),(1408,27203967239144241109204998),(1409,40134926139417),(1411,12953329680),(1412,5111781310923520682971924109066400),(1414,4648867771589467684908),(1415,4648867771589669011500),(1416,990910679573217301),(1417,572019281995685929),(1418,68725651243067),(1419,9408965508355497582782),(1421,8523227183),(1423,279807697290302658488111005712),(1424,33852284393686771224117264),(1425,2576143337577404545406726624821264),(1426,1040453574143418569),(1427,572025875844210733),(1428,9076798001594171465878),(1429,1148557009375387855),(1430,9408979020803647135934),(1431,9408924967160811806772),(1433,53331616145440),(1434,508950742586286127),(1435,247725470450524196),(1436,68725651152941),(1437,68725651284027),(1438,563017030140862524),(1440,9482446177196128600118),(1441,787368252881775604444546121774),(1442,1148557009912258713),(1443,623994323171292798251346698293),(1444,8523309111),(1445,8523358267),(1446,1157494381789184064),(1447,9408924972110560370878),(1448,990910129817288852),(1449,69826572509271),(1450,360328107062009881),(1451,572024229395554336),(1452,572025876515348512),(1453,436896997912944648),(1454,328785314934104084),(1455,22542136057863),(1457,990910129817288756),(1458,77077913200375332196450464),(1460,12818833530),(1461,13503588680687564775502),(1462,69826370846779),(1463,8302034750498168823961),(1464,1837521980522930254),(1466,1819489987478298665),(1467,12282339380),(1468,572019281995890735),(1469,436895898267099168),(1470,7969961829224622252167),(1471,38386715538020300755419180),(1472,1139540462862188716),(1473,9408947495606255362220),(1474,117110941868084),(1476,2576138397605417973879515526840364),(1477,1153060609002537147),(1478,1121517267924459668),(1479,4990042282926429514364092131991689),(1481,1842018979590438937),(1484,137999716352052),(1485,117661972742198),(1486,117110941712436),(1487,981902929958609095),(1490,463901001410486308),(1492,4990007617582904262690735348285575),(1493,8191327264457543311495),(1494,8523395679932774555780),(1496,1148557009375371469),(1498,633902377437149883854595858484),(1500,549493036447866899),(1501,463906499438460975),(1502,255033179546539802133392408580),(1503,4981035277801776291860),(1505,9445746397715669565593),(1507,5172623582532897679568312717508646),(1510,123709890928846),(1511,75263528333258758529654836),(1512,140754200223897),(1513,53331213099025),(1514,4685909879624235933721),(1515,7969961830873352577159),(1516,1139547611433017560),(1518,1148557008099082294),(1520,5839069191),(1521,1139547610023387289),(1522,1787958190802116614),(1524,17531453724441157293981700),(1525,8191327264458147291289),(1530,69521167687169556727668870),(1533,69826572509246),(1537,9445872497404247769121),(1543,1035937871296913449),(1544,140204712829121),(1546,69827176570959),(1547,3320805789321354878980),(1548,227806659780197648862900715545),(1549,255041945181172799619350069264),(1550,120960709206217),(1551,11946467380),(1552,1013430876733251732),(1556,9335178538107838930996),(1558,68725987041312),(1562,1126035162276708530),(1563,990910679573217413),(1564,990910129816936500),(1565,53330676228116),(1566,117110270623796),(1567,4094124087),(1568,631423777755140872551546732710),(1570,9335137985368415305780),(1571,9445881510652964102334),(1572,999917328065290387),(1573,8523368657784918974599),(1574,835656),(1575,1153060609002799297),(1580,9408852906269715611783),(1581,4575283464424686731308),(1582,9076770979996205965462),(1583,1013431426824708302),(1585,972894631594926228),(1586,9408879927867479834831),(1587,123709555384467),(1588,69827377504311),(1589,549493036112338997),(1590,1139537157682937943),(1591,1013428677710028948),(1592,9076798002144061571207),(1593,8302007728900203028615),(1594,1121518367436087431),(1596,139102651064473),(1597,66498963782546636447826065),(1599,123709353959572),(1602,572025879736934462),(1603,68010194893611054184792209),(1607,571992890830938160),(1609,1013432526134952140),(1610,1148550411231912081),(1611,572017632728301606),(1613,69823350890546),(1614,69823350890549),(1615,9076798003793396162695),(1616,508967236401635369),(1617,1040449724912705683),(1619,139104395993140),(1620,9334872225705963733044),(1624,135802303840308),(1628,130299711848496),(1630,174278633439308),(1634,9999425544),(1635,77380661308242536896782496),(1636,959367336950964276),(1639,9371900836136794628104),(1640,30829748465705265861550086),(1641,119989282180510362326441990),(1642,5838921766),(1645,4685981958109330333737),(1646,38386715538020300621275180),(1647,88859848212345678522023942),(1648,100615582687284),(1649,83569393803297),(1650,139104395952321),(1651,1842018980395655174),(1652,563003285440069692),(1653,123709689569481),(1654,3210111784389709971460),(1656,563017029805056045),(1658,8302034750497363517593),(1659,7969898751338826875013),(1660,1842001386330562566),(1661,563000534983090213),(1665,571987392802971689),(1667,240186664857286160114023399449),(1668,118211795820692),(1669,1148557009375518910),(1671,1013428127953748101),(1673,10805321820),(1674,990910679573217433),(1675,1639371844329447468),(1676,140204713058492),(1679,17531453764975203342032917),(1681,4612122914324513988633),(1683,9408924968811555397777),(1684,1139534415213011092),(1685,1013428677710069908),(1686,9408979023553500029150),(1688,40134926082068),(1690,33539064520742),(1691,56628540219439),(1692,79169199546393),(1693,66498779058360583853776966),(1694,56629546901545),(1696,31133160660864922755940356),(1698,3691298835),(1699,563017029335531597),(1700,10773132748769539981316),(1701,1747425245675167748),(1702,9372085469423033810968),(1706,9445818456959444689056),(1707,53332421533776),(1708,62127776063527),(1709,69826572345423),(1711,37480869867659605177909324),(1712,563017029805154349),(1714,999917878961578119),(1718,6510190624),(1719,968380035038740532),(1720,1121515609998917656),(1722,2535603291679103700820683603165228),(1726,139104932864215),(1727,508967237542551600),(1728,436896997912944708),(1729,9445818439365111021713),(1730,60480052158502),(1734,67103352950413652806238343),(1736,3542193746401240399948),(1737,18135842874295424141959174),(1741,27203967239142594794635270),(1742,16979533911),(1745,463904850171043881),(1747,37783101318059662709833774),(1748,463901001410486280),(1749,463918595744276548),(1752,887253111956381721),(1753,1728599),(1754,572025328839942191),(1755,139652204838999),(1758,7969961814378463568008),(1760,1148541614467260563),(1761,69823149563942),(1762,1139534415213011077),(1764,436884902143983641),(1765,4685936903971114770473),(1767,9372053975568166846516),(1768,56629010030633),(1769,328789163828871193),(1771,1035941177416278183),(1773,103366038814757),(1774,69827377856572),(1775,4686036006804967137335),(1776,382843355748802585),(1782,68723436593188),(1784,69827176489039),(1785,436891499951816712),(1788,1107989974220161063),(1789,1824010629938421776),(1791,360328106927792153),(1792,283753167957860360),(1793,90712930852872),(1794,508942496182009897),(1796,68726724976693),(1797,562985691710398512),(1800,62129789599789),(1802,123315045795677840750624845),(1804,1819524072808636460),(1807,67627347927078),(1808,292766963879583761),(1809,463918595274367017),(1810,1130522268021588116),(1811,56631426015279),(1813,463924642588205063),(1817,1787975784867209222),(1818,22541666254855),(1819,319781964573900807),(1820,37936372719621),(1821,56630956449865),(1822,563012081197621296),(1823,69827377619015),(1824,572025877991931983),(1825,68725584339004),(1826,727939572700690847966047551493),(1827,15101305038),(1828,68726725025851),(1830,311980235037594164794558038020),(1832,1139533865389334624),(1833,563017029201076269),(1835,901257829469489385695336783913),(1839,138000991436927),(1840,9076667379610442629270),(1841,26391030702085),(1842,508963389318750249),(1845,292763115857453076),(1846,1837538472056381502),(1848,4685720721841541390354),(1851,8523325499),(1852,9408695262138332397718),(1853,4612194978517299568672),(1854,140202699579596),(1857,15101304956),(1858,382836208453361669),(1859,563000536124137532),(1860,68726725247027),(1861,1153054008711504025),(1862,123314603001751481291939888),(1864,9445881521098123124919),(1865,391853304319385607),(1867,2662693),(1868,508966136890007593),(1869,77380661294669605875671081),(1870,139103322218702),(1872,906210194089666827543739220009),(1874,1819489987813892140),(1875,1751935993403334700),(1876,9445881516150320717996),(1878,14942425702990713929806),(1879,6107619398),(1881,562985691106353184),(1882,1819489987679658030),(1883,563000534983155748),(1884,1646704),(1885,917576),(1886,10805780496),(1887,51132458672198),(1889,5172623587974540044265836049186988),(1890,4575080794195117850661),(1891,138544975421525),(1892,62128917061649),(1893,1459209714809741316),(1894,495452588758982663),(1902,1842018978516606982),(1904,572024230469156911),(1905,418877101442629640),(1906,37781145733485025370120217),(1908,123708011634800),(1913,4686035998008135811097),(1914,6382978816356022435886),(1915,76473450434699700238286993),(1916,959370085729984564),(1917,15053007084392475664460),(1918,69826572509254),(1919,50583239565331),(1920,140754468700334),(1922,563003285440184340),(1924,77078356160951921304854741),(1926,563000536660934676),(1931,40133852299271),(1932,100064081485877),(1933,46733271146501),(1934,4686035998007666155573),(1935,9076694401208206639236),(1936,3800470672084522532871),(1938,37782363340203724858834988),(1939,4648867771589668995111),(1940,38083524784862569146236972),(1941,38083524775852071222394924),(1942,508960090381033489),(1944,77380144799408472895103136),(1945,68727664812109),(1951,88253983147315782721110020),(1952,69826370822199),(1953,1085491219885859022),(1954,4575080795294830805029),(1955,572019281995767863),(1956,37783433377460240830177313),(1957,563012081533165641),(1958,56628540252201),(1959,4990022472863264961743147158880390),(1962,436889300593090577),(1964,2039880),(1965,139101174472756),(1966,56630687752233),(1967,3136194219649938956308),(1968,382836208453361689),(1970,1080995317645164711),(1972,4685756755037546512428),(1973,968391031362691104),(1974,123709353918617),(1976,1974392),(1978,436884902144081945),(1979,292756517445337105),(1980,140754468946125),(1981,4685936901221664596009),(1982,1040437629076996246),(1983,3578997148809330630676),(1987,563012081197359145),(1988,689133216293068936),(1990,4169459609948582846505),(1991,2039910),(1994,122608030015634),(1995,328789163828887559),(1998,131945757810729),(2002,1130507972356915350),(2003,21104030014087648602418576122127507497),(2004,508967235126427693),(2005,238718270792998917),(2008,553996086185402441),(2010,1139547610023141430),(2013,360328106927661061),(2014,1824004580007124998),(2015,1736791),(2016,8302034751048126169233),(2018,382846104058011673),(2021,1892424),(2024,117106310848599),(2025,62127776047141),(2027,369324308247511059),(2030,292763115857379348),(2032,572025877454987272),(2033,5838790663),(2034,26297235877348036661387268),(2037,544997682218082321),(2038,436884902009765913),(2040,9335137974922383663249),(2041,571992889958408224),(2042,69823436044574058253271172),(2043,61029808267303),(2045,69827377897551),(2047,9372080965826292457557),(2049,563003284903239712),(2051,7637821338010592051336),(2052,9408979007059282010313),(2054,4612194960923569856553),(2057,110016382146546708460699668),(2058,3800358072196287201305),(2060,40134322102279),(2061,12818243637),(2065,4648863265240792793127),(2068,9076811514592278274198),(2069,75264524615086170844102863),(2070,120411020501140),(2071,4990042280205128768474832465764502),(2072,29140346839060),(2073,4686035973815725793318),(2074,7969952822022145548340),(2075,2535578531971291479010751478612009),(2076,88254721147695765486141477),(2077,9335160510514854535318),(2078,4686022487208381456452),(2079,98531217821736868141146180),(2080,53332488609865),(2081,9408924967162288283820),(2082,118209782268051),(2083,72845455346594921403482248),(2084,8523395679932775022742),(2085,14295408774),(2086,1787975236655292420),(2087,11953868502269360668676),(2088,990910129816895621),(2089,8117549265121832960133),(2091,2039920),(2092,87045352525140980528250889),(2093,38388006895681550797955125),(2094,68725651234869),(2096,9445746397715736731841),(2097,4575080794194916556837),(2098,4132561604457372418052),(2099,8855396532612066312278),(2100,139652339761278),(2103,74357239914028594380767382),(2104,77380144799410672321093833),(2105,126458200227942),(2106,9445818456959444689089),(2108,7121222423158285549708),(2109,490925348289355796),(2111,1121528813467656345),(2113,1974344),(2114,382841706414252057),(2116,136903762042976),(2118,9445881510652964200638),(2119,135800693096500),(2120,1139547609352544404),(2121,66800088347237478248366220),(2122,572024230469304367),(2123,972894631594934405),(2126,1121517267924459716),(2127,68725987041360),(2128,279253416419860484),(2129,4611978786491718869033),(2130,4169401045560502591513),(2131,14631419981),(2137,1134976931260276789),(2138,7933005263191407755399),(2141,972895731307413637),(2142,62128917282895),(2143,40135731388421),(2144,69826572320815),(2147,14295408692),(2148,118761551667348),(2149,118761551667353),(2150,563000535318700052),(2151,18136064248735107538690054),(2153,4685981958108189401125),(2154,4612235519709502054408),(2157,13429792697192867651637),(2160,216195324518277127),(2163,4685981958110337048617),(2164,139100167544884),(2165,61026586763311),(2166,4169324478868675223593),(2167,21103766337807413642610294070893183017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45a077ca3712fd 0x2fa207ac05f1cc6 0x4fe07783091592 0x35140e589d90d89) (w 0x3d40778ea5027e 0x3bc07a90a1047e 0x398c3af40ef847e 0x2841a240f58002)) (q (w 0xd7c23d413fa01a 0x35c71c89b4828b 0xb2c3da414782f2 0x59e00387bd0f8e) (w 0x1c22c81370f79 0x8347cb86ba82e3 0x345c83283210ec6 0x3adc4e8890102ea))) (q (q (w 0x35c06789af08ee 0x19b416c84f113b6 0x5c404f80070bce 0x28429a41a18f7e) (w 0x5c40d084f10f6a 0x389c18c41a18f7e 0x196475b85fb02ea 0x18041418f048377)) (q (w 0xc6446e8e27038e 0x51c16881bb05ba 0x3a2a0a3c4f11dfe 0x6ee40487a70d32) (w 0x7d63f680270f35 0x1c34c8d1314f9 0x86e082852a8433 0x1ed410fc57d0375)))) (q (q (q (w 0x35416e9012844b 0x51c1128d230a7e 0x1d6c27880070bce 0x19b40d0831b0e42) (w 0x1eda0a3c171013e 0x51c10cc7b50432 0x1efc0b884f10342 0x1f0468587c6828f)) (q (w 0xc1c003809f1e9a 0x35461d41a1828e 0x2cac1ee8aec844b 0x9ce313868d165a) (w 0x1c0d082cb8f8e 0xfb410041a1860e 0xb64135890119d2 0xc067538d4a85c7))) (q (q (w 0x4c18082db19f5 0x4e6d4819d038e 0x13c46748d170cb5 0x13c4009877a85b7) (w 0xc2418681a105c6 0x27c00385e7028e 0xfb4177401391f2 0x3a1413582d11dfe)) (q (w 0x40e459b41a189e2 0x1da483286c30de6 0x398c2ff863d0ec6 0x33a416d865b135e) (w 0xb8e2788f0d0cb2 0xbbe27890131349 0x5fc377871705bd 0xb8c1598f27038e))))) (q (q (q (q (w 0x38e4731847c85bf 0xb8c0d082de85c7 0x56c29c42df89e2 0xd7c180c3b300d2) (w 0x1c9439686e711f6 0x7340cd831d0e42 0x196c1eb81f1038e 0x76427882e319d2)) (q (w 0x1154299430d83ae 0x1cb4373830106be 0x39343908725019a 0x2694432819b063a) (w 0x7bc0f981c7039a 0x76427882e3061a 0x19b40d082df03ae 0x51c04f80070bce))) (q (q (w 0x2632009c1710026 0x33632c865709ea 0x39e2009c0130f7d 0x207c5148a090326) (w 0x1eb430a858b031a 0x184c3248b6f0796 0x148c34187fd1d52 0x27c34b86271422)) (q (w 0x4c18380070faa 0x19620a3c4590f7a 0x71a0c6c34713fe 0xb4c190820d1bb6) (w 0x19b40c682cf05b2 0x18dc30a8147013e 0x1a0c32483cb0886 0x1f5434b85230c4e)))) (q (q (q (w 0x23e40038013060e 0x1ff4774880e828f 0x1e720d0c0070bce 0x1c7c18d42dfa0ea) (w 0x179c32b85a10ec6 0xa43544301879a 0x16b43f6858b157e 0x1c34b82de8053)) (q (w 0x3ba42c58800861b 0xa45b7830d00d6 0x8340e381cb02e6 0xc0416782b30632) (w 0xf2c31b86130cda 0x6843ea86830c92 0x1a5c31385231576 0x179c3de83071422))) (q (q (w 0x4c0a38459000e 0x62c1464029813e 0x63416782d9028f 0x19241e587c70886) (w 0x2aec34186150c6e 0x1a5c3138a110a46 0xc1c3de80070faa 0x5445c982de831b)) (q (w 0x152c2a887690962 0x196432b84e70b42 0xb7e22183cd0bce 0x51e4048f4d028d) (w 0xb3c0a3825b0699 0x18dc30a809f05be 0x19241e586850ba6 0x189c55d87d50d06)))))) (q (q (q (q (q (w 0x1a5c22c87bd0a46 0x28443e38147800e 0x1164014818d0f7a 0x2aea014c3070026) (w 0x63634b86270a46 0x116401481e70f7a 0x4e00383070026 0x59c014c2d90439)) (q (w 0x116400983450682 0x259c3da421d8f6e 0x14d40a880070d32 0x5c410e87bf09e2) (w 0x9cc6d187c0843b 0x4c00387c71a16 0xb8c8504273813e 0x9cc3df82df89e2))) (q (q (w 0x9ce10e809f0026 0xd041678d19000d 0x203a171c7c70026 0x16a4180c7fd0652) (w 0xc6613982e3000e 0xa61a280290681 0xc6e336831f0f6d 0x9cc00983190052)) (q (w 0xb7c09b80068053 0x1efc014809f0026 0xfb2014c4590f7a 0x7cc32a413784d6) (w 0x1dec00341f38cb2 0x7cc2ff829b033a 0xa4009817109e2 0xa63df821d013e)))) (q (q (q (w 0x148c31386970b65 0x261c472828c843b 0x19fc27386150c96 0xf2c21b85d505d6) (w 0xb3c6aa821d0156 0xd141a081510142 0x189c19b80070d2e 0xa41718e0b0a46)) (q (w 0x682055c8f90026 0xc042918007165a 0x2f0a0d0c00712ca 0x2fc40042738a46) (w 0x148c34b80bf8662 0x684139830d20ea 0x148c34b821d0faa 0x154c2844273800e))) (q (q (w 0x6343ea83310312 0x185430986850ba6 0x189c34b85230d06 0x11643de82730fda) (w 0x41d401480ab000e 0x1ef42918697043a 0xa6003802908b2 0x1a5c2588a850a9d)) (q (w 0x2fc3ce41898a46 0x28c205fc5230d2e 0x2fc192832b04b6 0x68400386970312) (w 0xc7c05587b6817f 0x1dea014c0290cda 0x4c014809f1ba2 0x351c4c64013800e))))) (q (q (q (q (w 0x80467440299d12 0x2ae16c82d11202 0xeda0b3c45902cd 0xf644c781c506fa) (w 0x392459d89d11bda 0x62616c8e43046e 0x33412b85fb1c55 0x8dc11781890e06)) (q (w 0x26c0c4c2d91e36 0x8bc2f380ab107a 0x4c0038167046e 0x1c165809b813e) (w 0x19b465487fc8157 0x2a8c3e341678bce 0x1c055816711de 0xcfc29a409b8136))) (q (q (w 0x2cec361876305b6 0x8dc3df80ab89e2 0x27c00385e7045e 0x72204dc09b0026) (w 0x38cc0dd88dd00a6 0xb6c06a80d70506 0x1b0c590876305de 0x3bfc00385e70e06)) (q (w 0x27c82e80131672 0x387c0dd405389e2 0x35e2788d230cb2 0x11dc14183af0391) (w 0x15c43008f051a8e 0x13c477f856d1c3e 0x2d920b3c20b040e 0x59c3c8880902ca)))) (q (q (q (w 0x82c11880d7059e 0x1c3da8053040e 0xc6c04f8013045a 0x26c0b884f10432) (w 0x14e22c87bd0f7e 0x13c459c822f0155 0x27c00385e70026 0x181413880288137)) (q (w 0x2c3c16340298bfe 0x34dc014829b161a 0x1f042788b39033a 0x1c2f3866d0136) (w 0x5c43df809f0026 0xa6003857d00a6 0x1fdc0c483310fdd 0x5c400980070bce))) (q (q (w 0x177a029c09f0052 0x1e243c5809b9c8e 0x1c34b8013045a 0x1e42055c0290a46) (w 0x1e2c05581890136 0x1c34b822d0bce 0xa42918013047a 0x16542c58171013e)) (q (w 0x14e014800700a6 0x177c64a8511015d 0x189c34b8785089a 0x2d743be409b8a46) (w 0x264410280c90122 0x9d4010800f05fa 0x16542d38523176a 0x5c411e80530136))))))) (q (q (q (q (q (q (w 0x1c009822d0d2e 0x2aa007c09f0052 0x3c009809f047a 0x8f404d85950b16) (w 0x8b40148171013e 0x1a007c0070026 0x3e00780218afa 0x349c25880090f21)) (q (w 0x148c04f80070d2e 0xdf47928bc680a7 0x3a6c18383090672 0x8bc3d3819d1ba2) (w 0x26e2918627046e 0x1a5c04d80370f81 0x3c0298171000e 0xa4009809f047a))) (q (q (w 0xa400383310f72 0x3e47c80070afa 0x1eda01bc0bf04e5 0xdc29187b5165e) (w 0xa400784590f7a 0x243e04037800e 0x1ef4291809f0d2e 0x260148459000e)) (q (w 0x37440f38307028d 0x1e743d38053a086 0x24258852302e2 0x3c3de809f006e) (w 0x260148459000e 0x405418381e9028d 0x3c0b880131ba2 0x243e0809f0052)))) (q (q (q (w 0x14c40c4009806e 0x1ef429181711002 0xa422c8007001e 0xcc40048037013e) (w 0xa422c80070f7a 0x3b92004c7bb0042 0x1ada007c30905b2 0x8a2009c63118f2)) (q (w 0x11943138ab118e2 0xb3c32f40218956 0x120406483e5133a 0x82014c51518c6) (w 0x11940148e7d2036 0x8632180090956 0x1e3a009c0130011 0x3248644029a036))) (q (q (w 0x39f401087c7133e 0x1edc00484ab0052 0x16d2010c7b50026 0x2ac46388407005e) (w 0xf8c3b58e7d0796 0x841648c390ede 0x119431384110026 0x240c880090956)) (q (w 0x1fbc343879a8027 0x863fc87f50fda 0xbe3df8ce312f1 0x1f0a01bc5b10f51) (w 0x4c01b80538d0e 0x4e3db87bf0f72 0x402201bc73115ed 0x238c240409b894e))))) (q (q (q (q (w 0xf2c1b184a708ca 0x26c04fc6b705ca 0x24318801315f2 0x2ae4f787988027) (w 0x12ac30f40af8012 0x1ea42d8879e817f 0x27ac076812881af 0x245fa84ab020a)) (q (w 0x4c06b81298c4e 0x4e00981290f4a 0x35e3e181570ed9 0x4e3db87bf0026) (w 0x27a094c36b1451 0x4c04d8af90c62 0x189c78440138012 0x232418487b48137))) (q (q (w 0x30b43dc82092006 0xb644b98eb30686 0x51e02387de813f 0x128a0b3c3751c49) (w 0x320b8cdd70092 0x1e6c6e089171a1e 0x626252846518b2 0xc1c58b86370599)) (q (w 0x119416c8189111a 0x189c5798407094a 0x101c69687c70012 0x2ac313800915e6) (w 0x59c58b418d8012 0x343f6888d060e 0x1e745fa8dc1122e 0x2a1c2038c59031a)))) (q (q (q (w 0x2457984a508ca 0xb3c23f41678c4e 0x346e08ef90f52 0x139c503818706ea) (w 0x129462c88d30906 0x37043cf418d88ca 0xdd40c6800d076a 0x31644698a0706ae)) (q (w 0x1f040048465094a 0xde469681670f8e 0x12945438af3080e 0x2423286270026) (w 0x6363488aea82cf 0x12ac448807f03ed 0x1dc0fb800c80ff 0x24232807e8343))) (q (q (w 0xf9a03fc1670f32 0x59e1f08a2f0356 0x125c51480f71c49 0x2c5c1ab86150556) (w 0x189c1bc84071342 0x92c1928ec281ef 0x1040c041ab84aa 0x602020c3a51bae)) (q (w 0x1042518171007a 0x35fc229854482e3 0xf40c0822d04be 0xe7425180490086) (w 0x12600484650c4e 0x3c9a0c0c69b0585 0x18dc4f982cd05b2 0x22344be8307162e)))))) (q (q (q (q (q (w 0x34b43e3866d0f6a 0x2a1c3138af3080e 0x2400984a508ca 0x12944ef42018f86) (w 0x2433e82011452 0x24009864d0026 0x25247e98d928403 0x10943e082430346)) (q (w 0x68e4be820d04d6 0x10e021803d13cd 0xcdc33681a30f7d 0x1fc10087b5111a) (w 0x1ff20d1c7c30f72 0xc7a102c33717ba 0x129434d878f0052 0x804004866d0346))) (q (q (w 0x81e57e87c68347 0x1dfc584807d02cd 0x1efc2128bd3160e 0x189c31885530356) (w 0x68c57e832900fe 0x23480341678402 0x2f4c3bf825f00fa 0x2407b8c49001a)) (q (w 0x804331832900fe 0xaaa07bc1670346 0x1efa079c62701e6 0xe9c3dc87c301ee) (w 0xca433180f3020e 0x1fc08880090346 0x39c3b540f78402 0x1040b88f4e81cf)))) (q (q (q (w 0x2423286270356 0xbc41928b168083 0x128c14a8b99080e 0x3408580fb030a) (w 0x189c07380410092 0x60403f811108ca 0x1efc004820101ee 0x2410080f70302)) (q (w 0x80407b81cf0f86 0x23a41e540418f72 0x129c04381350216 0x31c4594800915f2) (w 0x4c2328627094e 0x4a402080091226 0x129c57c86271652 0x30da020c0090082))) (q (q (w 0x12ac5d68c6513a6 0x160c020404988ca 0x1fe34387b68083 0x3102043c691111d) (w 0x22344be83070326 0x3de31385db0736 0x21e00480870f8d 0x2e7a024c0490f31)) (q (w 0xdac09a83f911d2 0x1f1a094caf9094e 0x263c704409b8136 0x4a424c413583b2) (w 0x16340204167894e 0x2463c87c68083 0x1ed435b802882e3 0x193c00484ab0c62))))) (q (q (q (q (w 0x2ad40fb402982e2 0x31c424e80ff001a 0xa431384650956 0xa600481910012) (w 0x211440c8f8d1011 0x8434485b91e9a 0xa402086270c86 0x207c343880e82e3)) (q (w 0x1e9a0c0c7ad109e 0xc1c4228809214a 0x60401081711e9a 0x1fd2010c0410052) (w 0x2b5c0c64171865e 0x1ff47a68848830b 0x1040b88021030a 0x1e6c03d879c8043))) (q (q (w 0x25d43f6407b8f52 0x1a1c40441858ff2 0x6147a688451032 0x104004847100f6) (w 0xa431886b702e2 0x5c6010864f0082 0x29dc06584e703bd 0x2c0c1a490bf022e)) (q (w 0xd9c212806b1f0e 0x1fe43f7879b0fee 0x6367a687a6830b 0x41720d1cf4d0081) (w 0x2c3453b81ab89ce 0x2c0c876888d022e 0x68c40c842500d6 0x4dc19b80090cda)))) (q (q (q (w 0x3d3442241a38082 0x240c2818d0346 0x840b887bf0082 0x119431381670052) (w 0x3c485d40218012 0x242558bad0053 0x55c58140f18042 0x1e6c10287ed02e3)) (q (w 0x3c43cc41858fde 0x2c0c53b8116831b 0x274c212818d00d6 0x84020800901ee) (w 0x3c40c281810f72 0x840208009164a 0x1efc3e18021010e 0x1fc4ba8800810f))) (q (q (w 0x11c431886b700f6 0x2c9407880870c9e 0x1ee01080410012 0x18f439590d506c1) (w 0x32c586819b0d76 0x37fc08b888d12fa 0x44876879900d6 0x4dc238866d084a)) (q (w 0x1ee419b80410012 0x3c43da808700f6 0x860108009164a 0x1f0a007c00f2145) (w 0xd12010c7bf0042 0x16e458b8307008e 0x190c212823f1942 0x27bc3d6879f0f3a)))))))) (q (q (q (q (q (q (q (w 0x2c0a03dc0410012 0x21e3dc807f937a 0x81c020802100f6 0x5c4405407b8042) (w 0x213c40d87a915fa 0x1ec020800913de 0x189c0b3407b8042 0x2d72078c00908ca)) (q (w 0x8fc023806b0b0a 0x21043d28afd100e 0x3c403d883f102e 0x2401089ef0082) (w 0x27bc043879880f7 0x21e02080090042 0x255416781e32125 0x156c828837510be))) (q (q (w 0x412c046907908ca 0x41440d5870681e3 0xd9c1a480cb0d8a 0x1f0485f81172096) (w 0xde425181091452 0x10947c3806b12f6 0x3de31387b908ca 0x42451480f10efd)) (q (w 0x5440aa8c490946 0x189c4bd8b0306f2 0x2bc07b87b908ca 0x24010807b010e) (w 0x189c0b387c30082 0x863df800908ca 0xa607f80290019 0x242328627123d)))) (q (q (q (w 0x1edc0b8804080f7 0x3c615187b4810f 0x3de010857d0082 0x3dc4f780870f31) (w 0x26a20b3c7b90012 0x2640a6814b0192 0x78409c82f70a2e 0x1ee4004879900d6)) (q (w 0x19242ea83cb0aa6 0xca47488b4f0d0a 0x189c0b386991706 0x244f780210082) (w 0x1efc010858b01ee 0x1fe403788448043 0xb241bc83571342 0x10431380091562))) (q (q (w 0x843e386430f32 0x266581804080df 0x2640ab8aa5101d 0x84004806f01ef) (w 0x2402487c680df 0x84004806f01ee 0x1263dc80090136 0x1e62037c0a11605)) (q (w 0x10400489ef00fe 0x284062881a80ff 0x207c4008643151e 0x84020804900fe) (w 0x12427187c68093 0x129c638843e8093 0x1194313804900ff 0x1f0a024c0210012))))) (q (q (q (q (w 0xb241bc83571342 0x1e6431380091562 0x1a0a04dc7b90042 0xc1c16790c7069e) (w 0x200411f8dc91fda 0x1adc04d80871036 0x8431380090c62 0x31602080490c9e)) (q (w 0x2cd45878b151619 0x2d4400c84e72142 0x3e1c1ab90c7022e 0x24336842515a6) (w 0xe5c3e1804100d6 0x31419b80490136 0x1022024c7b90042 0xed43c290970826))) (q (q (w 0xd5c4cb80ff001a 0x40d424e8c7106f2 0x7d42558ab10592 0x238a04dc4650f36) (w 0xde469e87c10736 0x243138ab11872 0x26c3cc80410042 0x26e01080090c4e)) (q (w 0x1dfa062c7cb1605 0x1aa404c81550122 0x2e0c178818b0b4e 0x84313809b010e) (w 0x1fa024c7b90092 0x12203fc4650c4e 0x24010807f0156 0x2661608466810f)))) (q (q (q (w 0x2643db806f0081 0x1fc0248275010e 0x1fc3dc80210012 0x863df80210012) (w 0x31643fe859f0f35 0x932024c4a508ca 0x84024888d060e 0x2f408540498012)) (q (w 0x1fe1e5808f18c6 0x21e00481890041 0x288c4cf8bcd1621 0x119403d87a70f3a) (w 0x23e0048021094a 0x4234623835300fd 0xc1c047869b097e 0x1240438f4d111a))) (q (q (w 0x119462c89130c4e 0x24010867d094a 0x24e408b40498082 0x1244d3806b06ae) (w 0x8457983790082 0x8432680090c4e 0x1a6c83040498012 0x206203fc00f1002)) (q (w 0x120c5e68a231a7a 0x1e7c40f807f11a6 0x10402487ef00f6 0x12942328c591226) (w 0x2ec3138af306f2 0x12605780090042 0xd5c08b80c90909 0x119402489a700d6)))))) (q (q (q (q (q (w 0x2bcc1bc84a50082 0x1ee401080090c4e 0x8600480211226 0x10600484ab0f31) (w 0x11943e389230011 0x14a429383cb0012 0x1a4433240498042 0x104024407b8f8e)) (q (w 0x1edc088802e8083 0x1f1a017c0210a46 0x149c1e5802f1762 0x2401080410a52) (w 0x2fa017c00900f6 0x2d42020c10510e2 0xcb44814049921a 0x20340648ebd024e))) (q (q (w 0x842938529133e 0x1ed43df80090956 0xbc3db80210a46 0x1ec0a3879c80f7) (w 0x84291802f0f6a 0x1efc599809e80f7 0x1edc08883ab008e 0xbc010852300f6)) (q (w 0x2f5c48b8c6280f7 0xf2c00484650956 0x1e6401085290a4e 0x30d43e0407f80f6) (w 0xb7407e80c30c96 0x267451f814b037e 0x221404e80c9145e 0x2c03a8aab009e)))) (q (q (q (w 0x122027c25f084a 0x14a4293800911c6 0xe843e040758042 0x10c16e80fd009e) (w 0x324825899d147e 0x97c049853300ea 0x5443e1877f084a 0x119431388e312f2)) (q (w 0xeac29485270796 0x1ed45e9807b005e 0x1fc01080090a46 0x10e01085230f7e) (w 0xec0588ac50145 0x1d65008020809f 0x9845838093009d 0x2f4c3bf84470d32))) (q (q (w 0x1ec021807500fe 0x8429485270796 0x25748228ff48087 0x4c25581050362) (w 0x148c00484650f32 0x412c02440138042 0x1043cc404f91c6 0xeac00480130652)) (q (w 0x35c3db40138086 0x4e00980418756 0x842948527009d 0x10c00986630012) (w 0x4e01085230f7e 0x11943cc84ab1a29 0x14a429383cb0a2e 0x91a027c0090042))))) (q (q (q (q (w 0x14dc6168209082a 0x11c7ba83471d66 0xf3429187b705b2 0xbc29485270796) (w 0x2f4c08880130bce 0x148c3df804f0042 0x89c1a6402f8042 0xbc19482610d32)) (q (w 0x318a009c0430026 0xbe23284ab0ede 0x14a429383cb0f32 0x10e00480130042) (w 0x1dfc86388e318f5 0x26040a8815501ce 0x149c1e580430f86 0x4c00480210a52))) (q (q (w 0x8429187bf0b1a 0x2425590ca8027 0x8429485270796 0x10c02087988087) (w 0x3e1c07e82028083 0x1f1a021ca3f084a 0x3e5203ac0091822 0x217c167814b13e2)) (q (w 0x39402187c10ab6 0x1094232804914ee 0x238c583853306ae 0x10944c08ad30126) (w 0x2f4c03a87c30efe 0x189c004804f00d6 0x8429485270796 0x122020c0410026)))) (q (q (q (w 0x2d7429a80c909ce 0x24344718b628087 0x14a429380090082 0x7c82940418042) (w 0x24c28b803b121e 0x1dfc22382630866 0x4441e58151137a 0x1040278bd30086)) (q (w 0x8429385290012 0x148c3df80130756 0x3dac3dc80138042 0x11045d4401f8012) (w 0x145c09489111112 0x1ee43bf84a706c6 0x149c1e5862702aa 0x24027801f0a52))) (q (q (w 0x148c3df80130042 0x7e3e480138042 0x1f1c010c6a31215 0x414091403b8f6e) (w 0x386458d83448083 0x3c82021c73f16fe 0x17fc30185cd070a 0x339c23a81e9050a)) (q (w 0x10c16b8fdd068e 0x1cfc3b983c30a6a 0x2dec5748537082a 0x2314762899c8087) (w 0x28644dd8b408093 0x3428f8355008a 0x48c06480dd0286 0x2cc04680911206))))))) (q (q (q (q (q (q (w 0x843ca8083208e 0x862f3826102c2 0x11629b84130f6e 0x1143ce8ce50f59) (w 0x1054273878d0086 0x179c29b8535084e 0x1163dd801f0306 0x114027c8790f75)) (q (w 0x1a8c17d8d82808b 0x11602287b880eb 0x1ee0648bbf1259 0xb3c19f8cb90cd5) (w 0x48c046890280ff 0x6c45508286810f 0x2a6c78d87c100da 0x1ed403f862f020a))) (q (q (w 0x14c427387c30f8e 0xafc495804080db 0x3c74036407f8106 0x18c400983370d6a) (w 0x9f4096406d8a5e 0x23631786ed0556 0x1b664e858d00d9 0x10403f80c9177d)) (q (w 0x1dfc3da8083020a 0x41040ac8151193a 0x7c297804700da 0x3bd450c4041808a) (w 0x1f0c3db87cd0b86 0xc1c33986750c82 0x5443da8105011a 0x10402284ef09d2)))) (q (q (q (w 0x7bc170406d803e 0x1c740e8899d118a 0x17cc27d87c680ff 0x1f0c3e685c1060e) (w 0x1fc5b881510f6e 0x1b429884f11692 0x1b6022801f0082 0x1b402084f10075)) (q (w 0x202c04189b08077 0x2b6c010406d84fe 0x109403687b704c2 0x1ec2998413084e) (w 0x1b600f904102a2 0x20c12f80870169 0x104c212827f1016 0x410403d81510a66))) (q (q (w 0x1b9c53d802080f7 0x109c446815b0f6e 0x7c03d85330826 0x104022803b00da) (w 0x1cea010c7b90f32 0x2714143403b9cee 0x1c9c464831705fe 0x13bc27480d516e2)) (q (w 0x1704020d0c10076 0xee01d90c1163e 0x29fa036c1ef1831 0x1f1a03dc7fd1682) (w 0xec3e1807b14c6 0x444273853109e2 0x840ab81550f92 0xee009804502a2))))) (q (q (q (q (w 0x41044cc806d1265 0x35402289bd0076 0x13c4831403b8042 0x264c437826b02ae) (w 0x3bfc4d5847c80db 0x264c78b81ef00da 0x354022803b10de 0x863dd87b90042)) (q (w 0x19d201dc3131119 0x439a022c66f1336 0x165c010406d884a 0x1a7438c407b8c62) (w 0x3284281900c8107 0x9a411189c4810f 0x170423a8a1e811b 0x8fc74c8ca114aa))) (q (q (w 0x3c040da87b70ab6 0x18ac27384e909de 0x18c435a864f084a 0x2702047c52f0026) (w 0x23c17d8f7d1cbe 0x1ed408289fb09ce 0x1ee03d8021003e 0x1ec047cfc50f31)) (q (w 0x74450f407b8042 0x27ec5b884e909de 0x203c4518e990b82 0x18243ca8323084a) (w 0x1abc33487fd084a 0x14bc009863100f6 0x1ee43e1801f0042 0x2460e88e6a80f7)))) (q (q (q (w 0x2dc2049c2210019 0x13a42e38a350122 0x7e470f409189de 0x19bc022833b0bfe) (w 0x2d2c29880910cea 0x67c66940918086 0x26639f874116ea 0x4bc0cf8cd30dad)) (q (w 0x18fc47a84d5067a 0x14cc20e809908b6 0x3bfc82080431696 0x2e46cd40918122) (w 0x232410885ff1f2e 0x1142e68b6b207e 0x2dd439b81311cd6 0x1c1436e81d10ee6))) (q (q (w 0x13bc2748b710e7e 0x26602185311696 0x1b6c35f81311fad 0x1c0c1ae847300b6) (w 0x172c1da83b90e0e 0x26e735804507ea 0xc4419d8e3311c1 0x40f4736837f0bfe)) (q (w 0x26c23a81d1076a 0x10c5a585310132 0x2dfa04cc4e909de 0x16c0cb81cd02ea) (w 0x1d045ba8cd31f2e 0x73204dcb4b0e7e 0x272c19e83b302ea 0x26c31f88f515ce)))))) (q (q (q (q (q (w 0x41040218533083a 0x122c01080910132 0x10e00f807b0bce 0x2463c38a630f29) (w 0x37c42e3837d1489 0x1e1c0b080908133 0x2e415b82868123 0x11cc1c286c704de)) (q (w 0x1a47aa83b906ba 0x109c0e886dd09d2 0x3c6c0cf82568137 0x7640ed8e770492) (w 0x1f1c7f887b6813b 0x13c45b8809b0122 0x26402187b500f6 0xc5a048c021003e))) (q (q (w 0x23d404e83850fba 0x1c1438f871119a6 0x1b8436f86e50dc6 0x14d4213841d02b6) (w 0x8404c80910a66 0x44400f807b0bce 0x1dec03d40438086 0x1ee4010808f0086)) (q (w 0x1ee64e801e8087 0xec024408f8086 0x2dc2048cd0309e2 0x268403f87691cae) (w 0x1f0c27784f1084a 0x24444684750626 0x23c0218021003e 0x2d34627881080ff)))) (q (q (q (w 0x1dfa04cc5e710ae 0xb1203ac7b700ea 0x2dc40ba86c70336 0x26e27784e919ba) (w 0x56c02d8e330dc5 0x26c20a8b330776 0x33c44684751eaa 0x264742809101aa)) (q (w 0x139c278808f00fe 0x16e02180210026 0x248203fc9fb0f85 0x1d43e3408f8482) (w 0x23c4468307113e 0x1fc00f8eff1d0a 0x10c010805b00f6 0x8cc6bf40438f72))) (q (q (w 0x3d14144405b8b86 0xd8481e4075850e 0x1d9c0bc898f0e62 0x76470490db1bda) (w 0x1ee27584f30c72 0x1a2c3218f791cf9 0x4143cc407f912a 0x24620c8536811f)) (q (w 0x1f2204cc1fd0f89 0x3dfc3dc409b9cfa 0x1eec5c680c9013b 0x139c04c84f10f8a) (w 0x27c60e87ba813f 0x1e6204fc4e709e2 0x27c3dd8b8d01da 0x27e27384f10f8a))))) (q (q (q (q (w 0x414051c4b50579 0x139c03f87c88157 0x1412059c7c7015f 0x163c08282ad0c36) (w 0x2ca05ac4b50c42 0x27c04c87c3023a 0x1f142c4853b0f8a 0x1a9c8388a24813f)) (q (w 0x10f427040b39e86 0x994291854b07fa 0x27c3df40bb8d26 0x88205ecd7d013f) (w 0x2fe310857f0016 0x15fc3e08a730f85 0x12bc2bf80ba8187 0x162406187c90177))) (q (q (w 0x27c05e87c709ce 0x152c81580b2813f 0x12bc34985230176 0x1fd40828a9a8167) (w 0x27c3e240bb9ef6 0x1eec76387be813f 0x18dc50a87c0817b 0x15fc27382fb0cce)) (q (w 0x16243db87c30d3e 0x2fec3e040c3813e 0x22b418387c301af 0x30dc2bf8b7d1452) (w 0x12a42738b8d2096 0x16242bf80f108ca 0x13c441440e583fa 0xcd43e340e7909e)))) (q (q (q (w 0x30c07280bc81ef 0x24d41b7809a817b 0x20ba04dc4e7213a 0x6f453440c39ffe) (w 0x1a1408486151516 0x18842bf80f31d22 0x1a02072c3290d2a 0x236415386151eca)) (q (w 0x3cc24a863481e7 0x15fc19480e50a52 0x3da072c6950c42 0x1efc05e80af0136) (w 0x1484492409b8f8a 0xd747dd40af8a3a 0x940ff87b4817b 0x1f0c1f987c881e7))) (q (q (w 0x2cc2bf80f30f8e 0x1edc04d84e70f8a 0x26e3e28589013e 0x27e25886ad0695) (w 0x1c0a079c16b0f6d 0x72a07bc2d505ba 0x128483741099642 0x16ec6bf410b895a)) (q (w 0x2a4c23687aa823b 0x49e2588c728247 0x4a682e8f4b1191 0x1e62096c4b10fa5) (w 0x42145de41399596 0x21f20a1c26b15c6 0x11e430285fd00ea 0x10943278f8f0692))))))))) (q (q (q (q (q (q (q (q (w 0x12a43dd80d51596 0x3e3c53987c680eb 0x1d63dc879900ea 0x51e0cc86d50395) (w 0x1f2484480750f85 0x1d63e2809b0132 0x2b8a0a5cacb1005 0x15fc225414d9e52)) (q (w 0x26f406a8b5c82b3 0x1e720c0c7bb02cf 0x5640c087a90272 0x15fc07841398952) (w 0x59c0a540e581ca 0x338c28740f1968e 0x4e407280f10f3a 0x2643df87b90952))) (q (q (w 0x1f1404d84af00ea 0x45c064909080eb 0x3f143f840e580d6 0x3f143dd40f19e9a) (w 0x1212072c0e50273 0x1ac08b80c91b62 0x25ea0a5c465084a 0x5d422d812906fa)) (q (w 0x35423c86050512 0x1eec7c783490f8e 0x1f0c0a5842501ca 0x1f1404d80990f32) (w 0x2ba072c7b900ea 0x24d2094c52118be 0x1efc51281290a1a 0x2f620a5c7c501ca)))) (q (q (q (w 0x1d407287bf0c42 0x3f1441341598f8a 0x15fc35588cd01e2 0x1eec4b587b681e3) (w 0x1efc0ac87c701e2 0x26407280750136 0x1ee43cc814b0f8a 0x340818c5c80eb)) (q (w 0x3e3c7bd87c881cb 0x57c05540f181e6 0x265c03687ff0f2e 0x1b607980f11f1e) (w 0x20f440380bb1085 0x1b62bf816b00da 0x1f1403a80f10131 0x2ee7da90b28157))) (q (q (w 0x28c16c815115bd 0x1ffc0828be30f8e 0x1b407980ab0176 0x26c3e280750132) (w 0x15fc151406d8f86 0x26c05a87b48137 0x2643e2807500da 0x1b63e2858f0f72)) (q (w 0x1b203ac9130f7d 0x1d7a036c7c50b12 0x28fc18b40999c6a 0x218460b80d1133a) (w 0x26e39e872310b2 0x2f8467c8a810785 0x9ac79540a3933a 0x2fa205dc2dd0157))))) (q (q (q (q (w 0x3c666a8ac91692 0xb44848c670f55 0x3db425d81630792 0x100c3cd402d81da) (w 0x1edc0b5879881e7 0x56634f87c68297 0x14ec43b8f590f89 0x3502036c06d0f7a)) (q (w 0x9ac24988b11282 0x5f44a441679592 0x606227877e82d7 0x35020c1c4c70f31) (w 0x33520c2c4f31592 0x1d7a0c4c8af1fee 0xba41ed418d8f26 0x1f020cbc15716be))) (q (q (w 0xe482741a38b06 0x1afc207829f0357 0x25f20dec7030e5e 0x38445de41a7834e) (w 0x83c212803b0b76 0xa1c0658949002e 0x1c620dfc7c304d6 0x29cc212803b05fe)) (q (w 0x6fc3e1826b041e 0x43ac69b8d7e837f 0x6fe0df87c8839f 0x3ad411d8bd510a1) (w 0x34406590190d8a 0x6fc61d8bbb02ae 0x7c415d41bf84d6 0xa1c00b80cb177a)))) (q (q (q (w 0x1220e8c26b1292 0x16ec7a0826b041e 0x83c3818be514e6 0x16ec7a08ecd04d6) (w 0x7c60f58fa883bf 0x7440f88c9d03bd 0x210c2dd820f1e82 0x68c13581bf107e)) (q (w 0x4438c816a837f 0x109470887030dde 0x73c5398c9b1e82 0x1ea43d287af0b76) (w 0x5ae13581a3037e 0x6ce143826f0365 0x5540dfc2451d19 0x32c2078df315a6))) (q (q (w 0x23d43e6873f0366 0x1c2436189570e16 0x21220d9c7030e0e 0x1b414787fd0ea6) (w 0x181c6ab8462839f 0x32c0be86eb0ab2 0x1cec1428287002e 0x10940d9864104da)) (q (w 0x427c279809a83eb 0x30540fa89fb039e 0x430421281b30c82 0x3afc4b6409b884a) (w 0x23d41dc83c30226 0x1c8439b83170722 0x7d621286bd0d8e 0x1f1c0fbc51914ed)))))) (q (q (q (q (q (w 0x8062c1883283f3 0x1b410081f90041 0x16408c81f98756 0x3444f981cf03ea) (w 0x2a0c142828b0bfe 0x75c70885c11fa6 0x26e212809b03b2 0x186030801b15a5)) (q (w 0x1c3c0aa81bf207d 0x1bcc37789810e6a 0x170c212817d0dd6 0x18614480610b82) (w 0x5f602c894f0771 0xacc15a88f500c1 0x26c17f81cf0e32 0xec2030c5c3084a))) (q (q (w 0xbfc2e1806105aa 0x1c62030c4250136 0x1a7421282ff2182 0x2ae484a8956837f) (w 0x6fe34e81bf0c72 0x109404d82ff00c2 0x73c0fc898080c3 0x23220e7c061084a)) (q (w 0x255c20788f521aa 0x73c31c82d501ee 0x26c17f85c30b82 0x6fc03080cb084a) (w 0x1f0c212809b05fe 0x1863e4805302d6 0x1661c280590771 0x38445bc90cf0365)))) (q (q (q (w 0x16621280590b76 0x1a7438c89571909 0x16ec5bc8e1100b2 0x1f2402987c3084a) (w 0x1e643df816b00c2 0x3540fb87ba80a7 0x16c2128b490092 0x1b46ce87bd1606)) (q (w 0x3b92024c0530f8e 0x3f1482640598076 0x18e486a805901ee 0x1ac56980110092) (w 0x1263da805300b6 0xa1c17f8e770e31 0x28a482581b9011a 0x14640fb885316a2))) (q (q (w 0x1ac5698357084a 0x1eea02cc98100b6 0x1dfc02c80438086 0xeac4c081550f82) (w 0x1b414787bd00da 0x16602480530f8e 0x13ac4ab84f71285 0x16c56989fb10c2)) (q (w 0x1ac86a84251f0e 0x19a44bd8e3f0c72 0x14c024829700b2 0x5c43e187c90f6e) (w 0x18fc17c404980a6 0x109450a89fb0082 0x26040ab897b06fa 0x16ec57f83d71e9a))))) (q (q (q (q (w 0x1063e4806b15a6 0x10402cca730f91 0x1efc3e180530092 0x1b140d581c88083) (w 0x196438382830e62 0x38047704049a0ba 0xb6450640538466 0x1bfc370815d00ca)) (q (w 0x43544f980d5147e 0x186035863900a6 0x10d2020c0410f31 0x1f1c03680070026) (w 0x2ec05140658082 0x1ed44fd84eb09e6 0x19b44c081570f7a 0x19403680410026))) (q (q (w 0x26e00987bc811b 0x43402582f71439 0x186413d827d0a3e 0xca447588710362) (w 0x5543db87c10efe 0x4c046898102ae 0x12e3e1806d0082 0x2365ae8a5912d9)) (q (w 0x9ac772814d0379 0x28fc52c905c8147 0x43b400880a2821b 0x1fca008c4251f0e) (w 0x1ef2008c011010a 0x4340088297010a 0xd5c032808d02ae 0x1c238866d15a6)))) (q (q (q (w 0x18c402080130996 0x1b402583ab00d6 0x21dc3de40118f86 0x1b400880410026) (w 0x105c5aa40118f7e 0x443cc404186f6 0x12e27589fa8023 0x1b84750859b0e09)) (q (w 0x2bda032c6df0e9e 0x1cb403283c106f6 0x544a140658dc2 0x2160648d2a802b) (w 0x34a2046c9b91009 0x4e43de806b198a 0x28e3e380110346 0x45209cc5c31491))) (q (q (w 0x21623284a5010a 0x2c9c51f8f17034d 0x37ea0a6c639078a 0x1bec53d803900aa) (w 0x344065897d053a 0x9ac31c83c5029a 0x229201cc52f0f92 0x4341ab82a514ba)) (q (w 0x18e44f981390762 0x129429780850072 0x13fc69c40398f92 0x1ac43e4892109ce) (w 0x18c401c833705b2 0x214252864f00da 0x4402780398f7a 0x160c42540558146))))))) (q (q (q (q (q (q (w 0x38fc79282f4810b 0x284c05e909502fa 0x28fc31c89f30852 0x4e415240bd81aa) (w 0x27cc05e815d0dc2 0x15401c87bb0c72 0x43605180110a5e 0x1e4c1858ffb0bed)) (q (w 0x43416c88611e92 0x28c01c863913e6 0xe604280550022 0x1eec252850d11ad) (w 0x1565ae80c901aa 0x32406589cf0091 0x11c403590bf022e 0x18e402989f308ca))) (q (q (w 0xe400884a500d6 0x182024c7c90146 0x4429787bb017a 0x1b9c806815c80c3) (w 0x333a042c7070642 0x4402a804900c2 0x1ef401c806b0146 0x32469487c68073)) (q (w 0x36d45fd4049822a 0x126024804e80ab 0x13e81890d30515 0x1e5428680af1f81) (w 0x10a402780c91a52 0x16ec70881f10826 0x1243de4061894a 0x29b441640498022)))) (q (q (q (w 0x9b44ab86708147 0x77c04182870bfe 0x6942b640af8b76 0x11405740bd8ad6) (w 0x11629780550b76 0x32406a810f0f8d 0xc140274045808a 0x16ec02281f100c2)) (q (w 0x1561c2904e808b 0x1143de40618d8a 0x4602480390022 0xa1c301826d0179) (w 0x23441c40458106 0x13e0f8804e8093 0x960ff80250ffd 0xe402c80110f91))) (q (q (w 0xe6041875e8023 0x28a027c5bb009d 0x4202cc0491a52 0x1afa008c06d0136) (w 0x1f22046c6f91c8a 0x441d5806d00ce 0x1d043bc83b680cf 0x116486a809b9286)) (q (w 0x107c2cd80ac815f 0x1164057809b0c7a 0x1a04dc04100d6 0x1b400880671fa2) (w 0x2be1ca8286815b 0x32c06889410135 0x19c33681a31a62 0x42033c0ad0022))))) (q (q (q (q (w 0x463e1806710ee 0x377470c83d90ea9 0xb6443089210f62 0x8d40ff87ac80cf) (w 0x4600887988137 0x18bc6e28a292075 0x116c1f78cdc815b 0x134303887b053a)) (q (w 0x231451f80f70e86 0x9ac31c89f3133a 0x1367428f4b1a06 0x231451f85910381) (w 0x43668183fb026e 0x39c4230894115e1 0x9ac6ee89490b36 0xa0c319414d8c72))) (q (q (w 0x4361fd810d029a 0x1ef40a6c01f00d9 0x5f600f87bc82d7 0x69642580131065) (w 0x69e42b80131071 0x1efa0d5c77b0021 0x4c40241b183da 0x4c42141b39022)) (q (w 0x163400841b99062 0x1863988060837b 0x2be16e907b015d 0x4220dfcd310379) (w 0x15a4337410991ba 0xddc38682490396 0x51c0848641070a 0x42603580d10196)))) (q (q (q (w 0x1aec3898249033d 0x424827872b0e66 0x34406a8b0302aa 0x42603581470196) (w 0x35403580610e0d 0x1efa030c0cb01a2 0x35406487c700b2 0x15202cc5e70212)) (q (w 0x1d8c3b386bb0e62 0x18402c905d21b6 0x32c06880d50bce 0x2d0a02ac06b028e) (w 0x1c842ff904f0ad2 0x33e41bb82850e66 0x374c51681c903d6 0x35402a81d902ea))) (q (q (w 0x1ac0a38f4d01a2 0x5d411b8dd280ab 0x51c02a8b4b00c2 0x6fc036817d00d6) (w 0x21dc0de81ab0022 0x7bc46240118356 0x443cc4055933a 0xb5c5778c8e8023)) (q (w 0x41c13e8e6080b3 0x3a1c1da40618c5e 0x1232083c41d09e6 0x4172084c6391ca6) (w 0x1b8482c407b80f6 0x1b244f686ff16b6 0x116442c8a4900f6 0x216403d870682eb)))))) (q (q (q (q (q (w 0x51c464407b88b2 0x1b2c217813500d2 0xe1c365873f00f6 0x1ee1c084591c76) (w 0x116457b8eaf1df5 0x4d638487330702 0x263c3b383f1006d 0x382475f8eaf21b6)) (q (w 0xde1c0845920ba 0x1ee1c0810900f5 0x1dd432c85cf0e95 0x4d438483c11d7e) (w 0xde03d8381006e 0x4d662d83650be9 0x2092024c0491061 0xb84143419f8146))) (q (q (w 0x23d439f85ff0e36 0x6ae0ed87cd1dc2 0x12400980251085 0x4475d4025834e) (w 0x6f63bd87c2834f 0x21420dfc41b1191 0x1eea0e0c8350026 0x443dc41cf844a)) (q (w 0x7662c387c083af 0x13a41708c151979 0x1f042c081d683b7 0x2b605687ee83af) (w 0x17fc13683d503b5 0xa244cc89b50516 0x70c08b41db81aa 0x7c404141c392fa)))) (q (q (q (w 0x83c2dd8f4103a2 0x278c3dc41d184d6 0x74420041df8022 0x5f40eb80110f72) (w 0x13c02241d180da 0x253c1c640458b76 0x10640d589e90fba 0x13c0228b790846)) (q (w 0x3aec0eb8011060a 0x5f40e881df0022 0x1b46ce87bd00da 0x29c0ef87bc8357) (w 0x7ae3dd81d180da 0x8cc5bc842306e5 0x28520f8c5bb0106 0x5e40f882870bfe))) (q (q (w 0x76e06a804f03b6 0x3aec0eb81ab03d6 0x76c41141eb8022 0x7ac0be41db96a6) (w 0x3aea0f5c06d0916 0x240f5906903b6 0x4403681ab03a2 0x77c0e741ab83ae)) (q (w 0x10d403641ab8356 0x205422c8812839f 0x6ac0e7857683a3 0x73e00490688357) (w 0x1d44008a65102d 0x76e2c687c280eb 0x15410780830b76 0x67c06a826b10de))))) (q (q (q (q (w 0x36d433a405580ea 0x15475d85bb008a 0x11603a819f01aa 0x12422c80a70145) (w 0x1b402280499ca2 0x1cc47658b88808b 0x1c5202ac70712ae 0xe2051c1991c3e)) (q (w 0x16ec000805f028e 0x1546f04039809e 0x16ec05140558106 0x20c39d80548147) (w 0x16ec02780390146 0x67c7a680d51d76 0x124245804500ea 0x36d464b403980da))) (q (q (w 0x6ca022c5c90332 0x1242458039004a 0xe664e802580da 0x2f466f85c70719) (w 0x1ce400088b10c06 0x22dc37f86f70e0e 0x253c01a856e8003 0x180c13786c5006b)) (q (w 0x1b0c37580011e7e 0x45a000c8b70e0e 0x9bc0bd803500e2 0x54c143828b0c06) (w 0x60008fdd05ae 0xd6012848b0072 0x3240878543102d 0x440eb81ab006a)))) (q (q (q (w 0x17241888674806b 0x6c433847a8073 0xc3c02c89930286 0x4024c0d50072) (w 0x122c01c803501aa 0x75c00881ab004a 0x4f42c98814806b 0xe4000404f80da)) (q (w 0x13c22c80d50092 0x75c0d58025006a 0x224c04940018022 0x129c232862f16fa) (w 0x159c40b88250fea 0xe60568812806b 0xd401c89130f75 0x4d201ac0251ef6))) (q (q (w 0x16ec54e85f307a6 0x3a745014039847e 0xe43e186a10f06 0x1efc383874d0f72) (w 0x3547bb90851cd6 0x960128045006a 0x139201ac0e11029 0x9447c806d004a)) (q (w 0x440eb81ab0002 0x210c489882e8003 0x84a012c0131042 0x33ac2a587610282) (w 0x22e409d868f00ae 0x29c0db84b71076 0x940e78e51006a 0x11640be402580da)))))))) (q (q (q (q (q (q (w 0x6ac000802500da 0x1ee2000c7c70022 0x28fc439402583b2 0x20540098820806b) (w 0x116004882e8073 0x2482024cd090f79 0x1afc1e180f709d6 0x59c01a80d119f2)) (q (w 0x7b456488611e66 0x18e43088df110b2 0x1562798ac2809f 0x18ec26a8ac9025d) (w 0x3614143405788be 0x28fc29880fd1ab2 0x61424940598b7e 0x38546a040719282))) (q (q (w 0x3441c58a0b19f2 0x14da03ac9410196 0x16043e0408387e2 0x1f0c11587b88127) (w 0x200477487ee8147 0x1edc77487b4815b 0x2b60568816817b 0x3082070c5930f71)) (q (w 0x32416c892109ce 0x3f62c5883e81ef 0x1ef2070c01101c1 0x243e4410f9226) (w 0x4408787b8825f 0xf1c7fd8f24821f 0x13d405788b70f26 0x4d616c80d5219a)))) (q (q (q (w 0x29cc049413b8f76 0x4087813b017a 0x43c3dd80d51ebe 0x4e41d840bd81c2) (w 0x28fc05780ad0273 0x204c06a81351ec2 0x44297810f017a 0x4e2056c00101c2)) (q (w 0x3ae4057ca3f015e 0x166426940bd8362 0x37b470484e702e6 0xda409c80d5a0ba) (w 0x3ae4087c63913e6 0x2f60d880bd0192 0x2c9c0e1803b1a3d 0x1eea05ec0bd026b))) (q (q (w 0xc1405741398d82 0x2f43df81ed0272 0x2b4000801101c2 0x1ee400080e1026a) (w 0xb640c640ad8022 0x1b1402f808c815f 0x1c0c64287451772 0x28fc01a87070e12)) (q (w 0x18e44f98e35015e 0x3543ab405f90b2 0x17c06480f706d2 0x4d431c8eb913e6) (w 0x2b7c0898066811b 0x356c720406785b2 0x2360468fbe817b 0x1ee202fc1c300bd))))) (q (q (q (q (w 0x407080ad011a 0x13c3eb408d8022 0x3f431c88591492 0x11640878824809f) (w 0x34407880670192 0x18e402789f300be 0x99c2f58e3680bf 0x44c70489410926)) (q (w 0x218401a83b11592 0x21645248197026a 0x18e44f9805f0c16 0x2343dc804f017a) (w 0x3840008011015a 0x13e036817d006b 0x17e1f685ff13e5 0x1142868db313c1))) (q (q (w 0x1b401a804f08b2 0xb644438286808b 0x4402287b880cf 0x1b40048db6808b) (w 0x72c1068084811b 0x19c064811301aa 0x2b7c702897506d2 0xb6411f800f1c42)) (q (w 0x13c01a808d00be 0x3e00080e1034e 0x196a033c8870509 0x26403a80710bd6) (w 0x19c0bc805f0466 0x276c02c809880e3 0x72a02cc60b00be 0x1643e0407591ba)))) (q (q (q (w 0x17c038807480b3 0x3543e0806702f2 0x16406480cb0226 0x1efc305858106d2) (w 0xd4022808d034e 0x16600080e1009e 0x1b6432a80571b4d 0x399438481dd00aa)) (q (w 0x198402f85ff0c06 0xf0c56e8e3c80af 0x4c423080b880cf 0x250403386dd0d8e) (w 0x3eac1448117038a 0x334202bc66100ae 0x72411988dd1fc6 0x32c1418113039a))) (q (q (w 0x15c049406781a2 0xb5430580671c6a 0x1efc02c805f0156 0xd402281a7001e) (w 0x1ee400080e1009e 0x22a000c7990022 0x40c0d0400f88b2 0x460008a1701fe)) (q (w 0x412201aca050001 0x3f92022c4ab08ca 0xa1400b80010222 0x4200bc26b050e) (w 0x21dc3dc401182c2 0x40c8804f8346 0x15e3de8fbf0f7a 0x208202cc06d003e)))))) (q (q (w 0x3c643db40678322 0x5f202cc05900e3 0x5f203ac48b1e32 0x1c6245806d00e2) (w 0x15c00084b30021 0x15c0088000810b 0x21401084ab0023 0x164000805700da)) (w 0x10b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,15503646772),(2,1393950399487636765947656400258181032044732441),(3,140203840405625),(4,17114497145),(7,684615321202122776),(8,118760208244776),(9,17114521721),(10,3320792278522472734729),(11,391859351096582197),(14,66498889919009148279898245),(15,14429438073),(16,64987585124560023427915816),(17,1013427027100229785),(18,6845693992),(19,12953264180),(20,7969961830870668206214),(21,1139534415212847257),(22,68010194880095855645499537),(23,968391031631585332),(24,14942245545807989440537),(26,7969952794534153199656),(27,20771459319056864424069302102176137257),(28,900789202827526216),(29,69822948237365),(32,4169356017261548478489),(33,7933054824775393484853),(34,8523395679382884524182),(35,123155503390753),(36,117111478452310),(37,563012082338586697),(38,21104030014091275564322331203066994708),(39,13422485544),(41,4686022496002326732808),(42,1837537373954220110),(43,14361731112),(44,105565330513960),(45,4685981954811332255785),(47,563012079385419817),(48,968380035039068307),(50,393387354037119481924925786053521193902121),(51,1144031413609152584),(54,983093),(55,6751837129488111837209),(56,118210386378805),(58,968373983563489333),(59,84122438541352),(61,314474553042884138092301033513),(62,80274080735272),(63,1148557009912299735),(65,463924093772226592),(66,100062068121640),(67,20937876514611511250264157367522656297),(68,7379346223155702169641),(71,118209782145048),(72,62128917176352),(75,10268180532),(77,1013416029232005144),(78,7379134514384555155476),(79,1085491219684401305),(80,100609676443681),(81,7516782632),(83,139102516093015),(87,314474551308664991540586905606),(89,1148554809278431447),(90,1148554808607039641),(91,2535509191007744328640678286475268),(93,4649142491716694499381),(94,572025879736803407),(95,1121514516997365801),(96,544757998046270071655186948169),(97,9372081013107238641757),(98,376363091087398656754497953817),(99,968374535534575763),(102,309521886191296826383117172780),(106,7859195762299483152437),(107,126452360945726),(108,37783101264002721541070873),(109,382828510462550021),(111,9076662876009137332276),(113,123154966519841),(114,609131789255712106652380577924),(115,9298239993615932465245),(117,1121514514984083508),(119,37783101218966725468692505),(121,959366781020323864),(122,18135842865289324667412485),(124,824226905892225049),(125,117107988668468),(131,4612122909927340032060),(132,4686035992509101285421),(133,9076811512392449597590),(134,172884213875435730027797356458354627911704),(142,4685981958111477964848),(143,12818833533),(144,569517405213601089508321861672),(145,40878426359450087089496429592885493905),(147,1013428127551135879),(148,1013432526336352469),(150,123709488275609),(151,14228111481),(153,8523220015354830086276),(155,562980193548214313),(159,55312968442330208312623145),(162,97926127704614449493213188),(163,572013780679335944),(165,16710631448),(166,14429438005),(172,141303955857532),(181,8456421429),(182,123705863905296),(184,436889300391763993),(186,1416267479901416025674308940106714096028950552),(190,8456708182),(192,9445881507354093748240),(193,15101239320),(195,11073388584),(196,69825901289527),(197,11611185204),(199,11074052148),(200,14295834777),(210,1035897191648772182),(212,9408708775686329204896),(214,96218475716648),(215,968374534258720808),(217,864760405808562240),(220,1008875593884500054),(221,77077913367004664346181656),(222,917606),(223,240187571256471435760820813841),(224,1080933187922559062),(231,117661972283513),(232,117661972889672),(233,9076766458802043297844),(234,792724804889280552),(237,917544),(249,68727664771117),(253,74355948493304302285168775),(254,2039848),(255,139103321989175),(267,1139542655241158743),(269,9076766462650870865972),(271,9408924945714227183640),(272,74357424376948135702872105),(273,7932924208294592167999),(293,106114751782952),(295,7121298999746925633681),(296,139104395731121),(297,38388006922701498959192108),(302,12952436760),(314,12282388532),(315,12550823988),(316,12013690932),(320,5111711973284187454607561032073269),(326,103366039732276),(328,90170222338100),(329,846774597487591476),(330,103365100077108),(343,972861642219069573),(348,37782916774043436552929324),(352,117109934825524),(374,139100906020916),(377,12953559092),(383,62127776178221),(403,106115691372596),(420,508963388110790697),(429,972895729965523097),(440,7933032307332046069895),(455,1121514518138265747),(463,633902377325933420680554405929),(465,2843685336058022055627456749924779373289062534),(468,7895855035226115022873),(478,74357424381469331744276617),(481,224306412503116),(487,309514329667076999896604573728),(503,508950193501446151),(507,37780961243521341529948178),(508,968384434159108228),(511,8117490733720175542417),(514,9445872513899807907892),(517,38388006873149258003284014),(528,15052948532648913477649),(536,571992890830880815),(556,712789),(567,69824827367479),(579,4685968447310448222249),(583,7969817682696907849860),(604,1121520016569147575),(606,1121515618521759816),(609,1139543211977023641),(610,140204444491929),(611,15101239449),(620,9076662876008936013876),(622,628947897159993720095716720790),(638,77380661308244186030014624),(645,1116954834894135313),(678,9076667382909312073768),(688,972894631594598548),(697,9408960997608574746814),(699,1753300),(705,1892392),(710,1974312),(713,1646632),(724,140204713058519),(744,27203708975713413387976720),(752,9187451443337139265588),(782,453132300403244411548143616041),(803,1139534963693428788),(806,123709488275508),(814,14295441480),(816,62129319895119),(829,118211794960436),(835,508960089106292761),(850,21103766337807413642596781072987815977),(863,218254266122244),(866,222652312633348),(883,3318049),(884,29017540436006924584230928),(887,3252517),(890,1148557009911996468),(894,222855504012178968679329153063),(897,217707194990636),(898,216060075294796),(899,222105241501740),(900,224854020571180),(916,1040435979809554582),(919,3252549),(927,222657145061452),(929,26643054691),(931,26374619235),(932,46730922057736),(936,21104030014089462360109902238228889646),(943,18135842856281025699545094),(949,81373725884456),(951,117108257234996),(952,1148518522240204950),(955,139100905013300),(957,1974374),(960,38388006967750691788636218),(984,4686035973815725793288),(985,864775246732394560),(998,69826572312638),(1004,132504036884544),(1009,572010483352526873),(1012,562985690569449504),(1013,131949919002711),(1068,8523849775),(1072,8523849790),(1073,959370087005102132),(1076,110511187443849),(1077,13825794191),(1078,123709689569425),(1083,6912925769),(1086,572024230469492798),(1089,563017027993190445),(1091,712755),(1093,4686036006255144476759),(1094,4161200181),(1100,1013430326977044532),(1101,1157562001888608320),(1102,33854018585810625662386222),(1108,64987179143083960426365063),(1114,8302003217600370327684),(1115,35738087759892),(1117,10805780544),(1118,10268876852),(1121,1139548160853287132),(1123,1153060609002799292),(1124,3320765255823988736044),(1125,140754200305879),(1126,140754200232119),(1127,16979746868),(1128,633902378027459203914215727257),(1129,117107988676660),(1130,103366374359080),(1142,139100503089204),(1143,140200551833772),(1144,10805780576),(1145,1013427024415604872),(1146,8523571262),(1147,968384433085423656),(1148,1753173),(1149,14942277077601376845828),(1156,100615582834820),(1158,119861063303365),(1163,117108257235078),(1165,508942496181854240),(1168,69827377725500),(1171,571992890495352870),(1179,572013781887410217),(1181,900803498021822473),(1183,117661972824128),(1184,745559),(1185,3320792278522472734724),(1189,100616321007668),(1192,1121500773102043188),(1193,10000318516),(1194,77077544414123640489361580),(1197,824242854582960260),(1198,7969952790685863157800),(1199,69827377856604),(1203,1153054008711504032),(1204,968391028141760564),(1211,508942494772543496),(1213,4169401049959085973529),(1216,62128917127200),(1217,4686036006802416959543),(1221,68727664648261),(1223,4132561614353581309996),(1226,990895282383364229),(1233,3800358077694784905233),(1243,628941248031092350388593606804),(1248,1139548159443697837),(1252,141304224686144),(1258,609131789255725604258800877700),(1271,999917329071923353),(1275,436884902009708561),(1276,121502545084448),(1277,62128917282889),(1278,97866468073524),(1284,328789163828887577),(1287,9445881489757880590388),(1296,136904298913985),(1298,1121520016971981000),(1299,972895730301067411),(1300,118209782145156),(1303,12953559214),(1305,7969961814378463568007),(1308,100615246479400),(1310,37936842579973),(1316,8523849838),(1317,77380661380305078804144288),(1320,4132561616001506328620),(1322,4990044759106894406187790411268144),(1323,972865490711134341),(1325,139099228020788),(1327,572025879065534511),(1336,9408924968811891458255),(1337,69827377897575),(1338,124807187562548),(1340,77380587521266241387331744),(1341,14905541237433698803765),(1352,9445881507352281227316),(1355,563012082338537545),(1359,1080943079768596521),(1362,16980287540),(1364,1148544910854865071),(1366,1121500773101920308),(1376,9298113876332685008950),(1385,508960089106317320),(1391,508942496047636512),(1392,4575283472122610548780),(1396,53332421550112),(1402,4575067281746565644332),(1408,27203967239144241109204998),(1409,40134926139417),(1411,12953329680),(1417,572019281995685929),(1423,279807697290302658488111005712),(1424,33852284393686771224117264),(1425,2576143337577404545406726624821264),(1437,68725651284027),(1438,563017030140862524),(1442,1148557009912258713),(1444,8523309111),(1445,8523358267),(1451,572024229395554336),(1452,572025876515348512),(1454,328785314934104084),(1455,22542136057863),(1460,12818833530),(1462,69826370846779),(1464,1837521980522930254),(1467,12282339380),(1470,7969961829224622252167),(1472,1139540462862188716),(1474,117110941868084),(1477,1153060609002537147),(1479,4990042282926429514364092131991689),(1481,1842018979590438937),(1485,117661972742198),(1486,117110941712436),(1490,463901001410486308),(1493,8191327264457543311495),(1494,8523395679932774555780),(1500,549493036447866899),(1511,75263528333258758529654836),(1512,140754200223897),(1513,53331213099025),(1515,7969961830873352577159),(1525,8191327264458147291289),(1537,9445872497404247769121),(1543,1035937871296913449),(1546,69827176570959),(1549,255041945181172799619350069264),(1551,11946467380),(1556,9335178538107838930996),(1558,68725987041312),(1564,990910129816936500),(1566,117110270623796),(1567,4094124087),(1570,9335137985368415305780),(1573,8523368657784918974599),(1574,835656),(1582,9076770979996205965462),(1587,123709555384467),(1588,69827377504311),(1589,549493036112338997),(1590,1139537157682937943),(1591,1013428677710028948),(1594,1121518367436087431),(1599,123709353959572),(1602,572025879736934462),(1603,68010194893611054184792209),(1607,571992890830938160),(1609,1013432526134952140),(1615,9076798003793396162695),(1617,1040449724912705683),(1619,139104395993140),(1624,135802303840308),(1635,77380661308242536896782496),(1636,959367336950964276),(1645,4685981958109330333737),(1646,38386715538020300621275180),(1648,100615582687284),(1653,123709689569481),(1654,3210111784389709971460),(1656,563017029805056045),(1658,8302034750497363517593),(1659,7969898751338826875013),(1665,571987392802971689),(1667,240186664857286160114023399449),(1668,118211795820692),(1688,40134926082068),(1690,33539064520742),(1693,66498779058360583853776966),(1700,10773132748769539981316),(1702,9372085469423033810968),(1711,37480869867659605177909324),(1712,563017029805154349),(1714,999917878961578119),(1718,6510190624),(1719,968380035038740532),(1720,1121515609998917656),(1722,2535603291679103700820683603165228),(1727,508967237542551600),(1728,436896997912944708),(1729,9445818439365111021713),(1734,67103352950413652806238343),(1736,3542193746401240399948),(1748,463901001410486280),(1749,463918595744276548),(1753,1728599),(1755,139652204838999),(1758,7969961814378463568008),(1761,69823149563942),(1765,4685936903971114770473),(1767,9372053975568166846516),(1768,56629010030633),(1769,328789163828871193),(1774,69827377856572),(1775,4686036006804967137335),(1784,69827176489039),(1788,1107989974220161063),(1791,360328106927792153),(1793,90712930852872),(1794,508942496182009897),(1804,1819524072808636460),(1809,463918595274367017),(1820,37936372719621),(1823,69827377619015),(1827,15101305038),(1841,26391030702085),(1845,292763115857453076),(1853,4612194978517299568672),(1854,140202699579596),(1857,15101304956),(1858,382836208453361669),(1865,391853304319385607),(1867,2662693),(1868,508966136890007593),(1874,1819489987813892140),(1878,14942425702990713929806),(1884,1646704),(1885,917576),(1886,10805780496),(1891,138544975421525),(1892,62128917061649),(1902,1842018978516606982),(1905,418877101442629640),(1913,4686035998008135811097),(1915,76473450434699700238286993),(1918,69826572509254),(1935,9076694401208206639236),(1938,37782363340203724858834988),(1942,508960090381033489),(1944,77380144799408472895103136),(1945,68727664812109),(1955,572019281995767863),(1957,563012081533165641),(1958,56628540252201),(1965,139101174472756),(1966,56630687752233),(1972,4685756755037546512428),(1974,123709353918617),(1976,1974392),(1983,3578997148809330630676),(1987,563012081197359145),(1988,689133216293068936),(1994,122608030015634),(1998,131945757810729),(2002,1130507972356915350),(2003,21104030014087648602418576122127507497),(2008,553996086185402441),(2014,1824004580007124998),(2015,1736791),(2016,8302034751048126169233),(2021,1892424),(2024,117106310848599),(2032,572025877454987272),(2037,544997682218082321),(2041,571992889958408224),(2045,69827377897551),(2054,4612194960923569856553),(2058,3800358072196287201305),(2065,4648863265240792793127),(2068,9076811514592278274198),(2070,120411020501140),(2071,4990042280205128768474832465764502),(2073,4686035973815725793318),(2075,2535578531971291479010751478612009),(2082,118209782268051),(2091,2039920),(2093,38388006895681550797955125),(2099,8855396532612066312278),(2100,139652339761278),(2105,126458200227942),(2111,1121528813467656345),(2113,1974344),(2119,135800693096500),(2122,572024230469304367),(2128,279253416419860484),(2131,14631419981),(2138,7933005263191407755399),(2141,972895731307413637),(2142,62128917282895),(2147,14295408692),(2154,4612235519709502054408),(2160,216195324518277127),(2164,139100167544884),(2167,21103766337807413642610294070893183017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x43e3802b0f7d 0x22e25887be8057 0x21402b80010022 0x447b801180b2) (w 0x3b4247405980ae 0x12ac01a895d0242 0x41403685830042 0x8602b80010022)) (q (w 0x18bc2c18b8f00ed 0x15c0008011020a 0x16401087be806b 0xd44788dbc80ef) (w 0x15c000801100ee 0x8404580590042 0x4602b800100b2 0x8625584b30085))) (q (q (w 0x429680ed2059 0x119462e806d0026 0x44f7862f020a 0x15e48b89b6806b) (w 0x11ea01ac03500e1 0xd1c0e387bb0506 0x162c0c98f9d0022 0xdc420683571152)) (q (w 0xe6422b815109ba 0x1e45be8bab216a 0x18bc03680130022 0x6fa02cc001020a) (w 0x1dfc4fb8d6d05ae 0x3af203bc0111fe6 0x54403b8085814a 0x31c0068081024a)))) (q (q (q (w 0x14b45a584cf09be 0x18bc0098beb18ba 0x1640368001020a 0x3ae202cc071006a) (w 0x494042877f1d92 0x41402c846d10d2 0x1eea02cc0710002 0x115c1b8835708f6)) (q (w 0xfe4006849f09ba 0x4c00080dd01d2 0x18bc02c80c900da 0xd40388001020a) (w 0x1b401a80430f6e 0x8bc21840358f7e 0xd40a640598022 0xd40108000806b))) (q (q (w 0x3fec066402180da 0x2484430830b1e4a 0x1efa01ac0590c72 0x1643af40218042) (w 0x1b202cc0111cd6 0x4b4000407180ea 0x321c1ff83ca80eb 0x1de00081630962)) (q (w 0x7840f183eb1701 0x49c6c68f950796 0x52403b80890016 0x2e289801d029e) (w 0x1b4318858b0d61 0x1f0477e87c2803b 0x328c1bc801d0986 0x14440068555144e))))) (q (q (q (q (w 0x42c03c8cf719d6 0x12c409290290026 0x4082806d02c6 0x7601080710c5e) (w 0xb3c00582d90f8d 0x49431790290022 0x40b184b1020a 0x1f1c3d880348017)) (q (w 0x4400580510f76 0x4140928075003a 0x1c400081630962 0x230c3e140358042) (w 0xc1c0c98feb1f4a 0x4411e83410396 0x88c702407580da 0x1f0c13e80c70266))) (q (q (w 0x1dc77b800d0606 0x1dfc157812300e6 0xd428987b900ea 0x18bc814801d0016) (w 0x1c4082812500a2 0x401081630962 0x2005c14d0022 0x142c3e1401d916a)) (q (w 0x29e435087b90efe 0x359428e83cb0f8e 0x12c4318812b00e6 0x74081812702c6) (w 0xcc0578059059e 0x1b40088e6b001a 0x32400080dd01d2 0x122c0be80210016)))) (q (q (q (w 0x42005c7b700da 0x763e087b51e9a 0x12cc1ad40218b02 0x8601080010016) (w 0xce010804300d9 0x18ac62e89b70089 0x12ac2328c4b122e 0x42558028806b)) (q (w 0x1b4009803480b3 0x312c02c8001003a 0x4255801d08ca 0x40a409440358a5e) (w 0x7431580450f7e 0xa401a80010956 0x12ac00e84651896 0xce01980298002))) (q (q (w 0x1f0a015c00b0056 0xcc3df800b013e 0xa43dd40338002 0x31ac22d8cdc8053) (w 0x1c0c362874307de 0x2234067831314f6 0x843dc8f4b009a 0xcc09b801d0ace)) (q (w 0x4468180291d0a 0x122c0be802b0c72 0x15a00ec7b500da 0x11944f78bd718ba) (w 0x10c082862f0956 0x1b400980010a5e 0x1efc00e80210016 0xf2c04a80b08053)))))) (q (q (q (q (q (w 0x41141cd825910d6 0x21b4513822100c2 0x4ac5198089001a 0x5bc258902914ae) (w 0x2c01080110052 0x400e81050c5e 0x1b47e887bc8017 0x31a43db401d8016)) (q (w 0xb6400b4021803a 0x74010816b0f6e 0x221c81b402188e2 0x3ccc18584eb0f02) (w 0x218452489211bba 0xb6400888590c72 0x8601087b48053 0x416a015c00b0f79))) (q (q (w 0xce4a084931c7e 0x5a01ac65d0001 0xcdc01580330176 0x1084590401788e2) (w 0x18c7318fe10776 0xfdc05b845f147a 0x1c243a18bb90c0e 0x340c135803b0e06)) (q (w 0x4409b82530c72 0x11c401a80010222 0x432019c02b066e 0x11c4088865d04a6) (w 0xcc0008011026e 0x292c46840338056 0x12ec0b786ad0f92 0x5c3df87c30002)))) (q (q (q (w 0xee00e80210066 0x18c4285850d0301 0x425d806d0022 0x432e87c90d36) (w 0x5c3df803b0066 0x1bf200bc01d0042 0x4248198cf109d6 0x4088807b02ea)) (q (w 0x8642c86390022 0x260200bc0170f69 0x18e460a8f330ba2 0xce02580010222) (w 0x1b8403286610e09 0x27ec4c084f302b6 0x109400880010222 0x3efc015403b8096))) (q (q (w 0x40b44864017802e 0xb6286802c8087 0x6f4022c8770055 0x3a4c676404d806a) (w 0x22dc06a80f506ae 0x10946bf8087042a 0x116408880ed006a 0x8fc00b82970052)) (q (w 0x1efc026900d00be 0xb64008802b0002 0x15f43c84029803a 0x8bc54f8789006e) (w 0xac41838341047a 0x23cc140803f03ce 0x34016860d0c36 0xdd448684831212))))) (q (q (q (q (w 0x3db42868c67205a 0xcdc00b80ed02c6 0x1b401580a70022 0xa425d801d05b2) (w 0xf2a01bc0010322 0x1a5c5258f3109fa 0x186c0fd88f2807f 0x120c484800d0c1a)) (q (w 0x3b425d837518ce 0x13628680011eda 0x40341838029002e 0xa6008801d006e) (w 0x8201bc69912cd 0x5c14b86391e66 0xe040dd40218056 0x109c03483b90afa))) (q (q (w 0x4400b80010222 0xdc3c340578056 0x22ec00b87c900ae 0xd401087c30002) (w 0xde3df801d0052 0x44410f80210f91 0x15e0228001002e 0x93c12c8db312a9)) (q (w 0xca4000802b0352 0x18541d14059802e 0x1ca455481b50202 0x16417b8a2f05ce) (w 0x211431483290ab6 0x11402b88511016 0x57c00b800b0042 0x7401b80350002)))) (q (q (q (w 0x40c887bf0052 0xd4285877e8017 0x8603680110c62 0xd400e80330075) (w 0x11640058021014a 0x2e01587bf0052 0xc1c53888611021 0x3b425d804d0086)) (q (w 0x8c407850d1eda 0xa400580170002 0x76036802b014e 0xb44058feb0f0d) (w 0x8c01a8043003a 0x5c00880ed1eda 0x400584bb00da 0xac22c87bb0052))) (q (q (w 0x1dac84780e48003 0x1194255876f030e 0x373a005c00112d2 0x13042f04011820a) (w 0x2a943e340178002 0x234c51c401d8002 0x7fc3db4021835e 0x8600080208047)) (q (w 0x2752014c0010cf5 0x3ec85d402b817e 0x1ac0ce8976805b 0x41768b8a8067) (w 0x3426b8c9e806b 0x25a484782910796 0x1dbc00584ab1872 0x40178001030e))))))) (q (q (q (q (q (q (w 0xde000825c8017 0xee18788610039 0x30444e40438f6e 0xde01b8042808b) (w 0x41c1dc805d1285 0xe043308dab1836 0x76c02587c1084a 0xb3c3de84710cba)) (q (w 0x160c00584c70f7e 0x1dbc0c38295003a 0x388c3bd40438002 0x428202bc17d009b) (w 0x2b4c39f80631d4a 0x139c69d40599b02 0x38e44a190bd06f6 0x3e1c74c859b00b2))) (q (q (w 0x1f0c11f84250096 0x197402b876f08e2 0x7401b804302fa 0x404b40578002) (w 0x1f2202bc05700b3 0x12ec4d1816d007e 0x31bc1e5877b086e 0x444c876f0976)) (q (w 0x1a5c1cf8808807f 0xfc40885250afa 0x12ec63783cb004e 0xfe00088990ede) (w 0x142c3bf886d1f81 0xf2c3e485250f86 0x22643b784bb18de 0x15c3df865d007e)))) (q (q (q (w 0x401b804302fa 0x2a4201bc7990f8a 0x7201fc0010d36 0x5f4051802514e6) (w 0x10e5ce8808804b 0xc3c1898bd3163d 0x109484a8c850b76 0x402140578c72)) (q (w 0x61c02b87e30b06 0x943df8001003a 0x2e72021c03703b6 0x1a1c0d940578002) (w 0x76c02181b900ae 0x401b8187004a 0x10e0c4888a804b 0x17600081571a0d))) (q (q (w 0x11c402e80570f6d 0x401b8025030e 0x401640258f7e 0xee01d817c805b) (w 0x432680571009 0x15e00081870076 0x9402b8593009d 0x3bc3e140258f8a)) (q (w 0x1f0c026801d2106 0xdc00e803b01de 0x7a4591403b804a 0x67480a8da9028e) (w 0x5543e0804d80d6 0xd82027cebb1606 0x6c4c58d491d2e 0x36a402680a91bfe))))) (q (q (q (q (w 0x18e4035819d202a 0x1934419401b8002 0x2c0c02787bf0036 0x4238801d1d76) (w 0x6e3e1857d02fa 0x48638d090f71 0x4779404d8f7a 0x1545a48708809f)) (q (w 0x3f842128f87009e 0xa4035863900a6 0x1343de801d0036 0x5f401b80250076) (w 0x36444c58ee28037 0xf4c4c58dfe8053 0x18e44af81f3131e 0x1ac7f080430052))) (q (q (w 0x250431c84711d76 0x3d746264029803a 0x21842128fa68087 0x142c08c90d50dd2) (w 0xa405e804300d6 0xec01286391282 0xa600e80370036 0x162c2be8f5d1031)) (q (w 0x388c0de404d8f86 0x13600d8025009a 0x10e00d80430049 0x250c273859b0571) (w 0xd5c00c84890466 0x2b4c2658f87000a 0x11c42978941084a 0x1ac1d5848b0222)))) (q (q (q (w 0x34c406480411c46 0x13402187bf0002 0xdc012803b0036 0xfc3bf4005803a) (w 0xa400287b70f92 0xec02680430a16 0x1e6a002c7c5004a 0x1e7a005c0210016)) (q (w 0x61c0798cc90b26 0x41c00a40198002 0x12c1c083b91b56 0x1fe43fb84250cc2) (w 0x1efc167858d0b06 0x1dbc2638cc9052a 0x40c3801d08e2 0x2c3de80190f32))) (q (q (w 0x18bc3b780108017 0x4c3da87990002 0x1ed2008c0050f7a 0x431c63f4013800a) (w 0x3ab41e740158002 0x30b41a180671c32 0x1dc416787e90106 0x218c40c818b0142)) (q (w 0x33243d98ce11212 0xc23880270322 0x1e64000801d04ea 0x187402240198016) (w 0x3ccc40484e709d6 0x292442c88771242 0x9c3b784710c72 0x6e0008863059e)))))) (q (q (q (q (q (w 0x18a43b880df12b5 0x33840c5801b0f92 0xc00e80271992 0x643cc800104ea) (w 0x14009800b0f7e 0x28e2005c1830022 0x206a008c001218e 0x29cc4194019a0ce)) (q (w 0x431c001801d1a12 0x29cc40c401b8002 0x4001801d0036 0x6c02480388037) (w 0x486390830032 0x6e000806e8033 0x640088b850f6e 0x6600580130002))) (q (q (w 0x7484180d90f85 0x400580130022 0x24845288ddc8043 0xa63f587c0804b) (w 0x5640d8015107d 0xa4c0b99023038d 0x2b7c09f82cf05a6 0x420c0148015047e)) (q (w 0xc05087e90042 0x14009801104ea 0x4863801d0032 0x40098b850f6e) (w 0x45c287b6800b 0x4c00880050036 0x32002c7c50016 0xe3c0178e7d18ea)))) (q (q (q (w 0x4e35986348017 0x163c3cc80010015 0x12005c005005a 0x162400240158296) (w 0x193c00580128033 0x5419b8621003a 0x1e62005c0050b12 0x4a463a800d071e)) (q (w 0xb42c7800b144a 0x142388d710f7a 0x1ee401987c28017 0x20640b8883c8027) (w 0x1fbc06287f4802b 0x15fc08880150026 0x432640138002 0x163c0fe80190026))) (q (q (w 0x2e00587bd000a 0x431c3db85611739 0x1400084a908ca 0x5651087b68027) (w 0x2e3de800b0025 0x12009c1fd0009 0x5441a2401b8b1e 0xa600d87b88043)) (q (w 0x1f04009800b1c46 0x2e3da80050afe 0x4e00280170f31 0xac0fe402d8016) (w 0x188c2388d710f7a 0x400282750582 0x12f40158814805f 0xce00082750c46))))) (q (q (q (q (w 0x23bc2348aad0019 0x30f48638b770ac2 0x400282750582 0x9d4311802a806f) (w 0xdc359402b8002 0x14bc00e864f119a 0xcdc00580050032 0x324701894a803b)) (q (w 0x12a441a823f1efe 0x6c019806b003a 0x1413a82c10032 0x4005802f0022) (w 0x765c288048037 0x9d416080110056 0x400d80050016 0xac254801c8057))) (q (q (w 0x4002800b0036 0x47018c3c8037 0xb403587c3047e 0x2c00c80110052) (w 0x64c0b981c88033 0xc9c5e782a91296 0xa4009806b0f6e 0x188c00d848b0032)) (q (w 0x440028275002e 0x1eda008c0010016 0x12e43df40138032 0x1400580110026) (w 0x21f47d88d5e800b 0x2e21287cd0b76 0x40c38a5b0f8d 0x2b044c180e68023)))) (q (q (q (w 0x2142009c64f1242 0x4c061803913f6 0x1445e8295059e 0x211a009c0010c9e) (w 0x1fec42a884d1bbe 0x61c00885830026 0x4e000858d0b26 0x4c00280070f89)) (q (w 0x209a003c7990b1a 0x43ba009c82f126e 0x121c52f8d611be2 0x13c40be8b3b0c72) (w 0x142f387c70026 0x4c63481a48027 0x24dc3e040138f8e 0x242be8012802f))) (q (q (w 0x452d4013800a 0x40c7c487968033 0x233c134800d124e 0x14400088bd21d2) (w 0x6745d281c9047a 0x63c2be87c10012 0x14009801902e6 0x1c3e287b50002)) (q (w 0x5a009c7990f7a 0x5e003817d0b02 0xe200dcc690f8d 0x6c4178851152e) (w 0x6e00280090f8e 0x295200ec0050f75 0x18ac1ac8d350326 0x1f045708af50ab6)))))))) (q (q (q (q (q (q (q (w 0x38143e68e9905fe 0x109402d800b047e 0xc3c47a87b90f86 0x30fc57a400b8002) (w 0x193c212805b05fe 0x193c00540298002 0x4c00b801b003a 0xa4702400b800e)) (q (w 0x2e005817c8053 0x74441a830f0051 0x5c00d800b039e 0x1ed40098005000e) (w 0x1e3cc80590f8a 0x1f1c49b857d18d9 0x122c0028b9b18d2 0x14004858d1b6e))) (q (q (w 0x31a45cd400b800e 0x36dc24580050022 0x2bd2008c0050012 0x323c5a4842505fe) (w 0x370c0ca858103a2 0x85c7a3823f18da 0x14634830f0f8e 0x1fc2009c0010916)) (q (w 0x4c6db401788b2 0x1c0058011002e 0x3a005c0050012 0x2c3cd87af18d2) (w 0x1f1400380050012 0x122c013893e8017 0x1c3cc8001000a 0x11bc41740078016)))) (q (q (q (w 0x2e00b84590012 0x2c3da87e302f9 0x231a005c005000e 0x139c76387771392) (w 0x3e000800b003a 0x2cf40f98f690ce5 0x3c00e87c70c72 0x2c3db40118002)) (q (w 0x176485383c28027 0x104c08a85f91dba 0x2ba429c8b5f16ae 0x5445b48350802f) (w 0x1a8c20286371eb6 0x18dc32280170002 0x62c01a840503ca 0x4c62282510d46))) (q (q (w 0x163400780110b4a 0x40028007003a 0x46002812e801f 0x1f1a007c7b5001e) (w 0x7476380011de6 0x1400487c9000e 0xef41d4811a8027 0x1334028807d007a)) (q (w 0x6b42c1859303aa 0x61c00281110a5e 0x79412589530002 0x9e413b89c1002f) (w 0x32c406486150c36 0x1ddc3db8295051a 0x40c3845909ce 0xd5c32380168037))))) (q (q (q (q (w 0x186c13c827708fa 0xa346588a750192 0x6c3db8f5b052a 0x5e000818708b2) (w 0x3f2a00dcb9316e1 0x11d408b40299606 0x16043dc806b1bfe 0x2c4c3e080290a62)) (q (w 0x2c4c62640298f86 0x2c00e8013002e 0xa43e189fb000e 0x2c0078013002e) (w 0x243e48007003a 0x1e3e287b5000a 0x1a005c7c30b12 0x246c0fe400f8b1e))) (q (q (w 0x4e003800b061e 0x1ebc21289f900fd 0x1f2200bc58f0f3e 0x1ef40098017168a) (w 0x7400387c708b2 0x39ec3dc40138016 0x740058013001e 0x14bc07580e28027)) (q (w 0x7f400340178002 0x1c00b88f88053 0x4c023801d0026 0x52c00340138a5e) (w 0x59450740138026 0x4c3da40178002 0xa40b887b88027 0x6a007c013001e)))) (q (q (q (w 0x2db4464401b8122 0xae27484ef19ba 0x4741be82390a66 0x2004212897b0692) (w 0x300c00d402d8b76 0x427382f30d3e 0xdf411c802a8037 0x10944bd8349023a)) (q (w 0x6e2dd801b103e 0x474116815906a9 0x6c7968b070f72 0x742c7802d05e6) (w 0x15fc3e08a730002 0x34c3788d488037 0x25ec1c28d311f7a 0xae000806b033a))) (q (q (w 0x19ac30a855f0519 0x13c444d87c71852 0xb600082f309ce 0x1a5400b8f2d0f11) (w 0x1edc016802b1042 0x1f0400d858f003a 0x2c003857f0052 0x1e3da800f0026)) (q (w 0x5fa005c00104e9 0x44a8400f8002 0x5e00089fc8027 0x307a00dc00115e9) (w 0x465340298002 0xb60008ce08057 0x23b2017c0011a99 0x437a40338002)))))) (q (q (q (q (q (w 0xde0008f68806b 0xa01cc00109b1 0x420540038002 0xf600088bc8077) (w 0x61a01fc00105e5 0x401340418002 0x10e00080f8804f 0x74a022c0010141)) (q (w 0x414840478002 0x12e00088d48093 0x35ba026c0011471 0x40d7404f8002) (w 0x156000854c80a3 0x1ea2000c0010435 0x1f1c020858d0032 0x9c3db89370033))) (q (q (w 0x26c49b879c80af 0x6400380570f4a 0x16a40be88548033 0x1f1c22c87bd0b12) (w 0x213202bc019003a 0x7043d48851098a 0x116400c8057107e 0x1efa00cc01d000e)) (q (w 0x24dc00f4057800e 0x16e83f87c500b2 0x171c49388830d49 0x18e418784870b92) (w 0x6740049069127e 0x16c00280271ee2 0x6600c858d00ae 0x220c30282711ae9)))) (q (q (q (w 0xc3c4938a5f1c7e 0x16e31c819d1b96 0xd4449d822d0395 0x1ab40b4803f1b06) (w 0x1f0c00c879880bb 0x324c5d640198ef6 0xf4258899507fe 0x643e1403d990e)) (q (w 0xc4c01b80248033 0xae01587c6804b 0x1eec2be805b0f81 0x15c2c6802b000a) (w 0x7e2c487c5003e 0x163449b857d20e5 0x7c002800920d2 0x388c2be88468013))) (q (q (w 0x1ef2015c837103a 0xac2bf8037981e 0x7c004858d0b16 0x7e7f08b008013) (w 0x15c011c0230f8d 0xa8202dc0090057 0x36a40a381e9004a 0x960ce806b202a)) (q (w 0x20046e8830700b9 0x2402b819d004a 0x642c681110b16 0x66c00f402580b6) (w 0xec02e84f509da 0xc1c40c806b0222 0x1f642be8861062a 0x162c02d8025003a))))) (q (q (q (q (w 0x6402b80090b1a 0x16243e2848b02fa 0x6600285768013 0x263da87c30012) (w 0x7340ca81ef0035 0x3d1c004401b8396 0x29cc004401f8056 0x160c00fc7c1003e)) (q (w 0x2466d87c0804b 0x8e02b8023004a 0xb3c2588e830079 0x3fac0b6877f1c0a) (w 0x2418780570046 0x8c7e58799004a 0xf6011857f0f8a 0x3f2c0358b4b0035))) (q (q (w 0x2411f830f1c0a 0xac0128023007a 0x1b9c0ae80308037 0x8e411987068047) (w 0x1b8c0ae81188057 0x65438381770d7e 0xac6e98a090336 0x6a011c02300d6)) (q (w 0x3f2c00f403198d2 0x181c14c81ca807b 0x1b8437387470056 0x14c01d815d09a2) (w 0xc4c3a883130c72 0x14c86a8fe110c2 0x1e84285806b1606 0x1c0028803004e)))) (q (q (q (w 0x6c31880310c72 0x2400f8567004a 0x1643cc401f807a 0x1ac3a48022804f) (w 0x142c01388610626 0x1c318803d003e 0xc4004801b004a 0x15c01880150f8a)) (q (w 0x1f1400880078032 0x1f2200cc1fd002b 0x846634007800e 0x1a4c257823f1c8e) (w 0x163c2b983070166 0x6400a8057000e 0x374440440098012 0x163c2b983070012))) (q (q (w 0x6402b8a21000e 0x163c01b80150afe 0x1ed400a857f0032 0x1340648114800f) (w 0x32004c007008a 0x1c020802d0092 0x3600380510f32 0x12c31780550f6d)) (q (w 0x240064015800e 0x54004c01d11f2 0x1401f893e801b 0x3400480070096) (w 0x5c5148038800b 0x26003862f0016 0x1f1c3cc8033000d 0x512006c0070086))))))) (q (q (q (q (w 0x23ec5ae845d09ea 0x33d200acfbd0d8a 0x18bc005802d1e3e 0x47c0004017800e) (w 0x63cc80070c5e 0x218200ac0150009 0x1c1c00a90e10672 0x1c0c377800f0e5e)) (q (w 0x1fa431c80cd01b6 0x740008ff316b2 0x660028007008a 0x6411f90e10029) (w 0x1c1c377872f001e 0x2d647f980db0e06 0x7402280010fd2 0x340088005000e))) (q (q (w 0x3682b80018f8a 0x11c00b8541205d 0xc005802d1212 0xba007c0070c5e) (w 0x40038035052e 0x2d45e886b301ae 0x23c00983070f32 0xc00685e7066e)) (q (w 0x1efa001c0070002 0x163c0028003013a 0xcdc00080090192 0xc1c6fc8a088007) (w 0x3c3cc87b9068a 0x8fc00184af1196 0x42c780bf001a 0x114002800b0c5e)))) (q (w 0x72000c7bd000e 0x1edc000800388b2 0x4014804e8003 0xc003800b0f7a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h14 h15 h28 h44 h47 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4067,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨Z182,Z1288,(R Z2164 u122 122),Z3259⟩,⟨Z546,(R u78 Z1545 78),(R u78 Z2359 78),Z3519⟩,⟨Z920,Z1773,(R u116 (R u114 Z2676 114) 116),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2024,(R u121 Z3028 121)⟩,⟨Z336,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2221,Z3304⟩,⟨Z609,(R Z1579 u15 15),Z2413,Z3608⟩,⟨Z954,Z1811,(R (R Z2776 u50 50) u53 53),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,Z2050,(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2265,Z3322⟩,⟨(R u78 Z709 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2471,Z3665⟩,⟨Z990,(R u37 Z1873 37),Z2814,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z156,Z1226,(R u57 Z2080 57),Z3204⟩,⟨Z489,(R Z1524 u14 14),(R u101 Z2320 101),Z3470⟩,⟨(R u78 Z815 78),(R (R Z1737 u33 33) u50 50),(R u116 (R u114 Z2583 114) 116),Z3774⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),Z2852,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨Z190,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2169 u122 122),Z3263⟩,⟨Z558,Z1554,Z2366,Z3525⟩,⟨Z926,Z1784,(R u116 (R u114 Z2684 114) 116),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2030,(R u121 Z3038 121)⟩,⟨Z373,(R Z1389 u92 92),Z2252,Z3308⟩,⟨(R Z615 u92 92),Z1586,Z2425,Z3613⟩,⟨(R Z962 u17 17),(R Z1817 u97 97),Z2793,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1206,Z2054,(R u121 Z3143 121)⟩,⟨Z459,(R u85 Z1490 85),Z2273,Z3328⟩,⟨(R u78 Z720 78),Z1642,Z2478,Z3689⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2824,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z160,Z1235,(R u121 Z2100 121),(R Z3209 u122 122)⟩,⟨(R u78 Z496 78),Z1530,Z2330,Z3475⟩,⟨(R u78 Z819 78),(R u114 Z1752 114),Z2613,Z3817⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2862,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),Z2009,(R u121 Z2939 121)⟩,⟨(R u78 Z287 78),(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3294⟩,⟨Z565,Z1562,(R u78 Z2370 78),Z3548⟩,⟨(R Z930 u81 81),(R Z1791 u33 33),(R u116 (R u114 Z2688 114) 116),Z3911⟩⟩,⟨⟨⟨Z87,Z4124,Z87,Z87⟩,Z1188,Z2042,Z3052⟩,⟨Z403,Z1393,Z2256,Z3312⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1600 u79 79),Z2450,Z3639⟩,⟨Z971,Z1825,(R u114 Z2797 114),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,Z1217,Z2060,Z3168⟩,⟨Z473,Z1501,(R u37 Z2281 37),Z3417⟩,⟨Z777,Z1656,Z2485,Z3742⟩,⟨(R u116 Z1025 116),(R u37 Z1907 37),(R Z2832 u53 53),Z4022⟩⟩,⟨⟨Z164,(R u57 Z1248 57),Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z500,Z1537,Z2341,Z3495⟩,⟨Z823,Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),(R (R Z2882 u52 52) u184 184),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2019,(R u121 Z2943 121)⟩,⟨(R u78 Z293 78),Z1352,Z2217,Z3299⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1575,(R u78 Z2374 78),Z3602⟩,⟨Z943,Z1800,Z2753,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,Z2046,(R u57 Z3106 57)⟩,⟨(R (R Z429 u11 11) u137 137),(R u21 Z1456 21),Z2261,Z3317⟩,⟨(R (R Z670 u69 69) u79 79),Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1222,(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u14 14),Z1513,(R u101 Z2310 101),Z3446⟩,⟨Z797,Z1723,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3756⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),Z2842,Z4027⟩⟩,⟨⟨Z176,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3251⟩,⟨(R u78 Z504 78),Z1541,(R Z2353 u14 14),Z3501⟩,⟨Z897,Z1765,Z2639,Z3866⟩,⟨(R u85 Z1106 85),(R u37 Z1974 37),Z2909,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨Z184,Z1305,(R Z2166 u122 122),Z3260⟩,⟨Z547,(R u78 Z1546 78),Z2361,Z3521⟩,⟨(R u114 Z922 114),Z1774,(R u116 (R u114 Z2677 114) 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2025,(R u121 Z3029 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1381,Z2222,Z3305⟩,⟨(R Z612 u92 92),Z1580,Z2414,Z3610⟩,⟨Z956,(R Z1813 u97 97),(R (R Z2778 u50 50) u53 53),Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,Z2051,(R u121 Z3132 121)⟩,⟨(R u65 Z449 65),(R u85 Z1482 85),Z2267,Z3323⟩,⟨(R u78 Z714 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2473,Z3666⟩,⟨Z992,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z157,Z1228,(R Z2086 u33 33),(R Z3205 u122 122)⟩,⟨(R u78 Z491 78),(R Z1525 u14 14),(R u101 Z2322 101),Z3471⟩,⟨(R u78 Z816 78),Z1749,(R u114 Z2586 114),Z3810⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),(R Z2855 u117 117),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨Z191,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,Z3291⟩,⟨(R Z559 u79 79),Z1557,Z2367,Z3545⟩,⟨(R u114 Z927 114),Z1785,(R u116 (R u114 Z2685 114) 116),Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4121,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2031,(R u121 Z3039 121)⟩,⟨Z395,(R Z1390 u92 92),Z2253,Z3309⟩,⟨(R Z616 u92 92),Z1588,(R Z2430 u79 79),Z3632⟩,⟨Z967,Z1818,Z2794,Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,Z2055,(R u121 Z3144 121)⟩,⟨Z462,(R u85 Z1493 85),Z2274,Z3351⟩,⟨(R u78 Z721 78),(R Z1653 u92 92),Z2482,Z3690⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2826,Z4017⟩⟩,⟨⟨Z161,(R u57 Z1239 57),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨(R u78 Z497 78),(R u78 Z1532 78),Z2332,Z3488⟩,⟨Z820,Z1753,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),Z2863,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1143 21),Z2011,(R u121 Z2940 121)⟩,⟨(R u78 Z288 78),(R Z1339 u122 122),(R (R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59) u171 171),Z3296⟩,⟨Z576,Z1566,(R u78 Z2371 78),Z3551⟩,⟨Z936,Z1796,(R u116 (R u114 Z2689 114) 116),Z3914⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z1189,Z2043,(R u116 Z3095 116)⟩,⟨Z404,(R u21 Z1449 21),Z2258,Z3314⟩,⟨(R u78 Z650 78),(R Z1603 u79 79),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3641⟩,⟨Z979,Z1831,(R u114 Z2798 114),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z147,Z4165,Z147,Z147⟩,Z1218,Z2062,Z3178⟩,⟨Z474,Z1504,(R u37 Z2285 37),Z3418⟩,⟨Z794,(R Z1657 u92 92),Z2486,Z3746⟩,⟨Z1027,(R u37 Z1908 37),Z2837,Z4023⟩⟩,⟨⟨Z172,(R u57 Z1251 57),Z2122,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z501,(R u78 Z1538 78),Z2343,Z3496⟩,⟨Z883,(R u114 Z1757 114),(R u116 Z2626 116),Z3824⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4110,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z2020,(R u121 Z2944 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2218,Z3300⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1576 u15 15),(R u78 Z2375 78),Z3603⟩,⟨Z944,Z1808,Z2767,Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,Z2047,(R u57 Z3111 57)⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),Z2262,Z3318⟩,⟨(R u78 Z698 78),Z1609,Z2465,Z3651⟩,⟨(R Z983 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2811,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1223,(R u57 Z2070 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z484 u14 14),Z1515,(R u101 Z2311 101),Z3447⟩,⟨(R (R Z798 u14 14) u15 15),Z1725,(R u121 (R u114 Z2516 114) 121),Z3765⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),Z2849,Z4030⟩⟩,⟨⟨Z178,(R u121 Z1274 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3252⟩,⟨Z505,(R u78 Z1542 78),(R Z2354 u14 14),Z3505⟩,⟨Z900,Z1770,Z2646,Z3868⟩,⟨(R u85 Z1107 85),(R (R Z1983 u47 47) u167 167),(R u57 Z2923 57),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4069,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1128,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z185,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3261⟩,⟨Z548,Z1548,(R u78 Z2362 78),Z3522⟩,⟨Z923,Z1775,(R u116 Z2679 116),Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2028,(R u121 Z3036 121)⟩,⟨Z353,Z1384,Z2250,Z3306⟩,⟨Z613,Z1583,Z2416,Z3611⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R u114 Z2790 114),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1203,Z2052,(R u121 Z3137 121)⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),Z2268,Z3325⟩,⟨(R u78 Z718 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2474,Z3668⟩,⟨Z1001,(R u101 Z1889 101),Z2816,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1230,(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨(R u78 Z492 78),Z1527,Z2325,Z3472⟩,⟨(R u78 Z817 78),(R u114 Z1750 114),(R (R u114 Z2592 114) u122 122),Z3811⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),(R Z2856 u117 117),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4076,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨(R u78 Z284 78),(R (R Z1336 u92 92) u122 122),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3292⟩,⟨(R Z560 u79 79),Z1558,(R u78 Z2368 78),Z3546⟩,⟨(R u114 Z928 114),(R Z1787 u33 33),(R u116 (R u114 Z2686 114) 116),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2033,(R u121 Z3040 121)⟩,⟨Z400,(R Z1391 u92 92),Z2254,Z3310⟩,⟨(R Z617 u92 92),Z1592,(R Z2432 u79 79),Z3633⟩,⟨Z968,Z1819,Z2795,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2057,(R Z3155 u117 117)⟩,⟨Z463,Z1496,Z2275,Z3352⟩,⟨(R u78 Z722 78),(R Z1654 u92 92),Z2483,Z3694⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1905,(R Z2829 u53 53),Z4018⟩⟩,⟨⟨Z162,(R u57 Z1242 57),(R u121 Z2106 121),Z3211⟩,⟨(R u78 Z498 78),Z1533,Z2335,Z3489⟩,⟨Z821,(R u114 Z1754 114),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨(R u21 Z1080 21),Z1957,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),Z2016,(R u121 Z2941 121)⟩,⟨Z289,(R (R Z1340 u92 92) u122 122),Z2203,Z3297⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1571,Z2372,Z3598⟩,⟨Z941,Z1798,(R u116 Z2692 116),Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,Z2044,(R (R Z3101 u92 92) u122 122)⟩,⟨Z405,(R u21 Z1452 21),Z2259,Z3315⟩,⟨(R u78 Z651 78),(R Z1605 u79 79),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3642⟩,⟨Z980,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2799,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z148,Z4166,Z148,Z148⟩,Z1219,Z2063,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z475,Z1507,(R (R Z2299 u47 47) u173 173),Z3420⟩,⟨Z795,(R Z1658 u92 92),Z2487,Z3747⟩,⟨(R Z1036 u92 92),(R u37 Z1910 37),Z2840,Z4024⟩⟩,⟨⟨Z173,(R u121 Z1265 121),Z2135,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R u78 Z502 78),Z1539,Z2346,Z3498⟩,⟨Z894,(R u114 Z1758 114),(R u116 Z2627 116),Z3825⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4111,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨Z332,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2219,Z3302⟩,⟨Z600,(R Z1577 u15 15),Z2409,Z3604⟩,⟨Z945,Z1809,Z2768,Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,Z2048,(R u57 Z3112 57)⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),Z2263,Z3319⟩,⟨(R u78 Z700 78),Z1614,Z2467,Z3661⟩,⟨(R Z985 u81 81),(R u116 Z1854 116),Z2812,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z154,Z1224,(R u57 Z2074 57),Z3188⟩,⟨(R u78 Z486 78),Z1518,(R u101 Z2313 101),Z3449⟩,⟨(R (R Z801 u14 14) u15 15),Z1727,(R u116 (R u114 Z2579 114) 116),Z3767⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),Z2850,Z4032⟩⟩,⟨⟨Z179,(R u121 Z1277 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3257⟩,⟨Z541,(R u78 Z1543 78),Z2356,Z3506⟩,⟨(R (R Z906 u17 17) u50 50),Z1771,(R u116 (R u114 Z2674 114) 116),Z3895⟩,⟨(R u85 Z1108 85),(R u101 Z1985 101),(R u57 Z2924 57),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z187,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3262⟩,⟨Z554,Z1553,(R u78 Z2365 78),Z3524⟩,⟨(R u114 Z924 114),Z1782,(R u116 Z2683 116),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4117,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2029,(R u121 Z3037 121)⟩,⟨Z371,(R Z1388 u92 92),Z2251,Z3307⟩,⟨(R Z614 u92 92),Z1584,Z2420,Z3612⟩,⟨(R Z959 u17 17),(R Z1815 u97 97),(R u114 Z2792 114),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1205,Z2053,(R u121 Z3138 121)⟩,⟨Z455,(R u85 Z1488 85),Z2270,Z3327⟩,⟨(R u78 Z719 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2475,Z3670⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2823,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1231,(R u121 Z2096 121),(R Z3207 u122 122)⟩,⟨Z495,(R u78 Z1529 78),Z2329,Z3473⟩,⟨(R u78 Z818 78),Z1751,Z2594,Z3816⟩,⟨Z1076,(R u101 Z1938 101),Z2859,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨Z285,(R (R Z1337 u92 92) u122 122),(R (R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59) u171 171),Z3293⟩,⟨(R Z564 u79 79),Z1560,Z2369,Z3547⟩,⟨(R u114 Z929 114),(R Z1788 u33 33),(R u116 (R u114 Z2687 114) 116),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,Z2035,(R u121 Z3041 121)⟩,⟨Z401,(R Z1392 u92 92),Z2255,Z3311⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1597,Z2435,Z3635⟩,⟨Z970,Z1822,(R u114 Z2796 114),Z3939⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,Z1216,Z2058,Z3158⟩,⟨Z469,Z1500,Z2276,Z3412⟩,⟨(R u78 Z723 78),(R Z1655 u92 92),Z2484,Z3697⟩,⟨(R u116 Z1022 116),(R u37 Z1906 37),(R Z2830 u53 53),Z4019⟩⟩,⟨⟨Z163,(R u57 Z1245 57),(R u121 Z2109 121),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z499,(R u78 Z1536 78),Z2340,Z3491⟩,⟨Z822,(R u114 Z1755 114),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨(R u21 Z1081 21),Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1154 u151 151),Z2017,(R u121 Z2942 121)⟩,⟨(R u78 Z291 78),Z1341,Z2205,Z3298⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R Z1574 u15 15),(R u78 Z2373 78),Z3601⟩,⟨Z942,Z1799,(R u116 Z2698 116),Z3917⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,Z2045,Z3105⟩,⟨(R u1 Z415 1),(R u21 Z1455 21),Z2260,Z3316⟩,⟨(R u78 Z654 78),Z1606,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3644⟩,⟨Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2803 u117 117),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z149,Z4167,Z149,Z149⟩,Z1220,Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z479,Z1511,(R u101 Z2304 101),Z3445⟩,⟨Z796,Z1712,Z2488,Z3749⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z2841,Z4025⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u78 Z503 78),(R u78 Z1540 78),(R Z2351 u14 14),Z3500⟩,⟨Z895,(R Z1760 u97 97),(R u116 Z2630 116),Z3854⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R u116 Z2890 116),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2023,(R u121 Z3026 121)⟩,⟨Z333,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2220,Z3303⟩,⟨Z606,(R Z1578 u15 15),Z2411,Z3606⟩,⟨Z946,Z1810,Z2769,Z3928⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,Z2049,(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2264,Z3321⟩,⟨(R u78 Z702 78),Z1620,Z2468,Z3663⟩,⟨Z989,Z1866,Z2813,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z155,Z1225,(R u57 Z2076 57),Z3192⟩,⟨Z488,(R Z1521 u14 14),(R u101 Z2317 101),Z3469⟩,⟨(R u78 Z814 78),(R (R Z1735 u33 33) u50 50),(R u116 (R u114 Z2580 114) 116),Z3769⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2851,Z4033⟩⟩,⟨⟨Z181,(R Z1282 u81 81),Z2150,Z3258⟩,⟨Z542,Z1544,Z2358,Z3517⟩,⟨(R (R Z908 u17 17) u50 50),Z1772,(R u116 (R u114 Z2675 114) 116),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1109 85),(R u101 Z1986 101),(R u57 Z2925 57),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

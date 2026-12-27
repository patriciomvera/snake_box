import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2600761 : Store4 := (node (node (node (node (node (lf 57349) (lf 34088551759894) (lf 123710025195735) (lf 117657945423896)) (node (lf 1216014783430647814) (lf 141300197728433) (lf 62129856897103) (lf 136353669906516)) (node (lf 32987496529932) (lf 15906513101) (lf 69827176415294) (lf 32987496529932)) (node (lf 11879686309) (lf 1761367) (lf 3211583) (lf 11879686309))) (node (node (lf 13221568645) (lf 8389107771) (lf 53332488618016) (lf 1966192)) (node (lf 10134659219) (lf 14295834821) (lf 62129856716849) (lf 139653412798566)) (node (lf 1351717) (lf 14027448519) (lf 9482770506747171700928) (lf 1351717)) (node (lf 16040468655) (lf 123709622493337) (lf 3244363) (lf 16040468655))) (node (node (lf 13355901063) (lf 139101174472877) (lf 56631493189671) (lf 126455917625396)) (node (lf 30238247673863) (lf 12027736550504854511622) (lf 2040023) (lf 30238247673863)) (node (lf 56627600613383) (lf 62127843385361) (lf 3211535) (lf 56627600613383)) (node (lf 91882494649641645491191824) (lf 6510321755) (lf 3342701) (lf 91882494649641645491191824))) (node (node (lf 79791760605864921497911300) (lf 106115691405495) (lf 2039977) (lf 123158187999296)) (node (lf 1677901832) (lf 14564335817) (lf 68727664902236) (lf 1677901832)) (node (lf 11342749833) (lf 8855446076609906966672) (lf 3227943) (lf 11342749833)) (node (lf 1482805) (lf 139103053766869) (lf 105562780467216) (lf 1482805)))) (node (node (node (lf 1106053) (lf 8254890043) (lf 140202833862863) (lf 136349643374616)) (node (lf 26940249612297) (lf 1153027620231151776) (lf 69826438291535) (lf 126458199326806)) (node (lf 6509830169) (lf 15906480269) (lf 141304359002337) (lf 6509830169)) (node (lf 1433647) (lf 51682885648406) (lf 3350935) (lf 1433647))) (node (node (lf 13221798021) (lf 4362575917) (lf 8302034753247350751392) (lf 100066832859176)) (node (lf 99516071190675) (lf 13758931077) (lf 62129789599792) (lf 99516071190675)) (node (lf 1315079681447600132) (lf 16040845519) (lf 3195139) (lf 1315079681447600132)) (node (lf 35737416622121) (lf 1794139) (lf 3178833) (lf 35737416622121))) (node (node (lf 22541666164743) (lf 35738356244535) (lf 56631426072614) (lf 105565330604086)) (node (lf 47832446984199) (lf 118211393151111) (lf 2089143) (lf 47832446984199)) (node (lf 10847144907794660253702) (lf 101553901350691461298487312) (lf 3277079) (lf 10847144907794660253702)) (node (lf 106114751766697) (lf 53332555767885) (lf 3309935) (lf 106114751766697))) (node (node (lf 110511187370119) (lf 140200686117039) (lf 1941613) (lf 139650862661696)) (node (lf 119307280490633) (lf 181425459019852) (lf 139104127525053) (lf 119307280490633)) (node (lf 483375) (lf 6107619411) (lf 3162411) (lf 483375)) (node (lf 4026966052) (lf 139103053717709) (lf 123154966773776) (lf 4026966052)))) (node (node (node (lf 872488965) (lf 12819341499) (lf 1843297) (lf 1474612)) (node (lf 7674638256168252850316) (lf 1613893) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 35736342700049) (lf 7449747535) (lf 141304358772929) (lf 35736342700049)) (node (lf 4228243495) (lf 123709622509781) (lf 3342661) (lf 4228243495))) (node (node (lf 2617319431) (lf 68723570810925) (lf 9445746396616225063072) (lf 123156577386536)) (node (lf 117108257235077) (lf 56630151028807) (lf 1007699) (lf 117108257235077)) (node (lf 12148121765) (lf 62128917192783) (lf 3260675) (lf 12148121765)) (node (lf 62125695672361) (lf 8255168603) (lf 3293535) (lf 62125695672361))) (node (node (lf 22541666164741) (lf 69823350956079) (lf 1892553) (lf 123157516910646)) (node (lf 100615582834835) (lf 40136939708425) (lf 2039929) (lf 100615582834835)) (node (lf 100616656707719) (lf 123709085573265) (lf 3211553) (lf 100616656707719)) (node (lf 132504104607913) (lf 6510321741) (lf 3187075) (lf 132504104607913))) (node (node (lf 92919001391241) (lf 35738356260897) (lf 1639371844329504812) (lf 126457259802696)) (node (lf 972865490711134344) (lf 14631420108) (lf 139104060407996) (lf 972865490711134344)) (node (lf 12483674284) (lf 6174711890) (lf 3309867) (lf 12483674284)) (node (lf 103366241058964) (lf 69825498701915) (lf 139647641436176) (lf 103366241058964)))) (node (node (node (lf 4630814725) (lf 4362575931) (lf 53332555735073) (lf 1736788)) (node (lf 1812127763) (lf 46734412128261) (lf 140203773255855) (lf 139653010145376)) (node (lf 106113677861009) (lf 7449862223) (lf 141304224555201) (lf 106113677861009)) (node (lf 7449600047) (lf 123709622509721) (lf 3293511) (lf 7449600047))) (node (node (lf 4765048839) (lf 139101174472891) (lf 1613989) (lf 100067638165556)) (node (lf 954846693886673028) (lf 56630687948871) (lf 679987) (lf 954846693886673028)) (node (lf 25841275035655) (lf 62127843418185) (lf 3350935) (lf 25841275035655)) (node (lf 62126769446953) (lf 122060556427418) (lf 3309923) (lf 62126769446953))) (node (node (lf 40133852274697) (lf 11732696719620923932726) (lf 2040049) (lf 139650191573046)) (node (lf 819738705199775878) (lf 40136872591368) (lf 8523833435) (lf 819738705199775878)) (node (lf 26391030841380) (lf 132506252353737) (lf 3309861) (lf 26391030841380)) (node (lf 3557187603) (lf 8389369941) (lf 83572547584016) (lf 3557187603))) (node (node (lf 7379454313395251101828) (lf 35738289143840) (lf 16980484269) (lf 139651399532616)) (node (lf 14631256219) (lf 6241755205) (lf 69827243532351) (lf 14631256219)) (node (lf 4094009381) (lf 120960776315028) (lf 3309873) (lf 4094009381)) (node (lf 34638307581975) (lf 69825364451415) (lf 100065759117336) (lf 34638307581975))))) (node (node (node (node (lf 155653) (lf 104465886920854) (lf 140202833862875) (lf 123155503644696)) (node (lf 96216999387271) (lf 141300197728417) (lf 62129856897071) (lf 138552693194836)) (node (lf 1318945) (lf 14027432077) (lf 69826371108926) (lf 1318945)) (node (lf 15906250925) (lf 52232641470487) (lf 3277119) (lf 15906250925))) (node (node (lf 13221601413) (lf 35738221977645) (lf 123709890961569) (lf 2031736)) (node (lf 10403094675) (lf 117111478853765) (lf 62129722499121) (lf 138554572243056)) (node (lf 29140078370853) (lf 14966989007) (lf 9482770504547611443392) (lf 29140078370853)) (node (lf 12819226791) (lf 119311307448473) (lf 3260747) (lf 12819226791))) (node (node (lf 13356032135) (lf 139100905971885) (lf 61029808136231) (lf 131953475846196)) (node (lf 47830433718279) (lf 118211393167559) (lf 2039991) (lf 47830433718279)) (node (lf 56628540203047) (lf 62128917192721) (lf 3162391) (lf 56628540203047)) (node (lf 106114751783081) (lf 68725718605909) (lf 3162479) (lf 106114751783081))) (node (node (lf 84122371432583) (lf 140200686117051) (lf 1646761) (lf 126456722931776)) (node (lf 17593863946248) (lf 7969930299079227113608) (lf 68727664902204) (lf 17593863946248)) (node (lf 792726454291169416) (lf 5839167571) (lf 3260711) (lf 792726454291169416)) (node (lf 32988906012708) (lf 123709890928845) (lf 109960827043856) (lf 32988906012708)))) (node (node (node (lf 1204357) (lf 4228341811) (lf 1008928926708973774) (lf 138548666662936)) (node (lf 44533509529617) (lf 9445602264933595480224) (lf 69826438291503) (lf 131955757547606)) (node (lf 4362346513) (lf 1695823) (lf 141304359002305) (lf 4362346513)) (node (lf 3288719399) (lf 47834259308566) (lf 3178821) (lf 3288719399))) (node (node (lf 7231862348606289805445) (lf 68723839311917) (lf 9445746397716005191840) (lf 105564391079976)) (node (lf 117108257235091) (lf 14295801989) (lf 62129655382064) (lf 117108257235091)) (node (lf 99517413531813) (lf 1712209) (lf 3219847) (lf 99517413531813)) (node (lf 62125695688745) (lf 6376104027) (lf 3211601) (lf 62125695688745))) (node (node (lf 40133852209159) (lf 69823350956091) (lf 60480052314150) (lf 109963377180726)) (node (lf 10256632912558071889926) (lf 1035941177416278150) (lf 1892567) (lf 10256632912558071889926)) (node (lf 10847144912193109417990) (lf 123709085573321) (lf 3293463) (lf 10847144912193109417990)) (node (lf 106114751766673) (lf 68725987057749) (lf 3342703) (lf 106114751766673))) (node (node (lf 84122371432581) (lf 1144019321196298414) (lf 68727060930637) (lf 116561655005256)) (node (lf 720660063086346376) (lf 1695949) (lf 140754468831452) (lf 720660063086346376)) (node (lf 163831125229612) (lf 5839151123) (lf 3195179) (lf 163831125229612)) (node (lf 12617949348) (lf 1135030266232520908) (lf 126453501706256) (lf 12617949348)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 53332690051153) (lf 1490998)) (node (lf 7674638256168252850312) (lf 46734412161093) (lf 140203907735759) (lf 126458870415456)) (node (lf 53328528744465) (lf 6375989319) (lf 141304224751841) (lf 53328528744465)) (node (lf 3154436111) (lf 119311441764553) (lf 3162439) (lf 3154436111))) (node (node (lf 4764803079) (lf 8389107765) (lf 23757373539) (lf 131952670539816)) (node (lf 117110136316053) (lf 56630687899719) (lf 1007667) (lf 117110136316053)) (node (lf 12148056197) (lf 53331750412305) (lf 3293443) (lf 12148056197)) (node (lf 35737416605713) (lf 4501428942933745877018) (lf 3318163) (lf 35737416605713))) (node (node (lf 40133852209157) (lf 69823216705591) (lf 1892521) (lf 126456051843126)) (node (lf 118207768879251) (lf 44535120453641) (lf 8523849851) (lf 118207768879251)) (node (lf 1384489) (lf 123709085556937) (lf 3178789) (lf 1384489)) (node (lf 8855234388183685070992) (lf 8389402717) (lf 3219847) (lf 8855234388183685070992))) (node (node (lf 110511187435657) (lf 35738221944865) (lf 1639378441399271468) (lf 131954818023496)) (node (lf 972865490711117960) (lf 5436448837) (lf 1153060608667254972) (lf 972865490711117960)) (node (lf 3288703013) (lf 5704925252) (lf 3326251) (lf 3288703013)) (node (lf 103366241058964) (lf 53332690001999) (lf 1245208) (lf 103366241058964)))) (node (node (node (lf 9463472261) (lf 68723839311931) (lf 53332622934096) (lf 1753174)) (node (lf 3422740499) (lf 1459208065542299652) (lf 1974385) (lf 131956831289446)) (node (lf 123705863905425) (lf 6375989263) (lf 141303956119745) (lf 123705863905425)) (node (lf 4058562945784431820814) (lf 119311441666201) (lf 3342663) (lf 4058562945784431820814))) (node (node (lf 10134560903) (lf 139100906021045) (lf 15839297700) (lf 105565196386356)) (node (lf 1237015) (lf 56630687883271) (lf 67076786634802) (lf 1237015)) (node (lf 56628003282983) (lf 62128917192781) (lf 3211529) (lf 56628003282983)) (node (lf 62125695639569) (lf 1810525) (lf 3342691) (lf 62125695639569))) (node (node (lf 40134926016521) (lf 11732696719620923932718) (lf 1974473) (lf 109964048269376)) (node (lf 963870385950048390) (lf 43985364631560) (lf 8523833403) (lf 963870385950048390)) (node (lf 22542538801160) (lf 132506252353681) (lf 3326245) (lf 22542538801160)) (node (lf 3959873587) (lf 8389369933) (lf 1179664) (lf 3959873587))) (node (node (lf 9887797121270329483268) (lf 292768064666468384) (lf 1135039063399170220) (lf 123159530176596)) (node (lf 4093911067) (lf 7315497029) (lf 69826438225983) (lf 4093911067)) (node (lf 3020201997) (lf 118761551593620) (lf 3227955) (lf 3020201997)) (node (lf 34088551858214) (lf 69825364418639) (lf 105563317338136) (lf 34088551858214))))) (node (node (node (node (lf 155655) (lf 4228358203) (lf 123710025162959) (lf 126454038577176)) (node (lf 113811198713999) (lf 869299194305052832) (lf 69826572574799) (lf 139652204838996)) (node (lf 2214797329) (lf 14832738501) (lf 1153061708313116862) (lf 2214797329)) (node (lf 12684992653) (lf 52232641372183) (lf 3309887) (lf 12684992653))) (node (node (lf 11074183301) (lf 4362575925) (lf 141302345474257) (lf 2064508)) (node (lf 10403111059) (lf 13490495621) (lf 62129789829200) (lf 139654083887216)) (node (lf 29139809902597) (lf 16040730831) (lf 3162371) (lf 29139809902597)) (node (lf 12819226767) (lf 136903762026649) (lf 3293515) (lf 12819226767))) (node (node (lf 7305658333200028598407) (lf 864795044787683500) (lf 60480052543558) (lf 138550545711156)) (node (lf 47832447000599) (lf 113812943986823) (lf 2089191) (lf 47832447000599)) (node (lf 56628540137479) (lf 101553310987325458780586000) (lf 3211543) (lf 56628540137479)) (node (lf 106114751783057) (lf 6241869909) (lf 3211631) (lf 106114751783057))) (node (node (lf 110510650499207) (lf 106115691372719) (lf 16174882985) (lf 131954281152576)) (node (lf 2147688456) (lf 647245) (lf 68727664771132) (lf 2147688456)) (node (lf 385069) (lf 6107603027) (lf 3309863) (lf 385069)) (node (lf 4026966066) (lf 139103322218709) (lf 116557896908816) (lf 4026966066)))) (node (node (node (lf 1204359) (lf 4228341787) (lf 1144037465621479630) (lf 139648178307096)) (node (lf 2951623176328392572936) (lf 1153027620231053472) (lf 13503521126143398363182) (lf 136353804124246)) (node (lf 6509830161) (lf 5436465223) (lf 141304358904033) (lf 6509830161)) (node (lf 4228259887) (lf 51682885550102) (lf 3227973) (lf 4228259887))) (node (node (lf 1105927) (lf 8389140541) (lf 9445746397716005126304) (lf 109962437656616)) (node (lf 117110136283283) (lf 1630279) (lf 9445818464107209818288) (lf 117110136283283)) (node (lf 99517145063557) (lf 53331750412361) (lf 3227907) (lf 99517145063557)) (node (lf 62126769446959) (lf 8255152219) (lf 3211615) (lf 62126769446959))) (node (node (lf 40134925950983) (lf 35738356211759) (lf 1974503) (lf 116560447045686)) (node (lf 10256777027746147745798) (lf 1646665) (lf 1892535) (lf 10256777027746147745798)) (node (lf 100617059377319) (lf 114912858284177) (lf 3326231) (lf 100617059377319)) (node (lf 132504104607917) (lf 6510321749) (lf 3252619) (lf 132504104607917))) (node (node (lf 92919001325701) (lf 1581121) (lf 68727060930605) (lf 117661166649416)) (node (lf 972865490711134356) (lf 1794253) (lf 140754468831420) (lf 972865490711134356)) (node (lf 1433773) (lf 1744981) (lf 3244331) (lf 1433773)) (node (lf 12617949332) (lf 1826911) (lf 131951059927056) (lf 12617949332)))) (node (node (node (lf 4630585349) (lf 1548349) (lf 53332690051105) (lf 1572928)) (node (lf 7674638256168252833928) (lf 42336097181701) (lf 140203907735727) (lf 131956428636256)) (node (lf 53330676293657) (lf 7449731143) (lf 141304224686305) (lf 53330676293657)) (node (lf 7449468967) (lf 119311441764505) (lf 3211591) (lf 7449468967))) (node (node (lf 2617434119) (lf 8389107757) (lf 1941701) (lf 138549740404776)) (node (lf 117110136283269) (lf 47833655336967) (lf 811091) (lf 117110136283269)) (node (lf 1368103) (lf 62127843434513) (lf 3318163) (lf 1368103)) (node (lf 62126769446957) (lf 14967087323) (lf 3162467) (lf 62126769446957))) (node (node (lf 40134925950981) (lf 69823216672815) (lf 16175128777) (lf 131953610063926)) (node (lf 100615582834823) (lf 44535120437257) (lf 8389615707) (lf 100615582834823)) (node (lf 22542605918217) (lf 132506252353741) (lf 3195173) (lf 22542605918217)) (node (lf 3691421747) (lf 68725718556749) (lf 3277179) (lf 3691421747))) (node (node (lf 110512261243017) (lf 292768064666468384) (lf 16980517101) (lf 136352864600136)) (node (lf 1270064576834265106) (lf 6241787981) (lf 2089087) (lf 1270064576834265106)) (node (lf 4094042157) (lf 6174711876) (lf 3178801) (lf 4094042157)) (node (lf 1499191) (lf 69825498701911) (lf 92369177608216) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 4094124085) (lf 53332622934048) (lf 1835104)) (node (lf 5570224147) (lf 1459212463857246212) (lf 62129856946257) (lf 136354877866086)) (node (lf 123708011454617) (lf 7449731087) (lf 141303419248833) (lf 123708011454617)) (node (lf 11879702695) (lf 123709622493385) (lf 3162443) (lf 11879702695))) (node (node (lf 11208302727) (lf 106115557138605) (lf 1892455) (lf 109963242962996)) (node (lf 30238247673875) (lf 12027664488512367419398) (lf 2089209) (lf 30238247673875)) (node (lf 30239321546759) (lf 62128917192777) (lf 3326217) (lf 30239321546759)) (node (lf 62126769446929) (lf 53332555817045) (lf 3178861) (lf 62126769446929))) (node (node (lf 40134926082057) (lf 11732696719620923899950) (lf 1974441) (lf 116561118134336)) (node (lf 1253401) (lf 43985364615176) (lf 13946306041455445753914) (lf 1253401)) (node (lf 26391030841352) (lf 8265082710607389065360) (lf 3162407) (lf 26391030841352)) (node (lf 3691405331) (lf 123709890978005) (lf 98965710602256) (lf 3691405331))) (node (node (lf 112161729937549) (lf 35738289045536) (lf 1957999) (lf 126458065109076)) (node (lf 6241624091) (lf 7315628109) (lf 69827176546398) (lf 6241624091)) (node (lf 7315234853) (lf 120960574849172) (lf 3309875) (lf 7315234853)) (node (lf 34088551858198) (lf 12913153249393756520526) (lf 109961363914776) (lf 34088551858198))))) (node (node (node (node (lf 141838207991812) (lf 4094124083) (lf 140202833862871) (lf 131951596797976)) (node (lf 1187857) (lf 1153027620231151792) (lf 69826572574767) (lf 123159664394326)) (node (lf 4362346521) (lf 13758931085) (lf 141304359002353) (lf 4362346521)) (node (lf 15906218125) (lf 51682885648454) (lf 3326271) (lf 15906218125))) (node (node (lf 13221666949) (lf 68723839311925) (lf 9445746397716005191888) (lf 2080894)) (node (lf 84672462880915) (lf 14295867589) (lf 62129789829168) (lf 139654889193596)) (node (lf 1315075283132653572) (lf 14966972615) (lf 3187075) (lf 1315075283132653572)) (node (lf 1450033) (lf 123709622395033) (lf 3342667) (lf 1450033))) (node (node (lf 1122313) (lf 1564735) (lf 60480052543526) (lf 139650057355316)) (node (lf 47832446984211) (lf 118210990497927) (lf 2089175) (lf 47832446984211)) (node (lf 10846928735012546469894) (lf 101553901283135817486237712) (lf 3227927) (lf 10846928735012546469894)) (node (lf 132504104607919) (lf 8389369947) (lf 3285391) (lf 132504104607919))) (node (node (lf 92919001325703) (lf 140200686117047) (lf 1117024664419893416) (lf 138551351017536)) (node (lf 119307280507017) (lf 745551) (lf 68726725247036) (lf 119307280507017)) (node (lf 483373) (lf 5704933395) (lf 3326247) (lf 483373)) (node (lf 3557179428) (lf 139103322218701) (lf 117657408552976) (lf 3557179428)))) (node (node (node (lf 9798992004) (lf 8254906427) (lf 1144036915530088654) (lf 1376296)) (node (lf 6493974569610265067656) (lf 1153027620096835744) (lf 13503584177088541343790) (lf 138552827412566)) (node (lf 6510092321) (lf 6376005711) (lf 141304358904001) (lf 6510092321)) (node (lf 7449485359) (lf 999917878962077846) (lf 3293509) (lf 7449485359))) (node (node (lf 1543577607) (lf 4094074925) (lf 9445746397715736690848) (lf 117659019165736)) (node (lf 99516071190661) (lf 47834058006599) (lf 1007715) (lf 99516071190661)) (node (lf 12148088997) (lf 62127843434569) (lf 3252619) (lf 12148088997)) (node (lf 35737416605737) (lf 6376087635) (lf 3277151) (lf 35737416605737))) (node (node (lf 13745036271621) (lf 69823350956087) (lf 2040039) (lf 117659958689846)) (node (lf 10256777044238822162438) (lf 44535120453701) (lf 1761463) (lf 10256777044238822162438)) (node (lf 96218610196615) (lf 132506252353743) (lf 3277083) (lf 96218610196615)) (node (lf 106114751733905) (lf 68725987057741) (lf 3162491) (lf 106114751733905))) (node (node (lf 110511187370117) (lf 35738356260913) (lf 62129722466349) (lf 123158724870216)) (node (lf 972861642219094152) (lf 1794255) (lf 140754468700348) (lf 972861642219094152)) (node (lf 1532077) (lf 50583239802948) (lf 3260715) (lf 1532077)) (node (lf 12148048020) (lf 53332690034775) (lf 138548129792016) (lf 12148048020)))) (node (node (node (lf 4630618117) (lf 35738222026805) (lf 53332689952801) (lf 1638472)) (node (lf 1204243) (lf 46734143692805) (lf 132507191861423) (lf 138553498501216)) (node (lf 10625756967207516176400) (lf 5302181903) (lf 141304224686273) (lf 10625756967207516176400)) (node (lf 4228243471) (lf 123709622509769) (lf 3227975) (lf 4228243471))) (node (node (lf 4764917767) (lf 106115557187765) (lf 1941669) (lf 139649252048936)) (node (lf 810731505810817156) (lf 56629748359175) (lf 811059) (lf 810731505810817156)) (node (lf 30239724216359) (lf 53331750395977) (lf 3326211) (lf 30239724216359)) (node (lf 35737416572945) (lf 14832853147) (lf 3228003) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 11732417495893935570990) (lf 15503794345) (lf 138550679928886)) (node (lf 118207768879239) (lf 43985364631620) (lf 8389615675) (lf 118207768879239)) (node (lf 26940786663433) (lf 123709085556881) (lf 3227941) (lf 26940786663433)) (node (lf 3959857203) (lf 6241820749) (lf 3309947) (lf 3959857203))) (node (node (lf 6198790635083801870468) (lf 35738289143856) (lf 16980484301) (lf 138551887888456)) (node (lf 12483518610) (lf 7315529805) (lf 69827243663455) (lf 12483518610)) (node (lf 7315267629) (lf 120960776315076) (lf 3211569) (lf 7315267629)) (node (lf 30239992635415) (lf 69825498701903) (lf 98966247473176) (lf 30239992635415)))) (node (node (node (lf 11074084997) (lf 68723570860085) (lf 53332622835744) (lf 1884262)) (node (lf 369322658980085779) (lf 117111747322053) (lf 62129856946225) (lf 138553901154406)) (node (lf 123708011454609) (lf 4058707078566841466894) (lf 9482770506747171700960) (lf 123708011454609)) (node (lf 12819243183) (lf 136904298930389) (lf 3195211) (lf 12819243183))) (node (node (lf 13355786375) (lf 139101174472885) (lf 61029808365639) (lf 123157382692916)) (node (lf 47830433718291) (lf 12027736546106405347334) (lf 2040039) (lf 47830433718291)) (node (lf 56628540153895) (lf 53331750363153) (lf 3178765) (lf 56628540153895)) (node (lf 91880723694654925561987088) (lf 68725987057755) (lf 3309933) (lf 91880723694654925561987088))) (node (node (lf 79791760533807327459983364) (lf 11732696719070832541742) (lf 2040009) (lf 117660629778496)) (node (lf 2147688470) (lf 14027399367) (lf 2072701) (lf 2147688470)) (node (lf 26391030824968) (lf 8855378520966094717072) (lf 3211559) (lf 26391030824968)) (node (lf 11289668611578937106450) (lf 139103322218715) (lf 100065222246416) (lf 11289668611578937106450))) (node (node (lf 112161729912964) (lf 35738154827808) (lf 69826572574823) (lf 131955623329876)) (node (lf 6241624097) (lf 14832771277) (lf 69827176546366) (lf 6241624097)) (node (lf 7315365933) (lf 990910679573102740) (lf 3162431) (lf 7315365933)) (node (lf 30239925518358) (lf 12913288357932669026382) (lf 116558433779736) (lf 30239925518358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a354c2b3070d 0x3a355c2b907e6 0x134c28046ad80d6 0x1ac61b183888d5f) (w 0x1ace27084b106dd 0x98e131826902e1 0x79235ac4b10a01 0xacc1c646b783aa)) (q (w 0x95409b81fa8d73 0x154c2b6812702d6 0x149429685270a5e 0x31406f46bb800e) (w 0x1afe23f84fe8d7b 0x3da360c47509d5 0x12cc0fe40a38146 0x1b1625c83888d87))) (q (q (w 0xdc2363c1d503f9 0x2bc00746c986c6 0xb0c1c746cb8152 0xa8c1bd46cd880a) (w 0x8940f246cf816a 0x158a369c4b90da3 0x142c27745638b8e 0x1b5e05983788dab)) (q (w 0x150436cc5d30b3d 0x206000808105d2 0x3c42a0c11d0c39 0x1b7611f86d48db7) (w 0x1b7e2fd860b0c1a 0x1a1a370c5110855 0x19b2371c66f0736 0x1b8e3718399074e)))) (q (q (q (w 0x187a372c11d0c29 0x1972373c613099a 0x13f2374c65b0746 0xdda375c3870962) (w 0xe9c30e429f853e 0x93c28046ed8c2e 0x1bc628484ee8ddf 0x332379c5450195)) (q (w 0x7240b846f58a8a 0x65c0c981fa8def 0x65e1ac84308327 0x13c21acc1d503cd) (w 0x97a37cc3bb08d2 0x1bee25981d709fa 0x152a37ec47509e5 0x2cc34245358a6a))) (q (q (w 0x2cc33f454b8c8e 0x16cc2d246ff8c86 0x1c060b582e90ae2 0xc5e18b831d0dd5) (w 0x13ba18ec2c7001d 0x14e42b946eb847e 0x544101457382d6 0x151e2e685468e07)) (q (w 0x5c22a6c5390a99 0x53410141818302 0x18fc08e863a829b 0x1c1e26c85008e0b) (w 0xdca384c3e7084d 0x15c40b5470b8972 0x35c069800e8ae3 0x354068800e8e1b))))) (q (q (q (q (w 0x1c4611984e48e1f 0xa9c178471387a6 0x1c5e150837a8e2b 0x1c6605880ab001d) (w 0x3c238dc1b904f9 0x134c272471d80e6 0x1c86127827c8e3f 0x1c8e17882a706ed)) (q (w 0xa12392c24f03f5 0x792393c1a3033a 0x1b642e247298972 0x1cb6246872b85d2) (w 0x1c94397c4b30ddd 0x16c2ec473187ea 0x1cd62e6852c8e67 0xa7239bc0070ada))) (q (q (w 0xba42ce85270b16 0x8ec12181708e73 0x1c39a85a08487 0x640ad473585d2) (w 0x14a429586f28e77 0x7540f1452b800e 0x1cfe1fa83868e7b 0x7aa3a0c1d503f5)) (q (w 0x14e429b41318262 0x149c2c5829a8a6f 0x1d0e174859d0a73 0x13823a2c363070d) (w 0x93c3a0474789a6 0x1d2e1e683708e93 0x79a3a6c47705e1 0x89c272474f8972)))) (q (q (q (w 0x1d4e19e84208ea3 0x1743aac33d05b5 0x1d6606286128eaf 0x7fa3adc0c50719) (w 0xfd43ad475d83aa 0x1d7e23684e28eb7 0x138a3b0c33d083d 0xd0c20f4763893e)) (q (w 0x14bc29680068ecb 0x79c25c83708a5b 0x1d9e062838a8a5f 0x15cc2e5476986c6) (w 0x1db617d84e08ed7 0x149c3b7c5bd08e1 0x13fa3b8c2e90b3a 0x69c24f8285048e))) (q (q (w 0x1cde39b816a893f 0x7923b9c33f0841 0x1d4411387758966 0x1dde19e82d68ea3) (w 0x7ea2b6c56d02d5 0x12c42704779896e 0x17416c477b86e2 0x16862d082e88efb)) (q (w 0x13923bfc23702e1 0xf341ba47818962 0x149c2a981268f07 0x178a3c2c0070a4a) (w 0x9fa3c3c33d0686 0x12cc2804789844a 0x149c29280068f17 0x1c29c85248a4f)))))) (q (q (q (q (q (w 0x14e61e6841c8a4b 0x38a3c6c3ed0839 0x160412b478f8182 0x1e4e062861a8f23) (w 0xbc23cac05301c9 0x107a3cbc3e907c2 0x12e40ff479987ea 0x1e76062879b8716)) (q (w 0x7943cfc4b309c9 0x1e8e11981e48f43 0xcf430b47a583aa 0x1ea615083768f4f) (w 0x18da3d3c7a70c41 0x1b223d5c62f07ea 0x1dac24647ad879a 0x11b411884e28ed7))) (q (q (w 0xba436c85ac8f5f 0x1d603a80f28db3 0x1ec621083430bb5 0x1dfa3d9c3f50c4d) (w 0x4cc0f7477f847a 0x1ede23484a68f6b 0x1b223dcc10704fd 0x1740ae47bb87b2)) (q (w 0x1efe25a84448f7b 0x7143bf47c18716 0x98a3e1c28d0512 0x1f16144828f0396) (w 0x13f23e3c3d906e1 0x9940b847c988fe 0x15c2f147cb84c2 0x117c32547cd80ba)))) (q (q (q (w 0x122424587008f9f 0x1f4e25a84488fa3 0xa323eac13f0895 0x12bc22247d7838e) (w 0xf9c1a984308fb3 0x1f7626984fc8fb7 0x10ba3efc34f085d 0xdea3f0c34f080a)) (q (w 0xd0416e47e38872 0x1f9e0ce828c8fcb 0x98413281cd02e1 0xe2a3f4c289051e) (w 0x9840b847eb8fa6 0x7400f81f28fdb 0x1fc6234843a8fdf 0x19f23f9c47509d9))) (q (q (w 0x6023fac67f08fe 0x2cc1bd4181833e 0x1fe623f87dc8fef 0xb7229bc537000d) (w 0x71c3bf47fb80b6 0xa34132877e8ffb 0x6ec2f847ff851e 0xacc1c548018d4a)) (q (w 0x2016159844a9007 0x201e27584750cc9 0x202609a82470405 0x80a405c47f094d) (w 0xd042ec419d833a 0x203e1f28378901b 0x2046120823902e1 0x676132819d0519))))) (q (q (q (q (w 0x13aa409c02106f5 0x134c27f4815886a 0x20661168656902f 0x19da40dc22d0d3d) (w 0x1ff43f4481d845a 0x73414747fd8ffe 0x8fc0f647ff847a 0x1b361cb86cc903f)) (q (w 0xc5a410c3950fed 0x75437d431787f6 0x14ce29980068df7 0x1a294c529000d) (w 0x15a40b540078a62 0x15a62b5816a8a63 0x77a0b5c56f02d5 0x15f40ef456b8af6))) (q (q (w 0x15be2ce82e883bf 0xba22bdc59f05d1 0x1694174457d8b46 0xba62d382e88b3b) (w 0x10ca2cfc5b70865 0x16e421945a38b76 0x10ce2da84328b4b 0x13722d3c5d509b9)) (q (w 0x173c26e45b58bae 0x15fe2e8857e89bb 0x15722a1c5d10a85 0x17442c9455d8ba2) (w 0x16de2e885c28b27 0x15ba298c5d10a61 0x1744219456f8ba2 0x13762e884dc8867)))) (q (q (q (w 0x14a22aac5d30aa9 0x174c2b445298ba6 0x15ee2e9857a8ad3 0x15822abc5cd0aad) (w 0x17342c645618b9a 0x165e2e685968b1b 0x167a2b5c5cd0ad5 0x171c003459f8b9a)) (q (w 0x5ae2e3816a800f 0x163a2bec5c70af9 0x16cc2cc458f8b66 0x16c62d985b08b33) (w 0x1672299c5b30a65 0x16242c3459d8b66 0x156e2c4855a8b0f 0x14f22b3c5890acd))) (q (q (w 0x1fc4273453d8b12 0x7640eb87368b13 0x7a40f281250b67 0x100c20482f08b73) (w 0x170e09781ee8b77 0x19022e3c0b1001d 0x14b22e6c63d0566 0xe241c6836b056a)) (q (w 0x17460de827c8b9f 0x12aa2e9c34f084d 0x72c3f645d58682 0x175e1478289038a) (w 0x7143f6c2650519 0xdf23f8c5d71022 0x4543a948238522 0x67c0d2808e904b))))))) (q (q (q (q (q (q (w 0x209e19e82dc811f 0x1cda385c70b03c9 0x5c239bc13b0282 0x14b20e5c1cb038a) (w 0x91c1424829817a 0x20b61f887069057 0x20be198833b05d1 0x1be621086f90955)) (q (w 0x20c607181f902b9 0x177a419c1b904fd 0x1c2a448358396 0x16fc2394837819e) (w 0xd941b848398b3a 0x20f60ee81fc9077 0xfc420e483f817a 0x210e0a581589083))) (q (q (w 0x96612c816904b9 0x97630982670c4d 0x2102422c4b903f9 0xc1c03f48418782) (w 0x211e16282e2860f 0x7ea14fc3e9053d 0x4f40ff48498966 0x161c26d82569097)) (q (w 0x213e19d8420909b 0x160a414c0c11051 0x81412dc25b02d6 0x214e26b84e490a3) (w 0x63c27f48558442 0x63c2814857831a 0x142c2764859831a 0x62c424885690b7)))) (q (q (q (w 0x14c42ba4849831a 0x16a242fc1c110bb 0xd1e1a388618ade 0x218e0ed825303f5) (w 0x139a432c4b70891 0x86c429486782ea 0x21ae01b844890d3 0x1112436c05101c9)) (q (w 0xd4435486f8632 0x21c612381fa90d7 0x7aa439c32d0b41 0x95c27f4875847e) (w 0x21e626d850090ef 0x142c332487b8496 0x145c352487d8a0e 0x1a9a43ec87d0cd2))) (q (q (w 0x21f435186670a1e 0x21fe02e82da90fb 0xfdc20f831109f9 0x220e12582789103) (w 0x1e3a442c05d01c9 0x5dc43348878092 0x22260aa81fe90cf 0x222e15683ed071d)) (q (w 0x136c27f488d8176 0xbcc17b86b2911f 0x22460bf87708d67 0x15c2441c21b1105) (w 0x97a449c1a9035e 0x2b438b48958b06 0x226643d8700912f 0x56a397c72f03f9))))) (q (q (q (q (w 0xab41c7489b827e 0x139244fc0bb113b 0xfc42ce48a1845a 0xfc42d048a387ee) (w 0xeec20e48a587ee 0x22a61e9841c914f 0x7360e681c702e1 0xbc22f2c33f0bc9)) (q (w 0x8ac13f48ab8586 0x1cbe127872e915b 0x187a457c0ad06f5 0xac443748b188fe) (w 0x22ce01c82bc90df 0x22d6126814303f5 0x20a445bc14503fd 0x22e62b8856d0a66))) (q (q (w 0x22ee188830d0889 0x138a0d9c1b304fd 0x14c43b748bd844e 0x24c00d807e8edf) (w 0x43c29c401b8122 0x23061278278917f 0x4d4461c0bb0405 0x1cc03f8094918b)) (q (w 0x23261a5842e918f 0x232e03780af01e5 0xa3c279818303a5 0x20440e687ec8307) (w 0x74e28b87e90472 0x1fa624082b10889 0xa223f6c47f0a05 0x3ca466c7ff04c6)))) (q (q (q (w 0xafa467c0ed0076 0x136c38048d1862a 0x140c2808315090e 0x1f4c35448d3870e) (w 0x2ec10181350fa7 0x1ed246ac6b9048e 0xa841bf40b5816a 0x11f40d384a691af)) (q (w 0x236e24284fc91b3 0x237605f80c30a6d 0x173e2d082e90b9e 0xabc18bc317063d) (w 0x155c2d0431f890a 0x23861ce87a891bf 0x6023f2c0590fc9 0x1fc20c0c1eb04c2))) (q (q (w 0x219c13f47f1823e 0xebc1b848e38456 0x145c37e43af8756 0xddc013837891cb) (w 0x239e0848420804f 0x37a474c10901bd 0x1d8c27f48eb822a 0x23b61fa88be8ec7)) (q (w 0x1b5a477c4950a09 0x4bc0f948f18742 0x23d6204850491e7 0x23de23c824109d9) (w 0x10ba47cc557024d 0x11dc27948fb86a2 0xc141bd44f387ce 0x134c37748fd86f2)))))) (q (q (q (q (q (w 0x69c123828c91ff 0x240e12786be9203 0xe3a482c3e306fd 0x16407149078592) (w 0x1cc609f87309213 0x1b42485c3f511fd 0xe4c14f490d83aa 0x146408e842a921f)) (q (w 0x244e23f88169223 0x29a46bc0b311ad 0x241a48ac0d30152 0x61c23d490781ae) (w 0x245e20083b888f7 0x9da48cc5190dd5 0x100c1dc491b849e 0xc8c1928504923b))) (q (q (w 0x247e115875e864b 0x754490c24f03f9 0x24960dc84a89247 0xb8a493c10f04f1) (w 0x35c1c780690646 0x24ae19284ac9253 0xde246bc3a311ad 0x1c5a496c0b3072a)) (q (w 0x1a4078492f8156 0x1bf2499c0d51263 0x141c27546fd8a2a 0x99c101493588ea) (w 0x24e61f28376926f 0x24ee1f2850909d5 0x7ba49ec0b303dd 0x7fa49fc12f0152)))) (q (q (q (w 0x4bc0f549418d8a 0x1bde0e186f69287 0x251612982550e01 0x11142248195028d) (w 0x138417c82d6928f 0x17ca4a4c46b0672 0x89c239494b822a 0x245e1ef8916929b)) (q (w 0xd4e1a5835305e1 0x253e012801d02c5 0x1c4a2d9c5b303c9 0x8c4272471389a6) (w 0x76400c852a92a3 0x254e0f281e903aa 0x155c064884b024d 0x25562b8856d0a66))) (q (q (w 0x3240ff80390715 0x1bce2bd86f292af 0x10e649e84390fed 0xdf44acc3bb0e3d) (w 0xdf605981ed042a 0x21d2367c3930d9d 0x15c072495b825e 0x257e1f2892c92bb)) (q (w 0x23ca4b0c3930e2d 0x85427848f38166 0x259617d82d692c7 0x259e23e83ed0a09) (w 0x13f24b4c23d04c5 0x250a4b5c4d307ea 0x414072496d846e 0x1dfc13187d692df))))) (q (q (q (q (w 0x3aa3ebc8cd0ffe 0x11f425247ff80ce 0x25c60628940919b 0x65a4b9c58705d1) (w 0x14543604197874e 0x1d61d3807492eb 0x10c24bbc3c9109d 0x136425d49798646)) (q (w 0xc34258873e92f7 0x1b4079497d9102 0x227644e844892ff 0xd6e08d835b085d) (w 0x11ea4c0c391101d 0x142c47b447b8612 0x1ea61c987a891ef 0x1b02497c3a3125d))) (q (q (w 0x143c3eb498387c2 0x1fc628c87f08faf 0xc7a4a6c1791299 0xf54359431f87f6) (w 0xc7e197831e8d67 0x26161de83c905d1 0x1cce3e687330bf9 0x1ac23e6c5a30975)) (q (w 0xe9421c4987818a 0x262605685c28873 0x3144c5c05d01c1 0xdac05f838a931b) (w 0x7ea4c8c2b3131f 0x111a4c9c205040e 0x1de60c7818d0ef2 0xb5a4cac2b30889)))) (q (q (q (w 0x31407048239046 0x26660188146932f 0x1cd24cdc0bf0711 0x16b41ff499d8572) (w 0x7740ff499f8af6 0x1db41b749a1818e 0xc3c16d49a387aa 0x4a24d2c2af0e8a)) (q (w 0x2a407649a782e6 0x47407949a981a6 0x117423d49ab8742 0x8fc155843b0056) (w 0x2cc036812d03e6 0x11ee3d9861a83e7 0x3a4d6c12f02c5 0x26be033893f927e))) (q (q (w 0x26bc4d6814f127d 0x8dc37b877f03e6 0x4342ed414f91e6 0xd0c19f867283e7) (w 0x24fe4bc842a91e7 0x25e60c581950951 0x24e24d6c4b111b5 0x5dc41c49af8722)) (q (w 0x6ca4d8c4a50952 0xd406641118222 0xe3a0d9c1fd03f6 0x13f201fc03b007e) (w 0x13fa4d9c4d907f2 0x166c15f49b58d86 0xfe41fd8700936f 0x26ee0eb81e49373)))))))) (q (q (q (q (q (q (q (w 0x26f61ab835105e1 0x10724dfc47909d5 0x102a4e0c41f05ea 0x15940a449c3876a) (w 0x117c33849c58a66 0x15b42b08146938f 0x272e1fd85029393 0x224a4e6c33d0951)) (q (w 0x273e13c827f0492 0x274619682af05ad 0x111a4e9c10f1151 0x4fc4eac1ff096e) (w 0x23de47b826293af 0x27660a182550e81 0x2036303880d0bf9 0x276e08e83990861))) (q (q (w 0x121427e830f0949 0xfec157838693bb 0x5ae0b5889493bf 0x22561f983ef0b41) (w 0x1e824f0c18f0919 0x2bc3da49e387b2 0x61e0c3807c93cb 0xdfa4f3c2930e69)) (q (w 0x27a615180b10746 0x27ae0ea80c503f9 0xafa4f6c47b0d5d 0x16824f7c5a10b2e) (w 0x4fc3a049f18b3e 0x27d61e6842093e7 0x43421049f7821a 0x27ee430834493f3)))) (q (q (q (w 0x26524fec46d0e01 0x4fc0ae49ff896e 0x280e27d82009403 0x3ca502c0b11355) (w 0x640f44a078162 0x14dc4db4a098e86 0x7fc25c8766936f 0x28361b584ba9417)) (q (w 0xe22507c59f0975 0x2ac0774a11818e 0x3143974a1381a6 0xc3c39a472f87ea) (w 0x285e3c581fa942b 0x286606288450ecd 0x15a2013c3e5004d 0x80250dc55f02f2))) (q (q (w 0x1ad43544a1d870a 0x75c0ec8736943f 0x288e08a827c9443 0x289609f88650e49) (w 0x57a37ac5290de9 0xacc3e94a27824a 0xaec06487ea8fa7 0x4fc43281fa8fd7)) (q (w 0x28a61f68a1690cb 0x57a515c13f0401 0x91c4614a2d80ba 0x289450e8a169187) (w 0x138a50ec13f049e 0x93c4894a2f89a6 0x28ce414856c9463 0x78a51ac0bd01bd))))) (q (q (q (q (w 0x218c42f4a3783ae 0xfdc24484fc90c7 0x28ee0ec88369473 0x223a430c8610691) (w 0x17416e4a3d8496 0x29060c8815c947f 0x290e2b6813d0a59 0x1382522c1b904ed)) (q (w 0x20ba523c4d50756 0x292620e841f077e 0x292e26b821f09c5 0x1c02526c4870ad9) (w 0x5dc2524a4f82ea 0x5429b4a518952 0x294e07280bf0186 0x282a1e4c3c90841))) (q (q (w 0x282e06280330062 0x18252ac5690abd 0xbd425240618222 0xb5a52bc46b09c2) (w 0x52252cc30f0626 0x92c2b84a5594aa 0x1f6435f4a5b84a2 0x297e1b189a294bb)) (q (w 0x1e22530c31505d1 0x12bc2234a63836e 0x299e23f87c914cb 0x14b23e9c13f0fa5) (w 0x23e42b64a698192 0x1fae0a287ea91f3 0x29ae0c88199088d 0x1d2a536c17f0955)))) (q (q (q (w 0xd62537c6d10972 0x30c0704a71824e 0xf142bd4a738092 0xc6418784a894eb) (w 0x9fc1148a5a94ef 0x29ee00c815e94f3 0x12ea53ec0c90a6d 0xc543ee4a7f875a)) (q (w 0x2a0e1fd83871503 0x223a542c10701c9 0x2a1e52d83fb13c2 0x1b5435084cd0cb1) (w 0x77a36ac615047e 0x62c0a54a898416 0x2e2545c15b02be 0x2a3640f8875004a))) (q (q (w 0x1b52547c04901c1 0xe40ad4a9187f6 0x13f442685029527 0x59c0ef484d930a) (w 0x2a2c25d8a958252 0x173c2af8559075a 0x14cc2d1805d055e 0x31446e85250a52)) (q (w 0xbe41c380c3017e 0x2a66083886c952f 0x2a5a54dc2b30a4a 0xe1c0f08a9b1532) (w 0xbe406180bf06c6 0x2a6e26b84e29533 0xdc41b98a990c29 0x52a54cc6b106c6)))))) (q (q (q (q (q (w 0x269c094815d02ca 0x97c13a4a9d9516 0x4a40b3816502f2 0x146430e4129934e) (w 0x9d611f828f04bf 0x1b74313826d109a 0xf3413a484d8776 0x110c0d3884c953f)) (q (w 0x56c0af81030276 0x149400a801910da 0x2fc06282b30572 0xbe41c386b10186) (w 0x21361b1837106e6 0x57c08181a7153d 0x2a5c00a801910da 0xdcc35881e1109a))) (q (q (w 0x1892426c36306e2 0x2a644268a978f76 0x21fc18782e8909b 0xe1405f88dd0a4a) (w 0x21b408386149533 0xebc53982f91532 0x21341b1837106e6 0x1f1c13a8624953f)) (q (w 0x40c20a81a7153e 0x5400c886d02be 0x29cc42683af1532 0xd8c1b8837305f2) (w 0x1740288742953f 0x2a7c1c580e10626 0xdc41b983af05f2 0x13fa426c84d06c6)))) (q (q (q (w 0x13fa54fc4db0886 0x16d425d4aa1849e 0x157c2ac8a9c8b6b 0x1962551c5290a66) (w 0x572552c6570dba 0x1412553c15b134e 0xb4429248cd919a 0xb443a14aa9802a)) (q (w 0xe2c0708313002a 0x2136426860e9557 0xbe435883af1555 0x2ab61b1837106e6) (w 0x2abe4da84430401 0x21ec4498a7904f9 0xabc1e285ce94f3 0x2fc2928363070e))) (q (q (w 0xdcc17c86b10186 0x140a558c36306e2 0x3fc0f44ab38886 0x2a2a55bc611156b) (w 0xc543804ab98886 0xae43804abb8fba 0xdcc00c8ab6957b 0xd8c558886d06e2)) (q (w 0x2a645554ab1909a 0xdcc17c83af14e6 0x2a66558836306e2 0x1842555c53303bd) (w 0x1114545484d909a 0x1c042b483190abe 0x5d40ad815f0316 0x79c0f484b703ae))))) (q (q (q (q (w 0x641c2815f109a 0xebc4cb80e105f2 0x4028837106e6 0x21361b18ab11532) (w 0xba44d885671571 0xabc1744a9982b6 0x30c05f88dd0a4a 0x140c1d68a609563)) (q (w 0x29862998a5b0a02 0x1f7435781991575 0x2136426860e956f 0x1a9255cc515032d) (w 0x115430f4abb8a2a 0x115622a86a4957f 0x26cc15f843f0975 0x17a560c2e7075a))) (q (q (w 0xae453c8a9d0216 0x156c29e8ac10e86 0x16442c7855d0b26 0x149414d809b0b16) (w 0x29e61c3803705f2 0x16842a985611539 0x31c54e4ac38ade 0xba42ad85670a6e)) (q (w 0x2b1615782d10566 0x2a9a563c40305e1 0x2a72564c4bb03ee 0x10cc2d185530ace) (w 0xb4415984bb0867 0x1bbc2958a790136 0x29e2565c387006e 0xdc17c8525018e)))) (q (q (q (w 0x2b2c1d68ac5070e 0x18541c3803705f2 0x198a53cc3630d62 0x80c12384cd1566) (w 0x11443314ab3826a 0x196c5598649027e 0x2ace1b183870176 0x15ac0a58ac11579)) (q (w 0x15ae2b4855f0ada 0x93c50e88d10a05 0x6bc44985990ad6 0x56c0c58ab310f6) (w 0xa5c00a801902be 0xdc17c8a790006 0x15ae3588363070e 0xbe415c83c50e85))) (q (q (w 0x4a40b4884291a3 0x12ec0db810b09ba 0x2a742d282e700be 0x26c1b188d1057e) (w 0xdc29280c70b1e 0x162c2c9855d0afe 0xa6c2c8853d0ab6 0xeb4561405f85f2)) (q (w 0x2a8c04d84330976 0x15641d68ac88253 0x14cc17484338b46 0xacc09480c70a6e) (w 0x185402f82af05a2 0x17e01b82f906c6 0x2a2c2b285350195 0xdc1e286f30572))))))) (q (q (q (q (q (q (w 0x12ec2cc85a48253 0xb9e17383ad057e 0x115635084550cf1 0x142429ec6c10c41) (w 0x2afc351455d8372 0x6e422a855d0cee 0x19bc228869288ab 0x1854094813f08aa)) (q (w 0x5400c815f02b6 0x1ac402f8003052e 0xd8c1c382f90776 0x1cec292405f8ad6) (w 0x4a655482b3027e 0x115614b82af0e69 0xdc41b987bb00bd 0x2a9a02fc84d06c6))) (q (q (w 0x164425d855b0882 0x1d0c14d809b075a 0x157601b82f90a4a 0x8fc3bf819d0cad) (w 0x1474351456b851e 0x15ae08e856b0a32 0x1a5c34a823f11c9 0x6ec1a2456b8ad6)) (q (w 0x190a1a2c15f1532 0x18f432287051572 0x16a41a2856b0c7e 0x69c22189b30ade) (w 0x157400c815f02b6 0xdc17c83bb0176 0xae4159826d0d62 0x26ca2aec363070e)))) (q (q (q (w 0x26c1d684bb087e 0x157400a8aa90e86 0xdc17c82b30572 0xeb63588363070e) (w 0x246432884cd0d25 0xeec1d686110c4a 0x27bc18a89ca875b 0x56c0fc81f705ce)) (q (w 0x4a455485250032 0xb9e17c8037018e 0x115429b85330865 0x4a45548363052e) (w 0x4a617c8037018e 0xb9a219c1b111a5 0xd8c1c383ad0252 0x246435342e78d62))) (q (q (w 0xeb655284c90d32 0xeb432389370c71 0x184415986d4875b 0x15642c7829b0c4a) (w 0x5740ad8019134e 0x184446886d48abb 0x157400a82d10c4a 0xeec05d83ad026a)) (q (w 0xa3a2aec26d05f2 0x18942b5c23f0a32 0x1b7434c457f823a 0x69c308857f0d2e) (w 0x2aa4292801902be 0xb9c2ae80c70252 0xe1c01b82f90776 0x17c3dd86b106c6))))) (q (q (q (q (w 0xdc41b9884d0be6 0x14dc530405f86c6 0xae409d87008253 0x82610484ba85cf) (w 0x1d0c2a680030195 0xef61de82f9130a 0x17a2aec01514f5 0x17e1b18371079a)) (q (w 0x15fe53388090fd9 0x12922c8c11b0bb5 0x14aa2d4c30d062a 0x1ac41b18387006e) (w 0x191642685f28c7f 0x7a236ac11d0ad5 0x1e2a379c1230446 0x79c0f4815f04de))) (q (q (w 0xbe409480150032 0x7a2382c3730de6 0xba239dc12302ea 0x140c280831509b2) (w 0x23460bb815e9087 0xae423f89b30e85 0x1b4430a48d38566 0x1c1a472c63f03b2)) (q (w 0x149435d845504a6 0x75406383590246 0xbe43588387006e 0x1c1e1b1837106e6) (w 0x1f2454548e591ca 0x1bf42b686650ac2 0x75c10a81750316 0x57c0ad86610966)))) (q (q (q (w 0x1c141ac81e703d2 0x23940018125002a 0xdc1b883730776 0x17c3588363070e) (w 0x4943834705909a 0x1464277470786b2 0x79449bc21511cb 0xdc41dd863f03b2)) (q (w 0x24dc0f4498586c6 0xdc41dd8985024a 0x2a2a49bc70706c6 0x1aea4c2c2d10566) (w 0x24da4d3c1d50246 0x187402f8705109a 0xf0c10f8ab68e0b 0xe1c0ec81e50c4a))) (q (q (w 0xd8c1b8837305f2 0x2a2c1e282e6926f 0x62c39d856d0ac2 0x56c0af81d705cf) (w 0xdc092801503ce 0xdcc17c86b1070e 0x24da39dc36306e2 0x18fc0ec81e70246)) (q (w 0x1c1402f87070e76 0x814280463f909a 0x1eb431f450189b6 0x1c164c285248c7f) (w 0x49429283c508a9 0x157c382470785f2 0xdc41b982f90a52 0x1ac41b18387006e)))))) (q (q (q (q (q (w 0x56c173815e8e0b 0x79c0eb8705002a 0xdc41b982f90e0e 0x1ac41b18387006e) (w 0xabc15989f085cf 0x1c142ce85b48e0b 0x169425d45b5855e 0x163c15c84dd0e0f)) (q (w 0x16d414d87430b16 0x7943e383c5043a 0xbe4173800303b2 0xd8c1c3837106e6) (w 0x15b2173c63f00be 0x11ca26ec1b10356 0xf0c2d0463f85fa 0x87c51b473b87aa))) (q (q (w 0x199422d865a926f 0x11542d28a7e930b 0x7541b8837305f2 0x14924e5c2b306c6) (w 0x28de1b8837305f2 0x28da530c12506b1 0x298429983631396 0x139a53cc0c70192)) (q (w 0x14f43124a7b85f6 0xe1c53c805e94ff 0x17e1b182e70d62 0x7642da820903c9) (w 0x8261b1870508aa 0xb9e2928aa9144d 0x149636084c90ca9 0x16d628485070d29)))) (q (q (q (w 0x822513c1d71125 0x141c3104209856a 0xeec312852514f3 0xb9c51381e69533) (w 0x1d0c0018001024a 0x2a641b842098412 0x258c4a942e786c6 0xb6c14d49638776)) (q (w 0xe144b18001005e 0x8241c5496385f2 0x22542ce858d12c6 0x25d434c83f30826) (w 0xb9c35386a508ea 0xdcc1d783bb05f2 0x1152104c36306e2 0x822173c293056a))) (q (q (w 0x2a4a104c05f109a 0xbc0ad44558066 0x115622a838b006a 0x8943688a2704ed) (w 0xbe44b1c59d14b6 0xfec1b883730de6 0xd8c104805f07f2 0x1a8c29286a48413)) (q (w 0x289c3608624944f 0x21f41b183710776 0x145428b86609527 0x189431086c11533) (w 0x2a4c1fa83710776 0x82602f820906c6 0x16b4209896307fd 0xbe441c857b0956))))) (q (q (q (q (w 0xdc41b983af0de6 0x17c1b181b914ee 0x1cdc22346f38412 0x48c25b81d903ae) (w 0x7a40f28653024a 0x85426484c508fa 0x97431384ef0a0a 0xeec31283ed0c2a)) (q (w 0x142c28c86988e6f 0x144434b49638c2a 0x1cdc4b186a70cce 0x1852333c36306e2) (w 0x2a4e23d87378a16 0x11ec551c4c90c25 0x1bcc02f83810cce 0x2a9602682da8ccf))) (q (q (w 0x12ec0ec853705ce 0x26c427b847f0b3e 0x10b4376832b052e 0xfb41b1861d1222) (w 0xfec1fc85a105d2 0x18542f983f50a82 0x48c11781e89567 0x2acc12f8614956f)) (q (w 0xdc41b983bb05f2 0xfd4379884d06c6 0x1894104866700be 0x27e063809e8413) (w 0x12ec18c844b0b49 0x169c4e582e9026e 0x28dc29b89a712aa 0x3f404f80070a66)))) (q (q (q (w 0xebc4ab8a61043a 0xdcc17c81d503ca 0xd64091836306e2 0x169e27c87cc84bf) (w 0x199e0ff81fd027e 0x826104825f00bd 0x97e15a804d05b1 0x8261b187c70411)) (q (w 0xe2c40182d11539 0xb4614d85370136 0x32c1ff8a9f0715 0x2a2c2bd85ad0a8a) (w 0x1bce0ad859d0aca 0x23422189b10381 0x1054040838b04f2 0x81c37983bd0826))) (q (q (w 0x57c545816702d2 0x5c0ef8a8902b6 0xc00c8297002a 0x15942bc858b05a2) (w 0x16742b782e90ab2 0xdc41b982f9075e 0x158c545401786c6 0x14ac2a48019002a)) (q (w 0xe2c222809b0196 0x12dc00b83130632 0x2a5200bc36306e6 0xc3c55240818ab2) (w 0x163c2ce829b0626 0x1400084550102 0xdcc1d782f9002e 0x17c426836306e2))))))))) (q (q (q (q (q (q (q (q (w 0xbe44cf40058412 0x2063608a26802f 0x2042da8abb0d31 0xc3c18c8625124a) (w 0x14f200bc3bb002e 0x145431040818776 0x110c52d888e811b 0x56c1c581af1126)) (q (w 0x540658a8b02be 0x77e2b280030032 0x206040808d0c39 0x23627b847f0e0d) (w 0xb5441c817d02bd 0x6e40468925094e 0x20431242d18b3a 0x15140ef874305a2))) (q (q (w 0x5c1fd859d0af6 0x17c1d78005109a 0xd8c1b8837305f2 0x2062c78558802f) (w 0xb6c55381df8536 0xc3c1c5802f006a 0xe2a168c0010626 0xad40268aa7006a)) (q (w 0xb442ce87430ab2 0x60414742d18002 0x8fc54685410512 0x8fc37e4181900e) (w 0xef632886550c92 0x2a6434a85190cc9 0x60630883bd0302 0x59c102807b0201)))) (q (q (q (w 0x26425784ff04ae 0xe2c22281170276 0xb3c1a08a9d154e 0x60404689b105aa) (w 0xdb429b8743012e 0x16742c285650ab2 0xffc2b7853f0aa2 0xb44174857b0b5a)) (q (w 0xebc1b883bb05f2 0x180a03dc36306e6 0x184413a89190a82 0xe2c0d38345130a) (w 0xa5c00a80cb02be 0x151403d80030032 0xbe4168857b0b56 0xdcc1d783710776))) (q (q (w 0xb4400b862506c6 0xdcc1d7837105f2 0x213402f8209000a 0x4d41d6400586c6) (w 0x2ec54886150896 0xfec1c586110c4a 0x5c00283130632 0xebc1dd82f905a2)) (q (w 0x17c1b1837106e6 0x18e2002c7ad0412 0x108200bc6470992 0x13e425d407b821e) (w 0x1b04262869a812f 0x113435240998b6a 0x29da04cc0990d42 0xc643ea80990372))))) (q (q (q (q (w 0x20f204cc99f0626 0x2a1c4494117818e 0x540af81af0372 0xba42e485370032) (w 0x45c1fd82d10b3a 0x26604c824f143a 0x189c36e84c50cc5 0x267c18983190faa)) (q (w 0x77404b81168303 0x9d63758806812f 0x56c15f81f70715 0x14dc00c8297002a) (w 0xd8c2d280970976 0x540ad41f787f6 0xb3e4d085370032 0x181c34a86d50cc9))) (q (q (w 0x69c0d882751532 0x26e400c801502be 0x7dc04b84db0a6e 0xb3c09b813f0b4a) (w 0x16742bd82e90b2a 0x6041fd836305a2 0xeec1d786110132 0xd8c1b8837305f2)) (q (w 0x207c33440978c4a 0x6060dc84aa8133 0x11f425b88710a09 0x7de09f87d50892) (w 0xf9c13ac3df05e1 0x82404b800485a3 0x191a002c84d00be 0x137c002405f8132)))) (q (q (q (w 0x12aa002c7ad02a6 0x25e25284910356 0x1ff204cc5410be5 0x69c14242098a3a) (w 0x160028a96868b 0x205a1d6c24d0ae1 0x267a1dec1950322 0x7544ab4455928a)) (q (w 0xa3c0e4826289ef 0x1430741c98512 0x14fe11c86f68a7b 0x8e413186f70519) (w 0x72628581c90482 0x15462b5896d0ded 0xa3c14482610ded 0x15ae435894684c3))) (q (q (w 0x5222bcc4b303c5 0x88c2b845858882 0xbcc41c45b5842e 0xc4c3b485f28b93) (w 0xeac30983d7133e 0x185a379c7ad0d92 0x1d40758047134a 0x7e42e88a7e80eb)) (q (w 0x13141c5861f0896 0x164431286150a12 0x17461b18103023a 0xe2c05d80750c1d) (w 0x1d600283630626 0x8ec07b891d05e1 0x13ac277842d0602 0x1d405486250a12)))))) (q (q (q (q (q (w 0xc4c18c861d0ba2 0xf641eb899f0616 0xeac1dd83ed0c26 0x1d637987ad0d92) (w 0x1d211dc21b04f1 0x1c0a03ac6110992 0x114c33145d181aa 0x1bf626486488de7)) (q (w 0x1e122c2c5850975 0x6407e822f013e 0x7541ac81e506e6 0xd8c03a8aa309ee) (w 0x1d631386c9000a 0x188204fc9870be5 0xb9414d40fd926a 0xb96229861e8537))) (q (q (w 0xf1417347038566 0x183c1b984630c2e 0x2a8c35880c7070e 0x1b2403a800506c6) (w 0xd8c173837280eb 0x114c34f4707878a 0x1d603a86268ed3 0x986130819d1021)) (q (w 0x1eb612681ad04f9 0x12ea3e6c1bd0f11 0x184a382c3c30e0a 0x256c31247fd8d7a) (w 0x184430a853d0f76 0x13e412a8584900f 0x16922c2c1fd03fe 0x13f410584bb087e)))) (q (q (q (w 0x1c1c1b745a589a6 0x14a42cc8299057e 0x5242af85650af6 0x80422181950072) (w 0x1c1e1b1838b136a 0x279a41ec29706e5 0xa641b94871852e 0x5242af857b0a52)) (q (w 0x136418a8443032a 0x1bbc0638503142e 0xe1c01b8005049e 0xa6603a86b106c6) (w 0x1c1a377c5c30a79 0x45c1fd83f9000a 0x37a383c075049e 0xba42f9810714a6))) (q (q (w 0xfec1fc86c905f2 0x201c03a836306e6 0x255624384fe9127 0x544121819f02c5) (w 0x4bc4a180670ba2 0x2bc0548625001e 0x1afc128814682a3 0x251c23f84af0896)) (q (w 0x195422986530566 0x544007802d08ba 0x54605780a9000a 0x9ec405822908e5) (w 0x91c26681bd0c3e 0x174408185910c42 0x1bb4007893308ca 0x184c0cfc61d0c2e))))) (q (q (q (q (w 0x15942df87bb02a2 0x1b241b982f90b3a 0xd8c37780a9015e 0xfec1fc83f5100e) (w 0x6f6449853d00ea 0xd8c13dc87106e5 0x201c03a824f022e 0x118c30b45d18192)) (q (w 0x1c1c2e8853d1127 0xfe41fd81bd100e 0x134c38241bd80ea 0x29d42af45d186c6) (w 0xbe44ef87bb02a2 0x1d41b183730d92 0x54629e88070dde 0x16f430f82b90add))) (q (q (w 0xf1430984cd033e 0xd8c1c3807507b2 0x1b241b988ed05f2 0x54437780a9015e) (w 0x201c1b181bd0a7a 0x1334302415180ea 0xd8c1b9419f8bf2 0x2aac2d1897a8a7b)) (q (w 0x2fc14b82e711ba 0x21ec159819f0a7a 0x1ac41b18387006e 0x54403a8807037a) (w 0x5360a682428ddf 0x90e00a8a850be5 0x14ec11480611509 0xdc29481290a56)))) (q (q (q (w 0x90a030c363070e 0x1b2417c806102a2 0x201c0de86b10dde 0x18629e800500ea) (w 0x17f4469845b0c0d 0x18400180bf033e 0x5443588363070e 0x1b2417c81bd0dde)) (q (w 0x6f414c853d00ea 0xb92030c611100e 0x5f40f141299006 0x13fc4f0827682a3) (w 0xb6c2538348833f 0x9dc017810b09f6 0x5cc0bd838b0202 0x21c417380f502fa))) (q (q (w 0x7a40ec81d7024e 0x141b182250da2 0x15ec2d583f500c2 0xba42ad857d0a9e) (w 0x1d41fd83f905f2 0x89450440f5852e 0x98405d812882f7 0x3d430a85410a32)) (q (w 0xf6431283f506c6 0x215c13b40f580ea 0x24440bd86148253 0xf6431280f50dda) (w 0xfb403083bb05f2 0x1d41fd83f907ea 0xfd430e86c90a7a 0x7642e840f580ea))))))) (q (q (q (q (q (q (w 0x3d4309417b85ce 0x5f400c812681eb 0x6f611384e303d2 0x392121c487094d) (w 0x237400a8019156a 0xbe41748061155a 0x17cc03a83fb07f2 0x1b2407a82998a7a)) (q (w 0x95a07ac0050c1e 0x155c2c085a5037a 0xf0c39d857b0b3a 0xdcc0cc84d314be) (w 0xd8c1c387dd062a 0x141b186af06e2 0x6f607a806100ea 0x2ac4172c22512a5))) (q (q (w 0xa5c01b82f9078a 0x3d43588363070e 0x9c40f442e780c2 0x2aa451b80e50032) (w 0xdc17c8363017e 0xdc36882e50f16 0xe1c030807505ce 0xd2607a86b106c6)) (q (w 0xf1413085cf0131 0xacc3b486f30a32 0x104417c829713be 0x9861b183870176) (w 0x119630b84650c41 0x136c295c5690f21 0x13f4281885902ee 0xc3418a85a90952)))) (q (q (q (w 0xf14232857f13de 0xe1c01b834904c2 0x1d41b186b10176 0x14f417c81bd01ea) (w 0x98609381e6837b 0x184c0de83cd0c39 0x12a44808502837b 0x1b221a4c30d062a)) (q (w 0xb9c1b941bd837a 0xf0c0bd42e786c6 0xd8c2698a5f06e6 0x674408818282f7) (w 0x18d43f8851903a6 0xb9c315811d02f6 0x18a4322806100ea 0x1ac41b183870176))) (q (q (w 0xeec07a8005037a 0x184172837282f7 0xd8c1c38037109a 0x60e0de80f50d62) (w 0x18cc2bf834913dd 0xf1431a85191572 0x4741b982f90f8e 0x5ec31681830c56)) (q (w 0x18a432280750776 0xd8c1c380370176 0x3d400281bd0d62 0x18c207ac36306e2) (w 0x6f41b180f50e96 0x159c2d340f5800a 0xe14159858503fa 0xb5a0bdc1d506c6))))) (q (q (q (q (w 0x21c4174818385ea 0xe2c41e80c70a6e 0xd8c27b800502f6 0xfec1fc806101ea) (w 0x110415f417b80ea 0x159427c85990976 0xe142c281ff03fa 0x6439a419d87f6)) (q (w 0x31c1b981e705f2 0xfec0bd819d0716 0x13dc0ea800507f2 0x3d4030807506c6) (w 0x15b412a8842800b 0x640bc85370a5a 0xbe44a981e70a02 0x1d1435880c706e6))) (q (q (w 0x13dc0ea80dd000a 0x3d4030807506c6 0x1414c809e800b 0x161b1837101ea) (w 0x28400480d50171 0x1d624b84ac80c3 0x1b5204fc47f0fb1 0x37a05cc96d0dee)) (q (w 0xfd435740f5820e 0x67623589fc82f7 0x74e27281bd89aa 0x271214cc19509fd) (w 0xc4425342e592f2 0xb1417842e78956 0x4a612881288693 0xd8e11387751179)))) (q (q (q (w 0x382232c1ad0485 0x6438544978096 0xf541e1870089b7 0x13de10a882a8787) (w 0x267227cc3550861 0x13643e4453b8576 0x9241d6453d87f2 0x153e00981e8875b)) (q (w 0x5222c2c4bd0c4d 0x4944d341499436 0x12fe25f861e8b4b 0x15fe1c480bb0afd) (w 0x185a2d3c4c30c25 0x8fc30845a988be 0x44e089895c8b57 0x3822e8c13f1281))) (q (q (w 0x7540ff835902aa 0x2adc2dc462d818a 0x191628586268c6b 0x1f22358c5170c41) (w 0x40c06f46c9895e 0x1bb61eb83708dab 0x20e2377c1890c69 0x16940f146f38662)) (q (w 0x1c1e17b88388e0b 0x2a1239dc04901c5 0x844122474580ba 0x1da614b85328423) (w 0x16d23c8c4fb0951 0x48c0f147bb835a 0x1fc6026815c8fb3 0x61a011c023060d)))))) (q (q (q (q (q (w 0xe4401341878612 0xc1e1ca8a12804f 0xdda184c1430ef1 0xf94275839f086a) (w 0xcc55447798a26 0x20ae11989e2900f 0x1cd619c80550e69 0x12a241ec0ff06e9)) (q (w 0x16407247078e0e 0x121423f89b69087 0x234e0bf84a6909b 0x1cd616b873505b1) (w 0x79a476c10f0839 0x1c3c0784901824a 0x250608788c08e1f 0x15ca4a3c13f03fd))) (q (q (w 0x1dd24a9c1b5035a 0x85c0f2495784e2 0x26160ec81e692f7 0x37a4c3ca5b04f9) (w 0x1430c499d817e 0xdfe012837e934b 0x1cfa373c43d0dcd 0xcb416985cf06d2)) (q (w 0x1bbc40849a780a6 0x25f420f46ef842a 0x9e43dd827c936b 0x49454547bb94b6) (w 0x27162288616936f 0x272e0be81730955 0x1bbe28c86ef09dd 0x296a4efc32d0b9d)))) (q (q (q (w 0x8a42b849e1836a 0x278413f49e38432 0x13641d949e184f2 0x15c21d9c3f906d2) (w 0x16d24f3c21d045e 0x1eee3dd89e102ca 0x282c0bc820514a9 0x7fc4cb86b70322)) (q (w 0x3140ea835913d6 0x3140ea83591112 0x1b9c21e89970c22 0x7a40b9827e8dcf) (w 0x1b9c2f948898446 0x27be3ed82f08dcf 0xe324fec9790335 0x282606481ff0072))) (q (q (w 0x1cea505c11504f1 0x8a44c3473b8186 0x1eda4c3c9e10372 0xbb420547b78332) (w 0x84c12242ed85d6 0x284e1b48388848b 0x11bc5264a1b87f2 0x137419c84ab0952)) (q (w 0xdac50844dd8b42 0x107c42088729423 0x4dc3a048739382 0xa4449c4a2784aa) (w 0xfb44888614949b 0x2956486861294a7 0x40c31087cd0b21 0x29562668a548f9b))))) (q (q (q (q (w 0x12a408b84fb1421 0x8740dd83410b4a 0x19942f0862b0cb6 0xd6435b821511ca) (w 0x18a437786488c57 0x8544b184ee8ddf 0x1a437786b70c56 0xb4078806300ce)) (q (w 0xf94266800f0dca 0x2c40558a550742 0xe84076462b8dce 0x1b9c52a862b0dca) (w 0x239430a462b8c22 0x294c36281e5042a 0x295405d83a107ca 0x18ae308862b0dce))) (q (q (w 0x284433381910ae5 0xdac06389a1022e 0x1adc0bc81d50b4a 0x324425466786b2) (w 0x199e0ea86670193 0x4f41c185330119 0x223c28081fd022e 0x49433382531326)) (q (w 0x1872046c1d506b2 0x20421c1c44d0c56 0x18ae146828f0346 0x2142333c3e106ed) (w 0xc8c25646e5845e 0x7d43ac88e88647 0x212e0ea89468ddf 0xf84274892b0815)))) (q (q (q (w 0x102e24a89350a0a 0x18d2274c4b5070d 0x102a31ac0df0186 0x8e44088263039a) (w 0x102e20883810482 0x23a62ed833f0c2d 0x20440c481090c69 0x102c3f9492b842a)) (q (w 0x4ae09581ea8817 0x5be0b6816f04d5 0x1d24a3c0b3103d 0x1d611c8811039a) (w 0x23d24c9c0b303d9 0x414484426984d2 0xa7e1d1829e91eb 0xf941d08ac71221))) (q (q (w 0x184a484c93b08ee 0x91252ac2150d6e 0xf94378891d11e2 0x4fc159879c848b) (w 0xe8408e893e8f3b 0x204424c8268923b 0x842134c3e50de2 0xe84213832511e2)) (q (w 0x11f43e042118812 0x98c32085cd0a0a 0x26fc06286b7098a 0x11f44ff45cd8dba) (w 0x98c329850503ca 0x173400b864b098a 0x132436e89bf09ea 0x1d3420188e10be6)))))))) (q (q (q (q (q (q (q (w 0x24ec37882151212 0xd2c213401787ca 0x91410882f08b9b 0x2de05080b68423) (w 0x24e2122c8150ccd 0x71c40846418e2a 0x1d3612985708dbb 0x181240ac24712cd)) (q (w 0x278c4e749098212 0x273e1e884209273 0x6a413e49ff866e 0x24e649c824d0353) (w 0x17ca205c40b0c29 0x8a40884a5f8212 0x21044be83470e02 0xfd443d841f1382))) (q (q (w 0x6a612881a88223 0x1c12205c40b0c4d 0x7540648a1104a6 0x32443c85a48e0b) (w 0x754508870503c6 0x1fcc03a87968193 0x61400d407588ea 0x1d430a40918122)) (q (w 0x1b041dd841b0656 0x189a03ac40b07ea 0xcac25682f10926 0x85413f8421034e) (w 0xfa41f08475021e 0x11d427686c10776 0x6141fa88ec830b 0x187403a86c10776)))) (q (q (q (w 0x72c042801a80eb 0x98c24c8504830b 0x20420f1c2411022 0x6161208239030a) (w 0x242423f81090c0d 0x26cc2ce440b8dce 0x124e13f89e10942 0x167224cc199094d)) (q (w 0x1b064e089871082 0x17e2382c0750c41 0x62431a83770746 0x192432588110542) (w 0x1d8410a84c90d6e 0x4644f488c690f3 0x231e32485df0c96 0x1bf243cc8790c21))) (q (q (w 0x196c46b86df0d7a 0x1d8426f8879047e 0x464499800e8dbf 0x1bf649789e90746) (w 0x24ac35b860d0cb2 0x19e42f8823f0c8e 0x1d841a186df0cd2 0x2952323c215083e)) (q (w 0xe144ea46df8992 0x4fc282847d0faa 0x1b7e36f861088fb 0x1b7c43cc23f0c29) (w 0x1c14323838108f6 0x78c17846478c1e 0x10741f686df8c2a 0xfa41c0841d08f6))))) (q (q (q (q (w 0x191e32383bb07c2 0xe1a46bc2150d6d 0x12e436285b9006e 0x12ac0f28ab7031e) (w 0x17e220cc419094a 0xcf42648835118e 0x43420c841b0656 0x13ac23489bf0212)) (q (w 0x233241ac239042a 0x20d41f6841704ba 0x235c30a84eb08d2 0x185212ec4eb08ee) (w 0x976313825d0b56 0x78c4e181850bb5 0x106c3cb83e90656 0xe0408686df07da))) (q (q (w 0xfa41f083bb0206 0x191c12e86270c2a 0xb8a0c2c60f0e0a 0xc9c15083a300e6) (w 0x270c2ed861714be 0x106c195810d0702 0x106c19e83bb07da 0x14120f1c3bb07da)) (q (w 0x78c47b828b11b2 0x40c27784ed08d2 0x23dc23e861e83c7 0x13241f68613098a) (w 0x183c27783bb083a 0x1c1212ec615030a 0x185412e818503c6 0x1bf42f941858c4e)))) (q (q (q (w 0x78e30986170bb6 0x1fb43e4820f04ad 0x32431a81e2841f 0x1d943b0841d0776) (w 0x204410a818907ea 0x46414641e38c42 0x183c0f1861084af 0x71412b41e3847e)) (q (w 0x95e0f986130f96 0x79441c84b311b5 0xf4420c83c1156e 0x90412b425d87ea) (w 0x1dd427e42579022 0x8541fa82570816 0x8541fa80c9047e 0x78c11f860f0c22))) (q (q (w 0x3a0f1c075030a 0x27a433382e30692 0x95e039892f053e 0x196c15080050dd2) (w 0x1f24258857e853f 0x78e0f18614864f 0xfa63e484b10d51 0x102e15083a306ed)) (q (w 0x106620e83bb09dd 0x106223ec113068d 0x10660c281e307ea 0x2361fa808d0191) (w 0x184c08185d703e5 0x1842064c60f011a 0x299a064c0c9128e 0x32452f44c5827e)))))) (q (q (q (q (q (w 0x78c0c280750c42 0x167203ac6150832 0x107c4e0884112fa 0x9fc13c81af14b6) (w 0xd2417140c987ea 0xa841d18256830b 0x1d4419860e83c7 0x1d40878705042a)) (q (w 0x129c4b3841c84af 0x13b427784690776 0x10660cc816a8693 0x9f412383490c4d) (w 0x1d4307810f0372 0x1b0212bc70504ae 0x43c1fa841f0662 0x1d438282570c1e))) (q (q (w 0x6d41d640758c3a 0x39212bc27f04f2 0x21645114349934e 0xd24088c11104a2) (w 0x1eac2bfc9c1083e 0xe0424d85070c6e 0x1edc27845d7821e 0x9fc511821513c6)) (q (w 0x440804635821e 0xcec37c401181ca 0x9fc31a82150b3a 0xcec4e74101821e) (w 0x25f41a4847c8c6f 0x42442089c1083e 0x142c23d434987ea 0x181a323c38108fb)))) (q (q (q (w 0x29f21a4c87d0692 0x1b1450446c19422 0x1b0650885370d82 0xcee19d83d10835) (w 0x1b7e43688dd01bd 0x42431b86e985d2 0x17ea37ec60d0df3 0x21f437e850b0df2)) (q (w 0x210444c46f989be 0x3244da82290352 0x26d2064c10f07ea 0x6bc13f46fd87ea) (w 0x64410747058452 0x1852107ca670fda 0x1d9620880750a2e 0x78e33c81e30be1))) (q (q (w 0x83a14fc29f0bc1 0xcc42be8583098a 0x1eae20e83c1083e 0x19c404684cd0c95) (w 0x102c4a387610c7a 0xa7c28581e30f56 0xcac31087610686 0x23620e841f0776)) (q (w 0x1d5416b80550539 0x59441c41e3867a 0x78c15980970922 0x15bc2bd858b0b8a) (w 0x148a04bc33d1362 0x104426886470e6e 0xf0437c408d811a 0x1144302429f883a))))) (q (q (q (q (w 0xa7c3d586e90bfa 0xd241e0833d0662 0x23426f841d083e 0xfcc1f786f8853f) (w 0x1d94046829f07ea 0x23620880750c1e 0x2344e083811525 0x152a046c41100ea)) (q (w 0xe1c41184b903ca 0xf0407f8097055e 0xcf420d83bb0676 0x251214fc00509be) (w 0x640af8a8b0362 0x1ad429b8055104e 0x159417483e906d6 0x7e421943498b3a))) (q (q (w 0x209c00c82cf02be 0xe2417486c100aa 0x972167c31f0692 0x2cc308425d81fe) (w 0x11c12e80eb0867 0x32c001829d104e 0xd241c480bb059e 0x162c2a481e3056a)) (q (w 0xcec1e0856f0afa 0x374081800509be 0x78e18f833d0836 0xa4423481210875) (w 0x16c3fd84ab02be 0x78c14f415f8376 0x142c307808d0d62 0x142c23d841100ea)))) (q (q (q (w 0x185420880750702 0x78c52f808c83c7 0x1d4358861483c7 0x279c0f2425d8822) (w 0x1fdc2ce81990c22 0xda44d686b509fa 0xa8419d84b90962 0x25cc107429f8746)) (q (w 0x11fc26286ab1366 0xb3e228861e856b 0x191430b829f056a 0x78c307825d0676) (w 0xe0423e841100ea 0x297c30a841100ea 0x1d8407e408d811a 0x12d42b5838c81fb))) (q (q (w 0x189a0f1c6a90566 0x23407e860f0192 0x25c31040fd93fe 0x1426f89350c1e) (w 0xfbc1f983f513fe 0xe0407e847b01fa 0xcf453c847a812f 0x25c1dd8421083a)) (q (w 0x25e20880750702 0x3f61f783c10839 0x15cc12ec8390931 0xcc413e82290432) (w 0x107c0dc8833105e 0x141c33c429f9382 0x270414f86730192 0x185a15ac0fd09be))))))) (q (q (q (q (q (q (w 0xeec1bb4097812e 0xd261d182a1083a 0x11f62088a7900e9 0x1246136845b0a45) (w 0x9f4114825d13c5 0x183c0dc88330b3a 0x124423e86370453 0x3f404b834907e6)) (q (w 0x104403a84d109be 0x21b42e74097811a 0x19cc3198607065a 0xd262eb85f484bb) (w 0x183443689df0569 0x97428383490192 0x3264e0841f01fa 0x32412ec45b0c41))) (q (q (w 0x23404b841100ea 0xba446e80e28193 0x38e4ff805d10da 0x141c1a486790c1a) (w 0xad61f983f501fa 0x19cc31980e30c0d 0x116c1f980fd056a 0x104403a80c90c42)) (q (w 0x3d203ac08d012e 0x282c106801111ba 0x6b40da89e30e02 0x17d4417859d0c6a) (w 0x10741dd863701fa 0x137c14f841f0662 0xfcc114401181fa 0x3f403a86370022)))) (q (q (q (w 0x4604b808d09be 0x46008810f0119 0x106c03ac0ff0d6d 0x20ba046c761067a) (w 0x25e20f841d0782 0xa3c14681a51021 0x73c03881190126 0xe1c01b80ca8193)) (q (w 0x12e40ec86c50a92 0x3fc1e081e50afa 0x28e42d040cb8676 0x78c25883690ac2) (w 0x1eb44f140e38d52 0x1852106c59d04ae 0x11743104229821e 0x4214fc0110ec2))) (q (q (w 0x23431042b588ba 0xad4008814f0c22 0x23614f810f0c2a 0x159c0f184530d35) (w 0x1d8419683c105d2 0x54c20f841d1382 0xe1c15780ca83c7 0x106c07f81e50972)) (q (w 0x53c30840cb867a 0x170a14fc011029f 0x32c14f863b0166 0xad40f1810f0c42) (w 0x185c04680dd0022 0x170a046c01108c6 0x29a2059c6430dfe 0x5414e40c7818e))))) (q (q (q (q (w 0x2252065c2db05ae 0xb5c17c80cb0b1a 0x188419e84210e06 0x234008800508ba) (w 0x43c0e4861483c7 0x1ecc0f181030022 0x224c008408d811a 0x1af42f9408d811a)) (q (w 0x7260468a5f011a 0x1ff20f1c08d0be5 0x188214fc1e30992 0x26cc2bd42b5856a) (w 0x189c107847f0b02 0x107c4e082b50662 0x187c107c29f0392 0x1aa214fc08d0dce))) (q (q (w 0x13c29d433b8da6 0xae407e80e5068e 0x107c4e080df017e 0x1bea027c1e30676) (w 0x6b450581e50b0e 0x1e2411280970942 0x1b4c1c3804f083e 0x187c14f861103c6)) (q (w 0x2a8a027c08d0dce 0xe04046c47b0392 0x118c325404f809e 0x440e482b50ec2) (w 0x38c08840bf8992 0x83c4e081c90cb2 0x78c0088153017e 0x3f6123814c81c7)))) (q (q (q (w 0x250c088c2151416 0x26cc1378100829b 0x1bf423f84930fda 0x2ec0a6865901c6) (w 0x10744e080df0776 0x4405f820f083e 0x2fe02781e30392 0x2fa071c1c90c25)) (q (w 0x198a046c381011a 0x44027808d12b6 0x1a8205fc01108a6 0x40626484cd0afe) (w 0x37c05d811109dd 0x40424d84c90a46 0x2fc136841d0776 0x2340f1841109a2))) (q (q (w 0x46008804f01c6 0x38c00884c908f5 0x460f181090702 0x7a40ec80c30f09) (w 0x8940f280df1112 0x2362a780e4809f 0x187a027c225009e 0x38e30b80bf8f3a)) (q (w 0x1872080c2b30ef9 0xf944ba41118022 0x293416b414d8222 0xe8421881c98656) (w 0x78e15983e5023a 0x1bc44df84770421 0xfa2107c3e51276 0x534233426f94a6)))))) (q (q (q (q (q (w 0x146430a414d89a2 0x83e10785fa853f 0x44415ac3e511c1 0x152c306414d829a) (w 0xd1e42288028677 0xd2625783850889 0x3141278aaf1431 0x11f61b5899a8783)) (q (w 0x1f02027c107009d 0x5a061c0c30576 0x83e107801784d2 0x474472853f0519) (w 0xf9410786690c1a 0x9a600889630222 0xaee33088f70d31 0x24744888245081d))) (q (q (w 0x83c334860d0742 0x258c13482bb07ca 0x1bc2134c0110702 0x84215dc3e511ae) (w 0x11dc1f286f10a12 0x17e2108c93b08f2 0x9b415d82110992 0x53413481110c4e)) (q (w 0x1f040fc844a84d3 0x13fc25789948577 0x11fc15d440f88fe 0x118c30b82b30c42) (w 0x11e6134814d08ba 0xc9a0f1c51903c5 0x78c332864914a6 0x118c30b83a107ca)))) (q (q (q (w 0x11e42f9814d08ba 0x19ca23cc11104d2 0x185a0f1c66503c6 0x11fc27f84af132a) (w 0x53422e846303c6 0x9a408884790be6 0xb5c14a853283c7 0x10a419585b51372)) (q (w 0x22d41598a1f07da 0x93c08b87eb03aa 0xd243f641178446 0x45c339847f0d7e) (w 0x7543e681e512f6 0x12a208bc24f1246 0x10a44e4832b036a 0x1f0422583ed006a))) (q (q (w 0x92c32a847f07d2 0x112a1a4c2b304a2 0x188423f87c1118a 0xe840a982b30692) (w 0x10a21a4c617048e 0xacc50f83ed0392 0xd2430b83a107ca 0xe841f281170f9a)) (q (w 0x11740f1826908c6 0x202a08bc14d0222 0x157c0da857b08de 0xd40e4c1471392) (w 0xacc18f87c10896 0x944125847f1366 0x45e08b85f283c7 0x258c107833b00bd))))) (q (q (q (q (w 0x199202fc011000a 0x196a107c6430172 0x83c137863d0172 0x11741f2811700be) (w 0x53423181110742 0xe8419d880e80bf 0x93c20786208173 0x9be478863c84d3)) (q (w 0x9a405981e3081d 0x9b410880b904de 0x54c002846300be 0x44422e83e5022e) (w 0x185202fc5f3029a 0x189c0088963002e 0x13ec3e040178222 0xacc06289eb0d72))) (q (q (w 0xce402982da8167 0x51c2af857b0a52 0x112c25784ff0322 0xc7c06189b3132a) (w 0x5c059862108fe 0x11740a982b31322 0xf944708616802f 0xe3200bc111002e)) (q (w 0x31450c87c109f6 0x185448c86108167 0x17c00b811107ca 0x14242924017829a) (w 0x266205cc3e50d4a 0xce42d782db0ac6 0xda4224899f07fe 0xacc35c8803096a)))) (w 0x22f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,220453289377796),(8,1139527811834060887),(11,76473044552232449690230848),(13,62871669684270893737582734),(17,13221855373),(19,1139534415213011077),(31,999917878961578119),(39,391848905266233369),(47,76473044552232449690230808),(48,954863736451145863),(58,51130982113313),(61,53332488618049),(64,2662693),(70,270245116848054277),(71,7047444454062500708488),(72,62871669742819887916654734),(75,1837530776884461600),(76,106113677393944),(79,572024780225306694),(81,12483518613),(89,4685936913317299150873),(90,14295670917),(91,810731505945059460),(92,76473413541207698488295478),(95,8485894127209840713753),(97,495452589698260999),(99,1787976884513071108),(100,77380587444692400922108049),(101,11953868506118054551622),(113,8486403041664314974233),(122,4362280982),(126,76471531784143406464417855),(128,3800421132488487018521),(136,1139533865322225751),(137,53329065615377),(139,171521090362919347482925012585831091994646),(148,572024227247915055),(149,103366241132713),(152,12617949357),(164,252558206272996199300352745478),(166,9335088446320591970391),(167,959372834844647476),(168,490925348289396781),(175,508950743257260049),(181,4648863265240792809516),(183,139650796011693),(189,572025878663061566),(192,508966136890007593),(193,418877101442646084),(194,539807146797449369332682391687),(195,15905980557),(201,30239925592079),(203,77380144799410671112683673),(206,37783101318059662709833774),(207,7423676388582859890083266424193084),(212,571992889958408224),(217,84023517582450822507331602),(222,37783470270965980770811950),(228,1416251144852178889406417382763994098576973830),(229,106115355779217),(230,132504104681649),(233,309519165997553764118347333678),(239,1319596477093814276),(249,9664471073),(251,77380661294669605875671081),(260,8892344059559316725920),(262,34155475169369098644021280),(263,626470203729375322475919310900),(276,12885696545),(285,562985691710447648),(289,572019282331172911),(290,9445872497405992829141),(299,14905478154053365456928),(300,1432213955031851062),(301,4648867771589467684908),(302,1646704),(303,391853304319385607),(304,10773137257317372592132),(305,140200686117036),(314,1139534415615606988),(317,27203967257159742351622150),(332,572024227046481959),(333,1459209714809741316),(335,141304224555072),(346,139103322153161),(349,4058747614811174461495),(359,1646694),(360,139103322218702),(370,279805279438555332391464910852),(371,62129655373872),(372,224306412503116),(374,123160269340877),(387,968391028141875336),(388,56628540219439),(395,38387453479846891496267846),(398,968384434159108228),(399,572019280922140745),(401,77380144857966263838302384),(402,1153061706366836926),(403,6752080350259691896919),(418,869299194304921649),(419,3800421132488084480022),(425,123709689569481),(428,3691421732),(429,77380144799411771630887057),(433,68726725025845),(446,7859195780443304616061),(447,8117540287062857785477),(449,9335092949921024442455),(470,1819489987813892140),(471,6376087637),(473,572007736318550042),(478,69827377356839),(480,4685936913316963606553),(481,37782363340203724858834988),(484,436895898468458528),(500,4685981958111276752969),(517,120960574890137),(524,4649079440771954163756),(537,117108257234996),(540,136903493329049),(554,237713202851774116047855476780),(562,572019282331312175),(573,139652338819167),(574,51682885181459),(587,40133852315655),(591,477901680581208801499799199793),(607,2039910),(610,4685981958111276490793),(621,382838957232398341),(622,980486898678163469707078221865),(628,54432134520902),(633,1153060607928934588),(635,869291495843684413),(636,77380144799410672119685280),(640,69825297096763),(659,213856219611140),(660,216055242866692),(661,2361467000100808409132),(662,218254266122244),(663,50583239565348),(664,213858904293420),(665,222652312633348),(666,3318039),(667,224851335888900),(668,53332622876704),(669,31133160660864922755940356),(670,572019281995980887),(672,106113677860960),(673,3186967),(675,3252503),(678,3350807),(680,9335065917328211648672),(682,3219749),(683,3252517),(685,3350821),(686,37936372719621),(688,3252519),(692,216057927548972),(694,217707194990636),(695,213861052039244),(696,222105241501740),(697,224854020571180),(700,67623992074276),(701,216060075294796),(706,2039934),(708,882795695307456572),(710,3252549),(711,3318085),(712,123705863905296),(713,3187015),(715,3252551),(716,3318087),(718,222657145061452),(719,26643054691),(720,217709342736460),(721,27381252195),(722,314454301432251563378183651334),(723,2039862),(724,2039880),(725,139101174472756),(728,3318111),(729,2213848004917117108228),(730,1819489987679658030),(731,3187055),(732,2213848004917117394950),(733,140202833862860),(737,12148088980),(739,959350843269857414),(740,37480722203630075017469996),(742,77379554490089514531938505),(743,232759931426677612220204130308),(744,3800452665381587591190),(745,77380144799411771899838671),(746,508966136420106257),(754,7822068058931142991945),(789,9445872482559699771552),(790,391843407708102681),(795,62128917159968),(799,1639378441399410732),(800,9335065931074456166606),(819,1139531116745236676),(852,463922444504809545),(854,689131017068421254),(855,69827377741886),(857,68725181653069),(858,69825297276990),(859,4026982453),(860,463922444504735766),(861,2576009637332894140240437096529924),(862,47832447057945),(863,572024230469492798),(865,67624126308374),(867,34088551882774),(868,572019281996046430),(869,99516071190662),(870,1013428127551529110),(871,968391031363379333),(872,4362510386),(874,10804731926),(875,990910679572979865),(876,192970331111500),(877,7969862718693315772512),(878,1139543209829441713),(879,1842020079102066713),(880,77077323035185857238147232),(881,977365238222078024),(882,4648867771589669068846),(883,127005673848919),(885,1153060607593291957),(886,5704925261),(887,53332152868889),(889,307043285919005528165165137964),(890,3172948079714691497988),(891,106115355779241),(896,3320765255823988736044),(898,35737148137504),(899,307043285955953059507911131180),(900,77380587521269540660576461),(901,46733808074805),(902,118207768879236),(903,7969817686545534091396),(904,68727664771125),(905,69827377766453),(906,119861063303365),(907,118761551634580),(908,117108257235078),(909,508942496181854240),(910,7969898751338826875025),(911,69827377725500),(912,571992890495336480),(913,990911779286196430),(914,571992890495352870),(915,869298093920936096),(916,5570527285),(917,201766424133708),(918,33854018585810625662386222),(919,4685909891719199383577),(920,38387195238940657437827113),(921,900803498021822473),(922,2292135137996457148764911801876486),(924,3320792278522472734724),(925,391835709717291015),(926,32989040255012),(927,572010484829143110),(928,34088551882790),(929,3320765255824928448516),(930,40136536825881),(931,69827377856604),(932,571992890495377446),(933,6510256210),(934,14905541203348301398060),(935,5570469924),(936,68725651284021),(937,508960090381426720),(939,4169401049959085973529),(940,100061396803607),(941,4685909891719534927897),(942,30240126844950),(943,563017031214399533),(944,508960090515644448),(945,38388007008284184792236081),(947,391858252256043033),(948,14942245545809868374022),(949,33854018585804027250196524),(950,563017029805252677),(951,4132561606655657492524),(952,4132561614353581309996),(953,436899746289025041),(954,8254881845),(955,508960089106333764),(956,139104932864213),(957,68726725247061),(958,328801260268757017),(959,106115557138606),(960,68725651431484),(961,6510256196),(963,900799097895395409),(965,69825297104947),(966,122602056810528),(967,247715573369208839),(968,4685981953712290521136),(969,117651435364375),(970,40134322102277),(971,139103053717710),(972,572010484829126688),(973,391851654179504150),(974,3800421132487614603289),(975,68725651243059),(976,68725651243061),(977,8389042226),(978,8389058613),(979,131954817900625),(980,120960709206217),(983,563017031214342189),(984,648580475258634272),(986,12147916933),(988,35738154827801),(989,14905541230836763238432),(990,328789163828887577),(991,60480052420678),(992,495452589698629654),(993,9445602264933125587089),(994,9445881489759759761553),(995,8389304402),(996,572024230469492830),(997,106115691372716),(999,136901412061238),(1000,38387490413869084560539692),(1001,3800452665382795665449),(1002,495452588557656105),(1003,1148550409084117152),(1004,270245118056177705),(1005,77380587521266241387438240),(1006,69827377872990),(1007,77380144799411771631329440),(1008,77380144799408473029337248),(1009,118761551339668),(1010,508946894630887441),(1011,9445602264932722991264),(1012,508963389319012425),(1013,56630687752199),(1014,572019281996005438),(1015,103366240837765),(1016,328789163828887559),(1017,140754468872380),(1018,8855473099851636269140),(1019,972894630655205529),(1020,572025879736934494),(1023,6235720156976914792583),(1024,9372026932528314458153),(1025,463918595878494230),(1026,495452589698654246),(1027,342312608973602825),(1028,100615380787239),(1029,572019282331623472),(1030,8855337958878606925848),(1031,1139534415280119956),(1032,139101174472878),(1033,972894627433619589),(1034,1153061699789250623),(1035,69827377872958),(1036,1135007166018068534),(1037,1135033556780195901),(1038,1135017062092513341),(1039,139101174407316),(1040,968391031027835033),(1041,8117526740522062389318),(1042,4169401060404647960601),(1043,508960089106317320),(1044,1787959290313760772),(1045,8389304373),(1046,69825498669118),(1047,1837530776884428881),(1048,19042611016973841802141704),(1049,508942496047636512),(1051,3173083187703512612868),(1052,4575283472122610548780),(1053,6174761045),(1054,46733808082977),(1055,34088551653395),(1056,69825498669088),(1057,40134322102289),(1059,65289669037080275546341511),(1060,69822679752751),(1061,463901001746030614),(1062,314470926228392185669124931588),(1063,508960090381459488),(1064,4648867771589669011500),(1065,68725651243067),(1066,8389361723),(1067,69827176046639),(1068,69825296998447),(1069,1148557009039663292),(1070,167679415926828),(1071,33852284393686771224117264),(1072,33853465129440271045066768),(1073,2576143337577404545406726624821264),(1074,463909248687333417),(1075,68725651152941),(1076,68725651284027),(1077,56631425687559),(1078,22542136057861),(1079,463924644064911433),(1080,27203967239142594794635270),(1081,14610393316863263711264),(1082,139101174407332),(1083,787368252881775604444546121774),(1084,139100905971776),(1085,69825297129531),(1086,1157494381789184064),(1087,360328107062009881),(1088,572024229395554336),(1089,572025876515348512),(1090,40134926139417),(1091,247720521641435143),(1092,35737685041184),(1093,972895727079120967),(1094,972895723387936791),(1095,69826370846779),(1096,4132561614353581310013),(1097,1384520),(1099,972894630990749843),(1101,463901000940683272),(1102,67103352950408151892246566),(1103,999917878961037335),(1104,68727664771137),(1105,1824027674583752780),(1106,1783495277937418316),(1107,121502545199136),(1108,68725987065888),(1109,981902929958609095),(1110,562985690770808864),(1111,972894630655205523),(1112,126452360945775),(1113,12027664488512367419431),(1114,463906499438460975),(1115,463901001544548359),(1116,2089231806845254059076751080964100),(1117,56631426162767),(1118,563017030878896181),(1119,53332622876737),(1120,571992890830938144),(1121,100616454529047),(1124,77379554490087314904653984),(1125,7969898762884168753285),(1127,972865490711117959),(1128,490917101146767368),(1129,508967235126427693),(1130,55312156700034667538595903),(1131,12684025909),(1134,1842020078028251140),(1135,161084493905996),(1136,123709823819977),(1137,563000535318634528),(1139,53332488618009),(1140,109960827248721),(1141,53330676228118),(1143,9445881516150320775343),(1144,1013430876733087897),(1145,1080973868241920017),(1146,40133852315665),(1148,2140029502325107499012),(1149,77379554490087314904318097),(1150,118761551667348),(1151,572025878461554743),(1152,29140413915141),(1153,4686022496006085025847),(1154,8302007727800557535380),(1155,8191327264457945718919),(1156,1035911484024823841),(1157,4686035998007800373303),(1158,4362526773),(1159,1139528917520589001),(1161,572025879736934462),(1162,968373436022988947),(1163,1139534415481462938),(1165,571992890830938160),(1166,77379554481078466382405785),(1167,563017031214440493),(1168,571992890495352854),(1170,508967236401635369),(1171,53330676531260),(1172,534855084371945943980223701127),(1174,990910129817165977),(1175,117111478493331),(1176,7969898751338826875015),(1179,68723436593188),(1180,1819489987276906528),(1182,117110136406169),(1183,9445746396616225054880),(1184,572010483352567863),(1185,12617949353),(1186,38386715538020300621275180),(1188,4612235519709502054470),(1189,83569393803297),(1190,110016271317448633482649637),(1191,792726454291046533),(1192,563017029805056045),(1193,1842034374364053553),(1194,572024230469156911),(1195,553978492522766369),(1196,121504558719036),(1198,22542136057873),(1199,9335065929424987136153),(1200,118211795820692),(1202,490936345016475718),(1204,1148524020670898357),(1205,572025879535558743),(1206,106115422920873),(1207,1677860872),(1208,423386197419933721),(1211,508960089911697440),(1212,62127776063527),(1215,7969754636150751002757),(1216,1139534415213011092),(1217,1153060609002791125),(1218,3557064723),(1220,117110136447123),(1221,40134926082070),(1222,391853303446970393),(1223,47833453633555),(1224,463918595274121235),(1225,117110606307481),(1227,47832447000584),(1230,47830903496723),(1231,4649011904371877331020),(1232,47832447107091),(1233,563017029335531597),(1234,1736791),(1236,7969961813278951940243),(1237,8301994206003069091976),(1238,572019281391935567),(1239,1139534415213011140),(1240,37480869867659605177909324),(1241,69826371084375),(1243,727939572700690847966047551493),(1244,38386900045993434027507756),(1245,4027015221),(1246,123709689569425),(1249,1008928926910300366),(1250,1892424),(1251,136904633532488),(1252,17531416839961858464342022),(1253,62127776047141),(1254,508967237542551600),(1256,436896997912944708),(1257,68725987065921),(1258,495452587550883862),(1259,495452587550908438),(1260,572013781216305199),(1261,77379554481079565961142425),(1262,572024230469533775),(1264,14905541230836763295776),(1265,222105711386670),(1266,12147957893),(1267,222105442885678),(1269,391847256133115929),(1270,9371909829592087273534),(1271,633901772974222062692798636192),(1272,459421593857802316),(1273,463904850171043881),(1274,53332018855968),(1275,53332018855953),(1276,53332488618001),(1277,29017540449518823783596048),(1278,34156213048131548558516238),(1279,53331481927712),(1280,463901001410486280),(1281,4685972946511357853718),(1282,8301994206003068993669),(1283,7969952794534355206277),(1286,549493036447842323),(1287,1787996129121157170),(1288,51682885427219),(1289,51683154124822),(1290,28715308994614063085436932),(1291,572008833883758630),(1292,391851654649405465),(1293,69825095983126),(1294,4685936913316963606569),(1295,4685936917166730846270),(1296,31131795439656287464644612),(1298,4685936903971114770473),(1299,571987392802971689),(1300,1004372540053184550),(1301,463904850170945558),(1302,328789163828871193),(1303,69827377856572),(1304,4686036006804967137335),(1305,17531453733450004876681220),(1306,30238717452307),(1307,3136315827283694764036),(1309,25993897608793307228454916),(1310,69826370871355),(1311,360328106927792153),(1312,283753167957860360),(1313,143617668984422448746939432964),(1314,508942496182009897),(1315,68726725271643),(1316,15053106176229332729888),(1317,68726724976693),(1319,27203708975711765798461486),(1320,62129789599789),(1323,563017031214809165),(1324,52232104517700),(1325,1819524072808636460),(1326,4685981961960171290686),(1328,30240126869509),(1329,292763115588943889),(1330,67627347927078),(1331,572019281996005414),(1333,56631426015279),(1334,508950742452011053),(1335,53332018733109),(1336,10773146266165894774788),(1337,47831507476487),(1339,62128782958640),(1341,563000536124137532),(1344,572025878461669447),(1345,572025877991931983),(1349,88859811120683203371794438),(1351,22541666271239),(1356,1157564208629153856),(1357,68726724984891),(1360,572024230267854903),(1361,2089014),(1363,10773132748769539981316),(1370,51130847756321),(1371,3557138473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600761,get4 s2600761 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600761 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51e14a805305b1 0x5940d6870708c9 0x13e0a9804e82cb 0x5320f1c2510391) (w 0x13e02f8017009e 0x267c2d681470a51 0xe341b4831907fe 0x3143f587670f82)) (q (w 0x45a0a3c9910566 0xacc3e084830902 0x85407e8278822f 0x2ec08387591286) (w 0x51c05c8611022e 0x44422e81530022 0x3f609786108173 0x72205cc0b91125))) (q (q (w 0xe140b28a6710f6 0x45e23f89b30572 0x1afc1fd824b03c5 0x112c22284af0d92) (w 0x30c4d980f5022e 0x2e41e0862108fe 0x11740a984df009e 0x187c02f8017029a)) (q (w 0x13e3ca8532802f 0x41c35e84cd0c51 0x5c008838280bf 0xf9443c84ee8023) (w 0x44414f81110022 0x17cc1f288f08173 0x17a008c1110022 0x5c05c80110e8a)))) (q (q (q (w 0x114400b84530c2e 0x55c16e4011802e 0x17e3948370802f 0x290a05cc01302b1) (w 0x1c7c31340c3826e 0x11c208bc3d30223 0xc3c274412f85f6 0x68c3f341479176)) (q (w 0x29410980f6829b 0x186a0abc4ef014b 0xb7c1c74165800a 0x59448b842702ae) (w 0x34165415787be 0x84c05280f7071e 0x59448b84cb09de 0x2961ef82ef02ae))) (q (q (w 0x203c1dc82130145 0xf7c277861907be 0x75451d40a3814a 0x3940f2802f00a6) (w 0x4430c40a581be 0x55e0858a6281ef 0x18620d1c00501ed 0x133c30d41c98ef2)) (q (w 0x846261862283c7 0x188a109c39f0c45 0x9a630c80110ef2 0x78a137c4050b99) (w 0x299427f426984d2 0x594134429588fe 0x215c0ae4269899e 0x11dc27541398272))))) (q (q (q (q (w 0xb2e1178126853f 0xb7e1cb84051191 0xbc43f084cb08cd 0xe6408e85190982) (w 0x13aa19dc3df07ce 0x276c17883018602 0xe642158401127e 0xcee19d8519023a)) (q (w 0x23ea1a4c21d0d75 0x253c03f4383880a 0x324315808f06ae 0xa3407982411022) (w 0x14640e78071051e 0x117419d40c9823a 0xd7c13a89da86af 0xcec1cc80c906ae))) (q (q (w 0xc044ed42758a32 0x9d628c827507ce 0x13b2051c4010145 0x177c32a85d508d2) (w 0xe3c05d86c70c96 0x17542ee4301848e 0x9b4180863d041e 0xa24064855104d2)) (q (w 0x1f8419d828f034e 0x10bc19084ed08d2 0xe6413a8405023a 0x58a064c8110a32) (w 0x25fc01281c3029a 0x34c00780c900da 0x10bc190838f01ae 0x47419d8275080a)))) (q (q (q (w 0x27ba012c5190732 0x9416f83990146 0xbc2012c519023a 0x1f6c16f80c98146) (w 0x37c35b85f6829b 0x193438586388387 0x8541f282690386 0xa4421a84ed047e)) (q (w 0x40c01f80bb05c6 0x9bc16f84050d9a 0x22ac007835305e2 0x14641cb80a3004a) (w 0x14641f3829e8387 0x2406c41c38386 0x8b411a885081b3 0xfdc2428502841f))) (q (q (w 0x9d60d788ac84df 0x193214fc2310fb1 0xc0632782df800a 0x57a19dc0050cbd) (w 0x1704239415f8682 0xfd41f443418ae6 0xf4c42a81d286af 0x6f626b81bc83a7)) (q (w 0x1aa21afc22704ed 0x19ea1c6c36907f2 0x15b21dcc0050022 0x60a1e0c2bd0b2e) (w 0x1b641fe418385f2 0x51415b844a881f 0x11961b383708893 0x11fc48988c30f81)))))) (q (q (q (q (q (w 0x11ce3c0837088df 0x111c18984af09f9 0x124642e81be88f3 0x1112249c253111d) (w 0x10aa24cc4471166 0x11ca215c40107ba 0x1d8c48d44a187b2 0x1e7a26bc4d3049e)) (q (w 0x8cc3d044e98776 0xda452383868a0f 0xcf41f7841a8a13 0x148e08e86e08a17) (w 0x1f72292c4b10715 0x138a29fca77090a 0x152e2b9819d046a 0x10822a7c0b106f5))) (q (q (w 0xa41bf455f879e 0xd7e0dc835e8053 0x13e21bfc05d1135 0x10ac17844f987c6) (w 0x9fa215c7e109f2 0x1e3a2b1c17f02ee 0x8cc0f445678096 0x8d423684e68ad7)) (q (w 0x4341e987728afb 0x8b4085827e8aff 0xa8e151854e8b0f 0x7a22a7c0ad06f1) (w 0x23022d6c17502e6 0x1de431245af845a 0xf2c35984208b9b 0xbac17783ea8bab)))) (q (q (q (w 0x286050896085df 0x10b2153c2a71209 0x4d423745d792b2 0xe4421545dd8896) (w 0x25608c80948857 0x10ba2fac1db0185 0x6c425545f7864a 0x71c40887f28363)) (q (w 0xcce199841a838f 0x18a6029804b0a59 0x12e41b380c303fd 0x32e2c680ca8c57) (w 0x1ea319c47f14b9 0x21ac45b407b867a 0x71e28b81c68c6b 0xb5a31cc6c31541))) (q (q (w 0xfdc19684fd062a 0xb7401982c0862b 0xcb420d42c185ae 0x2c4409463b87ee) (w 0x190e2c6829c8c7b 0xa52322c8a510e5 0xc340a34647849e 0xda41b58734828f)) (q (w 0xdae0098358861b 0x113431046ab81ca 0x4cc154843a8d63 0x10ee0dc87b88553) (w 0x4c63e5877f0261 0x1ace1ec822d08e5 0x1aee2ff80050c01 0x20ca360c1650c31))))) (q (q (q (q (w 0x7cc30e46c3845a 0x1b262e0812e8d8b 0x161a369c7a30ced 0xbdc3804587836e) (w 0x9fc13c84e7031a 0x1e6a36cc8e310d2 0xe0a018c0330062 0x12cc3924383823e)) (q (w 0x67c17e872a8dc3 0xeac269871f09c6 0x1abc18c84d309ca 0x5dc271419f902e) (w 0x2592374c22b04ee 0x60e0c1874705ee 0x1bc635781990fb9 0x4c2095c23d0255))) (q (q (w 0xf84122413184ca 0x99611286e4848b 0x1cf21f0c9f10975 0x12ee1188a2f02fa) (w 0x152e17484d30a95 0x1392372c3cb09c9 0xf221d5c4d50756 0xcec32e43c9866e)) (q (w 0x1274188876a8677 0x1f7420d87d10332 0x8140fe46f98d5e 0x145c3f94207840e) (w 0x14008867c8df7 0x1bfe26786528dfb 0x2a02381c3af081d 0xc3c3ee47078626)))) (q (q (q (w 0x664225472b8622 0x4fc32347358322 0x1cde1ee88e08c8f 0x174606283f50ba1) (w 0xc229bc1250a6d 0xf744784031805e 0xfd446a8a1e8e7b 0xd9c43847558566)) (q (w 0x1d8e1ba837106ca 0x1d9606b839b1261 0x232c3b289a9001d 0x15340d947738736) (w 0xd941b382e9128a 0x20bc2af47818972 0x29241f983ef05d2 0x107407d871e8abf))) (q (q (w 0x3ee1fa83bf0766 0x1c721d9c3f50de1 0x4ec223471d8232 0xf3c2ce47858906) (w 0x1b262b986c88f13 0x239a3c7c32d083d 0x10823cac33d07a6 0x63c22546d98db2)) (q (w 0x1e6e39a827d0316 0xf3c20d82f709c1 0x12e41b381b285ef 0x1eb623681b08f57) (w 0x8023d9c3f10339 0x93c09f8a25113e 0x1ee602982dc8f6f 0x125e3b180c1092d))))))) (q (q (q (q (q (q (w 0x129425481770921 0x31450189708923 0x8bc18889448f9b 0xbcc35b86b509fa) (w 0x1d2c1ba84b106ca 0x7b2188c3cd0836 0xc0c03f47d98152 0x5b40e2808f0126)) (q (w 0x23e20487de80ff 0x148a049c7d70c21 0x18420b6c3dd0806 0xc4c22241c58efe) (w 0x148e4b686108607 0x13fa3b6c2f90ed9 0x1b86127813f0dc2 0x22e23bfc0110c49))) (q (q (w 0x14b426e47d7817a 0x1f7e08488848fb7 0x1c223f0c3cd0d05 0x25543b847098a2a) (w 0x1abc27f83190e02 0x27e04f87c88fcf 0x17d2073c0e70c79 0x71c14745f583ba)) (q (w 0x1164310423f847e 0x3042d283588f93 0x1d044258253017a 0xc240cd45a5827e) (w 0x9540c9848b0286 0x44002867e8327 0x1fae10f88528337 0x5417980c11429)))) (q (q (q (w 0x1084072836706ca 0x1d2c3c1853901be 0x10823c1c109079a 0xf4c3cf47fb861e) (w 0x28323cfc7a30466 0xf417147fd83b2 0x10417140438086 0x10602182030076)) (q (w 0x28ba021c3c306e1 0x14342480f8466 0x1862409c6911023 0xec101482f9056) (w 0x1433e403b807a 0x97430b403d8d12 0x20d60be81e88407 0x3a422c231145e))) (q (q (w 0x1be2014c54f0052 0x88407d874705ee 0xf4c269871f046a 0x1abc27b871e81f7) (w 0x153e22d861689ef 0x1a2200ec01d001d 0xee434346f98dfa 0x214e29586ae90a3)) (q (w 0x1eea42ec2171375 0x8ac2b948699146 0x157e36f855e90e3 0x3cc46780d10d59) (w 0xfbc50946ad81da 0x21ce08386c28dbf 0x80211dc2490475 0x18422fac1fd0bea))))) (q (q (q (q (w 0x25a43e141ed83da 0x136420747c58f8a 0x17b647985ec90f3 0x224e4f180c1009d) (w 0x10c244ac4850339 0x47c1c189bd05a2 0x10c6149894485a3 0x546118815109c5)) (q (w 0x184244cca310c25 0xaac1bd44398872 0xcc41f9841a913f 0xa3436e82888663) (w 0x22b610a86fa8dbb 0x22ce39583f70835 0x295c1fd82550a95 0x26cc3ee88170926))) (q (q (w 0xb0c49448b789a6 0x121c42c84a89183 0x1b94448874690b3 0xfc426983cb0306) (w 0xeac1ff46e587ee 0x18e6127863887ff 0x10721aac3550e11 0x12e40a84709877e)) (q (w 0x121c42b84a882a3 0x87e10f89ba9123 0x2ca3c8c79104f9 0x5f440540b38566) (w 0x230e083888882fb 0x9fc45e81730af1 0xb722b1c2230ac6 0xe2a16ec76d0672)))) (q (q (q (w 0x1cd418683e10136 0x295c16982d50a5a 0x121c4aa889109ba 0x154026831f09a6) (w 0x1d1c1ed854a85ab 0xb5618f82d5033a 0x15b4299809b141d 0xe2416987ad0ae2)) (q (w 0xfe41c383e90de2 0x13426982d506d2 0x7ac30842d580aa 0x7be0f7861083d7) (w 0x184211bc2370c21 0x7c4308423d847a 0x2a6054861083e3 0x1842056c0ad0c21))) (q (q (w 0x4b430840af815e 0x4ce0998610825b 0x1842186c6d70c21 0x1fdc308431f8fde) (w 0xfa641086108717 0x184226ec7b50c21 0x170c30845798f86 0x1b5e40f86108b87)) (q (w 0x18423dac8750c21 0x1bac30847c3912e 0x1fbe47886108dd7 0x18423fbc9150c21) (w 0x1b2c308481f92be 0xdf61be86108d97 0x1842367c6cf0c21 0x26a43084821925a)))))) (q (q (q (q (q (w 0x225e4c4861090eb 0x1842462c8cb0c21 0x154430848c793ca 0x82610486108aa3) (w 0x1842464c9930c21 0x784373412b8256 0x2de0f080b68dcf 0x18420f0c8af0c21)) (q (w 0xaa430841318262 0x2d605a86108553 0x184239ec73d0c21 0x1dcc30848af927a) (w 0x8fe11f86108ee7 0x1842014c0290c21 0x1f1430847d98fb2 0x4c3a783728c23))) (q (q (w 0x113c33e474f802a 0x30454746818d02 0x1abc18c840e8f8b 0x1bda465c4d309fe) (w 0x1c1c16d46f78a46 0x20a407048cd8e56 0x136e26d81e891ab 0x1dc246cc12303d1)) (q (w 0x25ba46dc74712a2 0x289c519405980b2 0x1d0412981d503fe 0x17da471c1250246) (w 0x99e20482670a22 0x291c1028857149d 0x205c51789dd094e 0x17de2698a570fba)))) (q (q (q (w 0x1a0634080050d11 0x1c8a1dbc3b701f1 0x86c43847238722 0x239608e88c490e3) (w 0x1674493870514b5 0x267429648e7821e 0x21b4125856d0e76 0x43c49387050352)) (q (w 0xbc405086cc8e0b 0x2863d483e307ba 0x1c5c171803f0039 0xd4c45584050542) (w 0xf8c1ee839705e2 0x275200ec0a10f52 0xaa403e40a18f9a 0xac08c823d030e))) (q (q (w 0x231403782a503e2 0x251440b402b8266 0x1d1c1f8817f0fa2 0x464049407d8e3e) (w 0x187413486128267 0x1bd20c3c2550c4a 0x12e41b381ff0c6a 0xaa609188d0854b)) (q (w 0xdc41ba82fb0f01 0x1b7628b86dc8deb 0x1c0238bc2fd08e1 0x1f8c0f7473b9102) (w 0x1f361e687528f53 0x1d02152c4b50549 0x12a40cac1950332 0x77406647e38356))))) (q (q (q (q (w 0x21943928201006e 0x15b43b58547027e 0x1c5c52548ab849e 0x89432f471782ce) (w 0x138e25984e2918b 0x188a468c3d309cd 0xbfc1f548ed88be 0x16e425b878491e3)) (q (w 0x8cc3c2cab703ca 0x18c631886930d2a 0x12aa479c6250f3e 0x18bc34585e70376) (w 0x11fc34848f78022 0x85446284a910b6 0x179c23487850376 0x1be447b862f0d16))) (q (q (w 0xbfc1b082ef0022 0xd0c4fc42ef8656 0x1e7c35185ef05ff 0xd0c31886968687) (w 0xbbc17182c50f2e 0x612162c02d0776 0xa8439b83e306a6 0x24bc00780690816)) (q (w 0x211a0c2c3a30546 0x1e5c47942ef869a 0xb41d182c505de 0xed447842c580d2) (w 0x23041c782e30f2e 0x1a41d180d7058e 0x11441c58463058a 0xa8c497800f030a)))) (q (q (q (w 0x23b4150840b0746 0x1c7c34c418588b6 0x1d643c9864e8547 0x31409f80a0858b) (w 0xb1e008861a8143 0x3a1a1c9ed0c4d 0x194177434d815a 0x2584367834c80cb)) (q (w 0xae43df838685df 0x79a1a6c3f30902 0x3ea1b0c1551442 0x220c39d40fb87ea) (w 0x9fc1e783bf02ee 0x1c7c45e81150252 0x27220bbc4d3044e 0x5fc13b43878072))) (q (q (w 0x22820dac1b5094e 0xcf4252427787b2 0x22444bc8a648717 0xadc3b143a388fe) (w 0xfdc1e586e507c7 0x12bc2ca84988817 0x11a644784ff0ad2 0x62e42b818b14c9)) (q (w 0x237a24cc48b102d 0x6409383650526 0x179e297837106ea 0x17be3a080350d8d) (w 0x1eaa317c29306e9 0x15ec2a28783128a 0xeec375463186ca 0x14640fd84b906e2)))))))) (q (q (q (q (q (q (q (w 0x532348c2690bf2 0x59407b414d872e 0x61436040f78c36 0x2640a646a38be6) (w 0x53628c84110d46 0x29e053823901f1 0x32628c83970191 0xb8a005c00b01b1)) (q (w 0x342318077086a 0x1b341c1800b0386 0x11dc06482c30696 0x53406e851903ea) (w 0x1adc2d5400b872e 0x2c28c84ed042a 0x1b52005c2b50d82 0x37a006c1f5058a))) (q (q (w 0x40c0fa8405058a 0x1de28c83e5127e 0x9c05bc0b7071d 0x1dc2138321001a) (w 0x14641f2893f123a 0x84c006c3e506f2 0x360068391058e 0x109c1bc8321016d)) (q (w 0x180420280270722 0x343bc86090022 0x3628c83e5123a 0x1de2f9802501ed) (w 0x3435d84c10c11 0x94360407780ee 0xff203bc00d00ee 0x2de27f85030762)))) (q (q (q (w 0x13ba006c00d0c31 0x125a064c1e5042a 0xc2c0ea80c90776 0x36006851900ee) (w 0x185a03bc8430bb5 0x13ca006c00b001a 0x13ba064c8d70a32 0x235c06482f107be)) (q (w 0x1862006c00d0a32 0x36636b80c98866 0x3e6006802502ca 0x146430c83e50dd5) (w 0x1dc30b414d801a 0x146400686ea80ef 0x84e2d587f28387 0x7c211cc519001a))) (q (q (w 0x57c2ec412d825a 0x38415ac5fd0c0e 0x1ccc190838f0176 0x1ccc07282b48587) (w 0x183c161842f0206 0xe0c20280f90016 0xf9c051823905e2 0x17ca11cc5190386)) (q (w 0x8e42a8810300ee 0x70c1f382f10706 0x3e400685190146 0x108c37540778016) (w 0x1dc00685190aa2 0x6c04281708387 0x4f43f8401b85d6 0x53418583bb0ec6))))) (q (q (q (q (w 0x1a42042c1c30c1e 0x3424b8763027a 0x183c0a683bb01f2 0x69c14582470386) (w 0x16ac03b8423010a 0x185c006830b0a32 0xf9c1ef82f10016 0x2e28c800d0dd6)) (q (w 0x2e00581650299 0x1d02006c2b303ed 0x32a03bc2550532 0xc5a042c5a110c2) (w 0x32e395848907f6 0x1d3207cc4530c1d 0x1f820a6c2550976 0xf3432641c387a6))) (q (q (w 0x8e61dd871083ef 0x27fc02988290c89 0x183a145c0e501be 0x9a432740fd81fa) (w 0xfdc19942998016 0x8dc1db87f6856b 0x10cc41081ed001e 0x7b42d583ea8587)) (q (w 0x3bc08e803f076a 0xe5421980d7119e 0xb8e41083e9060a 0xfa417182ab0585) (w 0x1622171c61b0557 0x85401082eb87b2 0x189430c801f063e 0x47436b839901e6)))) (q (q (q (w 0xb8c30d80af0c3a 0x47443a800e860b 0x170c30743178732 0xc143ec800e8643) (w 0xd2e10a84a08667 0x2a436b86250666 0xc1418b867b001e 0x1942182c2e30c36)) (q (w 0x128431243178262 0x7aa199c2150b56 0x69c09f81590242 0xe0c37b860e8707) (w 0x132c3498333050a 0xcce33d84cf0ca2 0x4ae291812b02e1 0xdcc0ad83d7100d))) (q (q (w 0x12e40f581210ec6 0xac410081fb0136 0x4ac307813f10ca 0x91c3b2866f005a) (w 0x4ac26586928257 0x183a095c67b0666 0x5c602380671136 0x114156886501f9)) (q (w 0x1a4c0f5812102e2 0x4ac39381a50996 0xc5c199824701ae 0xb8c18285410666) (w 0xf6415140458c36 0x16ac11e862504c6 0x15041998045042a 0x116171861b0cf6)))))) (q (q (q (q (q (w 0x4ae10a84a10c31 0x1abc50084cb0d41 0x1964033860f008e 0xa3c12381a70d5e) (w 0x101c095851d0512 0x3c4267803f07da 0x941cc862501ae 0x14fc3b1412b823a)) (q (w 0x19542ef86590376 0x280430f41718c96 0x6ee30780470996 0x13dc40042a380ce) (w 0xf640b882a3034e 0x101c307812b0c32 0xfc031806707da 0x1d9431280f1099e))) (q (q (w 0x11408e80250732 0xb8c182802d01ae 0x22c2f840458c36 0xf4c20e841b09ee) (w 0x17c2095c1a700c6 0x13dc045800f00d6 0x5c60d3841d0836 0x5c4151c3cb0c31)) (q (w 0xb0e31e82c282e3 0x4ae43a812b02e2 0xf4c38f82eb0d09 0x7c18f8021042a) (w 0xfb401f82c3001e 0x17c200fc8750256 0x1c7c010c6790afe 0xc7c035821507a6)))) (q (q (q (w 0x1a141a581ec807f 0x15d42db848c8257 0x126c0ad81c1027e 0x91c28f812109fe) (w 0x854142828f03e2 0x9b4433871f0c76 0x69c26f84d10822 0xa8c30b884909a6)) (q (w 0x11c03c80870256 0x7c1ca803f01d2 0x8540f6403f8c1e 0x18c01082a30e3e) (w 0x7c1ca80e9007e 0x176c2bf8616803f 0x7aa00fc01f0232 0x131c00f4021842a))) (q (q (w 0x107442a807c803f 0xad4081861f0baa 0x3c1e588750996 0xe6c2ed86270c32) (w 0x1a403982c3098e 0x186c00f806f0736 0x132c30f401f808a 0x11e05481ee807f)) (q (w 0x7e30d801f0375 0x1962034c047001d 0x133c309406f898e 0x7e30d801f00e7) (w 0x186c1cd80af0055 0xe3a015c61b0e1a 0x2a41e9831d0f1a 0x1c7407781f3015e))))) (q (q (q (q (w 0x11430d839b0056 0x6ac4fe402b803e 0xc6c18c812f04b2 0x106c2de85830ae2) (w 0x149c003853309c2 0x12c41b3863b065a 0xdd41b88763052e 0xb423982350442)) (q (w 0x192c02283d304da 0x1f630d86cb099e 0x19e2043c8b30f01 0x81c31540e9898e) (w 0xa5c0038549019a 0xdd406e802d01d2 0x3c0bf837106ce 0xbec30d80dd010e))) (q (q (w 0x12c4272817f06ea 0x1f4022877b06e2 0x1141e980a9015e 0x1e015860f0192) (w 0x40c08c85e50841 0x21e155861880fb 0x34c06b84dd001d 0x1e1c2f640d381d6)) (q (w 0x464474842081d7 0x21c1e580d30206 0x186c00f802b000e 0x27dc2f14007808a) (w 0x43431d85f0803f 0x7c1e684210ec6 0x2a4007802d01d6 0x189436b8045015e)))) (q (q (q (w 0x18942d586fb000e 0x145c11f401f800e 0x7ec14980168057 0x12ac0d884fb0c62) (w 0x5e25c83f70716 0x127c4e6847f007d 0x184c1b884b1002e 0x106c31386170c42)) (q (w 0xac2d5860f0f4e 0x1c312801f0232 0x1b5a00bc61b008a 0xf3400b401f8152) (w 0x5e30d84cf008a 0x18c135808300fd 0x1892004c1190012 0x1ec2003c00701b2))) (q (q (w 0x46422d8621079a 0x1c00b87730206 0x186c263861b008a 0x5e0f9841c800f) (w 0x186a015c0eb0841 0x1174003402d898e 0x3c06b87fe807f 0x1fe00f85ab025a)) (q (w 0x19aa041c3cd0c31 0x53c0414087879a 0x40c08c802a8107 0x34e23180830153) (w 0x22015c1f30055 0xac0e782850a46 0x7c057800f0b56 0x118c069807f099e))))))) (q (q (q (q (q (q (w 0x2a414740098106 0x7c10a8110803f 0x104428f80830dee 0x118c004862509a2) (w 0x186c003802d007e 0x5a003c623008a 0x130400340098386 0x130431140078c36)) (q (w 0x137c004867a802f 0x7e0c286168013 0x1a015c4610c1d 0x1161d0803f934a) (w 0xe0430e847b1151 0x3c3e1803e80ff 0xe9c08e88cf11ca 0x1c541a880908107))) (q (q (w 0x269439e837b11fa 0x7140e58579034a 0x4740f68237000e 0x233c03c4045808a) (w 0x4744d583a10c7a 0x20c022803f807e 0xfe041803e808b 0xa9c212801b05e1)) (q (w 0x18641d0873d061a 0x114140803f000a 0x7b411b823d000e 0x225c4d2401b823a) (w 0x3b4003838101b6 0x6e00d811d119e 0x1c00d83a11349 0xfe00280068037)))) (q (q (q (w 0x22022c7530c41 0x270c1ae82e1061a 0x2617683ed064a 0x24256843703dd) (w 0x98c099849511de 0x8f40038381038a 0x6c0f685ab0c4a 0x7b411b81cd007e)) (q (w 0xfe454861c8013 0x18742ed83d305fd 0x4642d586250c42 0x2411e8263051a) (w 0xfa004c01b03da 0x6c2d586250d8a 0x14141f682370396 0x98c0e280090342))) (q (q (w 0x74a004c1ed047a 0xfe1e984e70662 0xd0a03cc01b0c39 0xe042bc861d048e) (w 0x7b42d58625000e 0x20e08c80090036 0x16ac312807f000d 0x6c04186c50012)) (q (w 0xfc310400983da 0x1e42d58625042a 0x143c0e28189000e 0x1e408b81ed0012) (w 0x7b42d58625042a 0x6e39588228013 0x19ea03cc8c7001d 0x1a1203fc007000a))))) (q (q (q (q (w 0x80c38f807d0126 0x7140c4803f0cfe 0x18941e98007042a 0x1fc00281ed0b56) (w 0x1324313403f800e 0x1fe1e9871f00fb 0x7b42d58625042a 0x208c01f40838012)) (q (w 0x1a6423f85dc8123 0x61433782b30992 0xfc2668693000e 0x189404186950012) (w 0x1a62041c1ed0b56 0x16ac31284c906fa 0xa4400481ed007e 0x244430805b05b2))) (q (q (w 0x60c1dd83c70036 0xacc26486990e3e 0x189430782150d26 0xfc266814f0b56) (w 0x20c24d820303da 0x85403f80070012 0x240f685ab0c4a 0x3c07389aa807f)) (q (w 0xfc00480d101aa 0xe8401d802880ff 0x13941dd86191356 0x8f43e5821503de) (w 0xfc0048007000a 0x7b42d5862509a6 0xe8403f80ec8053 0x1a1201dc03f023a)))) (q (q (q (w 0x14264803b0052 0x1406480070012 0x19c3074007800e 0x14260861a8013) (w 0xee1ab86168053 0xec33782b30fa9 0x186c22c862108fe 0x189c26085cd0c1e)) (q (w 0xfe227861f097a 0x195432883570ca5 0xfc22c864b0cb2 0x130430d844f08c2) (w 0x61425e84c30b9a 0x186201fc0290c32 0x201433740298052 0x19e09f847f030a))) (q (q (w 0x19c28d88d70511 0x91c04c84c10c36 0x1c06e85a713e6 0xa6230860f0052) (w 0x1c0148713007d 0xfe0c2864a8053 0xa63e48029097d 0x189a033c23311a1)) (q (w 0x13c2014c4bd0052 0x1fe21a84eb0506 0x1fc041c7a50c49 0x1cc06b80f1000e) (w 0x35c36d407f86ee 0x244453807e8123 0x35c078810307da 0x1fc3cb80828123)))))) (q (q (q (q (q (w 0x1cc0038091120e 0x246102888e80ff 0x2552049c3190ed5 0x6342d940a9830e) (w 0x9fc01782791186 0x2be11280e501be 0x17ca064c10b0bb5 0x252c30e40d3820e)) (q (w 0xe841cc86c081ab 0x42c03585da81b3 0x233c07980d1001e 0x322035c10301da) (w 0x1b2c03080f100c6 0x40c06c806b0866 0x186069810f0c3a 0x205a00dc2af0035))) (q (q (w 0xeec1388747093a 0x40c195842d0bae 0x3261d783fc80d7 0x1c2206cc5ef0ec5) (w 0x1c2f940db8756 0x3ae37c868081cf 0x62a077c0a305a1 0x121c44a410b831e)) (q (w 0x4a62698128822f 0x183a065c2b90195 0x744307412b839e 0x4ce22e860e825b) (w 0x183a0a7c4630c1d 0x1c4307415b88ae 0x1b6036860e80e3 0x183a0b0c1610c1d)))) (q (q (q (w 0x54c233416382c6 0x5c60ed88aa82a7 0x62611882a9145d 0x62e32d81850cb9) (w 0x1b620c6c8450a55 0x686210830f0756 0x696070801303cd 0x2ba0d8c0ff08c9)) (q (w 0x41c046c225011a 0x6ee2328532815f 0x104c0e0c8910e01 0x70e26983cf07ee) (w 0x3342a98003024d 0x85c11185350a62 0x5140f281e70b6a 0x7160ea81fb03fa))) (q (q (w 0x3143b384410eb9 0xf1c0ce41cb896a 0x2ae05580ec839b 0x2aa0e7c06d1409) (w 0x22c431040ab81a2 0x4407541d1902e 0x3a075c3810dce 0x73c055870f0012)) (q (w 0x68c04186128157 0x20220e7c61f099a 0x1f0422581d10176 0x68c31286170566) (w 0x73c23f843d0936 0x189445b861283a3 0x7440e7847f0346 0x1fe004807e839f))))) (q (q (q (q (w 0x3820e8c2690bf1 0x13aa019c033006e 0xc8a01bc9070f2e 0x71c01b840d0652) (w 0x222c319403788ea 0x28a43db41d38fda 0x7b6503870e83d7 0xd020f7c4330f51)) (q (w 0x2438c41fd8672 0x267a076c0ed01e2 0x641ac40f185ea 0x24dc29b82e8840b) (w 0x97a111c19d08d6 0x88c2d080010c86 0x584034422388d6 0x1b0a034c00900da))) (q (q (w 0x94424c416180c2 0x9040b78286846b 0x17c10a84ec82df 0x19e211bc3cd08ea) (w 0x6dc500423d88b6 0x10142e941b780b6 0x2c134864a847f 0x2c134864c8483)) (q (w 0x47c30842598cba 0x13e40b682f0823f 0x10b20b6c3a1023a 0x2aa12fc3dd0806) (w 0x173a055c3a1023a 0x1aa425c83691202 0x24036800e84c7 0x1b626386c08013)))) (q (q (q (w 0x712135c95305d1 0x29b20e2c1d5116a 0x22243eb428182ea 0x45403085f88507) (w 0xa3609a88048513 0x209a0e8c1d10c15 0xd8a147c20506d6 0x23e2151c21f0ede)) (q (w 0x1adc1ac821f0462 0xaae08486368553 0xad6147833d05c9 0xf3445f87fb0419) (w 0x7f425342b992ee 0xb0e0a087f083fb 0x30c3f182650e81 0x1852132c21d067a))) (q (q (w 0xf3c42742d1800e 0x7fc0ed825a85c3 0x3c41c4425b8402 0x13540c082e709ce) (w 0x8ac48f846d0962 0x2e40ae40f18372 0x8ae53b83fe8173 0x20c2171c051132d)) (q (w 0x8ac15f827100ba 0x30c508898f14ee 0x9240dc813f027a 0x3c41d685b10b32) (w 0xc429940c3818a 0xeb406189a102ba 0x6e417180c501e2 0x31407882e30bea))))))))) (q (q (q (q (q (q (q (q (w 0x30e226861e8063 0x1382078c10f04f9 0x15b209ec4e502fe 0xa0c475417f91aa) (w 0x1aac08a81d5116a 0x85e35b8115042e 0x682115c30913c5 0x68611689d307a6)) (q (w 0x682124c79f0c39 0x17bc15a41a1821e 0xb62141c83f0e82 0x68430a42b58c52) (w 0x13e51a804e8343 0xafe0b387711495 0x2212058c0b1113d 0x159c02742d980c2))) (q (q (w 0xc1c2e380f285cb 0xe5408181f300e2 0x7ce451876081e7 0x1a12173c4c70c4d) (w 0x1a12175c66914de 0xb2c02f42ed879a 0x134c46d42cb8a5e 0xb2a17ac3f107ee)) (q (w 0x27d420987630002 0xfdc1e4859d0ab2 0x186429c82e707e2 0x52435b42cb8c2e) (w 0xd428181c5032a 0x24841ac8749049e 0x12a201ac87b03aa 0xa4c4134149868a)))) (q (q (q (w 0x12a424889450112 0x226129825514a2 0x102c14985990581 0x71631d82f5029a) (w 0x52612384fb0291 0x15141ba82050a51 0x11940ea85ef0366 0xbd628089ba8367)) (q (w 0x124c129847f0505 0x13f44ab850285ff 0xd420a81b2860b 0x9b408a82eb049e) (w 0x1cc16584c70702 0x91c0958284806b 0x1adc0d985f1042a 0xe0417682eb021a))) (q (q (w 0x1ca175c103098e 0x10c203ac2cb00ea 0x3641ba8365045e 0x196c31d874b0d6e) (w 0x189436e862081b3 0xc1e1498630845f 0xe0404481c5045d 0xfc41fb84170206)) (q (w 0x6cc30b84fb048e 0xd4175807501b2 0xc441c082cb00e6 0x424165807305d6) (w 0xd7a01ac6190596 0x70203ac9250832 0x12c41b2862f043a 0x2adc3a5863b00be))))) (q (q (q (q (w 0xd4313833d079a 0x22630b8621098e 0x29bc353887d046d 0x1c0206cc49b1056) (w 0xa4c10e804d0272 0xdd402f87630962 0x1361f88ab70e96 0x87427e81990a55)) (q (w 0x1d2c02f84b10d6a 0x29bc31d804d156e 0xd404480d9079a 0x22b432d404d898e) (w 0x20ac537805f0cee 0x136044804d010e 0x2adc35b82650d49 0xdd202fca6101b2))) (q (q (w 0x18ec55b874b060e 0xe041e6846500be 0x17e01a804d098e 0xbcc37d84a50ce5) (w 0xfdc27d88a30dea 0xdd432d81b3042a 0x1e0c35b831113ce 0x1b4c5138ab7121a)) (q (w 0x75402f8679010e 0xd42638381009a 0x163c14e8314809b 0x24dc2df81250ee2) (w 0x134c0b38a4b0e2e 0x1daa02fc3bf079e 0xac3114087831e 0x36653b840e8113)))) (q (q (q (w 0xbc209cc4cf0ca1 0x14541aa80a3047e 0x59e11888d88147 0xa720c7c13f0d41) (w 0x101439141998032 0xa5c3dc41b38802 0x71615883fc8383 0x10aa117c3d90bfd)) (q (w 0x6cc05142378a3a 0x572051c39107ca 0x1d8a11fc13b0216 0x40c41942658f8a) (w 0xbae06082bc8597 0x1f22183c01d0c39 0xa34237430d8936 0xad2146c2b308fe))) (q (q (w 0x1e8c2b581d90332 0xad61ed85a10b1a 0x262c46e81250ad5 0xf1c1ed82e9061f) (w 0x1abc378852a8623 0x1ff445c431587f2 0x31e06385f4862f 0xd6a004c0d10011)) (q (w 0x14341d084f90b76 0xec31040d18236 0x186c30e8627097e 0x188201dc623002e) (w 0x188a18dc4bf06ae 0x186a01dc03b097a 0xfc2fc431d802e 0xee476803a807f)))))) (q (q (q (q (q (w 0xc7e41c81ab0485 0x962014c0290be5 0x189418e80050ef2 0x199218ec6230076) (w 0xb1407043238016 0x5c35b864b00ba 0x188c18e802b0466 0xa431142118422)) (q (w 0x1852108c6150422 0x140e440298052 0x5c30d86230c4a 0x243425e86588393) (w 0x188c0e484bf1132 0x24fa0e4c2110076 0xf9412286410596 0x144c30c802b073e))) (q (q (w 0x186c1128625000a 0x1fe2122c623002e 0x1e840b383db1372 0x894489824b04a2) (w 0x894069883282cf 0x18e031871881a7 0x17c408d81ed0d5a 0x59c06984bd0b0e)) (q (w 0x1430c839f097e 0x22431180170c36 0x84401d81c9048a 0xbc200bc8ed0c42) (w 0x1e6201dc66700ca 0x14ea032c33d022a 0x3143ad81a50dbe 0x34e1fa847d03aa)))) (q (q (q (w 0x5e311830d002d 0x1c1208dc1290b71 0x95447c4167844a 0x1884141828f05fe) (w 0x846084828a8393 0x7540f381790391 0x7ca0e4c61d0c4e 0x7242f941f393fe)) (q (w 0x16424841c98d6e 0x64c19e82ff08fe 0x2732112c62103aa 0x189a0cac1950612) (w 0x7f210bc217044a 0x15d402c8491037e 0x124c0ea81930a62 0x234a0fec7a508fe))) (q (q (w 0x24340fe417582ea 0x1a6423f86b702ea 0x85e0e482170d2a 0x15b42ab828f14e1) (w 0x654249833d14a2 0x181c301860d08fe 0x33a0cac1c9042e 0xfd407082db0066)) (q (w 0x7940ec878b0c52 0x15b42958547067a 0x195c266869e8393 0x722075c01701d6) (w 0xfdc27e41c99376 0x1dd44484217890a 0x7a2112c33d0392 0x89619e82251396))))) (q (q (q (q (w 0x7ce2b8810903e5 0x14e0298019104d 0x916025803305b5 0x894140821d03e5) (w 0xb02128c487067a 0x49c17d85530b26 0x12cc0f380531072 0x216444883f107ee)) (q (w 0xcf414080eb03e6 0x14aa029c0910716 0x14c26988171122 0x89414082510122) (w 0x14e0ca8621067a 0xfdc2cc82f90581 0x1943b087bb10d2 0x188408a833d104a))) (q (q (w 0x722029c62700a6 0xcf423f8a510746 0x19404881f280cb 0xcf423f83a314a2) (w 0xbf443440658c42 0x11fc41287610716 0x189c0328621022a 0x17cc30e819500a6)) (q (w 0x136026861880a7 0xd22029c7df00a5 0xd6405e80c11202 0x19655b81d50d6e) (w 0x7042dc81b1106d 0x19455b824510b2 0x1c2a032c05d01c2 0x14c30e40bd907a)))) (q (q (q (w 0x14ac0d58a4080a7 0x87c21d83c70fce 0x8cc3d28507101e 0x17426982dd0f5e) (w 0x6ac52089548183 0x14e02985f281d7 0x5c03684c7058d 0x14e3cf80530c4a)) (q (w 0x18720cac6f90d3d 0xcbc43f405380a6 0xc4428341b1855e 0x141c1e382b48383) (w 0x7ce1df850a8393 0x5616d80150e71 0x177a112c4cb0dfd 0xe4428c826901de))) (q (q (w 0x3bc14887e481df 0xa6432f4245935e 0xa06265861a84a3 0xc4c38142838c3e) (w 0x2f4149887f00ca 0xc7c3804065910a 0xa2c1e2883a8517 0x194197870305ea)) (q (w 0x221455b80bd0526 0x1f7442b80d880cb 0xf1c46581170a56 0x203c283821f08d6) (w 0x87c0bf40d989a6 0xce443c87ec82ff 0xe8c0c380a9065e 0x2724169844a830f))))))) (q (q (q (q (q (q (w 0x279c046804f0922 0x294421847f043a 0x2940ba80e50096 0x12e23f8411030e) (w 0x5d42d6817d03d1 0x12c029408d88fe 0x133c324404b8506 0x3be31280ef02eb)) (q (w 0x7a20bec2590d05 0x124212cc9bb11f2 0x3fc04885e7065e 0x5f405e829704b2) (w 0x16408381fd01de 0x966208818708fe 0x2a8431984d90389 0x111a0e2c47f049e))) (q (q (w 0x1afa145c445070e 0x12dc25781e504e2 0x9620e2c1c50516 0x7141824259811a) (w 0x11fc51e85710b62 0x14c12c861a838b 0x1a3a025c04b0506 0x9a432c425184a2)) (q (w 0x12c31342598016 0xe8c16987348097 0x29411381fd0a56 0x1ebc489821f01ca) (w 0x7f406c40a589a6 0x71206cc4d30f5e 0x29426987af046a 0x12c208862701b2)))) (q (q (q (w 0x112a025c28300a6 0x5f2052c2b70282 0x104402c80ef00ca 0x2532032c5a504a2) (w 0x6e4492880b0672 0x1704067898500ca 0x2442b885730a6a 0x174070808d0b72)) (q (w 0x61c23f80a50b4a 0xa0c02986270822 0x30431340538096 0xb6016804b00a6) (w 0x12e2b089b70a59 0xb3400b81cf0c4d 0x1960d881c080a7 0x244c42287350a55))) (q (q (w 0x14c0164091843e 0x14c3bf806c80a7 0x792029c017005a 0x3e430f40a589c6) (w 0x14c01680650183 0x12dc3f481c880cb 0xb415980050f46 0x1952016c06500a6)) (q (w 0x1882029c00b04d2 0x24c40b402d805a 0x205a032c52b0d5e 0x21143e887010e6a) (w 0xacc065838d0306 0x2c3054093843e 0xb42f940d983a2 0x3ac4dc8852805b))))) (q (q (q (q (w 0x134c3d782d505ba 0x506061802c81df 0x193a0c3c2e70c35 0x131c344406f80de) (w 0x131c34741c18d42 0xef40ae41c58d4e 0x1920e4c4d310ae 0x1872032c845043e)) (q (w 0x131c32f41cf82ee 0x4cc01641d18cd2 0x16c424480c883fb 0x14ac2b888170d5e) (w 0x9a61dc86968193 0x29611888350149 0x48e09185ad1459 0x2da118c4d907f9))) (q (q (w 0x14ac2d8815d0886 0x16410e89e710be 0xadc2dc82b10fbe 0x169402e823f0246) (w 0xc1411884fe816f 0x9cc2d887bd0886 0x16e405b85b504e2 0x48c44282b70562)) (q (w 0x2de3ef805d047e 0x16e40f284b710d5 0x15740dd819882bb 0x217c2c78a2d0586) (w 0x16410e89e701fe 0x384091815d110a 0x1df443f82f300ba 0x2bc05b805d047e)))) (q (q (q (w 0x504016849b030e 0x25bc430405983fa 0x17424d838d07ea 0x51c08082f304c6) (w 0x5f205bc2b310fe 0x17020aec2690efe 0x574284812f061e 0x48c00b80050936)) (q (w 0x221420b899f015e 0x51c08082f304c6 0x16405b82b310fe 0xb6016814103fa) (w 0x2104451878f0b39 0x5e41ac405993fe 0xb42f940b78d6e 0x4060878058805b))) (q (q (w 0xcdc1e78a7b05ad 0x134c0a8873e8247 0x15c402f87ea825f 0x1c0202fc0050766) (w 0x21415f805b047e 0x60c2ce805f0306 0xacc002838d0196 0x4bc02d808480bf)) (q (w 0x32c0c1805f0312 0x17e1598005071a 0x400980cf01c1 0x7a40f2812703b2) (w 0x1c0426c88768027 0x129425381bf066a 0x15a42c085770682 0x33e06781a4810b)))))) (q (q (q (q (q (w 0x3860eb821d03c9 0x15cc2b888a3012d 0x25e08482ab01c2 0x4be06f802f01c9) (w 0x19ea0a0c2510d0d 0x96434c415182fa 0x5760e28141098e 0x19f2001c003019d)) (q (w 0x33e3388195003a 0x80a0c1c01d0c2d 0x131c3524189805a 0x20f435541958d16) (w 0xf5c0ef41bb840a 0x274232812706e6 0xbc3a78837130a 0x185a017c0df01ca))) (q (q (w 0x56c30f41c5805a 0x11440e241d7838a 0x133c32541c58c3e 0x42c379824283bf) (w 0x210404680970746 0x80c0e281090c6e 0x5c0d18187005a 0x68e0368812812f)) (q (w 0x7a632d82410cdd 0x6ec09341fd860e 0x1adc070856d0aae 0x75405b819306b2) (w 0xba0ddc1fd02a2 0x7644c281e502f2 0x1d3c09780df106e 0x3fc297402f81ca)))) (q (q (q (w 0x12420bcc4db0032 0x11fc046808505e6 0x136445d85c8810b 0x2a41d18243095e) (w 0x80c04680850216 0xe0401780bd020a 0x7f40a880e10376 0x14008817c805f)) (q (w 0xbc042c8510282 0x11e4225402f802e 0xf141eb87d10e86 0x23604e846506e6) (w 0x12d42b8848b088d 0xd840468a370a66 0x37c072812f10da 0x11a2046c0e1156e))) (q (q (w 0x15c4295858f0536 0x4ec53280a881cb 0x80c0bc847f01ca 0x16941c0808d017a) (w 0x7f40a880e1156e 0xbe00b802f010a 0xbc046c15d03a1 0xbe00b80850702)) (q (w 0x11a428184af0605 0xba042c24f1542 0x7140168097015e 0x1a6400e8684805f) (w 0x189204bc4c70cf2 0x70c3a3402f805e 0x205c357882d022e 0x2f610f818c8153))))) (q (q (q (q (w 0x1a12070c0e90cd9 0x34c05e40e580da 0xfd40bb86af05ee 0x107a069c4d30766) (w 0x185a074c3f3028e 0x4a085c61f02b6 0x16f42e085430ab6 0x1c1c15e401388e2)) (q (w 0x6942cc81f90896 0x64c154814d0002 0xc093400183aa 0x166c0f385550a9a) (w 0x29ac15e84b70b2a 0x24405e87070066 0x11fc48980a50002 0xf6c0094001830e))) (q (q (w 0x8cc3d2871f145e 0xbc0c38001014a 0xc5a000c1d7005a 0x276425d8253034a) (w 0x7544f580c50396 0x694130400389a6 0x2445358385096e 0xba410f85570ae6)) (q (w 0x1fe43d78a570b42 0x134c489853d08fe 0xe10180030196 0x53c33c84c90c95) (w 0x40eb80030f4a 0x6057802f005a 0x189a001c01d0c35 0xc30b401380da)))) (q (q (q (w 0x6e429f4003805a 0x217409482a30786 0x89c3a883d5014a 0x29da057c6190067) (w 0x32452b87030356 0x294269847f0ff2 0x10440c482cf043e 0x40018619015e)) (q (w 0x55447140af805e 0x1dc064c35902fe 0x134c05280af14c2 0xff203bc02f0002) (w 0x205c2d883af090a 0x2be29585710d5e 0x14fc3ee8a570e05 0x80c05781ab090e))) (q (q (w 0x2be10f80a509a6 0x2945308a270191 0x19ac01980af0193 0xb4208800300ee) (w 0xf82001c02f0002 0xaf40ec809d0122 0x105c2cb852d01be 0x1f7452b83f1114a)) (q (w 0x121c44880510092 0x294054852b0392 0x18742698217043e 0x406481cf04ba) (w 0x185c001802f005a 0x89c08d4003805a 0x12605282a28067 0x1ff429980510095)))))))) (q (q (q (q (q (q (q (w 0x15cc2b689130b46 0xcc10f80bd0ae2 0x12e26987af14e6 0xfec02b8a5713f5) (w 0x1bc407584871122 0x87c01983150096 0x12e26987af14e6 0x146316841104ba)) (q (w 0xce53980a50065 0x15e1fd89ad1505 0x185a025c62d0095 0xbc000800300a2) (w 0x34c0324051805a 0x18b4019861d0766 0x2f40bd40338096 0xcc1d981670192))) (q (q (w 0xbc016800300a2 0xe0c380018002 0xce14f84b30f5d 0x39428383bb11c1) (w 0x4001802f000a 0xbc124802d0c2e 0x22343ea40018be6 0x8da001c4c51096)) (q (w 0x3b4000402d823a 0x12e0c28000805f 0x185c1bc83bb0089 0x5c0088082808b) (w 0x2401740518c36 0x792004c00103da 0x9e43cd816b0416 0x184c00481030ac6)))) (q (q (q (w 0x41d082270566 0x3040d0861d0c2e 0x4431280510c2a 0x260008185002e) (w 0x19a017c0510c25 0xd343bb801508d6 0x1a9415981f3067a 0x4cc26486a10cf2)) (q (w 0x2ac30e836d01f2 0x18940008009005e 0x40c280170022 0x24c30b40098c36) (w 0x40c280090182 0x2600b80110c4a 0x186a00ac10d00b1 0x2630d89a50012))) (q (q (w 0x1852017c1850cf1 0x14b2028c613121a 0xdd42b68635040a 0x2dc10e8465096a) (w 0x186435b83cd0e96 0x187c0ea81930096 0x1c404a404b81f2 0xcac19f80230bb6)) (q (w 0x4b428b842102de 0xdec07980450776 0x1c64312861706f2 0x12c01a839500fe) (w 0x40288009098e 0x8e00482e70e26 0x431280250c39 0x14401187a50012))))) (q (q (q (q (w 0x2600484cf0c26 0x22011c4cf00a1 0xa943a5403582ae 0x37409f861914c2) (w 0x61430980090002 0x22022c3810002 0x187a001c47f0006 0x116228861d008a)) (q (w 0x47428e8239032d 0x12e0008023008a 0x18841cd80030c3d 0x9431284d30096) (w 0x184c0118001008a 0x133c2288381030e 0x3c05387f2808b 0x2ec01b80b10e32))) (q (q (w 0x9426380091096 0x8c28b89830002 0x11402640378c3e 0x1141ca8036808b) (w 0x431280250c3a 0xb430e40258046 0x9401180010e26 0x8c41780248047)) (q (w 0x1882011c381030e 0xe011861f0006 0xe541cc80450c39 0xe040c380010006) (w 0xe26784cb0c26 0x5c011c77f0c35 0xc30d40178006 0x9600f80008007)))) (q (q (q (w 0xb630987a5002d 0xb601689a50005 0xbc201bc1190d59 0x143404784f904be) (w 0x12e133816c808b 0x13630e879f002d 0x1c7c09483db0091 0x92c0e640498466)) (q (w 0x203c38f81290a7e 0x240dc835f0466 0x5c024862680a3 0x34401a85da8093) (w 0xd6000804d0092 0x5c012805f0185 0x1aa2024c0030012 0x8cc00180250e52))) (q (q (w 0x126024862680b3 0xfb40f284e9084d 0x16c16d80590656 0x2433185e10566) (w 0x94000804d0742 0x12a02cc2330006 0x143400083a1023a 0x12c22680588097)) (q (w 0xd4024850d01a2 0x5c000804d005a 0x141c00b40358c42 0x16843f8852c8093) (w 0x5ac0ec832f0322 0x49442e86d100ea 0x1241e383db156a 0xd7c0dc883300a2)))))) (q (q (q (q (q (w 0xcc012802d03ea 0x2400b8233006a 0xdc03181ec8067 0xe8433485f1023a) (w 0x5a43fe8222806f 0xf1c2d080ef0b3e 0x1c7c02b809308d6 0xb40fa84d3101e)) (q (w 0x8cc01a8025000a 0xcc0018009002e 0x5c2648036802f 0xcc012800902be) (w 0x13401680350002 0x600180050c32 0xe127813f03d5 0x210408089e311cd))) (q (q (w 0x7c21083370352 0x1e5c18583bb021e 0x2600086251042 0x4cc30a84c70c4e) (w 0xc8200bc001000e 0x1a4a012c0010866 0x198432886990006 0x207c1ca844d002e)) (q (w 0x1c3128025098e 0x1ec35240178002 0x20841dd8009005e 0x1082004c001098e) (w 0x196c332833d0452 0x1c41083bb0012 0x191c34940098002 0x198432886990d2a)))) (q (q (q (w 0x61400380170012 0x18942658025103e 0x262678001098e 0x15140d780b90a51) (w 0x76c04d80cd1156 0x122c3928201056e 0x1b84244813f144a 0x240114017849e)) (q (w 0x188c00084388013 0x20fc44940098012 0x9e4390884901be 0x2132016c24f020e) (w 0x121410380390fb6 0x286c50c883f0402 0x31412786391236 0x9f2019c1b905c6))) (q (q (w 0xd608089410456 0x93c31c80bb03a5 0x27fc106403788fe 0x180c137882d01aa) (w 0x18342fd824f0c0e 0xe60088601098e 0xe4401b84cb0c09 0x131c30685fb0072)) (q (w 0xe630380110c02 0x29442b880150921 0xcf423f83a30926 0x5407c8604802b) (w 0xe413680d90c06 0x131c30681330c0e 0x44300814f0bfa 0x17e200ac0090c4a))))) (q (q (q (q (w 0x243008015099e 0x185a00ac6250022 0xb40c34039829e 0x5401c86250022) (w 0x12e00586148093 0x1894108804d8c3a 0x5602480150072 0x12400a87b503a1)) (q (w 0x407e86250022 0x4044f189e0802b 0xa2420f8791035a 0x1260008655067a) (w 0x296419c83a9081d 0xb2404f82d70e2a 0x2ec1c78225055a 0x6cc14880f5001e))) (q (q (w 0xf941c889af015a 0x1243288981004e 0x432a801100de 0xb1c00a8072804f) (w 0x242f940158c4a 0xec08985da8093 0x243c15082ef0726 0x2572028c6170002)) (q (w 0xe4c01d85e90d8a 0x7448782a105de 0x132c067401d8002 0x19bc0f48391006e) (w 0x14404b801d0ce6 0x18941b680490a9e 0x133c01f4051802a 0x7408985de807f)))) (q (q (q (w 0xbbc1c984cf0076 0x77c000890f0542 0x543128051007e 0x543ef8048803b) (w 0x2a64109403b803a 0xfe000802d0cc2 0xa1a028c00105b1 0x2a640e385ab0262)) (q (w 0xfc32880510cc2 0x12401d80a30d32 0x18942638015003a 0xb4026403f8002) (w 0xec00e80490c4a 0x416c8026805b 0x914029402782ea 0x2401680270272))) (q (q (w 0x5400e80490076 0x1ba004c03f0c4a 0x133c26587bd031e 0x240ca808d0372) (w 0x74024803b007e 0x543128011098e 0x4604480098046 0x1304004c0090c45)) (q (w 0x19bc397864a802b 0x117c1938672803b 0x271c1fa85d10f9e 0x117c3374023889e) (w 0x1872011c7790046 0x4422c80230636 0x1de400a861b0092 0xaa008c6250012))))))) (q (q (q (q (q (w 0x2a8c31340238f3a 0x12400885a90046 0x187c00480150c36 0x17ca004c009089e) (w 0x4600080fd115e 0x206a00ac00101cd 0x1abc38f83ed0f6e 0xeec265824f09be)) (q (w 0x400483951042 0x8e30a80110c36 0x7c2013c0fb0011 0x1dac09b81590242) (w 0x1ba410a821b010e 0x134c40b8a1d033e 0x126c016c001049e 0xa9c39e82f10616))) (q (q (w 0x400483a10866 0x86c0ce84aa8077 0x6e413e891b00d6 0xb41f683f9090e) (w 0xec29086af102e 0xbc418584f509be 0xe8421982a70e7a 0x93c00480270c3a)) (q (w 0x4401186150002 0x6c39640238be6 0x5600a80228037 0x6f2011c1330c41) (w 0x48a013c4e7049a 0x17142e5857b10e2 0xfbc432824d091e 0x1f4c159880507e6)))) (q (q (q (w 0x240c380c3027e 0x83c091402d8936 0x1cd424785c50af6 0x20141f983ef10ca) (w 0xee09f87d30566 0xb401d844d0cc5 0x240c380070936 0xeb4063402d8002)) (q (w 0x209c2d0859d00aa 0xeec411403b93a2 0x157439c8331055e 0x1eb40c0846b0076) (w 0x18840dc833d03e6 0x7c016843306da 0x2400a8025030e 0x4168402d8002))) (q (q (w 0x189a016c02d0077 0xe840db8591008a 0xa9c17880c3069e 0x439e84330742) (w 0x14340068662807f 0xfc3348409089a 0xe8415382f1000e 0x36000873d0866)) (q (w 0x8b4522802709c9 0x176c4de84290776 0x1024310815f0b22 0xa9c178830b0c4e) (w 0x2439e84330742 0xb430e801f001a 0x400a8025030e 0x17cc00080070c2a))))) (q (q (q (w 0x56288811e801b 0x53c339401f8002 0x85c3d940258a9e 0x53c269866f0bee) (w 0x11fc3fc825304aa 0x9408580091226 0x1e540044025830e 0x3401180250c3a)) (q (w 0x9630e800d0dde 0x135c48980f91035 0x9e00484df049e 0x61a016c2e504ad) (w 0x841d54027804e 0x4140df853f08aa 0x15c42b4804f0aee 0x95412985f708da))) (q (w 0x112400084d314ae 0x244c23f87f90043 0xe4208800901fa 0x61c0608001004e) (w 0x8b4083802c804f 0xb6004814f0c2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,65289926931155452428738601),(2,712789),(3,12953264180),(4,1745020),(5,139103321989175),(6,136353736482840),(8,14294515736),(9,1736830),(10,1148541612990799924),(11,2576143349365575092878768225984536),(13,20098022744131823883872428490358807751238672261166),(14,554657590606017942430083981337),(15,140202833617041),(16,122730971546597971094626728258319974456793261410680857),(17,917544),(18,1117015867184832552),(19,68009936175252331930386457),(20,16710631448),(21,2039848),(22,7858821917895981072409),(23,1144031413609152584),(24,2555893129225628389310410262913049),(25,38387564128774040056045593),(26,314467903397338815336366399520),(27,65289926931160952537096247),(28,589864),(29,1253440),(30,126458200227942),(32,65289669010055928600780935),(33,37782068178787746623897644),(35,90170222338100),(37,139103320932407),(40,824198868345626649),(48,100609676443681),(52,84121833865256),(54,2089172),(57,1761334),(60,84122438516788),(61,508960090381426753),(62,1499262),(64,2662693),(66,2576138397605417946854069002158124),(67,33854018585804027250221100),(76,106113677393944),(80,4685936913316292403225),(89,4685936913317500477465),(90,14295277620),(95,8485894127209840713753),(96,835624),(97,1974374),(108,1013416029232005144),(109,563003285842657312),(112,109959619199048),(113,8486403041664314974233),(116,463924093772226592),(117,4686022496002326732808),(120,53330676531248),(123,16980295801),(124,1892392),(126,11073388584),(128,1824027674583572545),(136,139646366089276),(143,9445881507352281227316),(149,106114751537192),(152,106115691372596),(153,1974312),(158,68727664771117),(164,477901680581208796550788677695),(167,1646632),(169,1117024664419893289),(175,62127306252305),(176,6752071343057886674985),(177,792724804889280552),(178,1753173),(184,1416249785051858071799064684793700401908359192),(189,572025878663061566),(190,1013426472713093184),(193,123709488275528),(194,14295834777),(195,1032278),(197,864775246732394560),(202,131949851967574),(204,1459212463857246245),(205,1139542655241158743),(209,14363033726),(212,571992889958408224),(216,4169356017261548478489),(218,508967235394977837),(224,126452293746774),(240,972894630654926900),(241,1499222),(247,118761551241268),(251,954863183070994486),(257,917576),(260,8892344059559316553780),(263,567522276753776686),(276,12885696545),(279,954846692275626008),(282,572025879065534511),(283,8892344071655957995680),(285,562985691509088288),(286,139654150996040),(287,572013780679335944),(301,38083524748825525051768854),(306,27808430148949908442652697),(309,34155475169369098644045873),(311,572019281593229374),(314,562985690569449504),(315,68727664713793),(317,27203967257159742351622150),(320,1892438),(326,55313042283376089710125129),(330,572019281995743270),(348,34155733477834273908514848),(349,4058747614811174461495),(367,116560447070262),(368,563012082338471968),(371,1761406),(373,807162900397206027469699883031),(374,1144030862041161821),(379,563017030140936269),(384,117661972742198),(394,314474552268048816757071593516),(401,9335133488910176878647),(413,117661972824128),(419,3800421132488084480022),(425,123709689569481),(447,3800358072196287201305),(471,6376087637),(473,572025878663061551),(480,212949263467218826628199448582),(497,3800443657084364988487),(519,3542202753600629358668),(537,117108257234996),(562,6174711827),(585,69826370822199),(607,2039910),(610,4685981958111276490793),(658,67625804152854),(664,213858904293420),(677,314474553079719074496963362862),(678,3350807),(679,1974344),(687,37783101264014815430705177),(692,216057927548972),(695,213861052039244),(702,68727060791341),(706,2039934),(718,222657145061452),(727,572025876515315744),(763,572025879736991852),(793,572019281995808830),(797,572010485164662857),(799,1639378441399410732),(855,69827377741886),(856,1892464),(857,8389304385),(860,463922444504735766),(861,117661972496408),(862,47832447057945),(863,572024230469492798),(864,1753300),(868,4132561602807366795308),(876,309514329667076999896604573728),(880,4685968447310448222249),(881,977365238222078024),(884,563017027993190445),(886,5704925261),(887,53332152868889),(894,1139537157682937943),(896,3320765255823988736044),(897,3542202751401538994252),(899,69827377619015),(909,508942496181854240),(911,69827377725500),(914,571992890495352870),(920,38387195238940657437827113),(923,123709756711113),(930,40136536825881),(931,69827377856604),(938,6752080344761731047497),(939,4169401049959085973529),(943,563017031214399533),(948,14942245545809868374022),(950,68727664648261),(961,53332018651161),(964,14942425702990713929806),(974,3800421132487614603289),(990,328789163828887577),(995,8389304402),(998,508960089911664672),(1002,495452588557656105),(1006,69827377872990),(1007,53331213230105),(1011,2576175541549842782730036271595564),(1015,1013430876732858420),(1018,8855473099851636269140),(1025,463918595878494230),(1030,8855337958878606925848),(1032,139652204838999),(1033,139652339761278),(1034,1153061699789250623),(1035,69827377872958),(1036,1135007166018068534),(1037,1135033556780195901),(1038,1135017062092513341),(1046,69825498669118),(1056,69825498669088),(1066,8389361723),(1073,2576143337577404545406726624821264),(1077,56631425687559),(1079,463924644064911433),(1081,563012080190693401),(1088,572024229395554336),(1089,572025876515348512),(1090,40134926139417),(1091,247720521641435143),(1102,67103352950408151892246566),(1116,2089231806845254059076751080964100),(1124,117110606078004),(1126,572025877454987272),(1146,40133852315665),(1151,572025878461554743),(1153,4686022496006085025847),(1156,1035911484024823841),(1157,4686035998007800373303),(1161,572025879736934462),(1165,571992890830938160),(1180,1819489987276906528),(1186,38386715538020300621275180),(1188,4612235519709502054470),(1205,572025879535558743),(1208,423386197419933721),(1222,391853303446970393),(1231,4649011904371877331020),(1233,563017029335531597),(1240,37480869867659605177909324),(1250,1892424),(1254,508967237542551600),(1259,495452587550908438),(1265,222105711386670),(1279,53331481927712),(1280,463901001410486280),(1291,572008833883758630),(1298,4685936903971114770473),(1301,463904850170945558),(1304,4686036006804967137335),(1311,360328106927792153),(1325,1819524072808636460),(1337,47831507476487),(1349,88859811120683203371794438),(1357,68726724984891),(1360,572024230267854903),(1363,10773132748769539981316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600761 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9c01c80b30181 0x178c08286bc8073 0x19e432d8511023e 0x12044cf403f8002) (w 0xaec292894906d2 0xacc35c83471006 0x542f54045818a 0x23d402286a10cc6)) (q (w 0xb401c803f01f2 0x8c0a78027018a 0x3400480250822 0x1c1c1e040158002) (w 0x19c451281a91106 0x221c13a888501c2 0x8e004845b089a 0x2401185af0329))) (q (q (w 0x540048873020e 0xcc0184023801a 0x242a78621004b 0x2fa013c6bd022a) (w 0x943108027089a 0x2401186bd022a 0x218a011c015001a 0xdfc500823f02e6)) (q (w 0xa72012c05d027e 0x643b68aa70102 0x2804012808b147e 0x134c02e813f06fe) (w 0x221410140198002 0x185411b861c804b 0x9408181090c36 0x6600c8884804b)))) (q (q (q (w 0x1f9a012c0250c41 0x1d1c09e8855128a 0x220417083d31082 0x9e012800909a6) (w 0x9c016c1830c39 0x7fc2ca82ea804f 0x11b438384b70ad2 0x9542fb844b088e)) (q (w 0x4fc489847f04a6 0x42401640318d12 0x940188027804e 0x186a016c1870012) (w 0x3400a8023004e 0x9c22880e0804f 0x540068023005a 0xb3424d8152804f))) (q (q (w 0x540118025004e 0x187a012c281001a 0xb60508027938a 0xc623583db0e8d) (w 0x9400a898d0059 0x20544b8402d801a 0x19c409f8a2b13ae 0x8f432d844d0a1e)) (q (w 0xce062862108b6 0xcc3ce86b10c3d 0x340128023002a 0x1d7c12d4033805a) (w 0x7fc24184b3041e 0x31409f89d70402 0x340128023004e 0x54019802d0012))))) (q (q (q (q (w 0x94377861c804f 0x7c2ed400d801a 0xb400686150c4e 0x8c019802702be) (w 0x128c51f400d802a 0x34039861a802b 0x8e0068612803f 0xbc52d87890db1)) (q (w 0x9d407480db04f2 0x19c403084c9042a 0x1c0c2818b1192 0x400484cd06da) (w 0x6a012c0110be6 0x198c1dd83bf02c2 0xfd43aa871f05ee 0x10cc269896b0766))) (q (q (w 0x44648215000e 0x17cc266800900fa 0x8c008861d004a 0xeec0884011803e) (w 0x232410a87ef0992 0x8c00885f30002 0x4242af40118012 0x1ef40cc80148037)) (q (w 0x2a6c539814b1516 0x152c2b2858b0442 0xc40d8859d0ade 0x5602e84d301d6) (w 0x188430f828d00f9 0x13340a7861703c6 0x80a012c1330012 0x9e004802510e6)))) (q (q (q (w 0x1884004801b0049 0x8c00f861d0a9e 0x104007401b8022 0xa840f08131016a) (w 0x1cdc1a986150002 0x440118027073a 0x1f7c007c6170036 0x6e0088023004a)) (q (w 0x410481031109 0x9e310861d0c2a 0xf1c42a857d0629 0x6c013828d002a) (w 0x7c007836d00a2 0x44011800d004a 0x36011807d0012 0x1304006400f8052))) (q (q (w 0xac00640118c36 0x40f785f2802b 0x7e0628a2a8037 0x8ec18c81af010d) (w 0x41c550827f0d5e 0x137c00d801f1036 0x134c00a844f0022 0x3424d824f0012)) (q (w 0x1814398861c8037 0x743ce8692803f 0xe941cf801f02f6 0x113c004845b0036) (w 0x93c00a8011001a 0x134c48186208037 0x113c30f801b0012 0x117c0064009801a)))))) (q (q (q (q (q (w 0x242c2800c8037 0x1e7400d86168013 0x3c00486128037 0x12fc00a80110036) (w 0x32004c613001a 0x9aa004c0090986 0x9e41f883d10432 0x140c1378421139a)) (q (w 0x1fd419e824f021e 0x36335867f0c9a 0x19cc007c10f0571 0x1a6c08780348023) (w 0x440078015849e 0x26c2007c24f105a 0x43c42089ff067a 0x192c32a863b08fe))) (q (q (w 0x3400781f70ca6 0xbb403d400f8012 0x2400780e10d4a 0x3e099814f01f2) (w 0x206c40e89030029 0x137c269871f1032 0x543598684802b 0x3c07c800907a6)) (q (w 0x1b2007c133029e 0x187a007c00f0012 0x15342cd40158006 0x77443582bd019a) (w 0x1c941008489087e 0x4fc3708017144a 0x40449c401b849e 0x6c0c3401d821e)))) (q (q (q (w 0x74338401b8936 0x116c226801b0382 0x5200dc00f0c26 0x17cc0c3839b08a2) (w 0x186200ac61b001e 0x74008401f8012 0x54127882d003e 0x184c0c3801b001e)) (q (w 0x1bf2007c5f30076 0x242c3128731089a 0x68c1c080090602 0x3c00483810266) (w 0x3e40a7800c8023 0x1b44088009000a 0x6e4078400d8012 0x242c12786250336))) (q (q (w 0x4400682df1022 0x188c004806d001e 0xe04003833a801b 0x3c2f980010012) (w 0x4a006c00d001f 0x1e0c00f40118012 0x1164006c613001a 0x1c6c01540138c42)) (q (w 0x16140068013049e 0x9b41144015801a 0x35c03c4015802a 0x54007401b8002) (w 0xac006400f8c26 0x1d5c15883e2802b 0x7c22f83cd0c2e 0x19c448487cc803b))))) (q (q (q (q (w 0x7c06e844f003a 0x4c006801508be 0x407e400d801e 0x1e0008006801f) (w 0x1a2009c001008d 0x3fc13e40018002 0x9ea00ac24f1236 0x12e40ee886f10d6)) (q (w 0x8040fd8a17096e 0x540d38163026a 0xdd200ac24f078a 0x246c4f184650ed2) (w 0x50c0a28163034e 0xfb444e401d826a 0x7ec50b801b096e 0x4c1278015003a))) (q (q (w 0x19cc0008323001e 0x1a543038399029e 0x1894006861b0266 0xa000c01f000a) (w 0x5c33740138736 0x541cc8002802b 0x7c002861b0026 0x1c30a8001001a)) (q (w 0xe5c00b85fc8027 0x1aec06c85fb0006 0x3400480130c06 0x44000801f000a) (w 0x4e006861c8003 0xec1cc800305cd 0x1c9437481708007 0x93c370848b0912)))) (q (q (q (w 0x14409833b09a6 0x24003813f00da 0x409980130006 0x30c31085f3003e) (w 0x1bb438140018c42 0x12e40ed80428007 0xc30c400583f6 0x122450b87250972)) (q (w 0xe0400680090dc2 0xe061813f049e 0xc22d874501c1 0xe00081330702) (w 0x1ba409f82350009 0x205c47f831909a6 0x268c3814005849e 0x14226803c802b))) (q (q (w 0x3dc31286190266 0xc004806d1026 0x1e74226869c800b 0x186a00bc68d0cea) (w 0x116c00b844f01c6 0x400180050266 0x1602586248007 0x5e1ba813d0d91)) (q (w 0xc00dc0050025 0x2400c866a803b 0x122425c80148033 0x134c40b86af03f6) (w 0x5c3a34015827e 0x54129825507b2 0xe04001800d0032 0x134c000813308b6))))))) (q (q (q (q (w 0xf641324003803a 0x1134338805d119a 0x116c00e8003003e 0xe040c380010266) (w 0xe00486c08003 0x630986210002 0xc4c25a86ed081d 0x13143ea8447075e)) (q (w 0x22e200ac13f08fe 0x15f425c8367052e 0x5e1ec87c706ea 0x4c1cc80370cf9) (w 0x3e400cc0090002 0x4c00485ff02fa 0x196c3718036803b 0xdba011c3810bfa))) (q (q (w 0xa4c2de84a50c7e 0x50c38085310672 0xa5425884d90562 0x93c0da86bf0c66) (w 0x14012c47f0926 0x53c009800b0046 0x3400e80010c4a 0x62002c0f90c3e)) (q (w 0x1c30a84d304ee 0x524095880c800f 0x8bc38f8215050a 0x17ec48982470132) (w 0x181423f8a310fba 0x126c0068009000e 0x3e40a78001000a 0x50c0128084800b)))) (q (q (w 0x28c414a81b50c32 0x423f8009049e 0x2e1c0801b000f 0x3c00680210cd5) (w 0x24489847f0fba 0x5c30b400f8002 0x244c12a847f0926 0xe04003800b001e)) (q (w 0x187c002814f0002 0x5430f400581f2 0xe0400680090c32 0xc2658001000a) (w 0x59426786130022 0x3e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2600761 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3930⟩,⟨(R (R Z326 u5 5) u15 15),Z1647,Z2812,Z4121⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R u101 Z1934 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u14 (R Z692 u10 10) 14) u142 142)⟩,⟨(R u85 Z1103 85),Z2170,Z3608,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1510 14),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u65 Z434 65),(R u114 Z1752 114),Z2869,Z4153⟩,⟨Z883,(R u101 Z1985 101),Z3312,Z883⟩,⟨(R u85 Z1159 85),Z2262,Z3665,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,Z2610,Z4043⟩,⟨Z520,(R Z1791 u33 33),(R u123 (R u121 Z3028 121) 123),Z520⟩,⟨Z946,Z2030,Z3384,Z946⟩,⟨Z1206,(R u14 Z2333 14),Z3817,Z1206⟩⟩,⟨⟨Z164,Z1580,(R u116 (R u114 Z2688 114) 116),Z4070⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u116 Z1861 116),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u116 Z1031 116),Z2061,Z3501,(R u116 Z1031 116)⟩,⟨Z1288,Z2361,Z3903,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1456 21),Z2416,Z3937⟩,⟨Z370,(R Z1655 u92 92),Z2823,Z4126⟩,⟨(R u14 Z790 14),(R u101 Z1941 101),Z3293,(R u14 Z790 14)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,Z1129⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1514 14),Z2483,Z4018⟩,⟨Z488,(R u114 Z1757 114),(R (R (R Z2884 u52 52) u64 64) u184 184),Z488⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1998 101),Z3319,(R (R Z908 u17 17) u50 50)⟩,⟨Z1187,Z2276,Z3689,Z1187⟩⟩,⟨⟨Z149,Z1554,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4050⟩,⟨Z532,Z1809,(R u123 (R u121 Z3038 121) 123),Z532⟩,⟨(R Z959 u17 17),Z2035,Z3427,(R Z959 u17 17)⟩,⟨Z1219,Z2340,Z3824,Z1219⟩⟩,⟨⟨Z176,Z1588,Z2753,Z4078⟩,⟨Z606,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3204,Z606⟩,⟨(R u21 Z1050 21),(R u57 Z2076 57),Z3517,(R u21 Z1050 21)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2372,Z3909,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1475 85),Z2435,(R (R Z3964 u15 15) u79 79)⟩,⟨Z403,Z1712,(R Z2832 u53 53),Z4132⟩,⟨Z794,(R u37 Z1961 37),Z3300,Z794⟩,⟨(R u21 Z1140 21),Z2250,Z3641,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1518,Z2487,Z4025⟩,⟨Z500,Z1771,(R u57 Z2924 57),Z500⟩,⟨(R u114 Z927 114),Z2019,Z3323,(R u114 Z927 114)⟩,⟨Z1195,(R u37 Z2290 37),Z3755,Z1195⟩⟩,⟨⟨Z155,Z1562,(R u116 (R u114 Z2676 114) 116),Z4056⟩,⟨Z541,Z1822,Z3052,Z541⟩,⟨Z970,Z2046,Z3470,Z970⟩,⟨Z1226,(R u14 Z2344 14),Z3866,Z1226⟩⟩,⟨⟨Z184,Z1609,(R (R Z2776 u50 50) u53 53),Z4107⟩,⟨(R Z616 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3209 u122 122) u125 125),(R Z616 u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2385,Z3917,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u14 Z1503 14),Z2450,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u1 Z417 1),Z1730,Z2852,Z4140⟩,⟨Z820,(R u37 Z1972 37),Z3306,Z820⟩,⟨(R u21 Z1144 21),Z2256,Z3649,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1530,(R u116 (R u114 Z2583 114) 116),Z4034⟩,⟨(R Z507 u78 78),Z1782,(R u57 Z2928 57),(R Z507 u78 78)⟩,⟨Z942,Z2023,Z3328,Z942⟩,⟨Z1200,(R (R Z2325 u105 105) u125 125),Z3773,Z1200⟩⟩,⟨⟨Z159,(R Z1576 u15 15),(R u116 (R u114 Z2684 114) 116),Z4064⟩,⟨(R Z559 u79 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3117 57),(R Z559 u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2054,Z3495,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),(R u14 Z2348 14),Z3895,(R u57 Z1245 57)⟩⟩,⟨⟨Z190,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2797 114),Z4113⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u37 Z1910 37),Z3227,(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨(R u21 Z1081 21),(R (R Z2166 u105 105) u122 122),Z3550,(R u21 Z1081 21)⟩,⟨Z1358,Z2394,Z3924,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1388 u89 89) u92 92),Z2411,Z3931⟩,⟨Z332,Z1648,Z2813,Z4122⟩,⟨Z777,(R u101 Z1935 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z777⟩,⟨(R u85 Z1106 85),Z2183,Z3610,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,Z2474,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u65 Z437 65),Z1753,Z2875,Z4163⟩,⟨Z894,(R u101 Z1986 101),Z3315,Z894⟩,⟨(R u85 Z1166 85),Z2264,Z3666,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1544,Z2613,Z4046⟩,⟨Z521,Z1796,(R u123 (R u121 Z3029 121) 123),Z521⟩,⟨Z954,Z2031,Z3422,Z954⟩,⟨Z1213,Z2335,Z3818,Z1213⟩⟩,⟨⟨Z172,Z1583,(R u116 (R u114 Z2689 114) 116),Z4072⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1866,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z1036 u92 92),(R u57 Z2067 57),Z3503,(R Z1036 u92 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3906,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1458 21),(R Z2430 u79 79),Z3938⟩,⟨Z373,Z1656,Z2824,Z4129⟩,⟨(R u14 Z791 14),Z1958,Z3294,(R u14 Z791 14)⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,(R u21 Z1130 21)⟩⟩,⟨⟨Z87,Z1515,Z2484,Z4019⟩,⟨Z489,(R u114 Z1758 114),(R (R (R Z2885 u52 52) u64 64) u184 184),Z489⟩,⟨Z920,Z2011,Z3320,Z920⟩,⟨Z1189,(R u37 Z2278 37),Z3690,Z1189⟩⟩,⟨⟨Z150,Z1557,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4053⟩,⟨(R Z533 u15 15),(R Z1814 u97 97),(R u123 (R u121 Z3039 121) 123),(R Z533 u15 15)⟩,⟨(R Z962 u17 17),Z2042,Z3428,(R Z962 u17 17)⟩,⟨Z1222,Z2341,Z3825,Z1222⟩⟩,⟨⟨Z178,(R Z1605 u79 79),Z2767,Z4103⟩,⟨(R Z612 u92 92),(R u101 Z1889 101),(R (R Z3205 u122 122) u125 125),(R Z612 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),Z3519,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2379 u78 78),Z3911,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),Z2437,(R (R Z3965 u15 15) u79 79)⟩,⟨Z404,Z1723,Z2840,Z4134⟩,⟨Z795,(R u37 Z1969 37),Z3302,Z795⟩,⟨(R u21 Z1141 21),Z2251,Z3642,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1519 14),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4030⟩,⟨Z501,Z1773,(R u57 Z2925 57),Z501⟩,⟨(R u114 Z929 114),Z2020,Z3325,(R u114 Z929 114)⟩,⟨Z1196,(R Z2299 u173 173),Z3756,Z1196⟩⟩,⟨⟨Z156,Z1566,(R u116 (R u114 Z2677 114) 116),Z4058⟩,⟨Z542,Z1825,(R u57 Z3106 57),Z542⟩,⟨Z989,Z2048,Z3488,Z989⟩,⟨Z1231,(R u14 Z2345 14),Z3868,Z1231⟩⟩,⟨⟨Z185,Z1620,(R (R Z2778 u50 50) u53 53),Z4110⟩,⟨(R Z617 u92 92),(R u37 Z1906 37),(R Z3210 u122 122),(R Z617 u92 92)⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3525,(R u21 Z1077 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2387,(R (R Z3919 u15 15) u79 79),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1504,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u1 Z420 1),(R (R Z1735 u33 33) u50 50),Z2859,Z4150⟩,⟨Z821,(R u37 Z1973 37),Z3309,Z821⟩,⟨(R Z1154 u151 151),Z2258,Z3651,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z116 65),Z1533,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4035⟩,⟨Z512,Z1785,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z512⟩,⟨Z943,Z2025,Z3352,Z943⟩,⟨Z1201,Z2329,Z3774,Z1201⟩⟩,⟨⟨Z160,(R Z1577 u15 15),(R u116 (R u114 Z2685 114) 116),Z4067⟩,⟨(R Z564 u79 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3118 57),(R Z564 u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2057,Z3496,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1248 57),(R u14 Z2349 14),(R (R Z3897 u15 15) u79 79),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1630 u64 64) u160 160),(R Z2803 u117 117),Z4115⟩,⟨(R u14 Z674 14),(R u37 Z1911 37),Z3231,(R u14 Z674 14)⟩,⟨(R u21 Z1082 21),(R (R Z2167 u105 105) u122 122),Z3557,(R u21 Z1082 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2399,Z3925,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1449 21),Z2413,Z3933⟩,⟨Z336,(R Z1653 u92 92),Z2814,Z4123⟩,⟨(R u14 Z788 14),(R u101 Z1936 101),(R Z3261 u125 125),(R u14 Z788 14)⟩,⟨(R u85 Z1110 85),Z2188,Z3611,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u14 Z1512 14),Z2475,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u65 Z443 65),(R u114 Z1754 114),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4164⟩,⟨Z897,(R u101 Z1987 101),Z3317,Z897⟩,⟨(R u85 Z1169 85),Z2265,Z3668,(R u85 Z1169 85)⟩⟩,⟨⟨Z139,(R Z1547 u78 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048⟩,⟨Z522,Z1798,(R u123 (R u121 Z3036 121) 123),Z522⟩,⟨Z956,Z2033,Z3424,Z956⟩,⟨Z1216,(R u14 Z2336 14),Z3820,Z1216⟩⟩,⟨⟨Z174,Z1584,(R u116 Z2692 116),Z4075⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 Z1873 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),Z3505,(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2367,Z3907,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1461 21),(R Z2432 u79 79),Z3939⟩,⟨(R Z375 u136 136),(R Z1657 u92 92),(R Z2829 u53 53),Z4130⟩,⟨(R u14 Z792 14),(R u37 Z1959 37),Z3298,(R u14 Z792 14)⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635,(R u21 Z1131 21)⟩⟩,⟨⟨Z88,(R u14 Z1516 14),Z2485,Z4022⟩,⟨Z495,Z1765,Z2909,Z495⟩,⟨Z923,Z2016,Z3321,Z923⟩,⟨Z1191,(R u37 Z2284 37),Z3752,Z1191⟩⟩,⟨⟨Z151,Z1558,(R u116 (R u114 Z2674 114) 116),Z4054⟩,⟨(R Z534 u15 15),Z1818,(R u123 (R u121 Z3040 121) 123),(R Z534 u15 15)⟩,⟨Z967,Z2044,Z3430,Z967⟩,⟨Z1223,(R u14 Z2342 14),Z3854,Z1223⟩⟩,⟨⟨Z181,Z1606,Z2768,Z4104⟩,⟨(R Z614 u92 92),(R u101 Z1891 101),(R (R Z3206 u122 122) u125 125),(R Z614 u92 92)⟩,⟨(R u85 Z1060 85),Z2117,Z3521,(R u85 Z1060 85)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2382,Z3914,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1500,Z2439,(R (R Z3966 u15 15) u79 79)⟩,⟨Z405,Z1725,Z2841,Z4137⟩,⟨Z796,(R u37 Z1970 37),Z3304,Z796⟩,⟨(R u21 Z1142 21),Z2253,Z3644,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1520 14),(R u116 (R u114 Z2579 114) 116),Z4032⟩,⟨Z505,Z1774,(R u57 Z2926 57),Z505⟩,⟨Z936,Z2021,Z3326,Z936⟩,⟨Z1197,(R u101 Z2304 101),Z3765,Z1197⟩⟩,⟨⟨Z157,Z1571,(R u116 Z2679 116),Z4061⟩,⟨Z546,Z1831,(R u57 Z3111 57),Z546⟩,⟨Z992,Z2051,Z3489,Z992⟩,⟨(R u57 Z1239 57),Z2346,Z3870,(R u57 Z1239 57)⟩⟩,⟨⟨Z187,(R (R Z1627 u28 28) u160 160),(R u114 Z2790 114),Z4111⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1907 37),Z3211,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3545,(R u21 Z1078 21)⟩,⟨Z1341,Z2388,Z3922,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u14 Z1506 14),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u1 Z421 1),(R (R Z1737 u33 33) u50 50),Z2862,Z4151⟩,⟨Z822,(R u37 Z1974 37),Z3310,Z822⟩,⟨(R u85 Z1156 85),Z2260,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1537,Z2594,Z4038⟩,⟨Z515,(R Z1787 u33 33),(R u123 (R u121 Z3026 121) 123),Z515⟩,⟨Z944,Z2028,Z3359,Z944⟩,⟨Z1202,Z2330,Z3810,Z1202⟩⟩,⟨⟨Z161,(R Z1578 u15 15),(R u116 (R u114 Z2686 114) 116),Z4068⟩,⟨Z565,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z3129 u53 53),Z565⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2059,Z3498,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1251 57),Z2356,Z3901,(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,Z4117⟩,⟨(R u14 Z681 14),(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z681 14)⟩,⟨(R u21 Z1083 21),(R (R Z2168 u105 105) u122 122),Z3560,(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3928,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1452 21),Z2414,Z3936⟩,⟨Z353,(R Z1654 u92 92),Z2815,Z4124⟩,⟨(R u14 Z789 14),(R u101 Z1938 101),Z3292,(R u14 Z789 14)⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3612,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1513,Z2482,(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z455 u89 89) u105 105),(R u114 Z1755 114),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4167⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1995 101),Z3318,(R (R Z906 u17 17) u50 50)⟩,⟨Z1182,Z2267,Z3670,Z1182⟩⟩,⟨⟨Z141,Z1553,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4049⟩,⟨Z528,Z1800,(R u123 (R u121 Z3037 121) 123),Z528⟩,⟨(R Z957 u17 17),Z2034,Z3425,(R Z957 u17 17)⟩,⟨Z1217,(R u14 Z2339 14),Z3823,Z1217⟩⟩,⟨⟨Z175,Z1586,(R u116 Z2698 116),Z4077⟩,⟨Z600,(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z600⟩,⟨(R u21 Z1046 21),(R u57 Z2074 57),Z3506,(R u21 Z1046 21)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2369,Z3908,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1462 21),(R Z2434 u79 79),(R (R Z3963 u15 15) u79 79)⟩,⟨Z400,(R Z1658 u92 92),(R Z2830 u53 53),Z4131⟩,⟨(R u14 Z793 14),(R u37 Z1960 37),Z3299,(R u14 Z793 14)⟩,⟨(R u21 Z1133 21),(R Z2218 u105 105),Z3639,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1517 14),Z2486,Z4024⟩,⟨Z499,Z1770,(R u57 Z2923 57),Z499⟩,⟨(R u114 Z924 114),Z2017,Z3322,(R u114 Z924 114)⟩,⟨Z1193,(R u37 Z2287 37),Z3754,Z1193⟩⟩,⟨⟨Z152,Z1560,(R u116 (R u114 Z2675 114) 116),Z4055⟩,⟨(R Z538 u15 15),Z1819,(R u123 (R u121 Z3041 121) 123),(R Z538 u15 15)⟩,⟨Z968,Z2045,Z3446,Z968⟩,⟨Z1225,Z2343,Z3865,Z1225⟩⟩,⟨⟨Z182,Z1608,Z2769,Z4105⟩,⟨(R Z615 u92 92),(R u101 Z1895 101),(R (R Z3207 u122 122) u125 125),(R Z615 u92 92)⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3522,(R u85 Z1062 85)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2383,Z3916,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1501,Z2444,(R (R Z3969 u15 15) u79 79)⟩,⟨Z406,Z1727,Z2842,Z4139⟩,⟨(R Z802 u15 15),(R u37 Z1971 37),Z3305,(R Z802 u15 15)⟩,⟨(R u21 Z1143 21),Z2254,Z3645,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R u116 (R u114 Z2580 114) 116),Z4033⟩,⟨(R Z506 u78 78),Z1775,(R u57 Z2927 57),(R Z506 u78 78)⟩,⟨Z941,Z2022,Z3327,Z941⟩,⟨Z1199,(R u101 Z2311 101),Z3769,Z1199⟩⟩,⟨⟨Z158,(R Z1574 u15 15),(R u116 Z2683 116),Z4063⟩,⟨Z547,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3112 57),Z547⟩,⟨Z995,Z2052,Z3491,Z995⟩,⟨(R u57 Z1242 57),(R u14 Z2347 14),Z3871,(R u57 Z1242 57)⟩⟩,⟨⟨Z188,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2796 114),Z4112⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u37 Z1908 37),Z3225,(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R u21 Z1080 21),(R (R Z2164 u105 105) u122 122),Z3546,(R u21 Z1080 21)⟩,⟨Z1355,Z2390,Z3923,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R Z429 u10 10) u137 137),Z1749,Z2863,Z4152⟩,⟨Z823,(R Z1983 u167 167),Z3311,Z823⟩,⟨(R u85 Z1157 85),Z2261,Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1539,Z2606,Z4041⟩,⟨Z516,(R Z1788 u33 33),(R u123 (R u121 Z3027 121) 123),Z516⟩,⟨Z945,Z2029,Z3372,Z945⟩,⟨Z1203,Z2332,Z3816,Z1203⟩⟩,⟨⟨Z163,(R Z1579 u15 15),(R u116 (R u114 Z2687 114) 116),Z4069⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u116 Z1850 116),Z3158,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2060,Z3500,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R Z1256 u17 17),Z2358,Z3902,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2811,Z4120⟩,⟨(R u14 Z687 14),(R u101 Z1933 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u14 Z687 14)⟩,⟨(R u21 Z1085 21),(R Z2169 u122 122),Z3606,(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3929,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

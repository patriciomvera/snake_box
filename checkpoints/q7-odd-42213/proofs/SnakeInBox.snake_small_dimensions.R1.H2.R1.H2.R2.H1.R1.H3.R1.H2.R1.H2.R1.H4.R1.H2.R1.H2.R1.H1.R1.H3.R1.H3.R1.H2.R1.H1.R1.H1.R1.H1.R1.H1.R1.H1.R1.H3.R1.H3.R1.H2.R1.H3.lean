import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711590041) (lf 121510733455517) (lf 3277149)) (node (lf 117108257235091) (lf 117111747322053) (lf 62129454243881) (lf 123155772080156)) (node (lf 88521156264080) (lf 14832738501) (lf 2040023) (lf 136354475212896)) (node (lf 3288719399) (lf 120960776315076) (lf 3227927) (lf 3288719399))) (node (node (lf 13221798021) (lf 4094124061) (lf 69825498701911) (lf 3178861)) (node (lf 47830433718279) (lf 12027736546106405347334) (lf 16980517101) (lf 2064508)) (node (lf 56628003282983) (lf 16040730831) (lf 68727731888189) (lf 56628003282983)) (node (lf 7583703087) (lf 119311441764505) (lf 3211559) (lf 7583703087))) (node (node (lf 40134925950983) (lf 139100906021045) (lf 53332622934048) (lf 83572547584016)) (node (lf 14563877015) (lf 44535120437257) (lf 13503584177088541343790) (lf 138550545711156)) (node (lf 26940786663461) (lf 62128917192721) (lf 69827176546366) (lf 26940786663461)) (node (lf 3959857203) (lf 6241869907) (lf 3309875) (lf 3959857203))) (node (node (lf 92918464454789) (lf 4228358177) (lf 15839297700) (lf 109961363914776)) (node (lf 1318945) (lf 745551) (lf 132507057660081) (lf 139651399532616)) (node (lf 483375) (lf 132506252353737) (lf 1157563659344281824) (lf 483375)) (node (lf 34638307680295) (lf 68725987057741) (lf 3211591) (lf 34638307680295)))) (node (node (node (lf 1204359) (lf 136351657033880) (lf 139103322218701) (lf 3244383)) (node (lf 99516339658901) (lf 13490495621) (lf 66528037642313) (lf 138548935098396)) (node (lf 29140078338053) (lf 1695823) (lf 2089143) (lf 136354877866086)) (node (lf 3154436111) (lf 990910679573102740) (lf 3162395) (lf 3154436111))) (node (node (lf 4764803079) (lf 4094074925) (lf 12913153249393756520526) (lf 3342701)) (node (lf 10256632912558071889926) (lf 113812943986823) (lf 16980484301) (lf 117659019165736)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 68727664771132) (lf 56628540203047)) (node (lf 7583703085) (lf 123709622493385) (lf 3326247) (lf 7583703085))) (node (node (lf 40134925950981) (lf 139100905906333) (lf 9445746397716005191888) (lf 100065222246416)) (node (lf 1270064574820999186) (lf 468418346611163144) (lf 140203907735727) (lf 117659958689846)) (node (lf 468400752277372964) (lf 101553901350691461298454544) (lf 141304359002361) (lf 468400752277372964)) (node (lf 11289668611578937106450) (lf 14967087323) (lf 3211583) (lf 11289668611578937106450))) (node (node (lf 110512261177481) (lf 4161241136) (lf 61029808365639) (lf 126454038577176)) (node (lf 2214830097) (lf 1794255) (lf 9445818464107209818288) (lf 131955623329876)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 3219847) (lf 4094042157)) (node (lf 34088551858214) (lf 51132995575837) (lf 3162443) (lf 34088551858214)))) (node (node (node (lf 2483101701) (lf 8254890043) (lf 139103053717661) (lf 3342687)) (node (lf 117108525670533) (lf 47834058006599) (lf 13282160193960348811304) (lf 1490998)) (node (lf 12148088997) (lf 6375989319) (lf 2039929) (lf 138554572243056)) (node (lf 4058562945784431820814) (lf 52232641372183) (lf 3293473) (lf 4058562945784431820814))) (node (node (lf 10134560903) (lf 8389107757) (lf 140202833862875) (lf 3309935)) (node (lf 118207768879239) (lf 1035945575865442438) (lf 69826572574823) (lf 138549740404776)) (node (lf 10847144907794660253702) (lf 62128917192783) (lf 140754468831420) (lf 10847144907794660253702)) (node (lf 7583703057) (lf 119311307448473) (lf 3260715) (lf 7583703057))) (node (node (lf 40134926082057) (lf 8523341883) (lf 9445746397715736690848) (lf 131951059927056)) (node (lf 51131384569883) (lf 972891882211819716) (lf 62129856716849) (lf 138550679928886)) (node (lf 11342766217) (lf 132506252353743) (lf 141304358904033) (lf 11342766217)) (node (lf 4026966066) (lf 68725987057755) (lf 3350935) (lf 4026966066))) (node (node (lf 3422740499) (lf 1613893) (lf 495453140528414790) (lf 139648178307096)) (node (lf 53328528744465) (lf 6241787981) (lf 1007699) (lf 123159664394326)) (node (lf 4094009357) (lf 5704933395) (lf 3293443) (lf 4094009357)) (node (lf 12282405033) (lf 105180088500219139439820828) (lf 3293515) (lf 12282405033)))) (node (node (node (lf 306264566675865605) (lf 12819341499) (lf 1826911) (lf 3309923)) (node (lf 1237015) (lf 56629748359175) (lf 62129722466349) (lf 1835104)) (node (lf 810742502202318980) (lf 7449731087) (lf 8523833435) (lf 139654889193596)) (node (lf 1450033) (lf 51682885550102) (lf 3227941) (lf 1450033))) (node (node (lf 1122313) (lf 68723570810909) (lf 53332690051153) (lf 3187075)) (node (lf 1677901832) (lf 40136939708425) (lf 69826572574767) (lf 116560312827956)) (node (lf 127004935774343) (lf 53331750395921) (lf 2089087) (lf 127004935774343)) (node (lf 132503030849681) (lf 9150593986187843240088) (lf 3211569) (lf 132503030849681))) (node (node (lf 92918464454791) (lf 69823216705591) (lf 1933508) (lf 1245208)) (node (lf 88521223397525) (lf 972891882211819656) (lf 508967238281003056) (lf 123158724870216)) (node (lf 11879653513) (lf 132505178579145) (lf 141303956250849) (lf 11879653513)) (node (lf 12685058197) (lf 68725718605853) (lf 3260741) (lf 12685058197))) (node (node (lf 10403094675) (lf 46734412128261) (lf 15503777959) (lf 100066027552796)) (node (lf 88521223381137) (lf 7315628109) (lf 679987) (lf 138552827412566)) (node (lf 15906218149) (lf 50583239802948) (lf 3178761) (lf 15906218149)) (node (lf 16711606441) (lf 105181121531399715324264476) (lf 3293521) (lf 16711606441))))) (node (node (node (node (lf 155653) (lf 16711491737) (lf 123709890928845) (lf 3293533)) (node (lf 117108525670547) (lf 13758963909) (lf 66527500755017) (lf 126454307012636)) (node (lf 1351717) (lf 15906480325) (lf 2039991) (lf 138553498501216)) (node (lf 4228259887) (lf 120960776315028) (lf 3277079) (lf 4228259887))) (node (node (lf 1105927) (lf 8389107771) (lf 69825498701903) (lf 3195245)) (node (lf 47832447000599) (lf 12027736550504854511622) (lf 16175177933) (lf 2080894)) (node (lf 30239321546759) (lf 14966972615) (lf 68726792364093) (lf 30239321546759)) (node (lf 3288703017) (lf 123709622509769) (lf 3227943) (lf 3288703017))) (node (node (lf 13745036271621) (lf 139100906021021) (lf 53332622835744) (lf 85771570872336)) (node (lf 10805780629) (lf 57729259970569) (lf 13503584176538181550126) (lf 139650057355316)) (node (lf 22542605918217) (lf 101553310987325458780586000) (lf 69827176415294) (lf 22542605918217)) (node (lf 3557187603) (lf 8255152219) (lf 3326259) (lf 3557187603))) (node (node (lf 110511187370117) (lf 4228259873) (lf 1892455) (lf 116558433779736)) (node (lf 18143888220177) (lf 181425459019852) (lf 1153054011731837136) (lf 117661971955796)) (node (lf 163831125229612) (lf 123709085524113) (lf 3162371) (lf 163831125229612)) (node (lf 34638307680279) (lf 53332555702301) (lf 3227975) (lf 34638307680279)))) (node (node (node (lf 9798992004) (lf 136351522816152) (lf 139103322218653) (lf 3277151)) (node (lf 117108525703317) (lf 14295867589) (lf 66528037642281) (lf 139648446742556)) (node (lf 1315075283132653572) (lf 5436465223) (lf 1892567) (lf 138553901154406)) (node (lf 7449468967) (lf 1761367) (lf 3293467) (lf 7449468967))) (node (node (lf 2617434119) (lf 4094074909) (lf 12913288357932669026382) (lf 3211631)) (node (lf 10256777027746147745798) (lf 118210990497927) (lf 16980484269) (lf 123156577386536)) (node (lf 56628003266567) (lf 1712209) (lf 68726725247036) (lf 56628003266567)) (node (lf 3288670225) (lf 136904298930389) (lf 3162411) (lf 3288670225))) (node (node (lf 22541666230281) (lf 851282596235411612) (lf 8302034753247350751392) (lf 117657408552976)) (node (lf 1270064576834273307) (lf 468418346611146760) (lf 1974385) (lf 123157516910646)) (node (lf 468396903785332744) (lf 123709085573321) (lf 141304359002353) (lf 468396903785332744)) (node (lf 1482805) (lf 122060556427418) (lf 3277119) (lf 1482805))) (node (node (lf 110512261243017) (lf 4161241120) (lf 61029808365607) (lf 131951596797976)) (node (lf 53328528777233) (lf 14631420108) (lf 1153054011731607728) (lf 136353669906516)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 3227907) (lf 7315267629)) (node (lf 34088551858198) (lf 68725718556701) (lf 3195211) (lf 34088551858198)))) (node (node (node (lf 4630585349) (lf 4228341811) (lf 139103053652125) (lf 3162467)) (node (lf 117110136348821) (lf 56630151028807) (lf 1941613) (lf 1638472)) (node (lf 11342749829) (lf 7449731143) (lf 8523849851) (lf 139654083887216)) (node (lf 12819243183) (lf 51682885648454) (lf 3326241) (lf 12819243183))) (node (node (lf 13355786375) (lf 8389107741) (lf 123710025162959) (lf 3342703)) (node (lf 1253401) (lf 1646665) (lf 62129856897103) (lf 139649252048936)) (node (lf 10847144912193109417990) (lf 53331750395977) (lf 140754468700348) (lf 10847144912193109417990)) (node (lf 91882494582086001678942224) (lf 136903762026649) (lf 3309867) (lf 91882494582086001678942224))) (node (node (lf 79790579942186610048679940) (lf 4228309039) (lf 9445746396616225063072) (lf 138548129792016)) (node (lf 51131384602653) (lf 7969930299079227113608) (lf 62129722695729) (lf 139650191573046)) (node (lf 11879653541) (lf 123709085573265) (lf 141304224751857) (lf 11879653541)) (node (lf 3557179428) (lf 53332555816989) (lf 3178821) (lf 3557179428))) (node (node (lf 5570224147) (lf 46734412161093) (lf 495453140528414758) (lf 1277980)) (node (lf 6509830169) (lf 7315529805) (lf 1007667) (lf 126458199326806)) (node (lf 7315365933) (lf 6107619411) (lf 3318163) (lf 7315365933)) (node (lf 12282405017) (lf 105181121531399715726983196) (lf 3342667) (lf 12282405017)))) (node (node (node (lf 10000343173) (lf 12685107355) (lf 53332690034775) (lf 3342691)) (node (lf 30238247673875) (lf 56630687948871) (lf 1639378441600868396) (lf 1884262)) (node (lf 1368103) (lf 4058707078566841466894) (lf 8523833403) (lf 1368103)) (node (lf 3288719401) (lf 999917878962077846) (lf 3309861) (lf 3288719401))) (node (node (lf 13745036271623) (lf 68723570745373) (lf 53332690051105) (lf 3219847)) (node (lf 17593863946248) (lf 57729796874311) (lf 69826438291535) (lf 123157382692916)) (node (lf 127005875298439) (lf 62128917192777) (lf 69827243532351) (lf 127005875298439)) (node (lf 132503030833297) (lf 9150593986187843141784) (lf 3309873) (lf 132503030833297))) (node (node (lf 110510650499207) (lf 69823216672815) (lf 1933476) (lf 92369177608216)) (node (lf 103914654638235) (lf 972891882211803272) (lf 508967238012370992) (lf 126457259802696)) (node (lf 792726454291169416) (lf 114912724066449) (lf 1157564759124410608) (lf 792726454291169416)) (node (lf 12148056213) (lf 53332555767885) (lf 3293509) (lf 12148056213))) (node (node (lf 10403111059) (lf 1459212463857270853) (lf 130857387475110) (lf 109961632350236)) (node (lf 123705863938201) (lf 3984911095072614285324) (lf 67076786634802) (lf 139652339056726)) (node (lf 15906349229) (lf 6174711890) (lf 3211529) (lf 15906349229)) (node (lf 16711606425) (lf 123709890978005) (lf 3178845) (lf 16711606425))))) (node (node (node (node (lf 141838207991812) (lf 100067639099544) (lf 139103322218709) (lf 3342685)) (node (lf 117110136283283) (lf 14295834821) (lf 66527500754985) (lf 131951865233436)) (node (lf 29140078370853) (lf 15906611405) (lf 2089191) (lf 139653010145376)) (node (lf 7449485359) (lf 118761551593620) (lf 3293463) (lf 7449485359))) (node (node (lf 1543577607) (lf 33539064504349) (lf 69825364451415) (lf 3244397)) (node (lf 47832446984211) (lf 118211393167559) (lf 16175177901) (lf 100066832859176)) (node (lf 56628540153895) (lf 16040714439) (lf 68727664902236) (lf 56628540153895)) (node (lf 62125695672361) (lf 123709622509721) (lf 3260711) (lf 62125695672361))) (node (node (lf 22541666164741) (lf 139100905971885) (lf 53332488618016) (lf 1179664)) (node (lf 7969714099905612644488) (lf 468418346611163204) (lf 132507192058063) (lf 109963377180726)) (node (lf 57727112241189) (lf 101553901283135817486237712) (lf 69826371108926) (lf 57727112241189)) (node (lf 3959873587) (lf 6376087635) (lf 3277117) (lf 3959873587))) (node (node (lf 110512261111941) (lf 4094042145) (lf 61029942616135) (lf 117657945423896)) (node (lf 2214830105) (lf 1695949) (lf 1153054011731837104) (lf 123159530176596)) (node (lf 12483674284) (lf 132505178546321) (lf 3187075) (lf 12483674284)) (node (lf 30239992635415) (lf 68725987057693) (lf 3293511) (lf 30239992635415)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 139103053717709) (lf 3293535)) (node (lf 117108257235077) (lf 14295801989) (lf 62129453998121) (lf 1376296)) (node (lf 1315079681447600132) (lf 6376005711) (lf 1892535) (lf 139653412798566)) (node (lf 4228243471) (lf 52232641470535) (lf 3326235) (lf 4228243471))) (node (node (lf 4764917767) (lf 8389107765) (lf 12913288357382577635406) (lf 3244399)) (node (lf 10256777044238822162438) (lf 127007083520135) (lf 1135039063399170220) (lf 126455112319016)) (node (lf 56628540137479) (lf 53331750412361) (lf 141304224653533) (lf 56628540137479)) (node (lf 7583703081) (lf 123709622493337) (lf 3195179) (lf 7583703081))) (node (node (lf 40133852274697) (lf 1564735) (lf 9445746397716005191840) (lf 123154966773776)) (node (lf 102265051635858) (lf 114912455614661) (lf 62129856946257) (lf 126456051843126)) (node (lf 468400752277372936) (lf 132505178595529) (lf 141304359002337) (lf 468400752277372936)) (node (lf 33538661834789) (lf 1810525) (lf 3309887) (lf 33538661834789))) (node (node (lf 44532435656713) (lf 4161142816) (lf 56631493189671) (lf 136349643374616)) (node (lf 6509830173) (lf 1679437) (lf 1153054011597390000) (lf 138552693194836)) (node (lf 4094009381) (lf 5839167571) (lf 3252619) (lf 4094009381)) (node (lf 30239925518358) (lf 68725718491165) (lf 3244363) (lf 30239925518358)))) (node (node (node (lf 2483134469) (lf 4228341787) (lf 8265136760400524181660) (lf 3195235)) (node (lf 117110136283269) (lf 56630687899719) (lf 68727060930637) (lf 1736788)) (node (lf 12148121765) (lf 5302181903) (lf 8389615707) (lf 138555109113976)) (node (lf 16040468655) (lf 51682885648406) (lf 3178789) (lf 16040468655))) (node (node (lf 11208351879) (lf 33538661785629) (lf 140202833862863) (lf 3252619)) (node (lf 17593863946248) (lf 44535120453701) (lf 62129856897071) (lf 100067638165556)) (node (lf 96218610196615) (lf 62127843418185) (lf 139104060407996) (lf 96218610196615)) (node (lf 97318524493969) (lf 136904298930377) (lf 3326251) (lf 97318524493969))) (node (node (lf 79791760533807327459983364) (lf 8523341879) (lf 23757373539) (lf 139647641436176)) (node (lf 270233571774644236) (lf 936859236700815496) (lf 62129722499121) (lf 116561655005256)) (node (lf 97318121808009) (lf 132505178595473) (lf 141304224751841) (lf 97318121808009)) (node (lf 4026966052) (lf 68725718605909) (lf 3195205) (lf 4026966052))) (node (node (lf 369322658980085779) (lf 42336097181701) (lf 468430992672604198) (lf 92369446043676)) (node (lf 6509830161) (lf 6241755205) (lf 811091) (lf 131955757547606)) (node (lf 7315234829) (lf 5839151123) (lf 3326211) (lf 7315234829)) (node (lf 16711606453) (lf 105181121531399715726917660) (lf 3178833) (lf 16711606453)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 69825498701915) (lf 3211625)) (node (lf 47830433718291) (lf 56630687883271) (lf 1639371844329504812) (lf 1966192)) (node (lf 30239724216359) (lf 14027448519) (lf 13946306041455445753914) (lf 30239724216359)) (node (lf 62125695688745) (lf 123709622509781) (lf 3326245) (lf 62125695688745))) (node (node (lf 22541666164743) (lf 95509714816837451367415836) (lf 53332689952801) (lf 3277179)) (node (lf 2147688456) (lf 44535120453641) (lf 69826438291503) (lf 126455917625396)) (node (lf 819750800968704134) (lf 53331750363153) (lf 69826438225983) (lf 819750800968704134)) (node (lf 132503030800529) (lf 1794139) (lf 3227955) (lf 132503030800529))) (node (node (lf 110511187370119) (lf 11732696719070832541742) (lf 1605796) (lf 98966247473176)) (node (lf 103914654638229) (lf 647245) (lf 508966138500743216) (lf 131954818023496)) (node (lf 385069) (lf 132506252353741) (lf 1157564759124410592) (lf 385069)) (node (lf 103366241058964) (lf 68725987057749) (lf 3342661) (lf 103366241058964))) (node (node (lf 86321931657363) (lf 1459208065542299652) (lf 66528037642343) (lf 116558702215196)) (node (lf 123705863938193) (lf 14832771277) (lf 2089209) (lf 126458870415456)) (node (lf 15906218125) (lf 5704925252) (lf 3326217) (lf 15906218125)) (node (lf 12148088985) (lf 139103322218715) (lf 3195229) (lf 12148088985))))) (node (node (node (node (lf 1106053) (lf 136351657132200) (lf 123709890928797) (lf 3211615)) (node (lf 86321931657349) (lf 117111478853765) (lf 57731273269289) (lf 136349911810076)) (node (lf 29139809902597) (lf 15906480269) (lf 2089175) (lf 131956831289446)) (node (lf 4228243495) (lf 120960574849172) (lf 3326231) (lf 4228243495))) (node (node (lf 2617319431) (lf 68723570860085) (lf 69825364418639) (lf 3309933)) (node (lf 47832446984199) (lf 127007486189767) (lf 139104396091597) (lf 109962437656616)) (node (lf 56627600613383) (lf 16040845519) (lf 68727664902204) (lf 56627600613383)) (node (lf 3288702993) (lf 119311441666201) (lf 3309863) (lf 3288702993))) (node (node (lf 40133852209157) (lf 139100905971869) (lf 123710025212065) (lf 98965710602256)) (node (lf 1270046982634954770) (lf 468414498119122952) (lf 140203907735759) (lf 116560447045686)) (node (lf 26940786663433) (lf 101553901350691461298487312) (lf 1153061708313116862) (lf 26940786663433)) (node (lf 3691405331) (lf 4501428942933745877018) (lf 3162431) (lf 3691405331))) (node (node (lf 110511187435657) (lf 34088887386144) (lf 57731273252903) (lf 123155503644696)) (node (lf 53328528777241) (lf 1794253) (lf 1085498367919390896) (lf 126458065109076)) (node (lf 3288703013) (lf 132506252353681) (lf 3195139) (lf 3288703013)) (node (lf 34638307581975) (lf 68725718556749) (lf 3342663) (lf 34638307581975)))) (node (node (node (lf 872488965) (lf 4094124083) (lf 121510330736797) (lf 3318163)) (node (lf 117110136316053) (lf 1630279) (lf 66527500509225) (lf 1474612)) (node (lf 11611218085) (lf 7449747535) (lf 1761463) (lf 136355548954736)) (node (lf 7449600047) (lf 47834326425623) (lf 3211553) (lf 7449600047))) (node (node (lf 4765048839) (lf 4094009373) (lf 123710025195735) (lf 3285391)) (node (lf 118207768879251) (lf 1035941177416278150) (lf 1957999) (lf 131952670539816)) (node (lf 10846928735012546469894) (lf 62127843434569) (lf 140754468831452) (lf 10846928735012546469894)) (node (lf 62125695639569) (lf 136903762026697) (lf 3244331) (lf 62125695639569))) (node (node (lf 40134926016521) (lf 4228341815) (lf 9445746397716005126304) (lf 126453501706256)) (node (lf 1286173) (lf 114912455614601) (lf 62129856946225) (lf 131953610063926)) (node (lf 468400752277356552) (lf 114912858284177) (lf 141304358969569) (lf 468400752277356552)) (node (lf 32988906012708) (lf 53332555817045) (lf 3326271) (lf 32988906012708))) (node (node (lf 1812127763) (lf 4026925088) (lf 61029808136231) (lf 138548666662936)) (node (lf 2214797329) (lf 5436448837) (lf 1007715) (lf 139652204838996)) (node (lf 7315234853) (lf 6107603027) (lf 3260675) (lf 7315234853)) (node (lf 34088551759894) (lf 105181121531399715726983244) (lf 3260747) (lf 34088551759894)))) (node (node (node (lf 4630814725) (lf 4501284810151336230938) (lf 9298167940976811278492) (lf 3228003)) (node (lf 6641530511650192507012) (lf 47833655336967) (lf 68727060930605) (lf 1753174)) (node (lf 12148056197) (lf 7449862223) (lf 8389615675) (lf 139654620758136)) (node (lf 11745419407) (lf 47834259308566) (lf 3195173) (lf 11745419407))) (node (node (lf 13356032135) (lf 68723570810925) (lf 1843297) (lf 3162491)) (node (lf 2147688470) (lf 57729259987013) (lf 69826572574799) (lf 109963242962996)) (node (lf 127005338443943) (lf 62128917192781) (lf 1153060608667254972) (lf 127005338443943)) (node (lf 132503030849705) (lf 123709622395033) (lf 3178801) (lf 132503030849705))) (node (node (lf 79791760605864921497911300) (lf 8523341871) (lf 15906414757) (lf 85772107743256)) (node (lf 414364153013288972) (lf 972888033719779464) (lf 508967238281003088) (lf 117661166649416)) (node (lf 11342749833) (lf 123709085556937) (lf 141304224686305) (lf 11342749833)) (node (lf 12685058213) (lf 51133398294557) (lf 3227973) (lf 12685058213))) (node (node (lf 10134659219) (lf 46734143692805) (lf 495453140528185382) (lf 98966515908636)) (node (lf 10625756950164750401552) (lf 7315497029) (lf 811059) (lf 136353804124246)) (node (lf 12684992677) (lf 1744981) (lf 3350935) (lf 12684992677)) (node (lf 12282306713) (lf 105181121517887267174711324) (lf 3211601) (lf 12282306713)))) (node (node (node (lf 11074183301) (lf 4094124085) (lf 53332690001999) (lf 3228009)) (node (lf 30238247673863) (lf 12027664488512367419398) (lf 1639378441399271468) (lf 2031736)) (node (lf 25841275035655) (lf 14966989007) (lf 2072701) (lf 25841275035655)) (node (lf 3288719377) (lf 119311441764553) (lf 3162407) (lf 3288719377))) (node (node (lf 40133852209159) (lf 103916399665309) (lf 53332622934096) (lf 3309947)) (node (lf 10268893321) (lf 57729796874309) (lf 13503521126143398363182) (lf 131953475846196)) (node (lf 1384489) (lf 62127843385361) (lf 69827176546398) (lf 1384489)) (node (lf 3691421747) (lf 6376104027) (lf 3277107) (lf 3691421747))) (node (node (lf 110512261111943) (lf 4228358193) (lf 15839297700) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 745549) (lf 141303419347153) (lf 138551887888456)) (node (lf 483373) (lf 123709085556881) (lf 1157564758855909600) (lf 483373)) (node (lf 1499191) (lf 53332555767837) (lf 3162439) (lf 1499191))) (node (node (lf 99516071190675) (lf 1459212463857246212) (lf 62129454243913) (lf 117658213859356)) (node (lf 123705863905425) (lf 15906513101) (lf 2040039) (lf 131956428636256)) (node (lf 1433647) (lf 6174711876) (lf 3211543) (lf 1433647)) (node (lf 16711590057) (lf 139103053766869) (lf 3244381) (lf 16711590057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4a38dc2950725 0x1b3a38ec29b083e 0x150a38fc6cd08fa 0xdb41ca47218a26) (w 0x149427883788e47 0x1c9e27885428e4b 0xe62394c1bf03a1 0x4740f4472b852a)) (q (w 0x16bc085816304b6 0x15ac2b2856d0b2a 0x2da396c0050ac6 0x12c42a0472f8146) (w 0x1cce250852e8e63 0x1e606c80790199 0xe5206cc4f303d5 0x20c005473589f2))) (q (q (w 0x1ce60df81ea8e6f 0xe6a39dc36d06f5 0xe1239ec433054a 0x74204ac095050e) (w 0x1d0627c873f8456 0x14ba2d2c62f0b49 0x128436047438a92 0x23c1c147458d7e)) (q (w 0x1d2631d85ea8e8f 0xe4c3a5c4f10a7d 0xa0614083808e9b 0x1d3e37083b70e09) (w 0x150a3a8c2ab0735 0x1534299475384aa 0x1d5e2bf80a88eab 0x1d6633b808f0cf9)))) (q (q (q (w 0x6260c6818903d1 0x74a0c6c36108a5 0x124c29a475b837e 0x9723afc3cd0ebb) (w 0x1d8627981c10a7e 0x1d8e27e85010df5 0x16123b2c4a10a6d 0x23c37745738ae6)) (q (w 0x183c2f845858d86 0x1d9e0b182e30b66 0xc5618a83190e99 0xf3418cc21d0a65) (w 0x58c2bb85b48e9b 0x1da639383928b6b 0x9b23b5c2470a65 0x18d42c0476d849a))) (q (q (w 0x22404586b88b03 0x10441c140898eb2 0x100420782ea8d73 0x1dbe0f986a48eb3) (w 0x2a42c3c5770b0d 0x1dce1ee866e8ee3 0xdf23bac0fb0d31 0x10bc3a8477786da)) (q (w 0x1de628c85428ea3 0x11223bdc4a109c5 0x13e41be477d8812 0x16ce2d981628eff) (w 0xbaa3c0c40b0ed5 0x114c19183c90602 0x1c9c1ca478388a2 0x2c4057800a8f0b))))) (q (q (q (q (w 0xf9411c8528815f 0x1e2614283848f0f 0x116a3c5c1ad04d9 0x384137478d8926) (w 0xcac01c82da8f1f 0x1e4e28985288f23 0x9b217fc2ff08b1 0xa2c1c0479584aa)) (q (w 0x9540f4479785d6 0x1e6e11687928f33 0x18aa3cec28508b9 0x12fc3cfc2e30e92) (w 0x1e8e27987528f43 0x15aa3d2c4210f32 0x142d787a78c6a 0x15942e9827e8f53))) (q (q (w 0x12b23d5c2e30bd2 0x1eb622c845d02f2 0x1ebe120824502c9 0xb8c00287a70bd9) (w 0x1ec600b814a8f4f 0x142b385690ead 0x1ece0df81ce8ad3 0x7a23dac4210725)) (q (w 0x9240b247b7837e 0x15dc2ba42438486 0x15de3c685248aeb 0x1ee62b285d304f9) (w 0xe4a3ddc2e30bd2 0x144c29247bd86da 0x1f0612a87b68f7f 0x11023e1c3df06f5)))) (q (q (q (w 0x13e40e947c581e6 0x8b429447c786f6 0x1f2e19d84448f93 0x3cc3e6c22d04dd) (w 0x12340d6814c8f9f 0x123419d82c88fa3 0x1a423eac0510fa7 0x28c1cc47d78146)) (q (w 0x125c29347d98842 0x1f7619d84428fb7 0x149a3efc48d0299 0xcac22247e1899e) (w 0x1f9611687288fc7 0x15ae2b6856b0009 0x2f22b6c1030aed 0x9c41bf457781e6))) (q (q (w 0x1fa60fa868e8fcf 0xe5a3f5c04b0175 0x1fbe1b687ed8146 0x18ca010c0210231) (w 0x26405b47f18b6a 0x1fd617b85248fe7 0x15943fbc6210939 0x5923fcc2e30bd2)) (q (w 0xf741bf4137826e 0x1ea63d481628ff7 0x11123fec0f10889 0x13cc0e847ff867a) (w 0x1f263e4822d1003 0xcec162480387ba 0x16be2d78162900b 0xb1a403c4f703d1)))))) (q (q (q (q (q (w 0x17b4171480980a2 0x202e1ef837e8bdb 0x42a406c77f03a5 0x142b185650b2a) (w 0x2046255845a901f 0xdf2409c22b04dd 0x13cc2a1481584e2 0x20661ed8378902f)) (q (w 0x15962b285630009 0x1ee42b1481b813e 0xf7c2204563800a 0x207621087bc8f73) (w 0x2ea40fc3dd0e75 0x15243514821813e 0x20961b683969047 0x2da413c0a30d2d))) (q (q (w 0x9443f8482981e6 0x14fc2a1818f097e 0x20b602380bc9057 0x20be20683ff05d5) (w 0x2a418c4210885 0x13e40f64833822e 0xa3422e4835872e 0xe5a41cc00b106f)) (q (w 0x28c41a483b89f2 0x20f62798528906b 0x18e42c4483f83a2 0x210611c81d08b13) (w 0xb6a421c28d0711 0xa141c04845850a 0x1aa421086b2908f 0x212e01084589093)))) (q (q (q (w 0x1e6a0bdc17b0959 0x1fc425f479b87ba 0x125c11b8526909b 0xb8c3a48606909f) (w 0x4f2216c42d0e93 0x7ec348413d832e 0x214619d843e832f 0x1a8a429c2010d1d)) (q (w 0x40c0ea48558842 0x124c26c485788ba 0x216e072826e90b3 0x1f7a42ec3eb0e75) (w 0x1440a647df80a2 0x218627a847090bf 0xfac1bd4863872e 0x219e258853e90cb))) (q (q (w 0x1d9a2eac63b0ba9 0x11d2434c4bb097a 0x49423b486b89ea 0x21be277847090db) (w 0x1142438c5130a7d 0x10cc228487386a2 0x21ac1cb487586a2 0x21e61b084ea90ef)) (q (w 0x21ee24784850db5 0xe1243ec4a10a61 0x12c4438487f811e 0x15d62ba80049103) (w 0x1952441c04f0595 0xe5a442c713035e 0xa5423b4887852a 0x222e1b084ec9113))))) (q (q (q (q (w 0x1942446c4b109b1 0xb62447c1ad0356 0x10141c142d986c2 0x224e28985409123) (w 0x225638582330d05 0x225e36f82330cf5 0x2266247848b0db9 0x21fa39ec3a30e79)) (q (w 0x109c18a489b8742 0x1d860df8760862b 0x122b8c5710009 0x15bc00245678ace) (w 0x15be2d58162800b 0x58a2d5c5ad02c5 0x16f40e441638b62 0x16c62df81c88b5b))) (q (q (w 0x7222dec5c10391 0x17a417141c98b86 0x17062f582e28b7f 0xb8a2e1c5ef05c5) (w 0x17cc17145e98be2 0x17ae30b845485c7 0x11522f7c61b08a9 0x186422a45f18c2a)) (q (w 0x115630984548be7 0x1472309c63d0a39 0x18dc28e46158c7e 0x171e31c85c68a3b) (w 0x177a2cfc6390b3d 0x18e42b745df8c72 0x16fe31c85be8adf 0x147222ac63908a9)))) (q (q (q (w 0x18ec2cb451d8c72 0x17f631d85fc8b2f 0x159a30bc63b0c45 0x18ec2d545678c76) (w 0x170631d85c08b57 0x16622f8c63b0be1 0x18d42d145998c6a 0x175e31a85d68b47)) (q (w 0x187a2f1c6350bc5 0x18d42d646198c6a 0x17ae31a85ea8b5b 0x122ecc62f0bb1) (w 0x18bc0b140058c5e 0x170e31785c282c7 0x16422c5c60f0b15 0x183c2ed45918c1e))) (q (q (w 0x179630785e48bb7 0x180a2fcc60f0bf1 0x183c30646038c1e 0x15c630785708c1b) (w 0x173a2f4c60f0bd1 0x17442ce45cf8ba2 0x16362e8858c8b3b 0x15f22d4c5d10b51)) (q (w 0x17442c9457d8ba2 0x7262e881c88b27 0x1746115822d0d11 0x183e0e181c10f51) (w 0x186e0ea81d1020e 0xb6a30fc3611089 0xbaa311c3610512 0x1af2317c431086a))))))) (q (q (q (q (q (q (w 0x15aa31ac6b7052a 0xe541cc8375052e 0x8b411986768c6f 0x18ee1a884488c73) (w 0x9c41c3463d886a 0x211607987ca8c7f 0x22761b8836f0f4d 0x74244fc33b0595)) (q (w 0x26c2b5477f8efe 0x228e20e87789143 0x2296198833705c5 0x1372064c06f0191) (w 0x9ba3afc4450ebe 0x142c148a7835a 0x189c24f48a9815a 0x71c0f548ab8bd2))) (q (q (w 0x1fca457c09b115b 0x107422047f381c2 0x522459c3cf1163 0x13e40f548b58266) (w 0x22e601c814e916f 0x8f611e81630b89 0xb4a2e2c3d31161 0x24c1c148b18552)) (q (w 0x103414048bb8822 0x22fe27981e8917b 0x135a460c12303d9 0xcdc22248c38926) (w 0x228604f88a0918b 0x14a2463c3dd0889 0x6142a048c98a2e 0x6142a248cb8306)))) (q (q (q (w 0x22fc46548cd8306 0x16da45fc1830302 0x16fc2fa48cf8ade 0x11d2468c3450beb) (w 0x6040f748d389ee 0x5a429548d58306 0x232611188c891af 0x2f246cc02d08e9)) (q (w 0xc5c23848db808a 0x236246fc31111bb 0xb7c1a248d98056 0x146c2a148e185c2) (w 0x9aa472c25111c7 0x124c29748e7843a 0x23ae02882c891d3 0x108c221830f0a7d))) (q (q (w 0x23be128826a91db 0x2082478c0510179 0x5ac46b48f3807a 0x50e0a181ec91af) (w 0xe6a47ac093070d 0x12fa47bc28f0832 0x108c2a148f98c5a 0x23f628d854091f7)) (q (w 0x194a47fc4110ce5 0x1c92480c6430822 0x12fa481c2ef05e6 0x145429449058c66) (w 0x23be11188ee920f 0x24260cd81a30b65 0x972485c25704d9 0x23943b3490d8b96))))) (q (q (q (q (w 0x24461b78378921f 0xe6a3d1c7a303d5 0xbaa489c099051e 0x53248ac34d06b2) (w 0x8cc294411f823e 0x10742f4491787ca 0x10742f649198846 0xf74220491b8846)) (q (w 0xce619c8444923b 0x1b4248fc3e50881 0x24c339492187ba 0x249615282ea9247) (w 0x1e8a493c23104dd 0x2141c247a384aa 0x237614988dc9253 0x110a495c3c509f5))) (q (q (w 0xbc14f48df91be 0x24be01c815a925b 0x24c6129812903d1 0x15c4450812d03d9) (w 0x11c2499c5b30b5e 0x237c49ac30f0616 0x164030800a91bf 0x69e0d3826e80c3)) (q (w 0x1fda49bc22d0a4d 0xcf422147f78ade 0x24ee05381309273 0x114249ec25504d5) (w 0xc8c158493f8696 0x250e02e800a9283 0x11c24a2c4a309d9 0x15124a3c4b30526)))) (q (q (q (w 0x120c35649498962 0xc4c150494b8d4e 0x21ae435871a929b 0xe224a7c4890d5d) (w 0x12dc29f4951850a 0x274050857492a7 0x17b4171863712ab 0xa4418a831a92af)) (q (w 0x9c41c04315896e 0x25661d488468637 0xe0a4adc3a912a1 0x101429b495d873a) (w 0xf4420d844092bf 0x258e1f087ca92c3 0x235e11888d704dd 0xdea4b2c36108a1))) (q (q (w 0x11121e2c3bf078a 0x39c05b496781ce 0x1f863f0854092d3 0x14d23a3c3ad0e8d) (w 0x1664085496b8822 0x25be142846092db 0x22424b8c5550f01 0x6ac13649738756)) (q (w 0x25de289875292eb 0x1cc24bcc1bf09f5 0x100c1c4497b84aa 0x25fe250845a92fb) (w 0x11624c0c04d0175 0x4943d24983850a 0x261621089768f4b 0x22f24c3c1bf0e7d)))))) (q (q (q (q (q (w 0x22c35c4989873e 0xb5a4c6c3a11317 0x394135498f855a 0x264e203895a9323) (w 0x26561ab828305a5 0x25424cbc4b11125 0x1d441754951811e 0x18c31147518e7a)) (q (w 0xaac4ca875080c7 0x12b2311c05d0162 0x10bc1e5417d82fa 0x1d4612a8268895b) (w 0x151a4cac4310795 0xb42190c31f0642 0x8c43ed4999850a 0x266e12a81ea8fb7))) (q (q (w 0x267e051899d837e 0x26860d8833f09b5 0x1d924d1c1ad09b5 0x91c43e49a5848e) (w 0x26a61a684ea934f 0x2666152834d1331 0xb4a4d5c0ed04d5 0x2c41cd805d063e)) (q (w 0x25461d88950935b 0x26be04783a10705 0x1e224d8c36105b5 0x124c26e40818102) (w 0x1d924dac5351367 0x152c29747658aae 0x10141c049b78942 0x10142a6852e9373)))) (q (q (q (w 0x26f620c844a9377 0x7b24dfc5a30265 0xefc17149c18e6a 0x96c3b349c385f2) (w 0x5dc01049c584b2 0x154c399402188b2 0x11d40c5812e82ef 0x11fc4a349c788e2)) (q (w 0x27260798658928f 0x12b24e5c22d093d 0xd5c17544ad87fa 0x122438349cd8696) (w 0x183c0e849cf8906 0x274628987868c1f 0x6fc0e180170ad1 0xa024e9c1d103aa))) (q (q (w 0x230408542818806 0x16bc2b88599014e 0xbc1cb48c18b66 0xa824eac0a703da) (w 0x10843c249d78616 0x17043ab478584aa 0x27661e687928eaf 0x18b204ac39f0129)) (q (w 0x155c3bd462d8bc6 0x1d2e3a583948ef7 0x1e224edc405135d 0x15f402a49dd873e) (w 0x278610e853493bf 0x137413783cd0926 0x6c41a080f5088a 0x279617b82c493c7))))) (q (q (q (q (w 0x279e25784190a8d 0x27a628984210a7d 0x2f24f5c49d0a4d 0xad421f49ed81c6) (w 0x27c61d8878893df 0x26a24f9c285070d 0xedc0c649a9898e 0x27d62ab8732831b)) (q (w 0x21f24fbc3db1189 0x102c29949f98a96 0x27f603580c493f7 0x114a4ffc3ad1121) (w 0xbc41fb431f863e 0x1f1621087c49403 0x23b418584f10f69 0x281619584429407))) (q (q (w 0x2562503c28f05ad 0xd9c2284a09880a 0xe74448436781fe 0x283620383829417) (w 0x211a0bec30702f9 0xec40404307873e 0x187e1d4861e8103 0x18a31ec5510c79)) (q (w 0x152c4d34063876e 0x26661cf8998934f 0x272a311c3a70c45 0x109c18a49cb82da) (w 0x240e1f38902862b 0xb8a18ac32f0629 0x2692507c3cf07b6 0x104429949a58816)))) (q (q (q (w 0x21ec4a54a11848e 0x284e2f784fa9297 0xa5405281e30aea 0xe4c1ca8721052e) (w 0x49c01e814a83c7 0x285e0518722942b 0xe5a50cc5f90c4d 0xa5450dc375013a)) (q (w 0x83410781e8943b 0x60c4038472943f 0xa542384807830a 0x18fe31f82c49443) (w 0x1122511c0a30171 0x4ba512c3610752 0x2741ca4a27804e 0x28ae14d87a69453))) (q (q (w 0x28b62e086070855 0x28be05281c703d9 0x28c61f387f506f1 0xb22519c18b0985) (w 0x28d614887bd061a 0x1a5a51bc1670219 0x3ac3394a3990aa 0xc7c2264a3b8c8a)) (q (w 0x6040c584da863f 0x254e2788952947b 0x135c26d816b1155 0x69e07781a6947f) (w 0x7ac0f4802b0155 0xc4019839a9483 0x1464212853e8063 0x36606c85409487)))))))) (q (q (q (q (q (q (q (w 0x291621284270ecd 0xbaa523c1c103a1 0x14ba1a9c35f06a6 0xbc42204a498956) (w 0x12842734a4b8886 0x15c42d38130949b 0x29460fb86d0949f 0x2804529c5c30c01)) (q (w 0x295e3ce86d694ab 0x15e602b85650af1 0x29662d785a3025d 0x136a52dc4270a89) (w 0x10842a24a5d8676 0x298627d861314bf 0x298e27e84ff0e19 0x2996253835909c5))) (q (q (w 0x9ac137824f1211 0xcb414882c494cf 0x29ae25084ec94d3 0xf341ee85350cdd) (w 0x38e071867294db 0x31605880310189 0x29be2df85fb07e1 0x12dc29f830d09ad)) (q (w 0x109c148839294e3 0x24360b1890c94e7 0x29d620f841b0bd9 0x20fa53bc185097d) (w 0x9cc3d34a7987d6 0x2341d8838894f7 0x28c0f54a7d850e 0x178c1504a7f837e)))) (q (q (q (w 0x17ac2f64a818bda 0x2a1609287b69507 0x1d9a543c0eb0889 0x4940a64a89892e) (w 0x1eec00b81d49517 0x2a3e147847a951b 0x1fb2548c04b0299 0x116a549c1ed09f2)) (q (w 0x17ac27d484b9096 0x2a5e0528394952b 0x1e8e21080a30f45 0x113a54cc30d0f4d) (w 0x205c0f44a9b880e 0x28c45b87ec953b 0x16840b685aa916f 0x54e0a9845a953f))) (q (q (w 0x16d2550c39103dd 0x1c6a551c21f0452 0x3cc1364aa58e4e 0x4944698798954f) (w 0x2aae083814e9553 0x21da435c29510d5 0x16ba43bc29d014e 0xf542924aad8b32)) (q (w 0x234c0f44aaf8a2a 0x106454e48d3824a 0x2ace09281ee9563 0x2a7255ac051029d) (w 0x49412a8aa91542 0x2ade28985269543 0x21a255cc255132d 0x40c22f4abb87a2))))) (q (q (q (q (w 0x2afe04d80b6957b 0x14fa560c1c503d1 0x9fa561c4230976 0x1e9a562c5750bba) (w 0xf544884ac7884a 0x2b260e188a89223 0xd1a565c46f0295 0x11bc0a645f58bea)) (q (w 0x2b3e12888fc959b 0x254e18589530725 0x112a568c227148d 0x48c2b54ad386c6) (w 0x6b41344ad58b5e 0x14541df852495af 0x110c1e888a495b3 0xbcc24f4adb8882))) (q (q (w 0x2b7e25c85ae95bb 0x135a570c1690ecd 0x2b9626d8ae382d6 0x1112573c2710eed) (w 0x9c5494ae987b6 0x32a549c0a30052 0x16ac2d04aeb842a 0x2bbe17884dc95db)) (q (w 0x125429282f109ad 0xc3418882c495e3 0x2bb40984af384e2 0x95c12885b295db) (w 0x21be437873095eb 0x1cc2518c36d1461 0xc4c1714af78a36 0x210e048884295f3)))) (q (q (q (w 0x204a57dc11b03dd 0x13bc2394afd8356 0x2c06258886715ff 0x21aa581c04f0591) (w 0xf8419c4b05824a 0x2c1e053856a8673 0x21da4b6c96d0b5d 0x63c2394b09825a)) (q (w 0x5040e74b0b830e 0x13720a0c2690f6e 0x3d44ba4b0d82e6 0xf405080b892eb) (w 0xc5c18684da961f 0x9bc1178af49623 0x2c5600b814e9627 0x176c58bcaf514b5))) (q (q (w 0x13ea58cc27d0f76 0xc4c4384b1b8786 0xfd258ec4270726 0xfd258fc5c30c02) (w 0x29dc47e4b2185c2 0x241a591caf5084e 0x84c2de4b2587aa 0x53c0c081328427)) (q (w 0x25545074b278296 0xdec21d841f016e 0xf405c4b2986da 0xfd2595c9550aea) (w 0x57c2de4b2d8bf6 0xf0c59384fb021a 0xa444ab85a10b36 0x159c2b885ef00a2)))))) (q (q (q (q (q (w 0x27405189550ac6 0x16f617a83930142 0x1c1438985571349 0x26943aa8698934b) (w 0x269c36949a58ce6 0x19ca597c6790d9e 0x15144d28b31848e 0x39423781ad04c6)) (q (w 0x236c0a5814f01e6 0xa542b18013002e 0xb8407283f49667 0x169c2fe85e50542) (w 0x236c59380f30b42 0x16f413b8013002e 0xe4c0e5851f1666 0x28404e80a306da))) (q (q (w 0x27aa599c2f5079a 0x2cd631089eb8a2e 0x2cde1ea85bf0ece 0x4840d681a30d42) (w 0x236c0a5814f04ca 0xa6c2b18013002e 0x149a59cc2f5052a 0xb841fa8b3b8a2e)) (q (w 0x179424e82a10b56 0x6b40d185fd0c2e 0x9940c085a10b4e 0x2c9c0a780f301ca) (w 0x4c00b88db0296 0x2ccc59c85bd04ee 0x72c1bd837d05ea 0x274051836d0726)))) (q (q (q (w 0x4ca599c7230142 0x28dc086814d02ba 0x9741334b39964e 0x4340af815d02da) (w 0x102c34c4267946e 0x26963398247134a 0x2742de82950ac5 0x16f617a83930142)) (q (w 0x158c475830d05c5 0x2cf61c8809d12aa 0x6b44d284270b7d 0x10ec28f83f50bf6) (w 0x16fc59b8b2c967f 0x15bc0648216965b 0x149c24e86210b12 0x11c435084f709de))) (q (q (w 0x68c1318b2d062e 0xe4459f8265035a 0x52c07281810876 0x236c0098017029e) (w 0xf1458782f5167a 0x2ccc1b6837b06fa 0x3944d286a08193 0x68c24e85ab1676)) (q (w 0x17042138265035a 0x32459385a10c2e 0x60446d843b0146 0x4c00b814f0296) (w 0x2c3c1bd82f5167a 0xdb41be8b33078a 0x14402287ba8193 0x3241cb80b90622))))) (q (q (q (q (w 0xdec1be83c505ea 0x27aa064cb3306da 0x9542a042178446 0x27ae30a84fa934b) (w 0x15c42d0859b1671 0x28dc0a64b338ace 0x5b40a74a378296 0x4c15c8562967f)) (q (w 0x4c15c87ba9683 0x2d0e1cb80b90622 0x10ec5a2c0130179 0xdb41be837b1652) (w 0x326064868c9653 0xbd439183c51685 0x2d1e1b6837b06fa 0x2d2606c846f03dd))) (q (q (w 0x9a25a5c1b109b9 0x16cc484885f030e 0xf0c27d81c1039a 0x33c595860507ea) (w 0x2c9c08285710be6 0x159c2d08563052a 0xe4c050809d1682 0xdec2de80a305ea)) (q (w 0x7361b6872306fa 0xa440e683d512ad 0x1c8c050809d0ac6 0xdec1be82f50726) (w 0x2c4c13641cd86da 0x7522dec8e51212 0xf5c4ab4b138456 0x19cc1b683930522)))) (q (q (q (w 0x28404e81cd0ac6 0xdec1be82f50e46 0x75434741cd86da 0x34c0ea4b2b84ca) (w 0x236c595814e81a7 0xdf40e68013002e 0x1d9a0e6c0c906da 0x1d9a595c8710626)) (q (w 0x2cf45a14b4d8536 0xdf417a83c5161e 0x2c3e0e6836d06f6 0x109c2898a3105c5) (w 0x3243474b3d884a 0x16842388b268193 0x6043b385ab062e 0x7040b4814b029e))) (q (q (w 0x3240e981d509ee 0xbd400b8391029e 0xdf41e28a230172 0x2c3c000804506f6) (w 0xb8a064c36d039a 0x2744aa85630522 0x2d042bb41cd8142 0x2841bd837d07b6)) (q (w 0x1c8c587c393013a 0x3260648b2906da 0x150c2a283c315f1 0x2caa57cc57115ea) (w 0x2cae4388721031e 0x6325a1c0c90d19 0x15343c0418d8aae 0x199c33886570cde))))))) (q (q (q (q (q (q (w 0xd841684b4f8cba 0x1e040f9867896a3 0x2d423c0c6a30a9a 0x2d443894b53876e) (w 0x2d565a9869296a3 0x290c150846909f5 0x1525abc2e10786 0xa6c2de8b3901d2)) (q (w 0x17fc5ab87bb07ea 0x167c2ef859d0afa 0x174c2ee85db0bae 0xbd42b1827d00e2) (w 0x2ce22dec393005a 0x16fc2f685950b46 0x15d40528b3896b3 0xa54171859d0b52))) (q (q (w 0xbaa5adc2910572 0x78c59c4b5d8862 0x144c3dd82b9052a 0x78e17185a90b3a) (w 0x4c00b8acb1501 0x21c418981e304ee 0x79451b41e387aa 0x16a459c4acb89f6)) (q (w 0x2d7e22a85ef0b2a 0x1c415c829509f6 0xb43a985690b7a 0x2942de4b618726) (w 0xe4c01682f50ac6 0xbd45b083c316b6 0xdb43918393005a 0x4cc5ab8b4c8b7b)))) (q (q (q (w 0x16ac2d085af0b5a 0x2a844a685448b5b 0x24242f285ad04aa 0x52c0c088e50346) (w 0x9dc0098017029e 0xb417a85bd0006 0x78c391836d0726 0xdb41c9802d05ea)) (q (w 0x2cc43aa41e38e46 0xa6c3dd83d70d46 0x22d22d6c2f5079a 0x3a428e826702c2) (w 0x15427d87810356 0xa8459c85f305c2 0x176c038836d0b5a 0x158c05286a10d1e))) (q (q (w 0x177c2cf85c7005a 0x17742be859d0ba6 0x15634c82f504fa 0x2d7c27d83c316b1) (w 0x2b2a0b0cb3300e2 0x99e2f7859b0786 0x2942ba857105c6 0xa4415c829502c2)) (q (w 0xb417a836d00aa 0x7cc59786d080ab 0x1afc2a687328a3b 0x14722d6c6c10d86) (w 0x16b435d45bd87ae 0x177e2b980a88b5b 0x1d5c14d8b270b4e 0x53c0d6802d0b7a))))) (q (q (q (q (w 0x13ec2f285f28b7b 0x1aee17083c30542 0x1d3e370874f16a1 0x6b42a687330d39) (w 0x1b7c5a987108eaf 0x1d3e0d6874f0eae 0x1d5e38285050df9 0x16b42de81250e9e)) (q (w 0x5c0a7814b035a 0x15400182770026 0xbd413883cd0e46 0x78c1b68393051e) (w 0x61c086814880ab 0x2424134825d02ba 0x167427d85170a42 0x17742ed85c708aa))) (q (q (w 0x9f414d80710ba6 0xb417a87bb0ac6 0x1d9c1118b2c8b5b 0x88c59d45bd87aa) (w 0x185c10b85aa8b8f 0xa6c59385a1042f 0x6040d181ad0b7a 0x4c00b814f0296)) (q (w 0xa540b045bd85ea 0x16f42d682910572 0xf5401682f506da 0x4943d885628b5b) (w 0x1e9a3a7cb41052a 0x1a723c0c2770522 0xc4c4d1875716aa 0x1d3c3c08a810616)))) (q (q (q (w 0x21741ea85ad014a 0xbd413881e300aa 0xb4147837b06fa 0x1964391836d0726) (w 0x167459c40559686 0x9f42e985dd0b3e 0x15d42b8826683c7 0x2d041b682770f02)) (q (w 0xbd401680a50e9e 0x16b62ba8af884cf 0x1dac2af84df05a1 0x91c21b83cd14da) (w 0xf7433783df0cae 0x110c1318a5a89bf 0x66c3b3830b0626 0x26fc2d7475791ca))) (q (q (w 0x1d5e0d187568f63 0x2a24a6c21109f5 0x283c3dd85870006 0x9c426f8660937f) (w 0x58226fc539051e 0x9dc14882b904ce 0xb417a836d0e36 0xe2c1dc84de82c3)) (q (w 0x99e21b83770a22 0xb4c54080391599 0x137426c832b0616 0x29b43358493035a) (w 0x19841338671134e 0xee43378657048e 0xe2c1bb85110cba 0xb414782f504e2)))))) (q (q (q (q (q (w 0xf7c1ee83cf086e 0x1c8c1b6839302c2 0x52c0f38a5a84cf 0x158c54080170626) (w 0xb4052874f1682 0xf3c17a89be8773 0x78c4ef85dc89bf 0x4c58a41e384fa)) (q (w 0x110c07a81e3137f 0x1d5c26f871d0616 0xf3c0b083b9005a 0x1c8c1b6839305ea) (w 0xc4c4d1851c83c7 0xf7401684df0616 0xd9416a43b987be 0x1b8432a871300ce))) (q (q (w 0x1476282870680cf 0x26dc3abc5050e15 0x268c0d580670a3a 0x5c1858313029e) (w 0x1d3c5a085631502 0x9c41e683b9014a 0xf3c016828f05ea 0x1d1422c406787ba)) (q (w 0xee618583131346 0x2a0426f80030e9d 0x78c03383b90f76 0x9c45a1816104ce) (w 0xdb41c9802d05ea 0x1541ee83cf0e46 0x1561b6837b06fa 0x1912033c5df1211)))) (q (q (q (w 0x152c3b5416181fe 0x15a20f1c6570cd6 0xdb41c98267805a 0x2d0c32c43b98e46) (w 0x41411481d48bbf 0x53c12f88168e8b 0x4c00b81d303aa 0xdf43a282f50b5a)) (q (w 0xc4c28c82e28e9f 0x16d43b5c5450a86 0x2c7a4efc19b04be 0x150c2a285190626) (w 0xa54099814c94b7 0x176c2d1827d0572 0x296c12b8af50b5e 0x277e472873f13be))) (q (q (w 0x1cb43c082590ef1 0x2943ad81050ac6 0x1c8c1c9802d037e 0xdb41bd837d05ea) (w 0x15123bcc75b020e 0x9644714a6d8972 0x6fc082872c91c7 0xe4c01689de8e5b)) (q (w 0xdec1be82f50e46 0x2caa4efc1d106da 0x7444ef83d5044e 0x41c08283b90386) (w 0xdec1be82f50726 0x70c3a749df86da 0xb44ef874f83a6 0xdb41bd87230726))))) (q (q (q (q (w 0x277e5a180550ef2 0x2b2e38e871b0f75 0x2b3628d820d0a85 0x53457a818b0a89) (w 0x17a43b382b9119a 0x2b341ed83cf1502 0xc4c1488b1895f3 0x70c0e88acb15f2)) (q (w 0xb408381050772 0xf3c1be87230726 0x1d3c1b6837b07b6 0xdb41c9802d06f6) (w 0x2d0c02a87790e46 0x1d5437f43b993be 0x1c4c34282430e9f 0xb408385688ef3))) (q (q (w 0x4c033814e93bf 0x277c0e981c104ce 0xe4c1be8067805a 0x1de2133c72306da) (w 0x1c4a3bcc2b509ba 0x1aec23484d90e9e 0x117c24984a10ef2 0xf0c27d8271079a)) (q (w 0x87408186a106da 0x117e0cd817f045a 0x16fc2ec829104f9 0xbd41fa85fb0c02) (w 0x175c14a827c8d77 0x117c27d85af0bd6 0x87c11686bb0786 0x41417a836d0e7e)))) (q (q (q (w 0xa4414a8a8288bf 0x1d3c2f489ea8e9f 0x117c0e847798522 0x99c00181c303a6) (w 0xe4c016837b06fa 0x2d0c02a872306da 0x6742d742678772 0xbe424f445f834a)) (q (w 0xf9c1ea85ec93bf 0x2b2e250846093d7 0x9aa16ec2dd1641 0x17cc58d4af98442) (w 0xdec1be82f50f02 0x2c5614a836d037e 0xdec1be82f50ac5 0x2c6e083875a9633))) (q (q (w 0x15c41b68b151631 0xbdc2954b219636 0x29c0528b209657 0x2cb627985249643) (w 0x1c8c1c98b2100a9 0xde2133c36d04ce 0x25340e849ef93de 0x1d3c3c081c30ef2)) (q (w 0xf6c1be877986da 0xb44f7836d079e 0x2cbe1b687230726 0xe4c59783dd13dd) (w 0x115453049ef86da 0x174c2ec821f04c2 0xc4c13e81d10886 0xc0e1871d0616))))))))) (q (q (q (q (q (q (q (q (w 0xe4c016806709be 0xf6c1e7872306da 0xdb41c987231642 0x2d04555406793de) (w 0x19c1be44558ac6 0x99c1b6837b06da 0xdea033cb430772 0x99c1b6806707ba)) (q (w 0x1424367405580aa 0x152c37f40678e66 0x70448442678a9a 0x137e14b87788773) (w 0x19c2ecc54b0d39 0x74a3bcc3cd0d42 0x408384550772 0x115626f87bb0006))) (q (q (w 0x1de61b6877906f5 0x27861e689e113a5 0x401282c904f9 0x278617a839113c2) (w 0x175c4f08455072d 0x107c21c8a750bd2 0x1c4c25089f50e0a 0xf3417a87790e32)) (q (w 0xdb41bd837d078a 0x9cc14b878088ab 0x1e0625084588ef3 0x115602a8b4308a9) (w 0x8ac39f83b904d1 0x170c57a860107ea 0x1d1417a83b98bd2 0x1094213837b06fa)))) (q (q (q (w 0xdb422a80550842 0x10e41dc842a88ab 0x22ac2e084dd0c0e 0xdf41e2874505ea) (w 0xee60d68b1106f6 0xefc58f82f915dd 0xdb41dc49e19622 0x1a421dcc45500aa)) (q (w 0x8d40ea44558a12 0x2942b249ef820a 0xfd435d85fb072e 0x29403a4a6185ea) (w 0xc5c23b85f29557 0x2c54171811d09f6 0x15d439688c10c26 0x2aac00285711632))) (q (q (w 0x275458d822501a2 0xbd40df81d1078a 0x4141b6837b06fa 0x2941cb40058eb6) (w 0x1eec2b584df0c27 0x298420f842114ea 0xdf41e282f5000a 0x6fc4ea8b1b06f6)) (q (w 0x14f423b400586da 0x284a26fc125150a 0x1402a48c18a76 0x2c4424e40058772) (w 0x15d40cd862105c6 0x41c3a2861b0aca 0xee60e881c303aa 0x1d9c0208909023d))))) (q (q (q (q (w 0x15ba08fc7bb0bd2 0x12740a686210336 0xe5c4d180250056 0x47c188830d062e) (w 0x13cc0e085270772 0x1d140ea81d1020e 0x21a423b411f845a 0x17ac30381210856)) (q (w 0xee62f685c10ece 0xf141bd83e7023d 0xb1a08fc36d06fa 0x2cda530c2970082) (w 0x2bbe1f3819b035a 0x2bbc1348af50855 0xf742f485c10c0e 0x9aa577c3e7077e))) (q (q (w 0x16442e580f704ba 0x189258ac5b302c6 0x13ec293849d0bd6 0x1408f80548c4b) (w 0x221c15c8b38800b 0x9f42ba8071072e 0x9f42ed859a823f 0xac1648a371637)) (q (w 0xc441868397004a 0xac1cb4b218002 0x166c14b8041146e 0x459085e90f76) (w 0x1a440f986589643 0x2cbe0028b430d1e 0x1472598c53b09f5 0x1c4a133c2670e66)))) (q (q (q (w 0x2c42133c2670f02 0xc5c4368267035a 0x22b2133ca2d0622 0x2c8c484451d814a) (w 0x4c0a781a3035a 0xb8c3188575002e 0x14742138b210bd2 0x9c413382551542)) (q (w 0x71c598851c84cf 0xa840f28396915b 0x5c13b80130296 0x17cc45684fb0aea) (w 0x52a456c42706da 0x28bc2ba80170026 0xf341e282669647 0xdb41bd837d05ea))) (q (q (w 0xa451b42678d42 0x159c0538123072e 0x12ac08c41238b2e 0x2cc60d684dc946f) (w 0xbaa55ec4931579 0x2cba204c40907fa 0x99e02a800504ce 0x99a599c1c509f5)) (q (w 0x253259bc13f0a3e 0x78427d494d838a 0x2534484861504da 0x2c842f98a671646) (w 0x10ec1ed8a0f0bd2 0x141b6837b06fa 0x108420f851f165e 0x2cdc09f80550836)))))) (q (q (q (q (q (w 0xf6c59182e283c3 0x49443b837b06fa 0x2cdc20f841b03c2 0x4fc02a836d165e) (w 0x18560b688b483c3 0x135c261819d09b9 0x22d628b8b3290ef 0x2c8c2f181251159)) (q (w 0x2cf44f585e91642 0x109c212800506da 0xf9c289813f00aa 0x2a410b857e915b) (w 0x2cce0f38148842f 0x148459bca950b5d 0x16444844b398446 0x1894135851701ee))) (q (q (w 0x7960f281e71672 0x61c59dc0f704d9 0x43413e8149009e 0x66c2ce85930bb6) (w 0x2d7c59c85ef0be6 0x148629084fb0462 0xb2402781471675 0x16442e5827d04ba)) (q (w 0x16d42d981630bba 0x1c429084770242 0xc3418b83970ad2 0x88c5908a2d0622) (w 0x6ac58a41638462 0x13c13e45218336 0x166c2c885db01ee 0x172e0a4814d021a)))) (q (q (q (w 0x9bc2e581870f61 0x189428b852104d2 0x51c07b826e8a43 0x176c13e82c9009e) (w 0x127431486270b26 0x11c423b84ef0a4e 0x2c0c07b41478a42 0x17342ea859104fa)) (q (w 0x9a4137825d0b92 0x51c0af815d0346 0xe5c4d1856900e2 0x28b4188830d062e) (w 0x32400281631642 0x207c02a83c506fa 0xdb41bd83e710ba 0x6b410b4147827e))) (q (q (w 0x53c1cb819b0346 0xc00b80130b7a 0xdf4590885d103e 0x141e2837b07ce) (w 0xdb409f80c900aa 0x88c11883b882c7 0x53c02780f6842f 0x149c0d1816f04de)) (q (w 0x13ec3a7821715de 0x16a42c985d7023e 0x2cf42f687bb0b3a 0x58c0a384270a26) (w 0xdf406480051642 0x217440f8055078a 0x4fc1b6837b07ce 0x51e12985b2823f))))) (q (q (q (q (w 0x2424533826d0462 0x17cc02788b501ee 0x48c2b88a350b1e 0x14590885d1632) (w 0xe5c052831710da 0xdf44568a2d0622 0xdec1f3881f078a 0xdb409f80550192)) (q (w 0x6ac0f24123823e 0x53c0a5819b0346 0x268c09180170026 0xc3418b839710da) (w 0xdf44568a2d0622 0xf9c42e881f078a 0x15408f836d06f6 0x1d5a064c13f0192))) (q (q (w 0x2c8a08fc719024a 0x283c08f837d1642 0x108420d873b07b6 0x3245978267083e) (w 0x1402a836d03c2 0x6fc4ea4005827e 0x32603589b080ab 0x253208fc0050d19)) (q (w 0x23644e3412388d6 0x58e116852a8297 0x177a0f0c4f3039d 0x47a0f2c1f303e2) (w 0xedc4fe421783fa 0xee6236813084cf 0x148610f82290b65 0x163e1db806b05b1)))) (q (q (q (w 0x3222c8c297072d 0x281c1cb40c9876e 0x151a060c0990182 0x29c2c845bd895e) (w 0x172e3ba86728b23 0x3e633980f90c89 0x14ca2e6c1f70d19 0x7f434642438486)) (q (w 0x17ce594866e8bdf 0x130c135812303d1 0x16d426b81c5049e 0x14d40d081a90926) (w 0x195c0f182470ebe 0xdb42f98b290cbe 0x10e41ef83dd079a 0x17a43188a0f0876))) (q (q (w 0x1cec1ed83bf083e 0x48e0f280050bde 0xc4432c87ef0d21 0x1cec1f383bf145a) (w 0xbd41be41e38d42 0x1fbc1888b1f0bdf 0xefc1b680cf169e 0x17ce28f81230e76)) (q (w 0x28b418887ef0cb1 0x1a442f9867307d2 0x48c0f1873b077e 0x88c1354123842e) (w 0xfa6088845c83c7 0x48e34781e50245 0x2aaa2f9c50d0df9 0x5c2b5851d15d6))))))) (q (q (q (q (q (q (w 0x1540df81d306fa 0x19622c6c58d06da 0x28c5a346259652 0x189631286988c4f) (w 0xf6c2f6858d0d21 0xefc1ef841f141e 0x17323a7c1230e76 0x1a64312874f000a)) (q (w 0xefc2f78a2c8c4b 0x18142c685fe8bdf 0xdb41df85ef05ba 0x17be28686688b1b) (w 0x40c293849308c1 0x7440ea827109e6 0x17fe116836d06fa 0xee427d474f8246))) (q (q (w 0x1cec3a7858c8773 0x48c22a8625086e 0x8d4555880e8b1b 0x7441be801701a2) (w 0x1540df858d0eb6 0x141b6812308aa 0x1962068c6a30e76 0x5c58c4123942e)) (q (w 0x13b40ca87ae846b 0x129c1ac8a650a62 0x16360fe868e894f 0xf7435046258d1a) (w 0x1a723abc73b0e9f 0x207e1e68775936e 0x1a3c0f2c1e50d21 0x1c42436c0d10246)))) (q (q (q (w 0x21b2456c54d0aa2 0xdf210bc68f042e 0x21b61eb836d0ef2 0x70c00b87791631) (w 0xdb40e881d506fa 0x22d6016822d164a 0x8d61be823503a5 0xa544a6c50d0d35)) (q (w 0x344091845493ab 0x3ec07f864293fb 0x28d60fb8690940f 0x203a4fec9fd023e) (w 0x1d6c0e880170452 0xdf44fe81bf014a 0x85c3918393005a 0x1a8c068800506da))) (q (q (w 0x85e25a84da81a3 0x27f612981a104d9 0xee2532c1b11025 0x7ac0f6853b04b6) (w 0x21b40d489e08773 0x9e415084bf06f2 0x16ac2f28633167a 0x169c2d485c10ace)) (q (w 0x71401781310b42 0x7ac0f7846f0316 0x21b61b6839701b2 0x29ea4f0c27706f9) (w 0x9e41be4a7b84ee 0x4c42d085c10ace 0x1464189846f0316 0x1d4c0528545153a))))) (q (q (q (q (w 0xe4c016800504aa 0x9e6068872306da 0x1094210800510d9 0x34412a851d084e) (w 0x21b4051865890db 0x12e42a0486d83ca 0x47c0fe886c9557 0x219c28c8b1e823f)) (q (w 0x9e40f2486d8536 0x2c3a08fc68f023e 0x5bc0e741e586da 0x1504267826884f3) (w 0x8b4293884f15ea 0x2bd44494aeb8a26 0x150453b826895df 0x2c3e46582689607))) (q (q (w 0x7540b780170215 0x136258ac22d0a4e 0x1458a4b218972 0x144c59e859d023e) (w 0x9f2591c77701a2 0x34c05e4b29802e 0x2d1c4aa8013002e 0x109417a82e3023e)) (q (w 0x2c7c32c80d1084e 0x109c212842105ea 0x2c8c51a877701a2 0x2c8e002868d0e76) (w 0x144c4f585991629 0xe4c438831306fa 0x141b6837b06da 0x2c56591811f01a2)))) (q (q (q (w 0x15a411481c3166d 0x1aec12b851913a6 0xb417a836d14b6 0x2cbe14a827711ca) (w 0x290a59bc22b13a5 0x1aec12b8955120a 0x9dc17a8a5b165e 0x73459b46bb852a)) (q (w 0x9dc01682f507ae 0x7540b784dc839b 0x2f42d6826104c6 0x296c59786bb013a) (w 0xad453982b9039a 0xb417a80d104ee 0x2c8c391836d0726 0x9840ea41cd823e))) (q (q (w 0x2d0458c80bd002e 0xb417a836d013a 0xbd452d8659056b 0xad440b42b9886e) (w 0xf5e016873f166e 0xae22d6c2dd0541 0x47c06881cd07ae 0x1c8c1b68393086e)) (q (w 0x7dc3bb8b151646 0x70c08581d28573 0x15a42ce86bb8452 0x140e68a0f13a6) (w 0x9dc391802d023e 0xdb41c980d114e6 0x21a42a241cd9646 0x8a44e9456995ea)))))) (q (q (q (q (q (w 0xa6c17a85e90ad2 0x255c2f74569805a 0x29cc14a85f3079e 0xbd413b836d0726) (w 0x199c15a8a5a8bdf 0x9844e942b585ea 0xc2c18984430a8a 0x7942b4c5691502)) (q (w 0x23941eb82b5079e 0xdb41c9802d05ea 0x47c2f78b150e46 0x2c8c3bb82b903ee) (w 0x17b20f2c69101a2 0x23942b442b58b46 0xae601683cf05ea 0xdf20f2c1e50e75))) (q (q (w 0x2d0c08f88b5039a 0x794391836d0726 0x180c2d641cd9646 0x1abc57a886d0bca) (w 0x3ec4e9818d0452 0xbd459b8a5b0cea 0x34445a86b106fa 0xb42ef8b43023e)) (q (w 0x2c8c391836d0726 0x73435383cd086e 0xdb41bd81e5000a 0x7360b6810a831b) (w 0x16741ebc1d303a2 0x9dc3bc8a0f0386 0xae41e7836d14e6 0xe4c5a180d10eee)))) (q (q (q (w 0x6343558b230e46 0x140f2811f06da 0x23020c6c36d06f6 0xa541dc81eb0b52) (w 0x7960df836d0722 0xb8c15cc2f10589 0x2784052857514f6 0x15400281e5072e)) (q (w 0x109408f818d06da 0xa820f2c0d1084e 0x14ec2f284fb08da 0xee40f681eb0b4e) (w 0x1e9a178c4270722 0xdf40e982f5002e 0x7941788397014a 0x6fc0028425084e))) (q (q (w 0x47c068836d00aa 0x96c3b54005831a 0x5b42ba856b0b5e 0x274c0e98acd002e) (w 0x1c8c052837d05ea 0x6fc05980050f7a 0x47c068836d00aa 0x1409140d1831a)) (q (w 0xdb41bd818d01a2 0x3460f8868e800b 0x2c7a08fc6350725 0x1524299412385ea) (w 0x7962aa89fa831b 0x1c8a178c10f1021 0x3d43ff43b98842 0x14ee07280b688db))))) (q (q (q (q (w 0x1c822a4c4b11441 0x125454445698842 0x20a22d6c5150b3b 0x28c1dc45df8146) (w 0x17ce51e8a4e8bdf 0x18d614d84270725 0x1ac6251828308c1 0x2c3a3b5c2a905d5)) (q (w 0x200449b477984ae 0x2c82408c22d0fff 0xc74158486d8342 0x11ea45ac2d705b6) (w 0xdb444348c1895e 0x274e00b877e920b 0x20724f0c2030cb1 0x5f406f481d852a))) (q (q (w 0xf9c1ea876681bf 0x27ee1ae845282fb 0x1cba4b2c3b512c9 0x283e3948a7f04c2) (w 0x296e0df810303a5 0x1ea2515c29d1455 0xa3c4604a73825a 0x109428c88669183)) (q (w 0x29c052837d14f6 0x18d61b68635110e 0xf3c06585890b29 0x1d4114821f0216) (w 0x74c1bd8003014a 0x1f0c0df823503a2 0x48c1bd458986da 0x15c457a4a8986fa)))) (q (q (q (w 0x12dc3018b16961f 0x9b2091c12307ea 0x93c0a343f5833e 0x2c5602180bc828f) (w 0x1a4258bc01103a9 0x9c422e4b1f83f2 0x7ec3664b218206 0x207640e869a9647)) (q (w 0xf5a3dec2950f79 0x55c4bf4b2f89ee 0x29411a4b3785b2 0x1d363a681d09673) (w 0x1a2c20583190e51 0xc662ef8705130e 0x1cb254fca9f0261 0x137c1c9472d820e))) (q (q (w 0x1fae07887ea89bf 0x29ea59dc1251381 0xe5259ec0a1013a 0x28dc22e4b43814e) (w 0x45c22e4a3788b2 0x226435342898512 0x1a74245868c969b 0x215e1388856969f)) (q (w 0x2d46359848b0e25 0x1c1a5aac11112fd 0x219a356c6ad0916 0xd845354b5789de) (w 0x2c660e18b1894d7 0x2743bb8b450ac5 0x73439445638142 0x2c843ad41cd8eb6)))))))) (q (q (q (q (q (q (q (w 0xf3439d4b218eee 0x394340417782ee 0x5de0bb869e96b3 0x186a5adc11b1181) (w 0x15c42904b5f8e8a 0x2d8e28186d296c3 0x6fc3a64b6589fa 0x208c27e8b630e76)) (q (w 0x12a4209852e8e9b 0x208e0fd86588827 0x2d7618f8b5d0899 0x14ca542c2551509) (w 0x8741bd8b63879a 0x12044464b6786da 0x9b446d8b0e96d3 0x2843914b0f835a))) (q (q (w 0x2db612b861a96d7 0x1a740d687510d21 0x5dc3a6850316ce 0x1d840e74b678d1a) (w 0x2741148b0e96df 0x3cc5b580b704de 0x1a7441181ad0842 0x2d0c59c4b0f8d22)) (q (w 0xdb458781bf0772 0x22aa587c68d0842 0x2c3c34c4b3985e6 0x5dc3a68b670aaa) (w 0x3cc478474d8d1e 0x1ef63de869a961f 0x2f25a1c40b0485 0x92a5b3c05101ca)))) (q (q (q (w 0x13f435142198432 0x1a6427f881c96d7 0x2d9c335481d96d6 0x14845af4b678d0a) (w 0xdb45444b5f8ae2 0x147c3de8427084a 0x216a3dec0cf086e 0x216e34186690456)) (q (w 0x1444828b3d058d 0x109c2128659052a 0x12340d6885b0e36 0x137a42dc36d16ce) (w 0x1c1c3678487052a 0x261c59144df86da 0x18d434849058d06 0x216c0fd84df120a))) (q (q (w 0x2dac40e84ff0f7a 0x123452e44df8d1a 0x1ef627f869a8c6b 0x148240ec3350589) (w 0x137c347485b8342 0x9ba0bbc1770e9a 0x4140e744df81ea 0x2416020814c8e9b)) (q (w 0x29aa4b2c55912c9 0x11f44464a6b8aae 0x2a262428a8a911b 0x254a403c129100d) (w 0x2fc0604953861a 0x3060148b40817f 0x5da53cc23914f1 0x39439741f583ea))))) (q (q (q (q (w 0x80610086589647 0xee412a8ab30df9 0x2c8c34143b98146 0x13fc1dc89711566) (w 0x80434880a304aa 0x1a340bb8b6b03ea 0x7d602487a682ef 0x2ce426d4201866a)) (q (w 0x1e9e0d6869c8773 0x25c624684870e0d 0x1b0a58fcb1f02ed 0x177c34c43198632) (w 0x5dc1018659163e 0x155427e83189647 0xc6427e86708633 0x2c7c0bb82031646))) (q (q (w 0x27844cf868e8633 0x7fc0bb8319163e 0x13405e417782ee 0x5dc34f404d81de) (w 0xc660b984d882ef 0xb1a316c62d097d 0x80624682c50402 0x74a4f0c4810291)) (q (w 0x3cc32b4b1f820e 0x3b449e4b2381da 0x2cf609281ec9673 0x2d0602580ef0175) (w 0x10540c983c90a8d 0x1ccc25084a709ca 0x21f43d784c9134e 0x205422c41938a96)))) (q (q (q (w 0x1aba20ac36d0942 0x1c32253c47d090a 0x2d32272c6b3090a 0x200240ac899129e) (w 0x200629f854504c2 0x1ed418583130886 0x2a024a7c36d0842 0xb439d83db079e)) (q (w 0x1ed44a7836d072a 0x15124a7c36d0842 0x10843da8a9d16b6 0x1ebc26484e2934f) (w 0x152c0c9887d06c2 0x215c3bb41938942 0x2d3c00244c98456 0x215e0bb84150f5f))) (q (q (w 0x116a5a6c255134d 0xab400540218042 0x2dc64db86a296cf 0x9bc0cc87e309d9) (w 0x2dce23283928fc7 0xf6c05e80c10f69 0x1ddc05b8441013a 0x2dd6210836d01e6)) (q (w 0x16261b680550b11 0x19a45a380f30ac5 0x1ddc1b6837b05ea 0x1eec0798b448ac7) (w 0x158c23e871d0cd6 0x1428683cf139e 0xdb41bd82f5082a 0xf3e34c81770eee)))))) (q (q (q (q (q (w 0x1a6a2b1c4150d39 0x142b18b4588fa 0x11f435e456382ee 0x7dc42b4b478d7e) (w 0x11f437f43cf879e 0x14143694b778dfa 0x1d6c3678489129e 0x11740818463082a)) (q (w 0x5dc002877704e2 0x7424a7c3cf0d1e 0x253c34c4b79843e 0x1c7c2c48b76929f) (w 0xf3c4a789cf168e 0x215c09f8177000a 0x14342b143cf882a 0x2bd42f282a08ac7))) (q (q (w 0x1c8c1c98817005a 0x1b4c09182e1084a 0x74c10e82290eaa 0x1174244810303aa) (w 0x9c436783cd05ea 0x147c3bb8b2106f6 0x10dc20a800506da 0x158c2648463079e)) (q (w 0x51a091c68f02ee 0xbd428e827d0bb6 0xdec11a80170452 0x1543bb875b0e52) (w 0x1a7202ac36d037e 0x15438f423588fa 0x1409189cf168e 0x1560bb8563082a)))) (q (q (q (w 0x154091cae707d1 0x1ac36e405590ae 0x7f433541778cd6 0x10560fe8668879f) (w 0x132636e847d0db5 0x9b22b1c1c303a5 0x27405b458995ea 0x253e05080b690af)) (q (w 0x17a44eb83c10725 0x20c35c43c18bca 0x275e1b987b48d73 0x11c19682bd12ae) (w 0x2dee501844296ef 0x2bd4135885b04d9 0x2df612b8aaa90b7 0x19125bfc1070ae1))) (q (q (w 0x2e0605e868d0096 0x24ba5c1c32d12ad 0x24be13780bd0332 0x2bd25c2c8ff0a65) (w 0x44c41b4b878352 0x88411785b28227 0x9ac5c3826e906f 0xdcc28c83c6970f)) (q (w 0x57429043c7884a 0xf0242dc85b170e 0x2e26210885b0662 0x26d25c5c50d0d21) (w 0x22da4dac21d04ca 0x28c06c84af151e 0x2bb2547c0a315f6 0x61c549816d041a))))) (q (q (q (q (w 0x29fc0f68a230e52 0x29fe05181bf0eb6 0x1f644e08b5b0e95 0x1d6c0a18a7e8fb3) (w 0x288c34780a3037e 0x9ba0a1cb8b08c6 0x270611481d502ce 0x1f6621080a30fb1)) (q (w 0x269a0a1c1430cb1 0xe624d3c4210e4e 0x288e05381ed005e 0x2a4e4ce893b0f81) (w 0x135a57dc0490ad5 0x6c41374b5b8912 0x223e447868c971b 0x23e25c7c0f304d5))) (q (q (w 0xe643a586370626 0xe540c7872691f3 0x269a5c8c8f90e96 0x3bc4c04b9384aa) (w 0x6b411785889303 0x63c42c4589970e 0x2e1e10d824a90b3 0x2e5621283730729)) (q (w 0x2a4e2d785a31525 0x137426d849915bd 0x117e2f6845f066a 0x1f4254bc375152d) (w 0xa5c02083990056 0x46c46087b48fa3 0x10843cc87270a8a 0xcac5984adf84aa)))) (q (q (q (w 0x2e5e29784530926 0x1d163a28b6d04d1 0x38407f888f1025 0x19cc4c38690911f) (w 0x172a5b6c1430116 0x38434e816114ca 0x2db44ff814294cb 0x2db634c868f0a1a)) (q (w 0xe025cccb930d9d 0x1f5c4b44b9b87fe 0x6fc59e496983be 0x862508020973b) (w 0x26da5cfc4f50725 0x13e43da4ba18822 0x2e9620287329747 0x20d245ec3b11179))) (q (q (w 0x262c5c34ba7824a 0x10143aa89950e8e 0xa5441a498b875a 0x1d1c10c4835824a) (w 0xc7c22480fb0642 0x132210cc435075a 0x9342de4321939e 0x132605188b710c6)) (q (w 0xd2e1d4834b0891 0x8664c5821905d5 0xd5e1d483570891 0x1b6a2dec4050a65) (w 0x25c64b886dd0902 0xe624c5c0a30175 0x132605184c90832 0x1c9a4cac2590b65))))))) (q (q (q (q (q (q (w 0x21ac395871b03ce 0x21ae41b8a6683cf 0xccc5c3c3e30889 0x2eae0cd826c9753) (w 0x20aa435c86b04a6 0x2eb61b985190e36 0x15d257cc25115f1 0x253c17188d10086)) (q (w 0x292c2e280bd10ae 0xa8242bc4210886 0x11bc0c583130c5a 0x151440b81e90f6a) (w 0x1e1412a80a70e4e 0x8bc0d343138842 0x280c0d3c8d10ece 0x23942218a4b0b8a))) (q (q (w 0x95c5d5462d8842 0x253e07686728f0b 0x13a417584c70d45 0x9bc22281990656) (w 0x128447f80ed043a 0x1ccc1e6840d07fe 0x1102206c4a10a62 0xf342068421129e)) (q (w 0x103634c87330822 0x19020dcc1b902c9 0x1362075c65701d6 0x22ac3b384e9831e) (w 0x16242e285e8929f 0x169c30a45899496 0xb45c483c1047a 0x169e206869c8783)))) (q (q (q (w 0x1ca230aca470ecd 0x13c438d4b89843a 0xec41c04bab90ce 0x2dfc0e74baf850a) (w 0x51c54b81bf1446 0x17a45d683449447 0x292c57a8a030bf2 0x68c0d5826b0886)) (q (w 0x17a25bfc42104de 0x110c52585c51406 0x9bc13581a315ea 0x1dac1694a038842) (w 0x874453868c8ed7 0x6fc3a64bad8b4e 0x11543514a239446 0x6b41348a2308ab))) (q (q (w 0x151c3514a238d1e 0x106421e89a3095e 0x122c134824d1446 0x19ca511c21d035a) (w 0x3b45118bb19422 0x223456e84da9447 0x1f443a24add8962 0x1a4a3a2c421035a)) (q (w 0x75408187450f3a 0x169c5d6868d1446 0x3b45d8868f043a 0x279c2204745975a) (w 0x14cc24983cd09b2 0x63c48645318a62 0x93429886a28fa3 0x2e12126c1ad04da))))) (q (q (q (q (w 0x1a34126853181da 0x1ab2126c5a70e8a 0x2d4425389e78a0a 0xe4a126c40d049a) (w 0x22341b983950782 0xcc43ae858914aa 0x292c2218255079a 0x1e143ee826d0882)) (q (w 0x6b402a851f114e 0x14c4210848b11ca 0x1d142d3824d0d1a 0x23a4446424d8d32) (w 0x9ac0d481468783 0x2ddc05e440d84de 0x95c4668aa68a63 0x292c22185310c5a))) (q (q (w 0x132c2a586b31092 0x14d2298c0ed0716 0x2a9c10e883710b2 0x3522c4c0ed04de) (w 0x2e1a007c0bd001e 0x2c5447040d5866e 0x20ac2fc85710e36 0x146407982290a42)) (q (w 0xe5404e88a304ae 0x294c1fb45a786e6 0x1d161d883828c5b 0x1d7646d8955016d) (w 0x8bc3c285c5121d 0x3b42108a0316f6 0x3b41158b7e90b3 0x94412b81a691c3)))) (q (q (q (w 0x110c46881ab04da 0x69e07984210b8a 0x2dfa474c42116f5 0x28407988e90b4e) (w 0x280e2108373072a 0x288e11781a304dd 0x294e21080ed1495 0xa144a88a7d146d)) (q (w 0x1284010853492a3 0x14fc0c784be8043 0x29f62788727146f 0xe4c1ca802d1501) (w 0xb14024827e9503 0x22aa3e9c33b0fa6 0xa5443b84c302ba 0x17042e9862b0fa6))) (q (q (w 0x174e19d8a3f0b7e 0x1e7408188b905a9 0x22c1c447d3850a 0x1164296895090ef) (w 0x1a3a296c815050a 0x9c455e48b9811e 0x13c44184dd029e 0x18c453e4883835e)) (q (w 0xe3c47c49518bd2 0xb2c31f8049052a 0x1c9c278853f031e 0xb1a47cc38704e2) (w 0x1d1218dc2950636 0xd3c1754b158116 0x2d465cd835b86b6 0xa141d8841110ed)))))) (q (q (q (q (q (w 0x116a43bc6e10d16 0x1f743ba4b778206 0x13d40a583988eeb 0x1a8a5bfc71b052a) (w 0x2ea43ba868d10b2 0x1a342e9869c8eeb 0x2ea402a851f136e 0x1dd420d841f0842)) (q (w 0x174e1c587751472 0x110419d85d91471 0xe2c2e983cd088a 0x11022e9c437049a) (w 0x13a23bac41b07a6 0x8842da84e99156 0x2294198826d045e 0x292c22181ad114e))) (q (q (w 0x21642a586e0970b 0x147c5258b850dba 0x174c3494b878eea 0x11041e683808ba7) (w 0x9325d6c3b1050a 0x16122ecc4370bb2 0x2b2c3c481031626 0x2c4e1d882850abe)) (q (w 0x9b411784e9106d 0x1a340d688a70bd2 0x2c4c2ec80d509d3 0x174c5d68421083e) (w 0x144402a851f0eea 0x822e9c437049a 0x1dbe35987530ede 0x20ac0d18b3f04dd)))) (q (q (q (w 0x1c6c15e876f0d46 0x29541b983c30726 0x174c02a851f065a 0x10dc12685110abe) (w 0x110c22083cd1496 0x1b140f980208edf 0xf343b788770626 0x17642af85d30882)) (q (w 0x28e421b824d0a22 0x1a4a010c38b0bb2 0x1dbe01085d98fba 0x18b417c8b310d19) (w 0x15428f833b088a 0x1dbc20f841b0d26 0x19ca010c5d30042 0xec414283890116))) (q (q (w 0x862e9802111fe 0x19ac19688db12ad 0x196a1c4c6dd0d5e 0x2e0c5c345d38a62) (w 0x174c42c867111b6 0x110c3ba83890a96 0x1e0434e43899496 0x9341c4876f850a)) (q (w 0x2ea1c4c021086e 0x14446d82e312aa 0x1b84338882b9752 0x10843ba854b0ba6) (w 0x20ac33545d3883e 0x1dd42e986dd0d5e 0x9341c4876f083e 0x14ea1c4c021086e))))) (q (q (q (q (w 0x2e3c10a800f12aa 0x6840d488370ece 0x196c45285e90b12 0x11041e680d50eea) (w 0x147c5c284430662 0x107c274400f8eea 0x1dd41c480d5001e 0x11ea007c0210a3e)) (q (w 0x114593413b8276 0x28c4aa810311be 0xa1456584f50142 0x19c437083930732) (w 0x2dec196830b0b3e 0x280431685fb0c0a 0x292c22180550a3e 0x197c09d800a842b))) (q (q (w 0x1ae44218669095e 0x195c38d8a430ea6 0x4ee1b986610ce2 0x1b8450188bb0d6d) (w 0xeec09d8b0f0cf6 0x110c21b85110716 0xe4c14783c3079a 0x260c220821506e6)) (q (w 0x1a3434e854b0942 0x3c0108437049a 0xa3c3e986608277 0x5b40228018842b) (w 0x16ac2b3827b02e2 0x28c12e85c90baa 0x13640c78215013a 0xe541c98493005a)))) (q (q (q (w 0x87410683730a6a 0x6b4453826d14aa 0xcc42af85390d1a 0xcac09d84cb0fba) (w 0x11042218a4b079a 0x93428880550a3e 0x3e0078021086e 0x108433888f10dc1)) (q (w 0x1a742a584a11306 0x13640928a328033 0x173c318825d0292 0x17a40ae816d02e6) (w 0xcdc106894f114a 0x229c136821d0ebe 0x106c3468019035a 0x840078421083e))) (q (q (w 0x3e21b824d0a3e 0x4c1ba80410ac9 0x29a42fd83930592 0x6631683f70522) (w 0xe3c5a6850d0cf1 0xa5434586831722 0x152c47c86a28043 0x2d345c540458116)) (q (w 0x8402286a30d36 0xb1416582950092 0x147c21f801905ea 0x1a3400780ed00aa) (w 0x8621b824d0a96 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(7,626462041376947899604946051104),(12,11327797460109999889243462540110046362516645552156),(16,1551065845064335830790263327959157435020923649125547376713),(24,999917878961578119),(38,4899151889),(42,16979255381),(48,92918531629193),(49,1085491218744549509),(51,9445881522747255685174),(60,102265387180181),(64,117111478493331),(68,689132662241525788),(74,968391031363379333),(87,118207768879236),(95,7416473907280978042962),(96,342312608973602825),(98,67103352950413652806238343),(100,8892344063958235553945),(104,12282306612),(105,418863904819781661),(106,508960089374457885),(108,572017629976780822),(111,623994324093756122520821670036),(113,85764121763857),(117,5756068777312087449624),(124,88520953921552),(137,14295572613),(143,69520614136170277178589236),(145,99517144424533),(155,1040433780048076967),(158,819747502366515334),(160,2287666511357753573417),(161,127005673848919),(163,222105577119788),(165,727940178971584252433408524311),(169,15839142057),(176,123705863905296),(177,68726725247029),(187,8855198339041673674776),(189,1135039063399170237),(190,37782363340203724858834988),(196,30239925592079),(198,1148557009912299708),(201,9408979020802975932597),(203,16711360566),(211,21103766303147813105410199344614973465),(220,1085469776657350801),(228,15089697890763104739346),(230,1315081331319046148),(240,67623992074276),(241,68723637968928),(242,1139547610023428253),(243,38387232159454252388393015),(250,222852783929084819268595425286),(256,2292135137996457148764911801876486),(265,14905252968024146075666),(267,4169432591649823129647),(268,42540468506031909182162445783786684569),(282,131949516365927),(286,37478951172067865758367772),(289,1153060607593136285),(294,77380587516760990008942679),(307,68009493705636830541693076),(316,490925348289396781),(320,1013428677710029001),(324,13490364549),(346,162184005533772),(348,3837341644433029382212),(364,8892344072204908544136),(366,12839492374438441771036),(369,224306412503116),(376,16979959977),(383,14027432132),(387,120960709206217),(393,4685977451212644614199),(394,572019280922140745),(396,4169459613796068098093),(397,544758907138607917323252211720),(399,9445746396616225054880),(400,1080990367828877417),(412,563003284902903825),(421,77379554490089514330611913),(425,123709689569425),(427,77379554490089514330595529),(429,119860794826897),(435,77380144799411771630887057),(476,2515298598551167526545801852878892),(480,633901772789344742156568158256),(482,6376087637),(483,572007736318550042),(487,1080963427713548312),(491,1315080231606091780),(500,13154820265),(506,34088014839825),(516,139103322218702),(518,1819516375891632160),(521,140754468577437),(522,1035927431439761432),(534,4649007398023202455628),(554,1032246),(559,8032148673972031706720393975250985),(566,53332488560657),(595,1080956277666685031),(598,1139534415481462938),(612,633902372972501819284898897945),(623,53330340872209),(626,9371981909726180876393),(654,47832917008403),(656,222105442885678),(662,636377653606172601063910088809),(664,5213205738642336876060712018092057),(669,1946361878),(676,38387564205356127328329801),(689,3557064723),(690,213856219611140),(691,216055242866692),(692,572025878663061566),(693,218254266122244),(694,68727664771109),(695,213858904293420),(696,222652312633348),(697,3318039),(698,224851335888900),(699,6509764616),(700,21762140573662811898560516),(702,3350793),(704,3252503),(706,9371635122109512581172),(707,3350807),(709,3318043),(710,11342651444),(711,8892344063958369771673),(712,391858252457369607),(713,3350817),(715,3219749),(716,3252517),(718,37783101318059662709833774),(721,3252519),(722,3285287),(723,1416249782725871370645382193355494502042902534),(724,3350823),(725,216057927548972),(726,37783470270965980770811950),(727,217707194990636),(728,14757656497436332810258),(729,222105241501740),(730,224854020571180),(734,1153060607929000124),(735,213861052039244),(736,216060075294796),(737,220458121805900),(738,572010485097168925),(739,8389492795),(741,88520954478620),(742,12282175528),(743,3350847),(744,138548934582325),(746,3219781),(747,3252549),(748,900782054391398432),(749,3318085),(751,53332152868889),(753,3252551),(754,3318087),(756,222657145061452),(757,26643054691),(758,217709342736460),(759,4685909891720541560857),(760,26374619235),(761,2292169807571370176393482675994628),(762,33853465129440271045066768),(764,3318097),(766,3219805),(767,68725315903541),(769,3318109),(774,3318111),(775,2213848004917117108228),(777,391858252256043027),(778,27203708975711215707078700),(779,3219821),(780,3252585),(781,2213848004917117394950),(783,1085491219550249096),(785,1013428127148482695),(786,10268082216),(787,47834460512281),(790,37480131907821365579317276),(791,140202833862860),(794,4169459609948582707241),(795,14647138180724011745284),(796,98966516506685),(797,77380144799411771899838671),(798,9408924968811891458255),(799,66498779058369929702613062),(854,8855473075661977755750),(856,132504910110884),(860,1139529467276009619),(861,10773173287763390390276),(909,463922444504809545),(910,463924093772251215),(911,8855473083358559150134),(912,69827377741886),(913,51682885672982),(914,563009333223923780),(915,69825297276990),(916,4026982453),(917,463922444504735766),(918,314454301432251563378183651334),(919,47832447057945),(920,572024230469492798),(921,140754468872412),(922,51682885394454),(923,959353042293014660),(924,34088551882774),(925,6174728277),(926,1013428127551529110),(927,3557179421),(928,5570469917),(929,1148557009912430812),(930,990909029500002452),(931,1013430876733087897),(932,192970331111500),(933,572017632124526614),(934,270245118056177705),(935,138544975421525),(936,69823015346224),(937,69827176415287),(938,1148557008301686972),(939,138544975372373),(940,121510330744989),(941,3691421732),(942,1842020079102066713),(944,96113661366432238636785710),(945,16711139414),(946,1139543211977179324),(947,3320765255823988736044),(948,572008835561603134),(949,539807146797449369332682391687),(950,12818186272),(952,15089679859869974413318),(953,9297843613625530097688),(954,436899197472735261),(955,5839167556),(956,69827176136751),(957,1139543212849635536),(958,77380587521269540660576461),(959,46733808074805),(960,16980517060),(961,77379554463061318557016224),(962,69822142816288),(963,563017030140600349),(964,118761551634580),(965,62126568054816),(966,1343597),(967,10805018672),(968,972888033584619529),(969,69827377725500),(970,69822679744544),(971,990911779286196430),(972,69822679760934),(973,572025878663045173),(974,14295834788),(975,201766424133708),(976,33854018585810625662386222),(977,572010484828921881),(978,4685936918815998140457),(979,16106528809),(980,2140029502323630850052),(981,3320792278522472734724),(982,138554572898500),(983,1080956277666537557),(984,30829748465705265861550086),(985,32989040255012),(986,572010484829143110),(987,34088551882790),(988,436900846605959197),(989,3320765255824928448516),(990,2039910),(991,69827377856604),(992,69822679785510),(993,53332018872349),(994,572010485164728345),(995,50583239565348),(996,8389361717),(997,508960090381426720),(998,68723033899040),(999,563003283292422169),(1000,4649079440771954163756),(1002,4169401049959085973529),(1003,100061396803607),(1004,8522967772538641768473),(1005,68727664943149),(1006,508960090515644448),(1007,4169292949822187552793),(1008,38388007008284184792236081),(1009,77380144848882639732965408),(1010,8389058613),(1011,13221199957),(1012,16711606324),(1013,436871705521209361),(1014,391858252256043033),(1015,391859901523484697),(1016,201764276387884),(1017,10805764121),(1018,563017029805252677),(1019,4132561606655657492524),(1020,4132561614353581309996),(1021,68725986992196),(1022,436899746758729745),(1023,68726724984885),(1024,572017632124248097),(1025,68725986992181),(1026,4169432588350818664516),(1027,468430989786751023),(1028,3837251568591855493145),(1029,53332018757661),(1030,46733808017444),(1031,1623493642813708484612),(1032,8389492789),(1033,29140279623709),(1034,1080973873006977129),(1035,69825297104947),(1036,436895898602676292),(1037,14351814601070975533060),(1038,4169432577355702386756),(1039,140204712001629),(1040,247715573369208839),(1041,16711606296),(1042,47834460635158),(1043,117651435364375),(1044,6509764630),(1046,40134322102277),(1047,139103053717710),(1048,572010484829126688),(1049,99516876472454),(1050,3800421132487614603289),(1051,222105442828317),(1052,117108995408006),(1053,47833453846550),(1054,68725651243059),(1055,68725651243061),(1056,68723033915421),(1057,990910679572783237),(1058,508960090381426713),(1059,120960776315081),(1060,9371909852130196578344),(1061,129754453082280),(1062,33854018585804027250196524),(1063,563017031214342189),(1064,508960090515800137),(1065,16711360564),(1066,139644487065687),(1067,2576143347552223279466816766976025),(1069,1819524076029780000),(1070,68725315903517),(1071,3837251556495415623705),(1072,495453140528291910),(1073,4058752127208035762198),(1074,68725181661213),(1075,572024230469492830),(1076,38387490413869084560539692),(1077,1819484488779169821),(1078,572019282331631663),(1079,38387564232378275183771710),(1080,69827377872990),(1081,77380144799411771631329440),(1082,77380144799408473029337248),(1083,76776124557381091352707100),(1084,9445818464106471563440),(1085,1035937873579024425),(1086,140754468872380),(1087,972894630655205529),(1088,572025879736934494),(1089,4169432579004969590801),(1090,9372026932528314458153),(1091,463918595878494230),(1092,4058752127208035786790),(1093,9445818463006959935664),(1094,4686017992406793510960),(1095,72543850968404178132967453),(1096,1139534415280119956),(1097,69827377872958),(1098,1135033560404377661),(1099,1135017067729715261),(1100,1080973869852729385),(1101,968391031027835033),(1102,3136320334185749331972),(1103,4169432588350818648072),(1104,1787959290313760772),(1105,69825498669118),(1106,1837530776884428881),(1107,62126433837088),(1108,3173083187703512612868),(1109,4575283472122610548780),(1110,1157565307067269232),(1111,34088551653395),(1112,65289669037080275546341511),(1113,572010485097603104),(1114,69521204585161854402232454),(1115,391851654649405465),(1116,117108257234996),(1117,1139529467276206237),(1118,1139527817472057497),(1119,69822679752751),(1120,127004733988935),(1121,1067415241476603984),(1122,508960090381459488),(1123,563003285440167968),(1124,8389361723),(1125,69827176046639),(1126,69825296998447),(1127,167679415926828),(1128,33853243727977340482420752),(1129,3837386676580274069545),(1130,30239858483222),(1131,68725651120160),(1132,468430992672219143),(1133,22542136057861),(1134,3837386691975651647561),(1135,3837386691975785865248),(1136,38387527280333983404335133),(1137,69825297080375),(1138,8523595835),(1139,12684083232),(1140,572010484829118496),(1141,3837283095438648746009),(1142,572024229395554336),(1143,69827377455136),(1144,40134926139417),(1145,247720521641435143),(1146,990909029164687517),(1147,972895727079120967),(1149,572024229395554366),(1150,69826370846779),(1151,139103053717532),(1152,8154420226473410658320),(1153,68725181653069),(1154,3837251556495415623687),(1155,68725651497020),(1156,222105241526313),(1157,69822209974304),(1158,4648863265240792809516),(1159,38386863166017186210103340),(1160,68725584339012),(1161,999917878961037335),(1162,132505782591689),(1163,68727664812061),(1164,1824027674583752780),(1165,1783495277937418316),(1166,563003286044188704),(1167,563003286043754525),(1168,9297978721614351212598),(1169,117110136283164),(1170,981902929958609095),(1171,68722698330144),(1172,972894630655205523),(1173,549493036985049138),(1174,12027664488512367419431),(1175,6235747184615952220185),(1176,56628540227631),(1177,2089231806845254059076751080964100),(1178,468430992672694351),(1179,68727664902197),(1180,436900845800652817),(1181,727939573918184966781059522583),(1182,69823015346208),(1183,77379554490087314904653984),(1184,1035950524204638342),(1185,905307647540011140),(1186,1153054009718317232),(1187,508963389319012425),(1188,572019281996005438),(1189,1035937876733272169),(1190,1499238),(1192,314470623664994978326584606796),(1193,572019280922157135),(1194,1842020078028251140),(1195,232759931426677612220204130308),(1196,123709823819977),(1197,1013430876733251732),(1198,1013430876867567764),(1199,9445872506202488479932),(1200,563003285842878496),(1201,4612194978516762697760),(1202,9187564039927510933664),(1203,436899746758762521),(1204,436896996301971481),(1205,1139540462392541341),(1206,2140029502325107499012),(1207,129756667912356),(1208,1080990367828746281),(1209,1139547610023633044),(1210,53330475032593),(1211,69827377741879),(1212,549493036112338997),(1213,572024230469492791),(1214,8302007727800557535380),(1215,16980517028),(1216,40133852315665),(1217,15839437001),(1218,572025878663061559),(1219,3691421725),(1220,1139528917520589001),(1221,391843406298685448),(1222,1139528917520195737),(1223,8523368650087397916807),(1224,34088887230489),(1225,1013427027636887700),(1226,14905541203348301398060),(1227,572025879736934462),(1228,1085485721992159433),(1229,69822679760918),(1230,69822679785494),(1231,572004985123282969),(1232,508967238012313617),(1233,508967238012370985),(1234,69827176546359),(1235,8522967772538641825847),(1236,9445881516149314232496),(1237,53330475188253),(1238,534855084371945943980223701127),(1239,990910129817165977),(1240,8892344072204908527752),(1241,1067415241073754160),(1242,76472675166981665369595937),(1243,140204713058524),(1244,1139534415280120004),(1245,1148557009039925461),(1246,8302025743848535490655),(1247,468412297619251205),(1248,3557138464),(1249,1837528577726980174),(1250,38386715538020300621275180),(1251,727940178971584252433408524294),(1252,10201341985),(1253,13429720619805472890917),(1254,123709689569481),(1255,1080990362527146057),(1256,572025878662783005),(1257,382838957232398341),(1258,100611153010759),(1259,572010485097619526),(1260,121504558719036),(1261,9335065929424987136153),(1262,118211795820692),(1263,1639378441399410732),(1264,4169428057811008667684),(1265,1139472835111821329),(1266,4021858626415561875526),(1267,9408920433869538009190),(1268,572025879535558743),(1269,1783494178157273166),(1270,15944596463624),(1271,29140078370845),(1272,117111478493332),(1273,120960574890132),(1274,139104395993308),(1275,508960089911697440),(1276,140204713058492),(1277,77380144799410672119685280),(1278,62126098341920),(1279,1139534415078301844),(1280,105181121517887267174752284),(1282,114905475432480),(1283,1013398437112283152),(1284,139103322153161),(1285,1139534415213011092),(1286,1013428677709635732),(1287,47832447229977),(1288,1153060607123431581),(1289,1837535725022232626),(1290,3837386660635610390535),(1291,423386199433338905),(1292,2990417),(1293,47833453633555),(1294,463918595274121235),(1295,33539064520742),(1296,4058752127208774099017),(1297,24741763350557),(1298,77380144799411771899814089),(1299,10846928735012546469897),(1300,423386199231766547),(1301,31133160660864922755940356),(1302,4649011904371877331020),(1303,47832447107091),(1304,563017029469773901),(1305,13503584176538181550119),(1306,11342651446),(1307,906210496653181138927253831743),(1308,139652338819167),(1309,85771571437601),(1310,508963937866604583),(1311,307043285955930541509908742220),(1312,84023517582450822507331602),(1313,69826371084375),(1314,38386900045993434027507756),(1315,4027015221),(1316,140754468700333),(1317,53332622811168),(1318,1139543212849496240),(1319,30829305680793252013326340),(1320,1135000025098584118),(1321,572010484829102109),(1322,307037240588872628475169177628),(1323,963887429252202568),(1324,17531416839961858464342022),(1325,11073413173),(1326,4169459613798484222000),(1327,572017632325853246),(1328,3837314620635906121735),(1329,16711139430),(1330,8855450553817697615925),(1331,1819487238497837088),(1332,3837359664329499680836),(1333,1139543211977023664),(1334,572019281391763503),(1335,29017651170518961356374044),(1336,4686022496006420889679),(1337,255033179546521786635035754500),(1338,1783478785128718412),(1339,13503521126143398363185),(1340,68725181423645),(1341,27203967239142594794635270),(1342,110621398472192531379150926),(1343,3763527634444456624153),(1344,252568181091784311385539313736),(1345,459421593857802316),(1346,572013781216305193),(1347,436899746758762513),(1348,4464575966839121977352),(1349,3837386668332997222408),(1350,27203708975717813850701877),(1351,8522967767039405907993),(1352,3837138962656239230993),(1353,2576118585728053008075234843394088),(1354,1787996129121157170),(1355,51682885427219),(1356,28715308994614063085436932),(1357,77379554490085665703985309),(1358,572008833883758630),(1359,252558206272996199300352745478),(1360,4685941425714160394281),(1361,224854221955118),(1362,4685936917166730846270),(1363,53330475089945),(1364,4685941425713019543593),(1365,572024230469156911),(1366,161082346160172),(1367,68726725238869),(1368,1004372540053184550),(1369,463904850170945558),(1370,3837251556495415607321),(1371,69827377856572),(1372,572025879736934455),(1373,2576175538225075449395465706487852),(1374,13154230309),(1375,30238717452307),(1376,34088820334630),(1377,572024229798355023),(1378,3099395315889243996164),(1379,314465485176787228646323568644),(1380,25993897608793307228454916),(1381,139104395755684),(1382,69825297096763),(1383,8523726907),(1384,8389091381),(1385,68010268698602296885641361),(1386,143617668984422448746939432964),(1387,62126568210473),(1388,68726725271643),(1389,15053106176229332729888),(1390,7383111569980351549989905383161900),(1391,8522967772538641768498),(1392,27203708975711765798461486),(1393,4169459613797343174701),(1394,508967238012370989),(1395,13221158997),(1396,436895898468458528),(1397,1819524076835577909),(1398,30829748429675369062522886),(1399,1819524076835553324),(1400,4612235519711716900941),(1401,887266307572621385),(1402,222109872152620),(1403,572019281995743291),(1404,69822948048925),(1405,14647043579839378432006),(1406,238713322386726929),(1407,554003234286264358),(1408,4685981958661636603942),(1409,906210496653181138926179958844),(1410,31435871762645741338026025),(1411,14647106637931078631428),(1412,468430991934283783),(1413,468430992672546863),(1414,4169432579004164341805),(1415,53331213230105),(1416,508963938873499696),(1418,990909029500035225),(1419,32988905676805),(1420,25692699257127271980384260),(1421,1319596477093814276),(1422,572025877991931983),(1423,29140413915141),(1424,47834460512309),(1425,85772108308513),(1426,68725584339004),(1428,1459208065542299685),(1429,563000536124137532),(1430,68726725247027),(1431,1315105520574857220),(1432,508966138500743209),(1433,31434395847458016482066455),(1434,117270416693082401068769324),(1435,76473450434697500208709801),(1436,572010483016982557),(1437,3800452665381587591190),(1438,463901001544704022),(1440,22541666271249),(1441,1153060607928680605),(1442,126451958292585),(1443,8855473082259047522356),(1444,4685936904520669257750),(1445,508966138500743185),(1447,131952670613609),(1448,76472528043446770911969425),(1449,8892344063958369992857),(1450,139104395632809),(1451,572019281996046430),(1452,1008892084880678937),(1453,4464621033075992297545),(1454,77380661308244735987122336),(1455,1955562059937267892228),(1456,2250741493062791380996),(1457,140754468438109),(1458,16711139382),(1459,1040442028197036164),(1460,4685981960860659482665),(1461,2039934),(1462,9335092949921024442455),(1463,787363113913812902760973451300),(1464,139104395952254),(1465,4095650118955552137298),(1466,572010484829167641),(1467,1933349),(1468,3959857202),(1470,69827176570927),(1471,727940178971566247382023061544),(1472,92368640671769),(1476,12684025909),(1477,1892406),(1478,62126433763345),(1479,53330475188249),(1481,1040401339421220919),(1482,69825095983126),(1483,5192923324204900924530406592413737),(1484,72544072392364762981998679),(1485,1139531116745236676),(1486,463901001746030614),(1487,54432134520902),(1488,1148557009375371421),(1489,572010484829044787),(1490,1153060609002840277),(1491,3800421130838347161625),(1492,436891499951816733),(1493,4685981958111276752969),(1494,7859218283044520312864),(1495,120960574890137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf4022cb77029d 0x1d4c46c80a88277 0x13c427a837514fa 0x242409d83930732) (w 0x4ee318868b11ca 0x1a8c47289090089 0xb1a022c4a1057a 0xe1c1388a6115f6)) (q (w 0x22c022839306ea 0x170c2f685830276 0x8419683330bd2 0x1a3400780f301da) (w 0x10dc126854b0942 0x4cc5bb81488043 0x98c25f86330b52 0x150c29f875304ae))) (q (q (w 0xb438d82e10942 0x14641b98393072a 0x3c01086a3008b 0x10dc126854b0d1a) (w 0x170c2c1813a8043 0xc2419980450bd2 0x1044417843f0d16 0x3cc0768021079a)) (q (w 0x152c250868d001e 0x260c3498437049a 0x972010c69d0942 0x277c0af816f1666) (w 0x18ac31986170b9e 0x63c1ca871b0986 0x6413482e106e6 0x2cc41e682f9136a)))) (q (q (q (w 0x147c19d8a5d087e 0x660d680ed00aa 0x11604587450d25 0x6407681338ce6) (w 0x1444265855f0a72 0x1a340108437049a 0x3c07688ff001e 0x28e200cc00f1392)) (q (w 0x212a010c38b0a96 0x124c4b58249048e 0x19cc346869d1662 0x3b400c843d0042) (w 0x3e21b824d001e 0xc4c35b81f30d89 0x19ec24786e111c2 0x9342a584cb175a))) (q (q (w 0x3c346848f086e 0x3b44c1867a8033 0x3c346848f0032 0x123c34940198942) (w 0x104404587450d1a 0x934296800f0032 0x19d200cc00f086e 0x93400c865b0a62)) (q (w 0x23a40d34021886e 0x198433d86e114a6 0x84591848f1306 0x152c2658019001e) (w 0x862508437049a 0x252c1dd88bb0285 0x844c185110716 0x6400784370942))))) (q (q (q (q (w 0x129c4f3855e8033 0x10dc12685110032 0x260c3704019801e 0x152c2508849091e) (w 0x3c00c8421169e 0x3e21b824d0716 0x110c22083d31149 0x18b428c87528033)) (q (w 0x2a4a010c0550a3e 0x95411485450316 0x4ee47287290f82 0x28020afc37312a1) (w 0x2dfc1b985a10bfa 0x27f441b41718e36 0x1a3a0d3c5e9081a 0x85600781fd130e))) (q (q (w 0x8544db80210d45 0xf34221832d1496 0x863ee869d0882 0x13aa0f3c1e70275) (w 0xd5426381bd0a96 0x104441789010d16 0x47a124c51f16e2 0x9540f389a70e4e)) (q (w 0x4fc0fe80f50492 0x8410a82b3001e 0x1ca41e689b4823f 0x47c34e833b087e) (w 0x7f433b40218042 0x3c010858c823f 0x79e51a800e8043 0xec416d40218042)))) (q (q (q (w 0x2cc0bb86dd050a 0x856010869282ef 0xa141d8806b05b5 0x110c19582150493) (w 0xc4c3704215801e 0x852126c4cb136e 0x924126421581da 0xcac124424d801e)) (q (w 0xf34208843f0cf6 0xec45a8824884bb 0x9ee33d8643050a 0x3c10a825d0265) (w 0x7c435f40218042 0x7c436241338d9e 0x29458342158d6e 0xf3410e87e284bb))) (q (q (w 0x12844db854b10fa 0x841c58a39066f 0xb14009827e86ab 0x28cc0f643878592) (w 0x28fc1c38391052a 0x29d42e085d70c56 0xcec20d841f0842 0xe3e282869a8713)) (q (w 0x111417a82c5052a 0xeee34e83890676 0x1ce4315824f0b55 0x6a41c882950986) (w 0x135c26e82c50342 0x10841c482f905ea 0xeea1c4c1bf083e 0x6fc1aa80550a3e)))))) (q (q (q (q (q (w 0xe2422243bb8042 0xd541dd87130676 0x8421080550a3e 0x29d21aac00f0b1a) (w 0xbd41c4c3870bae 0xcec22289d5058a 0x15434883370d3a 0x8442a83550042)) (q (w 0xeee1ba861286ab 0x26dc34e89b50e51 0x10f407686730822 0x159a1aac02106aa) (w 0x4c029857b0776 0xa5458482c50592 0x3c1aa858c8777 0x79e0f3802110aa))) (q (q (w 0x8ac1f185e90819 0xf3458a827a86ab 0x1a7422289e306aa 0x1a4c12483370656) (w 0x8420d841f001e 0x1484206435583ce 0x104402243d38bd2 0xd5407680f504f6)) (q (w 0x69a022c1e7001e 0x163400740d581aa 0x841c58a39008a 0x1322010c00f146a) (w 0x8432c4045852a 0xb521aac5df03cf 0x1d040b843e3850a 0x10c51541718e36)))) (q (q (q (w 0xa6c3ba80bd11a2 0x1d0446f8a5487ef 0x110225fc4f506e6 0x1d0452a44c9903e) (w 0xf8a274c39306e6 0x1a4c32284eb80d2 0x278c007828f0656 0x5c41988a4b09d2)) (q (w 0x4fc1aa84430882 0x132428f8055001e 0xdcc15a814a8993 0xf8c147839309ea) (w 0x191c35b8069016e 0x1afc4f187dd0662 0x3c09f84c9136e 0x110c1958a4b06aa))) (q (q (w 0x52e0f38441079a 0x12bc13781991499 0xcac3708a430b4e 0x2741fb8a550142) (w 0xa6c2218a4b016e 0xad6220851f00aa 0xa141f1815708c1 0xa3c19582b50942)) (q (w 0x3c09f835502e2 0x1540f384410886 0x1d820abc69d0a3e 0x6845c781d10b9e) (w 0x204c115801909a2 0x219c35140198886 0x55c00c8a550786 0x147c25f871d0726))))) (q (q (q (q (w 0x11042218a4b00aa 0x1a6c0a5868f03ce 0x115200cc0210286 0x6600c842106aa) (w 0x640f883550d21 0x660f380f3001e 0x11f43358a0502ed 0x2e6c17540218906)) (q (w 0x55e0a186688297 0x2041428b6705ad 0x5c608983b100d6 0x5de3668a7f0d79) (w 0x6423e83370d39 0x106c17683d283cf 0xc7422182eb083e 0x27f419582d71736))) (q (q (w 0xec40358249050a 0x1b3435e83210e0e 0x1a4a15ac019001e 0x1a7400c82ed8912) (w 0x1ada1aac00f02e2 0xf0e35f81710912 0x55c19b83550569 0x93436241e783ce)) (q (w 0x110419583cd0492 0x21da126c00f0886 0x93421086d3130e 0x1b0a126c0190906) (w 0x11f412686b50626 0x19c2126c0190906 0x821aac65f0626 0xd5412687130842)))) (q (q (q (w 0x64007847d0906 0xaec3b4402183ce 0x108418982550886 0xe4a126c6cd0e1a) (w 0x110c52582bb02be 0x1b4c362842111d2 0x5c422d81030eb6 0x6400784a1049a)) (q (w 0x132c010815703ce 0x1b0c5c986bc82bf 0x840f3815f0d6a 0x9365cc871282bf) (w 0x6fc56f81710dc1 0x5c436243f7801e 0x3c126848907ee 0x57c15a81e70032))) (q (q (w 0xad41e1802102ae 0x3c010815702be 0x11943da40218032 0x215c31683731486) (w 0x108447487c51496 0x15428f85df0da6 0x6424184cb0042 0x177c367415f866e)) (q (w 0x50c0bb847d02be 0x3c09f80210166 0xa1456540218032 0x3c0fe81110cc2) (w 0x3a0afc0190906 0x19aa0bbc02116aa 0x620f3c66908fa 0x1982126c69b046a))))))) (q (q (q (q (q (q (w 0xad61e7848903fa 0x1b821e1c5050e25 0x1f641e184890a0a 0x444126879d056a) (w 0x1b121e1c019001e 0x1b3c1f48489050a 0x3c01081770786 0x120c34940218032)) (q (w 0x26dc189887682ef 0x132c007827b0822 0x1c34210813a84f7 0x1a0c35e8411136e) (w 0xd5209dc00f027e 0x120c13d86571742 0x3d407684cb0276 0x4ee00c802101e6))) (q (q (w 0x9ee0798a350cbd 0x9ec09d815f0829 0x4ee01080f3001e 0x40c3ad8b930d85) (w 0x1a4428284a108b6 0x4ee0078b550276 0xb5c18e88bd05d5 0xec403582491736)) (q (w 0xbb434e415f850a 0x79a0b8c17104f7 0x5c4176c32102be 0x6409d802101e6) (w 0x1e7415a4171801e 0xbb40b881430222 0x3c010813b01e6 0x2dcc52140218032)))) (q (q (q (w 0x7dc0a1413b86e6 0x1b82189cb5502e3 0x29521aac70d0906 0x110c52582bb13ae) (w 0xaee21088e90882 0x8400781df1469 0x1af424186b68787 0x59c2578b6e87ef)) (q (w 0x233457a85cf09ce 0xb8c2f4832b0332 0x110c525826f04d6 0x3b4115877511d2) (w 0x4ec36d44158842 0x110c52582bb14aa 0x4ee21088e90882 0x3cc33484830cc1))) (q (q (w 0xd5420a813b0577 0x147c1fb83c30a12 0x1284010801900aa 0x3c0f884a11306) (w 0x8400783130042 0x70c050880e8033 0x74405b89c103aa 0x2c5c05e413b8456)) (q (w 0x4ee115813b0627 0x5c200cc0190499 0x3c010801903e2 0x6614a8808801f) (w 0x2e92010c00f0d31 0x93601081718aae 0x1d545cb821d0f1d 0x10145cb43c3835a))))) (q (q (q (q (w 0x3ec447868a87ef 0xf041d686c307ee 0xeb434e81ad0786 0x20543468659080a) (w 0x49c0838ac48783 0x6b43ef814f0d1e 0x6447582ef0d3a 0xa5450e868d00a2)) (q (w 0x205401083c100aa 0x27fa1e0c693049a 0xf0e32c808f811e 0x2ec13f89550bb9) (w 0xbbc33980e511b6 0x1a34028801911d6 0x284402a82950786 0x93440a83c10d26))) (q (q (w 0xbcc2e040bb8042 0x6a42d0888d09b6 0x95c12a8a59025e 0x13bc015873104a2) (w 0x288443184771486 0x1abc35983150962 0x26f438d43c1852a 0x195427a832b01fe)) (q (w 0xfde4d08a211346 0xb14249827108b1 0x23640fa44159662 0xc6c27a837306ea) (w 0x112c20c871b0e56 0xcd419f865501fe 0xfdc25984150656 0x7d614a8405075a)))) (q (q (q (w 0xcd409380171589 0x6447587df029e 0xc6e14a8a1d00a2 0x6b418d81f50ce1) (w 0x3da0fac0550e26 0xfbc137806f01ae 0x18040b981750152 0x170c45585870b26)) (q (w 0x268c179812705c6 0x268443184771486 0xc54258888d0636 0x7d4550869d035a) (w 0x15428f82950782 0x1be2a68815001e 0xd0c137806d029d 0x22ac2fb817302de))) (q (q (w 0x268c17989530b82 0x12c40d68a43111a 0x1bc35386dd0dc2 0x3c28f80bb0a9a) (w 0x1a6c010824d102a 0x1be27b8b0a80db 0x2a616d803305a1 0x8205dc34b05d5)) (q (w 0x19c2036c06d1412 0xe4423840d78b0a 0x2d2445b40f789de 0x28a20bac0a304aa) (w 0x3f456941f586ea 0x4ee072813a849b 0xa76050829d10c5 0xc6e2028b890ea9)))))) (q (q (q (q (q (w 0x10143aa854d0431 0x8664dd84ab0952 0xc6c10c85090cbd 0x288218dc0210d46) (w 0xd0e258854109de 0x291416282750ae1 0x1064225832b0a42 0x6fc4988295154a)) (q (w 0x8a412a851d1612 0x1cc407b89488697 0x2de41a586dd0962 0x26740df8a6503a2) (w 0xcac57240f784aa 0x1064015844b14b2 0x12c45d5886308ee 0xa5412b82510d9e))) (q (q (w 0x1a4c1d6813f03ee 0xb1413889b883ef 0x2a9420c844b0656 0x1a4c1d68405052a) (w 0x3c07b8a6503ee 0xc6c0af83ad080a 0x3de036802102e2 0x6a42e084991119)) (q (w 0x4be0978a590b42 0xc5443184770056 0x9442588a43052a 0x3dc32c41f784ae) (w 0x1b640af866681ef 0xbb6176848302e2 0x1a7218dc1fd0d85 0x1ada1a5c2550686)))) (q (q (q (w 0x7dc1a143c183fa 0xf041a5813303ef 0x4fc0af82190636 0x5c400782ed01ee) (w 0x3de32c806d0042 0x22dc431853d0731 0x153403341338146 0x2de2033c4050e26)) (q (w 0x169451342198382 0x10ac19a860b0592 0x13d41b98475145a 0xbb614a872b110e) (w 0x1a4a18dca0f08a9 0xc6c07b434392b2 0x9d402382c68637 0x188412f8adc84eb))) (q (q (w 0xd2e10c856f03a2 0x6a411482791119 0x13dc27787310696 0x12c410c812f08e6) (w 0x6841dc886c84f3 0xa6c13c815d82ba 0x4ba13cc4b11486 0x1cc4213834b84ae)) (q (w 0x11dc23884ef16ae 0xa74521821904f2 0xc6c4cf869d0962 0x840b8813f0a3e) (w 0x159a13cc0f700da 0x10ac516860704ea 0x218c1cc8373062e 0xa540518b090fda))))) (q (q (q (q (w 0x12cc1764275943a 0xbb614a8863096a 0x1a3c17681f10fad 0x4fc007827500ce) (w 0x1a3a033c02102e2 0x256c10a42ed8222 0x10140338342842b 0xd8c1f140678042)) (q (w 0x19ea18dc6b70c8e 0x3bc18d809312b2 0x2e405b828f0072 0x4ba18dc8630a76) (w 0xe440ae8b0111ca 0x4be2588a430536 0x1cc421382510695 0x11dc23884ef16ae))) (q (q (w 0x290c10a831b025e 0x1a7425881f7053a 0x147c13c806702ea 0x840b88405027e) (w 0xb6a033c0f700da 0x2564190406d939a 0x84202817100ce 0x7aa07bc69b00cf)) (q (w 0x2a3a097c7991276 0x1e9c137415d84aa 0x5d610e867301ca 0x1a920fbc82d0ae1) (w 0x19d4072872f0a1a 0x95409742158126 0x28c29d868a825f 0x20dc04e81f684f3)))) (q (q (q (w 0x7dc2d9429d8a76 0x8bc0d081f10d8a 0x9ac13680a1013a 0xc6e072853b15f2) (w 0xd0e29a845703b9 0x3e07b800f16d9 0x5d41a5c0210786 0x91c20289f50d1a)) (q (w 0x53a0bac021001e 0x1a3432c80510f4e 0x1d940ee88150206 0x3c047840502ea) (w 0x39433941758042 0x24c1a5821511e2 0x1a4c07b800f02ea 0x8560ae827882eb))) (q (q (w 0x24ba13cc2470cb2 0x9e432f867901ca 0x8741208247026e 0x7c41a1811105e2) (w 0x84282808f080a 0x3dc0ba800f07d2 0x190402c815a826f 0x9ac13480e90332)) (q (w 0xe4440e8a4480b3 0x4bc098881703de 0x8bc11085ab0b42 0x195c12a886d00b2) (w 0x15415a83cf01ae 0x8c08881cb027e 0xfa41388463042a 0xa7449740598272)))))))) (q (q (q (q (q (q (q (w 0x1b4c072831b04ae 0x16432f86790d9e 0x2c011813903e2 0x141409b80850126) (w 0x116c249811302e2 0x5d4007808f0222 0x16634980f70042 0x2c4e682ad05a1)) (q (w 0xea44ad8b9b010a 0x3c08b8021080a 0x3dc02c879d050a 0x8646781b2801f) (w 0x52202cc4a50231 0x47456a408f8022 0x3de249893681af 0x214c0df85d103a1))) (q (q (w 0x204a089c1fb0d22 0xc345cf4117835a 0x3d4221412f926a 0x86c06d80cc826f) (w 0x4e6299807b80f6 0x192c36481b10f29 0x140428187630dea 0x2e3437a417186c2)) (q (w 0x14cc10e80db095a 0x4041b0805501c2 0xff4226844906c6 0x11740eb824a82eb) (w 0xb342998a490436 0x112425681390736 0x4e61fe844d01f6 0x5d602a81750d2e)))) (q (q (q (w 0x11320ebc0550d2d 0x40622483630202 0x14da10ac0db0a65 0x113408080db1186) (w 0x1954258847d0656 0xd841b186510c9e 0x142c28381390892 0xd8c0ba864b095a)) (q (w 0x36e02a83fd0892 0x3341cd8009055d 0x1ee299821b00f6 0xff422682150959) (w 0x4061fe89f4819b 0x12b403dc50b00f5 0x4041b480fd03ae 0x112417382e901b6))) (q (q (w 0x1ea06dc3fd089a 0x12b41fe844d05d2 0x1ee02a8697019a 0x1a7c1b180e102e1) (w 0xff4224844d00f6 0x1e203dc0db00aa 0xff444883cb0436 0xff422685330d2a)) (q (w 0x6fc564407980f6 0x2f40e88025008e 0x3c34a407b816e 0x36e0748afc819b) (w 0x1912025c04b13d9 0x15406640e981de 0x12c457f85408203 0xe8c219893e8273))))) (q (q (q (q (w 0x5d6217807882e3 0x5c60b887f30e79 0x85621184b70a89 0x86e43888c10725) (w 0x2912123c1a3124d 0x16ba125c2310446 0x1d3213cc8d71192 0xf44171429d846e)) (q (w 0x94009889c856b 0x2dc05e837f06f6 0xb9e049895c859b 0x1b1a178c8d504d9) (w 0x220a18dc6c900aa 0x18a424f4343867e 0x10845d5434b8b6a 0xee628b85ac86c7))) (q (q (w 0x1c6a1e0c22d04d1 0x11821e1c373084a 0x74408184f301ee 0x1b9207bc22d03aa) (w 0x73a1e5c055001e 0x18e43c941cf845a 0xdcc1df8392879f 0xae617a82b887c7)) (q (w 0x29ba1f4c4d5070d 0x1d2421443ef85f2 0xff61b8837a87ef 0x2bd2157c31d055d) (w 0x96447e44159232 0x9cc24a87248857 0x11cc496847088cb 0x10bc1fd844c8933)))) (q (q (q (w 0x6c4077826e893f 0xb9e20382e68953 0x144c12a87e10ea1 0x9e01380b88957) (w 0x10fa232c3e708c9 0x101c1c044ad87ba 0x13261d78380897f 0x10fa268c239107d)) (q (w 0x139e19d84d58836 0x1e2274c36d06f1 0xbfc3d644f58a9a 0x2c4425b887085ff) (w 0x167411d85268a2f 0x2341c2423b8b6a 0x14b61ee8718811b 0xccc298c3e10889))) (q (q (w 0x14f641a86d28a67 0xf022a5c1ad13c1 0x100c4fd4583835a 0x161424f82ea8b0b) (w 0x5ac137449f90ea 0xfc410458982e6 0x167e11c81d48b27 0x24320e7c1bf039d)) (q (w 0x123c55a45a5830e 0x16b6314849c8b4f 0x28322e4c2ef04fd 0x39c22145cf8116) (w 0x236143808c8ba7 0xa1e0b4816703a9 0x17de1ee89030889 0xb9617282e9082d)))))) (q (q (q (q (q (w 0xe0a03bc07713b9 0xddc1e683e50112 0xa2e145897c8113 0x1eb2157c2af0735) (w 0x25a174c281050a 0x10ec1364007800e 0x276422740978a8a 0x127e1ce849e8bfb)) (q (w 0x2a4206bc1c501ad 0x69426e4601835e 0xd644a241a5891a 0x128e25184588c17) (w 0x184e023803f0ad5 0x21ba30bc3af0f11 0x9cc40c46398962 0x192e51b85428c8f))) (q (q (w 0xb1416580290545 0x108c196843e8547 0x19de079893c8ca3 0x1d9a048c0910e6d) (w 0x63c353cacd0462 0x1abe289854310e2 0x9b2003c009000d 0x1724163400982d2)) (q (w 0x3f422545c98592 0x1af612a81388d6f 0x802097c30b025d 0xa72100c37306ea) (w 0x1d6a185c7db09e6 0x1afe05e83758022 0x192c566818f0fe1 0x144c2128a430e42)))) (q (q (q (w 0x15bc310849a8c97 0xfe416f83f28937 0xfe651c887087e7 0xb1a392c8331071) (w 0x9aa395c051091e 0x1434b474181c2 0x45412281dc8e8b 0x198c02a8664822b)) (q (w 0x1d260eb8694848b 0x1bde37580550ded 0x133c18b83bf0f41 0x9a42a18541030a) (w 0x1e4c289893705f2 0xbcc3b3474d845a 0x9bc135852b0306 0x1e623aac8d71192))) (q (q (w 0xbe43cf475f89e6 0x144c3c985271606 0xc5c2898529077e 0x1a3a3b0c8930e42) (w 0xd2c26b42e785ce 0x29dc45f87f08ec7 0x9a40b585268ecb 0xc5424e47698462)) (q (w 0xbcc4f2476f8bd2 0x1dba3bac2b90f7e 0x2914314839306e6 0x21c23b7c5b30b6a) (w 0x4f23c7c721031e 0x11ec194850d006a 0x4f625386ac806b 0x13d2033c46300cd))))) (q (q (q (q (w 0x100c1ab43298862 0x11ee2aa85bc86af 0x12fa140c3a90501 0x121c00c44a78756) (w 0x12fe23f85488033 0xbc2174c3af05d1 0x134c1f442f184a6 0x117e246845e87d3)) (q (w 0x1c2a06ac0ed01a9 0x1b32246c6df0906 0x1c2a269c6c50906 0x30441244f588fa) (w 0xdb41bd82f50172 0x8d434d40c18eee 0xc18887ba846b 0x152641280c10e46))) (q (q (w 0x7b43ad814514fd 0x5160518005037e 0xdb41338ae7017d 0x13d438840bf8f5e) (w 0xb5c1568b470bfe 0x21c3bb800b04e2 0x140fe80bf00fa 0x1ebc03583b700aa)) (q (w 0x21e0fe86c080fb 0x1ebc02a811f10ba 0x1ca452840bf80fa 0x2fc2ff81fd8ba2) (w 0x1f603e87af00aa 0x2fe3d78a790b19 0x47c50385d11719 0x47e07d80e10d0a)))) (q (q (q (w 0x47c05f81fd010d 0x1ebc02a807d01f6 0x21e02a86a080fb 0xbd42a440bf8bfe) (w 0x1c8c3bb837b078a 0x1c7a07dc2b306da 0x1f5a08fcb4703e2 0x2fc051811f0a1a)) (q (w 0x2fe07d80050f5e 0x1f605f807d0cb1 0xe4c21389eb0d41 0x324147827106f2) (w 0x1f41b680550b1e 0x19742898978817f 0x15405f866f0cbe 0x109c2e040bf86da))) (q (q (w 0x186428680be81f7 0x4fc248861d0be2 0xacc09184630996 0x19c205fc07d000a) (w 0x2b9c064411f8a0a 0x1f405f811f03fb 0x1b0c0a286d2817f 0x28c421280fa823f)) (q (w 0x1b0435a8513142e 0x109c10d40fb80aa 0x1d6c36887c713d6 0x5161b6805501f6) (w 0x142436185ff0e31 0x141408f421b80aa 0x2fc09184630436 0x9c40a882d4823f))))))) (q (q (q (q (q (q (w 0x1f423c83610eee 0x1ddc5188b2882a3 0x51453f86d10a26 0x186402a80fb02a2) (w 0x4fc248861d0baa 0xacc002807d0996 0x47c05f812308c6 0x124c22c40bf8a1a)) (q (w 0x2c742318a81155e 0x16422c40fb86da 0x10943dd800d08ba 0xacc3bb827101f6) (w 0x144c51880bf00fa 0x154350836d163a 0xd61538034801b 0x196202cc2830945))) (q (q (w 0x1eec3bb40fb82ba 0x83c581411f8006 0x47c2d881238426 0x17a42f5862b09f6) (w 0x3ec2f685c30b82 0xef4231807d0996 0xacc2898a31163a 0x172c22540fb86da)) (q (w 0x106407d8145876e 0xdec1e683eb1502 0xd841598437077a 0x144c518846300fa) (w 0x51207dc36d163a 0x131401a4145886e 0xacc540841905d6 0x28c4231807d06c2)))) (q (q (q (w 0xd61b68b1d0a26 0x2c9455781730c95 0x21c58e80fb006a 0xdb400681cb00b2) (w 0x2fc231807d0996 0xdb41ea837a801b 0x3428286a2806b 0x28b41f3837a801b)) (q (w 0x10dc50b88250622 0x28c02a871906da 0x1f202cc6710da6 0x121434d40bf83fa) (w 0x1405f868d01f7 0x1a4205fc00d0cb2 0x2fe05f81518c4e 0x142338a2f0181))) (q (q (w 0x512060c0a3104a 0x7220a2c3cd07d6 0x13ec2ff811f0246 0x17042f485eb0c56) (w 0x2c7408fc2e30bda 0xdb438685131462 0x3403e84cb0566 0x48e05f81df077a)) (q (w 0x16fc434824b1669 0x5762f48aef097a 0x17fc0e4c0d10d19 0x48c05f8005090a) (w 0x7f65b988708247 0x142402a81230d41 0x73c32e40bf817e 0x17fc35a41238fde))))) (q (q (q (q (w 0x55416a828f0246 0x1ac408881030506 0x154401a80588223 0x1b4a02cc08700fa) (w 0x26a417541238c4e 0x182c05f812302ab 0x55433841cf80fa 0x2fc03e860b039e)) (q (w 0x27ac13c415580b2 0x1244077861905e2 0x1fb406083110c9e 0xdb400280a3142e) (w 0x3bc3b685468183 0xbac32484c7086a 0x2fc00681230182 0xacc03e84cb010e))) (q (q (w 0x6640de81110cb2 0x21c03e836102aa 0x189c32d405980b2 0x57202cc0590d4a) (w 0x19a44bb82550ed2 0x28c458e81510cbe 0xdb402c8513006a 0x21c006807d0996)) (q (w 0x19a431386cc80b3 0x340028059090a 0x306006869a80b3 0x21c2ff81f10d85) (w 0x30424280590d66 0x44602c8509000a 0x1640f885ff0d1d 0xd408f4123810e)))) (q (q (q (w 0xdb458e85131462 0x47c242868c823f 0x1640ef80050246 0xacc03e84cb0222) (w 0xf3431e4059810e 0x9c4141837905d6 0xa3c2c78b5309ca 0x1f41b6839303fa)) (q (w 0xedc04380bf001a 0x512006c00500b2 0x164043807d06c2 0x32434640bf8832) (w 0x3405f837904e2 0x121402c807d06da 0x1a6a006c0c1000a 0x14006850502ee))) (q (q (w 0x19ec241868280b3 0x15443286a080fb 0x122434e40bf86da 0x31e06383c68183) (w 0x12064ca8309f5 0x1c453d411184f6 0xadc1ea88250192 0x28c41b6877706f6)) (q (w 0x16445c5411f800a 0x48e006869306da 0xdb458e8513023d 0x1a8a08fc12308c6) (w 0x34349811f00b2 0x120c34d80550d42 0x360068693000a 0x8dc55b816f0f65)))))) (q (q (q (q (q (w 0x8ec1f887be80b3 0x17ec17185130b3a 0xefc294411f8b7e 0xccc57441238a2a) (w 0xfc55f8574828b 0x257a0a8c0bd008e 0x20c1c141558aae 0x15400786e682bb)) (q (w 0x19f4033868882ef 0x61c0c7847680cf 0x120409286bc837b 0x7c61fd8958839f) (w 0x83e05184211675 0x29ea109c3fb0e8d 0xdfc1bd836f06e2 0x21ac55f85708437))) (q (q (w 0x35211dc0e511b6 0x2f402181b3042a 0x20dc2b785710b6e 0x26c3ca88a3117e) (w 0x20a4110822f013e 0x35612a80f30cee 0x352110c6bf16c1 0x356414809f0476)) (q (w 0x22942af8b630889 0x16a43198a770996 0x287c56788fb0262 0x10dc350823d0422) (w 0x228c10e85390a22 0x20a404f822102d2 0x9544578795117e 0x118c06a80f30cee)))) (q (q (q (w 0x16741f085248443 0x88c47d87650ece 0x118c11085131126 0x5a412a88a3117e) (w 0x1a6c33b80f30f2a 0x27142c38a408443 0x13e41b7837105c6 0xb8c4528530845f)) (q (w 0x8ee56d841f0836 0x231a125c4210f1d 0x484239426781e6 0x20ec0f54279896a) (w 0xa9e0ac888a8507 0x26c20dcc1bb0371 0x6ee1808305054e 0xa9e07983dd0f95))) (q (q (w 0x110a156c3dd09d1 0x127455742b7865a 0x2ada178c62905c6 0x123c47543018b12) (w 0xe0e1f28966860b 0x29d21dbc7550889 0xbcc29243bd8c26 0x13aa1e3c3e1087e)) (q (w 0x125c0d243eb86ca 0x119e2788646834b 0x7ba23cc41d0b39 0x4942428aa91226) (w 0x101c35b449184aa 0x131644e837c8947 0x11c2263c43510e5 0xbd43fa44e58622))))) (q (q (q (q (w 0x4943af854089d3 0x3c35044eb84aa 0x13ee04d893289eb 0x9ba28ac5570ef9) (w 0x71c06b453181e6 0x151e0eb86a081af 0x26c214ec29d0fed 0xd843c189410066)) (q (w 0x27c396875a8a93 0x1edc5ce82590136 0x201c0c84575824a 0x96c0c484bd0252) (w 0x163e35f88a08b1b 0x4a40c8c8bf0321 0x164612d8189097a 0x16c600780550dd1))) (q (q (w 0x1ce40f6818714e5 0xaa416841ed837e 0x16f64ee86f48b6f 0x4c177809f1531) (w 0x111405e837106de 0x1f0c40587b9016e 0x20f21efc0e707be 0x16fe420823907ca)) (q (w 0x1a522e1c239156d 0xf2422945cb801a 0x34377445188a2 0x172c34b45d18df6) (w 0x19fc006867c8bab 0x17c60b781d48bd7 0x12722fdc237156e 0xbce17983451432)))) (q (q (q (w 0x1bca1a2c01b0015 0xf2c378449d82ee 0x17fe1f08aba8797 0x1f3a1d9c3b30cb1) (w 0x8b4453460b835a 0x18760cc87cc8c33 0x114a313c91910b5 0x8c42da435f86be)) (q (w 0x19f402a867e8c7b 0x192e3ae823a8c8f 0x1a8232dc0550ead 0x8cc453465d8fca) (w 0x7fc34746a581ca 0x1ac612781e28d5b 0x7ba26fc1b109bd 0x50206bc1eb01ae))) (q (q (w 0x50612a822d037e 0x19fa359c4110cfd 0x1444c546b58466 0xd7e07e835e8d6f) (w 0x1ea235ec51907ed 0x1e1445788f311b6 0x7da360c25511de 0x1672361c837013e)) (q (w 0x102422946df896e 0x1c7e11c85268813 0x1b4a1afc35f16b9 0x7e436686cf1102) (w 0x1a8420c84fd09fe 0x13fc55c869a8e47 0x13f435187230d42 0x1cb44bb87128e5b))))))))) (q (q (q (q (q (q (q (q (w 0x1a8420c84fd0e46 0x198c4cf86ee8e47 0x1a5c02a8a090d8e 0x7fc101868f0a02) (w 0x13f4391869303f2 0x152422387328e47 0xed427f8501166e 0x18740ad44478ab2)) (q (w 0x1a3c22386a108ae 0xb6401b89b103fe 0x152639183b500be 0xd842a4815309d9) (w 0x2daa0a9c7230ab2 0x111c350841910e2 0x56443c84af0e46 0x13fc0a9894105b2))) (q (q (w 0xed439185590a02 0xb640ac887882a7 0xbaa0acc323064e 0x38422984510376) (w 0xed40ac836102a6 0x54e34987230ab2 0x101403c83570175 0x1a4203cc6a10aaa)) (q (w 0x1ca436640bb9572 0x56611684ff0176 0x8b40ac87290d9d 0xf342b6415996d6) (w 0x15641b0844903aa 0x144c11681f902b2 0x1a4c1da81530d42 0x8743a0415996d6)))) (q (q (q (w 0x191c20581e5089a 0x140418d8255130e 0x54c0ac855503f2 0x1ab45b58693076a) (w 0x1a4c28f82e882b3 0x7c403641bb82b2 0x101c1e7406d850a 0x156451281ff079a)) (q (w 0x1a4c0ac8b6b0376 0x54c0ac807902a6 0x152a03cc693076a 0x107c21f4153824a) (w 0x22c4f841598662 0x79602380b88377 0x2bd20ffc2a51359 0x16b456c42a58602))) (q (q (w 0x95406c42d98b6a 0x24e049868e81b3 0x14aa174c35d0a29 0x270430a4301892a) (w 0xc8e135826f0306 0x2b1a193c3d10881 0xcc63ba83991436 0xd5e25c88cb09b5)) (q (w 0x70c03a88410195 0x15ac2c58425071a 0x2b442d785b30c6e 0x213c19882bd06ae) (w 0x122418a803f0a26 0xa54241813280eb 0x1c9c23787b48197 0x5bc446413394be))))) (q (q (q (q (w 0xd7607289c08663 0x9bc49b816703c1 0x6920f0c2290b12 0x47e3b3811f0676) (w 0xe3627483350595 0x8040648071072d 0xaf4160856b037a 0x2aac1ab845f15e2)) (q (w 0xc54289848f0972 0x2cc2064c0490082 0x3242ce811f066a 0x2a52064c315091e) (w 0x16cc2d7857100e2 0x1e3c1ca82bd034a 0xdcc21283931756 0x12402085130192))) (q (q (w 0x3260ed815a8083 0x1a3a08fc1dd0d1d 0x214347407f80fe 0x7660ec868e810b) (w 0x1a3a0edc1f30d1d 0x90434741dd847e 0x8060e5820a83e7 0x81a102c1cb0409)) (q (w 0x72c08c42078396 0x82e43f868e8233 0x1a3a11fc89b0d1d 0x23d434742419176) (w 0xe56491868e857b 0x1a3a1cbc9db0d1d 0x26bc3474095812a 0xf3e508868e8733)))) (q (q (q (w 0x1a3a144c2890d1d 0x72c0ab41938326 0x50e0e5814282af 0x1a3a21fc9290d1d) (w 0x45434744478e4a 0x1e0e58006822b 0x1a3a0e5c2130d1d 0x4440640c98192)) (q (w 0x13fc37342138026 0xc5c1fb444d8dd6 0xfde28985410e42 0x270a228c9d303a9) (w 0x232c570445f9546 0x29c426c8ad9041a 0x2bc44388893156e 0x15437944db8a26))) (q (q (w 0x77408f44e9889a 0x14561ce879683bb 0xb4416d8033088d 0x88c31e4447887e) (w 0xc061f083008a93 0x17a44d58a2315e9 0x1dc39e454b81da 0xc1c20183fb05d6)) (q (w 0xb4c018834480ef 0x249421982850f12 0xfec1d182eb139a 0xc603b83070806) (w 0x7143ba82d910d1 0x12f40f781eb08de 0x1de24187211126 0x1e4c55b812307dd)))))) (q (q (q (q (q (w 0x556250815485b3 0xdec1bf82f7045d 0x7c0bc8118845f 0xd1622e8459070a) (w 0x8b411586b30df1 0x15b64768766870b 0x118201ec03d029d 0x245416d414f85da)) (q (w 0x62c0c787b68b13 0xb40e380aa831f 0x1214469879903de 0x16bc4268581024a) (w 0xbf420b458184aa 0x186c27b8278882f 0x1a0411c89ef03a2 0x16b635586fd0dfe))) (q (q (w 0x41c27b82790c1d 0x9e60ea81d1020a 0x16720cec19d042d 0x9e210bc52309aa) (w 0x127435486f5070a 0xbf41b582e5001e 0x19fc2df86f884f3 0x13721c2c6f106d7)) (q (w 0xd040d7819d042e 0x19d4342864302b2 0x20fc2df82270d06 0x1a241a08a86833b) (w 0x6760ce87110ca6 0x6740d7c5ad0e05 0xb4c154882f070a 0x67601183cd04f2)))) (q (q (q (w 0x7c420189cd0ed5 0x2c02e8baf050a 0x85e1d8808d0102 0x19ca113c34f1161) (w 0x20bc0d786a10b7e 0x8c1d8819d044e 0xf2420b419d80ba 0x7fc1cd82d3105e)) (q (w 0x1741d880b10556 0x2c409e819c8163 0x92417e87ac8163 0x263c10580b102be) (w 0x204005821700ba 0x6ec5d783b1011a 0x44c34f40b1850a 0x2c40dd831d105e))) (q (q (w 0x2c02e82d7175e 0xa141d8808d0102 0x204005805d05b6 0x1761d8808d050a) (w 0x1112058c94305b5 0x6ec34c81139476 0xd941b0832b079a 0x2ebc040808d0162)) (q (w 0x17614283b100ba 0x20632b87fd0c85 0x23632989ed0cdd 0x1a0432689ed0ccd) (w 0x3ae07584448163 0xe402e85bf0119 0xbac1ff80b10102 0xbf41b08365069a))))) (q (q (q (q (w 0xb5c16880390656 0x2061e6805d050a 0x1d6c36885bf0cf1 0xac43ce81030a1a) (w 0x2041c5800f05ca 0x1e4405e408d886e 0x26240a540b1888a 0x2c209ec999050a)) (q (w 0x4f433780b181ce 0x17414286730b7e 0x2c433240e7879a 0xa1404680e70cfe) (w 0xf2a046c3cd00ba 0x40c2cf40b1880a 0x2c438186810f3a 0x3a405e40e7811a))) (q (q (w 0x740bc811900d2 0xe4142845d08b2 0x1e2200ec0e70c3e 0x7432c401b8036) (w 0x124c38f401d80ba 0x141c38284590a26 0x4f43818031050a 0x23400e80310d02)) (q (w 0x1a6280869e803b 0x1c0434389d10e2d 0xc428085070e2a 0x1a7a046c01d027a) (w 0x1e41a2401d803a 0x138a03cc2850566 0x1e417284a10aa6 0x22d415882cf064a)))) (q (q (q (w 0x204046801d09fe 0x1c3c4401d850a 0xa141c0805d003a 0xbac1a685b6800f) (w 0x7439b8788803b 0x1c423840f0802 0x6c2c44079850a 0x1c423840100f2)) (q (w 0x24c3c44007850a 0x10fc005401b800e 0x2a203cc285000e 0xa1403c801d06b2) (w 0x199a00ec0070512 0x12c355407981d6 0x1e408986810c9a 0x7c400d805d0656))) (q (q (w 0x2c0548365079a 0x1c1c0843f0512 0x1b22025c01d050a 0x322040c7d7104e) (w 0xdc025814f09c2 0xa2400580a90066 0xa140038789087e 0x38c51d864c8067)) (q (w 0xe41958079017a 0x6c02e803305ae 0xd941c083cd03e2 0xa2400e800b0152) (w 0x1e1428007087e 0x17432c80f10c89 0x2e0432c401b86ca 0x6e02e83650036))))))) (q (q (q (q (q (q (w 0xbb400ec28501ed 0x6e142845d0036 0x1a84019c2850f01 0x1c1d486990036) (w 0x1c1d486988037 0x12e4138658806f 0x12c03cc8290cb1 0x174003839f006e)) (q (w 0x138c25783f88097 0x1a841e687bf0926 0x1a5a046c55d0d46 0xe7c04680a9801e) (w 0xdc00d83a9075e 0x12c3488509000e 0x12e0258690811b 0x247c32b40c98a12))) (q (q (w 0x2e8c0e940e38cde 0x3ae1b5828f01cf 0xe451d80bd01c5 0x108407582d507d6) (w 0x6c02e808306d6 0x12840818007073e 0x46401b80c90d46 0x7c1428459094a)) (q (w 0x1e7400f800b0f3a 0x39c00e86f881c7 0x38c02f82d5051e 0x1a8c25084a50232) (w 0x1e7422c8103003e 0x32401b801b050a 0x2344f98007073e 0x7e04689f28037)))) (q (q (q (w 0x92c2108ac30d4d 0xf941f086b50d06 0x144c3df8ab707a2 0x142422c86a30926) (w 0x24c1cf850d050a 0x12c00d8037003e 0x1a7c01986a1000e 0x2a003c007075e)) (q (w 0x20c3c4401b810a 0xce02d8226803f 0x6e4ee80950035 0x12cc14d88610725) (w 0x12c43a5404b883e 0xea4126405b8842 0x216152826a8107 0x15b2046c33d026d))) (q (q (w 0xf841e8816b11de 0x24dc079877904de 0x256289822d0f26 0x111a064c41d064d) (w 0xbc52c40e3939a 0x13640b98268805f 0x5f448340e78352 0x95c53640eb8ece)) (q (w 0x2adc24b80ea81e3 0x3de19d84ac81d7 0xbc2089c1670f65 0xcec5ad4119861a) (w 0x4f619784d6826f 0x12c41ab8a3d15fd 0x26004826a8297 0x16ac27785e10931))))) (q (q (q (q (w 0x2bfa0a7c8fd0a82 0x2c420afc8cb0302 0x224a0b3c30d15c6 0xac39c416b897a) (w 0xbbc16641738f6e 0x123c482417986fe 0x1a5c0eb80cc82fb 0x6a641a86d4833b)) (q (w 0x1a320d7c7bd0d3d 0x95c522406180c2 0x265c4408af1159e 0x6ee28987db0962) (w 0x1d320ebc0070cc1 0x26c40d41ff84aa 0x96c02c89948417 0x89e49086c6842f))) (q (q (w 0x92637780550df5 0x1a32126c8030ddd 0xcfc5a5427985da 0x1524465890a8513) (w 0x3242f482e3010a 0x21628980f50672 0x1a4a064c2ad010d 0x122c00242a580ba)) (q (w 0xac61b18692855b 0x23f2166c05d0d89 0xc5c426420d841a 0xd740c1860e859f) (w 0x2dc137802504d6 0xef2168c22b017a 0x12241c882c90572 0xcec07987dd108a)))) (q (q (q (w 0xf9c1fb42d3813a 0x76c32c42d587aa 0xb963f4869e85b7 0x19cc176c0e50cb1) (w 0xc764e4869885fb 0xc965918b590ccd 0xc9e32080f30c99 0xcf607780f50ccd)) (q (w 0x224a16fc2df0851 0xf3413087bf099a 0x384195844f0bfa 0x1a34242894c867f) (w 0xd063f4869f01a2 0x341a2c50f0d2d 0x76c18e87e90d3e 0x5bc2d38692869b))) (q (q (w 0xbe434e87f7006e 0x98c1288793156e 0xde34a825704c2 0x169c0b7c103023d) (w 0xb64349821d04ca 0x1c8420c84270106 0x24c1738697006e 0x1a341a68695080e)) (q (w 0xbf418e89c901a2 0xb6c35180e905da 0x76c3f4869f0a12 0x1a5c0dd894c806f) (w 0xd0417e831d05ce 0x142401b81db0d46 0x94424a80ea8107 0x265c5b4825704c2)))))) (q (q (q (q (q (w 0x20c34a850d0d36 0x1a3401b81ad0a2e 0x1424351834101a2 0x1a840808344806f) (w 0xde3f4869f006e 0xb92041c5070d45 0x1a8428786970202 0x3a6003869281a3)) (q (w 0xc6a075c3610ef5 0x1d2131c6c9001e 0x6843b14075808e 0x10b410f8b11062e) (w 0x110c4e0807b0c4e 0x1224002833b01e6 0x86e0b9821a85b3 0xc9a16dc49d09d1))) (q (q (w 0x21c03342e5867a 0x64e003819280cf 0x2c1201ac035010d 0x3f41af42fd890e) (w 0x57e0c2815e864f 0x1de219ec4b90dbd 0x12541f443418a26 0x80e101868c868b)) (q (w 0x1a320fcc1f90d19 0x6d434641b7836e 0x1ae035868c836b 0x1a3202fc05f0d19) (w 0x43c3464135826a 0x196032868c821f 0x1a321a6c6ad0d19 0x4fc104415b82b6)))) (q (q (q (w 0x80609f82008413 0x81a102c13f0409 0x7142c0413f827e 0x864658020840f) (w 0x11141868123076d 0x2e400881d28247 0xd3e27c8b188023 0xd661be82f504f9)) (q (w 0x159c1afc1c307ad 0x2ab41eb43658b2e 0x8ac18982d086d7 0xff42b842d181ca) (w 0x10e41ab87668627 0xd5e28983e10846 0x2ac2ca80030215 0x87c11485730ade))) (q (q (w 0x4b40e881d30a42 0x4b60df81e903d6 0x4f20b1c3dd02c5 0xf642ce413d8966) (w 0xe341c8807483d7 0x2baa03ac5130eea 0x9ec21280750bd2 0x40435086590996)) (q (w 0x1d9a03ac693062a 0xe06289884f15a2 0xc541c08495126d 0xb2a18ac78f0a26) (w 0x24dc0ea84cd002e 0x16bc309856b045a 0x2e5405088e5109e 0x21c43c781f5062a))))) (q (q (q (q (w 0x1a84349851300ea 0x132c080827b0cb2 0x19bc007866280eb 0x50c00782da83eb) (w 0xa5c3d841438716 0x12543b78041029a 0xd041858251035a 0x144c116874d126e)) (q (w 0x173424481010d42 0x7fc348404183be 0x1d402081010d42 0x10634984cb0222) (w 0x1a8203ac00f0da9 0x10423e81010376 0x40656885aa8083 0xa6014802d0171))) (q (q (w 0x196032805f0015 0x1bfa088c28d047d 0x18e211fc6d9000e 0x2bb2146c94911ee) (w 0x2ac424843158316 0xc1e20883068703 0x2b021c2c0170eb5 0xe360d18909028e)) (q (w 0x13220b5c25702d5 0x120c11f4391850a 0x1b8211fc6fd08fa 0x6ac54443b1800e) (w 0x10cc31d404f809e 0xede13c897e8357 0x2a1dec27908c1 0x113a031c0630c46)))) (q (q (q (w 0x255a1e4c3fb0862 0x1c6c27c8373163e 0x43c252845a87cb 0xfa62e68690821f) (w 0x1a743ee83c505b1 0x278c02b42d9828a 0xd942bd82d90dba 0x196405e8213004a)) (q (w 0x1a544e4851f00f2 0xae431640578642 0xcec3a7844480f3 0x1a544e486930d3a) (w 0x7241f4869900ae 0x87c39440578d22 0x12cc09e81670696 0x1f7422283bf07a6))) (q (q (w 0x6fc49881450676 0x1a4c34d869d0573 0x98409642d98642 0xd9639481bf1262) (w 0x147c1c582d90d36 0x6fc498812c85b3 0x1a5405982d887a7 0xfae0b48b0c85b3)) (q (w 0x1a8216cc2d900ad 0xb6434a83f99006 0xd9415c42d98d32 0x200c37986f50dae) (w 0xae619080b3000a 0xa24236845f04dd 0xeec07a81b1011a 0x1b8c02589310676)))))))) (q (q (q (q (q (q (q (w 0xae436a86e70dd2 0x1a6419081bf0166 0x239a046c05705b2 0x124c1a58535049e) (w 0x10b418b816709ae 0x27f422283bf079a 0xcec00281450fba 0x236046862481eb)) (q (w 0x15c29c80f50d41 0x1a74046831d0642 0x59e153865881eb 0x99c0a288d70231) (w 0x19ac0798151123a 0x23407a83dd02ce 0x1e207ac69300ae 0xb4c14a804b0a76))) (q (q (w 0x1f741df85070dc6 0x176c206404b81e6 0xc4409e83450a46 0x1584022842d1622) (w 0xefc025851f07c2 0x1ba442280f30fba 0x3d436a86630dce 0x23402b83210a72)) (q (w 0x1102022c6990a22 0x1a8411683dd0246 0x15e28386968097 0x9c41de4079800a) (w 0x2e244fc408d8926 0x200c31240f58c4a 0xfa403c80f5091a 0x3cc19b40f5808a)))) (q (q (q (w 0x1402285070cca 0xc74025411981ea 0x48e4e084fa8097 0x12e08c80f50095) (w 0x10b4488808d155d 0x110418685f7000a 0x197a046c3dd088a 0x23209ec0f3006e)) (q (w 0x12c29c86a1063a 0x1b5a025c0f50232 0x141c379808d8906 0x127208cc803010e) (w 0xbca046c055011a 0x7a459687fb057e 0x94c136819f0302 0x111418682f10b6a))) (q (q (w 0x232422085f711ae 0x134c15d815187ba 0x141c046848d0392 0x132c07a804b0232) (w 0x11634c8695008a 0x116022800d00ad 0x1912025c00d0d2d 0x11434a408d81fa)) (q (w 0x3d60c58a58808b 0x3f61c28375113d 0xf6c08ccb1b07ad 0x70c1b883fd06fa) (w 0x59e10980251152 0xdf41ed80170231 0x16540e6411986f6 0x3cc35f80b70416))))) (q (q (q (q (w 0x6c62c780b68303 0x73656887f71021 0x4042dc81b30672 0x784298826b0306) (w 0x21a080c22d01e6 0x60e37f86f51006 0x7a616d88030e15 0x1d140c1847d0dfa)) (q (w 0x8b44fc86a08307 0xbdc3dd420b843a 0xd406481630e3a 0x114434b808706da) (w 0x1a640f4820b0566 0x12c28380450306 0x243201ac6950a0e 0x1be56881d100de))) (q (q (w 0x32648e830d02f1 0x19620b1c0350c49 0x32413341838c4a 0x124c3f384608193) (w 0x82e5a2807883d3 0x58e03c816303cd 0x72432f831d02a1 0x82c03c86250cce)) (q (w 0x1140b181930d42 0x54434c4163806a 0x1a8434880b3063a 0x82c11a81930392) (w 0x58c022803500f2 0xd634a85070096 0xcec2f940458a0a 0x1224330404b81fa)))) (q (q (q (w 0x1d2435041518cd6 0x68456885b482c7 0x3cc298823b03c2 0xc0c0bd4193845a) (w 0x786093817c82f7 0x10b20f3c2ad0d2d 0x141c0f3420b878a 0x196c37f41e7808a)) (q (w 0x141c0f386f5001a 0xf8446241e78d2a 0x8ee079864a846b 0x229a047c08f0299) (w 0x93e1858231006e 0x99e2c1803704d9 0x112138c27d06f9 0xf9c3fb404581f6))) (q (q (w 0x11213ec5290a4e 0x20a2022c0790a0a 0x1a5203cc5710136 0x48c4144045808a) (w 0x1afc07981bf1262 0x26e39480f3043e 0xb1a091c27902b5 0x2bcc21642898c26)) (q (w 0x7de55f81f6854f 0x23c215cc0070089 0x164c0fb42bb806e 0x1a544fb862683ef) (w 0x1a7428387dd0d46 0x9b40af8aa2857f 0xb4e4e08af504d6 0x184a15fc2bf0d25)))))) (q (q (q (q (q (w 0x84c48d85990d76 0xcb416084c485b3 0xb6403d42c18886 0xf5c279802085b3) (w 0x148413b826d033e 0xc8c1518af5043e 0x22cc17182d31382 0x24642cc85e3028a)) (q (w 0x514265838b1236 0x95410d419f8846 0x10e4211821b87d2 0x20c15f8659033e) (w 0x2bd4466826c833f 0xcb44e085e9121e 0x67c0a288b30886 0x214010419f8106))) (q (q (w 0x67c34a427791de 0x5141c582d8833f 0xfc04182c1017a 0x1a540a280bd008e) (w 0x14da0a2c693033e 0x67e10e82651366 0xf4c0c78a9f0e51 0x1f0412a802b0a8a)) (q (w 0x23940df899b0eb6 0xafe1c5843b07d2 0xc7415f86510435 0x1a4c0a28083086e) (w 0xdfc1c285668437 0x6fc0b98a410afe 0x3cc0a242bf87fa 0x16a450941458436)))) (q (q (q (w 0x12c4025813100e6 0x28f40df851b0856 0x5160a286948097 0x46210dc3e90cb1) (w 0x1c42b1837d0586 0x9410988a906e2 0x51407980b7017a 0xd5208cc21b0716)) (q (w 0x86e0a285070a16 0x1232160c50b0641 0x10ec40042c392fe 0x2bb445f818b04da) (w 0x87c16082c308c6 0x1d6c394810302da 0x1e6c3e08173057e 0x5141c5821b04aa))) (q (q (w 0x46608c81810232 0x5163508a5b12fd 0x160a08cc1190d29 0x1a7a0c0c9a30fa2) (w 0x13f4369421b83f2 0xb0e10186608583 0x1a7c169c2030cb1 0xbc65b5869e85b3)) (q (w 0x2b2179ca8d0efd 0x61442642f791b2 0xc0e27e86ee830b 0x127a186c32b1345) (w 0x282c0aa855701ba 0x5d40d582ea82ab 0x1ba20bac55705d2 0x198a0d5c71107ba))))) (q (q (q (q (w 0x14b437742e98ee6 0x9fe00b827e863b 0xc8e21784330a29 0x642196c2930851) (w 0x62612d8189147a 0x14941b782730ff1 0x5d20c8c37b06fe 0x5d61ce84050646)) (q (w 0x24ca191c40b13e9 0xcde0df88af0432 0x486090815f0299 0x1b4a0a6ca850d45) (w 0x8ac59c433983f6 0xd2e0fc86d2868b 0xa220a0c1410e15 0x21042cf81c304fe))) (q (q (w 0x9fe1f685ed0bae 0xbca144c42710cd 0x184c2bb42f3845a 0xfbc293435594ea) (w 0xfd21b2c5130f26 0x15ac2b885af15ea 0x35a01dc03b0086 0x121c54540d784ba)) (q (w 0x1614317836684bb 0x3fe07f8551075a 0x1a8c3de82b10d39 0x1a7c03486970d32) (w 0x1ef41b1869c8563 0xdd627e869e86cf 0x1a434b42b18562 0xeee39786d286ff)))) (q (q (q (w 0x1bbc1dd805d0ce1 0xe421ddc0870842 0x25a43638441079a 0x55a1dec69f010e) (w 0x13fc03482db00ba 0xd1435141578d3e 0xb36166865e868b 0x21c15983450d8e)) (q (w 0x13fc0ab870a868b 0xef41a241578d3e 0x3b4158837f0776 0x45c0fc42b186ea) (w 0xac4281869e822f 0xac634c86730b7e 0x14ea1a2c0bf0d8d 0x45a040c0690102))) (q (q (w 0x7e208bc69f01ca 0x20408b86dd11e2 0x19a2040c69f01ca 0x18e208bc4ff0406) (w 0x197c27e867104aa 0xa5408b847f0406 0x30c5cb4117822e 0xeac2028973040a)) (q (w 0x45c4b886950aaa 0x1a7c27f86a1010e 0xb02061c0690d2e 0x30c3de80bb130e) (w 0x1a4c04082b10d3e 0x8ac17688a68103 0x20410d869f03f6 0x101442340818d3a))))))) (q (q (q (q (q (w 0x9144cf82488177 0x80c27e8a090636 0x30e34f80690d2e 0x92205dc3b50175) (w 0xc6c16d8a8509fa 0x13fc03480c30176 0x20434f82b10d42 0x20fa05dc69f0a06)) (q (w 0xac411c8959079a 0xd12040c0bb0102 0x206040837f130e 0x1a9441140c38436) (w 0x30c05d80810d3e 0x20c2040c6730d3a 0x56a05dc33b01e6 0x16a061c243036a))) (q (q (w 0x13f40fc86a30fae 0x1a7c03486970d32 0x16e16c869f0f7a 0x1c340c6821d114d) (w 0x45e27f80f30176 0x13fc08b83910db5 0xa543ea41178822 0x6d61c88692831b)) (q (w 0x2042088117031a 0x16c34f80690d2e 0x19c208bc6990d42 0x13f40c6c69f0672) (w 0x86e34f8363173a 0x1a7c04084110369 0x12425a8b5e836b 0x29c12e80a50c6a)))) (q (q (q (w 0x26cc3a140a5835a 0xcec10d80a5031a 0x6bc24081b506c6 0x1a7c34b80810822) (w 0x45c34c805b035a 0x58a02dc6a100d2 0x16e34e805b00d2 0xda422b80610185)) (q (w 0xc7c2298413094e 0x2d0c06e81350a5e 0x1554205884708f6 0x25cc04883ab0d72) (w 0x29e281820480c3 0x1a844b980610116 0x1a5c043805b0d2a 0x16e040869f00d2))) (q (q (w 0xb5c45a82a90eb1 0xa1400f80650722 0xd5200fc3af09fe 0x16c4b18829013a) (w 0x17641bf869301e6 0x1a7c034801f01e6 0x18634e86990102 0x1a64030860b00b5)) (q (w 0xa541c440618d3a 0x1841d9869e813b 0x8b4180809c8187 0x11fc1bb82c30676) (w 0x1a6434f87bd0d26 0x16c03080690d2e 0x4c2be8052813b 0x20141c382c90bba))))) (q (w 0xddc421800b0046 0xf8426f815d0676 0x214414a847f079a 0x1a7c161822d0f7a) (w 0x1a6402d86970102 0x30c04e806900c2 0x1a4040869f003e 0x17))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,16174981321),(4,4161118240),(5,72543814277555471272812584),(6,123703179010133),(7,139102516093015),(8,238718269719232517),(12,3800421132488487018521),(13,968391031362994228),(14,117111478263861),(16,314473646348316744244521140240),(19,21442154643463),(20,4764934151),(23,21460573363691889757585447),(24,123709488275657),(25,7969925795479465107591),(26,1148544363044741160),(27,12281348129),(29,314454301026328609367030636553),(30,3837138962656105013255),(32,7379269653164534194229),(34,17114497145),(37,11601929379991342044782063405045215765742380834822),(38,4899151889),(39,4464575976735196389393),(42,16979255381),(43,2089046),(44,572025875844210733),(45,131949717815349),(46,14295834777),(47,110510113611816),(48,8855446078803157622809),(49,8892344071655152361618),(50,110510717607976),(51,5755942663878540451868),(52,1761400),(53,110511187370024),(54,1013428677709996168),(55,2555893126505803441505386650574892),(58,9334953287748799856712),(59,21104030033901339171520242676358545430),(60,14942299579106839281668),(61,3173168776439746789401),(62,8486403079601895841820),(63,84122639949876),(64,131951865298997),(65,1761406),(66,572025878662987793),(67,8322211925),(68,65289853261284844677865524),(70,123705863938064),(71,468400752277372933),(72,117108525670534),(73,117108525670452),(74,572025878662783001),(75,4685968444013792444464),(77,463924091624529945),(82,2292167330180392734159264488431639),(83,136899398639657),(84,139102583955577),(87,118207768879236),(88,9335047914476721348704),(93,4685981954812271992857),(95,5839167517),(96,131949516365897),(98,67103352950413652806238343),(99,698236568946338024480699547666),(100,4612122918174482235417),(101,38387859348748909282779161),(102,139096341798996),(104,12281937972),(105,418863904819781661),(106,572010482681225241),(107,119989097609474187471429636),(108,69826370789398),(109,29139809837073),(111,623994324093756122520821670036),(113,68010121106633659432599604),(115,508967238012223533),(116,16174981192),(117,1139543212849635529),(120,69826572435503),(122,33549831559837081724575750),(123,4612194978517903646793),(124,88520953921552),(125,126451958226985),(126,34155991763769905492959237),(127,9408924968811421180049),(128,4612190474915524444185),(135,16174653480),(136,968391028141760564),(137,270246217769164845),(138,139099831959604),(140,64987585124560023427915816),(143,103365100077108),(144,4685941425711475925000),(145,792724803009544232),(150,255041642285554043416111022104),(151,468430991934496847),(153,38387195238944507204976679),(155,4464621033075992436809),(156,4685981958661636341798),(157,391842307323961369),(158,684600473298567201),(159,136351656091689),(160,76170812710008775860723753),(161,9334737114967692730421),(162,132499473096757),(163,222105577119788),(165,4685981958661636489263),(166,1143970933892358185),(167,21103725755664602350500046195415957548),(168,8855337958877063618584),(169,508963386433019940),(170,9335137992516717682845),(171,60753097768653432214167576),(172,508960090381541455),(173,792724804889280552),(175,572014334193311791),(176,123705863905296),(177,14363033724),(179,1967606682933299357711169782734857),(181,69827377815599),(183,103364025548837),(184,9445746393866841956377),(185,34088551882759),(186,1139543211977138389),(187,1139537157682937943),(188,3394583760066339667993),(189,1135039063399112893),(190,4464440855001540378631),(192,20937876514618765358584167353857441833),(193,3489988632),(194,33854018585804027250221100),(196,314470926191642817660067397679),(199,61026586763311),(200,309521886191328365325746511916),(201,4612194978517433622553),(203,16711360566),(206,16980295801),(207,633901772789281682413721198625),(210,4612194969170645196841),(211,34155475169369097972744221),(212,524947026748403106550892535833),(213,9298239993615932465245),(215,983142),(216,1787959292192882713),(219,132503030849576),(220,132503634845841),(221,4686036006805034557527),(222,468430990793498671),(228,12281348136),(229,1013430326977044532),(230,4612190463370652401708),(231,572019281995685929),(235,1085484618385784856),(236,12684795956),(237,12282175540),(238,842263300809064500),(240,4464575976734726627335),(241,68723637968928),(242,40133852315653),(243,140203840405625),(244,90167269097557),(245,309519165997558267717840388125),(246,255033179546553311831286497284),(248,123709756711113),(249,139100906020916),(250,5608368711287790272536),(251,1823997984950714393),(252,16711606312),(254,38388006931717495716503634),(255,572025878998343733),(256,136349642825769),(257,16711360552),(259,1416262035383727805107924779632974452584947736),(260,136351656902697),(261,4649007395824112091212),(262,69826370838587),(263,38387195238940656766623769),(265,46732801024005),(266,572019281593229374),(267,14905541237433698803765),(268,483381),(272,38387859344250806005465113),(275,9298113876332685008950),(279,2576135918400793430707230954848280),(282,563012082338471968),(285,4612194978517433524249),(286,37478951172067865758367772),(287,8486511197329034125408),(288,1139529467276009524),(290,1139528367697231896),(291,68722496970784),(292,1144053407936053374),(293,572025878663061551),(294,9371900821843076718645),(295,824227458869207081),(305,1139528365683712054),(307,6752071343057685315625),(312,11953873010817193541636),(314,311992325771687482215172071449),(315,21104030036377219028752585192215216160),(316,11073388584),(317,131954818097257),(318,309521886191296826383117172780),(319,170158465310901383375032003868214583074841),(320,123709353992393),(321,391851654649405462),(323,3557171245),(324,4686022496006085206095),(325,1013428677710028948),(326,534855082268683806469490794558),(334,2535578531971291479010751478612009),(337,807168341448901064183173947460),(338,14295441480),(339,487786460479108347909240356937),(342,544997683157966889),(343,569519521424225367047592394886),(346,15053106167432971141196),(347,436900846203641888),(348,140203907424377),(349,824198867473211417),(350,990909029164490804),(351,27808467073957205939494936),(358,959366781020323864),(359,33854018585813373099032620),(360,3557007385),(361,16710434840),(362,38388006891179600975142974),(366,12839492374438441771036),(367,12913153249393488019533),(369,224306412503116),(370,123155504037921),(371,1013428127953821748),(372,9298113859840010592280),(376,1032312),(377,37782252659739283809697845),(379,688326097714452092432729432082),(382,3800452665382795665449),(383,138554572939460),(385,136903425769556),(386,4464472393944773500953),(387,1139528917520556189),(389,563012079385419817),(390,941314451910230057),(393,1824008432324231172),(394,33551454891329966674599942),(396,4169459613796068098093),(398,9372081013107238641757),(400,1080990367828877417),(401,139104395993245),(402,123155772538913),(403,77380661308244735986737297),(404,1148557008301678808),(406,866589160881824022731264958535),(408,38387859393793699971702821),(411,255034388472372927561449283588),(414,38388006967750691788636218),(415,633893310382394418246206496801),(416,69827377463343),(417,508963937396793361),(421,1144051203005923368),(422,16710533160),(423,3136270780844275187716),(425,123709689569425),(427,21104030014091880470053096371689832492),(428,11953909041263882600452),(429,119860794826897),(430,29140078272537),(431,1315080230934831108),(434,314474552452529779289507725340),(435,9187559482443424260169),(437,17531379964489209334792196),(447,983126),(448,4381532826993512873825977080553510),(449,563003285104205849),(450,37936842579973),(454,1819484489316114470),(455,2089062),(456,136903963353289),(458,117107988004892),(459,9335065929424986906676),(460,990910129816936500),(472,1144046810798473288),(475,139104394575912),(476,4612240023311276949550),(480,68723637919792),(481,572013783632502857),(483,563017030140936269),(484,77380661308244186030014624),(485,1139533865389334624),(487,1153060607123234868),(491,1315080231606091780),(495,436895896790343705),(497,51133398310982),(498,2089320948200522316165638569402393),(501,508963937866719277),(505,12839492374438441811996),(507,38388006891177951707627582),(508,138544975355957),(510,6174711827),(516,77380587521266241588805792),(518,1819516375891632160),(522,4685909896117984157740),(533,69826370822199),(547,7969952820925855989812),(550,116556286443604),(552,46733271146501),(554,1032246),(562,563012081533165641),(563,553996086185402441),(572,2576175538829759720132764454305838),(573,1139547610023633084),(584,549710667369640007405794680873),(588,807170154911494033511581073480),(589,4575296993365510701100),(590,1139537163924217958),(593,68010268680586249578455185),(596,62126433706001),(597,572025879736582199),(607,4685981958111545188425),(611,77380661380305078804144288),(616,68725651185693),(621,4686036006805437251688),(626,4058752127208774164559),(627,4169401060405856100425),(629,572017632728244265),(634,117106310848599),(651,4686036006805034360880),(654,47832917008403),(656,222105442885678),(665,563003284903239712),(670,628928550730809070446285496345),(675,14362312789),(676,224858516987950),(677,314466089750377500405987090461),(689,3557064723),(690,213856219611140),(691,216055242866692),(692,572025878663061566),(693,218254266122244),(695,213858904293420),(696,222652312633348),(697,3318039),(698,4685936895723972141081),(700,21762140573662811898560516),(704,1416262035383727805107924890331453293351739416),(705,563012079989465129),(706,77380144799408472895103136),(707,3350807),(709,3318043),(710,4685941425712012869679),(712,572013781216280623),(715,3219749),(716,3252517),(718,37783101318059662709833774),(721,3252519),(722,4648863265240792793127),(725,216057927548972),(727,217707194990636),(728,1139542655241158743),(729,222105241501740),(730,224854020571180),(734,8855396532612066312278),(736,216060075294796),(737,572025879400980509),(738,572010485097168925),(739,8389492795),(740,97926828689894800309157892),(741,123709286195287),(742,12282175528),(743,1013428677709635737),(744,9371959417022582866041),(745,436900846270390297),(746,123709421158521),(747,3252549),(749,3318085),(751,53332152868889),(753,3252551),(754,3318087),(756,222657145061452),(757,8301998720048258031644),(758,217709342736460),(759,4685909891720541560857),(760,59927410679853),(762,33853465129440271045066768),(764,3318097),(765,69827377405997),(767,314474553005990655443782287404),(768,4169432557562143907857),(769,3318109),(774,3318111),(775,2213848004917117108228),(777,1787969185918369801),(779,136903493492884),(780,563012079385387040),(781,2213848004917117394950),(786,10268082216),(787,38387564173826530413551648),(791,140202833862860),(794,4169459609948582707241),(796,4685981958661636407358),(799,66498779058369929702613062),(803,1139528367697264668),(813,6510272597),(814,16911884341),(827,572010483016982553),(850,563012078579982361),(855,38388006882170751916015677),(856,68723436609568),(859,3210062261837581516825),(860,1139529467276009619),(862,38387933104204405648506956),(863,247727118711201797),(864,38388006706505075197739033),(865,1480766946375792021628752140361746),(891,1139547059529613432),(912,69827377741886),(915,69825297276990),(916,4026982453),(917,4464440867097980248089),(920,572024230469492798),(922,51682885394454),(925,6174728277),(927,3557179421),(932,16980295892),(934,572025878998401077),(936,69823015346224),(937,69827176415287),(940,121510330744989),(941,3691421732),(942,1842020079102066713),(944,4686036006255144190012),(947,3320765255823988736044),(948,68727664525357),(952,15089679859869974413318),(954,4686036001855420047430),(962,69822142816288),(963,563017030140600349),(965,62126568054816),(966,1343597),(969,69827377725500),(970,69822679744544),(972,69822679760934),(973,572025878663045173),(977,572010484828921881),(978,4685936918815998140457),(981,3320792278522472734724),(986,572010484829143110),(987,34088551882790),(990,2039910),(991,69827377856604),(992,69822679785510),(996,8389361717),(1006,508960090515644448),(1010,8389058613),(1012,16711606324),(1013,436871705521209361),(1019,4132561606655657492524),(1023,68726724984885),(1024,572017632124248097),(1027,468430989786751023),(1032,8389492789),(1033,29140279623709),(1047,139103053717710),(1050,3800421132487614603289),(1051,222105442828317),(1056,68723033915421),(1058,508960090381426713),(1062,33854018585804027250196524),(1063,563017031214342189),(1065,16711360564),(1069,1819524076029780000),(1071,3837251556495415623705),(1085,1035937873579024425),(1086,140754468872380),(1088,572025879736934494),(1090,9372026932528314458153),(1091,463918595878494230),(1092,4058752127208035786790),(1094,4686017992406793510960),(1097,69827377872958),(1098,1135033560404377661),(1099,1135017067729715261),(1100,1080973869852729385),(1103,4169432588350818648072),(1105,69825498669118),(1106,1837530776884428881),(1107,62126433837088),(1108,3173083187703512612868),(1110,1157565307067269232),(1111,34088551653395),(1116,117108257234996),(1119,69822679752751),(1129,3837386676580274069545),(1132,468430992672219143),(1133,22542136057861),(1134,3837386691975651647561),(1137,69825297080375),(1142,572024229395554336),(1143,69827377455136),(1144,40134926139417),(1145,247720521641435143),(1149,572024229395554366),(1156,222105241526313),(1158,4648863265240792809516),(1163,68727664812061),(1164,1824027674583752780),(1165,1783495277937418316),(1173,549493036985049138),(1177,2089231806845254059076751080964100),(1179,68727664902197),(1180,436900845800652817),(1187,508963389319012425),(1188,572019281996005438),(1200,563003285842878496),(1202,9187564039927510933664),(1206,2140029502325107499012),(1207,129756667912356),(1208,1080990367828746281),(1209,1139547610023633044),(1210,53330475032593),(1211,69827377741879),(1213,572024230469492791),(1215,16980517028),(1216,40133852315665),(1218,572025878663061559),(1219,3691421725),(1222,1139528917520195737),(1224,34088887230489),(1225,1013427027636887700),(1227,572025879736934462),(1229,69822679760918),(1230,69822679785494),(1231,572004985123282969),(1233,508967238012370985),(1234,69827176546359),(1235,8522967772538641825847),(1247,468412297619251205),(1248,3557138464),(1251,727940178971584252433408524294),(1253,13429720619805472890917),(1254,123709689569481),(1255,1080990362527146057),(1262,118211795820692),(1263,1639378441399410732),(1268,572025879535558743),(1274,139104395993308),(1278,62126098341920),(1286,1013428677709635732),(1290,3837386660635610390535),(1294,463918595274121235),(1295,33539064520742),(1296,4058752127208774099017),(1302,4649011904371877331020),(1308,139652338819167),(1311,307043285955930541509908742220),(1315,4027015221),(1319,30829305680793252013326340),(1323,963887429252202568),(1329,16711139430),(1331,1819487238497837088),(1332,3837359664329499680836),(1333,1139543211977023664),(1335,29017651170518961356374044),(1339,13503521126143398363185),(1343,3763527634444456624153),(1346,572013781216305193),(1352,3837138962656239230993),(1355,51682885427219),(1357,77379554490085665703985309),(1358,572008833883758630),(1360,4685941425714160394281),(1361,224854221955118),(1362,4685936917166730846270),(1363,53330475089945),(1364,4685941425713019543593),(1365,572024230469156911),(1369,463904850170945558),(1370,3837251556495415607321),(1371,69827377856572),(1372,572025879736934455),(1374,13154230309),(1377,572024229798355023),(1383,8523726907),(1384,8389091381),(1387,62126568210473),(1388,68726725271643),(1397,1819524076835577909),(1398,30829748429675369062522886),(1400,4612235519711716900941),(1402,222109872152620),(1403,572019281995743291),(1407,554003234286264358),(1415,53331213230105),(1422,572025877991931983),(1424,47834460512309),(1429,563000536124137532),(1431,1315105520574857220),(1432,508966138500743209),(1438,463901001544704022),(1440,22541666271249),(1441,1153060607928680605),(1458,16711139382),(1461,2039934),(1466,572010484829167641),(1470,69827176570927),(1482,69825095983126),(1485,1139531116745236676),(1490,1153060609002840277),(1491,3800421130838347161625),(1492,436891499951816733),(1493,4685981958111276752969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x65c0df80a51679 0x1a7c34b87bd0cb2 0x18403486990016 0xcc17240138d26) (w 0x1d6430b80910c32 0x1741d782850722 0x20434f800b0026 0x2daa005c69d00b6)) (q (w 0x16c34f87bd1572 0x1a40fc86c88027 0x7e4366401f8d3e 0x10941b2402389fe) (w 0x10dc0678bab084e 0xcc27e834a8067 0xddc116801f0046 0x1a7c00580130102))) (q (q (w 0x7e4362401f80b6 0x4e34f8013003e 0x2eac20c830d0895 0x12a404686a30962) (w 0x191200fc407045a 0x12a400f854f064e 0x13fc4b883ab080e 0xdfc0d78693045a)) (q (w 0x4c005808100b6 0xeac50640138d3e 0x1a7c00986590116 0x1a7c1c880810016) (w 0x1a74040800b080e 0x74427b84be8017 0xf541f3822d05e6 0x4e28982890f92)))) (q (q (q (w 0x1a5200fc1970cb1 0x2c1bf81af0026 0x1a7434f8b6b00b6 0x13f44cf86a28017) (w 0x140c348869f06fe 0x95455240138d3e 0x1a4403486970842 0x1a7c009865903f6)) (q (w 0x13f434f87bd0d46 0x80c0eb40238d3e 0x8c34f800b0026 0x29c34f40338d2a) (w 0x13fc0ab86da80a7 0x1a400986970d3e 0x8c3d283b080b7 0x2c01980690d2e))) (q (q (w 0xb3202dc02300b6 0xcc029806183f6 0x4c34f802300b6 0x13fc0a0870c80a7) (w 0x2a141d8405b8d3e 0x20628f800b00b6 0x184005801303ad 0x8c34f80530102)) (q (w 0x1a7c27e80330026 0x4c16940238d2a 0x15645d240338d3e 0x1a6434f800b0d42) (w 0x147c0a6805a8017 0x4c281865e80a7 0x2c02981970d3e 0x13f401180330d3e))))) (q (q (q (q (w 0x1a5c59086950d3e 0x4c34f801f00d2 0x6fc0c781888017 0x7e0b98aec8027) (w 0x14fa011c1690631 0xa8a019c4b70846 0x189c21185e505ea 0x211405d87dd10b6)) (q (w 0x30434e80f30676 0x189a029c6a30016 0x21143ee813705f2 0x1a74079800b0962) (w 0x196434c80530d46 0x79c28380a880a7 0x16e02986a10016 0x16c029819300ad))) (q (q (w 0x127438540538d3a 0xc05681e480b7 0x14e029869880c3 0x20626883d904fd) (w 0x139a029c0530cb1 0x142c34b408b87a2 0xd7c30940918d36 0x11c10685af0b32)) (q (w 0x27625880bd00f6 0xcbc19a86bd1291 0x12240a5825716fa 0x1ec011809c814b) (w 0x2c2448437014a 0x11c307407b8962 0x75204ec0bd007e 0x8c00582870662)))) (q (q (q (w 0x24403d8052814f 0x291c4b681d480f7 0x18e428c832c8177 0x3062588255134a) (w 0xbe238802f08e5 0x13bc0e882610e61 0x1834060802f09ee 0x122456788010b66)) (q (w 0x2c21b80a50962 0x12c40058489014e 0x1a8c03d809100a6 0xa64093847680f7) (w 0x29e25880a68183 0x268c44683351395 0x18a40568563035a 0x8342d985b50ae6))) (q (q (w 0x14405c80a70c36 0x122425880c10aea 0x1a8c0058437014a 0x1ee03d809100a6) (w 0xf040d084cf005d 0x1ea037c4f700de 0x50c350405780ae 0x1744007871880f7)) (q (w 0x10435140a58716 0x10602b82b30016 0x15c02084f503cd 0xe3c02040a78016) (w 0x13dc4a38a6e8083 0x1f240e8849507c6 0xa5424480051022 0x202060c22d0016)))))) (q (q (q (q (q (w 0x1442084f7128e 0x30400582950912 0x29c02b8053086e 0x10632c869d0082) (w 0x13cc27b8b7d005d 0x46437140538962 0x1a5a02bc00b0dca 0x141c36940818106)) (q (w 0x1ec04840a78d92 0x17ec3fb407b8016 0x144c49b82f90682 0x1a62060c22d0f26) (w 0x94406040c3812a 0x1ec02084cb0e9a 0x1bc4283870481bb 0x141406e86a2822f))) (q (q (w 0xb7c40040dd8d36 0xb1c149846f068e 0x6c430983850596 0x16bc49985f90c1a) (w 0x5b410f85210136 0x1d6c39487c1115e 0x120c0df858d04aa 0x2a9a08cc00b009a)) (q (w 0xdaa093c15f04ae 0x274454821f0386 0xfc4e080b70232 0x49c07980bd008e) (w 0x236204ec00b0906 0x2e40568001165e 0x166400584830c26 0x49c001835e824f)))) (q (q (q (w 0x16cc2d785730b32 0x1841eb412781ba 0x181c30885970b0e 0x2bfc46e84290256) (w 0x150427984ef0a32 0x120c25e82570a8a 0x104265809d0232 0x464093800b01ba)) (q (w 0x37410c80410996 0x19cc0aa86a080c3 0xf344fa86a08233 0x1a6408c869506f6) (w 0x1a5c0e884f90082 0x27416880610452 0x18602084cb01ba 0x132c0308ad10181))) (q (q (w 0x1b42030c0810082 0x334350409d84c6 0x176c01f85c88183 0xfe2ca859b0aca) (w 0x11d4443802b01e9 0x74c27b84f91442 0x2c14a84830216 0x7940b681ec8057)) (q (w 0x2874051875b0e52 0x3d423a410b95a2 0x74c11b84f71442 0x11c163801703aa) (w 0x2b4414a84830002 0x17c43ff40478016 0xfc01580f5846e 0xa54568810b008e))))) (q (q (q (q (w 0x2c50e8483000a 0x2c24180050182 0x2ad2015c0dd00c2 0x10a201fc105050e) (w 0x11bc40085410a32 0x984132860d10be 0xa64149861b0a42 0x144090803f11e2)) (q (w 0x11e587800b0906 0x186c0e884f711b1 0xd1c16e83fc80c3 0x7844df856b0b92) (w 0x16bc2ed85f90c06 0x13410c852104ca 0xc1439582ef05a2 0x18458788f1008e))) (q (q (w 0x14405c803f0242 0x184116800b0906 0xfc02880b90242 0x132c040800b0906) (w 0xfe01580dd0082 0xb8c2fa80ef0eb9 0xf9426583c30842 0xc14097801905de)) (q (w 0x11e00582950906 0x2944568a9b0dd9 0x1f2434c8067019a 0x10f451683e305a2) (w 0xcac00288f101c2 0x6417783e50832 0xa542418305025e 0xfc265800b008e)))) (q (q (q (w 0x6602080dd0056 0x171448c82b70bd1 0x6432c402b9752 0xae076802a8033) (w 0xfe11481130ea1 0xccc1f08b2b0589 0x66c0de82688083 0x1edc0b98a4e808f)) (q (w 0x70411281d0809b 0x95400f87c080a3 0x1b7401886e8803f 0x19e183867280c3) (w 0x3cc05b81670179 0x142c34d40a58d2a 0x37619186dc8183 0x6416880670d25))) (q (q (w 0x1ec04d838b014a 0x2a400540678032 0x1b5c04386d48137 0x19c04d8748814b) (w 0x26e022824880cf 0x19c082c5110401 0xd3c1eb40678016 0xc4c03983588217)) (q (w 0x16542cd85650bb6 0xbdc05a40738216 0x2bd401085730076 0x13cc27b81c300a6) (w 0x1cfc028881304d6 0x8ac072898706ba 0x146449587528077 0x11ac1a482fb05c6))))))) (q (q (q (q (q (q (w 0x1463e081bf0976 0x53c2a284ef09c9 0x1afa029c255134a 0x12c424d805101de) (w 0xe1400a83f300a6 0x2a8c2b885f90c06 0x22bc0b982190a42 0xfc3ad87290b1a)) (q (w 0x561c581bf04aa 0xbc4e384bb053d 0x4056801109ee 0x16cc2f285730006) (w 0x610c85ab0b42 0xa446c802708e9 0x13dc0e185710007 0x15bc2ca800107ae))) (q (q (w 0x2e2000c2190b66 0x42400188a90af2 0x7440ea84f70386 0x44e0822901de) (w 0xe2c01d80150003 0xe00c807b00ce 0x126421485e30c11 0x13bc28c84710622)) (q (w 0x12f412b85410a8a 0xdbc21487268023 0x5c25d860d06fa 0x1d6c19b80530b66) (w 0x8640088255007e 0x440018001002b 0x1ec00c80670716 0x1941d4806c8007)))) (q (q (q (w 0x1b8c33f83a90d72 0x2c1e586d70076 0x200bc00b019a 0x5c00680150022) (w 0x19c00580030796 0x1b92000c01900f6 0x6dc5a14003847e 0x1b5433e801194d6)) (q (w 0x1842ab82d102ea 0x6403384630006 0x1ec005800108fa 0x84c01280728007) (w 0x19ea00ac0b7017a 0x5c4204401781ba 0xe8c34e855706c2 0x540708699002e))) (q (q (w 0x64033800305a2 0x1ec005800108fa 0x17ac2ab80108007 0x3c09d85b1014a) (w 0x11f400183cb0d2e 0x1ec033800b0002 0xc434a40018032 0x4603a86d68007)) (q (w 0x2c28882010001 0x1c1401886ee8003 0x18ba00ac5070dc2 0x15344e684490502) (w 0x2c41d486fb0652 0x26c1e58011001e 0x202008c00b002a 0x40088015810e))))) (q (q (q (q (w 0x6350801900ce 0x228c19e83570f7d 0x2008c8930e42 0x141c3704017812a) (w 0x141c33f40258dae 0x5c04040278d16 0xa602286ee802f 0x400b81930201)) (q (w 0xbe4ee8696802f 0x1a7201dc3e10569 0xc34b405181d2 0xe4c05082a08007) (w 0xb842128373172a 0xfc422880ba80cb 0x12542f2860300ca 0x2adc575884f0276))) (q (q (w 0x8b428983410f26 0x3400e802880cf 0x19c34c86930016 0x2c23e81ba803b) (w 0x3d403781d080cf 0x11f411688110432 0x1f9400e80670016 0x181403283f0803b)) (q (w 0x86407a85b50bce 0x2adc17c8341001a 0xb44005822d0f26 0x29fc22a40658186) (w 0x1c1415c86fe80cf 0x194033406d8db2 0x19600c8001002e 0x5ac10c80f50fed)))) (q (q (q (w 0x8b43c98ab705f2 0x1440144067803a 0x19c036800b001a 0x2c00c801d00ca) (w 0x1a4a00ec001002e 0xc434b40038006 0x3d41a080ba8053 0x74001822d08a2)) (q (w 0x5c34c80010032 0xe02286a28003 0x401281170052 0x2c00c8017003a) (w 0x5e07a81cc8003 0x2a00cc5cb0015 0x632c8001020a 0x21c002836d03f9))) (q (q (w 0xa604381f4803b 0x19634885cd0001 0x2c00786a10fca 0x3434a809100cf) (w 0x1b600580910d32 0x28e2033c0670101 0x7c0c585450a16 0xfc3cc81d1043e)) (q (w 0x14e40df846300da 0x19e033806504aa 0x2c02289850499 0x19c231806d0d2e) (w 0x132039c14500df 0x147424480fd01e2 0x2c03685b10842 0x4c3b3404d84aa)))))) (q (q (q (q (q (w 0xcec10a804b07b6 0x15c37a82bf0912 0x1e640b988a3009a 0x92412a803f133a) (w 0x1cc03786a1014a 0x6fc02280010166 0x19c231806d086e 0x11412640138016)) (q (w 0x25a025c1ff0016 0x56c00f81990316 0x1d6c15f81030432 0x1e644d3811b0dc6) (w 0x1a841248255007e 0x2cc009806b0096 0x114231806d0002 0x142c00581bf00ce))) (q (q (w 0x1bbc12483f88027 0x1b1a00fc00b008a 0x4c00085cd0f36 0x7c231806d00ce) (w 0x58c231806d00ce 0x1972009c50b00ce 0x7e34b800b001e 0xfe00987e50e15)) (q (w 0x31a00fc01f00c9 0x2b0c2ff86af0b16 0x2a5c39488e3042e 0x150c4f4803f00b2) (w 0x1a8a01fc4210a26 0x2c009801f006a 0x12e0ff86cc806b 0x12c00e803f0d8d)))) (q (q (q (w 0x4c2108787078e 0x144c28f800b003e 0x172c34c401d806a 0x76005801f003a) (w 0x95421081331539 0xfc00c83ca807f 0x1a8402d809d0016 0x7c0058013003a)) (q (w 0x1a5c00085cd006a 0x4b200ec0830033 0x6fc00080b30b22 0x1a6c00c838b04aa) (w 0x173400e86910026 0x144409f40138002 0x143c00cc0130016 0x7e06d8012803b))) (q (q (w 0x2c01ac4f50d2d 0x1dc401d403f803a 0x1cd43da8b1d005a 0xcf414e84f90386) (w 0x2adc1e3825107a2 0x15a44f484210f26 0x4059824b0a26 0x1a5a016c22d0026)) (q (w 0xa94000401d803a 0x11c02080168097 0x4c00e822d052a 0x1361c786a2808f) (w 0xfc016804b008e 0x7400c81df0d32 0xcec10c8180808f 0x640ef802d0096))))) (q (q (q (q (w 0x7434c80470616 0x173a016c03f0026 0x19cc000802d075a 0x16141e482ea808f) (w 0x5a02bc551098e 0x8e43c9834107da 0x145c12881ea802f 0x8e42e187930682)) (q (w 0x16600981ad0b06 0x11c01f80170d45 0x11c00f8644802f 0x4016801701fe) (w 0x134401f40178d3a 0x5f42b5401f808e 0x70c19781870bda 0x86439f8181121a))) (q (q (w 0xf641f680d3020e 0x6b44538059003e 0x12c00c81df0b06 0xfc11c80170616) (w 0x1a540058013008e 0x16005801d000a 0x400bc48f0549 0x600280130016)) (q (w 0x1600e865b0d2a 0x1434c85cb0039 0x1894000c00b0002 0x9540928380800b) (w 0x4e33c86830017 0x171401588370a95 0xa9422283330f0a 0x26341d0801301da)))) (q (q (q (w 0xe644178309079a 0x141c35180010d42 0x1bf2009c50b000a 0x4c36587050016) (w 0x141c1cb83a10a16 0x76c00086a1000a 0x442940138002 0x4e00980688033)) (q (w 0x15fc0d1808f0acd 0x71403880ab0b02 0x12f43cc81ef0532 0x13ac25d81251552) (w 0xd200ec255091e 0x6434f40138026 0xae00087e8803f 0x8f2009c013003d))) (q (q (w 0x35433b822115ee 0x1b0a016c00104aa 0x1e5445f80b7115e 0xd612a80e504d6) (w 0xe7c155805f05ad 0x6e00082850036 0xa3201fc001076d 0x12c412a80d90132)) (q (w 0xc945d481a6808f 0x85445183cf0cae 0x19ac28886670abe 0x1994283867104aa) (w 0x19a2025c001001e 0x12c1ce80470a16 0x3c33285070ce2 0x198401f81510cd6)))))))) (q (q (q (q (q (q (q (w 0x1a8400786650036 0x72432f404b8026 0x12e00080130096 0x1a1202cc01b0d25) (w 0x2440383cf005a 0x3cc1108aa70abe 0x412a8511086e 0x157c1e786808013)) (q (w 0xb9c339402d8002 0x144401a8009005a 0x273a004c0010a0e 0x24040402d8a16) (w 0x1a8401f802d001e 0x722004c04b00b2 0x24348800f8002 0x1962004c6a10152))) (q (q (w 0x344104402d8026 0x400980090a22 0xd600082ba8013 0x12d40a48abd09b1) (w 0xd32025c90d030e 0x16e34f80598002 0x2434f405f8012 0x902032c5010013)) (q (w 0x76423d40678002 0x1b12034c00112e6 0x21f2035c6d90f46 0x13b2036c00103e6) (w 0x110c324832b0372 0x1b32037c8351272 0x1be210806f0d6e 0x1bc37e88350d95)))) (q (q (q (w 0x1fa4192806b00da 0x12840038553079e 0x1ae000806909fe 0x19c19585d30cf1) (w 0x1b141d78285088e 0x83c21087e90002 0x1fac32740678002 0x2e6c366835b0146)) (q (w 0xebc14284470fd2 0x427f80670db6 0x494300864c80cf 0x1fa45cd86cb06b6) (w 0x12041d78285088e 0x19c37f86d90dfa 0x19e000806909fe 0x1ac03383670d31))) (q (q (w 0x1a5c016801300be 0x1a84004806900ca 0x1fa429e870c8027 0x1c02c84fd0dc2) (w 0x2a4202fc00109fe 0x1c4c44286550902 0x111c5cd84fd06b6 0x1a4c00083af050a)) (q (w 0x298c02c805f024a 0x20d41a6405f96ca 0x1fa434840678002 0xb4009805f00ce) (w 0x2403286970d42 0x2427f869b0002 0x4e00081828013 0xa140f883a901c5))))) (q (q (q (q (w 0x142c157402d8002 0x3e406280af09c6 0x25d420c84af0926 0x245c39088930f7e) (w 0x44402e88b90a26 0x400483a10112 0xcf4383405f84aa 0x1074111850b0922)) (q (w 0x224c3df87930832 0xe8404482550e42 0x1c22032c0010012 0x194387897b0a16) (w 0x1a5c004851300be 0x14e421b855d0026 0x225202fc0090a3e 0x106424886fd05ce))) (q (q (w 0x95428f87210f26 0xf34285869f0002 0x400483a10732 0x17e02f80130d2e) (w 0x522032c9850011 0x614426811d02de 0x1d843b4821d0446 0x95428988931542)) (q (w 0x132c00b80678002 0xa2c0e582eb0612 0x400483ad1172 0x88c2ce84dc802f) (w 0x6b41368751067e 0x19c20c84250972 0x156c44c87211126 0x17429c851f002e)))) (q (q (q (w 0xa2c0e582eb0612 0x19434c83ad1172 0x1a7c00082550012 0x5e32c801300be) (w 0x147c22d817b08b9 0x17600082790012 0x17e29582530771 0x18cc2e085490081)) (q (w 0x234c12984c10c56 0xa54444841f0836 0x134247812505fa 0x10626580090102) (w 0x17a4024814701ad 0x126534889f0bda 0x56414883cd0c7d 0x125402489bf0f56))) (q (q (w 0xcec04581a51662 0x22e41bb869d035a 0x204152848f0082 0x40048017000a) (w 0x58402b86a28083 0x1341a883ad009e 0x22e41d6828b05d6 0x14a2024c0010396)) (q (w 0xf341198ad700be 0xd4c251844b0ce6 0x1a741a181610c8a 0xbac18486a3086a) (w 0x72c45c83ad0516 0xa940248009091e 0x5c00280410d32 0x5e32c869f0002)))))) (q (q (q (q (q (w 0x1da404281e30041 0x144c12a8aa701e6 0x1bd400d86dc8043 0xcc23c404181d2) (w 0xce28986d909b6 0xcc4b7849309b5 0x12c4440825904b6 0x413c8009132e)) (q (w 0x6c11086d88067 0x10413c803314ae 0x6c13d40338002 0x132c13c803314ae) (w 0x6e04080010082 0x2b0c00b80210011 0x8634c80090a26 0xce0108221002d))) (q (q (w 0x84019850b0df9 0xcc11086f08067 0x2a9a010c0170042 0x3cc3b488fb04ee) (w 0x202019c51304aa 0x2ae411040218042 0x5c01086990012 0xf4415382bc8083)) (q (w 0x21143ee8533079a 0xe0c013848901e6 0x10408b80010676 0x2400b801b0042) (w 0x6e34c80170bbe 0x95433d88971321 0x1c36b802505ce 0x8600080090a3e)))) (q (q (q (w 0xddc01080610de9 0x417386968043 0x124c56c83f68083 0xe6c147845b0eea) (w 0x264020867f073a 0x25dc3b4841900ee 0x10dc13c851304aa 0x10600080090042)) (q (w 0x1d8410e8395023d 0x20412a82790082 0x2132020c0010012 0x124c0b285c702fe) (w 0x24c0ee845b021e 0x12600082790012 0x12433f850b00f9 0x1da418b80410906))) (q (q (w 0x144c12a8977134a 0x2401082b30102 0x264412a80808043 0x1a7400480210466) (w 0x1b72010c0170036 0xc52020c0e9005a 0x1da40f781c5052e 0x9544d2899b0506)) (q (w 0x12605185130196 0x124026848304e9 0x8421b80090082 0x2b62010c01b002e) (w 0x12dc30884290f1a 0x25dc4d28aab0a92 0x9e428982550956 0x1032020c0010012))))) (q (q (q (q (w 0x104040404983ee 0x17406f4041886e 0x9e4004851f08b6 0x101c04680010126) (w 0x1a4c05189810ce6 0x10602084cb005a 0x10411980e50091 0x84004802d0d26)) (q (w 0x6e34f80170036 0x19ec36c82e70dad 0x77c10440218002 0x5e00b80b30036) (w 0x277401880930d01 0x76a00dc0010042 0x1a4432c802d8002 0x5c3484031802e))) (q (q (w 0x404989928083 0x1362de86dc8093 0x220412782350829 0x1bc4379813d132e) (w 0x1434004804913ba 0x2462027c0010126 0x22041278af515e2 0x1b6c01089970962)) (q (w 0x14340048513009e 0xbc0124021819e 0x2cc074804d0042 0x860008093001e) (w 0x1040108035001d 0x19fa010c031002e 0x143c37a401b8036 0x220411a8918805f)))) (q (q (q (w 0x9c341801b15ea 0x6b4352824f04ce 0x14340048037005e 0xd400780e90002) (w 0xc4020800f0042 0x3a411d869c8037 0x104007801b0012 0x6ec34e40218062)) (q (w 0x12437f40278d36 0x16940a4402f8dba 0x874111811f0206 0xbc0d688a704ce) (w 0x91c01080e9004e 0x104007850d006e 0x24c004801b002e 0xa1402540218002))) (q (q (w 0x19ec34182230376 0x6b435288a704ce 0x143401b824700a2 0x840008009001e) (w 0xc400d80170082 0xc4020800f006a 0x21ec0038706802f 0x3c00b848b090a)) (q (w 0x5e34f80410a1a 0x5c00088530cb1 0x1a5c28080168037 0x41a680168043) (w 0xbe0518ab2804f 0x6c00388350d25 0x13fc34d8021004e 0x15241374007802e))))))) (q (q (q (q (q (q (w 0x152445240318076 0x1674018852b088a 0xbfc223403184a6 0x4004851f050a) (w 0x6c41a80070d26 0xc201ac0270042 0xa6c358878b12c2 0x1b645d381ad01e6)) (q (w 0xd41d583af0dba 0x9c00b8009106a 0x1a6c00380210036 0x1e348801709fe) (w 0x400387e9002d 0x260f487be800f 0x19c44bf86a105d2 0x18943368663008a))) (q (q (w 0x5e0008279000e 0x12c43988467147d 0x6aa00dc33b042a 0x147c3c982270956) (w 0xe9c005869a8043 0x1a44013c50b0102 0x2ac2c385e68063 0x11a40e388d9053e)) (q (w 0x2aa43cc81ef0976 0x95409284eb003a 0x142c265887b0d36 0x1a7c01886910102) (w 0xc632c86970026 0x1a5c00980270cb1 0x6ac0c886dc804f 0x1da411180110dd2)))) (q (q (q (w 0x954289802111f6 0x4600388990d42 0x3dc23283170415 0x1c4c01281ad0c6a) (w 0x11435080110dde 0x1c34a4011800e 0x1a7400d80c08043 0x6e12a88a30d26)) (q (w 0xfac0cf83cd045d 0x6a012c33b1662 0x4401088990a3e 0x6e0098031004e) (w 0x2b5c10a802504d9 0x6c0404025835a 0x1bd412a80248037 0x6c04d80a50dc6))) (q (q (w 0x9c44c80110a3e 0x1c022855f0026 0x1a7c34884370062 0x6e4d381768023) (w 0x6a012c2551542 0x1a8412a8025090a 0x89c39d401b930a 0x1c00d86c704c6)) (q (w 0x196c377401b8716 0x1c02280170036 0x122c01240178022 0x6e4c286a10b62) (w 0x9636382ad0d9d 0x6c37782ad0e25 0x4400b8005004a 0xa200bc007008a))))) (q (q (q (q (w 0x5c32f8671130a 0x1a7c0088007008a 0x48c01c80bc8023 0xcc11e8a1f0236) (w 0x66445f816907be 0x3cc12a879504d6 0x5e00080210996 0xfc38c831d0191)) (q (w 0x1c0228021002e 0xfc113401781e6 0x108c0bc401b800e 0x6c012c441088a) (w 0x1c00b86c7014e 0x1bba00bc01101e6 0xc7200dc0450f46 0x6c02a873b0bde))) (q (q (w 0x2dd4369401b808a 0x6e022801b0d8e 0x10ac09288ed14ed 0x9ac484838d0422) (w 0x18c407982550f2a 0x236c03c8081004f 0x5c26580f311e6 0x1a4400880070036)) (q (w 0x10c25881b2802f 0x15ac2dd80bd0262 0x287c48d89190b46 0xf6c11e88e30856) (w 0x94000816907ba 0x22bc1ef88bf013e 0x9543ca80b704d6 0x96010808101e6)))) (q (q (q (w 0x3cc3ca81ad004d 0xc3c0a984c2804f 0x51c01183eb02da 0x27f424581ad154e) (w 0x18c453380270e26 0x9447988db00f2 0x1a440798007008a 0x1c008801b002e)) (q (w 0xe00380028023 0x214c008c0110d3d 0x1a5a00bc6590002 0x4400b85010bbe) (w 0x403f40118d22 0x6e000810c802f 0x9e2011c0010229 0x406840258002))) (q (q (w 0x60008036804f 0x1a8401f80050cd5 0xa60058700800b 0x65400b802302c9) (w 0x29ac075806300da 0x14041d380290aae 0x1c0400e86d8802f 0xe94005869e8047)) (q (w 0x1a5c28080170046 0x1a840088021010e 0x743304017800a 0x1404336800b0746) (w 0x1c00b8667048a 0x8404386a10022 0x643874017800a 0x19ac37a83a50016)))))) (q (q (q (q (q (w 0x4400280170dfe 0x82002c021010e 0x1a62002c005002a 0x2c04140158022) (w 0x2e00c869f074a 0x12ec3cc8769040d 0x144c12a84eb097a 0x494022800d0ba2)) (q (w 0x540058007003e 0x196401080050026 0x88c11882ce800b 0x2e3b087211126) (w 0x3434b80050181 0x4e00f80150042 0x19b4006850b0cc9 0x84009866909fe))) (q (q (w 0xfda002c015000a 0x4e1f383d504aa 0x5e003803f0dd9 0x66012897f0d41) (w 0x1c34a82d50011 0x64004c2550022 0x66041838b004a 0x6405985010411)) (q (w 0x68c3604019800a 0x217a00ec25504da 0x7e289852904ca 0x3410480250011) (w 0x17440ce86a10d2a 0x2cc0038511008a 0x2600c8005002a 0x29ac12a819904d9)))) (q (q (q (w 0x113441a86d50606 0x1bdc02a80e5002e 0x1a8419186970c8e 0x2402d400d800e) (w 0x113401786e2802f 0x2434f402384aa 0x9540178696804b 0x106404689648053)) (q (w 0x2fc5a089770d06 0x13fc01486f30146 0x340038023004a 0x1400a80190012) (w 0x6a43714023802e 0x4c00f801c804b 0x49400886d7090e 0xbc0038005004a))) (q (q (w 0x13fc34d8255000a 0x3400b80230d3e 0x1400a80190012 0x1752002c00905e2) (w 0x1434e4009800e 0x277c1bc40058d22 0xcd4139862109ae 0xa4c09487670ade)) (q (w 0x18e409c84f10a32 0x10ac12a80e70e62 0x11f4023400d8962 0x1400a83a30d36) (w 0x34029401180b6 0x4e407386950252 0x12c400382551572 0x132c190838b000a))))) (q (q (q (w 0x16c34d8011000a 0x73c34d400d8a16 0x36285800d000a 0x2600680090029) (w 0x4e02c80118d3e 0x1e00381cf0899 0x144c4bd87bd0021 0x1400980070a8e)) (q (w 0xc002c00d0012 0x1435140078d3e 0x16348800709fa 0xb40024007801e) (w 0x9c00240098cb2 0xdc41f38270801b 0x1c2b8831311e2 0xf412f800a801f))) (q (q (w 0x175c2d9800f142a 0x236c2d785990036 0x23bc123851304fa 0x401080090f0a) (w 0x143407d8007000a 0x3a005c005000e 0x2c0d6848b007a 0x16cc2cc85d70036)) (w 0x23bc3c288db0b5e 0x840008009048e 0x340018007000a 0x2802b0d3e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1436 92),Z2362,Z3746⟩,⟨Z489,Z1749,Z2654,Z3952⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1936 101),(R u123 (R u121 Z3028 121) 123),Z4138⟩,⟨(R u21 Z1130 21),(R (R Z2164 u105 105) u122 122),Z3425,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1503 32),Z2388,Z3810⟩,⟨Z521,(R Z1788 u33 33),(R u114 Z2790 114),(R (R Z3979 u15 15) u79 79)⟩,⟨Z943,(R u101 Z1987 101),Z3168,Z943⟩,⟨(R u32 Z1191 32),Z2253,Z3500,(R u32 Z1191 32)⟩⟩,⟨⟨Z151,Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3895⟩,⟨(R u92 Z601 92),Z1831,(R Z2830 u53 53),Z4048⟩,⟨Z990,Z2031,(R (R (R Z3233 u59 59) u64 64) u191 191),Z990⟩,⟨(R u57 Z1242 57),(R u37 Z2281 37),Z3560,(R u57 Z1242 57)⟩⟩,⟨⟨Z179,(R u32 Z1609 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3928⟩,⟨Z777,(R u37 Z1879 37),Z2901,Z4113⟩,⟨(R u21 Z1050 21),Z2054,(R Z3316 u96 96),(R u21 Z1050 21)⟩,⟨Z1352,Z2343,Z3644,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u92 Z1445 92) u96 96),Z2369,Z3753⟩,⟨Z497,(R u114 Z1754 114),Z2664,Z3959⟩,⟨Z900,Z1958,(R u123 (R u121 Z3038 121) 123),Z4151⟩,⟨(R u21 Z1141 21),(R Z2169 u122 122),Z3441,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1511 32),(R Z2404 u15 15),Z3817⟩,⟨(R Z533 u15 15),Z1798,(R u114 Z2796 114),Z4024⟩,⟨Z954,Z2009,(R (R (R Z3181 u58 58) u64 64) u190 190),Z954⟩,⟨(R u32 Z1197 32),Z2260,Z3506,(R u32 Z1197 32)⟩⟩,⟨⟨Z157,Z1546,Z2482,Z3902⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1843 u44 44) u164 164),Z2841,Z4055⟩,⟨(R (R Z1011 u28 28) u148 148),Z2036,Z3291,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),(R u101 Z2304 101),Z3608,(R Z1256 u17 17)⟩⟩,⟨⟨Z186,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2606,Z3933⟩,⟨(R u32 Z791 32),(R u101 Z1895 101),Z2909,Z4120⟩,⟨(R u21 Z1078 21),Z2060,Z3320,(R u21 Z1078 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2347,Z3661,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1456 21),Z2374,Z3757⟩,⟨Z503,Z1770,(R Z2670 u50 50),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u114 Z924 114),(R u37 Z1969 37),Z3052,Z4163⟩,⟨(R Z1154 u151 151),Z2188,Z3473,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1515 32),Z2411,Z3824⟩,⟨Z547,(R Z1817 u97 97),Z2811,Z4032⟩,⟨(R Z959 u17 17),Z2019,(R (R Z3206 u122 122) u125 125),(R Z959 u17 17)⟩,⟨(R u32 Z1202 32),Z2264,Z3522,(R u32 Z1202 32)⟩⟩,⟨⟨Z161,(R u32 Z1557 32),Z2486,Z3914⟩,⟨Z681,(R Z1865 u116 116),Z2869,Z4063⟩,⟨(R u92 Z1023 92),Z2045,Z3298,(R u92 Z1023 92)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2332,Z3613,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),Z1712,(R (R Z2615 u59 59) u179 179),Z3939⟩,⟨Z795,(R u37 Z1907 37),(R u57 Z2924 57),Z4124⟩,⟨(R u21 Z1084 21),(R u57 Z2074 57),Z3325,(R u21 Z1084 21)⟩,⟨(R u92 Z1422 92),Z2351,Z3668,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u85 Z1475 85),Z2382,Z3773⟩,⟨Z512,Z1775,Z2769,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z930 u81 81),(R u37 Z1974 37),(R u57 Z3117 57),Z4167⟩,⟨Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491,Z1182⟩⟩,⟨⟨Z141,Z1519,Z2437,Z3866⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1822,Z2815,Z4039⟩,⟨Z972,Z2026,Z3211,Z972⟩,⟨Z1218,Z2272,Z3546,Z1218⟩⟩,⟨⟨Z173,Z1566,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R (R Z3919 u15 15) u79 79)⟩,⟨Z698,(R Z1869 u116 116),(R (R Z2881 u64 64) u184 184),Z4105⟩,⟨(R u92 Z1032 92),Z2049,Z3307,(R u92 Z1032 92)⟩,⟨(R u92 Z1326 92),Z2339,Z3637,(R u92 Z1326 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1730,(R u123 Z2640 123),Z3945⟩,⟨Z814,(R u37 Z1913 37),(R u57 Z2928 57),Z4131⟩,⟨(R u85 Z1109 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351,(R u85 Z1109 85)⟩,⟨(R u92 Z1429 92),Z2355,Z3694,(R u92 Z1429 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u92 Z1440 92),Z2366,Z3747⟩,⟨Z492,(R u114 Z1750 114),Z2655,Z3954⟩,⟨Z883,(R u101 Z1937 101),(R u123 (R u121 Z3029 121) 123),Z4139⟩,⟨(R u21 Z1131 21),(R (R Z2166 u105 105) u122 122),Z3427,(R u21 Z1131 21)⟩⟩,⟨⟨Z88,(R u32 Z1504 32),Z2390,Z3811⟩,⟨Z522,(R Z1791 u33 33),(R u114 Z2791 114),(R (R Z3980 u15 15) u79 79)⟩,⟨Z944,(R u101 Z1995 101),Z3178,Z944⟩,⟨(R u32 Z1193 32),Z2254,Z3501,(R u32 Z1193 32)⟩⟩,⟨⟨Z152,Z1536,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩,⟨(R u92 Z603 92),Z1834,(R Z2832 u53 53),Z4049⟩,⟨Z992,Z2033,(R (R (R Z3234 u59 59) u64 64) u191 191),Z992⟩,⟨(R u57 Z1245 57),(R u37 Z2284 37),Z3561,(R u57 Z1245 57)⟩⟩,⟨⟨Z182,(R u32 Z1614 32),Z2594,Z3929⟩,⟨Z788,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2906 u116 116),Z4114⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2055,Z3317,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1353,Z2344,Z3645,Z1353⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u92 Z1446 92) u96 96),Z2371,Z3754⟩,⟨Z498,(R u114 Z1755 114),Z2665,Z3960⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1959 37),(R u123 (R u121 Z3039 121) 123),Z4152⟩,⟨(R u21 Z1142 21),Z2170,Z3447,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1512 32),(R Z2406 u15 15),Z3820⟩,⟨(R Z534 u15 15),Z1800,(R u114 Z2797 114),Z4025⟩,⟨Z955,Z2011,(R (R (R Z3184 u58 58) u64 64) u190 190),Z955⟩,⟨(R u32 Z1199 32),Z2261,Z3517,(R u32 Z1199 32)⟩⟩,⟨⟨Z158,(R Z1547 u96 96),Z2483,Z3908⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1844 u44 44) u164 164),Z2859,Z4056⟩,⟨(R (R Z1013 u28 28) u148 148),Z2042,Z3292,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,(R (R Z2325 u105 105) u125 125),Z3610,Z1288⟩⟩,⟨⟨Z187,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2607,Z3936⟩,⟨Z792,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2910 u116 116),Z4121⟩,⟨(R u21 Z1080 21),Z2061,Z3321,(R u21 Z1080 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2348,Z3663,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1458 21),Z2375,Z3765⟩,⟨Z504,Z1771,Z2753,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u114 Z925 114),(R u37 Z1970 37),(R u57 Z3106 57),Z4164⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3475,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1516 32),Z2413,Z3825⟩,⟨Z565,Z1818,Z2812,Z4033⟩,⟨(R Z962 u17 17),Z2022,(R (R Z3207 u122 122) u125 125),(R Z962 u17 17)⟩,⟨Z1205,Z2265,Z3524,Z1205⟩⟩,⟨⟨Z162,(R u32 Z1558 32),Z2487,Z3916⟩,⟨Z687,Z1866,Z2872,Z4064⟩,⟨(R u92 Z1026 92),Z2046,Z3301,(R u92 Z1026 92)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2333,Z3632,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z421 1),Z1723,(R (R Z2616 u59 59) u179 179),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u32 Z796 32),(R u37 Z1908 37),(R u57 Z2925 57),Z4126⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z3326,(R u21 Z1085 21)⟩,⟨(R u92 Z1423 92),Z2352,Z3670,(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1481 85),Z2383,Z3774⟩,⟨Z515,Z1782,(R (R Z2775 u50 50) u53 53),(R (R Z3974 u15 15) u79 79)⟩,⟨Z936,(R Z1983 u167 167),(R u57 Z3118 57),Z936⟩,⟨(R u32 Z1187 32),(R Z2218 u105 105),Z3495,(R u32 Z1187 32)⟩⟩,⟨⟨Z146,Z1520,Z2439,Z3868⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1824,Z2823,Z4041⟩,⟨Z982,Z2028,Z3227,Z982⟩,⟨Z1224,Z2274,Z3550,Z1224⟩⟩,⟨⟨Z174,Z1571,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3922⟩,⟨Z700,(R Z1870 u116 116),(R (R Z2884 u64 64) u184 184),Z4107⟩,⟨(R Z1038 u116 116),Z2050,(R Z3312 u96 96),(R Z1038 u116 116)⟩,⟨(R u92 Z1328 92),Z2340,Z3639,(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1733 u33 33) u50 50),(R (R Z2643 u113 113) u116 116),Z3949⟩,⟨Z816,(R Z1931 u166 166),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩,⟨(R u85 Z1111 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3352,(R u85 Z1111 85)⟩,⟨(R u92 Z1430 92),Z2356,Z3742,(R u92 Z1430 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u92 Z1441 92) u96 96),Z2367,Z3749⟩,⟨Z495,(R u114 Z1752 114),Z2656,Z3957⟩,⟨Z894,(R u101 Z1939 101),(R u123 (R u121 Z3036 121) 123),Z4140⟩,⟨(R u21 Z1133 21),(R (R Z2167 u105 105) u122 122),Z3428,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1506,Z2394,Z3813⟩,⟨Z528,Z1796,(R u114 Z2792 114),Z4018⟩,⟨Z945,(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z945⟩,⟨Z1195,Z2256,Z3503,Z1195⟩⟩,⟨⟨Z155,Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3897 u15 15) u79 79)⟩,⟨Z613,(R (R Z1839 u44 44) u164 164),Z2838,Z4053⟩,⟨Z993,Z2034,(R (R (R Z3236 u59 59) u64 64) u191 191),Z993⟩,⟨(R u57 Z1248 57),(R u37 Z2287 37),Z3602,(R u57 Z1248 57)⟩⟩,⟨⟨Z183,(R u32 Z1620 32),Z2600,Z3930⟩,⟨(R u32 Z789 32),(R u101 Z1889 101),(R Z2907 u116 116),Z4115⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2056,Z3318,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1355,Z2345,Z3649,Z1355⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2372,Z3755⟩,⟨Z500,(R u114 Z1758 114),Z2666,(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1960 37),(R u123 (R u121 Z3040 121) 123),Z4153⟩,⟨(R u21 Z1143 21),Z2181,Z3449,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1513 32),(R Z2408 u15 15),Z3821⟩,⟨(R Z538 u15 15),Z1801,(R Z2803 u117 117),Z4027⟩,⟨Z956,Z2016,Z3198,Z956⟩,⟨(R u32 Z1200 32),Z2262,Z3519,(R u32 Z1200 32)⟩⟩,⟨⟨Z159,Z1553,Z2484,Z3909⟩,⟨(R (R Z665 u69 69) u79 79),Z1845,Z2862,Z4058⟩,⟨(R (R Z1014 u28 28) u148 148),Z2043,Z3293,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1293,Z2329,Z3611,Z1293⟩⟩,⟨⟨Z371,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2610,Z3937⟩,⟨(R u32 Z793 32),Z1905,(R Z2911 u116 116),Z4122⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3322,(R u21 Z1081 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2349,Z3665,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1461 21),Z2377,Z3767⟩,⟨Z505,Z1773,Z2767,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u114 Z927 114),(R u37 Z1971 37),(R u57 Z3111 57),Z4165⟩,⟨(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1517,Z2416,Z3854⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1819,Z2813,Z4034⟩,⟨Z968,Z2023,(R (R Z3209 u122 122) u125 125),Z968⟩,⟨Z1214,Z2266,Z3525,Z1214⟩⟩,⟨⟨Z163,(R u32 Z1560 32),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3917⟩,⟨(R (R Z692 u10 10) u142 142),(R Z1867 u116 116),Z2875,Z4103⟩,⟨Z1027,Z2047,Z3302,Z1027⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2335,Z3633,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z1725,(R (R Z2618 u59 59) u179 179),Z3943⟩,⟨(R u32 Z797 32),(R u37 Z1910 37),(R u57 Z2926 57),Z4129⟩,⟨(R u21 Z1086 21),(R u57 Z2080 57),Z3327,(R u21 Z1086 21)⟩,⟨(R u92 Z1424 92),Z2353,Z3689,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,Z2385,Z3794⟩,⟨Z516,Z1785,(R (R Z2776 u50 50) u53 53),(R (R Z3977 u15 15) u79 79)⟩,⟨Z941,(R u101 Z1985 101),(R Z3129 u53 53),Z941⟩,⟨Z1189,Z2250,Z3496,Z1189⟩⟩,⟨⟨Z149,Z1525,Z2444,Z3870⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1825,Z2824,Z4043⟩,⟨(R Z983 u81 81),Z2029,Z3231,(R Z983 u81 81)⟩,⟨Z1227,Z2276,Z3557,Z1227⟩⟩,⟨⟨Z176,(R Z1579 u15 15),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3923⟩,⟨Z709,(R u37 Z1873 37),(R (R Z2885 u64 64) u184 184),Z4110⟩,⟨(R u21 Z1044 21),Z2051,(R Z3313 u96 96),(R u21 Z1044 21)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2341,Z3641,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z486,(R (R Z1735 u33 33) u50 50),Z2652,Z3950⟩,⟨Z818,(R u101 Z1933 101),(R u123 (R u121 Z3026 121) 123),Z4134⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3359,(R u85 Z1112 85)⟩,⟨(R u92 Z1434 92),Z2358,Z3743,(R u92 Z1434 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u92 Z1442 92) u96 96),Z2368,Z3752⟩,⟨Z496,Z1753,Z2657,Z3958⟩,⟨Z897,(R u101 Z1941 101),(R u123 (R u121 Z3037 121) 123),Z4150⟩,⟨(R u21 Z1140 21),(R (R Z2168 u105 105) u122 122),Z3430,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1507,Z2399,Z3816⟩,⟨Z532,Z1797,Z2793,Z4022⟩,⟨Z946,(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z946⟩,⟨(R u32 Z1196 32),Z2258,Z3505,(R u32 Z1196 32)⟩⟩,⟨⟨Z156,Z1545,Z2465,Z3901⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1842 u44 44) u164 164),Z2840,Z4054⟩,⟨Z995,Z2035,(R Z3261 u125 125),Z995⟩,⟨(R u57 Z1251 57),(R Z2299 u173 173),Z3606,(R u57 Z1251 57)⟩⟩,⟨⟨Z185,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2604,Z3931⟩,⟨Z790,(R u101 Z1891 101),(R Z2908 u116 116),Z4117⟩,⟨(R u21 Z1077 21),Z2057,Z3319,(R u21 Z1077 21)⟩,⟨Z1358,Z2346,Z3651,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1452 21),Z2373,Z3756⟩,⟨Z501,Z1765,Z2667,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),(R u123 (R u121 Z3041 121) 123),Z4162⟩,⟨(R u21 Z1144 21),Z2185,Z3470,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1514 32),Z2409,Z3823⟩,⟨Z542,(R Z1814 u97 97),Z2806,Z4030⟩,⟨(R Z957 u17 17),Z2017,(R (R Z3205 u122 122) u125 125),(R Z957 u17 17)⟩,⟨Z1201,Z2263,Z3521,Z1201⟩⟩,⟨⟨Z160,(R u32 Z1554 32),Z2485,Z3911⟩,⟨Z671,Z1851,Z2863,Z4061⟩,⟨(R (R Z1015 u28 28) u148 148),Z2044,Z3296,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3612,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2613,Z3938⟩,⟨(R u32 Z794 32),(R u37 Z1906 37),(R u57 Z2923 57),Z4123⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3323,(R u21 Z1083 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2350,Z3666,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1470 u157 157),Z2379,Z3769⟩,⟨Z506,Z1774,Z2768,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u114 Z929 114),(R u37 Z1972 37),(R u57 Z3112 57),Z4166⟩,⟨(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2435,Z3865⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1821,Z2814,Z4038⟩,⟨Z969,Z2025,(R Z3210 u122 122),Z969⟩,⟨Z1215,Z2267,Z3545,Z1215⟩⟩,⟨⟨Z164,(R u32 Z1562 32),(R u114 Z2586 114),Z3918⟩,⟨(R (R Z696 u10 10) u142 142),(R Z1868 u116 116),(R (R Z2880 u64 64) u184 184),Z4104⟩,⟨(R u92 Z1029 92),Z2048,Z3304,(R u92 Z1029 92)⟩,⟨(R u92 Z1325 92),Z2336,Z3635,(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1727,(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨(R Z799 u15 15),(R u37 Z1911 37),(R u57 Z2927 57),Z4130⟩,⟨(R u85 Z1107 85),Z2117,Z3328,(R u85 Z1107 85)⟩,⟨(R u92 Z1428 92),Z2354,Z3690,(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 Z1501 32),Z2387,Z3795⟩,⟨Z520,(R Z1787 u33 33),(R (R Z2778 u50 50) u53 53),(R (R Z3978 u15 15) u79 79)⟩,⟨Z942,(R u101 Z1986 101),Z3158,Z942⟩,⟨(R u32 Z1190 32),Z2251,Z3498,(R u32 Z1190 32)⟩⟩,⟨⟨Z150,Z1532,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3871⟩,⟨(R u92 Z599 92),Z1830,(R Z2829 u53 53),Z4046⟩,⟨Z989,Z2030,(R (R (R Z3232 u59 59) u64 64) u191 191),Z989⟩,⟨(R u57 Z1239 57),(R u37 Z2278 37),Z3559,(R u57 Z1239 57)⟩⟩,⟨⟨Z177,(R u32 Z1608 32),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3924⟩,⟨Z723,(R u37 Z1875 37),Z2899,Z4112⟩,⟨(R u21 Z1046 21),Z2052,(R Z3315 u96 96),(R u21 Z1046 21)⟩,⟨Z1341,Z2342,Z3642,Z1341⟩⟩,⟨⟨Z488,(R (R Z1737 u33 33) u50 50),Z2653,Z3951⟩,⟨Z821,(R u101 Z1934 101),(R u123 (R u121 Z3027 121) 123),Z4137⟩,⟨Z1129,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3424,Z1129⟩,⟨(R u92 Z1435 92),Z2361,Z3745,(R u92 Z1435 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

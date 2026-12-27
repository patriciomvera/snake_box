import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 8255152219) (lf 3309863)) (node (lf 13892722831) (lf 12416639143) (lf 53332488618016) (lf 3285391)) (node (lf 100615582834823) (lf 6912860231) (lf 13503521126143398363182) (lf 126458199326806)) (node (lf 11342749829) (lf 53331750412305) (lf 2089087) (lf 11342749829))) (node (node (lf 11074117765) (lf 12819226767) (lf 12839492372788973043788) (lf 3244349)) (node (lf 5570224147) (lf 1531963) (lf 1892455) (lf 1245208)) (node (lf 7969714099905612644488) (lf 57179973926980) (lf 508967238012370992) (lf 139654620758136)) (node (lf 10847144907794660253702) (lf 132506252353681) (lf 141304224686305) (lf 10847144907794660253702))) (node (node (lf 13355835527) (lf 132503030833297) (lf 1826911) (lf 3342663)) (node (lf 10268876947) (lf 1423205656064114732) (lf 7047274537) (lf 100067638165556)) (node (lf 990895282853200020) (lf 7315497029) (lf 2040039) (lf 990895282853200020)) (node (lf 468400752277356552) (lf 50583239688212) (lf 3350935) (lf 468400752277356552))) (node (node (lf 92918464454791) (lf 103916265447573) (lf 140202833862863) (lf 3211615)) (node (lf 30238247673875) (lf 12819325111) (lf 1639378441399271468) (lf 139650191573046)) (node (lf 15100813465) (lf 6375989263) (lf 8255135803) (lf 15100813465)) (node (lf 1433773) (lf 123709622509781) (lf 3326235) (lf 1433773)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 4501428942933745877018) (lf 3244331)) (node (lf 1187857) (lf 136901614297269) (lf 9445746397716005126304) (lf 3187075)) (node (lf 12282159239) (lf 6912794631) (lf 140203907735759) (lf 126458870415456)) (node (lf 1368103) (lf 62128917192781) (lf 69827176546398) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 26941189333009) (lf 14832853205) (lf 3244351)) (node (lf 84672462880915) (lf 4228341811) (lf 61029808136231) (lf 126454038577176)) (node (lf 155035032051730) (lf 57179973910536) (lf 141303419347153) (lf 155035032051730)) (node (lf 127005338443943) (lf 6107603027) (lf 1157564758855909600) (lf 127005338443943))) (node (node (lf 22541666164743) (lf 3557187603) (lf 69825498701911) (lf 3260747)) (node (lf 14295408787) (lf 12685058221) (lf 8121032745) (lf 126455917625396)) (node (lf 999903581619568790) (lf 14832771277) (lf 2089175) (lf 999903581619568790)) (node (lf 128105521225897) (lf 120960574849172) (lf 3178773) (lf 128105521225897))) (node (node (lf 92919001325701) (lf 101167217803412) (lf 17114587355) (lf 3342687)) (node (lf 47832447000599) (lf 17114325167) (lf 139104396091565) (lf 1884262)) (node (lf 15100813457) (lf 14966989007) (lf 68727731888189) (lf 15100813457)) (node (lf 7315267629) (lf 123709622509721) (lf 3293473) (lf 7315267629)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 68725987057755) (lf 3178801)) (node (lf 6493974569610265067656) (lf 136901614280873) (lf 15906709701) (lf 1179664)) (node (lf 13745439023113) (lf 118211393151111) (lf 1144045712428351662) (lf 139653010145376)) (node (lf 30239321546759) (lf 62128917192721) (lf 1153061708313116862) (lf 30239321546759))) (node (node (lf 4764803079) (lf 62125695639569) (lf 15101305045) (lf 3178821)) (node (lf 46732801122323) (lf 12819341499) (lf 495453140528185382) (lf 98967321215016)) (node (lf 1532059) (lf 181425459019852) (lf 1007715) (lf 1532059)) (node (lf 1384489) (lf 12470404365078758055954) (lf 3195139) (lf 1384489))) (node (node (lf 22541666164741) (lf 1482805) (lf 12913153249393756520526) (lf 3211601)) (node (lf 14295441557) (lf 1135011022429913260) (lf 16712081641) (lf 1490998)) (node (lf 53328528744465) (lf 1695823) (lf 1761463) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 52232641470487) (lf 3211543) (lf 8560081976655523119240))) (node (node (lf 13758505101) (lf 34638307680295) (lf 1843297) (lf 3309923)) (node (lf 10256777027746147745798) (lf 5704818693) (lf 1957999) (lf 2080894)) (node (lf 29140078338053) (lf 14966972559) (lf 68727664771132) (lf 29140078338053)) (node (lf 3984766962290204639244) (lf 136904298930329) (lf 3227941) (lf 3984766962290204639244)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 68725987057741) (lf 3326257)) (node (lf 7674638256168252833928) (lf 1116994424628740264) (lf 15839592612) (lf 138548129792016)) (node (lf 13745371906056) (lf 7047012421) (lf 62129856716849) (lf 136355548954736)) (node (lf 56628540203047) (lf 132505178595473) (lf 141304358969569) (lf 56628540203047))) (node (node (lf 10134560903) (lf 132503030849705) (lf 139103053717709) (lf 3162439)) (node (lf 46732801122309) (lf 68723570860085) (lf 7584161895) (lf 126455112319016)) (node (lf 12684845197) (lf 5436448837) (lf 811059) (lf 12684845197)) (node (lf 26940786647049) (lf 51132995510293) (lf 3260675) (lf 26940786647049))) (node (node (lf 2751602697) (lf 32988906012708) (lf 140202833862875) (lf 3244381)) (node (lf 14295408773) (lf 1432179320012849198) (lf 1941613) (lf 126456051843126)) (node (lf 1319065) (lf 6375989319) (lf 8389615707) (lf 1319065)) (node (lf 385069) (lf 51682885648406) (lf 3326231) (lf 385069))) (node (node (lf 1216014783430647814) (lf 34088551858214) (lf 53332555735073) (lf 3342701)) (node (lf 118207768879251) (lf 14295801989) (lf 69826572574799) (lf 131955623329876)) (node (lf 95119098552453) (lf 6510223439) (lf 140754468831420) (lf 95119098552453)) (node (lf 11611185293) (lf 1117015867454554264) (lf 3162407) (lf 11611185293))))) (node (node (node (node (lf 155653) (lf 8707709976289488437388) (lf 6241869851) (lf 3326247)) (node (lf 13892706439) (lf 855785096552431766) (lf 9445746397716005191888) (lf 3309935)) (node (lf 118207768879239) (lf 5302181895) (lf 13503584177088541343790) (lf 131955757547606)) (node (lf 12148121765) (lf 6510223437) (lf 69827243663455) (lf 12148121765))) (node (node (lf 11074183301) (lf 16040452239) (lf 123709890978005) (lf 3309885)) (node (lf 3025491222364862709779) (lf 4228358203) (lf 61029808365639) (lf 116558433779736)) (node (lf 7969822190145161576596) (lf 43985163288584) (lf 508966138500743216) (lf 139654889193596)) (node (lf 10847144912193109417990) (lf 1080987069898670284) (lf 141303956250849) (lf 10847144912193109417990))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 53332690034775) (lf 3162443)) (node (lf 99516071190675) (lf 12685107381) (lf 8121098345) (lf 1474612)) (node (lf 990895282853150860) (lf 7315628109) (lf 2040023) (lf 990895282853150860)) (node (lf 101716705222821) (lf 120960776315076) (lf 3178761) (lf 101716705222821))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 15101321423) (lf 3277151)) (node (lf 47830433718291) (lf 17114325179) (lf 16980517101) (lf 1736788)) (node (lf 15100813457) (lf 7449731087) (lf 13946306041455445753914) (lf 15100813457)) (node (lf 12483674284) (lf 136903762043093) (lf 3178785) (lf 12483674284)))) (node (node (node (lf 9798992004) (lf 7449485359) (lf 122060556427418) (lf 3260715)) (node (lf 26940249612297) (lf 101717107875993) (lf 9445746397715736690848) (lf 3219847)) (node (lf 14429642887) (lf 56630687948871) (lf 140203907735727) (lf 131956428636256)) (node (lf 30239724216359) (lf 7584096337) (lf 69827176546366) (lf 30239724216359))) (node (node (lf 1105927) (lf 62125695688745) (lf 16980353243) (lf 3277119)) (node (lf 1220629) (lf 4228341787) (lf 495453140528414790) (lf 131951596797976)) (node (lf 155037179535378) (lf 647245) (lf 9445818464107210014896) (lf 155037179535378)) (node (lf 100616656707719) (lf 5704933395) (lf 1157563659344281824) (lf 100616656707719))) (node (node (lf 1677795335) (lf 3959873587) (lf 69825498701903) (lf 3293515)) (node (lf 117110136283283) (lf 139100905971885) (lf 16175145191) (lf 131953475846196)) (node (lf 999903581619568782) (lf 15906513101) (lf 2089143) (lf 999903581619568782)) (node (lf 128105521160329) (lf 990910679573102740) (lf 3277077) (lf 128105521160329))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 14967038159) (lf 3162467)) (node (lf 47832446984211) (lf 1613893) (lf 16980484301) (lf 1966192)) (node (lf 1351717) (lf 16040730831) (lf 68726792364093) (lf 1351717)) (node (lf 4094009381) (lf 136904298930389) (lf 3326241) (lf 4094009381)))) (node (node (node (lf 4630585349) (lf 4228243471) (lf 68725718605909) (lf 3211569)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 15637979301) (lf 116557896908816)) (node (lf 18143619768329) (lf 126457663250566) (lf 1974385) (lf 131956831289446)) (node (lf 56628540153895) (lf 101553901350691461298487312) (lf 141304359002361) (lf 56628540153895))) (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 139103322218701) (lf 3227973)) (node (lf 29138736029701) (lf 12685107355) (lf 1071984270166769830) (lf 100066832859176)) (node (lf 1794203) (lf 1695949) (lf 1007699) (lf 1794203)) (node (lf 26940786663461) (lf 1744981) (lf 3219847) (lf 26940786663461))) (node (node (lf 1677795333) (lf 33538661834773) (lf 12913288357932669026382) (lf 3162451)) (node (lf 99516071190661) (lf 1564735) (lf 16175145129) (lf 116560447045686)) (node (lf 158331889188880) (lf 5436465223) (lf 2039929) (lf 158331889188880)) (node (lf 8560118005452542083208) (lf 47834326425623) (lf 3227927) (lf 8560118005452542083208))) (node (node (lf 11610988677) (lf 34638307680279) (lf 53332690051153) (lf 3342691)) (node (lf 10256777044238822162438) (lf 46734412128261) (lf 69826572574823) (lf 117661971955796)) (node (lf 1315075283132653572) (lf 16040714383) (lf 563017030879117372) (lf 1315075283132653572)) (node (lf 12685025453) (lf 1117015867454570708) (lf 3260709) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 12819243183) (lf 68725718556749) (lf 3277107)) (node (lf 1543675923) (lf 1116994424628740248) (lf 15570862244) (lf 139647641436176)) (node (lf 17593863946248) (lf 4765294601) (lf 508967238281003088) (lf 138554572243056)) (node (lf 56628003266567) (lf 132506252353741) (lf 141304358904033) (lf 56628003266567))) (node (node (lf 11208302727) (lf 132503030849681) (lf 14832804045) (lf 3211591)) (node (lf 10182836929063844724740) (lf 68723570810925) (lf 62129454243881) (lf 131952670539816)) (node (lf 12684894357) (lf 6241787981) (lf 679987) (lf 12684894357)) (node (lf 468400752277372964) (lf 50583239802948) (lf 3293443) (lf 468400752277372964))) (node (node (lf 2751668233) (lf 32988906012692) (lf 15101321435) (lf 3277149)) (node (lf 14295670933) (lf 1432213954964701238) (lf 68727060930637) (lf 131953610063926)) (node (lf 1319057) (lf 7449731143) (lf 8389615675) (lf 1319057)) (node (lf 483373) (lf 47834259308566) (lf 3244315) (lf 483373))) (node (node (lf 9731956871) (lf 34088551858198) (lf 53332622934096) (lf 3211631)) (node (lf 10268893319) (lf 116561924366468) (lf 69826572574767) (lf 136353669906516)) (node (lf 11611218085) (lf 7583965263) (lf 140754468700348) (lf 11611218085)) (node (lf 15906218149) (lf 1794139) (lf 3211559) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 6376087635) (lf 3162411)) (node (lf 13892968591) (lf 101717107974313) (lf 8302034753247350751392) (lf 3342703)) (node (lf 12282159251) (lf 6912925767) (lf 13503584176538181550126) (lf 138552827412566)) (node (lf 12148056197) (lf 7583965261) (lf 69827243532351) (lf 12148056197))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 139103322218715) (lf 3326269)) (node (lf 10134659219) (lf 4094124083) (lf 61029808365607) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 57179302821896) (lf 141303419363565) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 1080978823360118928) (lf 1157564759124410608) (lf 100617059377319))) (node (node (lf 1122313) (lf 3691421747) (lf 69825498701915) (lf 3195211)) (node (lf 117108257235091) (lf 139100906021045) (lf 66528037642281) (lf 116560312827956)) (node (lf 855771900466610318) (lf 6241755149) (lf 2039991) (lf 855771900466610318)) (node (lf 101716168319113) (lf 120960776315028) (lf 3211529) (lf 101716168319113))) (node (node (lf 84122371432581) (lf 103366442524836) (lf 17114603743) (lf 3293535)) (node (lf 30238247673863) (lf 12819292335) (lf 16175177901) (lf 1753174)) (node (lf 10805780625) (lf 4058707078566841466894) (lf 2072701) (lf 10805780625)) (node (lf 3288703013) (lf 119311441764505) (lf 3211553) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 1810525) (lf 3309867)) (node (lf 44533509529617) (lf 136901614297241) (lf 9445746396616225063072) (lf 3309947)) (node (lf 1253401) (lf 56630687883271) (lf 132507191861423) (lf 136354475212896)) (node (lf 25841275035655) (lf 6510223377) (lf 69827176415294) (lf 25841275035655))) (node (node (lf 1543577607) (lf 26941055115281) (lf 123709890928845) (lf 3326271)) (node (lf 29138736029715) (lf 8254906427) (lf 495453140528414758) (lf 138548666662936)) (node (lf 155037179789339) (lf 745549) (lf 8892402629997261095088) (lf 155037179789339)) (node (lf 127004935774343) (lf 6107619411) (lf 3162371) (lf 127004935774343))) (node (node (lf 2751537159) (lf 3691405331) (lf 69825364451415) (lf 3342667)) (node (lf 10268876933) (lf 16980091061) (lf 15638257833) (lf 138550545711156)) (node (lf 999903581619536014) (lf 14832738501) (lf 1892567) (lf 999903581619536014)) (node (lf 6789194545579406164104) (lf 1761367) (lf 3326229) (lf 6789194545579406164104))) (node (node (lf 9731940485) (lf 846777897163456660) (lf 17114587343) (lf 3195235)) (node (lf 47832446984199) (lf 5704884293) (lf 16980484269) (lf 2031736)) (node (lf 29140078370853) (lf 14027448463) (lf 68727664902236) (lf 29140078370853)) (node (lf 7315234853) (lf 123709622493337) (lf 3178789) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 53332555767885) (lf 3244337)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 15906414757) (lf 117657408552976)) (node (lf 18143619751945) (lf 126458200121478) (lf 62129856946281) (lf 138553901154406)) (node (lf 56627600613383) (lf 132506252353743) (lf 141304359002353) (lf 56627600613383))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 15101305037) (lf 3293509)) (node (lf 46730922074117) (lf 104466222637210) (lf 1908841) (lf 1376296)) (node (lf 12550627475) (lf 14631420108) (lf 1007667) (lf 12550627475)) (node (lf 22542605918217) (lf 51132995625029) (lf 3227907) (lf 22542605918217))) (node (node (lf 2751537157) (lf 29140480991253) (lf 12913288357382577635406) (lf 3277139)) (node (lf 117110136316053) (lf 69823216705591) (lf 16712016041) (lf 117659958689846)) (node (lf 158336117121048) (lf 6376005711) (lf 1153058409375531192) (lf 158336117121048)) (node (lf 8560118009301034123400) (lf 52232641372183) (lf 3277079) (lf 8560118009301034123400))) (node (node (lf 13758734477) (lf 30239992635415) (lf 53332690051105) (lf 3178861)) (node (lf 10268893331) (lf 1459212463857246212) (lf 62129856897103) (lf 123159530176596)) (node (lf 1315079681447600132) (lf 8781650092566125265038) (lf 68726725247036) (lf 1315079681447600132)) (node (lf 15906250925) (lf 1117012018962530456) (lf 3309861) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 11879702671) (lf 12839366271999406669900) (lf 3309875)) (node (lf 3422724115) (lf 1116994424628641944) (lf 15839297700) (lf 98966247473176)) (node (lf 17593863929864) (lf 5436399625) (lf 508967238281003056) (lf 139654083887216)) (node (lf 56628540137479) (lf 123709085556881) (lf 141304224751857) (lf 56628540137479))) (node (node (lf 13355786375) (lf 97318390276241) (lf 16980353237) (lf 3227975)) (node (lf 10182981044251920580612) (lf 1423171021246464044) (lf 8121032807) (lf 136350717116456)) (node (lf 846764701211852940) (lf 7315529805) (lf 67076786634802) (lf 846764701211852940)) (node (lf 468396903785332744) (lf 50583239802900) (lf 3318163) (lf 468396903785332744))) (node (node (lf 79790579942186610048679940) (lf 29140413874196) (lf 123710025162959) (lf 3293533)) (node (lf 117110136283269) (lf 1432213954964701230) (lf 68727060930605) (lf 136351656640566)) (node (lf 1843361) (lf 5302181903) (lf 8523833435) (lf 1843361)) (node (lf 483375) (lf 51682885550102) (lf 3277083) (lf 483375))) (node (node (lf 96216999387271) (lf 30239925518358) (lf 53332622934048) (lf 3244399)) (node (lf 12282175639) (lf 1630279) (lf 69826438291535) (lf 139652204838996)) (node (lf 99517145063557) (lf 5436465169) (lf 139104060407996) (lf 99517145063557)) (node (lf 12684992653) (lf 6376104027) (lf 3227943) (lf 12684992653))))) (node (node (node (node (lf 141838207991812) (lf 3288719399) (lf 8255168603) (lf 3195179)) (node (lf 927837190414786694) (lf 101717107974297) (lf 9445746397716005191840) (lf 3252619)) (node (lf 14429642899) (lf 5839052807) (lf 132507192058031) (lf 139652339056726)) (node (lf 810742502202318980) (lf 5436448785) (lf 69826438225983) (lf 810742502202318980))) (node (node (lf 13221798021) (lf 1450033) (lf 15101305051) (lf 3211583)) (node (lf 10403094675) (lf 8254890043) (lf 56631493189671) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 57179973926920) (lf 141303419363537) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 5839167571) (lf 1157564759124410592) (lf 96218610196615))) (node (node (lf 1140924423) (lf 3959857203) (lf 53332690001999) (lf 3244363)) (node (lf 12147925139) (lf 16980091067) (lf 7584161833) (lf 123157382692916)) (node (lf 999887088542466190) (lf 14027432133) (lf 2089191) (lf 999887088542466190)) (node (lf 128104447385737) (lf 118761551593620) (lf 3244303) (lf 128104447385737))) (node (node (lf 92918464454789) (lf 103366442524820) (lf 14967070935) (lf 3318163)) (node (lf 47830433718279) (lf 17114325175) (lf 139104396091597) (lf 1835104)) (node (lf 15100813465) (lf 14027448519) (lf 68727732019261) (lf 15100813465)) (node (lf 4094042157) (lf 136904298930391) (lf 3244321) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 3154436111) (lf 53332555817045) (lf 3326251)) (node (lf 2951695242168969052172) (lf 101716973658265) (lf 23757373539) (lf 3342715)) (node (lf 18143619768341) (lf 12027736550504854511622) (lf 1080995317645164718) (lf 138553498501216)) (node (lf 56628003282983) (lf 7583965201) (lf 69826371108926) (lf 56628003282983))) (node (node (lf 2617319431) (lf 62125695672361) (lf 139103322218709) (lf 3350935)) (node (lf 46730922074131) (lf 4501284810151336230938) (lf 468430992672604198) (lf 139648178307096)) (node (lf 1269907) (lf 745551) (lf 9445818463007429755056) (lf 1269907)) (node (lf 1035927981531652230) (lf 5839151123) (lf 3187075) (lf 1035927981531652230))) (node (node (lf 1140924421) (lf 11289668611578937106450) (lf 69825364418639) (lf 3178833)) (node (lf 12147957909) (lf 16980091053) (lf 132506789404841) (lf 139650057355316)) (node (lf 1318945) (lf 15906480325) (lf 1892535) (lf 1318945)) (node (lf 8560118009301034123428) (lf 52232641470535) (lf 3162391) (lf 8560118009301034123428))) (node (node (lf 11611021453) (lf 1499191) (lf 9371954918371161194702) (lf 3228003)) (node (lf 10256632912558071889926) (lf 5167947781) (lf 1135039063399170220) (lf 2064508)) (node (lf 29139809902597) (lf 13893165199) (lf 68727664902204) (lf 29139809902597)) (node (lf 7315365933) (lf 136903762026649) (lf 3195173) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 4058562945784431820814) (lf 68725987057749) (lf 3309873)) (node (lf 7674638256168252850312) (lf 833265998702641304) (lf 15839592644) (lf 126453501706256)) (node (lf 17593863946260) (lf 5436399685) (lf 62129856946225) (lf 139653412798566)) (node (lf 30239724199943) (lf 123709085573265) (lf 141304359002337) (lf 30239724199943))) (node (node (lf 4765048839) (lf 97318524493969) (lf 16980386013) (lf 3342661)) (node (lf 46732801155093) (lf 1548349) (lf 66528037642343) (lf 123156577386536)) (node (lf 14698373275) (lf 1679437) (lf 811091) (lf 14698373275)) (node (lf 26940786663433) (lf 46734814781461) (lf 3252619) (lf 26940786663433))) (node (node (lf 1677860873) (lf 33538661720085) (lf 123710025195735) (lf 3178845)) (node (lf 12147925125) (lf 69823216672815) (lf 1117024664621465768) (lf 123157516910646)) (node (lf 158336117121040) (lf 7449747535) (lf 8523849851) (lf 158336117121040)) (node (lf 8560118009301034107016) (lf 51682885648454) (lf 3293463) (lf 8560118009301034107016))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 53332689952801) (lf 3309933)) (node (lf 100615582834835) (lf 14295867589) (lf 62129856897071) (lf 126458065109076)) (node (lf 99517413531813) (lf 1712209) (lf 140754468831452) (lf 99517413531813)) (node (lf 12684992677) (lf 1117015867454570648) (lf 3326245) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 11745419407) (lf 12839492374438441861196) (lf 3178813)) (node (lf 3422740499) (lf 1116994424494424216) (lf 129757942939812) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 5436383241) (lf 4169459615997977296944) (lf 138555109113976)) (node (lf 10846928735012546469894) (lf 132505178579089) (lf 141304224751841) (lf 10846928735012546469894))) (node (node (lf 11208351879) (lf 132503030833321) (lf 16980353229) (lf 3293511)) (node (lf 10182981059645083369476) (lf 1423205656064114740) (lf 66527500754985) (lf 138549740404776)) (node (lf 990879889287708812) (lf 6241755205) (lf 2089209) (lf 990879889287708812)) (node (lf 468400752277372936) (lf 46734747664404) (lf 3326211) (lf 468400752277372936))) (node (node (lf 84122371432583) (lf 32988905898004) (lf 15101321431) (lf 3342685)) (node (lf 1237015) (lf 1432213954964668462) (lf 1639371844329504812) (lf 138550679928886)) (node (lf 10805780625) (lf 7449862223) (lf 8523833403) (lf 10805780625)) (node (lf 163831125229612) (lf 999917878962077846) (lf 3293467) (lf 163831125229612))) (node (node (lf 11745239183) (lf 34088551759894) (lf 53332622835744) (lf 3260783)) (node (lf 14429659287) (lf 5839118407) (lf 69826438291503) (lf 123159664394326)) (node (lf 12148088997) (lf 62128917192783) (lf 1153060608667254972) (lf 12148088997)) (node (lf 15906349229) (lf 6241869907) (lf 3260711) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a392c30507ad 0x15f2393c30b088e 0x2a394c2b7087a 0x5f4136472b80ca) (w 0x155c2c6472d81ae 0x1cc61d383d88e5f 0x1cce2b685330775 0x96a39ac5330b19)) (q (w 0x1ce61228737816e 0x1cee257853904f9 0x9e239ec30507b9 0x5cc0ef82d70316) (w 0x16bc2db85ed0c12 0x1cfe00385ad0b6a 0x162a3a0c0e9022d 0x138c2bb474389e6))) (q (q (w 0x1d1e02b811a8e8b 0xf623a4c53504f5 0x324005474b8a76 0x1d3e122827a8e9b) (w 0x99a3a8c3a70779 0x2a0e2c26b038a 0x17fa3a9c0f501f6 0xa5435a45ff8d02)) (q (w 0x167c37342958dda 0x4923abc6ef0eab 0xa3c35a475982c2 0x1d7606a83c48eb7) (w 0x1d7e37885930ddd 0x1d8637787450dd5 0xf5a3b1c68b0c89 0xba40f14765874e)))) (q (q (q (w 0x1da60b086e68ecf 0xb9c141476b824a 0x1ad426a86ec8edb 0x1ad414586d08edf) (w 0x1b423b9c6a10ee3 0x1dde37887758a96 0x16223bcc2950d41 0x1df61eb877b8a66)) (q (w 0x3ba3bfc75b0d41 0x174407847818ba2 0x84c10782788f07 0x1e160ac8146841f) (w 0x15fa3c3c24504b9 0x16f42eb478989c6 0x175e3ad86c28b7b 0xcc430686670c95))) (q (q (w 0xd8c3be478b83be 0xadc2bd435d86ba 0x17043074363881a 0x6ac141460f83be) (w 0x1e36166857a8efb 0x1b122e9c6870ba5 0xf12362c0cf01a2 0x10ec19a478f887a)) (q (w 0x17042ec47918852 0x1e4e1d383be8bb3 0x99a3cac12f0015 0x6941414797859a) (w 0x1e6e22f83de8f33 0x120a3cec55d0b19 0x10ac19a44338866 0x183630681de8f3f))))) (q (q (q (q (w 0x1e323d0c4f30b1d 0x136424c47a3886e 0x1e9e20685708f4b 0x15c23d4c0ff0299) (w 0xbdc1e147ab8aae 0x30400547ad866a 0x49a3d8c0cd0f5f 0xd3c27747b3819a)) (q (w 0xcc43b1867a8f6b 0x11241eb47b78a02 0x1eee206847a8f73 0x9e23dec2d304f1) (w 0x1a1c2da47bf848a 0x1f0e00386090f83 0x190c2d7863105e9 0x7ec27747c58662))) (q (q (w 0x78a0fdc4970936 0x191a3e3c2c50596 0x1f0619880070f82 0x1e023e4c4d90add) (w 0x16ce00385b10b66 0x9623c0c1050015 0xe9c3dc47cb848a 0x1f3e099840a8f9b)) (q (w 0x1f46099842b0815 0xb1e16382cf03c5 0x16fa167c43f0f3d 0x31c00545bf8b82) (w 0x1e7e2ab856c8b83 0x126a3e9c38b08f5 0xb1c2bd47d582d6 0x1f6629a82788faf)))) (q (q (q (w 0x12023edc38b08fd 0xe2c19347dd8716 0x1f8602d87df898e 0x9f23f1c0e907b9) (w 0x11243f147e5848a 0x1fa626381be8fcf 0x16d62db85b5000d 0x1cca2dbc1510901)) (q (w 0x126424d84d905d6 0x1fb609881488fd7 0x15b23f7c027030d 0x19d426f47f18682) (w 0x1fce19886430b5e 0x77a3fac0b70f0d 0x16c19347c38f86 0x1fe61a782fa8fef))) (q (q (w 0x96a2dbc38b0b6d 0x18240ef47fb848a 0x1ff629c82788c13 0xcc23ffc05b0649) (w 0xb0c0f146478c8e 0x14cc2b848018592 0x201623487ce9007 0x972013c02705f5)) (q (w 0x13b424c4807816e 0x202e29a858c9013 0x1a406c4150775 0xf6a2d6c5af0b5a) (w 0x2dc3a845af81d2 0xe9c2d7480f882e 0xe9c2d786d09023 0x2056072811a9027)))))) (q (q (q (q (q (w 0x1a2c40bc62705b1 0x47240cc3310c8a 0x10341e2481b8166 0x14ec13e481d8156) (w 0x126a40fc0e907b6 0x14ec1ed482185f2 0x209609781409047 0x209e12d85350ae1)) (q (w 0x11fa414c2410129 0x4bc054482b871a 0xa4c361482d8192 0x25c03883a28527) (w 0x3f408f482f8122 0x20ce03280929063 0x51241ac06b012d 0xaec2b74837825e))) (q (q (w 0x11408f483989ba 0x1d8c330483b81be 0x115622a87638662 0xb42419c06d1065) (w 0x87c04342b38566 0x20fe20b87dc907b 0x12021c8c3910901 0x1ee43784841882e)) (q (w 0x6141344843874e 0x20d61218834908b 0xf2a3f4c05b0fd1 0x14dc255484785d6) (w 0xc9a425c3db1093 0x2140a5484d871e 0x214603f8096909f 0x50a429c4f30b11)))) (q (q (q (w 0x13fc3c5485583f2 0x14dc257485789fa 0x216e0c984b090b3 0x14c4255485d89e6) (w 0x21862ab858890bf 0x122a431c3950915 0x124c1e3486588be 0x49400e81228927)) (q (w 0x219e20683ca803b 0xca2434c0cf04d9 0x1fc112486b871e 0x21b642c83da844b) (w 0x502437c1310569 0x138c2bc48718262 0x1be427986f690e7 0x21de06a83c690eb))) (q (q (w 0xca243cc4f310c1 0x16fc003487b85d6 0x21f602c83288b7f 0x155243fc30507b5) (w 0xc1425844d189a2 0x220e03f814c9103 0xa0a442c07b012d 0x22260c4888785a6)) (q (w 0x1ba2445c4f30a39 0x87c0a6488d860a 0xc9210fc2e50506 0x2041ba488f860a) (w 0x2246279888086eb 0x1baa449c42f0789 0x155c2c548958462 0xfe01f883c912f))))) (q (q (q (q (w 0x20ca41ec3e510ed 0x3a43bb483382ca 0xd76227835c90ef 0x1ec2448c4b91121) (w 0x12ec42e48998012 0x16ee2dd800690bb 0x1a2d8c5b1000d 0x18140ef40078b72)) (q (w 0x181630381de8b73 0x93a0efc60b03bd 0x187412746078c36 0x182e3218330849f) (w 0xcc230dc6450661 0x192c198461d8c92 0xcc632683308c87 0xec2322c6550761))) (q (q (w 0x19bc24743b18ca6 0x192e339848e8c93 0x123a326c66d091d 0x19ac24746538ce2) (w 0x19563478562891f 0x173a2b1c68d0ac5 0x1a242fc45cf8d12 0x18e634486388bf3)) (q (w 0x182a2dcc6890b71 0x1a241d8460b8d12 0x123e344848e8763 0x16c22f7c68b0bdd) (w 0x1a2c30245b18d16 0x186e345861a8c0b 0x17c2326c68b0c99 0x1a1c2fe45f18d0e)))) (q (q (q (w 0x18ce34386328bfb 0x192231ec6870c79 0x1a042f946498d0e 0x19ae340867e8be7) (w 0x77a003c681000d 0x1a0430e41df8d02 0x177e33385de8c3b 0x18d22f4c6670bd1)) (q (w 0x199c31f46358cce 0x1976333865c8c7f 0x16ea332c6670cc9 0x199c32145bb8cce) (w 0x18b6317862c8c87 0x17822fbc62f0bed 0x18bc30145e18c5e 0x173631785cc8c07))) (q (q (w 0x17aa312c62f0c49 0x18bc30c45eb8c5e 0x40407b800a8c33 0x92412387c281ef) (w 0x18be12f825b02de 0xebc333c3070b69 0x9a2336c3d907ba 0xe54241466f82fa)) (q (w 0x19ce17583c88ce3 0x1f02011c02304c9 0xca233fc3ab0752 0x6543e146818716) (w 0x3842da4687831e 0x1a2e222879c8d13 0xdfe1bf83890661 0x2a2346c4670fa1))))))) (q (q (q (q (q (q (w 0x1a3e063812f020e 0x3cc3e8c0070ba9 0x190c33b84e09137 0x227e126827a913b) (w 0x103c1dd48a181c2 0x103c222847c9147 0xb6c0ee82de914b 0xb7e29d827a85b7)) (q (w 0x1a42453c0070b95 0x64c25748a982b6 0x10f406d83c49157 0x22be0c8827c915b) (w 0x1202458c4d90a35 0xd7c28d48b38712 0x1a260728688916b 0x146a45bc05b0235))) (q (q (w 0x64418748b989e6 0x16e430f82bc9177 0xb740ef862a857b 0x14f245fc2a3117b) (w 0x156c2b848c18496 0x23162dd85f49187 0x231e104820b0b15 0x2326104820b0b1d)) (q (w 0x82410387d9118d 0x232e2dc86108fb3 0x182c32748cd846a 0x92c16a82788c9f) (w 0x8961728224919f 0x9e2468c539095d 0x18d430b48d38412 0x2fe45380be8c2f)))) (q (q (q (w 0x472453c035095d 0x12aa46ac051016a 0xcc45348d786be 0x236615682dc914f) (w 0x16d432d80af0841 0x162a46dc6470c3a 0x157c2c648dd85b2 0x1bc42ca86ea91bf)) (q (w 0x13642bb48e18dde 0x11fc1ab858891c7 0xde419348e58896 0x2fe04d80be91cf) (w 0xca2474c05b0239 0x540de48eb871a 0x23be0da827c91db 0x162a478c67d0a01))) (q (q (w 0xe6404a48f38abe 0x16542bd48f58102 0xce419e873291ef 0x23ee0f787f291f3) (w 0x80a47ec6850a01 0x15642b844e989d2 0x2406166826a91ff 0x6f2481c2e103c5)) (q (w 0xbf41ef49058326 0x252484c0df120f 0xbac192409580da 0x112c22286429217) (w 0x112c2228646921b 0x228e1d488a2921f 0x119e233846b0669 0x15b2488c5050a39))))) (q (q (q (q (w 0x8c13349138ab2 0x139c21c85768047 0x23ae02b88ea8873 0xde4190835908fd) (w 0x235e18088d6922b 0x9f248bc6350ced 0x18242dd8689033a 0xd4c25549198c1a)) (q (w 0x1b4005491b86ae 0x247604b809900f6 0x247e03080670015 0xa0a415c1511055) (w 0x884043492181be 0x12aa043c149028e 0x1ae2491c4f50602 0x216439246b9897a))) (q (q (w 0x37c141818910b3 0x1cbc492c73d05a6 0x1aea493c305097a 0xc143e646bb8986) (w 0x334032811e9253 0x24ae0c4828280cb 0x16fa496c0b70779 0x19b4497c0e301ce)) (q (w 0xd92498c6470662 0x13e417f835d86ba 0x24ce17583c286cb 0xf1249ac0d71089) (w 0x15c435493787c2 0x213602b884c9273 0xef22e0c0d70b81 0x14f249dc3fd080a)))) (q (q (q (w 0x941e2493d8aae 0x1a43d9493f8786 0x2506122853c8f67 0x1d724a1c50b0b21) (w 0x58c242475d87da 0x251e0bf826c928b 0x1141924949851e 0x1324192494b8242)) (q (w 0x253e2328590929b 0x163a4a8c5f102e5 0x13542aa45198a32 0x25561f5889292a7) (w 0x255e1e2834d078d 0xf7a1e5c42d0795 0x1262085c10b0622 0x574243431189c6))) (q (q (w 0x256e0bf826892b3 0xf944aec0d10f1d 0x258607d811e92bf 0x12324b1c4f3112d) (w 0x10c41e2496582c2 0x25a622c840a92cf 0xdae1b4836b0b21 0x102a4b5c1ff09dd)) (q (w 0x1c404c440b884e 0xb343c4496d873e 0x25c620b83ba92df 0x1e224b9c1670245) (w 0x16542bb47898b42 0x354134497589c6 0x5fc061826892ef 0x25ee142826692f3)))))) (q (q (q (q (q (w 0x9f24bec28512b5 0xb8c437497f8e96 0x26060f1880110df 0x14aa4c1c17f04c9) (w 0x15fc16385070472 0x6a411c81d48aff 0x26161d383da83ab 0x261e1a183fd0661)) (q (w 0x262616a82d70f15 0x1fba4c5c0e90e61 0x67a3f7c49703ee 0x263625584af0422) (w 0xe142b6833f0641 0x44c23f498f89b6 0x12e44914991864e 0x264e163857c9247))) (q (q (w 0x265605880b90b7d 0x265e25e84c30e25 0x1d2e074874b04f5 0x261a4ccc2b103c5) (w 0x96c2b780150b7e 0x7324cdc2590ae2 0x15c200dc0210036 0xfcc09141cd8576)) (q (w 0x92400c85b287e7 0xee412d825f048a 0x3b44578172933b 0x183430485bb0be2) (w 0x26860f68574933f 0x88e11183730a1d 0xdce15d89a104b1 0x3b413e803707b5)))) (q (q (q (w 0x268622487308a1f 0x19ba4d1c40d0f55 0x1dec1ec40dd81ba 0x26961a083208ef7) (w 0x269e2ab844910a5 0x26a62ab84490b11 0x1d424d5c159023d 0x137c2b749ad882e)) (q (w 0xc5e18b847a935f 0x26c60808063023d 0x22ca4d9c5a10e89 0x10f42bd48b3882a) (w 0x1f8e18287e2936b 0x8dc42849b78892 0x12324ddc06b1373 0x157429e436986d2))) (q (q (w 0x26fe19d8420937b 0x5324e0c1090299 0x1ee203ec07d05ca 0x270e47283530a66) (w 0x224a4e2c43f0aed 0xa1433749c787c2 0x272e2ce87449393 0x25e20eac4cf03a9)) (q (w 0xa2c4d84979851e 0x1d8647087609363 0xd9248ec15b1239 0x133c2bf4365889e) (w 0x23e620d88f88aff 0xcc21b2c37b06c9 0x25ba4e6c40f082a 0xb344da496f886e))))) (q (q (q (q (w 0x1ae626486b8939f 0x16fc4e8c64b0a79 0xc1c18280eb04e6 0xbc41eb83d90e5e) (w 0x9ce1d383bb074e 0x274e0ca80490379 0x21ce2ce82cd10e5 0x4624eac377064d)) (q (w 0x276607489d780b6 0x125c24c834d004d 0xf6a013c4e31396 0x272e18283af01c6) (w 0x9e24edc3f5090d 0x12b24eec2a3054a 0x1ff610582090ffa 0xc824efc3050955))) (q (q (w 0x3a408c49e18ce6 0xf6c01984b093c7 0x16fc329830709e6 0x14dc1b283310c86) (w 0x279e29b83bc93cb 0x27a630d866108a5 0x3ac4f5c24d04f9 0x106c3f883ba93db)) (q (w 0x27c6108850493df 0x27ce2d685c90175 0x5d21f9c28f07e5 0xda424349f583ca) (w 0x27de20b847a86d3 0x3a407580ed13e5 0x27ee21b857c93f3 0x27f61cd84350911)))) (q (q (q (w 0x27fe1ff840508f5 0x280610382110a41 0x146c29081e91139 0x191620286449407) (w 0x2662427c2e9109d 0x4fc0a0822103fa 0x3c20fec1490f0a 0x88613d82790066)) (q (w 0x1e1601c803d07bd 0x26662ae844d0b11 0x162a502c163028d 0xbcc1df47498e92) (w 0x1134227878a85e7 0x1cde1238736940f 0x28261ce83970669 0x282e23f833b08f9))) (q (q (w 0x1a5a506c3790f15 0x682507c6a900d6 0x196a508c5bb0c02 0x26fe4df8a138c3a) (w 0x67a462c8c502e5 0x148250ac6090bfa 0xbfc1904a178716 0x14e42564a1986f2)) (q (w 0x28760c98a1b84fa 0x287e0cc82d70f7d 0x7fe10081ff0285 0x80630586570839) (w 0xc4c1ef44038806 0x544624a218a9a 0x146a511c25904b6 0x289627c858906aa)))))))) (q (q (q (q (q (q (q (w 0xc1c0cd84ff0961 0xcc432389950c92 0xbfc1eb419b8f16 0x26543254a27889e) (w 0x992514c305060e 0x26c4f94a2b850a 0x111c2218646945b 0x28c61058500945f)) (q (w 0x211606982871089 0x372519c2ed0f81 0x3a413d40dd850a 0x11243974a35848a) (w 0x28e63248646946f 0x9e251dc4a504f1 0x11241394a3d8326 0x91451e42738aae))) (q (q (w 0x28fe05b8118947b 0x1f92520c4dd0f15 0x29160748a438326 0x1832523c193037d) (w 0x161c13f4a498572 0x293618283209497 0x25fa527c2fd0965 0x14ec2d74a5181d2)) (q (w 0xebc29e4a5384fa 0x295e2c2853c94ab 0xf6252cc0cd023d 0x10c42444a5b81d6) (w 0x297e405827894bb 0x298607482df0b5d 0x298e2fd81eb0c09 0x1902532c7350e49)))) (q (q (q (w 0x16c43c146418b7e 0x216618288588f07 0x21b618680ed10d9 0x253a533c19310b1) (w 0x234413c494f85a6 0x221c39a48d18326 0x16c0e0488781be 0x29ae05885b294d3)) (q (w 0x1a12490c2d31241 0x13dc3c54a6d8c1e 0x29c62ab856e94df 0xc1425c899107b9) (w 0x16ec30049918716 0x64c4484a73931a 0x13cc0c988809123 0x1c9429b89de94eb))) (q (q (w 0x29e6224847a94ef 0x1041894a7b8716 0x2cc05689188083 0x29f6208847a8627) (w 0x1f02493c449124d 0x91c12c4a7f815a 0x233e46788cc9503 0x112c541c4fd0b11)) (q (w 0x2fe00b80be950b 0x226a543c5b90ce9 0x193c1c94a898492 0x416082882c8c9f) (w 0xe0c194833f0901 0x2a2e2f48156905b 0xca2546c24d0a79 0x8340df4a8f80b6))))) (q (q (q (q (w 0x18240c885b49523 0x15641fe856c9527 0x156c15c856e952b 0x1e2a54cc78b152f) (w 0x7a428d4a9b83ce 0x107a54fc521153b 0xcfc32dc61d0cb6 0x2a8e20a84809543)) (q (w 0x3a4018802f14a5 0xaae155812c94a7 0x148a552c6050bf5 0x136c1004aa78676) (w 0x2aae19d851a9553 0xc82556c4db0ada 0xbac557c35506b2 0x2a9655281a09563))) (q (q (w 0x217e279885f0e85 0x2802559c3a713dd 0x6242584ab5871e 0x62413f4ab78506) (w 0x2aee0f282589573 0xfca55ec40d14f5 0x14c42564abf819e 0x2b0e27988531583)) (q (w 0x2b162dc861f0581 0x2962563c19313d9 0x3b42da4a5980d2 0x25464a886089593) (w 0x12b2565c19d10d9 0x882566c20d042a 0x11448547d18fa2 0x2b3e20b85709217)))) (q (q (q (w 0x16d2568c1ef0a45 0x39c08c4ad38172 0xdc0df4ad58092 0xd7c1aa852095af) (w 0x2b6e01a8a2c95b3 0x2b761d3873107ae 0xf6a56fc0190381 0xc341ed4ae186b2)) (q (w 0x2b9649785bf15c7 0xc340df802d1309 0x100429e4ae7832a 0x2bae1ad886095d3) (w 0x107a576c44f07ae 0x12456b4aef865e 0x2b5e49785bf07b6 0x1bc247fc41311fd))) (q (q (w 0x22c43754af18b1a 0x23de37888f70afa 0x68a579c54b0de1 0x2bd60de81c1040e) (w 0x2bde21384350669 0x111c08b892f1399 0x2be61d383bd08ea 0x24bc2df80490231)) (q (w 0x2bf6227877695f7 0xf6c57fc0370379 0x196a024c0e70092 0x93a580c5651332) (w 0x2bd429e817503b6 0x24c42fd85f50802 0x16ec325805b05fe 0x38c074892f0b62)))))) (q (q (q (q (q (w 0x93e19f83d701ce 0x94418283a705e2 0xef41df83d70e62 0x16844b74b03874e) (w 0x19d42ad89ae92df 0x26be209860b0f16 0x2c02582c55b0add 0x136427186eb1556)) (q (w 0x2aae20689cd0afa 0x5d40df81d90345 0xc14580caf513ea 0x16c42dd85fb0bea) (w 0x94458180b50222 0x1cc407380e301d2 0x93a581c3a707ae 0xcc2127c3d7060a))) (q (q (w 0xf5449787f706aa 0x195c57e860a960f 0x2c2623a8565083e 0xa9447984a50a79) (w 0x8b44d78a070546 0xcc42f581570462 0x152c378844f0aae 0x11d41d386d10dde)) (q (w 0x280a4d7cb09040e 0x3a44d74b0989e6 0x4c00c81c1037a 0x24ec19f8b0711aa) (w 0x2c0c1d383bd077e 0x17ec57e861a91ab 0x6407488d515ea 0xef419f8b070026)))) (q (q (q (w 0xefc581893b15aa 0xc9246ac9d7074e 0x26be1ea81110772 0x2c0f1807d00ed) (w 0x840fc812f0262 0xb340a189010282 0x1b4437386ef02ba 0x23544d78b028043)) (q (w 0x2c1c226877680fb 0x10dc37741f981d2 0x114c3cf86e70042 0x198406f80ab0882) (w 0x120407480e70b62 0xcb419b83390682 0x1f41dd81f90656 0x2bc05a8b03074e))) (q (q (w 0x122010c8d5021e 0x17dc56b85bf13ea 0xcc419d8a8e8093 0x94405a80af0092) (w 0xe9c01083db06b2 0x23541dc8b0307fa 0x7e62b1853c80fb 0x16ec2fd85f51601)) (q (w 0xbb419845638b62 0x1ba24d7c44d1203 0x2b5e18289d78a8e 0xf6c1ac89af0de2) (w 0x2bc01080491606 0xeec12888d5016a 0x6fa010c3a700fa 0x462024c1bd13ea))))) (q (q (q (q (w 0x47203ec3db0636 0xef457c84750026 0xefa46ac3a7077e 0x1ad24d7c3a700fa) (w 0x8440df40218042 0x21dc16382291556 0x81439886ef02ae 0x100429e82470c1a)) (q (w 0x179457d865f083e 0x16ec32982ff023a 0x17ec1828af502da 0x39c071831b0b62) (w 0x93c074833f07ae 0xe9c39883bf077a 0x93c2098930849f 0xefc19f83d705fe))) (q (q (w 0x2b12127c3a7077a 0xb4c578487783ce 0x201c141876d0a6a 0x6f40c486c30da2) (w 0xefc12780130032 0x1cc407480df074e 0x1db605b86c2849f 0x434010829f049e)) (q (w 0x12a457a424f8aa6 0x21841ad878a9557 0x24ec583807c95e3 0xe9c1de83bf067e) (w 0x2acc198407d849e 0x93e226844f0aae 0x1f603e80210ed9 0xe9c05a82f1077d)))) (q (q (q (w 0x12ac57a407d80fa 0x1e2c302835f0bf6 0x1db60de81c1040e 0x2be649782ff0661) (w 0x91c0f382071589 0x201c12f81bd0382 0x105c18d8af90032 0xef41df840f082a)) (q (w 0x1cc41eb86c3016e 0x843614af9874e 0x2bec05b88d495f7 0x86010807d15f2) (w 0x854578407d8d6a 0x2062578c8610e5e 0x165c3d14819842a 0x1a9c35786ad15f3))) (q (q (w 0x92c3064afb8d3a 0x17b42fe8b0095fb 0x1e5a581c60b0c8e 0x122583c0cf050e) (w 0x2c02585c53d04ea 0x123c32585ed0c06 0x14f42008b02961b 0x2c0e2b1809f161a)) (q (w 0x192c2fa84011615 0x3ac2df85bb0662 0xbfc18d83051606 0xbc401a833f074e) (w 0x2c0e1d383d70e62 0x2c2e17882ff0f81 0xe9c1de8b03077d 0x1bbc58386d09607))))))) (q (q (q (q (q (q (w 0xc2c0c7878a960f 0x23de16688f6961f 0x2b7a588c2a70a79 0x22243d04adf8026) (w 0x2c1c35048899586 0x9dc28c8328960f 0x3c00a81bd0382 0xd451687310772)) (q (w 0x146639883a707ae 0x2c0c28c896f0dd5 0x23b228cc6e700fa 0x540e048ed801e) (w 0x1594583496f801e 0x2aaa28cc07d0a32 0x190c0de860104ee 0x2b741ad800f002a))) (q (q (w 0x106c20988610e5e 0x2c0c03e85190dde 0x1cc41d383d7006a 0x12241bb83288a33) (w 0x17c0214aab8dce 0x166c44a869100f6 0x4bc0c4800b1556 0x544b781fd037a)) (q (w 0x119456e800d001e 0x1b9c35086f102c2 0x37c1dc840d0156 0x1cc41d383d705fa) (w 0x225657c86d68087 0x2c0c03e85190085 0x2c1c0c989d68a33 0x94428c4af98de2)))) (q (q (q (w 0xd4c1ad851a8a33 0xf5c01a85b29627 0x182258ac731074e 0x5c56d4b178452) (w 0xe9c39883bb07ae 0x94456dcb0300fa 0x2e453545198a32 0x2c6603e86a094d7)) (q (w 0x97a58dc5190d85 0xcc258ec16d03ce 0x16341ad8b1f8aba 0x7a40e04b218b1e) (w 0x240e17289029647 0xc14592c54f0dd1 0xf5c594c6d1164f 0xb543ce4b2b874e))) (q (q (w 0x1e1c0b6873f1616 0xf5c01a824501d6 0xef41df833f0e62 0x2cae595879d874e) (w 0x1bac2fe885315e9 0x79c10387890c12 0x1b9c29a8247056e 0x97412f81c1037a)) (q (w 0x2cac0b780130f0e 0xd41de83bf081a 0x2cae39883a707ae 0xbb45858a291379) (w 0x14f2596c0b1074e 0xcec20f84011452 0x11459683bb0652 0x2ac1d38769023e))))) (q (q (q (q (w 0x91414c89950cbe 0x37c28c855304de 0x1cc41d383d7006a 0x2cac53585199636) (w 0xd403e8b191636 0x159439883a707ae 0x158e00b85629657 0x1e763c3816f0f39)) (q (w 0x2cbe18d830515e9 0x1cfa598c2d511bd 0x2bc239fc24502da 0x96c37784130572) (w 0x5bc0b68b150492 0xef41df833f07ae 0xaec5784b33874e 0x97c12386ef0826))) (q (q (w 0xcfc1eb8b3304ba 0x2bc61d383bd077e 0x2bd425488610581 0x18242dc85fd0c3e) (w 0x7041238207163a 0x4c12e825f037a 0x1cc41eb803502de 0x2bc258ec3a7077e)) (q (w 0xe9c1eb803514d6 0x14643564af18e62 0x2c6c5958af10f3a 0xb5c304451980fa) (w 0x1464599c72f0576 0x16d4598873f04b2 0x914075879d0172 0xd45958b1b15e2)))) (q (q (q (w 0x1f41d3873107ae 0x2bc658386c28a33 0x186c2ff872715e9 0x2bd2393c5d10baa) (w 0x6f43048b0f0bfa 0x105439380ee960f 0x5c00a83bb1146 0xf5c01a8add001e)) (q (w 0x1c9e398809b074e 0x190c11786831461 0x2c841ad855f0c1e 0x64c20a858f0b1a) (w 0xeec45188c904ee 0x5c00a896f037a 0x2c0c3938add001e 0xe9c1eb873100fa))) (q (q (w 0xa8c2c647278a32 0x189416048a38abe 0xbfc4518417139a 0x5b458a824904b6) (w 0xe9c1de83d702de 0x92458e8b14961f 0xd45358b0f04ba 0x2c3e39883a707ae)) (q (w 0x9dc16081e70375 0x140420a8a7a962b 0x163c590818b06b6 0x2ccc58a8a3d0f7e) (w 0x1884598873f04b2 0x2e44ca85b50d0a 0x2c3c12280eb0f3a 0xf5c01a807d0e4e)))))) (q (q (q (q (q (w 0x146628c8731074e 0x8ac0df82110a3d 0x195c17f860a8a3f 0x28e2393c33f083e) (w 0x14f43cec2ff060a 0xcfc3938569161f 0x1e7432181f8962b 0x194c29e41f985fe)) (q (w 0x2c7628c87769637 0x2c86117822b0c11 0x2cae20d84130c8d 0x1b9a116c22d162d) (w 0xae45404b17886e 0xc1418d85629503 0x2bbe1958aee8ac7 0x68a599c09b0b65))) (q (q (w 0xbfc18283310c06 0x2c2c3298ae88347 0x9141de83bf067e 0xca259ac305074e) (w 0x195259bc7bf036a 0x2cee2008b39854e 0x2cf64ee8b210375 0x1e1a59fc18b0375)) (q (w 0x2cd25a0c0b902de 0x2cda59acb410b76 0x107c32a833b055a 0x100632f83b90802) (w 0x62c3df8209037d 0xbb41988561133e 0x5b420083bb0636 0x100617f8245074e)))) (q (q (q (w 0xeec0f3831b0381 0x9641538b3b0582 0x100612283a70802 0x15642b0c9010775) (w 0x28a429e84011656 0xbfc31083a7048a 0x2cd45a085b50b7e 0x1e2200c0eb01da)) (q (w 0xd042ba40798426 0x1886156853c8427 0xf5c2008add1605 0x1cc403e8519074e) (w 0x1f40214b35963a 0x2c0c59a80170776 0x146439883d70802 0xeea021c3a7163a))) (q (q (w 0x2c4412d4317862e 0x1e74585824903f2 0x26541df8401874e 0xe9c2078415139a) (w 0xf5c01a831705fe 0xc5a58ec3a70e62 0xe9c1eb8b1d082e 0x1b2a18bc0430a32)) (q (w 0x2be436786cd12ea 0x2b740078015037a 0x1f456e800f0d02 0x103418b8b030772) (w 0x10e28c8043082e 0x10e021831715b5 0xc5e2cb85950e15 0xc9a200c3070801))))) (q (q (q (q (w 0xc1c5854519805a 0x1b3e1ed859585da 0x2bfa4bac54b0dad 0xb40de4adb8062) (w 0x2b6e56d83db0066 0x1d1256ec5a10dcd 0x1bac56e8af9962e 0x10c3bb84490dde)) (q (w 0x2c0e1a0852295ff 0xff432d8343154d 0x2c0c1984aa795b2 0xd0444e4b0386fe) (w 0x1bc42cb86e6963b 0xef455083be8b2f 0x113422783a7166b 0x2cde3bb80430892))) (q (q (w 0x14f4115855f140d 0xcc0b68255037e 0x26541ed8adb009a 0xe9c4f283310b2a) (w 0x2c405c844f089a 0x17c0054b3b85da 0x20448e80951687 0x8c419a8691072e)) (q (w 0x196c5538337044e 0x4cc0978b3b0776 0x2c5c0b080fd03fa 0xe9c37386d10d42) (w 0x113c22684490882 0x10c03e8b370156 0x2563778aff0eee 0x16b257fc5b307b5)))) (q (q (q (w 0x1c9c32b83db01d6 0x28a393c33f083e 0x3ac1ed4b3781d6 0x28bc2da84011677) (w 0x24ec19f87270892 0x143c5a083bd077e 0x140a200c3a7048a 0x64c51e84b1042a)) (q (w 0x101c29e8a290ca6 0x1a141d38245065e 0x14f41568654865f 0x9143df84b10c96) (w 0x96459c853c8cab 0x19540c981b50c96 0xd641aa835f064e 0x1956334824508a6))) (q (q (w 0xb744ee87d504b1 0x28f426b84b109ee 0x28a432984a10326 0x101c197853d0a26) (w 0x18ac2dd89950caa 0x91417580b1000e 0x161c2584727874e 0x24023eac193147a)) (q (w 0x2654393844d089e 0x26541d386548e4f 0x2ce62c289d08cab 0x2d1613e827b0326) (w 0x19545a283d50641 0xeec1fe841f0676 0x265432f85530e4e 0x143c5a080430802))))))))) (q (q (q (q (q (q (q (q (w 0x107e04a83a7048a 0x28bc4e682ed0775 0x26542da841f088e 0x2d0402184010162) (w 0x2541d382450a1e 0x15ec21b8708812b 0x2b6426f44018a8e 0x9245858afe883f)) (q (w 0x215c2584655874e 0x1924330818f08a6 0x1c9e323861b0f16 0x192c25881b5064d) (w 0x6e40da821695ff 0x18b430782db064e 0xd841af844f15fe 0x2c5429e872706aa))) (q (q (w 0x96c0b682b90ad2 0x106c20b865504ba 0xe9c1df893b077a 0x8ac114839286c3) (w 0x19440c68327037e 0x186c3c58307009a 0xd5428c83da8727 0xe4c328c3590a33)) (q (w 0x195656d816d048e 0xae458a85190725 0x2b6c0b6865504b6 0xef420d841706c2) (w 0xd861d383bf1276 0xaec1038b070ed9 0x6f40e08539048e 0x5bc009825d04be)))) (q (q (q (w 0x24ec20d83610002 0xd861d383bd077e 0x17ec2d98b2f07b5 0xe9c12a8adb0b62) (w 0x2b821c9c0b10172 0x2b6c2da8b2b0b66 0xeec05880b9074e 0xd841d382550726)) (q (w 0x28a4203853c8727 0x2e42d983db0b2a 0xd841c983a70162 0xe9c32889e88727) (w 0x95c3d588ff0426 0xe9c1dc839315b6 0x1f4021809506c2 0x19dc3ef84de8a33))) (q (q (w 0xd043218307009a 0x146422384430aea 0xe4c56d816d04ae 0x10c04a83610772) (w 0xf6a1c9c3a700fa 0x1754077c35901de 0xe9c4ca80070662 0xc9228cc0b10172)) (q (w 0x146432ac307009a 0xe4c1dd83fd0836 0x254021807d06c2 0x16fc57f4361874e) (w 0x1c9c075835506be 0x15a458a853d07b6 0x105c20d816d0572 0xefc3c3893b04b6))))) (q (q (q (q (w 0x9142878b41077a 0x2abc5954393874e 0xe4c05885b50772 0x2d041d382450a1e) (w 0x64c12b8b3c8ad3 0xcbc29e864b11fe 0x2c42da85bb080e 0xe4c4ca824f1682)) (q (w 0xcbe1d382450a1e 0xae41168b3f0c19 0xdcc2ba815304ae 0x114c19c83410902) (w 0x8b633482450662 0x5b40dc841f0ae9 0x6e6195824504b2 0x62c3df82090375))) (q (q (w 0x6e412b82bb0c1a 0x216c325853d0ab6 0xd641aa835f064e 0x15a41dd832f045a) (w 0x16d433c824f0bc6 0x2c44ca85ad0b76 0x254021807d0726 0xe9c122850f1682)) (q (w 0xc6c580409586c2 0x1a9a0dcc3db10fe 0x13cc58d420993b6 0x18d42fa422d8b06) (w 0x12401983da865f 0x17d41838361809a 0xe4e00086510c86 0x26c2fa86010371)))) (q (q (q (w 0x16cc2b183da8373 0x6e420fc017074e 0x5c17683930c86 0x1f457841b9874e) (w 0x3ac44f4563812a 0x15d64eb86f08ad3 0x27a41ac835f10b6 0x93452b85688b07)) (q (w 0x16cc17885be8b67 0x6f2393c3a70ca6 0x27b42df80190026 0x1db40c987268edb) (w 0xe4c32183310e4f 0x24ec2c1844f074e 0xe9c1de83bf067e 0x295e0078328913f))) (q (q (w 0x16420c3c4ed030d 0x12bc27885390f7a 0xf6a276c19310b6 0xb3436447bd93f2) (w 0x15d2200c4010a8e 0x1ef41d383d510fe 0x190a364c017074e 0x16542d9865305da)) (q (w 0x1b24227844d074e 0x165c2004af1913e 0x10060d880950de2 0x3c316851f05b9) (w 0xd0c19d86690496 0x114c13f827d13e6 0x21b41ac83d513d2 0x10040c984ed13da)))))) (q (q (q (q (q (w 0xeec20683fd0ec2 0xe9c2cb86f10d92 0x15942b1889f0882 0x6c40108043012a) (w 0x1b2619d8a568803 0xf6c2b2865b13f2 0x113c2268095113e 0x158c1dd80430802)) (q (w 0x295e1d381b10aca 0x195432d86c913e5 0xeec200844f089a 0x15942b1889f074e) (w 0x6c40108043012a 0x6dc0da81f08d93 0x189430782bf0652 0xb541a283430676))) (q (q (w 0x15a432d8b450316 0x227c364809d13da 0x1004227844d012a 0xe9c2b285630776) (w 0x6c40218a5707aa 0x5c57887bc83e3 0x158c44f83a703e2 0x6c40218565012a)) (q (w 0xafe47689f283e3 0x10060c989ed10da 0x254021889f03e2 0x6c42b285630042) (w 0x25400b89f283e3 0x1b3a364c1b10042 0x158c1d386c901da 0x10c0f884430aca)))) (q (q (q (w 0x236429e46c98362 0x1e7431081f88d9f 0x2742b483db05da 0x158c1d386c901d6) (w 0x7c422184490aca 0x2ea0fcc1b10086 0x1b0a310c9ed11da 0x1b260c989f111ee)) (q (w 0x182c34185c90c42 0x103423984150c86 0x2541d381f90776 0x111c2b285630042) (w 0x10c0f884430892 0x1b243b641f98362 0x190c1c989cd0d06 0xefc2068473082a))) (q (q (w 0x2541d381f9077a 0x112422385650ac6 0x6c402181f10886 0x274367856883e3) (w 0x5c3b685bf0316 0x28bc32483930c5a 0x110c22484470662 0x25402183a705da)) (q (w 0x25401081b90362 0x6c40218443088e 0x5d60f6817483f3 0xe9c0fc89710ddd) (w 0xa9430341f983e2 0x17b42f9848f0a7a 0x101c54a88ff02ea 0x5c2b180210372))))) (q (q (q (q (w 0x2543288adb000a 0x5d61d381b10086 0xf6c29e831b1619 0xe9c20f809b013a) (w 0x5c0d880950042 0x25402181b9080e 0xc6e0ba81b10042 0x5d418d8b3315c1)) (q (w 0x6c401080170086 0xd641b04175874e 0x17242e5860b0be6 0xc6e00280010176) (w 0xd643ce893d13d1 0x2ccc4f983db013a 0x186c2de80ee86c3 0x5457a85fb0c02))) (q (q (w 0xc6c1b08003001e 0x1414115852281df 0x106c077431b8a36 0x158c0ba83bb07fa) (w 0x10c0108095074e 0xf6a077c1f90362 0xe9c0bac0ed060e 0xb74151857086c3)) (q (w 0x101c29e864b0c5a 0x7bc4c442dd93d2 0xb7422687ab0f3e 0x2744f685690316) (w 0xf6c1ac836113e6 0x25402183a713f2 0x3bc0fc81b10042 0x7c437780170772)))) (q (q (q (w 0x106c377409d85da 0x28c216ec3fd13d2 0x25bc503858b045e 0x14f44f9824b04e2) (w 0x6440c586830b66 0x173431086430c92 0x93c2ab841b1656 0xff40108095074e)) (q (w 0xb7437781b10086 0x7e40f881b10086 0xe9c077809d0776 0xd5404e832081df) (w 0x6c402180ef06b2 0x3be2ad88c0813b 0x2b6c57385f313e9 0xe9c05d89f30b96))) (q (q (w 0x2ee0d88021012a 0x5c05d8ac70eed 0x112404e83a712e2 0x158a05dc1b10086) (w 0x8404a80bb0802 0x223a05dc09d0362 0x3f40b0811f008a 0x1b4435086e7050e)) (q (w 0x113422781b90d86 0x10c04a80210eee 0x2ec04e80ab0362 0x6e606f887e8177) (w 0x8415f41f9823e 0x27b443681b1012a 0x27605d809d0326 0x114172892b0379))))))) (q (q (q (q (q (q (w 0x99c08f816b1002 0x1b9c0b080cf04d2 0x211407b87770892 0x1a8402186d1050e) (w 0x6c404a86c30042 0x106c49d85828043 0x1bbc04e83bd082e 0xe9c0d8804303e2)) (q (w 0x190c39340bb8042 0xe4c05d844f049e 0xef41df893b0836 0x10c1d386ef0042) (w 0x2740f881b1012a 0x10e08482828043 0x256108820d112d 0x1a8204ec98913d1))) (q (q (w 0x3de36180bb925a 0x22d20f8c2450a1d 0x2652138c9e906aa 0x134c24d42bf83e2) (w 0x11c19342dd82fe 0xd8626981ce808f 0x134c0bd84e5093d 0x10061b9878a8727)) (q (w 0x1ad4266887f0dd1 0x3a41dd82eb0936 0x1a84055897d0da2 0x3dc01086b502fe) (w 0x256a20fc751074e 0x2654480449f8eb6 0xe9c2a586d103e2 0x1ad4055849f0d86)))) (q (q (q (w 0xe9c223844312e2 0xb42287c6ef0042 0x4bc0a4813d0562 0x18c06f800b00ee) (w 0x7e443f806900d6 0x5644fe85470dd2 0x2ac22083a705ba 0xbac1c986e70b36)) (q (w 0x101c46b89e885a3 0x7b42b942dd8a62 0x78a2b1c2591446 0xaec304820510de) (w 0xb742b182b70572 0x16d417685470dd2 0x1dcc058824503e2 0x5c1c982d10bae))) (q (q (w 0x1ad41d383bb05d6 0x1bac08686ef0042 0xb46378841f0a1e 0x194c0cc84f70961) (w 0x159c13842dd9452 0x182416e853d080e 0x16d42dd8a230572 0x1b4412281f106e6)) (q (w 0x2c400b82ed0a96 0xe9c1dd849f0d86 0x1ad437780ab05a2 0x107c378850f0042) (w 0xb344a342718ea2 0x8435a80ab05a3 0x16ba16ec3a701ee 0xa1436883bb0b2a))))) (q (q (q (q (w 0x110c3a880af05ba 0x3dc35080210d6a 0x1e8c37342dd874e 0xe9c07b82dd0b2e) (w 0xe4447040f784e2 0x101e174894285bb 0x1baa20fc2670f8e 0x1a4416e841f0722)) (q (w 0x1bc42b2814f02be 0x3ec337800a85bb 0xf3416e83f301ea 0x158216ec4710aa6) (w 0x1b440f88391932a 0x2ac16e86c30a96 0x8435a83a70766 0xef216ec7510de2))) (q (q (w 0x175c3b981f10722 0xe9c223844305ba 0x43413884410042 0xd2c2bb42dd81ee) (w 0xba41b58805066a 0x1da4244857b058e 0x1bc43738441162e 0xb74138859701ee)) (q (w 0x9c61d382be81ef 0xa215fc8a71319 0xa1458c42dd80da 0x133424d436b850e) (w 0x107e25381a08723 0x127e35380b70d8d 0x532287c2cd1291 0x1b2a111c5910446)))) (q (q (q (w 0x2a2b0c6ab016e 0x13c42c8456380e6 0x46c52988da8ae7 0x1b4435080e9016a) (w 0x105423a841707fa 0x1ad22c1c0f7088e 0x2ac2d9c2cd1292 0x105c01085830dde)) (q (w 0x2354350458381ee 0x87401f801a8b7b 0x1b4174884f0296 0x1cb401488010272) (w 0x3ec005806902fa 0x33c0ac83f301ea 0x16ca00dc6bf051e 0x16f400d8029819e))) (q (q (w 0xecc2c183bf05d6 0x842a983a7079a 0x3dc20b84710882 0xfe0bf8a2a8037) (w 0x1a8200dc54b0035 0xff44f483591026 0x4e637780f70836 0x2b94282414b912a)) (q (w 0x19ac10580b5015e 0x19a428d8aa7077e 0x114c19d833f0cc6 0x204426c83590cb6) (w 0x1e3457d857d062e 0xff420683a7059a 0x52c2b2801b01ee 0xc9a09cc01b0272)))))) (q (q (q (q (q (w 0x1bba0a5c3db1076 0x844f4841b0052 0x4e400d80f707fa 0xe9c067814a8037) (w 0xd5401085d702b2 0x6e09c801b06b2 0xbac014c17f0721 0x6e2a5801a8273)) (q (w 0xff420b841b13d1 0x876408835901ee 0x24200dc01b0d85 0x105c373431780fe) (w 0x4043be439181ee 0x8e411f81e28203 0x15a41558b3687e7 0x9741df80190b6a))) (q (q (w 0xe9c0f8824504e2 0x3a44d742ab8bc2 0x1bc09881e28b07 0x16ce16381430282) (w 0x105432382ab0da1 0x3dc1fe8447139a 0x25d42dec54b0036 0x19a44ca83be8b97)) (q (w 0xff44f48453067e 0x197c15586588b9b 0x7c41fe85cd15de 0x16f42e585e1874e) (w 0xe4600d80f70722 0x17322dec5ed02e5 0x2abc19483210062 0x173601086b48b97)))) (q (q (q (w 0x1e1c2d682bb0b79 0x172c1dc82f1133a 0x106c1fe89e906aa 0x27a41ac83db01d6) (w 0x7c423883fd0042 0x1dd410e841b074e 0x8761c880f70036 0x178220fc41f0a79)) (q (w 0xe4423880f7043a 0x25f200dc01b0eea 0x153c38b40f7819e 0x6e00d86f0843b) (w 0x1b421c8c33f077d 0x2afa1b5c6c306d6 0x11b419a45bd82b2 0x4e444645cb88d2))) (q (q (w 0xe9c1dd85e187ae 0x7f609781fc8be7 0x1a82303c5590811 0x2dc5354621816e) (w 0x2c9c1eb4651806a 0x197e56b83d68cb3 0xeea00dc01b074e 0x6c37846639656)) (q (w 0x19be27b85208037 0x1afe163887103c5 0x15a4363c20d0341 0xbc419246c993da) (w 0x1c9e2098b0e8d9f 0x282c49783530661 0x43c05a847f114a 0x1cc4350872d8892))))) (q (q (q (q (w 0xe9c00d87b90892 0x1db63cb86ee8eb7 0x289c17889310d41 0x103c1df833f0892) (w 0x6c1d3875b077a 0x1df6497824e8eb7 0x1e5e2e680ab12b5 0x20040f1817704c9)) (q (w 0x42414182e505c2 0x31c06b800b0356 0x1a842c186d112fa 0x35e36185cd0f2e) (w 0x16fa170c2b70f91 0x16bc05780b5060e 0xe9c3bf87978b06 0x1e7600d824f0042))) (q (q (w 0x93c3ce87970d39 0x6c1d380d706d6 0x2ac16886ee81af 0xa0c0848780849f) (w 0x25ec3e381a505ca 0x6ac02142d19392 0x29405381488087 0x5dc48180430016)) (q (w 0x5741668a2b0046 0x1bbc2c186d105a2 0x173412786e70d42 0x1b0c06b84410eb6) (w 0x1dc1cb8096814b 0x107a0e1c1770386 0x9ec13e858505ae 0x9ac0e281c2849f)))) (q (q (q (w 0xcc419b83350106 0x70e005802b0b7e 0x4bc0e1817d04d5 0x5740a181410266) (w 0x2bc05a82cd162e 0x160c37386ef0156 0x113c22680210efe 0x2941b586c30036)) (q (w 0x2963ad85cd01ae 0xaa429e84a30ca5 0x206206bc5570b12 0xe9c1eb858906b6) (w 0x50407585948283 0x16241ad864301ae 0x106c20983bf07ae 0x155c39787510e62))) (q (q (w 0x99a06bc01b074e 0x37c14181a51002 0x1db4397873105a6 0x5064c586d10156) (w 0x69405382b503c5 0x240c02182830016 0xb44515802302ee 0x1f1c48187988047)) (q (w 0x1cc406f80230596 0x1b440a080d70dde 0x6c350898b06d6 0x8e36180a50b9a) (w 0x1b42052c65301dd 0x7e405240a781ee 0x2aac26e8045140e 0x11042c085a50dd6)))))))) (q (q (q (q (q (q (q (w 0x159422486e702c2 0x296227844d0c86 0x7f207bc06312c1 0x754052414181ea) (w 0x1a40fc86e90272 0x81407b81410016 0x1eac2b78801081a 0x154c1d38949056e)) (q (w 0x2acc37381610882 0x6c22480a70aae 0x1734067876d019e 0x1b0c01180210bae) (w 0x1cc406f85bc814b 0x5842a983cd0766 0x29e05280230b9a 0xca4348838f0a01))) (q (q (w 0x1ac18282150d06 0x289c4308643008a 0x104c1dc811f07ae 0x1cc42f980df1566) (w 0xe9c2ab872f01ae 0x842eb801b014a 0x29e05385cd0046 0x8c053850f0ddd)) (q (w 0x17841df40238b9a 0x173401180ab074e 0x16fa011c6c3014a 0x8440d0400d801a) (w 0xefc0078324814b 0x10dc0a040a785e2 0xbc451940d782c2 0x2bc05a85be81ef)))) (q (q (q (w 0x70e400826a8273 0xc920e2c4fb0b15 0x75618383db005a 0x1c9a0fcc33b0651) (w 0x26f20fec3a70aae 0x11441842058c96 0x14640ac833b0652 0xe9c0ea83bf0156)) (q (w 0xa2c00d844d0046 0x18841df42a9821a 0x82215ac023074e 0xecc05b849f02ba) (w 0xaa4368420984a2 0xaa61d383bb056a 0x96215ac0ab1355 0x168410442cb83da))) (q (q (w 0x1aa2104c0b70d56 0xb9628d84f30a9e 0xdae2d083950911 0xca40228771023d) (w 0x2ac0ea85190676 0x3f40b083bf0776 0x1f458c86b30d6e 0x8c01083a70552)) (q (w 0x1f600d844d0892 0x75648187ed03c5 0x402154c21f0726 0x1ba4005896305a6) (w 0x52c2a788990182 0x1694593848906ee 0xe9c2b282a90dd6 0xbac00d85810aa6))))) (q (q (q (q (w 0xa2c0b080fd081a 0x52e2d086ee8203 0xcfc22481010cb5 0x1f400d844f089a) (w 0xb4c55b41018882 0x14f4559819a8553 0x1d4412982bb0572 0x6c1d385570f56)) (q (w 0x240c0a4419b8046 0xbac0058393025e 0x107e0b089b101fa 0x107c38d80d70015) (w 0x35e03481611362 0xe3c453854f141d 0xf6c19380d713ca 0xad44ca8595008a))) (q (q (w 0xe9c3a880ab0162 0x3f408680230036 0xcc417682f10516 0x4040cd844105da) (w 0x6c226844f00fa 0x35e00d84490dce 0x1124227844d1541 0x9240fe41018036)) (q (w 0x35c368419b8b2a 0xf6c3be86a081af 0x2acc22682f10336 0x14720fec3a70aae) (w 0x35c0fe42b589f6 0x2ec00d802300fa 0x2ee1d3802301ae 0x40605d810100f9)))) (q (q (q (w 0xf6c242802d13a9 0xf341d9859507ea 0x113428c8553074e 0x10dc0ae80b100fa) (w 0x24b435387510d5a 0x35c08080bb074e 0x8c220801b0892 0xce41a082e483fb)) (q (w 0x1d4421b820903fa 0x1f42208553079a 0x1ab400d84490d4e 0xe9c0118101125a) (w 0x1ad436880bb01ae 0x16d4595407d8042 0xefc1dd80b10172 0x35e102865a8177))) (q (q (w 0x1f603e83a70cb1 0x1b42080c605102d 0x104c0cd407d80fa 0x289c2ab8ab30176) (w 0x7ac0b9419b874e 0x82612e825b03fb 0x93c13d86031671 0x9141d383d5060a)) (q (w 0xb9619d8320849f 0x3ac2df80f70662 0x8412783db014e 0x8c03e83a703e2) (w 0x29e00d844f089a 0x163a06bc24501ad 0x2aea052c7bf014a 0x1e4304808f03ce)))))) (q (q (q (q (q (w 0x17405282d705aa 0x35c19d83450652 0x179c2e185fb02aa 0x16d42d685b10b8e) (w 0x841df80b904e2 0x66c1828a27048a 0xe9c0f887650036 0x1f4011873101d6)) (q (w 0x3dc2df82048043 0xc14010807985e2 0x7c4122801b144e 0x1cc40758765074e) (w 0x191a010c07d0046 0x273420a840f0556 0x6c1d38a270042 0x29c03e80231316))) (q (q (w 0x113422780f68043 0x7c41dd801b011f 0xe9c01083bd0162 0x1d92052c02300fa) (w 0xeec1de80a5165a 0xe9c0f882450042 0x6e03e80230036 0x1a02010c0fd12e5)) (q (w 0xf5a011c00f002e 0x1f61d387310e5a 0x854052c1ef0579 0x35e1d3887e814f) (w 0x15140aac01b0dd9 0x7c60bd88088337 0xc82102c4630669 0x134c24c424f867a)))) (q (q (q (w 0xb3443442ab89c6 0x8643e389828677 0x9ca1a2c1d303ae 0x18c0054273882e) (w 0x1ed424c441f80d2 0x143e3fc8498893f 0x1466067880104d9 0xd1620f817f0689)) (q (w 0x1fe215ac8c70569 0x9624d8499004a 0x9a220fc4f313bd 0x16f60bf8595804a) (w 0x170e0aa83b309aa 0x29022e3c1990959 0xe9c1dd45cd89b6 0x170e2e186c28bc3))) (q (q (w 0x254a2f9c0e901ad 0x2804508462187e2 0x170c14886ec8cb3 0x45419445c38036) (w 0x170e2e186c28d07 0xa3c4bc84d30689 0x1a7602b8326868b 0x12ca359c04b0231)) (q (w 0x8640d744b389e2 0x3d43d9800a8433 0x1b9c1f8816101f6 0x6c0d8829502aa) (w 0x18c3d7812281f7 0xfc43b5816100d2 0x2ee07b80ba8d6f 0x55407d86b70dcd))))) (q (q (q (q (w 0x3ee00d81b1052a 0x35c14ac5410dd1 0x106c209878a8d6f 0x5cc00c83be8e4f) (w 0xb5c396c5b90bda 0xae415d8a350fea 0x2dc2a286d10e72 0x5542cc86a10de2)) (q (w 0x1b9c2e181b1074e 0x1d5c38f40fb81f6 0x22fa07dc01b01f6 0x137a38fc27d041a) (w 0xd43e64757950e 0x9bc20b875114d6 0x1b423adc6f10b86 0x1bc44d0875b04e6))) (q (q (w 0x105c2e183a7125a 0x27da3adc0fb0dde 0x110c05d47658716 0xa5205dc3a7088e) (w 0x3ac1d380bb0e4a 0x1adc2a586d101da 0x1d6c37780fb0b86 0xb8c3f640bb82aa)) (q (w 0x1ade1cd848c81f7 0x6c3bc86210d41 0x2ee0aa80bb0362 0x4fa310c46512b1) (w 0x834396475b8266 0xaec3fa8a3504fa 0x91407487390572 0x6c41d3819b0da2)))) (q (q (q (w 0x1bbc2e180bb016e 0x14fc13986f08177 0x1b9c0cd86d102aa 0x1f0a05dc6ef0176) (w 0xbf4259419b833a 0x1cb61c283308967 0xa8c3b6c1eb1589 0x2ec3aa81548efb)) (q (w 0x554224875e8eab 0x1e063aa80bb0aca 0x1cc23cbc38d064d 0x151436847818f02) (w 0x29ea3cec1550f33 0x1d544ca8365139a 0x167437580ed0b86 0x55405d879d0f02))) (q (q (w 0x103c1b280f68f47 0x1e8c1d383bf077a 0x1e0407680eb0dd6 0x1d5405d81550b3a) (w 0x2ec2b2875f0f3a 0xe1432d40bb82aa 0x196e29f86f082ab 0x1d562a086e91252)) (q (w 0x1b9c1f8876f0aa9 0x1a842a981b10ef2 0x1ce23aac0bb0eaa 0x1d5405b875106c6) (w 0x2ee3cc85c30176 0x1cfa1b1ca630341 0x3b457145c382de 0x1d563ea83d68e7f))))))) (q (q (q (q (q (q (w 0x1d523b7c3830651 0xe9c35a8295060a 0x37c44447558176 0xe3443e478187b2) (w 0x196c3aa87988f3b 0x1ba453a86d08eab 0x14fc2a085450de2 0x1ad436188730dd6)) (q (w 0x28fa05dc0bb0eaa 0x112403e475580b6 0x1e8e25c86e880fb 0x12d401384b90dd5) (w 0x150437480bb0766 0x2ee43986c2804f 0x61e24b81870935 0x1ce23d9c17f0555))) (q (q (w 0x1ba23dac7f503fa 0x132400d47bd897a 0x14b23e1c0270dda 0x264c28387c98472) (w 0x60417d834d068e 0x12f437482ab092e 0xecc27187c30d6a 0x9c376801b096a)) (q (w 0xd1e26186ea8557 0x9c376801b0556 0xaae11d8850804f 0x1d9a1a6c1890965) (w 0x132c24c42e385c6 0x1f0e07e81248ecf 0x9623eac4eb1389 0xfc44b247ed8b86)))) (q (q (q (w 0x200602687de8ff3 0x1f5a404c4c7142d 0x13d45374811886e 0x205e0b682589027) (w 0x222a40cc04d037d 0x12fc5234831896e 0x1ff60cc87fc9077 0x23ca364c0050d91)) (q (w 0xc1c0d1484585aa 0xb3406d82668347 0xf0c2488554909f 0x167c217857707d6) (w 0xb4614282d08923 0x1f020a0c0c10281 0x1c4a3e0c38500aa 0x472428c4c70982))) (q (q (w 0x113407b486980ae 0x21be0f7851c90db 0x756481888303a9 0x131c19087c10649) (w 0x21c653685048f83 0x972439c1330291 0xe5c244488382de 0x1aee26486ba872f)) (q (w 0x1ee452f834d0b1d 0x1fbc3b348898892 0x138c21b857e8fdf 0x12f4384488b8b42) (w 0x1b6e26186da911b 0x972365c4c30d95 0x39c1ec488f8492 0x138c3f78788912b))))) (q (q (q (q (w 0x3243c747898996 0x226601386e28fdf 0x2bd244fc9c308fd 0x3640a148b582de) (w 0x153c36848c180da 0x235e040814c91ab 0x23660f681e50a45 0x102210dc21b03c5)) (q (w 0x102622683ad0aba 0x298246dc24704b5 0x3a43a484f1149e 0xd8a47bc0e91572) (w 0x1fec151820d0096 0x1e1c13d827d13c6 0x1b0c1b1c0e9048a 0x23fe46a81b10942))) (q (q (w 0x1dea480c3af1421 0xd363f3897f069a 0x9143c388ef06c5 0x276435848ef81d2) (w 0x128447f89e311de 0x32441246b191aa 0xf6416b8900904b 0x23be074874b12fe)) (q (w 0xd3622480e90699 0x85a358c6b10d41 0x83c3ec84fb1402 0xb0430f85b905ae) (w 0x112445184c30716 0x112439a888891ff 0x240601b83dc9113 0x1f5a495c0ed04fa)))) (q (q (q (w 0xd9c19a492d887a 0x250e261851a927b 0xf244a3c2f70669 0x19b41ad88f092a7) (w 0x46a478c3dd0ef6 0xfdc423495b8096 0x211e02d84c70d02 0x256a4b0c3390649)) (q (w 0x85439a495b81ce 0x2596478877b07b2 0xf2417584c30649 0x284421e8a53006e) (w 0x9f416b86e30dd6 0x9140748027146a 0x1f3e21e87ce92e3 0x2c840e08115116d))) (q (q (w 0x64426285c30b6a 0x28d413e82d50dd6 0x91407480ab12e2 0x128437680ad0166) (w 0xd3444586e692e3 0x1e24373488b899e 0x11244784789887a 0xb5c371888b0f12)) (q (w 0x3a42508027146a 0x1b0c05989710a26 0x267a358c8d50d62 0x2404477478982da) (w 0x1ac2445c0e912fe 0x9143c446b18a82 0x23be2a386f08f13 0xe3c02346b18d62)))))) (q (q (q (q (q (w 0x24061d683d8808f 0x1ac43504971889a 0x16b42e480bc92e7 0x2f400a8258817b) (w 0x25d61d78a5a8b93 0xf624bcc15b0b65 0x25ee05e8b33075e 0x1efa4bec09b0179)) (q (w 0x25ca4c1c2d70316 0xfb4449498b81a2 0x224e37389731316 0x22ba049c07b0125) (w 0xf4411648af81da 0x157c479827b0b1a 0x22bc2e185bb05aa 0xe6c19a498b848a))) (q (q (w 0x23f630788fc931b 0x172612285c90ff5 0x10e42e584071259 0x24b629b83d68873) (w 0x2a4cec53b0e49 0xfb44ae40438086 0x64c182881e92bb 0x212c1698572903f)) (q (w 0x26860748a610ae7 0x1baa2bdc42f0af5 0x11041ee47a38f46 0x18324d0c0e91342) (w 0x9dc39a49ab85aa 0x26be42c873d0e4a 0x21de05e887712dd 0x22bc4ba82d50fd9)))) (q (q (q (w 0x273c36147ed848a 0x22bc46f85c29363 0x9144ba87ed04b2 0x1d1621e87448fdb) (w 0x1baa46fc23b03c5 0x27b405e49bd8e8a 0x9144578a450326 0x270e0c987fb11da)) (q (w 0x275a4e2c2cd0d85 0x25d405e49c39386 0xadc01389c29393 0x1bc44e28775098a) (w 0x26f64da86b5137a 0x1e8442982ad05b1 0x214c2998780855b 0x1b444b9829f0dd2))) (q (q (w 0x13142a982510fda 0xe2c59389e0853f 0x1b44375843d01a2 0xadc22487ed053e) (w 0x26f435a86eb098a 0x1c9214fc9c50e8a 0x2b0a3a2c8530a66 0xa7c4da47818326)) (q (w 0x1fb64718830853f 0x287214fc29f0dcd 0x284c21048e389e6 0x26d6028892e8843) (w 0x2702028c0511035 0x25cc37449bd80f6 0x1e8410682ac9383 0x8ec4c942ad9586))))) (q (q (q (w 0x1a4437484cb0a5a 0x2664278838d0e4a 0x138c01389bf075a 0xddc23e840d113e) (w 0x144c470844908fe 0x8ee238829f0aca 0x227e2c482150a01 0x1f7c190805505e9)) (q (w 0x76444e49bf8716 0x26fc182831b0a0a 0x182c30d86310cf6 0x2382282c38b1406) (w 0x16a24dfc5650fb6 0x8ec2a989bf0b02 0x238211dc471053e 0x112422384430a0a))) (q (q (w 0xa7c01385650476 0x1dda11dc6b508e2 0xc6c33d85b113da 0x195402a81b7060a) (w 0xcfc195882d0642 0xe2424083430a46 0x1594505844911c2 0x1ad4238829f0476)) (q (w 0x19f211dc6b50992 0x1a0418d80550cda 0xf2428282eb0686 0xc1417f83ad07a6) (w 0xe2c23d840d13c2 0x657 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,224859053506566),(13,66527433515093),(14,7969822190145161576581),(16,8302007711856162185364),(17,508963939007242245),(18,127557577244821),(19,16979255381),(20,127006747828393),(31,103366375415977),(32,126457663250575),(33,7010591510957722321028),(35,508963937195270151),(36,88255421988844984502124548),(40,238713322386694149),(50,6789122479188201316485),(60,2576118585124475645575046105284614),(62,4685909891720541315093),(67,67102983767830900373586054),(71,38386900045998382567800838),(73,7674566190327542120583),(74,69827377356839),(78,237713202851774116047855476780),(82,490925898380771374),(83,4095668111361614233652),(93,139104932995124),(94,3099161102320341663748),(95,3099363781346339233798),(107,56630687997974),(110,959367338091946117),(119,563003834994483255),(123,3320796782121629925382),(125,1148539963320828054),(128,283758665985802284),(130,14295687315),(133,999917878962151559),(156,1842018978516606982),(160,999920074293977235),(165,141303419248764),(170,37480869804610860333277262),(186,47834259185671),(195,9335097444174803566724),(205,255033179546521786635035754500),(209,27204041017110589860069415),(220,83020040822866),(225,99517480599700),(226,572024230469156911),(230,563017029805056045),(234,8191178622027588354193),(239,220455974060076),(248,139103791587497),(252,468425493705162760),(253,1135039063063625924),(254,1315084628981489668),(255,1067474069577007252),(256,3542193746401240399948),(258,123710025187532),(260,10773137257317103992836),(263,30239925592079),(265,563000536124137532),(268,1035927981732978822),(269,105015844151468),(270,139650258681958),(271,8191183131675536392342),(272,84023517582450822507331602),(273,633902377990588238711661789334),(274,8781474434586324025489),(278,122106193763040056035655730),(285,76472417160271959931150368),(295,490949539155984452),(312,15089828512194930057237),(313,4686035998007800537143),(329,136901614051380),(330,2039910),(335,77380587516760990008942679),(340,455617248347785985701014192191),(341,8892267488468502978696),(342,96114288641321681025744950),(345,1135011022027194523),(346,4686022496006420889647),(350,274751466596843564),(351,727940178971584252433408524311),(355,16980091054),(357,490925348289396781),(359,16980353230),(360,1139511323186765972),(365,174830805049398),(366,7231862348606625349765),(367,45633893752854),(368,130304812490874),(369,17114325164),(370,468425493705179204),(377,382851053470777349),(392,139104396050596),(393,2089231806845364757556692634509333),(395,6494042131851214160008),(397,7423673909982550660257605707481129),(405,2375230831742584792353086648069839750506897449),(407,2662693),(408,224306412503116),(413,1139511872942538905),(418,1139543209023971481),(419,16107118697),(422,70126220505421030774726681),(430,38387453479846891496267846),(432,8892159402627806052516),(433,30830818381368988665061396),(434,69826572378191),(436,9445746396616225054880),(437,76473450434700800018735264),(441,563000534513369133),(442,8781650092566125265041),(447,1837530776884428881),(456,418881500093194260),(457,132504305901737),(459,77379554490089513927573649),(472,14351972260597132320786),(485,8302007727800557535380),(505,132503634845865),(512,2535529008627396288674104045092910),(513,3542193743102302847003),(515,1153061708514443439),(516,572007736318550042),(517,123709958086810),(527,4685981958661636636759),(528,4575211414528975290444),(537,77380587521269540660576461),(540,1153061709319905493),(554,4649007398023202455628),(563,14967038156),(583,26106183779),(584,1139547610023633080),(585,1049457474728665236),(591,9298240004616753610916),(601,1044962118283944007),(616,1153058409979510968),(628,76473450268042321884119180),(630,633902377325937933076073472041),(642,171522918254257457842152859605641447702569),(647,1044951675004289156),(652,828761848916770969),(655,34156139369251540314693640),(688,8855247886883912065045),(689,95117554851974),(692,47832917008403),(697,5192928275054083547768540738609174),(698,1032294),(701,1153060607929000124),(703,77380587593334832286630057),(705,391859900516605972),(714,1044951674132013220),(715,141304223744096),(726,213856219611140),(727,391858252256043033),(728,216055242866692),(729,9335043388883304874129),(730,218254266122244),(731,508960090381033489),(732,213858904293420),(733,222652312633348),(734,1044951674132013225),(735,224851335888900),(736,12147925126),(737,314454301432251563378183651334),(739,4058752127208773836847),(740,25389656068923175989297158),(741,17114587340),(742,37783101318059662709833774),(743,3186967),(745,3252503),(747,101715093651496),(748,3350807),(751,3318043),(752,50583374045252),(756,3318049),(757,3350817),(759,3219749),(760,3252517),(761,463918596079673369),(763,3350821),(764,3186983),(766,3252519),(767,3285287),(769,3350823),(770,216057927548972),(771,4612109407376003186714),(772,217707194990636),(773,213861052039244),(774,222105241501740),(775,224854020571180),(779,2662705),(780,3350833),(781,216060075294796),(782,220458121805900),(784,1153061707440685272),(786,3350845),(790,3350847),(791,18135842856281025699545094),(793,3252549),(794,3318085),(796,3187015),(798,3252551),(799,3318087),(800,179771359150084),(801,222657145061452),(802,14757823148216879308818),(803,217709342736460),(804,26643054691),(805,27381252195),(806,26374619235),(807,33853465129440271045066768),(808,3136266277794537988117),(809,27112816739),(812,2292169807571370176393482675994628),(813,2039934),(814,3318109),(815,140194041487442),(817,14610384303066133938244),(818,3318111),(819,1787976885586771972),(821,3285359),(823,4169432591649823129647),(824,77380144799411771899838671),(825,120960574455877),(831,3136320334185749331972),(832,508963939007627272),(833,3837283092687386517525),(835,31131979875570177766735876),(836,1787959290313760772),(837,69825498669118),(838,16980336855),(839,14429888659),(846,468418346409467921),(856,9335092931777203462169),(857,13745371906055),(859,77380144799410672119685280),(860,126455112474729),(861,131952670613609),(863,9335043388884110278804),(866,84122639433780),(867,10847144917140509089798),(868,10847144930335655264275),(869,1080962874736451636),(871,468421095188398085),(877,1080963974248079414),(911,38083487882363923601915926),(914,56631157776466),(915,37782363340203724858834988),(916,139104060350525),(917,689131017068421254),(918,1837530776414593102),(919,69827377741886),(920,51682885672982),(921,563009333223923780),(922,69825297276990),(923,382838957635182617),(924,382838957366747161),(925,3837386676579804168214),(926,56631157776406),(927,463918595878346759),(928,391843406298685460),(929,572024230469492798),(930,572019281996005463),(931,17593863946257),(932,572017629976780822),(933,423386197889835033),(934,117107988676740),(935,34088551882774),(936,50583374045204),(937,10268893316),(938,382835108136296470),(939,4132561606655657492524),(940,8302007711854148894856),(941,990912325283381388),(942,1013430876733087897),(943,141303955308668),(944,120954735788144),(945,192970331111500),(946,563012082338611285),(947,132506990731428),(948,10805780576),(949,7969822186296669438048),(950,558479892791279653),(951,468427692728418312),(952,101715093667880),(953,101708449775640),(954,2089014),(955,1032246),(956,101712878960664),(957,572017632124526614),(958,558480992504234021),(959,101716972601368),(960,38387564205356127059632169),(961,3172948079714691497988),(962,999917878961578119),(963,30240126828564),(964,1764713253186938012756388855562244),(965,3320765255823988736044),(966,140754468700341),(967,139102718173332),(968,14832804046),(969,47834460618772),(970,10402971780),(971,468427692258238472),(972,2039862),(973,1013428677844189334),(974,468427692124217361),(975,69827377856604),(976,572019281996005438),(977,16108011625),(978,15570600045),(979,121504424476732),(980,8191322747111268884622),(981,69827377725500),(982,990911779286196430),(983,84122639843460),(984,10268876934),(985,139104395632809),(986,88254721026087579625398276),(987,33854018585810625662386222),(988,572010484829143110),(989,121502545199184),(990,15436030057),(991,34088551882790),(992,279801652587444636142385905670),(993,7969822202790015082632),(994,3320792278522472734724),(995,139100905971886),(996,72846562344937562890952873),(997,32989040255012),(998,572010484829167686),(999,139103120875733),(1000,212944427136656475319624056836),(1001,62128917299292),(1002,17181941965),(1003,140754468700334),(1004,69822679752751),(1005,62128917299232),(1006,62128917282848),(1007,508960088904769544),(1008,508960088904769561),(1009,463922444504588313),(1010,30240126844950),(1011,4685909891719534927897),(1012,508933148923707417),(1013,1044925281892794453),(1014,633901772789344742156568158256),(1015,139102718173331),(1016,563017029805252677),(1017,4132561614353581309996),(1018,382836208453320729),(1019,468418346409599001),(1020,9445854485756329459865),(1021,32989040254996),(1022,468430989786751023),(1023,468412848717242393),(1024,508960088904769543),(1025,68725651431484),(1026,17114562779),(1027,382835108740366361),(1028,508967237542346793),(1029,69825297104947),(1030,436895898602676292),(1031,4612122915425703338009),(1032,140754468741294),(1033,34156250045217882449068076),(1034,247715573369208839),(1035,270245118056177705),(1036,468400752277372935),(1037,238708374114467845),(1038,118761550749717),(1039,463918594066292761),(1040,127557644353669),(1041,47833453846550),(1042,990909028627644563),(1043,563000534983155732),(1044,72845455256526777146785932),(1045,53332622385169),(1046,468427692728123400),(1047,594278926303732231058777817224),(1048,4686017992406793510960),(1049,936832844864536709),(1050,72845455238512379174199438),(1051,855771900198150286),(1052,563017031214342189),(1053,4464575966839121977352),(1054,968391031027835033),(1055,563012082338537504),(1056,563003285440167968),(1057,1143967637505220678),(1058,69826370822199),(1059,337597330832112948921198924468339047997465),(1060,495453140528291910),(1061,4058752127208035762198),(1062,508963937195335697),(1063,139102516609205),(1064,131956831232041),(1065,572024230469492830),(1066,8117414164280978440340),(1067,38387490413869084560539692),(1068,468430992404308006),(1069,4058752127206894788649),(1070,4685981958109665878057),(1071,4685981958661636407358),(1072,69827377872990),(1073,77380144799411771631329440),(1074,9445746394417134698656),(1075,972894630654935133),(1076,17593863929873),(1077,508963937061052424),(1078,314465485176818754946649440262),(1079,4169459613796068098093),(1080,38085258954455229361668140),(1081,999919526551486614),(1082,8855473099851636269140),(1083,168797335660604134706836356310732061687814),(1084,572025879736934494),(1085,108308875313160),(1086,468418346275381265),(1087,56630687973398),(1088,495453140528324646),(1089,238718270792957957),(1090,7674638256168252801159),(1091,55617339958271283173154839),(1092,70126220505421030774784055),(1093,314467601055266492132563820548),(1094,1035951067718557792),(1095,29139474219027),(1096,4685981958110806728745),(1097,9335092949921024442455),(1098,423386199231766535),(1099,69827377872958),(1100,16980279383),(1101,3173083187703512612868),(1102,4575283472122610548780),(1103,906210496653181138927253831743),(1104,34088551653395),(1105,69825297096763),(1106,572010485097603104),(1107,468430992672219143),(1108,1318928),(1109,3837386691973973729321),(1110,139102718173365),(1111,391843407506776071),(1112,1067415241476603984),(1113,508960089911697440),(1114,5963285945831363350983996258435077),(1115,22542136057878),(1116,4685981960860727042128),(1117,807167736395659412763515887655),(1118,567488191557648428),(1119,567488191758975020),(1120,8117526762517664243845),(1121,68725651243067),(1122,1623493642813708484612),(1123,69827176046639),(1124,69825296998447),(1125,167679415926828),(1126,4132331908230449299472),(1127,314470621930798349222781698064),(1128,3837386676580274069545),(1129,247725470584791078),(1130,1892406),(1131,8191286718314249896081),(1132,508963937866588197),(1133,32989308690452),(1134,96114288681857373186736174),(1135,1085469776657350801),(1136,141295700902000),(1137,38387564205356124442271766),(1138,572024229395554336),(1139,468427692862652424),(1140,22542136057876),(1141,468427692124086289),(1142,468396903785209861),(1143,1892478),(1144,314470623664994976674833678340),(1145,69826370846779),(1146,8892262985418631422092),(1147,70126220505415531538866201),(1148,68725181653069),(1149,4132561614353581310013),(1150,33854018585804027250196524),(1151,21104009751492037530006843346913738796),(1152,51683154124822),(1153,12819292332),(1154,3837386668332527419400),(1155,999917878961684551),(1156,999917878961037335),(1157,108311090102342),(1158,1824027674583752780),(1159,1783495277937418316),(1160,7423673909982550660257605573017646),(1161,68726725247067),(1162,468427692862636064),(1163,2990405),(1164,2089231806845254059076751080964100),(1165,468430992672694351),(1166,936845489315389576),(1167,92918531629193),(1168,828762947890700311),(1169,62129319985231),(1170,455617246650654000223711969343),(1171,455617247499303321650634432599),(1172,572013784035156053),(1173,423386197420032007),(1174,54432134520902),(1175,1842020078028251140),(1176,28413077566733106960080900),(1177,120960776314949),(1178,12349513861),(1179,1013430876867567764),(1180,508963937061117969),(1181,52232909922324),(1182,119860794851527),(1183,120960776315013),(1184,549493036112338997),(1185,544997684701659216),(1186,8302034753247350751377),(1187,119861063303365),(1188,846776247090618516),(1189,534838459649448171793478631492),(1190,544974042382540808),(1191,1153061708313141311),(1192,2140029502325107499012),(1193,990911779084812436),(1194,1139547610023633044),(1195,118761551667348),(1196,1153045214564942040),(1197,47830903496711),(1198,139103322153113),(1199,139102651064473),(1200,468418896635412488),(1201,572025879736934462),(1202,38387527302855832113430532),(1203,123709555384468),(1204,1148541614803345562),(1205,1135039063399170237),(1206,8892253978219376681096),(1207,468400752277233669),(1208,69825095983126),(1209,1139537711398584407),(1210,51682885427219),(1211,959367887847719065),(1212,1139531663681945745),(1213,232759024621524321824216760324),(1214,3099161103420054618116),(1215,423386197419933718),(1216,140199880671404),(1217,571987392802971689),(1218,47834460635158),(1219,1837528577726980174),(1220,38386715538020300621275180),(1221,2576145820408806596963043438116868),(1222,1085491219885859022),(1223,4612235519711314026566),(1224,4169428084752600719385),(1225,139104060407982),(1226,1842018980395655174),(1227,131956831363177),(1228,69826371084375),(1229,2535603286540910613948541442342918),(1230,56631157776435),(1231,1764713253186827332293595865694212),(1232,633902372972501819284898897945),(1233,121504558719036),(1234,490949539357368390),(1235,4686036006804967399511),(1236,572025879535558743),(1237,14905541203348301398060),(1238,563003285574426644),(1239,4685941425714630418487),(1240,140754468642868),(1241,139104395993308),(1242,15089828488003660734473),(1243,4685936918815998140441),(1244,7674633757517434462344),(1245,7674633757517434527889),(1246,8191210153272293859463),(1248,1139509671972618327),(1250,16980090932),(1251,1139534415213011092),(1252,232759024621528825423844130820),(1253,56630687506451),(1254,1837521980522930254),(1255,140754468642997),(1256,1837535725022232626),(1257,3837386660635610390535),(1259,2089062),(1260,391843406902665236),(1261,5192910944804581875748044407046296),(1262,33539064520742),(1263,495453140528414807),(1264,8117526740523673059398),(1265,391843405828882440),(1267,54432000286740),(1268,4649011904371877331020),(1269,30239120080915),(1270,47832447107091),(1271,563017029335531597),(1272,13503584176538181550119),(1273,1918569481602930360324),(1277,139104060448956),(1278,9445818456959444689056),(1279,53332421533776),(1280,508963937866604583),(1281,307043285955930541509908742220),(1282,8302034716959037333646),(1284,123709689569425),(1285,53332622811168),(1286,29319771904421380357472300),(1288,30829305680793252013326340),(1290,17531416839961858464342022),(1291,508967238012510256),(1292,468427693399597124),(1293,4058752127205888016406),(1295,572013781216305199),(1296,8191327264457878585478),(1297,18135842874295424141901830),(1298,4686022496006420889679),(1299,69824827506767),(1302,1918569482702643314692),(1303,1783478785128718412),(1306,391847256133115929),(1307,572025878663061566),(1308,459421593857802316),(1309,4095641109555126394930),(1310,463904850171043881),(1311,382835107062530056),(1313,463901001746030614),(1316,14905532195049400811564),(1317,4685972946511357853718),(1318,468430991934488644),(1319,1071984270166507591),(1320,423386197419933721),(1322,549493036447842323),(1324,6789163015433339715717),(1326,9445746397715535364256),(1328,391851654649405465),(1330,572013783833829438),(1331,3837386689776091324457),(1332,468400752277356569),(1336,69827377856572),(1337,2109625644049131880372248789434372),(1339,495453140528382039),(1340,572010485164728400),(1341,572019281593335895),(1342,563003286044237904),(1343,222852783928994738480156295172),(1344,68723436593188),(1345,572024229798330447),(1346,572024229798355023),(1348,25993897608793307228454916),(1349,222657547345936),(1350,549493036112338963),(1351,468418346275381273),(1352,3837206520499544596488),(1353,143617668984422448746939432964),(1354,68726725271643),(1355,68726724976693),(1356,309517654139239919536151314476),(1357,27203708975711765798461486),(1358,4169459613797343174701),(1359,508967238012370989),(1361,436895898468458528),(1362,30829748429675369062522886),(1364,309519165997571786765207502926),(1366,4612235519711716900941),(1368,108308875436111),(1369,563017029469773901),(1370,508963935651946513),(1374,995365344221339735),(1376,554003234286264358),(1377,4685981958661636603942),(1378,558479892791279660),(1380,14647106637931078631428),(1381,468430991934283783),(1382,468430992672546863),(1383,563017030140862524),(1384,4169432579004164341805),(1385,14647097629632178044934),(1386,391835709247488007),(1387,17113473095),(1388,508963938873499696),(1390,141304224686176),(1391,468412297619251205),(1396,441403896880578610),(1397,572025878461669447),(1398,572025877991931983),(1401,1499262),(1403,15101305038),(1404,140754468872288),(1406,1819484489450373164),(1409,1010193228048634083570570797104),(1410,68726724984891),(1412,2576173062949496708950326680076364),(1416,441397847553171506),(1417,508966138500735047),(1422,4575283472122610491436),(1423,1837538475210555468),(1424,1783487578738401321),(1425,4021858607171692167176),(1426,1499238),(1428,5839052854),(1429,1783494178157273166),(1432,69825297080375),(1434,37480242588286357860892692),(1437,391858252256043027),(1440,382836208453361669),(1441,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe262da85e702a5 0xbac26c816b0939 0x16443e85230382 0x12bc18d41c18462) (w 0x16c4291867b036e 0xc8402a804d0682 0x14dc1d783cf0fbe 0x23c20dbc4470892)) (q (w 0x278402a830507a6 0x14cc2c482150652 0xf3e1e482eb0e6a 0x195630585e302a5) (w 0x28643ce83cf0706 0xf3e1d683c905d6 0x6f21c4c9750711 0x222413b838900aa))) (q (q (w 0x5ac175879d11aa 0x1ba42658767092e 0xf5c39283d9060e 0x138c21e80d1079e) (w 0xa7c2b288e10dd6 0x1ad4086823b08e2 0x344195865e8713 0xe2428985a90b02)) (q (w 0xa7c2a980270aca 0x1ba2195c6b508e2 0x2142a3814d0372 0x1f3c4bc833505d2) (w 0x704348843d01a2 0x1bc42828337036e 0x111c221847711c2 0x1ad419584410892)))) (q (q (q (w 0x11c414f80270aca 0xc920dbc23b029e 0x23520dcc3051266 0x6e437484cb069a) (w 0x1a842b288e10dd6 0x36c4e0423b887a 0x8ec3f08847060a 0x1ad4350805b087a)) (q (w 0x154c1e681b707ee 0x1ad20dbc471053e 0x6de0db823b8992 0xc1429b82bf07b9) (w 0xe6419a42bf8e4a 0x3444dd85b285d3 0xcae20681590d22 0x1afc0a188250ac5))) (q (q (w 0x10f40d681a9058e 0x149c52789e08713 0x141c4c943cf86ee 0x62444345058a4a) (w 0x1ba442c87250e7a 0x6c43b886d10a9e 0x17f454286468a0f 0x1c9415f8533075a)) (q (w 0x8e01180bc8a4b 0x20d44dc80810a21 0x149e296815f00d6 0xe341bb832b036d) (w 0x1afa195c47d08fe 0x7c428283cf0f92 0x26bc374857f0712 0x159421e80d10ec2))))) (q (q (q (q (w 0x144c27184d3029e 0x15d20f8c32b036e 0x27840f5830511fe 0x10f406887fb0f0e) (w 0x24ac375838b0046 0x4340138565048a 0x1b0a011c1f112ea 0x8c36289c51292)) (q (w 0x1d82011c1b7004e 0x1b820f8c5130a0e 0x10f40f8421d843a 0x1bac0db80230aca) (w 0xcae59286d083e3 0x10340688b2913c1 0x8c0f8838b08f6 0x7c612185268047))) (q (q (w 0x1d821c4c0eb1591 0x144c2248565087a 0xbd2282c023079f 0x141e19383210026) (w 0xf5418289f104f9 0x18cc33d8a030a0e 0x111c2248a2f0c36 0xc821eac38b0886)) (q (w 0x12041ea833f15ae 0x9c2b286eb0716 0x91428284490de2 0x5fc4bb45058046) (w 0x149e0d885d70d86 0x28ba282c1b70a0a 0xcfc2b1c5070c66 0x14143ba457f8642)))) (q (q (q (w 0x15fe2bf84808cbf 0xddc1c681f10d35 0x153c10e83050afe 0x1b8401384d309c6) (w 0xc1410e41f18892 0x15fc1c5871c843b 0x112410e802703e2 0x8c0db85050cbe)) (q (w 0x16c41d78b3a83e3 0x148c045805d0b8a 0xf3c37583d50682 0x2b2c19083270026) (w 0x6c40138565060a 0x7c423b810d036e 0x149c4eb82450046 0x8c22486f1036e))) (q (q (w 0x8c22486f10eea 0x17600a81728047 0x159447084390dd5 0xc144d041f18b02) (w 0x10f44998320843b 0x7c41c586e9060a 0x11c42a983cd07ee 0xf3e011825112e6)) (q (w 0xf5605980ad0b7d 0x278c30d80170edd 0x28440d080530bf6 0x10e601b830505fe) (w 0xf3c36183f71159 0x8c2388553079a 0x141622486f0879f 0x10e2293c0230d41)))))) (q (q (q (q (q (w 0xf741ec820d075a 0x6c43a5897f12ea 0x141429380e9036e 0xa144274439879e) (w 0x15fe3ed81f08a0b 0x6dc0d885250de1 0x14962bf8a0b0872 0x149629280231381)) (q (w 0x149422483cf0de1 0x149621c86d0879f 0xfcc0d2817f06c1 0xfc14282c50f8e) (w 0x149437581b7079e 0x32c02142c58fb6 0xa1406e82d105ce 0xb1422486f10da2))) (q (q (w 0x10e1e78439036e 0x376293899103e1 0xfdc3bd81130371 0xf340d2822509e2) (w 0x14a44c941a58486 0x1f5c064891f123a 0x10f412181a50b66 0x154c37886910dd6)) (q (w 0x53c01181b708e2 0x1494293804302a2 0x17fc0cf404381ba 0x1dec464862b0066) (w 0x13cc3f682ad1586 0x144c37885a9087a 0x11c42a980dd0086 0x10e21c81b70362)))) (q (q (q (w 0x1ba206ec4490eed 0x8c4b980dd0086 0x6dc29285050872 0x1c72021c4bd0047) (w 0x10c37440dd8986 0x6961a286a08087 0x1b0c122872904b1 0x694271876702d6)) (q (w 0x6963688043036e 0x69408687b30d61 0x8a0d2c1b70086 0x10a011c1a5068e) (w 0x1c5a011c0230a9e 0x2b7414f4043897a 0xc143ff41a58046 0x6e621789b2836f))) (q (q (w 0x8c37341a5834a 0xcc4006818683e3 0xce41b284b1032a 0x6dc4e587f705d6) (w 0x1ddc2798999060a 0x1bac4ae86a1103e 0x69426b86e90d76 0x3635a81f10aa6)) (q (w 0x98c1e44187939e 0x1a840db82eb0936 0x162c1698283050e 0x12c406f85310312) (w 0x216c368884b13be 0x1ba437584f3060a 0x340c385970d6a 0x69426b86bb0046))))) (q (q (q (q (w 0x360f8842f0aa6 0x1a820c3c4f1129d 0xb7c43f41a592ba 0x98e0f28830844b) (w 0xa7e18289cb14e5 0xab6073830d1095 0x12c20d2c1a503e1 0x1bc2162c84b04ee)) (q (w 0x165c3bb82d19342 0x161c42542df8046 0x3a451a830d8e7a 0x14c1934345860a) (w 0x17ec30d85b1070a 0x14c42c5820d033e 0xab44cc89df0962 0xd1437584f306ca))) (q (q (w 0x6c418289cb05be 0xb420cfc1f10372 0x1bc42a586d1060a 0xb460d280230b2e) (w 0xb7e074830d14c1 0xb7c36185050da1 0x694168819f060a 0x7c40dc8997001a)) (q (w 0xbbc0298324801b 0x114c4f486610b62 0x212c1ee83ad06be 0xc140748acb0b5e) (w 0x34374419f9396 0x340118892801b 0x15f424a826a8047 0x6e614e884e834b)))) (q (q (q (w 0x6e2168c42f0eb9 0x7c401182d10aa6 0x235400641b984de 0xb340d241b98372) (w 0x8c21780db0052 0x3600681f10372 0x16d2011c4bf0955 0x62c54941a58166)) (q (w 0x16d459580bc8373 0xb361a084de83e3 0xb4648d83551259 0x2cc0dc868904f9) (w 0x2562186c245015a 0x343724345884a 0x276a1e7c6e306c3 0x10942a9815d0d1a))) (q (q (w 0x91454443f38f9e 0x47412d802d00a6 0xfb43714425822e 0xfce22d834507e6) (w 0x163a1a2c4570689 0x2012217c44b09f2 0x12e452644398852 0x218425983d688a7)) (q (w 0x13c615d88168967 0xcc2282c9c912f5 0x4c33f45258822 0x4741e083bd005a) (w 0x36c49b402d822e 0x1b5401386d28a4f 0x15fe00d86e48a53 0xe3c0e04597879e))))))) (q (q (q (q (q (q (w 0x183c33c84e08383 0x171622487448b67 0x17fe2ad85590b99 0x197e1d6844d0e49) (w 0x19b6013800d0de9 0x1ac61d683fd07ad 0x1142172c33f05c9 0xc0419046bf8ec6)) (q (w 0x1f42394c91b0d8b 0x1cd612280b10172 0x12c23a5c0b115a5 0xef20cec19d0612) (w 0x51a3b0c0b10756 0x21e1ef808706de 0x13cc4b189211095 0x45443d83c8828f))) (q (q (w 0x232c11947638156 0xbb426d87328edf 0xd261a484868e67 0x149a3bac423090d) (w 0x113444a45278862 0x2b420e85bb075a 0x1dde32e80b3016e 0x1e6e1f480ff0f35)) (q (w 0x16ea399c41b0e65 0xf0a3d9c0af016a 0x12ec3c043c38862 0x1f2605588668f03) (w 0x7fc24e81f710a9 0x7fe1f583c283ef 0xf0e1d68a9507ad 0x12761c5844308f5)))) (q (q (q (w 0x1c623e7c53307b5 0x2b42d84719898e 0x14c025829e8fa3 0x1fb617f8642853f) (w 0x1ffe1c184190901 0x2420dbc4c1036d 0x2412048c09906da 0xcc08d436d80b6)) (q (w 0x2b40d248058096 0x1ade21686b6834b 0x6e240ac04b1029 0x132453448178572) (w 0x5060ac8140906b 0x50e09f82b30285 0xbd2159c71f04f5 0x168c268471f8672))) (q (q (w 0x5561bd815489a3 0x97a423c4290789 0x288242ac1e703ca 0xbdc1e5486788be) (w 0xf2e1f884d085ef 0x102288c8f50a21 0xb5c15e404186de 0x8bc291436f85aa)) (q (w 0x4c409e487b898e 0x14c02585b4827b 0x9ec2fd86c690fb 0x18cc283488784fa) (w 0x2036176880c9113 0xc82449c89f0b19 0x112c1bc858906b6 0xca4018830e912b))))) (q (q (q (q (w 0xde423d489f8642 0x29c43048cb8896 0x1cbc3d582a30ada 0x19fc1dd40a78aae) (w 0x3643a648e1816a 0x10a6214875a81b3 0xc923a3c1510e8d 0x191a3a6c3270e3e)) (q (w 0x1640a9475b90fa 0x1f4605987d091e3 0x86a168c35305a1 0x1e1a0f9c2b103e6) (w 0x86e40d80b30022 0x7b416689170e3d 0x208400542b18032 0x25320c2c00b030a))) (q (q (w 0x116c502435380b6 0x1c6435e481b8266 0x15fc37146bb8d76 0xea420986068aff) (w 0x10b621683348c0f 0x16f2052c2a30149 0x5d2147c4cf051e 0x104450644cf8a76)) (q (w 0x16f6505847d08fe 0x1af613d86c704f9 0x93a363c8e10781 0xb942dd879f05de) (w 0x93e27f88570c1a 0xf441258a3b01dd 0x15a4112844d049e 0x3be56583050e5e)))) (q (q (q (w 0x25d439283ad049d 0x2b2c07782d50b0e 0xcf44d240ef860a 0x2182127c2e50f3e) (w 0x1c6639782ef842a 0x107a2bdc59f0af5 0x56c0ea441f8972 0x238625f885a83ab)) (q (w 0x223a1b6c4c106d9 0x12ec471488f815a 0xa7e02d829e91c7 0x1b3635680b70d99) (w 0x6ba331c5b50cc5 0x7c0e881d70502 0x14bc1cd82fb0012 0x8fc272839302f6))) (q (q (w 0x12d40f085470d72 0xb8c2c8401f8b36 0xecc00f84650b36 0x109c4b4417b8036) (w 0xcd428581e3026e 0xecc00f817b0a12 0x5841fa401f8036 0xf342a984890906)) (q (w 0x119400f859b0736 0x7e00f84350766 0x1baa09bc4c30e35 0x7e00d84c3003e) (w 0x1b2c0bf85c10385 0x5ee2a986bb048a 0x190c59581290811 0xb5432986490bbe)))))) (q (q (q (q (q (w 0x27b40bd82790a7a 0x12841d381890352 0x1aec2a786db0aae 0x9c09b89970aa6) (w 0x28e429e41af8036 0xa40bf849e8387 0x9140bd86cb03c2 0x6bc259844d0386)) (q (w 0x1aec25a854f0db6 0x2acc2a989970942 0x9c09b8aed0aae 0x143a0bdc3a70036) (w 0x1b6a014c02902fe 0x1b2c0e182450a9e 0x6b4259844d0052 0x2acc576817b0012))) (q (q (w 0x4dc06e84a10aae 0x9c1d986bb132e 0x6c25a83a70aa6 0x3dc4ca879281bb) (w 0x2acc576844d0662 0x6c25a83a70966 0x1b7a0bdc2490a6a 0xac013817b0a9e)) (q (w 0x1134321417b835a 0x14f43298a270966 0x1b7c0d7c5571566 0x9c378817b0a9e) (w 0x128400d84b5074e 0xe9c0d7417b835a 0x6be250801b096a 0x9c436480790f25)))) (q (q (q (w 0xe9c51382450c06 0x90c1d0888480f3 0x584031814300ee 0xe4c05586cd081a) (w 0xbb417d87930776 0x25042ae8331066e 0xecc51380790c96 0x2400f80dd074e)) (q (w 0x6bc01381b10056 0x2401481ad0942 0x9141d9801b096a 0x7c378801f02f6) (w 0x12d41d980290d86 0x6a004c0090036 0xcc2004c0090476 0x1de3428893089a))) (q (q (w 0x19e43cf81cd09bd 0x2e4058899503e2 0x27c07b40798aae 0xc6420989850386) (w 0x2acc1d38793077a 0x13243b8409f8036 0x5020a1c69f0036 0xa436082530f4e)) (q (w 0x2ac08f80690016 0x50400540298766 0xa41de840d14b2 0x153c34f81610286) (w 0x37c004801b096a 0x11340e18441130a 0x155c5598aed07ae 0x6c11d83a70942))))) (q (q (q (q (w 0x242a786e08013 0x7c1d3830702ea 0x39c18389848013 0x155c04f40098012) (w 0x1da014c3a715da 0x2bb425080290272 0x144c2ab8ab3074e 0x27e004801f01ba)) (q (w 0xc6405a80af0cc5 0x1b842d7858305fe 0x6c1d3809f0a9e 0x1bc204fc009003e) (w 0x1e436140af803e 0x144c1d9828f0052 0x2acc1d38aed0942 0x6c11d86a10aae))) (q (q (w 0x37404f8009015e 0x2c7c03b4009803e 0x9c00486ee803f 0x243de801a8013) (w 0x29c40f687ca8013 0x10743cf40298576 0x1de30586570b9a 0x1e62ac83fd0ae1)) (q (w 0x1b9204fc3831545 0x1bb4057c6e30012 0x5d646981ba8287 0x5ee15282a304f5) (w 0x2192064c0c90789 0x219a0d7c45f0692 0xfa40b08125007a 0x1bda01ec0ff0f36)))) (q (q (q (w 0x146a11dc027001a 0x24ec35f42538b66 0xa061ac8aea84e3 0xa3e1ab835510c1) (w 0xb8e10682150961 0x11a417dc15910e5 0xd2622d87748633 0x6be0d7893d10c9)) (q (w 0x1cea1abc5510dbd 0x102a1c9c4bf0326 0x12a43bd43a18266 0x1026211875c87eb) (w 0x2992205c3fd0841 0x108e1828449124a 0xef41d483ab01ed 0x106c32744278782))) (q (q (w 0x176411044138826 0xea41d583311312 0x26d408e441b8a76 0x112438c4435822e) (w 0x21f44b0832688d3 0x140c33d867d0c36 0x12ce17f88e6893f 0x237a25ac82304f5)) (q (w 0x256c2df450b8482 0x1e7c05285708a1f 0x13243fb452f8aae 0x164603788288b07) (w 0x15b22d9c2d10661 0x176620c847b067a 0x2a3a301c4730ac5 0x21ea305c38305da)))))))) (q (q (q (q (q (q (q (w 0x19f64c4866389ba 0xca235cc4450b99 0x39435946bb80a6 0x1b0621889448d67) (w 0x146c29081e90edd 0x3a45258a508d97 0x1b6e33f83be8d9b 0x218a0bac18b02e9)) (q (w 0xcfc3f8473b88c2 0x92c16a82ae867f 0x133c457475d8abe 0x10ce2d08432899f) (w 0x484091806b0531 0x141649585048edf 0x1f9a3b8c33f0f15 0x1a2448747758952))) (q (q (w 0x1e9e42b88fc8f27 0x170c3c381110379 0x290c16a80e101ca 0xe822e1c1930f7e) (w 0x17644c443a188b6 0x116e2ab80290e5e 0x13fc0cc87fd042d 0x1a223f8c2d7041e)) (q (w 0x1f6410b47f78436 0x3401386f89047 0x218e15c88c29053 0x9ec0bd820d0ed9) (w 0x8340cd486784fa 0x66e122874f04fa 0xdc60a483710289 0xef2439c24914a9)))) (q (q (q (w 0x2437e487b8e4e 0xe414148858e0e 0x7b412f40398076 0x234e15d8a711187) (w 0x1c0203ec07d1359 0x19b437f423b8476 0x239e080872e91bf 0x288a47ac0b314fd)) (q (w 0x1b9247fc25b015a 0x209400549058a9a 0x2b428748259182 0xe74246450f8166) (w 0xa3614686a0873b 0x1bba21ac50f0869 0x1bba287c027101e 0x9aa407c027135a))) (q (q (w 0x110c48040cb8196 0x240641c8a989183 0x9ec13c80330e69 0xaec40b4735848a) (w 0x102e205847e902f 0x1b921cec1690739 0x157435f48999132 0x246e1c38330922f)) (q (w 0x62c304830d13b1 0x247e12280e904fa 0xcd2490c3070e99 0xe74243836908b2) (w 0xaec165856e873b 0x116605b86e28597 0x247e12284f1123d 0x13c43fd830d0c11))))) (q (q (q (q (w 0xa44361430d848a 0x24960b3848a8523 0x141a064c4310191 0xf94091492d89b6) (w 0x11b446b493381a2 0x14c059811888db 0x1dfe3bf86c291af 0x24de147844b08f5)) (q (w 0x2ab422782d700ed 0x26644308897108a 0x232429040778aae 0x23ec3cf48c989f6) (w 0x155c20b824f159e 0x21ca47dc44b088a 0x149c361493d8ab6 0x36e06d86c28a4f))) (q (q (w 0x1d6a1cdc39b0865 0x1cfc3a544339396 0x33e06786c28e7f 0x21f23adc53b0595) (w 0x231c29049459396 0x91c47f494989f6 0x155c41c82b9129b 0xc1425e82de929f)) (q (w 0x20c60f6883085bf 0xca24acc38b0cc5 0x1b0a4adc33f070a 0x5dc36142c98592) (w 0x99613286c282ef 0x1b0a134c2690d85 0xa24361426784ce 0x35606a86c28513)))) (q (q (q (w 0x1b0a135c26b0d85 0x31c361426d84da 0x30e06186c2818f 0x1b0a069c0d30d85) (w 0x5f4361426184c2 0xa1614286c282fb 0x1b0a143c2870d85 0x5fc36142c38586)) (q (w 0x60e0c186c282ff 0xa6a14bc251052d 0x94414c429b84a2 0x1e363c686c28533) (w 0x1b0a41ec83d0d85 0x22b436147c78f8e 0x1a3e34786c2915b 0x1b0a2e0c5c10d85))) (q (q (w 0x26043614935926a 0x1586128856092bb 0x1b0a01fc03f0d85 0x165436145198a32) (w 0xcee19d86c28b2b 0x25ca427c84f0d85 0x614361496184a2 0x102620486c2830b)) (q (w 0x1b0a128c2510edd 0x14ec40340cb8196 0x4e0098011077e 0x1b0e37d85410ded) (w 0x1bee1478281064d 0x97a078c5d501e1 0x2cc44145d582da 0xa8c4638a9a8edf)))))) (q (q (q (q (q (w 0x29c4512851d152a 0x155c5568861112e 0x1b0c01387008a3b 0xb0e161826a8d87) (w 0x259a3d6c3e10f59 0x5744fe480787da 0x1b363668a1a9107 0x225a03bc9a900ed)) (q (w 0x7a453849699312 0x6ee0b682bb0376 0x1c120f4c3cd079d 0x15441e7435786ae) (w 0x1bba382c3570da2 0x1c16382897383d2 0x22624bbc0270ddd 0x25ee1d986ef0aa2))) (q (q (w 0x1c1616b87050da2 0x55a4c0c5490de1 0x2c8a4c2c5b50bce 0xd9c432499982da) (w 0xf041a0841a86cf 0xd0c26f4865877a 0x1ae64a486b89343 0x124e249829304d1)) (q (w 0x85610882150f7d 0x2696262822b0a42 0x26860ed89a1152d 0x19ba2b7c5350add) (w 0xfd4445466f8456 0x11240748a510fce 0x1b32445c0b307eb 0x1b3607484bf0326)))) (q (q (q (w 0x13d4185884907ad 0x11243bd4849888e 0xf6407482d88ef7 0x1edc00f83ad0c5a) (w 0x26be01885be803f 0x1a2a0c1c18304d5 0x1fcc2dc890d05de 0x137c46586750cee)) (q (w 0x8542c542ef8ad6 0xbbe0f782ee936b 0xbba4dcc44f10a5 0x105c3cf85d90546) (w 0xbbe2ab872f159e 0x250a244c5a10911 0x40c08f49438716 0x2dc39a405f80be))) (q (q (w 0x26ee1d58a8c8207 0x13cc4a48a011581 0xbb41c18320937f 0x16ec52489f29383) (w 0xca41d5800f022a 0xbb41c189ef013e 0xc240f784270fe6 0x105c56788fb0f3e)) (q (w 0x155c25e84450896 0x272601a87e49387 0x81e46382071581 0xd561aa8a9d15b1) (w 0xaf24e7c41508a9 0x3940bd827f032e 0x1efc019874e82f7 0xc405c8640832f))))) (q (q (q (q (w 0xf04340889f0756 0xe2c176880d1382 0xf0419c802c857b 0x5561c581548c83) (w 0xe5a406c4c91031 0x2424258439788c6 0x206618284ec8963 0x26d2484c027079d)) (q (w 0x9cc4bb49b585ae 0x191c327888884e7 0x13f4227835c8c9f 0x16a44d8435d851e) (w 0x15c2444c0db138e 0xfc35a481d903a 0xc8400789ae807f 0xc44f949af8652))) (q (q (w 0x27561948321001e 0x276e07080e50b59 0x1f9451f802f0d79 0x1ed42f685f913b6) (w 0xb5c01489aa805f 0xbe122802e8bf3 0x1a4e34980270d29 0x1ad234ac0351135)) (q (w 0x75c35a417f82fe 0x26ae25e88d083af 0x106a061c0c304d1 0x21d450b441b926e) (w 0x11f249bc6fd0df2 0x6a4f1c09f08aa 0xa3c4f049e5898a 0x27c625b801a93c3)))) (q (q (q (w 0x10e39080430035 0x299a031c0630d69 0x27de22489f58982 0x201a40ec81d0ff5) (w 0x135435a480781a2 0x74e0e986b489ab 0xdec38f83d30f81 0x205c4d286310fca)) (q (w 0x22bc0b787890b5a 0xae41d683af048a 0x256c3f683248f83 0x2f43068055002e) (w 0xae43e0878702ea 0x14cc1d783ad0b92 0x91427888af0992 0x14f42ac86428b93))) (q (q (w 0xca432582ff070a 0x23b400b8193064a 0xe1418d47c180aa 0x155c2ac85670c86) (w 0xf6c43f835913a2 0x1f042da838912ea 0x1824306860f0d0a 0x1e1c0ba87cb1502)) (q (w 0x91427888af0992 0x155c2ff891082eb 0x192434281b30a7a 0x1e24304860f13da) (w 0x23ca18dc16f048a 0xd7c47e43db8546 0x17fe38281c48acf 0x25f2342c4db1171))))))) (q (q (q (q (q (q (w 0x1fb60cb87c1802a 0x512049c0710125 0xbfc4f0414580f6 0x1b54006852891e7) (w 0x21f445381188a53 0xeac1768647084e 0xef41e0893b1246 0x109a488c4c313ce)) (q (w 0x234239ac735032e 0x16744d8497d85fa 0x274618f847e8b3b 0x1b0a085c46b0215) (w 0x594032446b8476 0x58e0b1839680cb 0x20921cbc4bb0cdd 0x5a41ce44bb82b6))) (q (q (w 0x81e1058206873b 0xd72105c4170825 0x5bc3c4430b8616 0x3be25e80ee86bb) (w 0x4a03ec07d12ed 0x8f435a4013816a 0x8f611f86b4816b 0x1ad20bcc1790d69)) (q (w 0x134c35a417782ee 0x104e26686b4847f 0x1ad2121c2430d69 0x8dc35a42398472) (w 0x7260e486b4846f 0x1ad2035c06b0d69 0x19c35a406980d2 0x18603086b480cf)))) (q (q (q (w 0x1ad20bec17d0d69 0xa1435a428b8516 0x72e0e586b4850b 0x1ad20d3c1a70d69) (w 0x6b435a41a98352 0x6060c086b4835b 0x1ad20e3c1c70d69 0xa4435a41ab8356)) (q (w 0x73e0e786b48523 0xa720e8c1d10d69 0x6c426b429d8362 0xa5e0d88296899b) (w 0x1da0d8c1b10531 0x266453840778036 0x5fc24d42998576 0x135e10a85c689a7))) (q (q (w 0x85422388bf1335 0x28f4278853113da 0x22ac0c988e113ea 0x91425e8acb060a) (w 0x2cc41ad801e8b8f 0x11a44d487e70bb2 0x7e2ab8449146e 0x2842337c3cd1211)) (q (w 0x1ad601b830511ae 0x14b2361c9db10cd 0x112c4e6452d847e 0x78a3c4c48108fe) (w 0x1d3211ec23d0472 0xdec28347e78c6e 0x21f42df86470c6e 0x1f92412c0530096))))) (q (q (q (q (w 0x14dc07485af094e 0x1ab400686a2917f 0x2584006846a8d5b 0x17412d446b879a) (w 0x181415c82471502 0x1534374405d8bde 0xc401a811892c3 0x2a609a80a88063)) (q (w 0x208209ac2f91079 0x5320c0c4130302 0x1552020c3df0082 0x124e14980d50926) (w 0x34e069817d04d9 0x175c0bec17f04d1 0x75c10c81d28aab 0x13cc154885e8433))) (q (q (w 0x6400b87868553 0x5d62e48174802f 0x1e1c3fd82b906b9 0x217e15c88da9043) (w 0x21c633188710a35 0x2a46dc98f0139 0x18c03481c70186 0x266655889e8838f)) (q (w 0x23124f0c3430ead 0x5dc0eb48c585e2 0xee0d3803b03c6 0xc14276844113e9) (w 0x13b622e867082ef 0x73a1cac3951249 0x1dbc498403b8076 0x19c6392853b075a)))) (q (q (q (w 0x2a102c3490409 0x2496031834980d2 0x1b4e369801b0da9 0x1b5605883b9135d) (w 0x17b24f3c1e715a1 0x15fa361c7b50d86 0xffc57447b58a92 0xec1a481d687ff)) (q (w 0x33c28c82c30472 0x5fc2eb80c3047e 0x37c48387968077 0x20ac3a380570882) (w 0x1ba425e87b483af 0x146604083348693 0x62444043fb87f6 0x20ae1088a148f6b))) (q (q (w 0xf020c4c189039d 0xbe05b802f002e 0x1fd439c82450d85 0x241e027886a8d87) (w 0x1a04008800f0f0d 0xcfc219400f802e 0xe2c4248453064e 0x1fdc08b4433860a)) (q (w 0xc64236833488a7 0x22c42be431982be 0x1034207845506be 0xbe20b802e88db) (w 0x1e1c42f82bb12a1 0x11b424047f78ff6 0xe8a236c8b308fe 0x26404882030696)))))) (q (q (q (q (q (w 0x151c1a4409180de 0x1bac261857e8407 0x3c1c586588697 0x49c07a89248747) (w 0xbc35240f58246 0x49e26186aa805f 0x941a7896b04d9 0x104c0bf84990936)) (q (w 0x1fae0bf87ea8cb3 0x56c03780b50131 0x1fae20987ea9093 0x27b62fe86c90b69) (w 0x27e63ff8a2f0fb5 0x20324b5c34f12d5 0xc24400480d832a 0x94e40982529003))) (q (q (w 0x1e0a409c5490dc9 0x13145218801001e 0xae42ad8ace8f07 0x16d443186089003) (w 0x8ac40449fd8ec2 0x1fa40708816940b 0x1a245904a078eaa 0x27aa3aac755140e)) (q (w 0x6f24f5c9f3145a 0xb240c149f3809a 0x4442f680488307 0x29f2164c8ed13b6) (w 0xe2c50081a30886 0x123c49e85ac93b7 0x5bc17a86310b72 0x276c3f481bd0456)))) (q (q (q (w 0xc141c5866300b6 0x147c4384307860e 0x22bc05e88208a3f 0x8042b640bd848a) (w 0x54c24048719626 0x13c249ec31f00b2 0x7bc2b649db848a 0x1cac04c41ef8ae2)) (q (w 0xe7c285807b025e 0x5340ea814900ea 0x56c07e831901f6 0x184033800a80eb) (w 0x3ee06d826a8133 0x1840338795027d 0x90c4b6843b00e2 0x5fc11f81d080e3))) (q (q (w 0xc660a88868827f 0x22843df81970745 0xe8e1008400873f 0x1202200c87d0649) (w 0x1a243f2440b8816 0x76c3f98a968877 0x1cae14e884e8a17 0x5944b647958aa6)) (q (w 0xf9406a89568f7f 0x255e34686ee90d3 0x255c371883f0dd5 0x1e7c0e687f2907f) (w 0x281e346872292af 0xd441e689cf0df9 0x1ba24e7c54907fa 0x1054505c38b1612))))) (q (q (q (q (w 0x273c1fe8351082e 0x1b8c3ed838b0902 0x30405449cf8a9a 0xbc40fe40a981f2) (w 0x1b5444f87870ff6 0x2a40f140f98902 0xcd44e786ea8153 0x1a3419a483f907e)) (q (w 0x21f40b9888e939f 0x243c2fb801313ce 0x22cc3c4811d084a 0x1e263ed838b016e) (w 0x261c30c81d70465 0x21d41038943153e 0xe2c2a489370dee 0x1e243ed844b0fba))) (q (q (w 0x7f444741d7879a 0x4c48785f110fa 0xde418f86da83fb 0x12c0fe831f88fe) (w 0x4e08e84250026 0xa2c10f82c708d9 0x17dc0b987870dc2 0x146c54f84e10cf2)) (q (w 0x24541af82f10772 0xf3422a815901fe 0x1c8c2078441066e 0x15241c58481082e) (w 0x152437e86af0fb6 0xcdc505421f907e 0x16fc01587b088db 0x8b43b98249023e)))) (q (q (q (w 0xbc41da8a0301f2 0x249423684a1113e 0xf340ac80ff0282 0x17c4486840d0882) (w 0x120420b890f0c7a 0xcdc22283310716 0x87c35087db0896 0x26ea015c6e3107e)) (q (w 0xac37540f9894a 0x13ac03f89928057 0x1a6c113815b105e 0x1c8c022805715b2) (w 0x2dc420811d08aa 0xccc2a483cd0dfa 0xe2c238883f066e 0x1f6c3ee83fd081a))) (q (q (w 0x15340eb41418056 0x154c08683f90282 0x4a0a0c02b08e2 0x50437c871d0ac2) (w 0x15241e6802b021a 0x125a009c83f066e 0xcd417584e7047e 0x11543468351122a)) (q (w 0x12041fe84170e46 0xae04f8549079a 0x1efc04b83fb13c5 0x1a6c03581650486) (w 0xddc1c6837908e6 0xae2a483cd0056 0x1efc04b8081139d 0x1c8c03581650486))))))))) (q (q (q (q (q (q (q (q (w 0xe341bc820b0d36 0xac23f847d06ee 0x144c2a486fd0d5e 0x3e40d0402b8026) (w 0x27744228221032e 0xb044c481dd0abe 0x9143c387fb03d6 0x5062a886d081f3)) (q (w 0x105c22583cd01f2 0x188c48785fd0ba6 0x229419886d5121a 0x3e6240844b013e) (w 0x212448e82ab0151 0x564348806b0486 0x6861c680a986ee 0xac00986a101f2))) (q (q (w 0x1e1c3b687fa8057 0x1a84054847e81f3 0x4c015847f071a 0x25e28c80968057) (w 0x281a015c02b0dc5 0xd441bc83351082 0xefc22a89d08153 0x2a4016867f081e)) (q (w 0x1a6c121815b12da 0x27c05b8549079a 0x12c02b8053008a 0xf340fe8424805b) (w 0xc7c05b811d013e 0x474029804b005a 0xb637180b7013e 0x25e0ad896d012d)))) (q (q (q (w 0x4e009802d0055 0x1114225855712ad 0x25b417480968057 0x7ac160402d8486) (w 0x189436a87fb0f0e 0xb5c10a858e812f 0x1f92054c0f9013f 0xc0c508800701e2)) (q (w 0x2e41dc83210602 0x273404f80f90162 0x105c0a08b31012e 0x26041e6847908ea) (w 0xbb434040978026 0x148436589890116 0x1bac16a82d7153e 0x11dc22287350b0e))) (q (q (w 0x1baa045c8cb079a 0x504045847b0716 0xedc0e1408b9302 0x26544d7819d05da) (w 0x5e4274409f848a 0x2c16381e300e6 0xcdc19a8083010a 0x1bbc07c809f0662)) (q (w 0x18fc44f4073847a 0xac2fc89c305da 0x1ca015c2d71196 0x5240a68131025e) (w 0xb5401580ff05f6 0xb4c2c2858705ae 0x110423b84450e6a 0x232c3b0814f079a))))) (q (q (q (q (w 0x68423d402b8a26 0x5044c0808b0056 0xae3508013012e 0x17441e080170b61) (w 0x9140cb82210206 0x228c39b40738ec2 0x279c405825a8107 0x2734316878b05b2)) (q (w 0x20c20a840f016e 0xbc436140839192 0x105c43381130652 0x1fd439c824508f2) (w 0x1d8446283c0810b 0x1fd435981eb010a 0x2dc00981410e72 0x2cc405440138056))) (q (q (w 0x1b8a015c475082e 0x13cc1cf40138026 0x22e42282d5010b 0x1b2a042c5870109) (w 0x22c04285210fb2 0x25e2a687bc810b 0x1ae43b240138026 0x1bac054c5570716)) (q (w 0x105c400879f1196 0x3c61ed8ac48173 0x13f418085310045 0x6540de4023950a) (w 0xd6c44e4149809a 0x6cc3ef88090a46 0x3e44f389dd036a 0xe2c4d287fb0f0e)))) (q (q (q (w 0x65c33f81c2829b 0x157c16a88e5147a 0x2d0412280f90056 0x260c20a840f082e) (w 0x1fc41b800a8057 0x17c07f897900ca 0x17e0ac86910362 0x5b42df819113e5)) (q (w 0x10542078989139a 0x1343a585e680cb 0xde448a832902a6 0x40c1dc879d00ca) (w 0x2d0401580b70162 0x4c2a483cd0de2 0xbb40a6402b8282 0xe2c23d83c11276))) (q (q (w 0x280c3c182bc809b 0x13405b81030b0e 0x11ec22288cb0ec2 0x218c054404d8716) (w 0x136465804d0f3e 0x3e4213819113b9 0x27c19840658ff6 0x11ec22285870b0a)) (q (w 0x134375407f9196 0x2722026c3cd1302 0xbbc47d89fd102e 0x1ea204fc7ab0052) (w 0xcd434884670102 0x56402f843f0856 0xbb403f405f8d42 0x1bba03fc79d071a)))))) (q (q (q (q (q (w 0x40c169807f00be 0x154c03280ab016e 0x232c3b0826f079a 0x2d0404f89811306) (w 0x144c4c089830ec2 0x504009802b009a 0x13609883708057 0x97202fc4fb1409)) (q (w 0x2252032c25b0efa 0x5bc3f9863505ea 0x2a5c4d08a810cee 0x104420c855703b6) (w 0x27e01586e280ff 0x114016c15b0059 0x2c620984988153 0x4c6441836b0669))) (q (q (w 0xe6c1a284ed0669 0x105c377414d8b42 0x65e37181918dce 0x1be20d0c237062d) (w 0x1e2a0d9c71b082e 0x6d63fd885f0576 0x23d20ebc2bb0ba9 0xbd20eec3010612)) (q (w 0x2cc12e41fd8032 0x1bb2105c2f503fa 0x11743d6421f8a86 0x13cc44f422788ae) (w 0xaf617886ba845b 0xb5c1078a011045 0xae415d860885d3 0xbee46681be85e3)))) (q (q (q (w 0x15b41d482ed0fe5 0xc9a181c3bd0782 0x10dc4d94317806e 0x3160628924863f) (w 0x1b12199c2fd0f35 0x304492433786f2 0x78a060c1250246 0x4960d082c7027a)) (q (w 0xb1c05a81790121 0x24603681a1024a 0x1d205ac2b90b99 0x111444e407585ce) (w 0x63c10381be824b 0x5e6085800a827b 0x89a0c7ca090915 0x1020d0c45d085a))) (q (q (w 0x6bc3cd435185a6 0xdfc34241af82c2 0x51a1adc445121a 0x51e18284f30f6a) (w 0xdae27c844f10c1 0xb621b8c1570869 0x24c405987fb10be 0x187431587190e5e)) (q (w 0x1cbc38c810086f3 0x4043a1437f889a 0x1364058439b8aae 0xed626088588753) (w 0x47a1dbc2eb0935 0x1eec1e243b9924a 0xfee4f38ac48783 0x3f40ac81050771))))) (q (q (q (q (w 0xb21dcc0d10516 0xe24304440f80d6 0x8406287c2882b 0x861f6828b02c2) (w 0xe9c1dd865f01ed 0x1bac2e286e8818b 0x1bb21ddc6f101ef 0xb144b144258a8a)) (q (w 0x61c42d442b89e6 0xeec3734187947a 0x1bb429f86e50a82 0x8dc0e8442d843e) (w 0x3d211bc4d50fae 0x3441f780f582b2 0x125404c8236887f 0x12343ea81ff074a))) (q (q (w 0x4ec0d3857706d2 0x167c21b857b1022 0x255406c83eb0fde 0x3442a2829681b3) (w 0x1bbc248895501b2 0x1b944bb842d0dc6 0x1fea06cc6ed043e 0x11142258901016a)) (q (w 0x287c1c584b90d0a 0x24b205ac8790aae 0x243c0ee88b90c66 0xe2c25c8685088a) (w 0x1b9205ac0b510f2 0xa54376413b843e 0x12e4182842a83ff 0x20e40ee862e846f)))) (q (q (q (w 0xe2c1cb8557088a 0x10fc35042978612 0x1f2a1d2c6ed0ef2 0xddc34e442b82e6) (w 0x16641ce84830d22 0x1e8c18282370de2 0x150410f86e50dd2 0x10c437683eb01b2)) (q (w 0x1f8c14a4237885a 0x8dc22086ed0276 0x1a8211bc4250da2 0x10b411b839d900e) (w 0x143c38842378dd6 0x1cfc3a844258dfa 0xbb45178799074e 0x105c1d385e10e4a))) (q (q (w 0x1b9c37286e3052a 0x8dc06c86ed043e 0x8de11b86e2885b 0x1bb414a85f30da1) (w 0x113611b843f8276 0x1d4a22ac6ed0a8a 0xfc406080f5019a 0x10b43bc815d0d42)) (q (w 0x21b2060c4550dda 0x3362ab87451372 0x88a07ac81f0da1 0x1bc42cc846505ce) (w 0x38c0ae8541019a 0x2b5406b81b701be 0x4ec14a844d016e 0x8dc21680d90dda))))))) (q (q (q (q (q (q (w 0x16640c340cd8182 0xc1436888910de2 0x51c14a40d7852a 0x1b9406b865b051a) (w 0x150410f8851019a 0x30421680d90dda 0x1adc10240c18dd6 0x1dec3ba897e819b)) (q (w 0x26dc36840d78892 0x4ec2a086e70dd2 0x1a4206cc6ed0a8a 0x10e43a381190152) (w 0x1a42054c0e90de2 0x51e0228057005a 0xc54284839906e9 0x1c403085cb066a))) (q (q (w 0x53c0a88691005a 0x3043768541043e 0x10e40a3811b0872 0x2a405580e90de2) (w 0x1b9c36880c10276 0x36437685450dc6 0x10c40668486805b 0x1b8c038c3eb02ba)) (q (w 0x1bb4060802d0b46 0xb63768545087e 0x4ec01680f503fd 0x14aa016c6ed0a8a) (w 0x904272806f0a22 0x113c54140a983c2 0x36649787e6819b 0x1c207ac211095d)))) (q (q (q (w 0xb41d240718b46 0xb4350413b8dc6 0x15144fa86d0805b 0x1bb43788449052a) (w 0x4ee09d821f0dca 0x4ea0aec5730969 0x30209dc6ed0a7e 0x4ec37686e700e2)) (q (w 0x9cc37840718dc6 0x1bb429f88428277 0xc14038821f0dca 0x87c37286ed052a) (w 0x1fe41b4898c80e3 0xe520c3c3f10b46 0xe840c38af708c6 0x168c01683f102ce))) (q (q (w 0x1bb406080710dce 0x154c4b083f6805b 0x4543ee4071805a 0x1e3c38d81370d02) (w 0xf1c1e282eb081a 0x10f438740c18156 0x2ac01680c1078a 0x3042a686a88183)) (q (w 0x91412d80710dca 0x2143b187da80e3 0x1c4c38b88eb0716 0xf24175802d132e) (w 0x96c38b89a30156 0x15343848085848a 0x306016855307ee 0x29c209bc2d712a1))))) (q (q (q (q (w 0x61e35486af0752 0x23fa042c54d0109 0x130c34080290096 0xbac04287030e0e) (w 0x91412d80ab078e 0x15343844085805a 0x61c06080850dfe 0x1c603887cb02d6)) (q (w 0x1c6c3918abd0e1d 0xdc3e7881d078a 0xfdc13e820d1422 0xf3423580e9146a) (w 0x1f2c00a855300e2 0x91412d80ad0156 0xc5c13e4085805a 0x1824344887d0b6a))) (q (q (w 0x22c1c5839f05ae 0x61c35640c1848a 0x1f2c0b583b300e2 0x4da038c085005a) (w 0x1bac1cf800f0116 0x91412e81eb068e 0x279c0604085805a 0x30605680b30716)) (q (w 0xb404286eb0986 0x4de4458362810b 0x1bc20c3c0370e99 0x10ea042c6e7010a) (w 0xba20f0c609154a 0x1a820ffc245042a 0xfd2038c071010a 0x96c37986fd002a)))) (q (q (q (w 0x21612287390f96 0x30401781ff00c9 0x1bcc261838b073e 0x4c12281370e06) (w 0x1094383402f805a 0xb40098085005e 0x153437f402f80e2 0xbc37a870901ba)) (q (w 0x1a92017c02d00e2 0x1a9c351801b0056 0xb4038802f024e 0x13cc54f89188057) (w 0x12f43f8838b0116 0x96c05687cb002a 0x176a017c02d048a 0x11143a7812b0d12))) (q (q (w 0x157c59882d5055e 0x96c05687cb002a 0xbc3754065848a 0xe2c04583fa805f) (w 0x91425e87f1016a 0x93c4864071805a 0xecc03886ea810b 0x4c1a5402f805e)) (q (w 0x285a017c02d005e 0xb425e82150ffa 0xbe01786f080e3 0x2b448c81ed04c5) (w 0x9143e5825b002a 0x1fc407c408b805a 0x13cc4228245097a 0x244410540b5805a)))))) (q (q (q (q (q (w 0x55c556856b1272 0x2d42ab88790a3a 0x1824319808b08a6 0x13cc422860d0bd2) (w 0xb412284bd0fe2 0x9143f88609034a 0x13cc42284bd033a 0x79c43740b5805a)) (q (w 0x211404580b50183 0x1c2c38884f30fe2 0xac25e8245005e 0xd6c43c402f805a) (w 0x3c562842a8117 0xe2c54f86090be2 0x1834307808b108a 0x13cc0388a9f108a))) (q (q (w 0x1aac35386af0716 0xb401584bd005e 0xc9c01880f28057 0x202c43e84490232) (w 0x174c1c5825b0492 0x3761198b02805f 0x21f4416868102a2 0x10bc321802f015a)) (q (w 0x16e408086110d16 0xbe304860d0c1e 0xb4093c46b0ddd 0x14f44ff83b08257) (w 0x6960b985ed091e 0x96412d8015015a 0xbc2af82470e6e 0x112c2c441ed8716)))) (q (q (q (w 0x10641bc41ff89f2 0x112453d812b14fa 0xbc2af81ff03da 0x2c7434041ed8716) (w 0x14d42ab88ff0096 0x25244a184450896 0xb40f684fb1192 0xb943ee41ed8716)) (q (w 0x1a2c1938331022a 0x189c31d82d9061e 0x88e1c585b10b7e 0x4c377843d0ec5) (w 0x46c11bc02d0dca 0x88c0258327006a 0x14d405988390256 0x2364447825904be))) (q (q (w 0x76c0ec8a9f09f2 0x17b20ecc38b03da 0xb940b9830f0c72 0x4743ee840b00a6) (w 0x6434041ed8716 0x37444f422380a6 0x7b431c861502a2 0x142f685f70be2)) (q (w 0x4c1d981a502e6 0x13e427d838b0dca 0x16016825d0446 0xc60258031064d) (w 0xa8c152868b0009 0x279c0958ac50abe 0x1627d838b03b2 0x1a2c51b8771113d))))) (q (q (q (q (w 0xae417881010c7a 0x13ec27c80050aae 0x161c581d913ce 0xd042f68639113d) (w 0x974111889d02e6 0x2524222844b0a6a 0x279c0958ac51192 0xb41ed89430716)) (q (w 0x225c4a4810081bb 0xf6c06e81a58aae 0xe2c0ec89e7000a 0x148c30a8232800b) (w 0x20b41a1805710fa 0x8dc1c587dd0816 0x2dc1c589e70256 0x13ec0ec8005015a))) (q (q (w 0x256c3c540dd89f2 0xbc4080887d0d16 0x13e406e85570572 0xe2c0ec89e709f6) (w 0x227a002c005015a 0x112c48686390682 0xb04464861f0c46 0xe2c4f3812b158a)) (q (w 0x144a183db034a 0xb41c581d913ce 0xb41a3802b0dd6 0x12c19340058de2) (w 0x253401740dd8612 0x3742798a9f137e 0xbe01684bd0716 0xbc1ed839b1589)))) (q (q (q (w 0xe2c27989bf153e 0x1bc4375802d097a 0x1a84373802b000a 0xae032830c800b) (w 0x165a017c8a31589 0xb426486ef0a9a 0x1d54319820a8257 0x256c01582b905e2)) (q (w 0x914007812b0aae 0x17c02d84c90d02 0x15442cb402b805a 0xac36884c90dde) (w 0x1b92095c02d0dd2 0x256c18381a58aa2 0x1b4409585570172 0x132434086e90056))) (q (q (w 0xb400287e100b6 0x1082015c6eb0de2 0x214c3e980830aba 0x170c3f083010716) (w 0x1a0427989430682 0x494016805b0992 0x13cc4a18a9f0682 0x132402d838b0d02)) (q (w 0x1bc401687e10602 0x40415182968107 0x170c4b188790d0a 0x198c26483970fc2) (w 0x20c378802d0716 0x1b9c37580050056 0x16ec0c381bc800b 0x15c430682570c6a)))))))) (q (q (q (q (q (q (q (w 0xae01684c910c6 0x20e1158a910389 0x217c30285e502ad 0x155c0418839016e) (w 0x2e601684c900b6 0x774100828f0b05 0x2dc056802b07fa 0xb402d805111d2)) (q (w 0x1435040518aae 0x227c0fe8a80800b 0x105c319863d0c1a 0x1204487890d0892) (w 0x4961c587ff0fb6 0xb4101854906c1 0x12095c0050dde 0x8ec38a418793ae))) (q (q (w 0x217c3e48862838b 0x7b600686ee83b3 0x44c3e741fd8dca 0x110c4a2843313f2) (w 0x12f41c58991064e 0x127a119c305005a 0x8cc3754237888e 0x142a4812b0dca)) (q (w 0x3cc46b4005830e 0x1f4444340038006 0x9141b180e9102a 0xe141d689e881e7) (w 0xc9c2d783dd06f6 0x4543f2820d0d6a 0xd8c0748a35015a 0x1b9a08ac02d0986)))) (q (q (q (w 0x2b44c24005800a 0x9144ec84cf0ede 0xbfc1bd85828257 0xeb441c88da830f) (w 0x16bc39e87cf1246 0x130c0748a35117e 0x1a82106c305005a 0x104424e4005800a)) (q (w 0x282404983348467 0x8ee4b086e48127 0x17a400b890702ad 0x217c359860d03c2) (w 0x155c4da80290986 0x11c54541e1805a 0x9ec50885f9006e 0x2cc056810f0fca))) (q (q (w 0x130c2ab89b503c2 0x27f2023c02d048a 0x252401882810e4e 0x130c1c7884d057a) (w 0x2dc42f85571072 0xffa018c0b9005a 0xdc20e81bd04aa 0x19242da865d0e9a)) (q (w 0x130c304860d0c66 0xac056805b005a 0x130c02d895b1072 0x1e8201bc0ad005a) (w 0x17fc1bd8385122e 0x2e626189bf0e0a 0xb442a883104bd 0x10c411386c0821f))))) (q (q (q (q (w 0x43c05589c70d32 0x2a7c0608377071e 0xf84279802d0986 0x91c080858a83c3) (w 0x2d4078825b0a6a 0xb423880b909e6 0x1b8c4e383568173 0x2ac05b8471016a)) (q (w 0x116408740b98172 0x130c05c80c103c2 0x1d3205cc4f3005a 0x89e2dd81e18612) (w 0x8ec00280b90dc9 0x306060810e8173 0xb8a05cc0b90de1 0x2d408089bf063a))) (q (q (w 0x258c261885f023a 0x43e01685571072 0x7741478825064d 0x155c55688790d7e) (w 0x2dc01684c309e6 0x226c08d4241815a 0x26fc1718309063a 0x90403c82b90202)) (q (w 0x43c05980ad016a 0x20e443c89630986 0x5ca087c02d0aae 0x178c2f785cf0006) (w 0xc240ab825d0bca 0x2b34171838f0a72 0x258c05a8101137e 0x130c08785571072)))) (q (q (q (w 0x2612001c02d10be 0x26fc171838f0612 0x90403c82b90202 0x2d400180b3015a) (w 0x21e42ab8839021e 0x1bc401684c312c6 0x8ec00280b908e2 0x2d627980c08007)) (q (w 0x30637289c70dc5 0xaa087c85f0201 0x2cc056824107fa 0x2ab40288031021e) (w 0x155c27988390106 0x130c4b188790b86 0x2e4378802d00b6 0x8ec00284710006))) (q (q (w 0x206c04940039026 0x49c001403180f6 0x22d42da4051805a 0xb7c391407b8bfa) (w 0x1c8a049c3cd1212 0x2e61e68885001a 0x17fc2c583db0201 0x2d429c853104b6)) (q (w 0x24c05c84f3083e 0xc261800500a2 0x2aa45384093805a 0xd94261801b0f56) (w 0x173443840b5805a 0x15c426894912b6 0x155c01684c3071e 0x12ec084803080af)))))) (q (q (q (q (q (w 0x10c4082809902c6 0x1b4445486910b4a 0xdfc05a82b700ae 0x11c42a9836511a6) (w 0x217c2b284c30036 0x1b8c1b186f1005a 0xc601684c30036 0x2c840ab8ab50fd1)) (q (w 0x179c01684c30c12 0x2b5408c80e300f6 0x15e47481d713b2 0x130c238803100b6) (w 0x402018c02d10be 0x217c4b188d305c6 0xb426183050de2 0x24c2388031041a))) (q (q (w 0x1ea018c003000a 0x130c00d86331242 0x16c05680b3005a 0xf5408887e680f7) (w 0xc1427982ad1096 0x6c00280b900a2 0x2cc01684c30006 0x11c07940518062)) (q (w 0x191c3338324808f 0x39c4a740938f8a 0x155c41c897106fe 0x6c4ad8092816b) (w 0xad2071c02d0986 0x253c323860909b6 0x20e4261804b10fa 0x2d4071802d0aae)))) (q (q (q (w 0x11e1b28557008e 0x1ddc123865307fd 0x6c01580e3006e 0x20e41b280ad0166) (w 0x155c02d895b0106 0x2cc023802d0986 0x4540794047815a 0xe1426d851e8107)) (q (w 0x6c07180930ab6 0xb40c3805b0986 0x11c402386f0816b 0xc0188051000a) (w 0x93c41280e2808f 0x6c2ab83650cbe 0x1bc401683050986 0x2cc0568051008e))) (q (q (w 0x80a018c0030062 0xb4001803103da 0x1462b7825a808f 0x119417389bd0975) (w 0xcaa071c1690862 0x1423885810106 0x15a041c0030062 0x16c01684c310be)) (q (w 0x14f4497864a80af 0x15641d6807907b2 0x20d412b8255016a 0x3ce05680b3005a) (w 0x16c074812b0235 0xabc31482da8213 0xae4123840300f6 0xcb42ac80370056))))) (q (q (q (q (w 0x16c261801b016a 0x8bc05680b3030e 0x3cc11881090456 0x11c4041802d00ae) (w 0xc0188581000a 0x21343484037808e 0x15e01684c3060a 0x80203dc9230401)) (q (w 0x1e440184f5131e 0x1cf443f884b0f9e 0xb418284c30036 0x2d608880d88107) (w 0x1ea06cc20d0da1 0x209c29c86b105ca 0xc14261801b04b6 0xadc071407b805a))) (q (q (w 0x1ee23880d900f6 0x13dc4c782b90745 0x20c29d83ad09ea 0x6c43f884b0f9e) (w 0x20e01683050986 0x1ec06cc0b30169 0x130c00d84710106 0x1402b8305005a)) (q (w 0xb401882030006 0xe3758037008e 0x4043978567112d 0x55c1c38322800b) (w 0x19e44d04031867e 0x133c48f83d510c6 0x6344cd403793b2 0x20d40df825704aa)))) (q (q (q (w 0x132438c88c7089e 0x155c056805b005a 0xd0c3bb8676808f 0xac0028a971342) (w 0x2b4059803700b6 0x132414c80470aae 0x225a015c05b005a 0x234c42b878b05c6)) (q (w 0x12f4185865f049e 0x11e016885f060a 0x191c05989450125 0xc2c32f824f008e) (w 0xb44e58305097a 0x1af41e98324808f 0x400b80110a7a 0x1e1c12287f70c92))) (q (q (w 0x26d43fd82f10bfa 0xc35040578aae 0x217c2e4831a8007 0x260c1b289db0f0e) (w 0x25c40e1407b805a 0x5bc4c583af01d6 0x91453887cb09b6 0x95c0ba40838aae)) (q (w 0xd9403d8083005a 0x1c5c2a4870080f7 0x24e4c086e48107 0x38e08d86950649) (w 0x8ea079c8ef0105 0x2592084c02d024e 0xa3c449410f91ae 0x231c04a81be8223))))))) (q (q (q (q (q (w 0x200403f40958aae 0x25414c800510c6 0x45601684c900b6 0x2a5c0b584d90ecd) (w 0x25414c80051502 0x1c2401684c900b6 0xc208ac513022a 0x113c04e85e90096)) (q (w 0x17e42dd88050d6a 0x2b44b887e5021e 0x3a451a89b50166 0x155c09b83630052) (w 0x42400185130da2 0x217c00240318476 0x2c94018400591a6 0x144c01b81148063))) (q (q (w 0x6c0158004821f 0xdc264805b012a 0xc40878471005a 0xc289823b0212) (w 0x1bfc2a48710800b 0x1600285748057 0x27740b5823d0311 0x3e412d87870542)) (q (w 0x14342964031848a 0x1a441bb824312f2 0x254c17588eb0652 0x51c01880ab0792) (w 0x1a3421e823f09c6 0x154c00986ef0536 0x12f43f8826f0006 0x1b940168005048a)))) (q (q (q (w 0x50437240318dce 0x2be2018c031006f 0x2560a586ef08e2 0xc604980030062) (w 0xc4a032c2b900c9 0x235c3fb40f9848a 0x12f43f8802901f2 0x1e7a084c02d048a)) (q (w 0xca41c184790eae 0x4243448113002e 0x1fc430480f908a6 0x1940148245097a) (w 0x128c1ff4065805a 0x1d5c54a879f10c2 0xca418083870c86 0x44c0ab8017064a))) (q (q (w 0x4242f484530d12 0x1fc442f860d0c12 0xb40148245097a 0xd0c27e84028213) (w 0x2a5c43188450eba 0x42405b80f90572 0x1cbc184808481f3 0x12f430681010b76)) (q (w 0x1ffc19f8682810b 0x11140ee41098706 0x13fc44b886105c6 0xb425e85570212) (w 0x218c208850a821f 0x191c3e284008227 0x2a140e6841103ba 0x42405680b3016e))))) (q (w 0x21401684bd0aae 0x2cc542810f0226 0x12f42ab8109015a 0x19407c4085805a) (w 0x12f412287f10052 0xc2898037005a 0x18c031000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16107372597),(2,83569729249305),(3,220453289377796),(4,123703179010133),(6,139102516093015),(7,4169432588349610565637),(9,7933054781343073214504),(11,37936842579973),(13,66527433515093),(14,7969822190145161576581),(15,314474553042879639991171342361),(16,1013427026428895272),(17,4686017986908496977961),(18,127557577244821),(19,16979255381),(20,572025875844210733),(21,123153758814294),(22,983093),(23,4686031492757160575020),(24,5608382202842936836121),(28,855785096552194183),(29,132501419229224),(30,1013428127484280985),(31,103366374359080),(32,69521425955105634350530710),(33,9372063008604333727829),(35,38388006922701499697373209),(36,88255421988844984502124548),(38,932349589020999830),(40,563009331076177940),(43,2576175536109418326524828693364756),(46,14499703821029274386472),(47,572019281592967209),(48,79723788034088),(49,84121834545192),(51,79723788017704),(52,84121834528808),(53,84122371432488),(56,4169428084749983195183),(57,27808467073957205939494936),(58,9408924967160140472465),(59,314474553374970580061811040311),(60,68725852823612),(61,172884213875440686321537051538351787941912),(62,572010484829167641),(63,21104030011616000391473323672754102313),(65,126452293746774),(66,2576175538527306904277680979648533),(67,549710667369788644338594611334),(69,1010281480482142292326658924641),(71,38386900045998382567800838),(72,5132043908648479122925895566794792),(73,1032278),(74,16175079548),(75,14429397097),(76,80274080735272),(78,237713202851774116047855476780),(79,7933054781343543337013),(82,490926998093725742),(83,572025878461775924),(84,633902075796035834797947617425),(87,123709421158521),(88,129757875568680),(90,257517825407303985466127327236),(92,9371959368638165622871),(93,139104932995124),(94,20770952211765379494974515999617990660),(95,3099363781346339233798),(96,1139534410715676756),(97,828752501658509364),(98,314467903212934435990243786758),(99,10000425012),(100,123709555384467),(101,959370085729984564),(102,572024229798273103),(103,10268876852),(105,6936804518167793008680),(106,117108257234996),(107,38387195238940656766492694),(108,257517825407304000859424350229),(109,14295408692),(110,468430991464275975),(113,2109583545020262135435386563919876),(119,314474553374961569013124489260),(120,4686031501553253597228),(121,8456552534),(122,4095645615356193062959),(123,1080990362929733719),(125,117110606168116),(128,283758665985802284),(129,3173222820734921252885),(130,14295687315),(133,118761685901447),(136,906210496763906644863879987281),(146,172884213875440686321905959397128233386016),(152,633901773564549401548370428064),(154,968391028141760564),(156,1842018978516606982),(157,1143967637505220663),(158,4685941425711475925000),(159,8892123368331013423144),(160,1761334),(161,136354543091924),(162,7010483408622471749767),(164,468430988847120391),(165,141303419248764),(166,76473450434700800018809047),(170,558508482442772561),(174,5192928275054083547768540738543638),(187,77380660763244850986803241),(188,972895730904744068),(189,18740600954530314533937159),(190,101165002293288),(191,11073388584),(192,127007888285736),(193,11611045940),(194,1044952221337305140),(199,77379554490088415019925649),(200,138553498247253),(203,138553499222109),(205,255033179546553311831286497284),(206,495453140528062471),(207,38085000704551694606196761),(208,1013432526336352469),(209,27204041017110589860069415),(210,1499222),(211,96218475716648),(212,127005338427432),(213,100616522227752),(214,127004801294376),(215,9445746395516713492633),(216,1116994424627699753),(217,9298239993615932465245),(218,309512213530320777191709065236),(219,463918594938707993),(220,17531453724441157293981700),(221,38388006927186405009727526),(224,62129386627089),(226,1035945570361876582),(227,8597011484801921089576),(228,128105521225768),(229,128105520898088),(230,563017029805056045),(231,8560118009300832780328),(232,8560081975006121230376),(233,8560118003803140194344),(234,999899734134145169),(235,562979093499682836),(236,7969952814323684827189),(239,220455974060076),(240,97926828775469236382392324),(244,139096341798996),(247,68727664771117),(248,309513120224451282288920018948),(249,12819341489),(251,990899681772175508),(252,468425493705162760),(253,1135039063063625924),(254,117662039375993),(255,572024230469443663),(256,3542193746401240399948),(257,17114497145),(258,77379554494590914934702240),(259,572014334193311791),(260,10773137257317103992836),(261,97926090784100854744367129),(263,30239925592079),(265,563000536124137532),(266,61026586763311),(268,574473698252265853157117050920),(269,247727118711201797),(270,77380660763244850986803225),(271,1761400),(272,84023517582450822507331602),(273,4169432588348402376709),(274,463918594536169494),(275,1002829358649933491905344110596),(278,6612380001716673094515911618576452),(281,563012082338586711),(283,1405099412452957890651952283650795377183105042),(284,132503030849576),(285,835670),(287,16175145000),(295,572025879132741702),(296,5030572426814613989120105539313717),(297,20605326104474070000755352377250660396),(304,103916265185332),(306,103366442385460),(307,103366442254388),(308,101166076821556),(309,103365100077108),(310,846777896022474804),(312,29017724939481407440912404),(313,572010484829167671),(320,69827377619015),(322,101717106917416),(323,101717107744820),(324,136901614297140),(325,101717107744808),(328,136901613223976),(329,136901614051380),(330,2039910),(332,38388006927186405009727496),(334,1116994424628510761),(335,31435871780660138572193801),(340,455617248347862551842549194822),(341,8892267488468502978696),(344,4132561611055247695909),(345,4648854256392002174998),(350,468421095859625989),(351,88859885128365020432220200),(353,102815344263220),(354,33249297426088228964261943),(355,16980091054),(356,257508152820024850473084444693),(357,563017027187785773),(358,1639371844329447468),(359,16980353230),(360,468430991934496847),(366,7231862348606625349765),(367,4686017986907825692697),(368,130304812490874),(369,468430990793498671),(375,4686036006254808907861),(376,1783494176009527342),(377,382851053470777349),(379,1013428677710028948),(381,2271887384668280129627101616799752),(385,309521886191328365325746274324),(389,572025879065714767),(392,139104396050596),(396,53327991832593),(399,16980517089),(407,2662693),(408,224306412503116),(409,123709487784007),(411,468430992605569092),(413,1139511871801598004),(415,68727664648261),(418,9445872500154771898583),(420,140203169316985),(422,70126220505421030774726681),(424,69521425955105632337182783),(425,544974042382540825),(426,4169459613798350053421),(427,138546787303478),(430,215419098289421144135301373970),(435,77379554463065167384600736),(437,572025879736803407),(438,463901000940683289),(439,4685756755037546512428),(440,1012721998336620022627687407632),(441,563000534513369133),(452,1787976884513071108),(456,418881500093194260),(457,4464575975085928947734),(462,15101239320),(474,463922444504473638),(475,15570600005),(476,117110270533672),(477,1144046262183272535),(480,7969952787933526999120),(481,563009333156831302),(485,1121528813467402393),(487,139102583201876),(490,1842001386330562566),(505,9445872500154771120212),(515,1153061708514443439),(516,1013430326977044532),(517,37480279454750158468251680),(519,1085487367232561192),(521,15638257704),(522,26296276646654006083641348),(525,172884213550892417266390405701732030316568),(529,55617339782618253926080599),(531,414377900196921350),(532,986405427121127564),(538,15089828494601804316697),(540,17114554581),(557,314474552489441285133971152949),(563,14967038156),(564,572025878663061551),(580,76473450434700800018743456),(584,1139547610023633080),(585,9445854480808056922164),(591,20937612838342158098752097202355773458),(600,549710667369563436866280407063),(601,468427693399597064),(614,1117024664621465641),(616,1121528813467664568),(617,127556502585384),(618,16712015912),(619,3837386691972967079983),(632,562979093835259945),(642,232759024621528839717696741380),(643,11953958580309893677126),(645,37783064338996525166714933),(654,4686036006805437251688),(658,15053106167432971141196),(659,123709488275508),(660,1139528365683712054),(663,4686035995257410584622),(682,84122572062760),(689,257520848127757985293758201926),(692,47832917008403),(698,1032294),(701,1139547610023633084),(703,117661972242536),(705,544979540074897433),(712,8892267487368991350926),(714,1044951674131873844),(718,1139547611097374772),(726,213856219611140),(728,216055242866692),(729,123314270987379752888311884),(730,218254266122244),(731,508960090381033489),(732,213858904293420),(733,222652312633348),(734,37782510954677715259981856),(736,10000318516),(737,38387232159432809629687833),(738,572019281996030039),(739,2555893131643738328004791447756841),(745,3252503),(747,101715093651496),(748,563017030140936269),(751,3318043),(756,3318049),(757,3350817),(760,3252517),(769,257520848127785008541058302022),(770,216057927548972),(771,563001636575420442),(772,217707194990636),(773,3837359663229853573145),(774,222105241501740),(775,224854020571180),(779,2662705),(780,3350833),(781,216060075294796),(784,1153061707440685272),(791,18135842856281025699545094),(794,3318085),(796,3187015),(798,3252551),(800,27808430162463454560198676),(801,222657145061452),(802,14757823148216879308818),(803,217709342736460),(804,26643054691),(805,27381252195),(806,26374619235),(807,2271887396154698909608893827563536),(808,3136266277794537988117),(810,3320765255822310834192),(812,76171182113325093094850600),(813,2039934),(815,69825901322327),(817,563012081197359145),(818,3318111),(821,3285359),(822,1139533859148005463),(823,16979533911),(824,255044061059634071796221026329),(825,120960574455877),(830,21104030014087648602418576122127507497),(835,31131979875570177766735876),(837,69825498669118),(839,14429610036),(841,1139528367697166352),(862,88859811125191751070040070),(863,3542202753600629358668),(864,8302034751048126169233),(867,27808430148951558582378502),(868,10847144930335655264275),(869,279807698175818431620207411216),(870,38387859348748908074704921),(871,468421095188398085),(873,7896161326732369788982),(893,572025879132758024),(911,1459212464192790532),(914,56631157776466),(915,37782363340203724858834988),(916,468430992672677956),(917,76473708635052641626783785),(918,1837530776414593102),(919,69827377741886),(920,51682885672982),(921,68727060734029),(925,77380661380305078804144288),(926,56631157776406),(928,391843406298685460),(931,53327991848977),(932,572017629976780822),(934,11953958580309222031364),(936,50583374045204),(937,10268893316),(939,4132561606655657492524),(940,8302007711854148894856),(941,563017029201076269),(943,141303955308668),(944,50583239565331),(946,563012082338611285),(948,10805780576),(949,7969822186296669438048),(951,238718270792998917),(959,101708315557912),(960,4685981958111276490793),(962,999917878961578119),(963,30240126828564),(965,3320765255823988736044),(966,140754468700212),(968,14832804046),(969,314466089934835922396606816260),(970,76472417223339398754893865),(971,468427692258238472),(973,123709488152729),(974,468427692124217361),(975,69827377856604),(976,572019281996005438),(978,15570600045),(979,2576143351783574328584661903982636),(981,69827377725500),(983,84122639843460),(984,10268876934),(985,1824004580007124998),(987,33854018585810625662386222),(988,572010484829143110),(990,15436030057),(992,3099219650765100589062),(995,139100905914420),(997,32989040255012),(998,572010484829167686),(999,67625804152854),(1000,1769943792292634630),(1001,62128917299292),(1007,508960088904769544),(1010,30240126844950),(1013,8522958762590473715752),(1014,207992666979528472166138044437),(1017,4132561614353581309996),(1021,32989040254996),(1022,468430989786751023),(1024,563003285439995957),(1027,15101239449),(1030,544992182982221831),(1031,53332153114644),(1036,633902377325937933077214322729),(1039,463918594066292761),(1040,309511305987302251089151295506),(1043,563000534983155732),(1044,1139542655241158743),(1045,33549831559837081724575750),(1046,468427692728123400),(1049,936832844864536709),(1052,563017031214342189),(1053,4464575966839121977352),(1054,968391031027605556),(1058,69826370822199),(1059,120411020501140),(1061,4058752127208035762198),(1063,139102516609076),(1065,572024230469492830),(1066,29140346839060),(1068,468430992404308006),(1070,4685981958109665878057),(1071,68723436593172),(1072,69827377872990),(1073,68725651234869),(1074,21103705443539299784353635982117109780),(1076,968391031631585332),(1077,508963937061052424),(1081,549493036447866899),(1083,168797335660604134706836356310732061687814),(1085,309510702520629220342969499668),(1086,218254735982601),(1087,56630687973398),(1088,495453140528324646),(1090,9371959417022582866041),(1092,76776124715054913040326708),(1094,1035951067718557792),(1095,29139474259987),(1096,4685981958110806728745),(1099,69827377872958),(1100,16980295892),(1101,3173083187703512612868),(1104,34088551653395),(1105,69825297096763),(1107,468430992672219143),(1108,1318928),(1109,3837386691973973729321),(1110,139102718173236),(1111,391843407506776071),(1112,1067415241476603984),(1115,22542136057878),(1117,807167736395659412763515887655),(1118,567488191557648428),(1120,53332421566486),(1121,490925348289355796),(1125,69825498677327),(1126,4132331908230449299472),(1127,314470621930798349222781698064),(1128,3837386676580274069545),(1130,1892406),(1131,29138736037893),(1134,96114288681857373186736174),(1135,1139533865389334624),(1136,4464607518426269147177),(1137,4685981958108659130390),(1139,38388006882153158119112748),(1140,22542136057876),(1141,468427692124086289),(1142,468396903785209861),(1143,1892478),(1144,1297059234885861385),(1145,544757998046270071656327864399),(1147,70126220505415531538866201),(1148,68725181653069),(1150,33854018585804027250196524),(1153,12819292332),(1154,1892438),(1157,108311090102342),(1158,1824027674583752780),(1159,1783495277937418316),(1160,299615645461923311531780677652),(1161,68726725247067),(1164,2089231806845254059076751080964100),(1165,1837518131426869265),(1166,936845489315389576),(1169,62129319985231),(1170,84122438541352),(1171,455617247499303321650634432599),(1172,572013784035156053),(1173,423386197420032007),(1177,7933059319581545537686),(1178,12349120564),(1180,508963937061117969),(1181,52232909922324),(1182,87046238094972701852762121),(1183,120960776315013),(1184,549493036112338997),(1187,119861063303365),(1188,4686022496006152257583),(1189,534838459649448171793478631492),(1194,1139547610023633044),(1196,563012082338209833),(1197,4612235519711314026504),(1198,140199410892852),(1199,139102651064473),(1200,1761382),(1201,572025879736934462),(1203,123709555384468),(1204,314474552969038610054706028588),(1205,1135039063399112893),(1207,468400752277233669),(1208,69825095983126),(1209,68177841807444),(1210,51682885427219),(1211,8322211925),(1213,12281938005),(1214,7342272572326658105385),(1217,571987392802971689),(1220,38386715538020300621275180),(1223,4612235519711314026566),(1227,131956831363177),(1228,59544245663954205842030668),(1230,56631157776435),(1231,1764713253186827332293595865694212),(1232,13429792697192867651637),(1235,4686036006804967399511),(1236,572025879535558743),(1237,4464575975086398824489),(1238,563003285574426644),(1240,140754468642868),(1242,572024226576769071),(1248,468427693265363014),(1250,16980090932),(1253,56630687506451),(1257,3837386660635610390535),(1258,31435023095305515644919826),(1259,2089062),(1261,562980193548214313),(1263,495453140528414807),(1264,4132561616001506328620),(1266,544997683157966889),(1268,4649011904371877331020),(1269,16624648652234798334525444),(1270,119989651124386389173518340),(1271,563017029335531597),(1272,544997684231725141),(1274,463922444504588329),(1275,4685936918815998140457),(1277,139104060448956),(1278,309512818251381413798393987076),(1284,123709689569425),(1293,4058752127205888016406),(1306,391847256133115929),(1307,572025878663061566),(1326,9445746397715535364256),(1330,572013783833829438),(1332,468400752277356569),(1336,69827377856572),(1339,495453140528382039),(1340,572010485164728400),(1344,68723436593188),(1351,468418346275381273),(1354,68726725271643),(1359,508967238012370989),(1366,4612235519711716900941),(1378,558479892791279660),(1381,468430991934283783),(1387,17113473095),(1391,468412297619251205),(1401,1499262),(1403,15101305038),(1406,1819484489450373164),(1410,68726724984891),(1416,441397847553171506),(1432,69825297080375),(1434,37480242588286357860892692),(1440,382836208453361669),(1441,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11e40da84df1225 0x19e419b83290706 0x183c10d801700a6 0x91442f84bd1232) (w 0xb43fd878703d6 0xc60188092806f 0x18d42dd887d03c1 0x18d411340658c12)) (q (w 0x12f4032860c81f3 0x426336870e80cb 0x11c087c9730059 0x44e01684bd0036) (w 0x82208ac5290dbd 0xa7c2dd85390bea 0x45c08e80e700a6 0xb44e584bd0e82))) (q (q (w 0xb41e786ee81cf 0x28d41718036822f 0xb418289cb097a 0x96c23a899c806f) (w 0x267412e411d904e 0xc94193801908ee 0xc1401684bd00a6 0x18d4025874c824f)) (q (w 0x12e2f685f50b5a 0x12bc43f80331055 0x97429c853b13be 0xb418284bd02e6) (w 0x49c02582bb0067 0x43c42f8037023a 0x272c25e801b0a26 0xde073802d060a)))) (q (q (q (w 0x1fec46b81eb0335 0x217c4e580e90f0e 0x277c41584ae81cf 0x97c12e82bb0a72) (w 0x402983250032 0xb442f8305097a 0xaec461805080a7 0x39c029804b0066)) (q (w 0x12f400d830510be 0x452019c02d1396 0x67c025c0b90a96 0xf3401980370212) (w 0xce089802d097a 0xeb41af80f5093d 0x1cf443f884b0a6e 0xb44e58305097a))) (q (q (w 0xcc05980b5006f 0x6c18285130226 0xc018802d097a 0x21545624031800a) (w 0x29a412f8247040e 0xb425e816f0ede 0x2b142518b108067 0x28412d816d01e2)) (q (w 0xcc44d8249111e 0x16c09e85c30232 0xce184802d097a 0x4040df84a9112d) (w 0xcc42f81d7119a 0x12f402d813d0b86 0x96a028c02d0632 0x229c46685391146))))) (q (q (q (q (w 0x14e01684bd101a 0xbe029802f0c5d 0x14e0b6885514d1 0x11dc017885f11cd) (w 0x23a418c80510b06 0x4f42e180530232 0xbe01684bd00b6 0x18bc12d8539114d)) (q (w 0x55c04681be80a3 0x18dc29e85eb094a 0x9c435f871f080a 0x91c15388a30ede) (w 0x23a40788ac509fa 0x14c09e8051005e 0xce425e805b0232 0xb401983530b06))) (q (q (w 0xcb43ab8a948067 0x162c33284fd08a2 0x155c30681010b1a 0xbc02880330572) (w 0x16c08c85c3027a 0x24c01684bd00a6 0xc400280030a26 0x82c30b8234805f)) (q (w 0x226c071838d101a 0x19441682470816 0x170c02d813d116e 0x8e0168023097a) (w 0x14f2019c68705f5 0x129c2c480518c8a 0x184c11a81bf0952 0x2dc18487d1000e)))) (q (q (q (w 0x4f4019855f048e 0x12f402d80b3015a 0x8d44064007805a 0x18c431b85ad0c32) (w 0x8c0a880070e9a 0x2b405980b7010a 0x12f42e1805b027a 0x3e43064007805a)) (q (w 0x2dc02d802d097a 0x1b9a011c0ad0166 0x2dc05583570182 0x12f42e18513000e) (w 0x18d40f04007805a 0x268433a86770b5a 0x144c011800710c6 0x4f405680b3016e))) (q (q (w 0x1e01684bd00b6 0x14d43a684a911b9 0x1f4412c86370c4e 0x274c0de81e707aa) (w 0x1c0ed816d14d2 0x4f42e180b3016e 0x24c01684bd00b6 0xc40028003005e)) (q (w 0x52c52e86e2800f 0x11c21a8109029e 0x6c32f84490662 0xce4338844106ee) (w 0x12f42c182d1036e 0x422011c02d060a 0xdc2017c3cd0096 0x217c3ab85eb0452)))))) (q (q (q (q (q (w 0xb34158867914d2 0x6c289802f0786 0x27a40298339005a 0x19c440f88e908ee) (w 0x160c16881b70672 0xb40118305097a 0x6c011803701b2 0x12f40188007060a)) (q (w 0xc289802d000a 0x1fec0f587868007 0xe00186a0800b 0xf4c1e881110645) (w 0x5c008853d0d7a 0x18244cf86490002 0x19ec122878710be 0x26d402e85fb0d92))) (q (q (w 0x1fb413d40018aae 0x1e12282d51502 0x93c18580ef12d1 0xb425e865f060a) (w 0x277c1af87248023 0x5c4298853303e2 0x1f2c07583730596 0x12f41228acb000a)) (q (w 0xc82002c2bb005a 0x8e1c184190426 0xbe2ab875b0f71 0x91400287cf0595) (w 0x1fc4314005860a 0x23c2018c02d0992 0x23f430284b30bca 0x11244d480310b7a)))) (q (q (q (w 0xb4264801b08d2 0x11a4018860c8067 0xc601684c90036 0x142c02c813d0f15) (w 0xb4264824f0c9e 0xc2c12786430062 0xb4264801b0cbe 0xf0c2d94031860a)) (q (w 0xb400d87570a0e 0xde3078637060a 0x1064190893d064d 0x18342f480370706) (w 0xde182802d0992 0x180c3e0819510b1 0x217c4318a810832 0xc1401684c90036))) (q (q (w 0xbc02c864e808f 0xc2c12780310532 0xb4264801b0cbe 0x152438e4031860a) (w 0x240f4404b8e06 0x22a029c8df0dca 0x149202ec02d096e 0xeac05140658832)) (q (w 0x13c429a883880ff 0x54c1c087a6810b 0x11f423d88610c0e 0x16e42f1860d121a) (w 0x4bc08380868117 0x2861a281ae810f 0xa051c0ff0005 0xa010c6d10042))))) (q (q (q (q (w 0xbac43540ad81a2 0x48406489248167 0x5843a980010156 0x153c36886ef0052) (w 0x604016800d0a26 0xc11d86e707da 0x8601086e68003 0x7ec02280b30d21)) (q (w 0x2ac17b812104a2 0x104c2a984c300ae 0x84375875302c2 0x1b9c1f680010a9e) (w 0x604016823b001a 0xb400686ef0006 0x2437188ef0476 0x1ba4016823b0dce))) (q (q (w 0x861dc80028003 0x54001810d0a09 0x56122825b04b2 0x19202bc439081d) (w 0x13c53c83230502 0x4342de8153071a 0x18342f4860f0006 0x1124598802908d2)) (q (w 0xbc44f68065802e 0xecc3778469002a 0x1124122892b001a 0x1284477802d0002) (w 0x1b8a059c90511aa 0x2d610186f104e6 0x128400086e5005a 0x226437740b78166)))) (q (q (q (w 0x400980b68173 0x2ce01680b30942 0x235205bc2030de1 0x194439840b38166) (w 0x3063e68449101e 0xbc206cc0b30dd1 0xacc298838909ae 0xc840278023067e)) (q (w 0x1a441c687970ac6 0x14378824500ae 0x3641828003021a 0x10540ae404f8766) (w 0x1bac2d5800f00e2 0x1bc42388553009e 0xc14001810d000a 0x1104016800d01b2))) (q (q (w 0x218c0118602801f 0x364182800f0572 0x5c394400f8766 0x1764306878b0b76) (w 0x14dc1d681990572 0x21644ba80150a66 0x2b2c002800f0e4a 0x2cc001810d0f7a)) (q (w 0x1bbc1d9802d01b2 0x85a007c02d001a 0x83c3fe821505c6 0x252a00ac2450332) (w 0x15a42dd80df002e 0xc45e860d04f6 0xd0c4cc404f848a 0x2c1443181d900f2))))))) (q (q (q (q (q (q (w 0xfb40b0804f0572 0x1456580ad0006 0xc1400a8003021a 0x48448581d880af) (w 0x1cf406f8161009e 0x14182801500ae 0x4343de80ad1596 0x2cc016800307da)) (q (w 0xb400686ef0002 0x3e372800f0dce 0x3e00780210da1 0x1ba4368802901dd) (w 0x2cc00ac02d1352 0x14008400f801e 0x16001810d0da2 0x24fc49287530241))) (q (q (w 0xfb406884310192 0x3c373800302c2 0x84016800d0dde 0x10c37e400f8dca) (w 0x5400280008043 0x3c2a983490042 0x1bba000c02d0166 0x4002c02d0cde)) (q (w 0xd242a980208003 0x5601680b3001e 0x2cc49380c10ded 0xa2c137800f005a) (w 0x8600a80030002 0x154c01081430dcd 0x108a010c00f005a 0x41458029897a)))) (q (q (q (w 0x2cc0e280150006 0x1222021c02d0042 0x180415f8441086e 0xddc1c3837d0c86) (w 0x11403583270d26 0x237c0b0865f04de 0x3f415488290086 0x2cc0e28305097a)) (q (w 0x5400180010516 0x3c01086ef005a 0x168421b8130801f 0xa0c1698a64808b) (w 0x1ec402281ab0882 0x16841f9800f023e 0x3f40b082a91052 0x414584bd060a))) (q (q (w 0x2cc0e280150006 0x1bbc02188df12ee 0x6372802d0042 0xe3404384410781) (w 0x484348892500c6 0x2b40ac80ff04a2 0xc1f2802d0aa6 0x2b44b3400f8002)) (q (w 0x3c373800307ca 0x4c000400f8002 0x22c2009c00f005a 0xddc375857d09e6) (w 0x103415b8485029a 0xb4c08180730ff6 0x3fc0b0845f0082 0x1b4437386ef07d2))))) (q (q (q (q (w 0x2cc001810d0dc6 0xf34009823b001e 0x41e680930002 0x40c27e8270802b) (w 0xb4c12788970e5e 0x3fc22f82fd0082 0x1b9c1f481670f36 0x3c00186e30da2)) (q (w 0x541e680130476 0xf3404980b30002 0x1ef4016400f8002 0x42a8800f0166) (w 0x3e04f802c8003 0x6c400181591265 0xb400080a30aa6 0x3e2a886e7001e))) (q (q (w 0x48c00e87850f5d 0x3fc1f4845f0eb2 0x4c2a881b08027 0x3c23885530ed2) (w 0x132401680010006 0x45c007c001005a 0x21dc3c340138766 0x2cc44ba835d0f96)) (q (w 0xc08688af0892 0x560008983048a 0x2f200ec00f0dc9 0x74224897500ca) (w 0xecc001810d1306 0x15d2010c0130002 0x4010801d0b8e 0x86368802d0026)))) (q (q (q (w 0x84021c8070dcd 0x1c42f40218006 0x116a003c003021a 0x9dc46083dd0502) (w 0x182441085b511da 0x28dc224800712ea 0x91445789db1306 0x246c46640458002)) (q (w 0x1544b786fb0652 0x208405e83ad002e 0x183c32488730a7a 0x260c12280070c12) (w 0x44ed80110aae 0x68a003c003021a 0xbc0dd81cd0822 0xc08680310066))) (q (q (w 0x4623485570002 0x11c29d84f1006d 0x49200bc3b50422 0x269c0ff85d90caa) (w 0x4342ab84690892 0x411980850006 0x8400780b8805f 0x4a44e0808a8063)) (q (w 0x27f42ef87e5006a 0x260c3b0860d0372 0x1c1c20b88011682 0x276c101810d0de6) (w 0x1b4c00186e70062 0xb4000800f0042 0x6c02286fc8067 0x80c37380310066)))))) (q (q (q (q (q (w 0xb400780210da6 0x11c402986ee8067 0xd6007802d0066 0x1b4c00e801b000d) (w 0xcc01a8203110a 0x1e0168021001e 0x192c26d841b1281 0x1834307879f00ba)) (q (w 0x276c2ab84171002 0x1bcc38389830062 0x1b4c1018001021a 0x8400186e7000e) (w 0x5200dc02d001e 0x6c4f286fd008a 0x1b4c10180010dce 0x1c016800f0042))) (q (q (w 0x1dc279807a802b 0x221400e89e5000a 0x80c3698007002a 0x4001810d0042) (w 0x78a002c00f005a 0xe642c88903009a 0x51400540078102 0x10a4037806d1206)) (q (w 0x75200ac1050266 0x6e237894703ee 0x6a010c847128d 0x2d0a00ac0150f22) (w 0x1c04082ab1066 0x3f408280150732 0xc0b280d1001e 0x3441f683c4800f)))) (q (q (q (w 0x4200ac4310006 0x9bc2ab84490bb2 0xc9a008c01d000a 0x41c6805915ae) (w 0x443788691003a 0x1bc200dc6e70026 0x5c53b40118022 0xc086873d0e4a)) (q (w 0x4200bc01d0002 0xa008c01713ae 0x1104375800700ea 0x14009801b0022) (w 0x70434840038dce 0xbc57940078002 0xc00380890026 0x5400e86e7000a))) (q (q (w 0x1324007802d0afe 0x1bba000c001005a 0x3542aa400392be 0xc0fe40058002) (w 0x1b9c2e2875e800f 0x255424982950dd6 0x1b9437683ef0176 0x3543778003000e)) (q (w 0x8fc18840038002 0x1a82003c00102fe 0x154c444400f8006 0x1bbc00380010a92) (w 0x69c030813e8023 0x1b92009c0010472 0x36377800d0022 0x46000826f0f29))))) (q (q (q (q (w 0x1e0200ac00101f5 0x50200bc8e30f26 0x1bbc00680030022 0x9bc395400d83fa) (w 0x40bf80148023 0x5600086ef138a 0x5437780030021 0x154436e40038002)) (q (w 0x22b2001c00d0006 0x4377800307c6 0x3600686ec8007 0x255424882610af5) (w 0x164c4d840118002 0x76000859c8037 0xeea016c289109d 0x1b5a017c5810a82))) (q (q (w 0xbc384881f005a 0x3c2a08015003a 0x3400880030dca 0x1bc2001c0010dde) (w 0x3437780030036 0x3dc37340038002 0x3e00286a0801b 0x25f2008c0010075)) (q (w 0xf7c374801585a6 0x119c0af854d0082 0xbac3ce80ff0d22 0x13241f2883d10d2) (w 0x400786ed0dca 0x7629387088037 0xf7c0b080150081 0x10240d086e901fe)))) (q (q (q (w 0x1b9c26483e50a9a 0x3c00d86ed0dca 0x25643db40158002 0x103420888f30f16) (w 0xb5416b85d90a5e 0x132451b886113ea 0xc2ab84490dda 0x54021800101aa)) (q (w 0x126a00ac6a1001e 0x159420980b112d6 0x6e000817f0006 0x15b2016ca090d81) (w 0x186c20c8023014a 0xb8c29885030cf6 0x111c22188d11156 0x64c4fa83051102))) (q (q (w 0x1bc44eb80010992 0x8e00180930a26 0x16ac378817713ad 0x159423884c90046) (w 0x5400280930006 0x166c40c86e88047 0xcd437884610a8e 0x102406a83ed05ee)) (q (w 0x482017c0010992 0xe4c06f81fb1216 0x128418284cd02c2 0xb434b40318992) (w 0x1c5c38984610382 0x63c34d402d8992 0x16940e08161040a 0x102400185650e3a)))))))) (q (q (q (q (q (q (q (w 0x406a83ed05ee 0x1594018802d0a8e 0x3541f682f7066a 0xbc00184c90812) (w 0x1404980230dce 0x1a843768001002a 0x9ec0c58afc800b 0xedc475401584fe)) (q (w 0xbe403382dc8047 0x2a40f180130016 0x36c34782c302b6 0x4e000823f02fe) (w 0x8fc01185810d22 0x15942d3800102fe 0x1bac2c080050006 0x258437286e70942))) (q (q (w 0x25c372402d8dca 0x169c009402d805a 0x15342a480030aca 0x8c34d802d0096) (w 0x8fc01580050a92 0x40bf802d0096 0x1d1c05f83188027 0x1b92011c00111d6)) (q (w 0x12f407940138026 0x1b2a009c02d0026 0x13cc06e82d50046 0x130c1c5894912c6) (w 0xc1d989610aae 0x1400986e50dce 0x35c00f40138126 0xc373801f81d2)))) (q (q (q (w 0xb1417182368047 0xc144e582250e7a 0x1bc42a387bd0dd2 0x4c01180e91182) (w 0x67c384402b800a 0xac3888547111a 0x8e00980050046 0x3600684130699)) (q (w 0x34378821d13ad 0x1400185650b56 0x8c28980130986 0x149c372400d8dce) (w 0x8e000800d0027 0x136453882b701f5 0xc16f86e90162 0x1ba2015c00102fe))) (q (q (w 0x151c2cd87bd043a 0x8c375802b0de2 0x4a011c00d000a 0x8040f740138002) (w 0x263c1d684f5013a 0x89443f82c50f9e 0xae26183050e7a 0x6b40e880990d21)) (q (w 0x13bc0c2893903ea 0x134c1a780cb05d6 0x159420980b10036 0x4289817f0006) (w 0xecc01586e88037 0x4c07484c30036 0xc00684710046 0x142006c6ed000a))))) (q (q (q (q (w 0x140433d866b0c9a 0x155c37d88970e5e 0x9d40c9818b0106 0x46c04d82c904ee) (w 0x402d84c911d2 0x4f40f288ce8027 0x13240c9836d1076 0x8e374801b80b6)) (q (w 0xecc001801302a2 0x12419782f48057 0x2345478019067e 0x64c1b6883b0036) (w 0x42ab805b0992 0x6429387008033 0xc009802b0dce 0x241404980010766))) (q (q (w 0x4e00c80128037 0x13141b68223002d 0x155c4ad86e9002f 0xc00d84c500b6) (w 0x5ac3d2851c8033 0xae262836d09e6 0x6c01580190039 0xac38080010006)) (q (w 0x6c0018513099a 0x24c4828005001a 0x80419f81f88033 0x132c47b82d70a5e) (w 0xc2ab83b30dd6 0xcfc547401b8002 0x1e7c0f787f3067a 0x1ba200ec4c90aae)))) (q (q (q (w 0x16c37d801f0036 0x3a44b886cd0992 0xe2c33e401b8006 0x186c2f2401f946e) (w 0x46c4ad801f02ae 0x13141b5805b0382 0x342ab89710036 0xc002801901d2)) (q (w 0xc40f85748007 0x1bb40028019001a 0x8434781788007 0x35441e813507ca) (w 0x154400086e50d3e 0x1b42002c0030dca 0xa437440038006 0x153c5798001050e))) (q (q (w 0x1400186e70d42 0x111400e4005873a 0x132402d86fb014e 0x7cc01c400d8002) (w 0x6ac14281cf03a6 0x36c0be40198002 0xa00dc001050a 0x2784538401d834a)) (q (w 0xbac1e3401f8f56 0x153c06d86e9036e 0x43423883f70002 0xc00d801d079a) (w 0x10c43394021800a 0x36c37486e7036e 0x7401080010a9e 0x1bb400280030036)))))) (q (q (q (q (q (w 0x9a2002c5430007 0xc0bf829101b6 0x14372401b8002 0x27dc32d8002800b) (w 0xc14a8005001e 0x7640f86e8801f 0x3c00185410036 0x124c350400f800a)) (q (w 0xc37383eb0b46 0x150400d801d0002 0x2174378401d8006 0xa5418286eb0a7e) (w 0x1400e801b0006 0xa002c6d1001e 0x1e7a001c0050a8a 0x1a410c40058f4a))) (q (q (w 0x1f1c132400f8016 0x403181d3034e 0x74c0d487c68037 0x2c007806901a6) (w 0x6e00080c30036 0x27bc17683ab13a9 0x111418187f311f2 0x44e28578803b)) (q (w 0x4600886a08043 0x232c3cf81ef0039 0x1b8c0cb84c905de 0xc377855708e2) (w 0x27142be401d8002 0x4271840d0053 0x33c4e2826a8057 0x1544f5402d8002)))) (q (q (q (w 0x64c0a481bd084e 0xb40b589610002 0x1b4401580030dc6 0x74264802b1196) (w 0x1a8404985130022 0x25242978962803b 0x65c32c85570dd2 0xe2c3bf84710dde)) (q (w 0x400186eb0986 0x40bf877f0676 0x26c12582208057 0x1e2c4c480150ba6) (w 0x2434487844510ca 0x1d943cf86631196 0x11c437781970e66 0x24c371805f0716))) (q (q (w 0x16a4206878c802b 0x423880030406 0x146c176822c805b 0x178c26c861b0c72) (w 0x24c0a980210bca 0x80c2d486eb0dc6 0x12043e984450006 0x70400a802d1196)) (q (w 0x1bac01584c50716 0xc04986d108e2 0x74a00ac6e5003a 0x54350401d834e) (w 0xc05a40158dda 0x5637686d1002a 0x1b8a010c0010f19 0x1c377402b8006))))) (q (q (q (q (w 0xbe0158417000f 0x8fc0178005000d 0x65a002c00102fe 0xa2003c00308e2) (w 0x4206800709c6 0x144c00686ee800f 0x3600a8005000e 0x112c32080ab04cd)) (q (w 0xa6000847d0902 0xa40a8854d0045 0x434372829d138a 0x54015807d0a26) (w 0x40068007000a 0x1b4400182030de2 0x16d456f87ea800b 0x1ba428a85170d8e))) (q (q (w 0x258c44b817b0c8e 0x7fc1b788a10d16 0x1e7c2ab84dd09b6 0x64437786eb0f56) (w 0xc10184710de2 0x5401580050002 0x362d48020800f 0x42c2e080910015)) (q (w 0xb3c347809907f2 0x16dc00686911152 0x43423888990dd6 0xb400080030406) (w 0x1bac262860a801b 0x540158005001a 0x22ec0244021800e 0xaf448785f10c7a)))) (q (q (q (w 0x1f4c3ef88cb002e 0x9c010805b0716 0x3401686eb098a 0x54002802b000e) (w 0xc10186f10002 0x4ea002c6ed0da2 0x150c372802b0a7e 0x24a43704007800a)) (q (w 0x14fc01580070db2 0x142a085430dca 0xc012826c800b 0x434740078002) (w 0x56000826a801b 0x271200bc00104d9 0x43bf40218002 0x9e00089348047))) (q (q (w 0x1652014c00112b9 0x41b7402d8002 0xc6000852e805f 0x31a019c0010b81) (w 0x414940358002 0xe600080ce806f 0x5fa01dc0010521 0x42eb40418002)) (q (w 0x11600082848087 0x71a023c0010185 0x401f40498002 0x12e000817c807f) (w 0xb22026c0010305 0x18c00e40018002 0x11c003800f058e 0x282003c0410086))))))) (q (q (q (q (q (q (w 0x1b94373814b07d2 0xac4bb86ef000a 0xb2007c6eb0d42 0x14373401d8076) (w 0x26ac0b08350805b 0x1e6c07f845f05fa 0xee10f83e90942 0x7c2023c03709a1)) (q (w 0x23c06283bf11da 0xc1407680eb07ae 0x64c066887f0982 0x13e3728557074e) (w 0x166c39d8af70c41 0x11e0b380470e42 0x1194203804d0051 0x11c1f887210b36))) (q (q (w 0xc057804f0072 0x3c008802d0076 0xdc1e5400f8056 0x1bac00786a08023) (w 0xb400486e512c2 0xb8400a40098056 0x2400886ec801f 0x6a004c6a1005a)) (q (w 0x4602080430826 0xef2004c0090dd5 0xbc00f401b8722 0x443d401f85aa) (w 0x9e413f853b0496 0x1264012800e8053 0x21f4367400f8006 0x183430483010b76)))) (q (q (q (w 0xc00e40378e4e 0x3a01cc23f0082 0x1bbc11f80410aae 0xf34049802d063e) (w 0xee04a802c801f 0xa2009c4a10025 0x20ec09e81e5003e 0x12fc02d836d0df6)) (q (w 0x3c1e680130326 0x24c4b0803b0012 0x3e2a186ed079a 0x50c372881f0071) (w 0x24016800f0006 0x1ba42a081428013 0xb400780030012 0xc01280148013))) (q (q (w 0x1b4400486ea801f 0x14dc00d86be8013 0x2384256893b06b2 0x426284f30f02) (w 0x1daa000c19311c6 0xfa4003804901fe 0x1bbc01686a10046 0x443504007800a)) (q (w 0xf2003c6ef000e 0x16943cd816106ce 0xb42c083e90086 0x2428985530aca) (w 0x1e10f80070d42 0xbca008c35504a5 0x198433485b10272 0x12ac1ac86bf08a2))))) (q (q (q (q (w 0x39429885330aba 0x1d242c588a10f42 0x84007401389e6 0x146a007c6ef0082) (w 0x2cd426c81390e5a 0x1574491802113f6 0x13cc0ce85310a66 0xbb449c86ca802b)) (q (w 0x2474348401b870a 0x72454f8377071e 0x1ecc00b860d0396 0x55400840178156) (w 0x5c49d891104e2 0x6c1e68021001a 0x1bbc0ce801510a6 0x1b8c00982d7001e))) (q (q (w 0x2114020802d000a 0x144c4cb800309e6 0x361e680070012 0xc432b80790839) (w 0x147426e85b9005e 0x2ab44308845000a 0x258c16b84f30aae 0x93403f400f8012)) (q (w 0x244401b812d01c2 0x18340ce87b31276 0x147426e81df0bba 0xb5c2798861108a) (w 0x265c006800f12c6 0x1ba400380090a26 0x2382003c54d043e 0x1a8437484f30666)))) (q (q (q (w 0x360038009005a 0x3437180010dd1 0x240028003098a 0x286a000c007079a) (w 0x153400040058962 0x12006c6ed0003 0x13cc00683e708be 0x131c01686e90326)) (q (w 0x1bb2002c0070012 0x600080050a82 0x401680030285 0x1426a801c800b) (w 0xa52003c0030082 0x1c00286e51122 0x2da000c0090002 0x1637680010006))) (q (q (w 0x1429f80010de1 0x6401940018da2 0x10400186f9047e 0x401f80450096) (w 0x9c01a800a800b 0x6400080450096 0x2004c23f000f 0x2005c00512f6)) (q (w 0x104004400d8aa2 0x1d42004c001007e 0x2438587030366 0x11402580ab0006) (w 0x1400585650002 0xe40a14005801a 0x1bac002800d0006 0x1e26a8006800b)))))) (q (q (w 0x2600680031131 0x27c438689a70e41 0x2c4d687088017 0x80c376400b8dca) (w 0x153c005400f8006 0x4022804b0156 0x3400486ef000a 0xc0a1800f0056)) (q (w 0x10401f8007001a 0x151400040058002 0x1bb425f857e800f 0x153c00183cd0dd2) (w 0x40d280050002 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h96 h100 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u37 Z2284 37),Z3505⟩,⟨(R u79 Z335 79),(R u123 Z1376 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z546,(R u36 Z1771 36),(R Z2829 u53 53),Z4126⟩,⟨(R u114 Z925 114),Z2020,Z3211,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1169 85),(R Z2354 u14 14),Z3601⟩,⟨(R u1 Z421 1),Z1447,Z2594,(R (R Z3925 u32 32) u96 96)⟩,⟨Z613,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2884 u64 64) u184 184),Z4166⟩,⟨(R Z959 u17 17),Z2057,Z3304,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2382,Z3651⟩,⟨(R u78 Z486 78),(R (R Z1524 u14 14) u32 32),(R u36 Z2657 36),Z4034⟩,⟨(R u78 Z720 78),(R u37 Z1911 37),(R u123 (R u121 Z3027 121) 123),(R u78 Z720 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z173,Z1326,Z2416,Z3752⟩,⟨Z515,(R u79 Z1591 79),(R (R Z2778 u50 50) u53 53),Z4064⟩,⟨(R u79 Z810 79),(R u37 Z1973 37),(R u57 Z3124 57),(R u79 Z810 79)⟩,⟨(R u85 Z1060 85),Z2250,Z3449,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R Z2299 u173 173),Z3521⟩,⟨Z353,Z1424,Z2485,Z3866⟩,⟨(R u79 Z555 79),(R u36 Z1775 36),Z2840,Z4134⟩,⟨Z936,Z2025,(R (R (R Z3232 u59 59) u64 64) u191 191),Z936⟩⟩,⟨⟨Z87,Z1188,(R u78 Z2362 78),Z3609⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1458 21),Z2613,Z3933⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2899,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z969,(R u57 Z2070 57),(R Z3315 u96 96),Z969⟩⟩,⟨⟨Z149,(R u57 Z1245 57),Z2388,Z3666⟩,⟨(R u78 Z492 78),(R u78 Z1543 78),(R u36 Z2667 36),Z4043⟩,⟨(R u79 Z773 79),(R u101 Z1933 101),(R u123 (R u121 Z3037 121) 123),(R u79 Z773 79)⟩,⟨Z1033,(R (R Z2168 u105 105) u122 122),Z3412,Z1033⟩⟩,⟨⟨Z181,(R (R Z1338 u89 89) u122 122),(R u79 Z2424 79),Z3757⟩,⟨Z522,(R u79 Z1599 79),Z2794,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u78 Z818 78),(R u101 Z1986 101),Z3168,(R u78 Z818 78)⟩,⟨(R u21 Z1080 21),Z2256,Z3473,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2332,Z3545⟩,⟨Z400,Z1435,(R u114 Z2579 114),(R (R Z3903 u32 32) u96 96)⟩,⟨Z567,Z1809,(R Z2858 u117 117),Z4140⟩,⟨Z944,Z2031,(R Z3261 u125 125),Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1201,(R u78 Z2368 78),Z3632⟩,⟨Z469,(R u85 Z1475 85),(R (R Z2619 u59 59) u179 179),Z4017⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z989,(R Z2086 u33 33),Z3319,Z989⟩⟩,⟨⟨Z155,Z1288,(R Z2404 u15 15),Z3690⟩,⟨(R u78 Z498 78),(R Z1548 u96 96),(R u114 Z2684 114),(R (R Z4050 u32 32) u96 96)⟩,⟨Z795,Z1958,(R u123 (R u121 Z3041 121) 123),Z795⟩,⟨Z1038,Z2183,Z3424,Z1038⟩⟩,⟨⟨(R u78 Z288 78),Z1352,Z2435,Z3773⟩,⟨(R Z534 u15 15),(R u36 Z1727 36),Z2806,(R (R Z4078 u32 32) u96 96)⟩,⟨Z900,(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z900⟩,⟨(R Z1102 u150 150),Z2268,Z3491,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2343,Z3551⟩,⟨Z405,(R Z1442 u96 96),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3916⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1821 36),Z2869,Z4162⟩,⟨Z954,Z2047,Z3296,Z954⟩⟩,⟨⟨(R u65 Z116 65),Z1215,Z2372,Z3642⟩,⟨Z479,Z1507,(R u36 Z2653 36),Z4027⟩,⟨(R u78 Z705 78),(R u37 Z1906 37),(R u57 Z2927 57),(R u78 Z705 78)⟩,⟨Z1001,Z2135,Z3323,Z1001⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2411,Z3745⟩,⟨(R u78 Z503 78),(R (R Z1574 u15 15) u32 32),Z2753,Z4058⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1969 37),(R u57 Z3111 57),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3430,(R u21 Z1044 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2450,Z3817⟩,⟨Z542,(R u114 Z1758 114),Z2814,Z4120⟩,⟨Z921,(R u36 Z2016 36),(R (R Z3206 u122 122) u125 125),Z921⟩,⟨(R u85 Z1108 85),(R Z2275 u100 100),Z3498,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1128,(R u37 Z2285 37),Z3506⟩,⟨(R u79 Z344 79),(R Z1388 u89 89),Z2482,Z3824⟩,⟨Z547,(R u36 Z1772 36),(R Z2830 u53 53),Z4129⟩,⟨(R u114 Z927 114),(R u36 Z2022 36),Z3225,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2356,Z3603⟩,⟨(R Z429 u137 137),(R u21 Z1449 21),Z2606,Z3929⟩,⟨Z614,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2885 u64 64) u184 184),Z4167⟩,⟨(R Z962 u17 17),(R Z2058 u100 100),Z3307,(R Z962 u17 17)⟩⟩,⟨⟨Z139,Z1227,Z2383,Z3661⟩,⟨Z488,(R u78 Z1532 78),(R u36 Z2664 36),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u78 Z723 78),(R u37 Z1913 37),(R u123 (R u121 Z3028 121) 123),(R u78 Z723 78)⟩,⟨Z1026,(R (R Z2164 u105 105) u122 122),Z3351,Z1026⟩⟩,⟨⟨Z175,Z1328,(R u79 Z2417 79),Z3754⟩,⟨Z516,(R u79 Z1595 79),(R u114 Z2790 114),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u79 Z812 79),(R u37 Z1974 37),(R Z3129 u53 53),(R u79 Z812 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2252,Z3469,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨Z370,Z1428,Z2486,Z3868⟩,⟨(R u79 Z556 79),Z1782,Z2841,Z4137⟩,⟨Z941,(R u36 Z2028 36),(R (R (R Z3233 u59 59) u64 64) u191 191),Z941⟩⟩,⟨⟨Z88,Z1189,(R u78 Z2365 78),Z3610⟩,⟨Z459,(R u21 Z1461 21),(R (R Z2615 u59 59) u179 179),Z3936⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1873 37),Z2907,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z970,(R u57 Z2074 57),(R Z3316 u96 96),Z970⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1248 57),Z2390,Z3668⟩,⟨Z495,Z1544,(R u114 Z2674 114),Z4046⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),(R u123 (R u121 Z3038 121) 123),(R u79 Z774 79)⟩,⟨Z1035,(R Z2169 u122 122),Z3417,Z1035⟩⟩,⟨⟨Z184,(R (R Z1339 u89 89) u122 122),(R u79 Z2426 79),Z3765⟩,⟨Z528,Z1712,(R u114 Z2796 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z883,(R u101 Z1987 101),Z3178,Z883⟩,⟨(R u21 Z1081 21),Z2261,Z3475,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1143 21),Z2335,Z3546⟩,⟨Z401,Z1436,(R u114 Z2583 114),Z3907⟩,⟨Z570,(R (R Z1814 u97 97) u100 100),Z2859,Z4150⟩,⟨Z945,Z2035,Z3291,Z945⟩⟩,⟨⟨(R u1 Z102 1),(R Z1203 u32 32),Z2369,Z3635⟩,⟨Z473,(R u85 Z1481 85),(R Z2643 u113 113),Z4018⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1889 101),(R u57 Z2924 57),(R u79 (R u78 Z648 78) 79)⟩,⟨Z990,Z2117,Z3320,Z990⟩⟩,⟨⟨(R u36 Z156 36),Z1294,(R Z2406 u15 15),Z3697⟩,⟨Z499,Z1553,(R u114 Z2686 114),Z4054⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1959 37),Z3052,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1039,Z2185,Z3425,Z1039⟩⟩,⟨⟨(R u78 Z290 78),Z1353,Z2437,Z3774⟩,⟨(R Z538 u15 15),Z1730,Z2811,Z4114⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z2000 101),(R (R Z3183 u58 58) u190 190),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1104 85),(R Z2270 u100 100),Z3493,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1157 85),Z2346,Z3559⟩,⟨(R u1 Z408 1),(R Z1443 u96 96),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3917⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1822 36),(R (R Z2880 u64 64) u184 184),Z4163⟩,⟨Z955,Z2051,Z3298,Z955⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R u78 Z2373 78),Z3644⟩,⟨(R Z480 u14 14),Z1518,Z2654,Z4030⟩,⟨(R u78 Z709 78),(R u37 Z1907 37),(R u57 Z2928 57),(R u78 Z709 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3746⟩,⟨(R u78 Z504 78),(R (R Z1576 u15 15) u32 32),Z2767,Z4061⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1970 37),(R u57 Z3112 57),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3445,(R u21 Z1046 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u79 Z543 79),(R (R Z1760 u97 97) u100 100),Z2815,Z4121⟩,⟨(R u114 Z922 114),(R u36 Z2017 36),(R (R Z3207 u122 122) u125 125),(R u114 Z922 114)⟩,⟨(R u85 Z1109 85),Z2276,Z3500,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R u37 Z2287 37),Z3517⟩,⟨(R u79 Z346 79),Z1422,Z2483,Z3825⟩,⟨(R u79 Z550 79),(R u36 Z1773 36),(R Z2832 u53 53),Z4131⟩,⟨(R u114 Z929 114),(R u36 Z2023 36),Z3227,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1180,Z2358,Z3604⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),Z2607,Z3930⟩,⟨Z616,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2887,Z616⟩,⟨Z967,(R Z2060 u100 100),(R Z3312 u96 96),Z967⟩⟩,⟨⟨Z141,(R u57 Z1239 57),Z2385,Z3663⟩,⟨Z489,Z1533,Z2665,Z4039⟩,⟨(R u79 Z771 79),(R u37 Z1914 37),(R u123 (R u121 Z3029 121) 123),(R u79 Z771 79)⟩,⟨Z1029,(R (R Z2166 u105 105) u122 122),Z3352,Z1029⟩⟩,⟨⟨Z178,(R (R Z1336 u89 89) u122 122),(R u79 Z2418 79),Z3755⟩,⟨Z520,(R u79 Z1596 79),(R u114 Z2792 114),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u78 Z814 78),(R Z1983 u167 167),Z3158,(R u78 Z814 78)⟩,⟨(R u21 Z1077 21),Z2253,Z3470,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2329,Z3524⟩,⟨Z373,Z1430,Z2487,Z3871⟩,⟨Z565,Z1785,Z2842,Z4138⟩,⟨Z942,(R u36 Z2029 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z942⟩⟩,⟨⟨(R u1 Z90 1),Z1194,Z2366,Z3612⟩,⟨Z462,(R u21 Z1462 21),(R (R Z2616 u59 59) u179 179),Z3938⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1875 37),Z2908,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z972,(R u57 Z2076 57),Z3317,Z972⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1251 57),Z2394,Z3670⟩,⟨(R u78 Z496 78),(R u78 Z1545 78),(R u114 Z2677 114),Z4048⟩,⟨(R u79 Z775 79),(R u101 Z1936 101),(R u123 (R u121 Z3039 121) 123),(R u79 Z775 79)⟩,⟨Z1036,Z2170,Z3420,Z1036⟩⟩,⟨⟨(R u78 Z284 78),(R Z1340 u122 122),(R u79 Z2428 79),Z3767⟩,⟨Z532,(R u36 Z1723 36),(R u114 Z2797 114),(R (R Z4076 u32 32) u96 96)⟩,⟨Z894,(R u101 Z1988 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1083 21),Z2262,Z3488,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1144 21),Z2340,Z3547⟩,⟨Z403,Z1440,(R u114 Z2586 114),Z3908⟩,⟨Z576,(R (R Z1815 u97 97) u100 100),Z2860,Z4152⟩,⟨Z946,Z2045,Z3292,Z946⟩⟩,⟨⟨(R u1 Z103 1),(R Z1206 u32 32),(R u78 Z2370 78),Z3639⟩,⟨Z474,(R (R Z1496 u89 89) u125 125),Z2647,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u78 Z650 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),(R u78 Z650 78)⟩,⟨Z992,Z2122,Z3321,Z992⟩⟩,⟨⟨(R u36 Z157 36),Z1296,(R Z2408 u15 15),Z3703⟩,⟨Z501,Z1566,(R u114 Z2688 114),Z4055⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u37 Z1960 37),(R Z3104 u122 122),(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨Z1040,Z2188,Z3427,Z1040⟩⟩,⟨⟨(R u78 Z293 78),Z1355,Z2439,Z3810⟩,⟨(R u79 Z539 79),(R (R Z1737 u33 33) u50 50),Z2812,Z4115⟩,⟨(R (R Z908 u17 17) u50 50),Z2009,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1106 85),(R Z2273 u100 100),Z3495,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R Z2351 u14 14),Z3560⟩,⟨(R u1 Z414 1),(R Z1445 u96 96),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3923⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1825 36),(R (R Z2881 u64 64) u184 184),Z4164⟩,⟨Z956,Z2052,Z3301,Z956⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R u78 Z2374 78),Z3645⟩,⟨(R Z481 u14 14),(R (R Z1521 u14 14) u32 32),(R u36 Z2655 36),Z4031⟩,⟨(R u78 Z718 78),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z718 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3326,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z162,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2413,Z3747⟩,⟨Z505,(R (R Z1577 u15 15) u32 32),Z2768,Z4062⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1971 37),(R u57 Z3117 57),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1050 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446,(R u21 Z1050 21)⟩⟩,⟨⟨Z332,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u79 Z544 79),Z1765,Z2823,Z4123⟩,⟨Z923,(R u36 Z2018 36),(R (R Z3209 u122 122) u125 125),Z923⟩,⟨(R u85 Z1110 85),(R u37 Z2278 37),Z3501,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1130 21),(R u37 Z2290 37),Z3519⟩,⟨(R Z349 u69 69),Z1423,Z2484,Z3854⟩,⟨(R u79 Z551 79),(R u36 Z1774 36),Z2839,Z4132⟩,⟨(R Z930 u81 81),(R u36 Z2024 36),Z3231,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u78 Z2359 78),Z3608⟩,⟨(R u65 Z437 65),(R u21 Z1456 21),Z2610,Z3931⟩,⟨Z617,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2893,Z617⟩,⟨Z968,(R u57 Z2067 57),(R Z3313 u96 96),Z968⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1242 57),Z2387,Z3665⟩,⟨(R u78 Z491 78),(R u78 Z1536 78),(R u36 Z2666 36),Z4041⟩,⟨(R u79 Z772 79),(R u101 Z1932 101),(R u123 (R u121 Z3036 121) 123),(R u79 Z772 79)⟩,⟨Z1031,(R (R Z2167 u105 105) u122 122),Z3385,Z1031⟩⟩,⟨⟨Z179,(R (R Z1337 u89 89) u122 122),(R u79 Z2421 79),Z3756⟩,⟨Z521,(R u79 Z1598 79),Z2793,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u78 Z816 78),(R u101 Z1985 101),Z3167,(R u78 Z816 78)⟩,⟨(R u21 Z1078 21),Z2255,Z3471,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1141 21),Z2330,Z3525⟩,⟨(R Z377 u136 136),Z1434,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3872⟩,⟨Z566,(R Z1791 u33 33),(R Z2855 u117 117),Z4139⟩,⟨Z943,(R u36 Z2030 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z943⟩⟩,⟨⟨(R u1 Z91 1),Z1195,Z2367,Z3613⟩,⟨Z463,(R Z1470 u157 157),(R (R Z2618 u59 59) u179 179),Z3939⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1879 37),Z2911,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z988 u81 81),(R u57 Z2080 57),Z3318,(R Z988 u81 81)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1256 u17 17),Z2399,Z3689⟩,⟨(R u78 Z497 78),(R u78 Z1546 78),Z2680,Z4049⟩,⟨Z777,(R u101 Z1937 101),(R u123 (R u121 Z3040 121) 123),Z777⟩,⟨Z1037,Z2181,Z3422,Z1037⟩⟩,⟨⟨(R u78 Z287 78),Z1341,Z2429,Z3769⟩,⟨(R Z533 u15 15),(R u36 Z1725 36),(R Z2803 u117 117),(R (R Z4077 u32 32) u96 96)⟩,⟨Z897,(R u101 Z1997 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z897⟩,⟨(R u21 Z1085 21),Z2265,Z3489,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1154 u151 151),Z2341,Z3550⟩,⟨Z404,(R Z1441 u96 96),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3911⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1819 36),Z2863,Z4153⟩,⟨Z953,Z2046,Z3293,Z953⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u78 Z2371 78),Z3641⟩,⟨Z475,Z1500,Z2652,Z4025⟩,⟨(R u79 Z660 79),Z1905,(R u57 Z2926 57),(R u79 Z660 79)⟩,⟨Z995,Z2126,Z3322,Z995⟩⟩,⟨⟨(R u36 Z159 36),Z1305,Z2409,Z3742⟩,⟨(R u78 Z502 78),Z1571,(R Z2698 u100 100),Z4056⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1961 37),(R u57 Z3106 57),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1041,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3428,Z1041⟩⟩,⟨⟨(R Z296 u69 69),Z1358,Z2444,Z3816⟩,⟨Z541,(R u114 Z1755 114),Z2813,Z4117⟩,⟨Z920,Z2011,(R (R Z3205 u122 122) u125 125),Z920⟩,⟨(R u85 Z1107 85),(R Z2274 u100 100),Z3496,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R Z2353 u14 14),Z3598⟩,⟨(R u1 Z420 1),(R Z1446 u96 96),(R (R u114 Z2593 114) u122 122),Z3924⟩,⟨Z612,(R u36 Z1831 36),(R Z2882 u184 184),Z4165⟩,⟨(R Z957 u17 17),Z2053,Z3302,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1221,(R u78 Z2375 78),Z3649⟩,⟨(R Z484 u14 14),(R (R Z1523 u14 14) u32 32),Z2656,Z4032⟩,⟨(R u78 Z719 78),(R u37 Z1910 37),(R u123 (R u121 Z3026 121) 123),(R u78 Z719 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z172,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3749⟩,⟨Z512,(R (R Z1578 u15 15) u32 32),(R (R Z2776 u50 50) u53 53),Z4063⟩,⟨(R u79 Z808 79),(R u37 Z1972 37),(R u57 Z3118 57),(R u79 Z808 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2218 u105 105),Z3447,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3822⟩,⟨(R u79 Z545 79),(R u36 Z1770 36),Z2824,Z4124⟩,⟨(R u114 Z924 114),Z2019,(R Z3210 u122 122),(R u114 Z924 114)⟩,⟨(R u85 Z1111 85),(R u37 Z2281 37),Z3503,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

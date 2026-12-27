import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2711094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 15637733513) (lf 5839167571) (lf 2056411)) (node (lf 1171471) (lf 16174686381) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 7822230220957683957892) (lf 33538661785629) (lf 59930162520101) (lf 3424599)) (node (lf 10551816850932691550222) (lf 56630687948871) (lf 69826572574799) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 136354743648356) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 1531270608053633044) (lf 1720444884831944766)) (node (lf 1543675923) (lf 837769598330101906) (lf 15101305051) (lf 3457327)) (node (lf 47832446984199) (lf 1564735) (lf 61029942616135) (lf 3342691)) (node (lf 35736342732825) (lf 1794255) (lf 62129856913489) (lf 1277980))) (node (node (lf 2617434119) (lf 7449485359) (lf 1540282755446259734) (lf 1974465)) (node (lf 46731190509587) (lf 34638307581975) (lf 69825498701903) (lf 3350935)) (node (lf 1261025489527685128) (lf 106115691405495) (lf 9076870068535266164902) (lf 3408241)) (node (lf 1008911880453062800) (lf 13758931085) (lf 2056439) (lf 136351522422836))) (node (node (lf 1188959098322862084) (lf 16040583343) (lf 136904298930391) (lf 3547567)) (node (lf 117108257235091) (lf 8254890043) (lf 53332690051153) (lf 3195211)) (node (lf 102814874558611) (lf 12953575585) (lf 1117024664621465828) (lf 3359103)) (node (lf 1368103) (lf 16040714439) (lf 17114783959) (lf 126456722931776)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 1044931881714614408) (lf 12470404365078758055954) (lf 16846119099)) (node (lf 113811198713999) (lf 1466419) (lf 53332555817045) (lf 3195173)) (node (lf 47830433718291) (lf 103916399665309) (lf 13134550210374361710628) (lf 3391835)) (node (lf 10551960982613844475918) (lf 127008023109831) (lf 13503521126143398363182) (lf 1245208))) (node (node (node (lf 11074117765) (lf 136355548954736) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 121510330671253) (lf 17114587327)) (node (lf 10403094675) (lf 1387141674136125476) (lf 123709890863261) (lf 3375413)) (node (lf 118207768879239) (lf 35738356211759) (lf 13208364209916567371846) (lf 3424615)) (node (lf 35736342700049) (lf 6241787981) (lf 13577312605488510992464) (lf 125354795368476))) (node (node (lf 10134560903) (lf 4228243471) (lf 119311441649815) (lf 3162371)) (node (lf 46731190542357) (lf 1396149973036613654) (lf 6376087639) (lf 3473729)) (node (lf 119307280507017) (lf 140200551866551) (lf 66527500755045) (lf 3391859)) (node (lf 55528894275589) (lf 6376005711) (lf 2056419) (lf 116560447045686))) (node (node (lf 84122371432581) (lf 62126769446959) (lf 123709622493337) (lf 3227913)) (node (lf 86321931657349) (lf 16845873339) (lf 12986944728738600452128) (lf 3342667)) (node (lf 1286173) (lf 55531042086981) (lf 1639371844329701420) (lf 3473791)) (node (lf 1324114368627269638) (lf 16040714383) (lf 16577650871) (lf 1736788)))) (node (node (node (node (lf 1409359877) (lf 139652339056726) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 14698602707) (lf 1941725)) (node (lf 97316510998665) (lf 3959873587) (lf 53332555767837) (lf 3309863)) (node (lf 30238247673863) (lf 106115557138589) (lf 128108474179749) (lf 3318163)) (node (lf 6509830173) (lf 117661570228358) (lf 140203773452463) (lf 125354526933016))) (node (node (lf 13221798021) (lf 11611185293) (lf 990909030104334484) (lf 2089201)) (node (lf 14161207443) (lf 1387141674136010772) (lf 8265136760400524181660) (lf 3359031)) (node (lf 963853893275631750) (lf 69823350956079) (lf 128108608413863) (lf 3342697)) (node (lf 88521223381137) (lf 7315628109) (lf 8892402629997261095088) (lf 139648446742556))) (node (node (lf 13355835527) (lf 11879702695) (lf 8191327264458147414166) (lf 3252619)) (node (lf 29139004465157) (lf 855784546461073558) (lf 8523604047) (lf 3178821)) (node (lf 7969714099905612644488) (lf 1581121) (lf 132506789404901) (lf 3424633)) (node (lf 15369347237) (lf 7449731143) (lf 1859763) (lf 126456051843126))) (node (node (lf 684626317392527492) (lf 11215908654132681342992) (lf 1008925627905638552) (lf 3178773)) (node (lf 117108257235077) (lf 9224227824150620029082) (lf 15101272225) (lf 3342673)) (node (lf 88521223397517) (lf 1459221259950268420) (lf 132507057823917) (lf 105562780467216)) (node (lf 12282290311) (lf 62128917192781) (lf 3080313) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 136354475212896) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 51132995624981) (lf 2089087)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 12839366271999406604316) (lf 3244331)) (node (lf 5838659603) (lf 103915996946589) (lf 1044961022799544484) (lf 3473761)) (node (lf 4362346513) (lf 745551) (lf 1080995317645164718) (lf 139648178307096))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 52232641372183) (lf 2040049)) (node (lf 15944596496403) (lf 99517749035156) (lf 6510338139) (lf 3506487)) (node (lf 10330320810210796666888) (lf 4228309039) (lf 9076870068535266394310) (lf 3285391)) (node (lf 106113677861009) (lf 15906513101) (lf 811091) (lf 117659824472116))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 9076798001593970114710) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 1107989974220062870) (lf 140202699612375) (lf 3227975)) (node (lf 972865490711117960) (lf 11806208975238779502624) (lf 16712016103) (lf 3539321)) (node (lf 99517413499013) (lf 14027448519) (lf 16712130791) (lf 1572928))) (node (node (lf 112710479126669) (lf 16174686383) (lf 6241869907) (lf 3424537)) (node (lf 117110136348821) (lf 33539064504349) (lf 194620404039779) (lf 3391829)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 1080994217999302828) (lf 123154966773776)) (node (lf 127005875298439) (lf 12396716465226540220432) (lf 2056315) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 15637717129) (lf 6107603027) (lf 2056379)) (node (lf 9961593105863934074886) (lf 12953460881) (lf 14967087323) (lf 3359007)) (node (lf 1237015) (lf 11658630518499585654812) (lf 57731139018789) (lf 3473751)) (node (lf 10551960966120767406094) (lf 56630687883271) (lf 69826572574767) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 1531274456545656852) (lf 1720444884026638398)) (node (lf 5570207763) (lf 1482805) (lf 14832853205) (lf 3178801)) (node (lf 100615582834835) (lf 35738356244535) (lf 57731273252903) (lf 3375461)) (node (lf 53328528777241) (lf 14631420108) (lf 62129856913457) (lf 116558702215196))) (node (node (lf 4764917767) (lf 4228243495) (lf 119311441748167) (lf 1843393)) (node (lf 46732801122323) (lf 1396149973036711974) (lf 6510338127) (lf 3375425)) (node (lf 1261025489527668744) (lf 140200686117051) (lf 9076870067985174806694) (lf 3457393)) (node (lf 1351717) (lf 15906480269) (lf 2023651) (lf 139650057355316))) (node (node (lf 84122371432583) (lf 16040452239) (lf 123709622509721) (lf 3383707)) (node (lf 99516339626131) (lf 8254906427) (lf 53332690051105) (lf 3244363)) (node (lf 120407060603027) (lf 12953559201) (lf 1941613) (lf 3383707)) (node (lf 56628540203047) (lf 13893165199) (lf 17114783927) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 127554490237064) (lf 14430150867) (lf 2056429)) (node (lf 113261375774854) (lf 3691421747) (lf 53332555816989) (lf 3227941)) (node (lf 1677910023) (lf 12685107381) (lf 13134568224772871192612) (lf 3178845)) (node (lf 1318945) (lf 118211393151111) (lf 132507192058063) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 139654083887216) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 990910679573217476) (lf 140204578824383)) (node (lf 12013707411) (lf 1387141674136125460) (lf 15101304989) (lf 3391797)) (node (lf 118209782161559) (lf 4362592311) (lf 13208364209916567371814) (lf 3457383)) (node (lf 53328528744465) (lf 7315529805) (lf 13577312605488510992432) (lf 126454307012636))) (node (node (lf 11208302727) (lf 7449600047) (lf 118211661586583) (lf 3187075)) (node (lf 29138736029701) (lf 11437260579116744491030) (lf 8523604059) (lf 3506497)) (node (lf 119307280490633) (lf 140200551833775) (lf 66528037642343) (lf 3252619)) (node (lf 1315106069726666756) (lf 7449747535) (lf 2056403) (lf 117659958689846))) (node (node (lf 9731907717) (lf 35737416605713) (lf 136903762026649) (lf 3326217)) (node (lf 99516339658901) (lf 12819325083) (lf 1585320401457250336) (lf 3440973)) (node (lf 51129237069845) (lf 46734412128261) (lf 1639370194458083372) (lf 3506559)) (node (lf 12282355879) (lf 1712209) (lf 2039929) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 14430134419) (lf 1941693)) (node (lf 97317584773257) (lf 3691405331) (lf 53332555702301) (lf 3326247)) (node (lf 47830433718279) (lf 12953559221) (lf 130307497435301) (lf 3375457)) (node (lf 2214797329) (lf 126457663250566) (lf 131407143362735) (lf 126454038577176))) (node (node (lf 1105927) (lf 15906218149) (lf 990910679573102740) (lf 2089185)) (node (lf 12013756563) (lf 103915996881045) (lf 1826911) (lf 3408183)) (node (lf 963870385950048390) (lf 8523358271) (lf 131407143526599) (lf 3178861)) (node (lf 106113677893785) (lf 6241755149) (lf 1007715) (lf 100067638165556))) (node (node (lf 11208417415) (lf 12819243183) (lf 9076798002144061571222) (lf 3260675)) (node (lf 46731190509573) (lf 1107989974220161190) (lf 123710025195735) (lf 3227973)) (node (lf 972865490711134356) (lf 35738356260897) (lf 136904835916005) (lf 3449251)) (node (lf 12148056197) (lf 5302181903) (lf 1728691) (lf 131953610063926))) (node (node (lf 86321394720901) (lf 11216124826914795126800) (lf 1117015867454570648) (lf 3277077)) (node (lf 117110136316053) (lf 1548349) (lf 8302034753247350751392) (lf 3277139)) (node (lf 103914654638235) (lf 125908377247941) (lf 15906676941) (lf 1179664)) (node (lf 15503646887) (lf 53331750395921) (lf 25233924200) (lf 1966192)))) (node (node (node (node (lf 4630683653) (lf 139653010145376) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 51132995510293) (lf 69827243663423)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 12839352759550854397980) (lf 3260715)) (node (lf 47832446984211) (lf 12685058221) (lf 1062975421309026468) (lf 3490145)) (node (lf 6509830161) (lf 181425459019852) (lf 1144046262788145326) (lf 98966515908636))) (node (node (lf 4764803079) (lf 1433647) (lf 1540282755446358086) (lf 2040033)) (node (lf 29138736029715) (lf 846776247694688404) (lf 53332690001999) (lf 3522871)) (node (lf 10330320810210796666888) (lf 69823216672815) (lf 9076870068535266394278) (lf 3309935)) (node (lf 123705863905425) (lf 14027432077) (lf 811059) (lf 123157382692916))) (node (node (lf 1122313) (lf 11745419407) (lf 123709622509781) (lf 3416479)) (node (lf 83418980840616371454885892) (lf 9076653868811560468630) (lf 140202699579599) (lf 3293511)) (node (lf 1946378259) (lf 1441187619047604256) (lf 16175145189) (lf 3187075)) (node (lf 125906229502117) (lf 16040730831) (lf 16712130775) (lf 116561118134336))) (node (node (lf 112710479093893) (lf 106114751783057) (lf 8255152219) (lf 3490073)) (node (lf 117110136283269) (lf 35738221977645) (lf 15504023779) (lf 3490133)) (node (lf 8117414157133615890572) (lf 116561924366468) (lf 1957999) (lf 125353990062096)) (node (lf 1035927981531652230) (lf 12396716473473078771728) (lf 8523833435) (lf 123159530176596))))) (node (node (node (node (node (lf 141838207991812) (lf 139652204838996) (lf 141838207991812) (lf 141838207991812)) (lf 96768164659336) (lf 6107619411) (lf 17114816731)) (node (lf 96216999387271) (lf 16174817457) (lf 9224371956933029675162) (lf 3522847)) (node (lf 1677910035) (lf 11658617006051033448476) (lf 13134568226422340206660) (lf 3490135)) (node (lf 10551960982613844508694) (lf 1468220762757849094) (lf 69826438291535) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 117112149942421) (lf 17114718431)) (node (lf 1812127763) (lf 33538661834789) (lf 123709890928845) (lf 3211569)) (node (lf 118207768879251) (lf 4362592315) (lf 61029808365607) (lf 3391845)) (node (lf 53328528777233) (lf 1679437) (lf 62129856716849) (lf 117658213859356))) (node (node (lf 4765048839) (lf 3154436111) (lf 122610110881991) (lf 16712081601)) (node (lf 15944596496389) (lf 1396149973036711958) (lf 8523620447) (lf 3408193)) (node (lf 88520954929301) (lf 106115691372719) (lf 1908841) (lf 3482023)) (node (lf 29140078338053) (lf 1695823) (lf 2023635) (lf 105565330604086))) (node (node (lf 9731907719) (lf 1450033) (lf 136903762043033) (lf 3178761)) (node (lf 117108525670547) (lf 12819341499) (lf 1585320401457348688) (lf 3260747)) (node (lf 102265051635858) (lf 869299194305052832) (lf 62129722662989) (lf 3408255)) (node (lf 56628540137479) (lf 16040845519) (lf 16577781975) (lf 136352327729216)))) (node (node (node (node (lf 9798992004) (lf 131955757547606) (lf 9798992004) (lf 9798992004)) (lf 127555161342088) (lf 14698586323) (lf 2056381)) (node (lf 44531361898505) (lf 3959857203) (lf 51133398294557) (lf 3211559)) (node (lf 3691192343) (lf 12685107357) (lf 13134568226422339960868) (lf 3277149)) (node (lf 2214830105) (lf 127007486173319) (lf 132507192058031) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 990910679573217428) (lf 9408965512754617893054)) (node (lf 14161191059) (lf 1387137825643986964) (lf 14832804045) (lf 3506485)) (node (lf 118209782145171) (lf 69823350956087) (lf 13208337187768711561254) (lf 3506535)) (node (lf 53330676293657) (lf 6241755205) (lf 13577312605488242360368) (lf 131951865233436))) (node (node (lf 13355786375) (lf 7449468943) (lf 122609976533143) (lf 3195139)) (node (lf 46730922074117) (lf 100617327796375) (lf 69825364418639) (lf 3522881)) (node (lf 119307817394313) (lf 1144019871287689390) (lf 66528037642341) (lf 3375481)) (node (lf 12148121765) (lf 5436465167) (lf 2056371) (lf 123157516910646))) (node (node (lf 10268778629) (lf 62126769446957) (lf 136904298930329) (lf 3326223)) (node (lf 117108525703317) (lf 16845889723) (lf 1585320401323032608) (lf 3178833)) (node (lf 51129505521685) (lf 55531042021381) (lf 16175177957) (lf 3539327)) (node (lf 11745419399) (lf 62128917192783) (lf 25233924200) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 14698569875) (lf 1810621)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 51132995575837) (lf 3162411)) (node (lf 47832447000599) (lf 106115557073053) (lf 1062977070778040516) (lf 3408225)) (node (lf 4362346521) (lf 647245) (lf 140203773255855) (lf 131951596797976))) (node (node (lf 1006706695) (lf 15906349229) (lf 1761367) (lf 2089153)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 53332690034775) (lf 3424567)) (node (lf 1253401) (lf 69823216705591) (lf 127008828350631) (lf 3309933)) (node (lf 123705863938201) (lf 100344827939109294114897932) (lf 1007699) (lf 105565196386356))) (node (node (lf 13355901063) (lf 11879702671) (lf 9076770979996205891734) (lf 3293443)) (node (lf 46732801187861) (lf 1107989974220161174) (lf 123710025162959) (lf 3293509)) (node (lf 972861642219094152) (lf 1441187619047702576) (lf 15638257893) (lf 3473785)) (node (lf 15369412773) (lf 7449862223) (lf 1126035161941164210) (lf 136351656640566))) (node (node (lf 95117487743109) (lf 12953460911) (lf 1117015867454554264) (lf 3375385)) (node (lf 99516339626117) (lf 35738222026805) (lf 1859683) (lf 3342675)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 15906676909) (lf 116557896908816)) (node (lf 15503515783) (lf 62128917192721) (lf 25233924200) (lf 2031736)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 12483674284) (lf 1531274456545771588) (lf 1720444884832075870)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 12839366271999003951132) (lf 3309867)) (node (lf 5838659591) (lf 12685058205) (lf 1062977070777794724) (lf 3514795)) (node (lf 6510092321) (lf 1695949) (lf 1974385) (lf 100066027552796))) (node (node (lf 1543626759) (lf 3288719399) (lf 1540282755446358038) (lf 2040001)) (node (lf 46730922074131) (lf 103366241058964) (lf 69825498701911) (lf 3277117)) (node (lf 1261025489527685140) (lf 8523341879) (lf 8781695141208057757862) (lf 3342703)) (node (lf 123708011454617) (lf 14832738501) (lf 679987) (lf 126455917625396))) (node (node (lf 13745036271623) (lf 16040452263) (lf 136903762043093) (lf 3449251)) (node (lf 86321931657363) (lf 4228358203) (lf 1144037465621479630) (lf 3342663)) (node (lf 6107144219) (lf 1441187618913386528) (lf 16712016101) (lf 3219847)) (node (lf 125906229436549) (lf 14027448463) (lf 16712130743) (lf 117660629778496))) (node (node (lf 918828891648401540) (lf 12953460909) (lf 6241869851) (lf 3522841)) (node (lf 6641530511650192507012) (lf 35738221977629) (lf 15436906723) (lf 3359063)) (node (lf 4228128791) (lf 125358017388676) (lf 69826572574823) (lf 126453501706256)) (node (lf 15637733541) (lf 1080987069898670284) (lf 8523833403) (lf 125358553464916))))) (node (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 127555161342116) (lf 5839151123) (lf 17114816699)) (node (lf 113809185431687) (lf 8855301943827497320592) (lf 1810525) (lf 3178789)) (node (lf 30238247673875) (lf 106115557187765) (lf 13134568226422340206628) (lf 3539287)) (node (lf 10551960982613844508686) (lf 1468229558850871302) (lf 69826438291503) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 121510599237781) (lf 17114718399)) (node (lf 10134659219) (lf 33538661720085) (lf 15101305045) (lf 3309873)) (node (lf 100615582834823) (lf 69823350956091) (lf 61029808136231) (lf 3359079)) (node (lf 53330676293661) (lf 5436448837) (lf 62129454063665) (lf 123155772080156))) (node (node (lf 9597689991) (lf 7449468967) (lf 122610110881943) (lf 1144050660901912768)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 69825364451415) (lf 3440961)) (node (lf 119307817394327) (lf 140200686117039) (lf 62129454243941) (lf 3359091)) (node (lf 55528894341157) (lf 5436465223) (lf 2023603) (lf 1490998))) (node (node (lf 10268778631) (lf 35737416622097) (lf 136904298930389) (lf 3211529)) (node (lf 117110136283283) (lf 12685107355) (lf 1585320401457348640) (lf 3293515)) (node (lf 119859250946194) (lf 1613893) (lf 62129722662957) (lf 3441023)) (node (lf 1324087980348203014) (lf 14966972559) (lf 16577781943) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 136353804124246) (lf 1089541) (lf 1089541)) (lf 127555161325704) (lf 14295916691) (lf 16846266557)) (node (lf 82209907356971112272592904) (lf 3557187603) (lf 53332555767885) (lf 3227943)) (node (lf 5838675991) (lf 106115557138605) (lf 130307766132933) (lf 3293533)) (node (lf 4362346525) (lf 127008023044231) (lf 140203773452495) (lf 123155503644696))) (node (node (lf 13221666949) (lf 12684992677) (lf 972894631594852500) (lf 2089209)) (node (lf 10403111059) (lf 11363464594523139899412) (lf 14832803997) (lf 3522869)) (node (lf 118209782145159) (lf 4362592303) (lf 13208364209916567142438) (lf 3539303)) (node (lf 53330676293649) (lf 7315497029) (lf 13577312604388730732592) (lf 136349911810076))) (node (node (lf 11208351879) (lf 91277957943850287122137102) (lf 9076798002144061571270) (lf 3227907)) (node (lf 46732801155093) (lf 105015642742935) (lf 8523604055) (lf 3547567)) (node (lf 720660063086346376) (lf 1144019321196298414) (lf 1621357445551800420) (lf 3408249)) (node (lf 11611185285) (lf 6375989319) (lf 1859795) (lf 125356540198966))) (node (node (lf 10268844169) (lf 62126769446929) (lf 1117015867454570708) (lf 3522833)) (node (lf 99516071190661) (lf 12550824091) (lf 15101321377) (lf 3293521)) (node (lf 51131384602653) (lf 1459212463857246212) (lf 132507057823949) (lf 85771570872336)) (node (lf 15503581351) (lf 53331750412305) (lf 25233924200) (lf 1867876)))) (node (node (node (node (lf 2483134469) (lf 131956428636256) (lf 2483134469) (lf 2483134469)) (lf 163831125229612) (lf 1744981) (lf 137454792966332)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 12839366271999406669852) (lf 3195179)) (node (lf 3691175955) (lf 12953559197) (lf 1062977070778040484) (lf 3440993)) (node (lf 6509830169) (lf 745549) (lf 1144046262788341934) (lf 136349643374616))) (node (node (lf 1543577607) (lf 15906218125) (lf 47834326425623) (lf 17114800353)) (node (lf 1220629) (lf 103366241173652) (lf 69825498701915) (lf 3473719)) (node (lf 18143619768341) (lf 8523341883) (lf 131407143297191) (lf 3342701)) (node (lf 106113677893777) (lf 14027432133) (lf 1007667) (lf 1474612))) (node (node (lf 13356032135) (lf 16040468655) (lf 9076798002144061472918) (lf 3326211)) (node (lf 46732801122309) (lf 1107986125593821334) (lf 140202833862871) (lf 3211591)) (node (lf 972865490711134344) (lf 1441187619047702560) (lf 16175145191) (lf 3506553)) (node (lf 15369281669) (lf 7449731087) (lf 17114800375) (lf 139650191573046))) (node (node (lf 95118293082253) (lf 11879702673) (lf 6376104027) (lf 3408153)) (node (lf 117108525670533) (lf 35738222026781) (lf 6913040483) (lf 3375445)) (node (lf 8117288054694580748428) (lf 125907840311429) (lf 15906480301) (lf 117657408552976)) (node (lf 127005875364007) (lf 12396644407632502292496) (lf 136905708339416) (lf 2080894)))) (node (node (node (node (lf 9463472261) (lf 131956697071716) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 1531274456545771540) (lf 1720444884832075838)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 123709890978005) (lf 3326251)) (node (lf 5838921751) (lf 12684992669) (lf 1892455) (lf 3539297)) (node (lf 18143888220177) (lf 1794253) (lf 62129856946257) (lf 105563585773596))) (node (node (lf 2617368583) (lf 4228259887) (lf 1540278906820018198) (lf 1974497)) (node (lf 29139004465171) (lf 1499191) (lf 6510338135) (lf 3309885)) (node (lf 1261021641035644936) (lf 8523341871) (lf 9076843046387410583718) (lf 3375473)) (node (lf 1008911880453062808) (lf 15906480325) (lf 1666398938913718322) (lf 131953475846196))) (node (node (lf 13745036271621) (lf 12819226767) (lf 119311441764505) (lf 3514795)) (node (lf 99516071190675) (lf 4094124083) (lf 1843297) (lf 3162443)) (node (lf 10404369013426366930962) (lf 12953575601) (lf 16712081641) (lf 3416479)) (node (lf 1026919682631049348) (lf 14966972615) (lf 17114783975) (lf 123158187999296))) (node (node (lf 918828892453707908) (lf 11879686289) (lf 6376087635) (lf 3293467)) (node (lf 7822122132367603810436) (lf 35738221912093) (lf 1876069) (lf 3408215)) (node (lf 6375612439) (lf 1630279) (lf 62129856897071) (lf 131951059927056)) (node (lf 15637815463) (lf 1728595) (lf 2089211) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20be0c7832b06ad 0x20c61c084bb0875 0x20ce3e8854b0fa5 0xb4616885c705b1) (w 0x3d40ec83190579 0xb6614a82d483b3 0x20d607a81d30579 0x87241bc4010879)) (q (w 0x18821a1c343068e 0x1d7c39243478b6a 0x11023a0c7410e4b 0x20e633a86630dfa) (w 0xaaa41dc4bf0881 0x136c227483d819e 0x1d8c37e483f8bc2 0x210e3b186b09083))) (q (q (w 0x4f416288458cea 0x72a423c0cf0516 0x192432588498d0e 0x174429d484b800a) (w 0x45409e484d8b8e 0x21462be861e909f 0xaec0ea81cd0af1 0x214e2e98425077e)) (q (w 0x5dc0bd82e702cd 0x5de420867482cf 0x16dc16242e7887a 0x1ae442bc62110ab) (w 0x1c1432e865f0ece 0x16f421e48598e02 0x217614582c490b7 0x3bc006485f823e)))) (q (q (q (w 0x1d82431c0df10c3 0x47c21f48658ec6 0x216421e48678802 0x21a6200811f099e) (w 0x114622885c508ad 0x4e60d080c90271 0x1f7a22bc10f1075 0x1fa241dc63d0c76)) (q (w 0x1e24435c7f508d6 0x1fd423687ec90db 0x1d8c3a6446d8f12 0x21c62f8886f8ec2) (w 0x1bda439c0f30859 0x16fa43ac6fd0ec6 0x1b123a3c6630e8e 0x18f43f348778ebe))) (q (q (w 0x1d8c38948798c5e 0x13ac43ec76110f7 0x1fb423487e890ff 0x1fb423187ea9103) (w 0x20b431a87e49107 0x1d14381488590f2 0x210c35448878e56 0x222e3af86f89113)) (q (w 0x1d442f8488d8e2a 0x224638b888f8cba 0x13b243dc87b0df9 0x224e37c865b0e2a) (w 0x188a44ac87b0875 0x1c6a44bc6630ec2 0x21dc355471b8e3a 0x1dac38d84e890ef))))) (q (q (q (q (w 0x226e2da861c9133 0x17c244ec87f0c41 0x1be444fc65b0e9e 0x228e20084211143) (w 0x1b0a452c32d0c41 0x223c36348a78ec6 0x204a454c35b111f 0x1b0c1ad48ab8a92)) (q (w 0x22be3b08663115b 0x872458c8430d85 0x171c15b48b3839a 0x22de13e821c916b) (w 0xa2c156889f0d55 0x92412282c2913f 0x22e61e186168493 0x1fda45dc28b0559))) (q (q (w 0x3cc3db48bd8c5e 0x1cfa460c7e9117f 0x17742fb48c38ec6 0x1f040798802918b) (w 0x2326458835a918f 0x232e3e180f31009 0xe6c34e87110dcd 0x7c416b48cd842e)) (q (w 0x234614c82b6919f 0x39c00648d381ce 0x235e19082d491ab 0x1a7e10b86590d3d) (w 0x2366355875f0e9d 0xb5246dc40b0859 0xd1c21d48dd8bc6 0x23860f882d091bf)))) (q (q (q (w 0x162471c29d05a9 0x15f4311405983e2 0x239e257842c91cb 0x872474c295056d) (w 0x1d7c35548eb8452 0x1fd423287ea91db 0x7cc2f3854091df 0x23ce18e82b691e3)) (q (w 0x87247ac1eb05a1 0x229c3b043498692 0x22be4578622914f 0x1bea449c8930845) (w 0x6f43da46fb8e3a 0x6cc3ef48f78f76 0x1d4c3a848f9836a 0x17bc47dc6c70ea3))) (q (q (w 0x1d3a47fc35b11fb 0x1d8c39349019116 0x240e2fd86208e4f 0x24162e285d305ad) (w 0xb5a483c6010909 0x16f421049098bc6 0x1a7634e82169217 0x1212461c8c30ec1)) (q (w 0x17b20b1c41502c6 0x243621084159202 0x10f2487c5b70559 0x17a416b4911868e) (w 0x245614a88f29227 0x245e09381230019 0x22c41ab49198fae 0x235607d88d49237)))))) (q (q (q (q (q (w 0xb0a48ec1f30f95 0x246c161491f865a 0x3a40ac491b865a 0x182630485d49243) (w 0x197c3b3870511bd 0xb0c35a86b90cba 0x1c0232ec32d097a 0x1c063b3865f8ea6)) (q (w 0x16dc2de88a50876 0x17da32ec4bd0cba 0xd6a46fc5310bb2 0x1ad2491c19d0666) (w 0xb0c35ac7670ea6 0x1d2c32749258c42 0x24a60028699124f 0xc2c495c31b0439))) (q (q (w 0x1449386e2925b 0x22cc15c49278736 0x24c614582a8925f 0xae2499c74b0dc5) (w 0x12f421d4935852a 0x24e626284ea926f 0x145a49dc32d06b5 0x180c2ea493d8ae6)) (q (w 0x3410e829f127f 0x145428b837703a2 0xbcc15b49418ae6 0x25162dd82c29287) (w 0x8724a3c28b0585 0x22a186c30d063e 0x21f4310425b84b6 0x674262889c9293)))) (q (q (q (w 0x196432b489d8666 0x196614d85d48caf 0x252e20e83670a29 0x1ae44a6c71d0e09) (w 0x234607188d0929f 0x8724a8c835001a 0x3d448a49538536 0x255e196894692ab)) (q (w 0x107a4acc6010ba9 0x139a4adc49101aa 0x21dc1ab4895912a 0x21ec273495d8556) (w 0x181e303821c90f7 0xa2c220894f058d 0x257e25e894f822a 0x253e3e2894f0f69))) (q (q (w 0x13aa33ec6610cf9 0x3243cd496187ea 0x2596327800492c7 0x21d449b49678ca2) (w 0x107a4b4c401083e 0x1aac37c82ad0b7a 0x182620886088d57 0xb524b5c1f30f65)) (q (w 0x108a4b6c1f712a6 0xa5415a496f816e 0x1aee33086ba92e3 0x20d44b9c2990019) (w 0x7bc10e4975856e 0x25e606788ba92ef 0x85a330c6610d5d 0xd9c28c46af9252))))) (q (q (q (q (w 0x1a6410b49298386 0x25f60f987c692f7 0xe6a4bfc1f30fad 0xc2410e49818dc6) (w 0x25d64ba83098632 0xaf415b81d312e5 0x260e184879e92e7 0x24be2e682e9125d)) (q (w 0x1c643a1c7450e85 0x224e24888928e33 0xada4c2c0c90f41 0x8bc15b4987805a) (w 0xa6449f821c845f 0x222448f493f839a 0x1f1c3db828b12f2 0x24fc444c1e10fb2))) (q (q (w 0x14d402b85d9001a 0x24fe0f781f30386 0x7cc49f81d31111 0x70c31e85f70886) (w 0x1e2445e85310bb2 0x24fe06782ac9113 0x2626086833d108d 0x17524c5c6390fe5)) (q (w 0x247a306c2b50c1a 0x263619688c99192 0x26460f0898f8f8e 0x25cc1328021041d) (w 0x15c3ec892b1322 0x1e7c0ec821c9257 0x3449581ad0346 0x18341448299052e)))) (q (q (q (w 0x26243da41d980ae 0x255c3db460d8f8a 0x19d433186b10f8e 0x258e06789629257) (w 0x24ae4b1892b0285 0x8e2059c0b30541 0x16c495830d00ee 0x2322150c27f041e)) (q (w 0x1f1c107832d04ca 0xa2414f800d00d6 0xa8410e86030baa 0x264132898e8543) (w 0x341e183b900d6 0x78410d829f0af2 0x2326144859d03e6 0x2cc2bb84850745))) (q (q (w 0x182c2ea88c9043a 0x14c40f082a10c22 0x7bc04581f30a6a 0xbbc10e42a180ae) (w 0x182c2ba84850baa 0x250428b83a30c22 0x182c15087728c17 0x76402b81970c1a)) (q (w 0x14c429a81f303de 0x263414587b68543 0x1834150826f0f8e 0x111422181d9032e) (w 0xe2429a81e10bee 0x14c431e81ef03e6 0x22c04c41d98bb2 0x110e2db88a48543))))))) (q (q (q (q (q (q (w 0x76229ac3f50ee5 0x1e2445e898b1112 0x182e039817a83b3 0x145a306c6c706b5) (w 0x21140a148898aea 0x1e7a422c0cf128e 0x1882464c1ad0346 0x1924002492b8b6e)) (q (w 0x5dc21f49418c96 0x5de2008115109e 0x139a4b1c49109cd 0x40c22049898346) (w 0x264608682c6931f 0x2dc06489750f3d 0x1bf433186f7083e 0xdfc3e28115087e))) (q (q (w 0x253c0f7840100ae 0x25d61bf84bd03c2 0x1e7c4a8c31d12a1 0x7844a789750922) (w 0x21e425e878900ae 0xdfc31e81d90fba 0x1994030494f83e6 0x1a5400989758c96)) (q (w 0x9a432d82170d56 0x44417a82fb04de 0x211c48d898d0d66 0xcb4145891f108a) (w 0x25a440681f30f96 0x6b431c81e106fe 0x5dc4bf46ab819e 0x18bc1bf86ab1022)))) (q (q (q (w 0x25fa355c0cf035a 0x33c0d681770c5e 0xfbc1cd46b386fe 0x194433286e300c2) (w 0x14324864f0c96 0x13ac0848113002a 0x1c4c09e81430842 0x1bf433186750dee)) (q (w 0x100435984bd126e 0x123c06781ad06fe 0x25921f7c6ab0912 0x1a644bc86510026) (w 0x9a433182170d52 0x41c08882f505f6 0x211c48d898d0d62 0xcb4145891f108a))) (q (q (w 0x192e3a986788c93 0x2472327c13d0d8e 0xfbc408880d0c92 0x6b431c862f03c2) (w 0x1f0c32e896a87df 0x7841bf87b90c93 0x1e7432e87b08ca3 0x1a6619582c88cf3)) (q (w 0xdfc0f989510cf1 0xfbc328805703c2 0x1e240ec862f129e 0x12f443d89368cf3) (w 0x3240bb897f0d57 0xdfc20086790922 0x1e24317894f035a 0xd6c2d284ec82ef))))) (q (q (q (q (w 0x1be432d86c50e2a 0x247c2db841f0c3e 0x7840f987cb065a 0x18bc408894f035a) (w 0x18e40ec8177101a 0x1ac43c480c90922 0x247c48e465b8ec2 0x253c0f0865b0b7a)) (q (w 0x7640bb862f1022 0x25d436f465b8d62 0x12dc1f883f50736 0x13b401b80150982) (w 0x4f40a1842309ce 0x198c33a86f70e26 0x6b424880c90cb6 0x18bc4088789129e))) (q (q (w 0x18e40ec8177101a 0x196c4a887a48cb7 0x253c1f7865102ee 0x1e240ec80570c5e) (w 0x128c1d141778fd2 0x169427541d9895a 0x1f1c32e87ea87df 0x257c3ee44a386fe)) (q (w 0x117425187c50f6a 0x7841bf81f311be 0x128e0bb863d0f12 0x22f2328c4bf1021) (w 0x24b44b944a38946 0x15c46a865b83de 0x14620bbc1770946 0x32c0a144a386f2)))) (q (q (q (w 0x19e622e85f68cc7 0xb52359c4bf09d5 0x11ac2fb46e38512 0x18bc32487b48df3) (w 0xdfc0f087b90c7a 0x14c42ec85f708ca 0x218c32d464982ee 0x1926324817700ae)) (q (w 0x196e06a849112d1 0x176437ec4650bed 0x25a3b0c1770a62 0x19743e9484580d2) (w 0x19743e3487b901a 0x27232ec37f03c2 0x994137877700de 0x1dda46fc19d06b6))) (q (q (w 0xbf413787a50362 0x237c0c5891b06b6 0x255c35887630d86 0x19743e5828b065a) (w 0x15c1c883e307b2 0x18e40f0837f10f6 0x1d840f9864902ee 0x1ac619e88688cbb)) (q (w 0x1974434c63d0fb1 0x21ee19589468cbb 0x1ae438e870510cd 0x20443eb837f10f6) (w 0x17640f086f9100a 0x7cc32481770a62 0x1d8432e862f10f2 0x14c6205845282ef)))))) (q (q (q (q (q (w 0x139a324c19d09cd 0x193c1ae465d898a 0x1d86205842e8e0b 0x219e26783330c41) (w 0x11c243cc5bb0a0d 0x3243ce48df8712 0x247e05380fe923b 0x1d9a4a7c57d0c39)) (q (w 0x86c1a6495f8ea6 0x1c09849658432 0x164410e49698012 0x25ce26a844e92d7) (w 0x25d614a898712e1 0x17a4096841308a9 0x25fe096800c92f3 0x21d641b8875083d))) (q (q (w 0x261e02a805705ad 0x23324c6c3e10b35 0x14ea4c9c5850b0e 0x12c0ab499589f6) (w 0x56401182b8932f 0x1d042d5499981de 0x266e2d985288e83 0x1caa4afc95f0e51)) (q (w 0xdfc2a1472b8e8a 0xb5a4cfc57b133b 0x3ac15e49a18206 0x269602a85429347) (w 0x17b24d3c8410e99 0x269c21e486f90de 0x20da4d4c4010bda 0x15ec29c49ab8e02)))) (q (q (q (w 0x17b4480841e935b 0x20042be87fe9203 0x23ae12988ea935f 0x10ba4d8c04d0a7d) (w 0x9428c49b381e6 0x5960b28484936b 0xad24dbc4cf1351 0x174415c49b98ba2)) (q (w 0x26f620589b29377 0xb5a32bc6570009 0xb941a649bf83f2 0xd261a583489383) (w 0xb4a1a5c1dd0571 0x96416b49c384ba 0x8744e2c29505b2 0x14aa4e3c5c10c06))) (q (q (w 0x179c16c49c989ee 0xb644e289c09397 0x8be11782b8939b 0xb424e7c74f0bd9) (w 0x274e0f089d18642 0x1b324eac57d0b55 0xd2416c46cd8d9e 0x276627b852c93af)) (q (w 0x133c43387010879 0xa544e682b68e03 0x275e2f189d6939b 0xb4a4edc0ad0ba9) (w 0x257c31149dd80a6 0x1ca63a9872893bf 0x26b23a9c4a70859 0x13ec29c49ad86fe))))) (q (q (q (q (w 0x21d6200887493c3 0x1b4a342c6cf0d09 0x1b4e1b8839b1266 0xb62027c04f04b5) (w 0xbbc059425b8bba 0xbbe2ed86788167 0x1a6233cc45f1379 0x179c4b64699823e)) (q (w 0x195632a80049267 0x12326c64d0009 0x1a5410b40058ca6 0x1a5634b82168ca7) (w 0x93a10bc69b042d 0x1b7c1cd424f8d42 0x1a6e370839a8d2f 0xe6a350c6e50735))) (q (q (w 0x1ba41cd46df8dce 0xed637583b48737 0x1022370c6f30811 0x1c2424044098dea) (w 0x13e639084f88903 0x1a0a2dfc7490b7d 0x1d7c24046838ec6 0x16fe3af85be8903)) (q (w 0x19ea127c745049d 0x1b3c337467b8e3a 0x194e3ad86528cdf 0x1a2234bc75b0d2d) (w 0x1d7432646898eba 0x1a563ae86948c9b 0x19a234dc75d0d35 0x1d2c34546698e96)))) (q (q (q (w 0x1a3e3a5868e8d17 0x12367c74b0db1 0x1ce410b40058e72 0x1a8639c86a0842f) (w 0x1b5233fc7110cfd 0x1c4436d46d58e22 0x1b6e38886ee8db3 0x1952372c7110e1d)) (q (w 0x1c4436f46558e22 0x19b6360866c8dbf 0x1a4a340c6c10d01 0x1b0433546938d82) (w 0x1b0649982d08cd7 0xd72373c5bb0559 0xccc47f46e991fa 0xa3c14686ae8dd7))) (q (q (w 0xcac08f82c48ddf 0x1bd62f3853e8de7 0x1aec162470983e6 0xa1a388c76d0e1f) (w 0xcf442f428784a6 0x17bc46c82aa8e3b 0xd2446e47218516 0x1d1647d83568e73)) (q (w 0x1ba23a4c3330be2 0x1d142f7474b85fa 0x1d223adc3330e8b 0xcac3eb474985fa) (w 0xa2c379475d8666 0x1d8e13788fe8ebf 0xae247dc8fd105d 0x24ce14a88fd83a6)))))))) (q (q (q (q (q (q (q (w 0x25b63e7854d0fa5 0x20924dec54d0fdd 0x324f1c5490a9a 0xcac3e349e583e2) (w 0x94c12f809493cf 0x27a601682b484bf 0x23b4445890b0555 0x27b6083896693d7)) (q (w 0xe6a4f7c4b71205 0x16a24f8c3ed07e2 0x12e427349f38aca 0xcf408688568973) (w 0x1b7c39a856a93eb 0x27bc43e84e68e6b 0xb124fbc489096e 0x27e608382938526))) (q (q (w 0x12244fdc4b709cd 0x12e624484b893fb 0x27fe05e81050279 0x222c4328347083d) (w 0x280627387150e26 0xb12501c4d90745 0x210c20f8a058b7a 0x4f433b86751116)) (q (w 0x85c35e4a07821a 0x19ca182c305042f 0x122c4fd4005800a 0xcf426286228ce7) (w 0x27ee05c86548d7b 0x282627b857d0a51 0x13b2505c5b70585 0xcdc3104a0d87e2)))) (q (q (q (w 0x27b608889ec941f 0x215a508c10d0589 0x1c7c38986bb10ca 0xf04015837c9427) (w 0x17843164a158862 0x2866097897e942f 0x286e11f82410c3d 0x287611f82410c45)) (q (w 0x8fc11e8a0b1435 0xfe434b86ec9417 0x1bb612e892c87f3 0xb2250fc5bb0a59) (w 0x36a510c23f047a 0x10c2964005800a 0x90411e89c881b7 0xf3c1ea85289447))) (q (q (w 0x289618988e887ab 0x1d6206dc04101b5 0x17cc0a08a278cfa 0x28ae27b85049453) (w 0x1f4a516c31312e1 0x1432517c7c50c82 0x126a286c3ad0762 0x259c38680bd0172)) (q (w 0x1882518c9810d42 0x1f8a519c3270bfa 0x20aa51ac6310c6a 0x28de51a87e70c82) (w 0x17d251cc3b10a09 0x13dc06d4a3b944e 0x28fe2058430947b 0x130427583cb0c39))))) (q (q (q (q (w 0x290e018800c9483 0x2902522c5e905b1 0xc843104a478b66 0xdfc25984509493) (w 0x2936197835a9497 0x1d52527c5fd0c3d 0x2602528c5f30e56 0xb3c22c4a538d9e)) (q (w 0x7dc29d4a558c5a 0x28cc4664a578b1a 0x192c363835694b3 0x219422182c494b7) (w 0x3e447444439086 0x21943104a5d8622 0x29862bd861c94bf 0xdf2531c37f08a1))) (q (q (w 0x2996216842f077a 0x1cba533c00901ce 0x29ae1618a698d76 0x29b626084b70dbd) (w 0x29be26084b71301 0x29c6205845d0859 0x29ce22c85cf0a7d 0x29d636188430589)) (q (w 0x110a53bc3a70a09 0x192c3064443865a 0xcb422188ac8c1b 0x2236446841e915b) (w 0x27a415b4a7989ce 0x29ee209800c93d3 0x21f6273887d0c39 0x29f62628333115d)))) (q (q (q (w 0x293253fc3db0b35 0x2244276426784ce 0x2a06511835a9123 0xb12541c47f0b7d) (w 0xdf2542c10d0656 0xf542754a87877e 0x2a26022838487ab 0x2a2e086832b0311)) (q (w 0x2a3619481e30585 0xf541e583c70a51 0x2a3e26184ea87ab 0x113a548c1eb05a5) (w 0x3342114a9389b2 0x1d442f64a9586da 0x2a662738a978e2e 0xe4254dc3e10725))) (q (q (w 0x113602a83df089a 0x1fa54ec71b0ead 0x2a7e04d809d003e 0xb42550c1a712c5) (w 0x3ac15b4aa38206 0x2a9e2df8764954b 0x10ca554c4011201 0x179c4df4433894e)) (q (w 0x2aae3a185ac937f 0xe4a4e7c725139d 0x114c22a84d5009a 0x26c602589b0955b) (w 0x1c4c557c8410879 0xb5c02581549563 0x2ad62da843c9567 0x562558cab109cd)))))) (q (q (q (q (q (w 0x210441b4ab780d2 0x4ac48284549573 0x2af61ef83929577 0x104c22a8abf88a6) (w 0x13144724ac18bb6 0x2a5c4b14ac38666 0x2b1e08f8836958b 0x562564ca9709d9)) (q (w 0xdc2565c1530092 0x27a1b8c9410da2 0x15d430b4acd80ee 0x160c2fe88cc959f) (w 0x10ec311862107a2 0x145a568c84110ca 0x2ae2569c57103b6 0x5dc29d4ad5823e))) (q (q (w 0x67435941778a72 0x2b5e3a685ec8d67 0x270a56cc4fb0a2d 0x102c22a49c384c2) (w 0x17744ee825a95b7 0x16d455749dd852a 0x2276275889d0e26 0x139a557c2650b55)) (q (w 0x160430e49499292 0x1104443852895bb 0x2ae655c8674910f 0x141a56fc12f15b5) (w 0x107a570c4f70a8e 0x10fa571c47708fe 0x269c2f84ae5822a 0x2286450841c934f)))) (q (q (q (w 0x17c4573c8430e99 0x13ec2ea4ae9858a 0x2bb614582aa95d7 0x2bbe215802f0859) (w 0x4f2578c06d1241 0xa645214af38cfa 0x4f2521c2bd056e 0x290c2184af5818e)) (q (w 0x324248842295ef 0x12f4196885895f3 0x2bf625e8aa095f7 0x2ac257fc19b12c1) (w 0x2c0608f84bf0322 0x21ca581c74d0be1 0x269c21f487388d2 0x2c1e0ea82bc960b))) (q (q (w 0xaaa03dc07b02cd 0x1d5c2f8416781aa 0x2c2e2f284549613 0xaf2586c3790861) (w 0x12bc30b4b0f8626 0x2c4e34581ca9623 0xaaa387c70f0e0d 0x7c0a84b158cc2)) (q (w 0x115200fc0e902f6 0x114a58bc45307be 0x139a58cc5db08ba 0x6b4195810d1426) (w 0x2c761458a109637 0x2be258fc06f029d 0x10ba57cc6c51116 0x562590c42d077a))))) (q (q (q (q (w 0xe2441f4b23804a 0x29d653a8356907f 0x2c72592c19709cd 0x2ca635d8b27867a) (w 0x2cae227805508a5 0x1142596c3bf0af1 0x6741ad438b8716 0x11745954b2f8656)) (q (w 0x145a598c5db0816 0x14c22a4b338ada 0x2cde033820c966b 0x258259cc2fd0555) (w 0x16dc5744b3b8356 0x2cf607688e695d3 0x2cda59fc40b08be 0x172c5954b41850a))) (q (q (w 0x6841ab4b438b82 0x2c2633d8b08968b 0xc445834b478282 0x2d2e0ca83569693) (w 0x17cc3ac810d15e5 0xa6420980b495e7 0xd725a6c12501be 0x4a41c54b4f911e)) (q (w 0x2d4627d85188717 0xd525a9c4d3120d 0xcb41624b55865a 0x2caa5acc28b16af) (w 0x15642fb4b5b8822 0x184c01782bc96bb 0x2d7e28b893d06f6 0x2d860ea82ef0a32)))) (q (q (q (w 0xd5a5b1c87f0c45 0x12fc2734b65834e 0x3cc22f88da96cf 0x2da6208845291b7) (w 0x82a5b5c29d05ad 0x49c5594b6d83e6 0x2dbe2f482da9567 0x10aa5b8c2fd0eb5)) (q (w 0x7cc16b4b73894e 0x2dde07982b896eb 0x2de6012802f02a9 0x17a4025804d1575) (w 0x2df61cf84dc96f7 0xaaa298c5e90a61 0x63c3a44b7f8512 0x2e0624386168e93))) (q (q (w 0x2e0e0ea80df0571 0x24d2528ca510a59 0x216c1634b8583aa 0x114c1c78a7a970f) (w 0x3253dc5e508a2 0x166a5c4c0dd01d2 0xa5c15a4b8b84ae 0x9d445b4b8d83aa)) (q (w 0x2e3e2f382d2916f 0x14e2582c4011609 0x11dc1cd4b918bbe 0x179c32c4b938762) (w 0xcd419d88cc8cb3 0x14b412381e6972b 0x13ec3844b978a52 0x30c06b86569733))))))) (q (q (q (q (q (q (w 0x12842088b529737 0x45442d82c48943 0x2bd25a9c8411086 0x1bbc1554af5831a) (w 0x17842088a928ddf 0x4ac23184509527 0x2e662aa8b98973b 0x98e13183e90b31)) (q (w 0x21041638045087d 0x4843ac874d0d76 0x2e861e38386973f 0xd1a5d1c4bd1221) (w 0xccc4d3843d10e2 0x28ec09e4ba5899e 0x2ea6077834a974f 0x4f24edc2ed13b5))) (q (q (w 0x11ac4d94a5b94b6 0x23f607d88fc9367 0x24ca467c12f119d 0x289c0a14bab81de) (w 0x841054a278be2 0x2c2409e4bad83a6 0x2e960878ba4975f 0xd1a5d8c18f06ad)) (q (w 0x7dc4ca4bb390ca 0x226e44d843c932b 0x185a5dacb7b02ad 0x121c2b18bb785e6) (w 0x6bc27685af0dd2 0x11625dcc26f07ea 0x1b82299c5d50a66 0x277c29546e18d42)))) (q (q (q (w 0xcb435a861e93bf 0x2ef61df837a9777 0x2efe31685cb08b1 0x2f0637c85c716ed) (w 0xe42183c3071719 0x53a5e1c53b07c2 0x2f0c3844bc580ce 0x2f260cb8b66978f)) (q (w 0xb4a5e5c19709d5 0x8dc2bc4bcd8536 0x11bc0a94bcf8786 0x28362478a0c97a3) (w 0xd5a5e9c4711189 0xea424d4bd58666 0xf1c2da893697af 0x179c4ca4bd99482))) (q (q (w 0x11044cf889a932b 0xb4416981030ba2 0xdea4cfc4bd0bce 0x116c3a94bdb8062) (w 0x6c458f4bdd8816 0x2f864af894e97bf 0x2f8e0ab836105a1 0x276258cc40b1631)) (q (w 0x152451e49d98a92 0x5de2ec817697cb 0x233a56fc5e915bd 0x151c50448cf8bd2) (w 0x2aee2f48aba9413 0x2b02545c1951515 0x6641334ac18016 0x29f60ce8a7c84cf))))) (q (q (q (q (w 0x14ca52ac5e914a9 0x15745b045338bca 0x227625e889c96c3 0x14f629e85c30a81) (w 0x299a2a0c2991705 0x7345164a67881e 0x1224247839a9707 0x31606289fa97cf)) (q (w 0xab24fdcbcf02f5 0x12ac3cf4bcf8392 0x2fae27e85d497d3 0x2e1e4218841170d) (w 0x4f21dec3bd17b5 0x3bc48b4ab99572 0xb7416f82c297b7 0x25164a2852a85bf))) (q (q (w 0xdf25f6c241047e 0x4fa018c0310a22 0x178c2ea4bef822a 0xe40f34bf18bfe) (w 0x19c0f8820a97e7 0x4a4092800c97eb 0x2fe62b2850497ef 0x2fee2f0841108b1)) (q (w 0x2c3a55bc0ef156d 0x1942587c0f303a6 0x26f43f94651898a 0xa6459b800c97fb) (w 0x2ffe13a80f3056e 0xadc14c81ed0019 0x16443164c0181e6 0x21aa601c4b30ca2)))) (q (q (q (w 0xd0c6014c059532 0x26921a1cc050ca2 0x53c1b2813304c2 0xdf41df8616934b) (w 0xd0c24384311807 0x80c2b089a50316 0x9d46008bff0a8a 0x11ac22f8b0f082e)) (q (w 0x17342e388e9160e 0xadc14c85d30ba2 0x3cc18982bd039a 0x73415b8297043a) (w 0x19040798313057a 0x133c19e891084eb 0x9d43f64343823e 0xadc2e98a6484eb))) (q (q (w 0x2c3c18980f3160e 0x66c3b7427584ea 0x25ac2a149a58322 0xfd43f9496b8bbe) (w 0x8f412385ac94cb 0x2b762da8adc961f 0x114243fc87f129d 0x23325ffc05300ae)) (q (w 0x142428383af0ace 0x17ec263861c9803 0x43c267889a980b 0x43c264843c980f) (w 0x3026574861e8993 0x302e32b86dd070d 0x131e26384cd1199 0x502606c28d1079)))))) (q (q (q (q (q (w 0x139a607c10f032a 0x2d2a608c4eb0752 0x7c41064b4b8666 0x25940ef4c1380ce) (w 0x24ac0ce895c982b 0x7a260bc333098a 0x1f4260cc6550d22 0x1c3260dc7cf0a92)) (q (w 0x307e5eb8c1d8d42 0x6140c3803d0cad 0x5ae068816b017e 0x57c0c2803d030d) (w 0x5ac5eb80c31736 0xe6c34b86810e16 0x139c2758c110796 0x1b2c38d86c30d06))) (q (q (w 0x120e24184dc82d7 0x188c0ce816b06ad 0x131431085fd13de 0x23320b5cc170666) (w 0x10f226ec3f904d6 0x213416b4683823a 0x305e067895c97af 0x13ec0f985550a75)) (q (w 0x308e05484849843 0xd5a612cb9b0735 0x5ac613c76d0d9a 0x872614c19d0666) (w 0x173430182d703d6 0x151c4ef4c2b8b82 0x1992616c4f70afa 0x55a332c0611282)))) (q (q (q (w 0x30c60d88c2f80de 0x30ce4bd868f03cd 0x231261ac4cd0c45 0x122453c4c378aba) (w 0x12f43114c39896a 0x30f603381569877 0x2bc461fc917001a 0x10c1e389269883)) (q (w 0x139400d83690142 0x107c20e843b106e 0x1dac445865f0e36 0x12f420087650ece) (w 0x2a660c88a989887 0x104c2f4812d08a5 0x8340118206988b 0x8dc11a817a988f))) (q (q (w 0x14c60958530846f 0xaa415580191095 0x6540878ab89097 0x7d41c7853e9893) (w 0x2602626c5e51897 0x254a25dc4bb096a 0x313e168873903d6 0x20ba628c3490c59)) (q (w 0x20be19582c51162 0x2dd20b3c2fd02cd 0x45416248b18bce 0x7cc2a14b758516) (w 0x31560f0853a98a7 0xe4262bc5e71841 0x15c29c4c59809a 0x1b3c1c34c5b8a76))))) (q (q (q (q (w 0x47c4d44c5d9302 0x318609582d698bf 0x14ba631c0cf027d 0x21941a1452f94c6) (w 0x298e2f8874d1082 0x1102632c37f0a79 0xdfc4c74c67822a 0x179c2a1898f85b6)) (q (w 0xb1c2de8ae498d3 0x31b6074814e98d7 0xe42637c11b0879 0x14c4cb4c71824e) (w 0x4940708154932f 0x31d6095815698e7 0x12f40d681151159 0x12f457d8440915b))) (q (q (w 0x31e60ca86ea98ef 0x1aec432892b0585 0x2b9263dc7590e9a 0x1d6435d8115140a) (w 0x2bba502c74d1082 0xd6a63ec4a70816 0x114a63fc333032a 0xa541694c81920a)) (q (w 0x321609582d09907 0x321e17a82fb0d3d 0xb6a43bc87706a9 0xd6a644c3210206) (w 0xc845514c8b835a 0x2cd602b8b349547 0x231202bc0570725 0x176c37e4c8d88ca)))) (q (q (q (w 0x216c38886228dfb 0x12f408a832d15f6 0x324613688cc991f 0x31dc42d85271249) (w 0xcb464784bd15f6 0x23f41be4925822a 0xccc3114c778ba6 0x159c2b288cc9927)) (q (w 0x1c4642d8710992b 0xe4a64bc06302ad 0x12f4633405180a2 0x326600c850898cf) (w 0x10ea64dc327149d 0x195a56ec3c715ba 0xe4264ec1090226 0x9b41aa4c9f80aa))) (q (q (w 0x328e1b388a29943 0x45401d803918d5 0x19ac0c9806098d7 0x1a5434641938736) (w 0x329619083568cd7 0x1a72335c66b03d1 0x2142653c331064e 0x16cc2954ca99336)) (q (w 0x32b62be894f1957 0x31b2657c3cb1199 0x216c3794cb180da 0x32ce42084bf023e) (w 0x32d63ac874d0d76 0x32de121824b0a55 0x256a65cc0f102a9 0x259a65dc1670b7a))))))))) (q (q (q (q (q (q (q (q (w 0x12fc21e4cbd81ae 0x6540878ba6997f 0x330e09086569983 0x28e61b48a390839) (w 0x126223dc47b0e8d 0x1262350c6a10e1a 0x2e8421d43998732 0x1c3664e8be68933)) (q (w 0x64a3a3c10f1351 0x2b8c1d6836d18d6 0x107c210884f17de 0x20dc2008ae5079e) (w 0x17e430e4193822a 0xcb430f484f8c2e 0x3316321881295cb 0x1b4a663c01506e1))) (q (q (w 0x10fc09f83cf002a 0x10841d6883715c6 0xc0a571c401083e 0x71c1584217842e) (w 0x3ac48a4cc985f6 0x33361e88c5c9997 0x274e65689d311c9 0xb52667c1f90a7d)) (q (w 0x33462e085f91492 0xd161a083450439 0xa544844cd385aa 0x283e2fe8a0e9213) (w 0x18841e885fb0735 0xf443504cd58c46 0x335e31086230bf6 0x258a66cc5830c45)))) (q (q (q (w 0x28943c249638322 0x5f427547838f06 0x18820beccd5078e 0x2f9a66dc5fd05ba) (w 0xb6a0bec48f02fa 0x12ac3d04cdd8bc6 0x2fa43ef4cdf8fda 0xc94197897a97d3)) (q (w 0xe561ca839899c3 0x107c21083ad06e1 0xe6638d896286e3 0x206a4b1c6410fbd) (w 0x18cc3ef4ce38c86 0x338c3f34ce58c6a 0x18fc3e94ce599ca 0x154428a4ce78f9a))) (q (q (w 0xa4e08d829299d3 0x1a72674c4fb19d1 0x270c4964ceb8652 0x17fc11782b718a2) (w 0x2402676c2950bc6 0xa2c5cf4901819e 0x1e9a678cb9b19df 0x1e3c06488131692)) (q (w 0x15c428b4b49816e 0x33c22b8c55b03a2 0x1bc3b94cf18802 0x2d462aa8b5099e7) (w 0xaa4425822106a9 0xbd417d869c86ab 0x1e3c06787ba99eb 0x156c2b6851c99ef))))) (q (q (q (q (w 0x33ee27b850899f3 0x33f63ca80cf0f7d 0x185c03b80790af1 0x18cc3f64cff82f6) (w 0x2e9a680c7f7097e 0x7545a84d03831a 0x341648b89d696a3 0x2a42683c1031609)) (q (w 0xa5418c89830692 0x12fc3dd43198bc6 0x2a4602e81409307 0x872470c12711c1) (w 0x2b8a684c2790502 0x340a0c9c193022a 0x6d43cf4ae3821e 0x7544b84d03837a))) (q (q (w 0x17340ea8cfe9a17 0x343618e82b7057a 0x33fc30b83c300f9 0xaf42e681cd0c7e) (w 0x20d45528b0702f6 0x1e221e1c31d01d6 0x1c6c3244cff8e8e 0x33fa324c5ed0eae)) (q (w 0x62c5e84d0f9a02 0x1d5c05b871b09ce 0x10d420b85ed1552 0x313a688c4df0bd6) (w 0x40c6884c4f8692 0xfd43b84d119352 0x1dc60c581b109d6 0x185c119822d0409)))) (q (q (q (w 0x3a406e800d03e2 0x54a689c31f029e 0x19c006846f01ba 0x28d43b88d1300da) (w 0x1d5c081871b189e 0x10d420b85ed1352 0x1e7c2ff84df0bd6 0x121c24886350f8a)) (q (w 0x34046878c5f1a22 0x25860d789608ee3 0x1dca51ac6310fe5 0x10d420b846f1862) (w 0x26a408184df0bd6 0x1c6c51a89611a1e 0x34043b885ed0eae 0x1dc432484910f42))) (q (q (w 0x24743c246499a02 0x247608189a88ee3 0x28d607180f50019 0xa740064c318f02) (w 0x317e62f87cc9a03 0x204a687c01d06e1 0x185a689c8151732 0x1fb268ac575063e)) (q (w 0xbd434e46498c92 0x1241024d179096 0x192631986489a33 0x338268dc29d1161) (w 0x664374835704d6 0x6d40dd876e84d7 0x99c67a826a9a3b 0x192632487f684d7)))))) (q (q (q (q (q (w 0x34033846f02ad 0x348607480dd1a3f 0x22a2691c2951161 0x1c22692c32904d2) (w 0x1922693c8b10ba2 0x1e0c3c34d29899e 0x32741e3839a8f07 0x33427589fd1822)) (q (w 0x33fa64ec4bd026e 0x22e2695c649097a 0x34340e6807d0b9a 0x20d415e817b056e) (w 0x22e60f98b8e80fb 0x64a686ca250f99 0x1aec33e888b1082 0x34b6512879c8327))) (q (q (w 0x1e3a4dbc11f136d 0x34a469587470c86 0x34ac3a387869a57 0x2b5469647479a52) (w 0x34442f684910e9a 0x26dc6864ad58366 0x1e824dbc1bd15aa 0x6cc6888ad58922)) (q (w 0x2e0c1a288e09a1b 0x343462fc00d18be 0x6f44db80df01de 0x26de69487470c92) (w 0x2f4406f80ef1a3d 0x105c26f89a90206 0x2f42686c5eb086a 0x17ac21a8417123a)))) (q (q (q (w 0x34a44db8643123b 0x343462f4d1f8e8e 0x347c06f80ef0c86 0x26de6948747136e) (w 0x1f6262fc4911a21 0x317c3cd49b7936e 0x23de3da88f70366 0x2474686c6430f69)) (q (w 0x26dc3a38d2911ee 0x1e6c0818d20923b 0x105c3dd8c5f1352 0x1d1c47b85eb086a) (w 0x190c4db8d29123a 0xe1a3a3c9b70f6a 0x91c0f486910db2 0x188c63d83d10a4e))) (q (q (w 0x10ec0218865065a 0x17b43a688410802 0x195a348c6491352 0x1ea205ec0bd019a) (w 0x160c30f479b922a 0x1fbc5c287c691ef 0x195c00d8c98923b 0xf4448e8a390736)) (q (w 0xccc2d985fb0c46 0x1d3c392888b10ce 0x100421d804310ca 0x2842f6874d1082) (w 0x19243a38d291352 0x46432b8cd4936f 0x219448e836d0666 0x2104200843b0086))))) (q (q (q (q (w 0x26dc5548421075a 0x1d34200874f1116 0x1d1c69489a90bda 0x18fc3f9491d8c92) (w 0x239462fc7ed136f 0x17ec31183d118ba 0x10c43288670666 0x1d3442084010876)) (q (w 0xeb432489a90bda 0x347e57e87a09933 0x3ac55484211932 0x1d3c445891d016e) (w 0x100469487570e36 0x247632487470bda 0x1c9444584f71471 0x24745d287889933))) (q (q (w 0x34a434886490e8e 0x263461046918e8e 0x1eda3a3c5e71732 0x33dc48646918d22) (w 0x160c2d5490d8546 0x3474679814e923b 0x17b43ac86cd04d6 0x347632187d89843)) (q (w 0x10c32a89671842 0x2dc06180d501ae 0x222c42084210876 0x26a43a7874d0206) (w 0x34a434884010bda 0x34862ab8d269843 0x23e40d8826b0ef1 0x259c32b817d0f4e)))) (q (q (q (w 0x35c0218bd10caa 0x10ec05b80c301aa 0x2104432871b0842 0x1d5c08186cd1116) (w 0x26a43ac874f0e9a 0x100421a84170bda 0x34a434886490bd6 0x190c3e24c219842)) (q (w 0xbec2c38d169a4f 0x335451c8355070e 0xccc2db85b30c46 0x1c2c3c3839510ce) (w 0x195432b86430dae 0x35c021864d1282 0x10ec06780c301aa 0x1c9442088650842))) (q (q (w 0x1d3436686611116 0x17b44d487590e9e 0x34a434886490802 0x5f21cac4df1842) (w 0x30c06b80430cae 0x219438d84210876 0x1d343ab888b1082 0x10042f689a90e9e)) (q (w 0x5f669486910c92 0x30840be83951219 0x335a0bec6910802 0x137c1d687490666) (w 0x1004420843b10ca 0x19242f6874d1a3a 0xe560be8d290d22 0x188a385c4eb1029))))))) (q (q (q (q (q (q (w 0x5aa486cca71326 0x1a8436f890d05f6 0x17ec433416b875a 0x5ae1c0816a921b) (w 0xb441a981f30e15 0x188c2db83210556 0x31741e383d10c3a 0x28cc3a4890d02d6)) (q (w 0x10c08183ad0836 0x106e32087f282d7 0x256c3f6470b8fb2 0x28ce033800c921b) (w 0x22c400f8157053a 0x1e843f883170366 0x121c20b846f0fb2 0x5ac38589d3121a))) (q (q (w 0x1c9c432871b0876 0x40c330888b1082 0x1d643a7874d0eae 0x100421a85ed1352) (w 0x34a434886490bd6 0x1aca00fc39502fa 0x7c67f416b878e 0x33ca00fc7c71a52)) (q (w 0x6d468e814f04d6 0x10c4b386550f42 0x40c36688410876 0x17b44d487590e9a) (w 0x35406180b71a52 0x100420a841f01ae 0x9aa0bec691003e 0x10c3bc89670caa)))) (q (q (q (w 0x1e9c21d81b111f2 0x35c366884117a2 0x40c05b80c301aa 0x2aa468887590e9a) (w 0x10d420b85ed1352 0x5f420086910bd6 0x1e220bec01f1a52 0x1004348801f1202)) (q (w 0xcec66a401f82fa 0x89c32b896712f6 0x1c720beccdb003a 0x5f2135c7590d76) (w 0x108415682ab075a 0x9ac2f9417d8516 0x7e00f86910c92 0xe562ac8bc30a7d))) (q (q (w 0x1e5a20ac98d0a75 0x1f02324c7af0192 0x2bc448b46918c76 0x23e64c3853e8e17) (w 0x24543e0862f0f85 0x1c642d64901803e 0x7c676882c921b 0x20624d4c63b016e)) (q (w 0x3243cc4aa9897e 0xafc4e689190f62 0x74c6768bc3816e 0x26a455485dd126a) (w 0x12cc1a880b7003e 0x260c00f86909353 0x2dc26789011352 0x240605b89148d23))))) (q (q (q (q (w 0x1e3a4c1c01f0fe9 0xd624d4c7a70192 0x67435987ad0b4a 0x188c48b89a915fa) (w 0x24b40f582d30642 0x1dac480863b0c72 0x21044a686cd0e26 0xbcc08188370e0e)) (q (w 0x24d415b89cd03a6 0x2dc14a89830bba 0x1edc30c869106a2 0x20dc64e843a86b3) (w 0x1a46200894d0e36 0x24cc4168d050c91 0x192605b8295045e 0x13f42ea80b10019))) (q (q (w 0x277416981f31203 0x2f0c2ff89d70692 0x177449a822f03a6 0xa545c289150c92) (w 0x19261a880b7003e 0x1eda554c19d1561 0x1f921acc3590c92 0x2732324c0b7144a)) (q (w 0x2f0e14a822f19a6 0x308649a81d3122d 0x1e0c06483130f3d 0xadc48a8bc31842) (w 0xafc14a86490bba 0x19263db8619016e 0x5a418883190fcd 0x32448b87868623)))) (q (q (q (w 0xc4c3f3879f13ae 0xadc11781d30622 0x1edc05b8295126a 0xc4600f83590c92) (w 0x223218cc3ad0d41 0xd662008afd0922 0x4c2324c96901fd 0x7ac16982531a32)) (q (w 0x1e0e2ee82950612 0x17ec2c185811801 0x219c50786230b66 0x1bfc4a687250ed6) (w 0x18e42678795106e 0x23404147878f22 0xe6c350866d113a 0x11f412683d7075a))) (q (q (w 0x6140c484210c46 0x1a14445876b0276 0x1c1c37f894d0cfa 0x133c0ca8875106e) (w 0x18ec238408d8802 0xc8404687868d43 0x70c098803313ba 0x38c18e89711a16)) (q (w 0xc4421a8103122a 0x22364c18ccb02d2 0xb5c0f88a351785 0x177414a8619111a) (w 0xacc3c1488d9306 0xd243fb42b381c6 0x4c464ec9dd0f07 0x10d41598971039a)))))) (q (q (q (q (q (w 0x279416b4cd781c6 0x38c07a8cd719b7 0xa54665888d122a 0x219a446c9830bba) (w 0x17542fc84cf1356 0xa545c285dd09fa 0x18ec46f83909357 0x26ac2ac85f70a7a)) (q (w 0x10d420b81310162 0x249a46fc1030bba 0x188c00a815b07ae 0x4ec0c281890842) (w 0x19f4342888b0ed6 0x123438386ff129a 0x23443a8837092a 0x237c01984cf032a))) (q (q (w 0xb3c49687871386 0x40c2ee84010642 0x70c14a82b7170a 0xc444c18c21126a) (w 0x7cc4978900811b 0x2774169813b83d6 0x24d415b81d3011a 0x260c2ee8295170a)) (q (w 0x29c5ed8648811b 0x10d420b808d02b7 0x271c2ea408d911a 0x3fc0e684fd015a) (w 0x24b44ba89711a16 0xb5c0f88bc310c6 0x18640468d23138a 0x260c2ee8295082e)))) (q (q (q (w 0x1e0c169408d911a 0x4ec2ee8295045e 0xa5415b8b850bba 0x8bc64e893503a6) (w 0x29c430413b852a 0x23409d80a70262 0x3fa0c2c4351306 0xc460538007024e)) (q (w 0x260c20b813b030a 0xada046c08d111a 0x2714496413b925a 0x276c00641858bba) (w 0x342c0e684fd043a 0x4ec0c2897512e2 0x96c4e282d703e2 0x260c2ee808d1a46))) (q (q (w 0x2774098408d852a 0x73421a87d9068a 0x3ac21a82b312e2 0x38c07a8cdb01c6) (w 0xa544c185dd122a 0x105c0ad40e3811a 0x7c3f28a25086a 0xbc4054800c81eb)) (q (w 0x23d4168821d03e2 0x73466983450b82 0x3d418989e912e2 0xa5400f87e5144a) (w 0x1edc04680e310d2 0x2a662c820c811b 0x26341f0821d0502 0x1564426870904c2))))) (q (q (q (q (w 0xb5c14d85d105a2 0x74444440e38bba 0x4ee2c6853a81eb 0x2aa20adc279041d) (w 0x326466a4185897e 0x12f462186ab0e2a 0x10041968afd13ee 0x3352140c1a70922)) (q (w 0x195c44587251472 0x188406987150b66 0x27dc25e8c430d56 0x1004196835915fa) (w 0x20da159c1a70922 0x812178c4bd15f6 0x15f44cd43d784ee 0x15b42ad8516892b))) (q (q (w 0x170618e89a28b1b 0x2e344dc88890439 0x82c1078251125a 0x1e0e0db83648c93) (w 0xc2410e82971549 0x27dc62188e48f0f 0x1fc424881a7065a 0x12f43d087d90fe6)) (q (w 0x22f4430c7c70fda 0xc4c2e0855f0ab2 0xe522afc63b057a 0x22260f7820b00ce) (w 0x18bc44488610fed 0x171c31d855f0c72 0x26ec15c892d0626 0x157e2e08435057a)))) (q (q (q (w 0x107c445871516cd 0x1f643f68491034e 0x18f405b84010f42 0x1fbc2af863b0b82) (w 0xe5412b8b368abf 0x2a940f785d10a76 0x3002444c31d0f0e 0x197c2fe85fb1062)) (q (w 0x1d943b385bf0e4a 0x2a94311823b0512 0x15f4196831d0f0e 0x70c2008861097a) (w 0x2c023c3c4f7039a 0x1e1c45e48618922 0x1fb42af87c70fb2 0x1fc431c87f30c76))) (q (q (w 0x1e1e04689830c7a 0x22262ac81cd1111 0x2ac406081210565 0x12440d38359097a) (w 0x1e843f687d90fee 0x1e1c31e862f1112 0x100421a863b0f8e 0xace04689830abe)) (q (w 0x195a2afc63b0fd9 0x225406980c10706 0x12440d383590502 0x1fdc3d0855f097a) (w 0xc743e387f10fb2 0x175c2ec88b50626 0x2344c184010566 0x1e8443087ec8503)))))))) (q (q (q (q (q (q (q (w 0x3ac31d84010f8e 0x1fbc04689830502 0x26ec30985168503 0x75432442b3857a) (w 0x19260368a328baf 0x21862a087878bae 0xa064c182810aba 0x16aa446c5d916b9)) (q (w 0x2e5460085670442 0x239460281e3066a 0x1cac3a1876b0a56 0x25341c087251932) (w 0x20dc44386ff0e06 0x1fc425e857d09ee 0x18e444687f70fe6 0x18ec23887ed0c5e))) (q (q (w 0x105c3e38789022a 0x260c0468401086a 0x2ef2046c7ef0502 0x1c0e28c8517005e) (w 0x221e2e185c70572 0x75444386a10bed 0x10d420b808d0aba 0x293a046c2811306)) (q (w 0xa062fe8291154e 0x81a44ac5b70c3d 0x5dc49686ed04ae 0x22ca46fc9bb057a) (w 0x22ce15b82bd052e 0x45417843098612 0x15fc0f1852a91eb 0x23604687b68aff)))) (q (q (q (w 0x16aa480c5b31801 0xd6a493c5af0796 0xe460c492f84d2 0x15042ad878692eb) (w 0x2c1c4dc87028a83 0xf8468480a88f0f 0x22c4690829b109a 0x65409e40a983e6)) (q (w 0x2476134891c9337 0xd524d1c57b0a79 0xe521aac6cd0cc2 0x189c426439583e6) (w 0x26ae0f988b105a2 0xd624e3c9870019 0x15644d549db81aa 0x7ee12881fa954f))) (q (q (w 0x17da128c5811199 0x2dc5e84aa98aba 0x6ac1fa84ec9603 0x22dc1af8bcc960f) (w 0x2c4e5898ce0966f 0x13925aec96719c1 0x17741ca44998932 0x6541958846872b)) (q (w 0x2d9e0e388cc908f 0x1aba5c6c1971571 0x257c4724bbd83ca 0x268e1bf89a2979b) (w 0x188c1e6824d14b1 0x2534342876b0312 0x61441b83a90e0e 0x27dc25e8401113a))))) (q (q (q (q (w 0x16b20c2c333033a 0x74210424d87ea 0x23b444582ad06e2 0x23841af8c12879b) (w 0x6bc137835a86bf 0xab417d81ca835f 0x1c3c41b4a598556 0x108418c841e8e1f)) (q (w 0x107c1b6870c8633 0x20ba386c4010842 0xbec0c2482f85fa 0xc8c67541859852) (w 0x300619988e497b7 0xac2609c4cf1891 0x23b444589eb1a1e 0x310e11382169843))) (q (q (w 0x12fc624c55f1305 0x2340c28c489933 0x6164c1863d0fb2 0x1a742c1826914f9) (w 0x47417d82f50caa 0x18e43f98c9d9852 0x35c0618c491306 0x18f43ec8185011a)) (q (w 0x1cd448e4cd59306 0xfb432b869f06da 0x1cfc21084eb13e2 0x123c56886f70e26) (w 0x30e450082fb05ea 0x30a4199811d0232 0x31240468401033a 0x24344b041199932)))) (q (q (q (w 0x1fca08ec3f504de 0x33544c186390232 0x260c31e87d9030a 0x4664c1862f0fee) (w 0x13aa0c2c10f1335 0x274a38cc5a90e32 0x1c9c432843d0206 0x43c5c647359082)) (q (w 0x247605382d6921b 0x1c3e267833d0e1d 0xac2486c4bf1219 0xfb4518499b8cc2) (w 0xa2c08f870e971b 0x31262c188cc8e1f 0x18842c185811201 0x260a480ca0f0c46))) (q (q (w 0x301462e498390d2 0x13941f88add0b42 0x10c42088650e2a 0x196c43a86f71116) (w 0x12f420080d512b6 0x21a43fa465b8922 0x12645cd86dc8def 0x2e3a24cc401083e)) (q (w 0x22dc10646dd8536 0x2b762c8853a90eb 0x81a64cc0df056d 0x75407a88b712ee) (w 0x1eda66ac4fb060e 0x269c41b4cd78626 0x46c580817c934f 0x24dc41b84990206)))))) (q (q (q (q (q (w 0x222c42088650e36 0x1d3c3a687570cc2 0xa2c2f88b9f0eb2 0x12f42008435082e) (w 0x1844445894a8237 0x20dc0bc86ff090e 0x3745e88103015e 0x5e62008435082e)) (q (w 0x5e43e3835f0019 0x1e840d98af10236 0x11bc3f684bd0cb6 0x105c5fe84fb0fe6) (w 0x19042a28869086a 0x2b1a08dc7b70c86 0x1fda0bcc4350ca2 0x2ff208dc6350236))) (q (q (w 0x1bdc3c4811b19aa 0x46e4c185450c82 0x1fdc3db865b0f41 0xc5c18987f30fda) (w 0x19044c187f10236 0x32b208dc6350c86 0x106a0bec72710ca 0x46c37b801f0a96)) (q (w 0xd7e12b89948237 0x2e3a20ac4150a7d 0xa540f98b83068a 0x196e2bc86168c23) (w 0x187237fcb830689 0x24dc1b58489199a 0x21941b8841f0b6e 0x1d3444583cd1082)))) (q (q (q (w 0x10042f888a30e9e 0xdc608a89a686d7 0x15144198cd512d9 0x227c28188a29297) (w 0x64c3a64503803e 0x25b62f887590e9e 0x24324c1c99b0eb1 0x4d42a6881719fa)) (q (w 0x12f467b490d803e 0x25b609a896d06e2 0x1f324d3c0cf0f6d 0x1874290836b1a26) (w 0x4241bf83cd0b6e 0x100441b843b0226 0x2194420874f003e 0x1fb21b5c5f10e9a))) (q (q (w 0x269c3db836b097a 0x1bdc08d890d12da 0x28ba1b5c6430c82 0x205c30884bd06e2) (w 0x7c08d854d13c6 0xdac32186410dee 0x1d345a48192879b 0x17c425e87590e9e)) (q (w 0x20720c9c13506e2 0x18441b8c81f0a96 0xf340c9894b1a16 0x1bdc00f811b06d6) (w 0x1fda08dc6430c82 0xc4c08d41938c6a 0x1e1a08dc19306d6 0x25dc56e431383aa))))) (q (q (q (q (w 0x1f621b5c5df043a 0x121c450411b8236 0x18462f38bd6879b 0x268a3c3c8a71255) (w 0x19f40c2481d83c2 0x22862a88ad8906f 0x1b0a3a0c74115c1 0x248c19982fb15a2)) (q (w 0x33d2453c4bd1852 0x160c128490d8caa 0x252e609811a84a3 0x33d24b6c28b02cd) (w 0x327444e49a384d2 0x16444ca489d833a 0x182e074860a934f 0xaaa3c3c78712b9))) (q (q (w 0x21de145832d10ee 0x2fea1c6c38d0a7d 0xa5447e4a2f89b2 0x14c622f853091fb) (w 0x31f2563c2951751 0x117c6394ad988b6 0x295e2f38a5695bb 0x2752264c4050991)) (q (w 0x178c62849d58a96 0x29ce2f28a7295e3 0xf0a580c5e91901 0x131457f43c3836a) (w 0x211e086884695ff 0x30e25a4c1e317d9 0x17346684b83880a 0x2b8e0638ae2973f)))) (q (q (q (w 0xa0203ec31d00f9 0x155c0544281866a 0x1d062a387408153 0x2a1a468c31d11a1) (w 0x10c42898af7000e 0xadc2e686170ba6 0xc7407c82bd095e 0x2ea601d8cc695ef)) (q (w 0x237a1e1c4ab0785 0x3ac45a48df8ab2 0xd643d048b5863a 0x20541ac87aa97af) (w 0x2fee1ec853897db 0x32609c5450231 0x93c06e808100b2 0x40c291814f1962))) (q (q (w 0x10f4341837f070e 0x1d9c3b4865f126e 0x188c03781b10dae 0x169c3b9869b119a) (w 0x1acc4b083ed0b42 0x29e42478ad10e26 0xccc17d82f51706 0x1fcc08c8c29033a)) (q (w 0x100431c87890f42 0x46c4ed84bd1296 0x11b446240598f8e 0x1643db43878f9a) (w 0x304c31d894b070e 0x1edc45e870f117a 0x11b65e987c680b3 0x18ec21a8417026a))))))) (q (q (q (q (q (q (w 0x332c5eb45239826 0xe1c3fb87c70f12 0x304c317863b0a46 0x157a1c3c0590236) (w 0xbc608d811505e2 0x18e43f885470fe5 0x1fbc2e088b51112 0xa8c046843517ae)) (q (w 0x46c609878910c2 0xe1c45e82f10abe 0x52c350405980b2 0x75444382b30bee) (w 0x133c600414b8bae 0x16602c87f485e3 0x327a1c3c5c90c2d 0x315c5cc80a907c2))) (q (q (w 0x16860ca87968a47 0x175e2c0857d1815 0x13ec0ea8b5f16a1 0x1a0e0d0813c8bef) (w 0x188a350c78706ad 0x6b43c0470f935a 0x1c4c68f4787834e 0x19443fb843d1082)) (q (w 0x40c6658401086a 0x177408d8351139a 0x1a40a84861816e 0x221e4c2878882a3) (w 0x1c0245ac0d50f39 0xfc44534701821e 0xccc44e89f70b4e 0x1fb43f98119033a)))) (q (q (q (w 0x35c061811b0802 0x1edc31c88bd00b2 0x10d423641198c76 0x188a236cc13082e) (w 0x1aac43281210bae 0x69c24887131562 0x23d445e45d795fa 0x46c23687890fda)) (q (w 0x34c06085d688db 0x176446f88890f42 0x18e43f985470fe2 0x12f43f787c7065a) (w 0x22f40a58861011a 0x10d4609862f0fda 0x2dc1518401082e 0x11b408d811900b2))) (q (q (w 0x3243d540598c76 0x7ac106408d8f26 0x23a4185892d1a12 0x9b4134869e8183) (w 0x46649688b281a7 0x5aa02cc0590fe9 0x210449b87570e36 0x52e20085f10e9a)) (q (w 0x1264247848918b9 0x5ae200843d0086 0x100425e89370296 0x1d34420874f1116) (w 0x52e2f887570e36 0x24dc63d881d0c45 0x1d344328841097a 0x15b41e6861688db))))) (q (q (q (q (w 0x126649482b0879b 0x1aec29f81e10d31 0x17c4582875906fe 0x177c08f801f0a8a) (w 0x1a66196846c8baf 0xf44290816b0f79 0x174416a43d1803e 0x341c36046ab8b86)) (q (w 0x265429f826106fe 0x7c2a285e703ee 0x1c3c21d486189f6 0x179c387c333099e) (w 0x10ec1e3816a9113 0x10d43e186510d66 0x21043a7888b0802 0x206c3ab871b0e9a))) (q (q (w 0x17c428f811b0c62 0x227631f816b80b2 0x1fc2453c8ab1029 0x16400f88ab8a92) (w 0x227644e88df8fde 0x15ec16d83210c45 0x40c29f853d0ba2 0x219449b843d06fe)) (q (w 0x24a625e85e71082 0x2e4c285494b9606 0xe6c2d98369083a 0x188c61a861f054e) (w 0x282c1238b55180a 0xa4c06b8b9b1832 0xcb44ab850319de 0x147c200814b0f9a)))) (q (q (q (w 0x222c3ac86bb0d9a 0x1d34432874f0e4a 0x1a643dd42938be2 0x1a643e7441d8f66) (w 0x17c420e82931026 0xa4e00f85450802 0x10f42e881031161 0x210443284cf0e1e)) (q (w 0x151420085f10e9a 0x2274149801f0bce 0x237c31f80590236 0x1cc467887cc8527) (w 0x147c00f854f0296 0x10742f8414b8be2 0x18c40bc87d6883b 0x1642f8874d1082))) (q (q (w 0x2194420888882f3 0x17c4451874d0296 0x52e00f85450802 0x5ac0a585230839) (w 0x13fc08d8401086a 0x13ec28a83670b3a 0x7c2a282930ada 0x1fda0a5c63f00b2)) (q (w 0xf44311416b8c62 0x100425e89370666 0x2194420874f1116 0x17c43ab871b0e9a) (w 0x10ea149c0590236 0xccc26786230a42 0x7c2008293102a 0x17c43a688651082)))))) (q (q (q (q (q (w 0x5ac0a580590236 0x2eac48c414b8c7e 0x15243c94293857e 0x32d42f843d18f22) (w 0x1514200894a883b 0x1fb40f98059003e 0x1a642f8450382d6 0x7c2a284010f8e)) (q (w 0x140c3f680590236 0xf1c386450382d6 0x50c49b84eb1752 0x19f444588410e36) (w 0x1d343ab8109091e 0x2ae453c87590e9e 0x10040d685f11146 0x15243d4450b897a))) (q (q (w 0x142c1e88ccb17da 0x7c453811b06b2 0x15243cd435980b2 0x2dc1e8808d0192) (w 0x245c0e08bd0811b 0x2454060808d00de 0x10d41ac80b71266 0xd442a285eb082e)) (q (w 0x140c0b5814b0236 0x306a046c059003e 0x5ac281808d0d62 0x2712046c059003e) (w 0x24b401780ff014e 0x3066858b85063a 0xc7445181791351 0x105c2e180c1079a)))) (q (q (q (w 0x172467c83670a82 0x100402c81d50b1a 0x1e0207fc08d0296 0x1d5c47a871b15fa) (w 0x228c2f887711352 0x3041e6831d01fe 0x33e42e185c906ce 0x2342a081d50b1a)) (q (w 0x16408d8401082e 0x22ac3f7408d8296 0x23631f808c8183 0xdaa07fc9e306e1) (w 0xd245c785d10536 0x2ff400f414b83e6 0x1d1a0bcc08d00b2 0x152c3de435984c2))) (q (q (w 0x52c3a343718f7e 0x3d400f854510c2 0x16400f854509f6 0x1fca0a5c179011a) (w 0x152c3f843cd811a 0x52c1e6c3cd07a3 0x212a0a5c059003e 0x1d62109c21305ea)) (q (w 0x1fca200c5f1106e 0x1d7c3e343d187a2 0x52c2f887590d76 0x1f0a281c0590236) (w 0x140c3d986b10bae 0x46c0a5817909f6 0x40c5ac450380b2 0xdc43af88328a43))))) (q (q (q (q (w 0x17c43ac86bb0a06 0x46c0a5808d003e 0x328c5a8408d80b2 0xf340bc808d00b2) (w 0xaca08dc059003e 0x7c2a2811b016e 0x5e404681d500b2 0x61408782e680b3)) (q (w 0x424173813c811b 0x20e409e4109880e 0x1bba08dc1130076 0x52e66482b10392) (w 0x1b7c5d084790875 0x44c21e41798db2 0x5e636f817908f2 0x103c47342b387da))) (q (q (w 0x28ec0a140e581ca 0xdc60878bae85cf 0x13aa1e6c3210dc5 0x268c1ad450397b2) (w 0x1506653852386ae 0x153e03980f702f5 0x16362b983730a35 0x10d4401855917a5)) (q (w 0x2a9c07145d780b2 0x1c7c5e4469983e6 0x2324087813d0cfa 0x1c22358c487095e) (w 0xe562ac839500aa 0x81c623823303bd 0x1b2c64587d88dc7 0x9940cb813d0cf6)))) (q (q (q (w 0x185c16983210dc6 0xe542e485d109f6 0x10d42ac86990206 0x20b2386c1f30bce) (w 0x1c343fa470f9746 0x232358c5d70d62 0x822386c2ab0b7a 0x94c10e47319716)) (q (w 0x17445c782e50e8f 0x1a6410383950456 0x1c323b8c1f30ab2 0x70c3b887e5097e) (w 0x10d435882f30562 0x1c360c287e48d63 0xc8425e83471251 0x17440d682d3110a))) (q (q (w 0x1a640818395027a 0x7cc2f384350ab2 0x1ab433d870d10ca 0x1b8a356c6b10d52) (w 0x1e9c1ad8b1104ca 0x296c33d82fd0d96 0x6540ef8771027a 0xb4c190896912ca)) (q (w 0x40c2e485d109f6 0x156431780e3072a 0x175c35688190fbe 0x1edc0f985e7086a) (w 0x179c5e340e38f8e 0x2ecc33a45d783e6 0xccc2678185011a 0x18ec3f28633105a)))))))))) (q (q (q (q (w 0x18f43fa408d81c6 0xd5a046c08d01c7 0x19ee0d086831912 0x19ea341c26d194d) (w 0x128a33dc2fd16fe 0x232356c4fb03ae 0x21344c746b18802 0x1874190857b0a7a)) (q (w 0x12f449485b5068e 0x1b2e43288410bce 0x1ac43ef819706e1 0xf843984371811a) (w 0x213415687090386 0x1ac60f982890ba2 0x142428383af098d 0x16ec152892b11ee))) (q (q (w 0x26c42eb42a58b6e 0x131e2f385d10d62 0xa921acc35918ad 0xa9615882ad051a) (w 0x133c2bd8c650881 0x43c31987e7180e 0x17c43a6884110ca 0xdc40f9808d0802)) (q (w 0x52e67a814a86e3 0x142617b82ff0d39 0x1a0e1ab868306b9 0x2341b885451981) (w 0xbe4180869c86e3 0x1b8e0cb813c8d63 0x1f62386c2f31805 0xa94672437186e2)))) (q (q (w 0x194410f8d13102e 0x10fc190834506fe 0xbcc2de885b06ca 0x8140e182b1055a) (w 0x62c02d8635166e 0xd4421a813d027e 0x1c943ac86610cfa 0x1d3443288410e9e)) (w 0x179c28f810f0bda 0x155c3db864303e6 0x2a58a8a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(15,66527433515093),(24,128106796458149),(39,13825794191),(40,126457663250575),(43,126457663250599),(44,712789),(61,544759511306622050728527675525),(62,8855428046815147303060),(70,571982705420079023511625211924),(84,1085494518152093846),(89,100067639189659),(94,1842018978516606982),(96,126459139006569),(98,1823973793681547270),(105,1842034374364053553),(109,13208337187768711176199),(113,1581176),(114,118761551274131),(122,127558718603437),(127,1080990369707925609),(132,3468379716618840866835),(140,12148129940),(141,28412966638541544381030407),(142,34156213156237184156049425),(156,84627943612266493228793864),(157,74357830281905344559308966),(165,1000348642757232654570198564870),(168,65287897906426778783719557),(173,1085495065290506376),(177,9224371956933029240979),(178,619037123143232545580559597714),(179,11363577191111095369757),(181,1974398),(187,9187550532977523703905),(188,67299104123263996139504997664673071129),(190,124826276857169123925016614),(194,1261055728781828116),(201,1581182),(215,11806425167262682431505),(236,14832804046),(253,1035927981732978822),(265,762601289743627086167898472454),(267,2361457992901016780828),(279,99517749108884),(283,8744747577974843482260),(292,1396146124410445839),(294,111225344864159682556985361),(295,128452426897000134244352014),(296,38387564236874176417710124),(301,1121500773102297238),(303,7047444454062500708488),(305,131957436235919),(307,175926222905361),(309,1697926884345962549),(314,1008923427472842905),(320,4685968444562810036279),(323,8855301951524280041616),(329,9371770247692332228734),(336,515045322516465967765447049350),(338,4726373424286412169918007539343380),(345,551314261200904970264806009696624723984409),(360,104465886920854),(364,1107989974220185750),(367,1396149423549374502),(371,4464580457792821952520),(375,136904768676053),(376,14093884491596093382721),(386,2250764014361342476316),(387,125907034923189),(388,99517480542356),(390,12685000861),(392,7822243731756700311687),(393,1044961021859954869),(396,841828244254526122352854663188),(417,1720563082667417655),(418,106115691372716),(419,1720444882952806462),(420,140200551833772),(421,1031423832416747653),(426,8782530966036362604872121761021958),(428,9372026980363983642807),(431,8560329707621518287023),(437,9408884439714182414508),(440,4685712042733619213788172232368148),(451,129757607592124),(453,8191327264457945718919),(454,74357498236005668105797767),(458,9187519004480456024215),(460,1932097572764819485),(461,224306412503116),(474,126941195970631135958433804),(478,121510263562405),(481,123707206115481),(486,1107986123713929267),(488,131956831363177),(490,886471457437845056170932953120),(491,788221205261983880),(503,106389641590200916993515552),(508,4132476041012858945552),(512,544983388029919252),(516,15052948535398095282194),(522,628947897750361596845895303334),(525,1581168),(526,544988887064780855),(537,1013428677709955220),(545,15237582613718174720022),(550,14966907031),(552,999917878962077846),(555,1540284404713701401),(566,7647042894575060158912222108041271),(573,15237452008780970213426),(576,126035018123768025208995866),(577,1144037465621504206),(586,108203546882508916916019270),(588,762641190346958535041931976724),(592,123709756727450),(593,8560320698775009263749),(604,1585320401255964704),(605,1783478785128718412),(611,51180430164039933708964067857729495060),(612,188022595969049),(622,2271852729299684337512623165022254),(636,224307217989731),(641,7748752081750438496607742378762272),(644,1819489987679600669),(645,314473343563590142557753122836),(646,13134550210374026240036),(656,11437661439067005837365),(657,122113314206227216940310560),(663,7261652348774667755357265938145318),(664,999917329071923353),(665,619042261483807790925434208406),(666,79172421296209),(670,1071984270166769830),(672,1000352270494138369670272876576),(679,66498779238544706290983045),(687,2039904),(696,132506520928429),(703,108203030288100962167349295),(710,1031448573777649828),(720,1116976278525190177),(735,1878068121400131634),(736,99516809453721),(747,8560329705974331269254),(763,1044962122512629941),(771,140204578291884),(772,9076816018191838306482),(773,66497856775238581711151237),(774,1265547233580154912),(776,8781695141205171814550),(804,10268852361),(805,3449113),(806,216055242866692),(807,1445673074249875476),(808,139652338819167),(809,213858904293420),(810,222652312633348),(811,224851335888900),(812,9224412492627606724791),(813,75566719190011379015188652),(814,1585336894333091872),(815,3449175),(816,3547445),(817,10330415389651463372805),(818,81073589989720068),(820,3252489),(821,3763397025106856566790),(822,3350799),(823,3547409),(825,12987079838376621506589),(828,968391031027835033),(829,435612610616322763330503279049835930656788),(830,3547417),(831,3318043),(832,3350811),(833,122113314269304000203948064),(834,3547423),(836,3219749),(837,3252517),(839,3252519),(840,1062190940680720776838831611925),(841,3350823),(842,216057927548972),(843,213861052039244),(844,1121523315171057814),(845,216060075294796),(846,222105241501740),(847,224854020571180),(848,314465182133603519358027694100),(853,124807321936022),(854,1044962122512638085),(855,2140029502323630850052),(856,1819487788119474205),(857,1585320400987488321),(858,3137847),(861,3547447),(862,1720444884026662967),(864,1040435979809554582),(869,1022608598670481767612419940439),(870,3547457),(871,3252551),(873,3689754181594427990020),(874,3318085),(876,3318087),(877,3318097),(878,1040435980078080166),(879,222657145061452),(880,27204004159657838140555282),(881,1261061223655587860),(882,3318109),(883,1387163114612752404),(884,4464580475937112850464),(885,4686017987456105054240),(886,131404324577447),(887,762589200042650530362150666244),(889,1396163717603188786),(890,8560329705973257527462),(891,983104),(892,1121531562716471449),(893,3514709),(894,136904768675993),(895,106115691372725),(896,4686022481711024578585),(897,8560320698774942154901),(898,19647258394216945212899348),(900,1044962122311188663),(901,7969817686545802666135),(902,9224398978529316864061),(903,7748727296357748973130680961056790),(904,115767265224433358701256726),(908,279807698323500492044639010848),(909,3514721),(910,1396185709312139317),(912,4464580473187998277652),(914,3416421),(915,3383655),(916,3449191),(917,3481959),(922,8377088290750082539626954920484946),(924,1148518522240204950),(928,34156213174254881670037540),(929,3481969),(930,4464580475937247166496),(931,105015844151468),(932,572023677492043805),(933,36573843258872980180303901),(936,3449209),(937,1013428677710069908),(941,4686017987456105152544),(942,139650191073343),(943,1396163717603188789),(944,972895731307806868),(945,36574175475913290428973073),(961,7121298999746992775313),(963,702645111263600673),(1038,1044962114592628775),(1047,2398324456702160904214),(1048,12618036870511105556559),(1050,103366241001605),(1053,16710893632),(1054,11363577188362316300313),(1055,9408879927867479834831),(1056,3383639),(1057,3383607),(1058,62870046267194771252543621),(1059,382841706145816601),(1060,1747451633954234372),(1062,1071984270166614182),(1063,115461123627295157731049566),(1064,14093884496544566927422),(1065,72544293892951421138469045),(1066,1396183508611162134),(1067,115463853326531619990200342),(1068,12655038443398636167190),(1069,1540282755446104086),(1070,1396149973036736534),(1071,1396163717401862197),(1073,99516071190662),(1074,3383679),(1075,1720444884831887425),(1076,2039872),(1077,119307280253012),(1078,119305065365528),(1079,25703686248),(1080,3137657),(1081,8302025742199402438809),(1082,1044941228905644168),(1083,38385793119740276307787796),(1084,13134568226422339821604),(1085,1396151622304178214),(1086,38387896273767753061204000),(1087,314473646385412920766806753312),(1088,119307280056404),(1089,119307280056406),(1090,8456699968),(1091,85772108210197),(1093,3416405),(1094,16711999704),(1095,2629753),(1096,544988887400448032),(1097,29319587432472643843104788),(1098,1720444884026376243),(1099,1860056472475123774),(1100,14130642861308592652320),(1101,115465033918161135642271766),(1103,544965795038658580),(1104,1085497268072390820),(1106,14093884496543291547703),(1108,544971293200875552),(1110,38386973832963681350451225),(1111,38387453479834795660148768),(1112,127005875388566),(1113,103366241140884),(1114,6715317451105015078933),(1115,12953534641),(1116,127006345191602),(1117,1387138925356941332),(1118,2039934),(1119,117108257234996),(1120,84122639433780),(1121,3137905),(1122,136904768684215),(1123,9150274193224595308596),(1124,864776896871931929),(1125,9371635122109512581172),(1126,3320765255823988736044),(1127,118209782366343),(1128,12147990675),(1129,117110606307475),(1130,117110136283270),(1131,1107986125593690175),(1132,3088693),(1133,990910129817165977),(1134,1148522370866495638),(1136,104465886814343),(1137,1107989974219931795),(1138,14093884491596093440062),(1139,972894631594533012),(1140,103366375415956),(1141,105015844151461),(1142,3416373),(1143,119307280253014),(1144,1071984270166769847),(1145,99517748977812),(1147,14093884496544566591535),(1148,609136625549358419929361334407),(1149,4464580475937112907805),(1150,117110270763141),(1151,4464580475937247068192),(1152,63477857651019558896096098025445244964),(1153,1720444882952871998),(1154,116010759012502),(1155,999920078253867162),(1156,1148518522441482390),(1157,1531270607113969684),(1158,19647295310230786880356356),(1159,1387176308752285716),(1160,115465033918152339079282710),(1161,968374537145335958),(1162,100617461932180),(1163,100615582834820),(1164,9371635123209427206198),(1165,38385793119740276106379296),(1166,9076622340864584360083),(1167,7822122132367738052740),(1168,7969714102104837128325),(1169,1441221706257014832),(1170,314473646016451012195346997273),(1171,13577312604388730724400),(1173,1720444882952634419),(1174,12685058222),(1175,11806425149670294937632),(1176,1387141674270367780),(1177,100617461858437),(1178,100617461989524),(1179,12618144956902162448454),(1180,1585336894332993568),(1181,11806488200064608370720),(1182,1044961022799618212),(1183,11363577184513824161817),(1184,213856219611140),(1185,99517748903997),(1186,886458763938104537795170590758),(1187,1396149973036736550),(1188,38387896215219308503482400),(1190,3514711),(1191,14093884496544566927454),(1192,12147990662),(1193,100617327853740),(1194,100617461932165),(1195,11437553318590417379366),(1196,1108009767845642418),(1197,12544222866021097578525),(1198,19647332235247982129446932),(1199,3137895),(1201,132506184319040),(1202,139650863194285),(1203,218254266122244),(1204,117657945956485),(1205,77077544414117043620905126),(1206,11363577191111229612061),(1207,1531305793096949828),(1208,103366375415972),(1209,74357239914028594649227462),(1210,3763342978061292347396),(1211,127006076666023),(1212,972895730301067411),(1213,217707194990636),(1214,15503515702),(1215,968374535333134468),(1216,217709342736460),(1217,1697890048424574996),(1219,1107994922022486151),(1220,12986944728738600034329),(1221,2039920),(1222,1144046262788087982),(1224,1396146124410372121),(1225,38387490413869084560539692),(1226,8781695141208258961583),(1227,972869339471618183),(1228,7969808689242353901701),(1229,1950091627557322772),(1230,9076870067985174544455),(1231,7748727289404285971798725258649687),(1232,1107986125593821207),(1234,85771571437601),(1235,9408884439714383716527),(1237,1148545463831945366),(1239,8855473099851636269140),(1241,9187437930889862357145),(1242,8560320698771720708229),(1243,1843312),(1244,124807187701924),(1245,124806717800596),(1246,125352446664809),(1247,1040432131183132807),(1248,1144019871287713966),(1249,1108016912255041711),(1250,1107986125795221654),(1251,9076694401208206639236),(1252,13208364209916567396390),(1253,1040435979809628310),(1254,76775866208404963610247316),(1255,23958855784),(1256,100616455241791),(1257,7748766888976957276835357435682910),(1258,111225861422538290866479152),(1259,1148518522441531542),(1260,13208413748962578186278),(1262,1121500773102297223),(1263,314470019275912684102266372134),(1264,9076870068535266418886),(1266,100616522317956),(1267,12214345791),(1268,103366241173637),(1269,15384967400829514850324),(1270,1787959290313760772),(1271,1720444883154198590),(1272,1837530776884428881),(1273,111225344864159682825683021),(1274,14094708658023879335961),(1275,4685909893919564873760),(1276,1396149973036507155),(1277,594282856124500891624589729940),(1278,12987079838376621940768),(1279,1261054627055607827),(1280,314466089898014508338383159316),(1281,1148540514956067020),(1282,13909236883231651323929),(1283,27808430076882417256439828),(1284,13208440776058035019846),(1285,14094708658021262041135),(1286,12987016787981436035104),(1287,210015244501051),(1288,1396149973036711961),(1289,13023973324872827199510),(1290,8412706206641659478157),(1291,9408965508355497582782),(1292,118209782145156),(1293,1720444884831576111),(1294,1720444882952527919),(1295,13208337187766832357414),(1296,1396146124343336982),(1297,13208337187768912715823),(1298,106115154485396),(1299,544953148775759880),(1300,4464580457792821968904),(1301,13134568226422474448964),(1302,106115154485412),(1303,1148538315932745878),(1304,230284051016056423103342886916),(1305,84122438541444),(1306,99516339626118),(1307,8456634432),(1308,881516070503235683983752314957),(1310,13208337187768912502791),(1311,990910129817288852),(1312,115465402853049207104331808),(1313,887312492832915590),(1314,968378385771700374),(1315,115465402853036562720612384),(1316,1720480069539807326),(1317,972895727079120967),(1318,1441187618108071968),(1319,1720444884026376251),(1320,4464580496830384095270),(1321,179776191578188),(1322,5172633490890096238072543470608551),(1323,8892375605650314944687),(1324,762659319474267695125717221380),(1326,959372835784401053),(1327,1860056473280430142),(1328,1720506457818873950),(1329,69827109249079),(1330,131947905556497),(1331,1026939476591943827),(1332,2941239),(1333,1616826354777866278),(1334,1824027674583752780),(1335,1783495277937418316),(1336,1121517267924459668),(1337,70126220933327874010955926),(1338,19647332235249081641074710),(1339,107598382910851810973065293),(1340,29319919527918515347783700),(1341,8523395679932774531204),(1342,572017632325673008),(1343,1144046262788169902),(1344,7261894951168312449307894763348000),(1345,15385134050510751096882),(1346,1396151622304153625),(1347,130307430326404),(1348,1468220762757849127),(1349,10551960984264655446030),(1350,11437445232199360462895),(1351,1585320400517718048),(1352,10330320810210796642311),(1353,1148538315999994054),(1354,12544240884268098854917),(1355,23690420328),(1356,4464580493531580956701),(1357,131407076188294),(1358,3088737),(1359,515044718053547161499015979150),(1360,12986944728738130567197),(1361,100616454529047),(1362,846776247694631065),(1363,1148554809680781462),(1364,136905708314840),(1365,15680241429891131244592),(1366,609136020865042665328319053961),(1367,13577600837514064396392),(1368,29319919527919614859411478),(1369,74356907723996135383269511),(1370,1540298698834763798),(1371,7969808679346279424133),(1373,7969961822626344386713),(1374,126458804101254),(1375,609136020532996765652402487430),(1376,9187514495383337353363),(1377,14093884491596093464641),(1378,36573843403010710727557149),(1379,1031424932129742981),(1380,4464580493531446640672),(1381,972865490711117959),(1382,62870636653085369849487496),(1383,1126025815689494701),(1385,8892375604550803300525),(1386,85768417288277),(1387,27649843304),(1388,123709488275589),(1389,9076770979996407218326),(1390,968391028141875336),(1391,7969961830873688367239),(1392,13134590746619634556964),(1393,4464580488031270838297),(1394,14093884496544365289527),(1395,3088695),(1396,554009278781251606),(1397,9224480049372071608498),(1398,1387141674270367764),(1399,990910679573217413),(1400,9408965508355497320620),(1401,4464580470437675474964),(1402,1261037034668236822),(1403,14295670941),(1404,11843246591219194896409),(1405,103670074941846170930438166),(1407,1585336895406874641),(1408,8191327264456335212694),(1409,3375225),(1411,12987016787981905371153),(1412,2302073),(1413,8523368657784919343254),(1414,8449599694789078581381),(1415,13577312602188096593959),(1416,1126029663510429853),(1417,3689641583355258773508),(1418,1950091627557437460),(1419,9076770979996205965462),(1420,1121518367436087446),(1421,38386973864503722820165657),(1422,1396149973036736537),(1423,720660063086346385),(1424,972894631594926228),(1425,7969880736940317376645),(1426,1585320401457348633),(1427,1396185707164639257),(1428,1950128461331210265),(1429,9076798002144061571207),(1430,1080994217999245484),(1431,1441205211435032624),(1432,1121518367436087431),(1433,1085495068914892964),(1434,9076770979996205637767),(1435,1107991623487594662),(1436,11363487112521276694548),(1437,12987016787982039588881),(1438,972894631594533017),(1439,118211795460249),(1440,8892375584755567239303),(1441,1130525566757953671),(1442,11806208975238779346969),(1443,544953148775776264),(1444,108210298305266000844955695),(1445,1441221704109490201),(1446,968373436022988947),(1447,544971293066657824),(1448,127008962543797),(1449,15237433991081979469849),(1450,11806488200064943972400),(1451,11437553318590417354774),(1452,11437553318590417379350),(1453,9076798003793396162695),(1454,2398360480549229871108),(1456,1121522216464998581),(1457,38387453493361538668937248),(1458,11806353092076257116189),(1459,250091091644622525645818544165),(1460,9076798003793396162710),(1461,1107986124788383891),(1462,1044962119425228936),(1463,7932955736241568268438),(1464,38387859353240412939878429),(1465,1013428677710069956),(1466,11437373172956055117849),(1467,959366238378950809),(1468,972885831676248197),(1469,7969961814377993674887),(1470,1144037465621381325),(1472,137454792704093),(1474,125906363785364),(1475,15237433991081509568534),(1476,86321931657350),(1477,1144046262788145329),(1478,18777313064477542043534285155434807300),(1479,1040435979809603750),(1480,9408911461862038323398),(1482,38386715538020300621275180),(1483,886453928013460644046087569414),(1484,127008962560183),(1486,8302034750497363517593),(1487,14094442976435948740702),(1490,572023678968537113),(1491,4464580457792821968916),(1494,1044934630493560965),(1495,544953148775776276),(1496,1441187619047702557),(1498,65289927183388373549236359),(1499,137454792966205),(1500,7464798319493799970670217594937361),(1501,11474446838077608960055),(1502,255033179546521786635035754500),(1503,631423777755100336306609701014),(1504,9187523500931043066009),(1505,9372053975570247237780),(1506,720660063086346375),(1508,1585320401323089945),(1509,1585320401457250329),(1510,13245334264205454065726),(1511,11363649242107861958661),(1514,1441221704109490208),(1517,1819489987813892140),(1518,123709488275604),(1519,707149264204234897),(1520,13245334269153927553118),(1521,65289115526652428863848584),(1522,13208413748962577801223),(1523,1837521980522930254),(1524,995401077208121372),(1525,9224480048822248685746),(1527,10330568524683177787400),(1528,1148542163887775922),(1529,1324087980348203017),(1530,1044935729871003783),(1531,118207768879236),(1532,107598567378292548068548676),(1533,74357719601440902302277839),(1534,131956697145449),(1535,999917878961823879),(1536,14093884491596093440065),(1538,1720444884026613847),(1540,115457101791187840623108118),(1542,11363577188362718978073),(1543,1261055728781828104),(1544,1585320401457225760),(1546,76775202125622708045914244),(1547,210469454010749894714980565017),(1548,3763342978061292322820),(1550,191870819483724),(1551,28110846098320300186370076),(1552,8458012418423302845925057982775302),(1553,75566055071195379098886291),(1554,27203967239144242988359686),(1555,1724914395572043808),(1556,572010483352567861),(1557,138000991617174),(1558,38387564200851427920691238),(1559,972865490711134353),(1560,6678405983748827086872),(1561,2140065532221906542598),(1563,136904567357623),(1565,14093884489946423287870),(1566,972865490711134343),(1567,7969817686545534173316),(1568,7969817686545802666130),(1569,2361457992901016723484),(1570,999917878961954963),(1571,127555161342085),(1572,314470926228473254314601037868),(1573,9076843046387410722951),(1574,1044962122311327879),(1575,140200014872726),(1577,9076870067985174806711),(1578,9076870068535266394151),(1579,130857387729079),(1580,117661570228361),(1581,9076870068535266394247),(1582,3763541157889266212870),(1583,917600),(1584,9076766458802244731033),(1585,10330559516384411435016),(1587,103367843486942513972305945),(1588,56829324605287432133439569433671221335),(1589,103374594950219900188172295),(1590,5903665252851260653701),(1591,12617996332616565317651),(1592,7896134314484615553175),(1594,7969961814378463568008),(1595,8412674680344354005173),(1596,4686017987456105054233),(1597,13909417040410885677094),(1599,1441221704109391897),(1601,1107989974220185766),(1602,968378385771577497),(1603,1842007985816510510),(1605,11806353092076257017881),(1606,1121523864993980569),(1607,38387453493357689371549721),(1608,279801652587471656092023791662),(1609,1720444884026638401),(1610,34156176249234388490338350),(1611,7969714099905612619911),(1612,846776247694598291),(1613,1720444884026400827),(1616,11806425149670295044141),(1618,1441256888481579040),(1620,7748766872050630666602952947974206),(1621,13208422760010325221414),(1623,33551012273072582468943916),(1625,15238406774100727439415),(1627,13208337187768711503919),(1628,7969952790685863182469),(1629,102770058298488782395449373),(1630,14647097629632178044934),(1631,1540284404713799702),(1633,15089828495700107870212),(1634,125357278396512),(1636,11363649248705133256724),(1637,100617461932185),(1639,74357498236005667501957255),(1641,9076667379610442629270),(1643,12953559092),(1644,14093884491595489198127),(1646,9408695262138332397718),(1647,14831845404),(1648,217707664891948),(1649,139650929770592),(1651,100063075106870),(1652,1085497268072390852),(1657,10268778512),(1658,1819489987679658030),(1659,8264952076524132671509),(1661,13134550211474074664996),(1664,100617327526020),(1665,1013398437112578076),(1668,16174760113),(1669,125906699346101),(1670,123707138244660),(1674,1126025815689371805),(1677,127005875159187),(1678,1843264),(1680,1085494517078352022),(1681,127005875413142),(1682,4464621008333423632416),(1683,123707272462390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711094,get4 s2711094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c26389a1027d 0x1d64106867d0cc2 0x17c43208635166e 0x2c0a156c1f30bce) (w 0xab43dd87c30d96 0x18d432181f3086a 0x2360468371054a 0x1504341821119e9)) (q (w 0x23604687c68423 0xa9643384cf1569 0xaaa046c08d0f11 0x17445c742ad851a) (w 0xdfc2bd83210a86 0x10f4220889b068e 0xdc62f3884110ca 0xd1c2bd899d0875))) (q (q (w 0x10043da443f8c46 0x2bb41a987d88803 0x19f43308b75027a 0x4542f887590d76) (w 0x30621a9c08d0802 0xb743354401880e 0x2bb41218c6b044e 0x21045ba82c717de)) (q (w 0x1d3435d867d0cc2 0xa2c44f85f10eb2 0x207444d44c7822a 0x2322a0cc67170e) (w 0x18d43e1468394c6 0x147c1a984c70d06 0xcec2004353811a 0x21045a98b87087a)))) (q (q (q (w 0x8841ae4401822a 0x1d7a263c2fb0562 0x2340c286751086 0x210443285408d07) (w 0x1f622a0c4bd022a 0x45437146838d06 0x1002365c6431032 0x15540228821179e)) (q (w 0x21042a08b8718ce 0x1b2c33b867511da 0x45428f8819097a 0x18f444286430516) (w 0x2341a9868306a2 0x9b443b408d8f6e 0x9ac2f8435385f6 0x21941a3846c84d7))) (q (q (w 0x1102200c4bd0e9a 0x48609082c7008a 0x31a2046c08d0f11 0x17242e685f914c2) (w 0x17e442088651492 0x1fd45d287d888db 0x17e61b983a28a83 0x1c02159c2b30421)) (q (w 0xaca33bc4050bf6 0x1d3442087590d9a 0x1c6c25e81ad1822 0x1c6c27384eb0eae) (w 0xace0d684bd0eae 0x16aa341c1ad0e89 0x133c1b843ab8756 0x1b8e0f9810f0d97))))) (q (q (q (q (w 0x12f40f9810f06e1 0x190c37187cc8e03 0x1b8e2f8874d0a82 0x1d3406387010f39) (w 0xd8411b47318be2 0x11b44cf8b11068a 0x12f4432884103e6 0x1d3405b84af062e)) (q (w 0x8de39887c70be2 0x1b8c11b87010f91 0x23402c85f10e9a 0x1d3211bc7f50a82) (w 0x7cc08785f106e2 0x8dc3e087b3099e 0x1aec5ac87d8846f 0x11b608a85f10eb2))) (q (q (w 0x1db435c894d0549 0x454371cb590d76 0x8dc3db846d0fca 0x1aec3b6870e88db) (w 0x45430c8b7510b2 0x190c40c833d097a 0x11b611b846d04d6 0x8dc2368a630f81)) (q (w 0x2104152883a846f 0x25f429e446d90ca 0x110444d837f0af6 0x21042ac846d097a) (w 0x3052236c10f10ca 0x16c5c78b6d12d2 0xe540a085d109f6 0x1f640f98699035a)))) (q (q (q (w 0x18f42ac8619086a 0x1f1c34c8103046e 0x10d423686750abe 0x1db41a1446d846e) (w 0x18f437187de8e03 0x18ec11b846d022a 0x1ad448846e3846e 0x12f41968b5915f6)) (q (w 0x8dc371811510d2 0x1d1211bc7b708da 0x1fda236c1950642 0x1b8e31986b5846e) (w 0x9bc1338cf5169d 0x1d6436686550cca 0x1b8c3f6470f8be2 0x1aec1458a848dc7))) (q (q (w 0xec38747318eb2 0x3172387cc0f08ae 0x30440a0803b07da 0x43c264845709d6) (w 0x147c21a81970ca2 0x19f4420871b1056 0x17c43ac874d0eae 0x1dc63718237105a)) (q (w 0x21043ac867d0e1d 0x1e7c46485f10e9a 0x1eb405d80cb0c6a 0x32fa387c0c70f5e) (w 0x17c43a68841021e 0x10d423988e707fe 0x1dc438780b709be 0x11ce3fa808d0dc6)))))) (q (q (q (q (q (w 0x13ac608803b1719 0x115c2648bc90282 0x1c6c0878197097e 0x1d343ab867d1082) (w 0x200c40085f10eb2 0x234065805908e6 0xf1c51844738dc6 0x5042758c110076)) (q (w 0x65c22b84c91792 0x18c421a8651021e 0x11cc371808d0196 0x1d3442087590cfa) (w 0x2362f887570e36 0x8dc04686311059 0x18bc35a408d88e6 0x8de3db808d811a))) (q (q (w 0x3664a0867101b1 0x31ba11bc2370f11 0xa9448c4473880e 0xaac14488b10206) (w 0x1d34330884110ca 0x19c615f85f10eb2 0xc840ab818b12b9 0x22c416880670512)) (q (w 0x1ad60f98917001a 0x20643d382fd0ce1 0x1e8417e86b48ce3 0x3c4076867108d2) (w 0x19c611b80b701c2 0x1d32152c1030549 0x310235ac1030d96 0x1b2c36146e3836a)))) (q (q (q (w 0x63c3a28357105a 0x40c19085d70a8a 0x7cc16b8b8f1566 0x346a2ebc5e7086a) (w 0x1b8c3d046cb8246 0x1644408753081e 0x8da371c671046e 0x1d4c2e785d30bae)) (q (w 0x220433886e305fa 0x175e3f6823700b2 0x17341ac870d0555 0xb5c1688b730512) (w 0x129c2f381f3120a 0x198407880b708d2 0x1f922e6c5f10eb2 0x245c2e686718c86))) (q (q (w 0x173611b85d701e2 0x1b8e23485e71565 0x174c3718b790019 0x11a42198753081e) (w 0x190c26787e68dc7 0x245c0de8b228e1b 0x21043a685f10fca 0x1b8c081870d087a)) (q (w 0x17343a9843307fe 0x17362eb823708d2 0x174419084cf087d 0x10fe2f382d705a2) (w 0x175e07080f10019 0x219442081f3087d 0xdc221fc5f10e9a 0x10fc08184cf03e6))))) (q (q (q (q (w 0x206440d85f10e9a 0xa1a1b8c7b70b9a 0xbf4576428792ca 0x17363a4879c887f) (w 0x210443286e38686 0x1f5a386c5f10e9a 0x198438687b1087e 0x2c5221fc5f10eb2)) (q (w 0x1c1c380470d8516 0x1f5a380c2fd0e1a 0x1b8e3ae86e310be 0x20b43ea87010f5d) (w 0x1c0605b80ed087e 0x5542078b791465 0xdc438087530866 0x1f9a380c23708d2))) (q (q (w 0x30f40de87c50e3a 0x17c43ac86bb001a 0x384380846906e2 0x1c04338823701e2) (w 0x1f141a187e68e0f 0x219442081bd0687 0x1c3e23481528e1b 0x6f43868b030fc9)) (q (w 0x8dc38087070e1e 0x110c581470186e2 0x1eca383c4cf023e 0x1c043e187c114c6) (w 0xa2c417470186e2 0x3b421f87d50f5e 0x4ca21fc103016e 0x10fc3a9840f086a)))) (q (q (q (w 0xe8a099c23708d2 0x1b8a386c3b707b6 0x10f425984f3036a 0x1d3435d884110ca) (w 0x10f2371c5f10eb2 0x1d7c35c84cf129a 0x1c34371882d0faa 0x4cc02a80530a86)) (q (w 0x17141ff85cf081a 0xdc421f87530866 0x40c11b8469094e 0x190c1a140538e02) (w 0x17c43a6884110ca 0x14e1b880530ce2 0x1f043d987071a19 0x14e1b880530f86))) (q (q (w 0x206440d826b0f99 0x14e1b880530f76 0xa9405441338c7e 0x17c43a6884110ca) (w 0x1952054c963086a 0x1f32135c0bf01a2 0x1d6435d80a90e3a 0x4cc40d88190be2)) (q (w 0x18fc3dd40a980a6 0x2232029c0530152 0x14e11b805308d6 0x32054c0590fd1) (w 0x14c05442a580da 0x9ae13586b080a7 0x32ca068c0d1179d 0xbf43ce43439086))))))) (q (q (q (q (q (q (w 0x15cc1d143718f8a 0x3cc63b8432887f 0x150e253846910e6 0x14e2338c0a701f9) (w 0xebc1b746b187b6 0x1ae624984ec875f 0xe6c1fc805f0cad 0x31c0a181090236)) (q (w 0x12f42758c110ce6 0x216438889108213 0x1ec208dc33d023e 0x16d439a411f8322) (w 0x7e45c743f9929e 0x1cd421b889a8dc7 0x1c9c420857d1412 0x172c50a443790ca))) (q (q (w 0x6cc4fd817b1622 0x172e18b84af01da 0xd741ab826d17b5 0x1c361f886b88e03) (w 0x126a387c4c9183d 0x172c3d84711983a 0x11cc661471d8c6a 0x1cd442d81208e6b)) (q (w 0x11cc3ac86bb0cae 0x140a090c74d1082 0x1c6c3a688651082 0x12f42f884738eae) (w 0x10f40218c5c8a07 0x64c3ec443b8876 0x12d424584e68e6b 0x1d7e1ff8b0c896b)))) (q (q (q (w 0x5b60b7816d0e41 0x13ac273848b13e1 0x344090819102df 0x1c7441187c30516) (w 0x1d643308635146e 0xd442fa87570e36 0x46c26f82750c82 0x1c7619f86228243)) (q (w 0x18741b7859f0a09 0x16f42da85b901a2 0x19cc34b86d10876 0x10dc3d08c1109d6) (w 0x11cc3f987c70fde 0x1d3c39287590cc2 0x1c6c3a688651082 0x1e72068c5f50eae))) (q (q (w 0x6443d0436f8322 0x64c2e5805901a2 0x9d43db81210c82 0xd0c3ec40d189be) (w 0x4862fa874d01a2 0x2f543758a1d0a11 0x27bc50e84dc886f 0x10ee50783331246)) (q (w 0x11cc2758c110fb2 0x1d5c38d87590d9a 0x21940b5859d01a2 0x1f620b5c5f50e9a) (w 0x3440b584dd833a 0x1424194892e82d7 0x3242282c6df0e02 0x8fc19287f307da))))) (q (q (q (q (w 0x1b3417e874b06ae 0x1fda2cfc5f50eb2 0x10dc10c89170e72 0x1b7c08c88fd052a) (w 0x1d6436687c70f6e 0x1fcc1f6874d10ca 0x3443ec84b50b3e 0x13ac0b581211822)) (q (w 0x23042fa87570e36 0x1f6460884b50b3e 0x5ac3ab871b09d6 0x48602c85f501a2) (w 0x1e8221bc91702a9 0x40c25ac77317be 0x10163888405087a 0xfd420280ed0f41))) (q (q (w 0x21041fac7f307da 0x139c60884eb0e9a 0x4842fa87570e36 0x1372090c16b00b2) (w 0x1f62068c12101a2 0x46c39a41218c82 0x5ae2fa874d0686 0x10f21a1c4af0f41)) (q (w 0x53c08189170ebe 0x8140e88344880b 0x38400681f111c2 0x6e4141840501e2) (w 0x1f64532877300de 0x329447044058242 0x384460800d05fa 0x9b434f40e181e2)))) (q (q (q (w 0xc9431887f302de 0xd5c3a487f7065e 0x2e143db874b05fa 0x1d64366805901c2) (w 0x121c0b587c7080a 0x1d5c38d84eb09ce 0x17d43a6884101a2 0x1fdc239843a81c3)) (q (w 0x1d64366859d0c62 0x3044275874d10ca 0xfd4078c7570e36 0x121c3e3840501c2) (w 0x16427584e71822 0x1d5c38d874d1082 0x3460b580d10bea 0x1f1c3b98073122d))) (q (q (w 0x3b418b84b502f6 0x6441a1819b0f42 0x3440ce818b0fb2 0x1412068c4bf02d6) (w 0x122c51840e18e1a 0x139c6088441078e 0xfcc35c416b89d6 0x199c030816b0976)) (q (w 0x4405c89670c9a 0x5ae06887888173 0x132422b8381183d 0x17cc3a6884115c6) (w 0x1c6c27584e71822 0x5ac02c85f30eae 0xd0e43283f882f7 0x5ec3db43c795ae)))))) (q (q (q (q (q (w 0xfd631a87e087e7 0x1d344208ae30e1d 0x209c23983f98be6 0x13ac2738c1107ea) (w 0x1ef42f987570e36 0x8dc0b5805907e6 0x101c00243f381a2 0x1104008803b0172)) (q (w 0x43c0a0813d087a 0x1d3442087570e36 0x162fa87590cfa 0x2e60b5817b00b2) (w 0x18c441283ed07f1 0x139c2758c1100b2 0x5ac2fa87570e36 0x34411b80b90f7a))) (q (q (w 0x30141988588821f 0x42439d8c1f13de 0x209c28182b302f2 0x304405c87bd021e) (w 0x219438d84eb09ce 0x1d343ab867d1082 0x1641f985f50eb2 0x12fc068823702d6)) (q (w 0x2e415180048173 0x65c25f816b00b2 0x46c3e3400582d6 0x18d432886350fee) (w 0x1205cc7d9086a 0x107405c40d187a2 0xedc28a40b98f8e 0x2ff400241098772)))) (q (q (q (w 0xa5c42985d4821f 0x17fc2ef836b0616 0x5e6063867a82d7 0x12f40ce80f10be1) (w 0x3c609086310fee 0x3420bdc0b70309 0xd0436e40d181e2 0x3c4087418590ea)) (q (w 0x23841a48358821f 0xe4402a8d23046e 0x2e6427d83e101ea 0x3c4068810f18ae) (w 0x10d400285450172 0x2e61968744800b 0x1fb2068c8cb0f31 0x43e31f80f1800a))) (q (q (w 0x46a159cd1d01e1 0x31c5d3411b899e 0xd6617e8bb08683 0x21cc14985c51785) (w 0x34625387c301a2 0xa4e07886330fed 0x1d3443282f10fe5 0xacc08782930bda)) (q (w 0x44c1c1844086d7 0xf4431f87ec8227 0x1f8a1b5c00506d6 0x1cc42fa43838c86) (w 0x84e1468212876f 0x1fc21f9c2f30eb5 0xa244a1436b86d6 0x1d6435d86f311f6))))) (q (q (q (q (w 0x18cc09943f58bde 0x3c41b580050bd6 0x4ce31980f0800b 0x17d21fcca5f0e99) (w 0xfd43eb4405940a 0xf0c09980d10f62 0x3c402c878901e6 0x34615980050546)) (q (w 0x1f1a099c2b30e0e 0x174c1ba800d1566 0x150c53384330b8a 0xf0e253846910e6) (w 0x7cc69186b50bd9 0xdac1e183f58f0a 0x4cc068800501e2 0xf0c07983f48787))) (q (q (w 0x141b580d10266 0x1cf4136858881a3 0x1a343498b550d2a 0x91c15b81e905e6) (w 0x133402282890522 0x101416482c51812 0x454149832d0886 0x1b34002836b0a3e)) (q (w 0x1d3443287590d76 0x4ce06882b30bea 0x1f5a149c5e71905 0xc2c4bb82930c66) (w 0xa4e179846d0636 0xa4c31988e90fad 0x3c41b58133174a 0x5ec06882b3000a)))) (q (q (q (w 0x3442fa87590cfa 0x43c5fe40d18566 0x28406c40d181a2 0x17e40fa838c8143) (w 0x1714207840d001a 0x1ab427d87530866 0x36623480f30aaa 0x1fda087c2570411)) (q (w 0x1e243ec816b174a 0x2d44321851701b2 0x18fc07a800503aa 0x34427d80f10aaa) (w 0x2bec55a400586d6 0x34625e8115124a 0x30a206cc9031201 0xcd431040f185fa))) (q (q (w 0x15c16841338bfa 0xc84259862282d7 0x2ab20bdc2d11602 0x162c4f042938826) (w 0xdae1c984588567 0x13a21c6c0cf0279 0x260c2f943c38986 0x261c1c843f585fa)) (q (w 0x14fc16b858b0892 0x273c51544058a76 0x107602c87ea880f 0x10ce3ed80050fb9) (w 0xe6c082810b0cad 0x16f41478c208877 0x110600287e8887b 0x143fa445780b2)))))))) (q (q (q (q (q (q (q (w 0x11ce31d87f488db 0x12d662380710419 0x251a25dc33f11ed 0x160431144bf95ce) (w 0xe245c844c38982 0x4409e44c98b1e 0x17fc32340118282 0xec29644cd8c2e)) (q (w 0x133e5f281410072 0x22a42f88ae71441 0xa4401c86ae89bb 0xb1416480110282) (w 0x1aec4fc867d09ba 0x282a148c5f10eb2 0x1643e442c990e2 0x7c3ee44dd8f96))) (q (q (w 0x1cdc2b5401f8866 0xfc44f944338d3e 0x1b0413086108a07 0x4c22a1c21903ee) (w 0x15645b6456b814e 0x82c5fa82a48b13 0x1fea152c6cb03e6 0x29122cfc059000a)) (q (w 0x136c50145b98dfe 0x19ee2b688a08b97 0x4ac2988abd08a9 0x1a5e22f840b0bd2) (w 0x2efa35acb2106f9 0x1ae62f083e307d2 0xe4a368c0c31979 0x43414846dd87b2)))) (q (q (q (w 0x1a5435282708de7 0xcd619a8a4e8dff 0x1c062958a890a51 0x23b43928879179d) (w 0xe409f47078392 0x1cc659487588e1f 0x118422747358bde 0x9b437947378bb6)) (q (w 0x1cee43788e48de7 0x14fc29c825d0b35 0x1cf6367870084bb 0x23b40b380d51215) (w 0x32dc54041679116 0xc4217475389ee 0x1ad44d940319642 0xe24159442f88d6))) (q (q (w 0x27c1ee80948567 0x11ae2b7851487bb 0x334a2b7c6611261 0xe244b946b592a6) (w 0xc8442e475f8bca 0x1e1627d86f48ee3 0x2be05380af02e9 0x1ec23c9c4d316d1)) (q (w 0xac23ccc2fd167a 0x323cdc2230442 0x17d2055c02d0156 0x169c45747b38a9a) (w 0x127c1d145a796c6 0xe7c254807a893f 0xe7e1968c2c80f7 0x1a6c53785fb129d))))) (q (q (q (q (w 0x25ea254c6d70d9e 0x263430847b58e7a 0x3f22a1c4490a86 0x1ca44a240fd800e) (w 0x88457047298d76 0x1d9a3ddc56713aa 0x1ca630f876d0e52 0xaca05ac29f0169)) (q (w 0x121c448429f8bca 0x2a4c5ad83928567 0x102c22f844e8f7b 0x1c9c4328ca8889f) (w 0x2ba41fc47bf8afa 0xfe619e810d0be2 0x2a623e0c4c51925 0x13145e547c3898a))) (q (q (w 0x174c16684588fcb 0x204e1bf8528859b 0x30ca40ec85515c9 0x13141fc4045808a) (w 0x208e1ce8b7c87f3 0xa7a416ca971271 0x6b4374429f8aa2 0x20be19e8b628dd3)) (q (w 0x28e23f80a30dc1 0x2c2a23fc3351199 0x6b405c46e1871e 0xa7409682d68173) (w 0x208c1be48338bd2 0x20e6053800c906f 0x16c241dcb311632 0x131459245b18ab6)))) (q (q (q (w 0x3f600580fc9097 0xa4405c822306b5 0x1d6436681ad065a 0x88c148435b8bea) (w 0x2bbc41d8a708523 0x27241dc40b08ba 0x166a0b8c09902e2 0x3a403d459b84c2)) (q (w 0x1aba004c1b50012 0x1ee27b8a23099e 0xf0601583c106f5 0x133e600895f1411) (w 0x29c01080490019 0xb9411587468d5f 0x24d2429c2050e8f 0x74c0f98559175a))) (q (q (w 0x32c009889e90ab 0x31c3d246638cc6 0x15a23dcc7b90f1a 0x2d722b4c6530e66) (w 0x259a399c1050216 0x125a42cc1050216 0xb6a24bc49d072e 0x179c0fb899504c2)) (q (w 0x217e17288e8893b 0x2b442f80b11395 0x23a405389ca815b 0x2b42ea82e905da) (w 0x2b614a84fb0bce 0x76c28b823512e1 0x2b427d81f7043a 0x2c414a891c8163)))))) (q (q (q (q (q (w 0x8d415d41f78bce 0x87211ac1db0a2e 0x14ec0fb82351386 0x13ec2f380ad0162) (w 0x1c0c1a540ad852a 0x7e447c40b183ba 0x3414a84fb0bce 0xa5427d80b1015a)) (q (w 0x17e423583a28163 0xb6c17685d5081a 0xa5429b839100aa 0x13ec52b8ad3043a) (w 0x7de2c585e70162 0x2e62174c4a30019 0x77417441f783ee 0x14ec0fc82e9801a))) (q (q (w 0x179c05880ad09f6 0x8d4212851885db 0x18ac1a485d503b6 0x15424e82db131a) (w 0x13ec17481f90dea 0x179c05880ad052a 0x2c617681f705da 0x76e27d80ad05d1)) (q (w 0x7de2f3838f199d 0xe8c208860f0ba9 0x145c38183770576 0x179c00681dd0a32) (w 0x7dc0ed80ad052a 0x2c45cc838909f6 0x2c62088958815b 0x26fa0edc4ad0c2d)))) (q (q (q (w 0x1ce44e641dd824e 0x1e320fcc295045e 0x8d63c5822f80b2 0x1de2056c5550159) (w 0x17e428a42db8332 0xbb614d88ea85d3 0x15b467483bd0cf5 0xef609b83568697)) (q (w 0x1ae2206c1b10c15 0x49c5da43e787ce 0x3ce079842e884b 0x314a1d4c3a9183d) (w 0x179c202442f8bce 0x3860d380e0880b 0x22a03dc54900f5 0x22e04f809704aa))) (q (q (w 0x20ba12ac3451171 0x1643fe446b898a 0x50408880bc893b 0x4b41b540bd8286) (w 0x1f721b5c5e90016 0x32251c7db00b2 0x135c59545378252 0x309c572458b8bc2)) (q (w 0x1ffa305c1a1065a 0x872307c059000a 0x15c62e8829b0ae2 0xf42186c30d1621) (w 0x1da440e46b98c82 0xcb4397872b0d76 0xc1c45b82068deb 0x68c1a0482f83aa))))) (q (q (q (q (w 0x10160f984048683 0x9ae498826b1175 0xa5407780df138d 0x218614a891290bf) (w 0x38242bc33d10ad 0xb9c02f82730986 0x194c32a80c50d46 0x24ec4f782c90a12)) (q (w 0x1b3435d88650e36 0xbdc17f8111020e 0xd6c3ac874d0eae 0xcb40d685f50172) (w 0x3162a484068173 0x612070c33d1421 0xc84471411183e6 0x2a9c2248b98830b))) (q (q (w 0x4bc1c78d208593 0xa144198c47001a 0x2e721adc55703e6 0x1962203c38909aa) (w 0x542284c21d0c0e 0xca4329415181d2 0xcac0cc87628a93 0x16b411286fe8c0f)) (q (w 0xf8c02842258b52 0xc041e58b9480a3 0x219457683470c3a 0xe9c3ac874d0cc2) (w 0x108c2da84030be2 0x139437d80d512b6 0x1e92180c4910e36 0x32621ccc8070732)))) (q (q (q (w 0xeec03f43a78532 0x86413d825f013a 0x13ac1118cae80ff 0x28744f78a0f1822) (w 0x219438d8bd50f82 0x1d643a687570d9a 0x97e199819d1152 0x14a213dc4bf0be5)) (q (w 0xc1c3db43bb879e 0xf2e1c7896a860f 0xf3e27d855115a5 0x29d224ec0050939) (w 0x6b457d84bd10b6 0x154600287ea897f 0x25d2039c0730131 0x1b8400643398672))) (q (q (w 0x125624a894e8cb3 0x2dda351c1290dc1 0x16447746e1852a 0x191632287f28df7) (w 0x200237fc6d90709 0x27b453747c180b2 0x219e32187ec90b7 0x2012437c4c51401)) (q (w 0x16d44a4487180b2 0x17c2439c4bd1562 0x2d2412747318e62 0xcec124858703c6) (w 0x21e633189ec90eb 0x161c0f18a0b049d 0x1f02124c33b0492 0x90c5de424f800a))))))) (q (q (q (q (q (q (w 0x90e145885d058e 0x1d82127c24f1051 0x21c440842c79486 0x1e9402c87a28b0f) (w 0x12c02482d08ec3 0x202c02c87fe9023 0x220652e87b690e3 0x202a39ec7270e79)) (q (w 0x167c403460f8c1e 0x221624887f88b3f 0x303224ec49d1011 0x15c4202488985ea) (w 0x101627d855314ae 0x150a1cac3950d31 0x30dc5cc83950592 0xb262a984fb03e6))) (q (q (w 0xe8a202c405186d 0x8dc403437786ee 0x154e02c88068a87 0xb263e384050591) (w 0x174438484490729 0x26ac31382d3072b 0x156446281f30bb2 0xb4c1ca82d0880b)) (q (w 0x156446281f30bb2 0x15c63278c8a872b 0x33c2b8886f0fcd 0x29f440246278206) (w 0x1fb43c486270fb6 0xa401681750316 0x185c2c484870962 0x259403582eb0af2)))) (q (q (q (w 0x2cdc3a38287069a 0x215462387b704ca 0x323422e87371432 0xc8446281f30bb2) (w 0xf941d0839d0af6 0x22c42e785c90b36 0x9844c687090ba2 0x15641648405072a)) (q (w 0xf9611b87ea82eb 0xad421382290cb5 0x18ec23883e50232 0x17242e881750e8e) (w 0x166c1ce898d0e12 0x23141ca840504c2 0x26a08cc5590592 0x5d64b2823106c2))) (q (q (w 0x8740ef82e51165 0x1c400680a702ea 0x311c103820d0092 0xfa453f81f30232) (w 0x1c242e888b10b36 0x10141ca8261131a 0x2112038c5590592 0x83400682870052)) (q (w 0x51c0a481270222 0x22c403882a50d96 0x29fc1f487090ba2 0x1014130859b131a) (w 0xe542ac88c503e6 0xa404b828680e3 0x5244e38111041a 0x7cc15286cb028e))))) (q (q (q (q (w 0x1e343dc85708053 0x18ec2a18237033a 0x25e13283950642 0x2bc04b82370fb9) (w 0x77c2c480930122 0xa1c4b280a711d2 0x2cdc08189690262 0xe543a385d903e6)) (q (w 0xe441ec83e30052 0x23141ca80550892 0x2a7a048c5d90ab2 0x23440df409391a2) (w 0x9540ef809309e2 0x81c25a800d02ea 0x17640148091188e 0xf641ce839503e6))) (q (q (w 0x2314224839107c6 0x213431780550ab2 0x7cc03888f10c22 0x842014c5590592) (w 0xa43e3407194da 0x24650c86588053 0x1e82049c4af14e1 0x18e4014409781e2)) (q (w 0x2be0f7813a8053 0x8da088c4fb16c1 0x117421541198546 0x3dc00641318816) (w 0x1e22049c09301ca 0x1fa42ac85d90df2 0x51e17d82508277 0x4ec2f586fb1119)))) (q (q (q (w 0x524117813a8293 0x156437e87888277 0x154c3fd413b8276 0x5d629b8a7a8293) (w 0x29ea0dfc2c70f6d 0x1eda0bac175024a 0x69c44941df856e 0x8be50983ee8453)) (q (w 0x14f211bc32d10e5 0x6b411b4251871e 0x2eec1624237822a 0x95619685bd0b6a) (w 0x52444684610fd9 0x119c3f641498c76 0x1dfa0a4c88d0292 0x2bdc3db426194ca))) (q (q (w 0x340fa8250854b 0x12cc44b42518ab2 0x1240a18a730cea 0x7d41c7820d00b6) (w 0x28d4626847083eb 0x234400640f981f2 0x14fc1068c59071e 0x7bc12b8593188e)) (q (w 0x1faa07cc0f90612 0xade3f482b588ba 0x9b413485a508fd 0x2834276893b0986) (w 0x1b140d6832d13fa 0x1fdc43487650e2a 0x52409d80290c5e 0x216c12a42c79316)))))) (q (q (q (q (q (w 0x108c20f8a0106d2 0x5dc2bd80f9110e 0x6b42ec84df026a 0x18f43ec832d0292) (w 0x1edc31787f70052 0xb1c445813b152a 0x221a07cc88d0ab2 0x281c0bbc0b711e6)) (q (w 0x6b419680f90ba2 0x4443ec87f70fde 0x4d4014863d0c5e 0x10740a487b70276) (w 0x22f411b886881f3 0x4ec01480f9056e 0x1f6207cc149111a 0x1c4c1f74111991e))) (q (q (w 0x1f6422181ad115a 0x44608a84bd0222 0x7d42bc839d1715 0x26e430b8177039a) (w 0x313412885c90ba2 0xc744688951106a 0x1f643d081ad065a 0x4ec09a802908e2)) (q (w 0x1864243859d09be 0xadc248863d1316 0xad42fb80f90292 0x5de3db888d0ab2) (w 0x234441a857b04a1 0x11c43d08177063a 0x4d415a82b70922 0x52426f888d0276)))) (q (q (q (w 0x18f408887b701f2 0x262c0a4813b0052 0xa8c1f240f9917a 0xadc42387d88223) (w 0x4d407c82a3011a 0x223431e80290276 0x23617a895c8053 0x105207ccb290ed9)) (q (w 0x147c0f0866b0476 0x52620e87e88277 0x9b42b381c70e81 0x71e191854882ef) (w 0x1af20fac5f90855 0x11aa07cc57d01f2 0x16d443e42378afa 0x9564f487b684a3))) (q (q (w 0x97a15ac85915e9 0x219440e425f898a 0xcb43ac874d0d76 0x3ae07587b6856f) (w 0x1ef212dc25b0f6d 0x1eda163c3a109b2 0x286c2d642998532 0x149c49b42c98b06)) (q (w 0x131a172cc3b068e 0x1eda184c1a1018e 0xae43db41cd839a 0xb6616c87b68573) (w 0x1eda187c30f0f6d 0xaf43db42bb8576 0x4061518100857b 0x1eda06fc0df0f6d))))) (q (q (q (q (w 0x3bc3db40e781ce 0x3ee07d87b681df 0x1eda0e9c1d30f6d 0xa5c3db4295852a) (w 0xc2e18587b6852f 0x1eda0eac1d50f6d 0xc6c3db431d863a 0xd8648a87b68637)) (q (w 0x1eda1cac9710f6d 0x24d43db439d92aa 0x2ce15180b287b3 0x1eda1f1c6790f6d) (w 0x275c3db43e5925a 0xfbe4e287b687d3 0x1eda202c9990f6d 0x26ec3db44279372))) (q (q (w 0x112649987b68887 0x1eda233ca250f6d 0x299c3db446b945a 0x11fe37687b688e3) (w 0x1eda258c9dd0f6d 0x218c3db44b5969a 0x149e5c287b689e3 0x1eda29ec8db0f6d)) (q (w 0x2a943db453f9782 0x9d613a87b68a87 0x1eda2a4cab70f6d 0x2b1c3db455391aa) (w 0x15e666587b68ab3 0x1eda2c4c9090f6d 0xa8c67b459b9786 0x16b661887b68b4b)))) (q (q (q (w 0x1eda2eccd0b0f6d 0x17043db407d80fa 0xc4e18987b68b83 0x14a2fbc8d10f6d) (w 0x16e43db40538546 0x184615186708b73 0x1eda079c0f30f6d 0x7e43db462791a6)) (q (w 0x193e51a87b683f3 0x1eda07ec2a301f9 0x21843db40ad815a 0x196641787b68547) (w 0x1eda32dc85f0f6d 0xe9c3db46718dc2 0xf3e1e787b6874f 0xdb61b6890b179d))) (q (q (w 0x19d621085bd127d 0x2d9a00ac0150026 0x222c2a680d91472 0x16cc1a3874f0e4a) (w 0x188c2c185810c42 0x1c02310c74d10ca 0x2eba33cc4f70afa 0x18b2064c0c9031a)) (q (w 0x77a34cc5df0bfe 0x102c0fa46cb8ba6 0x12f40be41f588b6 0x1bb65db87448dc3) (w 0x77a37dc11b0ff1 0x18f4401473799ae 0x15260dd85488e83 0x19723bfc5c70571))))))))) (q (q (q (q (q (q (q (q (w 0xbec335465d8322 0xd56330821306aa 0xcb453a85b70c15 0x1ca43958caa8c17) (w 0xcb44ab857d0d6e 0x71e0e388488d6f 0x9ea2a1c31d0a85 0x17c2123c2470496)) (q (w 0x219444d424b84be 0x1ede25e857d1082 0x153a3dcc4c5141d 0x6de2578317036e) (w 0x30022a7c25f0be9 0xbd415647bd9132 0xbcc41e831c855b 0x207630e884f0b6e))) (q (q (w 0x1082417c2f31695 0x21644bd43ff87fe 0x20d61988cd88843 0x19d241ec2211261) (w 0x145428b83670386 0xad44c04515819e 0xb245878caa856b 0x1d3443287270afa)) (q (w 0x1c02164c7550e86 0x187c34a85b30dae 0x8f46554675949e 0x4b422c47019436) (w 0x2172422c5e90826 0x2d92423c9470082 0x213e57c8849865a 0xdb242ac96f0575)))) (q (q (q (w 0x236445d436d81ae 0x2cc058485b8be6 0xf6c5fd44a18942 0x217e14c873687b7) (w 0x19aa430c1d30579 0x211c60c4863908e 0x21f65f08a0890e7 0x223603580650019)) (q (w 0x8d621a80050469 0x1c9c4328cab10a1 0x25dc32c48518afa 0x337232cc555060e) (w 0x1643bb444b8896 0x94453c48938eea 0x12c42b5825a84a3 0x3bc66b82bc84b7))) (q (q (w 0x37c42f44b183a6 0x12c6258800d0ad7 0x30f242fc5d103bd 0x4a43f681bd08c6) (w 0xae2258c7eb0962 0x98244bc0df0532 0x19743d042618a6a 0x1fa44dc7f71133)) (q (w 0x1c031834f010a 0xc4c5fe40638372 0x1c5c3a885ed0a8a 0x2ff203fc26109da) (w 0xc3c56483d10cb2 0x1f203fc26100fe 0x4a45e2407d81d6 0x15ac66b8861001a))))) (q (q (q (q (w 0xc3e56a87e8810b 0x137c13a848700fa 0x137c13a830e80fb 0x1fa03ec07d0366) (w 0x6e403fc4df04ea 0x1fa189c07d0316 0x226a03fc0eb134a 0x2ff42f687570e36)) (q (w 0xa0c1b28063060e 0x340758cd700fe 0x4a42dc856b01de 0xc4c04280ef001a) (w 0x18d4320807d0ad6 0x2aa2031c4b10fd6 0x1fe232807d8bb6 0xfba031c06301c5))) (q (q (w 0x29a416540858256 0xc1e54d862c8597 0x21820dcc1b9192d 0x1b2c22a431381de) (w 0xd3e0948155009a 0x1d021b2c44100c5 0x18c02c836504ea 0x8c00640638c86)) (q (w 0x772011cacb02b2 0x49456041dd852a 0x1f1a13ac4650052 0x340948b3517c6) (w 0x17a43e3436595ba 0xd8c30b436586ca 0x143c289820a86c7 0xf421b1c363150e)))) (q (q (q (w 0xd8a22ac5451682 0x4a40ab8b4317fe 0x98427443638856 0x264c24984b18c82) (w 0x4cc19e86bd13de 0xd4443a8133042e 0x89c3fb80630516 0x1c9c432871b1176)) (q (w 0x1d5c3aa86bb0cc2 0x1c842f787590e9a 0x12cc35187f100c6 0xd9422a8635044f) (w 0x55c0c581b90d46 0x38c0948155016e 0x1ae4113445586c6 0xd9422a8b350bc2))) (q (q (w 0x55c0c581b90d46 0x38c0948155016e 0x6f43f6422786c6 0x13a21b2c12902ae) (w 0x190413085ef153a 0x62c0dc86a30d72 0x121c1b284b302ae 0x38c1b282270252)) (q (w 0xe2c0ec836281c7 0xb7452740e381c6 0xc2411f86ee8373 0xdc366866106ae) (w 0x289c5d78b4f0eb2 0x89e06382fd0be2 0x1122050c0190141 0xb76091800d01de)))))) (q (q (q (q (q (w 0xc260c781950f01 0xd8e0ce81950f1d 0x118c1b2c18f0ec1 0x1a43b7438b88d2) (w 0x48c0c78199001a 0x62c0a98acb02b2 0x265c151836480d3 0x1a445f84f10622)) (q (w 0x1a62bc818b0716 0xb720ccc19d05b5 0x3ac58f42db824e 0x63c0ce81990f4e) (w 0x1a60c5806905b6 0x1e341b088cf0b59 0x1a414a8195046a 0xa5446742db82d2))) (q (q (w 0xc46034836285bb 0xb6c034863b0b41 0x7341ca42db8622 0xc221b0c3e50623) (w 0x1fb2034c06905b6 0x102c595800d15b2 0x1f2c00284dc85b7 0x23344f88a8e8613)) (q (w 0xd960ce82fb190e 0xe2e05b81d90861 0xb321cac19715e5 0x6c40a842cd8b8e) (w 0xb1e2f082c682a3 0x24a1b5c41306d5 0x1774559409388ba 0x115619684be8863)))) (q (q (q (w 0x1c02234c18f16e1 0x12f434842418482 0xf1e2a583c68927 0x5225fc1ad0ae1) (w 0x151c33c4015819a 0x22a41488356819b 0x13a60ea851889bb 0x13a2287c56f0eb1)) (q (w 0x7cc16845138ab6 0x1b4419800c8ad7 0x2f9401c8c628adf 0x16862f48c608ae3) (w 0x1a24326828f14b1 0x9fc035809e8b73 0x4c4cd406b80ea 0x17c41138a270eb2))) (q (q (w 0x68403ac0c705fa 0xca430680bc8343 0xca62628b1a844f 0x94e0f5825305a1) (w 0x171e3b5872d0929 0x321e1c3ed0785 0x1b4033820116d6 0xfe01f80828403)) (q (w 0xd141c880550d81 0x11c04d40558e12 0x155428b4047813e 0x14438408389f6) (w 0x72a04dc4350232 0x204c22841198032 0x187c08184b30b66 0x1aec19e885d0e76))))) (q (q (q (q (w 0x1d3443287270eb2 0x38a1c8c57d0bde 0x4bc168445180ce 0x2c5c0b5460d83e2) (w 0x5ae2f4840b15b6 0x13ca316c2fb1941 0x10c09f464d8d62 0x58405a40438076)) (q (w 0x5862ae82ee816b 0x3232cc12b02d5 0x103e2e9840f0862 0x702218c1d30ce1) (w 0x19e60aa815300de 0x2b6a344c06d1971 0x15543564691957e 0x219444a8a108d5b))) (q (q (w 0xcf43ac874d0d76 0x78429746b18bde 0x21944e9817b0966 0x38a0bdc57d0e4e) (w 0x38e205800716f6 0x1146003840b08a1 0x1684106829b1a11 0x1b0659c87a68a5f)) (q (w 0x21944728a4b0f7d 0xde61bc83e28d97 0xf8e05b8b890d81 0x15a360c1d50571) (w 0xb2c4e4405787be 0x19c420780308597 0x2822018c8c5117e 0x2c641bf84b3179a)))) (q (q (q (w 0x1a421efc5db15b6 0x13456d440f8816 0x7cc2b740498092 0x11c414c86c0809b) (w 0x55c03385d688e3 0x7ec105467182a6 0xbb410641fb841e 0x22ea176c2d105ae)) (q (w 0xaa200dc01d0036 0x1d343308727143e 0x32348c5f30eb2 0x19c0368203112e) (w 0x1b06176820a8407 0x1c061698747040d 0xe4c23a8125145d 0x73410742c7858e))) (q (q (w 0x12e0f6804b043a 0x5920f6c50f0be5 0x104426c8605058e 0x15c62241658742) (w 0x5342b7800d12f2 0x2ba02bc06700da 0x190c3ed40af8aae 0x156c0ea851c829b)) (q (w 0x10b4590849e858f 0x12c10343938aa6 0xaac1e687448097 0x2244243861705e6) (w 0xf362f687590cc2 0x2952208c2610332 0x98c028841309b6 0x1ac04e800d009e))))))) (q (q (q (q (q (q (w 0xf32028c1f104fe 0x81402883eb033a 0x17841e8841104fe 0x8e2028cc4f0bfe) (w 0x1ae0e8807704fe 0x1e9a028c0510fb1 0xc843a5860d1712 0x1de40cc876304de)) (q (w 0xa2446b83588333 0x7c45c483e30f4e 0x205c0cc827f040a 0x1b3433080510fbe) (w 0x74405b85ed0eb2 0x313c100814f0aea 0x17841e887c70256 0xf92028c5eb0ac2))) (q (q (w 0x1f1c09585d907de 0x17ac2f0856100a2 0x11641bf8a5080a3 0x1aac2d0862903c2) (w 0x17842e885cf09ea 0x104c5f841998256 0x8cc107437f853a 0x2dc208822d845a)) (q (w 0x17841bf8649029e 0xf440958c4f0bfe 0x13c04a42338fb2 0x83c106823107ba) (w 0x1fb2027c06f04fe 0x4ac627804f0466 0x1f1c1e8819900a2 0xc7c5c040518fe2)))) (q (q (q (w 0x62c13081c11122 0x1b7404c40958aea 0x237426d83e7059a 0x1d140b2832106ee) (w 0x7c41798615001a 0x9fc0d882050472 0x86c2ff83d1012a 0x17ac2ba80570316)) (q (w 0xf040958c4f03a2 0x7fc4e840958fb2 0xc7c3bc82390ec6 0x205c0b387a70362) (w 0xf0404a87fb0fbe 0x7441bf851b06ce 0x313c2f585610aea 0x1d3c0cc818b0256))) (q (q (w 0x279204ac3d10bda 0xaca0b2c2ed039e 0x8ac13f861704c2 0x17fc1bf8165041e) (w 0x4ac627822d0bc2 0x2543f683d10332 0x1443f880570316 0x8040ab40518f8e)) (q (w 0x131c5898358812b 0x3a43b083f5033a 0x340ac800f016e 0x25409381230c92) (w 0x1b342f5856109fe 0xf442fa87590cc2 0x1acc442876082cb 0x192413080dd1592))))) (q (q (q (q (w 0x313c0ab8153009e 0x6742fa87570e36 0x1d84132874a809f 0x56401680e9041e) (w 0x49c0918649001a 0x1922016c19d009e 0x594016404f853a 0x2032016c5e307a2)) (q (w 0x224c1308bb90d66 0x1d8465d87e881d3 0x19842ff80e90362 0x1c6c3a7888b0eb2) (w 0x17d43aa87430eae 0xc24016859f003e 0x1442cf801f08de 0xfa200fc5eb07a2))) (q (q (w 0x178409583ef06c2 0x48c06f81f8805b 0xa542028c3e80a3 0x162407789e481d3) (w 0x48e2f1805103f2 0x51400681d30571 0x1440748123024e 0xa5401685e308de)) (q (w 0x7e2f5801f0f8e 0xb60f880650409 0x19639986550a45 0x19f40ce838d0f11) (w 0x182074c5f50eb2 0x16e433387f31772 0x33c1738015006e 0x19842ff80e90f12)))) (q (q (q (w 0x1c6c3a7888b0eb2 0x17d43aa87430eae 0x108201bc4ff033a 0x1fc43f780150ea6) (w 0xe3444482e7098e 0x1fa401b8789019e 0x1d64330867d0d9a 0x1d34393874f1116)) (q (w 0x1f640ce83d10bea 0x42c00a8064806f 0x27fc5d382e7098e 0x205c3c785a506c6) (w 0x222c01b87fb0fbe 0x1d3c366867d0cc2 0x7c1e885f50eb2 0xde18d8310803f))) (q (q (w 0x7c412a883903bd 0xd2416981eb07ca 0x7c14a8037189e 0x2b3200fc7c70bc6) (w 0x2dc58f406580de 0x34e069839a81d3 0x283425c82f506c9 0x1fc43f98745151a)) (q (w 0x1aec14582bf13ce 0x17cc3ab871b0eb2 0x1f643f4819d07a2 0x1582091c7ed003e) (w 0x49e102820d03aa 0xb7c2dd83d51199 0x1d1409381e10586 0x12e4692826504da)))))) (q (q (q (q (q (w 0x674597832b141a 0x1d6435d86cd0bd6 0x1d5c38d874d0e4e 0x181c67983d10bea) (w 0x1fa43f987f107a2 0x1fb43ec801f0246 0xcac08684dc8247 0x1d6436681ad024f)) (q (w 0x48c3c483d10bea 0xcac3794145803e 0x1f620b2c1ad165e 0x49c3c74145828a) (w 0x17b43ac86cd0fbe 0x5143ef836307a2 0x7e318801f0246 0x7a091c47908f5))) (q (q (w 0x654093401f8c66 0x5163ac86cd024f 0x27403c80870745 0x49c3c44047808e) (w 0x7e31a801e810f 0x4ac006864918d9 0x7fe0d989208333 0x2a3a106c1910f45)) (q (w 0x34c1ae421b87da 0x148c197832506ca 0x1b34506821b0dbe 0x1d5c38d84b90eb2) (w 0x8b6137824c8457 0x2164332826712f5 0x222400a89ff0216 0x2e9a118c0cf098e)))) (q (q (q (w 0x17c43ac867d10f2 0x4c08580608467 0x198417382b1175e 0x1a42030c5ef0eb2) (w 0x28a40e58bf30076 0x32c32a885900f6 0x1a2c34780610176 0xc94670869d0cd2)) (q (w 0x1d3439387590cfa 0x2e5a01dc23f0bde 0x4c1c280618dce 0x3384399868f0d9e) (w 0x1d3439387590cc2 0x18211fc10b0bde 0x25ec00983850d1e 0x148c13486650db2))) (q (q (w 0x42c11f8c8b035e 0x1b341738baf020a 0x1d3439387590cc2 0x6b410d82f505f6) (w 0x152c2f787570e36 0x4160ce822a80c3 0x15d403541af8be2 0x9540f583e480d7)) (q (w 0x1ce41a48a1905a6 0x8ae2f08295006e 0x1e5211fc1270f1d 0xda45fc424d824e) (w 0xd9c2e8885484cf 0x214a136c51d0a2e 0x12e421d426f859e 0x19f40cb838d0436))))) (q (q (q (q (w 0xace3ab871b0eb2 0xaca161c2830f05 0xace50682e7002a 0x1f62166c1a30e19) (w 0xff20d7c7f3035e 0x27c1ee82390772 0x6bc3f6423980ee 0xb3e0a285f0835f)) (q (w 0x7cc095804d0d81 0xbb62aa84fb03ee 0xd2428485d30895 0x1e144d384fb01ea) (w 0x6ba188c1f30aaa 0x21342d041af8c66 0x18c40d7431b83e6 0xf2c00641af8c6a))) (q (q (w 0x217c14b81cd03fa 0x150c2fb85c10626 0x1f1a0fec31d01d6 0xaf21b0c1af0456) (w 0x75428b87030c26 0x164462d436389f6 0xa5c0e6800d043a 0x17dc2e0831310be)) (q (w 0x177c18e80eb0a86 0xd8e2aa836286cb 0x28341e484b90a09 0x1e840d38aa11592) (w 0x1d643668369861e 0x17b43ab871b03fa 0x6bc1b0836317fa 0x1fb43ec87f3003e)))) (q (q (q (w 0x1b341b487f283fb 0x17b43ab871b0eb2 0x6bc1b2836317fa 0x7f43f687d9003e) (w 0x1b34043401f86c2 0x7c3ec85f10eb2 0x7e20e863106c2 0x1b34043c1270f99)) (q (w 0x18cc31a801e835f 0x2ec19c401f8fd2 0x4344c88011168e 0xa2c0cb8395163a) (w 0x17c43ac867d0d76 0x7f649383f68023 0x182219cc4270e05 0x4ac16c4361852e))) (q (q (w 0x18541a781be85b3 0x6fe22f853d117e 0x17842278b2b060d 0x76a183c45f0816) (w 0x2dc1df8aed05e6 0x76e2568b210856 0x114c18381030ee1 0x102c2f081db0b96)) (q (w 0x6fc2ff801f08be 0x1d6435d86610f8e 0xf4400f85e10bea 0x1fcc0b28788860f) (w 0x17d43ac86cd0f8e 0x1b3411f83d1060e 0xf4418385f50eb2 0x1f4a11fc7d90f8e)))))))) (q (q (q (q (q (q (q (w 0x14c43c44307849a 0x19621b2c01f06c7 0xd9411f436988be 0x15840e8858c86cb) (w 0x313c4e386c10ba2 0x1c56f804903e2 0x1a5c22f812b0016 0x1e242f0801f0bd6)) (q (w 0x2e11f83650b96 0x15ec3f78d1515e1 0xeb41d885a9018a 0x13ac56484770e22) (w 0x1d0c3ab871b082e 0x12bc2ff85f50eaa 0x1ba2024c01f0f42 0x18426386830076))) (q (q (w 0x17d43ac86610d9a 0x2abc039403b835a 0xc344468a190ac6 0xf842ca884508b2) (w 0x15ec2ff840b0bc2 0x1e412b809880c3 0xdac1d18599111a 0x1ea039c26300c2)) (q (w 0x1a0c47f87ef05ea 0xc8410f831f159e 0x1d6433e8a1715e2 0x17fc2fa874d0e4e) (w 0x6b403a87a1095e 0x95c0b8407b803e 0x58c2428599111a 0x1ec131807300c2)))) (q (q (q (w 0xfac01d80bb0196 0x1d43d084af0092 0x102c10d87f10ee6 0x8ac0d68435057e) (w 0x1d0c2ff801f1772 0x17d43ab871b0eaa 0x2c11f87f307a2 0x13dc14481228093)) (q (w 0x17e427e87ef0baa 0xec063838b0752 0x178420b83ed0fe2 0x136c3a684350816) (w 0x12cc27384eb09b2 0x6b42fa87570e36 0x8ac3f9801f0bfe 0x12cc2758a65057e))) (q (q (w 0xf442fa87570e36 0x8fc024803b835a 0x2e3ec87ed0016 0x2a024c4491431) (w 0x2bba005c6350c66 0x117c0ba883f03b2 0x443e340618816 0x1843c4800b0a3e)) (q (w 0x1f7a039c00b003e 0x1b343c48073010e 0x2c03085f50eb2 0x15cc1744073803e) (w 0x2bac05989070746 0x132427d85ff03b2 0x1cc2a28bfd09f6 0x7c005840b0bc2))))) (q (q (q (q (w 0x117c0ba40738c6a 0x1ce319807280eb 0x340203dc01f06c6 0x286422c8cdd071e) (w 0xe8a043c1f30bc2 0x2a1c2bb8a3f1846 0x1a0c00682f3099a 0x11641908349071e)) (q (w 0x17842f58a19010e 0x2c18885ff0816 0xa8204cc01f03b2 0x1334596821904fe) (w 0x12143b9808b02e6 0xac01283a307fa 0xc4407b8a3f06ea 0x1d5c38d8bb90016))) (q (q (w 0x17fc2fa87550e86 0x1cc03d8099000e 0x17ac00f81d90816 0x7cc2f081790f42) (w 0x198433e86cd00f6 0x2c03985f50eb2 0x1e3f987ed0fb2 0x504132805b0409)) (q (w 0x1b343ec81ad1916 0x1fb42fa87590cfa 0xd240818a19039e 0xe2434c84590642) (w 0x178403d80070b1e 0x7c00581f30816 0x1e319863500e6 0x34315829d0a65)))) (q (q (q (w 0x286404381f70a76 0x15145fe86ad09f6 0x178403981f3000e 0x1e00f800b0816) (w 0x7c00580610f11 0x1b340b287c68057 0xac2fa8759035e 0x1d643668135060e)) (q (w 0x18d43ec802b0bea 0x3407d80488057 0x7cc16e88330546 0x162c3af83928093) (w 0x32030c40b08b6 0x181457582991896 0x13ec26485190bf2 0x15145fe86ad03aa))) (q (q (w 0x1c02480610056 0x7c20585e10016 0x2ff42f740078c62 0x23b4215874f06e6) (w 0x17fc31881db095a 0x15ac1b4400b803e 0x1894217402b8256 0x11142238b6f0ba2)) (q (w 0x17e451f40498c52 0x2ff41df86ec80c3 0x4f405b8061147e 0x17fc086832b1612) (w 0x13641d184ad0c62 0x18600f800709b6 0x17e428c81d10a11 0x15145fe89a709f6)))))) (q (q (q (q (q (w 0x22fc5904073803e 0x1f8a03dc40b08be 0x2cfc3d34087849a 0x18a4015408b85fa) (w 0x7c205800b0f8e 0x1c26d84d90746 0x2e00f878908be 0xae0ce81910f3d)) (q (w 0x7c005807b0f11 0x1c26d84d90746 0xec0f980488017 0x1b3409387c70c62) (w 0x1c00585f50eb2 0x1cc03087c68093 0x136426d840b07a2 0x1863188007003e))) (q (q (w 0x2dba024c00b0092 0x7cc50c8091053a 0x18c401d862915de 0x49c27387c7090e) (w 0x1d643ab86cd0e36 0x7c259840b0bea 0x18402480070016 0x65c31a800b0fb2)) (q (w 0x135c3f6400b8016 0x57a003c00b000e 0x2040c48187014a 0x37405a400b8642) (w 0x3410e8413024a 0x27c206808900ee 0xa0c18b8047013a 0x1c41687f68077)))) (q (q (q (w 0x1c26287f6808f 0xb0c005809c8093 0x4143ec83170506 0x6c434080490f72) (w 0x11c13089f100de 0x1d6434284df07fa 0x27f43f9874d10ca 0x1fdc2f687570e36)) (q (w 0x1f62005c169000e 0x139c24382110076 0x98403781b10092 0xf1436f804707d6) (w 0x1d64366800b0742 0x1c6c4fe87f3141a 0x1c3fb85ed0eae 0x2c18788988017))) (q (q (w 0x1e242f687570e36 0x2e00387e90fee 0x1fa43f980cf0565 0x1d3c44587590cc2) (w 0xee2fa87570e36 0x8443ec400b8016 0x6c436f809f0506 0x9841f6806f00f2)) (q (w 0x27f402484eb07d6 0x1d643ab86cd0e36 0x1fcc01d87890bda 0xe9400387e90fee) (w 0x1314562400b8016 0x2c3f487f70f42 0x20cc324400b800e 0xee2ab81f30a5e))))) (q (q (q (q (w 0x1c82023c12b029d 0x1f62030c85b1886 0x1fdc2f6864104be 0x662005c00b000e) (w 0x17a430682d5053a 0x1de19e84c280e7 0x1e619d82470c45 0x1844f788471849)) (q (w 0x1ac3f7407b867a 0x66c20d87730c42 0x27bc18a84c50f72 0x4ac0398321068a) (w 0x1d3443287890316 0x1f6400387f70bda 0x1ea035c00b033a 0x1e432087f300ee))) (q (q (w 0x5a4271848f0266 0x1d3443287590d76 0x1f6400387f70bda 0xfc41f6807a80ef) (w 0x1d6435d81690fe6 0x1fdc2f6874d10ca 0x1e42728641000e 0x1f1c03b80490266)) (q (w 0x1c6c0ce87d900d6 0x17b43a6875710ca 0x65c00580070fee 0x70c11c40498016) (w 0x1c4410087750a1a 0x130c18d819b0ffa 0x20044d7827d159e 0x1f6c3208345062e)))) (q (q (q (w 0x2e7c311857b033a 0x62c26f848709c6 0x27bc09585e902d2 0xfac032406b8642) (w 0x13140cd84e50eea 0x6743ed834504fa 0x62c095807300d6 0x1dd408180e880cb)) (q (w 0x62c0cd885700c2 0x1e409987590d76 0x13142f6874d10ca 0x1ae0e8820e80c3) (w 0x1943e4819d00c1 0x1c940b4800b0f16 0x1c6c3a688650e9e 0x12440285ed0eae))) (q (q (w 0x1260058197000e 0x1314030c007023d 0x1882032c00b0092 0x32143d487b90642) (w 0x274c3d581f305da 0x1e7c09586410f5a 0x1c9c24484910f02 0x17a42f6874d10ca)) (q (w 0x4040c2834680e7 0x27c05b8027083e 0x17a4095806f008e 0x1f640d287730506) (w 0x13941f587a10f12 0x62c032836f00e6 0x1d34432874f1116 0x1842f687570e36))))))) (q (q (q (w 0x65c0058049033a 0xc043d040278016 0x1842f8875700ca 0x8340058049004e) (w 0x1fda005c00b0092 0x7c45c44027800e 0x11e2f486c1008e 0x1ae2024c24b004d)) (q (w 0x6cc0238067009a 0x15143e3812b0fb2 0x11e02487890016 0xf4435a828500d5) (w 0x1b040f981eb0182 0x289c081805b0fb2 0x65c0678545175e 0x124030c7c70bd2))) (q (q (w 0x1e82023c00b008e 0x1d3c330888b1976 0x2ff2032c5f10eb2 0x19042f483d105da) (w 0x1943e387d90f12 0x194030800b008e 0x2cca023c00b008e 0x1514060856d070e)) (q (w 0x12602487d880c3 0xcf42bd8c5518f5 0x1d3443284c50d7a 0x2ff42f284fb00cb) (w 0x19042f8854507a2 0x11c00580270092 0xb8fd2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14295179351),(3,17114521721),(4,1013422626637553797),(5,968390476238168117),(8,36573843425530356118757401),(10,102770058244427991996243973),(13,1387146622072692741),(15,17114497145),(17,7969736621752241520786),(19,14429438073),(20,2040039),(21,105563586043937),(22,824255499839086727),(24,75263602223817844864352308),(27,12282339380),(29,1085494518219202713),(31,9961593105865477586959),(33,1261046930004410375),(34,2619698896935045136423),(37,8560127016499953066036),(38,8523364136589280223366),(39,100617327681673),(40,9076662876009137332276),(41,1144041305388277813),(42,574474002033391397287658709164),(43,8486470648442398122121),(44,712789),(48,72846267124950597291155561),(49,12953264180),(50,933481147119412732936676188215),(52,100609676443681),(56,6490685544094246522600269032103968),(58,8523395679382884524164),(60,945824577873383786378923778095),(62,136904567357655),(63,136904567349401),(65,129757876101284),(66,9076766458802043297844),(67,96722920871100414021206071),(69,554662125221656728397125492789),(70,19647332230744382502076436),(72,69823436044574058253271172),(73,1121514519010713734),(74,74357535061916178460123286),(75,702631367368253493),(77,684613670659612725),(80,25388807397082652425232390),(81,28715161434176124608938005),(84,1736791),(85,98417364869254),(86,127008962437172),(87,1108018014988288175),(88,1108009767845683378),(92,314473343821889584590173216793),(94,123622995615113317506555912),(96,126459139006569),(100,544982286102372374),(102,886463600268612827217258004558),(104,38387195238940657437827097),(105,34155475169369098644045873),(108,7748761920290473498058605715767332),(109,13208337187768711176199),(111,84122639949876),(112,1396185707164614681),(113,65289927318514506325500039),(114,118761551274131),(115,117107988783156),(117,86321931657268),(119,84122639835188),(120,572010483352510493),(121,75264044945690457300566068),(122,127558718603437),(124,38387564200849226280116249),(125,117107988668468),(126,702645114753835061),(127,1080990369707925609),(132,1044961022799651021),(135,8818588598565124472968),(136,127007955550261),(137,12618036868861837647879),(140,1315106069726666773),(141,8523538487),(142,34156213156237184156049425),(144,1974336),(145,1860040528415645746),(147,1441218405574565913),(152,1121517267924459716),(153,1720444882952609847),(156,84627943612266493228793864),(157,42207978933214922353553953089818779654),(162,1697923584334684185),(163,2576145827663652890331965334962229),(164,1753300),(165,1000348642757232654570198564870),(166,123709285892160),(168,7969700589106730508421),(173,1085495065290506376),(176,136904567349461),(177,9224371956933029240979),(179,15384967400829850394653),(181,69521204589672050697101462),(182,36573843384974869593858077),(183,123323420617480157859676189),(186,8523395679932774555780),(187,34156213151735781605679149),(189,8377170021391626157596037717229671),(190,124826276857169123925016614),(201,1581182),(208,544971292596740121),(219,959372834039275653),(220,1720444884026368059),(223,1108003720128569396),(227,30225543850852327656562692),(230,11611185204),(233,11074052148),(234,15369281588),(236,14832804046),(238,1040432129505288244),(239,103366039601204),(246,4464580473187998277668),(250,69219305198682468769243342),(251,8560329705974398378119),(252,9076662876008936013876),(253,8560325178182092259462),(254,61151302975540050827818265595382988816),(255,7969862720892540354693),(257,128103373414452),(264,122113314269304000203890720),(265,93090977751907603291717638),(267,2361457992901016780828),(269,1585329197751590944),(274,7464206541841990534447508020903952),(275,8295715997347285644825613551476744),(276,29319587432472646057697300),(278,111225344864159682557124625),(279,21103786620222760761853058180589027350),(280,462837194379983136983891904168139205828617),(281,982960965035805775252737433620),(282,83571004596248),(283,38387564200849227957854240),(288,115465624213968196416708655),(289,6287802010311564384735479185162244),(292,1052364497245899770231578312751),(293,69827109331009),(295,136355548889175),(296,314470019017617731374547206164),(297,100617193644182),(298,103366039478324),(301,75263528333258758529654836),(302,628947897750361596845895565510),(303,1697926886628008001),(304,131951059804241),(307,107598567378292548068614221),(309,93089317490890625937285126),(310,6896603643066257636832965005320244),(311,7047507517102942773384),(314,136903627317395),(317,4464580474287509905446),(320,4685968444562810036279),(323,9372026958920956649616),(328,2454332512987560175262018752946198),(329,609136020865042665324292497545),(330,12282388532),(331,12550823988),(335,1085494519158989007),(337,968374536339898420),(338,14295474228),(342,1387144423317872660),(346,693273625708788661309315162116),(347,13909417049207180025878),(348,97867541938228),(349,846774597487591476),(350,103365100077108),(353,869299194304897169),(355,1085497267937902644),(356,113945944480637461352546351),(357,2231322579063421482364384059899926),(358,12987016787980898770969),(359,66524816007193),(360,104465886920854),(364,9076766462650870865972),(365,74357129233564152592744544),(366,118209782014004),(367,1396149423549374502),(370,7748727257969004541000388197204007),(371,4464580457792821952520),(374,9076838541687533265049),(375,136904768676053),(376,14093884491596093382721),(386,2250764014361342476316),(388,117659958976566),(389,12685107252),(391,116558702321757),(393,103364361756724),(396,841828244254526122352854663188),(398,12684861492),(404,4685909894467978453017),(410,1720444884026351671),(412,70126147101300737210228788),(416,36573843402988166981034006),(417,1022593785491953435013056020567),(418,106115691372716),(421,1085494519159038164),(423,609131789255612997773428842548),(425,38387564029689350561570836),(426,589386009192413587706524269546141305159686),(428,1441187619047645213),(429,1085494518219284663),(431,8560329707621518287023),(432,9076816018191838306356),(436,8486470664937018941593),(438,12545173134338767101957),(440,7084369465202650300469),(444,8449577176787116400692),(449,131956495745088),(454,10330559516384881221654),(456,4381532826993512918885066319781941),(460,129665559258870089339551829),(461,224306412503116),(462,100615851122740),(463,314470925933374897526504087590),(467,103364361871412),(469,111225344864159681483481136),(471,1459226208289464324),(474,126941195970631135958433804),(475,4464580475936777347097),(477,108202919607636519910367311),(478,96716463925156080141918229),(481,12987016787981905813536),(483,55313042265361691200700503),(487,1085494519158644788),(488,131956831363177),(490,886471457437845056170932953120),(491,788221205261983880),(492,100616321007668),(493,9076843046387410673871),(495,41376602901658493032145805962541572158),(498,12685000756),(503,1107986125392363572),(505,6973441283542319898656),(508,572023679639543833),(511,1531339877487509524),(512,933476915841682148304714448951),(515,8523409190181364228249),(516,15052948535398095282194),(519,74357424381469331945603206),(522,628947897750361596845895303334),(525,1581168),(526,1753173),(530,7969961814378463568007),(531,124807187562548),(536,959367336212602932),(537,4021840609816753848364),(539,7969817682696907849860),(542,1032472219045714252643984113670),(543,130307497607374),(544,8120885332),(545,124805576818740),(550,14966907031),(552,7969961830873352577159),(554,314466089639638480372145266710),(555,991319),(563,106115154214964),(564,4686017987456105095197),(565,106115154346036),(566,16644743255),(568,972894627433701428),(569,1843320),(575,131404324462644),(576,126035018123768025208995866),(577,1144037465621504206),(585,129661980063560699528552469),(586,945894393560867997995703713862),(587,1567305453124878364),(588,762641190346958535041931976724),(590,125358687854692),(592,74357276848051338073260085),(593,117661972824128),(596,945885024385765984069441142860),(600,106392593217871498225352736),(602,968358592548855860),(604,1585320401255964704),(605,1720444884832100399),(607,29318849481633906582274068),(609,14093884491595690663998),(615,38387564200851427920756801),(628,1044961022799544372),(632,84122639843380),(636,224307217989731),(641,111225344864159682825822285),(645,314473343563590142557753122836),(649,1085493419445878836),(650,6896781907640951416353291023851545),(656,11437661439067005837365),(657,122113314206227216940310560),(659,125906363514932),(664,999917329071923353),(666,79172421296209),(667,968358042658816132),(670,990910129816936500),(671,9187523500929902125108),(672,1116998269227687961),(676,8302007694811181654068),(679,572023680109649985),(680,14363041913),(681,117107988676660),(684,1031424930250530868),(687,2039904),(692,4132561619849797025836),(693,127006345191574),(696,59488632185676630853706312402073755655),(700,100615851286580),(703,108203030288100962167349295),(707,139652339761278),(717,9372053975568166846516),(720,968374537145335961),(723,2576145827361974932342054689685536),(726,5608481308422950846488),(728,8892402629997059768496),(735,1878068121400131634),(736,90170490822708),(739,129359748680723983330164806),(742,55011880748640302321287221),(747,117108257235078),(748,125906699345972),(763,10537295924),(764,1031444175731146949),(771,4464621029774571528209),(773,2576138386119663353243921593606166),(775,126458199482470),(776,5756068781163868618805),(787,117110606028852),(790,11806425149670294986797),(802,16711688304),(804,10268852361),(805,3449113),(806,334876401347877445959836382535974789890208),(807,86321663098932),(808,139652338819167),(809,213858904293420),(810,222652312633348),(811,224851335888900),(813,9076694401206528942132),(814,1585336894333091869),(815,3449175),(816,3547445),(817,84629271732816998652125189),(821,3763397025106856566790),(822,3350799),(823,3547409),(824,972894628239057046),(825,12987079838376621506589),(826,520010942184143745065625499635463871643692),(827,572007186294120473),(828,67707815756635976940830868),(829,132506655170724),(830,3547417),(831,3318043),(834,3547423),(836,972894627769270405),(837,3252517),(839,3252519),(841,3350823),(842,216057927548972),(843,8486470664936548933766),(845,216060075294796),(846,222105241501740),(847,224854020571180),(848,314465182133603519358027694100),(849,8523368657784918974599),(854,127008962683013),(855,10134659209),(856,4686017990757257240601),(859,314470925970277376929588224038),(860,126456790196329),(861,3547447),(862,1720444884026662967),(864,9076843019995104592008),(869,8377170021390408568896684271919166),(870,3547457),(872,1787975784867209222),(873,3689754181594427990020),(874,3318085),(876,3318087),(877,3318097),(879,222657145061452),(880,1022576860013929463193937829926),(881,1040435979809603719),(882,3318109),(885,4686017987456105054240),(887,762589200042650530362150666244),(890,13245334262553636167702),(891,983104),(892,1121531562716471449),(893,963886877013344311),(894,136904768675993),(895,1824005133320118278),(896,74357498046830842310082724),(897,8560320698774942154901),(898,19647258394216945212899348),(899,126034501659974902866935813),(901,7969817686545802666135),(903,10330352335408188260359),(904,3431499767861163425820),(908,279807698323500492044639010848),(909,3514721),(910,1720444884026638383),(912,4464580473187998277652),(914,3416421),(915,3383655),(916,314473646274736963220564008998),(917,3481959),(920,572023676820955161),(922,4686017987455434006553),(923,106114818670644),(925,38387859393794253418905662),(926,1022658462396072986221040287822),(929,3481969),(930,4464580475937247166496),(931,12819341489),(932,572023677492043805),(936,3449209),(937,886461786031288140784654999584),(941,4686017987456105152544),(942,139650191073343),(943,8523409190731657134287),(945,36574175475913290428973073),(959,135800693096500),(963,702645111263600673),(969,9076811514592278274198),(972,5152266893807543788071336395907125),(973,1387137825576951828),(985,206716307120229),(986,59485184133954048623355364925325557804),(987,124826276857168573766492182),(988,210015244525627),(989,911231467998003576728762228781),(990,2576145825246059586599376894042144),(991,124826276857169123924820030),(992,131955623329879),(993,4686017987458252898333),(1010,1585336894332993561),(1032,104465886683271),(1038,63476884365261852901275314015701737497),(1041,139653010940109),(1047,1441255793130741785),(1048,12618036870511105556559),(1049,118209782268051),(1050,14093884491595489222703),(1051,9371972933319761895556),(1053,1121518367771648213),(1054,11363464595622852960301),(1056,3383639),(1057,3383607),(1059,1396149973036736519),(1060,96718751479049958212427805),(1061,1585336894333091865),(1063,2576106205723566224386490624090137),(1064,124826276857169123924754470),(1067,14094708658023879335958),(1068,218254736023556),(1070,1396149973036736534),(1073,6287799535640522323066149486821415),(1074,3383679),(1075,1581152),(1076,2039872),(1077,119307280253012),(1078,119305065365528),(1079,38386973855492675073212436),(1081,6287799535640411633590659214098436),(1082,8620910540316525224013882622099503),(1083,38385793119740276307787796),(1085,1396151622304178214),(1086,38387896287281850947977286),(1087,314473646385412920766806753312),(1088,959372835784204340),(1089,119307280056406),(1091,85772108210197),(1092,11363577191111498047513),(1093,3416405),(1095,2629753),(1099,90170222338100),(1103,544965795038658580),(1106,14093884496543291547703),(1110,38386973832963681350451225),(1111,38387453479834795660148768),(1114,6715317451105015078933),(1117,1387138925356941332),(1118,2039934),(1119,117108257234996),(1121,3137905),(1123,9150274193224595308596),(1124,864776896871931929),(1126,3320765255823988736044),(1138,14093884491596093440062),(1142,3416373),(1154,116010759012502),(1158,19647295310230786880356356),(1159,1387176308752285716),(1163,100615582834820),(1165,38385793119740276106379296),(1167,7822122132367738052740),(1173,1720444882952634419),(1176,1387141674270367780),(1181,11806488200064608370720),(1182,1044961022799618212),(1187,1396149973036736550),(1190,3514711),(1195,11437553318590417379366),(1201,132506184319040),(1203,218254266122244),(1206,11363577191111229612061),(1213,217707194990636),(1214,15503515702),(1215,968374535333134468),(1216,217709342736460),(1219,1107994922022486151),(1220,12986944728738600034329),(1221,2039920),(1222,1144046262788087982),(1225,38387490413869084560539692),(1227,972869339471618183),(1239,8855473099851636269140),(1242,8560320698771720708229),(1243,1843312),(1246,125352446664809),(1248,1144019871287713966),(1260,13208413748962578186278),(1263,314470019275912684102266372134),(1269,15384967400829514850324),(1270,1787959290313760772),(1271,1720444883154198590),(1272,1837530776884428881),(1274,14094708658023879335961),(1275,4685909893919564873760),(1276,1396149973036507155),(1284,13208440776058035019846),(1285,14094708658021262041135),(1286,12987016787981436035104),(1288,1396149973036711961),(1292,118209782145156),(1299,544953148775759880),(1310,13208337187768912502791),(1312,115465402853049207104331808),(1315,115465402853036562720612384),(1318,1441187618108071968),(1319,1720444884026376251),(1321,179776191578188),(1324,762659319474267695125717221380),(1329,69827109249079),(1333,1616826354777866278),(1334,1824027674583752780),(1335,1783495277937418316),(1336,1121517267924459668),(1338,19647332235249081641074710),(1339,107598382910851810973065293),(1345,15385134050510751096882),(1348,1468220762757849127),(1349,10551960984264655446030),(1350,11437445232199360462895),(1352,10330320810210796642311),(1361,100616454529047),(1364,136905708314840),(1365,15680241429891131244592),(1373,7969961822626344386713),(1377,14093884491596093464641),(1388,123709488275589),(1389,9076770979996407218326),(1394,14093884496544365289527),(1398,1387141674270367764),(1399,990910679573217413),(1407,1585336895406874641),(1411,12987016787981905371153),(1415,13577312602188096593959),(1416,1126029663510429853),(1419,9076770979996205965462),(1427,1396185707164639257),(1433,1085495068914892964),(1437,12987016787982039588881),(1438,972894631594533017),(1439,118211795460249),(1442,11806208975238779346969),(1445,1441221704109490201),(1450,11806488200064943972400),(1451,11437553318590417354774),(1452,11437553318590417379350),(1457,38387453493361538668937248),(1458,11806353092076257116189),(1472,137454792704093),(1479,1040435979809603750),(1483,886453928013460644046087569414),(1484,127008962560183),(1486,8302034750497363517593),(1490,572023678968537113),(1491,4464580457792821968916),(1495,544953148775776276),(1511,11363649242107861958661),(1518,123709488275604),(1523,1837521980522930254),(1524,995401077208121372),(1525,9224480048822248685746),(1531,118207768879236),(1534,131956697145449),(1536,14093884491596093440065),(1544,1585320401457225760),(1547,210469454010749894714980565017),(1548,3763342978061292322820),(1556,572010483352567861),(1557,138000991617174),(1558,38387564200851427920691238),(1559,972865490711134353),(1561,2140065532221906542598),(1572,314470926228473254314601037868),(1579,130857387729079),(1583,917600),(1592,7896134314484615553175),(1594,7969961814378463568008),(1596,4686017987456105054233),(1597,13909417040410885677094),(1599,1441221704109391897),(1603,1842007985816510510),(1606,1121523864993980569),(1607,38387453493357689371549721),(1610,34156176249234388490338350),(1613,1720444884026400827),(1618,1441256888481579040),(1621,13208422760010325221414),(1634,125357278396512),(1636,11363649248705133256724),(1641,9076667379610442629270),(1643,12953559092),(1647,14831845404),(1649,139650929770592),(1651,100063075106870),(1658,1819489987679658030),(1661,13134550211474074664996),(1665,1013398437112578076),(1678,1843264),(1683,123707272462390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232023c1b9042d 0x22f43fa4049851a 0x192c00a814280d7 0x1b1c42c88ed1116) (w 0x34c29184bf0d8a 0x6b402486df1302 0x7141574073819e 0x2164476814b087a)) (q (w 0xd7438286c50216 0x260406988cd190e 0x33c1f689f10dbe 0xfb40694077835a) (w 0x1b2203dcb63115e 0x138403880d31556 0x15f403d80718982 0x12243fa80290fe2))) (q (q (w 0x33c0d68049091e 0x1a840a3807a8103 0xccc04040898092 0x2c3c022408180d6) (w 0x133c17a873f04c2 0x30a40bd81b113be 0x5dc27b84c50666 0x32343f7857d012a)) (q (w 0x119403f812b0fe2 0x2043fa87890052 0x1fcc15f85e900d6 0x23b444580148103) (w 0x12fc11386c513da 0x260406988cd0a46 0x123c2448be70dbe 0x305c17d80cf0092)))) (q (q (q (w 0x22200ac28b035a 0x123c244804900e2 0x1984432881c80e3 0x1c6438f87130ac6) (w 0x15f426083ed09d6 0xac400e86d2811b 0x5dc36288ed13d6 0x1b7c4668c870422)) (q (w 0xc9c198808d17ce 0x121c3e8857d00e2 0x6b4067848f0912 0x1304044401d8052) (w 0x33c2478489002a 0x7400ac32d035a 0x7400a87d4803b 0x13dc140897a803b))) (q (q (w 0x1fbc20c86d102ee 0x1fc0f181e500e2 0x1fc43c486b70afa 0x1f1c0ce832d0052) (w 0x1c42608c48812b 0x12241a980490112 0x1ea024c32d091e 0x1c62628c2905ea)) (q (w 0x195c53a80411235 0x160c2c08be7190e 0x12406180d700e2 0xcb4145848f0912) (w 0x7404a87d5033a 0x763f9808100d6 0x7600e86390fe9 0x1cbc3b68a4707a9))))) (q (q (q (q (w 0x1fc3f740418e3e 0x1fc400a85470f12 0x1f1c01488bd0fe6 0x12242628088802b) (w 0x1e240678333091e 0x5464687f300d6 0x743fa86390a8a 0x1b341084015833a)) (q (w 0x1c4424d80410dca 0x5600a87e8803b 0x208a020c16106f9 0x4c402084df0c5e) (w 0x1174205883b15de 0x5624387f5002a 0xc3a020c56d0b61 0x3f42074049802a))) (q (q (w 0x1fc41b406b8c22 0x29c4577862f00d6 0x102c41d813108ba 0x1fd401485db0092) (w 0x5626f8487002a 0x1cc197832500ed 0x1484365404987da 0x1fb2035c32d1086)) (q (w 0x563fa863b002a 0xd7c0eb89b50411 0x13ec0fb8415001a 0x1c60f985e90aaa) (w 0x21a2039c1bb185d 0x1142e34015802a 0x17f419f856702fa 0x2d8c38c87130e36)))) (q (q (q (w 0x7cc419407790fe 0x543fa407180e2 0x15f403b84ea802b 0x13540fa40778a8e) (w 0x118403e407b89a6 0x131411b807680fb 0x15f4262825080ef 0x2262bf87b48103)) (q (w 0x33c0d6833310dd 0x13b425c8048812b 0x50a024c1ad141a 0x1984445838d0462) (w 0x1c7c38a86cd0cfa 0xe2421f40498092 0x5ec39f822c8133 0x2ac102409d8afa))) (q (q (w 0x1924143838f02aa 0x2960718696813f 0x2ae0ce84c50f79 0x55c0a980dd0c91) (w 0x2fdc32481fe8167 0x193205ac0b3024a 0x3162f2838909aa 0x33c040c1970101)) (q (w 0x1fa43f987890fe2 0x11843f6845d0052 0x34e3fa80150fee 0x65c31a80490fb1) (w 0x33c3f980d3002a 0x1e243fa845d0fd2 0x1263fa84610fda 0x1fcc01480f90fe1)))))) (q (q (q (q (q (w 0xc840b540d38fea 0x25a06ec02907be 0x1fbc06e812f0126 0xa43f885db1552) (w 0x1f1a049c63d0fb2 0x1fd43f9809301a6 0x18f404a87d88127 0x12400a80930fd2)) (q (w 0x18bc3fb87f50f12 0x157c3fa40498fea 0x12941d140498092 0x1bfa049c4d500f6) (w 0x67429184cf07da 0x1b0c0f284c50156 0x10d4196806b0d6e 0x6c404b40958a8e))) (q (q (w 0x4ac63a809d0ee6 0x18ec3f680950f8e 0x9d432484650fee 0x1fbc2a3863d0fb2) (w 0xa43f887f300fe 0x1243fa80150c5e 0x340948b16802b 0x1fd431c80148093)) (q (w 0x8642c98054802b 0x179c0f984150a76 0x20c202ac4fb0aaa 0x21f42e385b5129a) (w 0x2a4204ac4bd0702 0x13c36040978356 0x179c2ab81f305ae 0x18f407887d8809f)))) (q (q (q (w 0x1fb43fb87f50f42 0x239204ec7f50c5e 0x21943db86e10582 0x276239809c8157) (w 0x72069c0290fe1 0x1c4c2738c110cee 0x6b402c81690686 0x7606887c7097a)) (q (w 0x15f400e83330b4d 0x34c3f684bd035a 0x1fd43f5809d117a 0xbc200ec6f7002a) (w 0x15143b9822d1186 0x1fdc37c81b10afa 0x192431785c502b2 0x1e2407280ed167a))) (q (q (w 0x1fac069805910da 0x743f687f5013a 0x52200ec6f7002a 0x11cc3f9801d002a) (w 0xaaa00ac7f50c72 0x130430e401d877a 0x315c3ce409d8b02 0x15206ec7ab0f52)) (q (w 0xf6c1d1405580e2 0x13ec2aa84a10212 0x2e6404c851480e3 0x1d6433084fb0aaa) (w 0x1f7204cc74f1116 0x11429540e38c86 0x1afc18140e98a52 0x2f740a640f18dbe))))) (q (q (q (q (w 0x68400a40f781c6 0x1d64366808681f3 0x39404840878be2 0x39622d840b15b2) (w 0x1f5a07ec7350029 0x202a080c7cb000e 0xd52082c827000e 0x24ec4fc8847047a)) (q (w 0x1b34145832d12ae 0x1aec5ac81370d76 0x1f9c00387dc8213 0x201c003881a823f) (w 0x211c486801c824b 0xa2c43a832d16ae 0x2d2a00ec0bb0196 0x140a6412f85f6))) (q (q (w 0xbec41e8b548263 0x4b414e8cd2826f 0x46439041478bd2 0xb0a08cc01503da) (w 0x65c33980dd062e 0x262410b40dd8642 0x37414581190246 0x27c42bd89ef0ee6)) (q (w 0x2cec13885af0b56 0x1d34432843314da 0x1d543a187570e36 0x13e434e80150bea) (w 0x1a2c34a86a50d3e 0xfc43f240dd92f6 0x17d43ab871b01ba 0x1d3443287b9002a)))) (q (q (q (w 0x16ba06ec0150bea 0x892091c43303fa 0x10242df861b0756 0x19ac4a38123072e) (w 0x400d82710846 0x72c0cf816d0006 0x85c063889f0466 0x198435d828b0232)) (q (w 0x1d0c3a7888b0eb2 0x1bc400a85f50eaa 0x1a54352869f09f2 0x1fc2001c97b0d16) (w 0x16743e38cc500aa 0xe06e80030c32 0x331462b86431029 0xcdc52741198f8e))) (q (q (w 0xc07e81190af6 0x17d43a6886501ba 0x131438e4003802a 0x542fa874d10ca) (w 0x48e00180dd8b06 0x26343e38b991989 0x48c07e81190b2e 0x18642ce80030476)) (q (w 0x1aec439827a8007 0x46600a85f50eb2 0x48e64a89f10b5d 0x52e14682f90555) (w 0x1a7c34e8a6d02dd 0x31c0d182cd0296 0x65c085813c818f 0x85c15881c90dde))))))) (q (q (q (q (q (q (w 0x1d5c38d80c70cfa 0x542fa87590cc2 0x1d3443287b90297 0x53e00a85f50006) (w 0x25c1d9803d011d 0x9c40d58b0700ba 0x19f446689f10246 0x1d5c38d87590cde)) (q (w 0x1a7c2fa87550e86 0x60a01ec6950d4a 0x42c0a0847d006a 0xf425b81971096) (w 0x1a1433e869d0caa 0x17d43ab871b0eb2 0x32c05d87b9007b 0x1d344328581029e))) (q (q (w 0x17600a85f50006 0x1984155828d0295 0x23e00a85f50eb2 0x2c1c13885010b55) (w 0x28c38886a70b7e 0xaa430e84b714da 0x1d3c01e828d0bfa 0x33c3aa87430a06)) (q (w 0x11c04780bb0196 0x19843ab871b018e 0x17d43a688650eb2 0xb8c112403d802a) (w 0xfb4261809d1676 0x219402e803d0982 0x1d0c3ab871b0e9a 0xc00a85f50eaa)))) (q (q (q (w 0x24ac2658c94807b 0x1d643308bcf0e0e 0x17d43a688650e9e 0xd40a04047802a) (w 0x1fb201ac8590302 0x38c403405d81ee 0x2dc067805c811f 0xf601e886680bb)) (q (w 0x1c942b28a770b51 0x25e3aa87430e9e 0x2f3c26882b501e1 0x1d64330867d0556) (w 0x17400180150bea 0x16cc2fd8623012e 0x37425d833f0b6e 0xc01e82150b06))) (q (q (w 0x542fa874d10ca 0x4600881008007 0xf6047800719c5 0xe3ec80030325) (w 0x255a02ec54f0029 0x1fba047c32d10c6 0x216204bc7c718ae 0x4f404b8333008e)) (q (w 0x198415687f10cfa 0x15ec00a85f50eb2 0x3943f640478b02 0x2763d087e90f8e) (w 0x243a023c195008d 0xccc42c861f0026 0x198433e813d05ce 0x17d43a688650eb2))))) (q (q (q (q (w 0x23c0238195002a 0x198435d82ad12f6 0x4e00a85f50eb2 0x57a023c32d0231) (w 0x36401ac0350996 0xccc17a82a712f6 0x19fc32a80971696 0x1a1433e86cd0422)) (q (w 0x21943a787250eb2 0x3e43f885f50e9a 0x4c06580bb008e 0x188a023c195002a) (w 0x1a1433e8333006a 0x21942bd8c9b0eb2 0x65400a85f50e9a 0x1a744bd867f0caa))) (q (q (w 0x2ec023857b1936 0x219407c80130196 0x4e00a85f50e9a 0xd63fb80070fd5) (w 0x2932009c0150026 0xc0098269032a 0x542fa87590d9a 0x4e20d87e08007)) (q (w 0x11e3ec835b0f8d 0x3f4023841b0fb9 0x4e00180130fe6 0xf204bc8670fb1) (w 0x1fac08f835b0022 0x543f98013020a 0x17462f40118006 0x20aa001c0110006)))) (q (q (q (w 0x52008c80d000e 0xc009c7eb004e 0x13ec03287c68007 0x15143ec89bd00aa) (w 0x16742f285f1000e 0x2c9c023405d802a 0x542f887590d76 0x28e20d87da80cb)) (q (w 0xc02e80650fe5 0x542f8825f0fe2 0x211c156813a80bb 0x1aec19689570212) (w 0x3c52c40658cc2 0x58c144868b001a 0x134c30080b112f6 0x33c44480990476))) (q (q (w 0x25f404e81f7082a 0x26f427d80650f8e 0x1c2a2859d0a9a 0x17942f887590cc2) (w 0x1f6407c87a119be 0x26dc00a87ed0c86 0xc3f8805d0fda 0x3e31f8bfc8007)) (q (w 0x5400380030fed 0x44430740038fd6 0x5404d800280bb 0x1c39887f68007) (w 0x6dc3d04065802a 0x28643f283410a6a 0x15ac5fe800b0206 0xd1420d80550fda)))))) (q (q (q (q (q (w 0x1f1c3ec80470c86 0x1fdc2f887570e36 0x1b340978015000e 0x1fdc10f85f10eb2) (w 0x1fc40328015000e 0xe00a805d0006 0x5f460884a91511 0x65c262821b092a)) (q (w 0x1c35c87f70836 0x1c9c28f87eb0fb2 0x1d5c38d874d10ca 0x11e00180150be2) (w 0x46c18483c70145 0x1400f8587097a 0xc023843500b2 0x92c00a4047802a))) (q (q (w 0x1fdc023c04700ab 0x5202ec015000e 0x7c2c340658aa2 0x5402e804700ca) (w 0x10c2b889d8808f 0x4c202ec015019e 0xf408f409980b2 0x26e2348014807b)) (q (w 0xe6c2fd8a831149 0x161429283fb076a 0x1d3443287510e9e 0x1d6435d89570516) (w 0x188c2d983ba813b 0x2c61968ae50cea 0x15a404e81a90cc5 0x5c24b80b10afa)))) (q (q (q (w 0x1b6c372801b179e 0xab467a8c870caa 0x2bb443a89f9108e 0xcb409b801d1176) (w 0x1aec36687550516 0x1c9c3ac86610cfa 0x17bc3a68865086a 0x9ca00bc015012e)) (q (w 0x17c1998c7f10a2 0x16141c2401b8286 0x6a00ec0e9172e 0x1b340008c33032a) (w 0xab434a86a50cfa 0x17bc3a687590cc2 0x1c3c2964001802a 0xa3c32a804301b6))) (q (q (w 0x1a1c0008a590b76 0x1c9c33e869d0ca6 0x1d6433082ad0e9a 0x31e2000c0150bde) (w 0x1d6433080010f36 0x72000c0150bde 0x1a54346869d0db2 0x26c00b80008037)) (q (w 0xbec33a401d812e 0x20044d78c0109a2 0x2f741998b4b0c7e 0x147c00e80b70fda) (w 0x219439387590d9a 0x10d400a85ef0e9a 0xe44ec401d812e 0x1d6433e8043027e))))) (q (q (q (q (w 0x6c51e874d0e4e 0x1d6433082ad1992 0x17bc3a684350e4e 0xe627b8015012e) (w 0x1b5467d83af0a0d 0x2d2c27b8cf5054e 0x1b3400e80390196 0x17bc3a787250eb2)) (q (w 0x25c04d8017002a 0x31e200bc003008e 0x1d3443287270482 0x5200ec0150bde) (w 0x332400d4039876e 0xe400084f700ba 0x7400b80cf1112 0x19f40238097086a))) (q (q (w 0x1d3439387590cc2 0x600a80030bde 0x5404b8ba50fd5 0x317a000c0470002) (w 0x54000854b008e 0x11043f540018006 0x289a001c015004e 0x1b340ca8baf0462)) (q (w 0x19843a7888b0cfa 0x33c00a85f10eb2 0x11c00080970006 0x1ec400387a48003) (w 0x5e00f88048007 0x2c2000c0010f11 0xec3f5401b826e 0x304000801517fa)))) (q (q (q (w 0x31c4027401d802a 0x2e6417683e1101a 0xe600085e718ae 0xe440a863f1049) (w 0x26f400a401d803a 0x179c17687ea8077 0x167401d83d10002 0x5200ec015003a)) (q (w 0x24a007c7ed001e 0x10e356807509a6 0x4ec29d857b0669 0x4dc4ab884703c2) (w 0x1aec3308865008f 0xcb43ac874d0d9a 0x1f4c32187e30be2 0x1c27d863f0022))) (q (q (w 0x185a027c5e5002a 0x24c4179808b0696 0x1f7c0e186610c06 0x3d433d8759043a) (w 0x17c4057856d0c82 0x179402788170f9a 0x400a84fb0fd6 0x1fc4007801d0a8a)) (q (w 0x168c19a808e801f 0x21dc421886504d2 0x35417e86a906a6 0x1134059405d92da) (w 0x1d627980c504ba 0x1e840da807119be 0x179427d854500ba 0x1fa43e380070fee)))))))) (q (q (q (q (q (q (q (w 0x42ce87ed0086 0xec3f58097002a 0x40078883003a 0x54007859d07a2) (w 0xd6400487ac801f 0x1e4c19080910746 0x4ac48282d11066 0x4231840703e6)) (q (w 0x5fc37540098bca 0xdb460c8a0b00f2 0x1eb459f8801022e 0x255c04d8b59108e) (w 0x219400487d3065a 0x1b3435d86611116 0x17bc3ac874f0e9a 0x2600a80110002))) (q (q (w 0x46212804d18e9 0x18fc40f80090705 0x1fb43f887eb001e 0x438580b28013) (w 0x2aec04f82d0803b 0x4ac41980730b42 0x118c00a800703e6 0xd443e3803b8002)) (q (w 0x1fac3f880090b3a 0x3c04d87a0809b 0xab441a808e80bb 0x54c0ba80b70966) (w 0x2d64081800102a2 0x1740da86070ee6 0x1984432804d026e 0x1d643a686cd0d76)))) (q (q (q (w 0x2400787f10bde 0x543f5800108c6 0xec0de80108013 0x3472008c00108c6) (w 0x263f680130012 0x1fc42aa8039009d 0x59a01cc0090fd6 0x1e741b888b50932)) (q (w 0x12ac03a403b86a2 0x1f24038803b036a 0x15542318015000e 0x10c27d80110bca) (w 0x1d64330874f0002 0xec19680468077 0x1b3435d866110ca 0x1c2f787590e9a))) (q (q (w 0x13ec2f28555002a 0x11e05a80008077 0xe8c1b383ff0ebd 0x22ec0e1893d0a32) (w 0x13627d800108c6 0xcf425980790231 0x3546818be909e6 0x128402680c301ae)) (q (w 0x17942aa846300e2 0x222c3ac866109f6 0x17bc3a688650e9e 0x53400a80111a4e) (w 0x1fac01d80010086 0x3c00480390b3a 0x84a01dc7f10c86 0x211c42e813b022e))))) (q (q (q (q (w 0x17943ae887b0c5a 0x16740088101000e 0x1aec330803d002a 0x13ec2f687590d9a) (w 0x1fac01d81050aaa 0x13fc00780150072 0x52004c7ed0012 0x14c004400f800a)) (q (w 0x1400b40118c32 0x5400480590022 0xe633880008023 0x2421a80110c1d) (w 0x15401a4011802a 0x1428f8011002a 0x284155403b802a 0xf600081350552))) (q (q (w 0x4a021c45f008d 0x1972009c015000a 0x17c424387570e36 0x1a8c2eb8047885a) (w 0x2cfc22f840b0f3e 0x4400a80010fba 0x3c009803b0a3e 0x6cc0218064801f)) (q (w 0xee3d0800f0002 0x11442eb80470029 0x44032845f0816 0x400780130a3e) (w 0x2c0a4800f8076 0x54007851f0022 0x210443282e4801f 0x1efa008c74d18f6)))) (q (q (q (w 0x522009c73b0872 0x28f432a403b80ca 0x88434e8243038e 0x2d9405f835d0646) (w 0x1b3459f8003034e 0xa2c546874d0e4e 0x2bb400c86bb104e 0x117c08f87991262)) (q (w 0x1d64330840b0002 0x40400780070bde 0xe00a803b086a 0x2dc0018bdd0249) (w 0x117c08f879915da 0x10d4080840b0002 0x1c2f787590cc2 0x259a001c0150076))) (q (q (w 0x45c1358981038a 0x304442385851326 0x1af43dc88570ce6 0x1e7c015833d098a) (w 0x1f141458249167e 0x1aec3aa80010fc2 0x1d3443287590cc2 0xec2f787570e36)) (q (w 0x97c0018015001e 0x6600180150bde 0xae31f83910fc5 0x117c00a87c50fbe) (w 0x18fc3d640438002 0xf40458001167e 0x26c5ac806b108e 0x1aec3a6828b065a)))))) (q (q (q (q (q (w 0x542f787590cc2 0x24000845f082e 0x173201ec03b086a 0x24021803d167e) (w 0xec21a80010032 0xea001c003002a 0xe00a80030016 0x1b3462f857d0035)) (q (w 0xa2c43a88650cc2 0x1c9c21a80030012 0x1d6435d87550e9a 0x6600a803b0bde) (w 0x11427983eb0591 0x21443168c9b0966 0x339c2be8c010f7e 0xccc3ce84ab036a))) (q (q (w 0x243ac86cd08d2 0x10d42f7874d10ca 0xec3e68463002a 0x6600180190002) (w 0x43ef84630055 0x5401d84350012 0xd400180190f8a 0xe00a803b086a)) (q (w 0x154004854b18bd 0x54001803b086a 0xec00387f70fb2 0x121c2584003802a) (w 0xe4037818b085a 0x1314162810302aa 0x175c205828b067a 0xec005845f08a2)))) (q (q (q (w 0x1aec38d8001002a 0xc2f787590eae 0x3c00a86b9002a 0x9c01d40098006) (w 0xc4338009002a 0x144401640038f8e 0xd341be81c104ee 0xa6c411842b01da)) (q (w 0x261c24184370d82 0x1a2458b805703e2 0x1a5c1b4853115b6 0x2c22f840b0072) (w 0x54003800f09be 0x4001812b0bd2 0xa4c32440078076 0xc09585e9001e))) (q (q (w 0x72004c03b0002 0x1c44187ed036a 0xc01d84350002 0x1e843a48014800f) (w 0x5401380070fb2 0x2463a40078076 0xc01d8001037a 0x2c3f64009800e)) (q (w 0x2c22f80a48017 0xec0078001002a 0x22001c0070006 0x401d800308c6) (w 0x11c43bf80488003 0x102c22f88bf03aa 0x14f40ec800106f2 0x176c0df40038002))))) (q (q (q (q (w 0xc7458840078002 0xc2a840098002 0x21ac55487f48007 0x22fc20b81d50efe) (w 0xd82001c0030002 0x17e4005c21d0002 0xf3c14f80af0a26 0x3e00085e509f6)) (q (w 0x22b4196829108a9 0x1ac200ac1ad022a 0x40c36540198afa 0x15f4196874d056e) (w 0x7600187888037 0x9e16e85530a4d 0x403084290575 0xbcc44788488057))) (q (q (w 0x1e8409080b90056 0xb1c2e485d10012 0x156c0078b330fda 0x740ea863f0ada) (w 0x260008005006a 0x1401a83f90fd9 0x1fc400d85f4801f 0x1ec16d85e507a2)) (q (w 0x2f74253845b01ce 0x1401a800f09be 0x25a007c0010fe6 0xd4004800f07f2) (w 0x9a004c01d000a 0x154400487c70002 0x1d145518ba68013 0x9e4c587f4801f)))) (q (q (q (w 0xae00481610fe9 0x1c02004c0090fe9 0x149c12d83e504b2 0x7542ee82950bb2) (w 0x21a2016c0010aba 0x1fc43f687c701a2 0x74001802d0052 0x2431d802b0fd6)) (q (w 0x2042001c009117a 0x7c4103820b0e8e 0x45c0826c8013 0x16b41f58228803b) (w 0x11fc06f80410f16 0x9e40258207001a 0xf9418580b7005e 0xb1c213844306ce))) (q (q (w 0x754001856d1666 0x7ea015c0010ab6 0x191a016c00d00da 0xae26f83510056) (w 0xc015801f0fe9 0x1e3403187dc8057 0x18c3ec402f8002 0xae3c4802b0002)) (q (w 0x109c033815b07c9 0x156c33d8b33005a 0xb600081d5112e 0x2ccc18e85c90039) (w 0x42ad81d50ada 0x7c00a88048073 0x124c3ab401580b2 0x1f243eb850b0be2))))))) (q (q (q (q (q (q (w 0x9ca00ac01f002a 0x2f40f4805f0afa 0x2f9c34789670d4e 0xb7c5208a6f14da) (w 0xc141708133066a 0xee0008223091e 0x54167824b0201 0x2eba00ac02b0006)) (q (w 0xaf405b810d032e 0x7541fc87e719ae 0xac0008003003e 0xaf200ac7c7002a) (w 0x543fa402b8672 0xf600187e8802b 0xae00080030055 0x1643f5807f0f11))) (q (q (w 0xaa020c015007a 0x10e00081d50aba 0x42e080eb0045 0xd9c42787a08047) (w 0xbcc309831d0a3a 0x10c01e88bd0002 0x10400a81d50aba 0xc7201ec7c70002)) (q (w 0xf443440418002 0x18fc3c74015802a 0xae2016c015005a 0x40ef403d8002) (w 0x11600082ba8087 0x37a023c0010579 0x407340498002 0x13600080ee8097)))) (q (q (q (w 0xa52027c00101f5 0x414b40538002 0x15e0008cd680ab 0xe7202ec001118d) (w 0x41ec405f8002 0x19600083e480c3 0x119a035c00107dd 0x4235406d8002)) (q (w 0x1c6000847e80df 0x12d203ac00104a9 0x429f40798002 0x22e000855880f7) (w 0x166a047c0010af1 0x42fb40918002 0x25e00082a48127 0x189a04dc00101e5))) (q (q (w 0x40fc409d8002 0x2860008552813f 0xa8a052c0010159 0x432d40ad8002) (w 0x2ce0008880815f 0x3aa05ac00109e1 0x445f40b98002 0x2f6000864e8177)) (q (w 0x13a205fc0010a91 0x40ea40c18002 0x18e00080628187 0x1cda062c001074d) (w 0x41a740c78002 0x33e00081dc8197 0x1a2068c00103a5 0x40e640698002))))) (q (q (q (q (w 0xc6000803081ab 0x225a042c0010109 0x410140d78002 0x36e00085d881b3) (w 0xc4a06ec0010a4d 0x402840df8002 0xde000803680a3 0x10c2071c00105b9)) (q (w 0x416c40e58002 0xb601687f28003 0x20c2aa86130055 0xbcc00e402b8186) (w 0x2ccc3d385c9168a 0x1b34061855b0072 0x17c43a7888b0eb2 0x206c196856d0ff6))) (q (q (w 0x258c00a8003003e 0x540168817002a 0x206431c8816803b 0x18fc00ec015003a) (w 0xe409a80868073 0x20a2016c02d06a2 0xe400e802d00fa 0x7601c801d0706)) (q (w 0x7440680030f81 0x54673401d8072 0x543f6401d803a 0x1f64441801a805b) (w 0xb432184350f12 0x742ce83d10bde 0xae01587f1002a 0x18ec3cb807f0fe9)))) (q (q (q (w 0x62015c02d0056 0xac00e859d07a2 0xf440a285f48033 0xae015801d0b3a) (w 0x6401586430fc1 0xb403e87f5005a 0x87402a80448033 0x7bc00583a28057)) (q (w 0x179429c853b0712 0x1c40f7802a8017 0xac08784148057 0x1c0c2f280f50016) (w 0x145c1df837b004a 0x167430c80030186 0x13ec2aa80c1003a 0x29ac655400b8032))) (q (q (w 0x120200cc7290b6e 0x132c246840302ba 0xc37d401d8bf6 0x200a005c00b083a) (w 0xd43fa4017802e 0x2c00b80590016 0x18bc40d40178006 0x5600a80170016)) (q (w 0x5c00a86370fed 0x22005c7c70016 0x20043c580b50ab6 0x37406d80c30006) (w 0x156c3ca40098016 0x1fac2f485a10e02 0x1940f5800900b2 0x2c06d80c300a6)))))) (q (q (q (q (q (w 0x560f587008013 0x156c59980650b86 0x30c02980031002 0x19200bc00b01b6) (w 0x962ad8015802a 0x36c06180531052 0x329416a402b8016 0x2ebc3ac81030d9a)) (q (w 0x36c17980530be2 0x2c03480dd016e 0xac2ae8014805b 0x30c02985e9005a) (w 0x1074004800b01b6 0x35c0064009802e 0x5600580c30116 0x14c02b80250fc5))) (q (q (w 0x2400580db0186 0x17a403787dc804b 0x30c0058059004a 0x9ba004c0170012) (w 0x1ac1698a190042 0x30c029806503d6 0x2c2f480dd01b6 0xb4c357826e802f)) (q (w 0x30c02981eb00d6 0x8600580dd01b6 0x245c03382530409 0x7ac061808b002a) (w 0x3c3c540158016 0x1774401854b002a 0xbcc03281eb0042 0x2406e80b701b6)))) (q (q (q (w 0x2c05287ff00d2 0x5c20e40098006 0x1bc25140098012 0x24061800b0006) (w 0xfe44074003802e 0x2e1fc87c88013 0x3e04e80750019 0x5602780d10079)) (q (w 0x2864006804b013d 0x17a402980e3002a 0x1fd412587ec802b 0x35410e40178fb2) (w 0x12403c804705d6 0x32010c0df001a 0x82012c09300be 0x21400080e31382))) (q (q (w 0x8603187888003 0xae00680d1008d 0x3a016c09d0142 0x3e02980e300ae) (w 0x8400783f90f8d 0x9448f4039802e 0x1b401b807519a6 0x18c02985e901c6)) (q (w 0x2f4015404580ae 0xe4022800a8057 0x32005c0170042 0x38c06a80d1028e) (w 0x11e05b80c68073 0x6340708baf0512 0x1aec04b87a7021a 0x3c3e685f10eb2))))) (q (q (q (q (w 0x2c3fd80630f1e 0x8400b400b802e 0xe4037400f87f2 0x105c02287c68043) (w 0x3e00b800b001e 0x134426580470631 0x27d406482890b7a 0x1aec086833d1422)) (q (w 0x21943a7888b0eb2 0x18c3c785f10e9a 0x2e00b800f0016 0x3c00580210f99) (w 0x24403400b802e 0x5c1a8800b005e 0x122c39e89808013 0x1f0c1f683f10e9a))) (q (q (w 0x13dc2be80770bda 0x190440580ff101a 0xdc01683450dc6 0x2cc3d281a300ae) (w 0x14c1a8802f1012 0x2bfc3bb400f8006 0x190440680570586 0xe62010c037068a)) (q (w 0x1d5c38d80210ca2 0x1fe4320880d0f66 0x201c00487cb001e 0x5c30c800b1012) (w 0x25fa004c7f50006 0x2f4030809101a2 0x1fba005c5db01c6 0x1a14545400f8006)))) (q (q (q (w 0x2243b684c107a6 0xbfc17b8a090162 0x40c0f1860b0dea 0x15f41ef84f70032) (w 0x9c3f887a1065a 0x17ac01487890f8e 0x1e1c177854508ba 0x1fac04b8007001e)) (q (w 0x1fac00a87d90012 0x119405c80ca800f 0xec1ab40178bb6 0x1c6c3b481071276) (w 0x1bd436686bb0cfa 0x334397872d0e56 0x123c046869b0dae 0x640f18169090e))) (q (q (w 0x6b44fb85470afa 0xcc3f48329065a 0xac00b87890fe6 0x1c00780410126) (w 0x1f1c00487eb0c72 0x243f586190016 0x1f6400480290fe2 0xe1400e8a528017)) (q (w 0xf0c56184cf0eca 0x1c4c3918267098a 0x13dc01981290d96 0xf5a00bc1a70a8e) (w 0xa2416581c103c2 0x55401e80650206 0x13406880df02b2 0x151c1968017001a))))))))) (q (q (q (q (q (q (w 0xc3c3f4857d001e 0x119400587a1000e 0x1fac37e80d904ea 0x43e340178012) (w 0x18643f98789002e 0x243f585db0c72 0x600480290fe2 0xc3c3f888870101)) (q (w 0x18e43f981350fd2 0x2400380010052 0x63f687d90016 0x4004835110d1) (w 0x1e09580908003 0x42004c46d0001 0x200c25185f1065a 0x2400084bd086a))) (q (q (w 0x1002005c00100b2 0x1ffc2f8832d0aae 0x421a88030946 0x402c800b0012) (w 0x19e2005c001049e 0x23c072891710d6 0x1e5c401805d0faa 0x2c000805908ae)) (q (w 0x7c4032802c8017 0x1504005401183d6 0xc2005c98b0002 0xfc0c4401781ca) (w 0x34404d40198cda 0xc37c807b0b8a 0x8611a8796803b 0x2c00286411051)))) (q (q (q (w 0x16405140278002 0x9c000800b06a2 0x323a005c00b0c8a 0x6b408a88ad045e) (w 0xcb40058001097a 0x2c2ce8646804f 0x127441040298c32 0x197c089402b8006)) (q (w 0x30b447281e70ece 0x5bc0818018805b 0x1e8406c81a702aa 0x1e2404b80bb003a) (w 0x78c3b687130d0a 0x21b404a80ab023a 0x151c2be839f11ca 0x105c2f58001097a))) (q (q (w 0x1f64069832d0016 0x1f6200cc029001e 0x1f1a00cc019004e 0x17ac3c4886d002e) (w 0x9140c44017882e 0x1a4c3b6802d0d0a 0x40c0b78c2d11ca 0xb4c16b87130642)) (q (w 0x14c2ee80110686 0x151c04b87c70f42 0x232406984bd001e 0xa400c8017012e) (w 0x2005c0010016 0x2e00580018152 0x4005863d0011 0x6d401140018fda))))) (q (q (q (q (w 0x2004c4630126 0x7cc5f5400b936e 0x104c09688331856 0x38c01b8075001a) (w 0x3e00180530bd2 0x3a008cd1d0001 0x1ca00bc06907e6 0xadc3bb878d0206)) (q (w 0x42f787630036 0x6600585470afa 0x43f580090f41 0x31429b40098f12) (w 0x1dec17980bf00e6 0x20844de87630eb6 0x423183330016 0x64239401b8006))) (q (q (w 0x4231818f0666 0x1df427781748033 0x4a4033807302ae 0xbcc06280df001a) (w 0xccc00587630eb6 0x64239800108c6 0x63c00087eb0036 0x642a684728033)) (q (w 0x1fac0c7800b0036 0x243e387890002 0x2e7427789968013 0x2b402680af001a) (w 0x17a4095800700a2 0x1fac000861908c6 0x5a003c00906a2 0x1e343c887970a9a)))) (q (q (q (w 0xc004800b000e 0x1f3a003c0010c76 0x1a001c003059e 0x17bc3ac86cd024e) (w 0x2c00380030a9a 0x3a001c7f50f8e 0x326c0744009905e 0x15f427b87530f76)) (q (w 0x2194393874f0e4a 0x17bc3aa87430e9a 0x2400340178016 0x6644780098006) (w 0x4e4068805b04dd 0x1ac16981031432 0x200c03287af03d6 0x38c00a800f004a))) (q (q (w 0x192c2f4805306a2 0x1c00c80090d8e 0x18ec00040038006 0xe00887eb0006) (w 0xadc19680130e99 0x15f42a680030bde 0xac00080990016 0x1e2f58003086a)) (q (w 0x17bc3ac86cd002d 0x17ac015854d00d2 0x10d400383090016 0xc00080990006) (w 0x265318002800f 0x340678ba50041 0xbcc0218075014e 0xb5c03483210e8a)))))) (q (q (w 0x40f98099171e 0x2c2f5802b0a9a 0x2418485e700a6 0xc21a80070c1e) (w 0xd4000c00108e6 0x600087f68007 0x400f80050005 0x18bc00040038fea)) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h122 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2711094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1025 84),(R u57 Z2067 57),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z300,(R u84 Z1221 84),Z2299,Z3449⟩,⟨Z510,Z1517,Z2548,Z3719⟩,⟨(R u15 Z745 15),Z1782,Z2814,Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4145,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),(R u126 Z2358 126),Z3540⟩,⟨Z532,Z1553,Z2600,Z3774⟩,⟨Z789,(R u101 Z1895 101),Z2865,(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z466,Z1358,Z2390,Z3613⟩,⟨(R (R Z590 u28 28) u44 44),Z1580,Z2645,Z3827⟩,⟨(R Z827 u79 79),(R u101 Z1938 101),(R u121 Z2935 121),Z4047⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u85 Z1170 85),Z2255,Z3339⟩,⟨Z489,(R u21 Z1456 21),Z2437,Z3663⟩,⟨Z650,(R u128 Z1642 128),(R Z2694 u100 100),Z3880⟩,⟨Z936,(R u101 Z1996 101),(R u121 Z3037 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1038 84),(R Z2086 u33 33),(R u121 Z3150 121)⟩,⟨Z336,Z1235,Z2330,Z3489⟩,⟨Z516,Z1532,(R Z2565 u58 58),Z3735⟩,⟨(R u15 Z749 15),Z1808,(R Z2829 u53 53),(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4162,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z2161,(R u128 Z3247 128)⟩,⟨(R u65 Z437 65),(R (R Z1310 u28 28) u58 58),Z2370,Z3563⟩,⟨Z547,Z1558,(R Z2615 u59 59),Z3787⟩,⟨Z794,(R u37 Z1907 37),(R Z2880 u64 64),Z3953⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),Z2205,Z3317⟩,⟨Z472,(R (R Z1366 u28 28) u59 59),(R u15 Z2395 15),Z3617⟩,⟨Z600,Z1592,Z2649,Z3835⟩,⟨Z903,(R u37 Z1960 37),(R u121 Z2939 121),Z4054⟩⟩,⟨⟨Z178,Z1191,Z2262,Z3353⟩,⟨Z496,(R u85 Z1482 85),(R Z2459 u64 64),Z3670⟩,⟨Z671,Z1729,(R (R Z2775 u53 53) u62 62),Z3884⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z2000 101),(R u121 Z3041 121),(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u121 Z2102 121),(R u128 (R u126 Z3198 126) 128)⟩,⟨Z391,(R u57 Z1248 57),Z2342,Z3505⟩,⟨Z520,Z1538,Z2583,Z3756⟩,⟨(R u15 Z781 15),(R (R Z1813 u97 97) u100 100),Z2850,Z3932⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),(R Z2168 u122 122),(R u128 (R u126 Z3292 126) 128)⟩,⟨(R u65 Z447 65),(R (R Z1314 u28 28) u58 58),Z2377,Z3572⟩,⟨(R Z560 u79 79),Z1562,Z2630,Z3800⟩,⟨Z814,(R u37 Z1913 37),Z2908,Z3960⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),Z2218,Z3322⟩,⟨Z476,(R Z1388 u92 92),(R u15 Z2402 15),Z3632⟩,⟨Z613,Z1606,Z2674,Z3860⟩,⟨(R u84 Z922 84),(R u37 Z1970 37),(R u121 Z2943 121),Z4058⟩⟩,⟨⟨(R Z189 u100 100),(R Z1203 u20 20),(R Z2271 u100 100),Z3412⟩,⟨Z500,Z1496,(R u128 Z2480 128),Z3696⟩,⟨Z699,(R (R Z1735 u33 33) u36 36),Z2792,Z3903⟩,⟨(R u84 Z970 84),Z2025,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z2124,Z3211⟩,⟨Z402,(R u121 Z1271 121),(R Z2353 u62 62),Z3521⟩,⟨(R u15 Z525 15),Z1543,(R Z2591 u122 122),Z3761⟩,⟨(R u15 Z785 15),(R u37 Z1879 37),(R Z2855 u117 117),Z3939⟩⟩,⟨⟨(R u1 Z91 1),Z1128,Z2188,(R u128 (R u126 Z3301 126) 128)⟩,⟨Z460,(R (R Z1338 u92 92) u122 122),(R u15 Z2386 15),Z3578⟩,⟨(R Z586 u28 28),(R u15 Z1570 15),Z2641,Z3823⟩,⟨Z820,(R u101 Z1934 101),(R u57 Z2926 57),Z4040⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2222,Z3328⟩,⟨Z481,(R Z1392 u92 92),Z2420,Z3645⟩,⟨(R Z617 u92 92),(R Z1630 u64 64),(R u84 Z2682 84),Z3864⟩,⟨Z926,(R u101 Z1985 101),(R u121 Z3027 121),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨Z288,(R u84 Z1215 84),(R u37 Z2281 37),Z3434⟩,⟨Z504,Z1506,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3708⟩,⟨Z720,Z1758,(R Z2802 u117 117),Z3909⟩,⟨Z982,(R Z2034 u36 36),Z3105,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1031 84),(R u57 Z2070 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R Z323 u5 5),(R u84 Z1225 84),(R u101 Z2304 101),Z3460⟩,⟨Z512,(R Z1524 u62 62),Z2557,Z3721⟩,⟨(R u15 Z746 15),Z1785,Z2815,Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z415 1),Z1288,(R u126 Z2361 126),Z3545⟩,⟨Z541,Z1554,Z2604,Z3775⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2866,Z3950⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),Z2198,(R u128 (R u126 Z3306 126) 128)⟩,⟨Z469,(R (R Z1363 u28 28) u59 59),(R u15 Z2391 15),Z3614⟩,⟨(R (R Z591 u28 28) u44 44),Z1583,Z2646,Z3829⟩,⟨Z883,(R u101 Z1941 101),(R u121 Z2936 121),Z4049⟩⟩,⟨⟨Z172,(R u85 Z1171 85),Z2256,Z3341⟩,⟨Z491,(R u21 Z1462 21),Z2439,Z3665⟩,⟨Z651,(R u128 Z1648 128),Z2753,Z3881⟩,⟨Z954,(R u101 Z1997 101),(R u121 Z3038 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 Z1039 84) u92 92),(R u121 Z2093 121),(R u128 (R u126 Z3186 126) 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1239 57),Z2333,Z3491⟩,⟨(R u15 Z517 15),(R u126 Z1533 126),(R Z2566 u58 58),Z3742⟩,⟨Z777,Z1809,Z2838,Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4164,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R Z2164 u122 122),Z3252⟩,⟨(R u65 Z440 65),(R (R Z1311 u28 28) u58 58),(R u126 Z2371 126),Z3564⟩,⟨Z548,(R u15 Z1559 15),(R Z2616 u59 59),Z3789⟩,⟨Z795,(R u37 Z1908 37),(R Z2881 u64 64),Z3954⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),Z2211,Z3318⟩,⟨Z473,(R Z1367 u59 59),(R u15 Z2398 15),Z3618⟩,⟨Z606,Z1597,Z2652,Z3854⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1961 37),(R u121 Z2940 121),Z4055⟩⟩,⟨⟨(R u84 Z179 84),Z1196,Z2265,Z3359⟩,⟨Z497,(R u85 Z1487 85),(R (R Z2460 u44 44) u64 64),Z3674⟩,⟨Z678,Z1730,(R (R Z2778 u53 53) u62 62),Z3885⟩,⟨(R u84 Z967 84),Z2011,Z3052,(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u121 Z2106 121),(R u128 (R u126 Z3199 126) 128)⟩,⟨Z396,(R u57 Z1251 57),Z2344,Z3506⟩,⟨Z521,(R u126 Z1539 126),Z2586,Z3758⟩,⟨(R u15 Z782 15),(R (R Z1814 u97 97) u100 100),Z2851,Z3933⟩⟩,⟨⟨Z88,(R u85 Z1109 85),(R Z2169 u122 122),(R u128 (R u126 Z3293 126) 128)⟩,⟨(R u65 Z449 65),Z1331,Z2382,Z3574⟩,⟨(R Z564 u79 79),(R u15 Z1563 15),Z2632,Z3810⟩,⟨Z815,(R u37 Z1914 37),(R u57 Z2923 57),Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2219,Z3323⟩,⟨Z477,(R Z1389 u92 92),Z2409,Z3635⟩,⟨(R Z614 u92 92),Z1609,Z2675,Z3861⟩,⟨(R u84 Z923 84),(R u37 Z1971 37),(R u121 Z2944 121),Z4061⟩⟩,⟨⟨Z284,(R Z1205 u20 20),(R Z2274 u100 100),Z3417⟩,⟨Z501,Z1500,Z2483,Z3703⟩,⟨Z700,Z1755,(R u126 Z2796 126),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u84 Z971 84),Z2026,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4110 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z2135,Z3226⟩,⟨Z403,(R u121 Z1274 121),(R Z2354 u62 62),Z3522⟩,⟨Z528,(R u126 Z1544 126),(R Z2592 u122 122),Z3762⟩,⟨(R u15 Z786 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2856 u117 117),Z3944⟩⟩,⟨⟨(R u1 Z92 1),Z1129,(R (R Z2191 u44 44) u59 59),(R u128 (R u126 Z3302 126) 128)⟩,⟨Z462,(R Z1339 u122 122),Z2387,Z3579⟩,⟨(R Z587 u44 44),Z1571,Z2642,Z3824⟩,⟨Z821,(R u101 Z1935 101),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2250,Z3331⟩,⟨Z484,Z1393,Z2425,Z3649⟩,⟨(R u15 Z619 15),(R (R Z1631 u28 28) u64 64),(R u84 Z2686 84),Z3866⟩,⟨Z927,(R u101 Z1987 101),(R u121 Z3028 121),Z4068⟩⟩,⟨⟨Z291,Z1216,(R u37 Z2284 37),Z3437⟩,⟨Z505,Z1511,(R u121 Z2516 121),Z3713⟩,⟨Z723,(R (R Z1760 u97 97) u100 100),Z2806,Z3910⟩,⟨(R Z988 u81 81),(R Z2036 u36 36),(R u57 Z3117 57),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4123,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u84 Z1036 84) u92 92),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨Z332,(R u84 Z1226 84),Z2325,Z3467⟩,⟨(R u15 Z513 15),(R Z1525 u62 62),(R Z2562 u58 58),Z3722⟩,⟨(R u15 Z747 15),(R (R Z1787 u33 33) u36 36),Z2823,Z3924⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),Z2152,(R u128 Z3245 128)⟩,⟨(R u1 Z417 1),Z1293,Z2366,Z3546⟩,⟨Z542,(R u15 Z1556 15),Z2607,Z3776⟩,⟨Z792,Z1905,Z2869,Z3951⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1141 21),Z2201,(R u128 Z3308 128)⟩,⟨Z470,(R (R Z1364 u28 28) u59 59),(R u15 Z2392 15),Z3615⟩,⟨Z592,Z1584,Z2647,Z3830⟩,⟨Z900,Z1958,(R u121 Z2937 121),Z4050⟩⟩,⟨⟨(R u84 Z173 84),Z1182,Z2259,Z3351⟩,⟨Z492,(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1653 u92 92),Z2765,Z3882⟩,⟨Z956,(R u101 Z1998 101),(R u121 Z3039 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u84 Z1040 84) u92 92),(R u121 Z2096 121),(R u128 (R u126 Z3188 126) 128)⟩,⟨Z360,(R u57 Z1242 57),Z2336,Z3500⟩,⟨(R u15 Z518 15),(R u126 Z1536 126),(R Z2567 u58 58),Z3746⟩,⟨(R u15 Z778 15),Z1810,Z2839,Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R Z2166 u122 122),Z3263⟩,⟨(R u65 Z441 65),(R (R Z1312 u28 28) u58 58),(R u126 Z2372 126),Z3569⟩,⟨Z554,Z1560,(R Z2618 u59 59),Z3791⟩,⟨Z796,(R u37 Z1910 37),(R Z2884 u64 64),Z3957⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1145 21),Z2214,Z3319⟩,⟨Z474,Z1381,Z2399,Z3619⟩,⟨Z609,(R Z1603 u79 79),Z2658,Z3858⟩,⟨(R u84 Z920 84),(R u37 Z1962 37),(R u121 Z2941 121),Z4056⟩⟩,⟨⟨(R u84 Z181 84),Z1197,Z2268,Z3390⟩,⟨Z498,(R u85 Z1488 85),(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨Z684,Z1732,(R u126 Z2790 126),Z3886⟩,⟨(R u84 Z968 84),Z2019,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R u121 Z2109 121),(R u128 (R u126 Z3200 126) 128)⟩,⟨Z400,(R u121 Z1265 121),Z2347,Z3517⟩,⟨Z522,Z1540,(R Z2588 u122 122),Z3759⟩,⟨(R u15 Z783 15),(R u37 Z1873 37),Z2852,Z3936⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1111 85),Z2170,(R u128 (R u126 Z3294 126) 128)⟩,⟨Z455,(R (R Z1336 u92 92) u122 122),Z2383,Z3575⟩,⟨Z565,Z1566,Z2636,Z3816⟩,⟨Z816,Z1931,(R u57 Z2924 57),Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),Z2220,Z3325⟩,⟨Z478,(R Z1390 u92 92),Z2413,Z3639⟩,⟨(R Z615 u92 92),(R (R Z1628 u28 28) u64 64),(R u84 Z2677 84),Z3862⟩,⟨(R u84 Z924 84),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z4062⟩⟩,⟨⟨Z285,(R u84 Z1213 84),(R Z2275 u100 100),Z3432⟩,⟨Z502,Z1501,Z2488,Z3706⟩,⟨Z718,Z1756,(R u126 Z2797 126),Z3907⟩,⟨(R u84 Z972 84),Z2031,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z4111 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨Z404,(R u121 Z1277 121),(R Z2355 u62 62),Z3524⟩,⟨(R u15 Z530 15),(R u126 Z1545 126),(R Z2593 u122 122),Z3763⟩,⟨(R u15 Z787 15),(R u101 Z1889 101),Z2859,Z3945⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),(R u128 (R u126 Z3303 126) 128)⟩,⟨Z463,(R (R Z1340 u92 92) u122 122),Z2388,Z3602⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1572 15),Z2643,Z3825⟩,⟨Z822,(R u101 Z1936 101),(R u57 Z2928 57),Z4043⟩⟩,⟨⟨Z146,(R u85 Z1168 85),Z2252,Z3333⟩,⟨Z486,(R u21 Z1449 21),(R Z2432 u79 79),Z3651⟩,⟨(R u15 Z622 15),(R (R Z1632 u28 28) u64 64),(R u84 Z2688 84),Z3868⟩,⟨Z929,(R u101 Z1988 101),(R u121 Z3029 121),Z4069⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z1219 84),(R u37 Z2285 37),Z3439⟩,⟨Z506,Z1512,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3716⟩,⟨(R u15 Z730 15),(R (R Z1761 u97 97) u100 100),Z2811,Z3911⟩,⟨(R u84 Z1019 84),(R Z2058 u100 100),(R u57 Z3118 57),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1037 84) u92 92),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨Z333,Z1232,Z2329,Z3488⟩,⟨Z515,Z1527,(R Z2563 u58 58),Z3724⟩,⟨(R u15 Z748 15),(R (R Z1788 u33 33) u36 36),Z2824,Z3925⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),Z2156,(R u128 Z3246 128)⟩,⟨(R u65 Z434 65),Z1305,(R u126 Z2367 126),Z3550⟩,⟨Z546,Z1557,Z2613,Z3784⟩,⟨Z793,(R u37 Z1906 37),Z2878,Z3952⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1142 21),Z2203,(R u128 Z3315 128)⟩,⟨Z471,(R (R Z1365 u28 28) u59 59),Z2394,Z3616⟩,⟨Z598,Z1588,Z2648,Z3833⟩,⟨Z901,(R u37 Z1959 37),(R u121 Z2938 121),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u84 Z175 84),Z1190,Z2261,Z3352⟩,⟨Z495,(R u85 Z1481 85),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨(R (R Z670 u69 69) u79 79),Z1712,Z2766,Z3883⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1999 101),(R u121 Z3040 121),Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R (R u84 Z1041 84) u92 92),(R u121 Z2100 121),(R u126 Z3193 126)⟩,⟨Z375,(R u57 Z1245 57),Z2340,Z3501⟩,⟨(R u15 Z519 15),Z1537,Z2579,Z3747⟩,⟨(R u15 Z780 15),Z1811,Z2849,Z3931⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R Z2167 u122 122),(R u128 (R u126 Z3291 126) 128)⟩,⟨(R u65 Z443 65),(R Z1313 u58 58),(R u126 Z2374 126),Z3570⟩,⟨Z558,(R u15 Z1561 15),(R Z2619 u59 59),Z3792⟩,⟨Z797,(R u37 Z1911 37),(R Z2885 u64 64),Z3958⟩⟩,⟨⟨(R u65 Z126 65),Z1154,Z2217,Z3321⟩,⟨Z475,Z1384,(R u15 Z2401 15),Z3620⟩,⟨(R Z612 u92 92),(R Z1605 u79 79),(R (R Z2670 u20 20) u36 36),Z3859⟩,⟨(R u84 Z921 84),(R u37 Z1969 37),(R u121 Z2942 121),Z4057⟩⟩,⟨⟨(R u84 Z184 84),Z1202,(R Z2270 u100 100),Z3399⟩,⟨Z499,(R u85 Z1490 85),(R u128 Z2471 128),Z3694⟩,⟨Z687,(R (R Z1734 u33 33) u36 36),Z2791,Z3896⟩,⟨(R u84 Z969 84),Z2020,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R Z4106 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4137,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2117,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z401,(R u121 Z1268 121),(R Z2352 u62 62),Z3519⟩,⟨(R u15 Z524 15),(R u126 Z1542 126),(R Z2589 u122 122),Z3760⟩,⟨(R u15 Z784 15),(R u37 Z1875 37),(R Z2854 u117 117),Z3937⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),Z2185,(R u128 Z3296 128)⟩,⟨Z459,(R (R Z1337 u92 92) u122 122),Z2385,Z3577⟩,⟨Z566,(R u15 Z1569 15),Z2639,Z3817⟩,⟨Z817,(R u101 Z1932 101),(R u57 Z2925 57),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),Z2221,Z3327⟩,⟨Z479,(R Z1391 u92 92),Z2414,Z3644⟩,⟨(R Z616 u92 92),(R (R Z1629 u28 28) u64 64),(R u84 Z2680 84),Z3863⟩,⟨(R u84 Z925 84),(R u37 Z1974 37),(R u121 Z3026 121),Z4064⟩⟩,⟨⟨Z287,(R u84 Z1214 84),(R u37 Z2278 37),Z3433⟩,⟨Z503,Z1503,(R u57 Z2490 57),Z3707⟩,⟨Z719,Z1757,(R u126 Z2799 126),Z3908⟩,⟨Z980,(R Z2033 u36 36),(R (R Z3102 u92 92) u122 122),(R (R Z4113 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4144,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨Z405,(R u121 Z1280 121),Z2356,Z3525⟩,⟨(R u15 Z531 15),(R u126 Z1546 126),Z2594,Z3764⟩,⟨Z788,(R u101 Z1891 101),Z2862,Z3946⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),(R u128 (R u126 Z3304 126) 128)⟩,⟨Z465,Z1341,(R u15 Z2389 15),Z3603⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1573 15),Z2644,Z3826⟩,⟨(R Z826 u79 79),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4046⟩⟩,⟨⟨Z152,(R u85 Z1169 85),Z2253,Z3337⟩,⟨Z488,(R u21 Z1452 21),Z2435,Z3661⟩,⟨(R Z643 u5 5),(R u128 Z1641 128),(R u84 Z2691 84),Z3875⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),(R u121 Z3036 121),Z4070⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1220 84),(R u37 Z2287 37),Z3447⟩,⟨Z507,Z1514,Z2541,Z3718⟩,⟨(R u15 Z731 15),Z1765,Z2813,Z3914⟩,⟨(R u84 Z1022 84),Z2064,(R u126 (R u121 Z3132 121) 126),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

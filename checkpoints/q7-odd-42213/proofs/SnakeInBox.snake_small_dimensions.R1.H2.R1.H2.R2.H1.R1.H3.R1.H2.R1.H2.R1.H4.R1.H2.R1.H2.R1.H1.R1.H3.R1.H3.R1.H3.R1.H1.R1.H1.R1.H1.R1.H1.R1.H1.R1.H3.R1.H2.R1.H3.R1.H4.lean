import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2702953 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557138605) (lf 132507192058031) (lf 2064470)) (node (lf 5838659603) (lf 11953868503918561476612) (lf 69826371108926) (lf 5838659603)) (node (lf 127005338443943) (lf 51132995510293) (lf 3342715) (lf 127005338443943)) (node (lf 132504104607919) (lf 1892455) (lf 12080300084) (lf 132504104607919))) (node (node (lf 11074117765) (lf 69823350956087) (lf 141303419363505) (lf 15772467302)) (node (lf 51131384569883) (lf 876623) (lf 3187075) (lf 51131384569883)) (node (lf 10994736881380318609442) (lf 1810525) (lf 100066027552796) (lf 10994736881380318609442)) (node (lf 12550856883) (lf 7584161895) (lf 126456051843126) (lf 12550856883))) (node (node (lf 11342520455) (lf 140200551866551) (lf 67076786634802) (lf 11342520455)) (node (lf 10805813393) (lf 6241755149) (lf 3326247) (lf 10805813393)) (node (lf 12685025453) (lf 6510338139) (lf 548899) (lf 12685025453)) (node (lf 30239992635415) (lf 876643) (lf 16913006656) (lf 30239992635415))) (node (node (lf 29139004465171) (lf 141300197728433) (lf 13946306040904549089338) (lf 29139004465171)) (node (lf 99517145063557) (lf 1712209) (lf 3260747) (lf 99517145063557)) (node (lf 12819243183) (lf 6913040483) (lf 1597608) (lf 12819243183)) (node (lf 12819325083) (lf 139104127590605) (lf 17047249022) (lf 12819325083)))) (node (node (node (lf 1106053) (lf 139101174472877) (lf 140203773452495) (lf 876640)) (node (lf 47832446984199) (lf 1026932878448541828) (lf 9445881521099197104318) (lf 47832446984199)) (node (lf 127005875364007) (lf 50583239688212) (lf 100065222246416) (lf 127005875364007)) (node (lf 132504104607917) (lf 495453140528414790) (lf 12080472116) (lf 132504104607917))) (node (node (lf 7231862348606289805445) (lf 4228341815) (lf 9445818464107210014928) (lf 16107044971)) (node (lf 8117414157133615890572) (lf 1925325) (lf 3293443) (lf 8117414157133615890572)) (node (lf 1925295) (lf 53332555767885) (lf 10469687324) (lf 1925295)) (node (lf 33538661834789) (lf 15638257893) (lf 16912924726) (lf 33538661834789))) (node (node (lf 1384585) (lf 1144019321196298414) (lf 2023603) (lf 1384585)) (node (lf 319523) (lf 15906480269) (lf 3309867) (lf 319523)) (node (lf 15906218149) (lf 6510338127) (lf 786467) (lf 15906218149)) (node (lf 34088551759894) (lf 1925347) (lf 704579) (lf 34088551759894))) (node (node (lf 46732801187861) (lf 1153027620231053472) (lf 17114816699) (lf 46732801187861)) (node (lf 125906229436549) (lf 12396716465226540220432) (lf 3211601) (lf 125906229436549)) (node (lf 16040452263) (lf 55531981545509) (lf 15302197348) (lf 16040452263)) (node (lf 35738222026781) (lf 1957999) (lf 15435874388) (lf 35738222026781)))) (node (node (node (lf 1597587) (lf 139100905971869) (lf 9372026984762365821102) (lf 17046683744)) (node (lf 1237141) (lf 12027664488512300269574) (lf 141304359002305) (lf 1237141)) (node (lf 128104447402149) (lf 51682885550102) (lf 9664380944) (lf 128104447402149)) (node (lf 1466419) (lf 9076870068535266394310) (lf 139650057355316) (lf 1466419))) (node (node (lf 4765048839) (lf 69823216672815) (lf 9445818464106941382832) (lf 17047576702)) (node (lf 4362346525) (lf 1794243) (lf 3277083) (lf 4362346525)) (node (lf 3288703013) (lf 12839366271999406604316) (lf 15771861020) (lf 3288703013)) (node (lf 29140413874196) (lf 15638257833) (lf 12885590080) (lf 29140413874196))) (node (node (lf 44533509398543) (lf 35738289143856) (lf 1728691) (lf 44533509398543)) (node (lf 55528894341157) (lf 7449747535) (lf 3178821) (lf 55528894341157)) (node (lf 3288719399) (lf 69825364418639) (lf 1925155) (lf 3288719399)) (node (lf 1107986125593821334) (lf 62129722662957) (lf 15302418532) (lf 1107986125593821334))) (node (node (lf 12147925139) (lf 680003) (lf 1153060609606910140) (lf 12147925139)) (node (lf 1026919682631049348) (lf 16174948497) (lf 3178861) (lf 1026919682631049348)) (node (lf 35737416622097) (lf 468429893160960036) (lf 16107503728) (lf 35737416622097)) (node (lf 35738221912093) (lf 69826572574799) (lf 2064468) (lf 35738221912093)))) (node (node (node (lf 2483200005) (lf 4362592315) (lf 62129722499121) (lf 131956697071716)) (node (lf 87970997764232) (lf 14027382981) (lf 141304291885248) (lf 87970997764232)) (node (lf 1044928033423917192) (lf 14967087323) (lf 16912613392) (lf 1044928033423917192)) (node (lf 3691405331) (lf 9076870068535266164902) (lf 12214501430) (lf 3691405331))) (node (node (lf 13356032135) (lf 140200686117051) (lf 1007667) (lf 13356032135)) (node (lf 6510092321) (lf 6241787981) (lf 3309861) (lf 6510092321)) (node (lf 7315234853) (lf 121510666272924) (lf 1376291) (lf 7315234853)) (node (lf 103366241173652) (lf 16175145129) (lf 126456722931776) (lf 103366241173652))) (node (node (lf 1543675923) (lf 35738154827808) (lf 16577781943) (lf 1543675923)) (node (lf 10773348923200854310916) (lf 14966989007) (lf 3342663) (lf 10773348923200854310916)) (node (lf 3154436111) (lf 53332622934096) (lf 12080971828) (lf 3154436111)) (node (lf 4094124083) (lf 132507057823917) (lf 1925315) (lf 4094124083))) (node (node (lf 12147925125) (lf 1859779) (lf 2089087) (lf 12147925125)) (node (lf 10846928735012479320070) (lf 6107619411) (lf 3252619) (lf 10846928735012479320070)) (node (lf 62126769446929) (lf 1062977070778040484) (lf 105565196386356) (lf 62126769446929)) (node (lf 139101174472891) (lf 110620845065368920025317422) (lf 15435874390) (lf 139101174472891))))) (node (node (node (node (lf 155653) (lf 106115557138589) (lf 140203907735759) (lf 17046683734)) (node (lf 47832446984211) (lf 11953940561512599404548) (lf 9445881521099734106334) (lf 47832446984211)) (node (lf 100616656707719) (lf 50583239802948) (lf 85771570872336) (lf 100616656707719)) (node (lf 106114751766697) (lf 61029942616135) (lf 12080382004) (lf 106114751766697))) (node (node (lf 11074183301) (lf 4362592303) (lf 132507191877809) (lf 131956831289446)) (node (lf 121506840682645) (lf 12175328519692063703106) (lf 3195139) (lf 121506840682645)) (node (lf 1433773) (lf 53332555817045) (lf 105563585773596) (lf 1433773)) (node (lf 12282388627) (lf 7584161893) (lf 12214689846) (lf 12282388627))) (node (node (lf 11342520453) (lf 140200551833775) (lf 2056439) (lf 11342520453)) (node (lf 12953329821) (lf 14832771277) (lf 3162411) (lf 12953329821)) (node (lf 15906250925) (lf 53332690001999) (lf 1597475) (lf 15906250925)) (node (lf 34088551858214) (lf 1007723) (lf 139650862661696) (lf 34088551858214))) (node (node (lf 46732801122323) (lf 869299194305052832) (lf 17114833147) (lf 46732801122323)) (node (lf 125906229469349) (lf 62128917192783) (lf 3293515) (lf 125906229469349)) (node (lf 16040468655) (lf 15504023779) (lf 1376340) (lf 16040468655)) (node (lf 9224227824150620029082) (lf 139104127590573) (lf 704596) (lf 9224227824150620029082)))) (node (node (node (lf 1597573) (lf 139101174472861) (lf 140203773452463) (lf 1925216)) (node (lf 12282159251) (lf 1630279) (lf 9445881518900173848766) (lf 12282159251)) (node (lf 127005875298439) (lf 51682885648454) (lf 105562780467216) (lf 127005875298439)) (node (lf 106114751733905) (lf 495453140528414758) (lf 15772057652) (lf 106114751733905))) (node (node (lf 4764803079) (lf 69823216705591) (lf 9445818464107210014896) (lf 16108052592)) (node (lf 4228128791) (lf 1695939) (lf 3326211) (lf 4228128791)) (node (lf 1925307) (lf 53332555767837) (lf 10469769244) (lf 1925307)) (node (lf 33538661720085) (lf 128108608659625) (lf 139650191573046) (lf 33538661720085))) (node (node (lf 95118293082253) (lf 1581121) (lf 2056419) (lf 95118293082253)) (node (lf 417827) (lf 1695823) (lf 3326251) (lf 417827)) (node (lf 15906349229) (lf 8523620447) (lf 15301640227) (lf 15906349229)) (node (lf 855784546461073558) (lf 2056427) (lf 1597526) (lf 855784546461073558))) (node (node (lf 46732801122309) (lf 1153027620096835744) (lf 141304224653533) (lf 46732801122309)) (node (lf 810742502202318980) (lf 16174948559) (lf 3277149) (lf 810742502202318980)) (node (lf 12819226767) (lf 57731139018789) (lf 15436415078) (lf 12819226767)) (node (lf 33539064504349) (lf 69826572574823) (lf 876628) (lf 33539064504349)))) (node (node (node (lf 106662426886276) (lf 139100905906333) (lf 9372022478413690945710) (lf 126459138850916)) (node (lf 1319063) (lf 12027736546106338197510) (lf 141304358904001) (lf 1319063)) (node (lf 792726454291169416) (lf 6376104027) (lf 9664462864) (lf 792726454291169416)) (node (lf 3691421747) (lf 9076870068535266394278) (lf 105565330604086) (lf 3691421747))) (node (node (lf 11208302727) (lf 8523341879) (lf 9445818463007429755056) (lf 16913399920)) (node (lf 6509830173) (lf 1925339) (lf 3326235) (lf 6509830173)) (node (lf 4094042157) (lf 12839352759550854397980) (lf 131951865233436) (lf 4094042157)) (node (lf 32988905898004) (lf 16175145189) (lf 12885606464) (lf 32988905898004))) (node (node (lf 2951623176328392572936) (lf 35738289143840) (lf 1126035161941164210) (lf 2951623176328392572936)) (node (lf 55528357404677) (lf 6375989319) (lf 3227973) (lf 55528357404677)) (node (lf 4228259887) (lf 6376054863) (lf 16107044899) (lf 4228259887)) (node (lf 1107989974220062870) (lf 13429734148749317144652) (lf 15436636262) (lf 1107989974220062870))) (node (node (lf 99516339626131) (lf 1614019) (lf 1153060609606779068) (lf 99516339626131)) (node (lf 1368103) (lf 5839167571) (lf 3309933) (lf 1368103)) (node (lf 62126769446959) (lf 486444291670442020) (lf 2064552) (lf 62126769446959)) (node (lf 33538661785629) (lf 69826572574767) (lf 17046683732) (lf 33538661785629)))) (node (node (node (lf 4630683653) (lf 69823350956091) (lf 508967238281003088) (lf 16913301604)) (node (lf 10404369013426366930962) (lf 14027366537) (lf 141304291786944) (lf 10404369013426366930962)) (node (lf 1044931881915957384) (lf 14832853147) (lf 10469269532) (lf 1044931881915957384)) (node (lf 12282405043) (lf 9076870067985174806694) (lf 12214517814) (lf 12282405043))) (node (node (lf 7305658333200028598407) (lf 106115691372719) (lf 811091) (lf 7305658333200028598407)) (node (lf 53328528777233) (lf 6241755205) (lf 3211559) (lf 53328528777233)) (node (lf 7315365933) (lf 1826911) (lf 12080021539) (lf 7315365933)) (node (lf 99517749035156) (lf 1925227) (lf 12885778496) (lf 99517749035156))) (node (node (lf 3025491222364862709779) (lf 106115691421873) (lf 2056315) (lf 3025491222364862709779)) (node (lf 99517413531813) (lf 16040730831) (lf 3162443) (lf 99517413531813)) (node (lf 7449468967) (lf 53332622934048) (lf 12215189558) (lf 7449468967)) (node (lf 8254890043) (lf 139104396091597) (lf 16107724912) (lf 8254890043))) (node (node (lf 99516339626117) (lf 1613893) (lf 69827176546398) (lf 99516339626117)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 3187075) (lf 10847144907794593103878)) (node (lf 11215908654132681342992) (lf 1044961022799544484) (lf 12080144436) (lf 11215908654132681342992)) (node (lf 103916399665309) (lf 110621361578709332567638062) (lf 876630) (lf 103916399665309))))) (node (node (node (node (lf 286739) (lf 139101174472885) (lf 140203907735727) (lf 15301640288)) (node (lf 5838659591) (lf 15369609413) (lf 9445881521099734106302) (lf 5838659591)) (node (lf 127005875314855) (lf 50583239802900) (lf 9663963152) (lf 127005875314855)) (node (lf 97318390276241) (lf 57731273252903) (lf 125356405981236) (lf 97318390276241))) (node (node (lf 13221666949) (lf 69823350956079) (lf 141303419347153) (lf 16913317990)) (node (lf 121506840682637) (lf 1695949) (lf 3227907) (lf 121506840682637)) (node (lf 1532077) (lf 53332555816989) (lf 13087506460) (lf 1532077)) (node (lf 12550824083) (lf 1621357445551800420) (lf 15772074038) (lf 12550824083))) (node (node (lf 1122437) (lf 864796144299327662) (lf 2023651) (lf 1122437)) (node (lf 12953329809) (lf 14832738501) (lf 3195179) (lf 12953329809)) (node (lf 12684992677) (lf 69825498701911) (lf 688163) (lf 12684992677)) (node (lf 34088551858198) (lf 1941739) (lf 688195) (lf 34088551858198))) (node (node (lf 29139004465157) (lf 1153027620231151792) (lf 16980599003) (lf 29139004465157)) (node (lf 125905424130181) (lf 62128917192781) (lf 3342667) (lf 125905424130181)) (node (lf 12819226791) (lf 1053968771944571074) (lf 1376342) (lf 12819226791)) (node (lf 1548349) (lf 8855504637150434525356) (lf 786516) (lf 1548349)))) (node (node (node (lf 1204359) (lf 103915996946589) (lf 131407143362735) (lf 16107044960)) (node (lf 12282159239) (lf 56630687948871) (lf 9408965512754617893054) (lf 12282159239)) (node (lf 1035923583082487942) (lf 51682885648406) (lf 13087408144) (lf 1035923583082487942)) (node (lf 132504104607913) (lf 468430992672604198) (lf 131953475846196) (lf 132504104607913))) (node (node (lf 2617434119) (lf 8523341883) (lf 8892402629997261095088) (lf 2064619)) (node (lf 423372451980984334) (lf 1794255) (lf 3350935) (lf 423372451980984334)) (node (lf 128655344124076) (lf 53332555702301) (lf 125354795368476) (lf 128655344124076)) (node (lf 32988906012708) (lf 16175145191) (lf 12885450816) (lf 32988906012708))) (node (node (lf 1140973575) (lf 35738356260897) (lf 2056371) (lf 1140973575)) (node (lf 811043) (lf 5436465223) (lf 3211569) (lf 811043)) (node (lf 15906218125) (lf 69825364451415) (lf 15435874339) (lf 15906218125)) (node (lf 1107989974220161190) (lf 1941613) (lf 786499) (lf 1107989974220161190))) (node (node (lf 10182836931262867980292) (lf 565315) (lf 141304224653501) (lf 10182836931262867980292)) (node (lf 1026915284316102788) (lf 14027448465) (lf 3318163) (lf 1026915284316102788)) (node (lf 16040583343) (lf 486445941139456068) (lf 1376363) (lf 16040583343)) (node (lf 35738221977645) (lf 62129856897103) (lf 1925204) (lf 35738221977645)))) (node (node (node (lf 1089541) (lf 1564735) (lf 1974385) (lf 15301697636)) (node (lf 10805747849) (lf 15503843527) (lf 141304224686273) (lf 10805747849)) (node (lf 1044931881915957412) (lf 6241869907) (lf 125353990062096) (lf 1044931881915957412)) (node (lf 3959857203) (lf 8781695141208057757862) (lf 12214362166) (lf 3959857203))) (node (node (lf 11208351879) (lf 8523341871) (lf 1007715) (lf 139654083887216)) (node (lf 4362346513) (lf 1053962173398220994) (lf 3178789) (lf 4362346513)) (node (lf 7315267629) (lf 139103053766813) (lf 16912711708) (lf 7315267629)) (node (lf 103915996881045) (lf 132506789388457) (lf 12885688384) (lf 103915996881045))) (node (node (lf 6493974569610265067656) (lf 292768064666468384) (lf 17114783975) (lf 6493974569610265067656)) (node (lf 55528894275589) (lf 7449731143) (lf 3227975) (lf 55528894275589)) (node (lf 7449485359) (lf 8523604055) (lf 2064419) (lf 7449485359)) (node (lf 9076653868811560468630) (lf 13429734148749316948012) (lf 876611) (lf 9076653868811560468630))) (node (node (lf 10537312389) (lf 1630403) (lf 1139548160517701820) (lf 10537312389)) (node (lf 56628540203047) (lf 6107603027) (lf 3285391) (lf 56628540203047)) (node (lf 35737416605713) (lf 130307497435301) (lf 17047027838) (lf 35737416605713)) (node (lf 106115557187765) (lf 69826438291535) (lf 786518) (lf 106115557187765)))) (node (node (node (lf 4630814725) (lf 35738356211759) (lf 508967238012370992) (lf 139653278580836)) (node (lf 119857237680274) (lf 1613961) (lf 141304157569216) (lf 119857237680274)) (node (lf 1044931881915941000) (lf 14967070931) (lf 11275567132) (lf 1044931881915941000)) (node (lf 12550840499) (lf 1908841) (lf 12214599734) (lf 12550840499))) (node (node (lf 11342520455) (lf 140200686117047) (lf 811059) (lf 11342520455)) (node (lf 53330676293661) (lf 7315497029) (lf 3227943) (lf 53330676293661)) (node (lf 3984766962290204639244) (lf 53332690034775) (lf 12214255651) (lf 3984766962290204639244)) (node (lf 103366241058964) (lf 893035) (lf 15772155968) (lf 103366241058964))) (node (node (lf 14161240211) (lf 106115691323553) (lf 8523833435) (lf 14161240211)) (node (lf 95119098552453) (lf 16040714439) (lf 3195211) (lf 95119098552453)) (node (lf 7449600047) (lf 53332622835744) (lf 12886278208) (lf 7449600047)) (node (lf 12819341499) (lf 139104396091565) (lf 2064579) (lf 12819341499))) (node (node (lf 1237015) (lf 55531042086981) (lf 69827176546366) (lf 1237015)) (node (lf 100617059377319) (lf 14698569875) (lf 3219847) (lf 100617059377319)) (node (lf 106114751783081) (lf 1062975421309026468) (lf 13087703092) (lf 106114751783081)) (node (lf 139100906021045) (lf 140203907735783) (lf 1925206) (lf 139100906021045))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115557073053) (lf 132507191861423) (lf 15435874400)) (node (lf 5838921751) (lf 15369543813) (lf 9445881521099733975230) (lf 5838921751)) (node (lf 127004935774343) (lf 46734747664404) (lf 98965710602256) (lf 127004935774343)) (node (lf 132503030833321) (lf 61029808136231) (lf 126455917625396) (lf 132503030833321))) (node (node (lf 13221798021) (lf 8523358271) (lf 141303419117745) (lf 139653412798566)) (node (lf 8117414155484147122316) (lf 1679555) (lf 3252619) (lf 8117414155484147122316)) (node (lf 1532079) (lf 51133398294557) (lf 10469670940) (lf 1532079)) (node (lf 1482805) (lf 132506789404901) (lf 131953610063926) (lf 1482805))) (node (node (lf 11342585993) (lf 1144019871287689390) (lf 2023635) (lf 11342585993)) (node (lf 303139) (lf 15906611405) (lf 3244331) (lf 303139)) (node (lf 11611185293) (lf 6510338135) (lf 704547) (lf 11611185293)) (node (lf 30239925518358) (lf 1958123) (lf 1597524) (lf 30239925518358))) (node (node (lf 46731190509573) (lf 1153027620231151776) (lf 16980598971) (lf 46731190509573)) (node (lf 125906229502117) (lf 62128917192721) (lf 3178833) (lf 125906229502117)) (node (lf 11745419407) (lf 1876069) (lf 1376352) (lf 11745419407)) (node (lf 35738222026805) (lf 9298240007368015970476) (lf 15301640276) (lf 35738222026805)))) (node (node (node (lf 1597575) (lf 139100905971885) (lf 8855513644349823500462) (lf 2064480)) (node (lf 100065692762246) (lf 56630687883271) (lf 141304359002353) (lf 100065692762246)) (node (lf 1035927981531652230) (lf 47834259308566) (lf 9664364560) (lf 1035927981531652230)) (node (lf 132503030800529) (lf 131407277777063) (lf 16912908340) (lf 132503030800529))) (node (node (lf 4764917767) (lf 4228309039) (lf 9445818464107209818288) (lf 17046683755)) (node (lf 1318945) (lf 1925327) (lf 3178773) (lf 1318945)) (node (lf 1417261) (lf 51132995575837) (lf 126454307012636) (lf 1417261)) (node (lf 32988906012692) (lf 132506789404841) (lf 13087801408) (lf 32988906012692))) (node (node (lf 113261375774854) (lf 35738356162593) (lf 1859763) (lf 113261375774854)) (node (lf 1351717) (lf 6376005711) (lf 3350935) (lf 1351717)) (node (lf 8707709976289488437388) (lf 6376087639) (lf 876579) (lf 8707709976289488437388)) (node (lf 1107989974220161174) (lf 62129722662989) (lf 1597536) (lf 1107989974220161174))) (node (node (lf 10537312403) (lf 581699) (lf 1153060609606910172) (lf 10537312403)) (node (lf 1026919682362613892) (lf 16174948557) (lf 3342697) (lf 1026919682362613892)) (node (lf 1450033) (lf 486445941139456036) (lf 1925288) (lf 1450033)) (node (lf 35738221977629) (lf 62129856897071) (lf 16107044948) (lf 35738221977629)))) (node (node (node (lf 1409392645) (lf 35738356244535) (lf 62129856716849) (lf 15772450916)) (node (lf 1319061) (lf 15503777927) (lf 141304291885296) (lf 1319061)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 15771762704) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 9076843046387410583718) (lf 13087719478) (lf 3557187603))) (node (node (lf 11208417415) (lf 106115691405495) (lf 1007699) (lf 17047715966)) (node (lf 6509830161) (lf 5436448837) (lf 3227941) (lf 6509830161)) (node (lf 4094009381) (lf 139103053652125) (lf 139648446742556) (lf 4094009381)) (node (lf 103366241173668) (lf 15638241449) (lf 125357211287616) (lf 103366241173668))) (node (node (lf 7674638256168252833928) (lf 35738289045536) (lf 17114783927) (lf 7674638256168252833928)) (node (lf 10773132750418740527108) (lf 7449862223) (lf 3293511) (lf 10773132750418740527108)) (node (lf 4228243495) (lf 14967062734) (lf 17046683683) (lf 4228243495)) (node (lf 4228358203) (lf 139104396091621) (lf 1925187) (lf 4228358203))) (node (node (lf 12147990677) (lf 1728707) (lf 1153060608667254972) (lf 12147990677)) (node (lf 56628540137479) (lf 5704933395) (lf 3342703) (lf 56628540137479)) (node (lf 62126769446957) (lf 1062977070778040516) (lf 100067638165556) (lf 62126769446957)) (node (lf 106115557187741) (lf 69826438291503) (lf 15301640278) (lf 106115557187741)))) (node (node (node (lf 11074084997) (lf 4362592311) (lf 508966138500743216) (lf 15435915366)) (node (lf 1286173) (lf 1044949476048404616) (lf 3162371) (lf 1286173)) (node (lf 483363) (lf 14698569883) (lf 98966515908636) (lf 483363)) (node (lf 12148170899) (lf 7047274597) (lf 125356540198966) (lf 12148170899))) (node (node (lf 1122439) (lf 140200686117039) (lf 679987) (lf 1122439)) (node (lf 53330676293649) (lf 7315628109) (lf 3309863) (lf 53330676293649)) (node (lf 11879686309) (lf 69825498701915) (lf 12885426211) (lf 11879686309)) (node (lf 1499191) (lf 909419) (lf 131954281152576) (lf 1499191))) (node (node (lf 1220629) (lf 141300197744817) (lf 8523833403) (lf 1220629)) (node (lf 125905692598437) (lf 16040845519) (lf 3244363) (lf 125905692598437)) (node (lf 11879702695) (lf 53332488618016) (lf 1376323) (lf 11879702695)) (node (lf 12685107379) (lf 132507057627309) (lf 17046683715) (lf 12685107379))) (node (node (lf 3691175955) (lf 55531042021381) (lf 69827176415294) (lf 3691175955)) (node (lf 96218610196615) (lf 119860928987282) (lf 3309947) (lf 96218610196615)) (node (lf 132503030849705) (lf 1062977070777794724) (lf 12080283700) (lf 132503030849705)) (node (lf 139100906021021) (lf 132507192058063) (lf 16107044950) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a230c3c308c1 0x169a31cc28d0686 0x74a31dc5a10742 0x73a0e5c1cb0892) (w 0xbcc18641d38336 0x8e411f812c8c7b 0x18fe21b847e8473 0x6e2320c3b1053d)) (q (w 0x12d406c46438406 0x1916003849f0942 0x191e224844f0725 0x192623f84390389) (w 0x712325c43f0619 0x193e043864d8326 0xc3a328c46308dd 0x19561798653810e))) (q (q (w 0xbcc04383550619 0x163c1eb85848caf 0x124423946598b1a 0xf5c328465b88c6) (w 0x197e2df85b70cbb 0x196a330c46308e5 0xbcc1854663840a 0x199e1d0841c8ccb)) (q (w 0x11ea334c43b0615 0xbcc183466b886e 0x19be23184708cdb 0x36c07186170259) (w 0x19ce110847e8ce3 0x4b233ac39f0c09 0x64c0d846778306 0x19ee0c6826a8cf3)))) (q (q (q (w 0x11da33ec21504ad 0x13b4271467f87ae 0x1a0609082a30992 0x6e2341c4050259) (w 0x6341324685833e 0x1a2606d81bc8d0f 0x1a2e1eb84050855 0x132a346c20508e5)) (q (w 0x73a265c121095a 0x1a4611e868f88ae 0x992349c1030395 0x1a5610280db0472) (w 0x11ca01dc1030075 0x119c09646978422 0x1a6e1f584808d33 0x4b234ec19b0371))) (q (q (w 0xf6c23b469f827e 0xd141ae46a1866e 0x1a960d180128d47 0x4b2353c2110371) (w 0x30c2da46a98482 0x1ab622e847e8d57 0x1abe223845103a1 0xc1a358c45703a1)) (q (w 0x132409046b3887e 0xec4083811a8993 0xa5c35281d08d6b 0x472352c10508b2) (w 0x36c08e46b7830e 0x61c21946b98306 0x18fc18646bb87ba 0x4740a4842a8d7b))))) (q (q (q (q (w 0x66c35346bf8772 0x23404580128d4f 0xee40c6811a8d83 0x178436085aa8d87) (w 0x30c105826a8d83 0x1b1e10f82508d8b 0xc2a364c2210385 0x89c12b46cb868e)) (q (w 0x120a367c0b90d9b 0x13e425246d188c6 0x7f4107812c8da7 0x1c36984de8dab) (w 0x64c0d646d38546 0x1b6627c84de8daf 0xc2a36dc19b0375 0xf841bb46dd868a))) (q (q (w 0x1b7e0c981c287c3 0x1b860ff82130259 0x12aa027c167009d 0x6842294167895a) (w 0x12b603986848957 0x11fa039c0730d4d 0x4b2342c21508b6 0x1ec35346e38342)) (q (w 0x1b9611086de80f7 0xcac373c0690609 0x64c11981c28dd3 0x11a6234812c8dd7) (w 0xd7a376c2e706b9 0x129400346ef85c2 0xbcc18244a5894e 0x5940af8264894f)))) (q (q (q (w 0x1bce26584f68de3 0x1bd608486e3039d 0x4b237bc19b036d 0x69422946f98202) (w 0x131e26381208df7 0x4b226fc4df0545 0x7ec09646fd83ea 0x5140dc41fb841a)) (q (w 0x1bfe0b7811c841b 0x11fa380c3e306f1 0x127c00347038872 0xcac1ad449f8942) (w 0x11a61e584688943 0xc0a382c2fd08a5 0x4142ae470784f6 0x1c2e0d081e28e13))) (q (q (w 0x12120e4c21f0391 0xbcc36e470d88c6 0xfe410d86f28e1f 0x57623d847f02ba) (w 0x180a1fcc193038d 0x61402b46f3868e 0xd1c1ae47118096 0x1c2638485928e27)) (q (w 0x1c56034832b094d 0x1bf238bc0b906b5 0x89c23f42018402 0x10ec1c446fd86aa) (w 0x113409f81b68e33 0x11ea38dc14308e2 0x102c096471d87d6 0x81431682008e3f)))))) (q (q (q (q (q (w 0x7dc103812c8403 0x67407681b68e43 0xb742084125824a 0xfd41fb868085bb) (w 0x1c8e1b1839287eb 0x9a4135823b0e41 0x1c9e21a83888e4b 0x6f2394c28b0735)) (q (w 0x11340dc472b80ee 0xc8402f84730e5b 0x4b2397c303060e 0x9ac11b823b0312) (w 0x4240e6473184ce 0x115c11e81cc8e67 0x1cde1f483908e6b 0x18b239cc3d708e1))) (q (q (w 0x58434f473b88e2 0x6e40de819d0d3f 0xd5431e473d84d6 0x1d0622781b68e7f) (w 0x6ea3a1c455072d 0x58c1344745889e 0x59e0b380068e8f 0x1cfe03e873f0bf9)) (q (w 0x169a3a4c10b03a1 0x774123474b810e 0x1aa612186a8848f 0x12123a6c0e90375) (w 0x5a40e6474f87d2 0x118c12184850ea3 0x5940e8475388ae 0xe2a3aac19b03a6)))) (q (q (q (w 0x1164399475786c2 0x74c3aa82468e67 0x83610681ba848f 0x1d6607982150395) (w 0x11d23adc6a903a5 0x6e23aec3cd08b6 0x1d6a123c19b048e 0x115c0e9475b88ae)) (q (w 0x1d4c36a475f847a 0x11a424247538336 0x8240fc812c8ec3 0x1cde14587368ec7) (w 0x1d963b181630e19 0x11a23b3c44d0909 0x1da62458487080a 0xa0c15186d909a5))) (q (q (w 0x1b6604385a889a7 0x1cf422683c508e1 0x1cf610282670372 0x122624484430915) (w 0x104a01ac035009d 0xf1c207404f878e 0xd9613c8364881f 0xa2217fc27705fd)) (q (w 0xf1c208428984e6 0xf961e283e48823 0xb721f3c3c507cd 0x1dc32142dd878e) (w 0xf4e1de83d28827 0x3e21eac3bd07a9 0x32407d40f98192 0xa0e136828281f7))))) (q (q (q (q (w 0xa4a148c26f0521 0x31c06b429384de 0xfee1df83fa81af 0x362140c26d0501) (w 0x10435a40d9818e 0x72604381c88917 0x1afa321c20f0e35 0x116437a46b5830e)) (q (w 0x1a9613a86a48d7f 0xfd237ac2610ec9 0x31c32243f5877e 0x12a625480068c8b) (w 0x482003c4a3000d 0x131409044a38986 0x130e26d82a28243 0xa8a262c4dd0545))) (q (q (w 0x138c15144db89c2 0xa8e27282a289bb 0x1182270c50108c1 0x13ec251446189fe) (w 0x130e27d84c28947 0x482003c4fd000d 0x13f4262412189fa 0x12de27c84b6898b)) (q (w 0x135225ec4f90979 0x13d426d44d589f2 0x135e27684d689b7 0x1372254c4ed0951) (w 0x133c25944dd89da 0x130626784c08967 0x4a267c5d90025 0x9dc00942ab8556)))) (q (q (q (w 0x9ce139801284ef 0x4a271c5430025 0x9e4009427584ea 0xa9e153801284f3) (w 0x4a158c2b10025 0x174400944e58ac2 0x13d62e3801289db 0x4a27cc5af0025)) (q (w 0x178400944fb8bba 0x13fe2ed801289fb 0x4a280c5cb0025 0x174c00945438b2e) (w 0x165e2e780128ac3 0x4a2bec57d0025 0x1494009450d8a1a 0x4600882b48027))) (q (q (w 0xad2005c00b0569 0x1afc0e5400f801e 0x149612d86f4856b 0x13e22d7c43d0361) (w 0x193a2e3c08d0116 0x22c13945cb843e 0x21c0e245cf811a 0x11641cb45d1843e)) (q (w 0x4fc07845d3820a 0x41c1d8848b0232 0x176e119864e8bb3 0x1a3a2eec193035d) (w 0x89c12945e18d52 0x1bd60f782588d7f 0x1a0238dc1ef0d7d 0xdc41de8135057a))))))) (q (q (q (q (q (q (w 0xff4215476586de 0x5b4122476b875e 0x91623186d1090e 0x6ea3b6c17904ad) (w 0x1dc60cd876f81c2 0x1dce2c683a30b09 0x1dd630e83a30c69 0x1dde2cf83a30b4d)) (q (w 0x1de61cf83a30c45 0x9de357810304ed 0x4640e682410d3d 0xff41d786470236) (w 0xe4a120c10508ae 0x8fc13446af820a 0x9a2292c7630a4a 0x1494133477b8476))) (q (q (w 0x1df601181b68a4b 0x4b4092c125033a 0x9ac133864302c2 0x1344140477f8e7a) (w 0xbdc17a86d28503 0xb1c0a483e485ef 0x11242388473036e 0x1acc0d746d38886)) (q (w 0x11cc0a186988d67 0x118c243469988ee 0x1dfe102877e8f03 0x6e4011814901d9) (w 0x11dc239844d036e 0x67409281b88f07 0xcfe19f86ac824b 0x1e1617182e50545)))) (q (q (q (w 0xc941a0c34106b5 0x6660cc81c48f0f 0xd023c4c05f060d 0xfa420e43418646) (w 0x8cc1a584808f17 0x3c00884f88f1b 0x1d7423d478f8016 0x1e4621c81c28ebb)) (q (w 0xc123c9c4910f01 0x15a3cac4750642 0xb941af405785da 0x8b6116847e85db) (w 0x31c066836f0a95 0x1e6611e848c8f2f 0x11f220cc41906bd 0xc0a3cdc15302aa))) (q (q (w 0x12023cec27104da 0x19ba3cfc15302aa 0x13c41ea47a18922 0x1e6a3d1c3bd0986) (w 0x54e0a981510f22 0x139e17484c309cd 0x1b523c8c3c106dd 0xe323cdc3c702d2)) (q (w 0x5443ab47a5805e 0xd841b7415182aa 0xc2413e82f682ab 0xe2217bc79d060a) (w 0x14d2169c2d305ae 0x1a72101c2050406 0xb43d2469d840a 0x1e961b0836c8f3b))))) (q (q (q (q (w 0x169a3d3c2050ded 0x1ea62d48593092a 0x1eae1e183bf08f5 0x1eb610d845f08fd) (w 0x1ebe24784910b7d 0x1ebc2e184950c69 0x170424986368f63 0xdb23d8c7b10c66)) (q (w 0xd843ce47b3857e 0x1ede178829e8f6b 0x9ca3c8c3bd0f21 0x3c27647b9804e) (w 0x11fa3ddc00b0022 0x16f43c747bd842a 0x1efe11182568f1f 0x1f061de83c106d9))) (q (q (w 0x1f0e10783dd0cdd 0x752330c48f0cc1 0x4241c947c581e6 0x123c3e147c78802) (w 0x2c00785008f93 0x121a3e5c5fd0022 0x118c24787c30d52 0x1f3e23384748f9b)) (q (w 0x6240c082390ec1 0x119c23847618926 0x1f4e20083988fa3 0xd6a3eac00f0f71) (w 0x60409647d78642 0x120c31847d98312 0x8e23edc3c70796 0x1f6413247c38f86)))) (q (q (q (w 0xd961e483648fbb 0x1d5a3bec77d0371 0x4943ee47df87d2 0x1f8616d84108fbb) (w 0x95a0b8c1710f7d 0xb4c1ae415182a2 0xa46018829085a7 0x1efe10e80f50385)) (q (w 0xe223f1c0f7038d 0xb4c3f2c2d1059a 0x546111815085a7 0x35a1a4c34906b9) (w 0x2f425040d78272 0x1f9e03b81b88273 0x11ba3f4c4570e19 0x115c29247eb87ae))) (q (q (w 0x1f643bd4525847a 0x1cc639881f90ec6 0x1d823a4c4590e91 0x15c23b0c45507fa) (w 0x14923bdc5690746 0x124438645258922 0x1cc624a87308fdb 0x1a6a3f7c19f09c9)) (q (w 0x18f23f8c2270696 0x21c31e47f3868e 0x1fde170829e8feb 0xa0e24f84d10505) (w 0x1472268c3a10ae1 0x81c13147f98416 0x1ff605c87128ff7 0x1d423ffc36306f1)))))) (q (q (q (q (q (w 0x1d9c39a475182da 0x4323b3c1090816 0xfc423d4801806e 0x20160a182649007) (w 0x4360e5815f0219 0x15d2403c2110a39 0x32c0e1480988fa 0x67c3dc480b8192)) (q (w 0x4e23dcc1bd0372 0x2dc376480d868a 0xd1c059835a901f 0x9c413786529023) (w 0x102414a83908ca7 0x38c0de440988aa 0x11541fe84829027 0x205e03481ae902b))) (q (q (w 0x2722cac6530b29 0x634362409d8186 0x118c10484708ca7 0x2e412b481987c6) (w 0xde240ec21f1037 0x41c3a1481f87ae 0x6ea3a1c29706c6 0x119c3ec482181c6)) (q (w 0x1f461eb87d09047 0xdea1f3c14d07cd 0x884128482586c6 0x20a609f8700904f) (w 0x20ae23182110e71 0x10aa416c2eb0861 0xd72417c43305b6 0x101c21548318676)))) (q (q (q (w 0x20ce05e8252880f 0x94a41ac1070231 0x16542e448378172 0x9c413786ca8b2b) (w 0x41408c42718b92 0xf5c247846e9073 0x8f40e5483b88c6 0x20fe08281d0907b)) (q (w 0x19ba38dc0b10e35 0xc8423a4805900a 0xa7614e80989083 0x210e07180710375) (w 0x1b6a138c2710b99 0x192c0e3484581c6 0x1c403c84f4908f 0x1bc03a84f49093))) (q (q (w 0x10460b184109097 0x2136071819d036d 0x19da387c28d0e1d 0x5fc08d467782fa) (w 0x11640e6484f8202 0x214e179830e90a3 0xe42012c0250511 0xc4c151485588aa)) (q (w 0x11642554857857e 0xff422a83988957 0x8ac118868090b3 0x9e01380ea8457) (w 0x3e242dc2110a45 0x21761c4838d02b6 0x1f3a42fc3630ba5 0x59a3e7c12d0dc2))))) (q (q (q (q (w 0x1fa2430c06300d6 0x77409647e98d52 0x218e239846f0296 0xc3a42fc3ab10bd) (w 0x219604481c70062 0x1182433c2cd0525 0x144056486989ba 0x141436682270136)) (q (w 0x136c06084610962 0xb3415c851b09ba 0x1ff41ad84a10682 0x32c17984410616) (w 0x150408f80cd000a 0x152a002c3470a9e 0x47e1cf8539108a 0xe2a230c0790e99))) (q (q (w 0x732258c54d07d6 0x6ec10681110d52 0x44622b819b0aa2 0x33406483b10961) (w 0x742258c557073a 0x1e42718103011a 0x66c22b811100e2 0x14e41dc85530962)) (q (w 0x12c603c87708223 0x1416046808b09c5 0xc8423a83cd0f2d 0x152c1cf84a70aaa) (w 0xf408c81b501c6 0x1e42a284e30206 0x110c088805f00e2 0x150622c854d0a8e)))) (q (q (q (w 0x2bc17086a30a91 0xa2c0248099053e 0x3241b8838d04f6 0x155c08880cd018e) (w 0x153408f854708ae 0x1504422854b08b2 0x141403c876e8223 0x1412088c19b0222)) (q (w 0x8dc123411f8962 0x1b6c06d875b025a 0x47c0e987550aa2 0x1e4271438d8222) (w 0x40c1c684e380e2 0x66c088811f03a2 0x47e08487228223 0xc32088c1110a71))) (q (q (w 0x324364438d8cd6 0x21c0e340c98196 0x1b5427187b88a0b 0x4641bd8101020e) (w 0x39c38044e386c6 0xff422a870c81cf 0x44410f853c8a83 0x1ce40c687dc8a9f)) (q (w 0x19ae2a8820504ca 0x854335854f0a7d 0x14f4405855708c6 0x854405454f8222) (w 0x19ac41182648d93 0x14f436482050aa2 0x32429f466b8222 0x44429e854f0cd6)))))))) (q (q (q (q (q (q (q (w 0x12407184e28193 0xe8c29c854d0a96 0x154c2a8839d0742 0x8cc29e44e38192) (w 0x106412c454d8222 0xc8429f851b017a 0x11bc0f282050422 0x31c1b783cd0cde)) (q (w 0x15240648553019a 0x15342ab846309c6 0x326088853d1016 0x14f4066c21f1015) (w 0x213433b44198222 0x106429f820504ca 0x85429c80c90a96 0x44429e85511016))) (q (q (w 0xf340f284748193 0xd7c20f82590642 0x10660bc82e7017e 0x14f424880cd0a7d) (w 0x202a064c0c90222 0x14f406485570466 0x1f4a064c5550222 0x7d442640cd8202)) (q (w 0x23401e80988223 0x138e201882c83eb 0x1fca29ec1a10399 0x12404c854b80fa) (w 0x153e02480988a9b 0x14e629c854d0a91 0x14fa176c32905d9 0x1605780c3000a)))) (q (q (q (w 0x14ec06380cb0361 0x1429c805f0192 0xbcc2a486e90a36 0x1d8a002c0c90a76) (w 0x142a240c7880a 0x3261a2835a800b 0x47a065c2b90665 0xb841ae411f88b2)) (q (w 0x10cc16d804e8667 0x142a342db8856 0xf9e16483e6800b 0x2062012c2c50049) (w 0x123c2a042c58922 0x14e61cf87568a37 0x20aa29dc39f0f69 0xebc427453f891e))) (q (q (w 0xef61de88568a83 0x552066c3af0199 0x2d40b84155873e 0x1516248869482e3) (w 0x1f32004c0090bb1 0x124c3e1454788ae 0x153622c87668a93 0xe561ca84450731)) (q (w 0x221ccc19f1085 0x90c2a640098082 0x154606d87a68a9b 0x154e19183290545) (w 0x6c22aac0110fa9 0x1414140d581aa 0x75c0ec81c28507 0x176630b87ba8aaf))))) (q (q (q (q (w 0x19ae231845708a5 0x1a5601e81030231 0x1b21e7c3cf06d9 0x1b6002849f095e) (w 0x1bca24fc0bb06bd 0x125431644af8696 0x1b361b086068d93 0x21c1aa82330d79)) (q (w 0x1bce1b083708d7b 0x1c7a391c0490235 0x44286471f878e 0x143628b800f0016) (w 0x1a023a6c4371005 0xdc41b782bd07a2 0xd3423d43d1800a 0x1364149434d88ba))) (q (q (w 0xd7415c835a8eab 0x576002815c8ecf 0x1d921fac00507e9 0x140034765800a) (w 0x59e0028166800f 0x12a2252c0050949 0x1426444a9800a 0x132e00284ca8993)) (q (w 0x128a263c005098d 0x1409044a3800a 0xbde00282f68243 0x8aa340c0050d01) (w 0x14430422b800a 0xf4081811a800b 0x12a425f80fa8edf 0x167c1cf85a08f2f)))) (q (q (q (w 0x32c26d84ea8f6b 0x1ee611388368197 0x3623ddc4a90991 0x5d434040d9896a) (w 0x12d61ae876709ce 0xe4a273c0850619 0x1f0e1b181050756 0x7423e6c0f30225)) (q (w 0x1f3c221844d01fa 0x3f409647cf88ea 0x110c226846703a2 0x11cc1eb849a8fa7) (w 0x3e23e7c7d30f9e 0x12023eac4c7097a 0xc5c434435186a2 0x165a17bc44105ee))) (q (q (w 0x182c008800b001e 0xf6c17784288fbb 0x202e0b382a29007 0x11c423b84650671) (w 0x31e06387ec9033 0x7e08d801f0229 0x113c22483b10725 0x5340a580a89047)) (q (w 0x53637c83948297 0x1b8a415c05900d9 0x1b8e0e585e101fa 0x205a416c6a90919) (w 0x116441f481783de 0x210e082839a907f 0x213e1e283cb08e1 0x96e12f825b0c5a)))))) (q (q (q (q (q (w 0x1aba42bc4590f85 0xe41c846af88b2 0xec42b740398726 0x2186082856e8723) (w 0x21a626f84d50525 0xacc15783570fb5 0x22c04684ce8fb7 0x21b6195835e90d7)) (q (w 0x20060e68801039d 0x14c42ee80690bd9 0x11c42d281e50416 0xf1424887ed08ae) (w 0x18b41e583c704b6 0x804248884e90df 0x21bc2c581290c5a 0x12361ab848c909f))) (q (q (w 0x5bc33382e70c15 0xacc157818b0a1a 0x63431583eb0552 0x143642786310ade) (w 0x18c2333c1670ea9 0x11642d284550d7a 0xde401383768eab 0x17f43aa8392804f)) (q (w 0x14123aac3c70792 0x3cc08285a50326 0x143431085fd0eaa 0x1d404c45058ade) (w 0x1fb622a87ec8eab 0x143431083910a09 0x66c43088508723 0x188412d83910b16)))) (q (q (q (w 0x115424643918a1a 0xf1c1e586bd0c62 0xe442d282b3055e 0x1434310825b0bfa) (w 0xc8423a862c84b7 0x18b419c84748723 0xf1415982a90796 0x185c33883788553)) (q (w 0xf241e2812b0252 0xf241e386ae8a0b 0x185e38181c28a1b 0xf241e384591085) (w 0x63c24d873a8ce3 0xf2c30580bf0a2e 0x11e412d85bd078a 0xd141c8835a8d5f))) (q (q (w 0xf2c0f2860b0d5e 0x5bc12885fd078a 0x16f4113825b0b7a 0xbcc3ca439184b6) (w 0x6e402f85ed0c5a 0x1abe0f283c50796 0x18c422b821f0b49 0x1c0e12d85bd0722)) (q (w 0x5bc38186af04a1 0x96c2de85fd0892 0x96c2e585bc84a3 0x1c0e19083028d5f) (w 0x169412886af0b15 0xe4431884570bfa 0x96c11385bc84a3 0x16f40b7881a8723))))) (q (q (q (q (w 0x18c212dc60b04b6 0x96c10a8391091a 0xacc15783c70796 0x2040b3425184a2) (w 0xe460c885d084b7 0x4ee09b813b06dd 0x1abe0f381ed0995 0x15ba39dc16709b1)) (q (w 0x1bc267425184a2 0x1e561108480899f 0x14e240dc2270901 0x35c1b6484381e6) (w 0x14ec25440d786e2 0x14ee00c837086db 0x1d36166874d0615 0x1f6e31884570fb5))) (q (q (w 0x107a427c03102cd 0x86c26448618572 0x115c3cc421b844a 0x3e2112c3c70796) (w 0x1cfc2f647998982 0x21be10a864e8e7f 0xbc41ae80bf0a2d 0x182a438c60b05c2)) (q (w 0x21c421648738fe2 0x1e7c16984b490e3 0x1b3c05c833f086a 0x175c1dd82270dfa) (w 0x21cc30583450f5a 0x66c39f883f0c42 0x169239fc56f0c62 0x1cfe318873f0d7a)))) (q (q (q (w 0x30c439c0770a9d 0x18f403e82010552 0x15bc39f85bd0bda 0x182c31883450252) (w 0x1c7421a838a8403 0xee443842a987d6 0x1cfe12883c5078e 0x1d9c438c2d10d01)) (q (w 0x120419f81ed0f3e 0x1ee436780b90ffa 0x175c1dd87ad044e 0x162c3058631068a) (w 0x12842f642018402 0x82c29880b30d9f 0x9441318269092e 0x1bb428b48758c16))) (q (q (w 0x21d430580af018a 0x1b241344875882a 0x1b24217487784a2 0x21dc057835d05c2) (w 0xf141e388750c56 0x182c1a2860b04a2 0x21d610085bd0c62 0x18ac1dc84950855)) (q (w 0xa2c33886210d36 0x92431f862d0dba 0x16f42b78875042a 0x4ac09483c70402) (w 0x18c41a28251078a 0x85424641298c16 0xacc15783c70796 0x14c2095c12908ae))))))) (q (q (q (q (q (q (w 0x114c13b80730d9e 0xf241e584b110d6 0x182c094834708ae 0x1cfc24e42018336) (w 0x1f6c1a380b90402 0x16f4305812908f2 0xd042f642018ade 0x4cc0b981e70d02)) (q (w 0x95c129876705c6 0x123c31580b90ffa 0x1f6c1a385d70776 0x162c095812908f2) (w 0x18b42de860b0402 0x80602187548257 0xabc09583570449 0x1742094c1290566))) (q (q (w 0x4ae1a380870c96 0x17b4112c0870fe5 0x4a609485a50c16 0x133a13bc087108d) (w 0x10fc37442af80ea 0x3cc36f42b3902e 0x4a42fe43bb842a 0xd741a385fc8253)) (q (w 0xb841788517017e 0x18841d0862b085a 0x9441e283c70a1a 0x15bc3058129073a) (w 0x169409585fc8793 0x19e21e4c60b0792 0x4742d283cb819e 0x17c157803d0ede)))) (q (q (q (w 0x153c094839d04a2 0x15bc06188730b16 0x10aa157c3c90b7a 0x14141d1862b0d92) (w 0xe7412883c5078e 0xf242de856f0252 0x14c4374858a8253 0xabc094860b05e6)) (q (w 0xd1c18641298bfa 0x182c179812900fa 0x1072094c5ed0bfa 0x20aa128c2d7059e) (w 0x1cec43342af805e 0x9f43d9830285af 0xf1e18b8440878b 0xcc626d84eb0661))) (q (q (w 0x137a1e4c8670615 0x1d9c1ad82cd0646 0x10fe179835d0616 0x148a246c20510b5) (w 0x127629b85210ebe 0x11ea267c69d0ae5 0x1a9a26dc47508b6 0x148c2c984eb80ee)) (q (w 0x13ac2d545058b82 0x8f40e7450d8a6e 0xaa43ac869a8a2f 0x18dc3af85a88a63) (w 0x42e08583968adf 0x162e239868504cd 0x110c22d87bd039d 0x8dc11d812c8b4b))))) (q (q (q (q (w 0x1ac22dec129039e 0xeb442c45d78336 0xb3416a841a8bdb 0x8b622f822c8bfb) (w 0x11fc16a845d0545 0xb54198460b8902 0x188623f848108ba 0x15e2315c0b30941)) (q (w 0x2ac1ae45058a0a 0x11fa316c60b059a 0x154a22fc45f03ae 0x18b63d583290c5a) (w 0x2ae05582b70c15 0x1aa2318c1290fd1 0xecc1bf464b8252 0x88c263467187ae))) (q (q (w 0x56405646858432 0xaec141415982ae 0x1382358c305060e 0x183a0edc31703b6) (w 0xc5e30885830cc6 0x1632270c65f0b81 0x16442c2858f1076 0x127624e851e8cbf)) (q (w 0xc0c185801b055d 0x18ac13882f30c7a 0x115c3548780855f 0x1fac23785a707c6) (w 0x1832354c12908c6 0x77434146c9891e 0x51422287690da2 0xf5c1d9867106ee)))) (q (q (q (w 0x1a0e09484630e72 0x16d2354c6a90c09 0xaf420f46cf892a 0x1ac12884d3056e) (w 0xafc43042bd869e 0xaf4181841f8662 0x1a412882f3069e 0x944189841e857b)) (q (w 0x115c11e879284a3 0x184424885b4883f 0x16e041805a8e77 0x121e22b823d090d) (w 0x9c400283530545 0x1d6604685968e7f 0x13ea354c6c90d51 0x112c1bb4769811a))) (q (q (w 0x66604181988f67 0x3aa3dec01b0ccd 0x4a411c40eb87c6 0x4b6094812c8473) (w 0xad22a2c1290a89 0x4a437042b58252 0x7ee09481fa8dc3 0x1c92390c1290e41)) (q (w 0x4a434f47258252 0x1d8e09487628d3f 0x1d4a36ac1290da9 0x4a43ad47538252) (w 0x178609485e08eb7 0x2a120c1290481 0x4a43bf400b8252 0x1a6609486988eff)))))) (q (q (q (q (q (w 0x42007c129001d 0x4a42a340118252 0x1f6609487d88a8f 0x1d822a4c1290a91) (w 0x4a439847618252 0x149609485248e63 0x19da3edc12910c5 0x4a42aa46778252)) (q (w 0x1fa6094882c8aab 0x1be20a6c1290299 0x4a406346f98252 0x1b8e09486e2818f) (w 0x1f3a3e9c1290fa5 0x22c3ac41298252 0x1f3e061852a8eb3 0x13223f9c16f04c5))) (q (q (w 0x1d443f4482d843a 0xc5e18b85b4908f 0x11d4164814b07c9 0x150a0a5c0a90cc2) (w 0x1b52164c00b0022 0x8340dc87e90ea2 0x18440cd845708c6 0x52a42cc59d0ea3)) (q (w 0x15820a5c21108c6 0x216e0058011001e 0x1c823efc0f30fbd 0x17c253472182fa) (w 0x218e0c9886490c3 0x60c11c4867800a 0x183a435c26704d6 0x1a43e74875868e)))) (q (q (q (w 0xf408748778b06 0xf6408e81150ed6 0x16141da823901be 0x8fc11e818d0926) (w 0x15140ce8676847f 0xf6610281bd0372 0x9a22a2c5490d0d 0x7e4134c2390cee)) (q (w 0x1dae248886b0412 0x21de02f83d910ee 0x151610284910a89 0x1ae4207838f0225) (w 0x120c091818301b6 0xab42a286d307ca 0x21ac16380950672 0x198c1ec87a100ee))) (q (q (w 0xab62488463040a 0xd1c2b388770609 0x9921c7c87505e6 0x44416286770472) (w 0xab62488205055a 0x9ac13382370ced 0x120e1a3861087b3 0x674122438f871e)) (q (w 0xd1c2da44498892 0xbcc433438f871e 0x1e863ce885c8da7 0x142402383b90f6d) (w 0x213c18747b784f6 0x87c04381c90332 0x213e1a9834f0546 0x13221d5c3ab1049))))) (q (q (q (q (w 0xdfa42ec1e703da 0x204a433c3b507ae 0x213c42c48778422 0xe3c19d82f300be) (w 0x9fc1a3827110ea 0xbcc18184a704fa 0x38c22481ba90b3 0x1d14236837c8893)) (q (w 0x181407188130892 0xe440dd437d8496 0x159c1be861d01c6 0xc0c13d805f0676) (w 0xd1c42c859d060a 0xdf643a838f05e6 0xe462318457108d 0x6e410686d5095e))) (q (q (w 0x66c19d84a700be 0x112443087508893 0xdf643a833b06fa 0x1672224c48f0d05) (w 0xdf42c14683868e 0x1a0c2e58745868e 0xcd43ee4683871e 0x1b841ee86a108ee)) (q (w 0x1834295864b0806 0xc1403482430d92 0x1b2436887810b06 0x1a0c1a3845705e6) (w 0xdf619d887506fa 0x1a02201c3470b05 0xaf412c827d03da 0x1db40bc81710432)))) (q (q (q (w 0x9c405780c10a26 0xd3c1a980690a56 0xb840b7878a8da3 0xec4320801f072a) (w 0x39437f4751820a 0x9f430282bd076e 0x1d44303828f0e7e 0x22c18785970516)) (q (w 0x1b440fa809900fa 0xbcc2b3834f0092 0x1d1413d805f04e2 0xd1c1be84a70606) (w 0x7d6341838f05e6 0x7d60fa84af0c21 0x73215ec3910da9 0xf9432582a70206))) (q (q (w 0x1bdc23a80db01c6 0x844039807b0cc2 0x1ce23184570336 0x159a03dc8770295) (w 0x114272414b8a9e 0x118c3648696869f 0x87c289876d0c1e 0xc8405786ab0182)) (q (w 0x63c1dc811a86fb 0xdf403d860e831f 0x159c190852b00ee 0xedc08c407b8b3a) (w 0x9fc302804901c6 0x213c0798067060e 0x1ec19783170392 0xc8417985670b3a))))))))) (q (q (q (q (q (q (q (q (w 0x1ee2ca834703ea 0x36c07087590eb5 0x1bdc10782bc862f 0xcec2b383170c1e) (w 0x1ee03d819b068e 0x1a2215ec07d10a5 0x90e121864b03f6 0x21ac0fb820704d1)) (q (w 0x1ee03d840283ef 0x1a4a103c2190d01 0x61c0964269811a 0xee408b837d82fe) (w 0x6bc0f382f6822f 0x9fc1b084a5032e 0x1aac2924197860e 0xac02941e78b6a))) (q (q (w 0xae042804d061e 0xfec3ab88150c0d 0x118c30686a90d92 0x1340bc8250809b) (w 0x1c27b84bb01f2 0x144c0b8802b000a 0xb0419080af0182 0x167429581e70572)) (q (w 0xbcc183806300d6 0x183c1a983310576 0x9c41a383130676 0x1b32015c07b03ea) (w 0x1aa436483c5102a 0x2a2026c4630c1a 0x144c3f4804b0426 0x94420d817907d2)))) (q (q (q (w 0xc1c02f802b009a 0x115c231832105e6 0xcc415d82b9057e 0x9c4189833b06a6) (w 0x167429581e703ea 0x1a02015c3470c1e 0x94c0ca81310446 0x1a440b81b304b2)) (q (w 0x107c2da80b103de 0x16741a9802b065e 0x1ec0fa83130676 0xae1a3860f04e2) (w 0x17442da86ab0ed5 0x12e0c9860f0a56 0x16c252835309bd 0x6bc183801d0142))) (q (q (w 0x12c034832f0cf2 0x159c01588630326 0xc4c1798271068e 0x1bda015c07b03ea) (w 0xac241404b81c6 0x13603e863c8057 0x1d7a029c1830ff5 0x156c2ae863d00fa)) (q (w 0x31c132405b8ab2 0x1ee22b823d031a 0x1272042c2af094d 0x163a050c5050186) (w 0x1f4050876b0ade 0x21419585050c7a 0x1ec299405b80b6 0xa7a03dc5210a6a))))) (q (q (q (q (w 0xa2c02480a18772 0xd3a0bcc2e104f6 0x147406180990066 0x68c18286e900be) (w 0x115c11e85170396 0x79e179855b0aba 0x17c1ad80af0a9d 0xb7c1ab41f5894e)) (q (w 0x1b8a128c7810e1a 0xcd43c742af8c96 0x1f40fa81e6857f 0x30c29241e78c7a) (w 0x156c2ae85730a3a 0xabc06180528583 0x14e2d48535047a 0xd7403d82e70a05))) (q (q (w 0x1dac05780c3018a 0x18f403e80530922 0xf7432840538582 0xbde3d785bf00f7) (w 0x3041ae82e70a15 0x50c089430f815e 0x13e408184750292 0x84c04c807500de)) (q (w 0xabc17b830f0092 0x148c231863d00fa 0xb0402985c10b26 0x16c0f383210656) (w 0x7d2029c02b0fea 0x110202dc63d00fa 0x76e0b3836903b6 0x1b520f3c01d0d62)))) (q (q (q (w 0x200c238843302c6 0x10ba0fac3db05de 0x7f436a837d080a 0xf6c23784710586) (w 0x79c33c42c188c6 0x79e0c985dd060e 0x6c40d780d503b5 0x90c0e941db860e)) (q (w 0x14d42c7845700ee 0x15620e9c5730b52 0x156c28e824389d6 0xd74173850885ef) (w 0x123c05780c10b4e 0x118c039869710e6 0x123c1dc86ba80e7 0x141c17082e70b1a))) (q (q (w 0xc3e05780c106ba 0x161203dc48f00f5 0x10fc25283e304fe 0xc1c05c808108ea) (w 0x84c187854f00be 0x9c40398577055e 0xbcc185802f00fa 0x36c37b407388c6)) (q (w 0x148428f875b041e 0x1f40e982f700e6 0xcac190863d010e 0x1ce01580530e2e) (w 0x37c3d181550c35 0x189408e8639019e 0x18cc12083b9030e 0x3043884155825e)))))) (q (q (q (q (q (w 0x1ff417082e70a32 0x9c42d482af02aa 0x3ec36f41558092 0x74e20e8173049e) (w 0x15cc29a808702a9 0xca4195832300fa 0x14c38b82f30c7a 0x6843e241558056)) (q (w 0x10142b5812d0eae 0x192c318851b07d2 0x123c32e807b0ad2 0x2fc376424f88ae) (w 0x5641f7838a861f 0x6540f686810136 0x740d885af0366 0x21a42598005060e))) (q (q (w 0x10fc1668785094a 0x15c405c87fd0102 0x1f4138855b049e 0x18f4179830b005e) (w 0xcac19483230642 0x1cc31e80870e2e 0x5660aa802b00a6 0x1edc14f80bf0665)) (q (w 0x2fe1dc804904f6 0x1ac25280b9087d 0xc2c017827100b2 0x2fc2d3424f85e6) (w 0xedc0cb8618817f 0xb84166829f10d2 0xc2c145835d087e 0x2e4179830704f6)))) (q (q (q (w 0x9c402482af00f6 0x1f41278307017e 0xbcc185802f0516 0x17b41dd851a817f) (w 0xc8404380be8627 0x1cc31e83290646 0x55401580530e2e 0x65c2cf40bf82b2)) (q (w 0xb3414f8869076e 0xa2c1ae843f05c2 0xbcc183827b0616 0x30438882ae82ab) (w 0x55414f83b70a2a 0xc1c13d828b0092 0x10fc434819705c2 0x9c4185835d059a))) (q (q (w 0x1f412780b905e6 0x18f401783290646 0x1c5c03982f30616 0x14c05f830f02b2) (w 0xb540e941558056 0x1e1421f84bb0c72 0x1425280070aa6 0x55404181e700d6)) (q (w 0x18f40178323017e 0x1c5c03982f30616 0x1e138802b00a6 0xf7408e814508ed) (w 0x2fe24783b9030e 0x21a41db81970a59 0x10fc17082cd053e 0xc1c13d80b906ba))))) (q (q (q (q (w 0xca4191828b049e 0xbc19580070092 0x1cc179830b0c7a 0x9c401580530e2e) (w 0x2114302400782b2 0xac31e40538b06 0x55602682ae80e7 0x19f20acc08700e5)) (q (w 0x83c0db41d382de 0x79e0cd875b062e 0x79c187c0870b39 0x159c307863d00fa) (w 0x1c2c1802b000e 0xc5e3fa859c83cf 0xc2a197c7690b51 0x7435843338516))) (q (q (w 0x12441048264869f 0x8f415781830c1e 0xc3c02685670b6a 0xee4271430f8c7a) (w 0x61c35083350fba 0x1db430686c900f6 0x2bc06082130a26 0x153c29584a50d0a)) (q (w 0x17c02c806900d6 0x1f4157812f0b9a 0xd3a03dc5670b3a 0xc1c18281b103b6) (w 0xf8c109847486a7 0xc9c302852b06d3 0xfbc2638681032e 0x181c079828d0716)))) (q (q (q (w 0x10f40ca883f03a2 0x2fc30683530322 0x115c23185cd0092 0x167403e82af025e) (w 0xc1c04082bb0642 0xbc307807b060a 0x18f42b382f30616 0xac0f38007061e)) (q (w 0x1e015863d010e 0x191203dc1a3107d 0xc1c00e813703b6 0x20c33c81af060a) (w 0x94c0ba8684817f 0x5c442e80b504b2 0xff40c3842a82e3 0x3c1644175875e))) (q (q (w 0x76e11b812c832b 0x1644286832b0109 0x18440398637010e 0x14da039c0070056) (w 0xbcc06180858dd2 0x9fc40541e78b86 0xedc313861d0c72 0x97c040876f0916)) (q (w 0xf6427e802f04d2 0x1d403783070616 0xcac19485370416 0x177c17984a70646) (w 0x79c2a7805f0c6e 0x1cc308863d00fa 0x1c2e185750056 0x64c43180be8593))))))) (q (q (q (q (q (q (w 0x153c02f82c90b56 0x184431e807d03ce 0x15d42ef802b05e6 0x20fa039c073000e) (w 0x1c5c30841e78336 0xb2600380730056 0x1434164832b0c21 0x566003863702b2)) (q (w 0xb2610e817304ad 0x164431e824f0c21 0xac039800702b2 0xedc3fb87fc849f) (w 0x137c0cb861d061f 0xbc14585df051a 0xc8c18382bb04f6 0x174a0cbc2f3060a))) (q (q (w 0xec41a9c83f089e 0x1241278196871f 0xa2c2d5838f0c4e 0x18f403e82f30616) (w 0xac03981590b22 0x1c30880070aea 0x1cc0c980be80e7 0xbcc185802f0bbe)) (q (w 0x1c0ac85910c7a 0x156a003c24f0056 0x1fd2015c559099e 0x159c02f802b068a) (w 0x11401f87ee8057 0x1dc06180990826 0xcac31e851d00fa 0x159c1798305068a)))) (q (q (q (w 0x1a015c5590056 0xac2ae407386aa 0xec42e9402b800e 0x1a7430740bf8ac2) (w 0x1a7429041598b3a 0x1cb434641978a6a 0x19dc08e424f840a 0xe460718111076e)) (q (w 0x16c19587f5032d 0x195c0ac41978186 0x40c3614159832e 0x21c37685210a66) (w 0x18f419585030026 0x30c06280af00b6 0x76e11d81da832f 0xc5c1ddc55104d2))) (q (q (w 0x65c2cb860f062f 0x5640388079012a 0x256039802b000e 0x137c16a875d0bf9) (w 0xe44296827f094a 0xeec29985210106 0xc1c0098495007a 0x1c403c802f0b16)) (q (w 0x153c36e853500be 0xcac03e820310e6 0x18f419083290646 0x9c400382f300b6) (w 0x564026814a82b3 0x52e0158073012a 0x183c0ac83170b2d 0x52c038807902b2))))) (q (q (q (q (w 0x256039802b012a 0x16a0a5c7f50b25 0x1fd428281598656 0x1cc01580950b6a) (w 0x30c0ac851e812b 0x153a0cbc5790b06 0x21c2bb4203809a 0x1cc0cb8202862f)) (q (w 0x3c21ddc0950056 0xf96089811b076a 0x161432c83b50855 0x1a6c2c344038b1a) (w 0x9a41c7858d042a 0x1b7414583170e62 0x1f403a806f0afa 0x160c0ac863d0a3e))) (q (q (w 0xac0cb857905e6 0x1cc1dd858f000e 0x130407d402b812a 0x185c305838702b6) (w 0x15cc17b82210902 0x157c40687170652 0x18f4179830b005e 0xa4a04ac0070056)) (q (w 0x56c07d84bf09ae 0x120430b82d5070e 0xbcc185802f0442 0x159a07dc0070c7a) (w 0x2fa04ac073012a 0x1a9c29640bf84f2 0x14c2ce41598c36 0x59c00d853a80a7)))) (q (q (q (w 0xb5402983c50546 0x89c21a845d0902 0xbc13780950dfa 0x18f402c82f30616) (w 0x65e003802b00e6 0x79440981590b3d 0xdc4028815984aa 0x26c1748435015a)) (q (w 0x13a43f886fd044e 0x154c26288690966 0x2bc00c835d059a 0xc8c2a7882b0602) (w 0x65c40687170652 0x9bc03e87ad00b2 0x18f4179830b005e 0x254003802b00e6))) (q (q (w 0x2040b3860a832f 0x9bc029827f044e 0xaec179830b005e 0x12d409d825480a7) (w 0xd8424083f707ea 0xfdc25a81588277 0x1fc411384810276 0x2bc1ae82cd10d2)) (q (w 0x14c40683230a9e 0x65c25383070576 0xbc137807d0f5a 0x1cc31e82f30616) (w 0x14e04a80070056 0x18142cb83b70edd 0x7c412a816f0b3a 0x59c434827f07ea)))))) (q (q (q (q (q (w 0x188430582d50162 0x89c040845d0902 0xbc13787ad0dfa 0x1c31e82f30616) (w 0x109405041598576 0x1b543ed853308ea 0x169410a816b0d36 0x66c134803b0a5e)) (q (w 0x14d40098049071e 0x9ec0ac880d0a42 0x1e425383070642 0x14c02f807700e2) (w 0xa2c31e807d012a 0xac17980730616 0x38c412403b800e 0x1cc07d803a80a7))) (q (q (w 0xb743e1403b8056 0x4a204ac45910be 0x1614097813d03ca 0x4ec1e983f500a2) (w 0x89c3f88481015a 0x5c279809b0a0e 0x137425980c10032 0x154c1ae851f1056)) (q (w 0x1c3c40683290646 0x2642c38583015e 0x92c23c8049071e 0x1eb42bb85590af6) (w 0xc2c017828b00fa 0x18f4183805900be 0xbcc00383030642 0xec01580730b1e)))) (q (q (q (w 0xc0402d8582802f 0x9fc12d40198ab2 0xa342c18553005e 0x1f4145838f0b0e) (w 0x64253857b0c7a 0x15642bb82f30616 0x6601d8073002e 0x160c00c830f0b09)) (q (w 0xc2c13d828b0092 0xec2ac802b05e6 0x1c35e8073002e 0x6610a8268802f) (w 0xd4a015c0cd0fb5 0x5c4289403b875e 0x18b429586ab0182 0x153c25484a502ce))) (q (q (w 0x18c034806b005e 0x1f4183830b00be 0x5c00382f30c7a 0x18b2028c27100e6) (w 0x18c035802f02ce 0x9c431e83070616 0x1cc00b800705e6 0x286352838e8137)) (q (w 0x1202056c35d0c0d 0x1ee207dc21b07ea 0xcc426e80fb03da 0x1bf207dc2bb04da) (w 0xa3407d412988ba 0x93408280ac81f7 0x10e410a81af0396 0xb3416a847b0902))))) (q (q (q (q (w 0x1c6c09480fb10d2 0xaec180826d0f5a 0x1cc2056c02f00fa 0x1894311852f0186) (w 0x142a094c38f0b72 0xd7414f82f1016e 0x16d42df81790772 0x4ee024828b04f6)) (q (w 0x8c29a806f09f5 0xd74057854f0e62 0x4743b7829f05c2 0x4f6024818d0772) (w 0x1204096812f07e9 0x85411b823b045a 0x1d403784ff04d2 0x4f429980c30a9e))) (q (q (w 0x1cc4306413d8662 0x4f4191860f0f9e 0x9ec094828d0276 0x4a614582bb04da) (w 0x1ad433f801501e1 0xa8c027876302ce 0x46c14682eb01fa 0x12408e8607053e)) (q (w 0x2040c6803b0772 0x183c2da860d0d9e 0xbcc09486e9064e 0x9ec19081a708f2) (w 0xa2c03e82bb04da 0x642b0403b805e 0xb5403a806f0902 0xc8c06188690a9e)))) (q (q (q (w 0xe3c2dc86070a5e 0xe3c30340198516 0xec29880190dd2 0xc2c145802f015a) (w 0x1c179863d00fa 0xaec1368073002e 0xb343fe401980a2 0x1eb407d88690077)) (q (w 0xcac19182bb04da 0x194c2d34081805e 0x2b62c985a90f52 0x41c16584110729) (w 0x168443483b10916 0x55c3cc40fb8516 0xa3434d82a90aa6 0x150c056841501f6))) (q (q (w 0x30c2a7807500de 0xc2c01780810b26 0xcac31e852100fa 0x11e4179859d0646) (w 0x9b40398017000e 0x6600c80510576 0x144c25284a902e1 0xc2c06086ab005e)) (q (w 0x1a4035854f0a56 0x16c03e805f00c6 0x5c138863d094e 0x6600c807305e6) (w 0x120420e82150fe5 0x14c443482cd05aa 0x30c10587310ae2 0x26c2b980810aba)))))))) (q (q (q (q (q (q (q (w 0x157c00383290646 0xc2c017807d0ab6 0x1ba428e80730c7a 0x6400b82f30ace) (w 0xd6400280aa80a3 0x144181830506b6 0x157c00b80070ace 0x18f4179830b005e)) (q (w 0x182a00cc0730032 0x59c25284c70462 0xaec22f801d026e 0x64c18381b1035e) (w 0x1a028c1bf0b2a 0x1e00c80170bb6 0xefc1e1835508f5 0xe2c30f4017800e))) (q (q (w 0xf041df80f3020a 0x1c1a386088033 0x1f400c81d080b7 0x66003856d0c7a) (w 0x168c22b819b00b6 0x1c00b862f0b12 0x185402f8820802f 0x1852039c7c1060e)) (q (w 0x199c1d8827f00a6 0x1cc1c5827b0c3e 0x11040c881c10616 0xbcc31e80830112) (w 0xf041df82a10786 0x162400b805b0baa 0x18ba00bc0070ada 0x16c23d801908ae)))) (q (q (q (w 0x64c2d18191077e 0xf0417983c30882 0x1c92003c007002e 0x5e06183d90e42) (w 0xa200cc2dd0725 0xb72014c37f07ce 0x20fc41181cb02da 0x91a029c105071e)) (q (w 0x16e0cd820d0b7a 0x1c5a039c0df0e01 0xfac3934081868e 0xf5c1da83788113) (w 0x2ae108872a8137 0x20d2056c7010259 0x1d0405640fb8762 0x4740af86d5109a))) (q (q (w 0x1241db80ad8232 0x2bc1ad412981c6 0x10c01e84fa826f 0x1dc0fd81bc8277) (w 0x2b607180ac827b 0x1f8415282890c81 0xa5c1ca81630822 0x10602081070916)) (q (w 0x6f40ce80db0259 0x59e0fd81598372 0x122c14b84210729 0x3d41c5416b820e) (w 0x10d41e840f587de 0x10c01e827882e3 0xe641da80ad0136 0xc6419c409b81c6))))) (q (q (q (q (w 0x101420140ad858e 0x10540ff86e106fa 0x6be1f48394832f 0x70608d82950821) (w 0xedc072828706fd 0x7600e86b283f7 0x153a0afc15f021d 0x97c29e421b80be)) (q (w 0xf241ac42318cee 0x9561778432849b 0x202a0fbc0c303ed 0x1eea12dc28f051a) (w 0xa2c0d740f781ee 0x9a412f876e835f 0x68438f864684bf 0xedc3a1426990a2))) (q (q (w 0x8c6118811a84ff 0x101a144c2171059 0xa3e0ff86e106fa 0xa4e359834f0365) (w 0xafa150c193102d 0x1f429842bf866e 0xb1411c42dd861a 0x121416f8780858b)) (q (w 0x8142ac42e988c6 0x734378880085e3 0x99c0a1823885ef 0x82c06186c50cde) (w 0xc061ee82388287 0x192a183c3e90f19 0x10c2187c51b07ba 0x11ac054431787fe)))) (q (q (q (w 0x2a61bd83770042 0x1cf2193c82903b5 0x9aa198c0c300ee 0x47a193c267064e) (w 0x8243b181db0e8e 0x1d52193c363064e 0xfc40b84045808a 0x8b4240847f07e6)) (q (w 0xa1c03a80a882e3 0xfe01f809880eb 0x2a61bb80eb06f5 0x3ae22c81050461) (w 0xff428d83010855 0x3a41bd42318ec2 0x1426c40e9850e 0x9361798305049a))) (q (q (w 0xb5423d845b08e5 0xc84194832310d2 0x1b7431e802f049a 0x1552180c2f3068a) (w 0x11943ec8285105e 0x156a1a7c37906ee 0xc042b343538cae 0x1ba42b3437184e2)) (q (w 0xdc617983710ff2 0x14821bdc6570b39 0x414391437f8dd2 0xe1c180837a870f) (w 0x3c21c7c18d04e2 0x45400f842b07ae 0x7e43b186f90802 0x69c0c6838f0412)))))) (q (q (q (q (q (w 0xb9c05b86a2871f 0x9ac2d3818b0a12 0x68442843bb87b2 0x46c33b825d0783) (w 0xeec061837f020a 0xdea1bfc39d05e6 0x24c029437b87b2 0x11e41bd86570b3a)) (q (w 0xe3c138830106f7 0xc06003839d06e2 0x1241c7c6770235 0x8240fc83bb8df2) (w 0xe741b883010787 0x112c1a74301800e 0xd3e1eb87390fa2 0xdc629786e90c0d))) (q (q (w 0x15ac32b85a1002e 0x15d2180c2f30602 0x2a21e2c39d0462 0x3c008800b04e6) (w 0xb143c082e90632 0x115432d866f058e 0xf143bd83630aea 0x102c3f64273873a)) (q (w 0x1dec2ba82c50ec6 0x16aa139c273078a 0xe1c1e4c611044a 0x14ca1e8c18d0462) (w 0xf6617983d38dd2 0xf641d186e90a59 0xe8c30243d985e6 0x7dc1ec83e78c1a)))) (q (q (q (w 0x21bc2d543d98eea 0x14dc061801704ce 0x9421f7c2f30dd2 0x196c128c7810632) (w 0xfbc1f8c455058a 0xfbc1f8861087df 0xf661ce83d107b2 0xf621f7c40b0725)) (q (w 0x69c1ce82730786 0x15ac0fb837087b3 0xbcc18083d90c4e 0xb543de4301800e) (w 0xc84064856686e3 0x15643bf8783015e 0xc04003839d069e 0xfce3a5863c87b3))) (q (q (w 0x4de1a28137064e 0x164017874d0ccd 0x1b7431e83590036 0xcac09b872f060a) (w 0x1dec1ce82f3068a 0x15642b383310a3a 0xc04003827107b2 0x204209bc30105e2)) (q (w 0x147c2c182f18656 0x93a193c18d0d8a 0x2bc0648321012e 0x165c03881b8812f) (w 0x47412480e1033a 0x25c024848b0a82 0xc9c33d8265070e 0x11e41808007073a))))) (q (q (q (q (w 0x1f5a04bc137031a 0x5f42838699016e 0xbc428f42498316 0x160c12486c5049f) (w 0x1be408a424986aa 0x44407180730cee 0x18ac299411186c6 0xe8c315852c85e3)) (q (w 0xcc41f3834505e2 0x25c1ce82490222 0xf0c00381370602 0x25e003839d026e) (w 0x32619580b30191 0x161c198852f0c0e 0x198a04bc301012e 0x15d4162845504a2))) (q (q (w 0x15ac13983c50ef6 0x16441f88772826f 0xab4056866e8493 0xcc408887750cc6) (w 0x2b61ce83d10492 0x4a42a287790c25 0x2b2124c6270b0e 0x25c09b82490786)) (q (w 0x25e003839d0602 0x2b60ed808b0569 0x2a413d87890539 0x147403e80c300ea) (w 0x159c1a286e90c7a 0x1dec1ce82f3034e 0x1d624884950aea 0x164033802f05ad)))) (q (q (q (w 0xc1436e863d06b2 0x19e195834505e6 0x12b403e803f09c9 0x147431e80c300ee) (w 0x3a42b3834500ce 0xe741b180750ab2 0x12543bd84910aea 0x8142368026807f)) (q (w 0x15ac1b1803f0412 0x1c1ce82710ef6 0xeaa01fc097092a 0x1dda03ac28701ca) (w 0x1bc2a7808b0cae 0x13602682008153 0x30c05480e989fe 0x18341e9860d068a))) (q (q (w 0x86c02840a985e6 0x18f4126807d0106 0xbcc0c988650dba 0x3ac3bb4051868a) (w 0x1c5429680c300a2 0x12405483a30c0a 0xd6a004c39d0012 0xa7c05b83751082)) (q (w 0x5f43f084430a12 0x122c1ca83970316 0x125407d8297020e 0x2a602483630922) (w 0x150a075c06f0405 0x217a07dc0750152 0x3ac07d825f04ea 0x3ee0618075068a))))))) (q (q (q (q (q (q (w 0x167412f80ad0b2d 0x97c0568012826f 0x4dc38a80fb0a42 0xd8c03980750cae) (w 0x2624a8009073a 0xa5c08383070729 0x30c07d80eb0afa 0x93c03a8583068a)) (q (w 0xe7400487730b06 0x12bc3fa4009892a 0x13f412f80a90027 0x124406184af01d6) (w 0x16443ba808500ea 0xe7417980090e76 0x13b2004c491092a 0x10403884ff0746))) (q (q (w 0x1061ce877d0372 0x1040ce86f9071d 0x2408880490d72 0x25c248849504e2) (w 0x26003839d007e 0x106037808b0a9d 0x97c020804d0ac1 0x14bc06180510b42)) (q (w 0xd141c885870e2a 0x181c31380490c26 0x1361ce82710ef2 0x9840fc86f90e45) (w 0xfc02680090412 0x124424a8007073a 0x1e343044009812e 0x8c4082862f0b46)))) (q (q (q (w 0xfe02483bf0d86 0x16241bd865706fd 0x18541f881110c5e 0x12401f86290746) (w 0x1c1ce861f0ada 0xd143d5403f8012 0xfc24886090c5e 0xeec2b6403f8012)) (q (w 0x187c01f820903f2 0x260048007073a 0x15a201fc163081d 0x10ca026c571069e) (w 0xf5c33f88190586 0x14b4250860480a3 0x9ac057835500a2 0x1c1ce818d0d8a))) (q (q (w 0x25e374860c810b 0x195c2d380170a66 0x21430c81290b1a 0x1a41e5408585e6) (w 0x12411f859f023a 0x18742968549047a 0x634362826500a2 0xc64243874a8153)) (q (w 0x196c16383390c7a 0x118c0fb83470cde 0x21405486350c1a 0x136003839d009a) (w 0x14cc061804101d1 0x195c3d4825f0dd2 0x183409483450b1a 0x12543d885710c32))))) (q (q (q (q (w 0xe741d0839f009a 0x10600482f3000e 0x1361c781690855 0x19dc024876307ae) (w 0x7e428e85330a5a 0xf5c30240858416 0x1241c781690856 0x1f6438a85670153)) (q (w 0x18ea056c007073a 0x1241c780fd0cae 0x7e43b180ad0ae2 0xe040428007073a) (w 0xe7c1d0839d0082 0x15d2056c009000e 0x2a2074c5690d16 0xe743ec80e90e2a))) (q (q (w 0xfca054c007073e 0x18341c780fd068e 0x1d8c05485710092 0x1c1d0839d03f2) (w 0xe7402080ad010a 0x24003839f0742 0x1d8c33b804c810b 0x15642c686590092)) (q (w 0x10410281f9010a 0x1c1cf83a1073a 0x25c2c6404d8012 0xe8402684950a66) (w 0x1041058205000e 0xe5a004c00905e6 0xecc1a740198032 0x1362a881da8083)))) (q (q (q (w 0x19b2042c39f0ad5 0x25e003867906d6 0x2a630c83a10c25 0x29a056c7d10fb1) (w 0x2dc291835b0642 0xd540f085b50dd2 0x684010802310a2 0x61c1be850b01e2)) (q (w 0x41441c811b031e 0xbcc1b3839f0b72 0x1242bc8007073a 0xbac15f40218b7e) (w 0x19fc1be843300a2 0x842db87d107ae 0x164c2ae839d0b7e 0x8e00480070cae))) (q (q (w 0x41442f81c110ad 0xe8c1d085b70b72 0x195c2c98023082a 0x1c2ae839d0092) (w 0x2142011c00908f2 0x46c1be81df03ba 0x12432b85930e12 0x16fc011855d073a)) (q (w 0x1c1cf85b90746 0x3f41f240518012 0x29e370821302fe 0x29c29186e90b69) (w 0xf5c0fd86570b26 0x16dc011857905e6 0x242ae804900a2 0x164c2e380528047)))))) (q (q (q (w 0xe842dc80750cae 0x1c2ae80230b7e 0x2402885b708f2 0x193c12085928047) (w 0x170c2bc851b042a 0x242ae80490046 0x14e14782be80a3 0xc8402986e70a45)) (q (w 0x16dc27083d70e72 0xbcc02885b9073e 0x118c2ae8579073a 0x2400380230b86) (w 0xf740ba4051882a 0x4b437c83ee80a7 0xa141f040e988aa 0x114c17e878f01d7))) (q (w 0x102407480fb834a 0xd8c03a84f900e6 0x16dc2dc827f08aa 0x1442df83a30742) (w 0x157401185c308c6 0x8e0048007073a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6980034645),(4,1139516814435983424),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1143967637505220663),(11,1153027619761234077),(12,628947897750361596845895303334),(14,3136216737647807332357),(15,1044931881915957381),(16,261368098365308352427085218626319543869504),(17,9445872475406900830272),(18,125359158239381),(19,71335183677961894102401192),(20,5111761501465224958596606862622853),(21,42540427933791409278506617728847569065),(26,13825794191),(28,9076870068535266394247),(29,436896997912928321),(31,1080995317645164721),(32,9445872508951535820988),(34,87971467542661),(37,1031427681043259561),(38,9334921801040758481065),(39,1144045712428351662),(41,77380661434357071431966889),(43,7637744768020833730696),(45,9372053975570247237780),(51,38387158345452511360991261),(54,19949194611137382822494212),(57,9335097462319832473769),(58,127008962322565),(61,1040432130579153043),(64,53332488675393),(66,126455112343653),(68,4686026999605779816518),(74,76775645023141753464930473),(75,3726634162789846261780),(77,1139543212245295273),(78,981890832444645522),(80,1040432130579153028),(83,5132046373951305466414214350438532),(84,1080990369707794532),(85,139100368961693),(86,77380587593330981445533873),(95,59848580340443732211957862),(99,77078356160951919358492861),(100,572010484829167645),(101,2150165702038314504837535380291612),(102,9076883578782177681577),(106,454892702778163205),(107,88255422209552704338296836),(108,1747451633954234372),(115,9335097462319832539309),(116,77077581330138582339649705),(117,1139538264443338957),(122,4169432591651031146543),(123,17614360195764928077432756408097587204),(124,1324087980348203014),(125,344407298688905239541844716536086075170880),(133,74357498236005667501957255),(134,69520245214845237038596230),(139,8892168405978568753288),(143,8781695141208258961583),(144,1769972931565568044),(146,1026924081684324520),(148,139103590326441),(149,53332152950839),(150,12483674284),(156,436900846606229533),(157,138549807693961),(158,99517480599709),(161,1153061709319512221),(165,7084369431119534923840),(166,71939646596761015184359593),(168,3837386693622905561120),(169,69822679752751),(170,77075773283475638532628565),(172,846776247426293908),(174,2576168110887181895000463889670188),(175,1035927981732978822),(179,815247201408360596),(181,9482711948955758174343),(184,21103786607845476247582132495257681956),(188,1085460424365236293),(202,981897982156128310),(203,42540468506036743741594133699188523060),(204,47832917008403),(215,1044962118283944007),(228,47833118335014),(229,104465886920854),(233,105015239254048),(237,106115691372716),(243,1040432131384615062),(250,77380587633869977779019957),(253,129757741392005),(256,761196308493156485),(259,2150158270771006118245676999884844),(262,99517749108884),(274,53332153114679),(277,2576128490155799620174094440783916),(278,8523595835),(280,77380661434357071499550913),(284,140200686117036),(289,1139511322314252340),(290,633902378470275642222282490038),(291,76775866208404963610247316),(294,2069045968353243100729199479398406),(298,9445818463007429730480),(301,2150190460839210870385628521054212),(308,77077581330118790929023142),(312,67),(314,109411205955716),(315,51682885427238),(316,124804368744580),(319,1148544913941799047),(320,1747442840008957956),(321,30225949706249592599789572),(324,14905446628856175190060),(328,1468220762757849127),(329,2028451434957260099604201764700166),(336,382841706145816605),(337,15053020595190753755202),(339,112709740839044),(340,4685981958661636603942),(341,113809252466820),(343,1148518521837527190),(344,120406322233476),(345,436895897461628957),(346,1040435979809554582),(350,83018967064646),(352,77380661434357069687201961),(354,1148557008569901247),(356,508942495712141344),(361,3837386691975785865248),(365,633902075796053850299794063534),(366,453124441942654536740139360338),(372,9445881522749001294014),(374,508960089911697440),(379,5192905994554511962466671706652840),(383,14631461010),(391,9408979020804653899959),(393,77078356138428423997939765),(395,77380144830941916288377008),(407,1134990129024237622),(409,109407715909714),(415,69825498669118),(416,53332421550112),(420,53331683303456),(422,69826371084375),(424,572017631654699070),(425,819747499681701973),(434,15436906723),(436,9335178527112722489501),(438,122407539720160235898421252),(440,274853518949503037197898629126),(446,132503634845865),(454,572017632124526614),(455,8560158547195238596744),(456,1031430429688012936),(458,1071984270166769830),(460,125906229469331),(478,15053034108739421585474),(480,1040435980078080166),(483,441403896880578610),(484,1144014369366663253),(487,4169432590551519699012),(490,1639371844329504812),(499,131956697014368),(508,30240126844950),(509,13503584177088541343790),(516,1148545463832297679),(519,1080995317645164718),(524,76473781971626089083576337),(527,1148557008100139191),(548,9408979020804116955332),(560,125906229543045),(564,140204578291884),(580,1153061708313116862),(581,127005405552775),(582,1139514621720789020),(591,436899746758762513),(592,436900846605959197),(593,1751958533056086060),(594,1787965337157812228),(596,1823994134176776196),(597,9224412492627606724791),(598,103366241001619),(599,17046446175),(600,100617462030469),(603,3252517),(606,3252519),(608,3350823),(609,14352044320389790793794),(612,1819512527466643500),(613,1842030525603495980),(616,131952670482535),(617,262473514794756239832709087236),(618,3252551),(619,3318087),(621,76473265944723366846775390),(622,14942340130748496445506),(623,14610298737421724516418),(627,51682885648391),(629,139100503318685),(634,80273342496852),(636,864771401797632064),(637,138548264091780),(640,80273342496854),(653,1148557009375518910),(658,1148557006153900192),(668,60480052568102),(671,9408979020804116619421),(672,1085494515534733448),(673,819735405523927094),(674,9408979020801700700329),(675,9408979020803646873781),(676,9408979020801700782261),(677,83019638169685),(678,9445881510650816422063),(679,92919471194260),(681,123314344747336099095494722),(682,981897982156251301),(683,33539064520742),(702,810728206269186100),(714,1491011),(715,80273342496864),(722,9261089781600605954142),(741,47833118335029),(743,108314177495172),(744,47833118335026),(745,8560329705973257527465),(747,1148518522441482390),(748,1026940575633997924),(750,32989040254996),(752,1148518522240204950),(758,1148550411634393254),(779,572008833883758630),(789,53332622876701),(792,9445881522748464226476),(796,463924093772251215),(797,1080990366620786742),(798,51682885672982),(799,69825297276990),(800,8523332619641111781512),(801,1153060604975915181),(804,572008833883758614),(805,140200551833772),(806,34088551882774),(810,47834460635191),(811,69824827531319),(813,1148557007965921468),(815,8117378109641878962228),(816,1148557009375428796),(818,51682885673030),(819,30830486412040401280090116),(820,54432134520902),(821,9408979012556504359090),(822,47834460618772),(823,1153061709319864508),(824,1139543212245418148),(825,572024229194113079),(826,125351372841056),(828,30240126828564),(831,9445872508951536042172),(832,262470492037476332793191841836),(835,9445818439365111021737),(839,1148522370866495638),(840,1148524020133937302),(842,1044935730206638215),(844,9445872497403912134830),(845,572019281996005438),(846,1139516820879220884),(847,105015844151461),(851,1139511323186667668),(854,69825297342526),(855,15089914069593136472110),(859,8892375573760652378248),(861,77380587593332631719485609),(862,8523538487),(863,69823350931488),(864,1143997327339405366),(865,1085473624411127944),(866,1153060605781213341),(867,35738154885168),(869,53332153090118),(871,1157564208629153856),(873,123615875171906914477318165),(874,139100905971886),(875,32989040255012),(876,138550679625751),(877,100617461989524),(878,572010484829143110),(879,34088551882790),(880,139100905914525),(882,571992890495377446),(883,414377900465627165),(884,436895898602479645),(885,69822679785510),(887,114905475416096),(889,468430992873914404),(890,292763116058705949),(891,103366375415972),(892,1040433780048076967),(893,9224480046622017282195),(896,9335097462319832473764),(897,121501739794500),(898,9224480046622621188243),(899,108308070047826),(900,1040437078246555702),(901,9224227824150620070042),(902,9445881522749001547966),(905,53332153073696),(906,436896998315434013),(908,495453140528291910),(910,572024230469492830),(916,9076870067985174544455),(920,1139543209829392544),(921,1040435979809603759),(922,1148524020133937318),(923,9076843046387409870919),(924,9445872513900143747260),(928,124807187701924),(932,1040432131183132807),(935,9445881521099733713007),(937,9445881522745175892149),(940,100615448461408),(945,139101174472878),(946,17282012711237326575327518455906025508),(947,53332622811168),(949,1148557006153785504),(951,1044935730676441223),(952,824258248953725061),(953,1080989266974941236),(954,1144046262049292393),(955,1080989267109158966),(956,131956831232101),(957,131956697530473),(958,103366241173637),(961,77380587534779238151790760),(962,123314603042287727034376258),(963,53332421115933),(967,981897982156210240),(968,58830852235300),(969,9408979023552426025150),(970,572017632124346423),(971,30830043577577798159613956),(973,1139542110049312935),(974,468430992672219143),(975,69825296998447),(976,88859885128367218314625047),(978,486445941273698372),(979,1139516820879220900),(981,8523702366),(984,141295700803648),(985,1130533264413204676),(986,1035953270835454006),(991,463906499438460975),(995,74357830281905344559374511),(996,1148557009375109293),(997,119860593524822),(998,792726454156722215),(1001,9335183005420361162902),(1002,32038674285319895036256262),(1004,132504104681649),(1005,9445872513898734149806),(1007,1076452127142633573),(1009,463901001544548359),(1010,468430992672694351),(1011,103366241173661),(1012,77078245480485829779841196),(1013,9445872513900143747292),(1022,53332153073729),(1023,1062977070912282788),(1025,9445872508952140120269),(1026,77380661434330680401559725),(1027,1139514621721640988),(1028,1144006672517021758),(1030,4685909891720541642781),(1031,62128917299217),(1033,1031427680908943508),(1034,9445881521099398504670),(1036,9445872506201078988956),(1037,69826371108929),(1038,53330676473904),(1039,9335137996365948010660),(1041,1071983716921057446),(1043,571992890830938160),(1048,122602056712224),(1049,436884902144081949),(1051,53330676531260),(1052,8560329682331811217544),(1053,1148557009375502556),(1054,1148524020133838998),(1055,1040432131183288470),(1057,91816603738213),(1058,1031424932129874068),(1060,99515802632276),(1061,86321663098964),(1064,1040435979809603750),(1065,47834460635158),(1066,9408911461862038323398),(1067,1071983720276615337),(1069,1035947774888738918),(1070,14905446628856040955950),(1071,1040457421293019305),(1073,391858251249393671),(1075,9335137994714465509540),(1076,262474119257666047147430658054),(1078,436895898468089885),(1080,2251609936497483573855380341899308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2702953,get4 s2702953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2702953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c34c80250c81 0xa5c083848b072a 0x56403c807109f2 0x962ae80490a82) (w 0x10ca028c2eb062d 0x1443c782ef07b6 0x146232846706fa 0xe7c2dc83670049)) (q (w 0x240038023073a 0x123403385b4804b 0xe7c01185ad004a 0x52a012c009000e) (w 0x20541fe833b0c62 0x14401285c30f92 0xe741cf855d0b72 0x960118009000e))) (q (q (w 0x10cc3cd829b022d 0x1b540fe817f0856 0x219c1bc844b0e72 0x16dc1eb855d01c6) (w 0x24003839d004a 0x10341c940258046 0x119c3c7812d0df2 0x1572028c44308ca)) (q (w 0xe8c2db81118252 0x8c01281178b7e 0x164a011c009000e 0x15741d186570042) (w 0x1ba42914021800e 0x8402485410dc2 0x16fc3d885b90d9e 0xbcc1d1839f0aba)))) (q (q (q (w 0x242bc8023000e 0x9617983028043 0x5fc21682990299 0x148c37081ff0802) (w 0x94190832b08ea 0xddc13d828500a2 0x1c1ce836300e6 0x8c2db83d70d9e)) (q (w 0xd62012c0090aba 0x136c190830302f2 0x1c17986dd0706 0x10543d886cf068a) (w 0x1cc3e940518046 0xf5c02841378896 0x942dc855d0b6e 0x1c1a028c0090042))) (q (q (w 0x33c36988670aa6 0x64c0d685dd0c72 0x16dc2dd85ad05e6 0x1440f280250b72) (w 0x15e401086cf0aba 0x148a012c0090046 0x942c980a70e2a 0x15e40fd804900a2)) (q (w 0x1b3c01085b707ae 0x96004855d0046 0x13e40d182bd03a9 0x1164145829702da) (w 0x1c2442f8857012a 0x1d423c86570b26 0x16fc2ae83a10b72 0x3ec27c4051800e))))) (q (q (q (q (w 0x115413f840901d2 0x1cc02885c308c6 0x15742dc836300ea 0x16dc01285bf0742) (w 0x24003839d0042 0x1c40b584f88043 0x1242a0815900f2 0xe7c2dc839d0aba)) (q (w 0x1232012c0070b6e 0x16dc1cf802500ce 0x1b3c01080070b5a 0x2401184150f62) (w 0x45c00480210222 0x2600480070042 0x18c2010c3dd0259 0x8e3708213080a))) (q (q (w 0x96232833508e9 0xbfa028c0f3035d 0x1f1c0964067863a 0x10a207dc44b08ce) (w 0x914202819505b2 0x1b840ff8337066a 0x4461eb85ab0a42 0x1c3208bc3a70ffd)) (q (w 0x12a442e414b881e 0x52e174814a82d7 0x5d603e80c10131 0x47a0bcc17310b9) (w 0xc7c17f418f8816 0x68425581e300ba 0x6be0cd846080bb 0x1b20e0c4590f8d)))) (q (q (q (w 0x9b4141406d84e2 0x78622b87e883bf 0xb020f1c26f0ccd 0x124c11841f7891e) (w 0x8e247802283f3 0x21a20ffc26d09a5 0x12440a1420384de 0x84e137825a8287)) (q (w 0x65a10dc44d0b49 0x1eac0ae4197891e 0x8c610884ac82bb 0x14ba0cbc211032d) (w 0x8211fc607101a 0x86239847708ce 0xc8413d87b308e9 0x113c0ce80e88483))) (q (q (w 0x84405587e701b6 0x9260b787cc848b 0x63a127c7370901 0xd8c02e812d0752) (w 0xc64244405d8c96 0x7d4215833902c2 0x14fc3f583d70766 0x118c39c86d5080a)) (q (w 0x5cc26541f5891e 0x1b540ac417382ee 0x216042856882b3 0xbcc33682410609) (w 0x1472120c007073a 0x172128c567101a 0x15d4231818f0daa 0x13442b5836301ce)))))) (q (q (q (q (q (w 0x1b7212dc39d0ef6 0x80a01dc2f30076 0xbc12683290646 0xec12fc2f3061a) (w 0xee17983450dba 0x1b7430b80510901 0xb540ae4051868a 0xbcc1a286dd09b6)) (q (w 0x57623a845b0012 0x9861eb870308e9 0xd1436e83831035 0xa0e003827385e6) (w 0x116c13083710481 0x19cc04182110902 0xf5c2d0852f0442 0xc3436e802f101a))) (q (q (w 0x20e1798009068a 0x1c041bb80250aa9 0xd8c370805d07c6 0x159a012c18f08c6) (w 0x1024012851d0e2a 0x1dec1ce836301d6 0x1c2ac84d10ad6 0xd143d5803a804b)) (q (w 0xcec199885480bb 0xe5c07981c8831f 0x1c1ce88530516 0x15d422a8087810e) (w 0x1dec268856b06c6 0x1b20e4c55b0012 0xd6c00d8059017a 0xc841818305049a)))) (q (q (q (w 0xbc2f681650fb6 0xc34185826f0516 0x146c1c0800905e6 0x118c24788150676) (w 0x1b62b38007010a 0x156a0b2c22100a1 0x9bc0b2803b0486 0x9441a286dd0f56)) (q (w 0xe041ce82f30ace 0x15d40048007010a 0x3ec130403b80da 0xddc13d80e70daa) (w 0xd8c0e0845907ae 0xbc15b81de80db 0xc34185835900b2 0x6c13d84490676))) (q (q (w 0x20ec19083050606 0xd9c17985670aea 0x5742b340858076 0xe0420a812f028a) (w 0x9ec1818321022e 0xec1eb836306ee 0x2141798007073a 0x1b40b2855a81f7)) (q (w 0x1c1ce80090076 0x3ec013856705e6 0xf5c003839d06c6 0x161a036c0850076) (w 0x1c16a838304be 0x113c0e740fb84de 0x514130412f888a 0xddc1bc802704f6))))) (q (q (q (q (w 0x9e1eb821b025e 0x85401382210ab5 0xec1ce80fb0902 0xc3403e87ab0dba) (w 0x1c0368567068a 0x9e1798009010a 0x16c02f81b50481 0xe743388377088a)) (q (w 0x1f423c803b07ae 0x1c2b38345061a 0x16e01382f3010a 0x16c13d880704c1) (w 0x1f4406803b0436 0x2142b38345061a 0x16e01382f30012 0x20c1c187950ab5))) (q (q (w 0x1b74137802700b6 0x2140368567068a 0xec004800705e6 0xd8c0438008804f) (w 0x13442b584550ef6 0x942ad8027000e 0x9c402e4025804e 0xa2c15e82b48077)) (q (w 0x42408f839702da 0xd8c003839d08b2 0xd54127830a80b7 0x20e22c806d844e) (w 0x15d41ce808585e6 0x13442b58363004a 0x9c00380090ef6 0x96012857506a6)))) (q (q (q (w 0x9c012825b0391 0xd8c0424025800e 0x9c3bd84d10ad6 0x240128007073a) (w 0x97a012c02506a6 0x12bc3fe830b059a 0xbcc31785df0b22 0x146c029864a804f)) (q (w 0x9c3084053891e 0xff40c78814810b 0xbcc0428463091e 0xe04003839d0012) (w 0x6c16581e2810f 0xc14181835700b2 0x3343ed83210632 0xc34185828b005e))) (q (q (w 0x123c28d88150676 0x21c222844b010a 0xe04012800905e6 0x18741cf86268037) (w 0x1d9c1668202805f 0x1ff41a0830b09ce 0x187c30383470172 0x16600382f3073e)) (q (w 0x1aec157812b0b3d 0x1ff418682e100fa 0xbcc02c8605068e 0xbc2478025073a) (w 0x21600480070036 0x1202043c6750c0d 0x113c1f481d5042a 0xa2c03e8397072a))))))) (q (q (q (q (q (q (w 0xd1422c86dd061a 0xc0c1de8372819b 0x6ac151843504fa 0xd34240835108fa) (w 0x1e5c0a9815b104e 0x218c0cc806b000a 0x167411086e5012e 0xe04179803b0c12)) (q (w 0x5942c140058b2a 0x5942cf40978aee 0xbcc04b80050c0a 0x20fa002c007073a) (w 0x1b4186844f00fa 0x11641ce82f306aa 0x2140128005000e 0xa0c30240058012))) (q (q (w 0x21400280590c26 0x1b4c2ce40058012 0x1c1d2803b09de 0x19b404182710702) (w 0x166003839d05e6 0x16404b85cf0141 0xd9c00482f30036 0x9408b80e5082a)) (q (w 0xf5c1b1837704f6 0x6e003839d000a 0x16ac31c86d30aa5 0xc8441d862f0c4e) (w 0x14179866d0606 0x5aa02cc5950036 0x1efc0d6806300d6 0x16ac0c9867910c6)))) (q (q (q (w 0x1654179862f0c4e 0x79436b811080db 0x1b4247883b0cde 0x219c1bb80cf088a) (w 0xe7438a805904f6 0xf5c012824b000e 0x166004801b000a 0x4dc19080a708e9)) (q (w 0x1f41ad81fb0092 0x12bc29b863d0172 0xf5c003839d0012 0x202036c025000a) (w 0x1b4041c83b0642 0x1b600480050e2a 0x14aa042c0490d6d 0x19bc01183210dce))) (q (q (w 0x1b4308848f1076 0x1b600283d705e6 0x164050c5cb0b39 0x10ca02cc00900da) (w 0x1b612c816f0dde 0xc840f2851f017a 0x160c247866f032e 0x2402c85910cbe)) (q (w 0xf5c1b38007073a 0x160128415000a 0x1eac11380fb0901 0x2417983450dba) (w 0x12041c1830a80b3 0x164303822706aa 0x6c004800705e6 0x12c43604005800a))))) (q (q (q (q (w 0x6e0f38053037e 0x18c416f831d10b5 0x1f24247854703ee 0xb7c18e85d880a7) (w 0xe7c2a381f70c62 0x19ac24787c900a6 0x66c00d8365005e 0x150403b81668037)) (q (w 0xcac0248537005f 0x14e1798611060a 0xc2c190828b0055 0x146c01282f3060a) (w 0x123c40a833b08aa 0x94002805308c6 0x1242a081588057 0x17c012800500a7))) (q (q (w 0x4ac3da402b8056 0x1c00d802b010e 0x6e00280250012 0x1c1ce82f30199) (w 0x166012802b820a 0x6c02c84b10eb1 0x166002802503ce 0x5942908049005d)) (q (w 0x2034003839d05e6 0x1a642138640805f 0x1c42cb848b052e 0x150436a815900f2) (w 0x9ec18283210092 0x94179802f0cda 0x164004801b000a 0xbc02f8052805f)))) (q (q (q (w 0x14b2017c005004a 0x2034275823f073e 0x1400380870012 0x1ed2029c02f0036) (w 0x6c01780530cae 0x14012809b000e 0x6e3bc80a8800b 0x192c0d8819110a1)) (q (w 0xf9c1c0805d004e 0x33c13880090ee6 0xe7441c811b027e 0x1400d81050092) (w 0x2fa013c025000e 0x12c4045808d04ea 0xe04012802703ce 0x9e00380050036))) (q (q (w 0x9c3bb85cb0ee5 0xbe0048007000a 0xcac29683a30a65 0x5943ba8245060a) (w 0x1ddc00d839d05e6 0xbc0048005004e 0x1c1f38007004a 0x6840744027800a)) (q (w 0x4143258851089e 0x1dd401d83e6805f 0x46408d813f005e 0x6c1c0839d020a) (w 0x14e00387730092 0x1dcc02985cb0eed 0x1c00280250012 0x214432a877680a7)))))) (q (q (q (q (q (w 0x58c0a688230516 0x40408c811b0d3e 0x14c0ac8123024e 0x6c024802700be) (w 0x140128007073a 0xa2c17986ca8037 0x9e00d802510be 0x18d2029c05d0c4d)) (q (w 0x1c02983a10506 0xf8c2a582ae80a7 0x414981e50482 0x188c31c81ff0006) (w 0x19b415d80250c52 0x14c17983050646 0x1400d836704e2 0xda415740018012))) (q (q (w 0x14bc1a3863d00fa 0x14c23180010742 0x9400382710036 0x14182832b0642) (w 0x161a000c2f30012 0x4001c58d0742 0x60028007004e 0xe7402d802f0129)) (q (w 0xe741b18073000e 0x9400d8005000e 0x4bc0e9811c804f 0x153c03980df015e) (w 0x6c024854b055e 0x94003839d0012 0x9c4000805f00a6 0x1400380270006)))) (q (q (q (w 0xe8430640018012 0x1c01380010c0e 0xbf437d4001800a 0x3a413f81950a86) (w 0x16ac23184550812 0x2401d807501d6 0x941b180730702 0x4ac003839d0036)) (q (w 0x42013c0090002 0x9fc2be81a50e0a 0x3a403a80eb0812 0x25c2c8846308aa) (w 0x1cc004800105e6 0xe7400d802506c6 0x9c050403b800e 0x9e00480010076))) (q (q (w 0x9c00185cb0c75 0x1400480070002 0x6c09480248003 0x8f417440018002) (w 0x94c0bc82568007 0x7c0a480f0800b 0x5840964009822a 0x9e413a85d28037)) (q (w 0x7a40f884c8803f 0x7ac0f984c8804b 0xe6c2278850804f 0x18fc14583e9042a) (w 0x11641868311071a 0xfa4394830a8077 0x142029c4810c7e 0x14611083450c7e))))) (q (q (q (q (w 0x1ea02cc2f90619 0x194254405b8116 0xa013c02700c2 0x19406a400388ae) (w 0x19602486c280bb 0x1ce22384510399 0x1d61048239018d 0x10ba010c7630041)) (q (w 0xcb41af404f809e 0xb8c192820680f7 0x1c7421b82dc810f 0xd6c043835c812b) (w 0x5dc14440878ece 0x1ea04bc25904a6 0xcb41ac407b85ca 0xc941ad409b85ca))) (q (q (w 0x3f403240a1867a 0x2a611a8480814f 0x137404b82c90049 0x18603085dc804b) (w 0x1a1a04bc64b10a1 0x2fe102804d092a 0x1ce419081e500d9 0x1b623183d71076)) (q (w 0x31e1c782370781 0x33617582ef0015 0x5c206ac2370e15 0xb3c33440e98d5a) (w 0x42c040eb8fca 0x42b140fb8afe 0x427a41098aca 0x166c00085988223)))) (q (q (q (w 0x48e00385b2823f 0x149a093c1a10fb1 0x10c00f41299096 0x16c08281190d2a) (w 0x4be00085e4803f 0x1ce208bc3d7022d 0x5ea09bc463091e 0xe22090c121099a)) (q (w 0x13ea0a2c38b0522 0xaac15887cb0222 0x1e42804111854e 0x10c280414980e2) (w 0xf7c12a414d807a 0x121401f826482a7 0x49e0938264807f 0x2b60c087630159))) (q (q (w 0x1020acc79d0fc5 0x206a0adc4950ec6 0x1254056415d8696 0x58e10f8836815b) (w 0x8207dc0fb0b1d 0xb340754021892a 0x23404584f481d7 0x7740a0801a82cb)) (q (w 0xc2c21d87a08037 0xa5c08541418622 0x2343a4410b88b2 0x8342f0824682cf) (w 0x2d4289416b8336 0xe2488002816b 0x32a020c4950081 0x1e4407440cb8572)))))))) (q (q (q (q (q (q (q (w 0x18941cf861a81d3 0x18cc1d0862482db 0x5e635e85a882e3 0x7120bdc0010bcd) (w 0x17a20c7c1d903ae 0x1c4a0cac5f90002 0x183a05bc2e7016e 0xae31b85730056)) (q (w 0x189400382730c1d 0x1992015c6370056 0x14430b8625070a 0xe7401585a90442) (w 0x183c31b8345000e 0x5c31585348057 0xac2e081790ae6 0x5e3078637068a))) (q (q (w 0x14d430780c90c6d 0x46c08186d88057 0x153c037813b09f6 0x30c31e807d0402) (w 0x125c2b9818d0056 0x18dc1a280170932 0x5e003839d0c1e 0x1a543b7813f055d)) (q (w 0xae0df84fb065e 0x1462e0812b0c1d 0xe7400f808502e1 0xac02d816c803f) (w 0xe7400f80dd01be 0x16a41a38155003f 0x5c003860f00a2 0x634072811c80a3)))) (q (q (q (w 0x5c40b6813b0056 0x7c157802f0116 0x894307401f873a 0x5c028801f0b52) (w 0x19e200bc573000e 0x180200fc6d7004e 0x1922013c5f1002e 0x824402402b8466)) (q (w 0x14608280c6805f 0x12aa02dc4c30501 0x128a042c12d08d2 0xcc08740c7843a) (w 0x37c019c115023a 0x482064c187076a 0x43e20d841d026a 0x8aa08ac4af0c55))) (q (q (w 0x18fc23d81f305a2 0x10dc17a82b70bba 0xd6403486e90612 0x18ac29441218656) (w 0x4943ec41358bea 0x2b60c68205015a 0x178a092c67f0f05 0x152405784af0942)) (q (w 0x1b14132826b0a52 0x81424a80ad0bea 0x21c20aac0270277 0x8b43b3835d0266) (w 0x1afc0ae879f067e 0x4ce11380b904ae 0x576300876b0ac9 0x17c20b6c20501f5))))) (q (q (q (q (w 0x22438e41718656 0x5e600080168113 0x65e10280ad04d5 0x9a0ccc1790bfd) (w 0x42f741a58212 0x71c0ab80f68357 0x17fa07bc1930c9a 0xd7a0abc6330356)) (q (w 0x1241c841ad859e 0x7060d18110836b 0x432093c12705ed 0xf7c027410d84ba) (w 0x8dc0ed823b0fb2 0xbec109404f854a 0x71e05f80fa838b 0x125405f82050249))) (q (q (w 0x54c1d6804e824b 0x2064027c23d05de 0x99405180ed07ba 0x2b4092877d0082) (w 0x8143d3869d032e 0x66c0138495017e 0x2022020c15701f6 0x3bc066842f07d2)) (q (w 0x206439880a5029e 0x854238845b08ca 0x1f64027823b02b6 0x76c1ee8477046e) (w 0x55c02081a7092a 0xb6c02480508083 0x1f641ee80410772 0x8dc0ab849503b6)))) (q (q (q (w 0x10611d87630476 0x432027c12f0be9 0xc6c04e800d0116 0x1f6422180d50042) (w 0x1a1c3988265024e 0x360ab84950082 0x9940c480930569 0x10400684950e62)) (q (w 0x604132400d82ae 0x1040ab8495001a 0x1d8c0538108801b 0x5a006c157001a) (w 0x862cc859b023e 0x10629380010a51 0x162017c23d005d 0x6e407d4051867a))) (q (q (w 0x16c400085b280b3 0x17d402780168127 0x85c06340178bca 0x28e0d18690813b) (w 0x3ea052c34b0265 0x67c07d407780ee 0x2561d08094814f 0x3ea056c0db01f5)) (q (w 0x6ec07d40bf836e 0x3360de80fa818f 0x3ea038c07101f5 0x38407d407980f2) (w 0x36e0cd80fa81ab 0x3ea070c19d01f5 0x38c07d40ed83fa 0x3be0d380f081c7)))))) (q (q (q (q (q (w 0x3ea078c21101f5 0x1a9c07d4109841e 0x49637b80fa821b 0x3ea097c6db01f5) (w 0x1b5407d41338c86 0x54e3a980fa829f 0x3ea0adc74101f5 0x151c07d41818ee2)) (q (w 0x65e3e480fa8313 0x3ea0cdc81301f5 0x211407d419d9092 0x68e1cc80fa833f) (w 0x3ea0dbc7e701f5 0x13ac07d41af835e 0x6ee2eb80fa8373 0x3ea025c04b01f5))) (q (q (w 0x4f407d41bd8a8a 0x2ae05580fa827b 0x3ea073c0e701f5 0x13407d41c98462) (w 0x7360fa80fa809b 0x3ea004c1a70011 0x4ec07d416b82d6 0x5260a480fa8277)) (q (w 0x3ea0aac15501f5 0x8bc26440fb836a 0x6ca0d3c4a90452 0x4b200ec06b003a) (w 0x2dc2f741b581c2 0x17cc35e8598839f 0x98c3b5804d03a7 0x143c0c5816d018a)))) (q (q (q (w 0x1362f285e3039e 0x1340de81c703a5 0x17fa026c5630bc6 0x1244017416d82aa) (w 0x1b5c04e80d8805f 0x10aa035c06b106e 0x6da00dc70d0036 0x1dac300409d81e2)) (q (w 0x159206cc5650c06 0x92412b419b8336 0x166c0c8821f0386 0x38c025803d017e) (w 0x1dc29480b10292 0x66e0f285650336 0x2c404c80770a51 0x36c34741b7815e))) (q (q (w 0x180c10a821f0b36 0x66c0db86bf04a6 0x23a0dbc1a3029a 0x1b1a047c149025e) (w 0x234089859b02de 0x5340db808f006e 0x15940cd80e30346 0x16cc07d8564806f)) (q (w 0x146c3004037806e 0x1d4300408f847a 0x3ee2d985ff08ae 0x23c07d8687024d) (w 0x17fc249823d08ae 0x7e4300408f8b66 0x1fc0d340fb875e 0x3cc06886df07f2))))) (q (q (q (q (w 0x10ac1e6800906de 0xd8402e81590772 0x17242fd85f7073e 0x5540c9818d0926) (w 0x30c29480fb0bf2 0xf5c30040098b66 0x124c00483b50856 0x1b5a004c5b3031a)) (q (w 0x8e4067868703ca 0x124c1da80c90066 0x3ec2cd8155031a 0x14e407980648067) (w 0xfa420280330bee 0x159407d85f90012 0x16cc047859b02ba 0xb9c24f40098bfe))) (q (q (w 0xa3438c830a8067 0x8b2032c34307da 0xfec0a2407f8696 0x3260be81a4811f) (w 0x692066c0d50199 0x37c0d240fb833e 0x49e1da81a481bf 0x692025c04b0349)) (q (w 0x5c429a4105820a 0x17cc0008602825f 0x11e02381a48293 0x53628780010a21) (w 0x6920aac3af0349 0x21b42f141718772 0x314294851105ce 0x2405785f50186)))) (q (q (q (w 0x16ca0bec5b30c06 0xe8c0b6415d82ba 0x5720b6c0370bee 0x178a0aec60302fa) (w 0x92c0ae8479022a 0x33c11980e8822b 0x14a40dc80ab0b36 0x92c0ae8271022a)) (q (w 0x17fc01b85f702da 0x11e425786010276 0x3a62fa824b02ba 0x69206ac0d50349) (w 0x3340d24115823a 0x2b605681a4819b 0x69201ec03d0349 0x38c0d24107820e))) (q (q (w 0x166227805881c7 0x29e03880a7018d 0x692089c1130349 0x1e406641018202) (w 0x4761a385e4819b 0x9c07481790099 0x3a61d08006809b 0x69209dc0db02cd)) (q (w 0xb1c3e541198232 0x2e42cb415d8632 0x2d605c80b482cf 0x1e405c81810acd) (w 0x59e046808b02ce 0x14ac03b80470131 0x59c05880b9016a 0x40c0d240b1815e))))))) (q (q (q (q (q (q (w 0x40e0568124816b 0x62433782e902b9 0x115c3258661091e 0x1a043c28348824b) (w 0x57605c81ed0d5e 0x19820b3c21f023d 0x5e42f5416d8642 0x16e136805a82fb)) (q (w 0x69200dc48f0035 0x6140d241818306 0x6160c381a48307 0x69206ec0dd0349) (w 0x6340d241878316 0x62e1db81a48313 0x6920c6c3b10349 0x1240d2417f82fe))) (q (q (w 0x10e02181a48093 0x69207ec0fd0349 0x3940d240ff81fe 0x46e08d81a481cb) (w 0x2d4094419b8312 0x19e40d9859903de 0x16c06b412980be 0x67e079827680b7)) (q (w 0x76a0d1c0490231 0x37608c885101ba 0x4b20d2c0b50221 0x72a0d3c18502fe) (w 0xa20b0c0fd02c2 0x1cd2014c0e5050e 0x113c02941b3820a 0x1f40e581d1042a)))) (q (q (q (w 0xee22c81050076 0x14e2029c1950c49 0x1a44079844d0e9e 0x6de11e8457107a) (w 0x23604680b51079 0x3bc09681a101b9 0x46c08c81810192 0x46205ac18d020a)) (q (w 0x4b206ec11502be 0x192c0d081cb01fa 0x61408a40ef8bc2 0x28e04580a282bf) (w 0x9920c2c1890d89 0x4420d0c23d0312 0x2e005800f0022 0x51c02b803500a9))) (q (q (w 0x11c0c181150236 0x22c038816a801f 0x6ec03c81a48023 0xd622b801102d6) (w 0x16c202ac1090205 0x1c2cd40578246 0x5cc15140718b32 0x47c0a9812480f3)) (q (w 0xd2045c48f032e 0x1b207dc0fb0122 0xf1a036c48f024e 0x4ac2cc4103862a) (w 0x3de1b680f68213 0x118c001820b007d 0x22001c23d0922 0xb8c1a4400982f2))))) (q (q (q (q (w 0x57403c8258807f 0x137400282230432 0xd0413882ed007e 0x3dc03540058172) (w 0x85c03182710512 0x17ec0024063906e 0x17d42ff8007000b 0xe84029406b800e)) (q (w 0x1ae03580f78332 0x46c38687df0bed 0x5bc10a848f00da 0x2e412c8253004e) (w 0x124003817108ae 0x48c0b180708247 0x135c27b808e8247 0x544169885d0d5e))) (q (q (w 0x4dc2fb80b906c2 0x11e409181e5004e 0x17ec2fc806b082a 0x4da047c0070bea) (w 0x14a42cd80270046 0x17ec03141238bee 0x48c2ee86d70262 0xacc00e825902f2)) (q (w 0x4dc2fb401d8172 0x740f28179004e 0x23c00b8053073e 0x24c013401d80d6) (w 0x14200ec01d00c7 0x3c06580ef00fa 0x30404f87fd0102 0x3e0c585c50bd6)))) (q (q (q (w 0x394035c16501dd 0x9640b7811501be 0x3c29380bd03de 0x17a4032818b0092) (w 0x118c2f784190a1e 0x172c2cc400f8be2 0x3e2f3800f011f 0x179c00780b900d9)) (q (w 0xb43ea400f8be2 0x5dc10c853900a2 0x94c0a884170196 0x2e43fe808104b2) (w 0x4a40e8402d80ca 0x1f40c881a90132 0x32c06080510206 0x2dc040802d0a1e))) (q (q (w 0x17142f5809f0ffa 0x115c03283610092 0x474043402d8b32 0x179405e85c50bd6) (w 0x20cc12c815102ee 0xb429380bd03de 0x202016c5cb0bca 0x17c4293802302da)) (q (w 0x46c1f488428047 0x1bd410a816f0e1a 0x8c05e81ef1066 0x23c2f8848f08ae) (w 0x3c01685ef02e2 0x178c02485e50bd2 0x1792007c01d0b62 0x16c42f185f10106)))))) (q (q (q (q (q (w 0xe841cf85e70bde 0x3e00e85e9001e 0x57a00ec16704a5 0x9f41e74023815a) (w 0x4403381e0805b 0x115c23180550cd6 0x5141f4802701b6 0xd0401f84df09aa)) (q (w 0xdc1b285f706c2 0xbb42e485fb0bf2 0x15c2fa800f0162 0x1dc0ba4011800e) (w 0x9403c8529031e 0x17ec40e801d0682 0xb4c03880070b92 0xdc2fb8361005a))) (q (q (w 0x15c23184190a22 0x17d405c80070bea 0x124013800700ae 0x1c2fc800f0022) (w 0x3cc2ab87648023 0x94c08a811b019e 0x207410f834102de 0x54416980070b92)) (q (w 0xdc2fb83610bea 0x1c2fc808b000e 0x3c02480b9004e 0x17fc0b880570bea) (w 0x3dc003c0070022 0x761cf85f68023 0x72016c17f0229 0x9c0008195039a)))) (q (q (q (w 0x6003800f0022 0x1e2f2812b0b61 0x1c2cc810d0be1 0x42f1800f00ee) (w 0x17c407381b4800f 0x9640f2815b017e 0x46406e816f01fe 0x62c07180fb022a)) (q (w 0x179405e800f0092 0x42d880070a4e 0x7605e80a08023 0x942cc81650069) (w 0x137425c805b002a 0xd84032807b003a 0x179405e80110bce 0x17142f585b1001e))) (q (q (w 0x17a42f783a10bc6 0x1e00080070a4e 0x4605680d500d5 0x16c42cc812b0bc5) (w 0xd6a01ac0010bca 0x178c2f2811d025e 0x69c066813d01da 0x3bc08a816502fe)) (q (w 0x8c01a80b10022 0x42d8800f0092 0x46a000c00702e2 0x52c24280c902d2) (w 0x1e2488463058a 0x14a4288832b0065 0x364061800f818a 0x55c23c80e9002e))))) (q (q (q (q (w 0x8942fc40118002 0x4600886070b42 0x8e30380e90be9 0x149419d80af0941) (w 0x9c0a1841f0082 0x40ab80230022 0x2440c080ee8023 0x8e0728029022a)) (q (w 0xa60c380470229 0x1b5c06480cf0229 0xd6a01ac1e50ec6 0x196c0578321023a) (w 0x1794024803504ce 0x178c2f882c50922 0x440c580010b32 0x115c00185f0806b))) (q (q (w 0x442001c0010022 0x28c04680070046 0xd422b818b0092 0x50c2f840078002) (w 0x1292011c0110002 0x1a0426f81eb00c2 0x2cc01f807b0f0e 0x149c02e801f01a2)) (q (w 0x64c07a81590046 0x55c1d085c50bd6 0x17a400385e706c2 0x166200fc0110bca) (w 0xe008801f0006 0xc4418680510389 0x6dc19d807d0136 0x178c2f88491083e)))) (q (q (q (w 0x5400185270bd6 0x1664051808d0222 0x17a40008157003e 0x442f280070bce) (w 0x22001c001009a 0x400184150496 0x46c08e819e800f 0x5c42f180098092)) (q (w 0x166400080030312 0x1d42f84011800e 0x1c00884570342 0x600080030926) (w 0x5c0cc81790009 0x4fc32582688007 0x63402481a30236 0xc0314005820a))) (q (q (w 0xc3c00d866e8007 0x5541fe8455091e 0x19840f28836800f 0xa54020800b066a) (w 0x1c2cd83130542 0x123c28d8803042a 0xff40bc80270bea 0x18c001800102aa)) (q (w 0x113c01780848007 0x4140d9854d00e6 0x362003c491047a 0x17fc23c8143001e) (w 0xc0bc80270bea 0x5540fc80268017 0xe00180010016 0x444096840b0071))))))))) (q (q (q (q (q (q (w 0x33402c80e1015a 0x1dc04e81c90156 0x2fa005c45501e2 0x6b4012400f81c2) (w 0x6fc2ca832b0272 0x15404b401185da 0x4200ac0db020a 0x2c29480bd0682)) (q (w 0x5408f85fb0bfe 0x5e4013818d0b66 0x4600b80030002 0x205419d800b0269) (w 0x5e40138463091e 0x400881550006 0x2c001804c8017 0x1600280008007))) (q (q (w 0x2e2f285e30212 0x1e4a008c0030b62 0x8e417380bb1062 0x240c381810a1e) (w 0x166429385e3031a 0x422a80070286 0x4400185ef0bca 0x178a003c0030be2)) (q (w 0x142cc81930ba2 0x7e42f840058006 0x1c0aa80050b62 0x16c2002c0030002) (w 0xc0054007809a 0xe0018005000e 0x10c0c580e50229 0x1e24a8184800b)))) (q (q (q (w 0x32439980050381 0xd8c08580190476 0x1622c8105031a 0x166a004c34b0151) (w 0x17ea005c5b3001a 0x9c4052401182fa 0x660018148802b 0x6e1a180eb06b9)) (q (w 0x4404980a50291 0x5c0018271004e 0x17cc0098602803f 0x1baa009c0170006) (w 0x8e0c4811b01e6 0x462012c6bd0025 0x6c408880cf020e 0x264022805f00de))) (q (q (w 0xbe024818d0326 0xcc06780290299 0x64c034832b0362 0x634009802302ae) (w 0x9c00f80170092 0xaa011c0250bc6 0x30c017807d0696 0x4c01380230082)) (q (w 0x12009c01f002e 0xc08280b50336 0x4c010818d0092 0x17ec00a4005803e) (w 0x41e485f28027 0x1af4010401f800a 0x5e42f9401f803e 0x54011c0050002))))) (q (q (q (q (w 0x13c01380930022 0x2540064015804e 0x14c0bc85e5068a 0x7c0118015004e) (w 0x180a00ac0050002 0x1400080150026 0x1c0204013802e 0xd2c34d85ff0242)) (q (w 0x430182710466 0x142fc85fb0bc6 0x4c2fa80270126 0x13043c24007802a) (w 0x43c22e803101f2 0x1c7404482a90012 0x1fc00583eb101e 0x43018271095e))) (q (q (w 0x9c00285f90bf6 0x1c00a80130bea 0x241d0800c8013 0x4c04980070042) (w 0x400a85f9004e 0x1601b8001800a 0x1e088804301b9 0x3fc0a7800f0259)) (q (w 0xf408a81190266 0x4040a740098002 0x1c02180cd0232 0x405380090222) (w 0xf4016814e8013 0x45c40f800702b6 0x407180a7024e 0x62c0044007804e)))) (q (q (q (w 0x126c00080e3004e 0xe001824b000e 0x402681790b61 0x31a001c003000a) (w 0x406d40078002 0x2e000814e8013 0x6e2006c001035d 0x406b400f8002)) (q (w 0x56000819c8027 0x13200fc00101c5 0x409d40238002 0xa600080d4804b) (w 0x29a015c0010161 0x4025402d8002 0x3401681108003 0x44a016c003003e))) (q (q (w 0xb40b2803d02c2 0xc07e801f001a 0x17c400180010016 0x40bc80048003) (w 0xe00c80268003 0x17242fd80a50be9 0x1af4002c0230b66 0x1e9406983d48017)) (q (w 0xa7c13d80130de6 0x12f427881410516 0x137c26182e1096e 0x1d9c1ae81710092) (w 0xe7c1b0801b003a 0xac0d58011068a 0x84007804102f6 0xa40b240018002)))))) (q (q (w 0x116400a81d1000e 0x40298025020a 0x9c401085b10012 0x2c002802702f2) (w 0xec02940018046 0xd1435e811f012a 0x5c0008005004e 0x6)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h92 h100 h108 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2702953 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1537,Z2839,(R (R Z4131 u62 62) u107 107)⟩,⟨(R u15 Z525 15),(R Z1734 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u15 Z525 15)⟩,⟨Z969,Z2135,Z3872,Z969⟩,⟨Z1217,Z2594,(R Z4040 u107 107),Z1217⟩⟩,⟨⟨(R u65 Z67 65),Z1560,Z2894,Z4149⟩,⟨Z681,(R u37 Z1880 37),Z3318,Z681⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2329,Z3945,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1274 121),(R u60 Z2652 60),Z4058,(R u121 Z1274 121)⟩⟩,⟨⟨(R u100 Z177 100),Z1592,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u100 Z177 100)⟩,⟨(R u76 Z814 76),(R u37 Z1914 37),Z3506,(R u76 Z814 76)⟩,⟨(R u85 Z1104 85),(R u15 Z2386 15),Z3989,(R u85 Z1104 85)⟩,⟨Z1355,(R u37 (R u21 Z2719 21) 37),(R Z4077 u62 62),Z1355⟩⟩,⟨⟨Z465,Z1647,(R Z3129 u62 62),Z465⟩,⟨Z923,Z2011,Z3666,Z923⟩,⟨(R u85 Z1157 85),(R u57 Z2490 57),(R Z4021 u20 20),(R u85 Z1157 85)⟩,⟨(R u85 Z1487 85),Z2796,Z4102,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1541,Z2849,(R Z4135 u112 112)⟩,⟨Z532,(R Z1763 u106 106),Z3261,Z532⟩,⟨Z980,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3902,Z980⟩,⟨Z1223,(R (R Z2615 u59 59) u179 179),Z4044,Z1223⟩⟩,⟨⟨Z87,(R u15 Z1565 15),Z2906,Z4154⟩,⟨Z723,(R u101 Z1892 101),Z3325,Z723⟩,⟨(R u85 Z1068 85),Z2340,(R Z3951 u107 107),(R u85 Z1068 85)⟩,⟨Z1293,(R u100 Z2676 100),(R Z4063 u62 62),Z1293⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z1605 u79 79),(R u121 Z2938 121),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),Z3524,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1109 85),(R u15 Z2391 15),(R Z3999 u112 112),(R u85 Z1109 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 (R u85 Z2745 85) 101),(R Z4083 u107 107),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z478,(R Z1657 u92 92),(R u121 Z3144 121),Z478⟩,⟨Z929,(R Z2034 u36 36),Z3690,Z929⟩,⟨(R u85 Z1168 85),Z2551,(R Z4026 u20 20),(R u85 Z1168 85)⟩,⟨Z1503,Z2806,(R Z4117 u106 106),Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1545,Z2856,(R Z4140 u112 112)⟩,⟨(R u108 (R u76 Z595 76) 108),(R Z1787 u36 36),Z3294,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1019,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3908 u107 107),Z1019⟩,⟨Z1235,Z2641,Z4049,Z1235⟩⟩,⟨⟨(R u1 Z104 1),Z1571,Z2910,Z4161⟩,⟨(R u15 Z780 15),(R u101 Z1898 101),Z3446,(R u15 Z780 15)⟩,⟨(R u21 Z1077 21),(R Z2353 u62 62),Z3956,(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2683 100),(R Z4068 u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z363,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2944 121),Z363⟩,⟨Z901,(R u37 Z1961 37),Z3632,Z901⟩,⟨(R u21 Z1130 21),Z2399,Z4006,(R u21 Z1130 21)⟩,⟨(R Z1391 u92 92),Z2766,Z4088,(R Z1391 u92 92)⟩⟩,⟨⟨(R u76 Z488 76),(R u37 (R u1 Z1677 1) 37),(R Z3206 u122 122),(R u76 Z488 76)⟩,⟨(R Z934 u81 81),(R u100 Z2056 100),Z3810,(R Z934 u81 81)⟩,⟨Z1190,(R (R Z2565 u58 58) u178 178),(R Z4030 u20 20),Z1190⟩,⟨Z1514,Z2814,(R (R Z4122 u62 62) u106 106),Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u15 Z1556 15),Z2875,Z4144⟩,⟨(R (R u76 Z612 76) u92 92),(R u100 Z1845 100),(R (R Z3313 u112 112) u124 124),(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1039 u92 92),(R u101 Z2304 101),(R Z3916 u62 62),(R Z1039 u92 92)⟩,⟨(R u57 Z1251 57),Z2645,(R Z4054 u106 106),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1583,(R u57 Z2925 57),(R u65 Z130 65)⟩,⟨(R u15 Z787 15),(R u37 Z1907 37),Z3495,(R u15 Z787 15)⟩,⟨(R u21 Z1083 21),(R (R Z2377 u106 106) u112 112),(R Z3981 u20 20),(R u21 Z1083 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u100 Z2692 100),Z4072,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3040 121),(R u1 Z408 1)⟩,⟨(R Z906 u20 20),(R u101 Z1986 101),Z3651,(R Z906 u20 20)⟩,⟨(R u21 Z1141 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4017 u20 20),(R u21 Z1141 21)⟩,⟨(R u21 Z1452 21),Z2792,Z4094,(R u21 Z1452 21)⟩⟩,⟨⟨(R u76 Z499 76),(R u101 (R u65 Z1704 65) 101),Z3211,(R u76 Z499 76)⟩,⟨(R Z957 u20 20),(R u57 Z2076 57),Z3854,(R Z957 u20 20)⟩,⟨Z1202,(R Z2589 u122 122),Z4035,Z1202⟩,⟨Z1530,Z2829,(R Z4126 u107 107),Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1538,Z2840,(R Z4132 u107 107)⟩,⟨Z528,(R Z1735 u36 36),Z3258,Z528⟩,⟨Z970,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3896,Z970⟩,⟨Z1219,Z2600,(R Z4041 u112 112),Z1219⟩⟩,⟨⟨(R u65 Z69 65),(R u15 Z1561 15),Z2895,Z4150⟩,⟨Z710,(R u37 (R Z1888 u5 5) 37),Z3319,Z710⟩,⟨(R u85 Z1060 85),Z2330,Z3946,(R u85 Z1060 85)⟩,⟨(R u121 Z1277 121),(R u60 Z2658 60),Z4059,(R u121 Z1277 121)⟩⟩,⟨⟨(R u76 Z181 76),Z1597,(R u121 Z2935 121),(R u76 Z181 76)⟩,⟨(R u76 Z815 76),(R u101 Z1933 101),Z3517,(R u76 Z815 76)⟩,⟨(R u85 Z1106 85),Z2387,Z3990,(R u85 Z1106 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 (R u21 Z2720 21) 37),Z4078,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z469,(R Z1653 u92 92),(R u121 Z3132 121),Z469⟩,⟨Z924,Z2019,Z3668,Z924⟩,⟨(R u85 Z1159 85),(R u121 Z2516 121),(R (R Z4023 u20 20) u106 106),(R u85 Z1159 85)⟩,⟨Z1496,Z2797,(R (R Z4114 u106 106) u107 107),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1542,Z2850,(R Z4136 u112 112)⟩,⟨(R u76 Z541 76),Z1765,Z3262,(R u76 Z541 76)⟩,⟨Z982,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3903,Z982⟩,⟨Z1225,(R (R Z2616 u59 59) u179 179),Z4045,Z1225⟩⟩,⟨⟨(R u1 Z92 1),Z1566,Z2907,Z4155⟩,⟨(R u15 Z730 15),(R u101 Z1894 101),Z3327,(R u15 Z730 15)⟩,⟨(R u85 Z1073 85),Z2342,(R Z3952 u112 112),(R u85 Z1073 85)⟩,⟨Z1305,Z2677,Z4064,Z1305⟩⟩,⟨⟨Z287,Z1606,(R u121 Z2939 121),Z287⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3525,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1111 85),(R u15 Z2392 15),Z4001,(R u85 Z1111 85)⟩,⟨(R Z1388 u92 92),(R u101 (R u85 Z2746 85) 101),(R Z4084 u107 107),(R Z1388 u92 92)⟩⟩,⟨⟨Z479,(R Z1658 u92 92),Z3198,Z479⟩,⟨(R Z930 u81 81),(R u100 Z2043 100),Z3746,(R Z930 u81 81)⟩,⟨(R u85 Z1169 85),Z2557,(R Z4027 u20 20),(R u85 Z1169 85)⟩,⟨Z1506,Z2811,(R Z4118 u106 106),Z1506⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1546,Z2858,Z4141⟩,⟨(R u108 (R u76 Z598 76) 108),(R Z1788 u36 36),Z3299,(R u108 (R u76 Z598 76) 108)⟩,⟨(R Z1036 u92 92),(R u37 Z2278 37),(R Z3909 u112 112),(R Z1036 u92 92)⟩,⟨(R u57 Z1239 57),Z2642,Z4050,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1572 15),Z2911,(R Z4163 u62 62)⟩,⟨(R u15 Z781 15),(R u101 Z1901 101),Z3449,(R u15 Z781 15)⟩,⟨(R u21 Z1078 21),(R Z2354 u62 62),Z3957,(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2685 100),(R Z4069 u107 107),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u121 Z2945 121) u122 122),(R Z375 u136 136)⟩,⟨Z902,(R u37 Z1969 37),Z3635,Z902⟩,⟨(R u21 Z1131 21),(R u15 Z2400 15),Z4009,(R u21 Z1131 21)⟩,⟨(R Z1392 u92 92),(R Z2774 u62 62),Z4090,(R Z1392 u92 92)⟩⟩,⟨⟨Z491,(R u101 (R u65 Z1692 65) 101),(R Z3207 u122 122),Z491⟩,⟨Z936,(R u57 Z2067 57),Z3816,Z936⟩,⟨Z1191,(R (R Z2566 u58 58) u178 178),(R (R Z4032 u20 20) u62 62),Z1191⟩,⟨Z1517,Z2815,(R Z4123 u106 106),Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1557,(R (R Z2880 u64 64) u184 184),(R Z4146 u62 62)⟩,⟨(R Z643 u5 5),(R u100 Z1857 100),(R (R Z3315 u112 112) u124 124),(R Z643 u5 5)⟩,⟨(R Z1040 u92 92),(R u101 Z2311 101),Z3941,(R Z1040 u92 92)⟩,⟨(R u121 Z1265 121),Z2646,(R Z4055 u107 107),(R u121 Z1265 121)⟩⟩,⟨⟨Z139,Z1584,(R u57 Z2926 57),Z139⟩,⟨Z792,(R u37 Z1910 37),Z3500,Z792⟩,⟨(R u21 Z1085 21),Z2382,Z3983,(R u21 Z1085 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2700,Z4073,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z429 u137 137),Z1634,Z3105,(R Z429 u137 137)⟩,⟨Z920,(R u101 Z1987 101),Z3661,Z920⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4018 u20 20),(R u21 Z1142 21)⟩,⟨(R u21 Z1456 21),Z2793,Z4096,(R u21 Z1456 21)⟩⟩,⟨⟨Z502,Z1712,(R (R (R Z3232 u59 59) u64 64) u191 191),Z502⟩,⟨(R Z959 u20 20),(R u57 Z2080 57),Z3866,(R Z959 u20 20)⟩,⟨(R Z1203 u20 20),(R Z2591 u122 122),Z4036,(R Z1203 u20 20)⟩,⟨Z1532,Z2830,(R Z4127 u107 107),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1539,Z2841,(R Z4133 u112 112)⟩,⟨(R u15 Z530 15),(R u100 Z1750 100),Z3259,(R u15 Z530 15)⟩,⟨Z971,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3898,Z971⟩,⟨Z1220,Z2604,Z4042,Z1220⟩⟩,⟨⟨(R u65 Z70 65),Z1562,Z2899,(R Z4152 u62 62)⟩,⟨Z712,(R u101 Z1889 101),Z3321,Z712⟩,⟨(R u85 Z1062 85),Z2333,Z3948,(R u85 Z1062 85)⟩,⟨(R u121 Z1280 121),(R (R Z2670 u20 20) u36 36),Z4060,(R u121 Z1280 121)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z1600 u79 79),(R u121 Z2936 121),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u76 Z820 76),(R u101 Z1936 101),Z3519,(R u76 Z820 76)⟩,⟨(R u85 Z1107 85),Z2388,(R Z3995 u106 106),(R u85 Z1107 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 (R u85 Z2736 85) 101),(R Z4081 u106 106),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z476,(R Z1654 u92 92),(R u121 Z3137 121),Z476⟩,⟨Z925,Z2025,Z3670,Z925⟩,⟨(R u85 Z1166 85),(R Z2537 u81 81),(R (R Z4024 u20 20) u107 107),(R u85 Z1166 85)⟩,⟨Z1500,Z2802,(R (R Z4115 u106 106) u112 112),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1543,Z2851,(R Z4137 u112 112)⟩,⟨(R u76 Z546 76),Z1782,Z3263,(R u76 Z546 76)⟩,⟨(R Z985 u81 81),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3905,(R Z985 u81 81)⟩,⟨Z1226,(R (R Z2618 u59 59) u179 179),Z4046,Z1226⟩⟩,⟨⟨(R u1 Z102 1),(R u15 Z1569 15),Z2908,(R Z4159 u62 62)⟩,⟨(R (R u15 Z748 15) u143 143),(R u101 Z1895 101),Z3328,(R (R u15 Z748 15) u143 143)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2344,Z3953,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2679 100),Z4065,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u15 Z305 15),Z1609,(R u121 Z2941 121),(R u15 Z305 15)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),Z3546,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1112 85),Z2394,Z4003,(R u85 Z1112 85)⟩,⟨(R Z1389 u92 92),Z2753,(R Z4085 u112 112),(R Z1389 u92 92)⟩⟩,⟨⟨(R Z480 u12 12),(R u37 (R u1 Z1666 1) 37),Z3199,(R Z480 u12 12)⟩,⟨(R Z932 u81 81),(R u100 Z2044 100),Z3756,(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),(R (R Z2562 u58 58) u178 178),(R Z4028 u20 20),(R u85 Z1170 85)⟩,⟨Z1511,Z2812,(R Z4119 u106 106),Z1511⟩⟩⟩,⟨⟨⟨Z35,Z1553,Z2859,Z4142⟩,⟨(R u76 Z602 76),(R u100 Z1797 100),Z3305,(R u76 Z602 76)⟩,⟨(R Z1037 u92 92),(R u37 Z2281 37),Z3910,(R Z1037 u92 92)⟩,⟨(R u57 Z1242 57),Z2643,Z4051,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u15 Z1573 15),(R u57 Z2923 57),Z4164⟩,⟨(R u15 Z785 15),(R u101 (R Z1904 u69 69) 101),Z3488,(R u15 Z785 15)⟩,⟨(R u21 Z1080 21),Z2365,(R Z3959 u62 62),(R u21 Z1080 21)⟩,⟨Z1331,Z2686,(R Z4070 u112 112),Z1331⟩⟩,⟨⟨Z400,(R (R Z1630 u64 64) u160 160),(R u121 Z3036 121),Z400⟩,⟨Z903,(R u37 Z1970 37),Z3645,Z903⟩,⟨(R u21 Z1133 21),(R u15 Z2401 15),(R Z4013 u62 62),(R u21 Z1133 21)⟩,⟨Z1393,(R Z2777 u62 62),Z4091,Z1393⟩⟩,⟨⟨(R u76 Z496 76),(R u101 (R u65 Z1698 65) 101),(R Z3209 u122 122),(R u76 Z496 76)⟩,⟨Z954,(R u57 Z2070 57),Z3823,Z954⟩,⟨Z1196,Z2586,(R Z4033 u20 20),Z1196⟩,⟨Z1527,Z2823,(R (R Z4124 u107 107) u112 112),Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1558,(R (R Z2884 u64 64) u184 184),Z4147⟩,⟨(R (R Z666 u69 69) u79 79),(R u108 (R u100 Z1859 100) 108),(R (R Z3316 u112 112) u124 124),(R (R Z666 u69 69) u79 79)⟩,⟨(R Z1041 u92 92),(R u101 Z2313 101),(R Z3943 u20 20),(R Z1041 u92 92)⟩,⟨(R u121 Z1268 121),Z2647,(R Z4056 u112 112),(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z175 76),Z1586,(R u57 Z2927 57),(R u76 Z175 76)⟩,⟨Z793,(R u37 Z1911 37),Z3501,Z793⟩,⟨(R Z1102 u150 150),Z2383,Z3985,(R Z1102 u150 150)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u37 (R u21 Z2710 21) 37),Z4074,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z1640,(R u57 Z3117 57),(R u65 Z450 65)⟩,⟨Z921,(R u101 Z1996 101),Z3663,Z921⟩,⟨(R u21 Z1144 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4019 u20 20),(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),Z2794,(R Z4100 u62 62),(R u85 Z1475 85)⟩⟩,⟨⟨Z512,Z1729,(R (R (R Z3233 u59 59) u64 64) u191 191),Z512⟩,⟨Z967,(R u121 Z2109 121),Z3868,Z967⟩,⟨Z1213,(R Z2592 u122 122),Z4037,Z1213⟩,⟨Z1533,Z2837,(R Z4128 u107 107),Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1540,Z2842,(R Z4134 u112 112)⟩,⟨(R u15 Z531 15),(R u100 Z1754 100),Z3260,(R u15 Z531 15)⟩,⟨Z972,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3901,Z972⟩,⟨Z1221,Z2613,Z4043,Z1221⟩⟩,⟨⟨(R u65 Z71 65),(R u15 Z1563 15),Z2905,Z4153⟩,⟨Z722,(R u101 Z1890 101),Z3322,Z722⟩,⟨(R u85 Z1066 85),Z2336,(R Z3950 u106 106),(R u85 Z1066 85)⟩,⟨Z1288,Z2674,Z4061,Z1288⟩⟩,⟨⟨(R u76 Z184 76),(R Z1603 u79 79),(R u121 Z2937 121),(R u76 Z184 76)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1108 85),(R u15 Z2389 15),(R Z3997 u107 107),(R u85 Z1108 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),(R Z4082 u106 106),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z477,(R Z1655 u92 92),(R u121 Z3138 121),Z477⟩,⟨Z927,Z2031,Z3689,Z927⟩,⟨(R u85 Z1167 85),Z2541,(R (R Z4025 u20 20) u112 112),(R u85 Z1167 85)⟩,⟨Z1501,Z2803,(R Z4116 u106 106),Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1544,Z2855,(R (R Z4139 u62 62) u112 112)⟩,⟨(R (R Z564 u79 79) u107 107),Z1785,Z3292,(R (R Z564 u79 79) u107 107)⟩,⟨(R Z988 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3907 u106 106),(R Z988 u81 81)⟩,⟨Z1227,Z2627,(R Z4048 u62 62),Z1227⟩⟩,⟨⟨(R u1 Z103 1),(R u15 Z1570 15),Z2909,Z4160⟩,⟨Z777,(R u101 Z1896 101),Z3412,Z777⟩,⟨Z1076,Z2347,Z3954,Z1076⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2680,Z4066,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1614,(R u121 Z2943 121),(R (R Z352 u69 69) u79 79)⟩,⟨Z883,(R u37 Z1960 37),Z3613,Z883⟩,⟨Z1128,(R u15 Z2395 15),Z4005,Z1128⟩,⟨(R Z1390 u92 92),Z2765,(R Z4086 u112 112),(R Z1390 u92 92)⟩⟩,⟨⟨(R u76 Z486 76),(R u37 (R u1 Z1672 1) 37),(R Z3205 u122 122),(R u76 Z486 76)⟩,⟨(R Z933 u81 81),(R u100 Z2049 100),Z3800,(R Z933 u81 81)⟩,⟨Z1182,(R (R Z2563 u58 58) u178 178),(R Z4029 u20 20),Z1182⟩,⟨Z1512,Z2813,(R Z4120 u106 106),Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1554,Z2869,Z4143⟩,⟨(R u108 (R u76 Z604 76) 108),(R u100 Z1801 100),(R (R Z3311 u112 112) u124 124),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1038,(R u37 Z2284 37),Z3913,Z1038⟩,⟨(R u57 Z1245 57),Z2644,Z4052,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1580,(R u57 Z2924 57),(R Z4167 u62 62)⟩,⟨(R u15 Z786 15),(R u37 Z1906 37),Z3491,(R u15 Z786 15)⟩,⟨(R u21 Z1081 21),Z2375,Z3960,(R u21 Z1081 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u100 Z2689 100),Z4071,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z405,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3038 121),Z405⟩,⟨(R Z904 u20 20),(R u37 Z1972 37),Z3649,(R Z904 u20 20)⟩,⟨(R u21 Z1140 21),(R (R (R Z2430 u79 79) u107 107) u112 112),Z4015,(R u21 Z1140 21)⟩,⟨(R u21 Z1449 21),Z2790,Z4092,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z497 76),(R u101 (R u65 Z1703 65) 101),(R Z3210 u122 122),(R u76 Z497 76)⟩,⟨Z956,(R u57 Z2074 57),Z3825,Z956⟩,⟨Z1197,(R Z2588 u122 122),Z4034,Z1197⟩,⟨Z1529,Z2824,(R Z4125 u107 107),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u15 Z1559 15),(R (R Z2885 u64 64) u184 184),Z4148⟩,⟨Z671,(R u100 Z1867 100),Z3317,Z671⟩,⟨(R u21 Z1053 21),(R u101 Z2320 101),Z3944,(R u21 Z1053 21)⟩,⟨(R u121 Z1271 121),(R u60 Z2649 60),Z4057,(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1588,(R u57 Z2928 57),(R u100 (R u76 Z176 76) 100)⟩,⟨Z797,(R u37 Z1913 37),Z3505,Z797⟩,⟨(R u85 Z1103 85),Z2385,Z3987,(R u85 Z1103 85)⟩,⟨Z1341,(R u37 (R u21 Z2716 21) 37),Z4075,Z1341⟩⟩,⟨⟨Z459,Z1641,(R u57 Z3118 57),Z459⟩,⟨Z922,(R u101 Z1998 101),Z3665,Z922⟩,⟨(R u85 Z1156 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4020 u20 20),(R u85 Z1156 85)⟩,⟨(R u85 Z1478 85),Z2795,Z4101,(R u85 Z1478 85)⟩⟩,⟨⟨(R u15 Z524 15),Z1732,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u15 Z524 15)⟩,⟨Z968,(R (R Z2112 u106 106) u107 107),Z3871,Z968⟩,⟨Z1215,(R Z2593 u122 122),(R Z4039 u106 106),Z1215⟩,⟨Z1536,Z2838,(R Z4129 u107 107),Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

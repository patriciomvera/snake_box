import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2720287 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 170428463464470) (lf 16040714415) (lf 141838207991812)) (node (lf 1220629) (lf 1153027620231053472) (lf 3522845) (lf 1220629)) (node (lf 51129505521685) (lf 663569) (lf 3440993) (lf 51129505521685)) (node (lf 385063) (lf 139103322218701) (lf 385063) (lf 385063))) (node (node (lf 7231862348606289805445) (lf 35738221977629) (lf 2072701) (lf 7231862348606289805445)) (node (lf 117108257235091) (lf 22012362820) (lf 3359031) (lf 117108257235091)) (node (lf 14966513807) (lf 1531274456545656852) (lf 3375473) (lf 14966513807)) (node (lf 7315234853) (lf 1827035) (lf 7315234853) (lf 7315234853))) (node (node (lf 9731907717) (lf 106115557138589) (lf 141304224555201) (lf 9731907717)) (node (lf 1677910035) (lf 7315529805) (lf 3375433) (lf 1677910035)) (node (lf 10805813401) (lf 8255152219) (lf 3441021) (lf 10805813401)) (node (lf 16040468655) (lf 8302034753247350751392) (lf 16040468655) (lf 16040468655))) (node (node (lf 11745222791) (lf 12953575611) (lf 3211529) (lf 11745222791)) (node (lf 119307280507017) (lf 7449862223) (lf 3490133) (lf 119307280507017)) (node (lf 123708011454617) (lf 68725987057741) (lf 123708011454617) (lf 123708011454617)) (node (lf 483379) (lf 1908964) (lf 483379) (lf 483379)))) (node (node (node (lf 9798992004) (lf 8254873627) (lf 202317522370608) (lf 9798992004)) (node (lf 46732801122323) (lf 6778626117) (lf 3162411) (lf 46732801122323)) (node (lf 85837127663781805736280084) (lf 123159329751244) (lf 3539297) (lf 85837127663781805736280084)) (node (lf 96768164659336) (lf 121510330736797) (lf 96768164659336) (lf 96768164659336))) (node (node (lf 10134610055) (lf 68723839311901) (lf 1711436586065559612) (lf 10134610055)) (node (lf 86321931657349) (lf 180325276221448) (lf 3277117) (lf 86321931657349)) (node (lf 999903581619536014) (lf 118761551593620) (lf 3482023) (lf 999903581619536014)) (node (lf 15906218149) (lf 53332689952801) (lf 15906218149) (lf 15906218149))) (node (node (lf 86321394720901) (lf 139101174472861) (lf 3195139) (lf 86321394720901)) (node (lf 188435) (lf 14027432133) (lf 3490121) (lf 188435)) (node (lf 10805780625) (lf 14967070875) (lf 3383707) (lf 10805780625)) (node (lf 1450033) (lf 9445746396616225063072) (lf 1450033) (lf 1450033))) (node (node (lf 82209907429036952849072136) (lf 1564847) (lf 3178773) (lf 82209907429036952849072136)) (node (lf 972865490711134344) (lf 14966972615) (lf 3473751) (lf 972865490711134344)) (node (lf 55528894275589) (lf 51132995575837) (lf 55528894275589) (lf 55528894275589)) (node (lf 1387141674136125476) (lf 8389500973) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 2483134469) (lf 104466222637210) (lf 1007699) (lf 2483134469)) (node (lf 29138736029701) (lf 55531042086981) (lf 3326251) (lf 29138736029701)) (node (lf 6936696433977169445004) (lf 696403) (lf 3457381) (lf 6936696433977169445004)) (node (lf 1433773) (lf 6510338139) (lf 1433773) (lf 1433773))) (node (node (lf 1677795335) (lf 95509714830349899919622172) (lf 140754468831420) (lf 1677795335)) (node (lf 117108257235077) (lf 181425459019852) (lf 3440961) (lf 117108257235077)) (node (lf 53328528777241) (lf 188022797254678) (lf 3391859) (lf 53328528777241)) (node (lf 8707709976289488437388) (lf 1585320401323032608) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 112711552868493) (lf 139100905906333) (lf 3326211) (lf 112711552868493)) (node (lf 83573018345606) (lf 14832738501) (lf 3244363) (lf 83573018345606)) (node (lf 15100813457) (lf 68725987057755) (lf 1277980) (lf 15100813457)) (node (lf 12953460911) (lf 1603340847750594596) (lf 12953460911) (lf 12953460911))) (node (node (lf 7674638256168252850316) (lf 1441187619047702576) (lf 3424537) (lf 7674638256168252850316)) (node (lf 10537361555) (lf 6510223439) (lf 3277149) (lf 10537361555)) (node (lf 12148121765) (lf 105181121517887267174711324) (lf 12148121765) (lf 12148121765)) (node (lf 1387141674136010772) (lf 139104127590573) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 13221568645) (lf 68723839311931) (lf 679987) (lf 13221568645)) (node (lf 46732801122309) (lf 125908377182341) (lf 3424565) (lf 46732801122309)) (node (lf 8117414157133615890572) (lf 51132995510293) (lf 3408231) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 15101321435) (lf 3288703013) (lf 3288703013))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 140753462083774) (lf 84122371432583)) (node (lf 117110136348821) (lf 14631420108) (lf 3547567) (lf 117110136348821)) (node (lf 35736342700049) (lf 15034163412) (lf 3219847) (lf 35736342700049)) (node (lf 4228243495) (lf 141302345474257) (lf 4228243495) (lf 4228243495))) (node (node (lf 9731956871) (lf 1564735) (lf 3482023) (lf 9731956871)) (node (lf 1261025489527685140) (lf 15906480269) (lf 3375445) (lf 1261025489527685140)) (node (lf 123705863938201) (lf 68725718605853) (lf 1835104) (lf 123705863938201)) (node (lf 11879686289) (lf 24025874530) (lf 11879686289) (lf 11879686289))) (node (node (lf 1543675923) (lf 141300197728417) (lf 3277083) (lf 1543675923)) (node (lf 14698111123) (lf 663629) (lf 3318163) (lf 14698111123)) (node (lf 15369412773) (lf 121510733455517) (lf 15369412773) (lf 15369412773)) (node (lf 12148048020) (lf 138554371571884) (lf 12148048020) (lf 12148048020))))) (node (node (node (node (lf 1106053) (lf 170427658059798) (lf 16040706222) (lf 1106053)) (node (lf 15944596496403) (lf 1153027620096835744) (lf 3178789) (lf 15944596496403)) (node (lf 51131384602653) (lf 6510223377) (lf 3473761) (lf 51131384602653)) (node (lf 319495) (lf 123709890863261) (lf 319495) (lf 319495))) (node (node (lf 1105927) (lf 68723839311925) (lf 68726792364093) (lf 1105927)) (node (lf 99516339626131) (lf 180325276221448) (lf 3408183) (lf 99516339626131)) (node (lf 999887088542466190) (lf 119311307415701) (lf 3408241) (lf 999887088542466190)) (node (lf 90673421238059478307602444) (lf 1827023) (lf 90673421238059478307602444) (lf 90673421238059478307602444))) (node (node (lf 10268778629) (lf 139101174472885) (lf 141304157438144) (lf 10268778629)) (node (lf 1677910023) (lf 6241755205) (lf 3408201) (lf 1677910023)) (node (lf 10805813393) (lf 8255168603) (lf 3473789) (lf 10805813393)) (node (lf 12819226767) (lf 9445746397716005191840) (lf 12819226767) (lf 12819226767))) (node (node (lf 13892706439) (lf 12953575599) (lf 3457297) (lf 13892706439)) (node (lf 720660063086346376) (lf 14966989007) (lf 3539285) (lf 720660063086346376)) (node (lf 123708011454609) (lf 53332555702301) (lf 123708011454609) (lf 123708011454609)) (node (lf 417811) (lf 1941613) (lf 417811) (lf 417811)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 202317522141232) (lf 1089541)) (node (lf 15944596496389) (lf 5167947781) (lf 3244331) (lf 15944596496389)) (node (lf 85837127663781805736230924) (lf 114912791199888) (lf 3375461) (lf 85837127663781805736230924)) (node (lf 127554490237064) (lf 139103053717661) (lf 127554490237064) (lf 127554490237064))) (node (node (lf 7305658333200028598407) (lf 68723570810925) (lf 14020088513050138345532) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 647245) (lf 3277119) (lf 99516339658901)) (node (lf 1318945) (lf 120960574849172) (lf 3506545) (lf 1318945)) (node (lf 12684992653) (lf 1585320401457348688) (lf 12684992653) (lf 12684992653))) (node (node (lf 95117487743109) (lf 103915996946589) (lf 3227907) (lf 95117487743109)) (node (lf 188423) (lf 14832771277) (lf 3539273) (lf 188423)) (node (lf 12953329817) (lf 122060556427418) (lf 1179664) (lf 12953329817)) (node (lf 4362477615) (lf 827491) (lf 4362477615) (lf 4362477615))) (node (node (lf 82209907429036952849055752) (lf 1581121) (lf 3227925) (lf 82209907429036952849055752)) (node (lf 972865490711117960) (lf 16040714383) (lf 3490135) (lf 972865490711117960)) (node (lf 1315079681447600132) (lf 68725718556701) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1387141674136125460) (lf 68726792429645) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 1007667) (lf 2483200005)) (node (lf 46732801155093) (lf 11953940565911115702276) (lf 3391789) (lf 46732801155093)) (node (lf 8117288054694580748428) (lf 745555) (lf 3506533) (lf 8117288054694580748428)) (node (lf 1532079) (lf 6510338127) (lf 1532079) (lf 1532079))) (node (node (lf 1677795333) (lf 106115557187765) (lf 140754468700348) (lf 1677795333)) (node (lf 117110136316053) (lf 1695949) (lf 3473729) (lf 117110136316053)) (node (lf 35736342732817) (lf 22951903254) (lf 3252619) (lf 35736342732817)) (node (lf 1433647) (lf 123710025179345) (lf 1433647) (lf 1433647))) (node (node (lf 918828891648401540) (lf 7084401006900703232156) (lf 3350935) (lf 918828891648401540)) (node (lf 1253401) (lf 15906480325) (lf 3260747) (lf 1253401)) (node (lf 15101075617) (lf 53332555816989) (lf 1474612) (lf 15101075617)) (node (lf 11879702673) (lf 1603336999258325028) (lf 11879702673) (lf 11879702673))) (node (node (lf 7674638256168252850312) (lf 1441187619047702560) (lf 3473689) (lf 7674638256168252850312)) (node (lf 12550643867) (lf 663631) (lf 3342685) (lf 12550643867)) (node (lf 11611185285) (lf 123709890978005) (lf 11611185285) (lf 11611185285)) (node (lf 103915996881045) (lf 130307497500845) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 11074117765) (lf 68723570860085) (lf 1666398938913718322) (lf 11074117765)) (node (lf 83418980732527781374738436) (lf 125358017388676) (lf 3473717) (lf 83418980732527781374738436)) (node (lf 10403111055) (lf 1531274456545771588) (lf 3457383) (lf 10403111055)) (node (lf 4094042157) (lf 15101321423) (lf 4094042157) (lf 4094042157))) (node (node (lf 9731907719) (lf 139100906021045) (lf 17249050849) (lf 9731907719)) (node (lf 117110136283269) (lf 1679437) (lf 3227973) (lf 117110136283269)) (node (lf 53328528744465) (lf 14564360344) (lf 3375485) (lf 53328528744465)) (node (lf 7449468967) (lf 141302345441489) (lf 7449468967) (lf 7449468967))) (node (node (lf 113809185431687) (lf 4362592315) (lf 3514795) (lf 113809185431687)) (node (lf 1261021641035644936) (lf 8707854109071898083468) (lf 3391829) (lf 1261021641035644936)) (node (lf 106113677893777) (lf 53332555767885) (lf 1867876) (lf 106113677893777)) (node (lf 106114751766673) (lf 196819964149798) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 82814444134824463330082835) (lf 869299194305052832) (lf 3293467) (lf 82814444134824463330082835)) (node (lf 14698373275) (lf 6510223437) (lf 3342687) (lf 14698373275)) (node (lf 15369281669) (lf 123709890928845) (lf 15369281669) (lf 15369281669)) (node (lf 103366241058964) (lf 1957999) (lf 103366241058964) (lf 103366241058964))))) (node (node (node (node (lf 1204357) (lf 4228358203) (lf 7449976913) (lf 1204357)) (node (lf 29138736029715) (lf 1613893) (lf 3227941) (lf 29138736029715)) (node (lf 51129237020685) (lf 123709085573265) (lf 3490145) (lf 51129237020685)) (node (lf 11745419399) (lf 139103322218653) (lf 11745419399) (lf 11745419399))) (node (node (lf 2617319431) (lf 35738221912093) (lf 1711436586065690716) (lf 2617319431)) (node (lf 117108525670547) (lf 22012264456) (lf 3506487) (lf 117108525670547)) (node (lf 999903581619568790) (lf 120960776315076) (lf 3441009) (lf 999903581619568790)) (node (lf 12685025453) (lf 1843297) (lf 12685025453) (lf 12685025453))) (node (node (lf 10268844169) (lf 106115557073053) (lf 3162371) (lf 10268844169)) (node (lf 1677910023) (lf 7315497029) (lf 3424585) (lf 1677910023)) (node (lf 12953329821) (lf 8255135771) (lf 3506557) (lf 12953329821)) (node (lf 16040452239) (lf 9445746397716005126304) (lf 16040452239) (lf 16040452239))) (node (node (lf 13892968591) (lf 1581247) (lf 3522833) (lf 13892968591)) (node (lf 7969714099905612644488) (lf 16040730831) (lf 3359063) (lf 7969714099905612644488)) (node (lf 1351717) (lf 68725987057693) (lf 1351717) (lf 1351717)) (node (lf 1482805) (lf 8389501029) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 202317387923504) (lf 2483101701)) (node (lf 29139004497941) (lf 6778691653) (lf 3260715) (lf 29139004497941)) (node (lf 103914386186389) (lf 123159329751184) (lf 3391845) (lf 103914386186389)) (node (lf 127555161325704) (lf 139103053652125) (lf 127555161325704) (lf 127555161325704))) (node (node (lf 1122313) (lf 68723570810909) (lf 1711436585126035516) (lf 1122313)) (node (lf 117108525703317) (lf 745549) (lf 3375425) (lf 117108525703317)) (node (lf 18143888220177) (lf 990910679573102740) (lf 3539313) (lf 18143888220177)) (node (lf 15906349229) (lf 1585320401457348640) (lf 15906349229) (lf 15906349229))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 3252619) (lf 95118293082253)) (node (lf 10268893331) (lf 15906513101) (lf 3162443) (lf 10268893331)) (node (lf 15100813465) (lf 1810525) (lf 1245208) (lf 15100813465)) (node (lf 4362477613) (lf 1876069) (lf 4362477613) (lf 4362477613))) (node (node (lf 6493974569610265067656) (lf 35738356260897) (lf 3375385) (lf 6493974569610265067656)) (node (lf 1269787) (lf 8781650092566125265038) (lf 3539287) (lf 1269787)) (node (lf 1315106069726666756) (lf 105180088500219139439820828) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1387137825643986964) (lf 68726792429613) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 4630683653) (lf 35738222026805) (lf 811091) (lf 4630683653)) (node (lf 29139004465157) (lf 125908377247941) (lf 3375413) (lf 29139004465157)) (node (lf 8117414157133615939732) (lf 679955) (lf 3539301) (lf 8117414157133615939732)) (node (lf 12483674284) (lf 1576312652513886286) (lf 12483674284) (lf 12483674284))) (node (node (lf 1677860873) (lf 106115557187741) (lf 139104060407996) (lf 1677860873)) (node (lf 99516339626117) (lf 1794253) (lf 3506497) (lf 99516339626117)) (node (lf 53328528777233) (lf 22952001558) (lf 3449251) (lf 53328528777233)) (node (lf 3288719399) (lf 141302345490649) (lf 3288719399) (lf 3288719399))) (node (node (lf 918828892453707908) (lf 9298023808194401697964) (lf 3416479) (lf 918828892453707908)) (node (lf 18143619751945) (lf 13758931085) (lf 3293515) (lf 18143619751945)) (node (lf 88521223381137) (lf 68725718605909) (lf 1572928) (lf 88521223381137)) (node (lf 106114751783057) (lf 1603340847750348836) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 3490073) (lf 7674638256168252833928)) (node (lf 14698127515) (lf 6510223439) (lf 3211615) (lf 14698127515)) (node (lf 15369347237) (lf 139103322218715) (lf 15369347237) (lf 15369347237)) (node (lf 12617949348) (lf 138554371768492) (lf 12617949348) (lf 12617949348)))) (node (node (node (lf 13221601413) (lf 68723570860061) (lf 8389615707) (lf 13221601413)) (node (lf 86321931657363) (lf 1687751) (lf 3506485) (lf 86321931657363)) (node (lf 14966546575) (lf 1531274456545771540) (lf 3539303) (lf 14966546575)) (node (lf 7315267629) (lf 15101321423) (lf 7315267629) (lf 7315267629))) (node (node (lf 10268778631) (lf 139100906021021) (lf 17249050817) (lf 10268778631)) (node (lf 1237015) (lf 5436448837) (lf 3293509) (lf 1237015)) (node (lf 53330676293657) (lf 15034163352) (lf 3391869) (lf 53330676293657)) (node (lf 11879702695) (lf 123709622460577) (lf 11879702695) (lf 11879702695))) (node (node (lf 11745239183) (lf 4362592303) (lf 3547567) (lf 11745239183)) (node (lf 1261025489527685128) (lf 1695823) (lf 3424597) (lf 1261025489527685128)) (node (lf 123705863938193) (lf 68725987057749) (lf 2064508) (lf 123705863938193)) (node (lf 12953460881) (lf 24025776166) (lf 12953460881) (lf 12953460881))) (node (node (lf 10403111059) (lf 1153027620231151776) (lf 3391773) (lf 10403111059)) (node (lf 981886983818403986) (lf 794705) (lf 3375457) (lf 981886983818403986)) (node (lf 125906229436549) (lf 139103322218709) (lf 125906229436549) (lf 125906229436549)) (node (lf 103366241058964) (lf 909391) (lf 103366241058964) (lf 103366241058964))))) (node (node (node (node (lf 1204359) (lf 4228341787) (lf 202317522370640) (lf 1204359)) (node (lf 29139004465171) (lf 5704884293) (lf 3309861) (lf 29139004465171)) (node (lf 85835946946058649289785356) (lf 123709085556881) (lf 3514795) (lf 85835946946058649289785356)) (node (lf 11678310534) (lf 139103053717709) (lf 11678310534) (lf 11678310534))) (node (node (lf 2617434119) (lf 68723839311917) (lf 1711436586065690684) (lf 2617434119)) (node (lf 117110136283283) (lf 22012362760) (lf 3522871) (lf 117110136283283)) (node (lf 999903581619568782) (lf 120960776315028) (lf 3457393) (lf 999903581619568782)) (node (lf 12684992677) (lf 53332690051105) (lf 12684992677) (lf 12684992677))) (node (node (lf 1155085) (lf 139101174472877) (lf 3187075) (lf 1155085)) (node (lf 204823) (lf 7315496973) (lf 3457353) (lf 204823)) (node (lf 15100813469) (lf 14832853147) (lf 3539325) (lf 15100813469)) (node (lf 8781505959783715618958) (lf 9445746397715736690848) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 26940249612297) (lf 1564859) (lf 3490067) (lf 26940249612297)) (node (lf 972865490711134356) (lf 14027448463) (lf 3408215) (lf 972865490711134356)) (node (lf 55528894341157) (lf 68725718556749) (lf 55528894341157) (lf 55528894341157)) (node (lf 29140480991253) (lf 8389501005) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 4630585349) (lf 12819325083) (lf 1007715) (lf 4630585349)) (node (lf 46731190542357) (lf 5704818693) (lf 3309867) (lf 46731190542357)) (node (lf 103914386186381) (lf 123159329734800) (lf 3424613) (lf 103914386186381)) (node (lf 163831125229612) (lf 1826911) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 1140924423) (lf 68723570745373) (lf 140754468831452) (lf 1140924423)) (node (lf 99516071190661) (lf 745551) (lf 3408193) (lf 99516071190661)) (node (lf 35736342732825) (lf 22952001618) (lf 3359091) (lf 35736342732825)) (node (lf 15906218125) (lf 1585320401457250336) (lf 15906218125) (lf 15906218125))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 3293443) (lf 112710479126669)) (node (lf 10268893319) (lf 14027432077) (lf 3195211) (lf 10268893319)) (node (lf 12953329809) (lf 53332555817045) (lf 123155772080156) (lf 12953329809)) (node (lf 4362477585) (lf 1603340847750594628) (lf 4362477585) (lf 4362477585))) (node (node (lf 7674566190327676371080) (lf 35738356162593) (lf 3408153) (lf 7674566190327676371080)) (node (lf 1270064576834265106) (lf 1712209) (lf 3178845) (lf 1270064576834265106)) (node (lf 1315106070263537668) (lf 105181121531399715726917660) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11363464594523139899412) (lf 139104127590605) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 4630814725) (lf 35738222026781) (lf 811059) (lf 4630814725)) (node (lf 46732801187861) (lf 117111747289221) (lf 3391797) (lf 46732801187861)) (node (lf 8117414157133615939724) (lf 1744981) (lf 3359079) (lf 8117414157133615939724)) (node (lf 1417261) (lf 15101321435) (lf 1417261) (lf 1417261))) (node (node (lf 9739988966106397196292) (lf 139101174472891) (lf 2105535) (lf 9739988966106397196292)) (node (lf 117108525670533) (lf 1794255) (lf 3522881) (lf 117108525670533)) (node (lf 53330676293661) (lf 123709622493337) (lf 3187075) (lf 53330676293661)) (node (lf 7449485359) (lf 141302345474265) (lf 7449485359) (lf 7449485359))) (node (node (lf 1171471) (lf 9298010295745849426076) (lf 3449251) (lf 1171471)) (node (lf 10330320810210796666888) (lf 15906611405) (lf 3342667) (lf 10330320810210796666888)) (node (lf 106113677893785) (lf 51133398294557) (lf 1736788) (lf 106113677893785)) (node (lf 12953460909) (lf 129757741613220) (lf 12953460909) (lf 12953460909))) (node (node (lf 1204243) (lf 1441187618913386528) (lf 3522841) (lf 1204243)) (node (lf 12550627475) (lf 6510223437) (lf 3293535) (lf 12550627475)) (node (lf 12148056197) (lf 139103053766869) (lf 12148056197) (lf 12148056197)) (node (lf 12617949332) (lf 130307430383788) (lf 12617949332) (lf 12617949332)))) (node (node (node (lf 11074183301) (lf 35738221977645) (lf 8389615675) (lf 11074183301)) (node (lf 99516071190675) (lf 1630342) (lf 3522869) (lf 99516071190675)) (node (lf 12819030159) (lf 1531270608053633044) (lf 3285391) (lf 12819030159)) (node (lf 4094009381) (lf 1843423) (lf 4094009381) (lf 4094009381))) (node (node (lf 84122371432581) (lf 106115557138605) (lf 17248821441) (lf 84122371432581)) (node (lf 1677910035) (lf 6241787981) (lf 3342661) (lf 1677910035)) (node (lf 53330676293649) (lf 6376104027) (lf 3416479) (lf 53330676293649)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 12819243183) (lf 12819243183))) (node (node (lf 13892722831) (lf 1432179870104240174) (lf 3383707) (lf 13892722831)) (node (lf 1261025489527668744) (lf 6376005711) (lf 3473749) (lf 1261025489527668744)) (node (lf 123708011454621) (lf 53332555767837) (lf 123708011454621) (lf 123708011454621)) (node (lf 434227) (lf 24025874470) (lf 434227) (lf 434227))) (node (node (lf 84672462880915) (lf 9445602264933595480224) (lf 3490077) (lf 84672462880915)) (node (lf 1286173) (lf 6510223377) (lf 3408225) (lf 1286173)) (node (lf 1368103) (lf 123709890928797) (lf 1368103) (lf 1368103)) (node (lf 170428463464486) (lf 909359) (lf 170428463464486) (lf 170428463464486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15422afc393065d 0x84c11084350716 0x11c429a85008ac3 0x2d40bb81fc8ac7) (w 0x159e18883308acb 0x137c21284110635 0x144422b84590a82 0xf9414683d50a1e)) (q (w 0x984131819488b3 0x98e29f850c84c3 0x7aa2b4c2d500a5 0x13922b5c1df0126) (w 0x15be260856d8a92 0x11b4250c5490941 0x24c0ef80d90402 0x15ce29f853c8ae3))) (q (q (w 0x120c0b6457589fe 0x422284470aef 0x15ee06380d88af3 0x7aa2bec56d08d9) (w 0x1064110857f811a 0x160e0a580e88b03 0x11f22c2c3cb07b1 0x161e27f847d8a7e)) (q (w 0xc9a2c4c43d0865 0x152426c458b8166 0x54c2aa458d89ca 0x14bc20d458f8ab2) (w 0x14fc257452f88be 0x164e12185888b23 0x12622cac54909f9 0x14141d745978a6a)))) (q (q (q (w 0x15522ccc4b508b6 0x16762ae859b887a 0x167e28d852909d1 0xac423c851f09a5) (w 0x168629f84da88f3 0x165427245a389fe 0x115427f83b08b2b 0x141c28245a589b6)) (q (w 0x169e2c884968a0b 0x8261a2820901dd 0x7b21a2c53509b9 0x16a6270845b093a) (w 0x10ca2d5c59904ed 0x128425645ad8876 0x16c60eb81948b5f 0x7b22d9c1410245))) (q (q (w 0x152429045b583be 0x2cc2ab45b78a2e 0x116c23f45b98aa6 0x123c27c84d488ff) (w 0xa022ddc18f0562 0x12422dec14b04ca 0x4a2248c18f08a6 0xe2c19345bf84ca)) (q (w 0x170e29f84968b83 0x13842e2c5070939 0x77c2d4831e8b8f 0x144429484de8b53) (w 0x1fe078807e8b93 0x145a2e5c50709c1 0x52c07145178a92 0x123e247818e8b9b))))) (q (q (q (q (w 0xf1a2e7c37d0b59 0xf0a2e8c14d073e 0xe7c2df4347868e 0xd9408545bf82a6) (w 0x16be2d782728ba7 0x165e21485970a81 0x14f22eac5a703d5 0x2a407545918b22)) (q (w 0x17562ea82768baf 0x13122ecc59703d1 0x177628085db8a6a 0x9340ca45df854e) (w 0x14f4214423b8476 0x15d4214424d88aa 0x7a22f1c3b10bc3 0x14cc26845e583be))) (q (q (w 0x17a620783d08bcf 0x17ae26d853f0985 0x77c0ff45ed8542 0x8f412881948bdf) (w 0x11462298450847b 0x143418d8415079d 0x13aa229c45509b6 0x143625284eb8a0e)) (q (w 0x17c61af80970639 0x9fa2f9c5750761 0xc4419745f58426 0x169e2d382728bef) (w 0xbf41d845f983d6 0x80a2fec13d0bf7 0xfa4213450d8a1a 0x132628384c88bff)))) (q (q (q (w 0x98223bc45d08ed 0x5141418281048a 0x180e146831a8c03 0xc72302c3450a81) (w 0x150427084290822 0x126424e845708b6 0x12660a2827c88b7 0x112e226844b0001)) (q (w 0xc72226c2130ad5 0x150420c845709ba 0x115e22d842903d6 0x49226ec13b0761) (w 0x88c22b44e181e6 0x117425346078126 0x18260798116894f 0x127a2dac0930b69))) (q (q (w 0xbf426e445d88ba 0x116e22d81ea893f 0x88c04984dd8826 0x122c0c746078c0e) (w 0x182e20783ce8917 0x652268c4d10561 0x8e40ca460d8466 0x164421642398496)) (q (w 0xc6c20884288497 0x136e22a84db0a7a 0x149a307c4ff0bf5 0x103428185278a52) (w 0xa3415046118762 0x185607a834a8c27 0x14fc23746178742 0x98c2614619892e)))))) (q (q (q (q (q (w 0x131e29484c68c37 0x474036461d88e6 0x187e0248118823b 0x11ba310c0f30421) (w 0x111400046238b42 0x15b424a4445888e 0x15ec2be8332888f 0x189618880c70afb)) (q (w 0x362286c50d0665 0xc72313c31d0c46 0xa1418d46298c46 0x117c27283328c57) (w 0xc74316c4d908bf 0x11c629a84708c5f 0xcc06f46318962 0x18d620c83328c67))) (q (q (w 0x4522d7c5af0bdd 0x104c21445ef81e2 0x115424b853d03d6 0x125e11185ae88ab) (w 0x36423a85c503d5 0xcd42ca83ae8a7b 0x171630e80dc8b5f 0x16ba30ec2990659)) (q (w 0xfc037463785fa 0xd7c2d285f080df 0xba409445a58622 0x8b404b845a85d3) (w 0x169e2d381e888b7 0xeaa31cc3e50849 0x83412a45958b2a 0x183611f860c84ab)))) (q (q (q (w 0xd341e782850659 0x181418d463b881e 0xf9431ec28d085a 0x8a409782768c7f) (w 0x116e1b5845a8c83 0xf622a4c5490a15 0x1832321c333082a 0x1916140827d03aa)) (q (w 0x9f414181db04c1 0x192618082a68c8f 0xc72325c05d00e5 0x13408c464d86d6) (w 0x17ae2f582a88c9f 0x19462b3858d0639 0x8d611a82450329 0xcca06bc62901ad))) (q (q (w 0xf721efc3df0b3e 0x15bc1524629882a 0x195629a85248ca7 0x143a32bc3110c5d) (w 0x17241e7450f8a6a 0x146e294851a8a6b 0x14422e4c3e5084d 0x2ac0fe45118a52)) (q (w 0x131632a84c48cb3 0x452314c6290665 0x1524272465581e6 0xf2c146833307a6) (w 0x2ac326855089cb 0xc0415445498102 0x114622880008cb7 0x12da0bec17d03f1))))) (q (q (q (q (w 0xc0420644b78972 0x197e1e583dc8cbb 0x19860a982610501 0x95a331c0970c99) (w 0x19420c9c1910326 0x15bc15346518622 0x6600c83288ccb 0x179e15885e70975)) (q (w 0x22b4c01d0ad1 0x1124000444f889e 0x1ee233807a8003 0x63a224c489031d) (w 0x124c0d1418f891a 0x119e26682b08347 0xac2244c4cf0561 0x1354158448d89a6))) (q (q (w 0xac626b82b08927 0x68a20dc5310835 0x14fc20d41a38a7e 0x118e29484628837) (w 0x1ea23ac50708e9 0x12e4240407b8a0e 0x119625c84648903 0x119a224c5370891)) (q (w 0x14e400044678a6e 0x122629c84888003 0x1212235c53308d5 0x14cc25d44858a66) (w 0x63e28f818e8973 0x11ea246c51f0919 0x13e425e447b89f2 0x12f627c84f68977)))) (q (q (q (w 0x124a227c4f9089d 0x129c100449389f2 0xe5c1cd82b8899b 0x133e0d684328737) (w 0xdf419344d387ee 0x135e0bc81f889ab 0x13de0e783e50cb9 0x10ba27cc17703f1)) (q (w 0xc9416984d389a6 0x1722283c37d085e 0x98c2b9842d0c76 0x147e27b83e50a46) (w 0x15cc1e8840f0849 0x5941e9452984c6 0xc6c040841503fa 0x6a41fb43218642))) (q (q (w 0x168413183208353 0x7d416b81a88643 0x115a0d4c4310866 0x7540ca42d789ba) (w 0x2fc22541db83b6 0xbd417d82b0817f 0x137602c812888af 0xc9a02ac2d500a9)) (q (w 0xaa216ac38b0172 0x20c2274531898a 0x2fe06180be8a67 0x81412f818f0955) (w 0x97e20f84288187 0x86412f421d843a 0x12ae305842484bf 0x80229bc2e107b1))))))) (q (q (q (q (q (q (w 0xf2c1e74539882e 0x182e30584268a7f 0xaa231dc2ff0551 0xec2154c3af0bba) (w 0x18c406f45df8bbe 0xf44207842a8c63 0x98c0ce81990336 0xb4414d41998ae6)) (q (w 0x1405383270652 0x66e253851c800b 0xaa20cec3650759 0x84c26d42a985fe) (w 0xf9422942d18642 0x9040fe432186ba 0x12b425082008857 0xfa4125827688a7))) (q (q (w 0x168c18e424b844e 0x13c08c465d875a 0x19a602e80708ccf 0x18ea335c05900d9) (w 0xc406e463b806a 0xa241f583ce8cdb 0x9740c081fe8cdf 0x19c60c1820283ff)) (q (w 0x123c245844f017e 0x19ce1118426817f 0x7da33ac2fd0755 0x14c427b46778156) (w 0x15b419845318602 0x1044198467989fa 0x19e633c83ac8cf7 0x159a33ec03f01d5)))) (q (q (q (w 0xc0c206467f8ada 0x73c18186108d03 0x52406780e88d07 0xff41ec46858072) (w 0x17ce2f9842c8d0f 0x180a2d2c1370b49 0xe2c2c446898b1a 0x167c1ee468b8492)) (q (w 0x10e40e082348d1b 0x18040a2826504fa 0x15b428b86428d1f 0x7060e084388c87) (w 0xc7a33fc67f08d9 0xf2c1e846918a6a 0x19e618986788d27 0x10b234ac3510722))) (q (q (w 0xd841f385fb0aea 0x1a5e06383328aeb 0x175a34cc1df03d5 0x4c41d845d78086) (w 0x1a7604680d88d37 0x189234fc13d01b1 0x171c0f54625811e 0x10e40e281288d43)) (q (w 0x162e19b858a8d47 0x39a352c09703d5 0xe7c21c46a78296 0x1aae1c584348d53) (w 0x13b2356c48502d9 0x52c13e44cd899a 0x1ac602280e28d5f 0x114c13946b38292))))) (q (q (q (q (w 0xcb235bc2230d6b 0xb4c1fb432d86f6 0x1ae60a383c285a7 0x15e12c80570251) (w 0x38a35dc26104f5 0xd241a346bd819e 0xd261cf83c4868f 0xc7a1fcc1af07f1)) (q (w 0xb9421c46a18d42 0xb2419242e585c6 0x17fe11385fe864b 0x1afe0e783010815) (w 0x9ca360c5db0961 0x96413846c3826e 0x1b1e17783c48d8b 0x10ba0f3c1e70835))) (q (q (w 0x1b261be841b8876 0x1b2e0bc809f03f1 0x9ca108c0f70421 0x24c2bd46cd8446) (w 0x188613386208d9f 0xe0e1c1804f0225 0x16c2368c17903e9 0x26422845b183a2)) (q (w 0xd7426d46d38112 0x3f610780fc89b7 0x48a107c20b0329 0xce407340fd81fa) (w 0x1ab6356848a8247 0x100a0d0c1a10859 0x7a20e2c1c505d6 0x15cc2e1822b0342)))) (q (q (q (w 0xbae18884e48343 0x13e21e9c28d07a5 0xbfc1d840bb8176 0x13e60a586ba89cb) (w 0xfda35dc2330da1 0x192a368c2d9035e 0xb8c1e4464b83a6 0x1b5e2e3831c8dab)) (q (w 0xfe236cc04301d5 0xb2c19243f985b2 0xe0e0ae8382864b 0x92a283c43b0a0d) (w 0xacc186424b839a 0xd6c15842b3861e 0x22c299430d869e 0x79e0f3831e861f))) (q (q (w 0x7b2299c6d10231 0x17ac18d46d182d2 0xc322f5c311051a 0x1b6e301831f0da6) (w 0x1b7618a80c10665 0x36236fc33b0785 0xf942f9467f8cfe 0x13d41ca46e185fa)) (q (w 0xb7c15344898912 0x2bc33e46e38bee 0xcdc0b080ea8cfb 0x1b9e09a854a8dcb) (w 0xe861d183a10571 0x33c374c0cd0011 0x135a05dc0bb0dd7 0x2cc2e646ed8166)))))) (q (q (q (q (q (w 0x1b842ad40bb8176 0x1b9c2a845cd8aba 0x90412182130b9a 0x1bbe12085508b9b) (w 0x173437783650ab9 0x90c37680bb008a 0x62205dc0b303ee 0x17a42e445cd830a)) (q (w 0x2ee05d85588ddb 0xf0a377c0b303ed 0x6ec20546d58daa 0x114c13841b5836a) (w 0x70c0d5820e8377 0x4942d98113022a 0x29c26b80048357 0x70e1f8842e800b))) (q (q (w 0x22107c09d0011 0x13c2229c09d0152 0x114074448d891a 0x15442a6854b02aa) (w 0xe441a7865c89e3 0x1976063867e8b67 0xa82378c4510561 0x4dc0ce42f185e2)) (q (w 0x6bc0d68118833b 0x119c277836c835f 0x7ac009857888cf 0xe4426844ef83d2) (w 0x88435245798726 0x1bc614386f08d4b 0x1bce0ef80c70401 0xa8237ac21b0b75)))) (q (q (q (w 0xfa42dd46c78d8e 0x1be605680e28def 0x1bee10184190d2d 0xcc237ec0a901c5) (w 0x28407343318192 0x1c0612e85ba8dff 0x1c0e02181770315 0x18a2382c35d0c0d)) (q (w 0x4f413a46298196 0x27406686b28e0f 0x5ac242848a8e13 0x1c361ff85ba8e17) (w 0xa82387c511079d 0x9da30dc3cf0c36 0x181430146318c62 0xc7a389c4250e23))) (q (q (w 0x21405f4715851a 0x107419f8424817f 0xebc1a884568e2f 0x31422843ad875a) (w 0x4f436647198182 0x1c760e5848e8e37 0x1bee06380250df5 0xa8238fc43f0871)) (q (w 0x2ac091472185be 0xf6e20783da8e47 0x112a37ec0430df9 0x96c24547258196) (w 0x18a60c186288e4f 0xb7e17082df0815 0x109a157c2af06dd 0xc44199436f883e))))) (q (q (q (q (w 0x1cae0e7840c8e53 0x12a2396c2e50615 0xdba0c7c231031e 0xd5426842318432) (w 0xaac157436f86ce 0x1ee064807a855f 0x14ba254c0c90665 0x123a297c41f03c2)) (q (w 0x6bc1fb472f84ba 0x93c08c843505b2 0x9f411985b085b3 0xfde132843f0502) (w 0xa0c11fc23f04c1 0x98413e47318502 0x1cc40e881d70c1a 0xa0c0eb82608e63))) (q (q (w 0x13ba399c27d0507 0x6842dd47358342 0xd0c29b84888e6f 0xab41ca4343881e) (w 0x16c414042ab8556 0xa06123823704c2 0x652156c43d0e66 0x3f4094443d84d2)) (q (w 0x10b2031c0cf00c6 0x104c0f440fd8446 0x85410f848e8a6f 0x14de29b8428842b) (w 0x4a239cc0cb0665 0x6541338439038a 0x1a8e13486a28e77 0x1cea39ec3fb0871)))) (q (q (q (w 0x5342a7473b8d46 0x504091454f8282 0x10fc0af87308e7f 0xf561f283d482bf) (w 0x46c11e81d300d9 0x1cc602481130232 0x1b23a0c3390bad 0x8f4219474380ba)) (q (w 0x6523a3c43b0e8b 0x46408a804d01e6 0x1b4c18f4115847a 0x12241ca82c309f6) (w 0x52c15644fb867e 0x19de1278676855b 0xaa391c1410e45 0xf42015c18500c2))) (q (q (w 0x3c40d543d182ca 0x3cc2d8827e8357 0x1a8c3a34749846a 0x1d2e21d839f070a) (w 0x195611e86550329 0xa609380290249 0x1af238ac5a10e29 0x3340d546bd807a)) (q (w 0xa0e14186ae8357 0x91c11b85b10cc1 0x91e2208283046f 0xa82330c28f0de1) (w 0x6fc0c446af857e 0x53412346f18476 0x25c2a780e2848f 0x112c1b7454f8102)))))))) (q (q (q (q (q (q (q (w 0xc7c18d80890132 0xccc2cf865e86df 0x1544047854c8b3f 0x180c3028638811f) (w 0x18e60f986f08c0b 0x1bc614680350a61 0x183a3a6c1c5024d 0x1936326860f8b42)) (q (w 0x14c23a7c0350a95 0x1acc071854b005a 0xf8438145318156 0xf34375859f02fe) (w 0xc1c15c459f817a 0xf0407a8305860a 0x9a402e834d024e 0xf9410982390c7a))) (q (q (w 0x122207ac147073e 0x132431ec5670e42 0x144c1b383550ada 0xa341ea84590a16) (w 0x11662b6869687ab 0x7f4040831f09b2 0x152c07a83d502ca 0x167c2a6833b0de2)) (q (w 0x2f41d28311062e 0x1142a5459f851a 0x18840ca470389ee 0x57c2cf85548c43) (w 0x15540ac85308b3f 0x14e2298c28d02be 0x144409483cf04b2 0x138c26f8059094e)))) (q (q (q (w 0x204051831f0012 0x59407a856503fa 0xf9437883d50a96 0xe941888147073e) (w 0x31c18b833b051a 0x57c2aa85310a9a 0xc7c311857a81eb 0x167c07a43d58622)) (q (w 0xc4405e833281eb 0xd7414682d109ce 0x13c409f84e48a63 0x7742a544e58d2e) (w 0x153413d863b09e3 0x15643918265028a 0x14c427285550482 0xb4426184e709fe))) (q (q (w 0xc4418b8339051a 0x13962ac835d01fe 0x1882298c68d0d2d 0x14e613d81d703a2) (w 0x167e1208265028a 0x18fa07ac0f509c9 0x1544114836b0622 0x15542c783f689cb)) (q (w 0x139607a83a509ca 0x8a409b836b0dc1 0x3d42a884e50ab2 0x19f437585828c47) (w 0x17ac2a5854d005a 0x4ac1d481350262 0x139c27f85670bf6 0xc5c19c828d05a2))))) (q (q (q (q (w 0xb462a8855906d6 0x2401e83390b05 0x52c091809f015e 0xb4405e80c70a9a) (w 0x13943118555062e 0x93c2d640f581ea 0x18f2272c55d05a3 0x136426f856d098e)) (q (w 0xd5c188828d063e 0x13942a8810106d2 0x1562080c34d0ab2 0xf121abc34d09ca) (w 0xe7c269842f059a 0x134e0a683698876 0x17ae1e68559069a 0x15442f586250a99))) (q (q (w 0x4062ae810106ae 0x2bc0f985cd0011 0x15320f9c0e3013e 0xd3408080c709a6) (w 0x4062ac855d079a 0xd5e188862d0c05 0x27c05780630011 0x152c016865a8b9b)) (q (w 0xe742e686b301c6 0x134c1ba83810572 0x131c1ab80bd0cee 0x534146860309be) (w 0x15642ae83cd0622 0x4bc31343578202 0xe062a68551011e 0x31c1c0838509c9)))) (q (q (q (w 0x156408083570a9a 0x1baa080c55d0622 0xd5e12787230aca 0x22269c60f0c05) (w 0x27c05784e5807a 0x134a04fc12303e6 0xd5c2a8835f026e 0x7ce1d28311062e)) (q (w 0xd5e040828d07a9 0x103429182630d25 0x5942a58303039e 0xd5c16c81fd0286) (w 0x1544127843507c6 0x4f41e6834d06be 0x7da0fec1f30a9a 0xe0412786270102))) (q (q (w 0x1534063813d03fa 0x1574188810103e6 0xf342ce81a88203 0x4042ae85550486) (w 0xa400440f581ea 0x135c05180b5021a 0x8e40a38269073e 0x13ac39440298ab2)) (q (w 0x154401481f4816b 0xa62ad817906d6 0x40626b80810cad 0x22014c0290ab6) (w 0x43635e80e30086 0xd0c33082c10541 0x103c20e83d905c2 0xcbc1148429085a)))))) (q (q (q (q (q (w 0x15b428b84c70a8a 0x136426f85cb06d6 0x43405585490aa2 0x32c2a6814d0d96) (w 0xa405e80c70192 0xa62ad83110ab2 0x5040f9c7410dd5 0x183c2a441fd8e46)) (q (w 0x7f42a8813709ae 0xc441ae83a5062e 0x189c04081f883fb 0xc440fe854d027a) (w 0x11e20fec35d02f2 0x10b416382090726 0x174c084819d0852 0x172c24084ff0a8a))) (q (q (w 0x15242d984e30b42 0x8a409b84d70102 0x3242a687230aa2 0xd740fe80bd018e) (w 0xc4418b8029074a 0xfda014c0f50ab6 0x2bc0be419d82c2 0x9ec306809f0dd6)) (q (w 0xc5c0ce814b04ca 0x35a04fc6bb0b62 0xfdc09581630e9e 0x57c2a8808f06d6) (w 0x193206bc54d0622 0x167c2a8808f0262 0x153406b855906ba 0x3d42ad8311013e)))) (q (q (q (w 0xce2047c0290aaa 0x2401e858307ee 0x52c365810d015e 0x23c05e80c70a9a) (w 0x156c18b80290aaa 0xe14168402981ea 0x62431c81c0811f 0x8ec1f781850736)) (q (w 0x10ec0bc85ad085e 0x27c1a68656813f 0x2040578009007a 0x156c365855d09ae) (w 0x15440978624813f 0x90c0fa40d78a9a 0x27c06b815f8aaa 0x15742ad8179011e))) (q (q (w 0x35e1278658813f 0x35c2a8835f0201 0xd7c1c0410182f2 0x93c0fa417d8aa2) (w 0x57c2ae831102fa 0x5e404f85590202 0xa7204fc55d0ab6 0x184015863905d2)) (q (w 0xf40fa823b030a 0x53408680af0012 0x18aa015c1790d96 0xf8c27f83d70b42) (w 0x152c18186830762 0x154409b835f0d66 0xc72080c17901ae 0x4dc08080810c1e))))) (q (q (q (q (w 0xac2ac835f0622 0x5e406b8551017a 0x27c063854d02be 0x156c0bc80290aba) (w 0x324330402981ea 0x27e38884288057 0x181426f840f0e1d 0x8e431040d78c06)) (q (w 0x406314845081eb 0xaa0afc04309c9 0x157c19982a10722 0xae1888739065e) (w 0x3720bec4b70a59 0xbd42d741858df6 0xf9c37b419d8726 0xa601485528383))) (q (q (w 0x1ce20fac5350635 0x7f618886030b1a 0x35e1f5829101ad 0x9d2104c6170571) (w 0x194c39c427b8396 0xa7626382a68523 0x1ae2160c0310cc9 0xa340fa42c7870a)) (q (w 0x139c2d081e683eb 0xa34188833305d6 0x117c28541e78796 0xa340f3840f079e) (w 0x79e01483e50622 0xdac2e5854501f9 0x117c24a42d18cc6 0x1ac21a1c1eb05d3)))) (q (q (q (w 0x13dc18f854b0102 0xd141888159051a 0xd162a185270a82 0xd141abc0c70a99) (w 0x1c0c0714345817a 0x1a4413180810a46 0xc440ac828d079e 0x19cc207835707ca)) (q (w 0x15440f380bd068a 0xf94014831105a2 0xb4622f853a83cf 0xf7a1a2c7190561) (w 0xbcc202836f004a 0x10a418c82a1054a 0x15cc2d082230ce6 0xccc27484c709ce))) (q (q (w 0x1a1c33043578622 0xedc1da81aa8703 0xed60a380e7021a 0x168428d868706dd) (w 0x139c274840f0306 0xc4419983570a1a 0x146c1c043b783be 0x13a4207841d0306)) (q (w 0xccc1ab83b70a1a 0xd5e04481df0622 0xa21c0c5c30e69 0xc441a1435786ae) (w 0x77c11183570687 0xede05e83578052 0x20404983b50a99 0x118435f8036876b))))))) (q (q (q (q (q (q (w 0x42fb86e305c2 0x172c18f828f0cc2 0xf3e2b684c70a4e 0x127406380cb0192) (w 0xd0c1aa84950936 0xedc1da82d703d6 0x77c22d85510622 0x1ab21dac0290446)) (q (w 0x8040f4825f04ba 0x129c22e85730342 0x77c11184ed09ce 0x17dc0e682de84bf) (w 0x11742b6852b09de 0xa8426584c10992 0x1b4c18c82b105e6 0x127216fc02903be))) (q (q (w 0x7ac24a849b079e 0xc441b3835505be 0xc6601481df0446 0xac21dac3b50ab9) (w 0x107436984c305e2 0xa3404f81fd09b6 0x27e188835d01ae 0x35e1da826b0885)) (q (w 0x14320fec50f07a1 0x159a148c291004a 0xc342bc82f10ade 0x22404c86d30896) (w 0x96c38043b586b6 0x129c263820105e2 0x16a427184df02ce 0xd6c1a783b5063e)))) (q (q (q (w 0xc440ef828d0522 0xed62e386a485e3 0xc621e7c1df0be2 0x153c16b83430192) (w 0x34c0ef8023007a 0x61a1a1c0290446 0x6742dd4187837a 0x7ac12d821f04da)) (q (w 0x604253845d0402 0x77c199850d09da 0x15b4263802a837b 0x1552015c4d909be) (w 0xf4606b8559087e 0xd561b383550b75 0x175c2a880970cad 0xc5c19c814b0dd6))) (q (q (w 0x2f41ae83a50052 0x15542ae854d06cf 0x30a1eac3d101ae 0x1bcc10183d98372) (w 0x138c11584a707bf 0xf54049831d05ae 0x15741ae831103be 0x35c01483d1017a)) (q (w 0x48c040862e87ab 0xe9418883170296 0x15742aa83eb86ba 0x153406b83d507a2) (w 0xb433082a487ef 0xeac07483930722 0xe9418b82fd0672 0x131c27f80c90196))))) (q (q (q (q (w 0x20418e84df0b42 0xc4418b814b0246 0xfdc2ae835d074a 0x15541e883d50a9a) (w 0x6d406143d581ae 0x15ac10183a90456 0x19440ef86f30d9e 0x138c22e8477094e)) (q (w 0x24c18e84df0a4e 0xf542ae835d0622 0x31c06b802907a2 0x165419740c387aa) (w 0x17b41b740d785fa 0xc441c983910cc2 0x15541db855c86df 0x77c1da86628753))) (q (q (w 0xede13384e0876b 0x49425781cf0d89 0x3c418c83810a96 0x2406480cb0e12) (w 0x1bf40f3834306ae 0x15440ac81df0446 0xe7c2a68311076a 0x15742aa85590052)) (q (w 0x97c19941e78752 0x1bac00582d7013e 0xa41118311017a 0x20439f409f86ba) (w 0xbf42d2855105ae 0xa41118317013e 0x79c1ae83a50a9a 0x18c204fc55d0aaa)))) (q (q (q (w 0x152c09c8035039e 0x1b541cc82b9060e 0x34c19d83c90786 0xd341b58551028e) (w 0x30c18b85590c0e 0x27c049855d0446 0x27c38280290aaa 0x27e2ae80290aaa)) (q (w 0x16c421c820d0e99 0x1ccc2de8265073e 0x30c04f854d02c2 0xc742d183aa82c3) (w 0x20406480cb06de 0xa418886a707d6 0xce41b382fd06ba 0x153418b81610ab2))) (q (q (w 0x1d320b0c55d013e 0xb2c17282b9068e 0x10e40a983c3078e 0x49a0f3c265073e) (w 0xcec0f3425f8e92 0x34c04f80c3062e 0x113413f41e782c2 0x152c13281dd029e)) (q (w 0x168422e84ff093e 0x15641ae831d09c6 0x27c0b0809303ce 0x157406180290622) (w 0x30e14686a0813f 0xf620b0c39f0d71 0x10ec2ac41e78456 0x4fc1544307813e)))))) (q (q (q (q (q (w 0x48c01e820e8553 0x5042eb86eb01d2 0xa9a01ec3cf0aa2 0xce401e4025804a) (w 0xc5c2ce843b0ab2 0x27c21080290622 0x73c13a403d8a9a 0xfbc15c4123827e)) (q (w 0x114154854a841f 0x32c17842a9805a 0xa3418886030db6 0x137c26386128633) (w 0xbf41c983190687 0x1a242b343198052 0xaa407280bd05e2 0x15440a080810632))) (q (q (w 0xa341888029079e 0xaa41a1831e8553 0xaa617e8311051a 0x13a428684c70049) (w 0xac18f40258e72 0xa1c0de402b8622 0xbf401483110056 0xd3c16f402b8722)) (q (w 0xebc1d5826d06b6 0x15b425384fd0402 0xc442b3802509da 0xa404482fd03be) (w 0x7b410f816c837b 0x74c0ca41ed83d6 0x13342b3428783b2 0x4fc2cc812285bf)))) (q (q (q (w 0xcc1a241238606 0x131c15082a505f2 0xc44330831f09be 0x24c01540c18182) (w 0xc1c2cd803d0052 0x314060402b813e 0xc1c1c983910056 0xae014803d0126)) (q (w 0xc442b3871509cd 0x24c09e867e8183 0xc1c06384210b3a 0x27c014803d0056) (w 0x180c15784fa8057 0x27c21080290622 0x1b4c27983110c5a 0xf1417781df004a))) (q (q (w 0x25c2a8838502b2 0xac04f80290622 0x962ac838f0a9a 0xc44146862d063d) (w 0x154411080c2807b 0x96012803c8187 0x153401ec2470aa9 0x15440ac874a848f)) (q (w 0x1b1a157c0bd012e 0x8842638551070a 0x156418f86a109be 0x5340ef828d05e3) (w 0x15641238025055e 0xac04f80290622 0x1552012c38f0a9a 0x9418c854d055a))))) (q (q (q (q (w 0x59c3934025813e 0xa4417582df0896 0xa343a381b303be 0x26404480250622) (w 0x25c2a8809f070a 0x9406085590052 0x15642a6809f007a 0x56405e874a804b)) (q (w 0x27c15780288133 0x94060c5590a9a 0x77c04c80c2848f 0x153404f80290622) (w 0xf412380250ab2 0x962a6809f0ab2 0x1cba04cc1cf0d01 0xce415440c384b6))) (q (q (w 0xa0a123c3a5062e 0xa062aa814b0502 0xac04f8025048e 0x9a439640258a9a) (w 0x10bc3a3873107de 0x10c1c280a9078a 0x154417486a4848f 0xc4437582470507)) (q (w 0x5340ef838f0ab2 0x1d1a148c5590ab6 0x5343518283070a 0xa4188829103be) (w 0x27c012854d0056 0x304141c38f0ab2 0xd340e1873a8183 0x7b424e85cb063a)))) (q (q (q (w 0xbc4147844f090e 0x32c064814d0182 0xe3c14180bd03be 0x153401580290622) (w 0x156404f80250ab6 0x1bac12385508183 0x1174352814d073e 0x77c05e856709da)) (q (w 0x25c36b86a48387 0x25e1a683850aa2 0x16b421781ad0e75 0x70c0a68097073e) (w 0xa418880c103be 0x942ad854d0056 0x156401e8559013e 0x82201ec54d013e))) (q (q (w 0x8f413484390802 0x25e217843307de 0x5041d2831703e5 0xf41e785510a9a) (w 0x10c2060c3110052 0xedc11e819507e2 0x50406081ad8d46 0xc441c783cf0aa2)) (q (w 0x1534015809f0052 0x30601e80250ab6 0x25c21783ef0741 0x2f40de8650812f) (w 0xd341c683a1035a 0xf3c2a88141012e 0x27c01483110182 0x942ad854d0056))))))))) (q (q (q (q (q (q (q (q (w 0x27c2a68281007a 0xcec16340258056 0x7c201ec317071e 0x34c01e4097801a) (w 0x11742b5403d8ab2 0x159c16f826d09da 0x31c0ef80930cba 0x1a9430c86ce8183)) (q (w 0x3020d6c1df025e 0xf60d68551007a 0x170c248821f0ad5 0x11bc186825b04ba) (w 0x1a7c1c985710c4e 0x31c060803d027a 0x24c015809f0622 0x1b7a01ec029004a))) (q (q (w 0x54c1c780d3062e 0x9642fa40c18ab2 0x152c379856b03ba 0x138c09684a708ba) (w 0xe14313831d0aa2 0xc440a980c1069a 0x30606385590126 0x40c102819f031d)) (q (w 0x80c2b585b50372 0xb7c27684a708ba 0x30432e85670ca2 0x27c21081df018e) (w 0xa401280930056 0x97a060c03d0aaa 0x92413f81c503a2 0x40e1328439028a)))) (q (q (q (w 0x63e1af81310c4d 0x9fa081c38f0205 0x4ac09d825909e2 0x924081865d05be) (w 0x77c063818f0aa2 0x24c01e85550182 0xa4188802b004a 0x8dc3994025813e)) (q (w 0x1840ca402b82a6 0x186133843c807b 0x1d1204fc20b04a5 0xff438640c1870a) (w 0x63e09f85aa8207 0x152054c0a90c3d 0x78c03d401d803a 0x1e003806280ab))) (q (q (w 0x18e12780b903ed 0x1a02ac31500a9 0x2740d54007856e 0xae220802a80f7) (w 0x37a0cfc1430e61 0xae20d5c139006a 0x66c1ee41ad8802 0x6e609780d88337)) (q (w 0x31c29884170a19 0x15b42388184837b 0x61625684b10942 0x3620e1c20d024d) (w 0x133c21741e38ac6 0x12405b811883db 0x7ce02f8128816f 0x8161bb83870571))))) (q (q (q (q (w 0x11ca0dfc1bf0329 0x6ac01a8301053a 0x67e020819e8357 0x82610b8225091d) (w 0x17ba10bc2c90535 0xa5415c4225814a 0x91e1c58614846f 0x26a124c08d0aa1)) (q (w 0xcc2127c44508d2 0x50c08a4253862a 0x5b6008816c822b 0x97e06c86190d31) (w 0x31c098808d0a79 0x2042e0426783be 0xa062e282a684db 0x143410184150335))) (q (q (w 0x97a0cdc1bd0832 0xa7c17641bd818e 0x66e063819a8507 0xa3e32182590e79) (w 0xa4617b83630761 0x112a14dc1310af5 0x734061429d8106 0xb6214fc27704e6)) (q (w 0xdc2154c38b0172 0x14cc35542af891a 0xff42c242c78716 0x82412e827a85b3) (w 0xb7e249827b853e 0xa7a174c0c90e49 0x3c14942098412 0x15e2175c2a70542)))) (q (q (q (w 0x12a2176c2eb0972 0xdc2308001062a 0x18a415082a7001e 0x124c10a829e801f) (w 0x856063869c806f 0xbc6048808508a1 0x122c22782e90ce1 0xa9217cc25b0186)) (q (w 0xc3c1044307802a 0xa92104c12f0372 0x13d4000828b0066 0xc4c17083950912) (w 0x18a434b8643066a 0x15b436e8517018e 0xc3c319844e8517 0x1e412742e1891e))) (q (q (w 0x93e25a82de80f3 0x10b2186c28d0641 0xd9437043198ae6 0xc7e1cf868e863b) (w 0xefc15a82b70615 0xade1ba83c302a2 0x185a190c28d0a7d 0xf94277433186f2)) (q (w 0x60c0cd433b87d2 0x6ee06181ba8307 0x10a41a1c41d0381 0xd0a1a2c365043a) (w 0x8ac37a4343883e 0x15b42c08332868f 0x6e4237846d0b86 0xb0c357434f811a)))))) (q (q (q (q (q (w 0x10d41f7853286af 0x204075435b871a 0x6de0db840681d7 0xf0a1afc4470d2d) (w 0x4e413b436786e6 0x54c1a4436f839e 0x77c35b4153887e 0xdc61ae83aa8693)) (q (w 0xcba1bac04d0221 0x1a197c3130e2e 0xcca1bbc39d029a 0x17b418d43818822) (w 0x10ec15b43858622 0x104420781f4856f 0x6042800083eb 0xd7e188835f0ad5))) (q (q (w 0xe1e2e185730a6d 0xbdc1c6c3610761 0x1d4173806c85ef 0xe7611185a685cf) (w 0x17221d4c3810849 0x150c0f483b58826 0x1a4c28a851108ba 0xfa421643b787ca)) (q (w 0x50403d422f845e 0x44c12a811880f7 0xaf615e829284ab 0xf16114813304ed) (w 0x11742a183b503dd 0xf9434985150a22 0xcb614a832c83df 0x144a0fac1f50e25)))) (q (q (q (w 0x99424c43b58a0a 0xf462f083aa879f 0xec2088c0f30221 0xc422541e383c6) (w 0xcdc34243d58066 0x66058801887b3 0x1822038c05900e1 0x7560ea81db046a)) (q (w 0x182a0edc0350501 0x21eec2630ae6 0x6940df40018122 0x942ab41bf8416) (w 0x28405880088417 0xdcc1bd82b887d7 0xfde079812686e7 0x2a215bc397056d))) (q (q (w 0x52c35e40a982aa 0x7560ad81d4872f 0x101620e833f0851 0x95408c81a70041) (w 0x1b620d3c2cb0592 0x8b42bf40af815e 0x105e11e86aa8593 0xaf615382bd0549)) (q (w 0xf1a1b3c39906cd 0xbe21ccc3c30596 0x115c1c642f983fe 0xeb41c983910562) (w 0xeb60e783c4871b 0x78610c81e10d69 0x8020c2c0c70309 0x806250856d0c6a))))) (q (q (q (q (w 0xc7210cc3010501 0x93218ec1370452 0x1c1a126c4ff0822 0x1a6a1e2c1cb04ba) (w 0xf5a1e3c2fd06ca 0x974224441982f6 0xc241718006884b 0xe4039806d059e)) (q (w 0x90c2a9400780b2 0x8d40ea87428073 0x90e209867283ab 0x7d2209c14704a9) (w 0x7aa0fac35d07ca 0x15cc37642438486 0x462217c3e504c6 0x15cc25544318472))) (q (q (w 0x10aa219c3e504c6 0x6e2215c5530172 0x79c0f541b9818e 0x129424e86f30406) (w 0x1a620f3c1df018e 0x96c0f042038446 0x63e0e7818e83c3 0xf4221ec0cb0669)) (q (w 0x113a1a8c351083a 0x5f427b43d18026 0x8fc322417d875a 0x7dc2a9423f8c8e) (w 0x11062f4867283ef 0x111602e8269024d 0x111407a823906e9 0x822051c0a301e2)))) (q (q (q (w 0x4bc257846f0cda 0x7f60fe854086eb 0x11161c883530cf1 0x117428885470881) (w 0x7a611181e90936 0x102420682bf0205 0x29e05381f8857f 0x154a204c25b0849)) (q (w 0x8fc2a942418482 0xf941f382ea847f 0xbd41c983aa884b 0x11061d181f285eb) (w 0x111e019809101b5 0x154a226c0b90aa5 0x88c16b40ab8156 0x49c0df806c85af))) (q (q (w 0x2e605c8430837f 0x154a047c08f0aa5 0x7e42a9417182e2 0x8ce119855283f3) (w 0x154a059c0b30aa5 0x5dc2a941fb83f6 0x95e0f2825682ef 0x154a0bcc1790aa5)) (q (w 0x8ec2a942398472 0x64e0f281928477 0x154a16ac2d50aa5 0x164c2a941a98352) (w 0x115e2c585528863 0x154a05dc0bb0aa5 0x3d42a94005800a 0x18e031855281eb))))))) (q (q (q (q (q (q (w 0x154a04fc1e5013d 0x1bbc2a942a98552 0x9560f2825488b7 0x154a0d3c1e5034d) (w 0x79420940af815e 0x28e051855283cb 0x154a053c0a70aa5 0xe2415c40b98172)) (q (w 0x193c07a437986f2 0x15c13a40f58472 0x59c1db405780d2 0xf1410440698456) (w 0x12dc23b80dd0062 0x31c09b85fd0a12 0xb1404c800e8473 0x15b417e82df0542))) (q (q (w 0x4dc0ce84450a2e 0x142425b84fd0ab2 0x140c29385010bb6 0x4dc11c82fd0762) (w 0xb92007c559069a 0x7b41f782b9013e 0x173c36482b7077e 0x2c430e40998876)) (q (w 0x170c2b98242813f 0x87400b870a8473 0xf942b985290866 0x90e2048576843b) (w 0x7c2084c5870211 0x11f42e181070022 0x13c01f81a68023 0x9d617e8370834f)))) (q (q (q (w 0xf6a162c2f3080d 0x5dc0fd41b5836a 0xede2e7820a86e3 0x12c4145c5db0515) (w 0xda21dfc3a5095a 0xefc1b7854b02a2 0x84c2a6820b06fa 0xede0158555076e)) (q (w 0xedc105837d08ad 0xdf40a38368876f 0x1534063834f0aa2 0x15541db8507066e) (w 0x83a1b4c20b0056 0x10ec36482b70daa 0x26422b420f86fa 0x83c1f781590736))) (q (q (w 0x152a04cc37d0d92 0x4dc099855907b2 0x2b42a880a10012 0xda2107c20b0162) (w 0x26610583370132 0x152c003c149000d 0x12bc13b81c9039e 0x83c04c81eb0b86)) (q (w 0x24040826b03be 0x154411080b10142 0x942dc820b015a 0x82c19b84d48133) (w 0x1ec00441eb8132 0x82c1c5819e841f 0x3a0cfc6eb0132 0x74195400f83d6))))) (q (q (q (q (w 0x6fa00ec6eb0096 0x7641698435041a 0xb8c1958299050e 0x82c02f806f00da) (w 0xd2a01fc03f0292 0xc24037811b0242 0x52419582970572 0x1544007801d007e)) (q (w 0x26410581eb033e 0x22007c6eb017a 0xec200ec0410076 0x1caa01fc303026a) (w 0x5240f9406f8602 0x2437584dc8133 0x2410885b08237 0xdc41cb826109f2))) (q (q (w 0x1392090c1fb02e2 0x1b9419b80050032 0x140148556800b 0x16f411985b0800b) (w 0xbd41a240198242 0x1ba20b8c365085a 0x6413c86a7015e 0x2ec19c83970242)) (q (w 0x1601485b9000a 0x33406786d90011 0x8b41b2842c8033 0x1e600980788053) (w 0x2be2a8812f0a99 0x8e205dc43f063d 0x25400841218446 0x4be0a781d48023)))) (q (q (q (w 0x3d20a7c303031d 0x77c0dd40f58286 0x7640208074831f 0x23412f419f8096) (w 0x88c2a68551015e 0x152c3a786488377 0xdec1678152837f 0x7ae166815283ab)) (q (w 0x1cec1fd80bd0c85 0xb6c1dd83b30d52 0xe942c7826103d6 0x5d41eb41f384d6) (w 0x6fc26081f307e6 0xdec0ea82da82eb 0xb3c0ba41d5852a 0x153415a81d5060a))) (q (q (w 0x7ac1bd8295066e 0x81c170417586f6 0x9cc06281cd0396 0x1b7406c810704ee) (w 0x11fc25780af0aa2 0x170c027856d08ea 0x7c42a58495093a 0x11e023854d0356)) (q (w 0x152c0df86c106dd 0x2342a8804f018b 0x5940bc8223008e 0x155419b83d70a9a) (w 0x11e2ae8175052a 0x2f425b846500ad 0x4e40e782810996 0xc142a5874f037e)))))) (q (q (q (q (q (w 0x15e17783bd0766 0x15c16d841b008d 0xcdc2a681750aaa 0x11e15a837b052a) (w 0x36629d828b0a81 0xbaa083c25b0aa9 0xbcc25d8407098a 0x41c2dd848f0206)) (q (w 0x190413981cd0396 0x15542a88229079a 0xff416241078aba 0x37c04582bc8357) (w 0x6ac26884b907aa 0x176c23885270dba 0x12b425884b30ada 0xd642a883cd020e))) (q (q (w 0x154411480d9085a 0xcaa06cc55d0aaa 0x41e20e8673089a 0xc4c08384590a75) (w 0xaf2083c3370a9a 0x12e41ea80df060e 0x149c36e81ab09a2 0x150c23b856d0bb6)) (q (w 0x37e2a3853b0a82 0x134425f82f305d5 0xcc01883d508a2 0x84c22681188063) (w 0x119c019c42d01fa 0x57401882a705e6 0x3fc18b83a5037e 0x119c0ae80328397)))) (q (q (q (w 0xe9403781ab0a96 0x72a019c0ff062e 0x14942b685db0dba 0x37c019c0330a42) (w 0xc5c1d280d9020e 0x155419b854d079a 0x31c06d406f8aba 0x134425c82bd002a)) (q (w 0x1b7401881ab054a 0x11dc2b685db0a4e 0x151c29d85410a86 0x19a200ac3170066) (w 0x15cc33980b903a6 0x1074189869709ce 0x2bc09c854b002a 0xfe42ae806f0256))) (q (q (w 0x15c02383e307de 0x15341e682b50576 0xdec14a8555066e 0xba40c7401582ea) (w 0x10741f384d10926 0xc61118429085a 0xce0c681870315 0x3c4079803d0011)) (q (w 0xf603081250252 0x8fa01dc03b0cd5 0x4c121404782c6 0x13c02d82b880af) (w 0x16e182807100e6 0xafa037c6870381 0xf942e480fd083a 0x1c612d82230486))))) (q (q (q (q (w 0x2e626883e70859 0xb9c0d882cd0611 0x1d206cc04d00ea 0x36e0a1804d03b2) (w 0x37e02e81d3038d 0x106a079c1550ccd 0x88c2ec410787de 0x58e233873682ab)) (q (w 0xf2079c0ad01e5 0x2fa01ec049009a 0x80c12d81cd0026 0x1c6c13b81ff0bca) (w 0x88c25b84a708ba 0x7c06c401383be 0xec078801d0012 0x6440a18115022e))) (q (q (w 0x7e02681d904a2 0xb9c02d80490011 0xae202dc01d02ba 0xc1402d8075009e) (w 0x1d0a02dc01d02ba 0x10409740bf83a6 0x1060a280b70092 0x1a1c08181b50b75)) (q (w 0x107c1f485170a4e 0x13f4281840f083a 0x17ec2ba85e30be6 0x165c34c40b785fa) (w 0x40e0ee818881b3 0x3a4073809d02bd 0x8f40888194813b 0xb2c10740e9817e)))) (q (q (q (w 0x36c1738309034e 0x36e22981d9007a 0x11541c3805704e5 0xec428484ff096e) (w 0x3f202bc2230496 0x151c0ff86870686 0x117420784a30a32 0x77c10180d908aa)) (q (w 0x3c41c141118446 0x16e02d82b9014a 0xd342c4821304cd 0x1564105868b0aa2) (w 0x11dc10a40a58056 0x4c405285fb0a12 0x1a2c01585510ab2 0x15342aa855d0416))) (q (q (w 0x2141ea8280814b 0xbf41d38579037a 0x15b419a4117818e 0x4be0638699092a) (w 0xb04178408d811a 0xbcc2798335025e 0x31c046846706da 0x31c0ef83de811b)) (q (w 0x51600a832c825f 0xe441b08347022d 0x13ac1c041178726 0x36606380d903ce) (w 0xa9c1f383190985 0x36417880d50562 0x2de17e8183016e 0x12942b984eb0751)))))))) (q (q (q (q (q (q (q (w 0x8ac09781c10946 0xe4c08b80b70436 0x66c0c080c70722 0xec0878192816f) (w 0x1f4068827f037e 0x16fc09381d10982 0xfec0e284030c86 0x9940a986a905ca)) (q (w 0x31c05284210b1e 0x15542ac843f0a9a 0x2dc1c7834d00fb 0x922068c54d014a) (w 0xe3c03e80d906fe 0x153405280b70ab2 0xdfc03e40d181a2 0x1564068822d0aa2))) (q (q (w 0x1534052838f016e 0xa9c06a81e680fb 0x2de06382fd0c6e 0x109c1ab83410119) (w 0x1a64042833b085a 0x156421f827f0426 0x15440ee815b016e 0x1bcc16481bf04b2)) (q (w 0x129c22e8573098e 0x13b427384e909d6 0x2942aa807d066a 0x15340c180c703be) (w 0x6ac1aa407d862e 0x14ac10d822b0846 0x24c05a835f0cae 0x66c0c0807d0aae)))) (q (q (q (w 0x1f6052854d018e 0x132c23b826d0d3d 0x9406382af06ae 0x4541fd80de811b) (w 0x78c27e80810c86 0x7c030808d0bfa 0x15443a7817f0716 0xd3c14083910336)) (q (w 0xe9419e82fd0c6e 0x1f409e80c7033a 0x2362ae820b0a9a 0x24404281010719) (w 0x97c27685090a3a 0x31c04682230026 0x4e2a6807d027a 0xcfc0aa824b0485))) (q (q (w 0xae416e8489083a 0x77c2ac855b028a 0x58c2b6832e811b 0x11bc23682f30ae6) (w 0x122c1ea80dd0502 0x2341f281e902ce 0x24404081e1062e 0x77c111853d010a)) (q (w 0x236063834904ba 0x12f40008185053d 0xaac046409389ea 0x77c063853d0126) (w 0xc8c16d408d8446 0x16c0ec81e507ea 0xdfc15c804f002a 0xcc40d64015860a))))) (q (q (q (q (w 0xda42a880c1020e 0x18435480c7069e 0x16e21d837d03da 0x113c27684b7053d) (w 0x2340488085066a 0x88c06381df0a7a 0xb4420240858306 0x130c1ab408d8626)) (q (w 0xf9c00081110242 0x2341ca848909ea 0x60c18223018e 0xa9425f83570525) (w 0x35417881a100d2 0x1a642f2826f00e2 0x131c29386f3088e 0x129c23b845d0ae6))) (q (q (w 0xcd427684e709d2 0xf0400a82dd0002 0x21409c854b060a 0x60c06381df062e) (w 0x88c0a3837f01fe 0xcc42ac826b0aba 0x15741cf80c70376 0x156403e854d00b6)) (q (w 0xab4000c20b0026 0x8d2009c55d0aaa 0x5630083cf03a2 0x7140eb81c304ad) (w 0x10e42de801504fa 0x106200ac2650296 0x5ec14c802107f2 0xcc0fe802880b7)))) (q (q (q (w 0x156c1f083e50796 0x400180b100b6 0xfa014c5510842 0x1642a581350212) (w 0x20405080ed0012 0x1bac07181250252 0x42a883650052 0xccc18a809a8053)) (q (w 0x7bc2bc84e708d6 0x186c0b28289085e 0xf841f283cb0066 0x33c005805b0ab6) (w 0x3fc05680e30dd6 0x108400080d30052 0x16e18b838f05fa 0x3c41ff81710aa1))) (q (q (w 0x4942b986430a06 0x33426184c1098e 0x4016815f054e 0xe3c02d806985fa) (w 0x4c00082650296 0x1a4075405b8aaa 0xe9419c80010cae 0x52c1c7855706ba)) (q (w 0x4c02d82650002 0xff42f3405b8aaa 0x1a6206840b084a 0x19c2a580410dd5) (w 0x154405680e300d2 0xb41a6836106ca 0x149c27e82a70756 0x4ac274856d098e)))))) (q (q (q (q (q (w 0xd440008637066a 0x10a2020c31705fa 0x13f42b9856d0cf6 0xd74033c67509fe) (w 0x155402d80410aae 0x9142b440418026 0x3c4112832b0226 0x1c1f580e280b7)) (q (w 0x19841c24069808a 0x11437385de80e3 0x1c42ab8029005a 0x40a5855106ca) (w 0xe441c7826505fa 0x57c37c40298726 0xa404e80f10672 0x40a5838f024a))) (q (q (w 0x35a014c3a504ca 0x1c617e83ab049a 0x38c0af804500b5 0xd942ab8551015a) (w 0x40a5834d06ba 0x16c014807080b7 0x3242aa80bd0026 0x14a014c0410196)) (q (w 0x14e2020c3ef07e2 0x15440ab821304ca 0x15540148013045a 0x2a408d40138002) (w 0xde4079402980f6 0x4dc0e785d480a7 0x16e00981df0442 0x15e4035802f0895)))) (q (q (q (w 0x141401f8291020a 0x25425984b508c6 0x73c02d8277010e 0xbfc0098221026e) (w 0x4a40ec8060805f 0x1e0a48059000e 0xc2407d819f0329 0x17419582970572)) (q (w 0x52404c8129024a 0x8414b8308807f 0x67c025817305ce 0x81401f402183b2) (w 0x52401080610132 0x3c00383eb008a 0x3fc1c7802f0a96 0x4c0128557074a))) (q (q (w 0x14403a403f8002 0xae411b821703b2 0x3dc07c832b032a 0x4a4092820500ba) (w 0x12e02281490132 0xa1404a80970545 0xd342bc832b0896 0x176c28283b10522)) (q (w 0x12bc25884b50b86 0x96435a82730196 0xfc00480770096 0xe9417e800707d6) (w 0x77c110813701fe 0x152c000800f071e 0x4c0128557005e 0xbf418e8056800f))))) (q (q (q (q (w 0x1c2ae8365026e 0xd4c08540078026 0x12140f8816d01de 0x122c04a86d10022) (w 0x97412d81cd089e 0x9dc129843d08f6 0x12042b6829f0d86 0x13fc27e84b708ba)) (q (w 0x4dc17e83af0a12 0x4c00381df0442 0xae40078440800f 0x124c0e782bb0a96) (w 0x260a0829f04ee 0xec415782c30541 0x12c425a85db0a0a 0x461c9839105fa))) (q (q (w 0xc03284010505 0x10415c82b30caa 0xb1c1ad8029035e 0x2410985610232) (w 0xe440a083a50022 0xe2c01284210726 0x2b4009838f048e 0x400385510416)) (q (w 0x9a40d784168007 0xe2c056800300c2 0x1c2a881410416 0xbdc01b40038002) (w 0x190c12e84ad09fa 0x71409480bd0d6a 0x1c2a8814103be 0xe4c1c8838f0002)))) (q (q (q (w 0x10e41fd80130446 0x9ac1d28443071e 0x13ba004c0130aba 0x32403c85c3061a) (w 0x17e40cb84af004e 0x1b3424b839d0692 0x88c004825900c2 0x406980030aba)) (q (w 0xe00981df000e 0x7c056803d01d1 0x504105838b001e 0x2fc0ca4009808a) (w 0x4a437580210092 0x2b4022814107ee 0x82c2218439038a 0x1c2a8800904d6))) (q (q (w 0x3e0098001074a 0xec036811f01b5 0x3c030804d03b2 0x152c0228009001f) (w 0xe941c78003027e 0x1544009814104d6 0x102001c001000e 0x464163844f0016)) (q (w 0x84c10f85610186 0x5042a5814f0246 0xe2c21e82530026 0x1c2a8820b015a) (w 0x13c074400b8002 0x2400f80118742 0xe2c056800b008a 0x4c0a083a50416))))))) (q (q (q (q (q (q (w 0xc00080070aa2 0x17941e8829e8017 0x2c2ae82230406 0x11742b68253087a) (w 0xebc28484fd096e 0x2e001801305fa 0x2400f80ad0021 0x1140a0820b0716)) (q (w 0x504135800e8013 0x4fc2a58009008a 0x4c00385510016 0x472007c001074a) (w 0x14c0898255034a 0x13c0a080ad0712 0x117406584ee8023 0x13fc03381a10112))) (q (q (w 0x7d41ae82d70a12 0x442ab831104ea 0x88c00783a10746 0x152c02280090aba) (w 0x77c001800b027e 0xe94009826b0002 0xc2001c0070aa2 0x1e11182770b22)) (q (w 0x421f839f0029 0xc2ac85550056 0xc94182830a8013 0x2e1be83c90daa) (w 0x17e41258095000d 0xb9409981cf04b2 0xd342ae854b05ba 0x174400583050572)))) (q (q (q (w 0x77c1b383990786 0xcdc1cf814d0442 0xc2ac80250aae 0x10dc09440078002) (w 0x12bc1d6854b00b2 0x2041f582030b86 0x10ec2ae800901ca 0x27c375814d073e)) (q (w 0x40018559066e 0x1bac14c83288017 0x8c438e400f81ca 0x1542a3840d089e) (w 0x8c24e845d0a46 0x2041f582030242 0xc141a580ed064e 0xe7c0a683c105de))) (q (q (w 0x7a40b48167066e 0xbe2008c1df07ca 0x7241018271010e 0x1cc25b84a708ba) (w 0xee407e805f0a8e 0x114008834d06e6 0x7a42a5816702d2 0x77c2ad83e502fa)) (q (w 0x155c000814d0442 0x1c21d855d004a 0xc2ac80090aa2 0x1bac37f815e8023) (w 0xcdc0a6809f0016 0x2e00080030ab2 0x3c07380430dd5 0x2c1b9837707d6))))) (q (q (q (q (w 0x155c19b80070022 0x242a8814d004a 0x1e00185590002 0x3c2a5851f0ab5) (w 0x15740af83050446 0xe7c21d807b0782 0xcdc0ac833102c2 0x2b4001855906fe)) (q (w 0x82c00380090002 0xe09d81da8003 0x6aa003c0c70c6d 0x802004c2d90b6e) (w 0x5e40fc400b851e 0xb52007c0010166 0x177415040118002 0xca41a682850bfa))) (q (q (w 0x93a009c2fd064e 0xa6c0f1847506c6 0x20400ac13d018e 0x1c1c983910026) (w 0xbf40088551027a 0x3c2a683a5067a 0x822003c5550aba 0x60c00584ad08da)) (q (w 0x15441cd81b3018e 0x10ec04781070476 0x1c2ac837d0b9e 0x15542ae800f0a9a) (w 0xd3421840078002 0xbf4063813103c6 0x440fd85510102 0xac2ac803902f2)))) (q (q (q (w 0x1c015833d0002 0x1e007854d0aba 0x28c07a801d0c95 0x5441cf844d06fe) (w 0x3c2a640118002 0x122c20e85fe801f 0x4215401389a2 0x461828010803f)) (q (w 0xbb2010c43f008d 0x2c26084fd05ee 0x110c17e8637071e 0xc5c1e6826b027a) (w 0x3c06380070842 0x4053400b8ab2 0x84c1ea80b88047 0x11dc2b981fb01ba))) (q (q (w 0x142427f80810106 0x17ec34a819d03c6 0x1544098836505fa 0x15640058555003e) (w 0x3c0638179000e 0x11340fd400b8002 0x4406240278002 0x154419880270426)) (q (w 0x4007800b02f2 0x145c0378426804f 0x11b420884150626 0x31c0f081b90afa) (w 0x4140d140298452 0x5bc0e6822f07d2 0x22c1878487091e 0x8a41ba85730052)))))) (w 0x60c0cd8181004e 0x31c00381e1079a 0x3c001001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,436893145997950993),(2,12953264180),(3,125908376100896),(4,7248584783),(5,15369765077),(7,15369674776),(8,1013429777221263505),(9,980563363678921908475830681646),(10,240187571404135470787398410260),(12,972865490711142548),(14,9799082121),(15,117110941712541),(16,123708011323444),(17,14295531667),(18,85),(20,940872211187035878844277137428),(25,127554355789958),(28,139101174472756),(49,139102516387892),(52,554661519393719417816678056081),(63,86321730322579),(85,86321931657268),(87,85772108046369),(89,117108257234996),(93,15101075613),(95,788217905451991176),(129,869285998554652808),(134,720660063086346386),(187,11074052148),(188,15369281588),(193,204807),(204,15385147562958698979373),(205,311321),(206,53331615809558),(212,1153060608130121780),(219,1657384041869353007),(223,22012887065),(240,562985691508899862),(251,12617678900),(256,27716468758),(261,212),(268,144128933447737352),(270,1032479775422526769073016373277),(285,139100905914420),(288,106115556941876),(305,3416421),(317,1819630175680462877),(320,360305564053585928),(334,14646845412659882409988),(340,9335079439120800653364),(367,96717386334426158434877469),(379,1585335794821341216),(391,1823973793681547270),(398,563005485268607005),(400,195720318328917),(408,14698586269),(436,16980410593),(442,15347983828592839827478),(474,2924897),(483,1585335794820947993),(489,1603336999258464292),(494,15385147566807593812028),(535,1878069770868719652),(548,213858904293420),(550,117108525670452),(557,117110606078004),(611,3481929),(642,3514721),(648,3481957),(651,3383655),(659,3481969),(663,1860055372158091323),(694,3383639),(697,3416445),(718,17247993920),(732,84122639433780),(733,3320765255823988736044),(749,3449161),(776,3984933619668022067232),(795,53332622442518),(801,27716861974),(815,24025800742),(823,1603350193599430733),(842,563003285842427926),(885,10268893316),(911,1071980421272051902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720287,get4 s2720287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x152c013c3310021 0x34c0038139015e 0x40a003c00b001e 0x130406e81bf005a) (w 0xe3c38f402b88da 0x190c19a825907f6 0x5fc015856d0402 0x622015c0c70336)) (q (w 0x152c0bf81dd003a 0x1544015812d0336 0x1c2aa801f0046 0x400781790016) (w 0x2e0008020800f 0x7da003c0070415 0x4226400f8002 0x7e000816a803b))) (q (q (w 0x16e2010c0010071 0x411d40238002 0xb600081a88057 0x18a017c0010551) (w 0x422d40318002 0xe600080aa806f 0x90201dc0010165 0x410e403d8002)) (q (w 0x160008004807f 0x3a000c00102ed 0xbda007c01d007a 0x156a01ec66f076a) (w 0x142a64041800e 0x6600c80e6800b 0xee0a683370076 0x7a002c0050aa9)))) (q (q (q (w 0x1baa00fc4490906 0x1a405f818d0036 0x73c2a58149008a 0x6e018803b0392) (w 0xec4142834d0655 0x12d42ed85050542 0x9dc021c2fd0962 0x84c015801b008b)) (q (w 0x154409b83e1006e 0x8c01d80310ab2 0x1c2ae83170a9a 0xbec00a401b8416) (w 0x4f413d82df061e 0x1c0a1802e8047 0x5404080428057 0x152c01585510046))) (q (q (w 0x18dc17e83910006 0x60c2ac813d033a 0x1574063820b06d2 0xca001c0070036) (w 0x153406786eb0002 0xe403f810c8003 0xf8400040158282 0x50400c801501c2)) (q (w 0x6003854d0072 0xc742ac803b0a99 0x10400180010aa2 0x341f6801e802b) (w 0xa941e983210302 0x14bc26385110cbe 0xc6c26c84df0a2e 0x155c188828d06d6))))) (q (q (q (q (w 0xf2c0008551002a 0x862000c0410006 0x112006c139006a 0x6742dd8227039a) (w 0x6041e58695007a 0x7400181e10336 0x31c02080250aae 0x442ac40158002)) (q (w 0x942ab8331002a 0x4063800d0a96 0xa400b829c8023 0x10bc1ee866f0026) (w 0xdd400482630ae6 0x442a8822907ca 0x6040c183cb03c2 0xc00080c70336))) (q (q (w 0x9c2ac40038082 0xc069813d015e 0x942ab800d0a96 0xb2000c001018e) (w 0x15542ce855d0042 0xfa001c0070002 0x140c0cc8527036e 0xf1c1b2861109fe)) (q (w 0x1544098800307ca 0x156c0028555001e 0x1c2ab800105fa 0xc0409682808007) (w 0x1544063854b006a 0x15542ac800b0176 0x940008003000a 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have good : Claims4 f s2720287 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u127 Z2852 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z459,(R Z1657 u92 92),Z3458,Z459⟩,⟨Z684,(R u56 (R u36 Z2030 36) 56),Z3760,Z684⟩,⟨(R u51 (R u27 Z954 27) 51),Z2369,(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩⟩,⟨⟨Z87,Z1512,Z3158,Z87⟩,⟨Z489,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52),Z3572,Z489⟩,⟨(R u79 Z768 79),(R (R Z2143 u44 44) u58 58),Z3826,(R u79 Z768 79)⟩,⟨(R u21 Z1083 21),(R u127 (R u79 Z2424 79) 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u84 Z179 84),Z1538,Z3306,(R u84 Z179 84)⟩,⟨(R u43 Z516 43),(R u37 Z1908 37),Z3652,(R u43 Z516 43)⟩,⟨(R u79 Z804 79),(R u37 Z2284 37),Z3876,(R u79 Z804 79)⟩,⟨(R u85 Z1159 85),Z2483,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u127 Z1583 127),Z3352,(R u79 Z343 79)⟩,⟨Z600,(R u37 Z1972 37),Z3713,Z600⟩,⟨Z822,Z2343,Z822,Z822⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R (R Z2694 u100 100) u115 115) u120 120) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1467 21),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z469,(R u36 Z1724 36),Z3517,Z469⟩,⟨Z694,(R (R Z2058 u100 100) u120 120),Z3764,Z694⟩,⟨(R (R u84 Z1036 84) u92 92),Z2373,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u65 Z125 65),Z1516,(R (R Z3181 u58 58) u64 64),(R u65 Z125 65)⟩,⟨Z496,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3602,Z496⟩,⟨(R u79 Z775 79),(R (R Z2167 u105 105) u122 122),Z3830,(R u79 Z775 79)⟩,⟨(R u85 Z1109 85),Z2444,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z284,Z1542,Z3319,Z284⟩,⟨(R u43 (R u27 Z528 27) 43),(R u101 Z1932 101),Z3658,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u79 Z808 79),(R u101 Z2317 101),Z3881,(R u79 Z808 79)⟩,⟨Z1182,Z2487,Z1182,Z1182⟩⟩,⟨⟨Z378,(R u127 (R u79 Z1599 79) 127),Z3412,Z378⟩,⟨(R Z616 u92 92),(R u101 Z1995 101),Z3721,(R Z616 u92 92)⟩,⟨Z903,Z2347,Z903,Z903⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z2768 56),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1496 u89 89) u125 125),(R u57 Z2924 57),(R u1 Z41 1)⟩,⟨Z473,Z1729,Z3525,Z473⟩,⟨Z718,(R u57 (R u43 Z2067 43) 57),Z3780,Z718⟩,⟨(R u85 Z1060 85),(R u43 Z2383 43),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1524,(R (R Z3206 u122 122) u125 125),(R u36 Z150 36)⟩,⟨Z500,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3616,Z500⟩,⟨Z790,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3835,Z790⟩,⟨Z1128,(R (R Z2461 u44 44) u64 64),Z1128,Z1128⟩⟩,⟨⟨Z289,Z1546,Z3327,Z289⟩,⟨(R (R Z562 u91 91) u107 107),(R u101 Z1936 101),Z3665,(R (R Z562 u91 91) u107 107)⟩,⟨(R u79 Z812 79),Z2332,(R (R Z3958 u60 60) u124 124),(R u79 Z812 79)⟩,⟨(R u84 Z1213 84),(R (R Z2563 u52 52) u58 58),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z403,(R (R Z1628 u28 28) u64 64),Z3434,Z403⟩,⟨(R u79 Z645 79),(R u36 Z2016 36),Z3746,(R u79 Z645 79)⟩,⟨(R u84 Z920 84),Z2354,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2797,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1504,(R u57 Z2928 57),(R u65 Z65 65)⟩,⟨Z479,Z1758,Z3566,Z479⟩,⟨Z723,Z2135,Z3786,Z723⟩,⟨(R u21 Z1077 21),(R u79 Z2412 79),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z172,Z1532,(R u127 (R Z3261 u125 125) 127),Z172⟩,⟨Z504,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3620,Z504⟩,⟨Z794,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3868,Z794⟩,⟨(R u21 Z1140 21),Z2475,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1553,Z3335,(R u79 Z331 79)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1941 101),Z3707,(R (R Z588 u28 28) u44 44)⟩,⟨Z816,Z2339,(R (R Z4138 u60 60) u124 124),Z816⟩,⟨(R u84 Z1220 84),(R (R (R u51 (R Z2615 u35 35) 51) u52 52) u59 59),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z408 1),Z1648,Z3446,(R u1 Z408 1)⟩,⟨(R u79 Z657 79),(R u56 (R u36 Z2023 36) 56),Z3756,(R u79 Z657 79)⟩,⟨(R u84 Z924 84),Z2362,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2803 u117 117) u120 120),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R Z2855 u115 115) u117 117) u120 120),(R u65 Z19 65)⟩,⟨Z460,(R Z1658 u92 92),Z3488,Z460⟩,⟨Z687,(R u56 Z2031 56),Z3761,Z687⟩,⟨(R u51 (R u27 Z956 27) 51),Z2370,(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩⟩,⟨⟨Z88,Z1513,Z3178,Z88⟩,⟨Z491,(R (R u36 (R Z1840 u35 35) 36) u44 44),Z3574,Z491⟩,⟨(R u79 Z772 79),Z2158,Z3827,(R u79 Z772 79)⟩,⟨Z1102,(R u127 (R u79 Z2428 79) 127),Z1102,Z1102⟩⟩,⟨⟨(R u84 Z181 84),Z1539,(R (R Z3316 u120 120) u124 124),(R u84 Z181 84)⟩,⟨(R u27 Z520 27),(R u37 Z1910 37),Z3653,(R u27 Z520 27)⟩,⟨(R u79 Z805 79),(R u37 Z2290 37),Z3877,(R u79 Z805 79)⟩,⟨(R u85 Z1169 85),Z2484,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u127 Z1588 127),Z3395,(R u79 Z344 79)⟩,⟨(R Z612 u92 92),(R u101 Z1986 101),Z3715,(R Z612 u92 92)⟩,⟨Z823,Z2344,Z823,Z823⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2753,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z35⟩,⟨Z470,(R u36 Z1725 36),Z3521,Z470⟩,⟨Z697,(R (R Z2060 u100 100) u120 120),Z3775,Z697⟩,⟨(R (R u84 Z1039 84) u92 92),Z2374,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z139,Z1518,(R Z3183 u58 58),Z139⟩,⟨Z497,(R u37 Z1873 37),Z3610,Z497⟩,⟨Z777,(R (R Z2168 u105 105) u122 122),Z3831,Z777⟩,⟨(R u85 Z1110 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z285,Z1543,Z3321,Z285⟩,⟨(R u43 (R u27 Z532 27) 43),(R u101 Z1933 101),Z3660,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u79 Z809 79),(R (R Z2325 u105 105) u125 125),(R (R Z3915 u60 60) u124 124),(R u79 Z809 79)⟩,⟨(R u56 Z1191 56),(R u57 (R u51 Z2490 51) 57),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z379,Z1606,Z3415,Z379⟩,⟨(R Z617 u92 92),(R u101 Z2000 101),Z3722,(R Z617 u92 92)⟩,⟨(R (R Z904 u17 17) u20 20),Z2348,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2770,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,(R u57 Z2925 57),(R u1 Z43 1)⟩,⟨Z475,(R Z1737 u33 33),Z3528,Z475⟩,⟨Z719,(R u57 (R u43 Z2076 43) 57),Z3782,Z719⟩,⟨(R u85 Z1066 85),(R u43 Z2387 43),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1527,(R (R Z3207 u122 122) u125 125),(R u36 Z156 36)⟩,⟨Z501,(R u101 Z1889 101),Z3617,Z501⟩,⟨Z791,(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),Z3854,Z791⟩,⟨Z1129,Z2466,Z1129,Z1129⟩⟩,⟨⟨(R Z296 u69 69),Z1547,Z3328,(R Z296 u69 69)⟩,⟨Z565,(R u101 Z1937 101),Z3666,Z565⟩,⟨(R u79 Z813 79),Z2333,(R (R Z4047 u60 60) u124 124),(R u79 Z813 79)⟩,⟨(R u84 Z1214 84),(R (R Z2565 u52 52) u58 58),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨Z404,(R (R Z1629 u28 28) u64 64),Z3436,Z404⟩,⟨(R u79 Z647 79),(R u56 (R u36 Z2017 36) 56),Z3749,(R u79 Z647 79)⟩,⟨(R u84 Z921 84),Z2356,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1331,Z2798,Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1507,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z67 65)⟩,⟨Z481,(R (R Z1761 u97 97) u100 100),Z3568,Z481⟩,⟨(R u79 Z761 79),(R (R Z2138 u44 44) u58 58),Z3789,(R u79 Z761 79)⟩,⟨(R u21 Z1078 21),(R u127 Z2416 127),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u84 Z173 84),Z1533,(R u127 Z3293 127),(R u84 Z173 84)⟩,⟨Z505,Z1905,Z3635,Z505⟩,⟨Z795,(R (R (R Z2273 u100 100) u107 107) u124 124),Z3873,Z795⟩,⟨(R u21 Z1142 21),Z2478,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z333,(R u27 Z1554 27),Z3337,Z333⟩,⟨(R (R Z589 u28 28) u44 44),Z1957,Z3708,(R (R Z589 u28 28) u44 44)⟩,⟨Z817,Z2340,(R (R Z4145 u60 60) u124 124),Z817⟩,⟨Z1222,(R (R (R u51 Z2616 51) u52 52) u59 59),Z1222,Z1222⟩⟩,⟨⟨Z429,(R Z1653 u92 92),Z3447,Z429⟩,⟨(R u79 Z660 79),(R u56 Z2025 56),Z3757,(R u79 Z660 79)⟩,⟨(R u84 Z925 84),Z2366,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2806,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R u56 Z2862 56),(R u65 Z21 65)⟩,⟨Z462,Z1712,Z3491,Z462⟩,⟨Z689,Z2046,Z3762,Z689⟩,⟨(R u84 Z968 84),Z2371,(R u84 Z968 84),(R u84 Z968 84)⟩⟩,⟨⟨(R u1 Z91 1),Z1514,(R (R Z3179 u58 58) u64 64),(R u1 Z91 1)⟩,⟨Z492,(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52),Z3578,Z492⟩,⟨(R u79 Z773 79),(R (R Z2164 u105 105) u122 122),Z3828,(R u79 Z773 79)⟩,⟨(R u85 Z1104 85),Z2435,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u84 Z184 84),Z1540,Z3317,(R u84 Z184 84)⟩,⟨(R u43 Z521 43),(R u37 Z1911 37),Z3654,(R u43 Z521 43)⟩,⟨(R u79 Z806 79),(R u37 Z2296 37),Z3878,(R u79 Z806 79)⟩,⟨(R u85 Z1171 85),Z2485,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u127 (R u79 Z1589 79) 127),Z3399,(R u79 Z346 79)⟩,⟨Z613,(R u101 Z1987 101),Z3716,Z613⟩,⟨Z883,Z2345,Z883,Z883⟩,⟨Z1288,(R u56 Z2764 56),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u1 Z38 1)⟩,⟨Z471,(R u36 Z1726 36),Z3522,Z471⟩,⟨Z703,(R (R Z2062 u100 100) u120 120),Z3776,Z703⟩,⟨(R (R u84 Z1041 84) u92 92),Z2375,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z141,Z1519,(R (R Z3184 u58 58) u64 64),Z141⟩,⟨Z498,(R u37 Z1875 37),Z3614,Z498⟩,⟨Z788,(R Z2169 u122 122),Z3832,Z788⟩,⟨(R u85 Z1111 85),(R (R Z2458 u44 44) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z287,Z1544,Z3322,Z287⟩,⟨(R u79 Z539 79),(R u101 Z1934 101),Z3661,(R u79 Z539 79)⟩,⟨(R u79 Z810 79),Z2329,(R (R Z3937 u60 60) u124 124),(R u79 Z810 79)⟩,⟨(R u56 Z1197 56),Z2541,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨Z400,Z1609,Z3432,Z400⟩,⟨Z618,Z2009,Z3724,Z618⟩,⟨(R (R Z906 u17 17) u20 20),Z2351,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2771,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1501,(R u57 Z2926 57),(R u1 Z44 1)⟩,⟨Z476,Z1755,Z3563,Z476⟩,⟨Z720,(R u57 (R u43 Z2080 43) 57),Z3783,Z720⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2406 u15 15) u63 63),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z159 36),Z1529,(R (R Z3209 u122 122) u125 125),(R u36 Z159 36)⟩,⟨Z502,(R u101 Z1891 101),Z3618,Z502⟩,⟨Z792,(R (R (R u43 (R Z2195 u35 35) 43) u44 44) u59 59),Z3861,Z792⟩,⟨(R u21 Z1130 21),Z2467,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1548,Z3331,(R Z298 u69 69)⟩,⟨Z576,(R u101 Z1938 101),Z3668,Z576⟩,⟨Z814,Z2335,(R (R Z4076 u60 60) u124 124),Z814⟩,⟨Z1216,(R (R Z2567 u52 52) u58 58),Z1216,Z1216⟩⟩,⟨⟨Z405,(R (R Z1631 u28 28) u64 64),Z3437,Z405⟩,⟨(R u79 Z648 79),(R u56 Z2019 56),Z3752,(R u79 Z648 79)⟩,⟨(R u84 Z922 84),Z2358,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2801 u117 117) u120 120),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1510,(R u57 Z3111 57),(R u65 Z68 65)⟩,⟨Z486,(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),Z3569,Z486⟩,⟨(R u79 Z765 79),(R (R Z2140 u44 44) u58 58),Z3792,(R u79 Z765 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2417 79),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u84 Z175 84),Z1536,(R u127 Z3294 127),(R u84 Z175 84)⟩,⟨Z512,(R u37 Z1906 37),Z3639,Z512⟩,⟨Z796,(R (R (R Z2274 u100 100) u107 107) u124 124),Z3874,Z796⟩,⟨(R u85 Z1156 85),Z2479,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u27 Z1558 27),Z3339,(R u79 Z334 79)⟩,⟨(R (R Z590 u28 28) u44 44),Z1958,Z3710,(R (R Z590 u28 28) u44 44)⟩,⟨Z818,Z2341,(R (R Z4165 u60 60) u124 124),Z818⟩,⟨(R u84 Z1225 84),(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1655 u92 92),Z3452,(R u65 Z443 65)⟩,⟨(R Z669 u69 69),(R u56 (R u36 Z2028 36) 56),Z3758,(R Z669 u69 69)⟩,⟨Z929,Z2367,Z929,Z929⟩,⟨(R (R Z1340 u92 92) u122 122),(R u56 (R u51 Z2812 51) 56),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1461 21),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u65 Z25 65)⟩,⟨Z465,(R u36 Z1723 36),Z3495,Z465⟩,⟨Z692,Z2052,Z3763,Z692⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2372,(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z102 1),Z1515,(R (R Z3180 u58 58) u64 64),(R u1 Z102 1)⟩,⟨Z495,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),Z3579,Z495⟩,⟨(R u79 Z774 79),(R (R Z2166 u105 105) u122 122),Z3829,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),Z2439,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z247,Z1541,Z3318,Z247⟩,⟨(R u43 (R u27 Z522 27) 43),(R u37 Z1915 37),Z3656,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u79 Z807 79),(R u101 Z2311 101),Z3879,(R u79 Z807 79)⟩,⟨Z1180,Z2486,Z1180,Z1180⟩⟩,⟨⟨Z370,(R u127 (R u79 Z1595 79) 127),Z3408,Z370⟩,⟨(R Z614 u92 92),(R u101 Z1988 101),Z3718,(R Z614 u92 92)⟩,⟨Z901,Z2346,Z901,Z901⟩,⟨Z1296,(R u56 Z2767 56),Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1487 85),(R u57 Z2923 57),(R u1 Z39 1)⟩,⟨Z472,(R u36 Z1727 36),Z3524,Z472⟩,⟨Z705,(R (R Z2063 u100 100) u120 120),Z3778,Z705⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2382,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z148 36),Z1520,(R (R Z3205 u122 122) u125 125),(R u36 Z148 36)⟩,⟨Z499,(R u37 Z1879 37),Z3615,Z499⟩,⟨Z789,(R (R (R u43 (R Z2191 u35 35) 43) u44 44) u59 59),Z3833,Z789⟩,⟨(R u85 Z1112 85),(R (R Z2460 u44 44) u64 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z288,Z1545,Z3325,Z288⟩,⟨(R u79 Z543 79),(R u101 Z1935 101),Z3663,(R u79 Z543 79)⟩,⟨(R u79 Z811 79),Z2330,Z3952,(R u79 Z811 79)⟩,⟨(R u56 Z1202 56),(R (R Z2562 u52 52) u58 58),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z401,Z1614,Z3433,Z401⟩,⟨(R (R Z644 u5 5) u15 15),Z2011,Z3742,(R (R Z644 u5 5) u15 15)⟩,⟨(R (R Z907 u17 17) u20 20),Z2353,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1313 u58 58),Z2796,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1503,(R u57 Z2927 57),(R u1 Z45 1)⟩,⟨Z478,Z1756,Z3564,Z478⟩,⟨Z721,Z2117,Z3784,Z721⟩,⟨Z1076,(R u127 Z2411 127),Z1076,Z1076⟩⟩,⟨⟨(R Z162 u20 20),Z1530,(R u127 (R u123 Z3244 123) 127),(R Z162 u20 20)⟩,⟨Z503,(R u101 Z1895 101),Z3619,Z503⟩,⟨Z793,Z2262,Z3866,Z793⟩,⟨(R u21 Z1133 21),Z2473,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z300,Z1551,Z3333,Z300⟩,⟨(R Z587 u44 44),(R u101 Z1939 101),Z3670,(R Z587 u44 44)⟩,⟨Z815,Z2336,(R (R Z4121 u60 60) u124 124),Z815⟩,⟨(R u84 Z1219 84),(R (R Z2592 u113 113) u122 122),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z406,(R (R Z1632 u28 28) u64 64),Z3439,Z406⟩,⟨(R u79 Z656 79),(R u36 Z2022 36),Z3755,(R u79 Z656 79)⟩,⟨(R u84 Z923 84),Z2361,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2802 u117 117) u120 120),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1511,(R u57 Z3112 57),(R u65 Z69 65)⟩,⟨Z488,(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),Z3570,Z488⟩,⟨(R u79 Z767 79),(R (R Z2141 u44 44) u58 58),Z3823,(R u79 Z767 79)⟩,⟨(R u21 Z1081 21),(R u127 (R u79 Z2418 79) 127),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨Z178,Z1537,(R u127 Z3300 127),Z178⟩,⟨(R u27 Z515 27),(R u37 Z1907 37),Z3641,(R u27 Z515 27)⟩,⟨Z797,(R u37 Z2278 37),Z3875,Z797⟩,⟨(R u85 Z1157 85),Z2482,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1577 u15 15) u63 63),Z3341,(R u79 Z335 79)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1960 37),Z3712,(R (R Z591 u28 28) u44 44)⟩,⟨Z819,Z2342,Z819,Z819⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R u51 (R Z2619 u35 35) 51) u52 52) u59 59),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1656,Z3456,(R (R Z455 u89 89) u105 105)⟩,⟨Z671,(R u36 Z2029 36),Z3759,Z671⟩,⟨Z936,Z2368,Z936,Z936⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u56 (R u51 Z2813 51) 56),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

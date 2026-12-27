import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 8707854109071898083468) (lf 68727060930661)) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 121510330785941) (lf 1007715)) (node (node (lf 99516339626131) (lf 15771877406) (lf 99516339626131) (lf 99516339626131)) (lf 16845873339) (lf 123709890863261) (lf 9445872510601273245884)) (node (node (lf 86441664234464075638292494) (lf 15302418532) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 11953868503918561476612) (lf 123709890896033) (lf 3375389))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (lf 8560081976655523119240) (lf 16040714439) (lf 139104127590605)) (node (node (lf 9961593105863934074886) (lf 125353990062096) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 14899929298) (lf 1728691)) (node (node (lf 47830433718291) (lf 16912449571) (lf 47830433718291) (lf 47830433718291)) (lf 68723570810925) (lf 53332690001999) (lf 1153061708313116862)) (node (node (lf 53328528793629) (lf 15772319828) (lf 53328528793629) (lf 53328528793629)) (lf 12027664488512300269574) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 123709085573265) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 10201423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834773) (lf 14967070875) (lf 140754200461544)) (node (node (lf 10738671752) (lf 12080119860) (lf 10738671752) (lf 10738671752)) (lf 35738356146207) (lf 123710025195735) (lf 1157563659344281824)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (lf 127557309087880) (lf 1612349146718289990) (lf 3211583))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (lf 15906218125) (lf 5704933395) (lf 132507192107217)) (node (node (lf 29139004465171) (lf 10469859356) (lf 29139004465171) (lf 29139004465171)) (lf 1556646) (lf 68725718556749) (lf 2072701)) (node (node (lf 51129237069845) (lf 14362001472) (lf 51129237069845) (lf 51129237069845)) (lf 4362592305) (lf 8265145767599913156766) (lf 3178761)) (node (node (lf 55528894341157) (lf 17046683755) (lf 55528894341157) (lf 55528894341157)) (lf 5436448837) (lf 136904835899561) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (lf 96218610196615) (lf 7449747535) (lf 68727060930605)) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 1098999269653364884) (lf 811059)) (node (node (lf 99516339658901) (lf 139648580960286) (lf 99516339658901) (lf 99516339658901)) (lf 1548349) (lf 139103053717661) (lf 1720444884832075870)) (node (node (lf 105014166282395) (lf 16107044931) (lf 105014166282395) (lf 105014166282395)) (lf 13758931077) (lf 1013431976714698912) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 16040714383) (lf 9298240007368015970476)) (node (node (lf 927837190414786694) (lf 85772107743256) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 1794139) (lf 16712114389)) (node (node (lf 47830836371463) (lf 1376323) (lf 47830836371463) (lf 47830836371463)) (lf 103916399665309) (lf 53332689936415) (lf 141304359002337)) (node (node (lf 53328528793617) (lf 139652204838996) (lf 53328528793617) (lf 53328528793617)) (lf 963883583311200390) (lf 130307497681061) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 14027432081) (lf 1144045712696787118)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 3557072917) (lf 53332555817045) (lf 2056315)) (node (node (lf 32437673631771) (lf 117659824472116) (lf 32437673631771) (lf 32437673631771)) (lf 11732417495893935505438) (lf 140202833862871) (lf 3227907)) (node (node (lf 88521223381137) (lf 15301697636) (lf 88521223381137) (lf 88521223381137)) (lf 12175328519692063703106) (lf 1612349146718060582) (lf 3375425))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 14698586323) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 8120606745) (lf 105181121531399715726917660) (lf 1711436586065690684)) (node (node (lf 85837127663781805736230924) (lf 1925184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1597507) (lf 53332690051153) (lf 3178773)) (node (node (lf 10773348923200854310916) (lf 139654083887216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6241755205) (lf 16175145129) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 5302181903) (lf 110016824881924623630434348)) (node (node (lf 95118293049477) (lf 86871082516496) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 52232641470535) (lf 2007267)) (node (node (lf 117110136316053) (lf 1597475) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860085) (lf 9298167940976811344028) (lf 141304358985919)) (node (node (lf 999887088878043278) (lf 16912449603) (lf 999887088878043278) (lf 999887088878043278)) (lf 125908377247941) (lf 1153045214430625952) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 62128917192781) (lf 7584211023)) (node (node (lf 26939175854089) (lf 98966247473176) (lf 26939175854089) (lf 26939175854089)) (lf 1482931) (lf 6376087579) (lf 16980549813)) (node (node (lf 18143619768341) (lf 15033761888) (lf 18143619768341) (lf 18143619768341)) (lf 139100905971885) (lf 69825364451359) (lf 141304224751857)) (node (node (lf 35736342732817) (lf 15772336214) (lf 35736342732817) (lf 35736342732817)) (lf 15637995657) (lf 9003074085041039229092) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 16175079633) (lf 62129722695761)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (lf 1098981675319574692) (lf 51133398294557) (lf 8523833435)) (node (node (lf 102815008792731) (lf 15772057652) (lf 102815008792731) (lf 102815008792731)) (lf 12819226783) (lf 140202833862815) (lf 3326211)) (node (node (lf 725166411895472272) (lf 138553766936676) (lf 725166411895472272) (lf 725166411895472272)) (lf 1925325) (lf 8121032805) (lf 3506497))) (node (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (lf 7449600047) (lf 14698569875) (lf 141303419314353)) (node (node (lf 29139004465157) (lf 10603724830) (lf 29139004465157) (lf 29139004465157)) (lf 4228358203) (lf 123709890977949) (lf 141304224653501)) (node (node (lf 121506840682645) (lf 17046683712) (lf 121506840682645) (lf 121506840682645)) (lf 811075) (lf 12986944728738600452128) (lf 3277079)) (node (lf 99517145063557) (lf 14027432133) (lf 909419) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 14966989007) (lf 132507057823917)) (node (node (lf 17043571204103) (lf 9664225296) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 1540278906820018198) (lf 2056403)) (node (node (lf 117110136283269) (lf 15301640227) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 1826911) (lf 140204578693311)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 59930162520133) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 15101206735) (lf 8523735119)) (node (node (lf 114909770817679) (lf 116558433779736) (lf 114909770817679) (lf 114909770817679)) (lf 1466515) (lf 16846135515) (lf 9298276040562678857908)) (node (node (lf 87971199090824) (lf 16107503728) (lf 87971199090824) (lf 87971199090824)) (lf 1135011022429847708) (lf 69825364353055) (lf 1157564759124410608)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 127557309087940) (lf 9003074085041038983332) (lf 3522869))) (node (node (node (lf 13745036271623) (lf 3506547) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 8855446076609906966672) (lf 13577312605488510992432)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 12819259559) (lf 53332555767837) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 140202699579599) (lf 3514795)) (node (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 1794243) (lf 136905372803301) (lf 3227973))) (node (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 1531274456545771540) (lf 8892402629997261095088)) (node (node (lf 83417800140907063963435012) (lf 117658348077086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8254873627) (lf 123709890928845) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 141302345490641) (lf 3244315)) (node (lf 125906229502117) (lf 15906480325) (lf 1958123) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (lf 1368103) (lf 1695823) (lf 62129722662989)) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 121510330671253) (lf 1007699)) (node (node (lf 117108525670547) (lf 131951999451166) (lf 117108525670547) (lf 117108525670547)) (lf 12819325083) (lf 139103322218653) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 1925187) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11953940561512599404548) (lf 141302345474209) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 13893165199) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 15771762704) (lf 87420906365063) (lf 87420906365063)) (lf 797232803100295312) (lf 14430126278) (lf 1126034062429536434)) (node (node (lf 47830836387863) (lf 17046683683) (lf 47830836387863) (lf 47830836387863)) (lf 68723570810909) (lf 69825498701911) (lf 1148555359906676926)) (node (node (lf 35736342749209) (lf 131955623329876) (lf 35736342749209) (lf 35736342749209)) (lf 14430101703) (lf 13134568226422340206628) (lf 3195179))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (lf 3288703013) (lf 132505178595473) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 15771828248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140480991253) (lf 14698569883) (lf 17181909236)) (node (node (lf 87971199090824) (lf 12080144436) (lf 87971199090824) (lf 87971199090824)) (lf 69823350956079) (lf 140202833862875) (lf 3162371)) (node (node (lf 88521357598865) (lf 136354475212896) (lf 88521357598865) (lf 88521357598865)) (lf 127557309071496) (lf 1612349146718289958) (lf 3277119))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 6107619411) (lf 141303419363561)) (node (node (lf 46731190509587) (lf 15771861020) (lf 46731190509587) (lf 46731190509587)) (lf 12752142502) (lf 51132995575837) (lf 68727732019293)) (node (node (lf 33537319477269) (lf 15033172032) (lf 33537319477269) (lf 33537319477269)) (lf 4362592289) (lf 9371954918371161129118) (lf 3326221)) (node (node (lf 55528357404677) (lf 17047576702) (lf 55528357404677) (lf 55528357404677)) (lf 6241787981) (lf 15638241449) (lf 3227975)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766215) (lf 5436465167) (lf 68726792429645)) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 1098995421161226388) (lf 679987)) (node (node (lf 117108525703317) (lf 1376291) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026805) (lf 139103053652125) (lf 1720444884832075838)) (node (node (lf 122608365609119) (lf 16107724912) (lf 122608365609119) (lf 122608365609119)) (lf 15369674949) (lf 1153045214564941984) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 927837191354318991) (lf 86871619387416) (lf 927837191354318991) (lf 927837191354318991)) (lf 3557187603) (lf 6376104027) (lf 16712114357)) (node (node (lf 10256524826167014998022) (lf 1597608) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 139100906021045) (lf 69825498701855) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 15637995717) (lf 130307766132901) (lf 3309873))) (node (node (node (lf 79187223900077411688054791) (lf 3375473) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3020201997) (lf 132506252353741) (lf 1974385)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 68725987057755) (lf 8523849851)) (node (node (lf 50029859676187) (lf 123157382692916) (lf 50029859676187) (lf 50029859676187)) (lf 12819325087) (lf 123710025162911) (lf 3252619)) (node (node (lf 123705863938201) (lf 15772450916) (lf 123705863938201) (lf 123705863938201)) (lf 1695949) (lf 1612349146315407398) (lf 3408193))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 14295916691) (lf 141303419347121)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 8120705049) (lf 105181121517887267174711324) (lf 1711436586065559612)) (node (node (lf 88521223397525) (lf 16107044928) (lf 88521223397525) (lf 88521223397525)) (lf 565315) (lf 1585320401457348688) (lf 3293461)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 7315497029) (lf 16712016041) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 7449862223) (lf 110016824868412175078228012)) (node (node (lf 112710479093893) (lf 11275468816) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446929) (lf 52232641372183) (lf 2007251)) (node (node (lf 99516339626117) (lf 14227767331) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860061) (lf 9298167940976811278492) (lf 141304358887647)) (node (node (lf 999903581619609754) (lf 16913031292) (lf 999903581619609754) (lf 999903581619609754)) (lf 117111747289221) (lf 827491) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 62128917192721) (lf 7584210991)) (node (node (lf 44531361882121) (lf 10201071640) (lf 44531361882121) (lf 44531361882121)) (lf 12550840499) (lf 104576584825608357357961242) (lf 16443547861)) (node (node (lf 1677910037) (lf 15302197348) (lf 1677910037) (lf 1677910037)) (lf 139100905971869) (lf 69825364418639) (lf 141304224751841)) (node (node (lf 53328528777233) (lf 131955757547606) (lf 53328528777233) (lf 53328528777233)) (lf 14027366537) (lf 8707908163813707907236) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 15101206673) (lf 62129722695729)) (node (node (lf 82814444134824463330082835) (lf 10469507100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098981675319574676) (lf 68725718605853) (lf 8523833403)) (node (node (lf 120407194837147) (lf 131953475846196) (lf 120407194837147) (lf 120407194837147)) (lf 17114325167) (lf 140202699612375) (lf 3350935)) (node (node (lf 1008894837821505688) (lf 139653278580836) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1695939) (lf 8121098345) (lf 3522881))) (node (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (lf 7449468943) (lf 1744981) (lf 141303419117745)) (node (node (lf 46731190509573) (lf 10603749406) (lf 46731190509573) (lf 46731190509573)) (lf 4094124083) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 8117288054694580748428) (lf 14227767363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 1585320401457250336) (lf 3326231)) (node (lf 125906229469349) (lf 14832771277) (lf 876643) (lf 3211601)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 128104447402121) (lf 16040730831) (lf 139104396091597)) (node (node (lf 25840603766799) (lf 13087408144) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 1540282755446259734) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 1925155) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738221912093) (lf 53332690034775) (lf 1153061709118554334)) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (lf 5839118407) (lf 55531981545509) (lf 3260711))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 16174948559) (lf 8523735087)) (node (node (lf 114910844690577) (lf 117657945423896) (lf 114910844690577) (lf 114910844690577)) (lf 12550824083) (lf 14832853147) (lf 2039929)) (node (node (lf 87971199090824) (lf 16644374648) (lf 87971199090824) (lf 87971199090824)) (lf 1564735) (lf 105784551419033653416149022) (lf 1157564759124410592)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 114362498449544) (lf 7449944135) (lf 3326265))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906218149) (lf 1728595) (lf 13577312605488242360368)) (node (node (lf 945853788618653843) (lf 117658213859356) (lf 945853788618653843) (lf 945853788618653843)) (lf 12752142502) (lf 68725987057741) (lf 16980598971)) (node (node (lf 981886983952629915) (lf 548928) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362592317) (lf 122609976598687) (lf 3547567)) (node (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 1925339) (lf 16175145189) (lf 3293509))) (node (node (node (lf 11342651529) (lf 3506557) (lf 11342651529) (lf 11342651529)) (lf 12819226791) (lf 1531270608053633044) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 9445872513900345000124)) (node (node (lf 34636831121431) (lf 15033172035) (lf 34636831121431) (lf 34636831121431)) (lf 1613893) (lf 123710025113761) (lf 3277083)) (node (lf 125906229436549) (lf 13758931085) (lf 1925347) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (lf 1324083581831888902) (lf 5436465223) (lf 62129722662957)) (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 16040452239) (lf 1098999269653364932) (lf 1007667)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 139103053717709) (lf 69827243663423)) (node (node (lf 86441664369572614550798350) (lf 1597547) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 14295867589) (lf 141302345375905) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 16040845519) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 131951059927056) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328744) (lf 14899929286) (lf 16980582645)) (node (node (lf 47830433718279) (lf 12080971828) (lf 47830433718279) (lf 47830433718279)) (lf 68723570745373) (lf 53332690001951) (lf 141304359002361)) (node (node (lf 53328528793625) (lf 136353669906516) (lf 53328528793625) (lf 53328528793625)) (lf 13893165191) (lf 13134550210374361710628) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 15101206733) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 131951596797976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074917) (lf 9224371956933029675162) (lf 16712106216)) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 123710025195679) (lf 3187075)) (node (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 745551) (lf 13208364209916231598118) (lf 3309887))) (node (node (node (lf 10268778631) (lf 3473785) (lf 10268778631) (lf 10268778631)) (lf 3288719399) (lf 5839151123) (lf 132507192074449)) (node (node (lf 46732801122323) (lf 131951865233436) (lf 46732801122323) (lf 46732801122323)) (lf 4362510361) (lf 68725718556701) (lf 68726792364093)) (node (node (lf 51129505521685) (lf 15301640256) (lf 51129505521685) (lf 51129505521685)) (lf 4362575921) (lf 9371950412022486253726) (lf 3244303)) (node (node (lf 55528894275589) (lf 136355548954736) (lf 55528894275589) (lf 55528894275589)) (lf 7315529805) (lf 16712081641) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 6375989319) (lf 68726792429613)) (node (node (lf 112710479126669) (lf 83572547584016) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 1098999269653250196) (lf 1666398938913718322)) (node (node (lf 99516071190661) (lf 12080021539) (lf 99516071190661) (lf 99516071190661)) (lf 35738222026781) (lf 9298167940976811344076) (lf 1720444884831944766)) (node (node (lf 122608365592731) (lf 16643981379) (lf 122608365592731) (lf 122608365592731)) (lf 14295801989) (lf 9445746397716005126304) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 876591) (lf 62128917192783) (lf 1957999)) (node (node (lf 927837191354310790) (lf 10200834072) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959840787) (lf 6376087635) (lf 16980549861)) (node (node (lf 10256777027746147745798) (lf 14228455508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100906021021) (lf 69825364451415) (lf 141304358969569)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 13356277897) (lf 130307497435301) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 1812111379) (lf 86871887822876) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 53332555816989) (lf 8389615707)) (node (node (lf 10404369013426366930962) (lf 125356405981236) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325179) (lf 140202833862863) (lf 3260675)) (node (node (lf 123705863938193) (lf 131956697071716) (lf 123705863938193) (lf 123705863938193)) (lf 1679555) (lf 1908841) (lf 3440961))) (node (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 14698602707) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 11275583518) (lf 46730922074117) (lf 46730922074117)) (lf 171531867422744) (lf 123709890978005) (lf 1711436585126035516)) (node (node (lf 88521223348365) (lf 16643981376) (lf 88521223348365) (lf 88521223348365)) (lf 581699) (lf 12986944728738600452128) (lf 3211543)) (node (node (lf 95119098552453) (lf 139654620758136) (lf 95119098552453) (lf 95119098552453)) (lf 7315628109) (lf 1925227) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 7449731087) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (lf 11216124826914795126800) (lf 1540282755446358086) (lf 2007219)) (node (node (lf 117108525670533) (lf 14362001443) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977645) (lf 9298154428528259072156) (lf 141304358887615)) (node (node (lf 999903581619609742) (lf 17046683715) (lf 999903581619609742) (lf 999903581619609742)) (lf 125908377182341) (lf 128658163130562) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 12396644407632502292496) (lf 69826572574799)) (node (node (lf 44533509398541) (lf 10201096216) (lf 44533509398541) (lf 44533509398541)) (lf 12148170899) (lf 14967087323) (lf 16443547829)) (node (node (lf 10330320810210796666888) (lf 1376363) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100905906333) (lf 52232641437727) (lf 141304224686305)) (node (node (lf 53330676293661) (lf 136353804124246) (lf 53330676293661) (lf 53330676293661)) (lf 15637979273) (lf 9003056068993060733092) (lf 3424565))) (node (node (node (lf 891803995215036551) (lf 3359091) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906250925) (lf 16174948497) (lf 62129722499121)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 1098977826827436180) (lf 53332555767885) (lf 114248139091603012690067514)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (lf 17114325151) (lf 122610245099679) (lf 3416479)) (node (node (lf 1008894837821505680) (lf 16107044971) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1794255) (lf 66528037642341) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 51132995510293) (lf 9445818464107210014928)) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (lf 4228341811) (lf 121510733455517) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 14228676692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630403) (lf 1585320401323032608) (lf 3408153)) (node (lf 125905424130181) (lf 15906513101) (lf 1007723) (lf 3293521)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 14027448463) (lf 139104396091565)) (node (node (lf 43432789811215) (lf 116557896908816) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 122609976631495) (lf 1859795)) (node (node (lf 7822122132367603810436) (lf 16107044899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311917) (lf 69825498701915) (lf 1153061709118554302)) (node (node (lf 18144022470673) (lf 125358553464916) (lf 18144022470673) (lf 18144022470673)) (lf 47834057990151) (lf 59930430971973) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1006706695) (lf 1006706695)) (lf 1925307) (lf 14027448465) (lf 69826438094895)) (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 14967070931) (lf 25233924200)) (node (node (lf 10738671764) (lf 16912810108) (lf 10738671764) (lf 10738671764)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 1157564759124345056)) (node (node (lf 88521357631641) (lf 15033262176) (lf 88521357631641) (lf 88521357631641)) (lf 1044949476048404616) (lf 7449944103) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 5839167571) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 1556658) (lf 53332555702301) (lf 17114816731)) (node (node (lf 981886983818403986) (lf 1597504) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356260913) (lf 140202699579551) (lf 3383707)) (node (node (lf 811043) (lf 16912449643) (lf 811043) (lf 811043)) (lf 1053962173398220994) (lf 132506789388457) (lf 3342661))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 99516071190675) (lf 125354929586206) (lf 99516071190675) (lf 99516071190675)) (lf 12819341499) (lf 123709890928797) (lf 9445872513899808129212)) (node (node (lf 52228882915351) (lf 15033983072) (lf 52228882915351) (lf 52228882915351)) (lf 55531042086981) (lf 141302345490593) (lf 3293467)) (node (lf 810742502202318980) (lf 15906611405) (lf 2056427) (lf 3473749))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (lf 11745435815) (lf 6376005711) (lf 68727060930637)) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 990909030104334484) (lf 811091)) (node (node (lf 86321931657349) (lf 138549069316126) (lf 86321931657349) (lf 86321931657349)) (lf 9224227824150620029082) (lf 121510330736797) (lf 69826438225983)) (node (node (lf 86441664369572614550765582) (lf 1925315) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 15369609413) (lf 1153045214564942032) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 14966972559) (lf 8855504637150434525356)) (node (node (lf 113810124955783) (lf 136349106503696) (lf 113810124955783) (lf 113810124955783)) (lf 1080961229026328720) (lf 122060220809414) (lf 16712114405)) (node (node (lf 47830836371475) (lf 1376320) (lf 47830836371475) (lf 47830836371475)) (lf 95507501207548606221221916) (lf 69825498701903) (lf 141304359002353)) (node (node (lf 35736342749201) (lf 138552693194836) (lf 35736342749201) (lf 35736342749201)) (lf 14430036103) (lf 128108474425509) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 16174948557) (lf 1080995317913600174)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074901) (lf 1810525) (lf 17181909224)) (node (node (lf 17044376608787) (lf 116560312827956) (lf 17044376608787) (lf 17044376608787)) (lf 69823216705567) (lf 123710025162959) (lf 3195139)) (node (node (lf 123705863954577) (lf 139653010145376) (lf 123705863954577) (lf 123705863954577)) (lf 745539) (lf 1612345847780524070) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3506553) (lf 11342520455) (lf 11342520455)) (lf 4228259887) (lf 14430150867) (lf 141303419347177)) (node (node (lf 15944596496389) (lf 136349911810076) (lf 15944596496389) (lf 15944596496389)) (lf 8120705077) (lf 68725718491165) (lf 1711436586065690716)) (node (node (lf 85837127663781805736280084) (lf 876608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11806208975238779502624) (lf 1843297) (lf 3522835)) (node (node (lf 10773132750418740527108) (lf 138554572243056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5436448781) (lf 136905372803241) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (lf 95668787273862) (lf 7449731143) (lf 110016382146554406048989228)) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 1761367) (lf 2056437)) (node (node (lf 117108257235077) (lf 524323) (lf 117108257235077) (lf 117108257235077)) (lf 68723839311931) (lf 8265136760400524181660) (lf 1720444884026638398)) (node (node (lf 122608365592719) (lf 16644595832) (lf 122608365592719) (lf 122608365592719)) (lf 15369543813) (lf 1153045214564843680) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (lf 876603) (lf 62127843434513) (lf 8523751535)) (node (node (lf 1187857) (lf 11275534360) (lf 1187857) (lf 1187857)) (lf 11289668610479358230546) (lf 8255168603) (lf 16980549845)) (node (node (lf 1253401) (lf 14362673238) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 52232909938719) (lf 141304358904033)) (node (node (lf 53328528777241) (lf 14362173526) (lf 53328528777241) (lf 53328528777241)) (lf 14027382921) (lf 9003074085041039229124) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 132505178579089) (lf 62129856716849)) (node (node (lf 3422724115) (lf 11275567132) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 68725718605909) (lf 8389615675)) (node (node (lf 87421711769747) (lf 12080472116) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866527) (lf 123710025097375) (lf 3293443)) (node (node (lf 123705863905425) (lf 136354743648356) (lf 123705863905425) (lf 123705863905425)) (lf 1794253) (lf 7584161893) (lf 3473729))) (node (node (node (lf 92919001325701) (lf 3309947) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 14430134419) (lf 141303419314385)) (node (node (lf 46732801155093) (lf 98966650126366) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 139103322218715) (lf 141304224768221)) (node (node (lf 103914654638229) (lf 16912449600) (lf 103914654638229) (lf 103914654638229)) (lf 680003) (lf 1585320401457348640) (lf 3227927)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 7315496973) (lf 893035) (lf 3342667)))) (node (node (node (node (lf 106662426886276) (lf 3318163) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 14027448519) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 9664200720) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 1540282755446358038) (lf 2056419)) (node (node (lf 117110136348821) (lf 15033172003) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977629) (lf 9298167940976408625308) (lf 141304358756543)) (node (node (lf 999903581552459918) (lf 17047249022) (lf 999903581552459918) (lf 999903581552459918)) (lf 8412670172895966150788) (lf 1876069) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 12396716465226540220432) (lf 69826572574767)) (node (node (lf 97317584773263) (lf 13087473688) (lf 97317584773263) (lf 97317584773263)) (lf 1532083) (lf 14832853203) (lf 16443416757)) (node (node (lf 88520954912905) (lf 1925288) (lf 88520954912905) (lf 88520954912905)) (lf 851282596235411612) (lf 69825364418591) (lf 141303956250849)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 15638077577) (lf 9003074083391570215076) (lf 3506485))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 132506252353681) (lf 13577312605488510992464)) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (lf 1098981675319459988) (lf 68725987057749) (lf 17114833147)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 140200551768223) (lf 140202699612319) (lf 3449251)) (node (node (lf 303139) (lf 16108052592) (lf 303139) (lf 303139)) (lf 1925327) (lf 1621361844068098148) (lf 3178821))) (node (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 1531274456545771588) (lf 9445818464107210014896)) (node (node (lf 46732801122309) (lf 116558836432926) (lf 46732801122309) (lf 46732801122309)) (lf 8254906427) (lf 139103053766813) (lf 9445872513900345131228)) (node (node (lf 8117414157133615890572) (lf 14362001475) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1728707) (lf 123710025212065) (lf 3522841)) (node (lf 99517413499013) (lf 14832738501) (lf 1941739) (lf 3375445)))) (node (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (lf 1044931881915957412) (lf 14966972615) (lf 132507057627309)) (node (node (lf 43432789794823) (lf 123154966773776) (lf 43432789794823) (lf 43432789794823)) (lf 132503030833321) (lf 122060220809414) (lf 1859763)) (node (node (lf 7822230220957683957892) (lf 16643981347) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311901) (lf 53332690034719) (lf 1153061709118423230)) (node (node (lf 35736342749213) (lf 14227955796) (lf 35736342749213) (lf 35736342749213)) (lf 5839052807) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (lf 128655344124076) (lf 132506252353743) (lf 110621361578709332567638062)) (node (node (lf 7674566190327676371080) (lf 125354526933016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187621) (lf 16846151899) (lf 140754200461544)) (node (node (lf 10268868744) (lf 17047027838) (lf 10268868744) (lf 10268868744)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 1157564758855909600)) (node (node (lf 88521357631633) (lf 15772418144) (lf 88521357631633) (lf 88521357631633)) (lf 127556637982856) (lf 7449894983) (lf 3178813))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 6107603027) (lf 132507192107241)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 1458342) (lf 68725987057693) (lf 17114816699)) (node (node (lf 1286173) (lf 14227767360) (lf 1286173) (lf 1286173)) (lf 35738356260897) (lf 140202699514015) (lf 3522823)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 16712016101) (lf 3162439))) (node (node (node (lf 15944059559941) (lf 3359103) (lf 15944059559941) (lf 15944059559941)) (lf 16040452263) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 117108257235091) (lf 10604077086) (lf 117108257235091) (lf 117108257235091)) (lf 12685107355) (lf 139103322218701) (lf 9335178535360133824700)) (node (node (lf 52231030431771) (lf 15301640259) (lf 52231030431771) (lf 52231030431771)) (lf 55531042021381) (lf 141302345474257) (lf 3326235)) (node (lf 1026915284316102788) (lf 15906480269) (lf 1941613) (lf 3490133))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125236ac5f50da9 0xb5a4f8c39b0a42 0xcbc167c2cf0d2a 0xb720fbc11303ee) (w 0x7c416742d78562 0x1b2c38649f38226 0x27de22e849693eb 0x27e6373868308ed)) (q (w 0x20a24fdc6830e19 0x27fe42689fd90ea 0x1bf6380868f0df9 0x200a380c559093d) (w 0x21d44394a019102 0x1b9c502c81b1407 0x182c26d8a078ade 0x282e13f82e29413))) (q (q (w 0x8fc506c3530e3a 0x283e37e832d066a 0x16ce2d986910b71 0x1c2a2dcc2850151) (w 0x1a6438d4a118c5e 0x5ac06a81589427 0x1234349848682d7 0x1bdc34c8488890f)) (q (w 0x1b5c37b448d8d5e 0x11e250bc6af142b 0x220443f4a1988ba 0x1c3450ec8711437) (w 0x14dc510c6eb143f 0xe8c2524a238d96 0x122a513c547144b 0x2132514c119071a)))) (q (q (q (w 0x195c3738a2b9406 0xae415b815c945b 0x1e6e422879a945f 0x285635287251429) (w 0x28c635586b113d5 0x28ce4b7873312c5 0x170251ac1c50281 0x21d43c14a378b26)) (q (w 0x21fc440885c8f07 0x28ee08884889473 0x200c51ec8810fed 0x1d7442a868c947f) (w 0x1f2a520c7f710ab 0x1c944b74a4390ea 0x21b43f34a4592e2 0x292636b86fa948f))) (q (q (w 0x21fc525c8811031 0x11ea527c573149b 0x1174528c495147e 0x295635486be94a7) (w 0x241252bc72d0d8d 0xcc437d4a59838a 0x15c252dc7290dae 0x128252ec7551036)) (q (w 0x25642338a5f8aba 0x29864a488ef128e 0x1f443ac88210ae5 0x258c0e288f094c7) (w 0x1a1c24a4a658282 0x2916522896c94cf 0x1b0a534c35505c1 0x17ac3634a6b8e56))))) (q (q (q (q (w 0x29be1aa82dc94db 0x206c538c8750ff1 0x25b42f0896494e7 0x178c4b24a75924e) (w 0x178c2d74a77924e 0x29ee53788ca94f3 0x292c4014a7d9156 0x1d5440d85749497)) (q (w 0x292c24a4a7f8ff2 0x208641188209503 0x25c2531ca6306cd 0x29743fc4a8394de) (w 0x2a16365870894bb 0x1b0a543c87b0dd5 0x218c3fd4a898d4a 0x11f43c2c7851517))) (q (q (w 0x152c2504a8d82d2 0x2a463418708951f 0x1c32549c5cd0781 0x297423f4a95949e) (w 0x2a5e1c2848494bb 0x1be254cc6cb0e15 0xe9c2524a9b8dae 0x28ea54fc55d153b)) (q (w 0x272c11f4a3b8d6e 0x2a72550c1eb03e6 0x22043e44aa38a92 0x2a9e3948a48954b) (w 0xf02554c5d11375 0x234a555c93908a2 0x23c4556c141037a 0x2ac64408870955f)))) (q (q (q (w 0x1b1a559c76d0255 0x44446c4ab58bca 0xe142434ab791a2 0x2aee0de81909573) (w 0x164255ec3ff0dfd 0x17fc37f4abf88a2 0x4444924ac1898e 0x22044254ac3925a)) (q (w 0x255a563c833158b 0x1b12564c6ab0d4a 0x4444d24acb8bd6 0x185437e4acd92aa) (w 0x2b46088813e959f 0x26923c3c7590f0d 0x251a569c6a50d5e 0x4444d44ad58d5e))) (q (q (w 0x1ac456a4ad792b2 0x2b664ff865c95ab 0x2b6e4a981111345 0xf243d388170fd9) (w 0x1a944aa4add8462 0x82c16f4adf8d62 0x2b8e15a82d295c3 0xe9c00b4ae5820a)) (q (w 0x2ba60f582ce95cf 0x1ea2575c33b05b9 0x128a3d4c2310ea6 0xe9c576c6c50d26) (w 0x2bc6233848895df 0xb82579c0530445 0xae416e4af58416 0x2be6105805495ef)))))) (q (q (q (q (q (w 0x2bee19986b10df5 0x4ea57ec6db047d 0x216c3b74aff837a 0x42408589468edf) (w 0x18bc3874ab7956e 0x2c0e34a82de9603 0x2c1628486af0911 0xf02583c2b105a5)) (q (w 0x1dca584c3bf07e2 0x94411f47738ea6 0x1ece43a87b29617 0x1bf24c7c98f002d) (w 0x2c3e2858b0d8c36 0x2c4641688530ff9 0x128a589c5a508f6 0x175445f4b15874e))) (q (q (w 0xccc1694b17918a 0x2c6e10382e09633 0x21fa58ec34d047d 0x208c3ff4aa5954a) (w 0x2b9e1ba8ae6963f 0x258a590c6a10945 0x15f437d4b238396 0x72c0de88fa964b)) (q (w 0x2ca64318860964f 0x4ea595ca7110bd 0x152c2524b2d8396 0x2cc64408832965f) (w 0xb7a599c6d10e19 0x1b642624b358d42 0x2ce627f8586966f 0x21fa3d3c7a70461)))) (q (q (q (w 0x2cee3858ac5958a 0x19d259ec4210c91 0x9441534b3f87f2 0xb84112822306a6) (w 0x2d0e34a86f69683 0x2cac35e4a0f941e 0x1c3a5a3c47b168b 0xa7c1134b498b76)) (q (w 0x2d3614f867e9697 0x1a3c38f4b4f8c3a 0x23d647a801696a3 0x17a4113825b0ced) (w 0xac43588b1896a7 0x2d5643188769633 0x1baa5abc6010dd9 0x1aa43624b5989be))) (q (q (w 0x141e2838ab896b7 0x1ba25aec0770275 0x290c4394b5f943a 0x2d8e06e813e96c3) (w 0x16d25b2c1070285 0x6ac4554b678716 0x2dae431880696d3 0x2dbe24a8b6d910a)) (q (w 0x1d225b8c6d70e35 0x2c3d28b7390b6 0x16d412d862896eb 0x96c1134b778b5e) (w 0x8fa5bcc62904aa 0xb4c5bdc32b0662 0x2c5b987e896fb 0x6fc5174b738792))))) (q (q (q (q (w 0x28be16e8195032e 0x1baa5bfc69b0e45 0x1baa5c0c75510e6 0x2e0e2ba8a05940a) (w 0x168a5c2c85b0fd1 0xac416a4b878d02 0x2e2e29184949713 0x13125c6ca7308ed)) (q (w 0x16ba5c7c15309ee 0xc241b34b918c42 0xcb419a823e9727 0x2e56526870c865b) (w 0x2a561a2852b1529 0x36a3a8c7530ea1 0x1b743514753856a 0x11dc34385a0972f))) (q (q (w 0x20a63aa87f91052 0xb4c1a58257047d 0x2e6615882d705aa 0x2e6e44488210ad5) (w 0x202a5ceca0110e1 0x404571480b9046 0x2b8e0808b189047 0x2c625cfc2b7047d)) (q (w 0xd7c4fa4ba18226 0x21c4442856f0dd6 0x201c3ae87571032 0x1b2c22e84951006) (w 0x1b2c373435f89ae 0x200e16b88b08ebb 0x11e2403c6d90d45 0x1b025d1c4d901ea)))) (q (q (q (w 0x1b2c3754ba58d56 0x2a06540856e974f 0x15ba5d4ca730add 0x95433a4a05940a) (w 0x292c2b74bab8cfa 0x19d45d5862a9497 0x2ebe36f823e975b 0x15ca3bbc75b0eed)) (q (w 0x3ac4684bb18866 0x2ed654588769767 0x2ede375868308f1 0x1d5c3ac88770ffe) (w 0x2a3acc7b50f6e 0x11e23a4c74b0e92 0x2e2a3a5c7570ff6 0x1d5e22e8479147e))) (q (q (w 0x1b023dac42b0ce9 0xfd431547fb8d4e 0x1b9a315c6770cfa 0xac416847ff87d6) (w 0x2eee30089389773 0x8c23adc75b0f71 0x7e45dc47b996ea 0x1e963d2823096eb)) (q (w 0x1b9c5decbb508f1 0x2f0634085a0977f 0x8fa3f4c7e90791 0x234c5e1c32f0652) (w 0x2d843764bc592d2 0x2f1e34186ea96c3 0x1d543fc887308ee 0x214642988508eab))))))) (q (q (q (q (q (q (w 0x15d432e8873903e 0x1c9439589e69793 0x27bc39889e89797 0x54c2624bcb9796) (w 0xb4a5e6c6dd0aae 0x95c1694bcf8066 0x2f4e39886c097a3 0x2eca5eac029044d)) (q (w 0x188c2d84bb381de 0x6e40d788d297af 0x2f6e342870c97b3 0x2a3baca710ee9) (w 0x11e23a1c7450e86 0x13642b7474589b2 0xd7e291835e97bb 0x2eba5efc33b05ad))) (q (q (w 0x1dd423c4baf8bfa 0x148c5258b8a8eeb 0x2f8636b871c9497 0x2df2521ca430ff1) (w 0x11c45cb4b7d8562 0x2f8e1aa8722972f 0x24fa5f2c69505b9 0x1a8a5f3c92f0a46)) (q (w 0x36a5f4c46b0572 0xae40818beb829e 0xc7c3764bed88d6 0x13643ab4bef8c02) (w 0x14242444bf181ea 0x136453f8ba297e7 0x70c0a04a7f88ba 0x2fde250892e97eb)))) (q (q (q (w 0x1b9a5fcc7590595 0x119c2504bfb8c02 0x182419086e897fb 0x30065b5849497ff) (w 0x300e29281ab1501 0x2052602c6a70d89 0x14fc523c3c9148e 0x302613e80a8980f)) (q (w 0xd9a605c07b0285 0xc8c4694c0d8526 0x30461aa88f0981f 0x1b12609c6930941) (w 0x21ec5fd4c158d56 0x306612b8338982f 0x306e3848ac50cb1 0x1a8a60ec54b0b11))) (q (q (w 0x6f46054c1f88de 0x14dc1a2870c9843 0x30965da86ea9847 0x9f40564c279432) (w 0x2cee59d86589853 0x30ae24c86870b81 0x3ac616c4e51431 0x30c635586c2985f)) (q (w 0x1c22619c1330931 0x139423c4c358c5e 0x5240a58adc986f 0x30ee43188849873) (w 0xd6261ec6a90d85 0xb6a61fc233046a 0x2d544154c418d2a 0x2f3e5e78bb89887))))) (q (q (q (q (w 0x150424f4c458562 0x11bc2514c4788da 0x27dc51f84789893 0x312e3bb8134947f) (w 0x23c23bac7750269 0x2ac44194a839506 0x18042e186e91067 0x2ef43754ab18b26)) (q (w 0x1b2c626c4e5177b 0x2a0e0918a82989f 0xb42628c0eb189d 0x314e11a82b303fe) (w 0xb7a62ac8751069 0x77c1674c5780a6 0x18e431d8adc98b3 0x1964431884e98b7))) (q (q (w 0x9ec107484f906e 0x1a8459a82dd18bb 0x318610185c298bf 0x502427c84f0b85) (w 0x315c62e4c63809a 0x317625182df05ba 0x50409f81cb023d 0x83c008800d009a)) (q (w 0x319616f82dd04f6 0x2ac6365862f1561 0x164c3178601109d 0x31a64ff865898cf) (w 0x1642635c6810b81 0x20aa636c4ff088a 0x2c442d0482b90c6 0x31c60a5816698df)))) (q (q (q (w 0x21fa61dcc3b106d 0x214c41c487f947a 0x1fe662a87f89073 0x1c45b24a3d8b8e) (w 0x31ce04d8c3898ab 0x27d263ac6010dd1 0xb7a63bc5190676 0x214c4164c798406)) (q (w 0x504014813c905b 0xb4c17e8c1890a7 0x1a6c1694c1985aa 0x21865aa886098f7) (w 0x1b2c5aac6bd0dd6 0x31fe500885c98fb 0x125a640ca390d79 0x1174641c6bd18fe))) (q (q (w 0x321e64089f4990b 0x3226014802b059d 0x2cae35e8b2b08f1 0x268a645c6150df1) (w 0x14dc6434c8d8c5e 0x2c2e13b8b0a991f 0x122a63fcc7f0d79 0x1a7c1684c918222)) (q (w 0x1a7c16a4c938d22 0x114433e46918d22 0x1d440054c958bb6 0x5a40408c388ea3) (w 0x129264bc19d02ce 0x218435e4c998a92 0x326e17e835890c3 0x1c7416d8643041d)))))) (q (q (q (q (q (w 0x327e1a28a22993b 0x1baa58ec3531639 0x7ec16a4ca189ca 0x1b5c5064ca38d6a) (w 0xb5c13d82de941b 0x2a943874ca58562 0x8fa552c62f06ce 0x170a653c6db194a)) (q (w 0x329464d4ca98b26 0x2d1461b4c9b85ae 0xb52656c45d1957 0x15242504bd197a2) (w 0x32c642f86bc995f 0x32ce29b83451549 0x80c65ac33b05c1 0x196265cc70f196f))) (q (q (w 0xc2462c4cbb8c5e 0x290e521836698b3 0x32f618f84e5193d 0x1f4a65fc5830285) (w 0x33061b387d38faa 0xcec16d4cc39116 0xb8413e8194998b 0x2c7416b427d86a2)) (q (w 0x33262c985c6998f 0x14dc6118b6d092d 0x2e6464d4ccb8d96 0x333615882d3194a) (w 0x333e1588a0d16f5 0xb54245838b03fd 0x314622e8c5099a3 0x334e02680510179)))) (q (q (q (w 0x20da66acc3b0e1d 0x3d461b483790c6 0x28fe22e8a3e90c7 0x300644285371801) (w 0x2d863008b6106cd 0xd143658cc31845 0x1e3e3ea878e99af 0x308a5afcb5f13e9)) (q (w 0x190c5d74cd98d96 0x1f6266dc7210e3e 0x2e161c183c9170a 0x1c7a66ec2b114dd) (w 0xd3e5d7823f069e 0xc6018825903fd 0x30a22dcc4290b71 0x1446044c2980a2))) (q (q (w 0x19262fc86489813 0x191a1d4c3750751 0xde42ca46478bf2 0xe5e1b983968b2b) (w 0x18a2313c5f70c4d 0x17e459e46298bee 0x337e3558bb8967b 0x2ad25c4c6ab1711)) (q (w 0x17bc3094ce18e6e 0x18462f786108c27 0x812307c5ef0c1d 0x76c157420583b2) (w 0xe0e1b58382855f 0x79a1d0c36d0741 0x17c431f41e783ae 0xe061b583808c7f))))) (q (q (q (q (w 0x296a0f4c1d703d1 0x1acc5b34a5b8d62 0x2f5e3568bd696cf 0x2d4a648c6b71921) (w 0x17dc5bc4b53853e 0x319e2e78c6696f3 0x2df2558c5cf1561 0x17c462d4b7d8d62)) (q (w 0x2e666528b9898b7 0x2a507c6d7141d 0x1d1c005474f8e9e 0x2e3a6800a8e8f) (w 0x34a025c75f0095 0x1e8411840d38ece 0x8c63d182308e9b 0xaba3afc7ad055d))) (q (q (w 0x1ec415747678f5e 0xbee3de82fa855f 0xf223d0c7e50791 0x1fac1e447a38fce) (w 0x1ebe3f683c88f5b 0x12ca1e4c7ef0791 0x215c34644b3901e 0x1a3642c868c8f63)) (q (w 0x1e2a36ac86f0da9 0x21d4259478b9102 0x1ec643a87b08967 0x12a3c4c7d50f11) (w 0x1f54069404b8faa 0xbee3ea82fa81a7 0x1d323dec86b0fbd 0x21ac3d0474d90d6)))) (q (q (q (w 0x1d1e43687468f43 0x1e8a118c86d0461 0x216c3c847a390da 0x1e6642d87988f23) (w 0x1f8a3eac85b0fb1 0x216c3af47d990b6 0x1f7e422883c8ebf 0x1eb2005c8450015)) (q (w 0x205c3b547ad908a 0x1df640b877c8ed7 0x1fd23edc8170fb5 0x205c3a747e3902e) (w 0x1ebe40b87ae8e9f 0x1dfa3cac7c70f29 0x1f1c3cf477f8f8e 0x1d8e3e387628f3f))) (q (q (w 0x5a3ddc7c70f75 0xf4c00b47c7930e 0xdde1bb801687a7 0x5a1b9c373002d) (w 0x261400b47e59222 0xda61b480168fcf 0x5a1bac375002d 0xf3400b437986f2)) (q (w 0xf661ec8016879b 0x5a3f5c92b002d 0x25d400b47ed9302 0x1fd64ae80168fdf) (w 0x5a407c993002d 0x262c00b4817932e 0x21164bc8016907b 0x5a42bc8b7002d)))))))) (q (q (q (q (q (q (q (w 0x251400b485992fa 0x21ae44d801690b7 0xf7200bc8d7002d 0x3c1ee4015802a) (w 0x4e00983dc801f 0x2a521eec6ab1889 0x3c1bb486d8356 0x284c320886f8026)) (q (w 0x17fc2db487588d6 0x153443745b78dda 0x11a42fb861b10ea 0x13ec244848d08d6) (w 0xe341bb486f8d5e 0x13ec244848708d6 0xe2c1e148758d5e 0x7fa440c4510bb6))) (q (q (w 0x226e16a8bd10056 0x3c0098015131d 0xe3c1e148b793b6 0xcda46bc5db08a2) (w 0x1bdc33f86db053e 0x177435686150dfa 0x24ae60c82da9223 0x25162a1854d0025)) (q (w 0x25763178cb91951 0x189c4bac25f0df5 0x25f61fc869912f3 0xb4a4c0c277054d) (w 0x1a6c36f8bd10672 0x7cc15a82d4930b 0x262e58e82dc930f 0x264e07f810f0fd5)))) (q (q (q (w 0x265e22885e90781 0x17bc12383eb15b9 0x1eba54ac5a30b4a 0x254a622c5350a5e) (w 0x7c416a4cb98c5e 0x339635882b119c7 0x268a4c2c68f1309 0x2342673c99d0baa)) (q (w 0xdda674c319063e 0x1bda675cb350416 0x10fc2c3497992f2 0x25e2677c54d19db) (w 0x285c36b848507f2 0x61a678c4fb0d5e 0x61c04e818318e6 0xacc01982d098e7))) (q (q (w 0x1f5c1c04c5398a6 0xb3c01881768703 0x168c34086e699e7 0x2dca67ac9fd1406) (w 0x169267bc46108be 0x1a1c1678cf983be 0x27f423f847701ba 0x95457e4cfb94e2)) (q (w 0x1c7a57ec6fd0df6 0x96c0ff4cfd8dae 0x1a6c16882d30066 0xb4a67fc6fd0df6) (w 0x2cca629c2b318a6 0x10c41e44b338a3a 0x2b0432e4d01885a 0x147c2b74ac18aea))))) (q (q (q (q (w 0x15542368b8e8a3f 0x11bc06d4b8f8db2 0x4040a78d03856a 0x1ebc42086129a0b) (w 0x3426526856e9a0f 0x342e264851d1666 0x15ba686c4c908ed 0x34462648d0f8a3a)) (q (w 0x11e228fc4c90a3d 0x20645388a1b13f6 0x22da689c56f1036 0x166442a4d158aa6) (w 0x346636d86fa9a2f 0x7fa687c4cd1a1d 0xfec04b4d1b84a2 0x347e3178ca89a3b))) (q (q (w 0xeea690c5190e19 0xff437d4d23874a 0x349e2828a969a4b 0x34a62ad8555116d) (w 0x34ae2c9862f0b81 0x3c00980150fe9 0x3c00988169a5b 0x17fc32b4d2f93c6)) (q (w 0x28c04580bc9a63 0x34d61a3870c9a67 0x75c0ee85a31231 0x34e60ef8bb89a6f) (w 0x168269dc62f0cad 0xdc44bf89910c02 0x135c2ba4d3d86d6 0x17d437489dc9a7f)))) (q (q (q (w 0x1b2c63a4d418bde 0x35164d3899d1a87 0x33d2193c7bf064d 0x1b9a3dfc60109ae) (w 0x156c2524d478bea 0x352e36786ea9a93 0x1adc5144d4d8626 0x99c134870a9453)) (q (w 0xdbc1b584769a9f 0x1e8441f86109aa3 0x35561238d538bde 0x355e21b87a10fe1) (w 0x33f26acc72716e1 0x17cc2d14d5b86aa 0x357e3938cfc9abb 0x358617a875f0f49))) (q (q (w 0x358e2fc827f16f5 0x1ec26a3c5ef1a8d 0xdf4414475f8ebe 0xc3c6a54d658c16) (w 0x35a602385c69acf 0x35ae13482651951 0x10346b6c4130b81 0x1160228d689adf)) (q (w 0x35526b4c5930b41 0x17c43844d5587da 0x1b4c3864d718bea 0x1c9c4b54d73867e) (w 0x35de4b789711aeb 0x269a6bcc3ed0b41 0x164c0224d7b8d6e 0x35fe22a83bc9afb)))))) (q (q (q (q (q (w 0x35726c0c5ff0ded 0x2f043744d5d8bde 0x361601b83729b07 0x3c00a80130fd9) (w 0x35ee3588d7a9b0f 0x12926c4c33b0e19 0x25a46964d8b8a32 0x363635084a09a5b)) (q (w 0x20a61f083e51051 0x1c2a6c7c3991b15 0x20e44324d918da6 0xcc430e8a9a9b27) (w 0x1c9c5244d958d62 0x541ba4d978d62 0xf841f289f89b33 0x367618e87b89b37))) (q (q (w 0x21126cfc7271b29 0x26c400a800f0026 0x368e34b87229b43 0x1ed631685ff0f69) (w 0xad40828bd119a1 0x1c7a668ca290d6e 0x1b5c3938d95163a 0x36966b98adc9b2b)) (q (w 0x22da6d3c45f08ed 0x1bfa6d4c50b09ee 0x34a42524dab8db6 0x36be509849e9b5b) (w 0x1292621cc430b41 0x10ac2b64db18732 0x10ec22388b69b67 0x36de58788b69b6b)))) (q (q (q (w 0x27d26dcc6db0df1 0xf740ff4d099a12 0x1be26ddc6ab1772 0x36f611f8b7b0c3a) (w 0x15ba6dfc46f094d 0x1b2c5024d559aaa 0x1a8a6e1c52b1b83 0x30fc6dd47198e32)) (q (w 0x36126e2c2d71936 0x14743d74dc78026 0x14743f44dc98a4e 0x3ac6894dcb8a4e) (w 0x117c6864dcd89b2 0x278c00a8d2e9a1b 0x373e3928a9a9a5f 0x15ba6e8c25b1771))) (q (q (w 0x135c2b74dd3898e 0x375e26b8d129bab 0x278a6ecc4df0add 0x376e2fc85fd0e36) (w 0x36626eec69b05a9 0x15d26ccc3a3074e 0x4141ba4ddf9a02 0x378e2338a289bc3)) (q (w 0x11246f2c3890785 0x37a636686e69bcf 0x37ae5848397077d 0x1652036c06d1bcd) (w 0xb41dc4de78bf6 0xe5c1dc4ded8782 0x37c6082848a9bdf 0x15bc6f9ca7308f1))))) (q (q (q (q (w 0x2ee4199811c9beb 0x191a6fbc6ab1712 0x33f45b88df98506 0x37f66928dce9bf7) (w 0xdda6ffc8210add 0x29343844e0188de 0xe5c1dd4e038ade 0x381e3208bac9c0b)) (q (w 0x382630d8505142d 0x29614d80a50185 0xa6e32183570e39 0xb4a1abcccf1b75) (w 0x2dea705c1171786 0x96c66f4e0d994a 0x1b5c66783570df2 0x30da1abc6ab0e4a))) (q (q (w 0x35444b94e0f81d6 0x35be6b785729c23 0x2102709c0490741 0x183e30783830fb6) (w 0x29c4305837d13f1 0x167450347db9406 0x102420285c093f3 0xb6a6b7cd6f1c2b)) (q (w 0x154c24f4e17840e 0x386e12681e69c33 0x38761bf80ed08fd 0x1a04391862d0b85) (w 0x280c59886eb0d92 0x387e35e885f10ba 0x1af25aac68316a9 0x15bc710c81d1652)))) (q (q (q (w 0x389618c86e89c47 0x144628b83cf0a21 0x2f7228bc1091631 0x10e42c74e27836a) (w 0xa040544e298a9e 0x306a054c1930322 0x1c7260dc62f0d96 0x1ccc5444e2b8c8e)) (q (w 0x220c5018c749c5b 0x38c65f286c29c5f 0x3192719c72d0d85 0x4f407f82b901fa) (w 0x50403880650fd6 0x38de20f83a89c6b 0x2cea71cc6a90915 0x2caa59dc6010d96))) (q (q (w 0x1943f54b2b88ba 0x4f40a080fb1c77 0x31744974e3d98aa 0x1c408681429c7f) (w 0x1ccc365893c9c83 0x1f2450d86c31422 0x38cc49f834506ce 0x1962721cce11272)) (q (w 0x1c74363862d0b9a 0xd14428893f0e5a 0x1bb45b088790676 0x24cc496860109ca) (w 0x390c34786a70d52 0x38b4149893d063e 0x1d52721cce11272 0x2ca437686bd0b3a))))))) (q (q (q (q (q (q (w 0xc7c3e587cd1406 0x72c46784e5124e 0x4a41ce804a8f9b 0x1ebc4348057013e) (w 0x1b3435e813f0e9e 0xdfc06e80e30f4e 0x359c37586ed0b3a 0x280c3ed8755185a)) (q (w 0x12e272831f14e2 0x217c04fc5d10d79 0x24a4485804b073b 0xb7c1018e3f126a) (w 0x1f341b3828f0512 0x24cc496831f17be 0x1ac435a86b7127a 0x249c721893b0d26))) (q (q (w 0x72c46781cf1126 0xac40cc81c511da 0x17342e98aaa8097 0x315c551892f195a) (w 0x2b0c07e810d0fd6 0x262c5e880dd026e 0x249402582b1126e 0x73c4498e431276)) (q (w 0x71447681cb119e 0x34823e6c9270332 0x24bc4388a9d1436 0x139465e87eb174e) (w 0x333456180fd021a 0x1f3449f83450d96 0x233c4938937063e 0x12c0e288ed0396)))) (q (q (q (w 0x15dc59247cd924a 0x16b42d583c29557 0x2c9637d86ff0b0a 0x131c2c08a931655) (w 0x2aac252892f164a 0x1fac629830518ae 0x3f408683591772 0x326c06e81371586)) (q (w 0x24dc6668ca505ba 0x24f4492804b0562 0x390c49d87030f9a 0x72c46781cf1126) (w 0x249c0cc81c511da 0x2aae39a86f69527 0x1b5c6678dd10df1 0x2a4c49f87291316))) (q (q (w 0xac402587cd127a 0x390c49d82e7124a 0x23b44678893124e 0x6640e281cb039e) (w 0x1faa025c9371c6a 0xac416f47cd809a 0x2b0e30a86f69527 0x2c9649d82e7124d)) (q (w 0xac4616cc1905ad 0x42409e4c538d6a 0x34864fe8cb09937 0x1f326e8c6a70d85) (w 0xb741708e358572 0x185c33f4e3f90a6 0x105c20d8dae9c87 0x391602682de9b5f))))) (q (q (q (q (w 0x1940a04e478282 0x392e09e89931c93 0x2064726ca01092d 0x38e41da8b5a9c9f) (w 0x13409f43b5827e 0x11ac3f58e5185be 0x2ff21dac3b50d42 0xb409f4e538a32)) (q (w 0x1bb271cc3b51c72 0x310e18c86011886 0x15ba72ac00d18bd 0x39541da4e4f9c9e) (w 0x2d5c49e43b59c72 0x38e64ae893f0e4a 0x20645018b311436 0x33044184e559036))) (q (q (w 0x30e42d283410516 0x1d440428021003e 0x860a581470792 0x2cc450d887b1c71) (w 0x59a042c7810f0e 0x23b404281690042 0x10c421688930386 0x164c72a85710866)) (q (w 0x17942ef89391266 0x249c18b8b5b0b9a 0x24c449a89291216 0x392c06e81990096) (w 0x42c46789930076 0x39542b84021876a 0x860108c3c810b 0x65c32383d502b9)))) (q (q (q (w 0xadc028820d0e46 0x29bc1aa8a690d36 0x149447686c30e56 0x1464729892f17ce) (w 0x264c354804b1262 0x1461da810b01fe 0x2b74598839b0b91 0x196c1a1833f1096)) (q (w 0x18bc1498433154a 0x20dc65489328f03 0x173438788850bbe 0x9043c047878c5e) (w 0xadc0e1823f1126 0xcec1a282dd11da 0x24dc101820d0f0e 0x66449a89291216))) (q (q (w 0x52417d47818b9a 0x1e5c47682310da6 0x222c44982050386 0x1e1c149828b0522) (w 0xcec1548aa50e1e 0x242c3c082e105be 0x18bc01d8199126a 0x1e062338b1485f7)) (q (w 0xc5c3c082fb125d 0x1cc449f89271272 0x24c45ad86c30e4a 0x133449e88cf0d52) (w 0x24c401084dd09be 0x233c4c98e4b0096 0x8602883b50216 0x15ca028c4a3125d)))))) (q (q (q (q (q (w 0x14945fb42fb9c42 0x137c71143b58a32 0x1e1e35082dc89bb 0x220a3cbc0dd0595) (w 0x2c924c9c6cb1702 0x1a0c50240218042 0x206c53888630646 0x502592c4d70ade)) (q (w 0x116c1da4b819c7e 0x5044298e3497ef 0x14944768a6f14d2 0x2e02660c92f17ce) (w 0x13646894e358332 0x38fe46780f51c73 0x392e3fb8a0113ed 0x394e35287310d85))) (q (q (w 0x2eea72ac3451601 0x280c49f86ed0e56 0x15bc502881b0d96 0x1b1c36286a71266) (w 0x37fc43d4bbb89ae 0x24cc49c86010dda 0xc645dd85df0bca 0x24ec010892d09ae)) (q (w 0x12c49881ab05ce 0x2cd42514bbb924e 0x38f40e488929bff 0x2e8c2b988cf0866) (w 0x80c6ff892f08ba 0x20846958ca90732 0x22144448a71106e 0xd14317870f1106)))) (q (q (q (w 0x177c3928933127e 0x1b1436189390b9a 0x2eec49e86a51ca6 0xb9c49d8021125a) (w 0x249c02589310356 0x129462b8c5e9777 0x14941da892f0d42 0x12c4988bbb0a32)) (q (w 0xc5c21980849777 0x224c499893909b2 0x177c2e685e5119e 0x38c436281bd0386) (w 0x146434a8e351702 0x83c2508c5d06a2 0x502042c05318be 0xb740c588530f9a))) (q (q (w 0x129462484a30d42 0x13c3f54085810a 0xae40c588530282 0x2cd416f82e10942) (w 0x38fa042c0851bfe 0x5023e6c199037a 0xcec3e688531c76 0xb8449f8be70572)) (q (w 0x1f360428a6905be 0x2e0619d8d13127d 0xb7453784d9036a 0x1fac07d80d7119e) (w 0x50409e804d01ba 0x1b1a660ccc110a6 0x17945f38e318e56 0x10cc40d89390ade))))) (q (q (q (q (w 0x13645d18a7f14e2 0x6f40e188cf1126 0x11743e68cc10332 0x2eec4768085125e) (w 0x24c449382e71276 0x86010892d0096 0x21a042c4330cb9 0x1941bb40878ec6)) (q (w 0x1f362ef8c048ec7 0x2b743a7837f1b4d 0xfc04d809d0f4e 0x1f6c0c281831ace) (w 0x5143c78a711406 0x36c12088251036 0x1fac0ff856f0192 0x224c64482cf076a))) (q (q (w 0xcec0268bc311da 0x4fc0cc81bd0392 0x4f416e82df194a 0x1a54358893d09ae) (w 0x24a448589370d26 0x4240258931126a 0x24cc0108925124e 0x4fc158889a8137)) (q (w 0x26c01089250212 0x10cc5e4409b925a 0x7fe300809d8526 0x135c0ff85e51271) (w 0x370c49f47db8b9a 0x24f4663830909ae 0xac458c8bd105a6 0x6ec09e81bd11da)))) (q (q (q (w 0x24b40258931126e 0x26c35a89270212 0x4f204dc021124a 0x42404d88930392) (w 0x24ba04dc021124a 0x2eee29283b508de 0x2fd25e4c1c30279 0x177c60a4c8980ba)) (q (w 0xd142958b009983 0x1c945f7893c9b4f 0x280c50d8da7127e 0xbb25f7c81b1032) (w 0x15d428f8d010f76 0x136409789351252 0x1aec0258931036a 0x30542f2893917de))) (q (q (w 0x24cc35584d90d86 0x249404d88cf1982 0x24b402589310042 0x43407e87ea85db) (w 0xbb44768c891792 0xbb601089251126 0x1eee32d88730ae9 0x394c49987db1279)) (q (w 0x6d4362892d0bb2 0x18bc49f47db8d56 0x24cc0ff893d0e4a 0x196c35586c30bbe) (w 0x15d440f88510b9a 0x24e436284330526 0x6d449684d90fb6 0x26c467804b1262))))))))) (q (q (q (q (q (q (q (q (w 0xbb401089250d56 0x11e45fb8bdc83ff 0x219c06e8a711042 0x83c35e8e5110be) (w 0x4fa176c4d905be 0x214c08681d500d2 0x2fbe7108bdc8fb7 0x23b41588ca505d9)) (q (w 0xbb649888cf036a 0x11bc5cc810d0fd5 0x14645f384a10d26 0x24f25fbccdd126e) (w 0x37450d8b7d13ea 0x2fdc5ee8d131032 0x24dc16e8ca50676 0x337449f84d90562))) (q (q (w 0x344c2528be697ef 0x39440a080dd0316 0x2fdc19d804d00a6 0x337449f82dd05be) (w 0x12925fbc4d90562 0x24bc1bb8e3598ae 0x146429283b51776 0x116c22e8050876b)) (q (w 0x394462b80dd08f2 0x314c2e8893280a3 0x1443f580fd16fa 0xed45ee881b14e2) (w 0xac40da8937194a 0x233c26c87db11da 0x24ec5fb82ed1262 0x24b4010892503fe)))) (q (q (q (w 0x233c0258931036a 0x15d2028c9270136 0x1a0c727409b9c42 0x66409e41ff940a) (w 0x4fa3edc57505db 0x33443f58b7d80ca 0x249402881111452 0xac09f4bbb8042)) (q (w 0x11ac16a8b7d0fd6 0x44435b8bbb0d42 0x86010892500a2 0xef2028c6910b69) (w 0x1f5c1c14b7d8856 0x16e43914bbb8e86 0x314e15b82dc97ef 0x2fda668ce210ad5))) (q (q (w 0x14946684bf78d36 0x38ee35b82d299a3 0x38f615886b105a5 0x169271fc1b514fd) (w 0x29c44fe847b0592 0x6ac29285729ca3 0x39661a882dc9caf 0x1af272dc27f05c1)) (q (w 0x131c7114e5d90ba 0x1cac2ec86c09cbf 0x233c6528e0a9cc3 0x135c26f892d1cc7) (w 0xac40dc89370ade 0x24ec17289250d56 0x206c01088af05d6 0x282e1418a0a9ccb))))) (q (q (q (q (w 0xac449b84df1cc5 0x24ec17289250d56 0x398e01088af05d6 0x22bc1728ca51249) (w 0x1cac64e4e678042 0x1bb449f86011272 0x8fc4998301174e 0x4645e88c191946)) (q (w 0xc7c370800d07ba 0x24dc1588e0b119e 0x2c444943018d56 0x48c0c38cd3026a) (w 0x24fc53788ed03a6 0x286c1b389f5050e 0x20643e987770f1e 0xb7c2b3856f104a))) (q (q (w 0xc0408287eb0676 0x3740b4807d1406 0x6e437082d71832 0x399c70588cf063e) (w 0x249435589370562 0x22bc175893b05ca 0x39943c18e630042 0x24bc23384a280fb)) (q (w 0x4143f58c5700fa 0x382c18082d71832 0xac449b8e631cce 0x24ec17289250d56) (w 0x1b8401088af05d6 0x306203ece651406 0x2c60068011023a 0x7e42538de70e31)))) (q (q (q (w 0x116c22e8b1d125e 0x3746898479127e 0x2c45e182d319be 0x24dc16b8ca50676) (w 0x29c437086ab0372 0x1f449684d71cca 0xb9449282b118ae 0x8445782eb1276)) (q (w 0x233c08087ea8163 0x1bac184831f07ba 0x74e06e84790d06 0x74c1698bc31831) (w 0x135c05882d7194a 0x29c4501807d125a 0xac449b86e11cca 0x24ec17289250d56))) (q (q (w 0x1f601088af05d6 0x1aac1588e0d05a5 0x24ec03e893d126e 0x22bc172892505d6) (w 0x83c16f40b18042 0xb9449282b1194a 0xc0601088af03a7 0x24dc16b8cc71701)) (q (w 0xcfc3dc43dd83f2 0x11e468984610686 0xd5c70e8241127e 0x29c41ee89331b76) (w 0x242c49b856f1036 0xec0dc89351252 0x11cc6fb82cd01ba 0xbac49d807d127a)))))) (q (q (q (q (q (w 0x24941808011001a 0xf7601088af05ca 0x173c5088c3b0b85 0xb7c10185930c5e) (w 0x1cc437f89390d92 0xd5c67f825b127e 0xac449b89331b76 0xd5e16b833b0d56)) (q (w 0x22244108b7d0ae5 0x18542d689391b4e 0xd2c37f88ed0b56 0xb7c11f804d060a) (w 0x24fc1588c57194a 0xd5c49b81f9163a 0xb341ee84c703f3 0x37dc16b86ab0372))) (q (q (w 0x24f4172892508e6 0x22bc175893b00fa 0xc04008800d0042 0x1a0c72643058162) (w 0xd5e2b9886d1032 0x32945bd81f919bd 0x24f435581b9126e 0x24ec18082d700fa)) (q (w 0x22bc172892505d6 0x169c2ca41f98042 0x1bcc3778cdf0d46 0x7e424086c50d86) (w 0x24f4182892d0162 0x1aac158893700fa 0xbac49d82e5124a 0x15ba03ec021115e)))) (q (q (q (w 0x9346a940b1972a 0x195a180c5a503f3 0xc163178c35158a 0x12121eec37b0909) (w 0x1f4493446188ce 0xb9466e892480fb 0x120601088af124e 0x24ec1728c311249)) (q (w 0x84457892705d6 0x1c7c5058bae8b2b 0x249a2d3cb1d0e42 0x74e01088af03a6) (w 0x23b40e9800d0769 0x2494158807d0902 0x84457892705ca 0x83c1588e3483a7))) (q (q (w 0x74c5f38ca505be 0x249c17289250562 0x1f428c8021115e 0x74e1c5848480fb) (w 0xed65008b311855 0x2882240c4510cfd 0x16b636584e50646 0x2dd2377cc3b0e15)) (q (w 0xc2469c46f3865e 0x1e0e0898ca28e33 0x24ec1728cc11249 0x84457892705d6) (w 0x2ac41b28c668f73 0x24e4396893f0406 0x1654399893d0e6e 0x22bc49382eb1276))))) (q (q (q (q (w 0x24cc03e89310042 0x249415882df0f72 0x84457892705ca 0x164c2e785a28043) (w 0x1656228858e80fb 0x12b625584ad08f1 0x25fc2ea8d211a79 0xe76538839c8f73)) (q (w 0x224e24280350911 0x1bc5b248af8d52 0x28860d785749273 0x25ca562c4d71aa1) (w 0x179c4944b6588f6 0x148c7134b759312 0x2e562728d509703 0x121a5d7c4510b0d))) (q (q (w 0xb3a5f3c115071a 0x1ec4944c1983e6 0x19042a687209857 0x54007836898cf) (w 0x330635a8986993b 0x122a67fc07b027d 0x157c3904d398716 0x37b46f74dbb8c82)) (q (w 0x1204228861b1bdf 0x38363c881e89bef 0x1c3a71acacb1251 0x11042c74e4d8c9e) (w 0x128420f84a29cc7 0x70c03a81389ccb 0x39a63928cfc9ccf 0x39ae24483f70915)))) (q (q (q (w 0x4fa736c1ab0add 0x1a9c7304e6f9856 0x39c60e5813c9cc3 0x39ce237885306ed) (w 0x163a73ac5e11251 0xfe43134e77838e 0x1afe39b86be9cf3 0x27fe2d089ff0cad)) (q (w 0x37e638d8df90e3d 0x250a73dc5eb16b5 0x294c4b94e7d8222 0x34e63598d389cff) (w 0x119c693c6af1a4d 0x1abc0858bf29d03 0x15aa741c46717e7 0x1ab45614e858856))) (q (q (w 0x3a1e34c84a09587 0x39fe06e81111cfd 0x340a744c38b090d 0x15242c34d0381fa) (w 0x3a3623584889d17 0x36e264ec0131939 0x260c64e4db98c2a 0x3a3e13b867a993b)) (q (w 0x24a2748c07111ad 0x9843144e938bc6 0x3a562358d388c53 0x322a74bc1cf0285) (w 0x151c64e4c8b8d5a 0x1b742624e998a82 0x106c3904e9b8a86 0x1ec1e04e9d8832))))))) (q (q (q (q (q (q (w 0x3a8641c8d2a9d3f 0x128273bc5511ced 0x3fc1b44ea388da 0x1cdc2f386c69d4b) (w 0x3aa664d88d49d4f 0x3a92755ca4f0e1d 0x1ec44d4ea5821e 0x1aa40858af09137)) (q (w 0x1b5c1998c8a9d5b 0x3ac621d867c9d5f 0xee2759c5190941 0xe8c21d85db0716) (w 0x19420c83ba9d6b 0x1941e94eb7894a 0x18c03783689d73 0x3af6292856e9d77))) (q (q (w 0x3afe26b8b4508ed 0x1182760c11115e1 0x3ae41df4ec38716 0x260c6cc8c9d1892) (w 0x3b1603d8c5c9d73 0x206c7628db30785 0x13640d0847d14e2 0x3ec07f88d512e6)) (q (w 0x23cc15c80db01ba 0x3a642aa836912f6 0x128458a85190982 0xdac1b78eb908da) (w 0x7bc4c585629b67 0xb740a08c5d0316 0x12841e783cb1306 0x16cc1b482b908de)))) (q (q (q (w 0xefc22283f5074e 0x30ae6158db30786 0x36ce64e8e991d45 0x14647514e99888a) (w 0x13641fa8a5d193a 0xcc46a89730b66 0x66406e8107021e 0x3a644bd8141027e)) (q (w 0xf0c1df842b082e 0x29761b58c2b00e2 0x12125b2c11116c9 0x3f44c34c2b8d66) (w 0x250c75d89878d6a 0xb7a74cc2e71252 0x11441e14eb98572 0x265466e88f29d77))) (q (q (w 0xb52763c5230a4a 0x3b1c49481f31cfe 0xb9c4a182b10d6a 0x29744bb836b06da) (w 0x25ca73fc97b12b6 0x1fdc23d82e71cfa 0x39f606e836b06de 0xb44663825f0b65)) (q (w 0x250c15886b503e6 0x12e4c182e70096 0x2652763c2e71285 0x280424a85370096) (w 0x28d4479895b1cfa 0x25dc1b7836d027e 0x12e74c8e7f14ba 0xdac1b780dd16c9))))) (q (q (q (q (w 0x12e025895a94bb 0x26325b2c0ff1d29 0x12e749804b180a 0x250c73ec2e712b5) (w 0x256c0f98ec69cff 0x1c9c37b4e938446 0x3a5635686d70c2a 0x39fa763c26f0c7d)) (q (w 0x3744c888d51632 0x384423d8ac509b2 0x26441af895a9d93 0x1c943614ecb932a) (w 0x2c445624ecd8d4a 0x2022588c9911a7a 0x3b344ca8b8b1d42 0x25fc1b7836d1622))) (q (q (w 0x3a864bf85cf1623 0x3a844b986a91c69 0x80c6644ea18096 0x265429288f314d2) (w 0x28045988b8b092a 0x175435e885d1d9f 0xdbc1b68ea1131a 0x23ca750c04b12fe)) (q (w 0x2654292820314d2 0xdbc1b68ece9da3 0x3b3e2e88e5d0ba2 0x35442d084c71b01) (w 0x2b144c886a50dae 0xdac3958c3d12e6 0x360641387f706e2 0x250c36482c30f61)))) (q (q (q (w 0x77c5c486a50dee 0x131c06e89910bfe 0x11ec56285a10b4a 0xdbc61e89731aa2) (w 0xb72769c37106d6 0x1b2c19d87b10552 0x3b4c398899113ea 0x2e2c402880b1112)) (q (w 0x209c6c089950a46 0xdc41b7836d0fee 0x125476885c69b03 0x36045008b311716) (w 0x36061b8836f06da 0x29b4729872b1d95 0x17345ad892912e6 0x2f4a6c0c36d1b02))) (q (q (w 0x36044c64bd38d4a 0x25fc75089891d9e 0x1a547624ea18096 0x2c54752848b027e) (w 0x3b2e750897708ce 0xdbc2e88b451d91 0x1af2764c97306d6 0x3b2c7644ecf9b26)) (q (w 0x38d2764c04b12fe 0x3b4616e8e358d2a 0x62c38b84190ac5 0x392454e83a70776) (w 0x3174107846d00ca 0x1b0c13d82d91596 0x3b244c68ed10ace 0xf0a769cea112ee)))))) (q (q (q (q (q (w 0x17ac03d881b1d0a 0x2b1426b820f14e2 0x128c4c8851918ae 0xb6434986a50942) (w 0x3b244c68ed104f6 0x25cc7698ea112ee 0x9ec71a82de84f7 0x9ee7658ec9131a)) (q (w 0x1b1c2be8ec50281 0x9ec4bd86930942 0x17ac62e42d98d2a 0x1a4c34a82d9158b) (w 0x23540848ccc85b3 0x31d418c831f1286 0x1b2c69e882d10f2 0x17344ca898912b6))) (q (q (w 0x1b0c3628e330e6e 0x12c4bf898305b2 0x9ec4bd8e2d1322 0x714754894285b3) (w 0x31d44798319063e 0x20b450d887919b2 0x256c3658d3d104e 0x1cdc2e689951312)) (q (w 0x25fc36186c51c66 0x25ec71689910096 0x38d616c897704f6 0x3a161b5836f08f5) (w 0x2dd62e68d3d16e9 0x3a8609e81cb11a9 0x2c7c74280dd01ea 0x25ec7168b75105e)))) (q (q (q (w 0x1aac4a1804b04f6 0x2dd671a86a912e6 0x24a4742c07b1469 0x21c450d8cd911e6) (w 0x265418c86cb18ea 0x1cdc396895b1312 0x1aac4a18b750d8e 0x264416c89771c6a)) (q (w 0x25ec025897f1c5a 0x1ec1e142d984f6 0x2624494845116eb 0x25ec025897f0baa) (w 0x9ee16c898d04f6 0xb6471ace7d1319 0x3a960298ea49cfb 0x3e213dc5cd04f5))) (q (q (w 0x38444c8847b09ca 0x1adc358876b12e6 0x9340f382d50f26 0x29742d085a503be) (w 0x141b78a7113fa 0x4bc1b8836b0012 0x250c158804b12fe 0xb644c68cb11cfa)) (q (w 0x44435b82d4800b 0x1613d80048013 0xb60168035027d 0x12e026804f1bfd) (w 0x158a13dc20b1251 0x62c1cb8717079e 0x5046028b5b0d8e 0x12841d683ab0746))))) (q (q (q (q (w 0xae42378c4905ba 0x39d45ad42d9805a 0x3a6456889428ed7 0x1dac4c68e1185ce) (w 0x80c2e3476b92b6 0x39d62e6837106da 0xdbc1b685250929 0x3a6625089769cfb)) (q (w 0x25ec4798e7d0e2e 0x1b2c4ca8e3306aa 0xb8416f82a910aa 0x28045988e75166a) (w 0x30f42e68d3d104e 0x1ee44c686a916b6 0x1dac370837106de 0x24a42f38b5a8ed7))) (q (q (w 0x1dac4c482e7131a 0x2f446638ccc8ed7 0x250c15881110d6e 0x1dae4c1895b0ed6) (w 0x25fc1588cf90011 0xdac1738e111286 0x32721b8cd2106e2 0x1224735841f09e6)) (q (w 0x1abc23384a10946 0x256a64ec76b1322 0x9ec1b4437186e2 0x9ee002802d0572) (w 0x298c28c85231d31 0x322444c82930866 0x9ec170833b187e 0xda446a8317036a)))) (q (q (q (w 0xac415c8bf31286 0x25ec002802d0d42 0x256c76689951c5a 0x1dac4c88e531312) (w 0x202441c8e7484f7 0x2d6c1b7836d1716 0x128c7528c9c9133 0x25ec44c897708ce)) (q (w 0x264476689951c5a 0x22661b8898d0ed6 0x22241b38e4d1cad 0x280440587d31032) (w 0x1e044bb8b8b101a 0x6d41a888f30a56 0x250c1b4823f062e 0xadc15c827b11aa))) (q (q (w 0xb7c5f9833b0562 0x262444c8b3505c2 0xb44bd899512b6 0x26347168ecd1ca6) (w 0xdbc4c1836d06e2 0x9ee3b58991000a 0x26341c585d112fd 0x9ec2e6800516b6)) (q (w 0xf2c38b856284f7 0x11b40c583970d86 0x392454e85df0d26 0x3b441b48aef162a) (w 0x14016827b05b2 0x2e5406e8ea085b3 0x34f44178b1f08f6 0x26444c48db3070e)))))))) (q (q (q (q (q (q (q (w 0xb647168ce1144e 0x25cc002836b06de 0x1cb42c3437184f6 0x12546958519132a) (w 0xfc44138a011662 0x25fc1cb8d3d07ee 0x9ec002836f06da 0x33844c487cd005a)) (q (w 0xdc44bb80051c5a 0x2c446c089888bbf 0x25dc13d897312fe 0x1f342ef897b06e2) (w 0xb646c0897684f7 0x173c4c4873712f6 0x17343638c0512fe 0x1ad416a427b84f6))) (q (q (w 0x3f416a42d98562 0xae473f86b503e6 0x1ec0a0437186d2 0x1dae13d8e348bbf) (w 0x250a417c253044d 0xdc44c6476b8ed6 0x121b8c92904f6 0x18c7494005871e)) (q (w 0x24a400283710416 0x24a42f1827b131a 0xdc644d813e800b 0x9ec4c6839d14b9) (w 0x1dac737800512fe 0x9ee0ab8306800b 0x22d21cec1f305b1 0x1dae4ad800505d6)))) (q (q (q (w 0x1cbc1e5843f1c0d 0x3c00a87ee9133 0x1fba44dc9a10026 0xb42479c0fd021a) (w 0x1b12494c1f30566 0x13c1d449738d4a 0x25ee1dc83c30842 0x25fe01a8483072d)) (q (w 0x13645d181a11751 0x135c3658a069313 0x2c4619988d294bb 0x17042e3826f0409) (w 0x180469085a0972b 0x135c3658e0297e7 0x6ec0d58890993b 0x2da60dc8b6899f3))) (q (q (w 0x34f611f832d1b55 0x360607280f70ea1 0x215a6d9c4d70ea9 0x230c0078013002a) (w 0x11ac08287529c0f 0x10e422280129c23 0x393658e8be09c6b 0x97c737c2fd047d)) (q (w 0xb8273ac6fb0dee 0x1acc7614c099812 0x38662368e189cfb 0x2d66365832316b1) (w 0x2a5a73fc10d17a1 0x10a43234a9789f2 0x135c7274285850a 0x17ac485442988ba))))) (q (q (q (q (w 0x137c18f8a049d27 0x3a860868ca29d33 0x242c752c6ab1595 0x3140b680c09d53) (w 0x3b0e565890a82db 0x30d2762c31f18f9 0x338a764c6bd1472 0x1f92671c6b70232)) (q (w 0x2c7416d4ecb95c2 0x246c16a8bd1042a 0x348469b4ed18562 0x17a448c891d0c02) (w 0x247c2e6890b0bc6 0x82c3f24d219d52 0x22b269bc2df021a 0x3f469b4ed385d6))) (q (q (w 0x248435882b11da2 0x364c2e14d379a42 0x3b460868ce49b27 0x34dc358891b1999) (w 0x22b469089211216 0x243c754891f05d6 0x34dc07e8eca9a6f 0xbac456890b1da2)) (q (w 0xac46908921121e 0x39ba690cea9123e 0x1bc167822704a6 0x89a69bc91b03e2) (w 0xce41298ecb80f6 0xb3c3588bc305fa 0x3294690891b05aa 0x36a76ac2b105ae)))) (q (q (q (w 0xc0c6668ed78d26 0x3b540f58cc7047e 0x348448d8d370fca 0xb7c10582d7194a) (w 0x4343f2491b8562 0xb7c105891b01fa 0x364c35e47e58562 0x348613b821e9237)) (q (w 0x3aa448f87e51da5 0x125a3f2c90b121e 0x15dc09e4a919522 0x34de02581408aef) (w 0x34e26c9c6a105a9 0xc2437f4ea988ce 0x3541834ed38bfe 0x3b6608682ce9dab))) (q (q (w 0x242a66accd50b85 0x146461a4edb8bce 0x3b7e39686c09dbb 0x3b8636585230e11) (w 0x2de2771c4d71431 0x3b962d885b507f2 0x2432773c0630271 0x243c774c7e505ca)) (q (w 0x69475e4eeb915a 0x1f94173890c9d7b 0x3ac63208eb09ddb 0x243a777c1ed044d) (w 0x3bc648f8eed9dda 0x3bb448f86a91d85 0xadc16d4ef39226 0x75c0ed8bf89deb)))))) (q (q (q (q (q (w 0x1b1a5fcc7e5121a 0x3a4e776891f1d26 0x1b2c42a887118e9 0x1cb439b8923123a) (w 0x242a0eec1dd03b6 0x135c5fc80dd19fe 0xc6422e81dd122e 0x247c48787e5121a)) (q (w 0x7767498ef31dda 0x77448c86a71d85 0x7767758eed123e 0x9861ff82610c4d) (w 0x248477886a51d85 0x140c37d41dd83ba 0x2fe636887b0923f 0x38c2275c3e309d5))) (q (q (w 0x3b6c3634e939db6 0x3b6e06e8cfe9d87 0x3ba4165890b115a 0x135c375887d0eb6) (w 0x1b2c7618737122e 0x248418c8e931246 0x76c35486a51226 0x75e3f2890d03ae)) (q (w 0x75c0edc5e70d89 0x248a0ebc90f1216 0x248438b83191562 0x1a4c3528be50942) (w 0x1b1c60286c51232 0x24340ec890b0bd6 0x24740ee89150fca 0x75e778890f03ae)))) (q (q (q (w 0x19fa0ecc82117b9 0x33aa0eec61b0896 0x30ec61a47e588de 0x1600288b4915b) (w 0x25fa1ffc3ff0c51 0x1a946e7462987ee 0x242e3548af0916b 0x3b02479c11111e5)) (q (w 0x1cbc677490d8d6e 0x244e2e88cc8921f 0x35f248ac5d11951 0x1ad437949178ba2) (w 0x74e35981d28de7 0x3aba48cc6ad1b71 0x1ad4494491d8e4e 0x248e2e78d2a9243))) (q (q (w 0x37f2494c6d71309 0xf5c44c497f8dae 0x21be397886e9133 0x341a4c2c72919e1) (w 0x1adc7054cc98bde 0x2fce2ea8bf299df 0x3732678c6b11b79 0x148c1ab4d07835e)) (q (w 0x34ae39a8df686af 0x35924bfc72512fd 0xf8c4144d6589c2 0x366e2708d9a9053) (w 0x36e61df80351bd5 0x36f649d8079114d 0x373649d8067131d 0x373e6248ceb0945))))) (q (q (q (q (w 0x37de26484d50791 0x2bea6e3c0151b8d 0x142408b833318f6 0x9840bb4c7b8d5e) (w 0x75c5dd42618dfa 0x37f63948b709777 0x2f4a705c50311a5 0x379c3514bd38bce)) (q (w 0x3abe22985909d27 0x30da760c5e70d81 0x1a1434586eb176a 0x361e4e58d869d87) (w 0x1bf2774c6d70d45 0x241a775c61d0662 0x255c4f78eed99ba 0x18c10582229de3))) (q (q (w 0x44006811e9de7 0x4841cd8b72823f 0x2dce0eb89f7092a 0x14f63d188150a79) (w 0x378277bc6030b41 0x6f40ae4de18232 0x11da0aec195032e 0x1d445dd83c9099e)) (q (w 0x1ffc23b4bbb83ae 0x3be65018a7109c2 0x11dc37580251b39 0x75c5018a7108f2) (w 0x1d0c3b480f89b3b 0x3f409e40f983ae 0x338e1588ce28ed3 0x3bee29585251371)))) (q (q (q (w 0x3bec47c85231211 0x3bf634384969df7 0x196a5c3cb8718e9 0x332277fc26504de) (w 0x91e32b865b048e 0x1baa527ca4f1869 0x9747374f01863a 0x2aec0b981750502)) (q (w 0x181456e41738326 0x75c2d285a307d6 0x340308e049577 0x1b4429687089c0b) (w 0x48c29b8a909cdf 0x48c29784969523 0x3c162ef80209e07 0x75c296853315b9))) (q (q (w 0x3c263948d5a9e0f 0x3c2e4bc86230ded 0x3c362b983e30add 0x325a61cc1d71871) (w 0x75c62d4c9783ae 0x2a560eb8a9498b7 0x2a3a1c1d70e85 0x75c3a3400b83ae)) (q (w 0x33de0eb8cf68e8f 0x1d223a8c1d70ea1 0x75c3a7474983ae 0x1e9e0eb87a68e9f) (w 0x1ea2639c1d718e5 0x75c3d247a983ae 0x1d360eb874c8f4b 0x3692118c1d70461))))))) (q (q (q (q (q (q (w 0x75c56e4da583ae 0x35860eb8d6095bb 0x1b120ebc1d71b01 0xa3c21b4d818bc2) (w 0x1fce3d18add0fe6 0x15cc786864f0812 0x3c3e13480050be2 0x18d43d48df70ae1)) (q (w 0x9a42f882910c9e 0x18c10582248c9f 0x3c4e61f82009e23 0x20843e58f0f06cd) (w 0x1c3c0d587b70f66 0x14ac38686d31666 0x37dc68947b3868a 0x269c39889a28f6f))) (q (q (w 0x1edc787c6c716b6 0x27d40d58da70c72 0x9a43d482e5000a 0x1c34369870f0be2) (w 0x90c2f583450a56 0xb9401087b30596 0x1ede1a2852b17b6 0x3c3a78ac5eb0041)) (q (w 0x14ac4fa8f15154a 0x3c5e3db83450356 0x11f278cc97313cd 0x1ea456e8df706fa) (w 0x1cc460289d103c2 0x1b1c31c863b1e32 0x27d438785f113f6 0xb9400286d31666)))) (q (q (q (w 0xd9c3e58a710e1a 0x1f540f083828e63 0x11ec3f48add004e 0x1cc431b86351e1a) (w 0x2ccc38785f113f6 0x1c3417280050da6 0x1f4441087cb14e2 0x78462d402786ce)) (q (w 0x3c3455289cd0e63 0x17841b387d11042 0x1edc78b80270bce 0x143698b330e1e) (w 0xb9401087b30596 0x14ac3868bdb0356 0x17a44f24027868a 0xb9c01380211b4e))) (q (q (w 0x3ec083898e8f6f 0x4fc0a081d50fab 0x159c0bc807b1e2f 0x2bc0ef88c71de6) (w 0x1d41508226815f 0x18bc05789e5114e 0x77c01388c70f6e 0xb9401087b30596)) (q (w 0x14ac3878bdb05ce 0xfc3a84027868a 0x5840708183030a 0xfc0c240af81e2) (w 0x3860a6803f8306 0x13ac07280f183ae 0x1e843bf8811015e 0x15cc78684090792))))) (q (q (q (q (w 0x1f243c585f10ade 0x231a057c7d11042 0xb9c463813f00f6 0x84172802701ba) (w 0x1ece3a787a689d7 0x1ede3a7879d0409 0x1eda3e8c0cb008a 0x60c0c380cd0082)) (q (w 0x3c2020c5bd0fa2 0x60a066c3c90efe 0x1de43b6814d025a 0x3c600287490e8e) (w 0x15cc78684090199 0x2034500878f1032 0x33607280f50be2 0x15bc2b984091bed))) (q (q (w 0x75c078878b1032 0x39407a80050be2 0x3c343f940f181ee 0x10c0c3412d8ae6) (w 0xdf42eb80450b8e 0x1eb46fb84770082 0x5343bd877f0fbe 0x1e3c5388b31007e)) (q (w 0x4b4412881b1032 0x18e413485f10356 0x3d435d868101e2 0x1b4c00280f701ca) (w 0x1c3c0d58b330e1a 0xfe1a2852b13f6 0x53414780a10309 0x1d943bc87a50f1e)))) (q (q (q (w 0x11c0968749104a 0xfc5c58497081e 0x3d413485f113f6 0x1406680f701ca) (w 0x1c3c599870d0da6 0xfe1a2852b0356 0x1e3c3be80e10e9d 0x193c14888250f4e)) (q (w 0x3d407280f7007e 0x1b4c59985f10356 0x1c3c13480050e1a 0x125a01fc52b068a) (w 0x17ac78740418252 0x2bc1b3803f1b4e 0x6ac17280050042 0x1b4c59989f50e1e))) (q (q (w 0x9c1a2852b0e1a 0x17ac765402789d6 0x135c4b988c8807f 0xb9478a8b5b1172) (w 0x9c44488210ade 0x19e2021c52b0356 0xdc1cb8b3d07f2 0xf04352873d040e)) (q (w 0x2b2c36382250786 0x2d6c3e6807b007e 0x159c38185730856 0x20841b382870042) (w 0x3c54021852b1112 0xd14013888b0fa6 0x96404b40438356 0x304019816d07f6)))))) (q (q (q (q (q (w 0x2b478b813f0786 0x231a050c8c70ace 0x1e5c09f40af9d3e 0xe8c4da8b8b0d16) (w 0x81c05080af0732 0x1ec113822503be 0x19e2050c8c71e22 0x10ac05040af8c92)) (q (w 0x1d6c29581790ae6 0x2224410888516d6 0x10c0108367050e 0x222c3e982e505ce) (w 0x2860d58345004e 0x17a44f2865500f9 0x178c4e7888313fa 0x27941018d1e819b))) (q (q (w 0x173403d85e9043a 0x178c4e780cd03be 0x15cc1438885106e 0x8402188c70142) (w 0x20841b382e705ca 0x9c44588890fa6 0x9e0d5852b068a 0x34f434d820705bd)) (q (w 0x81c11f40438dfe 0x28634d86db05be 0x33612d82510cf1 0x164c31785cf19a9) (w 0x16c3a1876081c3 0x3c603a814080b7 0x1e64102416d8392 0x178460244eb8f4a)))) (q (q (q (w 0x175e2918d128b7b 0x193e28d84c91be9 0x263c32ac0630281 0x111c33a47619272) (w 0xb0407c47658c36 0x166406580470f62 0x12544fb802502c6 0x11e423b86eb0dce)) (q (w 0x22145388a0316d6 0x1b2c64e8ee11106 0x58e291845d000a 0x3762160c7510791) (w 0x11bc250476d836a 0x135c37f88c88ef3 0x1b64287477d898e 0x2d0a3bfc6f90dfa))) (q (q (w 0x101c32b478b8d36 0x217450d86350e12 0x2aca3cbc86510a2 0x8e419b47478e8e) (w 0x32c07c47b78466 0x148428d87e88fa3 0x20461038b9e8fbf 0x262a412c2e105ba)) (q (w 0x1c8a408c2e11022 0x135c7364ab3963a 0xe3408784869687 0x121c01483ba973f) (w 0x48c24b4d1f871a 0x5044614dd98a6e 0x3c5e08488c29e1f 0x26a78cc693094d))))) (q (q (q (q (w 0x1b2c5084f1b8866 0xe2c35985ae9e3b 0x2cea78fc5fb0bee 0x14c462d4b3b8c5e) (w 0x248a790c70b13ea 0x119c3514f238732 0x1adc15885fb0bfa 0x3c9e30086589e4b)) (q (w 0x3ca607e810d0f8d 0x4fa795c0ff06e9 0x114c1534f2d81fe 0xd544804f2f8782) (w 0x17f428c85250e46 0x3541ba4f318bf2 0x3ec1ba4f33806a 0x3cd60e4813b020e))) (q (q (w 0x2279bc2e712a1 0x2a842d84f398562 0x17dc11e823b1396 0x3c5c4714f3b8bf6) (w 0x1abc23388929e2f 0x2cd42504f3d89f6 0x3cbe4cb8f2e9e7f 0x25427a0c2e712d1)) (q (w 0x3cea7a1cf411526 0x168a79dc9cb0d6a 0x272a7a2c249049e 0x5d278fc5d11e3e) (w 0xb94461418d831a 0x1aac17289509e8f 0x2cee2e78b3a9e93 0x88a7a5cb030d89)))) (q (q (q (w 0x29027a6c06f03e2 0xc7c61b84e51d86 0x3d0c7a589da9483 0xcec62086c49e97) (w 0x3d4603b83c09e9f 0x3c5a7a9c31d15b9 0x17ac4ed4f17836a 0x3d0e7a589371e86)) (q (w 0x3c3e0cc81b91e1d 0x3d2e36684cf0dcd 0x83a7aac5eb126d 0x128a10bc04d042e) (w 0x8442d84f5780a6 0x3d0c2fd85f70432 0xe647974f598d66 0x1af442e8b311226))) (q (q (w 0x8ec10b8203046e 0x272c7a182191e3e 0xd9a797c9371eb2 0x354c39086e50676) (w 0x93425583ed0a32 0x16942d0809b0ae6 0xf041bd842b0ce6 0xa1c4c185f9077e)) (q (w 0x21a43e98593042e 0x219c410885f13fa 0x244c1cc8ca9081e 0x3c7c35e885d1662) (w 0x24dc7ac89cb0432 0x228c0dd8f430406 0x192c4b48f2f137e 0x278c11b823b054e)))))))))) (q (q (q (w 0x14fc24887b08dcb 0x205417b82f5067a 0xc243d18add06ce 0x26c2b98ac10956) (w 0xa1c4c185ed0bfa 0x219c41088690fa6 0x18cc207886510a2 0x18141e0842b1952)) (q (w 0x217c4fe85a10c06 0xdec5f989df0d5e 0xe6411d8217077e 0x1af442e8b311226) (w 0x3c7c4b48f2f137e 0x275c7a182030432 0x272c2c986e50542 0x26fc78789371eb2))) (w 0x8ec10b89691e5e 0x4919e86 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,959366238378950809),(5,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,168),(19,4685909879624235917343),(22,13221699717),(24,125355601207437),(31,1121493075581239449),(32,12617996332616565121031),(33,5132053815798301307217706384433309),(34,1612345847780139015),(37,14429528199),(40,73753035317174659844440212),(45,2435051291319650533380),(54,127557107327109),(62,1603343596999450660),(66,111225344855152483302244369),(67,15089778950056423038980),(77,4464580493531446640672),(78,279807093712985204192258031633),(79,25233924197),(80,1139548710138904745),(82,72845455265533977341075596),(84,67102983767833649421090950),(87,628946386445513113324024627374),(88,38387896215219308503482400),(102,8892402627796626940069),(105,130869245464505973024653331),(112,4685981957011764920358),(120,92919471218833),(124,163423802254450952530827460612),(143,954862087519248519),(150,32154285007306824286073148460228420721737407512608),(174,549711270910478344306996428942),(177,2576175537922770207514964557209624),(181,837758051981418645),(182,92919269892241),(185,4746633559128757341112566428147860),(198,552187755488861408068214431892),(233,125908847075538),(235,15089819494550180372486),(236,15827743316089401245725),(237,136905574195369),(238,77380587593332632860598448),(243,1315079681447600132),(244,1315106069726666756),(251,99517413433477),(252,307042983687519092713074475045),(255,309514329740872988338164072470),(258,161631296610310),(267,97318457368713),(280,1769972931565568044),(291,500916249433740747871160036878566971506754),(304,5192923328738667914020240177209492),(317,75564874335441879278280851),(318,122057536045215),(322,16108085391),(333,9445881521099398045855),(343,1819486138784964626),(352,262470492037476332790507159556),(359,103366241058964),(363,1556661),(364,125906229428372),(374,10268868641),(381,4464580493531580858400),(384,3969701444003846685828913103337775464681340994),(386,38387896287284599928373328),(403,117268165960611931365933084),(406,1139539361270186141),(423,77380661348778229326250143),(427,314466089639706037113791438870),(431,38388006895679902000398401),(436,80273342496835),(440,9003038028203050606740),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(448,1747442840008957956),(449,1459221259950268420),(459,1026937276964839556),(462,125906229469332),(464,1468220762757849094),(468,117661570228358),(474,15237506058023544078358),(484,15053020595190753755202),(486,112709740839044),(489,113809252466820),(492,120406322233476),(494,1098999269653364805),(511,138554573168781),(532,37782510954693660795731990),(560,1098999269787607236),(576,9445818463007429894320),(579,120960574849172),(582,9445872506202152935572),(584,1058463022299725945),(598,1531276106215890964),(601,126035018123768025208995866),(622,37783396443450693290033181),(629,3910970977696532979718),(643,117111746961556),(648,1135030266232471708),(651,139100368904345),(655,12986944727088862855199),(670,2555846082366163931527589801771038),(699,1013432526537171092),(714,1153054010859307168),(723,9445881512302029979820),(726,38388006882168002063015965),(729,1062977070777794724),(731,7707919833346148010728638538022972),(732,131401304367238),(734,16711983273),(747,314466089824205014045408100372),(751,11342708889),(775,33853944789819434383802372),(776,13429788193594314162220),(777,13429788191944442740780),(787,1080994217999302828),(788,125359158239381),(789,5192920853161189796119410466226348),(799,13503584177088541343790),(803,131957436039342),(804,139654017433774),(807,29319808824936074953621524),(810,92919471218823),(838,1927607717301207090),(840,124806717800596),(863,1121530463808979169),(874,14905536733288342437946),(887,1616862093402554430),(889,125906229502109),(894,1153060608667254972),(896,1148536116574019782),(908,134152565792805),(920,2576140872881181199774842356146213),(929,1751936540138848260),(930,12544222866021097381908),(931,19948382936384840604368900),(932,1787965337157812228),(933,1896066026362781716),(934,1751958533056086060),(935,1823994134176776196),(936,1842008532686258180),(937,945855437886095507),(938,15385147558010427047996),(939,38386973855493776128655380),(940,11400650838089163833364),(941,3547445),(942,1711437685778645084),(943,1032561983153050853043941572626),(944,74959636536266184971141240),(945,950343643813716100),(946,9445872508952140120269),(947,1801471740275482642),(948,99516540985491),(949,991299),(950,12987070831177568362525),(951,3252503),(953,3350807),(954,227806659927586938473215590408),(955,3547417),(956,14899929235),(958,5071206586985648889196275609280536),(959,5192923329947888899567644306800796),(960,14430150791),(961,1031423832416821381),(962,2793757),(963,1728702),(964,3547421),(965,1153060608667254963),(967,3547423),(968,3252517),(970,3350821),(971,113945944521174806136946767),(972,3252519),(973,3285287),(975,3350823),(976,14352044320389790793794),(977,14499618272979467206722),(978,1783483730447679532),(979,1819512527466643500),(980,1842030525603495980),(982,14794766178158820032578),(983,14942340130748496445506),(984,1878068121400131634),(985,262463237744553761983627837444),(986,9445818460800285515857),(987,103915929854108),(988,1135032458544029763),(989,279807698175895011507852148768),(990,3187015),(991,1032479775865302696979031826468),(995,129202415255684),(998,2040037),(1000,163423802254450953630540414980),(1001,3547457),(1002,9150292209824074612856),(1004,3252551),(1005,12987196960004882792528),(1007,119687567288493311217205314),(1009,3318097),(1010,118211661340804),(1011,80273342496875),(1012,14610298737421724516418),(1013,92368775725188),(1014,1026900988382969956),(1015,954843394345042004),(1017,152464114477142015958780054190553332850734),(1018,80273342496832),(1020,2941269),(1021,140754200363237),(1023,14020088513049064480837),(1025,104463805612056),(1027,9335151503865624019122),(1029,3514711),(1031,1134987379439861884),(1032,1148546560592019625),(1035,1143994578694602878),(1040,3514721),(1041,1098981675319402643),(1042,128655612543145),(1044,15385052987366054699085),(1045,3449189),(1046,3481957),(1047,8560140525649903517832),(1049,3121511),(1051,3449191),(1052,3481959),(1054,1080944183911415920),(1058,963850593599782998),(1063,34156213174255431224524838),(1064,3481969),(1065,10738671749),(1066,1860053722890649650),(1067,684627416702812184),(1068,1008886589873487968),(1069,810728206269186100),(1072,25569468520),(1073,12544348966810663952413),(1077,657604719426961424),(1078,4686022487208448499743),(1079,9408979020803848446100),(1081,3023201),(1082,1139534415078260870),(1087,3137877),(1088,1085493419378909320),(1097,1098999269653364869),(1100,77078319244940828349309135),(1101,981901280825409620),(1110,1616862093402579038),(1111,1121517267790217349),(1114,1148557009912430780),(1115,1117012568181407864),(1131,1085493419378278533),(1145,815235655193903188),(1146,711649014467035166),(1157,1121517267924459668),(1158,990910129817165977),(1159,1148550411231920335),(1160,5192923329040936262423041348542620),(1161,1612355193830686758),(1162,1612355194434920486),(1163,1612355193830301703),(1164,9445872508951535780027),(1165,544996035031482406),(1166,9408979020804116619421),(1167,77380587633871626576560285),(1168,1031427681311695017),(1169,1612358493171130438),(1172,1148555905836744852),(1173,76171329462079008497959060),(1180,761196308493181061),(1186,9408893443614701092999),(1198,115465624213973144286568542),(1209,16980582632),(1210,77380587633871627382128813),(1212,633901773896676373164203933900),(1213,1076487868653371588),(1214,5192923329948036532075826305982661),(1215,9408979025203169960124),(1216,1080968925809049744),(1218,77078356133923176916361426),(1219,1031423831812808851),(1220,29319919496391666742583325),(1221,140203437473964),(1223,1116972980930379896),(1225,1724948484660625468),(1227,1085491218543353992),(1272,1540284404713799759),(1273,846776247090651269),(1274,1720444885033271358),(1275,1540282755446382614),(1276,2535603289564073879868234038550560),(1277,1720444882952806462),(1278,3416421),(1279,279807698323500494243930701892),(1280,3383639),(1281,3416445),(1282,37783433305411993916112928),(1283,37783433354953239219109920),(1284,37783433323428041827393568),(1285,16040476847),(1286,1153061709319389359),(1287,77380661434354322854609053),(1288,1720444884832100414),(1289,1153061708313116883),(1290,1148557009912430812),(1291,9445881522748330311893),(1292,1531274456680013844),(1293,3383679),(1294,3137917),(1295,1715941285204574270),(1296,12986944727638283100185),(1297,38388006873161902319960095),(1298,14899929295),(1299,15101255887),(1300,117112082702469),(1301,3121521),(1302,309521886228302930912586989648),(1303,8191336257910083821710),(1304,134702322122872),(1305,1157562001754161216),(1306,123705729687688),(1307,1612349146718314566),(1308,3137913),(1309,990909030104211609),(1310,1535784654115225638),(1311,3468402264857574031380),(1312,309521885674788004414347255828),(1313,12580972226334580670496),(1314,1157494381789249600),(1315,12950091770787864870978),(1316,9445881522748867182780),(1317,38386973855493775927328800),(1318,3137889),(1319,38387896287278551943217184),(1320,28412966877263664068984852),(1321,3468379745758919294996),(1322,140754200363221),(1323,140204444549345),(1324,9150598458997050638366),(1325,9408979012007419617453),(1326,38388006945224996063715360),(1327,140202162667679),(1328,6641395367373124829214),(1329,240188780329896536974230421536),(1330,689125516221349918),(1331,1540285504695230534),(1332,17114120351),(1333,140204444647665),(1334,17181909161),(1335,17114218655),(1336,3416405),(1337,2892117),(1338,128101158518848),(1339,15637184576),(1340,9003074083391570215081),(1341,801728155047936024),(1342,801724305011621912),(1343,29319661241973535297241117),(1344,29319919527919614859722784),(1345,6567608391626700038167),(1346,1720444885033402462),(1347,1927609368179343420),(1348,17181942009),(1349,3449173),(1350,1866192158128120523177374324523020),(1351,123709488251039),(1352,115465033918161135172050969),(1353,1482918),(1354,484579372508127609298420768501293839138852),(1355,1099002018432434381),(1356,1720444885033402430),(1357,9445881522748867313852),(1358,14899929223),(1359,140202162249863),(1360,6863004042621361627236),(1361,140202833797255),(1362,314470925601171357020625174560),(1363,9408979022453115945148),(1364,1026943868463816800),(1365,76473782561672966145056988),(1366,716156462518763548),(1367,689125514073587740),(1368,4686036006804832878630),(1369,9408965508356302946476),(1370,17181909233),(1371,689132662241525788),(1372,120960574922900),(1373,3969686470582679748221268326546125840978395172),(1374,76473782561661419192287373),(1375,1153054010859290784),(1376,4103816276144165912669568846023497614201585696),(1377,9445872513900143747292),(1378,1121524414750015666),(1379,3023207),(1380,136905640345652),(1381,16712106153),(1382,9150274193224595308596),(1383,9445872508951536042172),(1384,117110136316040),(1385,139104663568468),(1386,139104663273524),(1387,9371635122109512581172),(1388,13171484234767120597040),(1389,8855126288044705611828),(1390,262470492037476332793191841836),(1391,139104663568436),(1392,11946762375),(1393,139100368904339),(1394,1098995419684708499),(1395,118210855846020),(1396,846776247359185044),(1397,1458239),(1398,136904768676038),(1399,136904768675975),(1400,1098999269787607188),(1401,8560185559446818193543),(1402,12752068743),(1403,1556627),(1404,891805644482478215),(1405,9445872513898734067869),(1406,633901773675270397285614624942),(1407,716158662683558024),(1408,1720444884227964990),(1409,2007206),(1410,1139527817807241364),(1411,134153036538004),(1412,127557107761288),(1413,1053947328648847525),(1414,9445872508950931939516),(1415,9445872508949925167261),(1416,1139514621720789020),(1417,257522057164249056065618214932),(1418,14430126215),(1419,8855464059666629992472),(1420,139100368904340),(1421,12752117929),(1422,140203437580460),(1423,3514709),(1424,14430027955),(1425,725165861937872960),(1426,37782510954692559136620573),(1427,725165861937872926),(1428,3449209),(1429,4464580490782332067860),(1430,1013396238090010760),(1431,123709488152735),(1432,3383655),(1433,1720444883154198590),(1434,1728678),(1435,9335052421375286984858),(1436,9445872500154973159629),(1437,4686036006804832895024),(1438,139654017376430),(1439,77380144857964063808397509),(1440,77077876482516023896047752),(1441,106390084249006641368277023),(1442,22885113960),(1443,4464580486933705687060),(1444,14093884487197442760766),(1445,8892375573760652378248),(1446,77380144848956864553394345),(1447,77380587593332631719485609),(1448,1153061708782878910),(1449,9445818464102981640328),(1450,4612231011163079073852),(1451,14020088508101866258492),(1452,14020097521897922011165),(1453,16712007893),(1454,87971199090833),(1455,38388007008281438160666684),(1456,2535581005434108737882547498123296),(1457,10268770325),(1458,125908376821907),(1459,1044961022799683748),(1460,711652310518341665),(1461,3449175),(1462,3137879),(1463,1724930340168548422),(1464,1153061709319880926),(1465,3813571724292565617875465987345625746172329988),(1466,1044949475913965721),(1467,5111771407403575510474127448834244),(1468,76171182140357687318487176),(1469,1139539361270243502),(1470,1044943978355556433),(1471,1148548761762906291),(1472,106390158035979087915786269),(1473,37783433305410893599178784),(1474,262473514794756239832709087236),(1475,7708197100478707265419444872511524),(1476,136901345706132),(1477,12618144956902162448454),(1478,1589821251701588036),(1479,1139531116677685405),(1480,76473561146694288360972484),(1481,11806767423241975103520),(1482,13209192872247667769350),(1483,9408938480160461963411),(1484,1099006964086857876),(1485,1724931989905834064),(1486,3121495),(1487,120960574496901),(1488,139100368904325),(1489,12544222866021097578525),(1490,140754200363189),(1491,1711437685778513980),(1492,1535780805556273184),(1493,9445818464106941382829),(1494,5192920853161189796119410466488524),(1495,1153054010859307228),(1496,12987016787982039646225),(1497,810733700538114069),(1498,3121493),(1499,114860497212360430753120276),(1500,134153036538020),(1501,3791296842547965798877896812522907600360095748),(1502,37783433282889047305846804),(1503,37783433354950489835978772),(1504,13134635782615975370820),(1505,1053946228801650845),(1506,851279847052804124),(1507,1711436584052219964),(1508,87421443276945),(1509,1157562001888608368),(1510,9408830389920510238877),(1511,1098981675319574661),(1512,1098977826827509908),(1513,139104932995241),(1514,8560081976655388778629),(1515,9335097462319832473764),(1516,85768416796697),(1517,1720444882952634419),(1518,12986944728738130296861),(1519,1482815),(1520,1153061709319880894),(1521,1148555359906676895),(1522,2007230),(1523,120960574529669),(1524,1126034062429560979),(1525,7748434239113395339411),(1526,117108659953811),(1527,36573843403010710727557149),(1528,38386973832974677473402909),(1529,4612231016111485501508),(1530,87421443252360),(1531,77077212210583682084364422),(1532,15385156568508619440178),(1533,14020088513050473963612),(1534,14899929301),(1535,14020088513050473570349),(1536,14130777965448451899423),(1537,29319845718422572300247071),(1538,16712007909),(1539,2555846082063747991168796903096350),(1540,113262449524879),(1541,92919471218836),(1542,96718234826099057001496593),(1543,702630265642000437),(1544,140200550858782),(1545,16443490519),(1546,16712007861),(1547,15790975944126590918748),(1548,1031427680908943508),(1549,38388006967749042185682992),(1550,8302025743298779676831),(1551,9224471039423098011795),(1552,761195758737367188),(1553,14093884496542821785631),(1554,1535796200598110268),(1555,37783433282890147018801172),(1556,113260906135695),(1557,1031445275242807492),(1558,9298257990976441385108),(1559,12544348967910376710169),(1560,17181909173),(1561,12617964804669589102613),(1562,1720444884832100446),(1563,12544348966810663755796),(1564,2150128559605231334346751075393563),(1565,3137895),(1566,17181909205),(1567,139650795937950),(1568,16443228326),(1569,2535581006341135292622127065735221),(1570,122407650373614628820762655),(1571,123709756727494),(1572,14430027923),(1573,15975024496765919461384),(1574,37783433251362199170162708),(1575,38388006841633956014825492),(1576,38388006850642804537008153),(1577,1556667),(1578,87971467567237),(1579,13356122247),(1580,99515734925349),(1581,38387490355314592152240172),(1582,118211594305704),(1583,14161346694),(1584,1612380483202383970),(1585,91819959591047),(1586,8301989695258294026393),(1587,9445881516150522241214),(1588,13171484235866900856880),(1589,1612356293946572870),(1590,1153060607928934560),(1591,12581165904211053658180),(1592,703177750965524787600768081940),(1593,3189150858733424164177580376726053472253952017),(1594,14020088513050473963580),(1595,1720497666020860029),(1596,1458215),(1597,1153060607123431581),(1598,4686036011203080978492),(1599,23019331688),(1600,25703686248),(1601,4464580491881843671062),(1602,4464580491881843695638),(1603,4686036011203080994878),(1604,87421443252359),(1605,9445872513900143747260),(1606,1080980467325198420),(1607,38388007003775639040278559),(1608,959382182505652377),(1609,124807187701924),(1610,9445818464106740195504),(1611,3166850113202627131669033295454382120826470417),(1612,140202833797318),(1613,99516541018265),(1614,38388006954232195318456352),(1615,38388006873161902521286687),(1616,14020088513048594579485),(1617,1031423832416747653),(1618,1482927),(1619,1139548710138978476),(1620,1612349146718314534),(1621,37783396443444095414935572),(1622,37783396443445195127889940),(1623,140202833797330),(1624,27918278760),(1625,314470925342916938888374386719),(1626,1359935),(1627,516135),(1628,1080962875139153972),(1629,13577375657532561621040),(1630,38388006850642804872568861),(1631,9482639885309171630216),(1632,1031423831812767891),(1633,14130498728526183006240),(1634,11946737727),(1635,140203437498540),(1636,307042076661112988414421516332),(1637,38388006850641155605127190),(1638,1144048461475651732),(1639,9445881522748195840181),(1640,36573843403009611350540319),(1641,6494006103054195196039),(1642,38387453524888936023310374),(1643,314474552120375782775898505247),(1644,14093884498192089227295),(1645,9445881516150320775340),(1646,17114243231),(1647,136901815607460),(1648,16712081633),(1649,117110136447109),(1650,1139510222869659781),(1651,8855464092651978825812),(1652,810733703222796349),(1653,116009819324548),(1654,9445818456959444811983),(1655,8634035592734449189021),(1656,633901773896662859063968047278),(1657,564567155771003225575670390932),(1658,126035128867289459990429732),(1659,262468981064678267941168398340),(1660,711647912471830561),(1661,1032498818955718821412696924228),(1662,1153061709319749822),(1663,11342651540),(1664,123314603042287727034376258),(1665,968373436022988947),(1666,968373436358566035),(1667,38386973864499874327928857),(1668,38388006895683750760792096),(1669,4685909893919564873760),(1670,1531277205727518788),(1671,12987079838376621506589),(1672,12987079838376621940768),(1673,314466089898014508338383159316),(1674,77078171589914098054824056),(1675,124826092371712337643085874),(1676,9445872510600199241915),(1677,1026918033095172228),(1678,887303695062114436),(1679,990909029970133125),(1680,8560149533948669903012),(1681,936862535100989575),(1682,77380587633871627382005948),(1683,139102516822221),(1684,9150589481488032718968),(1685,626470506219350395132292153520),(1686,119860593524800),(1687,1144034165945630846),(1688,13577871053491706593360),(1689,435807185773826451725500874887),(1690,14093884496543291498527),(1691,118208238657671),(1692,125908377288852),(1693,13577375657532561621072),(1694,626471413061316077540284399773),(1695,12987070831176964505632),(1696,208924121587772),(1697,14020097521898996146236),(1698,940910600596194861120471334972),(1699,208915598762076),(1700,118211393142943),(1701,1711436584052031547),(1702,1711436584052023325),(1703,1720444884831576111),(1704,186923151433795),(1705,307042983687519092713074475052),(1706,479138177930515798609932275562850868928544),(1707,277330608654923736974124138512),(1708,1148557009375576286),(1709,1153061709319749791),(1710,1603340298196131876),(1711,1148557009375445182),(1712,32038858743756181790359570),(1713,1139542110049312935),(1714,15385147564608570695757),(1715,1711436584052072507),(1716,1603340847951945796),(1717,1612345847981678639),(1718,13208337185019731238982),(1719,108211847831765446487040032),(1720,210015244607582),(1721,1720444882952659003),(1722,1157565308946219072),(1723,1157494381789184064),(1724,107598235323386772811522116),(1725,134702322122836),(1726,1612345847981465607),(1727,8892375587506359509128),(1728,136905574097065),(1729,940942028867007175288410374204),(1730,108312969494662),(1731,1026940575633997924),(1732,1720480069539807326),(1733,14430027871),(1734,14899929267),(1735,14429184071),(1736,1720444884026376251),(1737,1098994319703179412),(1738,9408979020804452499637),(1739,9408979020803512697013),(1740,8634058129426028748932),(1741,14021056788617746849869),(1742,38091780385586974664184160368549709326000882597894),(1743,1148557009375109293),(1744,981902380337037398),(1745,1148548762098712766),(1746,519972560299795235629690440237428496515116),(1747,14093884491595690549279),(1748,9335169515514481582200),(1749,9335151509363249086651),(1750,9150553446643297149048),(1751,9445881505704490705103),(1752,14899929159),(1753,15385147560759206117436),(1754,1117025213370474616),(1755,5192923331156999159598113203921016),(1756,8560316187477793742984),(1757,9445881516149314142367),(1758,136348636741648),(1759,122060220711059),(1760,38388006895683750760775712),(1761,38388006895682649101434911),(1762,9372067511108141121694),(1763,8634058124478226407589),(1764,122408425186410819356295234),(1765,119688342092277903713206338),(1766,1116972981131706488),(1767,118210788925572),(1768,17181909221),(1769,1585388571379613728),(1770,12987070831177568526368),(1771,314474552489441282384118153236),(1772,12618144951404268347417),(1773,140753260757118),(1774,1130537659036631188),(1775,8276094662233603991440655548694560),(1776,959376134184804486),(1777,118211795656837),(1778,1044949476517675141),(1779,1868003),(1780,1711436585126035547),(1781,8560316187477793636484),(1782,127557309087877),(1783,8560316187478465282246),(1784,9002970490152766840979),(1785,1589821251701587988),(1786,29319919527918515347783700),(1787,123314344747336099095494722),(1788,9445881521099331322062),(1789,9445881522748598763726),(1790,1148557009174143198),(1791,14430027942),(1792,118211661054084),(1793,38387896273767753061204000),(1794,68916594074382001775976583),(1795,981897982155882520),(1796,9445881522748665798861),(1797,1139534415614443548),(1798,1787984030600568836),(1799,12544348966810663755801),(1800,117110136324243),(1801,1468220762757849127),(1802,1612345847780614223),(1803,104465551450281),(1804,140202431144134),(1805,1315111018065862660),(1806,12544240884268098854917),(1807,5172564151737207329654653166518310),(1808,23690420328),(1809,4464580493531580956704),(1810,14020088513050138124341),(1811,12986944728738130567197),(1812,1153045213557817503),(1813,77380661420845721116459182),(1814,16980582625),(1815,14130768977492731273276),(1816,140204444623080),(1817,140204444647649),(1818,1053966022494265479),(1819,122609909424262),(1820,314466089897982970494594555924),(1821,959370086871089300),(1822,139100838862996),(1823,29319661241973536102719517),(1824,99516540985477),(1825,77380144830940816776732848),(1826,11946500231),(1827,97867273543815),(1828,10738671751),(1829,1535779155819012118),(1830,9445881522748464644268),(1831,29319919527919614859411478),(1832,1032473428562000832011971362869),(1833,16980582641),(1834,14093884491595489222687),(1835,12986944724889504325663),(1836,11946811551),(1837,16040575151),(1838,27649843304),(1839,8154005873315648618528),(1840,140204444623077),(1841,9445746397715132317841),(1842,14430126287),(1843,761195758468890769),(1844,1148557009912316094),(1845,1098995421161300116),(1846,12986944728738600329247),(1847,1720444884026613847),(1848,123705595469972),(1849,968389929100058758),(1850,633901773896676369865131942062),(1851,9445881507353287975057),(1852,1080994217999245484),(1853,16711852201),(1854,125908847091925),(1855,9002826357370961207429),(1856,139102651064525),(1857,1139528917520195737),(1858,123706400825497),(1859,16846143703),(1860,125908847075476),(1861,9445881507354093740240),(1862,1098999269652856979),(1863,77380144857966262831538351),(1864,1085493419378417797),(1865,1126034062563754162),(1866,1148557009375502556),(1867,1013394038731186312),(1868,37783433305411992103944221),(1869,9408852908469007302810),(1870,1153061706366836926),(1871,1044949476048183449),(1872,1031423832416788613),(1873,14899962071),(1874,16711590057),(1875,136905372737705),(1876,125908511531156),(1877,38387453493361538668937248),(1878,9187469458837173674137),(1879,1153045214430232721),(1880,9445881516150992003248),(1881,14430126175),(1882,1085493418707820751),(1883,7933032305682778628231),(1884,1360019),(1885,1085495068646211720),(1886,12986944727638752878617),(1887,37783396443450692686463044),(1888,1153058410181042345),(1889,37782326446705681365180436),(1890,38388007003775639375847453),(1891,13503584177088541343783),(1892,4686022500404802945118),(1893,1044931881915941017),(1894,17114833145),(1895,24093073512),(1896,1139510222869700741),(1897,9335178535359059173437),(1898,75564874335441879278198931),(1899,1103479775576621203),(1900,846776246755074181),(1901,11342651413),(1902,1720497661725851761),(1903,1148554810553598177),(1904,14093884498193632993367),(1905,12544348973408069525524),(1906,5111771407403501709985380635541640),(1907,761196308224704647),(1908,9408979022453182972082),(1909,9445872508950931742893),(1910,1148556455592296478),(1911,8560081978854747472005),(1912,1134976383651840030),(1913,1044928033289609351),(1914,12752216230),(1915,107598567378292548068548676),(1916,15385147574503101579341),(1917,1144031963700273247),(1918,1540285504695230486),(1919,13577312602188096593959),(1920,14020088513049064382509),(1921,12617982821817683009561),(1922,1310873),(1923,2576128491667288936085707345477676),(1924,1148557008301703327),(1925,633901773896676373163666931885),(1926,1585320401457225760),(1928,1044931881915850887),(1929,76775202121113060097900676),(1930,2040041),(1931,71031070294803822026170392),(1932,134705074331846),(1933,36574175475930884628283409),(1934,1720444885033427006),(1935,1058473470076067945),(1936,63473212974271281556346314211920805919),(1937,1612398076529352805),(1938,129207046414517),(1939,111225787599531549473415216),(1940,1058445428503257222),(1941,7859209275848755560580),(1942,117108257218696),(1944,1148547104106078295),(1945,896324638145159302),(1946,7342511290600270135430),(1947,129204696850497),(1948,117110136406169),(1949,1058473467928977508),(1950,1139534415213011077),(1951,14899929254),(1952,15771574325),(1953,1925286),(1954,13134550210374361653293),(1955,129202817343541),(1956,1121531013160771609),(1957,1711436585126027349),(1958,8560104494653659881605),(1959,136904768274495),(1960,1044949476048052369),(1961,20771337592410081520240230993746149422),(1962,16712032489),(1963,118211594215559),(1964,1058471820809085097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316c6a9830f06cd 0x93425583ed0e0e 0x16942d0809b0ae6 0xefc1e0837b0856) (w 0x85c14389830376 0x21a43e985930476 0x219c410885f13fa 0x228c48983990c72)) (q (w 0x32a431789d70542 0x25a435e885d1662 0x3d0c10182191e3e 0x24dc2488f591396) (w 0xfb44cb89be87db 0x244c317839913ae 0x1af442e8b311952 0x3d6478f89cb0922))) (q (q (w 0x85c10189370432 0x83a1f6c23b1e86 0xe644cb82a31c0a 0xf4411b85971226) (w 0x8ec7a182170406 0x25a2151c45107da 0x3cec79b43d185d6 0x17342e88491926e)) (q (w 0x114c10c83c08a7f 0x8dc15182a7054a 0x244c1cc823b042e 0x17447678f430406) (w 0x86417389511e76 0xa8e4b480211e86 0x8dc10c85db0549 0x26fa152cf430476)))) (q (q (q (w 0xa9424842a38546 0x2b72152c9690b2e 0x1f7c2b542a78c66 0x244c1cc83be8923) (w 0x174435e885d1662 0x86410182a51396 0xdec11d8f43042e 0xc2435889df1b66)) (q (w 0xac479482cf05aa 0x8444a888c30416 0x217c01082e705d6 0xa944e585d10d7a) (w 0x25a41f689a10546 0x30544ed42a39e86 0xa967a182190546 0xd621f6c1b91e2d))) (q (q (w 0x2f9425087170316 0x8f436281410d26 0x3d0c10c823b042e 0x4fa2f6c2a313b6) (w 0x2d6c11d82171b72 0xf5c10585ed0752 0x276c7a182190b7a 0xa8c4ed86c70546)) (q (w 0x25a47a38f430432 0x85e49b82a512a2 0x128210cc6cb0dd1 0x1a4c34a82dd0e2e) (w 0x1f40ef803e8547 0x180437688771056 0x25cc4ef8319042e 0x1f344e542a592d2))))) (q (q (q (q (w 0x30544a88021054a 0x2d6c4eb89a109ae 0x25cc4ef86c70e56 0x148c25089b0854b) (w 0x2f9419d870d0a32 0x21c450d86c50d26 0x2d6c4d084d7174e 0x1b2c60a89510632)) (q (w 0x277c4b482a513c6 0x80c7a742a592e6 0x21c450d8ab11e3a 0x1cb44f186cb18ea) (w 0x25a460a89510632 0xa944df873713ae 0xa96363897313be 0xa961528c051395))) (q (q (w 0x1b122f6c1df044d 0xa9446189691e92 0x1b962658c5a854b 0x1c2a383c33b1e39) (w 0x205631786cb1c5e 0x28424b9c5230ad5 0x221c63a865906ba 0x2cc441c8a031096)) (q (w 0x1b2c3178601106a 0x260e3668adc86bb 0x2b72152cf550549 0x30d24e5c6050c06) (w 0x15c1124b6f96de 0x169470d85a09c0b 0x149c31c87089c5f 0x1e4e3c981e69e1f)))) (q (q (q (w 0x244a78bc74d107d 0x1abc5784f1f873e 0xa941e889da95e3 0x20a432e43d19186) (w 0x114c2c448c38c06 0x32140988b2a9e5f 0x48409287509e77 0x260e36789829e87)) (q (w 0x3d1e36783110dd1 0x15827a4c6cb1869 0x17f438e8ddb06aa 0x278c1ed83d70bf2) (w 0xf6e26b8e2287af 0x17e42fe87290e35 0x148c79889e29bb7 0x1b9c1f186569e63))) (q (q (w 0x214442f8a030c0e 0xcfc3d34f4f90ca 0x31ac5084f558686 0x3be622e8ef89eb3) (w 0x16ca7adc2010439 0x3ca27aec3b1075a 0xf4409e814100c6 0x7141ac82d69ebf)) (q (w 0xf4411e823b1ebe 0x172211dc0210e06 0x25427b0c2e10406 0x276c11d89519e82) (w 0x376a11dc9bf054a 0x1ac437b83d10aee 0x15de39485fd0bee 0x4fc19c8213059d)))))) (q (q (q (q (q (w 0x72c1058f290aee 0x8f411b8f5f05be 0x26fc01082b107a2 0x276c4a8823b13c6) (w 0x6ec4514237854a 0x8dc21584550ae6 0x1a042e1423b8cf2 0x15de3178c35047b)) (q (w 0x8dc29182e10406 0x2c024a8ca1b1662 0x8dc29189510676 0x17a411d49519436) (w 0x85e10b85f70bf2 0x8dc291895113ae 0x1af4433882110ba 0xa944ed89690042))) (q (q (w 0x17a433b423b93c6 0x238c5f789a08bef 0x1a8c6758ae308d6 0x17ec2fe8ed10d62) (w 0x8dc79882a513b6 0x85a2fcc2b107a2 0x1d0435e88671042 0x337448081ab0bf2)) (q (w 0xf5c79882a513b6 0x159c11d8703091e 0x3cdc49b8969046e 0x85e15289db12d2) (w 0x8ee13582710b85 0x1340348d050f8d 0x4e448088e31146 0x6ac0da81bb07da)))) (q (q (q (w 0xf5e11b83d10332 0x135c4718b1913bd 0x219c410856f17ba 0x845708f290d7a) (w 0xac44d082df07ae 0xa944ed82371e4a 0x3cdc10b89b107a2 0x4fa1ebc2a513b6)) (q (w 0xf5c4b443ed821e 0xa9435e89da87af 0x17ee0ef821c8bf3 0x2faa2fec06f0271) (w 0x42467f47c78572 0x25a479b893707a2 0xeea451c2a513b6 0x11fc031837b074e))) (q (q (w 0x26c41e880dd1e52 0x15d42158cff042e 0x217c4338a711042 0x6d449b83d10bf2) (w 0x228c47184d912d2 0x276c4b48f37046e 0x2ff44d04237854a 0x146410b89b1046e)) (q (w 0xa944ed853f07ae 0x11c3e8421792d2 0xa962a88f08846f 0x33f21e8c31f1941) (w 0xe7c24c43d78e52 0x247a29fcf430ea2 0x11da2fcc7350666 0x2152451c37d1af2))))) (q (q (q (q (w 0x8be2fa822f0ece 0x1fa45b9839b1ad9 0x11740058749045e 0x13a2117cb311402) (w 0x1fa2274c7ad1026 0x3c342b784050992 0x1d9e22e8573092a 0x25aa409c60d0dd1)) (q (w 0x1b5c6cb86ff1a62 0xaba471c6b112e2 0x1b5442a490185ea 0x23bc5378958923f) (w 0x252c1528958926f 0xaba4a8c8ef12ae 0x3be41e449698e9e 0x268629685330d96))) (q (q (w 0x204a4d8c1b90135 0x337447d4813863a 0x25c452d8cc6937f 0x331a4ebc21712de) (w 0x72c64d49db842e 0xcbc67949df91a6 0x18542ed867e93c7 0x19a433383b897d7)) (q (w 0x131c3be8afb0e7e 0x22a419986b10ace 0x1df626b88c909b2 0x238a663c51711d5) (w 0x4aa471c96f1622 0x37dc5c287730006 0x33ce26483e9000a 0x32de2bb8cb71601)))) (q (q (q (w 0xb72653c217194d 0x35b63648d319b12 0x3cc26884e30581 0x7140e788909af3) (w 0x17bc3ae89dc9123 0x34d63698d349b13 0x1c3420786d10791 0x39bc5c24ddb8e1e)) (q (w 0x13a2784c39b0c5e 0x1c3438786d1081e 0x3cc0d087469e4b 0x3ca6065800517ba) (w 0x1c24480840f0f5d 0x24066b8868517b6 0x3cc636982f10e19 0x393279bc1cb157d))) (q (q (w 0x85c58e4e4d842e 0x138426787e8963b 0x18542ed85b29e83 0x382e70589629ebf) (w 0xcf619e83410f49 0x5846bc84110309 0x3a544ea416182ca 0x1254012823682cb)) (q (w 0x21745388a0108ee 0x117435e8c8510be 0x11c7944185800a 0x219c5008821092a) (w 0x117435e8c8510ba 0x10460d58746846f 0x270211bc2370309 0x3cda6bcc7290e4e))))))) (q (q (q (q (q (q (w 0x7144664e958a06 0x3cde39a89629e53 0x25c47b1c72912c5 0x1b5c5f188f09ecb) (w 0x3da66ad88f09ecf 0x103429a812b0931 0x75c00583c90ee2 0x39407b800508ba)) (q (w 0x27546ca89e08017 0x252c39a89528ee3 0x1dc610b87709ed7 0x4f27b6c6970b5d) (w 0x188c0fe4f6f838a 0x3dce364871a9ee3 0x283a11fc217047d 0x85c5cc4a0f842e))) (q (q (w 0x18ae10b862a9733 0x2f0a196c2170659 0x85c5bb4bc3842e 0x2eb610b8bac96ef) (w 0x2dea585c2171615 0x85c1a74b7b842e 0x333610b8ccc869f 0x262a667c217199d)) (q (w 0x85c007498b842e 0x2bf610b8afc801f 0x52009c2170025 0x85c4a24015842e) (w 0x365610b8d94928b 0x33ba678c21719e1 0x85c6cc4cef842e 0x169e10b85a69b33)))) (q (q (q (w 0x38d273ac2171ce9 0x85c69e4e35842e 0x5ce10b81729a7b 0x20926e3c2171b8d) (w 0x85c0214825842e 0x2ace10b8ab28087 0x282408c2171021 0xf842ba40a1842e)) (q (w 0x3e43a881b50792 0x277207cc025000a 0x32c3a342179a8e 0x277c4b14f75800a) (w 0x135c59549df9166 0x3de6007885a9eef 0x3dee4668cdd11d5 0x3df600281290fa1))) (q (q (w 0x316667a8c590dd9 0xc9a371c6e31a2d 0x282c55943278e9a 0x1a3c1978bc30e9b) (w 0xac408482d5059e 0x22f44a589c711ba 0x2acc5058b7a9a2f 0x1b5c7bfcbd105a6)) (q (w 0x3e0635889c70562 0x296c7c1cb1d0e3d 0x23247c2c7290dae 0x3e1e45888bd1196) (w 0x37c1be853f0791 0x387423c84771aa2 0x29c45008f8988ba 0x148435e885f10ba))))) (q (q (q (q (w 0x30ca7c5c8b30a36 0x11dc1be853d081a 0x29c44ad8a0108f2 0x117435e885f10ba) (w 0x1e7411582049867 0x170c1cf874f12d2 0x25a27c6c593146e 0x18fc115826f1e3e)) (q (w 0x33c29f88491f1a 0x1ec45988e1d08f2 0x117442f885d14e2 0x1af442e8a010b26) (w 0x2fec4b74849857a 0x212435e885f1406 0x30cc1e283c7095e 0x1d221e2cf8b1166))) (q (q (w 0x126407980e3073e 0x359450084790fd2 0x117442f885d14e2 0x34e0a380d2878f) (w 0xb3a257ca0318b1 0x212606e80eb178a 0x19f410f862d18c1 0x2cc42c984510bd2)) (q (w 0x212422e84790fee 0x169c11981eb053e 0x2126158896b0e5e 0x1bb462282490f25) (w 0x3b45018d6519ea 0x180435e8b2b10be 0x256c4b789631092 0xaf401085191166)))) (q (q (q (w 0x9264b883c50a4a 0x25041e2c2e91165 0x217a124c2490f27 0x12be30086bd095e) (w 0x302a424c0dd1655 0x3aea619c92701ba 0x249a62cc07b0bd2 0x18a42c34f1f99fe)) (q (w 0x3e2e2f484511d76 0x169278fc8491e3d 0x2c8c6054f8d8b26 0x9227c7c0f511a6) (w 0x1ad402842499e3e 0x3c7e0f985dd00a3 0x3de264ac6431929 0x16c27bcc0150026))) (q (q (w 0x3e462ee81ef0c32 0x23f475f837b1e3d 0x3c7e22e8525120e 0x7bc7c9c6190b65) (w 0xc242db4f958bba 0x7cc35a8c190d22 0x249c06e839c8b6f 0x2cac12489650f26)) (q (w 0x3e5e1aa88109833 0x1c7a7ccc8f1124e 0x3e6e1aa8a6f0d36 0x3e647ca8f9d8e82) (w 0x149475f88f106f6 0x146435d845d0ace 0x3afe4b2896f124e 0x65266dcb1d19b5)))))) (q (q (q (q (q (w 0xd545378e6717ee 0x3e664788bf79dce 0xdec2db8f8f1281 0x280c22e8a7108ee) (w 0x259406e86bd10be 0x25c475f892712de 0x9265958c190492 0x16de00780150fd5)) (q (w 0x3ac60ccb1911a5 0x2cac3c988b301ba 0x3c6c6bb4ebf8492 0x367c14d834e9f1f) (w 0x3c6c4b5429b8dae 0x70c44b8f8f0536 0x4f44b886e10332 0xd3e0de8bf68537))) (q (q (w 0xa6c4a080f511a6 0x2cac4b8892701ba 0x92428c852511e2 0x333c583429b9d7e) (w 0x3e7e06e8f8f8d62 0x1ab46fe866104c1 0x163436b86fb0dfa 0x98419a8f8284c3)) (q (w 0x3d44698e0b1646 0x146406e8f9f1282 0x191a130c9630dae 0x163437e841b0cc2) (w 0x25c41308b2a8b1b 0xa6c1248f651d7e 0x22ac07788ee8493 0x22c406f853e84c3)))) (q (q (q (w 0x17a41e1429b88ba 0x6ec446807908aa 0x219c41089b10aea 0x217c538847706f6) (w 0x7ac4ed46618d7a 0xa6a7c1c2cf1d7f 0x941f083c905ce 0x280428d85210cc2)) (q (w 0x29c423b8d5110ba 0x2cac22e86bd10be 0x159c35d80210e82 0xd5417588aa8cc3) (w 0x1986292866105ae 0x1264022c0451729 0x17a41de83990b26 0x33744768f1f00f6))) (q (q (w 0x10ac1f087df0f32 0x280459580dd0a4a 0xdec6a8885d1662 0x1af442f8a7108ee) (w 0x159c35d874108ba 0x22401c47df8cc2 0x3743ef87da8113 0x2cac35e88671042)) (q (w 0x387a3edc2490cc2 0x6f45348ce90406 0x255c4778bf706aa 0x149428c87df85ce) (w 0x23b6595802101ba 0x23b278fc3190dd9 0x198612486610fb6 0x169c1aa8b5117a1))))) (q (q (q (q (w 0x146417582b11156 0x92459580dd0a4a 0x178c02847db8cc2 0x7ac5a5405183e6) (w 0x240c03d85e90b4e 0xe7477888fd095e 0x843ed82b119ba 0x3742928519057a)) (q (w 0x1baa3edc6611656 0xbac14d88c90632 0x3be44d888c88537 0x1b2414d83c907c2) (w 0x280c13083550e3e 0x946a8885d1402 0x1af442f8a7108ee 0x843ef8b2b08ba))) (q (q (w 0x148429285190fb6 0x92459580dd0a36 0x245c07c429b8cc2 0x6f447580e3078e) (w 0x3bec1ce89d3027a 0x3bc414d893f1196 0x374292848f057a 0x208442e8b311656)) (q (w 0x354422e847710ce 0xbac35e885f14e2 0x3e612485210a36 0xa6c1e3c2e712b1) (w 0x232207cc24901f2 0x97c240429b85d6 0x169c0f5829f059e 0x12bc46285e90e5e)))) (q (q (q (w 0xac445e88cb117e 0xbac1244661873a 0x146401086610fb7 0x3e659580dd01f2) (w 0x3e4330ccff0041 0x244a07ccb2b01ba 0x3b6c59547df8406 0x302a4d8c02111db)) (q (w 0x24cc46f8b518396 0x3e7e17388b09267 0x3e41248fa185d6 0x3e8e17588b081f3) (w 0x24f207cc9b101f1 0x1ec4cb4fa591da 0x1f6c7d288c89f4f 0x190c5bd40f981f2))) (q (q (w 0x177430a85b28fb7 0x2cac06e8f7e9f4b 0xac435888cb0dae 0x3e4124851905d6) (w 0x1d3636b874c9eff 0x3e3a7d4c35105c1 0x3e064248f810e52 0x2124158839d06e1)) (q (w 0x3e43588f7f0042 0x231407789529093 0x22a407a88b09eff 0x3bc45f4bb39766) (w 0x2343134fab929a 0x3eb60bb86ff0116 0x2c9e5938f2911b9 0x6fc04d84331119)))))))) (q (q (q (q (q (q (q (w 0xa140ca4f298332 0x1c8c7bf8f291f5f 0x9846ad83550e4e 0x149436b85191766) (w 0x1c9c7cd42619656 0x146417388ef12a6 0x3c6c44a4f298a4a 0x23bc5fb81c30332)) (q (w 0x70c4474bf7924a 0xb9c5fb4f1b837a 0x2cac06e82611e52 0x98628c852505d6) (w 0x12025fbc32d0df9 0x3ca630e829f0bd2 0x24944a58953163a 0x35e467e82e71af2))) (q (q (w 0x92407c884904c2 0xabc48f4d798a32 0x33242cc830d188a 0x196c32c836707c2) (w 0x234444a80e30526 0x140cc81cb039e 0x21745958fa1025e 0x219442888690fa6)) (q (w 0x1af442f8a7108ee 0x14bc29a845d1af2 0x37f431686e112a2 0x33f458e82410676) (w 0x924130894b0e52 0x302c424851901f2 0x3744248fa1124a 0x92417382491656)))) (q (q (q (w 0x3e61248849078e 0x3d9a124c74d16f5 0xb6a130c8e30c5a 0x189c58e83cd0416) (w 0x2ee437f81eb03e6 0xccc5718ba11b2e 0xc3635886d70562 0x98418682eb1151)) (q (w 0x131c28c80211dda 0x15a426c84d70a4a 0x3e435e886510a2 0x3dec28b8ef084c3) (w 0x149426b84d904c2 0x178c111426181f2 0xbac4b1484983e6 0x922471c261117a))) (q (q (w 0x27143588bb90662 0x4bc75f8d1709ca 0x3e428c893111c6 0x278a124c2b104c2) (w 0xbac46948e38de6 0xbac3fa491f9152 0x204658e881092a3 0x2f144f1cb1d1c2d)) (q (w 0x1fd2664c2b1065e 0x3e0c0808d1795c2 0x35e61588cc913e6 0x3e0c19789e31785) (w 0x35e40104d978562 0x215a6bcc0f909ca 0x35e41758ef195c2 0x846cb81010226))))) (q (q (q (q (w 0x9644ed4d798562 0x247a7b3c177059e 0x247e07c84e51af2 0xd4c58e8bc315d1) (w 0x33266648f6695d3 0x5a6bcc1091b2d 0x33fc07e810d15c2 0x8448f8d790562)) (q (w 0x25ba48fc0f909ca 0x333c5534f6785d6 0x3d9a7bdc6b10e52 0x203a7bfcf871f0a) (w 0x33fc07e810d15c2 0x3e147c1c0210562 0x984124891f1efe 0x92628c80f9098e))) (q (q (w 0xa4c44a81bf1f5d 0x21444a9862d0cb6 0x1b5c43287270e46 0x1af44688d5b06aa) (w 0x15a447789571282 0x146429284d709b2 0x2502130c24901f2 0x3dfe458891f85d6)) (q (w 0x302c4924f858492 0x13944688f850396 0x92407c82611296 0x41c32a885a9f0f) (w 0x3e1c32ac1cb01f6 0x3e427288d11f0a 0x924130894b124a 0x249479489529f0b)))) (q (q (q (w 0x161a794c9570e52 0x2194428865b0856 0x225479482930d7a 0x1ca42638519039e) (w 0xcb42c64f2992ae 0x1b5c38f83531bfa 0x3ca42c5458d8e52 0x1c7c3168b1d1f46)) (q (w 0x250436b87291bfa 0x9844a58f8512ae 0x3e426385190492 0x3ec08388588493) (w 0x3ca6173896284c3 0x3e1614c829f047d 0x22ca7c3c5e90442 0x3ec61748faf85ce))) (q (q (w 0x6f44784fb38492 0x3ed47cc89269f6b 0x1fd41aa8af49f33 0x3ec083892711e2) (w 0x1c8a7ccc8d31f32 0x3e627dbc195050a 0x149407c84d905ce 0x3e6612485191f66)) (q (w 0x57632383d502b9 0x3ca41244fb9850a 0x7044784f999f32 0x3ef60e588d29f77) (w 0x3e647d98fbf9e0a 0x191a7d9c24905ce 0x161c2288fc18872 0x1ca438d871f06a6)))))) (q (q (q (q (q (w 0x131c28c896f0dae 0x3e6407c8fb309ca 0x2ee2124c24905ce 0x8fa7ccc6b503e6) (w 0x2e527d9c3510696 0x4246054fc38b26 0xbac4658fc58396 0x271c49f895912e2)) (q (w 0x3e427288eb09ae 0xb9c4b84fc78492 0x3f1e1248fc71f93 0x25c2556c07b1559) (w 0x92446582eb0492 0x136466383c69f97 0x3f1c4f78fcb12e2 0x2aa7e6c0f90492))) (q (q (w 0xeec02a84390502 0x164c42489d29f9f 0x2bd47e78399172a 0x3f440b803b0416) (w 0x11ec1bd807b19fe 0x217c42e8a711662 0x212649f89c708ba 0x3e2e03d8f8b19fd)) (q (w 0x3b6c7e8c8490d79 0x1e740e7893f1da2 0x271c0e28909188a 0x27bc66384e31f9a) (w 0x265407c8fcb1f8e 0x3cbc4244c458492 0x1af40bc8799138e 0x14643f4853d1db6)))) (q (q (q (w 0x3f344ca84ab098e 0x3b4407c8cc709c6 0x24fc7e58fc713de 0x2dea07ccc450492) (w 0x3e6417084ab86a2 0x28dc2e489d30406 0x104c29a89091d9e 0x27bc07c893f081a)) (q (w 0x25c41e382491f8e 0x7cc7d640f98492 0xccc16982cf0d36 0x3a144e342498d62) (w 0x14f60918c848a6b 0x3ddc1ed8f3b046d 0xf6e5418a3e846f 0x21265888e3d01ba))) (q (q (w 0x2124622c53d1dd9 0x3ac1ed48498562 0x22cc3c982b11092 0x3cec2084237846e) (w 0x12542b78025008e 0x280441084771aa2 0x217443380cb14e2 0x1af46428b2b10be)) (q (w 0x234a11bc45d046e 0x131c0108c45061a 0x22cc4a084d909ae 0xc3445443db846e) (w 0xbac01088b11192 0x131c26b84d907b6 0xf1411bc0f9046e 0x29dc1bf8b7287b7))))) (q (q (q (q (w 0x3dc7ba441188ba 0x8dc17383da9093 0x15bc0da8184846f 0xef21edc45d08f2) (w 0xe6403d8b738bd2 0x1c6a622c42b06f6 0x38f61d4841f0842 0x37441082ed0add)) (q (w 0x3bb635e8b2b10ce 0x33f45f084250ac1 0x3cee27b8d2c8ac3 0x25ac7d6c61d141d) (w 0x10cc44b4d759aea 0x3f1e0cc81c90ae6 0x1bfc12d82550439 0x1fd410582df0d2a))) (q (q (w 0xcd409c810701f6 0x3f3607d813c9f97 0x3f2c03780630fea 0x20844088d751f8e) (w 0x35d636b86bd10ce 0x234a7e5c5e9077d 0x1364493896f1aea 0x8dc77684c709ae)) (q (w 0x18b451b4d7581f2 0x19fc13c8b7a9fa7 0x186c22387650df2 0x157c6964fd58d62) (w 0x190c33d4fd78aae 0xfcc1958b7b1f0a 0x1b5c30d86f70df2 0xb9c1ed46f98d62)))) (q (q (q (w 0x219c410885f14e2 0x35e44ab43db8d7a 0x24927ecc93d11d2 0x2d3a7edc8cf0a2e) (w 0x10cc4a987270bd2 0x7242b988950856 0x1c9c7d64fdd8332 0x188c1bf894c9f5b)) (q (w 0x49c37f87670e92 0xb7c47786950356 0x11ec42d820b14d2 0x4f406e810701f6) (w 0xc3440883351fba 0x1254023812f000a 0x2ee2186c6d708ba 0x276c358833103d6))) (q (q (w 0x3f6c18688d10ecf 0x115444a430d9fb2 0xc327ecc3bd0376 0x219c410885f14e2) (w 0x321435e885d1402 0xf6c26c84d7098e 0x3e411b812f1aea 0x1a6c2af8e2a846f)) (q (w 0xc361aa8a6f1f36 0x1bf21edc1bb1761 0xa7c30e822704ae 0x8da2afc7270bd2) (w 0x26ea11bcd7505ce 0x32125d8c94b073a 0xac45414d7581f2 0x3f6e45989411c57))))))) (q (q (q (q (q (q (w 0x35d2715ce2b1165 0x4246644d759fb6 0x275a664c15f1646 0x258c66488d309ca) (w 0x844a089b1098e 0x5ce0a781729363 0x26c611b89b11ae9 0x26fe45e8123137d)) (q (w 0x6140918d971199 0x275e59580dd190a 0x844eb82a50535 0x232214dcc85137e) (w 0x37414d80eb1f1e 0x35ac1b34cc99656 0xc7c7ba88bf033e 0x275c19d87a501d6))) (q (q (w 0xe7453782d70482 0x26c46b382b11022 0x21a43e980dd0042 0x11c3a48b311406) (w 0x32c42e8a01092a 0x2cac22e8477004a 0x1af442f8a711aa2 0x23224ebc0f9190a)) (q (w 0xa6c66480eb0e52 0x321459589bf13ae 0xa6e4d8823701f2 0x23224dfc2eb1179) (w 0x215a4ebc9070246 0x332645481010226 0x23d26a8c8a915d2 0x23340fb8ae90202)))) (q (q (q (w 0xb7c1058d510246 0xac44088a6f05ae 0x3546642802109ca 0x20445378a5b13ad) (w 0x846428d510562 0x3e414d84c7137e 0x26c47d189b1046e 0x1b341cd83c88537)) (q (w 0x1d4437686eb07d6 0x32c0c280f3063e 0x4bc002847908ee 0x11c42f8a0314e2) (w 0x1af442e8a01092a 0x23720c2cc8508ba 0x238a4ebc9311af2 0x233c4ed81090396))) (q (q (w 0x2b82471ccff119f 0x43400b8d518562 0x233c471810901fa 0x21aa467c4e5098e) (w 0x1d403788a1130e 0x233c4eb48a180c6 0x216a467c18509ca 0x195467f48e38572)) (q (w 0x252c32ac8d1124a 0x6160c284e5119e 0x1d9e49887671389 0x13fc07e80130fd5) (w 0x2f4473f854d0a86 0x276c3588f8114b6 0x1d9c476893d0562 0x8dc4d8829b030a))))) (q (q (q (q (w 0x23b449248cf81f2 0x19f2467c29b119e 0x203a498c4510bd2 0x202c24a49d78416) (w 0x35d6330829a94b7 0x4347bd89d71525 0x131c0108d7501fa 0xa6c0c288cf0ece)) (q (w 0x1d9e07c82371362 0x1c6a4ebc07b0abd 0xeec2bd84390c8e 0x3740a0847b06f6) (w 0x12541cc807b19fe 0x217c42e8a711402 0x2044119845d0d7a 0x249440889d7124a))) (q (q (w 0x252c4ab87290dae 0x61446784c70ece 0x3e411b89b10536 0x34e15580d2830b) (w 0xa6e0c282371e51 0x612155c59b10a9 0xf160c282e7078a 0x61407a8fbd1865)) (q (w 0x3efa2cdc29b078a 0x166c1e2829b195a 0x283c31288108ecf 0x16342a685431a5a) (w 0x25bc7b18e0b11a6 0x2dc2467cfbd124e 0xeec21c857b0c8e 0x26c41bd8b469363)))) (q (q (q (w 0x1ec4088233132e 0x11cc67f811f1c7a 0x3d8c36b845d091e 0x249c2ef892712de) (w 0x166c3b388cf02be 0xa6c0c282bd046e 0x4c2db4237878a 0x61417382368537)) (q (w 0x3bb211bc971030b 0xbac46543c589ae 0x16de11b81850b37 0x3740c2893f19fe) (w 0x27ba467cb2b0ecf 0x265e1e284d9198e 0xe6c3d7879d1fa1 0x1d9c4ca845d092a))) (q (q (w 0x33fc08681cf0a6a 0x72c47584e309a2 0x265c4e3893f0bbe 0x233c0c280f90b6e) (w 0x2df472b40f998fe 0xf1a29accf30bc6 0x3e60c2823701f2 0x3c347a184050791)) (q (w 0x4c407685731a22 0x22cc0c2c36d0a46 0x219c4108523190a 0x1af442e8a011716) (w 0x25ba11bc45d01f2 0x17fc2d143c79832 0x19c3fa45b783be 0x10445d08101077e)))))) (q (q (q (q (q (w 0x2804459896f11a6 0xf1c1bd86bd10ba 0x2e2c023839906da 0x148c642885d1402) (w 0x132423d83e91eee 0x117411b847909b2 0x3e435e885f14e2 0x2af211bc9410042)) (q (w 0x9240f580950d36 0x1ac4167817705a6 0x3d0c4d0409593e6 0x37c076853e82ef) (w 0x11744ad88b31342 0x1af442e8a0110be 0x329411f424981f2 0xb3c0ba81eb02a2))) (q (q (w 0x3c1c156853e8823 0x1ba413186e30c1a 0xdfc2088309178a 0x1b2c22e839d12ca) (w 0x23c4263836b1402 0x345a156c8d30a6e 0xac415681010226 0x258c45988d31f76)) (q (w 0x11e4656836b1342 0x8422e824908f6 0x280c5388537046e 0x2174365885f1df2) (w 0x9264a080f90d7a 0x3eec34d85f90129 0x2c4470588d305a6 0x22cc4b780eb0d62)))) (q (q (q (w 0x8fa04ac0dd12c6 0x81c7d442ad840e 0x2c1c371cb7b0823 0x16462547678d62) (w 0x3d0c29f8751101a 0x2c4c1be837f0792 0x77c08e80c90b26 0x3e645dc8bcf12ca)) (q (w 0x14cc296845d08e6 0x256c45982b101f2 0x7040e388970dc6 0x23c43b386b10332) (w 0x64a02cc0f90a6e 0x3ecc57a87f501aa 0xac45dc8bcf03d6 0x2dec7d98b1a8a7f))) (q (q (w 0x164371853e919f 0x25bc47886b10ece 0x8dc010809512c6 0x92407c85370a32) (w 0x2f7c64340599282 0x8de2df8854812b 0x1b2c50d870905ea 0x49c48082368493)) (q (w 0x1ebc3e282710692 0x286c384840f06d6 0x92422e8a01092a 0x29c4500847b092a) (w 0x217c42e84e1099e 0x321c35e8b2b190a 0x8de07c845d0d96 0x3740758095078d))))) (q (q (q (q (w 0x926183823e812b 0xb843fa820701aa 0x7ac7d980a115ea 0x1ac41588bb9179e) (w 0xf1e37182f58ece 0x4d410382991c09 0xf1c29e88f0927f 0x22cc04a823712de)) (q (w 0x250402c802101f2 0x23b427289de80b3 0x25607c8523025e 0x3e429b876711e1) (w 0x2bd211bc09512de 0x1fd4358853f0956 0x25bc11b80fd021a 0x258c47881c5012a))) (q (q (w 0x148c28c80590042 0x2564a080f90a6e 0x3f3a11bc4d91dd9 0x2bd4105837b0732) (w 0x29c4500847b092a 0x117435e885f10ba 0x8dc4b181c5039e 0x43409b88d30fea)) (q (w 0x33fc06e810901fa 0x177c04a80590042 0x80202cc0590042 0x25610e82250bba) (w 0x385a02cc0591281 0x7dc11bcbc31f66 0x233a255c2b113e6 0x1ac429ecb0717a2)))) (q (q (q (w 0x148c4df80588a7f 0x3b43a848cf81f2 0x33c15748ed81be 0x359c3ae859910aa) (w 0x1b2c0128475170a 0x12ac45440cf8f5e 0x8c70d42af90ae 0x22fc2c985a50b42)) (q (w 0x12ac1cf88ec8957 0x27f442e845d019e 0x3be4299852d1406 0xdb44d087950d96) (w 0x3e402c86bd10be 0xaba2ccc021073a 0xe7c3a880c915c2 0xac41b688bf06fe))) (q (q (w 0x11ec65682eb073a 0x26840108a710b32 0x2174500849906da 0x16435e885f08ba) (w 0xbac02c42af81f2 0x3e429b82af1156 0xac429f88c8855f 0x274458c88de8a7f)) (q (w 0x14fe29f88aa8b33 0x16415788ed85d6 0xabe07c85370042 0x268406787950955) (w 0x27f442e845d000a 0x3be4299852d1406 0x1b2c02c86bd10be 0x1dac0bb40cf81f2))))))))) (q (q (q (q (q (q (q (q (w 0x1af442f80cf01da 0x84157839d01f2 0x22fc48b8fc2819f 0xb3c0a88aa08957) (w 0x70413e8bc302ea 0xdfc1ce88df11fa 0x26843cf84ab02ee 0x11ec65684c706d6)) (q (w 0x29c422e80cf1656 0x1af442e8b3110be 0x233c07c85370a32 0x84157839d0926) (w 0x14dc010805911da 0x34ec46240cf81f2 0xfac45f81f31ebe 0x1d441e4837d07c2))) (q (q (w 0x33220a8c37b004a 0x37465682eb1aa2 0x245431788c482eb 0x98c10382051f0e) (w 0xa45e7832b16f6 0x1d44064811d03e2 0xf245c286b10562 0x5de1b587af0f3a)) (q (w 0x22fc157c6e31f31 0xe7c0bb43e186fe 0x11cc24c85330a5a 0xf845988a0108ba) (w 0x12aa3b5c5371156 0x23243b58493055e 0x1e7429b8b311156 0x3e4299852d0f5e)))) (q (q (q (w 0x13a40af82eb06d6 0xfa4291885d02ea 0xdac299852d1656 0x29c422e80dd08f6) (w 0x33c07c86bd10be 0x33fc067c02100b2 0x3ecc17041758042 0x2c9c7248016855f)) (q (w 0x7ac7d94493995a 0x12ae5bd8af51772 0x1dae5bd82770439 0x12aa3cece851389) (w 0x3a1442c44ab8d62 0x2bd41a884aa919f 0x184a255c79d119e 0xd9c65d89230636))) (q (q (w 0xcec7e782930732 0x6640e788911206 0x392462c8af50416 0x12ac47d88f500f6) (w 0x210424984e90957 0x11ec1bd83e90f5e 0x42407e810d1656 0x1f4c22e817501ba)) (q (w 0x2cc442f8a7110d2 0x1af4432885110ba 0x14b429b852300b2 0x1401080f90a66) (w 0x177a067c0cf025e 0x3d046ce4175964e 0x321c09583430ede 0x35cc42f8cd90d96))))) (q (q (q (q (w 0x1254023836d1436 0x1af442e8a0108ba 0x241a249c0f9190a 0x1d446ed44e98f3a) (w 0x1e767a283668c27 0x1c3c31d8c5b025a 0x814654412d8b26 0x4b2382c3430e0a)) (q (w 0x164c3d887051602 0x27f40958cf301a2 0x1e82096c4c907d2 0xdb4255883f0736) (w 0x1f4c0ba84e509a2 0x214442e8b3110d2 0x12ae07c86bd10ca 0x26ec42c85e31e21))) (q (q (w 0x73c7d388a48e0b 0x1c1445083990282 0xc6c1b38287051e 0x1d441bf8b0118b6) (w 0x1c3c7928ddb033e 0x308c1a281270da2 0x21a43e984ab19b2 0x11c1b68a1b1ae6)) (q (w 0x2174500845d092a 0xdec07c8c850d7a 0x19a45b9428f87d2 0x2dec73a88e50dfe) (w 0x35b419d82811602 0xac43588af515f2 0xf14474801700f6 0x131c1bd828f1702)))) (q (q (q (w 0x3f40868b2b08f6 0x29c433080dd0212 0x219c4108a1b10be 0x33c24a83990042) (w 0x1af442e8a0108ba 0x3d0a140c0f900b2 0x124c26783c901da 0x12541b686cb1df2)) (q (w 0x32c23b885d1402 0x217c538845d08f6 0x103c07c8c850d7a 0x117424a8a1b150a) (w 0x3e435e885d1402 0x11ec06e88ec81db 0x1af442f8a7108ba 0x29c42c988a2851f))) (q (q (w 0x22fc79283c593fa 0xa3c175834502c2 0x84434878f073a 0x1254023836d1436) (w 0x11dc140885d1402 0x117423d80cb01ba 0x321435e885f14e2 0x16406780ed01f2)) (q (w 0x22a458c88c882c3 0x3b40b08b81030a 0x217c538847b01ba 0x125464288671042) (w 0x2174500845d019e 0xa0407c80590d7a 0x32c23a8d9c81db 0x1ec4068890082c3)))))) (q (q (q (q (q (w 0x58459584cf0b7e 0x321c5428ef90686 0x286c6b9885f0d96 0x117424a804706da) (w 0x321435e885d1402 0x3e220b0c0f900b2 0x16641cd859317f2 0x217c538845d073a)) (q (w 0x3dd4075885d1402 0x542147c0dd008e 0x308c46486d10736 0x214442e8a1b05d6) (w 0xdb407c86bd10ca 0x9423a828e82a3 0x117424a804702a2 0x217464280cb1402))) (q (q (w 0x944b480f90d7a 0x286c6b980210196 0x117424a804706da 0x321435e885d1402) (w 0x58414080f900b2 0x22aa0a8c0cf01da 0xa3e17588c907c2 0x11c1b682eb0e8d)) (q (w 0x2174500845d092a 0xa04147802087c3 0x33c642816107c2 0xa3e07680590d7a) (w 0xdfc39a8ac3117d 0x376c5808751118a 0xd1445e88c90d92 0x286c14782eb1846)))) (q (q (q (w 0x117424a804706da 0x321435e885d1402 0x131c06781610502 0x1640a88b2b07d2) (w 0x5da147c0ed01f2 0x23143d885f90da2 0x35b4358895d0b26 0x7cc7af41778562)) (q (w 0x5dc78488bf118a 0x22f4464853f0736 0xc090812701a2 0x2cc442f8473051e) (w 0x11c1b680211436 0x2174500845d092a 0xdec1408c850d7a 0x2cac1f480cf02c2))) (q (q (w 0x34607680f902a2 0x1c0c1588d6d0ef9 0x117424a83991436 0x1aec35e885d1402) (w 0x54459580d105d6 0x33c14080ed06f6 0x2492067c0f900b2 0x23bc291894b1d0a)) (q (w 0x3e8c06780f90a6e 0x2492068c0cf00b2 0x11ec076c0dd19fe 0x117435e885f14e2) (w 0x1640678fa3019e 0x39bc215824682a3 0x254c65c83bb12ba 0x5de03d89431f4e))))) (q (q (q (q (w 0x49c2f48fd90259 0xdfc4ae875112a6 0x208443487d310be 0x4bc0238d7310ce) (w 0x37dc3b9879f00f6 0x5841f481771296 0x286c432885106f6 0x32141cc839b1662)) (q (w 0x12540768b2b1286 0x1af442e8a0108ba 0x33c0688151124a 0x2532096c0f900b2) (w 0x5dc4a5812d0a6a 0xe6c0768b2b07d2 0x286c598812f00f6 0x219442888671042))) (q (q (w 0xdec64280470732 0x280422e849502c2 0x3e402c86bd10ba 0x3440a880cf124a) (w 0x16602c80cf1f46 0x37407a8b270271 0x3461738058819f 0x29c423d80ef1166)) (q (w 0x16422e86bd10be 0x16417388f081db 0x4b674280f90a6e 0x148c0968f2900b1) (w 0xba402c412d81f2 0x586174885682a3 0x3ec20bbc6370cb1 0x22ca096c059025a)))) (q (q (q (w 0x82068c0d102a2 0x314c11f412d825a 0x29c476d847a82a3 0x91e22e86bd10be) (w 0x3b2140cfa712d5 0x257453b40ed848e 0x1ec7d383bf12d6 0x286c24a839905ce)) (q (w 0x1af442e8a011662 0x4b402c80f908ba 0x3db2123c0ed06f6 0x2b0c2ee86150d5a) (w 0xf8662c896a851f 0x2c2a068c24701a1 0x2bd47798f110696 0x6a41ec88f1048f))) (q (q (w 0x225c696810701f6 0x115421d8447027a 0x17a42b983bd0332 0x258c4b588d3188a) (w 0x11d603d839906f6 0x117423a8ba312c5 0x208424a82e7196e 0x29c45008b311436)) (q (w 0x1af442f885d10ce 0x4b402c80f908ba 0x1647d880d101da 0x8143cc87e880b3) (w 0x16602c802081a3 0x3182076c2eb12cd 0xb7c07cc5f30be2 0x16435e885d1662))))))) (q (q (q (q (q (q (w 0x1af442f87b10552 0x1642f9845d0bea 0x140c0e5858c80b3 0x854158892a825b) (w 0x23bc3558c151712 0x39c43708f6f120a 0x124e3558b9888eb 0x11d44e1894b11f6)) (q (w 0xb4c5e8823688eb 0xb5a11bc2b10d56 0x2f0c16781eb1f66 0xd74654427d84fa) (w 0x14d64a98cb90957 0x254c65c84ab1299 0xb7c1018ce10f9a 0x14640e0827d12aa))) (q (q (w 0x2b2a255c05901ba 0x255425586698d2a 0x37428c81c104fa 0x1aac66644ab80b2) (w 0x1c0c48288ef0e0b 0x239c07588c68ee7 0x12ac5d984930efb 0x148c29b84750ee6)) (q (w 0x2372249c05901ba 0x23ec45e823701d6 0x11d424989c31296 0x14dc291805901ba) (w 0x124e3b389c488eb 0x12ae06e8a311731 0x2554420ce2d12ad 0x241471689069123)))) (q (q (q (w 0x23ea255c8910956 0x11d4255894b0926 0x37402c85230a6e 0x124e6cb89ec88eb) (w 0x1aac1698ca51785 0x12ae02c82b10926 0x2564448c72d14d9 0x228602c84ab12aa)) (q (w 0xb6c1a98efb138d 0x8dc1698bc3040e 0x8de15884930d56 0x2532451c37b0779) (w 0xffc01c48a59b02 0x21cc32d43ff8b66 0xa4c21987ba919f 0xa141ea8a2f112a))) (q (q (w 0x18b44a98b1b0c8e 0x1a6c38f87230e56 0x6e44ab84d7126e 0xd3c1aa88b11cd2) (w 0x25644a5852511de 0x123c450823712aa 0x2c7211bc51900b2 0xd3e16d821d04a6)) (q (w 0x1643ddccff0ef9 0x1aac61648ed81ba 0x3744768e2d0562 0x3374292890491db) (w 0x3332480c9ed1386 0x1aac5e889db01ba 0xac44768901122f 0x2c0a480c0dd00b2))))) (q (q (q (q (w 0x38cc09f86c70436 0x1644aa80dd0e5a 0x16e40ae492b9766 0x1cac34d82b90e46) (w 0xb7458d82351cce 0xd547cb8af51f36 0x24ac4a5852511de 0x24044aa89591766)) (q (w 0x37428c8475046e 0x70413e415d80b2 0x8c4fe8f8c846f 0x48c7be888306fe) (w 0x273c22e8ccb1846 0x27ac365815f073a 0x8e02c80dd1632 0x329416b8bc30319))) (q (q (w 0x153c2a288b70a02 0x6363b981c1046e 0x206c065830f1b39 0x37547278a050c76) (w 0x135c365845d193a 0x231a11bc35f073e 0x8dc0cc81b9027a 0x27ac011818d1386)) (q (w 0x26340ae80dd1632 0x37402c87bb00b2 0x8e38180dd0e0a 0x38413ecce112a5) (w 0xb744a682030676 0x2b2c34a86a71606 0x164011895502ba 0x6e460588b088eb)))) (q (q (q (w 0x250c06e82370332 0x16e65658954846f 0x61424a477380b2 0x1174405882113ee) (w 0x8dc5648772830b 0x25540ae84751296 0xeea011c0590046 0x27b211bc4450712)) (q (w 0x27c41e4447593b6 0x1bac36680410ea2 0x206c501898d063e 0x6d42b788191402) (w 0x28c45e884748083 0x29c423b837d0082 0x6d4482856f1036 0x3cc0718cdd09b2))) (q (q (w 0x27b44e788e71386 0x3741ce82b108ba 0xac425588ed122e 0x2282020c0dd00b2) (w 0x6ac727447581ba 0x27dc09189368957 0x2b246ea88191402 0x4cc21448a18d2a)) (q (w 0x17ac360872512ae 0x3b6c45881b91142 0x25544ac84751296 0x1640ae80230082) (w 0x4cc67f8bb28267 0x3740ae80230082 0x374382896c8047 0x93c19340418e06)))))) (q (q (q (q (q (w 0x25020aec2710267 0x276c4b840418082 0xac44b686ab17a2 0x8c020894101ba) (w 0xd14482402380b2 0x135c0cc81bd0bae 0x27ac5a889c3027a 0x332a020c0591632)) (q (w 0xcfc7a943278246 0x175c5028a090686 0x6e426b839b0c9e 0x6344e1852306be) (w 0x1b2c02088c7064e 0xe7458c89cf13d6 0x1644c6802308ba 0x636570898e8083))) (q (q (w 0x104214c1010226 0x37ca020c0590562 0x11d622e8b8109b2 0x27aa382c6cb1481) (w 0x164c3828a310a7a 0x14f61ce89cf0562 0x1c3c20a86811529 0xd9c0c38c231a6a)) (q (w 0x1f4c3c789fd1112 0x202c18481df04c6 0x2dec268880d100a 0x28fc4fb82d305aa) (w 0x32f40918a3113d6 0x14f44828537068a 0x273c67f88c7035a 0x2634158845d073a)))) (q (q (q (w 0x1daa29ec05911ce 0x3f40c64705859a 0x164158818d821a 0x1b2c18f8c4c8ed7) (w 0xdf40418a8c9143 0x2c6c12448ed89c6 0x7ac06a8fb3194e 0x1b8c5e78bb9023a)) (q (w 0x28c43b582b108e6 0x117447388a113d6 0xf416040d580b2 0x1c3c00e8147082a) (w 0x4d40c1818708f6 0x1ddc3c78a711112 0x134440688051016 0x48c51f89f709c6))) (q (q (w 0x3544828537068a 0x14f43b588c7035a 0x8c22e804111ce 0x124a00ec059131a) (w 0x16400e82b10852 0xfbc1cd8c38807b 0x32a42e386ed04d2 0x21ec1b3816702d2)) (q (w 0x2c7c3e987891662 0x139461b88010fee 0x80c19d8a310b26 0xb7c16e824117a2) (w 0xac422e83091022 0x3374482819f131a 0xb3c02c839d139e 0x63402c8ebf11ce))))) (q (q (q (q (w 0x8ba020c2b100b2 0x51c1f7801b073e 0x59c0b484990dda 0x14bc3c48a0110f6) (w 0x28fc40087f7163e 0x11742728c370eea 0x2c7c3408a868037 0x27ac2728c370036)) (q (w 0x263422e830916f6 0x6a06ac12300b2 0x273c5188593063e 0x48c06a8f9905a2) (w 0x29bc65281eb120a 0x10446381ad1022 0x744f6803d11ce 0xac40118059131a))) (q (q (w 0x6e426b85d68037 0xf639b8ec0803b 0x6a020cc3b0b91 0x1644b6401b9d4a) (w 0x6e00d8ea501ab 0x1dca0c6c7251491 0x3362117c01b1606 0x6642ef42499802)) (q (w 0x746eb88b104d3 0x14d4670894b0a46 0x2b2416e894d0676 0x1644aa86950d4e) (w 0x16400d85b8803b 0x8bc1018023003a 0x37cc5a1401d8036 0x22444a5852509ae)))) (q (q (q (w 0x117434a8ac9126e 0x8c00e8acb12b2 0x7602c801b12aa 0x2502011c5e71c61) (w 0xb8200dc01b003a 0x7cc2f1821f04ee 0x767cc8b7b040e 0x2f5a117c9eb139e)) (q (w 0x28ac63a43ef83de 0x3c7461d8ca8882b 0x110422688b68853 0x12ae29284aa8927) (w 0x4040a78ed705a5 0x82411244e3856a 0x153c6db42098532 0x17e439a858b0db2))) (q (q (w 0x7044f583331462 0xa64322867a8a6b 0x263a29ecb7b0dea 0x16e6773813900de) (w 0x2b0a2fcc05f1a65 0x18bc635476b8e6a 0x18542ee85b08ee7 0x245e2f183c09203)) (q (w 0x8fa495c623047d 0xa4c5b0495d97ae 0x3e9c2f48af292d3 0xf3c2b2499580f6) (w 0x11442c38397083e 0x265e39a8c591f4e 0x31644cb84ff072d 0x2484649895c932f)))))))) (q (q (q (q (q (q (w 0x88c113827516f6 0x7cc03d85e304eb 0x25765e08bfa9243 0x2686540852511f9) (w 0x21c44dfca1b1e39 0x4245e182ce93af 0x105c1cb83c293bf 0x9d2515cdeb0796)) (q (w 0xa4c659427583e6 0x5de6a78176945f 0xb3c15981eb047d 0xa742fc42b385a6) (w 0x29060d28e4e8bf3 0x52524c73314d9 0x11da543c4f10a02 0x1a0460b4a8d98de))) (q (q (w 0x180423b8a8d163e 0x29062928a40952b 0x24c2550c2931129 0x3e1411f88b70c8a) (w 0x1bf436d86d90c36 0x17a42288b4f0df6 0x140c29a46458e6a 0x1a0443d86e68a6b)) (q (w 0xdf423b8a8d163e 0x1b8c4824a8d8c16 0x10fc29e4abd8246 0x2bce5988a368a7b) (w 0x28c419985030c89 0xe1c2d94a3193d6 0x153445b46178c2e 0x13fc7bc4b2b8a86)))) (q (q (q (w 0xb0c2d24b4789de 0x29c44fe87b108f6 0x2d8617288c68587 0x220c66c89051d0a) (w 0x1b2c00d845d0586 0xb0e2c9805913da 0xb0c1bd8c5916c1 0x239a161c0590036)) (q (w 0x177c48281cb197a 0xb0c4e74b739d0a 0x502161c72f00b2 0x2e1603d8b7d8396) (w 0x21ec78f4b8996c2 0x2e6643184e5163e 0x18045cc8b8911cd 0x279402c845d0036))) (q (q (w 0x273c1618b8980b2 0x2392161c05913d6 0x2f0606e80f51ce2 0x2f044508b8511c9) (w 0x23aa5e0c9e908ba 0x33640ba4bd7970a 0x117400d8b990ace 0x11743008b9917ae)) (q (w 0xc6463a88711436 0x5d600d8bc10036 0x27a43008b9917ad 0x6c22e81750d96) (w 0x2f0617288c482eb 0x1f25ebc01b0e6e 0x31d443b882b0c02 0x11ea5efc8cb0d96))))) (q (q (q (q (w 0x2f7c16482bf0556 0x31d443888771516 0x117417288cb0d96 0x1cb40ba8bd70632) (w 0x3820bac01b0e6e 0xd1434a82ab98f2 0x159c2748acb0a6e 0x105c1d442c993de)) (q (w 0x2322274c3bf0786 0x279c00d82c905ca 0xb0c39681750e6e 0x3d44998faa82eb) (w 0x237a164c2bd01ba 0x24ce22e88a1170a 0xb2449982e5117d 0xb2600d872d13a6))) (q (q (w 0x2742499c2e50035 0x5d616181750592 0x2d820b9c1730b71 0x1644f5801b16e6) (w 0xb741428b7e8587 0xd542a881c5032a 0xa167e68760832b 0xa1c3c8833d06cd)) (q (w 0x77c00f822703d2 0x1f4c3c482cb02d2 0x200476187590c12 0x218c2728b99033e) (w 0x178c5c288e701ea 0x11740ca890500f6 0x279400d83190b2e 0x16ca0cac0590e5e)))) (q (q (q (w 0xb262f181f5071e 0xb0c4f6819516c1 0x6c02c89eb02ea 0xb0e7d98824832b) (w 0x5d22dcc2e51195 0x239a0bac1950b7a 0x3740cac0f516a2 0x3342388db4904b)) (q (w 0xb7438887150d46 0x379c0f6898f0572 0x1ec2f48f11044e 0x10da238c811053e) (w 0x1ae423844378376 0x1d0439d82bd08e6 0x5d400d82e5118e 0x7bc765447180b2))) (q (q (w 0x1774388c811053e 0xb94463847116a3 0x6c02c87410e76 0x332c47d447182ea) (w 0x2e744fb4b7f938e 0x12ac4848b9d974e 0x123c5bf84d71df6 0x148c5ce4b7f88ba)) (q (w 0x22845934b9d89ae 0x271c03d8141019e 0xc645bf817908ba 0xb2c7c285ec964f) (w 0xd2c4758ec30eb2 0x4fc5f281bd01ba 0x2e7403d8acb0282 0x2dfc2f38b2709ae)))))) (q (q (q (w 0x2b8413045ed8632 0x1ec565813f0d2a 0x11e2593c4e511ba 0x21dc545807b019e) (w 0x271c5938ba7193e 0x33e00d831908ba 0x11c43b88490e95 0x11741af8027174e)) (q (w 0x28f23a5c4d70632 0xb7c23c83990406 0x1a542c980dd1b72 0x11cc03d8acb027e) (w 0x1d2c4e984d708ba 0x4bc00d85ed019e 0x1d2c5ce40cf8bce 0x5d4067873c8bdb))) (q (q (w 0x315c6dc40cf88e2 0x2b2c09f869504c2 0x2e6446e85eb00f6 0x11cc4dd89c10c02) (w 0x1d2e395801b08ba 0x29ba424c1bd0281 0x28f648186698cd2 0x11e428d839f0015)) (q (w 0x2804545849913ee 0x180478f887110ee 0x4bc00d84ab147a 0x1d2c26b8a8d0e56) (w 0xb88ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,959366238378950809),(5,1575596252411065489913274378675263579598605084833194975254),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,6235476935654773530676),(14,139103590326441),(16,168),(17,140204444623017),(19,4685909879624235917343),(22,13221699717),(24,125355601207437),(30,1121530463808921769),(31,1121493075581239449),(32,1724939137402322982),(33,626471413061253009553180926109),(34,13209192872247667769367),(37,14429528199),(40,1031432078955454612),(44,66527433515093),(45,2435051291319650533380),(54,127557107327109),(62,1603343596999450660),(66,111225344855152483302244369),(67,15089778950056423038980),(68,59243416400319521383055493),(74,596741507091464576815783280772),(77,4464580493531446640672),(78,279807093712985204192258031633),(79,25233924197),(80,139105066647721),(82,72845455265533977341075596),(84,67102983767833649421090950),(87,628946386445513113324024627374),(88,38387896215219308503482400),(102,8892402627796626940069),(103,2865991526771283422250680467185297152314875969),(104,262470492037476332792386478086),(105,1072080858955935917306779172883),(106,1116949888031694912),(112,4685981957011764920358),(118,8121049113),(120,92919471218833),(124,196823789428840),(143,954862087519248519),(150,9408979012007553638553),(153,269902967459890680502558244892),(168,12752109740),(174,2251617368972795316747496375877660),(176,5608467797629438206005),(177,2576175537922770207514964557209624),(178,9408979014206442307691),(181,837758051981418645),(182,92919269892241),(185,41210571109009103035972436446462247032),(186,5213203257926591960871538589868097),(187,945897415875457571913424764975),(194,8701468188776658409987367395074069),(198,9408979025203170083004),(202,5030594705806053935265981932150805),(233,125908847075538),(235,15089819494550180372486),(236,15827743316089401245725),(237,136905574195369),(238,77380587593332632860598448),(243,1315079681447600132),(244,1315106069726666756),(251,99517413433477),(252,307042983687519092713074475045),(255,309514329740872988338164072470),(258,161631296610310),(260,8892375574860163776647),(267,208924121587804),(268,1711437685778645052),(279,9150400305009546690660),(280,1769972931565568044),(283,1013422629388877957),(285,1612345847780466735),(286,1612356293946572838),(287,12483674284),(291,1044928032954065031),(292,38388006850641155940950047),(304,8264848494286016135264),(308,11342651425),(314,9335097462316812542088),(317,75564874335441879278280851),(318,1121520014353891380),(320,8301926638814518706240),(322,9150346256868430782584),(327,77380587593330983257538729),(333,119860593524904),(337,141304358936791),(338,140204712927391),(339,2292187139941215097370564656316460),(341,6567612909522462163006),(342,102266125492391),(343,11544084639),(345,9002857884217687482516),(352,262470492037476332790507159556),(353,11544109215),(356,129757741392005),(359,103366241058964),(363,1556661),(364,125906229428372),(374,10268868641),(378,9334899277544123785280),(381,4464580493531580858400),(384,3969701444003846685828913103337775464681340994),(386,38387896287284599928373328),(390,1153061708446941343),(403,38388006850641155605127193),(406,139100905914525),(414,14610298723676822274079),(423,77075994671426125643939976),(427,314466089639706037113791438870),(430,108505778346419773464420417),(431,38388006895679902000398401),(436,80273342496835),(440,9003038028203050606740),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(448,1747442840008957956),(449,1459221259950268420),(459,1026937276964839556),(462,125906229469332),(464,1468220762757849094),(468,117661570228358),(474,15237506058023544078358),(482,15385052987366054707277),(483,1139510222869749824),(484,15053020595190753755202),(486,112709740839044),(488,14020088513048594620445),(489,113809252466820),(491,1148557008301703358),(492,120406322233476),(493,12987016787982039916561),(494,1098999269653364805),(496,8301917631615263965248),(502,117108257128581),(503,9335097462319832473769),(511,5111761501465224958596606862622853),(520,11745435807),(522,13614260143428863828028),(532,314474553079809160784839688230),(539,831929559901757939104627564577),(560,1098999269787607236),(568,5213203264877915423655656344428609),(570,38386973832974677137661972),(576,9445818463007429894320),(579,120960574849172),(582,9445872506202152935572),(584,8032705744873831698113613118668866),(585,9150598490336890331256),(597,29319845718422571964424214),(598,1531276106215890964),(599,448179029088864416904633950300),(601,126035018123768025208995866),(622,37783396443450693290033181),(625,846776246419562643),(628,1044952774448578694),(629,3910970977696532979718),(643,117111746961556),(648,1135030266232471708),(651,139100368904345),(655,12986944727088862855199),(666,5132063720829440647728535880827000),(670,5192923329040788692973502147764393),(671,54710129021687399526416408),(687,77078356138422375007199368),(688,633902378470176560832933511326),(699,115465624213973144286511142),(710,77078356066365883634942109),(714,1153054010859307168),(716,8412530530516292370460),(717,1143997876692525121),(723,1153061707239014572),(726,38388006882168002063015965),(729,1062977070777794724),(731,13135149224309576999010),(732,1143997876692066357),(734,16711983273),(747,314466089824205014045408100372),(751,11342708889),(758,2576175533993244730875315124346904),(763,9445818464107209556137),(764,52292277418492987725455495),(765,792726454290939941),(766,761196308224704645),(775,33853944789819434383802372),(776,13429788193594314162220),(777,519972560299795231398191772130995999916036),(779,1085495068914720932),(787,1080994217999302828),(788,125359158239381),(789,633901471333153050184327233708),(799,13503584177088541343790),(802,5132063721736725506441787257200760),(803,131957436039342),(804,139654017433774),(807,29319808824936074953621524),(810,1013408882472943644),(816,1253524),(820,140204444033183),(838,1927607717301207090),(840,124806717800596),(863,1121530463808979169),(874,14905536733288342437946),(881,1139514621721649311),(882,2576175538224854070442836162461740),(887,1616862093402554430),(889,125906229502109),(892,77380661434357069687201961),(894,1153060608667254972),(896,1148536116574019782),(898,626455393059973521956687487112),(899,1720480069539831921),(904,9408924972660785750169),(908,134152565792805),(920,2576140872881181199774842356146213),(929,1751936540138848260),(930,12544222866021097381908),(931,19948382936384840604368900),(932,1787965337157812228),(933,192333526905647642811679001303132761181467598490607681),(934,9408979010355333554348),(935,1823994134176776196),(936,1842008532686258180),(937,945855437886095507),(938,15385147558010427047996),(939,38386973855493776128655380),(940,11400650838089163833364),(941,3547445),(942,1711437685778645084),(943,1032561983153050853043941572626),(944,74959636536266184971141240),(945,950343643813716100),(946,9445872508952140120269),(947,1139510222869749908),(948,99516540985491),(949,9335178533710396661980),(950,12987070831177568362525),(951,3252503),(952,9335052399928568316011),(953,13208440781556264271942),(954,227806659927586938473215590408),(955,3547417),(956,14899929235),(958,9150287705672744869909),(959,5192923329947888899567644306800796),(960,14430150791),(961,1031423832416821381),(962,2793757),(963,1728702),(964,3547421),(965,1153060608667254963),(967,3547423),(968,3252517),(969,98966248038464),(970,3350821),(971,113945944521174806136946767),(972,3252519),(973,3285287),(974,59157136441023982042914050379499282464),(975,3350823),(976,14352044320389790793794),(977,14499618272979467206722),(978,1783483730447679532),(979,1819512527466643500),(980,1842030525603495980),(982,14794766178158820032578),(983,14942340130748496445506),(984,1878068121400131634),(985,262463237744553761983627837444),(986,9445818460800285515857),(987,103915929854108),(988,1135032458544029763),(989,74959636518246836444241941),(990,3187015),(991,1032479775865302696979031826468),(995,945843343459516563),(998,2040037),(1000,163423802254450953630540414980),(1001,3547457),(1002,9150292209824074612856),(1004,3252551),(1005,9408979020804787773621),(1007,1612380483940556870),(1009,3318097),(1010,118211661340804),(1011,80273342496875),(1012,14610298737421724516418),(1013,92368775725188),(1014,1026900988382969956),(1015,954843394345042004),(1017,152464114477142015958780054190553332850734),(1018,80273342496832),(1020,2941269),(1021,140754200363237),(1023,14020088513049064480837),(1025,104463805612056),(1027,9335151503865624019122),(1029,3514711),(1031,1134987379439861884),(1032,17114169513),(1033,14020088513049668362285),(1034,4686036006804832895036),(1035,1143994578694602878),(1040,3514721),(1041,1098981675319402643),(1042,614086267798590552874261323797),(1044,15385052987366054699085),(1045,3449189),(1046,3481957),(1047,8560140525649903517832),(1049,3121511),(1051,3449191),(1052,3481959),(1054,1080944183911415920),(1056,1121520014353989684),(1058,963850593599782998),(1060,87421711753352),(1063,34156213174255431224524838),(1064,3481969),(1065,10738671749),(1066,1860053722890649650),(1067,684627416702812184),(1068,1008886589873487968),(1069,810728206269186100),(1072,25569468520),(1073,12544348966810663952413),(1077,657604719426961424),(1078,4686022487208448499743),(1079,9408979020803848446100),(1081,3023201),(1082,1139534415078260870),(1087,3137877),(1088,1085493419378909320),(1096,140204444491945),(1097,1098999269653364869),(1100,77078319244940828349309135),(1101,981901280825409620),(1104,38388006841633956350369812),(1105,1044949476047913029),(1106,9187577525983823822900),(1110,1616862093402579038),(1111,1121517267790217349),(1114,1148557009912430780),(1115,1117012568181407864),(1121,1032553218108844285700589854768),(1127,13023910283276955811888),(1131,1085493419378278533),(1137,810746348211044404),(1142,2048733844561317598386226358026257),(1145,815235655193903188),(1146,711649014467035166),(1152,76473561187226685007012004),(1157,1121517267924459668),(1158,990910129817165977),(1159,1148550411231920335),(1160,5192923329040936262423041348542620),(1161,1612355193830686758),(1162,1612355194434920486),(1163,1031438677166071944),(1164,9445872508951535780027),(1165,544996035031482406),(1166,9408979020804116619421),(1167,98964167098393),(1168,1139536611954204825),(1169,1612358493171130438),(1172,1148555905836744852),(1173,1139541013222080686),(1176,9445818464106471358633),(1177,51081027056883904763404313),(1179,810745797917704222),(1180,761196308493181061),(1183,5679671446245557931197953103544340),(1186,1148541615004549255),(1192,657599221734514713),(1198,7708197100478707265419444872773700),(1204,2535581005434108737882547497992209),(1209,12987079838376689066064),(1210,77380587633871627382128813),(1212,633901773896676373164203933900),(1213,1076487868653371588),(1214,5192923329948036532075826305982661),(1215,9408979025203169960124),(1216,1080968925809049744),(1217,309522188201359284755134529580),(1218,77078356133923176916361426),(1219,1031423831812808851),(1220,29319919496391666742583325),(1221,17114218668),(1223,1116972980930379896),(1225,1724948484660625468),(1226,8892344046363901894791),(1227,345768926515665459991209404268078534172804),(1232,4624780608911719609921870414528544),(1240,42540468506036442838385882986823557256),(1247,1860056473481912382),(1253,2292182188181463838263381710028846),(1259,1715941285406056510),(1261,17114243244),(1263,815247201072816281),(1265,1148515773259808937),(1272,1540284404713799759),(1273,846776247090651269),(1274,1720444885033271358),(1275,1540282755446382614),(1276,2535603289564073879868234038550560),(1277,1720444882952806462),(1278,3416421),(1279,279807698323500494243930701892),(1280,3383639),(1281,3416445),(1282,37783433305411993916112928),(1283,37783433354953239219109920),(1284,37783433323428041827393568),(1285,16040476847),(1286,1153061709319389359),(1287,9445881522748330311837),(1288,1720444884832100414),(1289,1153061708313116883),(1290,1148557009912430812),(1291,9445881522748330311893),(1292,1531274456680013844),(1293,3383679),(1294,3137917),(1295,1715941285204574270),(1296,12986944727638283100185),(1297,38388006873161902319960095),(1298,14899929295),(1299,15101255887),(1300,117112082702469),(1301,8560316187478397616260),(1302,309521886228302930912586989648),(1303,314470925342916938887300636689),(1304,614091105568030475378863603832),(1305,1157562001754161216),(1306,123705729687688),(1307,1612349146718314566),(1308,3137913),(1309,990909030104211609),(1310,9408961005851824226334),(1311,3468402264857574031380),(1312,29319845718422569682673686),(1313,12580972226334580670496),(1314,1157494381789249600),(1315,12950091770787864870978),(1316,139104932864169),(1317,38386973855493775927328800),(1318,3137889),(1319,38387896287278551943217184),(1320,28412966877263664068984852),(1321,3468379745758919294996),(1322,140754200363221),(1323,140204444549345),(1324,9150598458997050638366),(1325,1932095923027591238),(1326,38388006945224996063715360),(1327,140202162667679),(1328,6641395367373124829214),(1329,240188780329896536974230421536),(1330,689125516221349918),(1331,1540285504695230534),(1332,17114120351),(1333,140204444647665),(1334,17181909161),(1335,17114218655),(1336,3416405),(1337,2892117),(1338,128101158518848),(1339,15637184576),(1340,9003074083391570215081),(1341,801728155047936024),(1342,801724305011621912),(1343,29319661241973535297241117),(1344,29319919527919614859722784),(1345,6567608391626700038167),(1346,1720444885033402462),(1347,1013431426018943123),(1348,17181942009),(1349,3449173),(1350,37782769240638638900527181),(1351,123709488251039),(1352,115465033918161135172050969),(1353,1482918),(1354,309519165813126863476157464644),(1355,1099002018432434381),(1356,1720444885033402430),(1357,9445881522748867313852),(1358,14899929223),(1359,140202162249863),(1360,6641476447008549404721),(1361,140202833797255),(1362,314470925601171357020625174560),(1363,9408979022453115945148),(1364,1026943868463816800),(1365,76473782561672966145056988),(1366,761195758468202524),(1367,689125514073587740),(1368,4686036006804832878630),(1369,1148555359906676908),(1370,17181909233),(1371,689132662241525788),(1372,120960574922900),(1373,3969686470582679748221268326546125840978395172),(1374,5132063705111781625195229465485335),(1375,1153054010859290784),(1376,4103816276144165912669568846023497614201585696),(1377,9445872513900143747292),(1378,1121524414750015666),(1379,3023207),(1380,136905640345652),(1381,16712106153),(1382,9150274193224595308596),(1383,9445872508951536042172),(1384,117110136316040),(1385,139104663568468),(1386,139104663273524),(1387,9371635122109512581172),(1388,13171484234767120597040),(1389,8855126288044705611828),(1390,262470492037476332793191841836),(1391,139104663568436),(1392,11946762375),(1393,139100368904339),(1394,1098995419684708499),(1395,118210855846020),(1396,9408699764637844086932),(1397,1458239),(1398,136904768676038),(1399,136904768675975),(1400,1139531666433941652),(1401,1860047126223691846),(1402,12752068743),(1403,1556627),(1404,891805644482478215),(1405,9445872513898734067869),(1406,77380587606836832189685934),(1407,716158662683558024),(1408,1720444884227964990),(1409,2007206),(1410,1139527817807241364),(1411,134153036538004),(1412,127557107761288),(1413,105015844151461),(1414,9445872508950931939516),(1415,9445872508949925167261),(1416,1139514621720789020),(1417,257522057164249056065618214932),(1418,14430126215),(1419,8855464059666629992472),(1420,139100368904340),(1421,12752117929),(1422,17114325164),(1423,3514709),(1424,14430027955),(1425,725165861937872960),(1426,37782510954692559136620573),(1428,3449209),(1429,9408956494009484279928),(1430,1013396238090010760),(1431,123709488152735),(1432,3383655),(1433,1720444883154198590),(1434,1728678),(1435,9335052421375286984858),(1436,9445872500154973159629),(1437,4686036006804832895024),(1438,139654017376430),(1439,77380144857964063808397509),(1440,77077876482516023896047752),(1441,106390084249006641368277023),(1442,22885113960),(1443,9335065932723052249140),(1444,14093884487197442760766),(1445,8892375573760652378248),(1446,77380144848956864553394345),(1447,77380587593332631719485609),(1448,1148550411499937945),(1449,9445818464102981640328),(1450,4612231011163079073852),(1451,14020088508101866258492),(1452,14020097521897922011165),(1453,16712007893),(1454,87971199090833),(1455,38388007008281438160666684),(1456,1116976278525190197),(1457,10268770325),(1458,125908376821907),(1459,1044961022799683748),(1460,711652310518341665),(1461,3449175),(1462,3137879),(1463,38387896287276902206029894),(1464,1153061709319880926),(1465,41210631829963193062958210134250790977),(1466,1044949475913965721),(1467,623995533130310267332200071364),(1468,76171182140357687318487176),(1469,139100905971886),(1470,123705595469960),(1472,106390158035979087915786269),(1473,37783433305410893599178784),(1474,123706400809113),(1475,7708197100478707265419444872511524),(1476,337599989389405125569602069835850476855361),(1477,12618144956902162448454),(1478,1589821251701588036),(1479,1139531116677685405),(1480,76473561146694288360972484),(1481,11806767423241975103520),(1482,13209192872247667769350),(1483,9408938480160461963411),(1485,1724931989905834064),(1487,120960574496901),(1488,139100368904325),(1489,12544222866021097578525),(1490,140754200363189),(1491,1711437685778513980),(1492,1535780805556273184),(1493,9445818464106941382829),(1494,633901471333153050184327495884),(1495,1153054010859307228),(1496,8264902534729476866100),(1497,810733705034899477),(1498,3121493),(1499,114860497212360430753120276),(1500,134153036538020),(1501,3791296842547965798877896812522907600360095748),(1502,37783433282889047305846804),(1503,37783433354950489835978772),(1504,1080947480969355317),(1505,103915996954781),(1506,851279847052804124),(1507,1711436584052219964),(1508,87421443276945),(1509,1157562001888608368),(1510,9408830389920510238877),(1511,1098981675319574661),(1512,1098977826827509908),(1513,139104932995241),(1514,8560081976655388778629),(1516,85768416796697),(1517,1720444882952634419),(1518,12986944728738130296861),(1520,1153061709319880894),(1521,1148555359906676895),(1522,2007230),(1523,120960574529669),(1524,1126034062429560979),(1525,9445872508951535943856),(1526,117108659953811),(1527,36573843403010710727557149),(1528,38386973832974677473402909),(1529,4612231016111485501508),(1530,87421443252360),(1531,9445872506202152616093),(1533,14020088513050473963612),(1534,14899929301),(1535,14020088513050473570349),(1537,29319845718422572300247071),(1538,16712007909),(1539,2555846082063747991168796903096350),(1540,113262449524879),(1541,92919471218836),(1542,96718234826099057001496593),(1543,702630265642000437),(1544,140200550858782),(1545,16443490519),(1546,16712007861),(1549,38388006967749042185682992),(1550,8302025743298779676831),(1551,9224471039423098011795),(1552,761195758737367188),(1553,14093884496542821785631),(1554,1535796200598110268),(1555,37783433282890147018801172),(1556,113260906135695),(1557,1031445275242807492),(1559,12544348967910376710169),(1560,17181909173),(1562,1720444884832100446),(1563,12544348966810663755796),(1565,3137895),(1566,17181909205),(1567,139650795937950),(1568,16443228326),(1569,2535581006341135292622127065735221),(1571,123709756727494),(1572,14430027923),(1575,38388006841633956014825492),(1576,38388006850642804537008153),(1578,87971467567237),(1579,13356122247),(1580,1085491218409136281),(1581,38387490355314592152240172),(1582,118211594305704),(1583,14161346694),(1585,91819959591047),(1586,8301989695258294026393),(1587,9445881516150522241214),(1588,13171484235866900856880),(1590,1153060607928934560),(1592,703177750965524787600768081940),(1593,3189150858733424164177580376726053472253952017),(1594,14020088513050473963580),(1595,1720497666020860029),(1596,1458215),(1597,1153060607123431581),(1598,4686036011203080978492),(1600,25703686248),(1601,4464580491881843671062),(1603,4686036011203080994878),(1604,87421443252359),(1605,9445872513900143747260),(1606,1080980467325198420),(1607,38388007003775639040278559),(1608,959382182505652377),(1610,77380661380307278431125679),(1611,3166850113202627131669033295454382120826470417),(1612,140202833797318),(1613,99516541018265),(1614,38388006954232195318456352),(1615,38388006873161902521286687),(1616,14020088513048594579485),(1617,1031423832416747653),(1618,1482927),(1619,139105066721452),(1620,1612349146718314534),(1621,37783396443444095414935572),(1623,140202833797330),(1624,27918278760),(1625,314470925342916938888374386719),(1626,1359935),(1627,14094924830807268589662),(1628,1080962875139153972),(1629,13577375657532561621040),(1630,38388006850642804872568861),(1631,9482639885309171630216),(1632,1031423831812767891),(1633,14130498728526183006240),(1634,11946737727),(1636,6678405983748827086872),(1638,139654352773268),(1639,1153061709319479477),(1640,36573843403009611350540319),(1641,6494006103054195196039),(1642,38387453524888936023310374),(1643,314474552120375782775898505247),(1644,14093884498192089227295),(1645,1153061708514443436),(1646,17114243231),(1647,136901815607460),(1648,16712081633),(1649,117110136447109),(1650,1139510222869659781),(1651,8855464092651978825812),(1652,810733703222796349),(1653,116009819324548),(1654,9445818456959444811983),(1655,959366238379032733),(1656,77380587633869974691815598),(1658,126035128867289459990429732),(1659,262468981064678267941168398340),(1660,711647912471830561),(1661,1032498818955718821412696924228),(1662,1153061709319749822),(1663,11342651540),(1664,123314603042287727034376258),(1665,968373436022988947),(1666,968373436358566035),(1667,38386973864499874327928857),(1668,38388006895683750760792096),(1669,4685909893919564873760),(1670,1531277205727518788),(1671,12987079838376621506589),(1673,314466089898014508338383159316),(1674,77078171589914098054824056),(1676,9445872510600199241915),(1677,1026918033095172228),(1678,887303695062114436),(1679,990909029970133125),(1680,8560149533948669903012),(1681,936862535100989575),(1682,77380587633871627382005948),(1683,139102516822221),(1684,9150589481488032718968),(1685,626470506219350395132292153520),(1686,119860593524800),(1687,1144034165945630846),(1688,1720472922714226782),(1690,1720444882952609823),(1691,118208238657671),(1692,125908377288852),(1694,76473561164703735578198173),(1695,12987070831176964505632),(1696,208924121587772),(1697,14020097521898996146236),(1698,940910600596194861120471334972),(1699,208915598762076),(1700,118211393142943),(1701,1711436584052031547),(1702,1711436584052023325),(1704,12148088967),(1705,307042983687519092713074475052),(1706,479138177930515798609932275562850868928544),(1707,277330608654923736974124138512),(1708,1148557009375576286),(1709,1153061709319749791),(1710,1603340298196131876),(1711,1148557009375445182),(1712,32038858743756181790359570),(1713,1139542110049312935),(1714,15385147564608570695757),(1715,1711436584052072507),(1716,1603340847951945796),(1717,1612345847981678639),(1719,108211847831765446487040032),(1720,210015244607582),(1721,1720444882952659003),(1723,1157494381789184064),(1725,134702322122836),(1726,1612345847981465607),(1727,8892375587506359509128),(1729,940942028867007175288410374204),(1730,108312969494662),(1731,1026940575633997924),(1732,1711506405389590620),(1733,14430027871),(1734,14899929267),(1735,14429184071),(1736,1720444884026376251),(1737,1098994319703179412),(1738,1148557009375445173),(1740,981902929958592644),(1741,14021056788617746849869),(1743,1148557009375109293),(1744,981902380337037398),(1745,1148548762098712766),(1746,519972560299795235629690440237428496515116),(1747,14093884491595690549279),(1748,9335169515514481582200),(1749,9335151509363249086651),(1750,9150553446643297149048),(1751,9445881505704490705103),(1752,14899929159),(1753,15385147560759206117436),(1754,1117025213370474616),(1756,8560316187477793742984),(1757,9445881516149314142367),(1758,136348636741648),(1759,122060220711059),(1760,38388006895683750760775712),(1761,38388006895682649101434911),(1762,9372067511108141121694),(1763,981897982156251301),(1764,122408425186410819356295234),(1765,119688342092277903713206338),(1766,1116972981131706488),(1767,118210788925572),(1768,17181909221),(1769,1585388571379613728),(1770,12987070831177568526368),(1772,12618144951404268347417),(1774,1130537659036631188),(1775,8276094662233603991440655548694560),(1776,959376134184804486),(1777,118211795656837),(1778,1044949476517675141),(1779,1868003),(1780,1711436585126035547),(1781,8560316187477793636484),(1782,127557309087877),(1783,8560316187478465282246),(1784,9002970490152766840979),(1786,29319919527918515347783700),(1788,9445881521099331322062),(1789,9445881522748598763726),(1790,1148557009174143198),(1791,14430027942),(1792,118211661054084),(1793,38387896273767753061204000),(1795,981897982155882520),(1796,9445881522748665798861),(1798,1787984030600568836),(1799,12544348966810663755801),(1800,117110136324243),(1801,1468220762757849127),(1802,1612345847780614223),(1804,140202431144134),(1806,12544240884268098854917),(1807,5172564151737207329654653166518310),(1808,23690420328),(1809,4464580493531580956704),(1810,14020088513050138124341),(1811,12986944728738130567197),(1812,1153045213557817503),(1813,6678405971101289545751),(1814,16980582625),(1815,881501563393400308432514744324),(1816,140204444623080),(1817,140204444647649),(1818,123709689569415),(1819,122609909424262),(1820,314466089897982970494594555924),(1821,959370086871089300),(1822,9445881521097586303110),(1823,29319661241973536102719517),(1824,99516540985477),(1825,77380144830940816776732848),(1826,11946500231),(1827,97867273543815),(1828,10738671751),(1829,1535779155819012118),(1830,1153061709319880876),(1831,29319919527919614859411478),(1832,1032473428562000832011971362869),(1833,16980582641),(1834,14093884491595489222687),(1835,12986944724889504325663),(1836,11946811551),(1837,16040575151),(1838,27649843304),(1839,8154005873315648618528),(1840,140204444623077),(1841,9445746397715132317841),(1842,14430126287),(1845,1098995421161300116),(1846,12986944728738600329247),(1847,1720444884026613847),(1848,123705595469972),(1849,968389929100058758),(1850,77380587633871626241040558),(1851,9445881507353287975057),(1852,1080994217999245484),(1853,16711852201),(1854,125908847091925),(1855,9002826357370961207429),(1856,139102651064525),(1857,1139528917520195737),(1858,123706400825497),(1859,16846143703),(1860,125908847075476),(1861,9445881507354093740240),(1862,1098999269652856979),(1863,77380144857966262831538351),(1864,1085493419378417797),(1865,1126034062563754162),(1866,9445872508951267090585),(1867,1013394038731186312),(1868,37783433305411992103944221),(1869,9408852908469007302810),(1870,1153061706366836926),(1871,1044949476048183449),(1872,1031423832416788613),(1873,14899962071),(1874,16711590057),(1875,136905372737705),(1876,125908511531156),(1877,38387453493361538668937248),(1878,9187469458837173674137),(1879,1153045214430232721),(1880,9445881516150992003248),(1881,14430126175),(1882,1085493418707820751),(1883,7933032305682778628231),(1884,1360019),(1885,1085495068646211720),(1886,12986944727638752878617),(1887,140199880630437),(1889,37782326446705681365180436),(1890,38388007003775639375847453),(1891,13503584177088541343783),(1892,4686022500404802945118),(1894,17114833145),(1895,24093073512),(1896,1139510222869700741),(1897,9335178535359059173437),(1898,75564874335441879278198931),(1900,846776246755074181),(1901,11342651413),(1902,1720497661725851761),(1903,1148554810553598177),(1904,14093884498193632993367),(1905,12544348973408069525524),(1906,5111771407403501709985380635541640),(1908,9408979022453182972082),(1909,9445872508950931742893),(1911,8560081978854747472005),(1912,6567802082150308675608),(1913,1044928033289609351),(1914,12752216230),(1915,107598567378292548068548676),(1917,1144031963700273247),(1918,1540285504695230486),(1919,13577312602188096593959),(1920,14020088513049064382509),(1921,12617982821817683009561),(1922,1310873),(1923,2576128491667288936085707345477676),(1925,633901773896676373163666931885),(1926,1585320401457225760),(1927,1720444884831969359),(1928,1044931881915850887),(1929,76775202121113060097900676),(1930,2040041),(1931,1643872141999194156),(1932,134705074331846),(1933,725166961448943632),(1934,1720444885033427006),(1935,14020088505352482988085),(1936,63473212974271281556346314211920805919),(1937,1612398076529352805),(1939,111225787599531549473415216),(1940,123153423269941),(1941,7859209275848755560580),(1942,117108257218696),(1943,1013431976714305681),(1944,1720444882952626235),(1945,896324638145159302),(1946,7342511290600270135430),(1947,1157564208629153856),(1948,117110136406169),(1949,9335047910078071152704),(1950,1139534415213011077),(1951,14899929254),(1952,119688268305299409180672066),(1954,13134550210374361653293),(1955,1711436585125765173),(1956,1720444885033427038),(1957,1711436585126027349),(1958,8560104494653659881605),(1959,113945870734198511432958029),(1960,1044949476048052369),(1962,14905541226988472623148),(1963,118211594215559),(1964,945894393560868001294305509438),(1965,564555066070044689668406050948),(1966,1062975419496824969),(1968,1612393127586103366),(1970,1157564200911634496),(1971,138546787590169),(1972,9445881522747389509662),(1973,9482765963555997745204),(1975,123705729687700),(1976,76473302878739515617616004),(1977,1153061708313116795),(1980,981897982156111924),(1983,98966248038452),(1985,138550613057660),(1986,132503634845865),(1987,8892168405978568753288),(1989,77380144812924220183224473),(1990,1603338648727093284),(1992,9003096601389706879145),(1993,8892375604548789969060),(1994,1085493417432424617),(1995,140199276650655),(1996,125906699329705),(1997,140754602934431),(1998,77078319276470423518953631),(1999,810731503931105304),(2000,98966248038465),(2001,810731503931105332),(2002,9335137994714465509540),(2003,1085491218543354009),(2004,11745411231),(2006,9408979020803512574109),(2007,83571004317720),(2008,10201538613),(2009,12819202207),(2010,725165861937610782),(2011,77078245453455433774923935),(2012,4868370107317572902643869789921426),(2014,1013398437112578076),(2016,1080995317309644974),(2018,1013409433303359641),(2019,871558452714113954369969569856),(2020,139646433435701),(2021,1085476375002161288),(2023,4564032444321595421014387428753543),(2025,1612420065218306118),(2026,77380587633869977779019957),(2027,1148540514217484352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc54083991b71 0x28f403d85250356 0x2c9e2928e6c947b 0x3945938d7d0e8d) (w 0x2cc4545882108f2 0xdfc438887710f6 0x28f43008a951e3e 0x1174239800b0bd6)) (q (w 0x1cac09780050036 0x2682005c74b09ae 0x36e40cc8a6f0732 0x2b2c09f81410d2a) (w 0x11cc00585eb00f6 0x2e3a584d708ba 0x33a04ec1bb0139 0x2e23881750016))) (q (q (w 0x5d4067c2e51179 0x17b20bac00b0036 0x77c03e45ed8632 0x1e414e82270e97) (w 0x21dc44685eb1056 0x23143008f1f013a 0x17b4465872b1022 0x268600d82e509ae)) (q (w 0x22fa248cd010921 0x2c0ba82e51342 0xdd2005c4710036 0x41c07d817598ae) (w 0x268609f86951b72 0xf0a51ec0f508e9 0xea45158417005a 0x1a546dc8c5716ff)))) (q (q (q (w 0x17ac03d8acb027e 0x2e66238848f08e6 0x2c5cc89331191 0x24e2005c4710b7a) (w 0x3ec4694471837a 0x13842678adc9267 0xcec10184289733 0x259434a8be505be)) (q (w 0x25c431787cd1596 0x35439b896b0e5a 0x35600589630016 0x16406a8a3313d5) (w 0x1d4424840d58016 0x2fec1bf86cd0e92 0x135c22e8a95151a 0x124615c898e8853))) (q (q (w 0x1d4602c800b12d9 0x393c06e81991815 0x148c26b845d147e 0x3d461088d2973b) (w 0x2ab25ebc8b301ba 0x11e458f887b16b2 0x22cc26b845d17ae 0x370c0bd8a22955b)) (q (w 0x58c3e689649447 0x5ec2b7416389ae 0x29c450d881b13ea 0x1d3c07b84790fee) (w 0xc840b1863b0f4e 0x49c0948a230622 0x6c22e8aad11e2 0x25c429184d712b6))))) (q (q (q (q (w 0x58e4b888b3173a 0x18b4215829f0cf1 0x23c4770856b0586 0x17fc0918a1b1036) (w 0x2efc51f87f714e2 0x148c0b180ef08f2 0x1cf44b885e70d96 0x1d442b3801b08ba)) (q (w 0x354005896f09ae 0x1d3e5f28aca82c7 0x41c07d820b06e9 0x4fc0b68b411b72) (w 0x234c2f5807b0f9a 0x19a447885251312 0x22cc395845d08e6 0x1d440b180d50036))) (q (q (w 0x106c323416d8016 0xef43d4872304c6 0xf2436486cf0642 0x2a345fd86ed06f6) (w 0x1e9e0398601152a 0x1cc3d38ee512c9 0x146428d83990bd6 0x25ac4ad89f70932)) (q (w 0x2f9458f887b0e56 0x1fdc50089f10d3e 0x29bc15c87f503da 0x3af4478835515ea) (w 0x3bc23c8a711036 0x25bc26b801b08ba 0x2c408816d01aa 0x1b123d3c1630ea2)))) (q (q (q (w 0x484092842914ea 0x1641aa8be50f4e 0x58c395896b12b6 0x23c458f887b0ea2) (w 0x11e4538881b1d7a 0x135c00d845d01de 0x2c0b680d512de 0x3b843268bbe8017)) (q (w 0x15ac26b845d0d96 0x1fdc5388a1b1036 0x148c26b845d08f2 0x270c5b989ea81ab) (w 0x15447cd412180b2 0x5b675883a882c7 0x10a614f85e91f4e 0xd9c1658e0d0679))) (q (q (w 0x27945c482931d86 0x1e240b4807f0852 0x229c40087d30eb6 0x6640e7886309ca) (w 0x33fc41288e7023e 0x58c4828b850bbe 0x123c23988110482 0xc6400582bd08ba)) (q (w 0x27b44e1801b13d6 0x1644b688c70242 0x10a62f689ec8243 0x19fc15c8b971b69) (w 0x3c440f6825b131e 0xa7c35c8de7044e 0x164239881116a2 0x2c15e85e900f6)))))) (q (q (q (q (q (w 0x1f741c145518036 0x3dc0eb86070c02 0x280c6d984791e3e 0x12ac40d812914e2) (w 0xc6422e85251686 0x8cc18641d789ae 0x75c482830d9022 0x484214855113ca)) (q (w 0x25b44c6800b118e 0x48600d805913d6 0x4820ebc35105c5 0x6c02c896d05ca) (w 0x11e4539856a8243 0x1546223867e8853 0x234a2f6c543116d 0x2c53646b985ca))) (q (q (w 0x1494481400b8242 0xe7c1cd82c08243 0x229c18b8a2e8583 0x1d460e581cf11ce) (w 0x3a1448285df0332 0x1e9e02c89e50036 0x2c02c873512da 0x3ec123898e8fbb)) (q (w 0x91e0de813d1272 0x1c3c20582731b49 0x202c3c78889030e 0x12ac4fb83e3101a) (w 0x342c291845d06ae 0x3bca139c3450356 0x3ec4c78af51e26 0xaf4123813f020e)))) (q (q (q (w 0x28f4473859700f6 0x17a402c801b1386 0x25b43ee87030e7e 0x10cc32d440b80b2) (w 0xe641bd8a508fbb 0xf041e185371447 0x177c7428585120a 0x178c03d845d104a)) (q (w 0x11dc6da88a294a3 0xfba451c4c709ee 0x1ab437f80430d2e 0x206c53888a2951b) (w 0x131c2b78a4b0732 0x6ac0138309151a 0x1ec22e8247120a 0x239c30a85230bc6))) (q (q (w 0x228e39f89c3147a 0x273c528870312da 0x2cc450d8cb6952b 0x6c2058a94955b) (w 0x1b52205c0590016 0x21543d7816705f2 0x1fdc218842d0f12 0x13640da864f1002)) (q (w 0x3d418b8ba31c7e 0x263c2c9847111ce 0x29bc57a82a90572 0x27b44c6845d06aa) (w 0xb1c3278adc85f3 0x149422e8a630616 0x124416e442d8356 0x18cc216833b15ea))))) (q (q (q (q (w 0x1254461865b081e 0x206440f8a0110a2 0x10cc1498e571036 0x26342ef81c9114e) (w 0x239c4f688110482 0xbe448285251312 0x270c22e800b0dc2 0x3942207c0590036)) (q (w 0x10cc72b881b0b26 0x72401c88a706f6 0x7b449c81070122 0x14944c488e7081e) (w 0x6c22e82f9120a 0x1c9c4f2881100f6 0x29144f687291386 0x102c00586e100b2))) (q (q (w 0x131c5c68e568073 0x229c37f89050866 0xdec14e825314de 0x16c42d982270d3e) (w 0x1174408862303de 0x178c048c6ad0dae 0x1c9c4f28039139e 0x27b439489c300f6)) (q (w 0x2c370840b148a 0xe602c88c700b2 0xbe614e8297047d 0x164205c2e512d9) (w 0x241201cc01b0072 0x16344f6853702e6 0x5ce0e585030a32 0x239c28181cb0b15)))) (q (q (q (w 0xe4005801b01ea 0x1644e18519118e 0x14642cb8f8a881f 0x124601c87a7085b) (w 0x67c47385030b19 0x12444f68163120a 0xe402c800b0332 0x3f042c346338a32)) (q (w 0xd4c6fe8479098e 0xb2a36ac9c319fa 0x3c2344cb130d12 0xd9c14988a7039e) (w 0xc5c36a88010fa6 0x33f419d812d11ce 0x2794319849113da 0x2c00d845d085a))) (q (q (w 0x270c28c88c70072 0x22da078c40f00b2 0x22da216c4ef09fe 0x162c2c784ef0836) (w 0x239a248c9c318da 0x5ce06e80f502e6 0x18ce02c85df118d 0x162c71484ef116d)) (q (w 0x3c44b646d598da 0x356c4f640f180b2 0x1494482800b0a46 0x230e02c85190072) (w 0x209400d40f181e2 0x16446380591386 0xdec62c87a6904b 0x2014538847b0f4f))))))) (q (q (q (q (q (q (w 0x16422e89ed13ee 0xe42488dfc948b 0x270c4128a450016 0x124602c88c701e2) (w 0x31cc3c68b6b13ed 0x12440e788a711da 0x2c7418b819f0482 0x4b467e88e70676)) (q (w 0xe44c6801b08ba 0x291400582a5120a 0x270c46380f1104a 0x31b44e1449180b2) (w 0x1174725847a8f1b 0x33fc08f83a8952b 0x72c54a837b0776 0x22dc3c6807b088a))) (q (q (w 0x11cc248854d0a86 0x2c00d82bd091e 0x270c4128a450072 0x25b402c88c701e2) (w 0x794309449180b2 0x280450d8689092a 0x11ec40087f70eb6 0x27b44c6801b08ba)) (q (w 0xc5c47687a700b2 0x4a409388e7114e 0x6640e581cf068a 0x117474285df120a) (w 0x184e02c89ed0036 0x1e9e7148545116d 0x270c0788613118d 0x184e412849100b2)))) (q (q (q (w 0x15342a18625116d 0x140c0e5858d141e 0x1a5473a458d9022 0x2a5617082df148b) (w 0xb040a584d102cd 0x280434481e5092a 0x20043fb875b0f12 0x263400d845d08f6)) (q (w 0x47c71e468980b2 0x1ec67f8c591362 0x229c476868906f6 0xc5c0cf8633039e) (w 0x8cc093858d11ce 0x11cc1528811120a 0x6c15e845d091e 0x270c07888c70072))) (q (q (w 0x1b5c412849100b2 0x1644b6800b0c26 0x9c18a8272854b 0x26340de890504e7) (w 0x12464f68a3d11ce 0xa12309c0fb0ec1 0x27b451e88e70922 0x4f2248c01b00b2)) (q (w 0x82c54a463381ba 0x204407d898f0466 0x28fc263813d1272 0x212344c6d700b2) (w 0x157c2ff89e50526 0x214403d8811141e 0x27dc51f8809098e 0x16434481c9114e))))) (q (q (q (q (w 0x3b6c00584910072 0x13640da8ba8810b 0x117404288e71746 0x231c4b6801b00b2) (w 0x21615280f100b2 0x6f448282c7004d 0x4f44f68a3d11ce 0x16400d849181ba)) (q (w 0x28f414288e68d13 0xa1602c801b13da 0x80c2c98c5b19a9 0x1d864c6869505be) (w 0x28416e823306b1 0x1d8437d869b0db6 0xc2c68984c709aa 0x9c1a28309062a))) (q (q (w 0x6640de864f120a 0x28f44738689050a 0x2c00d845d13da 0x17da142c03900b2) (w 0x2c3c27b88b70c82 0xcd47d6861d053e 0x10cc1638a628bef 0x239c2fb89e50526)) (q (w 0x2044120833d01ea 0x229c48281290e92 0x18cc0cc81c9037a 0x39407a80f711ce) (w 0x1644c6800b0036 0x239a19ec2850072 0x10ac6da8e3f09ee 0x1ec2f4855f169e)))) (q (q (q (w 0x262430988e68bef 0x4f42fb830d120a 0x2c00d845d1022 0x17de142803900b2) (w 0x80c23c87f91951 0x2d4c11284c70c5a 0xa7c03d85e90abe 0xe4005845d1022)) (q (w 0x283a309c33d050a 0x11e432e84c70bfe 0x206c40f8a7110a2 0x229c14984330ae6) (w 0x24144c488e70392 0x17dc0cc89e5061a 0x1174142833d0c26 0xe4005801b00b2))) (q (q (w 0x3c4152808512da 0xb02042c059118e 0x5a424c807f0106 0x1fdc3c480d31402) (w 0x39d426384791002 0x1b5c4088cfd0466 0xc5c29b852f13da 0x71447388a7120a)) (q (w 0x177c0cc81cb039e 0xe44c6801b08ba 0x2144e786ad118e 0x103c28c800b00b2) (w 0x11e203fc0591386 0x5f426381670f0a 0x241473a8317033e 0x58c67e823311ce)))))) (q (q (q (q (q (w 0x146436b8811025a 0x177c29b8a5881a7 0x11740b980d313da 0x34e02c89cf0d5a) (w 0x270c46381c50da9 0x6c069807e81e3 0x2c04288c70072 0x240203fc0591386)) (q (w 0x34e356876b0d2e 0x2aac06981ef0141 0x2a92096c6ad0c2a 0x229c18b81638526) (w 0x6640e581cf11ce 0x3e9a0b9c9e50bbe 0x22dc21f86750842 0x185409684ef09fe))) (q (q (w 0x24141a281730bba 0x245a096c0591d0a 0x37f420d842100f6 0x13bc27f88b70a9a) (w 0x1b5c40886230dee 0x1ab4463812d13da 0x1e9a096c0591386 0x231c0e280f10f1a)) (q (w 0x1fc09640f19386 0x2144e780390036 0x1644b680590016 0x91a096c8c300ff) (w 0x98c3d441738bc6 0x188c436823f1a02 0x1bf436486db13ca 0x1ab44c686fb159e)))) (q (q (q (w 0x131c24885d6850b 0xc2418a830b050a 0x6ac01383451a16 0x28f44738173120a) (w 0xe4005801b0e06 0x231c03f8085139e 0x1a7c480417380b2 0x3e5c1868a6f03de)) (q (w 0xcd440842a58d5a 0x13dc58e8560861b 0xc3454d86fb0c46 0xc3615286d70d5a) (w 0x2414186898911cd 0x123c0b989ed054a 0xe4005801b08ba 0x159c02c8085139e))) (q (q (w 0x1644b6812d00fe 0x10fc2258dc68073 0x34c488828f0db2 0xb9401c407f8ed6) (w 0x1644b680398036 0x4b63528aca810b 0xf6a005c0850016 0x5ce2198293119e)) (q (w 0xa3e32b88730ae5 0x2e8a152c50b1e75 0x109467e430d963e 0x34b219ec6d70e3a) (w 0x249a1edc9790db2 0x1c3a207c6a51596 0x12d445b452f90fe 0x16bc7b885b48baf))))) (q (q (q (q (w 0x7ec2da45f78d5a 0x10ac5a741fb871e 0x18ce03d82248c27 0x15da344c81b0ad5) (w 0x19fa2bbcb311436 0x1854567877f07e6 0x20c64b46d58d5a 0x11445f5474982d2)) (q (w 0xc1e26083068ec3 0x254a260c4d91be9 0x1e16174877f8ba6 0x1623c6c5d31399) (w 0x10ec15247a78ba2 0x3e143b0867f0daa 0x259448c8615159e 0x1734239896b0f4e))) (q (q (w 0x103c4b68059124e 0x103c4b680590ba6 0x103c3d3896c854b 0xa6410380948dab) (w 0x19d204ac32d066a 0x192c1408451167a 0x10ac150867e8f4f 0x206c0d9856b112e)) (q (w 0x2e8c26c8a711bea 0x3d43d389630a46 0xb2404a88d30f6e 0x25042e6845d0c2a) (w 0x1b544b282a50e06 0x16449388b300f6 0x25aa152c40f12da 0x16415287a78ba6)))) (q (q (q (w 0x2504174840f12da 0x20ba152c40f12da 0x2594645881104ae 0x1734459807b0ba2) (w 0xa944b886d7124e 0xba4207896d00b2 0xa96207896d1282 0x1e9a3fcc3871721)) (q (w 0x103c4b68059054a 0x358c1d98f86854b 0xcac14c86770cfe 0x16c434b8c8b16f6) (w 0x185449381f31f4a 0x1642e686d512ca 0xa94358840f12da 0x249c49088b2854b))) (q (q (w 0x16415287a68767 0x282152c40f12da 0x9ea050c69707de 0x23c411f83730576) (w 0xcec0bd8b1b15ea 0x27dc2b785bb0e1e 0x280450d881b1716 0xdec23b87f714e2)) (q (w 0x5ee291805908ba 0xc0c4c4893301b5 0x3ecc11f87f511e2 0xb7c16e82070416) (w 0x5ec2d7869f0d3a 0x148c02c85cd08ba 0x9ee0f78b4a82f7 0x28437f84c702f6)))))))) (q (q (q (q (q (q (q (w 0x25b402c85cd00f6 0x3cdc3568941081e 0x1b84152864b1aee 0x249c4b286150592) (w 0x97468e417b8daa 0xa8422a80c7077a 0xe640cc81b3112e 0x3d426c8bf11bea)) (q (w 0x1ec0bd809511a6 0x117416482e91166 0x103c4b680590b9a 0x1b544b286151282) (w 0x192c6bb8f370a46 0x1e9c49386e1054a 0x5ee207896d00b2 0x16412ec5d112c9))) (q (q (w 0x130236ac40f12da 0xccc58880dd17b2 0x7cc1d98bb9073a 0x5ec358845d0daa) (w 0x35dc79b8523124e 0x1e9c37082a50c96 0x5ee207896d00b2 0x3932152c61d047d)) (q (w 0xece19683350c86 0x2c7432085d70e3d 0x1bec30e861b1c9a 0x130639386d71536) (w 0x23722ebc65f1c99 0x18742eb465f835a 0x1c2419f8c5a8baf 0x191c5f046d58e1a)))) (q (q (q (w 0x207e634807c9013 0x209621c854f0b0d 0x502417c6db1255 0xfd44bc48738392) (w 0x1bec41786fc9187 0xcf4404482f865a 0x23b617e83369013 0x35c2461c8c30ded)) (q (w 0x3ecc0a849119436 0x245e0da88d082a3 0xa9a417c503105d 0xd547db42a78c62) (w 0x112404684009233 0x24ae31083870a16 0x239c45385031d5d 0x270c0cc819f034e))) (q (q (w 0x1c7c19e85ec8a07 0x1bdc3db86211cea 0x1ca436b86ad154e 0x17b6352897e867b) (w 0x185a310c2b11d41 0x1cd40ee46178bb6 0x24ce39a8e9483bb 0x240249cc1cf1e5d)) (q (w 0x1cdc2ca49018d5a 0x7ee35a81fa92ff 0x33da3b0c7350ec1 0x118c781436f86de) (w 0x26c62e98cba9313 0x1d1a1aec5cf06b9 0x143e84747800a 0x1be639386f88fa3))))) (q (q (q (q (w 0x175a1d9c7270765 0x1ab441745d78cce 0xd5e0d583568ccf 0x1d32417c7031c55) (w 0x17bc4e5474d8466 0xb061b682c09397 0x34aa153c5f1054d 0x118c3274a0f8ec2)) (q (w 0x14f639a853c8c9f 0x2c8a40fc5cf103d 0x357455d4a599f8e 0xdbe1b78bba94c7) (w 0x142416986a10911 0x2a5619981170d62 0x29022fcc1bf0bf1 0x17542574a418246))) (q (q (w 0x1bf436d82a4895f 0x5ea152c32d0df6 0x1ccc3604aa585ca 0x14ba55dc6a50d83) (w 0x14be6fa847906c6 0x3952567c12d0041 0xfdc37b4b118a6e 0x2d2e34d82e29627)) (q (w 0x2b3c4aa8aa5118d 0x89c14f89e4954b 0x77c4e7806f0b9e 0xae416583ef131e) (w 0x1d6c57a82a90d3e 0x20041aa8f9714de 0x28f45d1831713da 0x11744e1824711ce)))) (q (q (q (w 0x5ec01c85cd12aa 0x2a940108acf13b2 0x91e0108aa51d0a 0x11ec5c5837f0581) (w 0x220c4428a7116d6 0x9cc0938c5b0e1e 0x193c1a289d9131a 0x1354013830b062a)) (q (w 0x14dc22e81ab1bea 0x173c4f2427393da 0x255413989c286ff 0x2b3c123890502f6) (w 0x3e9c5118c5884e7 0x9cc1bf847b88ba 0x27640108039154a 0x91c48289ed0a6e))) (q (q (w 0xa12139c17b159e 0xc2c18a84c71146 0x9c6858d130612 0x14dc4ec89c30356) (w 0x273c0108aa5068a 0x91c48289ed04e6 0xa16567895502f6 0x84552853708f5)) (q (w 0x2b3c123890513da 0x140c3a848a3850a 0x27942b385df14a2 0xa1445189ed02f6) (w 0x844aa8273139e 0x2b3c1238905154a 0x157c3208da884e7 0x1582142c72716a6)))))) (q (q (q (q (q (w 0x2c742d3823f060e 0x130434a8a0d050a 0xc1e39386d70766 0x206c40886130ad9) (w 0x239c26c8ba314e2 0x1174247807b060e 0x276401c85cd12aa 0x5ec4e181ab0a4a)) (q (w 0x2a945678247120a 0x91e13987270042 0x5ec010803906fe 0x242281cacf13b2) (w 0x276401c85cd00f6 0x91c4f2809182f6 0x2a944e18503139e 0x91e1398acf0042))) (q (q (w 0x1ca42288b4f1021 0x38f41e045038b9a 0x177c08f833d0b02 0x173c4e78cff0b1a) (w 0x1ca436b85cd00f6 0x9cc123850313ca 0x123c0108aa50072 0x5ec56789d908e6)) (q (w 0x145c23a88e6848f 0x5ec56789ed048e 0x89433582a484e7 0x7ac10582090086) (w 0x208c5dc8dcd131e 0x239c263833313e6 0x1ac422e84751bea 0xe42e682470a46)))) (q (q (q (w 0x2b3c4ec817b1276 0x10c1bf822e8087 0x231c0dc893b0072 0x276437089c304e6) (w 0x2b3c4f6824702f6 0x9ce37085348087 0x472152cacf1275 0x2c1c5e78cf11daa)) (q (w 0x2af408ecca71636 0xcce46382b10d62 0x19143bb893f16f5 0x28fc24b84c7101a) (w 0x91c3588acf08ba 0x3ecc482433d8bd2 0x2d3c19e81230666 0x1b8415285e91462))) (q (q (w 0x114439a824708e6 0xcce56788c70086 0x6b4482827311cd 0x47219ec8c70346) (w 0x17a45a78fb30dc6 0x14dc4828273054a 0x5ec239833d0666 0x2b3c15889ed0d62)) (q (w 0x10c2288735048e 0x9ce03283c0823b 0x241429b847b1275 0x27b408e812f01e2) (w 0x10c39a8567159e 0xa942e780388087 0x10c4f2817b13b2 0x8bc49d4043959e))))) (q (q (q (q (w 0x2b3c02182470dc2 0x13043ed8e4c8087 0x3c66cf87270d62 0x8ba08ecd251535) (w 0x5ec01c86e10b9e 0xe6567824713b2 0xa9401c80f113c9 0xe65678043048e)) (q (w 0x10e0da81b91151 0x143c13b84b50e41 0x18542ed8fd50cee 0x2dec321891d1586) (w 0x3c639386d71916 0x2e2c4fb839f0e8d 0xdca117c52308ba 0x330413a838f00ce))) (q (q (w 0x286c5a4405180a2 0xc1a123c8191496 0x123c03d82851f2e 0x231c07a88e70042) (w 0xa16567803901de 0x270c0778491118d 0x25540bd8285054b 0x273a142cacf0072)) (q (w 0x21404883078b9e 0x3bc46389c313b2 0x2b3c4f280210072 0xa141528acf12aa) (w 0x2b3c0bd803912aa 0x37458c877c8123 0x892142cacf0072 0xcac5bd8f85040e)))) (q (q (q (w 0x1ec152c6b1160e 0x173401c80dd050a 0x2b3c4ec8021010a 0xa2c3d442858122) (w 0x2dec15943338522 0x279402883068567 0xe406e8091050a 0x276401080850b9a)) (q (w 0x6544634051959e 0x374010805101de 0x14656789550072 0x14401c80dd1631) (w 0x8401c80dd0f76 0x190c33a4039959e 0x3c4645845116f6 0x14630a86d70e4e))) (q (q (w 0x274a042c69f05b9 0x17444a640918ba2 0x5ea0cac2e701e3 0x162142c03905ce) (w 0xc1e01c817b032a 0x3e8a13dc27b1021 0x5ec14289590e22 0xc1c01c80590b9a)) (q (w 0x16ec24a433d8042 0x14bc2dd875686ff 0x234404a8a8d098e 0x148c2e6845d08ea) (w 0xbac458807b1296 0xc1c19e86150592 0xa1401c805902f6 0x2804117447b8042))))))) (q (q (q (q (q (q (w 0x2e0407980e31032 0x22c40bc81bd11a2 0x148c123856e81c7 0x1bfc04a88d081e7) (w 0xd1407984c709b2 0x4f40cc80e311de 0x1ec050847b01ba 0x173422e82eb1162)) (q (w 0x252c0bd833d0d5a 0xa1401c80590592 0x25601083070c2a 0x2d1c2108fa71f45) (w 0x19d414c866700fe 0x1cd414284510ec2 0x17341838615012a 0x8401c817b00b2))) (q (q (w 0x109425e8d8680ff 0x17446ca86f91c9a 0x24477487271b3e 0x25635882b11bce) (w 0x22fa050c6b10565 0x25402c40e38ba2 0x25603f80210072 0x38c28b85d111bd)) (q (w 0x2aa40bd847505d6 0x1662079c03900b2 0x37407180eb0ba2 0x1d40ea813c845f) (w 0xa94109822f055e 0x37458c8bd105aa 0x173437082b101e6 0x25403f86b10042)))) (q (q (q (w 0x8400e803900b2 0x346411f401d80fe 0x38a079c6b116f6 0x5ec02c822f85d6) (w 0x3a144cb42478072 0x25438182471da2 0x1fc0108473091e 0x3c1bc4095803a)) (q (w 0x14f4123c013002a 0x13bc27f86971916 0x2540f980d31202 0x8403f801d0e6a) (w 0x1fe2e8878c803b 0x25601c8059003a 0x7402c82e70efd 0xb6a069c03902f6))) (q (q (w 0x1bd407982071a42 0xac40f985b30de2 0x2312142cf990662 0xbac2e982b380f6) (w 0x842e6817b04ea 0x7402c80d3012a 0x233c2b9401d8072 0x1b5c4ba8a16812b)) (q (w 0x46c24440d38d5e 0x1b642348be91126 0x141445b417b8d5e 0x9dc11f430789e6) (w 0x1b6469388b684ef 0xb9c4af433d8d32 0x1246174894088f7 0x186c69386991555))))) (q (q (q (q (w 0x12f6081885a892f 0x2c14243897d0919 0xdca246c5090d5e 0xe541c88013002a) (w 0xe56174840a8723 0x1232205cfa112a9 0x2c3a246c5091d12 0x14147bc43b38766)) (q (w 0x272c32c44c189e6 0x3fc08788588a07 0x143e61f89808a13 0x2afa051c0a3017d) (w 0x251a05fc73509f6 0x83c170452f85ce 0x13cc23484848a6b 0x131445b453d8d5e))) (q (q (w 0x15b620c867a8abf 0x1b5c7048fd70e3d 0x17fc1bd8d688b1b 0x13cc06988108b33) (w 0x1bd4129856c8c27 0x190473a8b1d16e2 0x15b636b8d2d0ac2 0x2a6a309c613124d)) (q (w 0x2c741a9861d0ada 0x1abc24786130ac2 0x16322b0ce090ace 0x2b0a2b0c56106aa) (w 0x3bac7d9456d8db2 0x25e41fc84868b1b 0x184e36b86af142e 0x3caa30ec43b0781)))) (q (q (q (w 0x33f2322c86f128a 0x34c58e8e070a86 0x199e27d88cb1c12 0x2d3c1008ef30751) (w 0x11442f48fa7173e 0x199e27d848f0cce 0x166a33bc2e9123d 0x34bc4b884691476)) (q (w 0x17a449881dd0c86 0x13ec77580f30532 0x3fc4ca83748b37 0x159410084690912) (w 0x1a5e0e28fa7173e 0x742371caf50fe9 0xa641508afd065a 0x109420f89311f4e))) (q (q (w 0x1abc55f8baf104a 0x444309432d89f6 0x10e42c346f589f6 0x31b40b7848c8df3) (w 0x1d1e2228586891b 0x5bc47687b71011 0x13ec3578aa701a6 0x1e3677580f28ea3)) (q (w 0x1eee08882b106e1 0x2c0461a82f70691 0x8143cd87c285ef 0x2a441cf826b05ee) (w 0x18bc49189151602 0x18c41cd8a3685ef 0x1f0e6b889e08f37 0x15ba3edc10b090d)))))) (q (q (q (q (q (w 0x3402406c51b099a 0x13362b9856f099a 0x1582411c10f10b5 0x192c37089711aee) (w 0x169423187308ac3 0xdec2c98495146e 0x17a41e083c30732 0x4bc002896500f6)) (q (w 0x2cc4500885f13fa 0x15cc2158f0d10ba 0xa92231c8671042 0x1ec2f482a58222) (w 0x17ec2d247319282 0x25c458e837b053a 0x164c1058af5090a 0x3fc3fa8ceb155a))) (q (q (w 0x2e7c2198897027e 0x21744b2896b00f6 0x4fa2fdc85f13fa 0x209609782b315b6) (w 0xe2c03d85e30785 0x17ea467c42b1147 0x15cc2b784c70e62 0x1abc35e88671042)) (q (w 0x2e7c67547318042 0x388c7bc84c71a4e 0x14f41df8275082e 0x228c1c58b650bc6) (w 0x8403d87311203 0xdd47c28f108e63 0x118c1e080ff05de 0x2e7c2b085e9027e)))) (q (q (q (w 0x8435785fb00f6 0x15bc26385730856 0x1cc435e88671042 0x219c4108573119e) (w 0x2252231c0210d7a 0x354c57c8433016e 0x77c1268399043a 0x1e7c2d285a1172a)) (q (w 0xec10583c906f6 0x20342c98d6f090a 0x3fc55b8ceb10b6 0x253c4a6813f0282) (w 0x27f4173812f000a 0x1af4433882110be 0x1ec5688b9f00f6 0x219c41085731e1a))) (q (q (w 0x743708b310d7a 0x397423180210d5e 0x1ec480403b9cbe 0x8423182e70076) (w 0x28201dc02104d2 0x23ba05bc8ef0222 0x9a63938d5b1b2a 0x23bc05b82b10e99)) (q (w 0x146401088f105ce 0x3da205bc03b0a4a 0x9a6393826905ce 0x2c6c5f482b71f71) (w 0xd545f1808505ba 0x1abc36b80b704d2 0xec29285190042 0x9a634e87f8816f))))) (q (q (q (q (w 0x25c409f82e715ad 0xec29180b700f6 0x215a01dc021003a 0x22ca05bc10515ea) (w 0x158617384638076 0x3ba213ac5e304e9 0x1abc6f38be919d6 0x2dea2fdc6d70042)) (q (w 0x1cc6158833113c6 0x338c3988f990bf5 0x215a2fdc2b10042 0x2c6c10580a1020a) (w 0xd9a3a6cce305c2 0x3c343f98c5b0636 0x219c3e988210ae6 0x27c431d86bd10d2))) (q (q (w 0xcec59989fb0e1e 0x280450d8d730e9a 0x22a423188c1000a 0x17ec4658021152a) (w 0x397401d85611162 0x1fe65568e5c8637 0x22c42fd88cb0636 0x118a18dc03b0ac2)) (q (w 0x14fa2b0c03b1f42 0xd542b08ce3016e 0x148c29288cb1156 0xec01086e10636) (w 0x22a454a8560816f 0xec23180b7036a 0xbac4a082e9016f 0x116c641431b816e)))) (q (q (q (w 0x20bc7cc8de71dd2 0x1abc17582b10e62 0xc6c05b803b0042 0x48c1e388f08077) (w 0x15c0738134878f 0x17a424d82250582 0x217423287771402 0x39e35e8c8310d2)) (q (w 0xcac5bd8f85040e 0x19ac37f4463878e 0xa647c28afd0db6 0x4143fa820b01ce) (w 0x343c1e38463160e 0x2dc357897111a6 0x8418d8a9519c6 0x25ac2b784c71e1a))) (q (q (w 0x1fe44b840e79c42 0xbac4b3803b01ce 0x414371403b816e 0x23c4671876706aa) (w 0x178c5b340e792e2 0x149417580e6878f 0x8418d803b0a46 0x2a545ec403b816e)) (q (w 0xee05b803b0636 0x349a05bc5d31189 0x105c1d4801304d2 0x1ec451853d077e) (w 0x2dc073c38b0d5e 0xea134c5cd00fe 0x123c073831b84ba 0x118e01d85cd0042))))))))) (q (q (q (q (q (q (q (q (w 0xc6c1c582850f25 0xec2e6802108c6 0xa9401d81950637 0xec2e6802100f6) (w 0xa960078376832b 0xc6c01d8195045d 0x123c0738fa0832b 0x65418d803b0b9a)) (q (w 0x81c10f422f8042 0xcac5bd8f850637 0x65411781f31f32 0x65601d85cd0042) (w 0x1e12117c2af03a9 0x1fc134838b050a 0xec2e68021091e 0x17544b2403b832a))) (q (q (w 0xe942b2419592d6 0x21d4437846904e6 0x11440888a3b038a 0x1cd427d8baf157e) (w 0x13ec357849684d3 0x230c3a8859084e7 0x1b5c39486130dea 0x2f32142c4fb0d5e)) (q (w 0x13c1dc42af88d2 0x2b5c46544638786 0x125e01d896288cb 0x2d3c20f86450d2d) (w 0x2ebc7d38b9f04d2 0x2fc2f4845104e6 0x3cdc27d86af091e 0x125c01088b30076)))) (q (q (q (w 0x30fc4c08f5a8a7b 0x3fc3fa820b15ea 0x177c0e281cf027e 0x13ec5cf807b057a) (w 0x14fc56889408a7f 0x125c010807b050a 0x25ea29ec8b30a7a 0xa64498867f0b32)) (q (w 0x114417489410f1a 0x1af442f89fd0bd2 0x125c27d896504ba 0x8401d848f1e6e) (w 0xaf4248453f8a7a 0x124439889408923 0x258c27d86af154e 0x1d1c1ed44918076))) (q (q (w 0x25c417b85190df2 0x13ec4b586af0922 0x2cc4500803b12c6 0x259435e885d1436) (w 0x3bfc30180d085ef 0x1c1417a40d18cae 0x4143fa806715ea 0x347c17489410ece)) (q (w 0x80c47880d10856 0x2a447378399073e 0x3d9431789231952 0x286c428879b05ee) (w 0x21744328a011662 0x25ac4b284fb0d7a 0x1fc4b1895b12ce 0x8401d853d0a7e))))) (q (q (q (q (w 0xb9c3dd894a85eb 0xec17a88bd0d5e 0x1cd4196866685ef 0x1cd4196859a87b7) (w 0x46442b432d87b6 0x2ebc71b8fa687b7 0x2d3c1d286968923 0x2ebc7d3849104d2)) (q (w 0x123c134c5e908a2 0x1cd427d80210d5e 0x9a229ec0bf0e06 0x2fc39a84fb0d5e) (w 0xe642cc83b8817f 0x12542f484511556 0x14dc61189fb0d92 0x280427d86af068a))) (q (q (w 0x16343a642699436 0x27f413488ab1f3e 0x13ec35e885f10ba 0xcb429e88bf0e6a) (w 0x9a617b82f50042 0x1abc4ac84651999 0xbd400e828505ce 0x1eda142c26905ee)) (q (w 0x25e44048731091a 0x1ca455380d3163a 0x1abc14288cb0dae 0x9a417b84fb0042) (w 0x2c441738824850b 0xb9c477432d9436 0x1ec742813f0222 0x7435e885d065a)))) (q (q (q (w 0x298c0f088b0865b 0xcfc1a1874d09d6 0x119646080050676 0xa4c1b38ed31361) (w 0x16240cc81c7111a 0x284458086c90a32 0x22ac068842b08ca 0x32a45888e6f073e)) (q (w 0x286c42889230f36 0x21943e989fd1662 0x1af4434885f10ba 0x230427d80050d5e) (w 0x22fc462862f0b26 0x841348285065a 0x1242068c2f705ea 0x9cc5d780bf128a))) (q (q (w 0x34403f80e30e6a 0x8424782f709f6 0x10ec223800e817f 0x4941cf849a81a3) (w 0x9a60e68f2e838f 0x496092839f0769 0x2fe17a82eb017d 0x1962139c5e301cd)) (q (w 0x123c13942858522 0x22cc139c021017e 0x4445d842f585ce 0xbd42cb88bd1296) (w 0xee01d8021017e 0x7cc0e9869d078d 0x13ec13988b105ef 0x2fc01082f50076)))))) (q (q (q (q (q (w 0x9ce17584968077 0x13ec17482f71281 0x8405f803b04e6 0x1e3201dc03b05d6) (w 0x6ec44740bf8472 0x10843234273836a 0x2d2c253827f05eb 0xbde38f87210d32)) (q (w 0x24d2196c2e512cd 0xa8c56543b59596 0xfb21e3c93514da 0x17a477743ed80e2) (w 0x464651446580e6 0x15246098e32891b 0x125e35583b48923 0x16ac12d85d70c4d))) (q (q (w 0x333c66f88b50bda 0x125c4a7453d974a 0x3b607689d9065a 0x13fc009800f0fcd) (w 0x32bc75186931cea 0x152467e86d70ef2 0x1ca467e842106a6 0xcb664c85491bfa)) (q (w 0x2912076c0ed1181 0x1b5c17082df06a6 0x174c0b289c8892f 0x125c10185c3122a) (w 0x259a0b2c5f30be2 0xb9c4a744978356 0x20846e981648a7f 0x59642e88671662)))) (q (q (q (w 0x17444a789211391 0x59435e82e70042 0x125c28c8a8913b2 0x246a0b2c55d11fe) (w 0x275417085d30406 0x1c94393871713b2 0x5962f985f102ca 0x170407c83991bfd)) (q (w 0x17cc2f889d50ba6 0x14fa07cc85d1662 0x253a07cc0f91b2a 0x1af417385d30ee2) (w 0x27844b3816501f2 0x3e64f08ecd13b2 0x278407c832d1379 0x59629f896681f3))) (q (q (w 0x1a843f3898b1cfe 0x32bc79f80530d26 0x124464c89d90ef2 0x20cc10b432d8a92) (w 0xe6410184d70b96 0x2ff42528f3f133e 0x85e4ee85f30be2 0x135c4cf890d0a7d)) (q (w 0x17bc0d58a07098e 0x157447f89670bea 0x26f44ee82170a32 0x3ab4470432d865a) (w 0x131c26b84df133e 0xcb41e389d8892f 0x26bc4f080ed01f2 0x35c428c821681f3))))) (q (q (q (q (w 0x259a10bc8711436 0x267c486894f0632 0x36246a084c709ae 0x259a10bc9dd042e) (w 0x1f9a196c94f1c4a 0x214c0a080fb0096 0xc8c4708fbd027a 0xf1e2fa85ef1c4a)) (q (w 0x20dc7cc89151391 0x80c38588850042 0xac416b82df0676 0x350418483c7129e) (w 0x26f44ee85f10bea 0x1e1c2504217842e 0x35c438585190676 0x17d410b88711436))) (q (q (w 0x1a8475942178be2 0xfbc4e4453f85ba 0x173458d823f122a 0x2ca441b86bd0042) (w 0x80c29f87c3110a 0xb741708085056e 0x85e10b87030be2 0x1ec6e78035077d)) (q (w 0xe642e6893519fe 0x17cc2f885cb0b86 0xb7c15881648a7f 0x221441b853f0406) (w 0x17d410b833b0e16 0x146438741658be2 0x85e1708f3f0676 0xed229fc6a50769)))) (q (q (q (w 0x33521dac2dd0d2a 0x15862f885f30b9a 0x280c2b08c150659 0x17d42f7870f1106) (w 0xed419d82030be2 0x17122b0c53f13ba 0x1a4c36285cd0dde 0x146425284a10732)) (q (w 0x17cc2f885f50ac2 0xed61da833b0406 0x1b9c1e384971379 0x85c4418a031a82) (w 0xed416f82b1129e 0x17d42f7853f13ba 0x5944ec42178be2 0x17740104165842e))) (q (q (w 0xed62f48020842f 0xf1e36184171e31 0x21c224bc5cd0d89 0x31e42e5453f9222) (w 0x3e40b280ec8ac3 0xc8c50240ed935e 0x192406640f989be 0x59611983cb088e)) (q (w 0x16364e2873713cd 0x166670a840714cd 0x166e1058a93023d 0x2f4c4cd8b59134d) (w 0xd9c14989a31d4e 0xc5c0d887c910e2 0x1fbc26280148b57 0x62c0c4868f0d26))))))) (q (q (q (q (q (q (w 0x1ec0f681651456 0xfc3e685df1596 0x179c14f85111e22 0xb0c0af870317a6) (w 0x1734646865a807f 0x269c35289a30d8a 0x1f3c501885116b2 0xa4c21983670f96)) (q (w 0x23dc0da803f1346 0xfe18b899b004e 0x1d3a096c12d134d 0x227446c8947007e) (w 0x6f42cd88f312be 0x1ec0a0813f0386 0x1d3c19d803e8b8b 0x70c44e895f146a))) (q (q (w 0x166c479894711b2 0xfe0a081bd027e 0xfe01f86691351 0x2ac44d18ea70b89) (w 0x1a944ce89a70632 0x30543628c05128e 0x26a419d82030436 0x29bc16e82df12be)) (q (w 0x1bc03187ef0572 0x1ca46fd403f807e 0x11440e988c28b37 0x171623484ef0db2) (w 0x26d22ebc9a515a6 0x161c2eb801d1d46 0x374446145ed89de 0x1b6427786a508a2)))) (q (q (q (w 0x13bc2c385ed0be7 0x17ee175895e8bdb 0x7401d86039172 0x171635785c48c27) (w 0x3a8c4b082eb1175 0x162c0e285ed0c26 0x2bec7d045ed89de 0x161c22981d10db2)) (q (w 0x184e2f684ef0b16 0x1a8c19b85a90d21 0x1bec37b88c31e16 0x25222d4c6d9079e) (w 0x74358862785ce 0x56415a85a88c8b 0x3c2c17f833702d6 0x130c36c83cf0df6))) (q (q (w 0x11440e584ef0c8a 0x74195862682d7 0xcdc490892e8657 0x1bec4618f0b0656) (w 0x3a8c0b584c50d26 0x1b641e786130396 0x114400e85ed0b16 0x25820b5c4ef0b0e)) (q (w 0x5ac751832b803a 0x3a8c2f989b482d7 0x5ac00e84ef0b0e 0x257c01d896082d7) (w 0x130e490892c866f 0x22e40e88afb0ced 0x257c261852e8b53 0x230c6e885d70b52))))) (q (q (q (q (w 0x17142f6858b0db2 0x13bc2c3845108a6 0x11ec56a44c382d6 0x161c2e284c315a6) (w 0x39d20b5c16b09de 0x744a444c38d26 0xe4569452f928e 0x743f74039936a)) (q (w 0xe8c24f45a98076 0x175e4fe8d688b8b 0xdda2e2c5470b89 0x171454e87791bda) (w 0x17b62a384390746 0x5aa2f9c5471cc5 0x178c01046138a82 0x191610e80208c4f))) (q (q (w 0x1c3a333c0670041 0xaba293c5270c6a 0x3ecc16e42af89ea 0xf5e2a483d68c6b) (w 0x39aa334c0771129 0xce234bc6950d42 0xa2c6ab415782ae 0xddc24f42898512)) (q (w 0x1644b0433986ea 0x1bbe39b8c308dc7 0xc2418f8ab705a5 0x85449646f5857a) (w 0x2f4460a8b1d05b6 0x333415886ab05aa 0x82c49642158d56 0xac410a88f305be)))) (q (q (q (w 0x1be618b8026842b 0x1c1647b803f1259 0x257c398c319004d 0x269c5e9892c8e8f) (w 0x1b0c34a8c648e9b 0x23da3a7c7371d4e 0x8c01f89a90e8e 0x1d343a7899b125a)) (q (w 0x36e201fc215128e 0x128416f820b16fe 0x2f9438b86930d2a 0x4fc3638c050d8a) (w 0x9c4d485eb00f6 0x4b410a89470632 0x286c2d5412d92be 0x1b2c64683450e16))) (q (q (w 0xfe01f8215128e 0x227401f88911351 0x72c0e789a711b2 0x4b44cd895f1c5a) (w 0x1c14496807b0282 0x4b617288b8807f 0x2be1e583f1015d 0x85600e803b1335)) (q (w 0x7bc05d810b045d 0x3bcc7888e49027e 0x228c1df84e900a6 0x8be03d85e30716) (w 0x89c33980350785 0x154c7bc43f180e6 0xec29745ab8ab2 0x17643fd452f9292)))))) (q (q (q (q (q (w 0x1d1e3958ab48e0b 0x37f229dca470a75 0x131c376474d8a92 0x167e1bd859f090e) (w 0x642206c40d15b9 0x64625280a90846 0x2a12211cb5508f1 0x384c2e0474f9902)) (q (w 0x132c6f447518b86 0x1b2c20a86588ecf 0x105630085cf0c5e 0x1dc62728b551955) (w 0x377a3c2c4cf0dd5 0xdd425147878a3e 0xba44c747bb86ee 0x1f3e35b84848f87))) (q (q (w 0x17342ea8b771b0d 0x1ad46c347fb8c96 0x2fea3fdc5d50ff6 0x29b401048258d06) (w 0x1b3427382a69067 0x31d4376865703c2 0x280c428807d1e8e 0x180442f886513fa)) (q (w 0x5c21586bd0646 0x381c03d87db0776 0x263c40785d50f86 0x1fb424286a90d5e) (w 0xdd41b983691856 0xf341e983d906ee 0xb9c69643698fd6 0x280c78f8d2c8f87)))) (q (q (q (w 0x175430086bd10be 0x1abc4c787ed101e 0xf4c1ec86a90d66 0x1f6e1b484c7079a) (w 0xee41df807908b1 0x144c085816090df 0x21bc2f5898f0b52 0x36841ba83730c96)) (q (w 0xf341e983d90f76 0x263a0b0c3690fd6 0x1ec1df85eb0f86 0x122c0b084fd0236) (w 0xaf41bb837506e6 0xf4c3ed83690fd6 0x2dda0b0c3d9079a 0x174c02c43698bc6))) (q (q (w 0xf643dd8da10f87 0x5843f783cd07a6 0x215c17287f482c3 0x17ac1df807b0fb7) (w 0xdcc3f58161116e 0xf341e983d906ea 0x584752885a82c3 0x33d438c86ec90df)) (q (w 0x361a38cca030c02 0x1af442f871906d2 0x1fbc35b8485098e 0x16a43fd880f0036) (w 0xde4325886f131e 0x36841bb83730fce 0xf341e983d90f76 0x5863f5816110b6))))) (q (q (q (q (w 0xc4c192817715b9 0x2b821b4c4e709a6 0x82c10e45a98d2a 0x5ae394816a8e33) (w 0x31d23f3c10f0915 0x1b2c3ae879706d2 0x286c42f8a030c02 0xda6432885110ba)) (q (w 0x1fae4cc84e5095d 0x1fbe7d3872f1c79 0x388c28c834d1c3d 0x89c7c287ef1356) (w 0x67c3f589b30bd2 0x81c4ef88db09ca 0xc241a7868f0406 0x266416782d5136e))) (q (q (w 0x338c0f8806f1da2 0x337447c82b1001a 0x25241ce89ad0ba2 0x8417588bb05ce) (w 0x1d42f48226869b 0x7ac14f89df03aa 0x3f44c58ca5027a 0x21121a7ccdd0562)) (q (w 0xd3e158834f15c2 0x26dc4fa8a4d1685 0x23e41a28ccd0d62 0x26ac17389491df6) (w 0x3b123f5c7031332 0x26dc2e888db09ae 0x104409e80a1037a 0x841ce89ad0fd6)))) (q (q (q (w 0xb9c4a482eb1176 0x21123f5c9991356 0x1fac3f7c0fd021a 0xb9c4a482eb1176) (w 0xb9c4a482b115c2 0x4341a647eb8042 0xb9c4a482eb1176 0x28425789b6869b)) (q (w 0x7ac4ef88db09b2 0x26b4158898b194a 0xd3c07e89871366 0x26e46a8834d108a) (w 0x22ec01089990fd6 0x26ac173894905d6 0xac475f80088143 0x444031813e869f))) (q (q (w 0x369c5998d548fd7 0x20841b385a31ade 0x1f4c4fe8b311436 0x21a442f885d10ce) (w 0x17442c986bd190e 0xcec77d88f90356 0xbfc11f8b1b0822 0x26e43f588451c22)) (q (w 0x7ac4d68309069e 0x338c1ce82d303be 0x28408880090d6e 0x252415889771356) (w 0x8417588bb05ce 0xbfe0888e3a8143 0xb4416785a90fdd 0x143c38c42d18562)))))))) (q (q (q (q (q (q (w 0x3f44228af5132a 0x3a147828cff039e 0x174463e434f80f6 0x26647e288db09ca) (w 0xb4418482b10012 0x3b444db8621135a 0xb7a004c9b9069e 0x26ca168c2b10426)) (q (w 0x2bd462c8fcf1e46 0x3f40e788450416 0xb4409f8a350282 0x27f459885a506f6) (w 0x164c35e885f10ba 0x7cc0f889ad0ba2 0x25244dc800903be 0x8417588bb05ce))) (q (q (w 0x3f467f40098142 0x246a8834d108a 0x8417388bb1292 0x184051400985d6) (w 0x1a143458bbc8143 0x2f2168c7590596 0x3a8a1a6c0c7083a 0x1cf4361434f8aaa)) (q (w 0x1a163428c74883b 0x1a2e21084250949 0x1d661198b3d0199 0x1fae23586b71be1) (w 0x1fee19286090dd9 0x15ba422cb271211 0x21d626f886f8342 0x161a447c5411d45)))) (q (q (q (w 0xb2a45ac43f0e6e 0x20b43ad88790d0a 0x1a16300807d1062 0x12223f3c38d0fcd) (w 0x414244483189ea 0xdd2467c6b708d6 0x1542470c03301ae 0x19442d49018c3e)) (q (w 0xf2c1ea85129213 0x24462918dc0921b 0x246e6cc83a3001d 0x1dfc4aa8adf0d89) (w 0x3de248ec5cd0c96 0x247e25a841907e6 0x131c26f8ab70911 0x1b2c698492188e6))) (q (q (w 0x24b67538924924f 0x2492498c01b1249 0x11047bc49358bc2 0x1a845474441889a) (w 0xcec1a282dd11de 0x1a9c49a86c4889b 0x22540198e96926b 0x1bc1438293044e)) (q (w 0x88c0ef881e927f 0x80c492806f127e 0x18042e7835d1952 0x1b1c39b89531972) (w 0x24d44a68a5712b2 0x2b24360481f9282 0x82360c81f12ae 0x17ac492481f80de))))) (q (q (q (q (w 0x6c4a346c18d82 0x1734492894f187a 0x25244ac872d14ae 0x251a49fc9590a92) (w 0x24c62e6894f1262 0x12c42d83b11891 0x1a4c34a8ac48763 0xec40a0857d0d86)) (q (w 0x80c07043b18d82 0x1cdc581834512a6 0xec436386c51282 0x146449f854b11de) (w 0x249a1d8c935129a 0x250434a8ce91326 0x25d628c893f0d8a 0x4f407f8e4910b5))) (q (q (w 0x25d44988c3d0afa 0xec636083b11292 0x216c0258a191291 0x50406e80fb156e) (w 0x2fec43b8a8b1ce2 0x57c0e5892d12a6 0x24d44a686c10762 0x2422025c93f0d96)) (q (w 0x72c738814101f6 0x32d44fa43b18d82 0x21c442d8a1b18c6 0x33a409e8c7501fe) (w 0x251c61e89410afa 0x1b041d888d109ca 0x253402586cb0a32 0x210413e893f126a)))) (q (q (q (w 0xec61ae89228097 0x28ba360c4a50732 0x72c477889519d2 0x50451a8199039e) (w 0x242603d89249083 0x255c36089491082 0x1cdc4a989410e66 0x256449a894d0096)) (q (w 0x82025c8330e5a 0xa0c11f46c18bce 0x2b2456589249083 0x372c3688c349263) (w 0x1f663f087d90f46 0x80c1cc8b2105c5 0x3823f0c5c30b82 0x1a8410182dd0676))) (q (q (w 0x12942518dff0a32 0x110e2218f78926b 0x10fe21f844b1ef1 0x162c2c885410881) (w 0x17cc2808f788b23 0x7360e6859109e2 0x164638d868f0d85 0x119c54b85c51ef1)) (q (w 0x97c42045f38d52 0x97e17e867f0cfa 0x18144d8824300f9 0x21062918a3e8487) (w 0x180449fc5cf1ad1 0x135c22e8df492eb 0x25e673d892492ef 0x29024bdce7b0041)))))) (w 0x1d424bec45d09ae 0x2cc450d87518fb2 0x26062238e428fb3 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(4,117655865049153),(5,761166618121920597),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,6235476935654773530676),(14,16979255381),(16,168),(17,140204444623017),(19,4685909879624235917343),(22,13221699717),(24,125355601207437),(28,1139547061610004600),(29,139102516093015),(30,1121530463808921769),(31,136903425990740),(32,1724939137402322982),(33,702645111263600673),(34,13209192872247667769367),(37,1121520014354227252),(40,77078356138428975835414709),(44,66527433515093),(45,2435051291319650533380),(54,127557107327109),(62,1603343596999450660),(63,131956697145449),(66,1859774),(67,15089778950056423038980),(68,59243416400319521383055493),(72,1144039658134380649),(74,279807698175895012607363776544),(77,4464580493531446640672),(78,34156139369260889183625233),(79,25233924197),(80,7674566198024459092103),(81,62870046294216368882516103),(82,72845455265533977341075596),(84,67102983767833649421090950),(87,628946386445513111674153205934),(88,38387896215219308503482400),(91,1080947481573662744),(95,9445872508950931792053),(102,8892402627796626940069),(103,1008889885857685557),(104,132505782591621),(105,9445881522747256512685),(106,38388006967742993730805780),(112,4685981957011764920358),(113,1026904286045216792),(115,76473118411317473239703705),(118,876630),(120,1026919679208005684),(121,9445872497403442348204),(124,37783433305411991298637853),(142,77380661434362020106969276),(143,954862087519248519),(144,8855148785700870807639),(146,15237506058023543709703),(150,954846689523933237),(153,269902967459890680502558244892),(168,11678351519),(171,76169300279688057769386131),(174,2251617368972795316747496375877660),(176,80273342496881),(177,314470925601171357020625043473),(178,9372031484511756066981),(181,1148557008301703387),(182,633902378027490729660893233286),(185,34156213156237184156049425),(186,109413353537668),(187,945897415875457571913424764975),(189,626465972304764443507993837720),(194,8701468188776658409987367395074069),(198,9408979025203170083004),(200,67103315809226976193020038),(202,1080989263015518272),(227,1540282755445891079),(230,77379554458542322947858484),(233,125908847075538),(235,97868280283295),(236,15827743316089401245725),(237,136905574195369),(238,9335137996365679403184),(243,1315079681447600132),(244,1315106069726666756),(251,99517413433477),(252,307042983687519092713074475045),(253,1044961022799421573),(255,309514329740872988338164072470),(258,161631296610310),(260,8892375574860163776647),(266,1139533859148005463),(267,16175145189),(268,1711437685778645052),(279,8449617709737545375897),(280,1769972931565568044),(283,1013422629388877957),(285,1612345847780466735),(286,1612356293946572838),(287,12483674284),(289,111234310058350045987381293),(291,124809201172684),(292,38388006850641155940950047),(302,125352446599232),(303,77380144830929270763659440),(304,8264848494286016135264),(308,1013431976714281105),(313,702640713217089569),(314,1139536611954204808),(315,105015844151468),(317,9408924972660785750152),(318,1121520014353891380),(320,8301926638814518706240),(322,111225344864161882050142253),(324,2150158271677774314969489882882095),(327,279807698323500492044639010848),(333,119860593524904),(337,141304358936791),(338,8043730788922128744582),(339,34156249986663390040768556),(341,6567612909522462163006),(342,102266125492391),(343,1148538315798208669),(345,1080956828496298008),(352,32039855025575894636969988),(353,11544109215),(356,129757741392005),(359,103366241058964),(360,37782326446705681499455508),(363,1556661),(364,125906229428372),(374,10268868641),(378,131957435981998),(379,9445881515600565166270),(380,102266461036689),(381,4464580493531580858400),(383,959370086871089305),(384,3969701444003846685828913103337775464681340994),(386,38387896287284599928373328),(387,9335169515514951745656),(390,15827743311141397766173),(397,1044931882318635172),(403,38388006850641155605127193),(405,139102582906944),(406,14020336212679850819691),(409,15089945617330784911409),(411,1139528361589768256),(412,999917324575228036),(414,9335183041157240832120),(422,7637744768020833730696),(423,14698602655),(427,38386973832971928358608918),(430,13245334270803194978369),(431,38388006895679902000398401),(436,7646782895129759540974500065067037),(439,462804790350093481308189430282135533568004),(440,9003038028203050606740),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(447,12618072903706640834642),(448,1747442840008957956),(449,1459221259950268420),(456,1031444175731146949),(458,16643432473),(459,1026937276964839556),(462,125906229469332),(464,1468220762757849094),(468,117661570228358),(472,4686036006804832960577),(473,9445881522748665733277),(474,1974505),(482,15385052987366054707277),(483,9445854484106726482127),(484,15053020595190753755202),(486,112709740839044),(488,14020088513048594620445),(489,113809252466820),(491,1148557008301646014),(492,120406322233476),(493,64381978300462753186365464),(494,1098999269653364805),(496,8301917631615263965248),(502,14295441541),(503,9335097462319832473769),(504,77682376285811485768327301),(511,5111761501465224958596606862622853),(517,1116991673835462708),(518,2150170653798176453410861072367660),(519,16980582464),(520,11745435807),(522,4686036006804832878640),(526,9372081033456123773152),(529,841837010110502034875311685652),(532,29319919527918515348176916),(534,9335169517714511872120),(539,831929559901757939104627564577),(543,8892344073304956895284),(544,8302016732799110881332),(545,72845824353562029527801908),(550,68010010263992342462062644),(560,1098999269787607236),(561,127557309071495),(562,1085464278830751877),(568,761195758737367173),(570,38386973832974677137661972),(573,116556353404981),(576,9445818463007429894320),(579,120960574849172),(582,1031441424804364421),(584,140204444491991),(585,9150598490336890331256),(587,16712106089),(597,29319845718422571964424214),(598,1531276106215890964),(599,54709354136824269641654364),(601,126035018123768025208995866),(606,64381941429492603098791988),(608,9335047913926496256052),(609,77380587633858431497527470),(614,8276094662233603991441753449431069),(622,37783396443450693290033181),(625,846776246419562643),(628,1044952774448578694),(629,3910970977696532979718),(641,500914421684384458613345004665379018375214),(643,117111746961556),(644,8265100695865148883040),(647,9372026958370261155984),(648,1135030266232471708),(651,139100368904345),(655,12986944727088862855199),(659,14093884491595690663998),(663,1139528365549494324),(666,104465282957446),(669,2150173131189928875084353894891550),(670,1153061709319970997),(671,209465488793694),(680,9445818463007429730480),(687,5071216486275903656476699322957944),(688,1612386530516287558),(694,9445872508951536042203),(699,15237582624166152749094),(710,9482761497890326970464),(712,1153061709051445470),(714,1153054010859307168),(716,108211478896877923908313158),(717,9408979020254092705998),(719,940898810617582739228304310309),(723,1153061707239014572),(724,16443056263),(725,9408843898519966613556),(726,38388006882168002063015965),(729,1062977070777794724),(731,13135149224309576999010),(732,1143997876692066357),(734,16711983273),(738,123709488251087),(747,1878060425221546052),(751,11342708889),(758,127558450077903),(761,75263934287746765986103348),(763,626467786025566774630070681732),(764,6383334645262242160775),(765,116556353404953),(766,761196308224704645),(769,116558434082900),(775,33853944789819434383802372),(776,13429788193594314162220),(777,1153060607929049303),(779,132506520756388),(782,1085495067438268552),(784,125906229338245),(787,1908965),(788,125359158239381),(789,633901471333153050184327233708),(793,1044931881915957401),(794,11946786975),(799,13503584177088541343790),(802,96768164659336),(803,131957436039342),(804,139654017433774),(807,3579078225700204052500),(810,1013408882472943644),(815,8264843959344669401113),(816,1253524),(819,1122439),(820,810732054760554512),(827,12080586777),(834,37783101282014371338551316),(836,1873550777609060432),(837,16040779983),(838,1927607717301207090),(840,124806717800596),(843,117111747141780),(860,85765463965721),(863,1121530463808979169),(864,16712081641),(874,7748194942240622480035473927970860),(881,963836847690784832),(882,2576175538224854070442836162461740),(887,136905372737717),(889,125906229502109),(890,604169449632333145829630550077),(892,4685909879623765975069),(894,1153060608667254972),(896,1148536116574019782),(898,140754200436965),(899,1720480069539831921),(904,9408924972660785750169),(908,792726454156722311),(920,4686035998006323879967),(929,1751936540138848260),(930,12544222866021097381908),(931,17114800369),(932,3166850113202627106908418604445470220431294481),(933,1603372184637374565),(934,1148557009174143191),(935,4686036011203483730014),(936,34897343597548064126260042776470683968789631565890),(937,945855437886095507),(938,15385147558010427047996),(939,38386973855493776128655380),(940,76775681921121956713046181),(941,3547445),(942,1711437685778645084),(943,1032561983153050853043941572626),(944,1139543212245655728),(945,950343643813716100),(946,9445872508952140120269),(947,1711436585126076507),(948,99516540985491),(949,9335178533710396661980),(950,12987070831177568362525),(951,3252503),(952,37783396443444093938540564),(953,13208440781556264271942),(954,227806659927586938473215590408),(955,3547417),(956,14899929235),(958,9150287705672744869909),(959,1080962874736451636),(960,14430150791),(961,1031423832416821381),(962,14020088513048997437500),(963,67797767473017683897881847506126766111),(964,3547421),(965,1153060608667254963),(966,9445872508950931742894),(967,3547423),(968,3252517),(969,98966248038464),(970,3350821),(971,113945944521174806136946767),(972,3252519),(973,13208377720715315175503),(974,59157136441023982042914050379499282464),(975,3350823),(976,14352044320389790793794),(977,14499618272979467206722),(978,1783483730447679532),(979,131949516365888),(980,1842030525603495980),(982,14794766178158820032578),(983,14942340130748496445506),(984,1878068121400131634),(985,262463237744553761983627837444),(986,9445818460800285515857),(987,103915929854108),(988,1135032458544029763),(989,118207298977924),(990,3187015),(991,1032479775865302696979031826468),(993,66528037494869),(995,945843343459516563),(998,2040037),(999,990909030104334517),(1000,15717068780757343856017412),(1001,3547457),(1002,9150292209824074612856),(1004,4605276765716546283459627621924704445656563778),(1005,684627416702812213),(1006,111225344864159682556985361),(1007,1612380483940556870),(1008,13208837135156911079522),(1009,3318097),(1010,118211661340804),(1011,1098995421160874117),(1012,14610298737421724516418),(1013,117111143178387),(1014,1026900988382969956),(1015,7896021699202881994838),(1017,152464114477142015958780054190553332850734),(1018,80273342496832),(1020,572023680713687134),(1021,14020088508101261893661),(1023,14020088513049064480837),(1025,104463805612056),(1027,9335151503865624019122),(1028,9445881522748598501550),(1029,3514711),(1030,12986944727088997072925),(1031,1134987379439861884),(1032,17114169513),(1033,14020088513049668362285),(1034,4686036006804832895036),(1035,1143994578694602878),(1039,10268778629),(1040,3514721),(1041,64381941411478205394632756),(1042,14020088508101866258515),(1044,15385052987366054699085),(1045,3449189),(1046,3481957),(1047,9408654712693148090391),(1048,9002997513400737833108),(1049,2097401),(1051,3449191),(1052,3481959),(1054,1080944183911415920),(1056,38386973855493776128262164),(1058,871586560276191876659332964417),(1060,87421711753352),(1063,34156213174255431224524838),(1064,3481969),(1065,10738671749),(1066,1860053722890649650),(1067,684627416702812184),(1068,1008886589873487968),(1069,810728206269186100),(1072,25569468520),(1073,12544348966810663952413),(1077,657604719426961424),(1078,4686022487208448499743),(1079,12986944728738600050717),(1081,86321931624584),(1082,12987070831177568083997),(1087,3137877),(1088,1085493419378909320),(1095,15101288663),(1096,140204444491945),(1097,1098999269653364869),(1100,77078319244940828349309135),(1101,981901280825409620),(1104,38388006841633956350369812),(1105,1031441426616230041),(1106,9187577525983823822900),(1110,1616862093402579038),(1111,1121517267790217349),(1114,9187564039927511089359),(1115,1117012568181407864),(1121,633901773896676373164203933905),(1127,120960574726291),(1131,1085493419378278533),(1136,896314743211597958),(1137,810746348211044404),(1142,860291444757594268),(1145,815235655193903188),(1146,711649014467035166),(1152,9445818460806594298029),(1156,98966315278388),(1157,1121517267924459668),(1158,1135030266232430748),(1159,1148550411231920335),(1160,38388006895682650913603616),(1161,1612355193830686758),(1162,1612355194434920486),(1163,6641530481407984828449),(1164,9408965509455008759967),(1165,119861197504711),(1166,1139509669355397172),(1167,1004424226965717044),(1168,604179122219481683581312147508),(1169,1612358493171130438),(1171,1720472922714251358),(1172,1148555905836744852),(1173,1139536613564719249),(1174,1121528813467369524),(1176,136901278269492),(1177,1139543211976663193),(1178,968382780059557989),(1179,810745797917704222),(1180,1013431976714248337),(1183,1603343596999450692),(1186,1148541615004549255),(1192,657599221734514713),(1198,7708197100478707265419444872773700),(1204,2535581005434108737882547497992209),(1209,12987079838376689066064),(1210,1603350194404761668),(1211,37782510954693660795731988),(1212,136903493320756),(1213,2040021),(1214,4612122915425703157785),(1215,1121528813467713696),(1216,9445818460808205148336),(1217,309522188201359284755134529580),(1218,77078356133923176916361426),(1219,1031423831812808851),(1220,1540281106178498585),(1221,17114218668),(1223,1116972980930379896),(1225,1724948484660625468),(1232,74055266767583511993065608),(1240,13577375661930943709232),(1247,1860056473481912382),(1253,279807395833728110513388732462),(1259,1715941285406056510),(1261,17114243244),(1263,815247201072816281),(1272,1540284404713799759),(1274,1720444885033271358),(1275,1540282755446382614),(1276,2535603289564073879868234038550560),(1278,3416421),(1279,279807698323500494243930701892),(1280,3383639),(1281,3416445),(1282,37783433305411993916112928),(1283,37783433354953239219109920),(1284,37783433323428041827393568),(1285,16040476847),(1287,76473450466227646140825776),(1288,1720444884832100414),(1289,1153061708313116883),(1290,1148557009912430812),(1293,3383679),(1294,3137917),(1295,1715941285204574270),(1296,12986944727638283100185),(1298,14899929295),(1299,15101255887),(1300,117112082702469),(1301,8560316187478397616260),(1302,309521886228302930912586989648),(1305,1157562001754161216),(1306,123705729687688),(1307,1612349146718314566),(1308,3137913),(1309,990909030104211609),(1311,3468402264857574031380),(1312,3579082729299630088217),(1313,12580972226334580670496),(1316,139104932864169),(1317,38386973855493775927328800),(1319,38387896287278551943217184),(1321,3468379745758919294996),(1322,140754200363221),(1324,106391412684828363570528320),(1325,1932095923027591238),(1326,38388006945224996063715360),(1327,140202162667679),(1328,6641395367373124829214),(1330,689125516221349918),(1332,17114120351),(1333,140204444647665),(1334,17181909161),(1335,17114218655),(1336,3416405),(1337,2892117),(1338,128101158518848),(1339,15637184576),(1340,9003074083391570215081),(1341,801728155047936024),(1342,801724305011621912),(1343,29319661241973535297241117),(1344,29319919527919614859722784),(1345,6567608391626700038167),(1346,1720444885033402462),(1347,1013431426018943123),(1348,17181942009),(1349,3449173),(1351,123709488251039),(1353,1482918),(1354,139102516584605),(1355,1099002018432434381),(1356,1720444885033402430),(1358,14899929223),(1359,140202162249863),(1360,6641476447008549404721),(1361,140202833797255),(1364,1026943868463816800),(1366,1860056472676532318),(1367,689125514073587740),(1368,4686036006804832878630),(1369,1148555359906676908),(1371,689132662241525788),(1372,120960574922900),(1373,139104932921569),(1376,4103816276144165912669568846023497614201585696),(1379,3023207),(1380,136905640345652),(1381,16712106153),(1382,9150274193224595308596),(1383,2072825),(1386,139104663273524),(1388,13171484234767120597040),(1390,262470492037476332793191841836),(1392,11946762375),(1393,139100368904339),(1394,1098995419684708499),(1395,118210855846020),(1396,9408699764637844086932),(1397,1458239),(1398,136904768676038),(1399,136904768675975),(1400,1139531666433941652),(1401,1860047126223691846),(1402,12752068743),(1403,1556627),(1404,891805644482478215),(1407,716158662683558024),(1408,1720444884227964990),(1412,127557107761288),(1413,105015844151461),(1414,9445872508950931939516),(1416,14093884491595019460639),(1417,77380587633871627314897093),(1418,14430126215),(1419,8855464059666629992472),(1422,17114325164),(1423,3514709),(1425,725165861937872960),(1426,37782510954692559136620573),(1427,12986944727638753157151),(1428,3449209),(1429,9408956494009484279928),(1430,1013396238090010760),(1431,123709488152735),(1432,3383655),(1433,1720444883154198590),(1434,1728678),(1435,9335052421375286984858),(1436,9445872500154973159629),(1437,4686036006804832895024),(1438,139654017376430),(1439,77380144857964063808397509),(1440,77077876482516023896047752),(1441,106390084249006641368277023),(1442,22885113960),(1443,9335065932723052249140),(1446,77380144848956864553394345),(1447,77380587593332631719485609),(1448,1148550411499937945),(1450,4612231011163079073852),(1451,14020088508101866258492),(1453,16712007893),(1454,87971199090833),(1455,38388007008281438160666684),(1456,1116976278525190197),(1457,10268770325),(1458,125908376821907),(1460,711652310518341665),(1461,3449175),(1462,3137879),(1463,38387896287276902206029894),(1464,1153061709319880926),(1466,1044949475913965721),(1468,76171182140357687318487176),(1469,139100905971886),(1470,123705595469960),(1473,37783433305410893599178784),(1474,123706400809113),(1475,7708197100478707265419444872511524),(1479,1139531116677685405),(1481,11806767423241975103520),(1484,2535563671855448907461402672087084),(1485,1724931989905834064),(1487,120960574496901),(1488,139100368904325),(1489,12544222866021097578525),(1491,1711437685778513980),(1493,9445818464106941382829),(1494,633901471333153050184327495884),(1495,1153054010859307228),(1497,810733705034899477),(1498,3121493),(1499,114860497212360430753120276),(1500,134153036538020),(1503,37783433354950489835978772),(1504,1080947480969355317),(1505,103915996954781),(1506,851279847052804124),(1507,1711436584052219964),(1508,87421443276945),(1509,1157562001888608368),(1511,1098981675319574661),(1512,1098977826827509908),(1514,8560081976655388778629),(1516,85768416796697),(1517,1720444882952634419),(1518,12986944728738130296861),(1521,1148555359906676895),(1522,2007230),(1523,120960574529669),(1524,1126034062429560979),(1526,117108659953811),(1527,36573843403010710727557149),(1529,4612231016111485501508),(1530,87421443252360),(1531,9445872506202152616093),(1533,14020088513050473963612),(1534,14899929301),(1535,14020088513050473570349),(1537,29319845718422572300247071),(1539,2555846082063747991168796903096350),(1540,113262449524879),(1542,96718234826099057001496593),(1543,702630265642000437),(1544,140200550858782),(1545,16443490519),(1546,16712007861),(1549,38388006967749042185682992),(1550,8302025743298779676831),(1551,9224471039423098011795),(1552,761195758737367188),(1554,1535796200598110268),(1555,37783433282890147018801172),(1556,113260906135695),(1559,12544348967910376710169),(1562,1720444884832100446),(1563,12544348966810663755796),(1565,3137895),(1566,17181909205),(1567,139650795937950),(1568,16443228326),(1569,2535581006341135292622127065735221),(1571,123709756727494),(1572,14430027923),(1575,38388006841633956014825492),(1576,38388006850642804537008153),(1578,87971467567237),(1579,13356122247),(1580,1085491218409136281),(1581,38387490355314592152240172),(1582,118211594305704),(1583,14161346694),(1585,91819959591047),(1587,9445881516150522241214),(1592,703177750965524787600768081940),(1594,14020088513050473963580),(1595,1720497666020860029),(1597,1153060607123431581),(1598,4686036011203080978492),(1603,4686036011203080994878),(1604,87421443252359),(1606,1080980467325198420),(1607,38388007003775639040278559),(1608,959382182505652377),(1610,77380661380307278431125679),(1612,140202833797318),(1613,99516541018265),(1614,38388006954232195318456352),(1615,38388006873161902521286687),(1616,14020088513048594579485),(1618,1482927),(1619,139105066721452),(1620,1612349146718314534),(1623,140202833797330),(1624,27918278760),(1625,314470925342916938888374386719),(1626,1359935),(1627,14094924830807268589662),(1628,1080962875139153972),(1630,38388006850642804872568861),(1631,9482639885309171630216),(1632,1031423831812767891),(1633,14130498728526183006240),(1634,11946737727),(1636,6678405983748827086872),(1638,139654352773268),(1640,36573843403009611350540319),(1641,6494006103054195196039),(1643,314474552120375782775898505247),(1644,14093884498192089227295),(1645,1153061708514443436),(1646,17114243231),(1647,136901815607460),(1648,16712081633),(1649,117110136447109),(1650,1139510222869659781),(1651,8855464092651978825812),(1652,810733703222796349),(1653,116009819324548),(1654,9445818456959444811983),(1655,959366238379032733),(1660,711647912471830561),(1661,1032498818955718821412696924228),(1663,11342651540),(1664,123314603042287727034376258),(1665,968373436022988947),(1666,968373436358566035),(1667,38386973864499874327928857),(1668,38388006895683750760792096),(1670,1531277205727518788),(1671,12987079838376621506589),(1673,314466089898014508338383159316),(1674,77078171589914098054824056),(1677,1026918033095172228),(1681,936862535100989575),(1683,139102516822221),(1684,9150589481488032718968),(1686,119860593524800),(1690,1720444882952609823),(1691,118208238657671),(1692,125908377288852),(1694,76473561164703735578198173),(1695,12987070831176964505632),(1697,14020097521898996146236),(1698,940910600596194861120471334972),(1699,208915598762076),(1700,118211393142943),(1701,1711436584052031547),(1702,1711436584052023325),(1704,12148088967),(1705,307042983687519092713074475052),(1707,277330608654923736974124138512),(1708,1148557009375576286),(1711,1148557009375445182),(1712,32038858743756181790359570),(1714,15385147564608570695757),(1715,1711436584052072507),(1716,1603340847951945796),(1717,1612345847981678639),(1719,108211847831765446487040032),(1720,210015244607582),(1721,1720444882952659003),(1725,134702322122836),(1727,8892375587506359509128),(1729,940942028867007175288410374204),(1730,108312969494662),(1733,14430027871),(1734,14899929267),(1735,14429184071),(1736,1720444884026376251),(1737,1098994319703179412),(1741,14021056788617746849869),(1744,981902380337037398),(1745,1148548762098712766),(1746,519972560299795235629690440237428496515116),(1749,9335151509363249086651),(1750,9150553446643297149048),(1751,9445881505704490705103),(1752,14899929159),(1753,15385147560759206117436),(1754,1117025213370474616),(1756,8560316187477793742984),(1757,9445881516149314142367),(1758,136348636741648),(1759,122060220711059),(1761,38388006895682649101434911),(1762,9372067511108141121694),(1764,122408425186410819356295234),(1766,1116972981131706488),(1767,118210788925572),(1768,17181909221),(1770,12987070831177568526368),(1772,12618144951404268347417),(1774,1130537659036631188),(1776,959376134184804486),(1777,118211795656837),(1778,1044949476517675141),(1779,1868003),(1781,8560316187477793636484),(1782,127557309087877),(1783,8560316187478465282246),(1786,29319919527918515347783700),(1788,9445881521099331322062),(1791,14430027942),(1792,118211661054084),(1793,38387896273767753061204000),(1795,981897982155882520),(1796,9445881522748665798861),(1799,12544348966810663755801),(1800,117110136324243),(1804,140202431144134),(1806,12544240884268098854917),(1808,23690420328),(1809,4464580493531580956704),(1810,14020088513050138124341),(1811,12986944728738130567197),(1814,16980582625),(1815,881501563393400308432514744324),(1816,140204444623080),(1818,123709689569415),(1819,122609909424262),(1820,314466089897982970494594555924),(1824,99516540985477),(1826,11946500231),(1827,97867273543815),(1828,10738671751),(1831,29319919527919614859411478),(1833,16980582641),(1834,14093884491595489222687),(1836,11946811551),(1837,16040575151),(1840,140204444623077),(1842,14430126287),(1845,1098995421161300116),(1849,968389929100058758),(1850,77380587633871626241040558),(1851,9445881507353287975057),(1852,1080994217999245484),(1853,16711852201),(1854,125908847091925),(1856,139102651064525),(1857,1139528917520195737),(1858,123706400825497),(1859,16846143703),(1861,9445881507354093740240),(1862,1098999269652856979),(1863,77380144857966262831538351),(1864,1085493419378417797),(1865,1126034062563754162),(1868,37783433305411992103944221),(1869,9408852908469007302810),(1870,1153061706366836926),(1871,1044949476048183449),(1873,14899962071),(1874,16711590057),(1875,136905372737705),(1876,125908511531156),(1877,38387453493361538668937248),(1878,9187469458837173674137),(1881,14430126175),(1882,1085493418707820751),(1883,7933032305682778628231),(1884,1360019),(1885,1085495068646211720),(1891,13503584177088541343783),(1892,4686022500404802945118),(1895,24093073512),(1900,846776246755074181),(1902,1720497661725851761),(1903,1148554810553598177),(1904,14093884498193632993367),(1905,12544348973408069525524),(1911,8560081978854747472005),(1912,6567802082150308675608),(1913,1044928033289609351),(1914,12752216230),(1915,107598567378292548068548676),(1917,1144031963700273247),(1918,1540285504695230486),(1920,14020088513049064382509),(1922,1310873),(1923,2576128491667288936085707345477676),(1926,1585320401457225760),(1927,1720444884831969359),(1928,1044931881915850887),(1930,2040041),(1931,1643872141999194156),(1932,134705074331846),(1933,725166961448943632),(1934,1720444885033427006),(1935,14020088505352482988085),(1936,63473212974271281556346314211920805919),(1937,1612398076529352805),(1939,111225787599531549473415216),(1940,123153423269941),(1942,117108257218696),(1944,1720444882952626235),(1945,896324638145159302),(1946,7342511290600270135430),(1947,1157564208629153856),(1948,117110136406169),(1950,1139534415213011077),(1951,14899929254),(1952,119688268305299409180672066),(1954,13134550210374361653293),(1955,1711436585125765173),(1956,1720444885033427038),(1957,1711436585126027349),(1958,8560104494653659881605),(1959,113945870734198511432958029),(1960,1044949476048052369),(1962,14905541226988472623148),(1963,118211594215559),(1964,945894393560868001294305509438),(1966,1062975419496824969),(1968,1612393127586103366),(1971,138546787590169),(1973,9482765963555997745204),(1975,123705729687700),(1977,1153061708313116795),(1980,981897982156111924),(1983,98966248038452),(1985,138550613057660),(1986,132503634845865),(1990,1603338648727093284),(1992,9003096601389706879145),(1993,8892375604548789969060),(1994,1085493417432424617),(1996,125906699329705),(1997,140754602934431),(1998,77078319276470423518953631),(2000,98966248038465),(2003,1085491218543354009),(2004,11745411231),(2007,83571004317720),(2008,10201538613),(2009,12819202207),(2010,725165861937610782),(2012,4868370107317572902643869789921426),(2014,1013398437112578076),(2018,1013409433303359641),(2020,139646433435701),(2021,1085476375002161288),(2025,1612420065218306118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36a4caccc313e9 0x12fc35140db8576 0x129206bc0d70942 0x12fe1dc82bb923e) (w 0x7d4164866d044d 0xebc7bc877907b2 0x12fc1d38eb5088e 0x216a1d7c38b1cfa)) (q (w 0xebc1e180730ef2 0xe2c73e84bf074e 0x84c47082de875f 0x247c7bc83c30c2e) (w 0x12fc1d383af096a 0x39f43bf8eb5124a 0x3c42e6838b1d52 0xebe2d584a08427))) (q (q (w 0x15544778345190d 0x11443bf44bf8a32 0x26be233849e932f 0xaee20b82bb0a5d) (w 0x12dc297891f0941 0xaee15d83f31ef2 0x3c43bf87111249 0x11c3e847118b9a)) (q (w 0x11dc24a89f7004a 0x20645388a0108f2 0x1174291856b1036 0x26f625089488fa3) (w 0x10ac38889590fa2 0x57c4a5891f098e 0x144425b8f7f025e 0x251c15d83f30a1a)))) (q (q (q (w 0x10e47bc4711932e 0x1c441f984ed132f 0x25041178fa09393 0x84c4e480f1124a) (w 0x3a8c48d47118e22 0x247c25283f3123e 0x105c4d7850c9393 0x284c38049af87aa)) (q (w 0x23bc25c89188e03 0x26c66885130332 0x275632584c70ace 0x3dca4f0ce9d1ef1) (w 0x33a47bc86eb0836 0x131c2bf84fd09da 0x1644a383f3123e 0x217c50189c91292))) (q (q (w 0xaec4ab87110d7a 0xd544f049e39282 0x33444ea88ef09ea 0x192c4f1894b0e82) (w 0xfcc48f84c70856 0x1644a382bb0d76 0x275638889c91292 0x225446882af0885)) (q (w 0x33440dd81b511de 0xfcc263842b0136 0x27244a48059128e 0xabe4ea89530e22) (w 0x2502221c4ed087d 0x254c221894b055e 0x252402c894713aa 0x3c1a157c7111392))))) (q (q (q (q (w 0x30d4303865b051a 0x254c65c8d4d112a 0x13b422188d10882 0x93c4b9894b09fa) (w 0x286c41088510eba 0x217443388651406 0x1b2c63e86bd10be 0x1644a382af12b2)) (q (w 0x255c38889c91292 0x10ac4a789430576 0xfcc4cb42af898e 0x33a45d98c268577) (w 0xaec27684f1128e 0x2504365804b098e 0xaee15789551262 0x252475183c71ef1))) (q (q (w 0x25541f9891f0576 0x225215dc57f055e 0x254c1e3c94d12d2 0x131c4bf8dd108a6) (w 0xcec4988ce90b02 0xaec4ac84b90e3e 0x23440d6857f123e 0x12c458894109e2)) (q (w 0x11064a582af12aa 0x11047bc841b0b21 0x25642bf83f3123e 0xabc4aa894b0576) (w 0x106e7518f788577 0x1b1c38d86651bf1 0xabc4aa83d50972 0x247c7514441923e)))) (q (q (q (w 0x65c05c8c088887 0x286c4fa833b0326 0x15c4436881911de 0x6e422189490a46) (w 0xaec48f84c70856 0x1b2c25d83d51282 0x2554498844112b2 0x1a5436140b9855e)) (q (w 0x286c4988523124e 0x64e2ba89bd1032 0x251c75187d11291 0x64c0da88d109ea) (w 0x12dc22089590172 0xaec48f84c70856 0x2e6157894112aa 0x159c05c8c3d0a19))) (q (q (w 0x24c437083f30576 0x24da05cc2af12aa 0x167437386cb1482 0x1174005894d08ee) (w 0x1b144a386950d4e 0x131c4a785eb1cf6 0x280c53889251262 0x10ac26385751036)) (q (w 0x25044aa82bb0372 0xedc09f4193855e 0x2434286810b16b6 0x24c437083f307aa) (w 0x64c45882bb0ace 0x21ca0cbc2af12aa 0x25e428843b780ee 0x1b841f98459076e)))))) (q (q (q (q (q (w 0x255449882bb0ace 0x57c3e843b7855e 0x25645ad89470a22 0x65c1db872b0cde) (w 0x131c21581931162 0x24c415d85670dc2 0x2e605c82af12aa 0x252420d83f3135d)) (q (w 0x1b8415d85670172 0x247c15789551262 0x19dc4aa40b987e6 0x35a41498ad88327) (w 0x114c4a688950c02 0x65e05c842b03a6 0x16a45cf80ff02c1 0x121c24280211f42))) (q (q (w 0x174c05c819706f6 0x2cc450d8f58832f 0x19a41dd42bb8c5e 0xdec04d842b0866) (w 0x2d1421184771766 0xc7c0af81b516aa 0x178c1e343b789ca 0xb7462f81cf0676)) (q (w 0x11141c483c30282 0x1a8423680711236 0x67c3bc84a102c2 0x15241d384e5063e) (w 0x297a1e3c0591292 0xf1c47781c51ce6 0xf1e02c8949074e 0x2e9c438844d0575)))) (q (q (q (w 0xc7c1cc83c712b2 0xf1e02c894909ca 0x14644ac89931e91 0xc7c1e384a51932) (w 0xf1e02c894909ca 0x2ecc20dcb450845 0x1bac3648df88847 0x217c1db8a030746)) (q (w 0x31f435e851912b2 0x252c3a081b51c46 0x1b8432586bb078e 0x139421180591292) (w 0x821dbc15f063e 0x10ac7d083c79146 0x1bb4300894d0136 0x137c1db8947063e))) (q (q (w 0x7e2211c861036a 0xdec2d085a50c9a 0x3c3420484c7090a 0x23440d085730ade) (w 0x1abc74184670426 0x255c297894d1286 0x184431e8f1683f3 0x18dc4e544099aa6)) (q (w 0x169412684090a4e 0x17a45ba424d8b42 0x11062f489248813 0x1314477815311a1) (w 0x15d428c852b09b2 0x155447744438ae6 0x2552226c1a9094a 0x12de370893101e2))))) (q (q (q (q (w 0x2e421d856d1ef1 0x18542e689810cfe 0x24c44aa877f096e 0x5bc0ea44b98dc2) (w 0x12842aa85df19fe 0x1b6437f8fa10042 0x10ec22a8f7908da 0x185435680b9088e)) (q (w 0x12dc3bf87611282 0x1b8449889550a5e 0x12ee3198fa082df 0x13d629583450e1d) (w 0x192413f84bb1249 0x1c9c4a083d504ff 0x18540b786790972 0x24c44aa877f096e))) (q (q (w 0x129a286c5cd0dc2 0x1dfc30a82c90fca 0x1b8449889550a5e 0x3de42128925096e) (w 0x5bc33c850d1236 0x14bc3bf84b70c2a 0x1734370893112aa 0x10941e5827e884b)) (q (w 0x12e4393816f0cf2 0x1dfc25b86150b9a 0x2504370893112aa 0x15542ad8f7882df) (w 0x1854164892484ff 0x24c44aa877f096e 0x3dac30944258dc2 0x24c44aa852f1296)))) (q (q (q (w 0x289c7bc44b98dc2 0x252c25c876b09fe 0x24947c286db123a 0x2554297877f096e) (w 0x12de0b786e11262 0x143630b821105bd 0x144648d861d1ef1 0x33fc42d80fb03a9)) (q (w 0x18d47d08ae10bbe 0x3e1425b8567056e 0x1094492829f0542 0x25543bf894102de) (w 0x7520b7c6e11262 0x144442d80fb111e 0x143457085df19fe 0xa7c2ed82b70c6a))) (q (q (w 0x109603d8f850542 0x10920b8c1711a79 0x24c44aa852f0592 0x1302212c6150dc2) (w 0x25542978e7d1d6a 0x249225bc6e11262 0x25544a08fa1084a 0x246a212c6e11262)) (q (w 0x11547a8892b171e 0x225447788b111a2 0x6ec0d581b9036a 0x1b8449889550a5e) (w 0x10943b0894b0bb6 0x146419d8e388a1b 0x5c43bc82dd11a2 0x7bc4ac80dd11c2))))))) (q (q (q (q (q (q (w 0x373c2ef8cff10b6 0xb24113827b040e 0x8425d807b1e22 0x1854356852f1f42) (w 0x255425b89470bb6 0x1d844a586e11262 0x5c64a0850d084a 0x129a164c0790041)) (q (w 0xe1c1d744258d42 0xfbc0f7869d0b66 0x842f188110c46 0x1b8449889550a5e) (w 0x5c465c895907df 0x127c1cc85c0894f 0x1f8225bc45b0d0e 0x1c3c384833b0d02))) (q (q (w 0x80c6c682e28977 0x143615d85c90676 0x14642528b310732 0x12ee5988a1b0976) (w 0xfbc4ac86bd10ba 0x14bc0b88953094e 0x5bc370893112aa 0x2554252852e82e3)) (q (w 0xfbe28c86e11262 0x5bc1f78ecf1e45 0x24c44aa8171129a 0x34044a543ef8dc2) (w 0x177c3d4865b038a 0xd0c1b086d111de 0x35cc72a8fa10042 0x221c121870f0e12)))) (q (q (q (w 0x2cc441c89fd1096 0x253c4a18f23106a 0x25540b8894d02de 0xfbe1f786e11262) (w 0x14bc0b889351299 0x129e370893112aa 0x129a293c04909d5 0xfbe3258cb907de)) (q (w 0x129e39484531ced 0x1b842aac9310815 0x225439481cc8ab7 0x67c0d3894b11a2) (w 0x24c44aa852f0356 0x129c44a41cd8dc2 0x68c0db894b11de 0x3a041d744a78372))) (q (q (w 0x24c44aa852f08ce 0x24c40c9456d8dc2 0x2c4a2bfc6e10ae3 0x1a4c24e83bb07f2) (w 0x1606579885c893b 0x128c2c8c6bd0732 0x14bc0b8894d02de 0x1676370893112aa)) (q (w 0x1d8a2d0c0b91185 0x168424e45a580e2 0x24c44aa852f0e26 0x1a4c36b81710dc2) (w 0x16062c086bc8b93 0x16942e485910949 0x1674237846d1ef2 0x25340b7862d0d16))))) (q (q (q (q (w 0x2564297864b02e2 0x1b84498895507de 0xa4c5c98ac08b23 0x2d8c3a2459d8866) (w 0x167444a8f3511a2 0x1f4c538882110a2 0x21a442f886710ca 0xcec1d385a50d7a)) (q (w 0x1294349845b08de 0x1b5c0b784a10e46 0x25642b689470a5e 0x1b84498895507de) (w 0x16462bf88b10b22 0x12742cec71705b9 0xfbc4ac85ab0dae 0x11bc2d285910d42))) (q (q (w 0x1b8449889550a5e 0x168224ec57f1162 0x1a4c350849d0b3a 0x164436b864b02e2) (w 0x3cd224ec3ef12b2 0x10cc46888950cd2 0x219c410857317ba 0x127425186bd074e)) (q (w 0x251c0b785910a32 0x22c41f789590ada 0x24c44aa852f0afe 0xa0c261449d8dc2) (w 0x1ca45138caf168e 0x12744a5874d07ae 0x1b8449889550a5e 0xf5e1f789590dae)))) (q (q (q (w 0x4ec4a58107122d 0xe8c2d281610b36 0x297c54f84a508de 0x22c40e688ef0aba) (w 0x25641eb8199094e 0x24c44aa852f07de 0x7364a0864b0dc2 0x10021ebc27f0949)) (q (w 0xd9a049c3890126 0x36943f98f45196a 0x15cc4ac84c91ae6 0x2a428c855d0ade) (w 0x35bc2e3820304de 0x2cc450d8821146e 0x217443387d313fa 0x6ec35e886910be))) (q (q (w 0x253c4a18c1d1296 0x164c1d1839902de 0xf7c44a8171129a 0x53c4a08e81128e) (w 0x186c285809310b6 0x246c0e68953088e 0x255429783a7171e 0x3e82049c6e11262)) (q (w 0x25544a08093037a 0x1d92049c6e11262 0x3a8c288803307e2 0x1ec67f877919d6) (w 0x3e8401084a10bd2 0x1b8449889550a5e 0x161a054c1cd12a6 0x252c7b58451168e)))))) (q (q (q (q (q (w 0x2a20a7c1cd12a6 0x2cda054c62d0a32 0x3a04242891b1e66 0xe9c4a38ad508ce) (w 0x1b8449889550a5e 0x1604054894087df 0xe640b8894d02de 0x2a6370893112aa)) (q (w 0x251c26383ef15e1 0x219c4108bdd0ade 0x5bc0a781b30d7a 0x24c44aa852f0746) (w 0x6cc5f743ef8dc2 0x152c740894b128e 0x234405483ef04fe 0x2554297816f0126))) (q (q (w 0x24e44a86e11262 0x2f744a381f902f5 0x1b84498895511a2 0x12a44a685931bce) (w 0x2640a681808153 0x171c1028045000e 0x1dec3cc80a902be 0x3c3431d87ad0fd2)) (q (w 0x208451b8d6f1a6a 0x1e3c4fe8b311436 0x21a442f885d10ce 0x158c35e84a9096a) (w 0x253c4a185670352 0x164c1d1839902de 0x23bc44a8171129a 0x255429785190126)))) (q (q (q (w 0x1e38186e11262 0x17a45a7893311d9 0x25040108fa105ba 0x246c30d86fd0f16) (w 0x3dac25c8451168e 0x7344a980071296 0x24c44aa852f0746 0x76441d40078dc2)) (q (w 0x17a43b2862d146e 0xe640b8894d02de 0x1c9c49281cd12a6 0x2660e6895312b2) (w 0x6a404c83b311a1 0x16ac2b6894b128e 0x1c4ac87270a92 0x24c44aa852f0a32))) (q (q (w 0x22540e689530dc2 0x1e72003c09311de 0x15cc5998c5b0fe6 0x14ac1a28d351e1a) (w 0x18b41378d5912b2 0x208451b8d6f0b8e 0x1f4c4fe8b311436 0x21a442f885d10ce)) (q (w 0x5bc4a789430d7a 0x164c1cc81cd12a6 0x53c0d48171129a 0x255429783a3000e) (w 0x24c47786e11262 0x882003c941112a 0xa8403c86790b6e 0x18b410189250bd2))))) (q (q (q (q (w 0x27f45988a370b8e 0x5bc35e885f10ba 0x24c44aa85930732 0x11540b8894d0dc2) (w 0x1e0e68953000e 0x25040108fa71f41 0x252c0e68953000e 0x1e6370893112aa)) (q (w 0x3de41fb83b50771 0x254c29780071c32 0x24c44aa82af039a 0x3c6473a40938dc2) (w 0x357c14180070126 0x1c9c36b852f1ab2 0x25544ac81cd12a6 0x2342049c6e11262))) (q (q (w 0x15bc5ee84c717ee 0x9e435e88671042 0x1c9c0b7867f0eca 0x7344a9861b088e) (w 0x1e42978e81128e 0x1104370893112aa 0x16ac47789410356 0x256404985190aba)) (q (w 0x1b8449889550a5e 0x24e03c81cd12a6 0x155204ccd8b1c4d 0x111c49285e91d3e) (w 0x1c0e689530dc2 0x1c6e780208153 0x1b8449889550a5e 0x20a46c5856a829b)))) (q (q (q (w 0x1c4a6852f09aa 0x1af4433882110be 0x25540b8816f00f2 0x9320a7c6e11262) (w 0xd1427a837b0b26 0x1c44778d730776 0x53c2ad83d71b16 0x2534297894f1286)) (q (w 0x217c4fe84a9000e 0x1e435e885d1436 0x24c44aa817102de 0x2b5444940718dc2) (w 0x11b40a68071128e 0x1b8449889550a5e 0x2b54449814c80e3 0x2554297846d128e))) (q (q (w 0x110a0a6c6e11262 0x2254226814d1c42 0x5bc038842b08aa 0x1e400381cd12a6) (w 0x24c44aa852f08da 0x262038c6d90dc2 0x234435e88671042 0x14bc26084f7128e)) (q (w 0x24c44aa800702de 0x2a47bc80790dc2 0x24c0548f7900e2 0x399429740719282) (w 0x1c4370893112aa 0x2661808d688127 0x3562054c57f1161 0x2620a6c6410ab2)))))))) (q (q (q (q (q (q (q (w 0x16941dd837b1a1a 0x29c44fe83c50152 0x251c2c986bd10be 0x24c22d846f08ce) (w 0x1e403884030876 0x25340e68953000e 0x14bc4a1816f02e2 0x1e370893112aa)) (q (w 0x2a1202ec05d0145 0x280c50d86e702ba 0x31f442f885d05e2 0x1c636586bd190e) (w 0x1e62c780b90b15 0x2a3a049c0750041 0x175c426409988ce 0x2e656386568153))) (q (q (w 0x2fea0a7c2130d79 0x121c7a284c71306 0xdec50189fd0b3e 0x5be3c087ba82bb) (w 0x1f20b8c10f01fe 0x255c3008d6902ba 0x18c40b88e6b0d5e 0xf7c109894f1286)) (q (w 0x164c4fe8467075e 0x8c46b3894082bb 0x132c37586e7049e 0x18fc42187a30d9a) (w 0x6646b7894f1286 0x217c50183df0276 0x219c410885d1662 0x4ec43a8ab68277)))) (q (q (q (w 0x9bc0ae800712ae 0x24242c98a371226 0x1c0c53083af0426 0x32bc4a58473091e) (w 0x128c1cc84a10a32 0x2174598885f08ce 0x21ba09dc8671042 0x122c2428ab7098e)) (q (w 0x4ec4a686b30722 0x1c0c53088671042 0x252c7328473091e 0x12842a98519195e) (w 0x208c09f413b88ce 0x4ec0a7415d9e5a 0x53e0858b2c8277 0x5e42b18213097d))) (q (q (w 0x2adc34b417192b2 0xcec41082e30eda 0x14c35e8c8710ce 0x1464251821308e6) (w 0x159c0b888ef04fe 0x256400389571282 0x2ff409d84671cca 0x234455b8afe82e3)) (q (w 0x24240b8815c82f7 0xadc141835882bb 0x17fc62b8af50cf6 0x43c2be86e906ea) (w 0x3cb409f81411406 0x26540108883050e 0x33a41a2819f13ea 0x53c477843f11a2))))) (q (q (q (q (w 0x5744a58a8f0a82 0x1c4ab86cb1282 0x119c5fe84a30a32 0x57609d89591212) (w 0x14640e78aa11329 0x33a40cf8bfd0282 0x254c484814f11a2 0x4ec4ac834502ba)) (q (w 0x60655b813e82e3 0x11cc0b8894b0846 0x5744a982131212 0x152c0e2807882e3) (w 0x23bc0bd84231296 0x2424239873902e2 0x254c09d82130d76 0x4ee4a086e102ba))) (q (q (w 0x4ec0aec00712ad 0x3fc3c083748277 0x25641d78e6b021e 0x255423386a90946) (w 0x1cf461e41718276 0x5c4381804b0dc2 0x5c609d89551262 0x5ee35485e50d89)) (q (w 0x4ee09d895502e2 0x5c61ae85cf146d 0x127c4928399114a 0x254c4a086a908ce) (w 0x17ca0e6ccb91262 0x1c0c39e81cd0a82 0x73661e89310dc2 0x73435481db1249)))) (q (q (q (w 0x45608a84bc839b 0x1c20ecc4f91ef1 0x20842b781b9035e 0xd22038c6bd10ce) (w 0x9c47988add063a 0x1f14365870d150a 0x4ec7bf41f98f5e 0x1c20e6c1cd12aa)) (q (w 0x3ccc262407189be 0x151c7bc4213890a 0x1b746fc42218a82 0x93e3548484849b) (w 0x1b0c137c71705c1 0x1aa448581151eae 0x137c4688467098e 0x7344ac85491296))) (q (q (w 0x45609d88b10326 0x15c20c9c7271c11 0x45609d88b1022a 0x1c7c73a828316e1) (w 0x4545fe42798dae 0x1abc3938278822b 0x76627681d8855f 0x3e840108e7b12a9)) (q (w 0x3e636580f885c7 0x30406281c9012d 0x27f45018d82812f 0x173c0548658818b) (w 0x243c44085148153 0xea41e583d51132 0x248a180c4510782 0x1fc21d7ce551876)))))) (q (q (q (q (q (w 0xa4c21a83a10f7a 0xc1460d8049080a 0x173c1ae85c302e2 0x180436585930c5e) (w 0xc16202859882e3 0x9da04fc09f1339 0x87413bc2fd04a6 0xe8608f8cfe843b)) (q (w 0x3a62050c4490141 0x1a1c02243b3836a 0x2cc4500849b092a 0x5860b0883c808b) (w 0x33321e2c46d100d 0xf5e1588bd11316 0xfbe080811302c1 0xfc644f81a711f5))) (q (q (w 0x16ba201cb1d1de9 0x1644a443918722 0xe42202c94712aa 0x744da43918d66) (w 0x43c1e94423934a 0x13e414d443581fe 0xadc585429b89da 0xf6e08283da8887)) (q (w 0xe14226c4470785 0x4ce17881328917 0x12564898ec7146d 0x126e4fa82711509) (w 0x2b9201cc6a50071 0x150c0b5449d8d6e 0xf6e08883da82d7 0x36ba253c5db1301)))) (q (q (q (w 0x1c9429e44a98ab2 0x12f62ea86bc8973 0x1c0212fc27704bd 0x17bc09944bf8ab2) (w 0x1462ed80508267 0xa22057c3f9015d 0x17541b4422d845a 0x6760ce87488513)) (q (w 0x1fca13dc5dd04f5 0x35c40fc422d845a 0x107c20c8e9e83f3 0x2be21b4c0590b9a) (w 0x32f41ce8cc900ce 0x3e8446580e31156 0xbac010805906d2 0x1534213841f0a9e))) (q (q (w 0xda474f88c886d3 0x173400e841f0832 0xda6175802100b2 0x195220cc1cb1e09) (w 0x107e00e8957197a 0x3de422283870785 0x107c4ac854301e2 0x3a1403d85cd11de)) (q (w 0x16401082e706d2 0x18841808160884f 0x35447e2807b130e 0x1ec1d48dea8983) (w 0x3c2228de48987 0x150c6a884c10986 0x2eb403f44c180f6 0x81c2be857b0c92))))) (q (q (q (q (w 0x842e68f4d1c82 0x3c142bd83c28987 0x1ec2e684c3072e 0x3bcc1ec44c38042) (w 0x130c4c3862103e6 0x109c2608565079e 0x841b485cd1d0a 0x123c2398059003a)) (q (w 0x2f0c0338208884f 0xe747cc80679992 0x32f445480b701c6 0x7446480590b9a) (w 0x7cc30b80b68413 0x150c260ce0701c6 0x8402c82091196 0x109c7d0836905d6))) (q (q (w 0x22ac2a284c08413 0xbac01080590412 0x8262138fa106d2 0x27421b4c5d111f9) (w 0x354418044278ba2 0xda421382490122 0x1fc7e28fa70732 0xb9c2e6845d01e2)) (q (w 0x740108e8500f6 0xdd2124c48f00b2 0x18844c381f31de6 0x1dfc13d89588983) (w 0x3e9c0b0427b80f6 0x261c0f984c11de6 0x107c13d44c18c42 0x3a1412484c111de)))) (q (q (q (w 0x16401082e70b9a 0x169c30c8b4c8493 0x22a213dc0210e5e 0x9ec4658c4f00ce) (w 0x37405b830908a2 0x842e6839d1f32 0x38c7d082b105d6 0xbac10482491192)) (q (w 0x19e02c845d003a 0x309461742099166 0xa6418d424989ca 0x1e9c1848249178a) (w 0x744b786cb1f32 0x840f980590b9a 0x164104825d00ce 0x3e640ca420980ce))) (q (q (w 0x1202124c29f04a6 0x1e9c12e872f0c32 0x25c416b8b1d0492 0x16410480210b9a) (w 0x826033879300ce 0xe8429b830112e1 0x50406e81cb14a6 0xeb41cc8a65027e)) (q (w 0x192c1f0828106f6 0x11cc24785670f4e 0x8402c85cd003a 0x972124c0670412) (w 0x16412485cd0982 0x19e10480670042 0xcb2104c5d31205 0xdfc54242498bde))))))) (q (q (q (q (q (q (w 0xa0659f8bac84f7 0x2672180c00f02c1 0x191c559431b803a 0x2582196c2350472) (w 0xdfe4b6895f00ce 0x3aca1d0c6cb17f5 0x1d145ee83ad88b6 0x217c4338a711042)) (q (w 0xe3c2da43e18d7a 0x28604680a0883f 0x1afa081c1031d19 0x3e4411f44c18bb2) (w 0xbea261c69f056e 0xbee21981a90a4a 0x13de2c583f30b1d 0x1b1c51983af0b19))) (q (q (w 0x27bc1cc8519120e 0x124425184a1151e 0x1a9c4e886930ace 0x29b2248c93d0bd6) (w 0x142e2b385cf0b1a 0x2a288ca2b0751 0x1a9c4e889dd0a16 0x26dc49e86a9134e)) (q (w 0x2a248c6c50922 0x1242285c93d13ba 0x37ba248c93d0bd6 0x2f9a1fbc3b907ee) (w 0x13c4262453d89fa 0x13b40e9415382a6 0x1cc777454f88d2 0x124403389ea8aab)))) (q (q (q (w 0x158e7b389ea8ab7 0x261c0f98ef3101d 0x24f417389570c42 0x232402c85cd084e) (w 0x109e4b789eb0ac6 0x1c7a2b2c47511d1 0x27422abc6dd0aae 0x142c56586a70b9e)) (q (w 0x1592285c427127a 0x156c4e280dd01f6 0x279c3a384268acb 0x16a4362456d8a16) (w 0x11d44748107101e 0x271409f80dd0aca 0x109c49e88c90ab6 0x15b44f7807b12de))) (q (q (w 0x109c28589e70bce 0x25bc17288c9127a 0x277424b801a88eb 0x109c49e84751592) (w 0x11a42768a3a884f 0x43407e817488eb 0x1a3c6ee44978562 0x156e3498d928a17)) (q (w 0xf022b2c46f195d 0x10d40a1456d874a 0x8bc07841439c92 0x6022b8c6bd1f42) (w 0x1ec003895709be 0xfb44714181924a 0x23bc1aa8af514de 0x15c44338821164e))))) (q (q (q (q (w 0x159c4a389250302 0x3d1410c4181891e 0x86650189fd0c1a 0x15c621981a90ae9) (w 0x24922bdc77f0d79 0x19c4a3838518b2 0x150c2a689491ef2 0x15fe02589550a92)) (q (w 0x16064a389091101 0x14541c48c590041 0x161c54e888f0f76 0x4ec2b2800708a2) (w 0x1cbc2a480790396 0x253445189248b1b 0x50a2c8c6ed0c02 0x251c0ec802100f6))) (q (q (w 0x1e43978953076e 0x12e4a5804b12aa 0x3de4149890f12a5 0xcec54b8e9b06ce) (w 0x8d457a85a902b2 0x3fc4088ceb10b6 0x23bc09f8895033e 0x3a1403d8939173e)) (q (w 0x21f43e980211f42 0x1aec247840502be 0x16663978bae8287 0x15424283ab1681) (w 0x216c05585a90416 0x204407f823319d6 0x24e45cf807b027e 0x2a2055cfa11d0a)))) (q (q (q (w 0x1214367837b054e 0x16a41208c750c02 0x139c269894d19d6 0xa4c07f84351022) (w 0x225409f85911146 0x24e45cf807b0872 0x50c0108fa10156 0xe02054c64b1286)) (q (w 0x2d0c47740ab8f42 0xe060dc8d3e8287 0x45626b8115128d 0x25321c9c393090d) (w 0x6c2e783ab8f9a 0x25e44a38925086b 0x2eb213ec27d129e 0x1a9c26044218842))) (q (q (w 0x13065368924890b 0x3de428c83df02e1 0xec41cc8c47093e 0x2b2c3e68693129a) (w 0x24c42b389410bda 0x254c49285eb12b2 0x1cb413e8949125a 0x146405841718982)) (q (w 0x6ac29580b084fb 0x23bc23888d08983 0x6e40d581b51162 0x11c60b8894b1282) (w 0x5c44a581151261 0x13061a284c0822b 0x2f94250833b04f9 0x1a4c08a81711296)))))) (q (q (q (q (q (w 0x89a13ec9310d96 0x16ac01b873d0ce6 0x37b45848f19077e 0x17ac0b889310dc2) (w 0x155415644d380e6 0x16ac19682f9044a 0x173c04e889500da 0x256401189530c02)) (q (w 0x1a3c26983a304fa 0x17ac0398acb14da 0x5c44a589411262 0x4542de894d08e2) (w 0x1e9422f875e80db 0x172c305863b18b6 0x20dc6b386e71e02 0x1c3444188851406))) (q (q (w 0xcec38b89590d96 0xe645f282030a32 0x3246248eb90ef2 0x251c58a885b0b26) (w 0x29b45ad894d0d26 0x253c2f585bd1596 0x4544a089311286 0x1dc79a406d80da)) (q (w 0x3792064c4a5074e 0xe9c48d885b088e 0x1294751846f0b4a 0x1b449241158942) (w 0x25e421a894680db 0x253c492806d1292 0x1b2c29189f884fb 0x8c2de8959129a)))) (q (q (q (w 0x24c426b89410372 0x251c00d81711296 0x2494036894912f2 0x9f613e8953129e) (w 0x173c00d82e3128d 0x24940978941129e 0xab6036894912a6 0x249415685bd1299)) (q (w 0x11dc5398dd4855b 0x256426b845d0a46 0x76c3548023128e 0x252c4a081b91262) (w 0x9f4036894902e2 0x30820edc925055a 0xe6446888ef1b72 0x148c1af83b30982))) (q (q (w 0x76c45889410d96 0x25244a3893109ae 0x17ac0b8894b00da 0x1d1c2e7895282e3) (w 0x6c2cb817112b2 0x253c4a3806d1292 0x1ec2f58b5b0756 0x6e0ed88b1124a)) (q (w 0x148c1af85bb1939 0x48c29b8efc80db 0x76e34a84c282e3 0x152c4fa834511dd) (w 0x137c510427d8a32 0x15740a1894a855b 0x102a0a1c5190a92 0xbe62c682e38036))))) (q (q (q (q (w 0x3744688ce9189d 0x1bc429813f0396 0xbe44ac892519d6 0x574250845b0ef2) (w 0xbe600d89551f42 0x15244ac827d02b9 0x59462c81fc84fb 0x176c30b83871d22)) (q (w 0xe647e9828082cb 0x3e9c2f484090afa 0x253407880211e0a 0x221441b800702ca) (w 0x88421f82e304fa 0x255417c85490a82 0x20444ac41fd8036 0x1a0c1bd84c11f2a))) (q (q (w 0x33fc06e8df508fe 0x2ca435e802101e2 0x2d0c40d881d14e2 0x135c0d5801b12aa) (w 0x7f44a5800712ae 0x1464220811483fb 0x6c4aa8fa103fa 0x22c45a8895883fb)) (q (w 0x24940d5897d00da 0x19c21380f11296 0x7f44a4852f080a 0x7f6239801b12aa) (w 0x15c444a80c91f41 0x2344239840509ae 0x20843bf8953076e 0x6c4aa857b10ce)))) (q (q (q (w 0x72c42940c983fa 0x326425086a102ea 0x3244a58fa10aca 0x15ec43388210286) (w 0xedc4688473080a 0x25540fe877f12a6 0x1c5416e40c98036 0x326064815c8287)) (q (w 0x286c15d8d8f1601 0x21742bd4221868a 0x101406489590442 0x11cc0fe89530efe) (w 0x15ea064c01b12aa 0x7f600d89550c96 0x24644ac8cb90a19 0x71459786990732))) (q (q (w 0x174c3258a8f0a96 0x886598801b12aa 0x6c4aa85d31ec1 0x32da13ec64b1972) (w 0x217450d8b310a32 0x6c4aa85d303fa 0x174c25284048503 0xa0400d895508e6)) (q (w 0xaec19d827c8503 0x217459882810732 0x6c4aa85d303fa 0xbdc003874084fb) (w 0x9f44ac83550aba 0x10140fe885d0442 0x6c4aa864b0ba6 0x7f606488ef08e6))))))))) (q (q (q (q (q (q (q (q (w 0x3ecc4898f911299 0x249479f82dd0406 0x1a4c350869d0732 0x32447784a1094a) (w 0x11cc20281fd12a6 0x255435e885d1662 0x135c0ae42218036 0x820aec1bb0ade)) (q (w 0x1d429a427d8542 0x9f406180c7031e 0x113c04680a500ba 0x23440de815d112a) (w 0x1af443388211c4e 0x14642a5827f1296 0x255423984050442 0x254c06488ef0036))) (q (q (w 0x70c2ef405d83fa 0xb740c58114811b 0x24dc03689490bbe 0x23444a81bb03b6) (w 0x255c74284111296 0x17340788007124a 0x25540fe895300ba 0x1e06488ef0036)) (q (w 0x3e8202ec6950dfd 0x1e00d8955000e 0x255403c81c51f41 0x146476440798036) (w 0x254c4ab86cb00f2 0x73429787390efe 0x1c0c00d8955128e 0x3b8451c857a80f3)))) (q (q (q (w 0x23665c801b12aa 0x1e44778345191d 0x25243bf808d1296 0x251c0e6852f12ae) (w 0x80203cc01b12aa 0x3fc42d8ef30eb2 0xfb42f48fa71146 0x1c4a3802119fe)) (q (w 0x25543818fa108a2 0x1e600380790036 0x22c41d98ab70cc1 0x1b2c4a482eb0a46) (w 0x251c0e6852f12ae 0x23600d8955000e 0x1e604680791295 0x22c409d81811291))) (q (q (w 0x1c4a3801b12aa 0x252c33b807912b2 0x2262046c01b12aa 0x16042cc81d90882) (w 0x16a454b40a5928e 0x33a442d80a9128a 0x33fc0a78ab701fe 0x25645cf892500f6)) (q (w 0x255c4a4808d00f2 0x1c4a3813b0a5e 0x6c4aa877f12a6 0x25343168f268153) (w 0x8419d88a30e42 0x1f4c428829306ce 0x73c43e8879112a 0x12c2c881990b06))))) (q (q (q (q (w 0x13f42a688d119d2 0x65c05484c703b2 0x1e44ac89530efe 0x14bc4ab808d0ace) (w 0x255400389470276 0x15fc052404b8036 0x4ec297807912b2 0x23400d895505c6)) (q (w 0xb8c0258007128e 0x43c037813e8097 0x12c235892519d6 0x25547d08007128e) (w 0xf9437340078036 0x250200dc4db0ad6 0xf541264007800e 0x1be1f487fe8097))) (q (q (w 0x2ce203cc4d9134d 0x1a4c1eb408d8e6a 0x2a601d831a814b 0x1a22061c2e5000d) (w 0x11e45df8a710c9a 0x156468a40c789ae 0x3c63b98c348193 0x1a08ac4f90725)) (q (w 0x109c4d3413b9252 0x154c025414f936e 0x60626b847882bb 0x25da0c7c6cb16bd) (w 0x11c3d941978a46 0x2c4190831104e2 0x327472780e501ee 0x65c52586cb1222)))) (q (q (q (w 0x11e26b845d0a46 0x148c72786830161 0x54e2a281528163 0x73601d801d1345) (w 0x3a8a0ecc3eb0c1d 0x13e455c41db8aa6 0xee2110c11103fb 0x3544003424d874a)) (q (w 0xae42378c5c84ff 0x39242ef885302c2 0xa860e689e68503 0x336a15dc2d7000d) (w 0x19c46c42d78a92 0x19c44d42e391b6 0x13417042f79b42 0x541b983b885f3))) (q (q (w 0x17b4447891b0026 0x3124447891a8637 0xe4e57a80208643 0x23221d5cf4715b9) (w 0x137c46c43b79f06 0x8544d543d589ae 0xf9605489ac842b 0xd221f4c4db0dc9)) (q (w 0x22e2118c2310f82 0x7d40104349807e 0x10160778ee283eb 0x23aa204ca1b1dc1) (w 0x12444e2440b964a 0x10d657b81608823 0x2efa21fc2e51175 0x135c3658a5d0262)))))) (q (q (q (q (q (w 0x236400e88da8263 0x11c60d980f88883 0x3bc3fb80c70811 0x1b2c291845d080a) (w 0x27f45018b86818f 0x1dc5fa44098c02 0x1404278800e80ef 0x25c442089608987)) (q (w 0x134e26b82e501de 0x2584771887f1dc1 0x13f617280ef12e2 0x13f421487b50261) (w 0x135c077845d09a6 0x4c62918703091e 0x109a061cc150185 0x2572214c01d1dc6))) (q (q (w 0x134e30089fd1406 0xeaa230c6a908c1 0x11a441843ab97fe 0x130636584c08a1b) (w 0x33ec297c3091b65 0x1c9413c453589ae 0x151664d800684f3 0x130e2618a8706e9)) (q (w 0xc022a6c31f18a1 0x257a180c0150026 0x4c152432b8656 0x15ee1728960854b) (w 0x141627985050601 0x35122bfc4450601 0x2d6c00383231942 0x16062f586cb182a)))) (q (q (q (w 0x1c78f84e51351 0x274c60a860116b6 0x16062f5858112e2 0xdec1e1807b0b71) (w 0x18042bc8007127e 0x25c44e98a6d182a 0x286c4158f490bd6 0x16f42c0887110ee)) (q (w 0x15e644885190922 0x268c2d6833b17c9 0x1b1460a8b5b000e 0x1464448857913d2) (w 0x350a2bcc4910bd6 0x33a42c0cf49143a 0x234c46f88eb182a 0x22442de857911ca))) (q (q (w 0x15e624885eb0a32 0x30c46282b316f9 0xace2bc896b0bd6 0xb942bccea5000d) (w 0x12413284ea8b07 0x22fc2c088ca8093 0x29b42be85df0b7a 0x124428c88910b06)) (q (w 0xc642bc42658566 0x306a132c49104ca 0x3d1c4918ca90092 0x1c30085cf17fe) (w 0x30544b28a03106e 0x3d242de8883110a 0x259c4b886cb0c5e 0x146444882650bd6))))) (q (q (q (q (w 0xa9a024c2b30922 0x99632c865d07c6 0x1267538e2d0091 0xefc215837b13fd) (w 0x1c1a159c07b1d3e 0x80c4388c411436 0x22fc18c8ab118ea 0x2b2c35586a7000e)) (q (w 0x17ac55d84910d96 0xec41cc82b287c7 0x18bc2c986010b9e 0x32f45be88de8567) (w 0x1a4c47e84a1135a 0x17ac4ce86c51d0a 0x17ac15985bd00f6 0x2aec1f180490922))) (q (q (w 0x23c2159c5eb1cf6 0x6640e2816702fe 0x286c7a48f1d0282 0x1bac43e88710f12) (w 0x234c27280f50646 0x28cc4af86cb00f6 0x2e142b385eb0d8e 0xacc4598b5b0af2)) (q (w 0x3a9c4b542b38bd6 0x26cc6098aca8763 0x7144728903197a 0x3a9c73d89a30396) (w 0x1242ef8a490922 0xf8c75388c487c7 0x310a159c2b30762 0x1c1d8c5930b9e)))) (q (q (q (w 0xdec2de8c1513a6 0x161447583c309ca 0x1ec4b885eb0396 0x12445368ea713d2) (w 0x177c73d89a91492 0xace44882b31196 0x17ac44880c312e1 0xb1463a40c38566)) (q (w 0x20d44fe8a0300fa 0x1c78c83991246 0x2c4b08ea51596 0x259c36586010b9e) (w 0x29242488ea712d6 0x2c2de89648017 0x30c73d858312be 0x9ea024c0490566))) (q (q (w 0x2b7203eca011436 0x10c43ec40c388be 0x173c5fd8a2d10e2 0x1b2c2c9862f0c02) (w 0x15a405c875084f7 0x3d24787827b09b6 0x180436585cf0b26 0x135c23b40b98c5e)) (q (w 0xe34274427b88ba 0x1abc1098488858b 0x316a109c6d909e6 0x2e6c7a443138626) (w 0x2e450e83a087c7 0x11de3418e028173 0x3522244cbcf000d 0xe8c75b44db8746))))))) (q (q (q (q (q (q (w 0x45e08b800689d7 0x1c72046c44b0119 0x1a279c6431d1e 0xad400341098212) (w 0x1b342658a04856b 0x15a63958dba8997 0x155a08ac10f0229 0xec4cf455786aa)) (q (w 0x21f45db457993ba 0x178c49d45859002 0x16143c481688b1b 0xcbc003459189ca) (w 0x7ae0f58006865f 0x1a16ac2d5000d 0xb4c00341f783ee 0x446088800685a7))) (q (q (w 0x46a167c2cf000d 0x44c003411b857a 0x40608080068227 0x1a07ec0fd000d) (w 0x4340034105820a 0x46608c8006821b 0x1a2cbc6ab000d 0x1adc003459b8d62)) (q (w 0x167e35a80068b3b 0x1a0f8c1f1000d 0xca400342b18562 0x7ce0f980068653) (w 0x1a100c2bd0401 0xcc400342cd859a 0x168651d80068663 0x1a2d5cbb9000d)))) (q (q (q (w 0x2e8400345af99be 0x16ee5e180068b6f 0x1a2decc15000d 0x324400345c999ba) (w 0x17665e880068baf 0x1a2efcb7b000d 0x276c00345e7999a 0x17ce65280068bdf)) (q (w 0x1a307c691000d 0x339400346239a0a 0x18ce66080068c63 0x1a31acd7b000d) (w 0x33bc00346379452 0x18fe6e280068c7b 0x1a321c6f3000d 0x1e0c00346559a06))) (q (q (w 0x197647980068cb7 0x1a1b8c371000d 0x384400346658ea6 0x19be6f180068cd3) (w 0x1a1cec39d000d 0x1da400342d985b2 0x19ee63d80068cef 0x47a344cde1000d)) (q (w 0x338c003411f857a 0x188631080068d17 0x1a348c2bd0f6d 0x145c0034697994e) (w 0x1a7e54980068a2f 0x1a257c4af000d 0x332400346ab905e 0x138e27180068d5b))))) (q (q (q (q (w 0x1a357cf99000d 0x277c00346b195d2 0x1ade54a80068d6b 0x1a2fbc2bd0bed) (w 0x7ec00346bf95c6 0xbfe17f800683f7 0x1a028c051000d 0xaf447640f381e6)) (q (w 0x9d613a80068d87 0x1a05fc0bf000d 0x1bd400346c98f1a 0x12e625c80068d9f) (w 0x1a36cc6ef000d 0x1f3c00346db919e 0x1b963f580068dbb 0x92224ec49d000d))) (q (q (w 0xf5c0034249857a 0xf6e1ed800687af 0x1a1f7c3ef000d 0x11d4003448d891a) (w 0x59615e816488eb 0x1a15ec50b000d 0x3b64003450b8ab6 0x125e24b80068ab7)) (q (w 0x1a373cf39000d 0x1fbc00343b7876e 0x29605280068dd3 0x1a110c221000d) (w 0x47c09e40078a6a 0x12b6256853a8a6b 0x83a29dc6870b85 0x50416f8c630436)))) (q (q (q (w 0xec00e88f68437 0x1bbe71684908d0f 0x15fa379c0490041 0xdf426944398872) (w 0x280c7a58b9915ba 0x1ac415d44d38c02 0x165402584388aff 0x16d2025c5490b1e)) (q (w 0xe5445945958c1e 0x93c36e81150b6b 0x16d208ac467070a 0x2c5408a83cd01fe) (w 0xe1436e824f03fa 0xe54463411588ce 0x93c07f82e7072b 0xc841c281fd022a))) (q (q (w 0x1b720fec4670db6 0x454233838505ce 0x263c5cf8394822b 0xe1412786dd022a) (w 0x4560fe8467162a 0x304338832d0e71 0x161c2c483c303a2 0x74439c858a849f)) (q (w 0x93c2288453065a 0xbc0ac8239015a 0x121c2a084c50052 0xe3479e800f0d1e) (w 0x22bc29e8b9f1126 0x119c2e28b150132 0x2c543dd811503fa 0x3c82014c1fd08ce)))))) (q (q (q (q (q (w 0x13e419041158d96 0x171418041598052 0xa427c84ed08ce 0x8e623385c483fb) (w 0xdcc1dc85e90535 0x8e4009800f06ea 0x13e40ac81fd08a2 0x246a014c02909da)) (q (w 0x109a0acc4ef09fe 0x29425041fd803a 0x93e1918ca08473 0xa6e48d861d1a59) (w 0x632171c2e311cd 0x7cc2d9418d8d4a 0x275c712432d8bc6 0xb7c17082b10676))) (q (q (w 0x1b2c1ae8ca90406 0xaca1c6c6010c5e 0x109e4da8021025e 0xb414f80af072d) (w 0x1cc447c8e590586 0xec44d980231372 0x26dc27484d706f6 0x1a5401c85a91332)) (q (w 0x39ec03d89ad0b7a 0x26ac3e685eb1596 0x8e4da8961084e 0x24ba01cc4d70171) (w 0x42c69c40238046 0x2e6088813e815f 0xa92161c3f30a25 0x29e41df83f5082e)))) (q (q (q (w 0x1a741c586b30bc6 0xf1c5b285a508d2 0x348c18043978042 0xe2c2a784f91c6a) (w 0x2d940b0806503a6 0xf1e35983970fce 0xb0a20bc43d1a45 0x12941dd8505096a)) (q (w 0xb0e03283a709d6 0x11640a080bb0449 0xefc48683f300a6 0x842f180e71146) (w 0x5841e382c300ca 0x74c35987e716ca 0x2ee1c58397015e 0xf0c1dc806506e9))) (q (q (w 0xb0e173896081cf 0x8ba1ddc2e714c9 0x1acc3f380e708a2 0xefc1d3839716ca) (w 0xe2c03280bb0bb6 0x1ec2fb40658042 0xf641bc83bf0a26 0xfcc228806506ea)) (q (w 0x1f9c05d85db01ce 0xe5c2eb80af03a6 0x1961c586b316ca 0x144c12386150721) (w 0xba40328fae815f 0xb943e6896c8177 0x74e2ed86c481cf 0x1acc0e980e7118d))))) (q (q (q (q (w 0xe5205dc0bb00ca 0x10ec12640e780ca 0x7ec1e941d38026 0x143434e82a503a6) (w 0x1acc08b85071a72 0xe2c05d86e50bb6 0x1b7422880ae845f 0xf341e983770772)) (q (w 0x2ec37285db06ea 0x118a057c22f0716 0x18da0e9c1d3088e 0x2ba117c1fb0d3a) (w 0x2ec117838b03a6 0x19b411240af8bb6 0x13c0298021065a 0x1b9411783d908c6))) (q (q (w 0xe2c2ed80bb015e 0x13c33383be809f 0x1b9411780af07b2 0x13e1c585db0176) (w 0xa92029c1f30041 0x82057c46b08d2 0x1abc01040bb873a 0x4d406e82d883a7)) (q (w 0x8be17e82dc826b 0x82030c061082d 0x18cc49d424780e6 0x91c6e680e7020a) (w 0x341588174849b 0x1a2424340118022 0x2de2008c38b0022 0xe2c196827507ea)))) (q (q (q (w 0x16341de893b009e 0x46008824d0716 0xcb413a83fd16f1 0xe2c008893b0bc6) (w 0x46073824d009e 0x161a073c72f18cd 0x14e41e4424d8872 0x32f40fe42758a62)) (q (w 0x1560538054854b 0x18bc3418edd096d 0x246c32084be814f 0xc3e18784d285b3) (w 0xa46441828b0522 0x1524394816b0499 0x93627f8b0c82d7 0x1682196c541116d))) (q (q (w 0x821bbc111014a 0xac41b843799022 0x1a4437d43718222 0x248a1c5c6d71012) (w 0x7c40104391915a 0x221dcc55b072f 0x244c02c83991892 0x80c105885701c6)) (q (w 0x7ac14f8555043e 0xfd62f488bf05ce 0x7ac42b8697183d 0x1abc2d584891bce) (w 0xac4570859b0bbe 0x38c20d43fd8be6 0x312220bc0dd1192 0x89c11f86191eba)))))))) (q (q (q (q (q (q (w 0x7cc2ee82fd04ee 0xc7c27284170d5e 0xf5c1ed86ad1172 0x17cc15882dd15c2) (w 0x8417383fd1192 0xc7c3b844179166 0x114e06e86ad084f 0x3b3c1fa445985ce)) (q (w 0x11643328303047e 0x16742cf88b901c6 0xb74570846f082e 0xff446485f30562) (w 0xfd6459802105ce 0xbf413b8465047d 0x105c22982ce882f 0x2f5220bc1f101c6))) (q (q (w 0x1abc1ce85dd04ee 0x1a2c0f888b9082e 0xff446483f510ae 0x8457082dd0be6) (w 0xfd645982e70562 0x21ec5938ba714f9 0x3b8c5388b1f1036 0x7f403388bd09ae)) (q (w 0xb8220bc2e70562 0xf6c105821f04ee 0xc2406e84171172 0x1abc1ce81f30bba) (w 0x17a410f41f385ce 0xb3410582e104ee 0x38c02c88b907b6 0x22ec173802103e6)))) (q (q (q (w 0x22aa166c8b307ea 0x105e19d8fb3191e 0x22e42ce82cd07ad 0x840f980e300b2) (w 0x22cc17383f51176 0x232c20b82e0859b 0x7ac1ed898b0416 0x232416685ab05a6)) (q (w 0x16445c803b0b3a 0xfd445d81f301c6 0x22cc17382b10042 0x81c75c8ef081c7) (w 0xb9c34582b10bbe 0x1dc41fe88c883e7 0xc2405b80590012 0x22e407180210d5e))) (q (q (w 0x22cc17386ad01ba 0xff421388c8859b 0xb3458b80590012 0x22cc17380210d5a) (w 0xb3606e88b901c6 0x12ba10ec21d05b5 0x81c2dd88a909ca 0xb3c4648073043a)) (q (w 0x22fc15881f10c62 0xc843a04073873a 0x1ac40ad83cf02ba 0xc0c1c688cb14f6) (w 0xb7423786651192 0x22fc039885707fa 0x2457082cd073a 0x1aec01088b900b2))))) (q (q (q (q (w 0x38c05b88c50562 0x32c2039c8b305ce 0x7cc0ef88c90812 0xb4c16a88bf0612) (w 0x2dc46282b1073a 0xb9c039859d01c6 0x33620adc0211166 0xf6a0aecd43143a)) (q (w 0xb9c039815b04fe 0x75a039c8b30042 0x8f4508415b841a 0x75e3178b311436) (w 0x1e120f7c1ef0041 0x131c64f41f18d9a 0xf5403c88e883e7 0x8365e0896a80f3))) (q (q (w 0x87621981b30ae9 0x10fa166c4771be9 0x258435d839d8046 0x17cc2ef43cf8972) (w 0xf6e19d82ba87ab 0xaec7d98efb0555 0xac42d789ad03d6 0x26e41ed89b30d5e)) (q (w 0x841e787331356 0x15ec1ea8a891ca6 0xaae35d80231176 0x82113c2270041) (w 0x18c01043cf83d6 0xf562f0802080c7 0xad607e82b505a9 0x273a13dc27b03f9)))) (q (q (q (w 0xd244d243db8022 0xace159802087eb 0x821fec6cb049d 0x137c37644179596) (w 0x88c01044278646 0xdcc1ba8fca8447 0xbc46c8443f82c2 0x3a04109891a85e3)) (q (w 0x1dc2109c3a708ce 0x1ab42bf445381d6 0x7ac38c44599152 0x17c16d8b1d053a) (w 0x223401084590416 0x1724455819f034e 0x6640a041eb8562 0x17f203ac1eb00ea))) (q (q (w 0x23d222cc199021a 0x116433b886b034e 0x1d413f85c90332 0x233203ac02103d6) (w 0x1d40d681a30b92 0x7dc08088f4834f 0xb7c2f786b10416 0x69c01082bb14de)) (q (w 0x1d603a81a30562 0x2da447d81a31179 0x21640da8016834f 0x6d40d588cc83d7) (w 0x10c32f88bc84ff 0x5c0cf88f48087 0xbb4723810d01fa 0x391200bc1990562)))))) (q (q (q (q (w 0x5c51a82ed8562 0x1ba403388b688b3 0xf4c3dd83d90db2 0x3f432e83cd02c2) (w 0x5c22c8f6f021a 0xfc200bc1990a8a 0x6c446e43cd99f2 0x17cc35a8273113e)) (q (w 0x43409c80690056 0x2162015c0170332 0x4e405282ed0f8e 0x165c2f340698212) (w 0x6c45e4889e85db 0x664015806911ba 0x2b8401043d3802e 0xf4c07e81eb07b3))) (q (q (w 0x66415888fb00d2 0x7aa034c02b002e 0x3f413f82731912 0x4f401580170212) (w 0x2d72015c19900d2 0x6ac1e688dd0212 0x5c0158179033e 0xac41ec40178332)) (q (w 0x3ecc2fc80208057 0x13602680a280d3 0x5c051c2eb00e5 0x22340dc889e83d7) (w 0x6dc0dd88bc84e7 0x16bc5858cd2879b 0x4042dd808b10b2 0x17cc7d9834b0226)))) (q (q (w 0x270c15d82ed05be 0x346c2d743d38562 0x190c04585f919a6 0x3ecc08986ad0b76) (w 0xaec17682df0be6 0xac41e981b9118e 0x7ac0af80750332 0x5c1e68273034e)) (q (w 0x69e10580208117 0xb7c089810110d6 0xac40db88a705da 0x1ab20dbc1eb00ea) (w 0x231c17682df034e 0x1d415881b70417 0x6de0f5815f002e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,548888),(3,1032479775533247790653549084724),(4,117655865049153),(5,616562149832588246680674672704),(7,119860593524869),(8,136354811519096),(9,119860593524871),(10,119860593524883),(11,84117002027041),(13,114860939934234693262360653),(14,16979255381),(16,168),(17,117658012811350),(19,4685909879624235917343),(20,15101255893),(21,1105972),(22,13221699717),(24,125355601207437),(28,2576175538829649057683820755198018),(29,139102516093015),(30,1121530463808921769),(31,136903425990740),(32,1724939137402322982),(33,1008892088639037473),(34,15238334720355450150982),(35,2576175536713696768907899732140064),(36,16711950505),(37,1153061707440644256),(38,62870304553144697360580743),(39,16175112405),(40,9408979020804116873268),(41,15369281588),(42,7637843850512110256263),(44,66527433515093),(45,2435051291319650533380),(46,9335178530961013309619),(48,113812608000135),(49,10268778631),(50,15369674905),(51,123703179010133),(52,860274950539452551),(54,314474552784602699463408492576),(55,1711436586065436741),(56,21104030033899525819792412863057076249),(57,10201538584),(58,140192095043617),(59,10671562897),(60,1135023664799686749),(62,124826276911212868605239378),(63,131956697145449),(66,1859774),(67,15089778950056423038980),(68,59243416400319521383055493),(69,1008892632556273697),(70,1139543211977195725),(72,1144039658134380649),(73,10268844169),(74,279807698175895012607363776544),(75,4219246330294658315468693994274948),(76,123709488275615),(77,4464580493531446640672),(78,34156139369260889183625233),(79,1693478818444943444),(80,7563885733583007129735),(81,10201538625),(82,14161182772),(83,115465624610297608680570963),(84,1139536058171293783),(85,262470492258846274375257702404),(87,117112150016204),(88,38386973855493774584840214),(91,1080947481573662744),(92,117108257128500),(93,15369142324),(95,9445872508950931791924),(97,2150145892881844370974055009206316),(98,126035128867289459990233148),(99,314474553079750604642761220121),(100,9408956492909435781240),(102,8892402627796626940069),(103,1008889885857685557),(104,132505782591621),(105,9445881522747256512685),(106,38388006967742993730805780),(107,73752813911220226362613907),(109,945858736420978835),(112,4685981957011764920358),(113,132501352685592),(115,1148550411231813822),(118,876630),(120,115465624213973144286511174),(121,9445872497402972569652),(124,38388006895683748143300637),(126,84122639949876),(128,86321663205428),(129,1098999269652930707),(130,117107988783156),(132,86321931657268),(134,84122639835188),(136,117108257234996),(137,86321663090740),(138,7748194943146652653865704089813023),(139,117108525670452),(140,117107988668468),(141,5756068780064155664437),(142,77380661434362020106969276),(143,954848892909838389),(144,8855148785700870807639),(146,15237506058023543709703),(150,954846689523933237),(152,42540184500274354220806124671724855321),(153,32945590051500394952376348),(154,693315639053752152414981636104),(157,1148555904158957620),(161,141304358887602),(166,1148557009375387855),(167,138552828133500),(168,11678351519),(169,9224385467181551575197),(171,76169300279688057769386131),(172,1139534415615680711),(173,97868280225927),(174,314474553079768619039928582175),(176,131951194325124),(177,314470925601171357020625043473),(178,76775681907620504082260021),(181,9408979020254092689623),(182,633902378027490729660893233286),(183,118211795370116),(184,12618144958001673658393),(185,34156213156237184156049425),(186,109413353537668),(187,945897415875457571913424764975),(189,16712081621),(192,12544348973407935283220),(194,8701468188776658409987367395074069),(198,1148557009912299708),(199,4686036004055584063548),(200,67103315809226976193020038),(201,1148557009375371469),(202,1080989263015518272),(203,38388006895679902000087060),(206,386578382959305066761281567924922548912145),(211,1368199),(219,707144310696869921),(227,1540282755445891079),(230,1139542655241158743),(233,15369470004),(235,15237582624166152486950),(236,4132561619850535206916),(237,17114554583),(238,9335137996365679403184),(243,1315079681447600132),(244,1315106069726666756),(245,66524815982625),(247,15369347237),(248,1711436583985127484),(249,66797837569700770668314655),(250,15369281669),(251,95118292983860),(252,63473212974262819592171896764212158494),(253,1044961022799028276),(254,8322211925),(255,309514329740872988338164072470),(256,1026915284114505781),(258,161631296610310),(260,1080950780108546078),(261,76773357271032310742089752),(262,131951596798005),(265,1139532765945569479),(266,1139533865389334624),(267,16175145189),(268,126035202730826948493983789),(269,1049436581390450841),(270,12987016787981905403921),(272,1013427027905290292),(273,127554490237064),(275,127555161325704),(278,18611342099260499994968268333807779889),(279,12685107378),(280,32038895686787773401235486),(283,1013422629388877957),(284,122060220301364),(285,1612345847780466735),(286,1612356293946572838),(287,12483674284),(289,111234310058350045987381293),(291,1122437),(292,1711436586065682485),(294,9445872508951267483836),(295,14020088513048594522141),(302,125352446599232),(303,9445818460806795747517),(304,8264848494286016135264),(306,61146779985817826780784908513260732460),(308,1013431976714281105),(311,141304358756518),(313,8264825971334438985744),(314,123315119551120690450546719),(315,12819341489),(316,9408979025203170099420),(317,1531277205459083332),(318,16174686353),(319,711654509541597217),(320,131955825049753),(322,111225344864161882050142253),(324,7646782895130054720405976321114141),(327,279807698323500492044639010848),(328,4270762865479570434237802202949266403081297969),(333,72846340902934538966073408),(336,1080932088410931287),(337,141304358936791),(338,4685864854623413854237),(339,34156249986663390040768556),(341,139104932773974),(342,12987070831176628543513),(343,9408979020803647176917),(344,1466420),(345,16711950360),(346,1098968479300739124),(349,1556532),(350,137999716352052),(352,32039855025575894636969988),(353,117655865049141),(354,8560253137628605497477),(356,1187977),(358,314470019017617731374547206164),(359,103365100077108),(360,37782326446705681499455508),(361,1098981675118002228),(362,1098976176620339252),(363,9445881516150522306732),(364,77380661380301230446338252),(369,9150598488138068492316),(374,139654688047156),(376,1720444884026368059),(378,131957435981998),(379,68010121097625910757654649),(380,12751806599),(381,36574175475930884292730897),(383,959370086669557812),(384,131956026753228),(386,13209409045029043445839),(387,9335169515514951745656),(390,15827743311141397766173),(391,38091780373336809698458905916082491790810849591340),(393,2576175538224595739459112669642781),(397,8560302678328850612356),(400,123709488201875),(403,38388006850641155605127193),(404,103916399468596),(405,139102583947328),(406,74961702855361106359713912),(407,103915459944500),(408,139100905906228),(409,15089945617330784911409),(411,1139528361589768256),(412,999917324575228036),(414,9335183041157240832120),(420,136903425425432),(422,7637744768020833730696),(423,14698602655),(427,38386973832971928358608918),(430,13245334270803194978369),(431,38388006895679902000398401),(436,1026907584580100126),(439,462804790350093481308189430282135533568004),(440,1099003667699408948),(441,108311694327940),(442,109411205955716),(443,120960574496820),(444,2089132),(447,1117016417009041472),(448,106390084249001693230407705),(449,1459221259950268420),(453,5192928284428424355188830043865141),(454,4686036006805034541121),(456,4686022496005951045702),(457,1556615),(458,136349643374645),(459,11074052148),(462,963836296726847541),(464,14020097521898996146268),(468,117661570228358),(469,4237311749177297981555786200275051154778791982),(470,14429184083),(471,38387564191840378764664863),(472,37783101282031964531466293),(473,4612235510914549817373),(474,1974505),(475,138546787024920),(476,103364361756724),(477,5645316242631341547550),(482,9335151503865624060082),(483,1080989819751538841),(484,15053020595190753755202),(486,1008889883777048593),(487,11611185204),(488,14020088513048594620445),(490,16712016101),(491,16375775284),(492,1458311),(493,136353737015396),(494,1098999269653364805),(496,532350790736116523965991854100),(497,38388006967742994200625232),(498,1139536064412590180),(500,314474553005963631645182869548),(502,14295441541),(503,1080950232232017972),(506,116556286296088),(507,8560316192426536075462),(510,14020097521897116704797),(511,5111761501465224958596606862622853),(513,140200283308198),(514,102763306790158905553362969),(516,126035128889807458127020068),(517,5152118314705556767108463350685728),(518,2150170653798176453410861072367660),(519,16980582464),(520,138555176222816),(522,4686036006804832878640),(523,2040052),(524,15100780697),(525,37783396443447943907213332),(526,9372081033456123773152),(527,9003056068993060470917),(528,5192920853160968408155732638793927),(529,1139547059529613432),(530,122060220711091),(531,14020088505352818434077),(532,1531277205459083284),(534,9335169517714511872120),(538,131954147115140),(539,831929559901757939104627564577),(540,131956496613585),(543,761188610502344836),(544,1139528367697264668),(545,105015374389413),(550,1085495067304034440),(553,37783396443444093938540569),(560,1121517267924459716),(568,38388006895683748143276049),(570,1013430326977044532),(573,116556353404981),(576,9445818463007429894320),(578,136905372770529),(580,1098981675117879348),(581,1085495067840979080),(582,1031441424602669108),(584,138555177050236),(585,9150598490336890331256),(586,7424248318090267641828518107136070),(587,109411675840564),(589,1720444885033271343),(590,117110606028852),(595,1153054011127603376),(596,1153061706769506511),(597,29319845718422571964424214),(598,462801633230767016998571444031535125348372),(601,126035018123768025208995866),(605,15237978948630546858088),(606,206716307120229),(608,4686035998008135917599),(609,8302030241950000717958),(613,4612122919274396745760),(614,8276094662233603991441753449431069),(621,14430101663),(622,37783396443450693290033181),(625,846764151657357364),(628,1044952774448578694),(633,77380661420846272885686447),(634,14093884489946423107615),(635,1153045214564819104),(638,628938222100504030028019179545),(641,500914421684384458613345004665379018375214),(644,8265100695865148883040),(645,116009483796532),(647,9372026958370261155984),(648,574473094896295817495377395844),(651,139098758258740),(655,12986944727088862855199),(659,3911029531088892821543),(663,15385435806529326063684),(666,7822140148965404893237),(669,1612349146718167078),(671,209465488793694),(678,38388006850642804872552473),(680,9445818463007429730480),(683,140754602909855),(687,5071216486275903656476699322957944),(688,1612386530516287558),(689,138555109113881),(690,140202833797267),(692,9408961006404130816159),(694,1044949476651892871),(696,12987016787981905420305),(699,15237582624166152749094),(700,558512881428783188),(704,4686036006804833157180),(705,136900539588633),(706,15938549880221713530900),(712,37782068079683264107937804),(714,73753035317174658703458356),(715,16712114228),(716,1148550411231936732),(717,16980549684),(718,16443416628),(719,16443547700),(720,990909030103982132),(722,116008745582729),(723,1153061707239014572),(725,134153036398644),(726,38388006882168002063015965),(727,136901815468084),(729,1062977070777794724),(731,139098758094900),(732,1143997876692066357),(733,103915527053364),(734,16712007732),(740,17114062900),(748,1098976177224319028),(751,139100905914420),(755,139654352502836),(758,127558450077903),(759,17114169396),(761,1433652),(765,116556353404953),(769,116558434082900),(776,13429788193594314162220),(777,1153060607929049303),(779,132506520756388),(784,125904350126132),(785,968361341596360756),(787,1908965),(788,125359158239381),(789,633901471333153050184327233708),(794,134698496589876),(798,959364588843016244),(799,9372067511107268624436),(801,125905692500020),(802,96768164659336),(803,131957436039342),(804,139654017433774),(807,3579078225700204052500),(810,968358592548855860),(813,1031422181739896884),(814,689132665597231156),(816,1253524),(819,1122439),(820,117108324327476),(823,118211795263540),(829,1153060607123234868),(834,37783101282014371338551316),(835,1139497575264215070),(838,1927607717301207090),(843,139105066647604),(847,1359924),(853,9408524072568282841111),(859,139102516387892),(860,85765463965721),(863,139098758209588),(864,16712081641),(865,860291444220592181),(868,9445872508950931685428),(871,604168542015505107841442095156),(874,7748194942240622480035473927970860),(877,120960574447668),(881,963836847690784832),(882,117111142899764),(883,117108995465268),(887,16711950460),(889,2040033),(892,4685909879623765975069),(898,140754200436965),(920,4686035998006323879967),(929,1751936540138848260),(931,17114800369),(933,1603372184637374565),(935,4686036011203483730014),(938,15385147558010427047996),(939,38386973855493776128655380),(941,3547445),(947,1711436585126076507),(951,3252503),(954,227806659927586938473215590408),(955,3547417),(956,14899929235),(958,9150287705672744869909),(963,67797767473017683897881847506126766111),(964,3547421),(965,1153060608667254963),(967,3547423),(968,3252517),(970,3350821),(971,113945944521174806136946767),(972,3252519),(973,13208377720715315175503),(975,3350823),(976,14352044320389790793794),(979,131949516365888),(980,1842030525603495980),(983,14942340130748496445506),(984,1878068121400131634),(988,1135032458544029763),(989,118207298977924),(991,1032479775865302696979031826468),(993,66528037494869),(998,2040037),(1001,3547457),(1002,9150292209824074612856),(1005,684627416702812213),(1006,111225344864159682556985361),(1007,1612380483940556870),(1009,3318097),(1012,14610298737421724516418),(1014,1026900988382969956),(1018,80273342496832),(1020,572023680713687134),(1021,14020088508101261893661),(1025,104463805612056),(1029,3514711),(1030,12986944727088997072925),(1033,14020088513049668362285),(1034,4686036006804832895036),(1035,1143994578694602878),(1039,10268778629),(1040,3514721),(1042,14020088508101866258515),(1044,15385052987366054699085),(1045,3449189),(1046,3481957),(1049,2097401),(1051,3449191),(1058,871586560276191876659332964417),(1060,87421711753352),(1063,34156213174255431224524838),(1064,3481969),(1065,10738671749),(1066,1860053722890649650),(1067,684627416702812184),(1073,12544348966810663952413),(1095,15101288663),(1100,77078319244940828349309135),(1104,38388006841633956350369812),(1111,1121517267790217349),(1114,9187564039927511089359),(1115,1117012568181407864),(1131,1085493419378278533),(1136,896314743211597958),(1152,9445818460806594298029),(1157,1121517267924459668),(1159,1148550411231920335),(1160,38388006895682650913603616),(1162,1612355194434920486),(1165,119861197504711),(1168,604179122219481683581312147508),(1186,1148541615004549255),(1192,657599221734514713),(1204,2535581005434108737882547497992209),(1210,1603350194404761668),(1211,37782510954693660795731988),(1213,2040021),(1214,4612122915425703157785),(1218,77078356133923176916361426),(1220,1540281106178498585),(1221,17114218668),(1223,1116972980930379896),(1232,74055266767583511993065608),(1240,13577375661930943709232),(1247,1860056473481912382),(1253,279807395833728110513388732462),(1272,1540284404713799759),(1274,1720444885033271358),(1275,1540282755446382614),(1278,3416421),(1280,3383639),(1281,3416445),(1283,37783433354953239219109920),(1284,37783433323428041827393568),(1285,16040476847),(1287,76473450466227646140825776),(1288,1720444884832100414),(1290,1148557009912430812),(1293,3383679),(1295,1715941285204574270),(1298,14899929295),(1299,15101255887),(1306,123705729687688),(1307,1612349146718314566),(1311,3468402264857574031380),(1312,3579082729299630088217),(1313,12580972226334580670496),(1319,38387896287278551943217184),(1322,140754200363221),(1324,106391412684828363570528320),(1325,1932095923027591238),(1326,38388006945224996063715360),(1332,17114120351),(1333,140204444647665),(1335,17114218655),(1336,3416405),(1338,128101158518848),(1339,15637184576),(1343,29319661241973535297241117),(1344,29319919527919614859722784),(1345,6567608391626700038167),(1346,1720444885033402462),(1349,3449173),(1356,1720444885033402430),(1358,14899929223),(1359,140202162249863),(1361,140202833797255),(1364,1026943868463816800),(1366,1860056472676532318),(1367,689125514073587740),(1369,1148555359906676908),(1373,139104932921569),(1382,9150274193224595308596),(1383,2072825),(1390,262470492037476332793191841836),(1395,118210855846020),(1397,1458239),(1398,136904768676038),(1399,136904768675975),(1403,1556627),(1408,1720444884227964990),(1412,127557107761288),(1416,14093884491595019460639),(1418,14430126215),(1422,17114325164),(1423,3514709),(1425,725165861937872960),(1426,37782510954692559136620573),(1427,12986944727638753157151),(1429,9408956494009484279928),(1432,3383655),(1434,1728678),(1437,4686036006804832895024),(1438,139654017376430),(1441,106390084249006641368277023),(1451,14020088508101866258492),(1453,16712007893),(1454,87971199090833),(1456,1116976278525190197),(1457,10268770325),(1460,711652310518341665),(1461,3449175),(1462,3137879),(1463,38387896287276902206029894),(1473,37783433305410893599178784),(1487,120960574496901),(1489,12544222866021097578525),(1491,1711437685778513980),(1493,9445818464106941382829),(1495,1153054010859307228),(1498,3121493),(1503,37783433354950489835978772),(1504,1080947480969355317),(1507,1711436584052219964),(1509,1157562001888608368),(1516,85768416796697),(1517,1720444882952634419),(1521,1148555359906676895),(1522,2007230),(1524,1126034062429560979),(1526,117108659953811),(1527,36573843403010710727557149),(1529,4612231016111485501508),(1530,87421443252360),(1534,14899929301),(1535,14020088513050473570349),(1537,29319845718422572300247071),(1539,2555846082063747991168796903096350),(1542,96718234826099057001496593),(1543,702630265642000437),(1544,140200550858782),(1549,38388006967749042185682992),(1556,113260906135695),(1559,12544348967910376710169),(1562,1720444884832100446),(1563,12544348966810663755796),(1566,17181909205),(1567,139650795937950),(1572,14430027923),(1575,38388006841633956014825492),(1576,38388006850642804537008153),(1578,87971467567237),(1581,38387490355314592152240172),(1592,703177750965524787600768081940),(1594,14020088513050473963580),(1595,1720497666020860029),(1603,4686036011203080994878),(1606,1080980467325198420),(1610,77380661380307278431125679),(1612,140202833797318),(1614,38388006954232195318456352),(1615,38388006873161902521286687),(1620,1612349146718314534),(1623,140202833797330),(1625,314470925342916938888374386719),(1631,9482639885309171630216),(1634,11946737727),(1643,314474552120375782775898505247),(1644,14093884498192089227295),(1645,1153061708514443436),(1648,16712081633),(1651,8855464092651978825812),(1654,9445818456959444811983),(1664,123314603042287727034376258),(1667,38386973864499874327928857),(1668,38388006895683750760792096),(1671,12987079838376621506589),(1673,314466089898014508338383159316),(1683,139102516822221),(1684,9150589481488032718968),(1691,118208238657671),(1695,12987070831176964505632),(1697,14020097521898996146236),(1699,208915598762076),(1701,1711436584052031547),(1702,1711436584052023325),(1707,277330608654923736974124138512),(1712,32038858743756181790359570),(1714,15385147564608570695757),(1715,1711436584052072507),(1716,1603340847951945796),(1717,1612345847981678639),(1727,8892375587506359509128),(1730,108312969494662),(1734,14899929267),(1741,14021056788617746849869),(1745,1148548762098712766),(1749,9335151509363249086651),(1750,9150553446643297149048),(1752,14899929159),(1753,15385147560759206117436),(1754,1117025213370474616),(1756,8560316187477793742984),(1758,136348636741648),(1759,122060220711059),(1761,38388006895682649101434911),(1764,122408425186410819356295234),(1770,12987070831177568526368),(1772,12618144951404268347417),(1778,1044949476517675141),(1779,1868003),(1781,8560316187477793636484),(1786,29319919527918515347783700),(1788,9445881521099331322062),(1791,14430027942),(1792,118211661054084),(1799,12544348966810663755801),(1806,12544240884268098854917),(1814,16980582625),(1815,881501563393400308432514744324),(1816,140204444623080),(1819,122609909424262),(1831,29319919527919614859411478),(1833,16980582641),(1836,11946811551),(1837,16040575151),(1840,140204444623077),(1842,14430126287),(1852,1080994217999245484),(1854,125908847091925),(1856,139102651064525),(1859,16846143703),(1861,9445881507354093740240),(1865,1126034062563754162),(1877,38387453493361538668937248),(1878,9187469458837173674137),(1884,1360019),(1885,1085495068646211720),(1903,1148554810553598177),(1904,14093884498193632993367),(1915,107598567378292548068548676),(1922,1310873),(1926,1585320401457225760),(1930,2040041),(1933,725166961448943632),(1934,1720444885033427006),(1935,14020088505352482988085),(1940,123153423269941),(1942,117108257218696),(1944,1720444882952626235),(1947,1157564208629153856),(1951,14899929254),(1952,119688268305299409180672066),(1955,1711436585125765173),(1956,1720444885033427038),(1957,1711436585126027349),(1959,113945870734198511432958029),(1962,14905541226988472623148),(1963,118211594215559),(1971,138546787590169),(1975,123705729687700),(1990,1603338648727093284),(1993,8892375604548789969060),(1997,140754602934431),(1998,77078319276470423518953631),(2004,11745411231),(2008,10201538613),(2009,12819202207),(2010,725165861937610782),(2012,4868370107317572902643869789921426),(2014,1013398437112578076),(2020,139646433435701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c03a82b10415 0x582105c1eb02be 0xf4e0808113034e 0x83c31f80310099) (w 0x115c39b803d0e0a 0x17cc2dd85af07a6 0xac42cb82ed05be 0x6dc04580750332)) (q (w 0x7dc271898e8063 0xaec1a88fb30b76 0xf403482ba807b 0x82c0d18031120a) (w 0x231a018c1eb036e 0x16aa01ec8e7035a 0x1a62ef804d879e 0xb7c2f98049041d))) (q (q (w 0xf401580430562 0x5e00b803103d6 0x472018c7350499 0x1564180403d8dae) (w 0x1ec21f40438aa6 0x1d63978e8a8093 0x15e2024c0490041 0x114421c408b83fa)) (q (w 0x68e61781fc823b 0x7f20d6c3cd04e5 0x173c3cd41b786be 0x82e2fa824883d7) (w 0x7f2050c1bf0141 0x65c0fe41bf880a 0x83e3528278832f 0x7f2124cc5103f9)))) (q (q (q (w 0x13c028424d9baa 0x9ce4bb81fc80a3 0x7f213cc97d03f9 0x1cbc16b40c7818e) (w 0xbb62a681fc85af 0x283a180c59f0b29 0xc64367435f8052 0xf4e2ce8920879b)) (q (w 0x2aa06bc0d901ad 0x160c01040ab86d6 0xdae032837081b3 0x1c20c2c5230309) (w 0x174424a407185d2 0x11e02381fc85d3 0x821b8c5d30ff1 0x173c1c6400b8016))) (q (q (w 0x21ec22e830c871b 0xc360fe86cb049e 0x8214ec29d0041 0x7b4010429f853e) (w 0x846108802083db 0x8214cc2990041 0x1ec0104297852e 0x1ae035802080f7)) (q (w 0x8202fc05f0041 0x87c0104207840e 0x861128020843f 0xefa112c1ef1f25) (w 0xb246bf43f180f6 0x254442b4405876a 0x5841b983b507e2 0x1944af437386ea))))) (q (q (q (q (w 0x69c3fa437592ca 0x4de09b822687e3 0x1f6a17fc2b105fd 0x1b042de44398092) (w 0x5864c7843902c2 0xc2420d443f86e6 0xb9c4b7441b81ba 0x116603d802088af)) (q (w 0x10fa231c07b0445 0x1df46384465834e 0x394c4b7446991ce 0xa6411f446b92d6) (w 0x20ec0784477853e 0x135c78f40f19112 0x12560d38dfe890f 0x1ec09f87d5074e))) (q (q (w 0x181c3008382895f 0xafe15f86848707 0xffe0fa838f07fd 0xf02162c00d0589) (w 0xcb225ac07b076a 0x69c16d432d8a8e 0x232401d88b8896f 0x34dc07d843e8973)) (q (w 0x50225fc13d10a6 0x55406d44c58126 0x76c48d8c4881b7 0x11dc33c4155887e) (w 0x4fc577826089a7 0x1ec17380b884c3 0x4f404981d48173 0x113c06044e3827e)))) (q (q (q (w 0x30a41fd80c0889f 0xed413e80210786 0x7541e5c4490796 0x13ae13e822687f7) (w 0x2152282c509027d 0x141e5988a1b014e 0x141225dc62f0975 0xadc23b4505834e)) (q (w 0x1252286c2df0042 0x176c226449595ce 0xdc1df444d870e 0x80c2e583991bd6) (w 0x1b1a01bc021044e 0x165c20b43bf8e7a 0xb7c22180208a27 0xa7c113444385c2))) (q (q (w 0x69c0b045398d82 0x5865378a690572 0x14e4111820702a1 0xb427445398d82) (w 0x3c5403d848f001a 0x2d6c2888dea89d3 0x3c5403d87cd034e 0x3c5403d82230a23)) (q (w 0x14f428884428a7b 0x123c03d8f1509d2 0x16405c899a89d3 0x8205cc4e91386) (w 0x2e44b145058a0a 0x271445089628173 0x123c27489c3042a 0x3d405d451188ba)))))) (q (q (q (q (q (w 0x1944cd851101ba 0x13a44e180b91552 0x42679481088a23 0x2ec1738b230271) (w 0x1ec28888dd0212 0x13a44e180b91552 0x3f4015843e8173 0xb9c4e14109821a)) (q (w 0x1412288c96309d2 0x1644cd807b076a 0xde2282c4e91386 0x2aa403d822703de) (w 0x13a44e185050b9a 0x271a282c0b9138e 0x141414f80b906f2 0x42608480ba8173))) (q (q (w 0x1022282c9bb0a22 0xac437383cd03be 0x266c42f82e70b3a 0x14142ea80590d7a) (w 0x27144b180b91382 0x123c27489c3042a 0x14161e785ee842b 0xbac17285131385)) (q (w 0x88a288c215117a 0x69c333853d8886 0xb6c13b821e8a83 0x1ae03584ea8a8b) (w 0x13ae1a1863b1531 0x242c25183a70a11 0x13a627489ab08ce 0x28dc542823b0819)))) (q (q (q (w 0x1b2c2c98c5b0e16 0x18340f085a28477 0x177c1f984f2881b 0x1b5c30d803d0dee) (w 0x100c23b403d8b36 0xed42a842118422 0x4c00a843e87e7 0x13fc277800f801e)) (q (w 0x562a38cec8027 0x192211cc4970471 0xed41f986750532 0x5ac0ac8c9887e7) (w 0x186414f867e8807 0x14c2d944ef842e 0x76c28a44f3842e 0x1ec5738ebb0712))) (q (q (w 0x159422883b5096a 0xae41f844ff8396 0x18c40f84388a13 0x95412d82268a2b) (w 0xd3461480bc84ab 0xa74113802104b2 0x7b423240938126 0x1a42f740bd8886)) (q (w 0x1912034c59b0be6 0x13202fc1a700be 0x257a026c59b0662 0x8544d541ed8dc6) (w 0x96619983c8842b 0xc04167837b0a5d 0x74c20d821700a6 0x218c7de430189ae))))) (q (q (q (q (w 0x29c4250814108b6 0x186c007433190be 0x12428c8a9c8667 0xd3607d810714b2) (w 0x234c5d183ad17dd 0x219c5388821069a 0x258c4b586bd10be 0x50433082e70332)) (q (w 0x29bc1fd434d80f6 0x36e415c80fb1236 0xa7c09b81ef017a 0xde40ed834d076a) (w 0x2f603d81410cc2 0x16cc1c3838f02a9 0x50c066415583de 0x89c223890111c2))) (q (q (w 0x1fc6dc829f1236 0xde40ed825502aa 0x2f42e685410cc2 0x76c00740bd80f6) (w 0x1f720a1c4db019b 0x2f47d841558526 0xd360a68012817b 0x100c35e833112dd)) (q (w 0xcc603d85490f4e 0x2ebc2c7834d09fd 0xcc41a6c4510e5e 0x3ec417380bd0a92) (w 0xcc62a4834c817b 0x119205ec0bd08f5 0x4e41708c5501f6 0xd360de807b06aa)))) (q (q (q (w 0x940ec824106f1 0x280c6d984290dda 0x225a012c4d714e2 0x6640d483790126) (w 0x23c4292881b049a 0x6a616384288127 0x16c2012ca71004a 0x21430c81ef0d2a)) (q (w 0x24c1aa837914de 0x17440a78fb1004a 0x173412e87a70ba6 0x7b4195896112c6) (w 0x2f435d82e706fe 0x189c1ff402588f6 0x129c10886168127 0x336c073854305ee))) (q (q (w 0x114439784ef163a 0x43407e8372817b 0x114a0ecc02b0cc2 0x7640514211863e) (w 0xac41e241d9804a 0x14401e8de7001e 0xf62cd814d0e4e 0x42433084971b71)) (q (w 0x3f41f8405180f6 0xac433082df021a 0x1efc70e81e6858f 0xf3c14e822714ee) (w 0x14643ca85a70482 0x225c1648dd50f0e 0x25bc3a084d70ae2 0x256c35d864b00d2))))))) (q (q (q (q (q (q (w 0x23c40d28a710562 0x25420f3c9630b92 0xe641de8dbf048e 0x1ebc1bd884705d2) (w 0x366c28c8529000e 0x34fc6ea89650856 0xed401e896f0602 0x69428f81e712d6)) (q (w 0x2cc441082c71166 0x21744338a711406 0x172435e88f110be 0x7644ad89630056) (w 0x164012870301da 0x7661be8ef6800f 0x1c0f3c00903d9 0x8e464c400780b2))) (q (q (w 0xba603982398a92 0x7ec2f686471b45 0xb6c10385490c4e 0xba400342f78562) (w 0x9dc11342e9804a 0x91c31381d305ee 0xac3bc843f072e 0x282c2dd42f78a92)) (q (w 0x7dc15e82cf1566 0xba215ec2b107de 0x139441242e985d6 0x234c5388a031c1e) (w 0xe5c35e82bd10be 0xbdc459837312ca 0x1524163802b0ef2 0x181c37642c78c96)))) (q (q (q (w 0xbde7a081f10fd2 0x1a417482c712dd 0x1a2163c007004a 0x8e44624069804a) (w 0x130c03581d08473 0xed444c83f702ea 0x1de41e784ef08a2 0xac15885c905ae)) (q (w 0x11443978baf0096 0x1a42a482390662 0xe5c15e4239804a 0x2394015877906e6) (w 0x15244b589e70422 0x13c416c800e8423 0x15243978baf0a02 0xf3c0358372857b))) (q (q (w 0x172416b877903a2 0x12c15e85490056 0x8441da804b8e5e 0xb1c0348239025e) (w 0x16ea003c007004a 0x14c0e98545040e 0x79a034c2b10c4e 0x142003c059000e)) (q (w 0x1ae01280070b9a 0x192c3d381d18146 0x1ac05b41e7800e 0x144071406b800e) (w 0x9403580070b9a 0x1ae17587a680a3 0x29c45018bc70301 0x2cc09a40b789ae))))) (q (q (q (q (w 0x14a40be83e71aae 0x2dc40d8dd51a7e 0x1ddc3c481670296 0xc2406e85910b0a) (w 0x2ec47888d317b2 0x14c2e4806903a6 0x258c4b7825d09ae 0xf40e8895b12ce)) (q (w 0x940f3805100d6 0x424025403d800e 0xf40e8825d0f4e 0xf600385cd004a) (w 0x34fc1f380b31aad 0x16443ba85211036 0x28fc5ec864f016e 0x1aac459830901ba))) (q (q (w 0x234c08481d30176 0x174c22e84d700d2 0x25844b1896f04ba 0x7444ad89670656) (w 0x12e01e8007004a 0x17444d980bd1359 0xf402580670ba6 0x19743304007800e)) (q (w 0x1c01286030056 0x960da880c800f 0x7ac36684e70155 0x12e13b8644807b) (w 0xdfa028c2151179 0x112c007406985ce 0x2ae1468adc80d7 0x8cc1a98e5b1565)))) (q (q (q (w 0x1c8c17a84248167 0x2f634d80b305ba 0x2b9a084c3111a95 0x84c24f41359e5a) (w 0x5f62338e810086 0x128a0c0cbfd000d 0x119c03d83ed026a 0x2f605e82dc826b)) (q (w 0x234a0e8c1f5044d 0x43c02441e785ce 0x43e57b84388093 0x84600381351f61) (w 0x8e61da807b0915 0x23c215ec319181d 0x68613f88d30342 0x19bc1c286e502dd))) (q (q (w 0x154c00780070422 0x205a0b7c1810ab2 0x89a0c0c0fb020e 0x14540a0421183de) (w 0xb1e257839484ff 0x12bc46342d9959e 0x17634d805c85d3 0x32615781930191)) (q (w 0x3a0469482131b59 0x27b40c9c6f9120a 0x27b2064c8e70192 0x239c0c980c902fa) (w 0x173c1ed40c9934a 0x239c26c80c882fb 0xcca064c2d9098e 0x53450a820f0aa6)))))) (q (q (q (q (q (w 0xe2c31286c2829b 0x83c0c687250086 0x3220c9c6a5142a 0x5340c940c9959e) (w 0x3c6f380d6829b 0xb9417488e681af 0x64e06489eb09be 0x1cf2107c26f1879)) (q (w 0x3c5452a83850086 0x159c2638bfd08c2 0x135c17283f48087 0x9be1aa80bc8427) (w 0x3240c980430425 0x105c15186c68087 0x1c0c1df42139e2a 0xa8c10989ee8547))) (q (q (w 0x3242b380431e2a 0x38c44d440438326 0x64c02186c102f6 0x1ec42442a389ae) (w 0x1e447b82e51172 0x135c151873116b6 0x64c02186c10192 0x187c59e84d28547)) (q (w 0xd441a58fb3088e 0x39941a782dd001e 0x105c34986950946 0xe642b042af8d82) (w 0x20dc01b8673096a 0xc2c62d84f5110a 0x164c4838027062a 0x1a5442484c909aa)))) (q (q (q (w 0x1e44d389d11796 0x1f3436386c500f6 0x264417288c912f6 0x10c32586c10546) (w 0x1aa01bc0c90326 0x3a1c6fc4043911e 0x1cb42a485870952 0x1e601b80ce80d7)) (q (w 0x32678a807b04c1 0x47203cc03700f2 0x64e2a58589111e 0x1a9c1ea81f5083d) (w 0x64e0e0819283eb 0x22ac45f83451029 0xc645e087cd05ca 0x16e20c9cce10326))) (q (q (w 0x1064670819300d6 0x131c567841100f2 0xe1406b4079806e 0x1aa408d8e651cfa) (w 0x119c230890b115e 0x10a08dc12d01af 0x15240358587116a 0x38b420840438e5a)) (q (w 0xe3446f406b819e 0x23ac67088e50f9a 0x33c021806b09ca 0x1e401b84c70236) (w 0x33e274899a80d7 0x30f407f857d04fd 0xfc08dcbfd1216 0x2b3c20840cf819e))))) (q (q (q (q (w 0x33c15988dd09ca 0x131c03c806b025e 0x1e65b0806b806e 0xdc4e181cb097d) (w 0x1b0a067c06b00f2 0x54007412d987e 0x5639a808d0c26 0x4b430d878b05b9)) (q (w 0x1cd42a5832d0062 0x1312018c703002a 0x58c453408d839e 0x14644f28317011a) (w 0x152c4828345033e 0x58e5fe89a4825b 0x1f2409b85cd03ad 0x28d460680330a1e))) (q (q (w 0x214c453833b027e 0x23416e85150406 0x1de43508f3f02ea 0x279438183170942) (w 0x223c2494033894a 0x6640d88589114e 0x131c018812d0066 0x270c03c80cf11ce)) (q (w 0x270a03cc03700d6 0x13944d280370052 0x33c473807913d6 0x112c066407980d6) (w 0x1d60b58075121e 0x1d44f584e502c5 0x239c03c89ed0a92 0xdc03589c3019e)))) (q (q (q (w 0x5ec4af4037898e 0x135c4b7406b806e 0x394c035807592c6 0x1d44af406b806e) (w 0x33601b840e80f3 0x220c4fe897514e9 0x295428c837b186a 0x1cf43658bfd08c2)) (q (w 0x131c4b7896b00f2 0x268a067c703006e 0x3c209bc9e709ae 0x149a0b1c5770a4e) (w 0x334067416b9ad6 0xcd41bc406b80d6 0x131c4b8814d031a 0x3d5c10740cd806e))) (q (q (w 0x1aa406b81030872 0x1e42338bfd115e 0xdc06684c712e2 0x99c0b1406b80d6) (w 0x206441086d30c0a 0x293c14780951d56 0x2562e7862f0ae6 0x1ac066c03712d9)) (q (w 0x1ac37780cc80d7 0x1f340058964819f 0x10c4b88bfd12be 0x3d1c0b5400b898e) (w 0x18041c88ca91836 0x2ffc3e689650b9e 0x220c4428a03106e 0x1b2c00585191e92)))))))) (q (q (q (q (q (q (q (w 0x259c4b5862f019e 0x334021803712e2 0x33467084c700d6 0x944100400b80d6) (w 0x25ec4af40438042 0x3344b184d900d7 0x2b3c03c40cf806e 0x131c06788d31d5a)) (q (w 0x33e00580cd006e 0x13944698fbd097d 0x46c716895f0922 0x2c06680cf098e) (w 0xd3c007400b806e 0x289c447800e806f 0x24e1238092819b 0x91c1138d851d75))) (q (q (w 0xd7a067c3b5087e 0x1cd430981dd1236 0x40e0ac83f681af 0x55208dc0ff0a29) (w 0x53631784bb1096 0x55612a81ef0b65 0x273c103838702a2 0x5342e685cf0a7a)) (q (w 0xd3c0e188b7114e 0x1ec37c890509b6 0x15741374159872a 0x5ae313821082c7) (w 0x3020bac5591449 0x22dc056808f0892 0x58c0ea829d02ea 0x27b41bc81db0466)))) (q (q (q (w 0x4d409f811f02b2 0x25b44f2807b0502 0x5661ca88e71386 0x10b42c481990065) (w 0x13da019c395025a 0xd1428c8905038a 0x21c450d8a11186a 0x27ac39c83fd0d96)) (q (w 0xe544f287030066 0x229c19d89688067 0x6640e780bd139e 0x15244f281410c4e) (w 0x16941e1840313d6 0x10fc1c48445195e 0x27b40668aa30aca 0xa44d2800b0066))) (q (q (w 0x1114513896d062e 0x239c0ac8395019a 0xaa45758bda8067 0xa7c047844e817b) (w 0x23e0a0837903aa 0x4b61a281490229 0x152c0e285350321 0x204041812d120a)) (q (w 0x286c0b38169028a 0x2e9c43e88710f12 0xe5418b898d0016 0x269407a88a70362) (w 0x10b4018412d91ce 0x187c14f86788063 0x143410381510c92 0x51626d83b500f6))))) (q (q (q (q (w 0x136c1a78db5116e 0xcc4f68027120a 0x9e4738317072a 0x1de42238de5131d) (w 0xed42ae8a9f0286 0x23c45b414380f6 0x14340ba81db1852 0xcc1da807b0286)) (q (w 0x270c4b68027072a 0x289c0188032804f 0x2340964031804e 0x27ac0138029072a) (w 0xcc44f6896d0062 0x9c0148033072a 0xa628a8138804f 0x50409e80fb0a29))) (q (q (w 0x9a019c1bd0063 0xe8c25a4027858e 0x694166408f8876 0xb944b5412d8a56) (w 0x50e27c800e8273 0x20ca0acc4bb10e1 0x5d656781638e7a 0x25942e781590741)) (q (w 0x2aec20889710f9a 0x56678a81750ace 0x9c0b18acf004d 0x5ee17282b282eb) (w 0x9c005815902ea 0x5660138213041a 0x20cc09782b30e79 0x84c78a86c50d4a)))) (q (q (q (w 0x23ac0a68f1a82eb 0x5d40ac414d837a 0x1f340134159804e 0x6364bd802682eb) (w 0x18ec30683470185 0x28246898df50c72 0x14ac0d2812d14ba 0x257c07782af11e2)) (q (w 0x2c0ba8965031a 0x25c4365895b12ce 0x9c0ac864b08d6 0x4b667089628187) (w 0xb9401381590186 0x1cc415788aa8187 0x22cc72988c91196 0x5d467088bc82eb))) (q (q (w 0x38c401381590186 0x30e0ac80270bca 0x5d607d810715cd 0xcec28c85ad11a6) (w 0x2bb45f284a1027e 0x192c235897112be 0x1b14349897b00f6 0x5d4474418d8bca)) (q (w 0x2bb409f89070df2 0x179472989ef055e 0x31dc250417580f6 0x2e9c4388a1b17ca) (w 0xc642f286c50d26 0x102a0c8c18d02ea 0x4fc0cc85190302 0x64458a81410942)))))) (q (q (q (q (q (w 0x1a4c0c6803f02ea 0x179403d897b0d8a 0x78428c86d4807f 0xb4422f837d0942) (w 0x2a2c07a886308fe 0x21c443b88dd1436 0x1a4c3658ba70192 0x1b144e389bb1336)) (q (w 0x143e68ce112f6 0x4b418c85e5025e 0x1d1c729803f0822 0x2c01381590186) (w 0x1a0c40589f08017 0x148c1cd839101e2 0x49410285c2804f 0x1e641d588711662))) (q (q (w 0x9ac4df403f8fd2 0xa34132884f1096 0x1b2c01f822b0452 0xfe26784e10c5e) (w 0x30e1cd853316dd 0x1b2c1cd85330721 0x37645b68f488193 0x296a092c45d0a6e)) (q (w 0x3c61c880f10d06 0x26244fa849b0461 0x4b62968a011436 0xed414f82550901) (w 0x1520acc72f19b6 0x3fc0244055874a 0x6f45f680288093 0x349c2af40298216)))) (q (q (q (w 0x2cd419e818b0312 0x69c02a830705c2 0x3fc238898f13d6 0xfb40a0813f11ce) (w 0x6ec02389a50052 0x148c4b689d9131a 0x1ec00589b513da 0x2fd44534029872a)) (q (w 0xa61ca807b0052 0x269402ac10b027d 0x6ac37c804711ce 0x263403d8029120a) (w 0xe5400589b513b2 0x89a014c9ed12da 0x2f8c7dc829f0cc6 0xadc34d83791f36))) (q (q (w 0x81c1aa82dd0572 0xfb40b0417594d2 0x241401483950303 0x62600589b50a4a) (w 0x24140c484231f39 0x26d42b385190a4a 0x1720c4c0290016 0x17c16f825b04ae)) (q (w 0xde4024829d034e 0x18202ec07b027e 0xc1c09f80490906 0x75202ec07b00ba) (w 0x5040c0805d00aa 0x77c02f405d80f6 0x12414e82bf0596 0xc64271837901ba))))) (q (q (q (q (w 0x1ec0a0818103aa 0x239c213887d0eb6 0xa402e89eb0c02 0x273c1ca856712da) (w 0x1ec02a89e50022 0x6d45924011872a 0x121c3eb838280bb 0x4a450187550e86)) (q (w 0x7fc40d80e501ee 0x135c0d58b4304e6 0x241202fc1fd0632 0x174473805f069a) (w 0x62400889a503fa 0xa41ca898d13ca 0x4600589b512da 0xed409f85410091))) (q (q (w 0xe54008806180f6 0x77c0ba89048023 0x17416885190a4a 0xc6426b802901ea) (w 0x26d400889a503fa 0xe5403d896d0016 0x1d541f5848680bb 0x49c07b82c11406)) (q (w 0x9cc2658a811036 0x6ac2928b430956 0x174473834d120a 0x1174014839513b2) (w 0x26940fe831909ae 0x25b400589b50022 0xa608d81408023 0x241202ec1c51ede)))) (q (q (q (w 0x229c14981991966 0x262a08dc141039e 0x261439486a101a6 0x312069c3c709f6) (w 0x25a43e584c707ba 0x173419d869506ce 0x150459a82e105be 0x66409f8049034e)) (q (w 0x1804149807b0282 0x46c4f680d313d6 0x25b40e78317114e 0xf1c02e8141139e) (w 0x1ec4f2800b136a 0x444e1841911ce 0xcec52140c5872a 0xdec016843508fa))) (q (q (w 0x46e313815481a7 0x1e2459881eb0339 0x3c7c1a0887d10e2 0x46c4e7860112d2) (w 0x229c08f829301a6 0x26341bc808d027e 0x3d422e89e513b2 0x67c0fe832309ca)) (q (w 0x28d448282a513da 0x270c20c88e700f6 0x2c4da83950022 0x23606289a512da) (w 0x118c1708c3f0401 0x26940278049034e 0x2c4da89ed054a 0x28d4482841911ce))))))) (q (q (q (q (q (q (w 0x3aec016813f12da 0x444e1839500f6 0x5b2024c08d076a 0x1cbc1bc8541053e) (w 0x12d41da800b0092 0x270c1ca808d08a2 0x14444b140118022 0x2cc7dc40499356)) (q (w 0x1a6c15b82b90e46 0x14944668a6f06aa 0x2c1ce408d8a32 0x1aa059c00b12c2) (w 0x316172801103fa 0x314069c97b0691 0x225a062c01103fa 0x1de0d088b300ee))) (q (q (w 0x21a062c0c50165 0x10c4680801f0496 0x193c2c882d10866 0x137c19180f514fe) (w 0x19341b685c0803f 0x109c00f86810ca2 0x20d443d8d47049e 0x6fc53f80b7163e)) (q (w 0x1ac07484df0646 0x82a035c2e512d6 0x10a400f8b1f10f6 0x7e00280d301ea) (w 0x3d41398a6f0241 0x20cc4d186950e7a 0x1ac00f897b082e 0x31437080b30022)))) (q (q (q (w 0x6d40d98076803f 0x236200fc01f035e 0x2332035c1fd12f6 0x1a540468a6f00be) (w 0x20cc20b83490e7a 0x234c03586e112f6 0x236c00886b91152 0x7c46a88e50016)) (q (w 0x258200fc00b0092 0x8c45d40498016 0x7c37780108047 0xacc124897080d7) (w 0x1b1c4b0895f0e5a 0x440058f1512f6 0x1ae035801f0646 0x1ac008817b003d))) (q (q (w 0x1de4bd801080d7 0x7c469817b0021 0xaac4db401f80d6 0x91c333843e80d7) (w 0x3c21e856c810f 0x584455408d8142 0x21ec30484868143 0x10a41688b1f03d2)) (q (w 0x582059c4d70632 0x2161aa808503ea 0xa9c56e8d6b0cb1 0x173c3b3840d03b2) (w 0x2144b286010b26 0x4244ad897111e2 0x214443d89f11a8e 0x2c7c5008b31105a))))) (q (q (q (q (w 0x135c13c87f70ffa 0x257c22e80c7037e 0x12406280770022 0xe841b7408592c6) (w 0x10c41cf8a711406 0x3dc1f18b6f1106 0x148c0618ee101ca 0x1174365862f01aa)) (q (w 0x268436240c789ae 0x3c54459807b0f9a 0x2140088077003e 0x42069c2e5010b) (w 0x232a06ac0770692 0x37aa050c0d30142 0xe64050807b0f9a 0xc000812b0932))) (q (q (w 0x1dbc3c880b30032 0x2c9c24382f70c02 0x201440d887b13e2 0x1dc21480b7163e) (w 0x3c5426b845d0632 0x21406a8011018e 0x1400580510046 0x1d2a000c0c501a6)) (q (w 0x21dc44680891056 0xec478f809d06f6 0x24c45f86010b9e 0x232c4558161048e) (w 0x37406384d70dc2 0x35400f80c50002 0x1400580510046 0x374330808501a6)))) (q (q (q (w 0x149402f40018002 0x230401988fe8007 0x354001801f0002 0x1400580510046) (w 0x25ac000c08501a6 0x2c9c1a689028007 0x2d8c18c80b71036 0x7c419807b0e7a)) (q (w 0x26cc4d181370022 0x27040018bc10016 0x403b80c50dc2 0xe03b895e8003) (w 0x9a41e0808d1c6d 0xfc26388970592 0x259c4ad80c3177e 0x164c30080ef08ba))) (q (q (w 0x1b2c3e689650b9e 0x4944788153023a 0x3c54363872d12e2 0x2c4b080c50006) (w 0x4420b86930d1e 0x22ca019c001003e 0x400f80330832 0x400882b305ca)) (q (w 0x231201fc1390067 0xfc46281cb0062 0x600f80010066 0x1c7a00fc2e50091) (w 0x27dc28c85251822 0x29ac34786951506 0x4c43fb89711402 0x1b0403a896308f2)))))) (q (q (q (q (q (w 0x11740fe801d0002 0x44001801f01de 0xce000801119c2 0x16fc50d80bd10a9) (w 0x1d5c29184fd0fee 0x1d44b186cb08f2 0xcc395873712e2 0x740fe845d01de)) (q (w 0x4008800b0006 0xe241de4003803e 0x34123800f0752 0xd540b080d10ad2) (w 0xa00ec6c10aae 0x2eac58e400385ca 0x132a00fc0e70c82 0x2d6c1a440338a36))) (q (q (w 0x4400086c10006 0x2a2c1bd827a807f 0xe640d68877080a 0x135c0db8047174e) (w 0xc64460800500a2 0xfc0fe80011166 0x338400580030046 0x17e00880010093)) (q (w 0x402f8e611195 0x17e0088003117e 0x400180491195 0x10dc2b540498022) (w 0x2ed424340778ade 0x7f41be860b04f6 0x49c07b82c0810b 0x14942558c0304e6)))) (q (q (q (w 0x745b488ab0066 0x117402884d7010a 0x7f445983191182 0x2c0018023007e) (w 0x4024872b00be 0x440008ce10022 0x2e9c1b18a1e803b 0x143658523008e)) (q (w 0xfc0fe831909ae 0xce00580030046 0x11c46981990061 0x143a38971061a) (w 0xfc00580230002 0x74008800312ce 0xc01180010172 0xcc018c01d0016))) (q (q (w 0x8c00e80010172 0x2112019c00b0006 0x2dc0ef881b0a72 0x7f418c84d705a2) (w 0x405c801100f6 0xc011803f003a 0x1ec5b180310016 0x14fc0194047803a)) (q (w 0x135c0238523174e 0x405c80310632 0x8c01f81fd003a 0x43a3800b0006) (w 0x40088ce10022 0x71472c821a8003 0x2e17380008007 0x462e085270b85))))) (q (q (q (q (w 0x258200ec20705b5 0x271a018c97102de 0x52019c9ab02de 0x3ec4000401589f6) (w 0x11e04580ec807f 0x15ca024c0071351 0x2592028c521060a 0x9744ad805f8476)) (q (w 0x35a2042c96b009e 0x50a037c06f0c16 0x13c2cc889909da 0x7f425c404f876a) (w 0x22e16180008113 0x17601f805d11e1 0xa601f80290279 0xf0400f89450751))) (q (q (w 0xed411c872f009e 0xcaa00fc07b08a2 0x1baa027c14f05ce 0x23643887f70352) (w 0x142201bc4db006d 0x24e5348a6f07da 0x149426e805511a5 0x664000803b12de)) (q (w 0xf202ac03f0282 0x2cc463a86ed03ca 0x217c42e8a030812 0x164c00086bd17e6) (w 0x3ef415e896b0c02 0x15410a8b23003e 0xdd40a0809311e2 0x259c4b8896f04ba)))) (q (q (q (w 0x194000803b08e6 0x22c005803f00f6 0x234c02a8fb4803f 0x2c29180f904ba) (w 0x66403d80650002 0x118a014c03f0052 0x4fc07f83f10086 0x16044b583b5058a)) (q (w 0x11cc02e83750a6e 0x106415e807b00ca 0xfc00f8029042a 0xec22b800105ce) (w 0x23200fc08b0002 0x3f22014c45d00fa 0xf6000801f000e 0x257c0f680750051))) (q (q (w 0x42b386cb0dc2 0x7c00082e70a46 0x1a410a4029807a 0x7c00086bb0052) (w 0x7c000804f007e 0xfe41f9401f8116 0xed404783c30536 0x2014c07b08a2)) (q (w 0x2fbc4af403d83ce 0x4295803d0df2 0x1ec0a08199026a 0x512021c01f007e) (w 0xdc472804f888e 0x5bc4668aaf029a 0xfc03d81410002 0x13c01b4055803e))))))))) (q (q (q (q (q (q (q (q (w 0x4d423d8000809f 0x1541f0803f003e 0x5040cc80010086 0x7c03d813f01ba) (w 0x12543dd4043807e 0x1ec09f80fb020e 0x258c79b802880ab 0x80c0208b008053)) (q (w 0x312475c833b0732 0x4fc08f87bb021e 0x154317813500f6 0x2aa020c01f007e) (w 0x26c436886d3085e 0x17fc1c882430cae 0xf0c200839914ee 0x104016802f046e))) (q (q (w 0x4fc076812f000a 0x1ec0a081cf112e 0x3341ef888f023a 0x212c413862f12c6) (w 0x10c000896b0976 0x7c01f848f00aa 0x26c414687a88083 0xbbc53b85ff0486)) (q (w 0xb741ac83c30802 0x1a84103802d005e 0x128479f87790672 0x212c020851904ea) (w 0x4741ef84bb104e 0x25ac5138013112e 0x73c44780cd0052 0x14005896f12c6)))) (q (q (q (w 0x3b4000816f025e 0x1ec09f811f0282 0xfc02a8043026a 0xa60bc801f091e) (w 0x524040816500bd 0x59c0b4896b0296 0x1e245988a1b0976 0x21f4438889707be)) (q (w 0x139412781cf019a 0x2c4af88d312c6 0x1401486cb057a 0x3b4000816f025e) (w 0x3740a08199026a 0x154021807b027e 0xeec00f848f007e 0x403d80550086))) (q (q (w 0xd62005c01f007e 0x3ae406d82dd040e 0x742014c2b908de 0xb9c018402d842e) (w 0x4247800b0083 0x15401f400b803e 0x5ac04b4043803e 0x1154614802d805a)) (q (w 0x1e9c226808f04fa 0xf40ea86f904ba 0x504021800102f2 0x7c01f807b0a7a) (w 0xb201ec00b0b9a 0xda413e84550796 0x23c0278c2903aa 0x504021800102de))))) (q (q (q (q (w 0x7c01f807b0a7a 0x46a016c00b0b9a 0x1fc0a88037070e 0x81c01e802d0412) (w 0xfc000807b0a7a 0x3ca400585cd003e 0x15f43bc402d8002 0xfe403f87ed0cea)) (q (w 0x81c59e8387006a 0x14f409f8b090786 0x3342a0811d0282 0x223c2e6816f00f6) (w 0x400f85d1007e 0x123c020800b005a 0x2d72000c01f0002 0x10fa005c1c90216))) (q (q (w 0xac05d848d020a 0xbe200fc0010562 0x69c10f822304ee 0xde00085c8805b) (w 0xa5201ecdab047d 0x3804351403f8f56 0x106000859f03f6 0x16fc1a18d610d19)) (q (w 0x327406f8185063a 0x65c48881b71a12 0x11740dc86cb0a46 0x7f403540438002) (w 0x156000832e809f 0x7da02ec00105a9 0x415d405f8002 0x1a600082d280cb)))) (q (q (q (w 0x45a03ac001059d 0x407e407d8002 0x206000810480ff 0x462045c0010219) (w 0x42cb408d8002 0x24e000859a811f 0x167a04bc0010b39 0x4158409d8002)) (q (w 0x2ae00083288143 0x2b32059c0010b41 0x42d540b98002 0x30e0008802817b) (w 0x16ea062c0010b6d 0x42ec40c78002 0x34600085de819b 0x188a069c0010be5))) (q (q (w 0x409d40d58002 0x37e000863481b7 0x18f2072c0011ac1 0x424440e78002) (w 0x3be000864281d3 0x196a07ac0010ca9 0x433440f78002 0x3ee000867a81f3)) (q (w 0x1a5a07ec0010c41 0x428b40ff8002 0x41e000869e820b 0x1afa084c0010bcd) (w 0x4079410b8002 0x2fe00080be81e7 0x1ada086c0010d91 0x42de410f8002)))))) (q (q (q (q (q (w 0x46600086da822f 0x127208dc00107a5 0x41eb411f8002 0x49e00081328243) (w 0x142a094c0011c5d 0x41db412b8002 0x29600080a48263 0x11d2099c0010441)) (q (w 0x408041358002 0x4de000865c8203 0xfba088c0010221 0x408941398002) (w 0x14e00080528227 0x5a09dc001072d 0x41bb40178002 0x50e000836a8283))) (q (q (w 0xad20a2c001079d 0x40e9414d8002 0x2ee00080ba82a7 0xee20aac00105fd) (w 0x402641658002 0x5ae0008504809b 0x13ca0b6c0010a25 0x401541758002)) (q (w 0xae089843e8003 0x13bc23b8c95047d 0x383a0bdc4510e5e 0x21745388b310a76) (w 0x10444f5418190be 0x117c0a584b2830b 0x626368853109a2 0x62e0a7804f0845)))) (q (q (q (w 0x270a024c0491349 0x1a7402040338066 0x2a8c6578d8d0d32 0x26e2020c5490c4e) (w 0x30320c6c9b5000e 0xc44b641918362 0x34410382de8063 0x64e0a980a10262)) (q (w 0x85c06882070a89 0x2844f289eb0333 0xbac3e6815300a6 0x53421f41938326) (w 0x3f6029809d01fa 0x3f40a6c073118d 0x67e3e6819d8002 0x185c18d824711ad))) (q (q (w 0xbac3e689a48343 0xcec03241a9803e 0x6a60d4819e8357 0x5420d6c2eb033d) (w 0x130439d890509de 0x151410386e10e06 0x2840a98053042e 0x8b41b341af9386)) (q (w 0x6bc603817f0292 0x10ac20383e70962 0x1e241568dd502ce 0x16442c287cb1036) (w 0x270c47384d7016e 0x2ec06e8309131a 0x64c0d4819f002e 0x31c24780ed035a))))) (q (q (q (q (w 0x14c10b8545040e 0x5fe3e681530142 0x5fc0d7c7cd13c9 0x8bc11f417f835a) (w 0x2a2c23f837b044a 0x3741848ba710ee 0x31c47384e50176 0x14c10b8545040e)) (q (w 0x5ea0d8c1530142 0x6c44f682d7046a 0x64c0bf87cd13ca 0x5d20bfc1ad0352) (w 0x58437680350bfe 0x27b458f890510f6 0x65c26b84291482 0xc244da89c308ba))) (q (q (w 0x5c05d80dd02a6 0x6a40d6817f0f9a 0x6b40d78193033e 0x3dc080843e806b) (w 0x1c7a07bc0bb0142 0x5ec12f8b2b0dbe 0x54c02984510c2e 0x22844f6872f042e)) (q (w 0x85c01680f705c6 0x7c4da89e508ba 0x2ec06e815300a6 0x6b40bf80350326) (w 0x228447241758352 0x26cc4f4813908ba 0xf542428edf005a 0x6a40bf803502ea)))) (q (q (q (w 0x54c029809d0326 0x257a01ac0bb01ba 0x25ba04ec035003e 0x14c050896b0332) (w 0xb720bac03502a6 0x1cec5c1842b04be 0x25b401880070d96 0x1b8418480a1003e)) (q (w 0x13944b58217091e 0x2f6404e817511a6 0x54c45980f712c6 0x1f3401a800101fa) (w 0xc422881a08063 0xd4029896b042e 0x5d60cb89708063 0x22cc4b68bd9000e))) (q (q (w 0x27405d80dd003e 0x258401680f701fa 0x54c10b89630062 0x5d20bdc03500a6) (w 0x5ec4598bd91cc2 0x3f407b896112c6 0x54c0298217005a 0x27401a80bb01ba)) (q (w 0xb601a896b0062 0xd400f848506fd 0xd44b5802d0062 0xc606980d0805b) (w 0xd60a981ad13d6 0x36f4113827705b9 0x2dc40d8627043a 0xbac4e188e709b2))))))) (q (q (q (q (q (q (w 0x14c0508035033a 0x2ec06e81530612 0x6a400080f7005a 0xf420bac7cd013b) (w 0x29c45018c370d06 0x286c5758f1c82f7 0x5fe0508ba710e2 0x13940bf804113d9)) (q (w 0xd40ce82eb11ce 0x3dc0ba87cd0352 0xb40a983090002 0x7f4004818a806b) (w 0x1060d48035003e 0x18c0d3804b096d 0x54c02980a101fa 0x31c0ad81388097))) (q (q (w 0xbb409282e3120a 0x54c05d80a1003e 0x1040d4802d0c96 0x231c01a89b5013a) (w 0x12da029c1ad0096 0x2840778139163a 0x27b4016864b0176 0x8f2029c1ad00a6)) (q (w 0xcec10183670ca6 0x181c15382dd05be 0x359c37586ed0ff6 0x1f2c41a887b03e2) (w 0x68c272817b163e 0x12c463805305c6 0x2740d6898d136a 0x54c18480a1003e)))) (q (q (q (w 0xd400b80bb01ba 0x1f340d48041005a 0x25b43d38452806b 0x34c06887cd12de) (w 0x3dc459895f11a6 0xc2400f800101fa 0xd4016864b02a6 0xb6003896c803f)) (q (w 0xd63be88a111cd 0x4da020c0870041 0xed409f8db9074e 0x10fa025c01f00f6) (w 0x14e04b811f01d2 0x3d40008165087d 0x30fc11f82fd0606 0x10fa031c06501a6))) (q (q (w 0x484043c081011a 0x28a04ec0970002 0x12e04e89a30096 0x25c046813b00b9) (w 0x10fc040812080bb 0x269404b800100ba 0x14a025c0a10096 0xb8410381a701a2)) (q (w 0x14e050804d1f66 0x12c040c0091369 0x2ee04e895e8097 0xd7406f404b8096) (w 0x4dc6468109122a 0x1c0c16f82030002 0x7c4ce80a10c96 0x2744af89a50146))))) (q (q (q (q (w 0x2044b0404b8096 0x1fc045843e8103 0x1fe000807b027e 0x17c7d9408b8146) (w 0x28406a82dd087e 0x31421f405f8002 0x1fc45940c58216 0x3424138812681ab)) (q (w 0x14ac6e18c9d14ba 0x23c403c896f034a 0x11cc0af805f018a 0x2fba03cc00112c6) (w 0x60206ec01f04ba 0x217c41484530626 0x13435e809b12de 0x80c7d9825d0482))) (q (q (w 0x1474478810705ba 0x234c26c80dd0a56 0x258c06a807917b2 0x12c045896512b6) (w 0x231a03cc01f0142 0x135c684408b80fe 0x24144f583450a56 0x400b805f018a)) (q (w 0x372405a803e8137 0x220c1f3836709d6 0x2dc2c88b830f96 0x27ac01c86cb063e) (w 0xb747d98241009a 0x6ac683852b120a 0x26c473877d09b2 0x270c00b808b025e)))) (q (q (q (w 0x1e44b6898d139e 0x7c02580a101da 0x4ec03a40398102 0xfe08f843f011a) (w 0x424015c1010055 0x45a025c08f0002 0x69c04340798d82 0x5b401c408d85be)) (q (w 0x2bc1d2843e8073 0x2e7c25a80b30232 0x1084007409b8472 0x35a40f18610801f) (w 0xef41bd81291f1a 0x1e6441f80450732 0x1fa43d0842b0f22 0x3c342b983b500f6))) (q (q (w 0x2cc44108051004a 0x217443389fd1402 0x174404f859310be 0x73402381fd0a46) (w 0x41422080a9002e 0xcdc00f848f0076 0x7f4002848f0112 0xc40aa40258262)) (q (w 0x9446389a5008b 0x9601c813103fa 0xa64023c3b508b1 0x2840738051840e) (w 0xfa43f18076813f 0x864410801b1eaa 0xcfc2f886391406 0x321c3a7885f10ce)))))) (q (q (q (q (q (w 0x148c2e885930d7a 0x1b402c40778d96 0x22fc04f899c80db 0x273446f801700da) (w 0x148c1d9800500ee 0x50a036c01f0d96 0x123c2e881ed012e 0x1b4459801f12ca)) (q (w 0x183407287b080db 0x393c065881b0c76 0x93464e8a5d1a12 0x269422e84d7032e) (w 0x1b2c291859300c2 0x5c4e788c713b2 0x1b44f2801f12da 0x3ea2012c039004a))) (q (q (w 0xec7b34061840e 0x82036c1fd0bf6 0xfc37f86670cd6 0x1de1da80d1021a) (w 0x19f433386f1007d 0xa6414180210cf2 0x108c17083b500ee 0x1de02680ff091e)) (q (w 0x81c0d380d1007d 0x10ac2638076813f 0xcec09183570162 0x6e402982e1120a) (w 0x123c211809f12da 0x1b44f289eb0072 0xe401281fd01be 0x33414c862a80db)))) (q (q (q (w 0x234c316807d01ce 0x1744038874f076a 0x259405086e10a46 0xe400f809712ce) (w 0x1c412e81ec80e3 0x9424782eb12d6 0x1b4370873b0072 0x18aa038c01f0e06)) (q (w 0x33437083b51416 0x7c14c80a1012e 0x1de050807d01ce 0x1dc4d284d70085) (w 0x27944b683b311ce 0x1b2c39d807113b2 0x1c0c012806d0dc2 0xb7a012c0390a46))) (q (q (w 0x92021c0a1013e 0x394c4d1406d92f6 0x123c027806d029e 0x1072036c0250072) (w 0x23c03686e100f2 0x25ba012c703004a 0x231a036c96d0076 0xa844f240718112)) (q (w 0x1c4022813080ef 0xf944e840458072 0x71a03cc01f139e 0x2c04102888516d6) (w 0xd84281408981c2 0x3cc1318089067e 0x343c2b7879f098e 0x9c40c884b099a))))) (q (q (q (q (w 0x148c2e7862f155a 0x2764473804d002e 0x158c01d80fb131a 0x94325873f008a) (w 0x123c03680790e06 0xdc44d240278072 0xe429181fd004e 0xdc44e74027804a)) (q (w 0x225a022c01f0a46 0x234c17d88b30016 0x2b7414481f91026 0x350c3b38f310036) (w 0x286c41082710be2 0x1e5c643874f1406 0x175442f885d10ce 0x143658523097a))) (q (q (w 0x29408d40058c02 0x231c05c8017140e 0x114300800512da 0x1b2c01280390a46) (w 0x2592002c473004e 0x2e00f89cf05d6 0x2b740fc81710431 0x350c3b38f310036)) (q (w 0x286c41082710be2 0x321c3a78a031402 0x217c42e88670f2e 0x148c3dc84bd0baa) (w 0x7c30086cb0dc2 0xc24662818e8037 0x39c03e820700d2 0x25b41d980a111ce)))) (q (q (q (w 0x1400586010036 0x1b2c01280390a46 0x2672002c097004e 0x2e00f89cf0f86) (w 0x175402c8c8d0e9d 0x297200dc64b0a46 0x6c4b689a5002e 0x14291800b0c02)) (q (w 0x160128039004e 0x58a005c5cf01e1 0x1432587030086 0x34401e401b804a) (w 0x81c14b8020804f 0xef42638e79004e 0x227440c82c90ade 0x5cc556842b0732))) (q (q (w 0x13400b80950016 0x53c04785231e2a 0x192c646899f12be 0x14027899d0b9e) (w 0x6c01c848f004a 0x20cc002400b803e 0x192c00586e10e7a 0xe2002c703004a)) (q (w 0x144b180050a22 0x25c0468108800b 0x40c5d7400b8142 0x5439a8451076a) (w 0x4c05f4015803e 0x35c00a84770a8e 0x5667089ce8027 0xbac00f807f117d)))))))) (q (q (q (q (q (q (w 0x1400a801f12ca 0x23f200ac01f139a 0x39a00dc4c7193e 0x1ba010c0a100c2) (w 0x71478240258ba2 0x11bc07f8e92804f 0x402680e9087e 0xe600f80930142)) (q (w 0x1d2009c7350025 0x10fc23b813b0156 0xac014802b019e 0xed4009896e807b) (w 0x4381803c8027 0xa421f403d800a 0x31a014c0010056 0x4ec089807501a6))) (q (q (w 0x231a014c7030052 0x1c0c031804381c6 0x4e0098004808b 0x35946a683250475) (w 0x286c00984e508a6 0x217450181891662 0x2ec4ad86bd10be 0xbac00a88f111a6)) (q (w 0xc401c404f81da 0x8ea037c1850063 0x524067832107be 0x5a40b38287048a) (w 0x2cc450d836708d2 0x21f443887d30f12 0x1df418f84e50dd6 0x25b404e8345134a)))) (q (q (q (w 0x66c4c689d9025e 0x1bc365800111ce 0x13c48280050ace 0xa600a8029008a) (w 0x104c5388d650959 0x1af4643885f0302 0x3ac101833b0026 0x2ec16f806511a6)) (q (w 0x259c4ad80a100be 0x542b380a300e6 0x4e002802702f2 0x164c5988db10b8d) (w 0xc7c1018ba710e2 0x269416f88e709ca 0x28404c805f00de 0xa42a5801312da))) (q (q (w 0x20400280150ace 0x52009c00519c2 0x18a009c0130ba2 0x1c0c4638027804e) (w 0x17c01e4029800a 0xc841ef8114807b 0xa1c1228149019e 0x286c1b3816902ce)) (q (w 0x21f443887d30f12 0x26943be84e5174e 0x25b404e831f068a 0x239c0cd812f131a) (w 0x142b3806f0002 0x33a01ec03d120a 0x1840a8829f0ef2 0xa401e854b0002))))) (q (q (q (q (w 0x1467080050026 0x4c67080808027 0x1c0c0134013800a 0xa600989b3000a) (w 0xa446282eb12d5 0x5b44f240298026 0x4f2009c0130052 0x4da014c1c50222)) (q (w 0x3447d980690726 0x2840a780df009a 0x1b44af403d80c2 0xfc4020404580ce) (w 0x353423b84c70232 0xed4050805d05de 0x10409680848083 0x259c50d8b310026))) (q (q (w 0x1a403e88e68083 0x13604b8309063e 0x10fc066815701f1 0x17404b803f010e) (w 0x1d41ec802a807f 0x1947d9814500aa 0x3e00784b4809f 0x44403d8cbf0135)) (q (w 0x1c0c005405588a2 0x34431480688017 0x37c0988735021a 0x11a02fc01f03fa) (w 0x221414388370fbe 0x19c47b8cd919ae 0xe6400b8013002a 0x1ec51a8451096a)))) (q (q (q (w 0xa944824047800a 0x17c18f8047134a 0xb8c51a8ebb00a2 0x123c1da841900f6) (w 0x2c05080050026 0x13c48240438086 0x7f422e8035064e 0x10c09782eb134a)) (q (w 0x338405080130016 0x1540074035800a 0xed422881350266 0x1b8400288b3003e) (w 0x3e009803500da 0x864096802518b5 0x21741a389fd1406 0x1af43a78c8710be))) (q (q (w 0x5436585930ba2 0x4c29b896712b6 0x9402088d28087 0x27f450182190042) (w 0x10c42f885d11e2 0xd412e86bd0b26 0x25b400f80150d96 0xd4009806d001e)) (q (w 0x14009848f06fe 0x3e0028ce1006a 0x5041e681f31205 0x25c03b80a10052) (w 0x144f280671346 0x2794051800f0026 0x56007896b001e 0x239451a82a51205)))))) (q (q (q (q (w 0x268c009841900f6 0x2e002800f0016 0x5400580d91189 0x2e007896b001e) (w 0x284381800300c5 0x8a001c005022e 0x9c0a640098012 0x3e00480050e06)) (q (w 0x2c59d83651029 0x4c19d80c28027 0x38b42488003117e 0x7c0028009001e) (w 0x142b3806e8007 0x1ac4da400985d6 0x2600182eb0012 0xbac0d58013139d))) (q (q (w 0xd8420a400f803e 0x20d444180a6802b 0xc7c075817b189e 0x7c005899d11be) (w 0xd941ad8b3a8047 0x5400940258016 0x8c009c0250016 0x1b142e6809d0096)) (q (w 0x3e381800f011e 0x2400780131359 0x25b2001c01f0006 0x25ba004c00302da) (w 0x8ea007c0030062 0x141c6a18f4b05e6 0x280c10c8b311436 0x1af442f885d1e9e)))) (q (w 0x256c365862f0b26 0x1804325819512ce 0x2ec007800b12ca 0x2584004801f0006) (w 0x38006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,135),(1,1040470),(2,1835135),(3,17114497145),(5,1040496),(8,886398317499549850997711290412),(9,69827377799233),(11,532513),(13,4624936606887200905518988174827580),(14,12752142511),(15,229),(16,14295490717),(20,123709353615513),(21,10537312390),(22,140204377276480),(25,1117015861346697302),(27,2089119),(28,16980304060),(29,139102516093015),(30,7896161314090133717076),(31,9298118377737450389638),(34,9150598438653937770560),(36,136353669955668),(38,74961259930791870303051837),(41,16980287647),(44,66527433515093),(45,2435051291319650533380),(46,14295646341),(50,190),(51,123703179010133),(52,134153036513428),(56,1116976278793805848),(57,10201538584),(58,12617810068),(62,14295474325),(63,153),(67,14295408774),(69,16643981336),(72,1144039658134380649),(75,2007253),(80,179),(81,10201538625),(91,15385147560759206051860),(94,16376103076),(99,12685000861),(100,4686036006804833099855),(104,16980091054),(109,140204578144404),(112,4685981957011764920358),(115,117109935161501),(135,16980287645),(142,15101280465),(149,14161313940),(152,16912449560),(157,1351813),(160,14765695129),(161,16376307865),(162,1417381),(172,1148550411231936648),(174,314474553079768619039928582175),(176,140198403932280),(181,2089125),(182,249),(183,17114521721),(187,945897415875457571913424764975),(190,1117009813630230633),(194,138546787582048),(198,1117010369560166486),(200,96718234826099057001472017),(209,1531271707766267929),(211,1368199),(254,8322211925),(289,111234310058350045987381293),(291,1122437),(300,2292174755704676234238833057022001),(316,436896998315253785),(322,111225344864161882050142253),(324,7646782895130054720405976321114141),(328,4270762865479570434237802202949266403081297969),(352,32039855025575894636969988),(376,1720444884026368059),(391,38091780373336809698458905916082491790810849591340),(440,69827109462110),(444,2089132),(448,106390084249001693230407705),(457,1556615),(471,38387564191840378764664863),(486,73751042726502088359551037),(492,1458311),(543,9798992004),(564,386601978054487695099226113023435073650719),(655,12986944727088862855199),(659,3911029531088892821543),(704,4686036006804833157180),(706,15938549880221713530900),(712,37782068079683264107937804),(835,1139497575264215070),(889,2040033),(954,227806659927586938473215590408),(958,9150287705672744869909),(964,3547421),(967,3547423),(988,1135032458544029763),(1001,3547457),(1034,4686036006804832895036),(1064,3481969),(1253,279807395833728110513388732462),(1278,3416421),(1280,3383639),(1281,3416445),(1293,3383679),(1299,15101255887),(1311,3468402264857574031380),(1335,17114218655),(1416,14093884491595019460639),(1423,3514709),(1432,3383655),(1437,4686036006804832895024),(1441,106390084249006641368277023),(1451,14020088508101866258492),(1524,1126034062429560979),(1549,38388006967749042185682992),(1562,1720444884832100446),(1623,140202833797330),(1651,8855464092651978825812),(1697,14020097521898996146236),(1707,277330608654923736974124138512),(1779,1868003),(1799,12544348966810663755801),(1934,1720444885033427006),(2009,12819202207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2720959 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xf4343853706e1 0x19c09880710076 0x123c35d800b000a 0x1402282eb0006) (w 0x234a004c6bb0006 0x28404b806900fa 0xf3400d8140801f 0x19c4ce80970052)) (q (w 0x28c00280090006 0x24009801f0142 0x5600f89650027 0xc244b38289001d) (w 0x1af442f8a031a86 0x2c00a85d50f72 0x7c00980090dc2 0x90c1788010801f))) (q (q (w 0x27f44cf862f0b26 0x217c5018d431662 0x1b2c432885102ee 0x217450d899d0c02) (w 0x3c67380090d7a 0x14033800b0c96 0x149a004c01f0006 0x52413689cb050a)) (q (w 0x21440c181870296 0x222c443839b0f1e 0x18bc58883af01c2 0x26344ec800b02fa) (w 0x43c4738017139e 0x48c4b683450a6e 0x241427d814100e2 0x6140fe89a500a6)))) (q (q (q (w 0xc00480050ace 0xcec40a400f803e 0x2414010803f0726 0xc005804d02ba) (w 0x3c3708009139e 0x244b6801f0142 0x306c148896c8023 0x276429b8581186a)) (q (w 0x32430086cb131a 0x273c2e7800f0006 0x4e00f800b0012 0x904441828b061d) (w 0x3c7440a8b3b12da 0x2414032833b1f66 0x276406485cf0026 0x273c005800f131a))) (q (q (w 0xc0048011134a 0x1bcc0024003803e 0x5bc46540038006 0x1603f80031176) (w 0x2621f80db17d1 0x2e04b814300e5 0x124003809100b1 0xc00f80050016)) (q (w 0x2841a9801c800b 0x25c0438008800f 0x1617580048013 0x17407383d90011) (w 0xe2004c0070142 0x14045400b81a2 0xc0b589ec801f 0xac06380748023))))) (q (q (q (q (w 0x52412c8d568027 0x59c29483e7016a 0xd9c5a1851f0702 0x16443e5881b0f12) (w 0x139418f80b70b0a 0x546578032802b 0x11bc19d801b8006 0x276400b843f00ca)) (q (w 0x1df401b8905131a 0x4c473800f025e 0x2c4f580010022 0x240248007031a) (w 0xc6f3800513da 0x644453401d803e 0x2b406087d313ca 0x289c129880102b2))) (q (q (w 0x383c08e802f0a92 0x11b40958033017a 0x6c00a869308b6 0x26344ec8017048e) (w 0x1243be8037120a 0x239c18f800f025e 0x27ac00080110026 0x379c004818d0016)) (q (w 0xcec1bc801d000e 0xc00289ed00ca 0x69c0094001803e 0x2841bc82df028a) (w 0xc00289ed000e 0x5645ab89e48017 0x2c7c28c805710f6 0x13940d18a3f0eea)))) (q (q (q (w 0x2c473877d063e 0x241413c81231386 0x7f44e7801702c2 0x124007812f08ba) (w 0x379c00289ed0012 0x2e00f80030002 0xb041cf808300b5 0x11a40a387750932)) (q (w 0x11744c689d90246 0x5a40b387f71402 0x13940d188010f12 0x4bc3be81fd11ce) (w 0x4453789048023 0xc7c00c80170142 0x4ec00988e703fa 0x124003800b001a))) (q (w 0x379c00289ed0012 0x7c001800f0002 0xc4b8800182da 0x1246f38008800b) (w 0xe001801f000a 0x1400184730059 0x16d0002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h58 h59 h64 h75 h81 h91 h96 h100 h108 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),Z1957,Z2764⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,(R u85 Z1169 85),Z2150,(R u57 Z2923 57)⟩,⟨⟨Z491,Z3976,Z491,Z491⟩,(R u85 Z1482 85),Z2370,Z3210⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,(R Z1734 u36 36),Z2476,Z3451⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u101 Z1996 101),Z2796⟩,⟨⟨(R Z323 u5 5),Z3910,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z2944 121)⟩,⟨⟨Z516,Z4013,Z516,Z516⟩,Z1518,Z2387,(R Z3262 u123 123)⟩,⟨⟨Z781,Z4119,Z781,Z781⟩,(R Z1787 u36 36),(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2046,Z2840⟩,⟨⟨Z402,Z3934,Z402,Z402⟩,Z1294,(R u101 Z2317 101),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R Z4035 u96 96),(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,Z1561,Z2409,(R Z3316 u96 96)⟩,⟨⟨Z807,Z4137,Z807,Z807⟩,(R (R u100 Z1869 100) u108 108),(R (R u51 Z2615 51) u59 59),Z3608⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3860,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1112 85),(R u57 Z2074 57),Z2888⟩,⟨⟨Z465,Z3955,Z465,Z465⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2346,Z3158⟩,⟨⟨Z678,(R Z4069 u96 96),Z678,Z678⟩,(R u28 Z1611 28),Z2430,Z3351⟩,⟨⟨Z901,Z4160,Z901,Z901⟩,(R u37 Z1906 37),Z2688,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,Z968,(R u37 Z1961 37),Z2768⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,Z1190,(R Z2166 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,Z1500,Z2374,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z753,Z4095,Z753,Z753⟩,(R u100 Z1751 100),(R Z2483 u108 108),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),Z2803⟩,⟨⟨(R Z349 u69 69),Z3918,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,Z2276,(R u121 Z2975 121)⟩,⟨⟨Z530,(R Z4020 u20 20),Z530,Z530⟩,Z1532,Z2391,Z3293⟩,⟨⟨Z786,Z4123,Z786,Z786⟩,(R Z1817 u115 115),Z2574,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u100 Z2050 100),(R Z2858 u115 115)⟩,⟨⟨Z406,Z3938,Z406,Z406⟩,(R u28 Z1302 28),Z2330,Z3105⟩,⟨⟨Z621,Z4040,Z621,Z621⟩,(R Z1574 u27 27),Z2414,Z3321⟩,⟨⟨Z814,Z4142,Z814,Z814⟩,(R u37 (R Z1888 u5 5) 37),(R (R u51 Z2619 51) u59 59),Z3614⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,(R u21 Z1133 21),(R u121 Z2096 121),Z2899⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,(R u28 Z1410 28),Z2353,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z697,(R Z4074 u96 96),Z697,Z697⟩,Z1659,Z2437,Z3412⟩,⟨⟨(R Z906 u20 20),Z4164,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u37 Z1910 37),(R u100 Z2692 100),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u37 Z1971 37),Z2777⟩,⟨⟨Z290,Z3897,Z290,Z290⟩,Z1197,Z2181,(R u121 Z2932 121)⟩,⟨⟨Z501,Z3990,Z501,Z501⟩,Z1507,Z2378,Z3241⟩,⟨⟨(R Z772 u75 75),Z4099,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1755,(R Z2487 u108 108),Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u51 Z2812 51)⟩,⟨⟨Z359,Z3923,Z359,Z359⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2291 37),(R u121 Z2979 121)⟩,⟨⟨Z566,(R Z4025 u20 20),Z566,Z566⟩,Z1544,Z2398,Z3301⟩,⟨⟨Z791,Z4128,Z791,Z791⟩,(R u100 Z1854 100),Z2589,Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u100 Z2054 100),Z2871⟩,⟨⟨(R u1 Z420 1),Z3944,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1336 u92 92),Z2336,(R u57 Z3117 57)⟩,⟨⟨Z647,Z4045,Z647,Z647⟩,(R u91 Z1596 91),Z2418,Z3327⟩,⟨⟨(R Z824 u96 96),Z4146,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u101 Z1892 101),(R u51 Z2649 51),Z3618⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3873,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z2903⟩,⟨⟨Z476,(R Z3966 u96 96),Z476,Z476⟩,(R u21 Z1449 21),Z2359,Z3199⟩,⟨⟨Z710,(R Z4078 u96 96),Z710,Z710⟩,(R u37 (R u1 Z1678 1) 37),(R Z2459 u64 64),Z3427⟩,⟨Z923,(R u101 Z1932 101),(R u37 (R u21 Z2716 21) 37),Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z1022,(R u101 Z1986 101),Z2792⟩,⟨⟨Z305,Z3904,Z305,Z305⟩,Z1215,(R (R Z2194 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨Z505,Z4001,Z505,Z505⟩,Z1513,Z2382,Z3253⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,Z1765,Z2547,Z3501⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,(R u85 Z1066 85),(R u100 Z2042 100),(R u51 Z2823 51)⟩,⟨⟨Z388,Z3929,Z388,Z388⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2310 101),Z2998⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R Z4030 u20 20),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R Z1550 u96 96),Z2402,(R Z3312 u96 96)⟩,⟨⟨Z796,Z4132,Z796,Z796⟩,(R (R u100 Z1865 100) u108 108),Z2593,Z3570⟩⟩,⟨⟨⟨Z146,Z3840,Z146,Z146⟩,(R u85 Z1108 85),Z2061,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3950,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1378 91),Z2342,(R u121 Z3137 121)⟩,⟨⟨(R Z665 u69 69),Z4049,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1603 u96 96),Z2425,Z3337⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1898 101),Z2684,Z3635⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3877,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),Z2908⟩,⟨⟨Z480,Z3971,Z480,Z480⟩,(R u21 Z1467 21),Z2366,Z3206⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),Z2469,Z3445⟩,⟨Z927,(R u101 Z1937 101),(R u101 (R u85 Z2742 85) 101),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,Z1958,Z2765⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,(R u85 Z1170 85),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z492,Z3977,Z492,Z492⟩,(R u85 Z1487 85),Z2371,Z3211⟩,⟨⟨Z747,Z4092,Z747,Z747⟩,(R Z1735 u36 36),Z2477,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u101 Z1997 101),Z2797⟩,⟨⟨Z331,Z3913,Z331,Z331⟩,(R Z1229 u96 96),(R (R (R Z2220 u75 75) u108 108) u123 123),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z519,Z4015,Z519,Z519⟩,Z1519,Z2388,(R Z3263 u123 123)⟩,⟨⟨Z783,Z4120,Z783,Z783⟩,(R u100 Z1796 100),(R Z2563 u58 58),Z3519⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1077 21),Z2047,Z2841⟩,⟨⟨Z403,Z3935,Z403,Z403⟩,Z1296,(R u101 Z2320 101),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4036,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1562,Z2411,Z3317⟩,⟨⟨Z808,Z4138,Z808,Z808⟩,(R (R u100 Z1870 100) u108 108),(R (R u51 Z2616 51) u59 59),Z3610⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,Z1129,(R u57 Z2076 57),Z2890⟩,⟨⟨Z466,Z3956,Z466,Z466⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2347,Z3166⟩,⟨⟨Z683,(R Z4070 u96 96),Z683,Z683⟩,(R u28 Z1612 28),Z2432,Z3380⟩,⟨⟨Z902,Z4161,Z902,Z902⟩,(R u37 Z1907 37),(R u100 Z2689 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z970 91),(R u37 Z1962 37),Z2770⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,Z1191,(R Z2167 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z498,(R Z3981 u20 20),Z498,Z498⟩,Z1501,Z2375,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,(R u100 Z1752 100),(R Z2484 u108 108),Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),Z2011,Z2804⟩,⟨⟨(R Z350 u69 69),Z3919,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z2976 121)⟩,⟨⟨(R Z533 u27 27),(R Z4021 u20 20),(R Z533 u27 27),(R Z533 u27 27)⟩,Z1533,Z2392,Z3295⟩,⟨⟨Z787,Z4124,Z787,Z787⟩,(R u100 Z1847 100),Z2580,Z3550⟩⟩,⟨⟨⟨Z113,Z3826,Z113,Z113⟩,(R u21 Z1082 21),Z2051,Z2859⟩,⟨⟨(R u1 Z408 1),Z3939,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),Z2332,(R u57 Z3106 57)⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,(R u91 Z1591 91),Z2415,Z3322⟩,⟨⟨Z816,Z4143,Z816,Z816⟩,(R u101 Z1889 101),(R (R u51 Z2620 51) u59 59),Z3615⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,(R u21 Z1140 21),(R u121 Z2100 121),Z2900⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R u28 Z1413 28),Z2354,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z698,(R Z4075 u96 96),Z698,Z698⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u44 44) u64 64),Z3418⟩,⟨⟨Z920,Z4165,Z920,Z920⟩,(R u37 Z1911 37),(R u100 Z2693 100),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u37 Z1972 37),Z2778⟩,⟨⟨Z291,(R Z3900 u20 20),Z291,Z291⟩,Z1202,Z2188,(R u121 Z2933 121)⟩,⟨⟨Z502,Z3995,Z502,Z502⟩,Z1510,Z2379,Z3245⟩,⟨⟨(R Z773 u75 75),Z4100,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1756,(R u57 (R u51 Z2490 51) 57),Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z2031,(R u51 Z2813 51)⟩,⟨⟨Z366,(R Z3925 u96 96),Z366,Z366⟩,(R u121 Z1268 121),Z2299,(R u121 Z2980 121)⟩,⟨⟨(R u28 Z568 28),(R Z4026 u20 20),(R u28 Z568 28),(R u28 Z568 28)⟩,Z1545,Z2399,Z3302⟩,⟨⟨Z792,Z4129,Z792,Z792⟩,(R u100 Z1857 100),Z2590,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u100 Z2055 100),Z2872⟩,⟨⟨Z429,(R Z3946 u96 96),Z429,Z429⟩,(R Z1337 u92 92),Z2339,(R u57 Z3118 57)⟩,⟨⟨Z648,Z4046,Z648,Z648⟩,(R u91 Z1597 91),Z2420,Z3328⟩,⟨⟨(R Z826 u96 96),Z4147,(R Z826 u96 96),(R Z826 u96 96)⟩,(R u101 Z1894 101),(R u51 Z2652 51),Z3619⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3874,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1145 21),Z2117,Z2905⟩,⟨⟨Z477,Z3967,Z477,Z477⟩,(R u21 Z1452 21),Z2361,Z3200⟩,⟨⟨Z719,Z4081,Z719,Z719⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64),Z3430⟩,⟨Z924,(R u101 Z1933 101),(R u37 (R u21 Z2719 21) 37),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,(R u101 Z1987 101),Z2793⟩,⟨⟨Z308,Z3905,Z308,Z308⟩,Z1218,(R (R Z2195 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨Z506,Z4006,Z506,Z506⟩,Z1514,Z2383,(R Z3258 u123 123)⟩,⟨⟨Z778,Z4115,Z778,Z778⟩,(R u51 Z1782 51),Z2551,Z3503⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,(R u85 Z1068 85),(R u100 Z2043 100),(R u51 Z2824 51)⟩,⟨⟨Z399,Z3930,Z399,Z399⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3052⟩,⟨⟨(R (R Z613 u75 75) u108 108),(R Z4031 u20 20),(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1553,Z2404,(R Z3313 u96 96)⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,(R (R u100 Z1866 100) u108 108),(R u51 Z2600 51),Z3587⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3854,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1109 85),Z2064,(R Z2884 u64 64)⟩,⟨⟨(R Z455 u75 75),Z3951,(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2343,(R u121 Z3138 121)⟩,⟨⟨(R Z668 u69 69),(R Z4065 u96 96),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u28 Z1607 28),Z2426,Z3339⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 Z1901 101),(R u100 Z2685 100),Z3639⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3878,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z2909⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1470,Z2367,Z3207⟩,⟨⟨Z730,Z4085,Z730,Z730⟩,Z1712,Z2470,Z3446⟩,⟨Z929,(R u101 Z1938 101),(R u101 (R u85 Z2745 85) 101),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z957 u20 20) u27 27),(R u37 Z1959 37),Z2766⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,(R u85 Z1171 85),(R Z2164 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,(R u85 Z1488 85),Z2372,Z3226⟩,⟨⟨Z748,Z4093,Z748,Z748⟩,(R u100 Z1749 100),Z2481,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u101 Z1998 101),Z2799⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R Z1230 u96 96),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z2973 121)⟩,⟨⟨Z521,(R Z4017 u20 20),Z521,Z521⟩,Z1520,Z2389,Z3291⟩,⟨⟨Z784,Z4121,Z784,Z784⟩,(R u100 Z1798 100),(R Z2565 u58 58),Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),(R u100 Z2048 100),Z2842⟩,⟨⟨Z404,Z3936,Z404,Z404⟩,(R u28 Z1299 28),Z2325,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1563,Z2412,Z3318⟩,⟨⟨Z810,Z4139,Z810,Z810⟩,(R u37 Z1879 37),(R u51 Z2617 51),Z3611⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3862,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z2891⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,(R u28 Z1406 28),Z2348,Z3178⟩,⟨⟨Z684,(R Z4071 u96 96),Z684,Z684⟩,(R u28 Z1617 28),Z2434,Z3385⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,(R u37 Z1908 37),(R u100 Z2690 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u37 Z1969 37),Z2771⟩,⟨⟨Z288,Z3895,Z288,Z288⟩,Z1192,(R Z2169 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,Z1503,Z2376,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z766,Z4097,Z766,Z766⟩,(R u100 Z1753 100),Z2485,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1052 21),Z2019,Z2806⟩,⟨⟨(R Z352 u69 69),Z3920,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1254 57),(R u37 Z2287 37),(R u121 Z2977 121)⟩,⟨⟨(R Z536 u27 27),(R Z4023 u20 20),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1536,Z2394,Z3296⟩,⟨⟨Z789,Z4125,Z789,Z789⟩,(R u100 Z1848 100),Z2586,Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2052,Z2862⟩,⟨⟨(R u1 Z411 1),Z3940,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1331,Z2333,(R u57 Z3111 57)⟩,⟨⟨(R Z643 u5 5),Z4042,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1592 91),Z2416,Z3323⟩,⟨⟨Z818,Z4144,Z818,Z818⟩,(R u101 Z1890 101),Z2647,Z3616⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3868,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1141 21),(R u121 Z2102 121),Z2901⟩,⟨⟨Z474,(R Z3963 u20 20),Z474,Z474⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2356,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z708,(R Z4076 u96 96),Z708,Z708⟩,(R u37 (R u1 Z1672 1) 37),(R Z2457 u44 44),Z3424⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,(R u37 Z1913 37),Z2700,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u37 Z1974 37),Z2790⟩,⟨⟨(R Z296 u69 69),Z3901,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1205 u20 20),(R (R Z2191 u44 44) u59 59),(R u121 Z2934 121)⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,Z1511,Z2380,Z3246⟩,⟨⟨(R Z775 u75 75),Z4101,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1758,(R (R Z2537 u81 81) u115 115),Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R Z2033 u36 36),Z2814⟩,⟨⟨Z369,Z3926,Z369,Z369⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R u121 Z2981 121)⟩,⟨⟨(R Z587 u44 44),(R Z4028 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1546,Z2400,Z3304⟩,⟨⟨Z793,Z4130,Z793,Z793⟩,(R u100 Z1860 100),Z2591,Z3566⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3833,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1106 85),(R u100 Z2056 100),Z2875⟩,⟨⟨(R u65 Z437 65),Z3947,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1338 u92 92),Z2340,Z3129⟩,⟨⟨Z650,Z4047,Z650,Z650⟩,(R u91 Z1598 91),Z2421,Z3331⟩,⟨⟨(R Z827 u96 96),Z4154,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u101 Z1895 101),Z2658,Z3620⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u85 Z1156 85),Z2135,Z2906⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,(R u21 Z1458 21),Z2362,Z3204⟩,⟨⟨Z720,Z4082,Z720,Z720⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64),Z3433⟩,⟨Z925,(R u101 Z1934 101),(R u37 (R u21 Z2720 21) 37),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u101 Z1988 101),Z2794⟩,⟨⟨Z309,Z3907,Z309,Z309⟩,Z1220,Z2207,(R u121 Z2942 121)⟩,⟨⟨Z507,Z4009,Z507,Z507⟩,Z1515,Z2385,(R Z3259 u123 123)⟩,⟨⟨Z779,Z4116,Z779,Z779⟩,Z1783,Z2553,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1073 85),(R u100 Z2044 100),Z2826⟩,⟨⟨Z400,Z3931,Z400,Z400⟩,Z1288,(R u101 Z2313 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z4032 u20 20),(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,Z1556,Z2406,(R Z3314 u96 96)⟩,⟨⟨Z804,Z4135,Z804,Z804⟩,(R u100 Z1867 100),(R u51 Z2601 51),Z3596⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,(R u85 Z1110 85),(R u57 Z2067 57),(R Z2885 u64 64)⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2344,(R u121 Z3143 121)⟩,⟨⟨(R Z669 u69 69),(R Z4066 u96 96),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1608,Z2427,Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2686,Z3641⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,(R u85 Z1167 85),(R Z2142 u58 58),Z2910⟩,⟨⟨Z488,Z3973,Z488,Z488⟩,(R u85 Z1475 85),Z2368,Z3208⟩,⟨⟨Z737,Z4086,Z737,Z737⟩,Z1729,Z2471,Z3447⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z967 91),(R u37 Z1960 37),Z2767⟩,⟨⟨(R Z270 u5 5),Z3884,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R Z2165 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1496,Z2373,Z3231⟩,⟨⟨Z749,Z4094,Z749,Z749⟩,(R u100 Z1750 100),(R Z2482 u108 108),Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u101 Z1999 101),Z2802⟩,⟨⟨Z344,Z3915,Z344,Z344⟩,(R Z1232 u96 96),(R (R Z2222 u75 75) u123 123),(R u121 Z2974 121)⟩,⟨⟨Z525,(R (R Z4019 u20 20) u96 96),Z525,Z525⟩,Z1521,Z2390,Z3292⟩,⟨⟨Z785,Z4122,Z785,Z785⟩,(R u100 Z1800 100),Z2571,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u100 Z2049 100),(R Z2855 u115 115)⟩,⟨⟨Z405,Z3937,Z405,Z405⟩,(R u28 Z1300 28),Z2329,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,Z1569,Z2413,Z3319⟩,⟨⟨Z812,Z4140,Z812,Z812⟩,(R u37 Z1882 37),(R (R u51 Z2618 51) u59 59),Z3613⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3863,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1131 21),(R u121 Z2093 121),Z2896⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,(R u28 Z1407 28),Z2349,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z694,(R Z4073 u96 96),Z694,Z694⟩,(R Z1630 u64 64),Z2435,Z3410⟩,⟨⟨(R Z904 u20 20),Z4163,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u37 Z1909 37),Z2691,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z985 u81 81) u115 115),(R u37 Z1970 37),Z2776⟩,⟨⟨Z289,Z3896,Z289,Z289⟩,Z1196,Z2170,(R u121 Z2931 121)⟩,⟨⟨Z500,(R Z3987 u96 96),Z500,Z500⟩,Z1504,Z2377,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z770,Z4098,Z770,Z770⟩,(R u100 Z1754 100),(R Z2486 u108 108),Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1057 21),Z2021,(R u51 Z2811 51)⟩,⟨⟨Z353,(R Z3922 u20 20),Z353,Z353⟩,(R Z1256 u27 27),(R u37 Z2290 37),(R u121 Z2978 121)⟩,⟨⟨Z565,(R Z4024 u20 20),Z565,Z565⟩,Z1543,Z2395,Z3298⟩,⟨⟨Z790,Z4127,Z790,Z790⟩,(R u100 Z1851 100),Z2588,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2053,Z2869⟩,⟨⟨(R u1 Z414 1),(R Z3943 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1335 u92 92),Z2335,(R u57 Z3112 57)⟩,⟨⟨Z645,Z4044,Z645,Z645⟩,Z1595,Z2417,Z3325⟩,⟨⟨Z821,Z4145,Z821,Z821⟩,(R u101 Z1891 101),(R u51 Z2648 51),Z3617⟩⟩,⟨⟨⟨Z181,Z3871,Z181,Z181⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z2902⟩,⟨⟨Z475,Z3964,Z475,Z475⟩,Z1447,Z2358,Z3187⟩,⟨⟨Z709,(R Z4077 u96 96),Z709,Z709⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u44 44) u64 64),Z3425⟩,⟨⟨Z922,Z4167,Z922,Z922⟩,(R u37 Z1915 37),(R u37 (R u21 Z2710 21) 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3756,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1021,(R u101 Z1985 101),Z2791⟩,⟨⟨(R Z298 u69 69),(R Z3903 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R (R Z2193 u44 44) u59 59),(R u121 Z2939 121)⟩,⟨⟨Z504,Z3999,Z504,Z504⟩,Z1512,Z2381,Z3247⟩,⟨⟨(R Z776 u75 75),Z4102,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1763,Z2541,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R Z2034 u36 36),Z2815⟩,⟨⟨Z387,Z3927,Z387,Z387⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2307 101),(R u121 Z2982 121)⟩,⟨⟨Z602,(R Z4029 u20 20),Z602,Z602⟩,(R Z1547 u96 96),Z2401,Z3307⟩,⟨⟨Z794,Z4131,Z794,Z794⟩,(R u100 Z1863 100),Z2592,Z3569⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,(R u85 Z1107 85),Z2057,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3948,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1340 u92 92),Z2341,(R u121 Z3132 121)⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,Z1599,Z2424,Z3333⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4155,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1896 101),(R (R Z2673 u20 20) u36 36),Z3632⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3876,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),Z2907⟩,⟨⟨Z479,Z3970,Z479,Z479⟩,(R u21 Z1462 21),Z2365,Z3205⟩,⟨⟨Z723,Z4083,Z723,Z723⟩,(R u101 (R u65 Z1703 65) 101),Z2465,Z3439⟩,⟨Z926,(R u101 Z1936 101),(R u101 (R u85 Z2736 85) 101),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u92 92),(R u101 Z1995 101),Z2795⟩,⟨⟨Z318,Z3909,Z318,Z318⟩,Z1221,(R (R Z2217 u108 108) u123 123),(R u121 Z2943 121)⟩,⟨⟨Z510,Z4011,Z510,Z510⟩,Z1516,Z2386,(R Z3260 u123 123)⟩,⟨⟨Z780,Z4118,Z780,Z780⟩,(R u51 Z1785 51),Z2560,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2045,Z2830⟩,⟨⟨Z401,Z3932,Z401,Z401⟩,(R u28 Z1290 28),(R u101 Z2316 101),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R Z4033 u20 20),(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,Z1557,Z2408,(R Z3315 u96 96)⟩,⟨⟨Z805,Z4136,Z805,Z805⟩,(R (R u100 Z1868 100) u108 108),(R u51 Z2606 51),Z3598⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,(R u85 Z1111 85),(R u57 Z2070 57),Z2886⟩,⟨⟨Z463,Z3953,Z463,Z463⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2345,(R u121 Z3144 121)⟩,⟨⟨Z671,(R Z4068 u96 96),Z671,Z671⟩,Z1609,Z2428,Z3349⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,Z1905,(R u100 Z2687 100),Z3642⟩⟩,⟨⟨⟨Z258,Z3880,Z258,Z258⟩,(R u85 Z1168 85),(R (R Z2143 u44 44) u58 58),Z2911⟩,⟨⟨Z489,Z3975,Z489,Z489⟩,(R u85 Z1481 85),Z2369,Z3209⟩,⟨⟨Z740,Z4087,Z740,Z740⟩,Z1732,Z2475,Z3449⟩,⟨(R Z932 u81 81),(R u101 Z1941 101),Z2753,Z3713⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

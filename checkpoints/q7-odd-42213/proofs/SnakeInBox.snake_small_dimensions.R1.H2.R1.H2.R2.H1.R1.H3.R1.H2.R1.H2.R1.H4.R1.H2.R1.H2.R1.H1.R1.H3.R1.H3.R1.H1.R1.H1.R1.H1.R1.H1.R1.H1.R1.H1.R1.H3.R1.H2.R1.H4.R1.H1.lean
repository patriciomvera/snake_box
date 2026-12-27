import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772074038) (lf 57349) (lf 57349)) (lf 16040583343) (lf 1531274456545771588) (lf 3211553)) (node (lf 1269907) (lf 1405189058262892584) (lf 6376087583) (lf 3162443)) (node (lf 10551960982613844549646) (lf 55531042021381) (lf 128108608659625) (lf 3506553)) (node (lf 89462576903014139050622984) (lf 5436448837) (lf 16712114405) (lf 126454441230366))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 1466419) (lf 188022797295698) (lf 3162411)) (node (lf 99516339626131) (lf 4094009373) (lf 1585320401457348688) (lf 3473751)) (node (lf 1351717) (lf 56630687948871) (lf 1958123) (lf 3506559)) (node (lf 1044928033423917192) (lf 1695823) (lf 25233924152) (lf 14228414548))) (node (node (node (lf 40133315338245) (lf 15772319828) (lf 40133315338245) (lf 40133315338245)) (lf 29140480991253) (lf 1810525) (lf 3359031)) (node (lf 1761463) (lf 11732412989545260630046) (lf 1876069) (lf 3162467)) (node (lf 1368103) (lf 44535120453701) (lf 909391) (lf 126453501706256)) (node (lf 1925307) (lf 14966972559) (lf 7449862207) (lf 11274838056))) (node (node (node (lf 1171471) (lf 136354743648356) (lf 1171471) (lf 1171471)) (lf 1098981675319459988) (lf 121510733455517) (lf 3350935)) (node (lf 33537051025429) (lf 565315) (lf 1892455) (lf 3285391)) (node (lf 127005875314855) (lf 1044949476249747592) (lf 679987) (lf 126454307012636)) (node (lf 15906349229) (lf 123709085556937) (lf 3350935) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719401) (lf 1531274456545656852) (lf 3260709)) (node (lf 29139004465171) (lf 12819341499) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 53328528793617) (lf 117111747322053) (lf 136904835899593) (lf 3375485)) (node (lf 10920724719606218145800) (lf 7315497029) (lf 16443547829) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 117661166649416) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 14967038151) (lf 3326251)) (node (lf 14295474325) (lf 103916399665309) (lf 1585320401457250336) (lf 3440987)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 893029) (lf 9663963152)) (node (lf 483375) (lf 6375989319) (lf 1153058410315284712) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 126458199326806) (lf 9731907719) (lf 9731907719)) (lf 11363464596172608782372) (lf 6241869853) (lf 3506487)) (node (lf 963870386419810438) (lf 12819292319) (lf 1603340847750594628) (lf 3375461)) (node (lf 30239321546759) (lf 1477224663142154308) (lf 131407143362735) (lf 10469269532)) (node (lf 7315267629) (lf 6510223439) (lf 210014103650366) (lf 117659019165736))) (node (node (node (lf 26940249612297) (lf 16643981419) (lf 26940249612297) (lf 26940249612297)) (lf 1396149973103861810) (lf 121510330736797) (lf 3260741)) (node (lf 51131384602653) (lf 1614019) (lf 1612345298024710182) (lf 3457393)) (node (lf 6715398561535624495238) (lf 876635) (lf 2007267) (lf 10603487262)) (node (lf 4228259887) (lf 1728595) (lf 3547567) (lf 12080472116)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 3288670225) (lf 1098999269653364932) (lf 3227943)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 123710025162911) (lf 3391829)) (node (lf 303139) (lf 954875284611965122) (lf 1049465172316979368) (lf 3473789)) (node (lf 97318121824393) (lf 15906513101) (lf 16712130743) (lf 12214255651))) (node (node (node (lf 1171591) (lf 13422649416) (lf 1171591) (lf 1171591)) (lf 12282405043) (lf 6241869907) (lf 3309875)) (node (lf 1302675) (lf 103915996946589) (lf 123709958095056) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 7315497005) (lf 100065222246416)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 140754200461544) (lf 15436374118))) (node (node (node (lf 13490069641) (lf 125359358771296) (lf 13490069641) (lf 13490069641)) (lf 11363464596172608667668) (lf 6510321741) (lf 3326265)) (node (lf 10404224882845128286226) (lf 17248542909) (lf 125909316706469) (lf 3506533)) (node (lf 56628003266567) (lf 1477224663142137864) (lf 7449747505) (lf 100066027552796)) (node (lf 11879686309) (lf 6510223433) (lf 3162371) (lf 11275165736))) (node (node (lf 936828446616682632) (lf 12819292327) (lf 53332690034775) (lf 3293511)) (node (lf 846763051944411276) (lf 1613893) (lf 9076870068535266394310) (lf 3391859)) (node (lf 26940786663461) (lf 1794253) (lf 2023651) (lf 100066161770526)) (node (lf 7449600047) (lf 6107619411) (lf 3178773) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 11879686313) (lf 9003002017000365523092) (lf 3408169)) (node (lf 10182981046450943836164) (lf 4094124061) (lf 1843297) (lf 3539285)) (node (lf 1351843) (lf 47834058006599) (lf 893035) (lf 3383707)) (node (lf 128104447385737) (lf 13758931085) (lf 2039929) (lf 1597603))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 14967087323) (lf 3424565)) (node (lf 1499295) (lf 4228341791) (lf 1859683) (lf 3473761)) (node (lf 125906229502117) (lf 7896134315035445444742) (lf 1957999) (lf 116557896908816)) (node (lf 1433763) (lf 14966972615) (lf 25502253116) (lf 16643981347))) (node (node (node (lf 1155085) (lf 136354475212896) (lf 1155085) (lf 1155085)) (lf 846776247694688404) (lf 6241755165) (lf 3244349)) (node (lf 981871590655615122) (lf 17181425852) (lf 8707908163813707907236) (lf 3424615)) (node (lf 100617059377319) (lf 128107132035209) (lf 202317522141232) (lf 116558702215196)) (node (lf 12684992677) (lf 101553310987325458780586000) (lf 3252619) (lf 12080144436))) (node (node (lf 1812111379) (lf 31339772813353) (lf 53332690001951) (lf 3424585)) (node (lf 990895282651824268) (lf 55531042054213) (lf 9076870068535266164902) (lf 3408249)) (node (lf 26940786663433) (lf 1794243) (lf 1859795) (lf 116558836432926)) (node (lf 12819226791) (lf 14295916691) (lf 3293467) (lf 123157516910646))))) (node (node (node (node (node (lf 286725) (lf 136351656640566) (lf 286725) (lf 286725)) (lf 8781505959783715618958) (lf 1531274456545771540) (lf 3293473)) (node (lf 1466515) (lf 4228358203) (lf 6376054863) (lf 3195211)) (node (lf 10551960982613777399822) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3539321)) (node (lf 10920724719606218145828) (lf 6241787981) (lf 16712114389) (lf 10604077086))) (node (node (node (lf 78582687194285503361908741) (lf 16643981379) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3691421747) (lf 188022327492678) (lf 3195179)) (node (lf 117108525670547) (lf 11658617006051033448476) (lf 12986944728738600452128) (lf 3490135)) (node (lf 29140078370853) (lf 56630687883271) (lf 1925347) (lf 3539327)) (node (lf 1044931881915957384) (lf 5436465223) (lf 25233924152) (lf 14362001443))) (node (node (node (lf 40134925950981) (lf 136353669906516) (lf 40134925950981) (lf 40134925950981)) (lf 33538930286629) (lf 53332555817045) (lf 3408183)) (node (lf 14429708435) (lf 12819325111) (lf 59930162520133) (lf 3228003)) (node (lf 30239724216359) (lf 40136939708425) (lf 909359) (lf 15771762704)) (node (lf 1053944579064430754) (lf 1712209) (lf 25636487262) (lf 13087604776))) (node (node (node (lf 96217938927759) (lf 15435915366) (lf 96217938927759) (lf 96217938927759)) (lf 1499191) (lf 123709890928845) (lf 3547567)) (node (lf 51129237069845) (lf 581699) (lf 56631493189671) (lf 3375473)) (node (lf 127004935774343) (lf 1044949476249731208) (lf 203416228479026) (lf 10469859356)) (node (lf 15906218125) (lf 123709085556881) (lf 3391749) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 26941055115281) (lf 121510330785941) (lf 3309861)) (node (lf 46731190509587) (lf 16845873339) (lf 123710025195735) (lf 3359055)) (node (lf 53328528777233) (lf 125907840344261) (lf 136904835899561) (lf 3391869)) (node (lf 10920724719606218129416) (lf 7315628109) (lf 16443416757) (lf 11275624488))) (node (node (node (lf 1122439) (lf 123158724870216) (lf 1122439) (lf 1122439)) (lf 3691405331) (lf 1108007568553951430) (lf 3178801)) (node (lf 14295670933) (lf 12685058221) (lf 1585320401323032608) (lf 3178845)) (node (lf 55528088969221) (lf 118211393167559) (lf 7315693645) (lf 10939924496)) (node (lf 876591) (lf 7449731143) (lf 140754200477940) (lf 15301640227))) (node (node (node (lf 11342520455) (lf 14362173526) (lf 11342520455) (lf 11342520455)) (lf 11363464596172608782356) (lf 53332555767885) (lf 3522871)) (node (lf 1220745) (lf 12819226783) (lf 1603340847750594596) (lf 3391845)) (node (lf 56628540153895) (lf 12101424440460528091144) (lf 131407344681134) (lf 10940022812)) (node (lf 4094009381) (lf 53331750395977) (lf 210014103650366) (lf 123156577386536))) (node (node (node (lf 82209907429036952849055752) (lf 16644923512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396146674501828646) (lf 1008927827197264028) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 1612349146650951718) (lf 3482023)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 2007251) (lf 10940039198)) (node (lf 7449485359) (lf 5839167571) (lf 3383707) (lf 15772057652)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 11215841098488869093392) (lf 990909030104334484) (lf 3309863)) (node (lf 46732801187861) (lf 1548349) (lf 123710025097375) (lf 3424597)) (node (lf 319523) (lf 1026932878649893058) (lf 1117020816129196200) (lf 3506557)) (node (lf 128104984289447) (lf 14027432077) (lf 16577781975) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 15772221512) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 6241869851) (lf 3326259)) (node (lf 1499283) (lf 851282596235411612) (lf 140752589668572) (lf 3375457)) (node (lf 99517413531813) (lf 127007083520135) (lf 7315693645) (lf 9664225296)) (node (lf 1417379) (lf 14027448519) (lf 138004414546106) (lf 1925155))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 103915996995733) (lf 6510321693) (lf 3391803)) (node (lf 87421711769747) (lf 17248542897) (lf 128108474179749) (lf 3539301)) (node (lf 56628540137479) (lf 128107132035271) (lf 202317522370640) (lf 10469531676)) (node (lf 12685025453) (lf 53331750363153) (lf 3187075) (lf 15771959336))) (node (node (lf 936845489248256140) (lf 16577454263) (lf 6510338139) (lf 3342663)) (node (lf 990878240020267148) (lf 46734412161093) (lf 9076870068535266394278) (lf 3506547)) (node (lf 31338833174565) (lf 1925325) (lf 2023635) (lf 10603749406)) (node (lf 11879702695) (lf 5839151123) (lf 3227925) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 11879686289) (lf 1098999269653250196) (lf 3424553)) (node (lf 10537312403) (lf 33538661785629) (lf 53332690051153) (lf 3359063)) (node (lf 1368227) (lf 56630151028807) (lf 909419) (lf 3408255)) (node (lf 128104984289417) (lf 15906611405) (lf 3080313) (lf 13422362659))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 16846135515) (lf 3473717)) (node (lf 1761439) (lf 4228309039) (lf 6913040483) (lf 3490145)) (node (lf 810742502202319010) (lf 8486430125394151096454) (lf 909415) (lf 117657408552976)) (node (lf 1532079) (lf 16040714439) (lf 25502122044) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 126459138850916) (lf 112710479126669) (lf 112710479126669)) (lf 1098981675319574692) (lf 105180088500219139439820828) (lf 3326269)) (node (lf 981886983952621714) (lf 17181425840) (lf 9003056068993060733092) (lf 3457383)) (node (lf 96218610196615) (lf 1044949476249747652) (lf 202317387923504) (lf 117658213859356)) (node (lf 11611185293) (lf 123709085573321) (lf 3260675) (lf 13087703092))) (node (node (lf 3422724115) (lf 66524279136309) (lf 6510338127) (lf 3457353)) (node (lf 1302559) (lf 46734143692805) (lf 9076870067985174806694) (lf 3424633)) (node (lf 31339370061861) (lf 1925339) (lf 1859763) (lf 117658348077086)) (node (lf 11745419407) (lf 1744981) (lf 3522845) (lf 125356540198966))))) (node (node (node (node (node (lf 155655) (lf 13422362691) (lf 155655) (lf 155655)) (lf 1450033) (lf 1531270608053633044) (lf 3178789)) (node (lf 1728659) (lf 4094124083) (lf 6376054815) (lf 3244363)) (node (lf 999903581552459918) (lf 97926681079912863791333380) (lf 136904835915945) (lf 3187075)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 16712114357) (lf 15771877406))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 188022797295686) (lf 3244331)) (node (lf 117110136283283) (lf 12685107381) (lf 1585320401457348640) (lf 3539287)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 2056427) (lf 85771570872336)) (node (lf 1044931881915941000) (lf 6376005711) (lf 141303956300009) (lf 14362632278))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 33538930286613) (lf 6510321755) (lf 3424567)) (node (lf 14429708423) (lf 12819325087) (lf 55531981545509) (lf 3309923)) (node (lf 25841275035655) (lf 44535120453641) (lf 7449927759) (lf 136349106503696)) (node (lf 3288703013) (lf 53331750412361) (lf 25636487230) (lf 109962437656616))) (node (node (node (lf 113811198713999) (lf 15772467302) (lf 113811198713999) (lf 113811198713999)) (lf 34638441930791) (lf 123709890928797) (lf 3178821)) (node (lf 33537319477269) (lf 680003) (lf 1612349146651181126) (lf 3408241)) (node (lf 127005875364007) (lf 745549) (lf 2023669) (lf 15771861020)) (node (lf 1433647) (lf 123709085524113) (lf 3416479) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 3288703017) (lf 117112149942421) (lf 3326245)) (node (lf 46732801122323) (lf 12819325083) (lf 123710025195679) (lf 3211601)) (node (lf 1297054836638056464) (lf 125908377215173) (lf 128108474212521) (lf 3416479)) (node (lf 97318121824421) (lf 14027432133) (lf 16712130791) (lf 12080021539))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 3959840787) (lf 1794139) (lf 3211569)) (node (lf 117110136348821) (lf 12685058205) (lf 141302345490653) (lf 3342685)) (node (lf 55528894341157) (lf 127007486189767) (lf 893005) (lf 92368640737296)) (node (lf 876603) (lf 7449862223) (lf 136905708437736) (lf 15302156388))) (node (node (node (lf 13490004103) (lf 15772336214) (lf 13490004103) (lf 13490004103)) (lf 11363446580124630417428) (lf 6510321749) (lf 3227961)) (node (lf 1212552) (lf 860289795624386718) (lf 1603336999258325028) (lf 3424613)) (node (lf 56627600613383) (lf 1477220814650114056) (lf 7449976913) (lf 92369446043676)) (node (lf 7315234853) (lf 5436448841) (lf 17249018081) (lf 125355600674856))) (node (node (lf 114910844559497) (lf 1396149973103861798) (lf 995415378645057692) (lf 3162439)) (node (lf 121506572181645) (lf 1728707) (lf 128108608413863) (lf 3539313)) (node (lf 8486322024707295297670) (lf 1695949) (lf 2007219) (lf 92369580261406)) (node (lf 4228243495) (lf 6107603027) (lf 3178761) (lf 136351522422836)))) (node (node (node (node (lf 106663500726406) (lf 15301640259) (lf 106663500726406) (lf 106663500726406)) (lf 11879702697) (lf 1098999269653364884) (lf 3326247)) (node (lf 46732801122309) (lf 33539064504349) (lf 1008928926708908190) (lf 3473749)) (node (lf 417827) (lf 1026937276964839618) (lf 1117020815994978472) (lf 3539325)) (node (lf 97318121808009) (lf 14832738501) (lf 16577781943) (lf 1597475))) (node (node (node (lf 1368199) (lf 136352864600136) (lf 1368199) (lf 1368199)) (lf 12148170899) (lf 6376087635) (lf 3375413)) (node (lf 1761427) (lf 1564735) (lf 140752589668560) (lf 3408225)) (node (lf 125905692598437) (lf 127008023109831) (lf 7315693613) (lf 13087408144)) (node (lf 1532077) (lf 14966989007) (lf 7315628093) (lf 1335403))) (node (node (node (lf 13490266249) (lf 15033262176) (lf 13490266249) (lf 13490266249)) (lf 134702859460773) (lf 6241820749) (lf 3522875)) (node (lf 102815008792731) (lf 17248526513) (lf 9003074085041039229124) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 114912455598217) (lf 202317522370608) (lf 13087506460)) (node (lf 11879686285) (lf 5436416017) (lf 3195139) (lf 136350717116456))) (node (node (lf 936845489248256136) (lf 16577388711) (lf 53332690001999) (lf 3375433)) (node (lf 990895282651873428) (lf 55530505183301) (lf 8781695141208057757862) (lf 3252619)) (node (lf 22542605918217) (lf 1695939) (lf 2023603) (lf 13087522846)) (node (lf 12819243183) (lf 14430150867) (lf 3277077) (lf 116560447045686)))) (node (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 11879653521) (lf 1761367) (lf 3457321)) (node (lf 12147925139) (lf 4094074925) (lf 53332690051105) (lf 3408215)) (node (lf 1466531) (lf 56630687899719) (lf 876643) (lf 3441023)) (node (lf 792726454291169416) (lf 14832738445) (lf 25233924152) (lf 13423108168))) (node (node (node (lf 40133315338247) (lf 126458065109076) (lf 40133315338247) (lf 40133315338247)) (lf 33538661834789) (lf 14832853147) (lf 3506485)) (node (lf 1499271) (lf 4228309023) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1026915284316102818) (lf 8486466157489704943750) (lf 7449927759) (lf 123154966773776)) (node (lf 1925295) (lf 13893165199) (lf 208914457788476) (lf 98967321215016))) (node (node (node (lf 112161729937549) (lf 15301697636) (lf 112161729937549) (lf 112161729937549)) (lf 1098981675319574676) (lf 123709890978005) (lf 3211583)) (node (lf 1286173) (lf 17181409456) (lf 9003074083391570215076) (lf 3506535)) (node (lf 127005338443943) (lf 936859236700815496) (lf 811091) (lf 123155772080156)) (node (lf 15906218149) (lf 114912858284177) (lf 3293443) (lf 109963242962996))) (node (node (lf 1220755) (lf 66524279136297) (lf 6510338079) (lf 3490121)) (node (lf 34636831121435) (lf 55530236715013) (lf 136904835916005) (lf 3449251)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 1728691) (lf 123155906297886)) (node (lf 16040452263) (lf 51132995624981) (lf 3522847) (lf 126456051843126))))) (node (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (lf 26941189333009) (lf 12544200348022960848916) (lf 3227941)) (node (lf 1220629) (lf 11584834534455804051482) (lf 6375989279) (lf 3293515)) (node (lf 53328528793629) (lf 97926681115943859833552900) (lf 128108608430249) (lf 3219847)) (node (lf 10920724715757726105608) (lf 6241755205) (lf 16443547861) (lf 136350046027806))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 1540282755446358086) (lf 3309867)) (node (lf 12147990677) (lf 12685107357) (lf 12986944728738600452128) (lf 3391835)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 1941613) (lf 86871082516496)) (node (lf 385069) (lf 7449747535) (lf 1153058410315284712) (lf 15033172003))) (node (node (node (lf 9740205138888510980100) (lf 125358687682646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 33538661720085) (lf 6241869909) (lf 3473719)) (node (lf 14429905055) (lf 12819292335) (lf 59930162274341) (lf 3342691)) (node (lf 56628003282983) (lf 44535120437257) (lf 7449927727) (lf 86871887822876)) (node (lf 4094042157) (lf 5436465225) (lf 25636356158) (lf 116559507521576))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 11437260579666835947558) (lf 123709890863261) (lf 3227973)) (node (lf 51129505521685) (lf 811075) (lf 1612349146651181094) (lf 3441009)) (node (lf 127005875298439) (lf 745551) (lf 2056437) (lf 136349911810076)) (node (lf 3288719399) (lf 941365585509941392) (lf 3449251) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 3288702993) (lf 121510330671253) (lf 3211559)) (node (lf 29139004465157) (lf 16845889723) (lf 123710025162959) (lf 3375445)) (node (lf 1335331) (lf 125908377247941) (lf 136904835670185) (lf 3441021)) (node (lf 92919941079177) (lf 14832771277) (lf 16712130775) (lf 12080930868))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 92484965266054652776169490) (lf 6376104027) (lf 3277107)) (node (lf 954862087519248530) (lf 12684992669) (lf 141302345474257) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 892973) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 140754200477928) (lf 15435874339))) (node (node (node (lf 11342585993) (lf 136353804124246) (lf 11342585993) (lf 11342585993)) (lf 11363464594523139899412) (lf 53332555767837) (lf 3309881)) (node (lf 1269787) (lf 12819341489) (lf 1603340847750348836) (lf 3457381)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 7449976881) (lf 98966515908636)) (node (lf 7315365933) (lf 6510223437) (lf 17249009888) (lf 126455112319016))) (node (node (lf 792713258540826760) (lf 1396149973036711974) (lf 1826911) (lf 3227975)) (node (lf 121508719730837) (lf 1859779) (lf 131407143297191) (lf 3359091)) (node (lf 1384489) (lf 1679555) (lf 2056439) (lf 98966650126366)) (node (lf 7449468967) (lf 5704933395) (lf 3522833) (lf 12214362166)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 11879702673) (lf 1098995421161226388) (lf 3375401)) (node (lf 10182836931262867980292) (lf 4094124085) (lf 1004422578034032798) (lf 3490133)) (node (lf 811043) (lf 1630279) (lf 1925227) (lf 3359103)) (node (lf 128104984289445) (lf 15906480325) (lf 16577650871) (lf 1335363))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (lf 12282388627) (lf 12765570287955625000986) (lf 3391797)) (node (lf 1302663) (lf 4228341815) (lf 140752589652176) (lf 3440993)) (node (lf 125906229469349) (lf 127008023044231) (lf 130307833036972) (lf 109960827043856)) (node (lf 1925293) (lf 16040730831) (lf 25502253148) (lf 1925283))) (node (node (node (lf 900812294115631238) (lf 15772418144) (lf 900812294115631238) (lf 900812294115631238)) (lf 134702859460757) (lf 6241820701) (lf 3178813)) (node (lf 120407194837147) (lf 12752224432) (lf 9003074085041039229092) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 128106595131529) (lf 1657385143260282928) (lf 109961632350236)) (node (lf 15906250925) (lf 6510223377) (lf 3227907) (lf 100067638165556))) (node (node (lf 1204243) (lf 1107989974220161190) (lf 6510338135) (lf 3408201)) (node (lf 990895282651873420) (lf 42336097181701) (lf 9076843046387410583718) (lf 3375481)) (node (lf 31339370061863) (lf 1925327) (lf 2056403) (lf 109961766567966)) (node (lf 16040468655) (lf 14698586323) (lf 3326229) (lf 117659958689846)))) (node (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 797232803100295312) (lf 1540282755446358086) (lf 3522857)) (node (lf 14295408787) (lf 4094074909) (lf 53332689952801) (lf 3424599)) (node (lf 1859747) (lf 47833655336967) (lf 1941739) (lf 3473791)) (node (lf 1044931881915957412) (lf 15906480269) (lf 25233924152) (lf 14227767331))) (node (node (node (lf 40134925950983) (lf 14227955796) (lf 40134925950983) (lf 40134925950983)) (lf 33538661834773) (lf 9224371956933029675162) (lf 3522869)) (node (lf 1761415) (lf 4228243487) (lf 15504023779) (lf 3539297)) (node (lf 1026919682631049378) (lf 1646665) (lf 7449927727) (lf 125353990062096)) (node (lf 1532067) (lf 16040845519) (lf 208914457788476) (lf 100066832859176))) (node (node (node (lf 112161730035853) (lf 15772450916) (lf 112161730035853) (lf 112161730035853)) (lf 1098977826827436180) (lf 123709890977949) (lf 3277119)) (node (lf 51129505521691) (lf 1597507) (lf 9003074085041038983332) (lf 3539303)) (node (lf 100616656707719) (lf 1044945627757707400) (lf 811059) (lf 125354795368476)) (node (lf 12684992653) (lf 123709085573265) (lf 3326211) (lf 116560312827956))) (node (node (lf 14161191059) (lf 66524279119913) (lf 6376087639) (lf 3539273)) (node (lf 10551960982613844549658) (lf 55531042086981) (lf 128108608659657) (lf 3473785)) (node (lf 31339370061833) (lf 1679437) (lf 9224480056518695862450) (lf 125354929586206)) (node (lf 12819226767) (lf 51132995510293) (lf 3178785) (lf 12214689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a436c31d083d 0x52437c32108ea 0x15b413048718092 0xaf42e3425984b2) (w 0x21d61f5842090e7 0x21de0ec81db01e1 0x1b342f3870f0b6d 0x14a417c84cf10f3)) (q (w 0x21f638686ca90f7 0xe6402e487f8dca 0x220e156825c9103 0x1902442c7190d35) (w 0x11f443948878e32 0x222e386870a9113 0x223e2db888d8d6a 0x136626c856909bd))) (q (q (w 0x6bc15d814304cd 0x17643028625025e 0x242e885d70ba6 0x15d42bd84f289bf) (w 0x224e29d85c49123 0x1a7c2f3871d0b8d 0x225e2b08420912b 0x104e20d856b0825)) (q (w 0x9a220dc5770829 0xfac20145778446 0x226e04e80149133 0x1c2444ec7190e2d) (w 0x22862dd85c7113f 0x2dc00a48a3890a 0x159412e48a58162 0x22a644586e4914f)))) (q (q (q (w 0x70a455c5530b6e 0x1392162c2c50596 0x1c6437b42cb8976 0x22be2cf88ad8e2e) (w 0x1a3a458c0ab0829 0x22d634d88b38e32 0x16be2d885650b5d 0x1aca2d8c7070d05)) (q (w 0x22e638b88b78e32 0x1bbe2f586ef0ac5 0x1a8231cc6fd0c71 0x16ba45dc6db0dd6) (w 0x200c3f988bd8a1e 0x1ddc45e876c917f 0x1c3434848c18f0e 0x1352462c6b51187))) (q (q (w 0x22dc34d48c78a1a 0x232613d824c916f 0x129c35dc6bd0d75 0x233637e86929197) (w 0x1c22467c58b1161 0x2ac3ac48d18e32 0x8640e148d38e9e 0x235e184841291ab)) (q (w 0x1ef2464c2231191 0x1f7246cc7c70156 0x1b8a46dc8270156 0x237e36a88dd8e32) (w 0x23863eb80ab0fe9 0x210a471c5910b59 0x1b92472c7ed0156 0x1ac434348e78e1a))))) (q (q (q (q (w 0x23a60d7836b0c4e 0x20a4475c58f0b55 0x16442d548ed906a 0x23c611a825c91df) (w 0x29400a48f3814a 0xebe1d785c291eb 0x96247bc50f0b59 0x178431448f98266)) (q (w 0x1c3437c4629835e 0x23f62cf88fb8c6e 0xfd420a48ff9192 0x23fe13d88fe9203) (w 0x21ca481c55f0999 0x1f7a482c4a71172 0x234e46980a70152 0xd82483c23104b9))) (q (q (w 0x18da484c35f071a 0x209400a46378e1a 0x1af431e490b8f76 0x1bac34a490d8d2e) (w 0x2446202890f8d9e 0x15842034913899a 0x1af434b4915849e 0x46408d81a0922f)) (q (w 0x246e37e86fa9233 0x101448ec8c30df1 0xdf248fc3eb0b3e 0x248e231892188ba) (w 0x1b24492c7190da9 0x189e31381ae924f 0x1c5a494c441096d 0x24ae2ac88dd91ba)))) (q (q (q (w 0x166a496c8dd0b89 0x2d400a492f923a 0x29c0664931817e 0x1dac3ba80149267) (w 0x2ec05f80b5126b 0x24e6452877a926f 0x24ee49b87a5101e 0x1de2075c45301d5)) (q (w 0x24f640587a1114a 0x24c449fc0c10f25 0x2f405980149283 0x18e631c870e9287) (w 0x16ea4a2c6fd0e1d 0x114c2dd49478c72 0x11a623488d69293 0x129a4a5c03b0199))) (q (q (w 0x222449c494d8216 0x24e608d81610fee 0x16ea4a7c5830b59 0x227c2dc49518882) (w 0x1134294883a92a7 0xb5a4aac5bb0b72 0x524abc1f903e6 0xe5c29b49598136)) (q (w 0x257618684da92b7 0xa7c22989470491 0x2586220841092bf 0x1c744b1c6fd0d3d) (w 0x19e24b3c41f12cb 0x25ae35b89698dfa 0x191638e86fd0c89 0xd3a4b6c5c704ce)))))) (q (q (q (q (q (w 0x175a4b7c5e70cf2 0x2431289718dea 0x136c0ee853692e7 0x7740d2497589aa) (w 0x15fa4bbc53703ae 0x1bf430d49798b66 0x156c0c186e70c37 0x244b8868492f7)) (q (w 0x223c250497186d6 0x16ea4bec451111f 0x16ea4bfc5e50e16 0x88c1244981911a) (w 0x261637a86849307 0x19da4c3c477083d 0x9724c4c6910e1a 0x88c133498b8526))) (q (q (w 0x263e09484cc931b 0x177a4c8c8b90b8d 0x75c4ad45df8bc2 0x4dc26b81a509b6) (w 0x256e2ae84c88bc3 0x1a4436589938802 0x1aec25049958bca 0x222423e89978e42)) (q (w 0x16dc2a685c29333 0x1acc384871d0942 0x1a6c34f85eb0bce 0x17ae35e86a28bcf) (w 0x28447846498c92 0x23c609481828143 0x266e22780930805 0x11f44cec2bd12d9)))) (q (q (q (w 0x268629487fa933f 0x12924d1c3eb083d 0x22dc25249a59302 0x26a63248424934f) (w 0x19f24d5c64904d5 0xabc162467d8d7a 0x12a24d6c2dd05b6 0xcc43f949af87ae)) (q (w 0x26ce17c84009363 0x1c3a4dac5850b51 0x16dc20489b7919a 0x135c26d852705e2) (w 0x17642eb80089373 0x17662c084d48baf 0xfac20188b5130d 0x9342b084029377))) (q (q (w 0x26fe294882c937b 0x27063ee82f90fc9 0x270e3fd82f90fe5 0x96a4e2c3890b6d) (w 0xf4c39749c78462 0x187e2f4861e9393 0x524e5c5e90c95 0x5740e149cd846a)) (q (w 0x274629487e4939f 0x17124e9c5290f99 0xd3a4eac2d7056a 0x17a431f49d787a2) (w 0xc0417d882c8bd3 0x25ce4b981ae93b3 0xf442f286770691 0x27444e085b70e16))))) (q (q (q (q (w 0x92a4edc44d0fba 0xf441a449dd928e 0x189631281ae93bf 0x100a4f0c55f04cd) (w 0x27962db89e3936e 0x70a342c68506d5 0x222c33b49e7854a 0x14a417c83490b6e)) (q (w 0xaa40e149e987a2 0x1bac37442a98562 0xd224f5c6b90563 0x21f433b49ed85f2) (w 0x7660ec825c93df 0x1cda33dc6eb0cf5 0x224f8c3d107ae 0x18722e8c5d30ba2))) (q (q (w 0xa4c16b45d38dd6 0x26ae4d5842293e7 0x9aa4fac3eb130d 0x11f43bc49f78446) (w 0x21c220841493f3 0x27f61e887dc93f7 0x16da4ffc2bd1145 0x14a42f2c5e50e16)) (q (w 0x280e09481869403 0x1f22502c03b00e9 0x1c4c2dd4a0788ee 0x13b42c685ac9413) (w 0x1af436884ce9417 0x190438c8616941b 0xa7c04989dc8c83 0xc5c0a089aa93bb)))) (q (q (q (w 0x2552507c3eb0446 0x1a6c12287190e12 0xc5c50789f51376 0x255622685830b02) (w 0x1c2c386871b1271 0x9e43e485290b6e 0x1604423844d05d6 0x24e44cf893a9273)) (q (w 0x24e6111814112aa 0x9ba4aac2eb1149 0x21cc15e87231396 0x11dc4aa87791377) (w 0x46c0a08939106e 0x9ba49cc2230b06 0x11f44dd49558c96 0x1de2507c2231377))) (q (q (w 0x160c0a08a0f0176 0x88c0a089ba941f 0x1dfc4f487769377 0xc5c2c0844d1376) (w 0x24e41988a0f0176 0x1fdc1e889b09273 0x1a7435a89f50942 0x26842db870b0e1a)) (q (w 0x26ee226831708fa 0x1fdc386869d13e9 0x26842db80bb0e16 0x1fd42268581062e) (w 0x1fd44dd87710b06 0x24e62c185811272 0x250a4ddc947049d 0x41c4d249e985d6))))))) (q (q (q (q (q (q (w 0x14a42db4a0f853e 0x46c4f489389423 0x179c4fa49399416 0x16344a745e7889a) (w 0x282e22085b693d3 0x267a2f3c4770bcd 0xa742dc4a138446 0x16c43574a158a5e)) (q (w 0x15406645b186d6 0x9bc32484228d5f 0x285e33a83488c93 0x16b250cc6eb0e21) (w 0x16044ed4a1b8b0a 0x276e50d83170b5a 0x286c4ed894f0fbd 0x24e4276858d0662))) (q (q (w 0x1f842f387de93b7 0x253c4ed8939062e 0x279a49cc58d09da 0x286c49c49db8556) (w 0x2692276c58d09da 0x1ce423b84530216 0x23742aa49398eb2 0x150c10489e78b86)) (q (w 0x136c1cb84d6943b 0x28861788412943f 0x2772511c61f0305 0x1c6436449dd88ae) (w 0x289e2af84ca944b 0xffc1264a29849a 0x16dc26584cf0abe 0x4a438486350d92)))) (q (q (q (w 0x26dc2dd4a2b8a52 0x24c516c4571132 0x90c2dc4a2f853e 0x28c6365870b099e) (w 0xb72519c1d10279 0x155251ac13d03a2 0x10ac3f0492d925a 0x108c2ae84e4946f)) (q (w 0xb6410b89da9473 0x115c44c4a3b85b6 0x28d409c82c4947b 0xd3a51fc25b05b2) (w 0x14ec2e14a4187aa 0x291622b84029487 0x1c72495c92b0b85 0x160c2d54a478dfa))) (q (q (w 0x13da525c5cd1493 0x29362c684fd097e 0x23aa4c4c98906a1 0x29462c28a4f8b9a) (w 0x16e4529c9450d99 0x123c2154a55899e 0x296652787e094af 0x100a52dc3f91215)) (q (w 0x70a52ec875116a 0x137252fc2a7055e 0x117c06d4a6185e2 0xb740ea80f101f2) (w 0x298e284836081b7 0x139c2dc88d10da9 0x16ea468c4bb0a52 0x299622b89e393c6))))) (q (q (q (q (w 0x299e27588bb0845 0x6d4119813d04b5 0x29ae090825894d3 0x152a536c45710f5) (w 0x27bc1a64a6f8776 0x14a429d892c94e3 0x15142a388e894e7 0xc3452d841694eb)) (q (w 0x23d62c487bb11ea 0x16b252dc55d09d1 0x1bf43734a778a06 0x29ee36c855514f3) (w 0xadc15d847f11d1 0x170c1d283850a5e 0x1c742ac85550b8a 0x1b6438c86fd0dc6))) (q (q (w 0x14ec0a584eb0daa 0x29fe371855894fb 0x2a06272855d084d 0x234253dca7b09cd) (w 0x22d421148d18a76 0x2a0e1f5831d1132 0x12ec29d852914f5 0x2a16242887294f7)) (q (w 0x1a841378561084d 0x1c742e54a878c8e 0x132a2e5c6d90dfa 0x21fc2aa4a89924e) (w 0x1b742744a8b8996 0x1a8e351855f0d7a 0x2452546c5cd0b5d 0x2456049829f08ae)))) (q (q (q (w 0xb6c16e82c714bd 0x108c3518648951f 0xaf42428a868c93 0x22944ff877e8d47) (w 0x97c055883b08ae 0x15d43af813d102e 0x157c4aa4a878aca 0x172c39184e70cc6)) (q (w 0x255615e8485150a 0x201c4aa88a50eed 0x14ec53d8a870a12 0x29ec28487ac950f) (w 0xab41558a870f3a 0xf8425b4a878526 0x142446887e49523 0x2a1e1498a870fba))) (q (q (w 0x1f742848a7b0fc9 0x28fc4aa87769527 0x46451a85091066 0x14ec5438a9304b6) (w 0x28d62ba85650b9a 0x101c51fc9b70b79 0x2a4e37e86cc950f 0x52c0b7831d1469)) (q (w 0x15741a08400946b 0x1b9434984e70ab2 0x1c3c38686fd0dae 0xd142ac4a958e16) (w 0x1c6430b86e3030a 0xad409085c50e2e 0x15d42b282d904b6 0x115c54a85ba952f)))))) (q (q (q (q (q (w 0x105c269825e952b 0x2a5441b80ab1533 0x2a5c14982ad0eb6 0x29ec423850911da) (w 0x15d42b985650b32 0x28d43f0853b0b1e 0x28d60a5858f0b9a 0x28d2487c90f0991)) (q (w 0x2a2a51aca8d04f2 0x12ec53d852902e6 0x14243fd8a8b8a76 0x28d43fb831d0fe6) (w 0x28d62c8858f151a 0x12d2523ca470db1 0x108a54ac3c308de 0x16ec385870d0d3a))) (q (q (w 0x22cc38b4a9787d6 0x21c2e288991167 0x159416c825d056a 0xa4c54b4a9b8aea) (w 0x238454c4a9b9536 0x15943eb8a9b0fea 0x170a54dc5750ae6 0x1c6c54ac559152a)) (q (w 0x11943fa4a9d8dca 0xa7c12287511132 0x1c34348870b0b76 0x17342208a9b153a) (w 0x164429d858f0fee 0x2a76350841e9537 0x11bc54fc3c31255 0x14ec54d84b3096e)))) (q (q (q (w 0x2a342e68a8b0ff6 0x1b6a54dca350b22 0x115c5414aa18dd6 0x1b8c38e8a949547) (w 0x1b5436c87190dfa 0x52c2e6853b09d6 0x24a236aca351536 0x2f40b549298786)) (q (w 0x1f407780ae946b 0xf9402884b7019a 0x1fec13c87e4815f 0x1082552ca8b1537) (w 0x2a9234fc6fd0d3e 0x17342d585850b02 0x2a9e22b88a2954b 0x205c4a14aa9853e))) (q (q (w 0x1722545ca8b0f5a 0x2a2c5524aab8e42 0x1b542e685ab0b02 0x134c1ab83128dab) (w 0x33412f841708c6 0x9e43f380ab1162 0x15cc2ba85910ffa 0x16bc40d85830b56)) (q (w 0x2a2e29485b89163 0x1a7c38e4aa58526 0x1e042428a850d3f 0x21243fe83eb114a) (w 0x206c3d8858f0b22 0x22c62e688b1107a 0x1f9c13c89430ff9 0x1ec445885ab0b0a))))) (q (q (q (q (w 0x1b54458c5cd1036 0x2ab61e184b68dab 0x24a62db89290ab5 0x1c3437e86e50e1e) (w 0x133c3658aaf8d9a 0x4a43fa89c31342 0x171a365ca9b04f2 0xb642378ab1856a)) (q (w 0x16e422082930966 0x1bac388871f0b6e 0x264a374c55b0dd2 0x1c3c37e86930d9a) (w 0x12dc22085290b6e 0x270429486e90786 0x13f454d86cb0fbe 0x16142c185af0a06))) (q (q (w 0x1a4e2c685cd0b56 0x3343a7808714c9 0x1f844388a5f07d6 0x160c3ef87db0fd6) (w 0x1d7a365c2930b0a 0x16e4294885f14be 0x108434d87190e12 0x1ba614983eb145e)) (q (w 0x264e17c852914a9 0xa4c37488470252 0x1b34513824e8dd3 0x1c3c33186fd0c7e) (w 0x1d5c2dc80930e2a 0x20cc4df812914be 0x18fe14986e9105a 0x6142ad8347099d)))) (q (q (q (w 0x1bf430c86e50d9a 0x16e4385870f0e1a 0x20ec41381290a52 0x1d1a31fc2930c7e) (w 0x1b362428779145e 0x14a451888e70ab5 0x20dc414884705f2 0x283434b46e98d9a)) (q (w 0x239e09482f90a52 0x1b406680ef0dd1 0x11bc25a84b30786 0x30410f86cb0c7e) (w 0x50408d81650166 0xb6405c827703a6 0x140c27e816f05b6 0x16ac2b686930b06))) (q (q (w 0x1b62c685cd0b5e 0x133a31fc21b151d 0xbe42948a31155e 0x18fc0e146cb8252) (w 0x1ba6365885e8c7f 0x245634a863b1229 0x1d7a506c90d080d 0x211c31f8a31945e)) (q (w 0x228c4144a5590be 0x18fc3ab829f08ae 0x295436588330eee 0x171c14f895294ab) (w 0x18fc29484850eb2 0x210441d88370ef2 0x1b2c3ce463f94aa 0x24a252ac7ad0f42)))))))) (q (q (q (q (q (q (q (w 0x1c5c38c87090dc6 0x1ddc494c4850b8e 0x1b2e36585291052 0x2abe2e388dd0ab5) (w 0x1ce429486cd07aa 0x1b2e3658827106e 0xdd4175854b09f5 0x297c06d46cd9042)) (q (w 0x1ba441940db8386 0x28c442346e99082 0x36a365c6cb1076 0x1b3437486cb12b2) (w 0x18fc05980bd04e2 0xb0c16482b514aa 0x15a428184fd058e 0x1a4c060806d0b06))) (q (q (w 0x16342e685af0b56 0x1dbc294892881b7 0x30406d87e50fc2 0x1a4c03682b50592) (w 0x16bc2d584fd0b0a 0x1b3a036c58d0b9a 0x110420940db8dd6 0x1a4e2c085ac8c7f)) (q (w 0x1b52365c58d09fa 0x29e433c406d80da 0xf541a8855b0cf3 0x7cc16d46cd808a) (w 0xaac4ed82c50dab 0xb7410d82c48dd3 0x18c101492985b2 0x276c37482c5042e)))) (q (q (q (w 0x93a101c9290556 0x263c35e855f0c7a 0x1bac20086cf0d2e 0xbe448a84570126) (w 0x59413b463d8252 0x1a5e4a286fa82cb 0x1b3e2cd86bd8b76 0x1bda374ca5b0845)) (q (w 0x166c2128945910a 0x115c3674959863a 0x105404280149463 0x296e456859a94ab) (w 0x2ace2cd89450841 0xb0c0e14ab587d6 0x2ae6178835c956f 0x171a55dc96510e9))) (q (q (w 0x21c5354abd94b6 0x2afe48e840294d7 0x242c560c3eb0b36 0x202c407875508ae) (w 0x28d40b3889b0182 0x21c053809d0156 0x28d60b7823104ba 0xfac54288b30805)) (q (w 0x200c427878708ae 0x22ce04388e50ece 0x5a2561c4571581 0x255c51a8ac5806a) (w 0x2b04426495782de 0x1fc413a8978946b 0xbb4177837904fa 0xd444d890b1042))))) (q (q (q (q (w 0x255c152809d04a6 0xbbc1bc897884a7 0x6f44a1897985da 0x250a13ac2750462) (w 0xa9413a89db1042 0x187450c85ba84eb 0x48452a81850882 0x28c43fa89cd04be)) (q (w 0x1d4406680350076 0x50413e82750fe2 0x15a13ac2ad0526 0x12bc47a805f00e6) (w 0x97c52a813d08c6 0x18760668825139a 0x24c43c38a85109d 0x1c6c50cc825114a))) (q (q (w 0x115c2dd870b0e1a 0xa4c0b7861d1086 0x1c2e15687670556 0x276c0fd81f3006a) (w 0x276c0f982db10d6 0x250c40141fb90d6 0x94c13a882503f6 0x9c456241fb92ae)) (q (w 0x1be42cd425383f2 0x255e29d883c84eb 0x7ea562c4851579 0x1a6a0fdc16f04a6) (w 0xbe421184cd144a 0x200234dc4bb063a 0x2a12512c86b04fa 0x13da563c4851576)))) (q (q (q (w 0x7441304ac9805e 0x1d42130c2ab05ba 0x2b2e04380a71586 0x2b36060880f1285) (w 0x1d1c38686911489 0x2af42cd84850df2 0x20844bc469187d6 0x8c4161894304e6)) (q (w 0x25e64a2859a84e7 0x202a567c0ab082d 0x1dd42428acf156a 0x2e44a1857305d2) (w 0x8c4566827304ee 0x2b462378abc84e7 0x2b4e2db88a90ab5 0x22ca56ac4fb0a25))) (q (q (w 0x209411d88a51262 0xac16a870a95af 0x273412e470b819a 0x40c06f85ba95b3) (w 0x121438485fd0202 0x213c38c8663057a 0x24c438b87230f0e 0x1c2c0308a19114a)) (q (w 0x3340158ad90526 0x200c412876715ae 0xac56c40618b12 0x37e15680a71266) (w 0x1b4412858900c2 0x16dc44f8a8480c3 0x24c422b8787109e 0x3343b388e5114a)))))) (q (q (q (q (q (w 0x406412823b1266 0x964542829312a5 0x24c409e884f0f0e 0x21842948825114a) (w 0xb3416b41038196 0xaac12c81d1114a 0x32c08181b1036a 0x18443085290202)) (q (w 0x1b4401882502de 0x2b2c4a087f680c3 0x1fc411d80cd11c2 0x273409e825e8e17) (w 0x1d4451887f50b16 0x1fc414982ad0556 0x2ad24e6c02b0196 0x1dc43fa8a19890a))) (q (q (w 0x2504452858b0fee 0xac06587f115b2 0x295422086ce9283 0x1d442c48a310fea) (w 0x250414982ad139a 0x25063f880cb0056 0x5bc030827d0e16 0x27361ea835080c3)) (q (w 0x2b2e4998ad70199 0x2b2a519ca3304b1 0x15ec12f4acb80da 0x164c27d4ad78ad2) (w 0x200c0b7810295b7 0x28cc16e41038556 0x40e065816f0206 0x27fa2efc5df0011)))) (q (q (q (w 0x2b764218a3388ae 0x1ca47ac82511ea 0x17c27a837d0766 0x105418784d308ba) (w 0x12fc5638843159e 0x185c0c2814b10ce 0x12142e387170e32 0x85c15a81ff0402)) (q (w 0x48447a80571476 0x213c11a808504be 0x229449880150f0e 0x9843b3829313b6) (w 0x16240fd80df15b2 0x5bc065802b0206 0x200c4128061144a 0x186565803b00da))) (q (q (w 0xd42065c1d709b9 0x5bc4a04103808a 0xad416c41858e16 0x612130c29303af) (w 0x186030818584fa 0x1c2e16386d504ed 0x1b447ac8251285 0x7ec139494180c2)) (q (w 0x21320fdc06100da 0x2e406087851432 0x2b3450c877484e7 0x250a3bac0b91286) (w 0x162c3bac7751016 0x250403081fb1433 0x7ee2c288ee80c3 0xaac16381c310d6))))) (q (q (q (q (w 0x250616e82db054a 0x226e44d88710199 0x8443a280bd0166 0x8144a085cd104a) (w 0x234439f494180c2 0x105a565c2110e82 0x250c05582ed05d2 0x1dd64a08a190eea)) (q (w 0x1e1c4ff8931109d 0x1d9c42182c508ae 0x162c43588251006 0x23ac48549418b0a) (w 0x1e1a50cc02b016a 0x210c16284571146 0xad44358767109e 0x157c137875095bf))) (q (q (w 0x1b642dd84e708ae 0x198c37e87090c96 0x1c5c391871d0e32 0x2552325c53b0b8a) (w 0x20dc3bc87178a76 0x24f24aac64b0fea 0x22c4325895501f6 0xad456f85ab0b1a)) (q (w 0xab415589411432 0x1dd416d82dd0526 0x184066820502ee 0xdf41ef80728c97) (w 0x2954231845d00be 0x276c10881ff0e8a 0xab416d886b104a 0xac10282dd0556)))) (q (q (q (w 0x134c09e4a19819a 0x15cc2ba841704be 0x5bc50c85af0b56 0x192c10282dd0556) (w 0xa4c16d87751282 0x81416e82ab055a 0x228c427464b80c2 0xb1449884570f0e)) (q (w 0x21ac41287671086 0x22941664931856a 0x22c24a0c1bd1042 0x25042c682c512aa) (w 0x95c49888eb0b56 0x1dd40bb864b0156 0xaac15282ad0526 0x81416d82b505ba))) (q (q (w 0x2b1c3c3425780c2 0x2d4058884f0c97 0x210c294810110e2 0x20942c4858b10c2) (w 0x2fc05a889a8203 0x1941ca89209137 0x210c30e8417082a 0xaac4ed8787158e)) (q (w 0x21c456c80b1010a 0x37c43580cd0056 0x209444d884f0202 0x2294459461d8b9a) (w 0x40406f889b0c3a 0x209440182110e8a 0x8ec0b782570b9a 0x6143ba8061040a))))))) (q (q (q (q (q (q (w 0x115c2dd40618eea 0x4061e184b481bf 0xd3a0c2c1fd04ed 0xf5429d85590cf2) (w 0x187625d84e684af 0x97a0b2c59502c9 0x29e437d41d983b2 0x1bee29d85548cf3)) (q (w 0x13a23bac31d04ad 0x24aa412c31d0976 0xc745334871890a 0xc3409e489b8a76) (w 0x23ba458c25f082e 0x24862c288b38b9a 0x1cfa498c20505ad 0xb1416d49418422))) (q (q (w 0x286601a827692ab 0xc7429d85cb09d5 0x295637e86d88b97 0x21c0558ac30f41) (w 0x29e608c811d04be 0x162c56cca310f41 0xa4c156874b14f2 0x1a4253cc0c10f4a)) (q (w 0x9dc3d082b50172 0x15942c58087014e 0x46453c89c704b2 0x3043d2811b023a) (w 0x1a4449087ba8d23 0x1d2c51687a08d23 0xab404380ab0f4a 0x96c12f88eb0526)))) (q (q (q (w 0x9f43dd85850b9a 0x46408e86910f26 0x11bc259406180c2 0x271e06087e08d23) (w 0x18413f87db1285 0x29e61e1855a9287 0xaca56fc0931489 0x23d2570c1b10376)) (q (w 0xfac52e48f59286 0x2a3c553874e9287 0x1843f587df0ede 0xad42c885ab0b06) (w 0xb7414982db0592 0x297647a806d040a 0x18428180af1595 0x16bc2d585830b02))) (q (q (w 0x81416e829302ee 0x2aa43ab4aa780da 0xad44198777151e 0x2992554c2db0592) (w 0x264c3af4acb8126 0x2a3c4c9885e95c7 0x2a9c5548acb15c6 0x16442d5858107d6)) (q (w 0x81416e829302f6 0x297652e88f500da 0x171a2fec6630bf9 0x12142948aa992a6) (w 0xa4c52e87791076 0xb6c16e82b50592 0x16042c1806d040a 0x173447a85910b56))))) (q (q (q (q (w 0x1f5a47acacd11ea 0x200a52ec7ed04fa 0x2974566c27f04f2 0x173405782dc94bb) (w 0x115c18e8a96815f 0x26b4365874f0fce 0x2b1c4c9876f0fca 0x1f7416e82930fd6)) (q (w 0x8140bd83fb015e 0x1b4108872f0b9a 0x18447a8a5d0fae 0x1d41e08922952f) (w 0x1441f284b7096a 0x1a8c452876e8783 0xc7427586db0dd6 0x1f9c29d83c10fba))) (q (q (w 0x1f7c2c185ab0b1a 0x1f6c108872f152e 0x1b40bb82050fd6 0x23d452e87d70b9a) (w 0x264c3ee46a380c2 0x1f7c108872f015e 0x29642c085831536 0x173416e82930d46)) (q (w 0x2974036820502f6 0x2a6a351c06111ea 0xa4c52e85811326 0x1a4622086908db7) (w 0x16ac2c6889b0ff9 0xfac05787f30db6 0xb740bb817b07f6 0x84439885cd040a)))) (q (q (q (w 0x23d40308a5d00da 0x171236dc6a304f2 0x13ac36c86fd0e3a 0x16343fe853b063a) (w 0x160c1e085ab0fe6 0x20043f886db0fea 0x81416d82b502ee 0x1b410887310b9a)) (q (w 0x9e447a806114ba 0x264c3f941778d46 0x160c54d87f5015e 0x5dc3fb88eb0b02) (w 0xb7414982110e62 0x1b4102817b0b9a 0x23d452e86a304f2 0x264c3ce40af80c2))) (q (q (w 0xa4c3d087ad154e 0x16ac16e8a490b02 0x1734102817b0b22 0x9e43dd806d0f26) (w 0x184057878f04fe 0xdac4c2866680c3 0x8d4064406d860a 0x12142e340af8462)) (q (w 0x76e0ed813c82ef 0x76a129c11b04a5 0x47411c41db8232 0xf0629285b28473) (w 0xcea19ec2eb0679 0xbac19c433b85d6 0xc5617483148673 0xc4a188c2e90621)))))) (q (q (q (q (q (w 0x46c0b4431385d2 0x5b608d816c82d3 0x152a0b5c11b02d5 0x147c29b454b8a42) (w 0x4f608c813c8a6f 0x4fa09dc1190275 0x163c4a7413f8232 0x1a8e2908a6e8b67)) (q (w 0x229a36cc0a71105 0x44c0ab46db8aea 0x556089815482af 0xc1a117c115045d) (w 0xb84182430785c2 0xc961718324860b 0xc9a194c2e30651 0xb84181432785c6))) (q (q (w 0x12f628e84bc8607 0x4c2097c111025d 0x161c4ae41318222 0x1bf62c68a768dd7) (w 0x25da452c58b159d 0x6fc53448a78a3e 0xebe24183ae91eb 0x1b32491c453141d)) (q (w 0x146c53a46cd8422 0x17862c285e092bb 0x2226fc11109bd 0x175400445dd8bba) (w 0x262ed80088bab 0x6ba011c5e30045 0x188c0d745db8c42 0x178e317822e835f)))) (q (q (q (w 0x8ba310c631045d 0x194c143422f8c66 0xa1e32a82868c47 0xdaa317c68106d5) (w 0x1a1c1b546318d06 0xdae344836a8c67 0x10da1d8c68b0761 0x1aa421b46538d4e)) (q (w 0x195636184bc886f 0x12f2340c6c70979 0x1b0425e46838d8a 0x1a1e3788562897b) (w 0xec22b1c6f30ac5 0x1c3401143b18e32 0x188e38686228047 0x1a1a329c70d0ca5))) (q (q (w 0x198c2fd46878e1a 0x17be33185ee8bf7 0x19b2143c663050d 0x1c142ed46638e0a) (w 0x18be382862e8bb7 0x175225ec7050979 0x1c1c0d745d58e0e 0x18c63838630835f)) (q (w 0x181a2f9c6f50be5 0x1bd430846078dea 0x193637a864c8c23 0x19ba333c6f50ccd) (w 0x1bd432a466d8dea 0x182637086088cab 0x22334c6e10cd1 0x1ac42fc40098dc2))))) (q (q (q (q (w 0x180e35886028bf3 0x1772337c6b10ce1 0x1ac431945dd8d62 0x1836330860c8c67) (w 0x17da30ac6610c29 0x198432d45f78cc2 0x194633086508cb7 0x52117c661045d)) (q (w 0xdd400a46619042 0xbb6176801486eb 0x52174c2e90029 0x207c00a46718f2a) (w 0xb7e16f80148d13 0x52175c2eb0029 0xdbc00a42ef85de 0xde61bc801486df))) (q (q (w 0x52345c7c30029 0x201c00a46a7902e 0x1ac640580148d53 0x52360c80f0029) (w 0x206c00a46c38fe2 0x1b1e40980148d8b 0x52370c7db0029 0x1d5400a46f18e6a)) (q (w 0x4e009837c802b 0xdf2379c79906f9 0x1edc379400f801e 0x19863db866086fb) (w 0x1a22338c10f0ce1 0x1e5c16f46898f6a 0xbbe08f82ee85bf 0x1a0a340c1170d01)))) (q (q (q (w 0x45c25e4683822e 0x195608b8654897b 0x1a9a345c78b0d15 0x1e7435446a78f5a) (w 0x1ac63d086b08d53 0x1b0a360c7a50d81 0x1ec436246c38f26 0x1b1e3d486c68d8b)) (q (w 0x1bc2370c78f0dc1 0x1d2c00a46f18e56 0x178628585e0802b 0x28a231ec29f0c79) (w 0x149c26e46f38252 0x4a426746f58b7e 0x4a448182488e0b 0x89c11289728e0f))) (q (q (w 0x94412581270e1b 0x97c0ec813c8e33 0x18dc43e87068e57 0x3c009890a8e0f) (w 0x2cc485473590d6 0x289c1244755817a 0x1c5438785e91526 0x1e5609485290b72)) (q (w 0x5843ccc59509ed 0x1f6e4e582688f87 0x2a1413d87f18e46 0x4fa403c223057a) (w 0x9ec2bb480b83a2 0x92a409c2bd101f 0x9ec111859d11f6 0x4dc11a825e902f))))))))) (q (q (q (q (q (q (q (q (w 0x207e04f868a9037 0x20863ee831d0fcd 0x10941f9831f0bad 0x14ec3f348fb8842) (w 0x25de1fc82e89207 0x1a2a4c2c413119e 0x1b82507c0bd0166 0x156a513c0bd0166)) (q (w 0x19e61ea859b0cf2 0xb6410b821b156d 0xbc420c4a2985ba 0x7d40ff806e94b3) (w 0x9640ed80f880df 0xfbc1f6897083b7 0x29761e8835092e3 0x157412c81210999))) (q (q (w 0x21f42048401010e 0x163c5244a699186 0x51c0a6897294df 0x86c10b81c294eb) (w 0x2a5e15a82d694ef 0x12ec29d814b09cd 0xf241e7836a954f 0x2b3e0a5861c956f)) (q (w 0x2b8e28c851b0aa9 0x2b9608981110305 0x12a4225847b06d5 0x9a2573cab70956) (w 0x11cc2524ae98456 0x264425244438886 0x2bae2b082689323 0x2b9a576c4c30ddd)))) (q (q (q (w 0x74409e44438886 0x86e10d805e95cf 0x9aa577c14b09d1 0x14ec2724af18292) (w 0x12aa57ac4bb15e7 0xae42e34af7879e 0x146428d855295f3 0x45c26587aa95f7)) (q (w 0x14a42644afd8222 0xb84173881515ff 0x2c0e28c85b89603 0xb7232bc6570545) (w 0x11342f24b058b9e 0x18bc32b4b078a52 0x2c2e1cc83129613 0x1712586c2990b75))) (q (q (w 0x1002587c1e903d6 0x19aa588c2e505c2 0xb8400f83030bbe 0x2c5628e84ca9627) (w 0x16da58bc1e904cd 0xbfc4ca4b198a32 0x79c30e4b1b8a66 0x36c37f4b1d83d6)) (q (w 0x12ec2d084cb163f 0x2c8e25d84c89643 0x2c961c3838b099d 0x13c2593c51b0b85) (w 0x14d42674b298662 0x2c5628c8b149657 0x71e29a81c70b71 0x1bba596c3c5069d))))) (q (q (q (q (w 0x740c34b2f8976 0x4c00786a69663 0x2cd633e87009667 0x4641744b3786a2) (w 0x105c1ca846a9673 0x168455086fe9677 0x4c00786c0967b 0x25ac1a84b3f909a)) (q (w 0x22c25a0c4a912d7 0x162c11a80a503b2 0x2d0e1f684009163 0x189a5a2ca530991) (w 0xa2c47a4b478576 0x105c1ca83128517 0x2d2605288f5882a 0x1b7a5a5c47d1349))) (q (q (w 0x11cc3194b4d9396 0x11cc3424b4f88f6 0x14a42ad4b5188f6 0x28ec10089da96a7) (w 0x96a101c9290406 0x1d2a5aac11d0232 0x25ac2504b57855a 0x29a4149897e92d7)) (q (w 0x1134294899494d3 0x2d660568014932b 0x1ce25adc2ad04b1 0x1e8442087790406) (w 0x1d2c1568b5496bb 0x242418a835e96bf 0x2d660528b589213 0x13dc27881fd02d1)))) (q (q (q (w 0xd6e18a835a96c3 0x100a052c0a5082d 0x15525b1c4a5118a 0xac4265861d02e2) (w 0x129445c85c28c3b 0x2d9e226887a96cb 0x2da617a85330991 0xc925b5cb111011)) (q (w 0xd2440243258052 0x9da5b6c2e305c2 0x246c2cd4b6f82b2 0x12945b9c6b716e3) (w 0x2c405b868a96eb 0x2de61e884a096ef 0x1c025bdc4790ed9 0x1443e24b7d8d76))) (q (q (w 0x2e0602f807296ff 0x124c5c1c3db0969 0x2e1e29d88aa970b 0x1a1c38d4b898a52) (w 0x279e29d89e69717 0x2e3616d82050a52 0x14243e685030f9e 0x2e3e23785cd0b5e)) (q (w 0x87c06680ef15c1 0x12d425983e506b2 0x16bc16d81d3171e 0x3be11d85cd05b2) (w 0x1f243e684851719 0x1db42d788eb0a12 0x161437e87cf16ee 0x3be2e680ef0f7a)))))) (q (q (q (q (q (w 0xd6629d89530b89 0x1f3415a89538a52 0x81416e82930a12 0x17342d785030f9e) (w 0xe74076805e971b 0x3b6038807503aa 0x24b25c7c583082d 0x2e34539492d8a52)) (q (w 0x140c28487cf0f9a 0x3bc15a85cd0b5e 0x22c456387c681df 0x2d413d87c90f7a) (w 0x283c34587bf010a 0x1f543c580cd009a 0x1f225c6c76d01de 0x1a2c3df80bf158e))) (q (q (w 0x1ef446c809d141e 0x1efa5c6cb8d0eda 0x2e4e13d8b91941e 0x2ddc07787d5171a) (w 0x2e3629d84ea81df 0x23645cac58b0e55 0x1f325cbc7bd0f8e 0x2e66293852909ba)) (q (w 0x90c43a86910b79 0x221406d8713099e 0x10143478695122e 0x2a1a348c2f907d6) (w 0x2fc3454a878aba 0x16143de86910f92 0x3342d5808700fa 0x145428885cd0b1a)))) (q (q (q (w 0x3bc3e287cd0a52 0x964053874c8d23 0x90c2db87bd08ae 0x2e6e14984cf0242) (w 0x2e6c5cec87d04e9 0x1f545b8870f1516 0x1f1417c8691151a 0x1a463e6852901de)) (q (w 0x2a34524858d0a21 0x1efc13d87d50b9a 0x1f1c06688d9141e 0x2a02348c0ef0d22) (w 0x121438e896314aa 0x1f3c18e853b150a 0x1f2413d87d50d96 0x2dc05f87bf0eda))) (q (q (w 0x33446c881f141e 0x2a0607787c50f8e 0x9942f587210b89 0xfac3df8a670846) (w 0x1f242c8831d0a76 0x1b2c47585ab0f9e 0x3bc3e285cd0b02 0x2fc3e442659502)) (q (w 0x1d3434588c3147a 0x1ef42cd89330df2 0x2e4403e808704f6 0x2a0413287d5019a) (w 0x2b1c3df42658d22 0x14a417c84ce8d23 0xac058868a94cf 0x2b1c5c84a8184ca))))) (q (q (q (q (w 0x2a2a540ca810eda 0x14a443e888b1736 0x2dc438d887296e3 0x1f3417c80c10f7e) (w 0x1db407787c50b02 0x1f242e688eb0176 0x2d43454b719502 0x163c21580371737)) (q (w 0x2dc25cfc8eb0ad6 0x1f242e68b9f08de 0x2ec3b64b719502 0x3043df82bd173f) (w 0xbb25d1cabd1743 0xc5c215802b016a 0x99401d878b069e 0x12c25d2c0ef0f8a))) (q (q (w 0x2e941e1854d1416 0x171429d87cf0b26 0x19f45d1846f1742 0x1bdc380888b113a) (w 0x2dc43ea859b0df2 0x2b22505ca810f92 0x2ddc3b6402d805a 0x1bdc44e8a851503)) (q (w 0x283c3e487bf0b36 0x2e6a5b8c7d51593 0x2dc61328b710056 0x1ef446c8a99172d) (w 0x27fc3b64a998f8e 0x1a2c3a680b1053e 0x1054015844108ca 0xe341f34b978b06)))) (q (q (q (w 0x12425b84b3076a 0x15cc5cb881f081e 0x16443df8a6f0f92 0x17a41274a6f9492) (w 0x16ec5cc87150242 0xa7c39683d5170e 0x21c40f874d0092 0x104420b844108ca)) (q (w 0x1f3c54c822314de 0x15d42c8858d0f7e 0x29242c185710ae6 0x1f1c5b885cd151a) (w 0x3bc3e282651416 0x99605b876c81df 0x16ec384889d1112 0x1092505c29f08a6))) (q (q (w 0x282c3e54a6f910a 0x2a43a6881f01de 0x16444a74a0b9722 0x54c01189729533) (w 0x3c41378059029e 0x1c8c38d874d1396 0xa7414f8243048a 0x228c2e38293052e)) (q (w 0x2c4040876d057a 0xbc4220822300ee 0x10543df87cf0d16 0x163420b8a070f92) (w 0x160c2d985730b22 0x1f443e08789129e 0xac01d80ef0f96 0x25aa011ca0b019a))))))) (q (q (q (q (q (q (w 0x11043e2824387a2 0x2e3c20a82f106ae 0x1a2c05a83f9140e 0x2e4c3ea85830046) (w 0x282c066803b0056 0x1082011c0ef0f96 0x12a21abc4a5116e 0x114c5ba496b96e6)) (q (w 0x282e5be84a892e7 0x1c6a491c47d1245 0xa7c4504b7192fe 0x2dec3e44b7588a6) (w 0x25ae1e8896a96f7 0x10825bec44f1285 0x9142014b93910a 0x2e4c384868f0b76))) (q (q (w 0x1f2c50383eb089a 0x1f2401187c701de 0x2e66500871a972f 0x1f141e88999173d) (w 0xbb25d0c7c7089a 0x14243494ba3809a 0x222c2db89d3174b 0x2ec3b688890e36)) (q (w 0x2e5c2c7844d1742 0x283c3df827b0faa 0x3bc3e580230f8e 0x21dc2c4813c8047) (w 0x1a2c11a80810db2 0x24cc156802b04b2 0x8c3de8877814e 0x14f418d84e493a7)))) (q (q (q (w 0x172629d85c88a7b 0x27ae2ac89eb0955 0x2a025cbc57d0e55 0x11e443a4a81820e) (w 0x2d45d0c76d0f92 0x2fc5d04ba78162 0x2e9c3454ba1816e 0x3bc3e587c71742)) (q (w 0x2c405a8b7a9743 0x2e9e37b859a96f7 0x2d924bcc9791741 0x14b43128b4f0a86) (w 0x2c342dd85b70542 0x113c22186b51116 0x2a043e887c10f12 0x193c328864d0f8e))) (q (q (w 0x274c3a689790502 0xa0601180ef0f96 0x4f2221cb730955 0xac345464d89a6) (w 0x2ac1fc864f819a 0x15fc268813c8ca3 0x332268c25f03b2 0x8d432749798056)) (q (w 0x10ec2c580ab09a2 0x21dc452839508d6 0xa0432888cf01de 0x2692268c0230f7a) (w 0x2a04015868b16f6 0xa4c43b874d019a 0x15d4467825d0882 0x3bc3e584d10ae6))))) (q (q (q (q (w 0x1ef4140858b0156 0x199418240238046 0xf5c25544d18ba2 0x162c12e46518216) (w 0x274e2c685a890ef 0x21d25b9c6bb16f1 0x13b42794b7b910a 0x17ac5554ba189e2)) (q (w 0x1762555c86d0a76 0x6125d4c4fd097e 0x164450c41858402 0xd40b54a198462) (w 0xa9c53b89ac9757 0x13f425f8ba0975b 0x13f42d44baf8b1a 0x15042e14bb18b1a))) (q (q (w 0xebe1d783b09767 0xec644e85410632 0x22ee21288bb09c9 0x154a5dac4bb15fd) (w 0x14ec52188dd91ba 0x2ee61fa8410976f 0x1932494cbad1251 0xc34208464d83b2)) (q (w 0x22144928a38975b 0x2eee33a834e9473 0x226a5dec90f0809 0xbe4204489b87d6) (w 0x2f0625d84ca977f 0x111423883f106ad 0x2f1645785c49787 0x10d621784350805)))) (q (q (q (w 0x167a4a2c9450b3d 0x221c37b491d923a 0x2f262e684b2978f 0x1c8c2fe82bd01fd) (w 0xb7a07fc88908fa 0x113458845fd8102 0x97411a8b389797 0x22542134b3984b2)) (q (w 0xb8c4ef4bcd890a 0x2eba4efc67b05c2 0x115c5884bcf8a72 0x1a744618bca97a3) (w 0x2436486824a97a7 0x167a4d7c109135d 0xb9c17286ef0dee 0x13225eac22304f6))) (q (q (w 0xb9c170859d163e 0xb8c2114b1f8a52 0x4dc12c4bd785ca 0x2f6e1e184b097b3) (w 0x2f32594c5931651 0xd325e6c2e505c6 0x6342794bdd966a 0x2f5c45a8b1097bf)) (q (w 0x2c4600982de916b 0x167a5f0c8b51019 0x9ec2cf4be38df2 0x2f9e4a2842297cb) (w 0x2fa617082e30699 0x2fae17382e1131d 0x4ea5f6c87d17c5 0xb8c57741dd83ba)))))) (q (q (q (q (q (w 0xc3420b4aef85ce 0x2fc63ed86a497df 0x1b4a5f9c5031031 0x2fde1268bf58bd2) (w 0xb940498a0d0495 0xe5420b4a0d85c2 0x2cec20a4bf9882a 0x2fee11186ee9677)) (q (w 0x9725fec5811601 0x190c1344bff8b0a 0x300e52384e49803 0x2c043ec8bfb0d91) (w 0xb9c17285850b02 0x301615a82da97f7 0x300c5214c07840a 0x300e17382e30a76))) (q (q (w 0xb9c17282230ac5 0x302623184128ac7 0x1f04580892715dd 0x2fac0948bf69817) (w 0x2fde01b842a97d7 0x302a606c46f1805 0x300c40c4c0b8a1e 0x303e05f85fc9807)) (q (w 0x30462c783f517ed 0x21fe264887f0aa5 0x140c40289df1539 0x268a4efc2e505c6) (w 0xb8c2c1880917a6 0x11dc4ef85ad1347 0x17344084a9d8b1a 0x2fec2d54a9d953a)))) (q (q (q (w 0x1fbc54e858d17a7 0x2c0254ecc0f101a 0xb84171834913de 0x2fee4e5826a93df) (w 0x12c06646df8dbe 0x30564428bd69827 0x202423280b701b1 0x2c220843d116a)) (q (w 0x3034259400b9022 0x206440885cd0016 0x17f46078a9d101a 0x3662848c0a8017) (w 0x290a21ec30d09a9 0x261c4b288b588ee 0x206400582e505c6 0x2e607880d153a))) (q (q (w 0x2fba4b2c04b0345 0x2f1c2cf4a9d8b0e 0xb1416b4bc784d2 0x302e14f824a97df) (w 0x1a1a606c33306bd 0x88c1254c0f8446 0x168459a8be8982f 0xec02587c104fa)) (q (w 0x2fc5eb880c966b 0x88c13d8c0a97af 0x2a43ec875317d3 0x230c20288090156) (w 0x21c352869d0bd2 0xb9459a80cd17ae 0x1bbc31a46a585c2 0x88c13d829f0496))))) (q (q (q (q (w 0x2ac05487d90ea6 0x33417382e5010e 0x2cd63528805009a 0x24cc5eacbd50fb1) (w 0x1a963528805009a 0x1d4c22b80bf17c1 0x1a9659a88090d4a 0x2cd6220846516d5)) (q (w 0x208a5b5c2ad17b1 0x1fbc2fe800b0d4a 0x17f615680f48017 0x2ac352c30d0825) (w 0x9f459e8aee97c3 0x306e13e85a09833 0x21ca60ec3f90829 0x2c42456c59f115a))) (q (q (w 0x30643e04b11801e 0x7e416d4c199032 0x20745884c1f833e 0x13fc2868c189623) (w 0x1bdc4428bd69833 0x4dc01a81a09843 0x30842cf827d01de 0x14da60cc04d1832)) (q (w 0x2d416f41e383c6 0x168460a86f69847 0x97c09b87c104fa 0x27411a80b5101a) (w 0x1fbc60c858905be 0x30661fc8a9c982b 0x9f406680550f81 0x124c2584c25963e)))) (q (q (q (w 0x2ac6128814984f 0x166a612cc150fde 0x308604e82df1842 0x2c7c13e86af0501) (w 0x309460a88150fde 0x2f742cd42819842 0x33401d82e105c6 0xb7a140c281100a)) (q (w 0x1a3c04e888517ae 0x21c0558809080a 0xa0617082e50502 0x2c7e245848f1621) (w 0xa063f7828117a9 0x28363a9829f1419 0x3bc5eac50f1519 0x2a8457a40ef80c2))) (q (q (w 0x16e02d80f697af 0x208a07bcaef1031 0x2bd25eec2810b56 0x305640a892505c6) (w 0x24c3a98b35096d 0x14143e0806117d6 0x1b4448b8c151032 0x202458088150446)) (q (w 0x16142c185810fb2 0xa0441187ef17ba 0x16345798818966b 0x208c17382e3166a) (w 0x2832579c9250502 0x16ba506c44108be 0x2bce140882315e6 0x2cd614085af1045)))))))) (q (q (q (q (q (q (q (w 0x203425a846f084d 0x139436e85eb11d6 0xb941718bfd0a76 0x1b24140882305ce) (w 0x16142d54bdd95e6 0x1f044c787d917d7 0x163427e8505102a 0x1b2459a8bdd1032)) (q (w 0x208c17382e115e6 0x78429b48158502 0x208c2e6881495e7 0x12bc2d548158502) (w 0xa045e48822966b 0x20541408823166a 0x36606c8bf2966b 0x50440c8a4d1601))) (q (q (w 0x21f4492818915de 0x19fc33b86750c3e 0x1ccc10880450696 0xf6c1ef83b3100a) (w 0xf0c17082e31622 0x230c5e84bdd80c2 0x20243a98aef0dae 0x10fc40c845d08be)) (q (w 0x1fbc2b785730b1a 0x1d4e14088230016 0x1f6440482231419 0x15ac2c28583087e) (w 0x2f743a98b350ace 0xa04411800b0fde 0x2f32005c061102a 0x2c442468773057a)))) (q (q (q (w 0x2c58f83b5101a 0x16b2005c8150fde 0x17345e947538a0a 0x1dce14088230fde) (w 0x139436e867d16d9 0x14ec17382e3067e 0x2012506c58d1032 0x20541e18a0d117a)) (q (w 0x208c3b9800b0f82 0xa0441185cd0502 0x16bc28589ee8017 0x20141e182811046) (w 0x1dce40a800b07c2 0x2bbc40c8ba91601 0x19dc33a887d124a 0x1dcc3e080450696))) (q (q (w 0x208c3f782e105c6 0xe441c683c30502 0xf8c39983e1100a 0x208c2e688150016) (w 0x3dc3e0400b8502 0xa064c3880c81ef 0x204423b89df1805 0x1634601434b8016)) (q (w 0x11dc4d1834b0b5a 0x3da1a5c00b1022 0x2494580850b09fa 0x2db433b867510fa) (w 0x16b42c089ee81ef 0x163c3f7880501ee 0x158a07bc34b101a 0x16145e587d9122e))))) (q (q (q (q (w 0x1fbc2d985ad1012 0x20342c7800b1022 0x3dc06cc0d90696 0x36440240f78fde) (w 0x20443f780f707a2 0xd427b40d98016 0xcc42c780f796c2 0x2a4480434b8a06)) (q (w 0xaf449d45638b06 0xa0405f8c228e67 0x2c40882e505c6 0x10aa005c6f7110a) (w 0x2ac06642818676 0x208c005859a8677 0x2ac480400b81b2 0x1dce14f86ce81b3))) (q (q (w 0x15e426d81dd09a9 0x27c60c41dd8ad6 0x20165eb86a08fdf 0x2fb2404c2410d0d) (w 0x17342d5481584fe 0x2f405982de9033 0x162c12f49a38016 0x140c54649df8156)) (q (w 0x25ce083897293df 0x12c2506c5911491 0x16445d24aef88de 0x8c42c4825e9603) (w 0x4dc04e825e9623 0x225c1354b1f8b12 0x3c00986b0966b 0x2743584b6d9082)))) (q (q (q (w 0x2f3604d86b09797 0x96a5e8c1f70a95 0x27d25e9c1370466 0x85446a49f58642) (w 0x2f5e2ca827691ab 0xc525eec3eb17cd 0x164c19c440f881e 0xdaa5f3c4f309ea)) (q (w 0x23a25f6c38b085e 0x1f0a5f9c2b70576 0x2e742644bfd897e 0x2542ef4c038a52) (w 0x11344bf4c15811a 0xf6c1f0800e9833 0x1c36386824a9843 0x16ea4a4c29f1291))) (q (q (w 0x4242544c23853a 0x14045fe4c2587a6 0x181c578812e97fb 0x4be31386250bba) (w 0x221413580290845 0x181e38186f71396 0x30a605b80b10ce1 0x602615c0b30ce1)) (q (w 0x30aa0c0c5d30422 0x30b63c88c2b817a 0x44c6148769133e 0x30a62e687a7022a) (w 0x206e025881b0ce1 0x129234dc3eb0d35 0xc742744c2f88fa 0x132a618c1170226)))))) (q (q (q (q (q (w 0x13f43d58c338a52 0x2bf261acc310f5e 0x21e63d5852910f2 0x1ebc61bc53b09cd) (w 0x1eac2948afc9873 0x277c26988a495fb 0x174c37f859c9877 0x30fe04e8670987b)) (q (w 0x1a1a620c5e50df1 0x11044674c4387d6 0x45c0898c36988b 0x311e2be825e986f) (w 0x1684624cbfb0e05 0x2a72625c1150226 0xe241a44c4d87ea 0x31462c288ea989f))) (q (q (w 0x2b92629c6450b89 0xe5c1884ae58c32 0x266405d876898ab 0xf446158791089a) (w 0x2404056874898af 0x2b62c2844108a6 0x1c7c608846f1485 0x139c11a8aa10ce2)) (q (w 0x13f43d7853b1876 0x1e7c1fa80ad10f2 0x16b408b811318ae 0x1e7a61dc58f0b0a) (w 0x142443c844d015a 0x16142d68c3b0f36 0x293c3d340ad8b1e 0x1eba056c585015a)))) (q (q (q (w 0x315e2c68c3b986e 0x1bbc1f5879f1492 0x316608b8115124a 0x14a462c86c90995) (w 0x30c262cc1170222 0x1ebc3cd80610dbe 0x142c27e85090f12 0x1e8c54681150226)) (q (w 0x316e6158791015a 0x1e8c62d8c590f55 0x310a62cc5cd015a 0x30da621c117022a) (w 0x132c3648c5b924a 0x14243d787ab0a52 0x317608b81110a06 0x317e08a811304d5))) (q (q (w 0x191c43e8aa11869 0x30d608b81110c86 0x30d46158c5f0f21 0x31743cd80ad0f46) (w 0x1b7433e89d6986b 0x229236ecc31063a 0xbe43cf80ab172e 0x1b4433e835105e2)) (q (w 0x13f43d585290996 0x44401d86dd0f5e 0x2b43d18585022e 0x31643d383d102de) (w 0x1e7a62fcc5d0f36 0x5fc1a882f90676 0x21f433e86e50ab6 0x44429484cb0da2))))) (q (q (q (q (w 0x1e9c61a83d1022e 0x317c62e879b18b2 0x1b8c29d855898bf 0x30c436e892502fe) (w 0x317c3d584fd0f5e 0x2b43d18c3507a2 0x31743cd8c590f4e 0x14a45448c308dbb)) (q (w 0x142c28287ab0f5e 0x31743cd86dd0f12 0x2b43d181170222 0x163445a87ae8dbb) (w 0x30d65e787ae9513 0x2a843918c310b86 0x317623b86471396 0x30d62e18a431869))) (q (q (w 0x1e7c61b89e90f5d 0x1c6c38e8a551886 0x30de36e80ad0f46 0x16b262fc4770b85) (w 0x1e8c2c28c371512 0x31643d386dd015a 0xcdc05a8670815b 0xbe453482748dbb)) (q (w 0x4540898bfa94d3 0x1ee4615879104fa 0x11bc4394a89815a 0x1e4405d842b0ed2) (w 0x227436e85931856 0x2b43dc859b0dee 0x97405f8c3e8dbb 0x13c427b81fd13b6)))) (q (q (q (w 0x15ac2c987b3021e 0xcc436e85790afa 0x30fe620859c986f 0x1e243d5827d0a52) (w 0x1e4461b850709fe 0x115c05687b91856 0x15ac2be86d90e92 0x30de36e83f50f3e)) (q (w 0x97c54481370f11 0x1be44618a45010e 0x29a43d5859b0e06 0x1ee436c874908ae) (w 0x1e7c61b879b015a 0x15ac2be83e907ea 0x2ac35746dd8dba 0x1e7c51e87489513))) (q (q (w 0x30de04380ab014e 0x1e42458c3f91161 0x31663dc8c2b1896 0xe5c4534c61815a) (w 0x4dc26b84db1036 0x1e242c484bf0a02 0x30ac3c88c6104fa 0x30dc57e80ad0f72)) (q (w 0x166c37c88c310fa 0x2b43dc86dd0f46 0x16241528bd28dbb 0x229e02a81a49037) (w 0x1b743d78c5b0ded 0x2b605687b90b36 0x2a4127829f0e91 0x1e340888115010e))))))) (q (q (q (q (q (q (w 0x9e43c846dd815a 0x1e343578c2b0f12 0x6043234bd3815a 0xec028826b0e52) (w 0x44408a8113019a 0x132c29983028303 0x45c0888003099a 0x93404c85f50cd2)) (q (w 0xc08a829f17a6 0x2b43c68111000e 0x1e7c31b86dd10fa 0x9ec3c840038f36) (w 0x160c003cc2b0f72 0x2544056878d082a 0x1e3412486dd1116 0x45431b8111015a))) (q (q (w 0x1e6c54e87ab0006 0xe3cf86370dba 0xc0e2c389510829 0xbc418184cd0f55) (w 0x222c43e81170222 0x1b7420986370dba 0x1e7c2dd84410c6e 0x45c34383e91116)) (q (w 0xeec19c4303822a 0x232461645f589e6 0x18dc056878d0222 0x13c1e987288cd3) (w 0x9e43b487891332 0x30ac33887910162 0xac22084650f4e 0x1ee42c18415019a)))) (q (q (q (w 0xa7c12287490cd2 0x1e7c31b86dd0606 0x1e3434383e90006 0xae08a8117015a) (w 0x9ac3d38c5d0625 0x2e3c20a8bf908ca 0xcfc08a81130b06 0xc0c62587b88607)) (q (w 0x92414f8749185a 0x44436e80030056 0x1a1c1f486370f3e 0x45408b80ad0f1a) (w 0xae29c85528007 0x9d2181c50b15f9 0x140c61d46698006 0x11041f484148ce3))) (q (q (w 0x17a436e88790dde 0x13f457e86d30d92 0x19c43cd8c310f5e 0x45c08a8c57129e) (w 0x1ee42c180030dae 0x21e2001c79f0cd2 0x113438d8477186a 0x21ec3cd46698006)) (q (w 0x19a43d346718f56 0xc394cc43151a 0x2f4e62180028ed3 0x14143c4827904d5) (w 0x2f4c36b8c310f5e 0x2b43c681150226 0x21c0c04bd38ed2 0x1b4c13c85e9049a))))) (q (q (q (q (w 0x14242878afd0f12 0x44408a8bd30f36 0x606056878d0ed2 0xc2d08c430df1) (w 0x1e340c087b904f6 0x310c3214181815a 0x9d20c0c0030302 0xfac08b81150d0e)) (q (w 0x115c4dd42758006 0x44408a829f0126 0x1e6a3b4c0ad0f1a 0x1e6e28787ab1326) (w 0x1bbc54686c90605 0x45c08a844d0f4e 0x142c28786708607 0xfac18187290222))) (q (q (w 0xc0e13a87b90006 0x45c08a86870cd1 0xc13a87b907d6 0x8143438ae48cd3) (w 0x1e9c2e68061151e 0x4543b487490cd2 0xfac08b87b3021e 0x1e4413a87b90006)) (q (w 0xe18187890302 0x2882087c44b15ed 0xa4c16c4181810e 0xc0e1da84b684eb) (w 0x30e21dac0370671 0x249406d8afd09fa 0x45c08986350c76 0x9e40608790822f)))) (q (q (q (w 0x112e43c850b0f12 0x1b7461484150882 0x2b43c688eb022e 0xc3d1858307ea) (w 0xc3d1858f129e 0x14a434987aa8cd3 0x17343d3844d0b6e 0x1e7c00187a30b1e)) (q (w 0x19c62f487150cd2 0x18ec06d858115f9 0x163c33885a68dbb 0x45c36e80030f46) (w 0x1e9c226844a822f 0x1e8c056878d0b9a 0x19a43cf8c290006 0x23ac2c0879a8897))) (q (q (w 0xc3d181110896 0x29ea2d3c6690f3e 0x169c14982dd040a 0x1eac08985050f5e) (w 0x1e8c22588eb0b02 0x81416e45a78006 0x9240c182930ce3 0x1e24060879104f2)) (q (w 0x2bf4369861f0b4e 0x45408988eb0b02 0x1e3400187a30222 0x4462258117015a) (w 0x1e9c2c0844d10f1 0x1e8c2c78a8d0b5a 0x444334879f0006 0x1a088cc590007)))))) (q (q (q (q (q (w 0x444056878d0006 0x104c2c38b0a8007 0x922003c41501f2 0xa4c16e40ad91fa) (w 0x44e1cd85368223 0x195208ac2e70d05 0xb9c340411785ce 0xb9e17384bc8897)) (q (w 0x103a0f1c39f03c5 0x160c4804395872a 0x103e0558bca873f 0x2e8206cc58b01b1) (w 0x161c5d644bd8b1a 0x195628c8bec8b4f 0x22c2334c58b1691 0x115458d46818022))) (q (q (w 0x1b7605589848d07 0xec2394c215183d 0x15c427c43b18906 0x8d458f44f589ea) (w 0x19a61fc866889f3 0xec23a4c4771555 0x4a447f43b1878e 0x205425d898e8ed3)) (q (w 0x1e3640484048f13 0x52c3c8c22317f5 0x185c443826a8f37 0x132a3cfc14b0446) (w 0x153e3cd86d30a9e 0x12ec0a5879f0306 0x2b3a3cfcacf0252 0x12ec0a581830a9e)))) (q (q (q (w 0x18944ae81168a9f 0x170c0e781f10506 0x1c8458c85b70b8e 0x17ac44586870ca6) (w 0x8ac03c88750d3a 0xc1f582630016 0x73c1418b4680f3 0x1c8458c85b70b8e)) (q (w 0xc34e85eb1116 0x10dc07080d08f47 0x170c14185410c66 0x1c842fc8b190b8e) (w 0x17ac4b187a31116 0x2c03c88750d3a 0xbe456383eb04c6 0x112c377407985e6))) (q (q (w 0x16ec03c840281a3 0xfac5c987090d1e 0x10045c9868e80f3 0x100203cc3eb00f2) (w 0x3861f582f91312 0x16a221bc00309a1 0x19344ef44d18b22 0x16ac2b98575114a)) (q (w 0x221459a45f98156 0x2fd426647a3910e 0x26dc52247a7849a 0x99a3d5c5610b76) (w 0x139a3d7c283050a 0x134c18947b393c2 0x1cac02582ec89a7 0x13923dcc1190afa))))) (q (w 0x205625d8809863a 0x107c1a483e914b1 0x1c0433e86f7110a 0x22c642f8b3290f3) (w 0x108a47ec31f0845 0x15745b44901863a 0xdac2238400930b 0x262600185df086e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(3,66498779337645890406162580),(4,14794586003383372529668),(5,1491011),(7,1053962173398220935),(9,1053962173398220947),(10,85771705958428),(17,11274756136),(21,202326179414096),(22,9076843046387410083975),(45,8117490733720444027025),(48,15099961385),(54,2150183033198643116711202311913476),(55,860283745827127432),(60,3468402264857574449207),(80,1098981675319402643),(82,9002970490152766840979),(86,4464382312605236477988),(87,963869838073380998),(101,73752924623199418436657316),(104,15238848129613861371954),(108,120960709206197),(109,3481957),(111,208912914022429),(112,30528771538038851413549064),(117,85837312131222542831747084),(118,8154397711225463095432),(119,136904298799161),(123,74357498236005667501949096),(127,436879402572439578),(128,140752589668433),(129,12101424440460393652241),(135,1585320400853245984),(136,17181311037),(137,15906611372),(138,222108194734179),(139,218259904036963),(151,231979223440635332518559161458847594315563740703113220),(152,10773348927599370608644),(157,98967590600869),(158,125355869667493),(159,125356406571173),(170,10847144907794660253702),(171,10847144912193109417990),(178,1040435979809603759),(180,819750800968704134),(181,1035923583082487942),(182,1035927981531652230),(187,210012559884319),(192,120960573808661),(194,1108016912255041711),(215,14499618255385133416482),(227,208913987674157),(235,17181409343),(236,1098977826827509908),(237,68916889132202542184505492),(238,8560320690527531335848),(241,1941645),(253,140754199961781),(257,9445786907568770375825),(269,918831641232810125),(279,15089697890763104739346),(284,837769598330101906),(289,3579091739247060221960),(297,12819169447),(299,3800358080443094016008),(300,103366241058964),(304,17180385341),(306,92368036757534),(313,129204898177109),(314,17181425725),(320,609136020754357694537387278470),(323,15975159623998677336090),(325,9261364528668149719208),(340,8633927506343123763357),(344,3481969),(354,1053947327709200543),(357,1612349146651205702),(367,9798991939),(371,213861857525859),(372,108312768168070),(373,109412279795846),(374,116009349562502),(375,15234908294),(385,1153045214632050895),(386,11953940561512800755716),(387,11953940565911115702276),(392,116561924391109),(393,125358017413317),(394,125358554316997),(402,12027664488512367419431),(403,12027736546106405347334),(404,12027736550504854511622),(412,963883583378350214),(413,14295670920),(414,1035945575865442438),(421,75264155684704446714396840),(427,3579091739247999860768),(428,59380540620860),(429,70126110207823587592184006),(437,15053020595190753755202),(439,112710814679174),(442,113810326306950),(444,120407396073606),(446,119860593524899),(458,125359158239381),(463,1121517267924459668),(471,1022653928924204386568060395590),(472,227054990254153),(474,117661570236615),(480,16846110906),(519,99515802632276),(521,120960574849172),(525,1130537661654278292),(538,1531276106215890964),(539,247610980104290664207699984388),(542,73753182904656193365123273),(545,544988887400448032),(549,224307217989731),(564,959379434061930644),(606,9187550532977523703905),(616,1153058410180968631),(617,1049450876786745509),(620,1062977070777794724),(623,28317776298905680239081928889019472716925268705284),(630,1121523314164293729),(634,1071984270166769830),(636,125906229469331),(667,15906472108),(670,1612345298024783945),(677,16040706222),(679,7261835529744121306507266079662116),(689,1121517267924459677),(699,1396149973103861813),(723,1031445275242807497),(727,17181909224),(728,12950091770787864870978),(729,136904768676053),(740,210013633888318),(741,3800452665382795722790),(744,14351864145614343290884),(745,3481897),(746,14499438098204019703812),(747,14647012050793696116740),(748,9187541525778134745284),(749,14352044302795457003554),(750,14942159955973048942596),(751,15089733908562725355524),(752,75264266378685733825486984),(753,14757656497436332810258),(754,27985281116),(755,53332153114694),(756,3547445),(757,3514711),(759,3547409),(761,3252501),(762,4990047236500344315685013342699654),(763,3350805),(764,77380440032891391016607912),(765,3547421),(766,990891434361176212),(769,3318049),(771,113944468601473584639393799),(772,3285285),(774,3350821),(776,3252519),(778,3350823),(781,3449129),(782,8620910554218544978298013603348521),(783,3547433),(784,14905230450026009223186),(785,15384863813639971684378),(786,14610298719827390726178),(787,14905446625006743552034),(788,15089914065743839068194),(791,14352044320389790793794),(792,14499618272979467206722),(793,14942340130748496445506),(795,3416373),(796,3121461),(798,30528513261097222461005853),(799,117111142907997),(800,2548009),(802,3137847),(804,31133049957879183223218214),(805,9150296695277598974007),(806,604185166369090540742127165588),(807,92368910041128),(808,1585320401322614801),(809,15385007946422381330458),(810,15053034108739421585474),(811,14314948152665208881180),(813,3350845),(816,15771779206),(817,3187015),(819,3252549),(820,1026937826452086931),(822,3252551),(823,3318087),(824,17181409329),(828,544994933439070225),(829,3481929),(830,3514697),(832,959377233696587923),(833,229254953082957),(834,14610298737421724516418),(835,229254751731762),(836,9798991979),(837,92368775725096),(840,6715371495402135420959),(841,136905708339429),(843,3121529),(845,3800484190580992712740),(847,210562785665106),(849,16040648878),(850,1031445275242733716),(851,125354124558436),(852,109960961769544),(855,13490266260),(856,116558031536212),(861,3514721),(862,25300795452),(864,117657543163990),(865,100065357119542),(866,126453636186214),(867,123155101302880),(869,16711999717),(870,486428896494166033),(871,8120926268),(874,140750240473255),(876,134152566751389),(877,135802303979668),(878,990909028157898886),(879,1616823056242982950),(880,98965845491764),(884,13209409044479287541798),(885,8560320698775009566884),(887,227055728476210),(888,80274013601808),(889,881506399244252696448139075604),(890,940908182781512208340897988668),(893,202317388111920),(894,136905574113481),(898,13134568224770857803817),(899,126034243243405744561102889),(901,1153056756819443887),(902,3434459051264638490172088500874360307222364164),(907,463918594066268191),(908,3434459051264638490172088500874364156452700166),(916,1153049059701104804),(917,9003038028203050729620),(921,5771878455),(922,1117012568181407864),(932,3800466176182281904190),(937,1121531563521925289),(938,16644497528),(948,4464566959640202780692),(953,66526627930141),(954,3800421132487144644616),(964,4464575992129231691817),(966,1032544755074619082245658812453),(968,1950089428668424230),(970,454896551471783977),(972,8560329705973257527462),(973,15975344269384107860009),(975,108202661339682847685255209),(977,15237433991081576816678),(979,250093509127236798688449036308),(981,3394583748519655612436),(983,11437256077716543168550),(985,886458763938100011655152197670),(988,604183655728324849371358314633),(993,8560329705973257527465),(1005,1950092727270432818),(1015,125908377215123),(1016,1724912745901908018),(1026,188573157204038),(1027,544983387359059999),(1028,13208364209366475923529),(1029,125356406612133),(1031,1396182409099534389),(1033,1396182408629755935),(1034,13208364209366677250121),(1035,544968543952085012),(1036,136905708437729),(1037,125906632220841),(1039,959359089606967336),(1040,8486403092793753395252),(1042,13208332683068834390054),(1078,12618036868861838114889),(1079,12618036870511105556559),(1080,495443793135665183),(1081,210013029589023),(1082,188022797295701),(1083,959370086871089300),(1084,62644818754065449564296782821318008902),(1085,454914145604149284),(1086,3416421),(1087,4058770140507771895876),(1088,108313439240333),(1089,1098977826827378836),(1090,3383639),(1091,3383607),(1092,210013230915615),(1093,3416445),(1094,3121505),(1095,486442092378947664),(1096,1071984270166614182),(1097,25636429886),(1098,23019110462),(1099,188022797295667),(1100,1531274456680013844),(1101,463918596079820838),(1102,3383679),(1103,3137917),(1104,51683221028924),(1105,414378998635135007),(1106,117112082825397),(1107,1044945626281091236),(1108,3121521),(1109,60480388038736),(1110,544987235716882463),(1111,25703686200),(1112,1026940575633997924),(1113,136905574064311),(1114,210013633912919),(1115,2892119),(1116,3137889),(1117,4058747620860099223622),(1118,140754200109225),(1119,9445552713788258058294),(1120,9445444600455944798238),(1121,3416405),(1122,2892117),(1123,73753182891143743537709225),(1124,11363739315200122454036),(1125,15827743316089871400992),(1126,3449173),(1127,120960574963893),(1128,56631627317286),(1129,81919253839900),(1130,1053944579265732770),(1131,990909029768831124),(1132,756686656652083240),(1133,900801844728102964),(1134,210563859578960),(1135,3023207),(1136,819737051435286580),(1137,136905574121655),(1138,1116974629257904180),(1139,12581134368566422183977),(1140,2150158270771006118241827568320546),(1141,140754200461527),(1142,9445831954007585374280),(1143,140754200461495),(1144,89464237146016167670128678),(1145,1098995419684708499),(1146,9003038045797384519828),(1147,1121531563521679529),(1148,846776247359185044),(1149,983027757818548728225922826244),(1150,1540278906820042759),(1151,544965795038658580),(1152,1540287703248683081),(1153,126455917699124),(1154,29319919527915764756774943),(1155,1098981675453816980),(1156,8560316187477995470984),(1157,136349240836216),(1158,12580949705037439189012),(1159,1535786853340037188),(1160,1607831801718931476),(1161,30528992889958886600376340),(1162,15643221817860978671645),(1163,3514709),(1164,127554691555464),(1165,3449209),(1166,22885113912),(1167,4464503925739100766228),(1168,136904298651829),(1169,53329870970909),(1170,3383655),(1171,2941285),(1172,9445786897123208568977),(1173,60479448416304),(1174,60479918030896),(1175,2793593),(1176,12752224305),(1177,12147990664),(1178,86871217586206),(1179,1761310),(1180,64078824472298022133989436),(1181,704542),(1182,14227767326),(1183,14429741110),(1184,1026899886588960809),(1185,423388948346871828),(1186,23019331640),(1187,20737392700),(1188,208913719271453),(1189,1212425),(1190,106389051217826614903808017),(1191,136905708339413),(1192,25503178812),(1193,56631627333692),(1194,9445786904820662419615),(1195,126458065182804),(1196,544992186069606473),(1197,1603340847750471748),(1198,274853821881965740856030101538),(1199,3578920581019199635485),(1200,1098995421161226333),(1201,3449175),(1202,1044931881915957383),(1203,1724930340168548422),(1204,3449161),(1205,544988887534608416),(1206,3468267139824309649446),(1207,1896059428487610376),(1208,2150145892881844370974053398265860),(1209,544988887534264349),(1210,73753109117679898526843076),(1211,959382732328419462),(1212,1212551),(1213,32643948860874751408914468),(1214,486442092378849357),(1215,27985150012),(1216,23690182716),(1217,11363464596172743024676),(1218,1603336998251765833),(1219,1540284404713799750),(1220,3791270980090854567143082680981641310079336452),(1221,1098977826827305021),(1222,11437260579666835972134),(1224,436900847075967008),(1225,454910296508039204),(1226,1878056576460955716),(1227,1724931989905834064),(1228,436899746758975519),(1229,12544222866021097578525),(1230,3468240117676453969951),(1231,3578920582118711279647),(1232,125356540272694),(1233,67),(1234,436900847075950624),(1235,1544788004811014176),(1236,170980367065158),(1237,26297162157929036849233958),(1238,9445786904819991306397),(1239,1585320401456848913),(1240,8523364145387318870070),(1241,12544240884268099321929),(1242,1153058410315186357),(1243,3121493),(1244,604184865318429912083794141204),(1246,841892317396752659698623479828),(1247,125357748232264),(1248,8412616116498780954676),(1249,8412616117598292582454),(1250,208913383923781),(1251,100617394241588),(1252,6641476438213530296372),(1253,3547447),(1254,1477220814515478536),(1255,70730683680981960566825122),(1256,125356406054964),(1257,1153058410180968679),(1258,210019338813550),(1259,1477234008990990344),(1260,1026930671908069381),(1261,1053946228801650850),(1262,382836758209249309),(1263,117110136520868),(1265,414377900465684500),(1266,486439342995816468),(1267,59380540882992),(1268,136904768807125),(1269,4058720595962860273696),(1270,12101519022650443767878),(1271,136904701649097),(1272,109960827248721),(1273,12752126013),(1274,12618036870511105581135),(1275,1396146674501853222),(1276,954849988931477588),(1277,1098995421160382485),(1278,900818888030822452),(1279,414378998500876319),(1280,27985223772),(1281,89464237146016167200342024),(1282,936845489248256009),(1283,963862685744357416),(1284,28723347516),(1285,1697910392141512736),(1286,140754200207543),(1287,12282298408),(1288,25502195804),(1289,3578920582118912606239),(1290,25501802541),(1291,1855527031841275972),(1292,1121500773102297223),(1293,136905708339381),(1294,59379936518185),(1295,9003056068993060806820),(1297,15975132595802635288612),(1298,1117021912418426921),(1299,12282396724),(1300,9445786911418470383761),(1301,15200572027032037662761),(1302,391859900852183060),(1303,47834460495901),(1304,66526158225437),(1305,3210116307782828548125),(1306,8670933551490374737940),(1307,74357129206533206764601396),(1308,1860047126156468294),(1309,9445786912517847793809),(1310,1531271707766267924),(1311,187473981046844),(1312,1477220814649696264),(1313,25636429918),(1314,1531270608053313556),(1315,3137895),(1316,140754200477909),(1317,136905708282069),(1318,1121523316177813670),(1319,136905574064343),(1320,136904298913973),(1321,3121509),(1322,3449191),(1323,9076811512392852299974),(1325,3137657),(1326,1477234008990973960),(1327,1053946228331790493),(1328,9003074083391569952837),(1329,9187509987384724340872),(1330,382851052330000404),(1331,1603336998385950756),(1332,6678266345769281429577),(1333,103366240018453),(1334,454910296507842589),(1335,227055460081734),(1336,1607825203843858440),(1337,56631627333680),(1338,17614360195764927671581866039235985412),(1339,1053944579265675409),(1340,202324166148144),(1341,56631627218982),(1342,2150190459931889271331356940771362),(1343,226506777952304),(1344,756658066396815389),(1345,3800443658184346378260),(1346,210012559826975),(1347,32644649999299481734447124),(1348,117111478722729),(1349,25502195772),(1350,16712007905),(1351,9445786908669221552285),(1352,1153045214430601417),(1353,3449189),(1354,14094969937729558528048),(1355,12617908287),(1356,136904768659639),(1357,8412535051706494820393),(1358,1031441426750709908),(1359,114906347847728),(1360,3481959),(1361,3800421139085892231188),(1362,25502916709),(1363,1612345298225913897),(1364,59379936641084),(1366,140752589652049),(1367,486440442171736112),(1368,25637150814),(1369,66526762426450),(1370,66526762426453),(1371,15053020599039849799746),(1372,936859236700323909),(1373,210562785665109),(1374,8120942654),(1375,1697907642758479892),(1376,544986138285875220),(1377,544983389372129300),(1378,66526292459551),(1379,47834460512287),(1380,117659019452456),(1381,382851052330197021),(1382,1116992766971650089),(1384,14966267966),(1385,59379802570800),(1386,5030646720144626139966433471561894),(1387,124806717800596),(1388,954852739320872989),(1389,8781690634858913120422),(1390,614082336981598615543138738205),(1391,1531270608053510173),(1392,103915929854108),(1393,24696938544),(1395,125356205211813),(1396,1396149973103861779),(1397,1396161518378614839),(1398,15237501552774313713714),(1399,123709823778911),(1400,11437233557518980292615),(1401,15906472125),(1402,196819494412358),(1404,210013029621791),(1405,24696938576),(1407,195719848542276),(1408,136904567234743),(1409,25502244924),(1410,136354475770032),(1411,229254953181269),(1412,17614096554156082120650568836170743836),(1414,208913383776285),(1415,25635987503),(1416,1031424932129833108),(1417,207996898847158477818943389702),(1418,195720251220004),(1419,93693817303195487094300710),(1420,25502244956),(1422,1612345298225864751),(1424,4464598511229094789156),(1425,1603340847884836932),(1426,1603336998922854436),(1427,25636462686),(1428,8781695141208057897161),(1429,1603336997244870692),(1430,12101501004952929615880),(1431,1860043277731512370),(1432,89462576871487291250507781),(1435,1697901044883292168),(1436,9002898420463094104198),(1437,73752740119739232385466516),(1438,24093073464),(1439,981902380337037398),(1440,29319919473868721810046984),(1441,1531274456948449348),(1442,1715930838434857028),(1445,436899745416609823),(1446,2941239),(1447,14942340134597927993410),(1448,14610298741271156064322),(1449,202316918161456),(1450,134153036538019),(1451,103915996864540),(1452,959366236432547868),(1453,99516809453716),(1454,9445687828371732676624),(1455,134152566628380),(1456,609136625549358428175966994566),(1457,29319919527918515347783700),(1458,495449291633688608),(1459,454916894383218724),(1460,1603336999258398793),(1461,1031423831812841620),(1462,981901280825409620),(1463,9076653868811560542377),(1464,25703448636),(1465,1932097572764876873),(1466,436900845062627357),(1467,11275591720),(1468,1585320401457348681),(1469,227055460081749),(1470,3579091736499086139412),(1471,756684461185761320),(1472,62871669684270893469147278),(1473,1153045214564835529),(1474,1153045213558153375),(1475,59380540866640),(1476,56631627579472),(1477,210563054059570),(1478,196819494158374),(1479,1121513419298078868),(1480,11274731560),(1482,8412674663849934520468),(1483,9003038044695926472852),(1484,25703522396),(1485,118208775372840),(1486,2924665),(1487,118208774602782),(1489,950370033166598281),(1490,136905708314825),(1491,3375225),(1492,1121526065091354820),(1493,126455515512999),(1494,9003042553245503996105),(1495,1121527164602982497),(1496,1153058410180960485),(1497,25636356175),(1498,195719982784580),(1499,59380540883024),(1500,1098999269787607236),(1501,1855527031841275912),(1502,32644723813297375276466196),(1503,12544240884268099248148),(1504,1603340847884836900),(1505,53332421566496),(1506,66527835963448),(1507,544969643530838066),(1508,136904298971356),(1510,954849442665644116),(1511,1121523316177100897),(1512,16040706225),(1514,136904298799273),(1515,1040435979809603750),(1516,1031427680908943508),(1517,123709958094929),(1518,544983389372465208),(1519,609138438975003871658112262309),(1520,1031445275242733749),(1521,27918278712),(1522,206716306645045),(1523,589329584920792348176835461254),(1524,11363739315200122396692),(1525,140754200477877),(1527,8633922999994583105695),(1528,1544768760807088178),(1529,2150158270771006118244576951369762),(1531,1108007568553951367),(1532,1098995421161300116),(1534,1040457421293019305),(1535,1121499673456427156),(1536,1873531533605134386),(1537,66527232278596),(1538,17181311039),(1539,17180385329),(1540,1013427027905642644),(1541,11363446580124630360084),(1542,8560329692229227577479),(1543,1878054926186635317),(1544,1121518367436087431),(1545,11342610567),(1546,123615801299355078483943430),(1547,11363464596172743024660),(1548,229254684647484),(1549,206716306645033),(1550,1098999269652856979),(1552,8634089656273023344775),(1553,208913383727149),(1554,12986944728737324982289),(1555,1013430876397756575),(1559,1585320401322639391),(1561,195719848542244),(1566,19932323896),(1567,66527701991480),(1568,25300926556),(1570,117112082702429),(1571,1098994319703179412),(1572,1697887849535651878),(1574,1031442526463664276),(1575,12101555048698482335814),(1576,140754200223925),(1577,20871757886),(1578,130306356609221),(1583,210014103674967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10024c7c22b04d5 0x222c4618455138a 0x17442f880969377 0x71409849e18006) (w 0x25164a288749443 0x106252cc0ab1729 0xdbc1bc82e908d6 0x11f423b877a9557)) (q (w 0x162c3dc8aaa959f 0x166a3dcc1190156 0x14a433c4ae5966e 0x121415e8abc95ef) (w 0x56e0ad819c95fb 0x1b1a585c88b1515 0x19a258dc0b70162 0x1abc1894b1f89f2))) (q (q (w 0x9742be8bf9082e 0x2cce055858b17b2 0x2ac59ac1990199 0x68c4b287b8966f) (w 0x3323dcc137055a 0x1543344b47832a 0x2d1c09b81a30f72 0x63c06647b98156)) (q (w 0x2ccc0558b370f72 0x23540ad81c2831f 0x2cec555837b0096 0x97c08e857d046a) (w 0xaac15282ad031e 0x56e055858b1666 0xf5c4198a770e6d 0x4c378418f87a2)))) (q (q (q (w 0x12ca3dcc743001e 0x22dc43a43038606 0x156245bc44d0942 0x1bca555c1e703de) (w 0xffc3824b3390fa 0x17a443e85e50de6 0x14a42ce87030df2 0x1af42cf4b3784fe)) (q (w 0x2d1e13d88ac8d7b 0x170a5a4c2bd04d9 0x19cc1934b9388fe 0x110448e84028ce7) (w 0x23a25cac4b1123b 0x2e86001847f0906 0x257253ec00314f9 0xc38c495d8006))) (q (q (w 0x29d60018a748e33 0x222e8c0030ba1 0xc2ea40098006 0x25c600189708bab) (w 0x175a2efc0030bbd 0xc2ee45d78006 0x189e00186268bbb 0x1892314c0030c51)) (q (w 0xc2ed46258006 0x6be00181ae8bb7 0x23a247dc00311f5 0xc58948e98006) (w 0x2f2e0018bf29627 0x3052386c0030e19 0xc0974bd38006 0x4be28588e28007))))) (q (q (q (q (w 0x2fb6282850b10b5 0x16b45f9c58d0ff9 0x13c3a04bf591c6 0x30562ee862697f7) (w 0x307e42381290f91 0x17b2453c50f114d 0xf442ac45ed8ba2 0x4c00786c69853)) (q (w 0x2aec62f4c2b90ae 0x177c1b54abb88ee 0x30c618c8348985b 0x168261aca5f05b9) (w 0x157c2734c3784fe 0x30e64e5892504d6 0x151c15d8c531319 0x4a4126414f829e))) (q (q (w 0x273e08d89ce9877 0x116a538ca710991 0x10cc621c62f0d56 0x170c1d285528867) (w 0xac437b889d0a82 0x91c2674c4b8dfe 0x1be4461887d080a 0x13aa629c2f90b36)) (q (w 0x45c18f81510a8e 0x23a41b5868517a6 0x120c18c841e82a3 0x2b609680ac98af) (w 0x164c0b1833709ed 0xcde44580de825b 0x2d9a62cc2f31859 0x186c38e4c5b8252)))) (q (q (q (w 0x14ec0a585c50306 0x16341698bea8c37 0x318601b866098bb 0xec27d80cd0136) (w 0x23c40c587650282 0x36c030861f122a 0x316c38288570da6 0x1f4c29482f90252)) (q (w 0x140c28288411066 0x1b2c2d785831162 0x163462e87eb0b56 0xddc1b98521040a) (w 0x26e169852306f6 0x1f4c10e8af70f71 0xddc1b98205166e 0x245604d886b06f6))) (q (q (w 0x20041f58abf17c9 0x13cc5948161109a 0x21ac29185210a0e 0x17a446189bc957f) (w 0x4a42d087030df2 0x21ac55f87d304fe 0x26f42c98a34937b 0x17407849bd90d6)) (q (w 0x33433080510102 0x21c049876512f2 0x12ca55fc373036e 0xad44de844115a2) (w 0x2afc04d886b05a6 0x245616789151066 0x1f4c25b827f1239 0x2afc169821d07ca)))))) (q (q (q (q (q (w 0x58c174491d859e 0x108c18b84f506be 0x2214357805500fa 0x2ca442687b70d1e) (w 0x3176290852309fe 0x13540c6856509e5 0x317420282f109b2 0x21341f5891d043e)) (q (w 0x6dc27f8abf1652 0x148c28f81bd0a42 0x21ac48a885f059e 0x2b4425a49158136) (w 0xf9e1bb837307ce 0xf9a48ec31109a9 0x245404d886b056a 0xdcc48e43e785a6))) (q (q (w 0xb3248ec5230a3e 0xdc19c82730176 0x6f4290825309f6 0x94e29183770382) (w 0x94c2ca85771001 0x168c38189cb056a 0xf9c10e87d304fe 0x94e04d886b122a)) (q (w 0x1b3c239829711d1 0xeb440e85170a86 0x1134296852f0942 0x1aec1588c290ab6) (w 0x168c139c7010dfe 0x7043db8205031e 0x21ac3e9827f1066 0xdcc1bb8c2b0136)))) (q (q (q (w 0x9cc2cd43e786f6 0xf9c10e87b907a6 0xdcc1bb8c2b040a 0x20cc04d886b06f6) (w 0x13fc5948a3484e7 0x2afc22689bd10be 0x14841298c2b04e6 0x148c1bd837706e6)) (q (w 0x94e04d886b059e 0x147c2c384ff0879 0x11dc2e342738a46 0xf4e2cd86f7113a) (w 0x1f6c38143e7856a 0x24561118bc6887b 0x28d640089bd84f6 0xad41f38b3f0182))) (q (q (w 0xddc615809b10d6 0x28d21f3c37b06e6 0x1d92568c0c1056a 0x119444585bb053e) (w 0x5dc259871b0882 0xddc1648785092e 0x28d442682b506f6 0x21ac1f382b515a2)) (q (w 0xb4c12988410136 0xf9e094818a84a7 0x97459c857d1149 0x2b462c580ab12f2) (w 0x148c290819717bd 0x13cc01c84f0832f 0x2b4201cc5230a42 0x2ce612987eb059e))))) (q (q (q (q (w 0x59c5e3c03709f5 0x16e25efc5230a42 0x49452284c70546 0x21c32c88b1080a) (w 0x96c12c85d70b12 0x8a411581210032 0x99c0c181890ac2 0x272c30f88c31116)) (q (w 0x28942d087030df2 0x8140a081930fa6 0x20741bd837706e6 0x2f1c43588010fd6) (w 0x1484012803917be 0x6642082b50a46 0x19f442b8aad0691 0x29a43808441089a))) (q (q (w 0x162445882f90b36 0x20cc1bb837306f6 0x28945ee4a69862e 0xcc4283884d0fa6) (w 0xc5c435826314d2 0x15fc03f8660955b 0x1fe291852504ba 0x2ab427d819302d1)) (q (w 0x98c29181bd0a42 0x2b0c4998764955b 0x2ca412c884d010e 0x5a4534818d0322) (w 0x148455684f309e2 0xb3c1698523037a 0x94c3f58b391082 0x64604d886b04c6)))) (q (q (q (w 0x24ce56180a70ec9 0x2ce400c819100fd 0x26c12987eb059e 0x13cc1a98a688323) (w 0x2cfc13884b50856 0x11bc23e848510ae 0x20041648785157a 0x6403f856b0322)) (q (w 0xdec1bb83730a42 0xb3c16982b50a46 0x94c3f5809b10d6 0xc9a00ccb391082) (w 0x24ca03fc6850cda 0x9744268191810e 0xb3c00c85650b26 0x94c3f5809b10d6))) (q (q (w 0x4f200ccb391082 0x962138c1b7032e 0x45c26082710322 0x11fc34389bb0d0a) (w 0x138440e851707d6 0x22742e283ad0df2 0x9c655e859b0dee 0xb3413880c5167d)) (q (w 0xddc1b981c1037a 0x26c43582b506f6 0x8c41108b391082 0x15d416782530fd6) (w 0x6411a86610032 0x1c0a00cc2530fd6 0x26e60d827d1446 0x64605581911081))))))) (q (q (q (q (q (q (w 0x4f2129c47700f1 0x64412c80cd032a 0x1982138c2cf036e 0x20e4bc825d0106) (w 0xb3c13885890322 0x24ce05b866084e3 0x164404e8a23859a 0x6f42c285ab0106)) (q (w 0x20e16982cf0382 0x2d4167c0bf0cc1 0x21ac1388b3f14d3 0xdec1bb83730106) (w 0x221c37b8be48107 0xad405e8a3484e3 0x200251ac0830fd6 0x1fac15a89bd0166))) (q (q (w 0x26f651a86610106 0x62251ac07d0199 0x9e40a5898d0c82 0x81401d819b0fa6) (w 0x190451a8a228c83 0xad40e081bd04c6 0x20c3f5801910ca 0xb4c4de886b0b5e)) (q (w 0x2cc05e86608033 0x64320c8010107 0x26f60a5898c8033 0x1352511c2310afd) (w 0x148c28f830d0b0e 0x2ce661e818a955b 0x5040a582771001 0x1a3421a8630978f)))) (q (q (q (w 0x15744c483d9011a 0x14b41d28027068a 0x156427584e70b86 0x173c24c853b0df6) (w 0x224a1ecc81d0a2e 0xac41ec468d857a 0x1bfc4618925113a 0x167409386f90dee)) (q (w 0x210443581830312 0x161c2c08bc70fd6 0x8142b2856d0b12 0x87c03387d30032) (w 0xf660de81b710be 0x2cfc167ca35059d 0xdec1bb8373123e 0x9643f5491f8076))) (q (q (w 0x210448f8087157e 0x13842cc8513061a 0x8e42bf491f85e2 0xc44055840d0106) (w 0x14242d280cd146a 0x135c26e891f10d6 0x60c0c481210076 0x147c1b981c10a4a)) (q (w 0x190211cc7d30a46 0x8141ec82390296 0x8e616a87d310be 0x63c1ecc58f1749) (w 0x14ec2ac8c5f167e 0x167443585cd1856 0x187c44e86ff0dda 0x81411c86170ba6))))) (q (q (q (q (w 0xddc1b981c10f6e 0x247211cc85f06f6 0xa02206c5810b66 0xa062c78c1107ea) (w 0x2f2c063c0c71001 0x16ec2db81cf0a5a 0x224c1408841089a 0x222c44e8785167e)) (q (w 0x11f423b847308f6 0x24ac37286e308de 0x814419818f1852 0xddc1b981c10f6e) (w 0x138440e851706f6 0x230c20046ed8a76 0x210438d844d07d6 0x17645568c5f05e2))) (q (q (w 0x1bb41ec8509109a 0x173c291851f0a76 0xdcc11c80611856 0x217c3e9837b06ee) (w 0x126c13a86ce8473 0x227415885c30ab2 0x9d629d86f70dfe 0x1bfc44e82b11529)) (q (w 0x1f4c030859d0dee 0x9d42cd46ed90d6 0x21ac29d86ed1856 0xdec1bb8373040a) (w 0x23a213ac2390032 0x160447546ed8a5e 0x247e28485ae923b 0xc7453e88ef1001)))) (q (q (q (w 0x2474426891f1066 0x1f4c40e8517040a 0x217c13a85810472 0x92c2af88088473) (w 0x9da13ac5e9124a 0x52c0c4416b82d6 0xc5c57a491d84fa 0x165c1188bc6952b)) (q (w 0x185c492879e8b2f 0x2afe5d58276955b 0x12ec30c887d1865 0x2eae11c87d30252) (w 0x52c5e3c0c11001 0x8140948bab0306 0xdec59f87d30472 0x20025d5c37306ee))) (q (q (w 0x165e53d814b0b2e 0xdcc1bb837b167e 0x2f7c5d587ea97bf 0x8e43e98019040a) (w 0x2f7e13c8bc69757 0x8c40b54c3d8fa6 0x165c3f5416b9432 0x81459f8bab187a)) (q (w 0x641bd837706e6 0x5aa2cbc2390fa6 0xa4c468416b8b22 0x20040a58a7a9757) (w 0x6f400c84e102d6 0x5ae10282390fa6 0x30f6118819104bd 0x24ca62ec231157d)))))) (q (q (q (q (q (w 0x24743c2803b146a 0x1c0c4e5861f1692 0x21ac102814b1836 0x1f4c400816b144a) (w 0x6dc09e8c3c923b 0x21ac48e8c5d0aca 0x138400c81bd02d6 0x5ae2cb82390982)) (q (w 0xc7412683f31625 0x251421288970842 0x53405c8785090a 0x187c2f488850306) (w 0x2c841c487030dee 0x165c10287890b42 0x1f4c13f82390252 0x279a3c4c16b0fd6))) (q (q (w 0x1734615852908ee 0x24761bd837706e6 0x164455f856d0b56 0x6f4102878910d6) (w 0x8e42cb84e10032 0x1e2655681828b2f 0x165c400814b04f2 0x8140b587eb0252)) (q (w 0x18a20b5c7d30472 0x14f41b581cb0506 0x10bc5b484cb1516 0x7b443e888b124a) (w 0x14a437286e3170e 0x156425d8a7b14e6 0x142c1ea88b11256 0xdcc45e85af1066)))) (q (q (q (w 0x207428b837b06ee 0xc741a442398a76 0x176420682f1109a 0xcfc291851f0a16) (w 0xf5c25a8856881b 0x290c2ac846f0786 0x1bdc37f889d0562 0x8e4435859b0a76)) (q (w 0xdec1bb821d0f72 0x8e6102816b06e6 0x14f623b847d1275 0x173461583d71256) (w 0xdcc1bd83770f72 0x28d463045978a76 0x20cc286805506c2 0x14a41e183d510be))) (q (q (w 0x1bfc15886fb0ab2 0x1ee42cb886b0b36 0x14ec1b9837b06ee 0x8e40b5821d040a) (w 0x8e62ef867282d7 0x63e0e087b7031d 0x30aa0e0c12109ad 0x65a2cbca8d097a)) (q (w 0x147c26c84d50aca 0x21c06641978a46 0x65c178840509ab 0x2194139884100aa) (w 0x63c2ad467382d6 0x8142e68c2b0a52 0x1bee1bd837706e6 0x6437d8aa505b1))))) (q (q (q (q (w 0x16143ca87ea8df7 0x18416c85ab0526 0xc4c2094a258b9a 0x114c42087650152) (w 0x14a44478441089a 0xddc1b9837b1162 0x63c589c477155b 0x22c43e98a251856)) (q (w 0x165c27e85050a06 0x14842cd886b0b1a 0x148c1bd837706e6 0x2d260b588650032) (w 0x11f461ec0bb0f09 0x2894615818f155a 0x141428188b10fa6 0x148c290859709fa))) (q (q (w 0xdec59f85930032 0x5ac432837306ee 0x642cd886a8033 0x159426b40199692) (w 0x4a4279885f031f 0x6240c581410242 0x2896291851f0a42 0x147c0db813b09ad)) (q (w 0xfac4204aad8a46 0x2ca41398673109a 0x5ac43285230a42 0x9ce00c86f91186) (w 0x13d4278818d031d 0x20cc1ea8349062e 0x14840cb82f104e6 0x5ac43285230a3e)))) (q (q (q (w 0x1ee400c87010cfa 0xdcc1bd8377043a 0x200413d8790831f 0x21ac381814102c2) (w 0x148c0b588650b2e 0xdcc1bd80190a42 0x4fc0d0419786ee 0x13d45f3802f04e7)) (q (w 0xddc29081b7032e 0x63c0b588650a46 0x6dc139402f8476 0x27da0cbc0550476) (w 0x58440081b784f6 0x63c01781970282 0x21ac00c87031396 0x148c0b588650b2e))) (q (q (w 0x14841b9837706f6 0x3045ee884c805f 0xe4420831702d2 0x135c2b2858709e2) (w 0x60c478812110be 0x9fc28f81bd0282 0x148c2cb886b0fa6 0x14841b9837706f6)) (q (w 0x63e043894a8073 0x2ab440088b10ed2 0xe427985650b2a 0xbc3e9827f144a) (w 0x1484102859710d6 0x148c1bd837706e6 0x1c0c30f816b10ca 0x1a1a017c23b0032)))))))) (q (q (q (q (q (q (q (w 0x9e4624403987e6 0x135446441978446 0x65c2f4803b02ea 0x1f4c00c870310d6) (w 0x2ec01c884c82eb 0xaf43128785022e 0x1be428b8269056e 0x65c0a182231396)) (q (w 0x62c091812902d6 0x9e400c87030c3e 0xadc1344273840a 0x49c13984df09ab) (w 0x5d40c581290246 0x145c10281970292 0x9e411189cb103a 0x64381861f0fa6))) (q (q (w 0x140c37d88b082eb 0xdec1bb837309fa 0x1be4445816b10ca 0x9ce00c86ff0562) (w 0x5d228fc087102d 0x10920bac02f04e6 0xc5c4268785090a 0x165427d80c10172)) (q (w 0x148c29081751002 0x1bdc442816b10ca 0x65c40041758032 0x1f4c0ba81410106) (w 0xf545a941758032 0x8743dc85071066 0x6437f82b1040a 0xbc0ba85011162)))) (q (q (q (w 0x21941bb837306f6 0x184011402f82d6 0x1edc05882ea82eb 0x9ce28189e8832f) (w 0x20042cbc89d1509 0x213400c80830dee 0xbaa0cbc1970f0a 0xdc0cb87b7016a)) (q (w 0x19ce2c68a4a832f 0x13c40c9803502d1 0x6f4290816989f6 0x65c0b588650a46) (w 0x31142dd41938106 0x15cc2ba825d0526 0x162c055888b0326 0xbc00c87eb0df2))) (q (q (w 0x37e14980de8327 0x37c12e80871479 0x164c36c884d0eca 0x222c0b485650aea) (w 0x20c3f586f91186 0x6f4290802f0032 0x65c0b588650a46 0xcf200cc1931082)) (q (w 0x73c265402f806e 0x15b413b41698396 0x52c094878882d7 0x65e02883608327) (w 0x1ba2023c5ed008d 0x111c2db41bd8646 0x15942ba825a867b 0x17b622684a484b7))))) (q (q (q (q (w 0x4a45e089270f3d 0x217c37dc5290dd3 0x1e263e987eb155a 0x15cc2ba86d91675) (w 0x2aea3c8c94f0156 0x12f4432879f8a76 0x173442b85230a42 0x163c2d647b78b5e)) (q (w 0xc4c1e8840c8f73 0x10361b986af1066 0x103454c87891001 0x25243b280a9171e) (w 0x253c3c885730fd6 0x1c74420888b12d2 0x213462f87b70e36 0x219429d837b0f72))) (q (q (w 0x14842e68857097a 0x65a3c4c5af0a46 0x20cc3a18925152a 0xf0c1e883d70e12) (w 0x14a422688ab0b6e 0x16042c1885f1082 0x219429d8789032f 0x14842e68857097a)) (q (w 0x2e3a3c4c5af0a46 0x1f4c3b280a9081a 0x20043f582791292 0x253c54c87910ae6) (w 0x1c74420888b12d2 0x213462f87b70e36 0x219429d837b0f72 0x14842e68857097a)))) (q (q (q (w 0x65c3c485af0a46 0x215c25e88650a76 0x16bc29185210b9a 0x103602a835e832f) (w 0x2dca290c9950d69 0x1304589478988ee 0xb3a3c8c83307a2 0xb3e05a86610092)) (q (w 0x110422680d91081 0xb3c3a1821115a6 0x2a41898b8e859f 0x210414f83f50eca) (w 0xb3c3f58c5b0f2a 0x13041b98791109a 0xdce41983d10a52 0x1f4a3a1c3130821))) (q (q (w 0x65c282850306e6 0x14a41e88b8686e7 0x2f040b884e68f6f 0x1f4c0b8c87d14aa) (w 0x317c287871b0e3a 0x12ec0cb891d0f22 0x21023dcc53b0a52 0x2edc226846f0502)) (q (w 0xddc41983d10f6e 0x187248ec52910ca 0x1c3c38889251526 0x1d9230ec4bb0e12) (w 0x113422988410ac6 0x1f4c30e85b70882 0x1ee4426891d0a1e 0x219429d8529032e)))))) (q (q (q (q (q (w 0xdce1b985ab0ecb 0x140c3e98c5b1065 0x12823dcc1970a0a 0x1f4a290c2f90a42) (w 0x16dc419861d0a1e 0x2194294853b0f6e 0x1fac420844d0f72 0x65c1b985850b06)) (q (w 0xdcc40c885686e7 0xb7414989928f6f 0x140c3e988330252 0x21040cb80190a0a) (w 0xdcc42b85cd1492 0x1ee63db85850fd6 0x224a48ec31d15e9 0x1324364889d056a))) (q (q (w 0x249e25d852905f2 0x224a512c01905b5 0x4a45e086c9113a 0x249c419850f0fa6) (w 0x21942948a25056a 0x1edc2c287eb0f72 0x215c2e68a491082 0x23421b9c19706e6)) (q (w 0x2f2a3dbc0190222 0x224c5c981c5078e 0x2da45e085530aaa 0x2a8443e86e30e3e) (w 0x20cc40a86d7124a 0x1edc0a587d3117a 0x213425d85290a76 0x16442c788651002)))) (q (q (q (w 0x145c1b9858d0b4a 0x16aa1b9c197103a 0x145e1b9885f0b02 0x2a8438f8c051125) (w 0x52c18e84eb0f6f 0x163c400884d0a76 0x1f4c00c85170b22 0x20cc27e88650a16)) (q (w 0x65c1b9885f0a12 0x21b42ae88088a2f 0x1c744b18a550f73 0x9aa40ac47718be) (w 0x1c8c4e580c70296 0x11bc24a82211486 0x14941fa82810afe 0x1604291837b06ee))) (q (q (w 0x21342d2850b0fa6 0x173442b853b102a 0x219428488330a2e 0x65c1b9885f09fa) (w 0x205405d884c818f 0x145c2e688570a76 0x13f443285091066 0x148e0cb837310be)) (q (w 0x189c15a8b4f12d9 0x1496149829705ae 0x11344cc85230f09 0x215c1e880c71082) (w 0x142441985170b9a 0x31e0cb837310be 0x14ec40a80c11099 0x20cc28b85cd10ae))))) (q (q (q (q (w 0x217c27e88650a12 0x31c400819706e6 0xb3c5ef87ea818f 0xf443e98791109a) (w 0x20cc282817510ae 0x217c29480c70a06 0x254a167c19709fa 0xb6c16e82b50526)) (q (w 0x217c16788650032 0x2a2a1b9c1970a16 0x64294861d0222 0x20cc40a884c8033) (w 0x217c2c0850911d6 0x21940cb853b0032 0x5d442b87d3059e 0x125200cc0c706e6))) (q (q (w 0xdec1bb80c78176 0x14244198815109a 0x173442b876510be 0x6416788650a76) (w 0x266461e4111832e 0xa04420844d178e 0xf4440a884d0222 0x1d9442f85091066)) (q (w 0x173442b819706ee 0xb3c00c88650a76 0x44623b84a08033 0x2a4235419787a2) (w 0xdce44b87f0859f 0x16dc1bbc9b71365 0x12564b38a4286f7 0x202228bc3cd0ab5)))) (q (q (q (w 0x125438e855d14aa 0x148e18e853b1486 0x9223b2c2f10c7d 0x4a461947918252) (w 0x48426e47d38976 0x207611282489013 0x20ce23d85450b85 0x210617c84471685)) (q (w 0x4ae09583010999 0x622266c3e50961 0x5242eb485783da 0x10bc2db485f8c4a) (w 0x249e14b85b890cb 0x150c312496791d2 0x22be45785c6944b 0x2a662db83830aa5))) (q (q (w 0xac437c888b0a5a 0xfac4dd4aad8dfe 0x640c8886a9627 0x2ca614982588323) (w 0x2a143c280b11265 0x1bdc44e80831002 0x24ce00c886b0b3a 0x24cc426ca691099)) (q (w 0x25e405886609267 0x20c4008a850f0a 0x6442cd86f7113a 0x20e426801910d6) (w 0x20c3f5827b0c81 0x66499801910d6 0x22d2041c0870d5d 0x2a43574191913a))))))) (q (q (q (q (q (q (w 0x198622080f48c83 0x15623c2c1530379 0x108a3f5c3ad074a 0x10bc5a148018752) (w 0x2136335836b060a 0x107c435c3ab0b85 0x111c35e49338906 0x2cee29a85b894d3)) (q (w 0x61c0c581e702ad 0x2d2601481869687 0xab40ed84411401 0x5a459d4b538982) (w 0x55a59dc47f1796 0x28840988189034e 0x183c30581a79686 0x6225b9c5d50bba))) (q (q (w 0x1882510c1871442 0x2c4c1b546218bba 0x2d0a5e3c47f0906 0x6bc1d6860f09ca) (w 0x61c0c581e711d2 0x29c15681da97bb 0x69a5efc75d03b7 0xb9c22586050c2a)) (q (w 0xbec18c8c2c980b 0xc840a388e89867 0xe8c1d58552987b 0x31160b384f68747) (w 0x2cc2624c1db0ebd 0x740c54b31802e 0x14743774c5d802e 0x318e3078b4298c3)))) (q (q (q (w 0x2dca103c2070c49 0xb625b9c01f05f2 0xc745a14c658592 0xadc2e34c678686) (w 0x88c09184de98d3 0x18445a144df8252 0x31ae0c38625187a 0x452636c2830b8d)) (q (w 0xc6418e8c6f8c66 0x199419082e698e3 0x1bbc638830500da 0x4543774c73870e) (w 0x834104862498eb 0x1154223868498ef 0x81e105820698f3 0x81c0f38047030d))) (q (q (w 0x81e4d185d70c4a 0x55a105c2971039 0x2dca0abc1a9165e 0x16f20d4c31d0686) (w 0x81c0c1481d8532 0x232253ac9a314ea 0x1892597c095024e 0xc7c6194b7383d2)) (q (w 0x9c5a44c7b85e6 0x46c13b4b498846 0xa6c1284c7d823a 0x2e43be4c7f8246) (w 0x177a641c7f91903 0x9341808655044e 0x4a420184050de6 0x32164d183eb1002))))) (q (q (q (q (w 0x34253ac22514e9 0x2f12068c26b0296 0x6ac28d84850582 0x321c6198422990f) (w 0x89421b80090cbe 0x30ce4d183eb044e 0x45c0a3895d09d5 0x1bbc241868511d2)) (q (w 0x92c091829718e6 0x24946198c61049a 0x101421a840308aa 0x1be437b88851186) (w 0x9fc2d087030bd2 0x622619c3eb1346 0x23a401f81450412 0x8f4581880100da))) (q (q (w 0x2d2409189a3044a 0x31cc211414584fe 0x30cc0a28c61047b 0x101421a840308aa) (w 0x222c37b88851186 0x1684381861f0df2 0x5161f589a304fe 0x30ce28d8a971789)) (q (w 0x79c6198c6b17b9 0x894149829d040a 0x9440c3818b0abe 0x4093801b049a) (w 0x101421a8455028a 0x17a430f89a30806 0x230c37b89250e06 0xfac13f85a10df2)))) (q (q (q (w 0x10dc6338422828b 0x8fc1ff85bd0712 0x9045a485d50c1e 0x268c046809507d6) (w 0x175c4008c78886f 0x2545eec3eb1692 0x321c619c9a3011a 0x2432f84370802)) (q (w 0x268c11282411692 0x221444587030c3e 0x168437c88c30dee 0x23404a83eb04fe) (w 0x2f4c5e34009828a 0x318437c89a30483 0x9fc2d086f70012 0x1b3a21bc14507d6))) (q (q (w 0x187c4428b49048e 0x1bdc1ff84370e06 0x9fc0a283eb0b42 0x20041b54437956a) (w 0x197e4d183eb17a6 0x319e18f803f0699 0x45c0a683231719 0x24944d18c790dde)) (q (w 0xfac2d086f718c2 0x10bc22a865f0906 0x2463084370802 0x1bdc4428ab5028a) (w 0x9fc2d086f91186 0x14d453a400987d6 0x8e425d8b210dde 0x197c4d983670846)))))) (q (q (q (q (q (w 0x321404a808d1866 0x4a43418b151692 0x2ad44d183eb0012 0x230c38185e90c3e) (w 0x1bdc44286f910fa 0x8f2004c27f0b42 0x22142018405086a 0x17a459786f91186)) (q (w 0x88c37b8c610e06 0x51613f83eb0b42 0x5120a6c14b09d5 0x1be455a89a30482) (w 0x88c30386f718c2 0x2413f83eb0b42 0x23c40f4898c828b 0xa742ee86270286))) (q (q (w 0x2324124808d052e 0x318430381450252 0x17a40048223165e 0x1c0c37b89cb0c3e) (w 0x268c1f5827f0b42 0x24041a181a68013 0x11dc55a41458846 0x7a605e86c6834f)) (q (w 0x31d211ec92f0809 0x23f403643678a76 0x51221bc0011002 0x108a0a2c60b0c26) (w 0x6a64d183eb0352 0xbcc21b86330289 0x1b44d183eb003e 0x2d22036c01f1346)))) (q (q (q (w 0x1ec3108b110242 0x268c0d68c6110ba 0x1dba0a2c885010e 0x1bba0d6c7d70172) (w 0xc9c211422b8456 0x45411585df05f6 0xbce241888507d6 0x177c010801b030d)) (q (w 0x52c179460b931e 0x5240138a2085e7 0x198c0a583268c43 0x183433286210c16) (w 0xd941b4884d060a 0x70e00c81c286cb 0x26b2162c0190589 0x642f043698032))) (q (q (w 0xaa600c82a88bc3 0x276a306c01912e9 0x6452f46218032 0x198e00c8a8e8cbf) (w 0x28ea426c01912a9 0x6451449558032 0x26b600c8a7692eb 0x4a007c019001d)) (q (w 0x6410140138032 0x24a600c89288407 0x308246ac01911a9 0x645f749db8032) (w 0x28a600c8c349443 0x1bba00cc019139d 0x2cc404b49cf8452 0x7340984a3b931e))))) (q (q (q (q (w 0x1fe405981e88263 0xa142f141e980c2 0x181430482e70dde 0x1b44328a690262) (w 0xffc37c888b1632 0x20045a48005003e 0x1c0c30f86f7110a 0xfac55a80090b42)) (q (w 0x1bbc1a18c048263 0xfac0d4807b0846 0x2214381861f0012 0x6a600f85a10dee) (w 0x1ec33282e70ddd 0xfac0d48989060a 0x1bdc37c88c31346 0x4c6098801f0b42))) (q (q (w 0x5163f481450ffd 0x221455a88010261 0x1c0c30f801f028a 0xfac00485a10dee) (w 0x168437c888b138a 0x4c60d381e907fe 0x6a62f888010c5d 0x140008097028a)) (q (w 0x1bba0a2c8851346 0xea403f82e798e2 0x268c4f0842300f6 0x20043184343910a) (w 0x5c00e8b430c1e 0x51444289a30686 0x1ffc05c8782828b 0x115424281e9028a)))) (q (q (q (w 0x4c42008457085e 0x1be437b861f1186 0xfac0f485a10e06 0x4c60d38ab50012) (w 0x10dc211831f06c9 0x268c0048ab507d6 0x230c381861f1396 0x168437b88850df2)) (q (w 0x177c5e3414584fa 0x1be455a814503d3 0x20044d1827d0b42 0x221455a83eb0116) (w 0x4c413e85a10dee 0x73c5e54343803e 0x2ba423f86cf0b6e 0x108c1d4814513c2))) (q (q (w 0x2455a83eb0686 0x222c38189cb1346 0x168437b88850df2 0x7c1ff813104fa) (w 0x168437c888b1632 0x27141ff813104fa 0x9f42d086f91116 0x262a0a2c3ff0262)) (q (w 0x21742de82210b12 0x1bdc28c87e918c2 0x2e821a1c6f91116 0x27841148c5d041a) (w 0x5240a1822b0dde 0x31e42fb8a3b022e 0xfac5e3845708aa 0x272c37c89a30012))))))))) (q (q (q (q (q (q (q (q (w 0x168437b87030c3e 0x5142008ab504fa 0x9f42d086f91186 0x2ad424183eb0262) (w 0x115c36c87628457 0x21741b2c2210b12 0x100411587e918c2 0x1be437b88c3028a)) (q (w 0xfac098827d0b42 0x28c43ae41318012 0x8c448386d90526 0x21443f187f90b12) (w 0x21c004806104fa 0x2c4c0364145834e 0x115c200847f0906 0x187c0048ab507d6))) (q (q (w 0x221437c88c30e06 0x69e0a285a10dee 0x1d1a115c2ad120d 0x178e11886d90172) (w 0x8d4302c0b70d85 0x178c3b887510db2 0x6b42f1cc490b12 0x2c4c03684010882)) (q (w 0x69c242847f0906 0x5bc55a800907d6 0x1be446187030c3e 0x5142d086f7110a) (w 0x2cc40f48ab480db 0x24940de89a30c3e 0x52c4c786f7110a 0x1b438189cb0262)))) (q (q (q (w 0x1b60a285a10df2 0x318442e83650685 0x168437b806d0fd2 0x21c00483eb028a) (w 0x182c33682f280db 0x5bc22085e28263 0x10dc0984145835a 0xfac5e38c790c66)) (q (w 0x2ad4241847f1346 0x187c4e584550df2 0x166c37b88850e06 0x162436c413184fa) (w 0x1d8c11087e9034f 0x5140988c6110ba 0x1be437b88c3080a 0xfac2cd8ac11586))) (q (q (w 0x2ad4242806d0012 0x16dc1178aec80db 0x222c2008b0d178e 0x166c37c86f71186) (w 0x268c0048ab507d6 0xa8a098c08b00da 0x2c740c1414582d2 0x1ec3774169987a)) (q (w 0x16dc2fb84c3012e 0x222c2008301178e 0x166c37c86f71186 0x268c0048ab507d6) (w 0x4c6560813100da 0x156a0d6cbdf0fc5 0xd420dec189068a 0x17140de817d0aa2))))) (q (q (q (q (w 0x494151828302ae 0x1fc54585b5099e 0x1ec21186ef0976 0x1ee44e8885000a) (w 0x7409584bb1685 0x1ec04b8001002e 0x2f1c30a85f70cb6 0x10bc4d183eb0906)) (q (w 0x187c37b8455156a 0x1be4445887d0e06 0x1bfc15887010cfa 0x115c0d681750b42) (w 0x1b42608441089a 0x4c41ff816f0012 0x8b40b48626802f 0x249426585350dde))) (q (q (w 0x176c32b407b8976 0x16e4263807a82af 0x1bbc11681450846 0x108a03dc8850976) (w 0x2214002807b00fe 0x8ba03dc9a30c66 0x131c37785b9050a 0x1ec2ef8b49098a)) (q (w 0xbe42418bc70cb6 0x221400b84050602 0x187c461887d1116 0x168438186f90dee) (w 0x115c22a81ad02ea 0x4c4220844d085e 0x268c0048ab507d6 0x5e03684c102de)))) (q (q (q (w 0x9640908b9d1629 0x2c6203dc0a7055a 0x5d42d086f91116 0x1d8c22b847710aa) (w 0x2400b87e900f6 0x5e036816f156a 0x263c0a5847f00fd 0x272c13e89a3000a)) (q (w 0x230c4d986830e06 0x1b400b8c1b0df2 0x4c655a83a907d6 0x9b40928b730311) (w 0x5245a480270452 0x25c4f085f30c0e 0x100418084230262 0x268c00483eb0806))) (q (q (w 0x1c0c30f89cb04fa 0x1bdc44286f91186 0x4c603680171836 0xbe45e581251655) (w 0x108c0a583a900fe 0xfac002898f15d2 0x1c0c4e5827d1346 0x221437c868310fa)) (q (w 0x1b400b8c1b0dee 0x2f72002cab5085e 0x187c13e8ab51346 0x306c37b88850e06) (w 0xc040988005002e 0x5142dc416980da 0x21f44d185d70cb2 0x1400486f91116)))))) (q (q (q (q (q (w 0x273c26383010262 0x306c37b8169098a 0x5161f5801700da 0x108c13683a91675) (w 0x5a426281450292 0x272c13e89a307d6 0x1a0c445887d0e06 0x306c37b88850df2)) (q (w 0x51655a806d002e 0x21f40b4c529099d 0x5c60d86f9028a 0x6a404b41ad80da) (w 0x51420281ad003a 0xfac098842f000a 0x230c4d18009156a 0x1bdc44286f90d06))) (q (q (w 0x1603680171836 0x81c31281430135 0x130c29a89cf012f 0x1c0c30f86f704fa) (w 0x26e4d185d71836 0x1c0c30f827d012d 0x25e4d185d71836 0x207404b82a10b79)) (q (w 0x187c13e8b490136 0x221437c888b0e06 0x16da04bcc1b0dee 0x22c0488097098e) (w 0x230c20089b3148a 0x222c002845707d6 0x1b400b8c1b0df2 0x16f40438b28800b)))) (q (q (q (w 0x1ec3b18457148a 0x14643f48b150242 0x230c00483eb000a 0x306c37c888b10fa) (w 0x1b12002c06d002e 0x166a004c013001e 0x181a00bc5291882 0x2f4c036c22304f6)) (q (w 0x4c00786e080f7 0x26e05886e0812f 0xa4c37a413192f2 0x4dc2c48bd915ae) (w 0xb1446a82d6828b 0x6b6009868a8353 0xb7416c82c311a9 0x7a602a819c837b))) (q (q (w 0x1fea03dc3eb00f5 0x143df8017028a 0xbc44458ac1010e 0x166c37c88c30802) (w 0x138c0aa414587d6 0x8b61108686840f 0x8be08e811904bd 0x52103c2070ddd)) (q (w 0xd42136c013001e 0x3c0d642a38786 0xb0e16181c2835b 0x2512179c53f0ab1) (w 0xc06002802308ee 0x251405884850ed9 0x8c04389790d16 0x4e402e4343800a))))) (q (q (q (q (w 0xab40ed825901f2 0xf84561874d014e 0x100c2208b95099a 0x168437c88c307d6) (w 0x251209cc0050046 0xc043e5813908de 0x143de80230686 0x2ba40f681548273)) (q (w 0x31c41164155931e 0x1d340ed8b53034e 0x177c20080910882 0x108c480815518f6) (w 0x21c46187031396 0x2e43df88fd08fe 0x1bdc44284850eda 0x2f1c30a8b1307d6))) (q (q (w 0x8c2d086f90f82 0x8c3e28945000a 0x24040aa422d800a 0x184c3df88fd0bbe) (w 0x1db4319836b0172 0x8c3e0848508fe 0x100c1c382fb128a 0x1f1462b822d080a)) (q (w 0x272c46188850272 0x168438186f90dee 0x141f580230f7a 0x35606a81a88273) (w 0xab42fe82590266 0x6a606a80f482ab 0xb5c1ce821d00b9 0x35416281a901e2)))) (q (q (q (w 0x9ac15d820680bb 0x5543a840d584d2 0x5143b8844108ae 0x2cc49a41458f26) (w 0x55624280bd0172 0x1bc20d4cb1b0ef9 0x2dc35386a915ee 0x2884102821d0162)) (q (w 0x1abc12c813317b2 0x1dfc5338776840f 0x2f6409086af040e 0x166c37c887d04b2) (w 0x224c08a89ce840f 0x14a42978bcb1742 0xa4c31085b903ca 0x227444583eb040e))) (q (q (w 0x1be458986330dee 0x268c241847f0b36 0x4562428155028a 0x46412c80df16ad) (w 0x166c37c888b022a 0x1d1a0a2c087022b 0x29c04e8015016e 0x5142428ac3022a)) (q (w 0x143446a81a4822b 0x4e20a2c1371036 0x2dc04d4115822a 0x121409cc76f0137) (w 0x8641624115822a 0x21320aac2d905ba 0xb1c161420791aa 0x45608a8ab4845b))))))) (q (q (q (q (q (q (w 0x1712161c2fb18b1 0x1abc3f942fb8a86 0x1bdc44288fc8603 0x58c28081a08687) (w 0xfac22382e686cb 0x90420242e785c6 0x166c37c83431186 0x9064d1811507d6)) (q (w 0xd0e35780b90eed 0x12141f5823d010e 0x21c180423d8482 0x166c37c88c3080a) (w 0x8f61f58241047a 0x9063df80b90ed9 0x8f62428005047a 0x240418b8bfd0f01))) (q (q (w 0xfac17c877f0846 0x166c37b8885090a 0x2f403e8934873b 0x2e4242839d0686) (w 0x130c0a84343847a 0x31ec11382e682a3 0x221421182f905c2 0x1be423f8b130dee)) (q (w 0x8f41f581150b36 0xc0403e860485cf 0xd0c242877105ce 0x1bbc0a8830085cf) (w 0x308c11f8297010e 0xb9c3678ac10b6e 0x1bdc4458b13124a 0x4541f5859b0df2)))) (q (q (q (w 0x8f4170848308fe 0x150c2aa41518686 0xb9e05c87be847b 0x140a884850481) (w 0x23404a8c1482a3 0x5460a88ab48483 0x67a180c44b0d0d 0xad44984343827e)) (q (w 0x112c62980ac873b 0xadc0d786550d0e 0x9a4307861503da 0xfac18e80d504d6) (w 0x98c005822304f6 0xe0c1a440ad8906 0x140568422886f 0x272c37c83eb00da))) (q (q (w 0x2f9437b88850e06 0xc9a056c11502a2 0x184c337868709c6 0x108c24180d504d6) (w 0x88c13d8005015a 0x221437c83eb00da 0x2f9438189cb0dee 0x9ec4a28151022a)) (q (w 0x154a002c151022a 0xbfc1c0838906ce 0x88c23f848306d6 0x100437f82b10dee) (w 0x1b404a85dd00f6 0x100c04682630016 0x1be446183eb000a 0x251408a815117ca))))) (q (q (q (q (w 0x160a8811504f6 0x2c0c149893115c5 0x227415885c5056a 0x1be437b86ff1116) (w 0x16002851b0b36 0x198c036c2150cbd 0xa7c51f407b837a 0x13da056cadf08ae)) (q (w 0x13ca06ac5050bea 0x20414841158d46 0xbfe28287e682a3 0x220a193c2010d45) (w 0x28421b3c2310b0a 0x2d2a1c0c9b3136e 0x24d400a844f020e 0x2e405e80b30d8e))) (q (q (w 0x161412e82931242 0x1d542c2822b0462 0x1b40de422b810e 0x1dbc2e682c905b6) (w 0xe2623b84850fc6 0x55a261c5cd00f5 0x16dc14181f1039e 0x11342e385c30b76)) (q (w 0x141158a26898b 0x115c54186a88457 0x131e00a86c511ee 0xd9a271c0050ea9) (w 0x16ea1b3c4e3014e 0x54448545358526 0x9dc0ac815f0386 0x1b6c2b38133045a)))) (q (q (q (w 0x1c4c29a890704b2 0x8c422b8a45122e 0x2f448541518f76 0x143b3815100fa) (w 0x8b45b7415187d6 0x8c45ff81d90c42 0x131a0acc5850b22 0x1f405e8a1b0a0a)) (q (w 0x5442c2859102b2 0x2d5416885aa82b3 0x16142c8815918fa 0x546115836702a2) (w 0x5662f587211485 0x57e27484b91371 0x245c44e87130989 0x1f8c22684030d1e))) (q (q (w 0xfac06e84c30712 0x14a44f241d98f1e 0x9de2c087e508ae 0x1734268850b13a1) (w 0x1f8c4818c5e85a3 0x1a3c4f2889d05a2 0x1fb41f58457148a 0x11dc5be42d1800a)) (q (w 0x141426885cd0fc6 0x1fb41f5827705a2 0x1fb40ec874f000a 0x546002822b02a2) (w 0x1f9a0ecc50513a5 0x8ae52185c3179e 0x242a13bc8a91515 0xe02168c0b1016e)))))) (q (q (q (q (q (w 0x394262436788ae 0x17ac44587210b76 0x250c43a83570d3a 0x3961f58477089a) (w 0x17615688f900b9 0x2b1c3c3800505a1 0x5441c4c0051006 0x176053805c898b)) (q (w 0x1e1a263c3850691 0xc645dd453585a2 0x2c436145518762 0xddc2dd45e3816e) (w 0x97c4bc80ae86ef 0x17ce2c280a70bc6 0x1734149825b0b55 0x1d441bbc45706ee))) (q (q (w 0x16141f5841d0be6 0x66434d8bf48beb 0x4842c280a7019a 0x17dc53687508bef) (w 0x17d63f985f50242 0x522fbc0a716b5 0x17f612f8979046a 0x17f404e80b70029)) (q (w 0xfac56383770e8e 0x8d435443778b0a 0x2794043825f12f2 0xddc3ab89bf08ae) (w 0x17dc2c284c107d6 0x1aa4058877686ef 0xa4c56389930bfb 0x25e40cc85ad0db6)))) (q (q (q (w 0x4842c280a7019a 0x25e405880148333 0x21c48846058e8e 0xbe4536860502d2) (w 0x25e405886a88c0b 0x1ddc22b89e5010e 0x2b1c3028757137e 0x4840cc84c107d6)) (q (w 0x13140a885f506ee 0x13044d085b68333 0x11344d989170e26 0x5441f587f30ff2) (w 0x113412943778332 0x17d656381a904a7 0x2b1c2fa805d0eed 0x29c11783770332))) (q (q (w 0x1d7202ec4c50b0a 0xd9e1f5825306ce 0x1741b380e51055 0x17ca02ec3770332) (w 0x66620e87fb026e 0xdde35380b10efd 0x25e40538ac716d6 0xe5c29b45f3814e)) (q (w 0x5442f98198872f 0xe5a0ccc05d098a 0x2b5c26d84d703c2 0x4dc285858517b2) (w 0x50418e815e83c3 0x24941b281a10ffa 0x2914361868f0096 0x13e422b81e1010e))))) (q (q (q (q (w 0x1fec3a8850b026e 0x57e2c283eb0fe6 0x21421b2c5851031 0x15d4416836504a6) (w 0x7862c2825f03c2 0x1a9c56380b70efd 0x136c62a84d686cb 0x142c50d83978ae2)) (q (w 0x2742c283fb06ca 0x1740cc815f03c2 0xdda0f0c151098a 0x4dc563877f016e) (w 0x5440cc815f03c2 0xd8a02ec05d098a 0x24241b683b3062a 0x666563878082bf))) (q (q (w 0x1784484815f005d 0x23dc02a85710b1a 0x10741fd805d0a1e 0x240202ec4c50b0a) (w 0x14ec40a415f87d6 0x1fe418ac7fd03c3 0x2c3c11e43658fe6 0x8e60148238847b)) (q (w 0x1922262c58d0ea5 0x17120a9c32302a6 0x70a2f0c2291716 0x97412c82330266) (w 0x14b437641338552 0x29c40c78bbc8467 0xfac3f388210976 0x63e4e087e50fba)))) (q (q (q (w 0x63c154c5051519 0x143f687e30a52 0x57c3f3418f8fca 0x57e00287ed0a0a) (w 0x5b425e85391851 0x6840d2820503e6 0x58c41287e682db 0x5b60d0816d0282)) (q (w 0xec02789c901c1 0x2d9c090816c81c3 0xac449280050fda 0x1a3c442869502be) (w 0x3840a883eb1366 0x2bfa070c05d089a 0x1a5406d80e10972 0xfac0c7844d1366))) (q (q (w 0x1744e087e50fba 0x68440581a281c3 0x117c233801282bf 0x63e2858a8c82db) (w 0x1f5c0c782530fc5 0x1fb407087dd02a2 0x1002070c00500ba 0x3943f14151921e)) (q (w 0x17400287ed17aa 0x7bc2e2405d81c2 0x396188860c81c3 0x142c09b83971369) (w 0xcbc00741f38b0a 0x1a74461878c8623 0xbe41f589010d36 0x14e427a43978976)))))))) (q (q (q (q (q (q (w 0x25e405986a689eb 0xc7c61645f3810e 0x18160b080d48beb 0x136e2b2857109b5) (w 0x21d413583a90471 0x20ba11cc3eb0846 0x27b2303c5050a1e 0x22445eb46098cee)) (q (w 0xad429c850502c2 0x290c0bb85c310a6 0x121443a85eb0e42 0x138c05c85cd0efa) (w 0x28545e585c489c7 0x11fc3848b130e42 0x28e434e85eb0906 0x14ec4808523063a))) (q (q (w 0x138c1c4460b87d6 0x183e56381a88713 0x138c1c485cd0ff2 0xc7451c8bba8713) (w 0x150447444e38a76 0x115422388e88c2b 0x195628586928c93 0x16da32bc293152d)) (q (w 0x279232ccc5f0a9a 0x11341f58c5f0a9a 0x230c44e86b50942 0x196232dc4030d1e) (w 0x1a742f5888b0e42 0x113423b8875116e 0x43430186268cb3 0xe2632c83888cdf)))) (q (q (q (w 0x11dc22683eb0cb5 0x192e32588028cb7 0x28bc3b3807b06d2 0xa4c56546938f76) (w 0x1eec03d81bd0ece 0x1d9c15381548d37 0x1a4c517878711aa 0x1a6c40187bb158e)) (q (w 0x1402e838907d6 0x100c46284a0854f 0x18162c886048d27 0x1346285858109a1) (w 0x1a9a34dc5050b5d 0x1aa236cca35017a 0x57a376c0b3017a 0x16440b08605005a))) (q (q (w 0x134428281d90ad2 0x142c2c085a8805b 0x115c54381508b53 0xa4c17c85290126) (w 0x130c0de882f0ec2 0x54642987b1117a 0x5420dec8bd0dd9 0x6f419f8397005a)) (q (w 0xb611d83eb083a 0x1b60aa806d06d1 0x2b40cc81518ec2 0x1ff429487b107d6) (w 0x1b43be41bd805a 0x1fe43d48ac706ce 0x6f60de802d0552 0x6f60de86070b5d))))) (q (q (q (q (w 0x2a940aa4367872e 0x2b1c37788c10e12 0x12ec002816f07d6 0x1e7402e83890446) (w 0x6f41b388bd117e 0xe2402e8005005a 0x11341c0402d854e 0x6f61f5802d02ab)) (q (w 0x15a425e85391575 0x181c45e882f03b2 0xe2401681bd0f3e 0x163406a402d854e) (w 0x6f645e882c81ab 0x2a343af8aa317d9 0x1eb40de85f30986 0x1fea1b3c4d110a2))) (q (q (w 0x1742858bed0c16 0x2a3442843979346 0xd9430588528987 0x16040ec833f151a) (w 0xd9c4d183970986 0x1741c482a7005a 0xd9628585ae83b3 0xe240ec81bd837a)) (q (w 0xb632c802d054e 0x21d20ecc31709e9 0xa4c07c42a797e2 0xe263518bae86cf) (w 0xe5e1d886e30aa5 0x137a251c1090945 0xc7c4d544d1824e 0x14243fd41498292)))) (q (q (q (w 0x11dc43a44df8fe6 0x1dfc494875e89eb 0xb0a2f9c7ad0e7e 0xaf415342c385c2) (w 0x36c37942a7890a 0xb8634c86950bd2 0xd5a303c4410965 0x9fc011460b8212)) (q (w 0x246446a81a28cb3 0x1e7402a89188d2b 0x15400c86948de7 0x174c550854e8deb) (w 0x290a323c1290c8e 0x45427b4753913a 0x4c00786a8822b 0x1e3613d8c168ec7))) (q (q (w 0x17220ecc14103b1 0x9222e4c9bd0c8a 0x150453f464589a2 0x9223c9c3c70762) (w 0x2a45e648018246 0x178e05c85e29017 0x25c240ec5811761 0x160c2fc482585ca)) (q (w 0x11e4d180468bf3 0x4ca0c9c2790325 0x141c37a4133845e 0x1bd623e89ae845f) (w 0x1bea3d5c4570f55 0xb8c03f488384f2 0x8ce28c823280ff 0x1542323c2790c8d)))))) (q (q (q (q (w 0xadc2f04551878e 0x153e094854e8bc3 0x8e2268c27909a1 0x9e44de42399346) (w 0xcde14f83369123 0x17222a7c2790a9d 0xbe420245c984f2 0xf340218c2c880b)) (q (w 0x24942e9854e916f 0x137e26f8a8c8a9f 0x13a22e9c3bb0769 0x22dc1a644e9969a) (w 0xe541ae48b78692 0xf6c61348bf819a 0x231631b8b329183 0x2d0a47cc3df0961))) (q (q (w 0x13fc37548fd824e 0xdc3e1490f897e 0x70a302c5050c0a 0xa6c313491183ea) (w 0x26143424295852a 0xa6e21088fb07e2 0x92a48cc38d0625 0x15ec5eb4225844a)) (q (w 0xc5c29c82b509f6 0x227421285c30b8e 0x170a2bdc595110a 0xa421241d983b2) (w 0xfdc24b402984d6 0x3c00982e89263 0x17d24a2c30f06fa 0x17d61a8834f05ea)))) (q (q (q (w 0xb8e17182e5083d 0x282a172c5d518c5 0x108220fc5a307a2 0x25c623f85d587e2) (w 0x268c2e885f10131 0x15642988a248133 0x1a1463b83cd0ab6 0x26400e82488a63)) (q (w 0x17c61f984208ba3 0x50c4c649858132 0x27c36349898576 0x3440f686289317) (w 0x13441f9898f15d2 0x1bdc4e582230ed2 0x1c0c2f4878d0396 0x88c57888ff0b3e))) (q (w 0x3462cf87031396 0x88c57884d509a1 0x1c1c0c0825089ab 0x22404785dc8303) (w 0x9c44094295852a 0x4e3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,28317776298905680239081928889019481727974089310212),(2,8120885333),(3,66498779337645890406162580),(4,1035947774888738918),(5,1491011),(7,119860593524871),(9,119860593524883),(10,85771705958428),(11,8121000028),(12,1040433780048076967),(17,11274756136),(20,846844682090599971607034609671),(21,202326179414096),(22,92915846799445),(23,126458200178887),(28,1878054926522138643),(35,2656412220204165152772),(45,8117490733720444027025),(46,761166616981053492),(48,15099961385),(54,1153014424212332701),(55,860283745827127432),(60,3468402264857574449207),(61,1153022121263513757),(63,262474119257666047147497807878),(65,13490266133),(75,981897982156111924),(76,3099179116718851145732),(77,12080898100),(80,1098981675319402643),(82,9002970490152766840979),(86,486435494503555101),(87,963869838073380998),(99,1008928926708981966),(101,73752924623199418436657316),(104,20106723587086355906489373778774401044),(106,616563963369094323334083297414),(108,120960709206197),(109,3481957),(111,208919893549085),(112,210010882039847),(114,73753035317191154599559368),(117,85837312131222542831747084),(118,8154397711225463095432),(119,136904298799161),(123,74357498236005667501949096),(127,436879402572439578),(128,140752589668433),(129,12101424440460393652241),(135,1585320400853245984),(136,1585320401323090000),(137,15906611372),(138,9076843046387410387110),(139,218259904036963),(149,13134536697925339521029),(150,8560329705974398263431),(151,1121530463003271337),(152,98966718021684),(153,9002826355171669549204),(156,12080021534),(157,98967590600869),(158,125355869667493),(159,125356406571173),(162,8449514108801221148808),(164,215426352508435134311181918215),(166,13208364209364596613161),(167,463901551636160559),(168,77379738718807581713547292),(169,3800421137435886804999),(170,454916894383292489),(171,32038784983802034472189980),(172,23019184222),(173,123159597981865),(175,8560316169883661680776),(178,1040435979809603759),(180,195719848296484),(181,1108020211259728038),(182,1013431426018943123),(184,8539926918379562255679575762018345),(186,15100870713),(187,210012559884319),(192,69292256807204660901575868386531156004),(194,1108016912255041711),(199,136904567431337),(200,227056064143447),(201,3800484172986658979881),(203,1585320401323089993),(204,8486213898728450465847),(211,125906229543069),(212,15033171998),(214,981897982156013608),(215,1769972931565568044),(219,1396182408629755942),(222,1153058405146722376),(224,9003074085041039228965),(225,102266259734690),(227,208913987674157),(235,17181409343),(236,14094357434427549212711),(237,1026941673467609245),(238,8560320690527531335848),(240,56631359103049),(241,1941645),(244,905320293467472036),(249,77380439965325850861543593),(253,140754199961781),(257,1153021021282099345),(259,9445570729839324053663),(261,1387141124581662756),(269,918831641232810125),(274,11363464597822077575188),(277,115461603283169070765817908),(278,105015642783906),(279,1040442027324833961),(281,4021795574920528740398),(284,465557787601701690339607775090000051453956),(286,210031417851951),(288,2150145887743171664255145149112326),(289,3579091739247060221960),(297,436896998315597879),(299,3800358080443094016008),(300,103366241058964),(301,135802303979684),(304,17180385341),(306,92368036757534),(310,981897982155915292),(312,66524144902175),(313,136904701550793),(314,71952842179402821453504649118878179348),(315,24763998268),(320,75264118773201901591314632),(323,15975159623998677336090),(325,9261364528668149719208),(330,262463237855265752723526688774),(333,59157582658987022389330033718520725508),(337,1477295581642129416),(339,3210116305583805448223),(340,136904701649065),(344,3481969),(353,262470492295739760873408970758),(354,105014904504479),(357,1612349146651205702),(359,8265136760400591290517),(360,16644300920),(367,9798991939),(368,103064911073761410653954068),(369,188022797295683),(370,402911271430115097865436629261560192221188),(371,92369647484968),(372,108312768168070),(373,109412279795846),(374,116009349562502),(375,15234908294),(377,1657381293090275375),(381,25636093999),(383,9187527986387922763828),(384,15386422082203537784882),(385,140752589652175),(386,11953940561512800755716),(387,11953940565911115702276),(392,981896882443313287),(393,125358017413317),(394,8486321982370728190006),(402,12027664488512367419431),(403,16040648895),(404,12027736550504854511622),(411,229253879078941),(412,963883583378350214),(413,14295670920),(414,208914457780309),(417,70126110063690805182537894),(421,75264155684704446714396840),(427,3579091739247999860768),(428,59380540620860),(429,70126110207823587592184006),(434,140754200338601),(435,990878239617548349),(436,1153018272503029917),(437,15053020595190753755202),(439,112710814679174),(441,115767265224433358701264951),(442,113810326306950),(443,125353318973470),(444,120407396073606),(445,3984951634066867372105),(446,119860593524899),(448,454914145604223049),(452,9187519006128716759137),(458,125359158239381),(459,4058770132809982533705),(462,12616982577),(463,1121517267924459668),(465,202317387915335),(471,1022653928924204386568060395590),(472,227054990254153),(474,117661570236615),(480,16846110906),(489,66526963753022),(492,136904567349449),(499,89464237146016167670128648),(514,12544240880419607224340),(518,1044945627757707433),(519,99515802632276),(521,120960574849172),(525,1130537661654278292),(527,4464548966683512340512),(537,2150173130585244568318257590927387),(538,1531276106215890964),(539,12101482989454908506180),(542,1697891148137685042),(545,544988887400448032),(549,224307217989731),(564,959379434061930644),(586,463922444504809542),(593,106389051217826614903824401),(606,9187550532977523703905),(609,1121523865865715808),(610,136905574113449),(611,12101555047048946434116),(614,1013431976714641553),(616,51509734935509093791522631834990166022),(617,1049450876786745509),(618,6287809440369688638746682680713234),(620,1062977070777794724),(621,1112516666678870180),(623,9187491958685784670262),(625,463918595744276488),(628,1400676115538296870),(630,1121523314164293729),(634,188022998622293),(636,125906229469331),(651,1657384041668223024),(655,671102868958666805),(656,30528956037008634526957641),(657,56631157776457),(658,16077700082177641593341194530323416975217707548710),(664,8032745358954830512807285652668457),(666,16643981342),(667,15906472108),(670,794719),(677,16040706222),(679,128463605808585524549951529),(680,47834058006536),(689,1121517267924459677),(699,1396149973103861813),(701,15238051037014467002455),(715,227054990057503),(723,1031445275242807497),(724,1153058410315161769),(727,17181909224),(728,12950091770787864870978),(729,136904768676053),(740,3800452651637692342313),(741,3800452665382795722790),(744,51176981708695699478412488375395303430),(745,131406002454727),(746,188022797328471),(747,1787965337157812228),(748,9187541525778134745284),(749,1751958533056086060),(750,1823994134176776196),(751,1842008532686258180),(752,495449840583925815),(753,1302582),(754,27985281116),(755,53332153114694),(756,3547445),(757,3514711),(758,1585320401457291296),(759,3547409),(760,188022797295635),(761,9445759841431925784592),(762,3657466509065925752195006043365936717879115780),(763,12148048029),(764,9445854490153905987752),(765,3547421),(766,109960155955230),(769,3318049),(770,75264155684703896891482281),(771,140752589668445),(772,15348145979623324852294),(773,29319919527919614859403281),(774,9003056068993060798660),(775,1008859098928291895),(776,3252519),(778,274854728576330451827911147564),(781,31132127503573660157157412),(782,14056914439506230026281),(783,3547433),(784,103915996954786),(785,15384863813639971684378),(786,1783483730447679532),(787,1819512527466643500),(788,1842030525603495980),(791,14352044320389790793794),(792,14499618272979467206722),(793,14942340130748496445506),(795,3416373),(796,3121461),(798,30528513261097222461005853),(799,117111142907997),(800,117111478624413),(802,28320028682337508678691518389562446032733313581062),(803,11474338740137988890665),(804,262471398990104467996261335084),(805,9150404802561591402581),(806,604185166369090540742127165588),(807,92368910041128),(808,1585320401322614801),(809,15385007946422381330458),(810,136905708314793),(811,11811676221),(812,92367097372725),(813,53332153114644),(815,103915527094429),(816,846763051944411229),(817,1153022121733275805),(819,3252549),(820,1026937826452086931),(822,3252551),(823,262460819450183661710485979152),(824,17181409329),(825,136904701649109),(828,544994933439070225),(829,3481929),(830,3514697),(832,959377233696587923),(833,229254953082957),(834,14610298737421724516418),(835,229254751731762),(836,9798991979),(837,92368775725096),(838,210013633568799),(840,6715371495402135420959),(841,29319919527918515348176916),(842,1044937379474096264),(843,3121529),(845,140754200354985),(847,210562785665106),(849,16040648878),(850,1031445275242733716),(851,125354124558436),(852,109960961769544),(855,13490266260),(856,116558031536212),(861,3514721),(862,66526627987512),(864,117657543163990),(865,100065357119542),(866,126453636186214),(867,123155101302880),(869,16711999717),(870,486428896494166033),(871,8120926268),(874,140750240473255),(876,125356607602788),(877,135802303979668),(878,990909028157898886),(879,1616823056242982950),(880,98965845491764),(884,32644797613768524266119209),(885,8560320698775009566884),(886,13423272008),(887,227055728476210),(888,80274013601808),(889,127554691555400),(890,193520556302353),(893,3800484173536549052457),(894,136905574113481),(898,13134568224770857803817),(901,1153056756819443887),(902,419245489656327940694835022079388746301444),(907,463918594066268191),(908,419245489656327940694835022079390155702278),(916,1153049059701104804),(917,9003038028203050729620),(921,5771878455),(922,1117012568181407864),(929,73752887702699021317013704),(932,3800466176182281904190),(937,27716804702),(938,16644497528),(945,981897982156275784),(946,117107921231941),(953,66526627930141),(954,3800421132487144644616),(962,13209409044479287418887),(964,1932097572630618185),(966,11363739317949035880468),(968,93091014622876103306788905),(969,47834058006576),(970,454896551471783977),(972,8560329705973257527462),(973,15975344269384107860009),(975,56631359103061),(977,15237433991081576816678),(979,250093509127236798688449036308),(981,382838957098115092),(983,11437256077716543168550),(985,886458763938100011655152197670),(987,197379518496871),(988,108211478923908318638039113),(993,8560329705973257527465),(1001,1603338098971156521),(1005,1950092727270432818),(1013,202316515500080),(1015,125908377215123),(1016,1724912745901908018),(1024,93089501971846011145265193),(1026,188573157204038),(1027,544983387359059999),(1028,9003074083391570214949),(1029,86321663098964),(1031,1396182409099534389),(1033,1396182408629755935),(1034,495452590369857609),(1035,544968543952085012),(1036,136905708437729),(1037,125906632220841),(1038,140754200355045),(1039,959359089606967336),(1040,8486403092793753395252),(1042,32039670540121858879045636),(1049,210013633912911),(1056,1531279404750774345),(1062,1153018273174143135),(1067,89462835193463816898027528),(1071,17613609726801645310645872814238875652),(1074,208914457813083),(1077,210013029785671),(1078,12618036868861838114889),(1079,12618036870511105556559),(1080,495443793135665183),(1081,210013029589023),(1082,188022797295701),(1083,959370086871089300),(1084,62644818754065449564296782821318008902),(1085,454914145604149284),(1086,3416421),(1087,4058770140507771895876),(1088,108313439240333),(1089,463926290647785513),(1090,3383639),(1091,3383607),(1092,210013230915615),(1093,3416445),(1094,3121505),(1095,486442092378947664),(1096,11437445230550093045801),(1097,25636429886),(1098,23019110462),(1099,188022797295667),(1100,1531274456680013844),(1101,463918596079820838),(1102,3383679),(1103,3137917),(1104,51683221028924),(1105,414378998635135007),(1106,117112082825397),(1107,1121506819946389668),(1108,3121521),(1109,60480388038736),(1110,544987235716882463),(1111,66526762221624),(1112,1026940575633997924),(1113,136905574064311),(1114,210013633912919),(1115,446468079496825419239521376290528559251462),(1116,3137889),(1117,4058747620860099223622),(1118,140754200109225),(1119,8412710707491904209032),(1120,1013430876330598559),(1121,3416405),(1122,126034501646439364973371412),(1123,73753182891143743537709225),(1124,11363739315200122454036),(1125,15827743316089871400992),(1126,3449173),(1127,120960574963893),(1128,56631627317286),(1129,81919253839900),(1130,102266461036706),(1131,990909029768831124),(1132,756686656652083240),(1133,900801844728102964),(1134,210563859578960),(1135,3023207),(1136,819737051435286580),(1137,136905574121655),(1138,1116974629257904180),(1139,12581134368566422183977),(1140,262470492037476332793191841836),(1141,140754200461527),(1142,9445831954007585374280),(1143,140754200461495),(1144,89464237146016167670128678),(1145,1098995419684708499),(1146,9003038045797384519828),(1147,1121531563521679529),(1148,1013431976714690705),(1149,119998505593084561551015940),(1150,49187399125022055856724755891525566469),(1151,544965795038658580),(1152,1540287703248683081),(1153,126455917699124),(1154,29319919527915764756774943),(1155,1098981675453816980),(1156,8560316187477995470984),(1157,136349240836216),(1158,12580949705037439189012),(1159,1040457422299799716),(1160,860289795288826018),(1161,30528992889958886600376340),(1162,544969643530838069),(1163,3514709),(1164,125358352957637),(1165,3449209),(1166,1612345298226176073),(1167,140754200338633),(1168,136904298651829),(1169,53329870970909),(1170,3383655),(1171,208914457518133),(1172,1153010575720292497),(1173,60479448416304),(1174,60479918030896),(1175,2793593),(1176,8228211744306867323038),(1177,1720563079983022159),(1178,86871217586206),(1179,1761310),(1180,64078824472298022133989436),(1181,704542),(1182,14227767326),(1183,14429741110),(1184,1026899886588960809),(1185,423388948346871828),(1186,1031444175731146949),(1187,20737392700),(1188,208913719271453),(1189,1212425),(1190,106389051217826614903808017),(1191,136905708339413),(1192,25503178812),(1193,56631627333692),(1194,1153025970359517329),(1195,126458065182804),(1196,544992186069606473),(1197,1603340847750471748),(1198,33551491928950896100589612),(1199,3578920581019199635485),(1200,1098995421161226333),(1201,3449175),(1202,1044931881915957383),(1203,63140520562491190380812954459311554604),(1204,3449161),(1205,544988887534608416),(1206,3468267139824309649446),(1207,1896059428487610376),(1208,22951977047),(1209,544988887534264349),(1210,1153024870982107281),(1211,959382732328419462),(1212,1212551),(1213,32643948860874751408914468),(1214,486442092378849357),(1215,27985150012),(1216,23690182716),(1217,11363464596172743024676),(1218,846779399838072838405339791364),(1219,1540284404713799750),(1220,11437233557519181668393),(1221,1008923424519667808),(1222,11437260579666835972134),(1223,1396146674501730323),(1224,436900847075967008),(1225,454910296508039204),(1226,1878056576460955716),(1227,1724931989905834064),(1228,436899746758975519),(1229,12544222866021097578525),(1230,3468240117676453969951),(1231,3578920582118711279647),(1232,125356540272694),(1233,67),(1234,436900847075950624),(1235,1544788004811014176),(1236,170980367065158),(1237,26297162157929036849233958),(1238,102266460979345),(1239,1585320401456848913),(1240,8523364145387318870070),(1241,12544240884268099321929),(1245,229253879316557),(1247,125357748232264),(1248,8412616116498780954676),(1249,8412616117598292582454),(1251,100617394241588),(1253,3547447),(1254,1477220814515478536),(1256,125356406054964),(1258,210019338813550),(1259,1477234008990990344),(1260,1026930671908069381),(1261,1013429776953188487),(1262,382836758209249309),(1263,117110136520868),(1265,414377900465684500),(1266,486439342995816468),(1267,59380540882992),(1268,136904768807125),(1269,4058720595962860273696),(1271,136904701649097),(1272,109960827248721),(1273,12752126013),(1274,12618036870511105581135),(1275,1396146674501853222),(1276,954849988931477588),(1277,1098995421160382485),(1278,900818888030822452),(1279,414378998500876319),(1280,27985223772),(1281,89464237146016167200342024),(1282,936845489248256009),(1283,963862685744357416),(1284,28723347516),(1286,140754200207543),(1287,12282298408),(1288,25502195804),(1289,3578920582118912606239),(1290,25501802541),(1291,1855527031841275972),(1292,1121500773102297223),(1293,136905708339381),(1294,59379936518185),(1295,9003056068993060806820),(1297,75566940623001156505231541),(1299,12282396724),(1300,1153018273308360861),(1301,15200572027032037662761),(1302,391859900852183060),(1303,47834460495901),(1305,3210116307782828548125),(1306,1204360),(1307,74357129206533206764601396),(1308,1860047126156468294),(1310,1531271707766267924),(1312,1477220814649696264),(1313,25636429918),(1315,3137895),(1316,140754200477909),(1317,136905708282069),(1318,1121523316177813670),(1319,136905574064343),(1320,136904298913973),(1321,3121509),(1322,3449191),(1323,9076811512392852299974),(1324,1026937825176993960),(1325,3137657),(1326,1477234008990973960),(1328,9003074083391569952837),(1329,9187509987384724340872),(1330,382851052330000404),(1333,103366240018453),(1335,227055460081734),(1337,56631627333680),(1340,202324166148144),(1341,56631627218982),(1342,262474421378404452066816032809),(1344,756658066396815389),(1346,210012559826975),(1348,117111478722729),(1349,25502195772),(1350,16712007905),(1352,1153045214430601417),(1353,3449189),(1354,196825936879717),(1356,1711570175923159117),(1357,8412535051706494820393),(1358,1031441426750709908),(1359,114906347847728),(1360,3481959),(1363,1612345298225913897),(1364,59379936641084),(1365,202315508604967),(1366,25300942925),(1367,486440442171736112),(1368,25637150814),(1369,66526762426450),(1371,15053020599039849799746),(1372,936859236700323909),(1374,8120942654),(1375,74357424264358147099312296),(1378,66526292459551),(1379,47834460512287),(1380,117659019452456),(1382,1116992766971650089),(1383,117658348167263),(1384,14295728309),(1385,59379802570800),(1386,5030646720144626139966433471561894),(1388,954852739320872989),(1389,8781690634858913120422),(1390,614082336981598615543138738205),(1391,1531270608053510173),(1392,103915929854108),(1394,544979540276445192),(1395,125356205211813),(1397,1396161518378614839),(1399,123709823778911),(1400,11437233557518980292615),(1401,15906472125),(1402,196819494412358),(1404,210013029621791),(1405,24696938576),(1406,66526292402207),(1408,136904567234743),(1410,136354475770032),(1411,229254953181269),(1412,17614096554156082120650568836170743836),(1413,27985223740),(1414,208913383776285),(1415,25635987503),(1417,229254013558861),(1418,195720251220004),(1419,93693817303195487094300710),(1420,25502244956),(1423,959376683940782227),(1425,1603340847884836932),(1426,1603336998922854436),(1427,25636462686),(1430,12101501004952929615880),(1432,10920724715757725982725),(1434,128104447385748),(1435,544991085953720361),(1436,4464364293807875063816),(1438,24093073464),(1439,981902380337037398),(1440,29319919473868721810046984),(1441,6004321182253668927816248772853766),(1442,1715930838434857028),(1443,544987235649757215),(1447,14942340134597927993410),(1448,14610298741271156064322),(1450,134153036538019),(1452,959366236432547868),(1454,9445687828371732676624),(1455,134152566628380),(1456,609136625549358428175966994566),(1457,29319919527918515347783700),(1458,495449291633688608),(1460,1603336999258398793),(1462,981901280825409620),(1464,25703448636),(1466,436900845062627357),(1467,11275591720),(1468,1585320401457348681),(1469,227055460081749),(1471,756684461185761320),(1472,62871669684270893469147278),(1473,1153045214564835529),(1474,1153045213558153375),(1475,59380540866640),(1476,56631627579472),(1479,1121513419298078868),(1480,11274731560),(1481,210014103625815),(1483,9003038044695926472852),(1484,25703522396),(1485,118208775372840),(1487,118208774602782),(1488,262472003526792244406432153644),(1489,950370033166598281),(1490,136905708314825),(1491,3375225),(1492,1121526065091354820),(1493,103910761865254),(1494,9003042553245503996105),(1495,1121527164602982497),(1497,25636356175),(1498,195719982784580),(1499,59380540883024),(1500,1098999269787607236),(1503,12544240884268099248148),(1504,1603340847884836900),(1505,53332421566496),(1506,66527835963448),(1508,136904298971356),(1509,262470492037476332793527459884),(1512,16040706225),(1513,15089819494550180372486),(1514,136904298799273),(1515,1040435979809603750),(1516,1031427680908943508),(1517,123709958094929),(1520,1031445275242733749),(1521,27918278712),(1522,206716306645045),(1523,589329584920792348176835461254),(1524,11363739315200122396692),(1525,140754200477877),(1526,1121524411662123108),(1529,1121532109115932726),(1530,1121530463203934262),(1531,1108007568553951367),(1532,1098995421161300116),(1533,1035920832222511120),(1535,1121499673456427156),(1536,1873531533605134386),(1537,66527232278596),(1539,17180385329),(1540,1013427027905642644),(1541,11363446580124630360084),(1542,8560329692229227577479),(1543,1878054926186635317),(1544,1121518367436087431),(1545,11342610567),(1547,11363464596172743024660),(1548,229254684647484),(1550,1098999269652856979),(1551,8412679160296561352741),(1553,208913383727149),(1554,12986944728737324982289),(1556,1657385142522028080),(1557,1008926177124515936),(1559,1585320401322639391),(1560,12101455969506814402628),(1563,206716306628649),(1564,130881457479341079869710374),(1565,93091014604860055328464916),(1567,66527701991480),(1569,2150173130585465956269840052797468),(1570,74357498236005667501957255),(1571,1098994319703179412),(1573,25300926543),(1574,1031442526463664276),(1575,12101555048698482335814),(1576,140754200223925),(1581,3726679198787327926313),(1583,210014103674967),(1584,227056332455986),(1586,140750106321055),(1587,12101455965657785245703),(1588,210013029621815),(1590,210013029638203),(1591,262474119626695511910847709250),(1596,14610298739071461736514),(1598,135252682399907),(1599,93089354384378223936118804),(1600,123157584019486),(1601,123151745204254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba383c52714c1 0xfdc20845f98bf2 0xaf44d485768ed3 0x6c40da82cc9353) (w 0x26d613c8022836b 0x2fca4c3c561130d 0x157427449b78b22 0x1c12274c9ab04d6)) (q (w 0xc7453749b985e2 0x26a624289a8937b 0x2a324e2c37d05d9 0xdcc2e349c98a12) (w 0x273e15e8373912a 0x2bc42f882b70c89 0x191659385c70446 0x1ce03981df1701))) (q (q (w 0x10820efc0b90efd 0x2d543c749d387d2 0x10c17e8a5c93c3 0xc46188835c93db) (w 0x1d82505c7530ded 0x2a42094a218152 0x2d0c1068bca944b 0x10c52e80210316)) (q (w 0x148c1f985c70bbe 0x184e319861306d6 0x137426c84bf0a25 0x62c17885270242) (w 0x84402281030ab6 0x39c40b4103867e 0x174440b40e781d2 0xa6e18c829a8a27)))) (q (q (q (w 0x144a2e8c0b90f01 0x143437545138446 0x28ee51c86f69463 0x28fe13e8b3d0299) (w 0x2562522c0a9000d 0x24743ce4a5d890a 0x2986575890094bf 0x299e18e853b1471)) (q (w 0x1092505ca0b0b35 0x234c066429b8536 0x29b64bc86a894d3 0x26524e7c485139d) (w 0xf4457d499585f2 0x1e9c2b0891294df 0x16723d3c12905f2 0xfd421546978d2e))) (q (q (w 0x29c62b5842a9227 0x269253ac50309e1 0x50c42f4a77853e 0x29fe0ee841090bf) (w 0x2a2a47cc49311f1 0x14a42aa4a838e12 0x92c31c85bc950f 0x16f614f809308ae)) (q (w 0x2436049890d15bd 0x18320fcc1f90da9 0x15fa36ac5650ae2 0x5aa547c11d023e) (w 0xcac215416b8aca 0x2a5e17c8b228657 0x2b52195c48f0655 0x2e0a551c3170a72))))) (q (q (q (q (w 0x15c0664aa5891e 0xaf421e8be4956b 0x1594538443d8446 0x1c6c0b8871c94e3) (w 0x12ec521853b13ce 0x1443ee41718a52 0x2c43784abb8e5e 0x25e42fe80510e4e)) (q (w 0x118c20845fd819a 0xa744004727928a 0x8cc21884209003 0x171c634854103e2) (w 0x10c644e88850b86 0xbec313822904d1 0x120c2178bcb0c66 0x227438189cb0862))) (q (q (w 0x14bc1c5859f0dee 0xe0c0e588e88717 0x55a0e5c55b0306 0x72c10688e908b2) (w 0xbac176842a8397 0x10be1ea81028707 0x10c605980bd0d61 0x2b061f8847f10d9)) (q (w 0x21c2bc880904a1 0x110429386a5175a 0xc342c385bb0b72 0x1e9c2ae84049013) (w 0x46c08f84f68f4f 0x2b0e3d285930662 0x6cc117853b0d89 0x2b2e0df800d0022)))) (q (q (q (w 0x2b5608f811b15b5 0x2b5e26b830b0a6d 0x1b0a56dc50b0f59 0xe245264ae38182) (w 0x10da1c4c1b90236 0x16c42444437870e 0x16c61988ad48913 0x277a526c0050f41)) (q (w 0xc4a56ac119023a 0xbe43534ae997f2 0x195e32b889295db 0x5257bcc0b0029) (w 0x202c57b4aff853e 0x2bde0068011010e 0x2a3437981e10f51 0x2f242208a109607))) (q (q (w 0x1ea445d888b08de 0x78429d831d0dae 0x1a9c35484bb14be 0x1eec581850b0a1e) (w 0x34008827b136a 0x15cc5748b8e9177 0x1e2c524850b15ee 0x1ea40a586350b9a)) (q (w 0xc740f084e91472 0x14ec1fd8223067e 0x1b7c5534a5f8b06 0x143c353868b0296) (w 0x4452f879d0a12 0x109236fc223001a 0x1aa418e8a390b82 0x2bdc0a5878b0d5e)))))) (q (q (q (q (q (w 0x17a4442826904d6 0x168438186f71396 0x3400886df1216 0x24ec45d83fb0446) (w 0xec52086f08dbf 0x67c34a831d043a 0x9ac0a5878b0de6 0x1c0c38089cb0cfa)) (q (w 0x46400680110b42 0x1eb2520c1bf0236 0x148c441879d0dd6 0x1ea458184770d16) (w 0x1b7c52087bb151a 0x46400680111176 0x1b7e49d8223023e 0x14242d68ad709b5))) (q (q (w 0xc743d6879d0b02 0x6cc13589ab0c8e 0xfac111811f0232 0x1bec35346478296) (w 0x44323868a8dd7 0x24ec36f87a1001a 0xcfc28786f28df7 0x22ee3da802c8de7)) (q (w 0x24ec45d89b50df5 0x143dd86df0f42 0x1b7e49d86df0f42 0x4434589b50c8d) (w 0x2662323c8bb001a 0x22ee22686fb87a2 0x4400686f30d52 0x13c4e686f09357)))) (q (q (q (w 0x290600680110076 0x1154020803d1049 0x1bc42028409139a 0x674066821d010e) (w 0x1b4433e89171482 0x1a9c29482f9152e 0x26ac3d485cd0b52 0x46c08c86f30d52)) (q (w 0x191c360858f0f6a 0xf600680110dbe 0x23ac2e6899f0f51 0x16a42c086ea8b53) (w 0xf434589b50296 0x3400886470d82 0x2a1201ec6df0446 0x16a44e587a50e46))) (q (q (w 0x1a2c4da814b1122 0xaf4111800d0022 0x202c1cf45a98b06 0x7843a584410d82) (w 0x17343d489230df6 0x1ac42d486f30d52 0x1092323c011001a 0x121418e86a7100a)) (q (w 0x23ac2d787a50a16 0x16a437986a90c8e 0x4401e86b10b06 0x1b7a01ec6df001a) (w 0x4401e890b04e2 0x118c548403d801a 0x1c845588c7c8b53 0xc742c884250bd6))))) (q (q (q (q (w 0x1a9a2f5c0c10f4a 0x1bcc580868b02e2 0x24d424285eb0f3a 0x1b0c06087a50bc6) (w 0x24b22f5c011001a 0x1a9c0ce8647840a 0x196451880551596 0xad449a8485115e)) (q (w 0x46c08c8c7d0bc6 0x1b0c06087a5023e 0x7a20cec011001a 0x5c44f3878b040a) (w 0x7a608d81190a52 0x7a424285e30ed5 0x4436180c10f4a 0x44c26e41e9801a))) (q (q (w 0x7a43d6830d175a 0x6cc0ce85650ae6 0x14358811f0232 0x242c36180c10f4a) (w 0x44e00680110bd6 0xb240cec1771269 0x7a60068011056a 0x178c4ac84851269)) (q (w 0x17ac48581130d52 0xf436180c10f4a 0x24ea01ec00d0022 0x1b0406086c30d1a) (w 0x4644ef87a1000a 0x296c008800d023a 0x1bae01e86df8f1e 0x17346288a2d0f49)))) (q (q (q (w 0x21c4ef87a116be 0xa4c08c811d04be 0x1bac3dd858513c2 0xf0237dc03d0f1e) (w 0x1374547853706e2 0xbc41f487ad0b1e 0x10242018bbf0d82 0x37c38788cd1132)) (q (w 0x46400680110366 0x115c2c281bf023e 0x2d7c4f087a1010e 0x1eec2c2825f13be) (w 0xf43c7811d0dd6 0x2a9c35348058232 0x317c360893f07b2 0x37c3848925113a))) (q (q (w 0x1e74379868b0a76 0x278437d87a9100a 0x1bac3dd858516be 0xf43c789df0f42) (w 0x464006811d0022 0x170c44f80de807b 0x16143d08b5f13c2 0x46408e878f13be)) (q (w 0xacc4fa880a81bf 0x24dc16b85fd0f4a 0x1b8c2ac82050422 0x1d4c15e82b502b2) (w 0x37c11d81130b92 0x6cc379868b0792 0x1e740df800d0022 0x37e01e847b0a8a))))))) (q (q (q (q (q (q (w 0x167437b889d0b85 0x151408982b384f6 0x242c36f803d08f6 0x1e74006801101be) (w 0x1bdc44e883281bf 0x2eda089c03d0b36 0x160428584d70a4e 0x534165878b0f5a)) (q (w 0x170a375c11f0232 0x17ac3758aa10e3e 0x151423d81130f76 0xf406f83c50636) (w 0x2a8438f8a4281bf 0xb2c56d878a8227 0x121c49d46eb829a 0x44c37546fb8906))) (q (q (w 0x1bec2a2831b151a 0x17ac01e80df0f52 0x16145d589e08227 0x14a40a586e90f1e) (w 0x247c34581750d4e 0x17ac089879d0de6 0x1ea400680110b9a 0x1ccc13440df81be)) (q (w 0xc6e52d85c28227 0x1bec15945eb8906 0x17ac36080c10d86 0x37c48585450dbe) (w 0xf601e800d0022 0x14dc08f8119143d 0x78436240df89ae 0x3408e801117ae)))) (q (q (q (w 0xace06087a50236 0x24d423e82b51579 0x4400682b30592 0x1c744b1829a8bd7) (w 0x19d436489ed0b8e 0xe242bd868b0d4e 0x1e9429187b10c0a 0x11f42f587bb127e)) (q (w 0xacc15a82c9126a 0x46c00680110d86 0xcfc3da8797023e 0xae01584fa8567) (w 0xf4408f811b0b1a 0xb242cd890a8593 0x1be434287b10a56 0xc5c18e83190dca))) (q (q (w 0x109447d887d07e2 0x34008829b0842 0x2812295c7b50f2e 0xce41d989d7077a) (w 0x84416486f1062e 0x1a2c294855b040a 0x46c006801101aa 0x10741e8833f023e)) (q (w 0x1eec35082b10cf6 0x35644286f70b36 0x35419cc03d0d89 0xb2206ac00d0022) (w 0x13243dd887d0dca 0xbf43d885291806 0x14ac2ae8317063a 0x35606a8421084a))))) (q (q (q (q (w 0x3400883890671 0x37a164c0d50f5a 0x37e08f81190366 0x1404345827d0c25) (w 0xc6418f845101be 0x1ec41f884250942 0x221444e867d0d76 0x1c044ac8ab30c3e)) (q (w 0x1e5c2cd87030dee 0x161c15983d10f6a 0xb2448580050d62 0x3543d6800d0022) (w 0x37e226852081ab 0x1b8440580e70029 0x128422080d9082a 0x166c4b587010d76))) (q (q (w 0x1ac41fa82b307a2 0x3400880d50d82 0x44358858701b3 0x113425040e7801a) (w 0x39c2cd87010d76 0x265437c40e787a2 0x4407386a70b36 0x5bc10942b3801a)) (q (w 0x2f9c1a7851500d2 0x1ec41d083ab0c5a 0x249c4ae88e9035e 0x154c0e381eb0a72) (w 0x114422285290ab6 0x47c08d858b0dc2 0xf4419f87b50f2e 0x36400680110d4e)))) (q (q (q (w 0xac425082b30d62 0x1bfc445867d0d76 0x166c4b586f90e02 0x441e8859901ce) (w 0x1b2c3d84069801a 0x36603487bb007a 0x1d0a06fc3d101bd 0x2a3c1e083710876)) (q (w 0x37c35883f50b06 0x1eec2c780d90d4e 0x4406a86c100d2 0x14f419f81bf001a) (w 0x34008833880d3 0x36615b85c481ab 0x16da073c2bb0465 0x163408a41c78a5a))) (q (q (w 0x46c01e87b10a06 0x1392159c1b9023e 0x2892164c4e7064a 0x1ac42f282f10882) (w 0x8bc3458b370e0a 0x6fc0d9803d0f62 0x21f42948011001a 0x243c5268ac2864b)) (q (w 0x1d2a19cc11909fe 0x168c37c829f064a 0xa4c12c86e10cb2 0xce435380870232) (w 0x1ec40df81b3045e 0x1a43ce890b007a 0x1e52192c00d0022 0x113400b43718cb2)))))) (q (q (q (q (q (w 0xdc43c789df0f42 0x1a2c19c86a7064a 0x6cc01e87b1045e 0x1e740df8119023a) (w 0x34008890b00d2 0xe2622285b6864b 0x1eb401e83390f61 0x4448580690f3a)) (q (w 0x23145f14339801a 0x9f457143b38cb2 0x11340028c3f0d82 0xecc3c789df0f42) (w 0xf43d8822f0d16 0x3408e80110366 0xce429481bf0232 0x34008890b064a))) (q (q (w 0x18ea0dfc0690f3a 0x6fa117c6350a9e 0x1a6034879d0566 0x8341d183cd12cd) (w 0x62c1a6835103ce 0x21c066803b1406 0x1ed43cb88410f4e 0x19f4369861f0252)) (q (w 0x36c388887d0dca 0x14a438286d1122e 0x1a43d4806105f2 0x1e842d585850dc2) (w 0xf43d8858d1492 0x1ea415986a90b9a 0x3400886a700d2 0x2a3428287b0837f)))) (q (q (q (w 0x1ea40df878b007a 0x119420941bf80d2 0x6fc40e80d483cf 0x6fe03487a90b9a) (w 0x14a429d82770aa9 0x6e42a585b084ef 0x6e62b585650656 0x6fc4858ad90029)) (q (w 0x2b54149800d0022 0xc9622e84b28567 0x242c0028ad50d61 0xce60068011037e) (w 0x115c2048aed0d51 0x1e8404381b90b12 0x2b5412c87b113c2 0x166c37c88c3007a))) (q (q (w 0x8ec03487a90232 0xce436082b3002a 0x3400881bf1216 0x6e408c85f68373) (w 0x46c08e8bd68373 0x227436181e983d2 0x6fc485859d0dee 0x1b12159c00d0022)) (q (w 0x1aa41c582b314ce 0x149c2c384dd061a 0x2a2c2dd85b90f5a 0x167437c86f71116) (w 0x1ed43cb811f0232 0x6fc48580050d62 0x24d208fc00d0022 0x2f5c2f182b5158a))))) (q (q (q (q (w 0x9ec01e86c30f62 0x34008811b023a 0x1bdc44e81e88237 0x6e4370811b0b3a) (w 0x3400881bf1216 0x220447c837c823b 0x3d406b84130732 0x6cc068808701f2)) (q (w 0x1dac23287b50f2e 0x13c44040d1900e 0x33407c841301eb 0x1ac423281b315ee) (w 0x3443c5800d0022 0x1ac408e86c30446 0x17a414b8293000a 0xa7c3a5859d0e06))) (q (q (w 0x6e4370811b023e 0x4400681bf1216 0x3463d880690f52 0x2e845878bdb0ab1) (w 0x14ec5218aad08de 0xac43a5846501a2 0xa7414f8297113a 0x167408f86f70dfe)) (q (w 0x1e5c00286b10236 0x1b8403487a90f6a 0x440df890b0372 0x9c449d4069801a) (w 0x1b8406086c301a3 0x242c03486c10372 0x360068011037e 0x149c0f183670b71)))) (q (q (q (w 0x46e2c7842a80d3 0x2edc08ec3410991 0x1a9c2948af50976 0x1b14287850b0d52) (w 0x24ec15e86c2823f 0x152a0d9c41d0182 0x6e627b84f103fa 0x6fe4e587231485)) (q (w 0x47a031c0630cbd 0x295413481750a0a 0x1c6c38e89cb10fa 0x1b842e382230e46) (w 0x17342378a8d18a2 0x3417682eb0236 0x31c06086c30366 0xe0c006837906ea))) (q (q (w 0xe0a063c00d0b1e 0x227444986c50b26 0x2af42cd846f0dee 0x31c48581b3001a) (w 0x104c405826c818f 0x47e2818b608237 0xb6463282b50339 0x1b0c3648293113a)) (q (w 0x1a9c44187d30f2a 0x173428185090d8a 0xdd40638b3f151a 0x184006837906de) (w 0x5414f8808833b 0x6ce3588a9d1016 0x17940f1c0870c7d 0x6cc3538529118a)))))))) (q (q (q (q (q (q (q (w 0x1be435885e91116 0xba42ce80050e06 0xdd40638b3f05da 0x6ce006837906de) (w 0x7a628485810c19 0xde40d9819d0e69 0x184006836f06ea 0x160c2328410833b)) (q (w 0xf5c108855a83fb 0x33402886f104e3 0x2c1c37289e5010e 0x7a422686a70a52) (w 0xba417786b107d6 0x67461580c7167e 0x341bc836f06ea 0xdbc1bc82ce8567))) (q (q (w 0x160c2088b8f033a 0xacc00682e905da 0x242c13f81b2833b 0xdd41bc8763033a) (w 0x10420cec00d06de 0x11d447441b38b0e 0x12a40f58451088a 0xace2a9855b0886)) (q (w 0x166c14f8b0b0df1 0x160c4858a25002a 0xba40d986a70822 0x1a9a0d9c00d05da) (w 0xd7c1e1850d1712 0xbac174805506ba 0x11040ce868b0ec6 0xde41b783750366)))) (q (q (q (w 0x141c20641b3801a 0xbac17481b30d8a 0xdbc1ba83790ec6 0x6ce0ce868b001a) (w 0xde40638005167d 0x1ac4006836f06ea 0x143c20641b38366 0x67434581b30e6a)) (q (w 0xde43b182eb05d2 0x676006836f06ea 0x11042298b590831 0x229435841b38b16) (w 0xba4167c68900ba 0xde40638b3f05da 0x1b84006836f06ea 0xba44524339833a))) (q (q (w 0x674370834185da 0x31c59f80050d62 0x341bc836f06ea 0x1b142c6811e86cf) (w 0x28443848925154e 0xce434582eb04c6 0xd9c39a81e90d4e 0xdbc1ba83790ec6)) (q (w 0x47e177800d05d2 0x7a41bec28b0781 0x8c42bf833905d2 0x1d8c2c8819d0dc2) (w 0xbb41b7837506f2 0x47c36182ef001a 0xdd41bc83670e6a 0x1b8208fc00d06de))))) (q (q (q (q (w 0xbbc0f4819d06fa 0xde43b1833905d2 0xd9e006836f06ea 0x1ac422688191855) (w 0xdd417482ed0822 0x1104006837906de 0x17840ab437d823e 0x234429d8209041a)) (q (w 0x1b1425d814b14f6 0x1a24361837d0b1a 0x1a9c19c868b033a 0x2cfc1f582ef03d2) (w 0x10443588457018e 0xdd41bc87630882 0x3417482ed06de 0x16445114339823e))) (q (q (w 0xbb417783670672 0xce60ce86e1001a 0x242c00284110d61 0xba408f84410672) (w 0xde40638b3f05da 0x47e006836f06ea 0x162c48580050d61 0x31c59f811f0b0a)) (q (w 0x341bc836f06ea 0x183208fc19d0dc2 0x8ec167419d8a16 0x31c59f82e905da) (w 0x341bc836f06ea 0xce60068340859f 0xf040dd828f157d 0x8c42bf8379059e)))) (q (q (q (w 0xbbc00682ed0b22 0x2ea445841bb8b0a 0xa2a147c5270a52 0x6ec0dc83c109fa) (w 0xbbc2c882310afe 0xb3c2c282ed05d6 0x6ee006837506f2 0x110422b81db04d9)) (q (w 0x13f435383eb06f6 0xbac177858d16c2 0xba414782cf0376 0x31c59f83390d62) (w 0x341bc836f06ea 0x52c44d428b823e 0x1a2c0dd86c30683 0x1ac414586c5059e))) (q (q (w 0x47c0638b3f0672 0x341bc837506de 0x4ec29b84dc8377 0xf444ca86088517) (w 0x133c12385b8859f 0x230c43e888b080a 0x14140dc433985f2 0x74406543678d16)) (q (w 0xad43a48c2a8197 0x2cfc51482d70b9a 0xde41b78375018e 0x6c4157811f001a) (w 0x230c56f826d0196 0x1b1414589010d3a 0x160430684fd0a16 0x1b841f582e905de)))))) (q (q (q (q (q (w 0x31c59f811f0376 0x341bc836f06ea 0x2f2449484968197 0x9b437885cd0882) (w 0x18f43668c2b10f6 0x14a417c8c5b0252 0x2cfc1f580cb0d4e 0xde41b78375018e)) (q (w 0x47c0dd86e1001a 0x2404362858d06ce 0x1a9c29483390d3a 0xbac17783eb0196) (w 0xdbc1ba80c7167e 0x1b8408f800d06f2 0x14144a740cb8376 0x7f457f41d18b1a))) (q (q (w 0x20544928c2b1506 0xbb4174853b123a 0xdbc1ba80c7167e 0x6ec370800d06f2) (w 0x1a9c08f80cb0d62 0x1ac41778583033a 0x341b782e90196 0x6740e886c4833b)) (q (w 0x1c220cec0cb0d62 0x14ec2dd871504ea 0x22c430684fd0d8a 0x1104043829f0f2a) (w 0x7f42088b8f002a 0xbb417482ef02ea 0xdbc1ba80c7167e 0x6ec370800d06f2)))) (q (q (q (w 0x1a2c06586b10b06 0x223a0cec11f033a 0x11dc362828f12c2 0x160c17682e903c2) (w 0x31c59f80cb0d62 0xdd40ce8c2b07a2 0x47c006837906de 0xa8411e88e88197)) (q (w 0x67622c84490532 0x46e22084490235 0x22942328aff0dc1 0x11c425041d18822) (w 0x30ac13ac3d103fb 0x16ec458858703a2 0xbb4174811b1422 0x1be444580050d62))) (q (q (w 0x2cfc2cd87010d76 0xde41b78375018e 0x47c065890b001a 0x166c3c487008237) (w 0xdbc1ba80c7167e 0x32c485800d06f2 0xc6421241d1823e 0x7ac15988e9093a)) (q (w 0x14a42a9855b124e 0x202c20c85870d4e 0x114c370826d142a 0x74422084510366) (w 0xba416f868907a2 0x222c00286b105da 0x1aec37b88850df2 0x166c37f82b10e02))))) (q (q (q (q (w 0xdbc1ba80c7167e 0x32c485800d06f2 0x2a2a08dc11b023e 0x2a43538015053e) (w 0x222c20884130b0e 0x2294370859b0df2 0x242c00286b105da 0xdd40638b3f0196)) (q (w 0x34174837906de 0x119457f85ba802b 0x229437080150882 0xbb4174811b1856) (w 0x1be444580050d62 0xdd40638b3f0b36 0x242c006837906de 0xa842dc40158196))) (q (q (w 0x155a063c6290466 0x32e2948a111152 0x16dc625819d1515 0x227437c888b0a52) (w 0x46e37f82b10dee 0x67605980bd0d81 0x1b020d9c0ab10ed 0x12c36041d18092)) (q (w 0x140c196835a83d7 0x2fe42698b8e84db 0x278a145c58504b2 0xa3e4a3824f0ac2) (w 0x2292157c29f1219 0x18ca159c58315d2 0x114425542df8632 0x52c4fb42ef8796)))) (q (q (q (w 0xd6e10b865e865b 0xd9e0a5831d09d1 0x10aa1b7c50f129d 0xde62c984f1077e) (w 0xdee2c9833514ad 0x1e62052c58b0149 0x204078437d897e 0xfe405240f180fa)) (q (w 0xe8e14b885e814b 0x10521d9c5cf05b1 0x2a40f343bd8152 0x25e44bb841483cf) (w 0x189a1dfc46503ce 0x11dc4d243c1969e 0xdb41db826c8797 0x1052136ca750372))) (q (q (w 0xfec220845311a6 0x10362b98a4a876f 0x29ca20cc30f1811 0xd6213bc27704c2) (w 0xb7416d8293056a 0x9de2948277040a 0x17341acc58d0fce 0x12763f2843b9496)) (q (w 0x134e03c80b90fad 0x140c3f281710fcd 0x11bc26987dd0a12 0x16bc02e87bd096a) (w 0x134e05d87e10fd2 0x1cbc48182110195 0x14241f285030fca 0xd043eb40cb8786))))))) (q (q (q (q (q (q (w 0x1f9c288858111de 0x1f743f4805d0f7a 0x13f41c087e48683 0xfac06587dd0682) (w 0x1fa42d7805d0f7a 0x32e26980bb0fc2 0x29f40a682050f6d 0x142c41087bd0683)) (q (w 0x1f9c481849d123e 0x2924477858d0fae 0x1f8406587df0b06 0x1fa43ec85af0176) (w 0xf8c1ef80968197 0x240c4108340812f 0x1fa43ec88eb0fc2 0x23bc3eb881d0fce))) (q (q (w 0x14241b287bd0b02 0x21ca1a0c5cd151a 0x173413b43e39732 0x23344d987dc893b) (w 0x28443f3870f0a06 0xfac02e87bd02e2 0x16aa269c7e90fbe 0x1f94269858306b2)) (q (w 0x12b4220846f0682 0xf8c3b74359951a 0xd043f28491095b 0xd643f0844108de) (w 0x134e06087d68923 0xd661ac87e10922 0x12b2248ca270fad 0x11bc24885cd0196)))) (q (q (q (w 0x1f7a256c3410fca 0x1f943a784570876 0x105221dc4ad0682 0xd642c180a9081a) (w 0x814557440d8876 0x10ee16c82dd056a 0x31a42e185410c91 0x264c3848125113a)) (q (w 0xf0c21d82931516 0x173428184b70fba 0x28740b887e7151a 0x10343ef852906b2) (w 0x1f9423784ad0922 0xd663ec87e90682 0x2a342e6827705fd 0x1ef417fc3410fca))) (q (q (w 0x10365e4835986b2 0x2b4c17f82110f79 0xd043f285290e5e 0xd6422084b50786) (w 0x271c16642ff881a 0xad4570828902ee 0x1c2416d82dd113a 0x14a45698a11040a)) (q (w 0xd04065876f0fca 0x117c1ac84b50786 0xd6425a82ff012e 0x1da204bc40d0882) (w 0x2d437040cb8b06 0x173404b42cd817e 0x3dc01b86e0812f 0xaa17fc57907f2))))) (q (q (q (q (w 0x1a8401b80350562 0xfe421085290dc2 0x23d41e883e90af2 0x1f944f485030fba) (w 0x1f8423c85830b1a 0x1f8c04d876f059a 0x2a742e9402b812e 0x13f425f82ff01ee)) (q (w 0x289c166802b175e 0x13142c680970fc6 0x14a4455402b8b06 0x1ef435787dc81ef) (w 0x11dc29d8171102a 0x1f9c3f080970fc6 0x2d4452142ff8056 0x25c3f143418cda))) (q (q (w 0x314061838286b3 0x272c52a87b2818b 0x1dbc05d87e08707 0x2a4c08e82ca881b) (w 0x12ec384870f124a 0x103623e840c823b 0x2274115443b88ee 0x37c25087e50d66)) (q (w 0x1f92248c3d1089a 0x222c44e8a110456 0x65c115c6b50d66 0x1f7c469802a895b) (w 0x12b43f3844d08a6 0xae04b87e303c2 0x10ec01582cd0fc1 0xae3f680970fc6)))) (q (q (q (w 0xf5c25381090271 0x234c0838138812f 0x10ee23b89428273 0x1d403883090435) (w 0xf0c01b803106ba 0x4e405484a7023e 0x334043843b0fbe 0x25c3978abb146a)) (q (w 0xb343f084770456 0xbfc3f240978fba 0x114c3ef88d30d4a 0xb3404b8441089a) (w 0xfac5b140978fba 0x25c3f1411f889a 0x1fb401587dd01de 0xcc457a87e68057))) (q (q (w 0x18743de40ef862e 0x16b43f389030a1e 0x24940778a710dfa 0x1f94294858f0e12) (w 0x140c2d7413987b2 0xc264c084a08437 0x30e438444e5889a 0x14243ee44e98e2a)) (q (w 0xe0c38e44f18fca 0x27f21c1c5c50e46 0x8cc2db8b870272 0x1f64237847308f6) (w 0x4e61c182bb056e 0x1f941ec8b790fb9 0x52c09c822b02e2 0x1f7c2b1874e8273)))))) (q (q (q (q (q (w 0x4e4220844d08a6 0x1f8440a80968273 0x1fb401581390457 0x284209cc4e11206) (w 0x1f8444583f512c2 0x25b413384770c86 0x2f2c47485830452 0xbc44e081250fbe)) (q (w 0x1f6429484c90996 0x1f743f28b690fd2 0x2a2c3d781ca84cf 0x187c37287111422) (w 0x1b4c43e80db1396 0x14a43f487d904ce 0x25ea0e5c5410fca 0x2f2a092c125041a))) (q (q (w 0x1f82133c5c112fa 0x25b42378477018a 0x157c4cf876f04ce 0x1e3c3f487d90396) (w 0x150c2a087e70b1a 0x14a43ee83d1024a 0x11cc44740c58fca 0x1f9429480c5088a)) (q (w 0x1b2c01587dd07a2 0x3163f681390fce 0x163425e85690b59 0x1f7c18b82ce824b) (w 0x16342b4858309f6 0x5e44b741cb8fba 0x14562db8ad30e1e 0x99c33f82290fb5)))) (q (q (q (w 0x5e4106834f11d2 0x150c2a087e90fb2 0xf4428a844508a2 0x275c01d8a6882f3) (w 0x5e42ad86e712d2 0xac167851508a6 0x31436587e50a52 0x49428187dd07a2)) (q (w 0x1fb409c87e70a72 0x11dc51b402b862e 0x37c3ef417988de 0x15e40bc888f076e) (w 0x5040e5802b09f6 0x140c3ee80c507a2 0x163429c8529024a 0x4e43f386cb0fca))) (q (q (w 0x1b2c4e8402b8fda 0x1f741e88552818b 0x16dc22687df04e6 0x1c6c38f888b0562) (w 0x170a062c7ed018a 0xac0628c5f081a 0x1f7a015c1390fce 0xac26940c58922)) (q (w 0x20540b884f08273 0x5e623b87e71206 0x11dc3f680c5012d 0xfec46982fe812f) (w 0x1f943ee84ad08a6 0x16b40bc86cb0a06 0x1f8423b80970b06 0xac3eb85910272))))) (q (q (q (q (w 0x6c41a1402b8fda 0x1f74077826c812f 0x1f8438483d1124a 0x113402e8a111156) (w 0x15a42c185390fbe 0x16342628505024a 0x3163f285290fd2 0x2274077c3410591)) (q (w 0xf3c1e48139924a 0x28444558709023a 0x1fa43ec844d00ba 0x8aa08ec4bb0a52) (w 0x240c08e87df0b66 0x1ef43f280c50fce 0xdd20bcc7ed0056 0x3044140876f0186))) (q (q (w 0x2edc3f0846f08fa 0x143c3ee83d1102a 0x240c08e87df02f2 0x1f9429480c50fce) (w 0xac3de87ed0f1e 0x1b541cd84108187 0x1f743ef830d118e 0x163c3f0881500ba)) (q (w 0x1f9c48185710ae6 0x160428586cb0b5a 0x1ef43f687e90186 0xa4c1e5402b8056) (w 0x316106855a8187 0x25d208ec55d1689 0xd620bcc66306b6 0xc4a015c7ed0056)))) (q (q (q (w 0x10541c683550b0e 0x18c08241cb8826 0x11f4482406385ae 0x8ae2c78912820b) (w 0x2a74186857903d1 0x99e1eb894c83d3 0xd241a880270651 0x11ec1e284a0804f)) (q (w 0xb2624283e28503 0x289c3b78afd0fad 0xac05f87e10136 0x170c2a684a08137) (w 0xca646f855285ff 0x8ac608807d05d5 0x8ae2298a7680fb 0x1012146c28d1221))) (q (q (w 0x230c17c852912b6 0x20407942eb90fa 0xa240e989108103 0xfc41f988b681e7) (w 0x16541998c4483a7 0x277404987aa8513 0xd0e4ee875a8683 0x194a1a4c8370fc2)) (q (w 0xdd21aac3ed088e 0x118c0d64359813e 0x8d400a435b88ba 0x131a1bac58904ba) (w 0x10dc2ee85b705ee 0xbde2a3895d0c4e 0x221438189cb14c1 0xbda1c6c59d0dee))))))))) (q (q (q (q (q (q (q (q (w 0x17042f8886d07e2 0xc743c2838d056e 0x222c131800b0a36 0x1bdc49288850df2) (w 0xbde2ce87010cfa 0x10dc2db8385189d 0x1c0433e86f91116 0x7c42e1438d8b36)) (q (w 0x88c4ce439b8b8e 0xf162c78a1a876f 0x23ca0cec0c10339 0x9e437443cb8b16) (w 0x10de13c8988881b 0xd0219ac33506f1 0x5bc1b84341853e 0xace05582b286e3))) (q (q (w 0x29fa1bcc2e311f5 0x163413644918b0e 0xa6e171829a84db 0x189a171c16f085d) (w 0x11b2217c63305f6 0x31bc343446d86da 0x7344c144ad98c2 0x1c0c2f4829d0b72)) (q (w 0x16da0e6c6f91116 0xdac11980c708b6 0x228a063c62f0d56 0x113435e44c788a6) (w 0x156c0e284ca89a7 0x1c44158870f1526 0x2c5c0c141c58aba 0x2d405f86c689e3)))) (q (q (q (w 0xa1414182688a2b 0x4a411789828507 0xd941598826845f 0x1664476883100ba) (w 0x1f742c285ab0ae6 0x115c27485ba850b 0x69c16c87570526 0x144429d8383056a)) (q (w 0x17e441788270296 0x15d42c681750f8a 0x16ac2d782850fe6 0x1f742c285cd03f6) (w 0x28e0518c1c850b 0x71a290c3a910d5 0xe942e141c7870e 0x7342cf4387874e))) (q (q (w 0xcea1d3c27b074b 0x14b4584452b80a2 0x16ec2db8283039e 0x7b40f884ea8a7b) (w 0x9a4130824a83db 0x123419241f18446 0xc961f5840484c3 0x22fc21483b9005d)) (q (w 0xf9402884b5096e 0x125a10dc21b123e 0x12d425b843908da 0x52c29d83828773) (w 0x35c22f843e87cb 0xfdc22e85a681af 0x206c46a819e880b 0x221411c419f826e))))) (q (q (q (q (w 0x10a623b8b7a8473 0x61c0c18211008d 0x260c14a88c8808f 0x15f452c418384f6) (w 0xa5613986cb0566 0xace1fb845d119d 0xb0a21cc56b188d 0x102420183ed07de)) (q (w 0x2da409588248587 0x24bc161412b8aba 0x15342f2443f88ae 0x5d42ce8bc50df2) (w 0xe5457783e288db 0x1e942368145108e 0xd7422b82bd0786 0x2f449d80370fee))) (q (q (w 0x29c3ad83c3108a 0x20a402680ab106e 0x9a21cac09d0d82 0x11b62b083ed1796) (w 0x33224bca110609 0x11dc1cd45478152 0xf5c08484aa8a97 0x156c09087068a9f)) (q (w 0xae2cc802a8ac7 0x28d42bfc0370029 0x14fc0a384e68b27 0x139e18c8b2c828f) (w 0x2a5a097c581025d 0x29c229fc5b714a6 0x37c167846f062e 0x2424276815e8b63)))) (q (q (q (w 0x150c11944ed8a1e 0x12841c285b68bbb 0x17fc086438588a2 0x14bc06245e18c5e) (w 0x17de23982328bd7 0x26e04d809f0dc1 0x26c0988afd0edd 0x1fb43f080050fbe)) (q (w 0xb3451387d70056 0x26e07d893a8057 0x4c611a809d17fd 0x11344cc80b70ef5) (w 0x20a442283d1106e 0x12419d8a190fee 0x41c08287f6859b 0x24ec0ce875b0677))) (q (q (w 0x2b4436e82ad0882 0x11f427245ff8f4a 0x1b0409882931276 0xf4416685ff106e) (w 0x17a098c8451052 0x7fc03780750726 0x17e31082ab01e6 0x113c15a8acf1321)) (q (w 0x1dec08380ab106e 0x29c3ad88450136 0x2124090861a80df 0x163412d87c902ea) (w 0x16ac3fb8205043a 0x1bc2e6892105ba 0x16143d282b500be 0x17e04e81d1014e)))))) (q (q (q (q (q (w 0x41442383c314c5 0x2b3c01b810707c6 0x4c4229809b0ef6 0x28642e687f7108a) (w 0x1e940e8805f12aa 0x27436080a70eb6 0x1344ed836080bf 0x20a4216833309fe)) (q (w 0x14ec21f82331092 0x203442585410a86 0xe52037c025106e 0x3b203ac73b07aa) (w 0x74441484cd0062 0x1fac1e18075087e 0x1bc2e1855908de 0x2034425811b108e))) (q (q (w 0x2743608025010e 0x1bdc44e82050932 0x222c2db86ff0562 0x20dc22b859b0df2) (w 0x2c34053875b0156 0x115c2cd86f91116 0x29c3ad80ab106e 0x1bc14989d480eb)) (q (w 0x222c42385b70b76 0x203442586f90236 0x2c32037c83708ae 0x166c37c806f1116) (w 0x274360808700ea 0x1d6c055883708ae 0x13c2037ca5b014e 0x1d60a189cb0c3e)))) (q (q (q (w 0xaa079c09317d1 0x206c01541318c42 0x8a415b86228287 0x123424988b08453) (w 0x17141d6842e859b 0x2ecc5e543338b8e 0x27c00a43938b8e 0x7242998524872b)) (q (w 0x1034117814f040a 0x9e411181930296 0x72613984ec8327 0x8be05b80b10029) (w 0x10be395809d0029 0x10fe40086391845 0x47a1a5c5690695 0x11dc1ab411f88ee))) (q (q (w 0x35a1abc44d07d6 0xe145e540d7891a 0x1be444583a7115e 0x9ec2cf87010d76) (w 0x133623284b2891b 0x11042da89b90825 0xa7c22b894689db 0x118c46b40f381e6)) (q (w 0x2d405f801489e3 0x14ce4bc80148a4b 0x5122ffc9cb15d5 0x8dc00a414580aa) (w 0xe61138038846f 0x16e2113c0b30029 0x182614f86058d2e 0x18363ad80050eb1))))) (q (q (q (q (w 0xbfa309c0051079 0x1aec37b889d08fa 0x1be444585b70e02 0x1d6217fc44d0b36) (w 0xb0230dc44d08a6 0x211a0d7c1af0cba 0xf4406f869307d6 0x239c19242c1889a)) (q (w 0x20ac42288510f96 0x258c4c382488c43 0x317c391871d0bd2 0x1f0c19384f28c47) (w 0x14142c6856902d6 0x1414471416b82c2 0x269c212416b82d6 0x16c44d881b8864f))) (q (q (w 0x227462f87f7066a 0x113429c8a110e12 0x160c3fc84bd0fea 0x2fd42e685690ad6) (w 0x14142c684e10d36 0x5ae0b586cb0ff6 0xc5c23783e90855 0x231404384ec8b63)) (q (w 0x23a2276c87d0bca 0x28c00a462d943a 0xd2e1a586fc8c5f 0x14e4583871b18bd) (w 0xe043f98503024a 0x1b2c3fd83eb089a 0x12dc33e82a28c73 0xe0438284410da2)))) (q (q (q (w 0x27bc01d87f31386 0xfac01580cd0b9a 0x1fe436587fb0a52 0x1caa151c0870c72) (w 0x16144bc86c3046a 0x1efc36580870546 0x163440c42a382d6 0x1fca1c0c6390ff2)) (q (w 0xac170832513de 0x5d415183810b0a 0x1efc29486390ff2 0xa8e36587fb02d6) (w 0x11041028a79096d 0x1584149840705ba 0x17342f48c3b04a2 0xb8438286e50da6))) (q (q (w 0xe062948129118a 0x1efc1c08a510055 0x2b8a1c0c7fb02ea 0x21c4bc8407816a) (w 0x1fdc1a589c30702 0xe06365816b0546 0x37c16785b102a9 0x1fcc1c087f9059f)) (q (w 0x163415187f70696 0xa8e36587fb02d6 0x4421c0c0bf080d 0x1d4422985e50d6a) (w 0x44629487f50152 0x23d41fc897905d9 0x341c087f70222 0xf442c186cb0ff6))))))) (q (q (q (q (q (q (w 0x1fd413987f30ff2 0x237462f41118546 0x1fd45258110880f 0x16e2088c58d0546) (w 0x5da151c9170e26 0xa8c3b6829303ae 0xce4192871b05c2 0x75c2e342a387d6)) (q (w 0x231424282930e36 0xa8c3e287770f2a 0x14a40ba85cd0172 0xa8e4bc822683af) (w 0x248401581d7010e 0x444339816b0862 0x1141f341d793de 0xb7430f873b040a))) (q (q (w 0x5a414986d312ea 0x20a460f899305f2 0xac0ba80c10f92 0x75c2e689ef1242) (w 0x3436586730862 0x5da0ebc16b0222 0x197c16c82b50d3e 0xfac51784850ebe)) (q (w 0x10c4060870b108e 0x2834015877f0ada 0x173449080b90b56 0x1caa0bbc00d0b1a) (w 0x75c0bb4561814e 0x22ca0bbc1110d96 0x2c9462141d78b06 0x4a431b81808b63)))) (q (q (q (w 0x604220897e8303 0x18e606081108303 0x15a4281833104d9 0x13d2198c2730dfa) (w 0xa8a27acb070d3a 0xa7c3ad863d8152 0x185231fc4310f2a 0x154c22884450412)) (q (w 0x1b942508a6f0ab6 0x14a41e884ed0d6a 0x18563ca8297053a 0x11143198541072d) (w 0x2874447862708a2 0x268c30a439787a2 0x316c31f84790862 0xa5c56783968c2b))) (q (q (w 0x1e0c2948795053a 0x59c00a46539346 0x185405c86528cbb 0x18563768c5b0c7e) (w 0x8240bf84e711d1 0x249c22885eb0ab6 0x25a41588b150712 0x1ae443e888b0bca)) (q (w 0x4a41e886b50d6e 0x197427d43898a52 0x132c03b83170972 0x27b427385f513ae) (w 0x1de1e8867b01b6 0x1dc3888927072d 0x156c2a9817f0a72 0x4a42c68a6f0bd6))))) (q (q (q (q (w 0xe2425084450a52 0x28541cb407787a2 0x21f44458b15124e 0x14a409480770dca) (w 0x1bb430a89a308ee 0x4440ce81110c72 0x5fe085822a80ef 0x2a444289d3082d)) (q (w 0x10c435982f10b06 0x11dc1ab84a91682 0x8ac08481de8457 0xf44022817f0ebe) (w 0xc0435a41df88ee 0xc7c11f819717a6 0x179c160844d09ca 0x211c23b83d107d6))) (q (q (w 0x1b6402480148457 0x8ac21882a3013e 0x268c27081df0e7e 0x1b2c3768077108e) (w 0x9b203bc6390222 0x179c18b86fd0ad2 0x9cc28188471076 0x9cc27a843083bf)) (q (w 0x44431c807703be 0x34c00a422b8d96 0x1cec56f875b00c6 0x8442378acf056a) (w 0x2a1c2e185c5040a 0x12e414484bd0a72 0x233454984cb0aba 0x2844372871b0e1e)))) (q (q (q (w 0x20dc294844d160e 0x9cc281800d0456 0x18e403b81df0252 0x193a031c6cb0222) (w 0x1d3403bc0a90146 0x281c447844108a6 0x1f141e885290b06 0x18c3e6863904e6)) (q (w 0x9b2069c16b0d96 0x6140efc5030d46 0x1bf409285690ada 0xfac0aa87c50a06) (w 0x1f343e480d30f8e 0x5ac365858d00c6 0x10ba031c6390222 0x34e1188585017a))) (q (q (w 0x5ac36580630056 0xf1c61840638222 0x21045e9845506d6 0x18841f58c670802) (w 0x19f448b80c1108a 0xcfc17c81690da2 0x1f2c09488551022 0xa24113418590a2)) (q (w 0x20ac28186fd0ad2 0x616069802b030a 0x1d72115c9791569 0x121414d42318c7a) (w 0x5a417e80b90efa 0x2a2c34e870f1526 0x2114118829f1616 0x1f2c09488550c72)))))) (q (q (q (q (q (w 0x20ac42880d30056 0x4440c2883904e6 0x18c0bb86cb02d6 0xd4401f812a80c7) (w 0x34e17c867b01b6 0x3941b685d30371 0x15436581c881cb 0x18ec06d81688223)) (q (w 0x4ae2c284c481b7 0x30ea0b5c4710ba9 0x2ee206dc12901b6 0x111418441778b06) (w 0x8c62148708830b 0x12fc5d788f701c9 0x396282858d0b02 0xe4a11fca1512cd))) (q (q (w 0x1c2444e86ef038a 0x150425e84b9047e 0x114420385390a86 0x2c1e8888f088a) (w 0x11dc031822304c6 0x1540e441c58a52 0x20ec0e2c1c5104e 0x20dc015883f01ca)) (q (w 0x7262828a8d1072 0x20e441f84c10389 0x20ec0158505151a 0x4b405a86b0838b) (w 0x4b628284c50ad2 0x57410a89650d61 0x29c15681330142 0x141409681c90b0a)))) (q (q (q (w 0x14e45d781c48143 0x2524384889d18be 0x1d6441b812b0056 0x141454688390142) (w 0x209c1e888aa825b 0x20ec19885390a52 0x186c09686cb024a 0x141454688390142)) (q (w 0x286282858d129e 0x11341188b190059 0x4ac088412d8142 0x47450841119052) (w 0x211c0aa82f90a52 0xfec226811101ca 0x2112072c0a1025a 0x21540164111951a))) (q (q (w 0x141454680a1005b 0x28628280e50222 0x8e2056c5290159 0x39638a87091396) (w 0x1a8c5e884ef012d 0xf142c681250372 0x15a42b583350d96 0x25e0508505098a)) (q (w 0x280417583fd0671 0x190c137411d8a52 0xaa428a412b857a 0x9a204bc0a1012e) (w 0x1df415e812b02e6 0x133c264855f0176 0x190c508870f1526 0x214429480631402))))) (q (q (q (q (w 0x1f2c41582f90d96 0x18c131834b10a2 0x19c41f340a18d96 0x3343c8803b0526) (w 0x1b4c043861f0bd2 0x4ae094816901b6 0x4aa096c2230fb5 0x88c2e6813385f2)) (q (w 0x5760318a510056 0x120429682970665 0x21cc2db843f0b76 0x88c131800b057a) (w 0xaf43ed87230e2a 0x88c42e81738efe 0xaf409687148373 0x6e40ae87771422))) (q (q (w 0x294401580bb0d96 0x5b434541b980c6 0x11bc3a68bc917ee 0x1f3429483e30b7a) (w 0x88c1bd81b90eda 0x2ec0ba802b0ad6 0x16340508a51149e 0x25c03182630696)) (q (w 0x150411f40a18d96 0x222c1588aab0aa6 0x14a438d871f076e 0x1db43e887cd10e6) (w 0x21ca0dcc2630016 0x5743bb8a2b113a 0x294401580bb00c6 0xaf43f8887282bb)))) (q (q (q (w 0x88c0dc815d0efe 0x12dc015846f0786 0x294405d81751792 0x18c131834b0b9a) (w 0x115422385150d96 0x28604b80a10882 0x284422860f00c5 0x2004105824082bb)) (q (w 0x272c2f4807515e2 0x2c38280db0da6 0x4a4111852904c6 0xffc0728a1081b7) (w 0x36c4ec84e1011a 0x88c09988291062 0x16342d585850056 0x27bc03181750b9a))) (q (q (w 0x11bc21040db8982 0xfac20184411792 0x36c17088c50d3a 0x14a40ba81331052) (w 0x1614015822313de 0x18c2e6858d0b56 0x190c2f481f081b7 0x39619282eb0d32)) (q (w 0x1cb44e6811d0ced 0xbe400685cd1252 0x1db208ec9ef0f8a 0x33401d811d158e) (w 0xabc3a680e5010e 0x36c3e287c907d6 0xac11189ef02ea 0x17342c685ab0b0a)))))))) (q (q (q (q (q (w 0x25c0ae80a100c6 0x3965f5802a81b7 0x2274256847f0c89 0x272c2f489bb110a) (w 0xd3c33f86770cea 0x7dc3c984fb062e 0xda4108804507aa 0x7e4563877f0be6)) (q (w 0x163427082930cbe 0x1d7c00682630016 0xfac0318223055e 0x2f4c63c82c2823b) (w 0x230c607844b022e 0x3004099c2630016 0x88c0a4885d0f26 0xb7415a820507d6))) (q (q (w 0x1614015811d05b2 0x140c2d5882d0ad2 0x207442384c30f9a 0x284031858d09c2) (w 0x25c0ae81750b9a 0x253c41c40a181b6 0xad432340db951a 0x1e5414982d905ba)) (q (w 0x2e8415a8372823b 0xa4c14e829705b2 0x2c08e87950a86 0x4ac17a883f04c6) (w 0xac11181750f8e 0x209c03185ab0b0a 0x5762e6858d1492 0x87c146846700b5)))) (q (q (q (w 0x10b40da81f516da 0x23a416c82dd0eb2 0xa4c14e829f052e 0x4743ca85430a82) (w 0x57441b80bb06f6 0xac111812b05ea 0x20ec413856b0b0a 0x29242d5883f0f8e)) (q (w 0x18c131800b0b1a 0x1734281800d09fa 0xf9a02dc09702ea 0x33401d8269073a) (w 0x1d7432186190152 0x1e54149829f09da 0x14a43e58223136a 0x4ae14a802a823b))) (q (q (w 0x16c41c8851023a 0x163405080db09fa 0xba202dc09700c6 0xe7c0bb809f017e) (w 0x2c14e83a28143 0x22ec41d40db84c6 0x27cc3ca411d905a 0x76c096802a82bb)) (q (w 0x114c22680a10eb2 0x3436580970882 0x24dc4448723057a 0x11f41f1806300b6) (w 0x5de02d8063126e 0x4740dcc0bb0efd 0x5ca0e2c3fb023b 0x110401582230176))))) (q (q (q (q (w 0x71441d80a1052a 0x16c0bb87cd10ba 0x1b2c04b82630696 0x186a050c063001a) (w 0x1de20b9c44103b6 0x222405d8777059e 0x5de5088709113a 0x11f415e81071321)) (q (w 0x5cc0bb811c838b 0x2844da802b052a 0x98c1a5805b0b1a 0x286365809700c6) (w 0x16dc1d680d30e21 0x14a406f815501ee 0xe5a069c3d1089a 0xa7414b852908ee))) (q (q (w 0x2c41f87c70f2a 0x25c4da805b04c6 0x13d402d40df80c6 0x17f207bc6cb105a) (w 0x1b943ab80a904e2 0x4a43ca84ed12be 0x4ac3e28223136a 0x20b402d806301f6)) (q (w 0x209c3658097137e 0x476050882901ee 0x2a405189790191 0xb2422084530eae) (w 0x209c2c1811d0eee 0x98c414882d01ee 0x1b2c050805b00c6 0x1f1c0ae883a8147)))) (q (q (w 0x57442340f7936a 0xc5c07b85e70f92 0x9b44da81f70402 0x4942b4802b03be) (w 0x140c4a786fd1436 0x25c031858d0146 0x28e36580a100b6 0x1f2442580d3108d)) (q (w 0x16c04b806304a6 0x34e05186cb0142 0x25c0b980df0055 0x11dc44780d30d96) (w 0x28c02d852907a2 0x1bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,28317776298905680239081928889019481727974089310212),(2,8120885333),(3,66498779337645890406162580),(4,1035947774888738918),(5,1491011),(6,163),(7,119860593524871),(9,119860593524883),(10,1196166),(11,8121000028),(12,1040433780048076967),(17,11274756136),(19,812187196989031197201966637124),(20,846844682090599971607034609671),(21,1474612),(22,1008899231706701909),(23,126458200178887),(28,1878054926522163219),(30,1335399),(35,6003771522973025819023402741055492),(45,16711999584),(46,761166616981053492),(47,9187442418543416713302),(48,15099961385),(49,16711999542),(52,1711498165293916308),(54,1153014424212332701),(55,8301998703005358039126),(57,62871669742819887648219278),(58,130868286256345334082248740),(59,9003002016997546631208),(60,3468402264857574449207),(61,1153022121263513757),(62,9187478466036428456085),(63,262474119257666047147497807878),(64,990878239617605772),(65,13490266133),(75,16711999657),(76,3099179116718851145732),(77,1302614),(80,16711999703),(81,16711999560),(82,117111143178387),(86,454910297111961629),(87,963869838073380998),(97,851233662061699104),(98,1657384041869320233),(99,63140479972913182513134442649026510894),(101,1121517268192895172),(104,66526225293365),(105,16711999573),(106,1884323),(107,9224385467181551575197),(108,210014103363639),(109,262461726476630302804435681284),(111,1121523315036168279),(112,210010882039847),(114,140754200477748),(115,32946549349748971776983095),(117,85837312131222542831747084),(118,8154397711225463095432),(119,4259929635547814936418852426430562624873234498),(120,103364630306956),(121,544982287847432221),(122,887303695934529673),(127,436879402572439578),(128,140752589668433),(129,4103783616181501415114185394263097689241886737),(130,3579082725449527459871),(135,1585320400853245984),(136,1121523864926158934),(137,1396163167243395122),(138,9076843046387410387110),(139,218259904036963),(141,1697915340413485085),(143,436896998315261972),(149,1121523315103825972),(150,1950092727270432821),(151,136904567087273),(152,103915527094324),(153,567608602364122900465251564097202676998150),(156,562164749188522847492178768360566237495362),(157,98967590600869),(158,125355869667493),(159,125356406571173),(161,125906632122420),(162,1031434827734524066),(163,1612345298024521769),(164,215426352508435134311181918215),(166,13208364209364596613161),(167,463901551636160559),(168,77379738718807581713547292),(169,3800421137435886804999),(171,32038784983802034472189980),(172,23019184222),(173,123159597981865),(175,8560316169883661680776),(178,1040435979809603759),(180,195719848296484),(181,188022998655063),(182,1013431426018943123),(184,56631627595817),(186,15100870713),(188,1153022120793710737),(191,436900844458450961),(192,126038375462697043203891241),(193,51177732271744540592822693277680771078),(194,436900847009005628),(199,136904567431337),(200,227056064143447),(201,262474421895034883320622522409),(203,1585320401323089993),(204,8486213898728450465847),(206,1499222),(207,8560320674033044865186),(211,125906229543069),(212,15033171998),(214,981897982156013608),(215,32038858770779428822024222),(217,117110606307506),(218,105015575683230),(219,1396182408629755942),(220,125358754791454),(221,136901345558662),(222,1153058405146722376),(223,20871700574),(224,9003074085041039228965),(225,102266259734690),(226,436899745081057309),(227,25501999173),(229,8117526774615580508297),(230,1697887849535676461),(232,963850594338021462),(233,446468079435990571340227182812464966606854),(235,136904298897591),(236,14094357434427549212711),(237,1026941673467609245),(238,8560320690527531335848),(240,56631359103049),(241,117111142457365),(243,123709353918621),(244,9187509990133704761492),(245,963863238788849750),(246,1612345296145604655),(249,77380439965325850861543593),(253,140754199961781),(254,12986944727639021772880),(257,1153021021282099345),(259,9445570729839324053663),(261,1387141124581662756),(269,1153058408905646225),(274,11363464597822077575188),(275,1499270),(276,1878034033922203674),(277,109962438279312),(278,105015642783906),(279,159),(280,209463475363925),(281,4021795574920528740398),(283,12282388614),(286,210031417851951),(287,7707583076475975388282831354896430),(289,3579091739247060221960),(297,436896998315597879),(299,3800358080443094016008),(300,103366241058964),(301,135802303979684),(304,1153045214363558047),(306,92368036757534),(307,12986944728738600034321),(314,12986944727639021772873),(315,17180713061),(320,1585320401323024457),(321,1396149423549382711),(322,1121520015695740980),(323,15975159623998677336090),(324,8560329705973458854023),(325,616564567352370770334988017812),(326,860284847150874779),(327,3394583748519789887508),(330,1121523315103932584),(337,1499284),(339,3210116305583805448223),(343,3136315818489950912541),(344,3481969),(345,123709756711093),(354,105014904504479),(356,454914145738219551),(357,1612349146651205702),(358,8412728730136951906404),(360,16644300920),(367,1002763471676183598563062243394),(369,61151141169391593562277881641292865553),(370,402911271430115097865436629261560192221188),(371,92369647484968),(373,1878056575655550996),(374,116009349562502),(375,1585320400316342304),(377,1657381293090275375),(379,299615040998977464972867985452),(381,25636093999),(383,66526963736607),(384,15386422082203537784882),(385,140752589652175),(386,11953940561512800755716),(387,11953940565911115702276),(392,65894131933376791251583111),(393,125358017413317),(394,8486321982370728190006),(397,8121073758),(403,3579091739247999762464),(404,197369720045648),(405,9076811512392852299977),(406,11437445227251558162473),(409,945818229869006560823505010732),(411,229253879078941),(413,529893346518017952034014355485),(414,208914457780309),(416,46733002711069),(417,64683287120889959183458354),(420,64685353579603614302142514),(426,1878052727767605274),(428,959380530956247174),(429,8302030245798761267240),(434,140754200338601),(435,31133049917339089525686313),(436,1153018272503029917),(437,15053020595190753755202),(439,1121531561441304745),(440,544991084275998761),(441,423386197889843255),(442,1031427680908771462),(443,125353318973470),(444,14648255077280830267396),(445,1040455223410835663),(446,8560329707622524969126),(448,1761334),(449,4058747601066339524646),(450,1711561378957606989),(451,25636249679),(453,299614436646775151395554656311),(454,66525621461062),(457,945818230016643569305791160364),(458,14295408774),(461,25636356143),(463,1121517267924459668),(466,544966344928829485),(467,66524144902189),(471,1022653928924204386568060395590),(472,227054990254153),(473,136354475786428),(474,117661570236615),(476,77379554454056318929191068),(478,1098999269653364893),(479,9003024534995280830612),(480,262472608284849956900372332588),(485,117110606307475),(489,66526963753022),(492,136904567349449),(497,454915245585391647),(498,463904850238169129),(514,1031448024424554697),(515,495455339148927056),(518,3984960646211910934569),(519,99515802632276),(521,120960574849172),(524,1031448024021835924),(525,1130537661654278292),(527,4464548966683512340512),(536,14228578388),(537,2150173130585244568318257590927387),(538,1531276106215890964),(539,1396146124611772457),(540,116010624778388),(541,436899747228983316),(542,544966344928829471),(543,3394453140282104193065),(545,544988887400448032),(549,224307217989731),(564,959379434061930644),(566,51509734982558371919393497640738414636),(580,2150173131189928875084353894891550),(582,2454434034650100140823362748735541),(584,70126147137343280272277672),(586,463922444504809542),(587,114859906767922487378878468),(590,136904297996389),(593,106389051217826614903824401),(598,69294386168025042495487246363901050930),(611,3579060197556121493533),(614,1153045214564884637),(616,51509734935509093791522631834990166022),(617,544988886930522168),(618,6287809440369688638746682680713234),(620,1062977070777794724),(621,1112516666678870180),(623,9187491958685784670262),(625,463918595744276488),(626,436900846606352444),(628,14056914436754296463398),(630,1032506372048853245291913453609),(632,1013427027905683604),(636,125906229469331),(649,51177732217273365512439038432784826374),(651,1657384041668223024),(655,671102868958666805),(656,25636233287),(657,56631157776457),(658,215),(661,117111478722705),(664,8032745358954830512807285652668457),(665,1212562),(666,16643981342),(667,15906472108),(670,517280707454826356112418931401884164325404),(671,3984960646214394224713),(675,14295474312),(677,210013231177775),(679,1585320401322631185),(680,47834058006536),(688,9003038028203050729629),(689,911197621838663017965268893733),(699,1396149973103861813),(701,15238051037014467002455),(703,1630354),(713,1630344),(715,227054990057503),(723,1031445275242807497),(724,1153045213960839369),(727,17181909224),(728,484579704815121604674369020576489772711964),(729,136904768676053),(740,3800452651637692342313),(741,3800452665382795722790),(744,126456118951966),(747,1787965337157812228),(748,9187541525778134745284),(749,1751958533056086060),(750,4095668126206162124858),(751,1842008532686258180),(752,2150158270771006118228082599100432),(753,1302582),(755,53332153114694),(756,3547445),(757,202315508588585),(758,1585320401457291296),(759,3547409),(760,188022797295635),(763,32946807680733794647097390),(764,1153058408100176040),(765,3547421),(766,81368692539408),(767,1950104272545185847),(769,3318049),(770,66527701729336),(771,140752589668445),(772,544994932298260509),(773,29319919527919614859403281),(774,963886878959804444),(776,3252519),(777,1035944470648766551),(781,116558702321757),(782,14056914439506230026281),(783,3547433),(785,272376128303958069023779233828),(786,1783483730447679532),(787,1819512527466643500),(788,1842030525603495980),(790,17946728111274282455893539918033813545),(791,1098999269652930694),(792,14499618272979467206722),(793,14942340130748496445506),(795,3416373),(798,14295687325),(800,117111478624413),(804,262471398990104467996261335084),(805,9150404802561591402581),(806,604185166369090540742127165588),(808,1585320401322614801),(810,136905708314793),(811,210018532909117),(812,92367097372725),(813,53332153114644),(815,103915527094429),(816,846763051944411229),(817,1153022121733275805),(819,3252549),(820,1026937826452086931),(822,3252551),(823,262460819450183661710485979152),(828,544994933439070225),(830,3514697),(832,959377233696587923),(833,229254953082957),(834,14610298737421724516418),(835,229254751731762),(837,92368775725096),(838,210013633568799),(840,6715371495402135420959),(842,1044937379474096264),(850,1031445275242733716),(851,125354124558436),(855,13490266260),(861,3514721),(862,66526627987512),(864,117657543163990),(866,126453636186214),(867,123155101302880),(869,16711999717),(871,8120926268),(877,135802303979668),(878,990909028157898886),(887,227055728476210),(890,193520556302353),(898,13134568224770857803817),(902,419245489656327940694835022079388746301444),(907,463918594066268191),(908,419245489656327940694835022079390155702278),(915,604183958476455246671172452557),(916,1153049059701104804),(917,9003038028203050729620),(921,5771878455),(922,1117012568181407864),(938,16644497528),(946,117107921231941),(953,66526627930141),(954,3800421132487144644616),(966,11363739317949035880468),(969,47834058006576),(970,454896551471783977),(973,15975344269384107860009),(975,56631359103061),(977,15237433991081576816678),(981,382838957098115092),(988,108211478923908318638039113),(1001,1603338098971156521),(1015,125908377215123),(1024,11363446580124630491177),(1027,544983387359059999),(1029,86321663098964),(1031,1396182409099534389),(1033,1396182408629755935),(1034,495452590369857609),(1035,544968543952085012),(1039,959359089606967336),(1049,210013633912911),(1062,1153018273174143135),(1067,89462835193463816898027528),(1074,208914457813083),(1078,12618036868861838114889),(1079,12618036870511105556559),(1080,495443793135665183),(1081,210013029589023),(1082,188022797295701),(1084,62644818754065449564296782821318008902),(1086,3416421),(1087,4058770140507771895876),(1089,463926290647785513),(1090,3383639),(1091,3383607),(1092,210013230915615),(1093,3416445),(1094,3121505),(1095,486442092378947664),(1097,25636429886),(1098,23019110462),(1099,188022797295667),(1102,3383679),(1103,3137917),(1104,51683221028924),(1106,117112082825397),(1107,1121506819946389668),(1108,3121521),(1109,60480388038736),(1110,544987235716882463),(1114,210013633912919),(1116,3137889),(1118,140754200109225),(1120,1013430876330598559),(1121,3416405),(1123,73753182891143743537709225),(1124,11363739315200122454036),(1125,15827743316089871400992),(1127,120960574963893),(1128,56631627317286),(1129,81919253839900),(1130,102266461036706),(1132,756686656652083240),(1133,900801844728102964),(1136,819737051435286580),(1138,1116974629257904180),(1140,262470492037476332793191841836),(1141,140754200461527),(1143,140754200461495),(1144,89464237146016167670128678),(1146,9003038045797384519828),(1148,1013430876330254481),(1150,49187399125022055856724755891525566469),(1151,544965795038658580),(1152,1540287703248683081),(1155,1098981675453816980),(1156,8560316187477995470984),(1157,136349240836216),(1162,544969643530838069),(1163,3514709),(1164,125358352957637),(1165,3449209),(1167,140754200338633),(1168,136904298651829),(1169,53329870970909),(1170,3383655),(1172,1153010575720292497),(1173,60479448416304),(1176,8228211744306867323038),(1177,1720563079983022159),(1179,1761310),(1180,64078824472298022133989436),(1181,704542),(1182,14227767326),(1184,1026899886588960809),(1185,423388948346871828),(1186,1031444175731146949),(1188,208913719271453),(1189,1212425),(1191,136905708339413),(1192,25503178812),(1193,56631627333692),(1194,1153025970359517329),(1195,126458065182804),(1196,544992186069606473),(1199,3578920581019199635485),(1201,3449175),(1202,1044931881915957383),(1205,544988887534608416),(1208,22951977047),(1209,544988887534264349),(1212,1212551),(1215,27985150012),(1216,23690182716),(1217,11363464596172743024676),(1218,846779399838072838405339791364),(1221,1008923424519667808),(1222,11437260579666835972134),(1223,1396146674501730323),(1224,436900847075967008),(1227,1724931989905834064),(1228,436899746758975519),(1229,12544222866021097578525),(1232,125356540272694),(1233,67),(1234,436900847075950624),(1236,3210048751589394915359),(1238,102266460979345),(1239,1585320401456848913),(1242,92362802389045),(1243,136905774383158),(1246,1860043277261791305),(1250,8043730788922128744582),(1252,136904567431369),(1253,3547447),(1254,1477220814515478536),(1255,47832514355231),(1261,1013429776953188487),(1263,117110136520868),(1266,486439342995816468),(1267,59380540882992),(1269,4058720595962860273696),(1272,109960827248721),(1276,954849988931477588),(1277,1098995421160382485),(1279,414378998500876319),(1280,27985223772),(1283,963862685744357416),(1284,28723347516),(1285,8121016414),(1287,12282298408),(1288,25502195804),(1289,3578920582118912606239),(1290,25501802541),(1291,1855527031841275972),(1296,1035945022283628572),(1298,120960574849181),(1302,391859900852183060),(1303,47834460495901),(1304,8449626716386238996644),(1305,3210116307782828548125),(1306,1204360),(1308,1860047126156468294),(1309,1697917539571130438),(1310,1531271707766267924),(1311,4464607518426269147177),(1313,25636429918),(1314,8117526774614976856221),(1315,3137895),(1316,140754200477909),(1319,136905574064343),(1320,136904298913973),(1322,3449191),(1324,1026937825176993960),(1326,544992185599729695),(1330,382851052330000404),(1333,103366240018453),(1334,109961096085576),(1335,202317320953929),(1336,134705074331846),(1341,56631627218982),(1342,262474421378404452066816032809),(1344,756658066396815389),(1346,210012559826975),(1347,202317522313264),(1348,117111478722729),(1349,25502195772),(1350,16712007905),(1353,3449189),(1354,196825936879717),(1356,1711570175923159117),(1357,8412535051706494820393),(1358,1031441426750709908),(1359,114906347847728),(1361,5030646718633210493919930423828551),(1362,1153045214095073481),(1364,59379936641084),(1366,25300942925),(1371,15053020599039849799746),(1372,936859236700323909),(1374,8120942654),(1375,74357424264358147099312296),(1376,1540287703517159497),(1379,47834460512287),(1380,117659019452456),(1382,1116992766971650089),(1383,117658348167263),(1384,14295728309),(1385,59379802570800),(1386,14295670947),(1390,614082336981598615543138738205),(1394,544979540276445192),(1395,125356205211813),(1400,11437233557518980292615),(1401,15906472125),(1404,210013029621791),(1405,24696938576),(1406,66526292402207),(1408,136904567234743),(1410,136354475770032),(1413,27985223740),(1414,208913383776285),(1415,25635987503),(1417,229254013558861),(1420,25502244956),(1423,959376683940782227),(1425,1603340847884836932),(1427,25636462686),(1432,10920724715757725982725),(1434,128104447385748),(1436,4464364293807875063816),(1443,544987235649757215),(1447,14942340134597927993410),(1448,14610298741271156064322),(1454,9445687828371732676624),(1458,495449291633688608),(1464,25703448636),(1466,436900845062627357),(1467,11275591720),(1468,1585320401457348681),(1471,756684461185761320),(1472,62871669684270893469147278),(1474,1153045213558153375),(1475,59380540866640),(1480,11274731560),(1481,210014103625815),(1483,9003038044695926472852),(1484,25703522396),(1485,118208775372840),(1487,118208774602782),(1488,262472003526792244406432153644),(1489,950370033166598281),(1490,136905708314825),(1491,3375225),(1497,25636356175),(1498,195719982784580),(1499,59380540883024),(1504,1603340847884836900),(1505,53332421566496),(1506,66527835963448),(1508,136904298971356),(1509,262470492037476332793527459884),(1512,16040706225),(1513,15089819494550180372486),(1514,136904298799273),(1516,1031427680908943508),(1517,123709958094929),(1520,1031445275242733749),(1522,206716306645045),(1524,11363739315200122396692),(1525,140754200477877),(1526,1121524411662123108),(1532,1098995421161300116),(1533,1035920832222511120),(1535,1121499673456427156),(1539,17180385329),(1542,8560329692229227577479),(1543,1878054926186635317),(1545,11342610567),(1547,11363464596172743024660),(1548,229254684647484),(1554,12986944728737324982289),(1556,1657385142522028080),(1559,1585320401322639391),(1563,206716306628649),(1567,66527701991480),(1573,25300926543),(1574,1031442526463664276),(1583,210014103674967),(1586,140750106321055),(1590,210013029638203),(1599,93089354384378223936118804),(1600,123157584019486),(1601,123151745204254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a45e5820f0219 0xac435d85c70ab6 0x1c243888713113a 0x11dc4da823f139e) (w 0x150431886010a86 0x98c00584070a36 0x111422880df0256 0x18c23b888f08a6)) (q (w 0x14a402d83d1012e 0x222449d40a38146 0x1e54276871b01bf 0x20dc14a802b136a) (w 0x18c29480a30f92 0x16c06980a1012e 0x28e4bc837680b7 0x27c07bc0b70029))) (q (q (w 0x273c3bf80a3023b 0x20ec42382951536 0x25c131805b0f9a 0x18c06986cb0142) (w 0x23404a80da80b7 0x25e5ff802a80c7 0x23d2050c9db05d9 0x3c00a40a3972e)) (q (w 0x119c0b6845f01a7 0x4e00980d2824b 0xbac0b4829314d5 0x34e17c887d1616) (w 0x4ae2388445111d 0x27120aac52d169d 0x1504119400f801e 0x16dc07385c482bb)))) (q (q (q (w 0x98c00587130e42 0x227448b80d901cf 0x227c545416d8d1e 0x6f20bbca4302e7) (w 0x2f5441785cd04ee 0x181c45541bd80b6 0x32a080c1010a76 0xc2c57940cb88ba)) (q (w 0x4dc26d84d704b6 0x2e942b885810a1e 0x20e041865a826f 0x25941b08205153d) (w 0x1df401a8037090a 0x14ec51a822f0d8e 0x16c041885300aa 0x1cea041c50f037a))) (q (q (w 0x1aec10e83c30946 0xdc390896506c2 0x545678889006a 0x143c51a822f1276) (w 0x4443fb844d00aa 0xf64097850f0106 0x93c2da84a28107 0x87409085570e72)) (q (w 0xf0c4b281a1040a 0x21c4058361006a 0x1d6449e86af0b26 0x222c15886bb1292) (w 0x1c6c38f87210bd2 0x317c11184770e46 0x1fd441b883900aa 0x4dc015808312ae))))) (q (q (q (q (w 0x143c0de805b07b2 0xf3c09c4083825e 0x14a450888ab0e12 0x3ba09bc4bb0a76) (w 0x4dc228849b0652 0x14a425d8a431066 0x143c2c9890881df 0x14ec077413780aa)) (q (w 0x20e041813681df 0x15540908205114d 0x1c7c43e82b11782 0x50453d41378e36) (w 0x143c45381a1040a 0x1134200413980aa 0x160428841c987d6 0x77e02d85af0b56))) (q (q (w 0x14ec2ac8a390dc5 0x24a4102872d07aa 0x1f3c18e878b06d2 0x8c4d4876d00b6) (w 0x7c602d87cf063a 0x7c43df859103bd 0x15820f8c5cd067e 0x17345f58575034e)) (q (w 0x7c60f8802b0b0a 0x22c04881530bbd 0x14b451e8bcb06d6 0x1efc080816d0a5e) (w 0x120c23f802b03f6 0x125429d834108de 0xfac3e880230f82 0x1d3422b87cf063a)))) (q (q (q (w 0x2ae2045c05b03e2 0x122c0d64091862e 0x2a9425b84b307c2 0x54e156802a8203) (w 0x10420f8c8eb0f91 0x173404541f59232 0x5402b8a348117 0xd6c0fbc3df016e)) (q (w 0x10420fcc4b3096a 0x7e20fdc35b128a 0x16bc28881fb0926 0x160c52482610ae6) (w 0x173402d808b0f8e 0x163c0ef408b867e 0x173419f808b0f92 0x7e648f87cc8117))) (q (q (w 0x1f1402d87cf093a 0x6b2045c5cd0116 0x7e20fdc5cd0b52 0x22c3b685cd0592) (w 0xcaa0fcc1d70f7e 0x7e2100c58f07ea 0x8043e484b70882 0x1a320fcc5cd07b6)) (q (w 0x14a459186c9113a 0x32c20282f10f9a 0x16c3e781f903f6 0x75c3df808b0eda) (w 0x1c8c2ff84268197 0xc742428893112a 0xaf402d87cf0046 0x22c3b685cd03e2)))))) (q (q (q (q (q (w 0x1f140eb87bf0b06 0x4040ef40cb8196 0x1c6c19b874d024a 0x173402d87cf1486) (w 0xac2c780cb0f8e 0xd4c538410194a2 0x16bc47584b503be 0x4020f8c58f0b9a)) (q (w 0x4060f8846f091e 0x23bc2c082770f99 0x1a4402d87cf0b9a 0x32c3e3808b0eda) (w 0x290a045c1010f92 0x2a043a640cb932e 0x2fc4a187c88203 0x28d40668015010e))) (q (q (w 0xf4424f87c500a2 0x32a0f8c08b0f96 0x42439681f108fa 0x16c3e78b770eda) (w 0x7c604587cb089a 0x2d94503847d173d 0x16c3e7853b03f3 0x7c404587cb089a)) (q (w 0x39c35d810e83e3 0x53c23d847311d2 0x39e226853b16ca 0xaa087c5f90055) (w 0x2dfc06641fb95a2 0x1cb406580a907a2 0x41c084847d0e9a 0x1f3c2208b770eda)))) (q (q (q (w 0x1f1c04587cb00b6 0x2ed43e6420183e2 0x1c6c23481e910fa 0xbc40f08c5f0f8a) (w 0x14ec1cf84130f92 0x1da0f4c05b0f9e 0x8040f887c70b06 0x1de04587cb0202)) (q (w 0x1f2c3a6845303f1 0x40602d87cf0a76 0x14ec3e5844103f1 0x22c03b805b0f9e) (w 0x7e405481e883f3 0x7c43e380770202 0x3ba03bc08b0f96 0x25e45cd408b9732))) (q (q (w 0x40614f86bc81df 0x12820f4cba30199 0x1f520f8c3c908ea 0x167a0fcc077000a) (w 0x14ac3e242018046 0x4041e8872d0056 0x1aec01184a104ce 0x114c03b87d50e02)) (q (w 0x83e31e87be8203 0x3f41c3835511d1 0x12841c281cf057e 0x16dc2e386bd094a) (w 0x1aec37c888b089a 0x1bdc44e8af90e02 0x23a207ec47d0b3e 0x281c2a5838518da))))) (q (q (q (q (w 0x22743e887c10f92 0x73c38086bb0dee 0x1be444585b70d7a 0x8c03b87d50b3e) (w 0xe1c23d84a0843f 0x90623e8b468473 0x2ddc5c8802b0eda 0x6b41fb8461119e)) (q (w 0x2a423480770faa 0x1f5401188ac84b7 0x83e23e820f00ee 0x225c3df802900fd) (w 0xe1405c816b084a 0x221444e86bb1486 0x1bdc38089cb1116 0x281c10087030df2))) (q (q (w 0x83c3b680bb0f92 0x1f44011825b0742 0x1fe03b87d5067e 0x1f54080c1010401) (w 0x281c080416b80ee 0x1d3403b87d50176 0xeac10f410180fe 0x1f245e1832716ca)) (q (w 0x2364626420f88fa 0xaf41f18b750f9a 0x41c10780c10f7e 0x114c080876d08fa) (w 0x1fe1fd807f0e9a 0x8c3e7853b1789 0x1d32080c0770faa 0x159c3b6860901ae)))) (q (q (q (w 0x1f3420a88070a52 0x1b7435283f70056 0x1e2c011835b035a 0x283c3df80770faa) (w 0x207c27885250f92 0x1af20d6c07f0f96 0xa7c3b688c10882 0x1f54011802b100e)) (q (w 0x1efc03f87cb00ee 0x83e29287c9141e 0x230210fc6810d15 0x201c3a6876d08ca) (w 0x6b410f802b041e 0x283c3df80770faa 0x1fc3e585250f92 0x2274542826480ff))) (q (q (w 0x8c03f859d0dee 0x283c3df80770faa 0x31a03fc5250f92 0x36455684830576) (w 0x222c5c985c3178a 0x167c37b889d0df2 0x83e1868490835b 0xaf4015812d0e05)) (q (w 0xd6c3b688cf0402 0xfd4011837b0176 0x2e7c15e81008047 0x1de03b87d48203) (w 0xaa053c0a70055 0x19342d6412d846a 0x15f42b984130872 0x156210fc583082a))))))) (q (q (q (q (q (q (w 0x17aa11ac543161e 0x31e47480c707a2 0x96e0e383cd06a1 0xd141a381d30845) (w 0x227444281ab046a 0x1c0433e86f70762 0xfc2cd86ff0562 0x12c442a41ab9346)) (q (w 0x2c9c53783c308de 0xac437b889d15f6 0x112c01c41d38dfe 0x3140ab86290e0a) (w 0x2ab41e684590a76 0x14c406385d7038e 0x16e42db844103a6 0x222c43e81ab0466))) (q (q (w 0xac437b83b10df2 0x10c01f859b0dfe 0x1bdc44289711346 0x3043fc40398b36) (w 0x31e14f81fa818b 0xaa0abc25f0055 0xa9401541ab84ba 0x74e155802a838f)) (q (w 0xaa055c0ab0055 0x274015425984b2 0x9762c2802a813b 0xaa12fc58b0055) (w 0x8ec09d42658b12 0x4fe11d813e8277 0xaa12ac2550055 0x2554015426d914a)))) (q (q (q (w 0x9ce36e802a84e3 0xaa057c0af0055 0x241c01542958e56 0xa96334802a8537) (w 0xaa154c6810055 0x80c01542ab96ba 0xab65f0802a8407 0xaa160cbd90055)) (q (w 0x103c01542c3919e 0xb864ef802a859f 0xaa0eec23b03b9 0x56c01542e989f2) (w 0xbae58f802a82b7 0xaa17aca590055 0x76c01542fd9512 0x69e0d3802a83b7))) (q (q (w 0xaa184c6db0055 0x6cc01541f383e6 0xc2e56a802a8367 0xaa0ddc1bb0055) (w 0x294015428b8516 0xc961e5802a814b 0xd220afc23b02bd 0xdd401543278476)) (q (w 0xcae490802a8653 0xaa159c2b30055 0x1bc015419f833e 0x17e02f802a80df) (w 0xaa0a2c1450055 0x34c01540a38146 0x83e11d820e81a7 0x20f2015c21f0055))))) (q (q (q (q (w 0x1af210fc84300b6 0x213a11dc60d08ae 0x69c0ed43318c96 0x9a429e82210882) (w 0x84459c433581ba 0x5e00b8846866f 0x312c19e823d047d 0x227437c888b0a52)) (q (w 0x8f637f82b10dee 0x183219cc6f90d06 0xa4c0a986cf08ae 0x1be406988470582) (w 0x1bc35788290b36 0x5d40ce87f704f6 0x54c11d433d906e 0x34c42382c10526))) (q (q (w 0x1be403786af1052 0x34e19e88370b3e 0xcca11dc733101d 0x8ec06942c1886a) (w 0xcf42cf87031396 0xeb424440d38fee 0xca211dc5c50b8e 0x1bc0ed8341816e)) (q (w 0xaf43bd844101a6 0x115c30681530fee 0xff46074345906e 0x28fc2da844b0f1a) (w 0x148411e85411896 0xd141d386490c52 0x203442582bb056e 0x1c0c2f486f90fee)))) (q (q (q (w 0xcf42cf86f7113a 0x20dc22a80d30f92 0x1fdc48a8334847b 0x1be444587031396) (w 0x121c22b860d01a6 0x227411e823b0b8e 0x126419e859f0dee 0x20dc223880d08aa)) (q (w 0x1bc1a0423b9096 0x1dec50888470526 0x222c11d85bb057a 0x1fdc19e859f0df2) (w 0x88c031826a847b 0xfbc01f84d0866b 0x100c47f801b060a 0x1c0c4e583350812))) (q (q (w 0x1be444585bb1186 0x14841a7401b8b3e 0x100c182846d070e 0xfe09382470812) (w 0xfc47f8063030d 0x176c332823d0036 0x203442582bb056e 0x1c0c30f89cb0fee)) (q (w 0x19f437b889d1186 0x1f242dd81cf0e02 0x16dc2968a1101a6 0x167c37c888b0476) (w 0xb0200dc33d106e 0x73c4c6829700c6 0x8840d5403f8b8e 0xfb421a86ef010e)))))) (q (q (q (q (q (w 0x212c31483330896 0x171c0e78293101a 0xa0c4238265113a 0x6c17d8893007e) (w 0x16ec2db8a110a5a 0x1fdc406884b0476 0x222c46187031396 0x167c37b889d0df2)) (q (w 0x34c3e4833d106e 0x50455184d88037 0x149c2ac834f0ad2 0xb8c0c482f10242) (w 0x273419b867907aa 0xcfc2cc8211008a 0x1c0433e87030c3e 0x5bc2d186ff0562))) (q (q (w 0x18e05c877a807f 0x290a069c19d0035 0x12dc237844116e2 0x13420c4c3e1096a) (w 0x3641e041cf856e 0x211a110c53b1486 0x142c088423b84ee 0xacc28f8414847b)) (q (w 0x25e4360428387ee 0x25442c3841507f2 0x1be4445808701a6 0x1fdc40b827b0b3a) (w 0x2c2c42342c1833a 0x1fdc13d859d0df2 0xb061608305833a 0xf7c032821700e5)))) (q (q (q (w 0x2942318057128a 0x1b0413982a505d2 0x4c40668979077e 0xb0412f80ab03f6) (w 0x85e19f80d30f4a 0xacc14185870609 0x1fdc069821708ba 0x114c35e4217833a)) (q (w 0xa9614f827b0507 0x22143d181d90849 0x6b20ecc5c1113a 0x167c37b889d18be) (w 0x2ed402a8090835b 0x249454987c70596 0x1c24387861d0786 0x13844ab8a111156))) (q (q (w 0x15d40ab40918a52 0x2c4c5e541578aca 0x52c36b820d0706 0x120c29d814d14fa) (w 0x18343b342c188fe 0xc160838c2e8597 0xfec22680d31089 0xba40f580cc866b)) (q (w 0x9f419b41eb8156 0x253a174c829008a 0x2ac184884f0516 0x96409082e88517) (w 0x74406642e98156 0x2a7414582e90e76 0xc9414d857d0fee 0x1f2405585870356))))) (q (q (q (q (w 0x110416141d183d6 0x67419d893a8517 0x43c2e6884507a2 0x7ac14586cf109e) (w 0x20a40a9875b0526 0x1b04055897883d7 0x7460e881eb07f2 0x7443f781e91539)) (q (w 0x4120e8c7a50156 0x17243e441eb8212 0x11f415e805b1092 0x1cec1eb81ea8517) (w 0xf920f5c28b009e 0x44428587c9136a 0x24ec3fb82bd03d6 0x16c42480cd033a))) (q (q (w 0x1b041fc84150882 0x4462c381d112f2 0x1fda0f5c29f042d 0x213c068828b833a) (w 0x17da068c1d10222 0x16dc14084a1046a 0x222c44e86bb0562 0x1bdc38086ff052e)) (q (w 0xf442cd86cf0df2 0x55e0ab80e48223 0x173402d823b1091 0x1ccc1c14235909e) (w 0x6743fb814b02ea 0x16c424853b0f92 0x126411a823d109e 0x2a447a4235909e)))) (q (q (q (w 0x1134294853e8477 0xf442298b86847b 0xdbc05488290eb6 0x21242948235108a) (w 0x22a140c84f00b6 0x20dc045c44d047a 0x2124406884b0502 0x213c11a884500b6)) (q (w 0x8f64278655108e 0x21fa140c655109d 0x20a41e88b870eca 0x14ec045883706de) (w 0xa0442384bb0a52 0x2124406884b047a 0x213c11a884500b6 0x9dc1b28846847b))) (q (q (w 0xa06427805b1092 0x13c4148c250e75 0x222439086bb00aa 0x2b3c2c887f70ef6) (w 0x2114427823d0136 0x42407f429b846a 0x874148873b019e 0x68c34a82d305aa)) (q (w 0xa6c51a86c1006a 0xa042d2809b0ef6 0x15d42b78235108a 0x213c11e85910fee) (w 0x234c0158836806b 0x21142208453089a 0x26e4278035046a 0x14ec10883d713d5)))))))) (q (q (q (q (q (q (q (w 0x212402f873b0216 0x1f2411a884500b6 0x17e04d884f006a 0x22c42389790651) (w 0x16c424880d1096 0x17c067c235108a 0x7ec41b405f909e 0x15a02fc05f01ff)) (q (w 0x3344bc82950a12 0x3942ba85af04ba 0xf3c106822083f7 0x3641198b870aaa) (w 0x2b3c23980b90fee 0x22741588a431066 0x212c2dd87090e22 0x26c11a8845101a))) (q (q (w 0x212401a87c90a76 0x4c40f2884f00b6 0x17e3d2805f0526 0x6743fb89b5182d) (w 0x1f4c42380d1010e 0xd43e4805b1092 0x17a4549884f106e 0xa7c4a487150e1e)) (q (w 0x26e02f8235108a 0xd0a110c14b0705 0x17c4da822301ba 0xa3a11ec09b006a) (w 0x30a43d5832702f6 0x211c1588b011052 0xa7c4a4808b0e22 0x2124406884b0a76)))) (q (q (q (w 0x37401a87c900b6 0x8f43fb809307f6 0x211402f809b089e 0x13a202fc84f046a) (w 0x34204dc53b0296 0x17c3ad88370152 0x19c08680e681a3 0x180c0a58a1300be)) (q (w 0x344226843f0c4e 0x21144068193108e 0x88415b8223046a 0x21240a787c90a76) (w 0x213c01a89b500b6 0x55456940dd9096 0x1cec10883d71256 0x113421f862701ba))) (q (q (w 0x211c0a782b701a2 0x26d429d81930442 0x2114406884b0446 0x212401a87c9046a) (w 0x2b3a06ec84f00b6 0x20a41e880cb0172 0x212c04588471602 0x213c02d8849101a)) (q (w 0x22e11a8845089a 0x211c05c8acf02e1 0x8d4422808b01a2 0x16c42480350f92) (w 0x33c4274035909e 0x1d6c0a980a701fe 0xd43fb80dd00be 0x2a45f4875a806b))))) (q (q (q (q (w 0xd202fc035010e 0x227406f408b8b36 0x6743fb808b0dee 0xd40e880d3108a) (w 0x33e0548a9c8117 0xd7419783590199 0x3418687ef1746 0x37614f875081a3)) (q (w 0xd7427f80d1005d 0x2e8c1fa830d06c6 0x257a017c7ef001a 0x3464018acd0446) (w 0x2afc3c382b5098d 0x4ec0d880d10172 0x2e1c29384dd0242 0x1d9c433829f08a6))) (q (q (w 0x77428487d510b2 0x15f42b9830d0b0e 0xbc05083c30af2 0xd43f783f7001a) (w 0xe3c23540d187ea 0x11e44658a0881bf 0xa7c1688787020e 0x13fc06840e788a6)) (q (w 0xbc05080df041e 0x34600687ef07ee 0x231c09a83910a6d 0x15e418685871462) (w 0x151c06840ff805e 0x3fc3f7800d1746 0x3420581e881a3 0x157c0a3413b8fde)))) (q (q (q (w 0x249463f824b0e32 0xa7c38186f70bd2 0x214c3ae88550b3a 0x1c320aac6590f96) (w 0x48c093855f028e 0xbca091c2510496 0x7f411941478412 0xf74007417b8b6a)) (q (w 0x844474872506fe 0x51c0bd855b0256 0xa5c14e875b10de 0xf0c1f48123053e) (w 0x249444287030bd2 0xac438086bb0dee 0x25fa091c59d0dfe 0x1d32095c29f08a6))) (q (q (w 0x2bec09587610246 0x167437c86ff0562 0x9432c83c302aa 0x2894176808709fe) (w 0xc3409d86a5041e 0xbc05083f51346 0x3443f783f7001a 0x69c06f40d181fe)) (q (w 0xbc05080d1055a 0x1fbc006857d07ee 0x2114095875a805f 0x51c0bd855a8143) (w 0x1c940f883d70422 0x4ac14b87610e9a 0x1c0435d86f912fe 0x19642ce86ff0562)))))) (q (q (q (q (q (w 0x9422080a102aa 0x34632c859d0df2 0x101423189db0621 0x5402685a7061a) (w 0x3b206fc02f0fde 0x19ba019c35d0066 0xa743b0874d028e 0x11e44bf812b052e)) (q (w 0xcc1e184430942 0xac405081551632 0x1c0437f888b0d76 0x3442ce80670df2) (w 0x9422080871346 0x3032012c659009a 0x2fc01240a189fe 0x143401b835e804b))) (q (q (w 0x28454e826d004a 0x1fbc00a80df009a 0xc3401780cf0b4e 0xde3f7857e804b) (w 0x1d9c42c83c301cd 0x9b401b835f0a12 0x2fc0128035009a 0x33c3f7801501be)) (q (w 0x194201bc30d005e 0xcc09587450d6a 0x21643b3804d0882 0x9401b83630a12) (w 0x1fbc00a804d01be 0x2a74067830d04da 0x3a012c02f0b4e 0x402007c3f907ee)))) (q (q (q (w 0x3043df40238046 0x31a011cac90046 0x11dc0b5402f8526 0xeca019c0230f96) (w 0xad4019874d02a6 0x22742cc84770b8e 0x8c3e582010dee 0xec424682e68067)) (q (w 0x107450387c10fa2 0x11143e582010dee 0x1aec03f87c5032e 0x1f2c01982010e02) (w 0x173c0bc40378046 0x222461287bf0e5a 0x1db423c807f0f8a 0x16643c5874d006e))) (q (q (w 0x1c0435d86f7113a 0x252401187cb0402 0x80437c888b0066 0x2be2019c0230f96) (w 0x2a2c3e6403788fa 0xfd422084150b0e 0x1f2c4a4874d0152 0x28601987c90046)) (q (w 0x284149807f000d 0xcc3e483f50882 0x1f2c4a4874d0152 0x4443e240a18046) (w 0x1f2c3e080a100fe 0x2ac07740238046 0x8e01180330f92 0x8c387891b0401))))) (q (q (q (q (w 0x11bc5ed402380ee 0x8c0fc87c68067 0x8c29287c88047 0x1cd402d80088047) (w 0x2e0403281c28013 0x3844c6406586da 0x1de15d8887113a 0x16640818565007d)) (q (w 0x120c1d7403f82de 0x1fe44e83870a8a 0xa050c9fb0b75 0x260c04780e30452) (w 0x272c2f48077182e 0xe9c38186f90dee 0xa7c11186bd0b3e 0x50c00c819e8007))) (q (q (w 0x143fb40198a02 0x148c433408f8fea 0x142c26b40c7909e 0x346084873a819f) (w 0x166c37c83351401 0x3860458847006a 0x5e01a808b002d 0x110422981db0eb5)) (q (w 0x38441b815b0116 0xbaa00bc0170932 0x2bc06482f505fa 0x6c49d897901f6) (w 0x5c422819d00de 0x8a00bc0350116 0x2d400a401b834a 0x5e00b80bf002e)))) (q (q (q (w 0x272c4d1823908d9 0x167c37b889d0e06 0x12e025801480df 0x242a045c58f0ca9) (w 0x9c205ac0bf016a 0x30a05fc7bb0b9e 0x5c3b3810b08a6 0x2fc3a240c382a6)) (q (w 0x1eec0e982c50186 0x2c429940bf8932 0x1dc42a787308187 0x52c38b40e18ff2) (w 0x1fe457e877c81cf 0x23c57e877881db 0x210a077c41d000a 0x107407780ff8662))) (q (q (w 0x89a080c01701df 0x6d416b4103817a 0x2cc1328ae7027a 0x25e405780150356) (w 0x44612c8017083a 0x25e04b81b30201 0x25c0968c130029 0x25e06181110206)) (q (w 0x2164061c27d139d 0x712080c77d0ff2 0x200c3c3876708a6 0x2b3c30d89908223) (w 0x8c0ad88388247 0x1df43fc8101158e 0x30c3fa4101802e 0x1bda061c8430ef2))))))) (q (q (q (q (q (q (w 0x23c2ce87790b2e 0x4ae0ba841d000a 0x4ac3c38add1005 0xa4c00b841d0596) (w 0x54154822f02a6 0x4ae3578979012e 0x14409585cd03f5 0x26da095c6af019a)) (q (w 0x4b602d84e30332 0x1de43fa80e71079 0x80c1dc83c3025a 0x33407281fb0076) (w 0xa142e6810f01aa 0x54c00b841d00b6 0x396011812b012e 0x2fe44a283df00e5))) (q (q (w 0xb8412a813d082e 0x30c00b40738566 0x4ee0028330825b 0x9c40ff8073025a) (w 0x440428131135a 0x5c20e80c9015e 0x25c0e381d302a6 0x8bc4bc80e50046)) (q (w 0x1b3a008c12b0456 0x8aa039c6050716 0x107409d40858256 0x12bc0328012815f) (w 0x12405182730832 0x30c12f80cd0566 0x34042822f015e 0x8c072801105aa)))) (q (q (q (w 0x71c0e98153002e 0x1fd2008c12b012e 0x126421877915fa 0x12e06682eb0095) (w 0x64119895701b1 0xec441d84490b72 0x46c367888b113a 0x1fd42cd86f90dee)) (q (w 0x344138843107e 0x14434805c8033 0x12c165801900bb 0x1734006813103ca) (w 0xa4c00b841d1346 0x4ac04b81d302a6 0x1eec10340198022 0x140e381d3015e))) (q (q (w 0x2cd40ab404b802e 0xbac0244065951a 0x4640ca884d0192 0x4c2024c1d3083a) (w 0x3ba042c00d0e52 0x5c20e80c905d6 0xb14185893c8147 0x66c16d80a301f6)) (q (w 0x25e40668049010a 0x19402581d3002e 0x25c09580110032 0x2fc08287868023) (w 0xf5c08584431006 0x9f435e401988a6 0x114c00c87450e62 0x57430240198526))))) (q (q (q (q (w 0x9f449582b7030a 0x11dc1e983d70422 0x643b387250ea2 0x24e40ad810f0046) (w 0x54c14980171346 0x66006813103ca 0x8c42c827d00e5 0x1fe441c815b021e)) (q (w 0x5c4d1801910aa 0x7ec42c40198526 0xb1416d88d5000a 0x1d7422b89ff0efa) (w 0x54c14980170ff2 0x6400681c703a6 0x16ea024c0970022 0x196226804b8462))) (q (q (w 0xa4c00b80190092 0x228200cc0970022 0x12620e844d159e 0x1fe43ae8a330ef9) (w 0x43c08040498092 0xaaa039c83902b6 0x43c41e87f501ce 0x216011801700b6)) (q (w 0x54c0428abd0221 0x2b3c13882b500ce 0x5c20e800d0406 0xaac0838122810b) (w 0x1cc042815b0eb2 0x80c13882b50092 0x1074006801900ce 0x25c0a98293002e)))) (q (q (q (w 0x52c2e540198022 0x940ad882b0046 0x254c02488511072 0x54c149805b10a6) (w 0x1df424287f9057a 0x4404b8101002e 0x20bc07387f28093 0xbc403382430bfa)) (q (w 0x110415480a500ae 0x33401581bb0076 0x2b3c0ad802312f2 0x16c00b841d0092) (w 0x4600c80110b9e 0x1d643fa81c50ef1 0x4430d804b0c36 0x12404b81530526))) (q (q (w 0x209a008c22f002e 0x664ab821f102a 0x5da008c2a30021 0x2f4167402b890a) (w 0x1260088017000a 0x1444e8a851279 0x1243fa8ba70156 0x440558017000a)) (q (w 0x239405780168093 0x5405b80490022 0x5405e8011013a 0x3da024c011013a) (w 0x5a025c011013a 0xb043bc40578a46 0x15c24287830ee2 0x2ac4d1802302ea)))))) (q (q (q (q (q (w 0x12c024832b0022 0x20ea02bc017063a 0x7cc3bf87fb158e 0x2ac00b828500ae) (w 0x12742e6832b0022 0x1dfa02bc04b0092 0x247c011894110e2 0xf0c02b88bd0436)) (q (w 0x173424e804b0772 0x29c20e853b0092 0x12e00b80110156 0x1d444708107023d) (w 0x29c04380e70ff2 0x1df432d877880af 0x2dc055808700ae 0x540258017017a))) (q (q (w 0x15e0118011013a 0x2ac00b808300b9 0x17602b833f0022 0x12c41c861b0121) (w 0xf40a2883b014e 0x15c00880ab00ba 0xf40f088da807b 0x12c00880ab1072)) (q (w 0x7b41994057802e 0x14b45d08925113a 0xa8414c868f08fe 0x28f418e852313ca) (w 0x1d74415845714ca 0x268c1f5865b10aa 0x12c00880a7010e 0xf600b8057007a)))) (q (q (q (w 0x1e423f85dd02d9 0xfac586893313ca 0x1a3c44e888508ae 0x12e51e89170e26) (w 0x10ec42d89c910a5 0x2dc3fe87810592 0x2743628087017a 0x29c3b0801708ae)) (q (w 0x2ac024805b107a 0x1ff202bc03d0022 0x20bc4d1832b0096 0x2ac41e808700ae) (w 0x29c024805b0ec2 0x12e00b803d0022 0x94c18285d10ff9 0x28f446186b508ae))) (q (q (w 0x20f40438057105e 0x4405387610156 0xf40258853002e 0xd9a008c04900b6) (w 0x5e1118023136a 0x1d7c17c89bd142d 0x1d1c2c083c3090a 0xc7405c88ef0772)) (q (w 0x16c3b087570ea2 0x21b201ec41d07f6 0x1ff4024c48502b2 0xda433187710fe6) (w 0x12e1f5805b01aa 0x16c3fe83eb0091 0x1cc402282568093 0x1dc403689290046))))) (q (q (q (q (w 0x1fcc3fe831d0092 0x77a024c05b01aa 0x814024859100f6 0x16c06a803d0096) (w 0x1d8413b875e807b 0x1ff413b84de8093 0x16c01e833f0206 0x20ac0228774807b)) (q (w 0x81413b8851123e 0x5e433180230e7a 0x214c3fc875d00f6 0xf602d80d5007a) (w 0x187c123824505c9 0x139418f808d012a 0x179c32d80450d7e 0x7843a0819708ee))) (q (q (w 0x268c03d81790046 0x113402d80d50022 0xf402d831507a2 0x5e44f880ca8097) (w 0x12c41787f308ee 0xf4226805b01aa 0x1d840f087568097 0x12e01e804b00b6)) (q (w 0x2cc44286b301c1 0x178c028801510ea 0x196c04380cd12f2 0x12c226849908ee) (w 0x125c0e4403d807a 0x2f4c461888b0cd6 0x32c191871b079e 0xfac0f084951486)))) (q (q (q (w 0x196c04a8477089a 0x12c15187fc8097 0x16c4d1865b010e 0x1214640404b8022) (w 0x173402d88530a46 0x21440b8802280af 0x32045d28083090a 0x1fe42c880571056)) (q (w 0xf42e6804b10a6 0x28b201ec3fb00b6 0x28bc01e404b853e 0x8bc3c0403d8022) (w 0x16c3cf8ac700af 0x2b1c3bf405d807a 0x122033c03d093a 0x354033806d145e))) (q (q (w 0x142c2e6801100b6 0x5443c0406d951a 0x1b45f68ac7015a 0x3540088a8d0b9a) (w 0xb401e83eb00b6 0x1740d4402d80ba 0x88c01689b5054e 0x4202ec011007a)) (q (w 0x158c4e6406d802e 0x186433b86e50316 0xf5402287930266 0x15c403688630e82) (w 0x14440ef84c10b02 0x3541b48929040a 0x17454685cd00b6 0x26d41f58149067e))))))))) (q (q (q (q (q (q (q (q (w 0x8c008803d0446 0x5c3b0406d805a 0x26d411182af00b6 0x441f5803d005a) (w 0x1b400b878080e7 0x26d4153805b00e6 0xf40088223005a 0x1ddc48f8066802f)) (q (w 0x88c01689b5054e 0x1742e6803d0022 0x4945e44067802e 0x6245c28049059a) (w 0x12742e6805b123e 0x29f4190864880db 0x26c50a85bb1062 0xa4c102806700da))) (q (q (w 0xad415b82d905b6 0x268c29d814f0442 0xb44da82af0046 0x4401e822307d6) (w 0x15c00b805d0b9a 0x16c01689b5054e 0x5e008803d0446 0x14ec5218a470299)) (q (w 0xf605d8034805b 0x166400b85250069 0x1e0424e877c802f 0x22c0dc405780b6) (w 0x19e49b803480bb 0x1fe43fd8581149d 0x1ce05d877c80db 0x20e40f08083104d)))) (q (q (q (w 0x22c2858035151a 0x1e62cc8017043e 0x73c0238b310499 0x185c31a8323131e) (w 0x11dc0c8802d037e 0xe0c11189a303c2 0x8c29d814b136a 0x284c3bc803d008f)) (q (w 0x26d441f85cd1072 0x1e4011814b0022 0x10c43fa8599043e 0x301c1c1407b802e) (w 0xd418e853b14fa 0x1ec48f88eb104e 0x1e401189b50296 0x20fc00889a30b02))) (q (q (w 0x10c43fa8599043e 0x9dc41d4079802e 0x5c2cc821f00f2 0x2edc05d89f880f7) (w 0x209c00c83d1006a 0x1e441d852900b6 0x173441c8599043e 0x20a00cc01700f6)) (q (w 0x10340118019067e 0x1fd403c883b0a52 0x1664008821f0862 0x63432b4017802e) (w 0x14ec09c813711a2 0x154287815f0282 0x660088017004a 0x16dc3af84410779))))) (q (q (q (q (w 0x317c38d888b1292 0x160c008801910a2 0x15cc5ea80250a76 0x143c2d9803506de) (w 0x1d7a00cc599002e 0x1c6c44589490c82 0x64294885118be 0x143c5ea85b3006a)) (q (w 0x5c2cc8011004a 0x27c425140198a76 0x110402787770e6e 0x29b420a80cd0162) (w 0x15cc4a487570152 0x1c8432a888b0d76 0x11dc62f882d0e36 0x5c2c1801103c2))) (q (q (w 0x1e629480190a76 0x222c4a4823b0ebd 0xfd423e8a430e36 0x1e401a808b00ba) (w 0x5c2c185990022 0x214203cc5290032 0x5c2c1808b149e 0x11040fa84b680f7)) (q (w 0x2dc14f877f13fe 0x27c05486a70092 0x75c2b989a111ea 0x16c42885cd1492) (w 0xd400b85830022 0x1262cc852900f6 0x290c5c984831795 0x20e29d889d1126)))) (q (q (q (w 0x2162dd89fb049d 0x14cc06680f501e1 0xa4c14f875d0152 0x20c3848635010a) (w 0x17641118121026a 0x15c42b987f9019e 0xd9432a850b0b9a 0x1ec01a8049025e)) (q (w 0x14a4296852f00f2 0x444d185190a4e 0x6400b85830b32 0x154c1e888508093) (w 0x292432a85cd105a 0x10541788573176a 0x1e600b85830826 0x8143ae85cd05b9))) (q (q (w 0x1d5c2a9855507a2 0xa7c22080790152 0x1b8c2dc85b70526 0x5c00887090d92) (w 0x2a34285877e80f3 0x317c05b877d00ae 0x27c03e8015006a 0x5c02d80d50b32)) (q (w 0x1df40c788f480af 0x25e400a80b107f2 0x10aa03dc0170b06 0x163c02e83f5152a) (w 0x15c03d8477006a 0x11bc49280170b32 0x12403c889d1486 0x31202bc53b0032)))))) (q (q (q (q (q (w 0xaf401a805d949e 0x290c02b847d090a 0x12403c889d1126 0x5c2c185990032) (w 0x160c02e40198a76 0x178c3b84049802e 0x121464181d700af 0x16645218049006a)) (q (w 0x3742dd4049802e 0x75c5e484cd0882 0x320c00b80110b9a 0x20aa02ec46f090a) (w 0x5c42880250f72 0x75c3dc84de80f3 0x14ec00b805d00f2 0x1f4c38e8a5512c6))) (q (q (w 0x222c00c802310fa 0x17600880490e36 0x17401a80c100d9 0x12438d887d0fa6) (w 0x6401185990022 0x160c52780728093 0x1b8c54c405d802e 0x83411988e91116)) (q (w 0x120c23f86d7124a 0xc7401684eb14fa 0x215442880251056 0xb60a5853b1346) (w 0x18dc44580a1182d 0x1ce321826a80db 0x15cc03640798296 0x292416c829300f2)))) (q (q (q (w 0x17401a802d0b9a 0x88415a82bd056e 0x88c4da8883029e 0x160c00885990092) (w 0x64011853b002e 0x11c28c89e6805b 0xb5c102806708ee 0x160c2cc806d0526)) (q (w 0x14ec11082b5002e 0x8c0a589b51426 0x126008802d0032 0x1a1c01a851d008d) (w 0x166402483e907ea 0x88c0168019002e 0x26d40a580730022 0x6401180110446))) (q (q (w 0x1fca024c381008f 0x40c02ec7fb004a 0xd423b81e102e2 0x8c01680470092) (w 0x6600b85990032 0x16c05980bd0d89 0x2f400a402d8032 0x12608e85fc808f)) (q (w 0x16c3c0833f002e 0x1b6229826680cf 0x6f40ba87950045 0x19c036885300e7) (w 0x1c4c44e86bb10e6 0x4414f8a8b0e12 0x216c19f802d0ffa 0x16c00c8017004a))))) (q (q (q (q (w 0x18bc22083e280cf 0x2a411789790f02 0x1ff42c180670ec2 0x5c012885b005a) (w 0x214a033c05b0032 0x8bc1df878108fa 0x160c02d80d50152 0x1b60338019002e)) (q (w 0x12144298a4f0069 0x160c2cc805b08fa 0x11dc01e4079802e 0x1e43c0807310a6) (w 0x19c0368761053e 0x4419f802510b6 0x6400b859900b6 0x65c01e878080cf))) (q (q (w 0x1c4c44e86bb1112 0x444a484530e12 0x20bc01687fd0b32 0xf600c805b00ce) (w 0x2a44bc80b10d89 0x16c00c803d0ec2 0x1bd45fd406d802e 0x272c35d8269136a)) (q (w 0xaf444487230e42 0x2a4066806d0f02 0x88c00b803d0ec2 0x16c01687fd0022) (w 0xa7c510403d8032 0x2fb42858a8b11ea 0x272c445826902ea 0xaf454287230e36)))) (q (q (q (w 0x1b6111858300b6 0x1ce00b811d00f5 0x12d2004c7270011 0x1444004849303ee) (w 0x1b43c0826100e6 0x173452480350ae6 0xf44298a4f151a 0x6401687fd00ce)) (q (w 0x160c2cc805b0022 0x2a41df4009802e 0xa7c22985be802f 0xb60d080228033) (w 0x272c09380db036d 0xd61f98c370e06 0x7c12d82df0699 0x1d404c86270086))) (q (q (w 0x144c14b80351192 0x222c4d183f307e2 0x2bc4380867d0df2 0x1c0c2f488011396) (w 0xd613d8223186e 0x7c0a581690601 0x16c200fc87d1662 0x112c2948a1110ca)) (q (w 0x108c48083a90d0e 0x18a400f85d70be2 0x232403a820b0c4a 0x1be4445887d0c3e) (w 0x272c57886f7110a 0x30dc38185e91002 0x1a1a00fc27b0446 0x4a41118625022e))))))) (q (q (q (q (q (q (w 0x14b42288b86807b 0x19e13d81cc80b7 0x602036c32100fd 0x864011407389da) (w 0x1ee10a802280f3 0x8a03ec21d0045 0x1434011407f8a02 0x22e28380228107)) (q (w 0x8a027c04f0045 0x154011405380a6 0x2360b1802280ab 0x8a048c1610045) (w 0x140d640238346 0x25e28c8332812b 0x13da04cc27909a9 0x8a04dc5950122))) (q (q (w 0xed404d409d80aa 0x84c29685168137 0x176c356862b08b6 0x704042409f8c52) (w 0x149c2c384bf00fe 0x21654585b910c2 0xbc3b384651489 0x442e680850526)) (q (w 0x2a2c03f8860805f 0x1d9c18b829f09ee 0xfa42bc8017084e 0x50401785730ad6) (w 0x258c2bb826f00c2 0x31c4e585e91116 0x88c391871b0e3a 0x3bc54282bd090a)))) (q (q (q (w 0x20d440187870022 0xbe2e6800d109e 0xa030c27b0021 0xa7c08d88170112) (w 0xe4e787830b3a 0x2c00181eb1051 0x28601780610022 0x45a051c587002d)) (q (w 0xfa418986ef0982 0x3e400386250732 0x1fa052c293052e 0x12fc26b82290072) (w 0x4842198ae50b0e 0x260c296854d0efe 0x2942dc86bd1516 0x1dc29d80690f02))) (q (q (w 0xbc42f4888b0762 0x1be437b8067012a 0x79c23280a90e06 0x1de43bb87470b3a) (w 0x126400289cf0f06 0x19c05240698446 0x85c29d85430dee 0x11940548bc50b3a)) (q (w 0x1dec3ad82bd03ce 0x1a4425882901a6 0x18400882230142 0x292033c02f0016) (w 0x2a42328885112e 0x28c4d0407783ce 0x1ffc00680770b72 0x222c50a86f70a46))))) (q (q (q (q (w 0x443f9859b0df2 0x16ec224823280ef 0x1dc3a880dd0b72 0xafc15c85411116) (w 0x166c55e831b0df2 0x23c3b88011090a 0x2c01780670fee 0xbe51a80468017)) (q (w 0x15ea023ca150c49 0x10404f40678122 0xe1412d829f0083 0x8cc47485b90b6e) (w 0xde44b88a1504fe 0x2c9c1cd8a150c4a 0x19f435d82b115f2 0x222c442889d0762))) (q (q (w 0x1be437b87010dfe 0x12144d1859b000a 0x27e0338ba680ef 0x9ec24280770fe6) (w 0x40c3b8407784fe 0x23f203bc27b00ee 0x18441bc80010086 0x65c222848c8003)) (q (w 0xc03480ed08ee 0xec44d187830ee2 0x166c38086bb0dee 0x121400080468007) (w 0xe14020825a8087 0x8cc31985b70c12 0x189c312837912e2 0x2c9c1cd8043142a)))) (q (q (q (w 0xc242881315f2 0x19f435d82b10206 0x222c442889d0762 0x1c0437f89cb0c3e) (w 0x166c38186f90dee 0xe03b80051346 0x1ddc4e781030fe5 0x1ff2001c0770006)) (q (w 0xc3c088070206 0xc7451d859a8007 0x14ec50584850eee 0x14a403940038006) (w 0x10e13d828a8083 0x11e06088130ff1 0x9fc2ce80410df1 0x1ce4c580cc80d3))) (q (q (w 0x1ca023c0470ef9 0x1e409f4073816e 0x244016c023005a 0x15403940778116) (w 0x216400288391056 0xbdc51c40738012 0x9ec1d38073063a 0x166c37b87f901da)) (q (w 0x1ce008800910b2 0x2e43be84851485 0x166c37b889d00e6 0x1fe2039c00910b2) (w 0x1cc13f81030f36 0x21642cd87030022 0x121404f40738012 0x2442c80b90efa)))))) (q (q (q (q (q (w 0x252a050c07310a6 0x5040b381871316 0x9fc38181290c3e 0x166c00288390022) (w 0x216403988530142 0x3204242857b0012 0x1cc429859b0dee 0xa039c00910b2)) (q (w 0x221443a8839004a 0x1bdc24280fb0022 0x214400488590b36 0x6a2039cc8100e6) (w 0x1cc3fc8061139e 0x203a030c00910b2 0x7bc4784073856e 0x7a050c209150e))) (q (q (w 0xa5c112401f806a 0x24403f837c8147 0x1860308844814f 0x6e03e80530035) (w 0x14e23c83eb0c15 0x60a055c29709a5 0x1c0c2f4822300ea 0x200203ac27d0b3a)) (q (w 0xa5c2dd40ad8446 0x2c614f8282815f 0x23a2059c0bb0e8d 0xde23e80371766) (w 0xc1a05ec0a90ebd 0x28541c940218042 0x1ad4359888b113a 0x198c03c822c817f)))) (q (q (q (w 0x2405a40c1801a 0x30e00682c4816b 0x197a062c00d06d1 0x3433140cb801a) (w 0x356006822c819f 0xa3206cc00d02f1 0x3400b40db801a 0x5e0818802801b)) (q (w 0x1e406580c305b1 0x173c03cc0c500f6 0x2d3c55b805a80f7 0x152404d405b88e6) (w 0x1654048811509e6 0x18b204dc4bf00fe 0x30e23b844508a2 0x454163823702c9))) (q (q (w 0x24404584bf0512 0x159c20d40c58b2a 0x8e03e80228197 0x12fc048807f09e5) (w 0x38613c89ce80fb 0x396017804d044d 0x114c4a4888d16f1 0x50403f802281cf)) (q (w 0x1bd413788610e8a 0x2aa405f89cb0a52 0x21cc15e84510e46 0x208c16887871332) (w 0x784433818510d2 0x88c23b883507a2 0x3092011c0b5109e 0x13c3a288731172))))) (q (q (q (q (w 0x213c23b88350046 0x1e43c38017016a 0x11dc2e780e70ece 0x20d424c80b5109e) (w 0x8e4c08b78802f 0x1641e180710e89 0x1aec07584a704ce 0x6438a87130bf6)) (q (w 0x1d9c0188453020e 0x28d404380a90192 0x14a423c80cd005e 0x9416888610f0e) (w 0x2182017c0b5109e 0x1d14294801b0106 0x48438986510032 0x306414789170d6a))) (q (q (w 0x213c1f580931336 0xbc421844d016a 0x126403d401980aa 0x6e00b80190ece) (w 0x3fc02980d90e89 0x213c42184990b9e 0x643b3801b0f0e 0x1540178843089a)) (q (w 0x17aa00bc0b5002e 0x188a00cca151152 0xc642a8879302fa 0x114400c8bcb0a82) (w 0x11dc1b98023030a 0x208c4018acd07a2 0x2d4427883510d2 0x1acc44e80368037)))) (q (q (q (w 0x1d1449586f50a86 0x33c06c8787040a 0x1d9c228801b0172 0x39c01181850032) (w 0x21a441185cf08ee 0xf4424c80b5109e 0x210a00cc017106a 0x2d4427802f00ca)) (q (w 0x2a402c80808037 0x17bc421876700d6 0x1afc220844d08a6 0xf5c23c89af134a) (w 0x1d1400a82110212 0x6c01d8051009a 0x213c00c82d10f0e 0x1d9a00ac017016a))) (q (q (w 0x173c23b80e700f2 0x5e05a884f0932 0x14d200cc5b50185 0x2d400dc84f01c2) (w 0x2a433089988047 0x1d9c3c381b501b6 0xa7c00b82d905ba 0x5414983d10b9e)) (q (w 0x94c42182630932 0x5e05a884f106a 0x1d9c2e780c105b1 0x1acc0cb84a901d2) (w 0xf440f0886700ce 0x11dc24c88350526 0x5400b8803109e 0x8e0118017816a)))))))) (q (q (q (q (q (w 0xad42a880191321 0x1e1c16c80450212 0x1d9c06c8c650e8a 0xa7c14b829d0b9e) (w 0x5414988691046 0x213c23b8499106a 0x8c4018017016a 0x2d423b884e802f)) (q (w 0x151c06080fe8033 0x3e2011c05505b2 0x129c42184410152 0x75439086bb0bda) (w 0x3541eb81090b8e 0x36416c8745056a 0x8c0708803160a 0x5c14984990b9e))) (q (q (w 0x1e1c00c80b5109e 0x5414f876705a2 0x5e1ca80cc802b 0x12cc18189310109) (w 0x1c6c22085e91116 0x2a144ff80c70e46 0x88c05a884f090a 0x2c3c3801510b2)) (q (w 0xb4442c829f106a 0x6605a8803002a 0x37c43081731509 0x213c16887870032) (w 0x216414f8803016a 0x12c4274019802a 0x644218093016a 0x2c25b40198ece)))) (q (q (q (w 0x3342b580550396 0x119416880a9001a 0xb4407f400b90b2 0x5405a80190016) (w 0x22404c400b8206 0x2d400d800a802b 0x1052005c7551006 0x240054019801e)) (q (w 0x111462586328013 0x2844294862708a2 0x2e37c888b052e 0x170a00dc05b1485) (w 0x1f2011c54108f6 0x215c17d402f8b2a 0x14a401040318412 0x189c11f80270416))) (q (q (w 0x11dc22686670cda 0x12ac5a88b4f08e6 0xf4400482ef083e 0x28c0f180ae8043) (w 0x1be444587030bd2 0xde2228274804f 0x232405180350079 0x17a405686f917d2)) (q (w 0x168438189cb086e 0x12b201ac00904fe 0x14b404c83f312e2 0x221413f86051306) (w 0x7a01dc2230012 0x268c004829f048e 0x7c1b8803a803f 0x1be44d183b1006a))))) (q (q (q (w 0x1c0c2f489cb0dee 0x7e004827f0b42 0xc45d081af1579 0x1c0c30f803904b6) (w 0x1c0433e86f7113a 0x168437c888b142a 0x22018c00904fe 0x2f2c5e2403580e6)) (q (w 0xe34036827b05ee 0x1bdc4428ac1063a 0x2201cc0090b36 0x29c3fa403b874a) (w 0x35c009403d9076 0x13c446080cb001e 0x14a4304400f88ca 0x28400540138012))) (w 0xac4381861f0f2a 0x1be44458a150dfe 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,540425229171115895995281000624114522038313),(1,900806795013578805),(2,8120885333),(3,66498779337645890406162580),(4,983093),(5,933438829882075703287895990313),(6,134155519828125),(7,8301994210401518330004),(8,52),(9,55529095733277),(10,6287809440369651736244738668601365),(11,14295302278),(12,9003002017000097153172),(13,123325377183825219241648194),(15,2150187986772521065076918277546025),(16,2329656649751455413692974560314135441311545639411550355488),(17,25636380751),(18,15369674953),(19,13909804406053731237941),(20,846844682090599971607034609671),(21,463926292795326495),(22,8560316162184864768040),(23,1071983720276615208),(24,17614035721781644942685636323487064094),(25,123709822853201),(26,170428262178869),(27,1585320401255981129),(28,262474421378417962865698185260),(29,30790016999469),(30,69823288393999795127500840),(31,61151141169385846626064633675685109777),(32,15385543879723491696681),(33,963836846482595893),(35,93700016129839572343062581),(36,959354136636407824),(42,13490004008),(43,12214255646),(46,959366782899519542),(47,93095184276138634158465077),(48,15034138720),(49,117660025798686),(52,959333247861825577),(55,479137679348293209572137717527011362529324),(58,2454434025279486026118708108435462),(59,69823878703366585937469480),(60,140748159950888),(61,1117015863561789480),(63,128108608659496),(69,128108608430120),(70,127004801294376),(71,963886880704634934),(72,127005875298344),(74,36574064804468142322942007),(75,945819136563371271795386040364),(77,8523427204029648134184),(78,1044945626281066536),(79,8523219987312384073768),(81,1387141124581662740),(82,309063388246258329659275896971247495434578431394037804),(85,4464548961734770491445),(86,11363446581224343445545),(87,208913383776309),(88,544988884984307741),(89,118207969214492),(94,1026937823028871196),(98,1040457421494345768),(104,7895855035226115022879),(105,1013427578130604118),(108,140749770563729),(110,819740898182479925),(114,1646775),(121,544982287847432221),(126,36573917189982056488566815),(129,183),(137,1396163167243395122),(191,436900844458450961),(206,1499222),(236,1022608598670157465004244664375),(243,123709353918621),(245,68009973104769277576519709),(267,8301998670015780954172),(279,159),(288,544988884917198879),(323,15975159623998677336090),(325,14362001462),(338,544988884917198877),(344,3481969),(369,61151141169391593562277881641292865553),(383,66526963736607),(403,64685353471478738324987954),(406,11437445227251558162473),(412,13909322468668545187893),(450,1711561378957606989),(458,14295408774),(473,136354475786428),(539,1396146124611772457),(542,544966344928829471),(549,224307217989731),(658,215),(675,14295474312),(677,210013231177775),(752,2150158270771006118228082599100432),(756,3547445),(769,3318049),(772,544994932298260509),(777,1035944470648766551),(783,3547433),(787,1819512527466643500),(788,1842030525603495980),(830,3514697),(834,14610298737421724516418),(861,3514721),(953,66526627930141),(1027,544983387359059999),(1031,1396182409099534389),(1033,1396182408629755935),(1084,62644818754065449564296782821318008902),(1090,3383639),(1092,210013230915615),(1093,3416445),(1102,3383679),(1114,210013633912919),(1148,1013430876330254481),(1169,53329870970909),(1182,14227767326),(1188,208913719271453),(1196,544992186069606473),(1205,544988887534608416),(1209,544988887534264349),(1218,846779399838072838405339791364),(1233,67),(1253,3547447),(1285,8121016414),(1288,25502195804),(1290,25501802541),(1326,544992185599729695),(1349,25502195772),(1383,117658348167263),(1400,11437233557518980292615),(1405,24696938576),(1420,25502244956),(1427,25636462686),(1468,1585320401457348681),(1512,16040706225),(1522,206716306645045),(1524,11363739315200122396692),(1543,1878054926186635317),(1567,66527701991480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3e3bf800f0ebd 0x11600480bb008d 0x15ac0668055000d 0xa4c069800d0152) (w 0x2844545875b0882 0x1be444580090026 0x2402180610b3a 0xa1c04b4007908e)) (q (w 0x38c29682bd0892 0x2fa4304877f0b76 0x17a44d18013053e 0x285437b889d0e06) (w 0x242ce86f91116 0x149400340438446 0x1c0c4e58044800f 0x7ac3ad40458b36))) (q (q (w 0x942c3800d1052 0x1494003800901a6 0x1c0228060800f 0x40c02b40078012) (w 0xe54046802c808b 0xc02a808b019a 0xb6004804501f6 0x4c02a85470e8d)) (q (w 0x1c117877f0006 0x9ec21e800904f6 0x4e0048007005a 0x2e4001805500ed) (w 0x201c49e402d8012 0x4c016808f008f 0x240038005083a 0x2411780028027)))) (q (q (q (w 0xb60038013004a 0xeec04d8bd10139 0x23c01e8091005e 0xbe004807f0982) (w 0x272c04a81d9101d 0x9ec2cf87030dee 0x1fc016883f005e 0x1420e89a30026)) (q (w 0x1e02009c009000e 0x40c3fe822f100e 0x1e00480070026 0x22144e580291309) (w 0x92c124801d0dee 0x1c0c2f4827b0446 0xeca009c00917ca 0x171c00982b50526))) (q (q (w 0x11dc24c8599054a 0x245f286f7113a 0x5e05b80168027 0x138400383fb0025) (w 0x1d4403c8002803b 0x16642e7809f0012 0x1c23b80090932 0x1dca014c01d09c2)) (q (w 0x1c004802908a6 0x1243b8402989c2 0x151c3a8892302fe 0xcfc012805500ee) (w 0x138400384770052 0x2cc3ad401d803a 0x1e4292877a8053 0x22742e788890052))))) (q (q (q (q (w 0x242cc8be50dee 0x7427080070932 0x9ec27080070162 0x36406840298012) (w 0x248c3ad85cf12d6 0x20a405c877b159e 0x1c24c85990fee 0x74014800909c2)) (q (w 0x1dc3fb402d8a4a 0xb4012852500aa 0x4a00ec01d0052 0x13840038029800a) (w 0x1e43bd402d8012 0x22242e7802d064e 0x2274111827b0b32 0x1c24c8be50dee))) (q (q (w 0x1494004801d09c2 0xbe0628076805b 0x1fd401ec0b90005 0x14016801d0012) (w 0x15401740498012 0xbc0478008805f 0xa2c016801d0092 0x25ca00ec525005a)) (q (w 0xb6004806108f2 0x1fca017c03b0071 0x11dc00987fd12b2 0x1dda01dc01d0012) (w 0x9ec4038783005e 0x112017c9a30012 0x8bc01787f314ba 0x241fd803b000e)))) (q (q (q (w 0x1dc44918750805f 0x10c3a340138026 0xee004827b100e 0x11402e80dd0055) (w 0x151c00980070076 0x9419f83fb002e 0x1e081802f00aa 0x167438189cb0225)) (q (w 0x88c004827b000e 0x22003c0070516 0x1402340138052 0x5e0038009011e) (w 0x1c004801d0c25 0x121405c8778803b 0x7400b80071416 0x1dea00bc009000a))) (q (q (w 0x34c03080fd00f6 0x166413d80f30eb6 0x5c42588371346 0x18a00ec009000e) (w 0x34c004806105fe 0x20dc004801d0fee 0x1e2928017000e 0x8200bc2410011)) (q (w 0x18a4301801b021a 0x1c13f89a30c4e 0x227438185e90012 0x1c0435d867d0dee) (w 0x7637c888b1292 0x14940128069108d 0x72014c009000e 0x8c1e88847007e)))))) (q (q (q (q (q (w 0xd401488290016 0x187c4e589a3086e 0x1c0433e86f7113a 0x17a405686ff0562) (w 0x1c13f859d0e06 0x149400b884b0012 0xcb4052400b8026 0xa7c3ad81e708ca)) (q (w 0x272c37b8437042e 0x2c03080ad0446 0x1c0c2f4805f1096 0x24003827f0b3a) (w 0x5e29280291052 0x3e01280bd001d 0x1d5c41685870019 0x5403a400d801e))) (q (q (w 0x2bc42f489a317d2 0x1c111800904fe 0x7a007c7031396 0x268c007800d0072) (w 0x204c2f480ad07f6 0x1be402087031396 0x184003800904fe 0x1104019400d8a4a)) (q (w 0x3458c8b2715f6 0x1bdc44e86f91116 0x9fc2ce86ff0562 0x2c0308009000e) (w 0x1a12005c0170a4a 0x21e418e83190002 0xdc5bc844108a2 0x1fec02e858707a2)))) (q (q (q (w 0x2214381861f1346 0x167438086bb0dee 0x243ff800704fe 0x1d44054806108f2) (w 0x2c29287f7005a 0x6004800700d2 0x8c1c285e10041 0x25242a58477116a)) (q (w 0x19f437b889d1346 0x222c38185e9142a 0x1c0435d80370df2 0x24003827f0b3a) (w 0x1fec02e858705c6 0x1c0433e87030c3e 0x16642ce86ff0562 0x1fdc3ff800704fe))) (q (q (w 0x4292800900c2 0x2400380690016 0x1fdc00180088003 0x23e400c40038a4a) (w 0x9c0438441061e 0x1c13f80a3015e 0x222c38185e90012 0x3ec01885870df2)) (q (w 0x161c17187310006 0x1043fd805d004a 0x2c3ff87f70002 0x187c37c89a307f6) (w 0xac4380867d0e06 0x14942cc859d0dfe 0x6004800704fe 0x112c296806f181d))))) (q (q (w 0x189c3148c3f0036 0x2b422680ab0672 0x268c4258837086e 0x1c0c2f489cb0df2) (w 0x1c0435d86f7113a 0x23c003827f0b3a 0x24292800100c2 0x404780610026)) (q (w 0x406980090a4a 0x24f2001c0090a4a 0x272c0018813000a 0x1c13f859d0e06) (w 0x40048525011e 0xf2001c19d0003 0x24001800101ca 0x22)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h44 h52 h56 h58 h59 h62 h63 h64 h66 h75 h76 h80 h92 h96 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R (R Z2138 u44 44) u58 58),Z3470⟩,⟨(R u75 (R u65 Z443 65) 75),(R (R Z1420 u12 12) u32 32),(R u63 Z2398 63),Z3661⟩,⟨(R Z749 u11 11),Z1732,Z2677,Z3863⟩,⟨Z1010,(R u37 Z1906 37),(R u121 Z2974 121),Z3974⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1235,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3517⟩,⟨Z491,(R u62 Z1520 62),(R (R Z2456 u44 44) u64 64),Z3721⟩,⟨Z883,Z1782,(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R Z1039 u92 92),Z1958,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3996⟩⟩,⟨⟨⟨Z154,Z4119,Z154,Z154⟩,Z1296,Z2329,Z3572⟩,⟨(R u76 (R u75 Z548 75) 76),(R Z1574 u32 32),Z2541,Z3765⟩,⟨Z936,Z1819,(R u63 (R u56 Z2814 56) 63),Z3911⟩,⟨(R u85 Z1073 85),(R u101 Z1999 101),(R u63 Z3231 63),Z4020⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,(R Z1340 u92 92),Z2362,Z3613⟩,⟨Z677,(R u37 (R u1 Z1666 1) 37),Z2594,Z3823⟩,⟨Z971,(R Z1869 u108 108),(R u57 Z2928 57),Z3954⟩,⟨(R u85 Z1111 85),Z2048,Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1189 56),(R (R Z2143 u44 44) u58 58),Z3493⟩,⟨Z465,(R u85 Z1475 85),Z2404,Z3670⟩,⟨Z786,Z1749,Z2687,Z3873⟩,⟨(R Z1014 u52 52),(R u37 Z1911 37),(R u121 Z2981 121),Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),(R u75 Z2214 75),Z3525⟩,⟨(R u76 Z498 76),Z1532,(R (R Z2460 u44 44) u64 64),Z3737⟩,⟨Z898,Z1791,(R u62 (R u56 Z2764 56) 62),Z3898⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R Z3100 u92 92),Z4000⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4126,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1310 u58 58),(R u62 Z2339 62),Z3578⟩,⟨(R u75 Z564 75),(R u96 Z1585 96),(R (R Z2562 u52 52) u58 58),Z3775⟩,⟨Z944,(R (R Z1839 u44 44) u52 52),Z2851,Z3941⟩,⟨(R u21 Z1080 21),(R u56 Z2019 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4024⟩⟩,⟨⟨⟨Z370,Z4156,Z370,Z370⟩,(R (R Z1364 u11 11) u59 59),Z2373,Z3637⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3829⟩,⟨Z983,(R u37 Z1885 37),(R u121 Z2932 121),Z3961⟩,⟨(R u21 Z1131 21),Z2064,Z3339,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1201 56),(R Z2164 u108 108),Z3501⟩,⟨Z477,Z1496,Z2415,Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1760 u66 66),(R Z2696 u120 120),Z3877⟩,⟨Z1021,(R u101 Z1934 101),(R u121 Z3029 121),Z3985⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4108,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u121 Z1265 121),(R u37 Z2281 37),Z3560⟩,⟨(R u76 (R u75 Z539 75) 76),Z1543,(R (R Z2483 u80 80) u108 108),Z3756⟩,⟨Z908,Z1799,(R u56 Z2769 56),Z3902⟩,⟨(R u85 Z1060 85),Z1983,(R (R Z3104 u92 92) u108 108),Z4004⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4133,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1314 u58 58),(R u62 Z2343 62),Z3587⟩,⟨(R Z639 u5 5),(R u96 Z1636 96),Z2577,Z3782⟩,⟨Z955,(R (R Z1844 u44 44) u52 52),(R u56 Z2869 56),Z3945⟩,⟨(R u85 Z1103 85),(R u56 Z2028 56),Z3317,Z4028⟩⟩,⟨⟨(R Z401 u80 80),(R u75 Z1384 75),Z2383,Z3649⟩,⟨(R Z718 u80 80),Z1712,Z2641,Z3835⟩,⟨Z990,(R u101 Z1891 101),(R u121 Z2936 121),Z3965⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),Z3412,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1219 96),Z2168,Z3509⟩,⟨(R Z481 u12 12),(R u62 Z1510 62),Z2435,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z1031,(R u101 Z1938 101),Z3052,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,(R u101 Z2304 101),Z3566⟩,⟨(R u76 (R u75 Z544 75) 76),(R u63 Z1569 63),Z2488,Z3761⟩,⟨Z927,Z1813,Z2806,Z3907⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4011⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,(R Z1335 u92 92),(R u62 Z2349 62),Z3601⟩,⟨(R Z666 u69 69),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2590,Z3787⟩,⟨Z967,Z1863,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3950⟩,⟨(R u85 Z1107 85),Z2033,Z3322,Z4036⟩⟩,⟨⟨(R u1 Z411 1),Z1396,Z2389,Z3654⟩,⟨(R Z723 u80 80),Z1726,Z2645,Z3859⟩,⟨Z995,(R u101 Z1898 101),(R u121 Z2942 121),Z3970⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3447,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1180,(R (R Z2140 u44 44) u58 58),Z3473⟩,⟨(R u75 (R u65 Z446 65) 75),(R u21 Z1449 21),(R u63 Z2399 63),Z3663⟩,⟨(R Z750 u11 11),Z1734,Z2681,Z3864⟩,⟨(R Z1011 u52 52),(R u37 Z1907 37),(R u121 Z2975 121),Z3975⟩⟩,⟨⟨⟨Z61,Z4097,Z61,Z61⟩,(R u57 Z1239 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3519⟩,⟨Z492,(R Z1521 u32 32),(R Z2457 u44 44),Z3722⟩,⟨Z894,Z1785,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨(R Z1040 u92 92),(R u37 Z1959 37),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨Z157,Z4121,Z157,Z157⟩,Z1299,Z2330,Z3574⟩,⟨(R u75 Z551 75),(R u96 Z1580 96),Z2547,Z3769⟩,⟨Z941,Z1822,(R u63 (R u56 Z2815 56) 63),Z3913⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4021⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,Z1341,Z2366,Z3620⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z2610,Z3826⟩,⟨Z972,(R Z1870 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3955⟩,⟨(R u85 Z1112 85),Z2052,Z3330,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1194,Z2150,Z3495⟩,⟨Z466,(R u85 Z1482 85),Z2409,Z3680⟩,⟨Z792,Z1750,Z2688,Z3874⟩,⟨(R Z1015 u52 52),(R u37 Z1913 37),(R u121 Z2982 121),Z3982⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4105,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u57 Z1251 57),(R Z2217 u108 108),Z3545⟩,⟨(R u76 Z501 76),(R u96 Z1537 96),(R (R Z2461 u44 44) u64 64),Z3742⟩,⟨Z899,Z1796,(R u56 Z2765 56),Z3899⟩,⟨(R u21 Z1052 21),(R u37 Z1970 37),(R (R Z3101 u92 92) u108 108),Z4001⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4127,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1311 u58 58),Z2340,Z3579⟩,⟨(R u76 (R u75 Z593 75) 76),(R u96 Z1587 96),(R (R Z2563 u52 52) u58 58),Z3776⟩,⟨Z945,(R Z1841 u52 52),(R (R Z2856 u120 120) u127 127),Z3942⟩,⟨(R u21 Z1081 21),Z2022,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4025⟩⟩,⟨⟨⟨Z379,Z4157,Z379,Z379⟩,(R (R Z1365 u11 11) u59 59),(R Z2379 u126 126),Z3641⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u52 52) u59 59),Z3830⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121),Z3962⟩,⟨(R u21 Z1133 21),(R u57 Z2067 57),Z3341,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1203 u32 32),(R Z2165 u108 108),Z3505⟩,⟨Z478,Z1500,Z2417,Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1761 u66 66),(R Z2698 u120 120),Z3878⟩,⟨Z1022,(R u101 Z1935 101),(R u121 Z3039 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4109,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3561⟩,⟨(R u76 (R u75 Z541 75) 76),(R Z1551 u126 126),(R (R Z2484 u80 80) u108 108),Z3758⟩,⟨Z920,Z1801,(R u62 Z2770 62),Z3904⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R (R Z3155 u126 126) u127 127),Z4006⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,Z1320,(R u62 Z2345 62),Z3591⟩,⟨Z645,(R u96 Z1641 96),Z2583,Z3783⟩,⟨Z956,Z1850,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3947⟩,⟨(R u85 Z1104 85),Z2029,Z3318,Z4029⟩⟩,⟨⟨(R Z403 u80 80),(R u75 Z1386 75),(R u63 Z2385 63),Z3651⟩,⟨(R Z719 u80 80),Z1723,Z2642,Z3840⟩,⟨Z991,(R u101 Z1892 101),(R u121 Z2937 121),Z3967⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),Z3415,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1222 96),(R Z2169 u108 108),Z3510⟩,⟨(R u76 Z486 76),Z1517,Z2437,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),Z1771,(R u37 (R u21 Z2716 21) 37),Z3882⟩,⟨Z1034,(R u101 Z1939 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,Z1288,(R u101 Z2310 101),Z3568⟩,⟨(R u76 (R u75 Z545 75) 76),(R u63 Z1571 63),(R u57 Z2490 57),Z3762⟩,⟨(R Z930 u66 66),Z1814,(R u63 (R u56 Z2811 56) 63),Z3908⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4012⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,(R Z1336 u92 92),Z2351,Z3604⟩,⟨(R Z670 u69 69),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2591,Z3789⟩,⟨Z968,(R Z1865 u108 108),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3951⟩,⟨(R u85 Z1108 85),Z2042,Z3323,Z4037⟩⟩,⟨⟨(R u1 Z414 1),Z1398,(R u63 Z2390 63),Z3656⟩,⟨Z724,Z1727,Z2646,Z3860⟩,⟨Z1000,(R u101 Z1901 101),(R u121 Z2943 121),Z3971⟩,⟨(R u85 Z1167 85),Z2117,Z3458,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4079,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R (R Z2141 u44 44) u58 58),Z3488⟩,⟨(R u75 (R u65 Z447 65) 75),(R u21 Z1452 21),(R u63 Z2401 63),Z3665⟩,⟨(R Z774 u80 80),Z1735,Z2682,Z3866⟩,⟨(R Z1012 u52 52),(R u37 Z1908 37),(R u121 Z2976 121),Z3976⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,(R u57 Z1242 57),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3521⟩,⟨Z495,(R u96 Z1527 96),(R (R Z2458 u44 44) u64 64),Z3724⟩,⟨Z896,Z1787,(R u101 (R u85 Z2746 85) 101),Z3896⟩,⟨(R Z1041 u92 92),(R u37 Z1960 37),Z3083,Z3998⟩⟩,⟨⟨⟨Z160,Z4124,Z160,Z160⟩,Z1300,(R u62 Z2332 62),Z3575⟩,⟨(R u75 Z556 75),(R u96 Z1582 96),Z2551,Z3773⟩,⟨Z942,Z1825,(R u63 Z2823 63),Z3915⟩,⟨(R u21 Z1077 21),Z2016,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4022⟩⟩,⟨⟨⟨Z336,Z4149,Z336,Z336⟩,Z1346,Z2368,Z3632⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3827⟩,⟨Z980,(R u37 Z1875 37),(R u121 Z2930 121),Z3956⟩,⟨Z1129,Z2055,Z3331,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1195 56),Z2152,Z3496⟩,⟨Z469,(R u85 Z1487 85),Z2412,Z3690⟩,⟨(R (R Z798 u12 12) u32 32),Z1752,Z2689,Z3875⟩,⟨Z1016,(R u101 Z1932 101),(R u121 Z3027 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1254 57),Z2276,Z3546⟩,⟨Z504,(R u96 Z1538 96),Z2464,Z3749⟩,⟨Z901,Z1797,(R u62 (R u56 Z2767 56) 62),Z3900⟩,⟨(R u21 Z1057 21),(R u37 Z1972 37),(R (R Z3102 u92 92) u108 108),Z4002⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4128,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1312 u58 58),(R u62 Z2341 62),Z3583⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R Z1605 u127 127),(R (R Z2565 u52 52) u58 58),Z3778⟩,⟨Z946,(R (R Z1842 u44 44) u52 52),(R u56 Z2862 56),Z3943⟩,⟨(R u21 Z1083 21),(R u56 Z2023 56),(R u96 Z3309 96),Z4026⟩⟩,⟨⟨Z398,(R (R Z1366 u11 11) u59 59),(R Z2380 u126 126),Z3642⟩,⟨Z715,(R u101 (R u65 Z1703 65) 101),Z2630,Z3832⟩,⟨Z988,(R u101 Z1889 101),(R u121 Z2934 121),Z3963⟩,⟨(R u21 Z1140 21),(R u57 Z2070 57),Z3351,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4087,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u96 Z1213 96),(R Z2166 u108 108),Z3506⟩,⟨Z479,Z1506,(R Z2432 u127 127),Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1763 u66 66),(R Z2699 u120 120),Z3879⟩,⟨Z1027,(R u101 Z1936 101),(R u121 Z3040 121),Z3990⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4111,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3563⟩,⟨(R u76 (R u75 Z542 75) 76),Z1553,(R (R Z2486 u80 80) u108 108),Z3759⟩,⟨Z922,Z1808,(R u62 Z2771 62),Z3905⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u62 Z3178 62),Z4007⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4135,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1332,(R u62 Z2346 62),Z3596⟩,⟨Z647,(R u96 Z1647 96),Z2588,Z3784⟩,⟨Z959,Z1857,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3948⟩,⟨(R u85 Z1105 85),(R u56 Z2030 56),Z3319,Z4031⟩⟩,⟨⟨(R Z404 u80 80),(R u75 Z1387 75),Z2387,Z3652⟩,⟨(R Z720 u80 80),Z1724,Z2643,Z3854⟩,⟨Z992,(R u101 Z1894 101),(R u121 Z2938 121),Z3968⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),Z3417,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1225 96),Z2170,Z3512⟩,⟨(R u76 Z488 76),(R u62 Z1518 62),Z2439,Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),Z1773,(R u37 (R u21 Z2719 21) 37),Z3883⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z148,Z4117,Z148,Z148⟩,Z1293,(R u101 Z2311 101),Z3569⟩,⟨(R u76 (R u75 Z546 75) 76),(R u63 Z1572 63),Z2511,Z3763⟩,⟨(R Z932 u66 66),Z1817,(R u56 Z2812 56),Z3909⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4017⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4142,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1337 u92 92),Z2356,Z3608⟩,⟨Z671,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2592,Z3791⟩,⟨Z969,(R Z1866 u108 108),(R u57 Z2926 57),Z3952⟩,⟨(R u85 Z1109 85),Z2044,Z3325,Z4038⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1403,(R u63 Z2392 63),Z3658⟩,⟨Z727,Z1728,Z2675,Z3861⟩,⟨Z1001,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3972⟩,⟨(R u85 Z1168 85),Z2124,Z3467,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1188,(R Z2142 u58 58),Z3491⟩,⟨Z459,(R Z1470 u61 61),(R u63 Z2402 63),Z3668⟩,⟨Z781,Z1737,Z2683,Z3868⟩,⟨(R Z1013 u52 52),(R u37 Z1910 37),(R u121 Z2980 121),Z3978⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R (R Z2196 u11 11) u59 59),Z3524⟩,⟨(R u76 Z497 76),(R u96 Z1529 96),(R Z2459 u64 64),Z3735⟩,⟨Z897,Z1788,Z2753,Z3897⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R Z3099 u108 108),Z3999⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4125,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1305,(R u62 Z2335 62),Z3577⟩,⟨(R u75 Z557 75),(R u96 Z1584 96),Z2560,Z3774⟩,⟨Z943,Z1831,(R u63 Z2824 63),Z3940⟩,⟨(R u21 Z1078 21),(R u56 Z2017 56),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4023⟩⟩,⟨⟨⟨Z353,Z4151,Z353,Z353⟩,(R Z1363 u59 59),Z2370,Z3635⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3828⟩,⟨Z982,(R u37 Z1879 37),(R u121 Z2931 121),Z3958⟩,⟨(R u21 Z1130 21),(R Z2060 u120 120),Z3333,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u56 Z1198 56),Z2161,Z3500⟩,⟨Z476,(R u85 Z1488 85),Z2413,Z3707⟩,⟨Z830,Z1755,Z2693,Z3876⟩,⟨Z1018,(R u101 Z1933 101),(R u121 Z3028 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1256,(R u37 Z2278 37),Z3559⟩,⟨(R Z510 u66 66),(R u96 Z1540 96),Z2475,Z3752⟩,⟨Z906,Z1798,(R u62 (R u56 Z2768 56) 62),Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R (R Z3103 u92 92) u108 108),Z4003⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4130,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1313 u58 58),Z2342,Z3586⟩,⟨Z618,(R u96 Z1634 96),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨Z954,(R (R Z1843 u44 44) u52 52),(R u56 Z2863 56),Z3944⟩,⟨(R u21 Z1085 21),(R u56 Z2025 56),(R (R (R Z3311 u120 120) u126 126) u127 127),Z4027⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1367 u11 11) u59 59),Z2382,Z3645⟩,⟨Z716,(R u101 (R u65 Z1704 65) 101),Z2639,Z3833⟩,⟨Z989,(R u101 Z1890 101),(R u121 Z2935 121),Z3964⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),Z3399,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1216 96),(R Z2167 u108 108),Z3508⟩,⟨(R Z480 u12 12),(R u62 Z1507 62),(R Z2434 u127 127),Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2700,Z3880⟩,⟨Z1028,(R u101 Z1937 101),(R u121 Z3041 121),Z3991⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4114,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u121 Z1277 121),(R Z2299 u61 61),Z3564⟩,⟨(R u76 (R u75 Z543 75) 76),(R u63 Z1566 63),(R (R Z2487 u80 80) u108 108),Z3760⟩,⟨Z924,Z1811,(R (R Z2803 u120 120) u126 126),Z3906⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1333,(R u62 Z2348 62),Z3598⟩,⟨Z648,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2589,Z3786⟩,⟨Z962,Z1860,(R (R u56 Z2883 56) u64 64),Z3949⟩,⟨(R u85 Z1106 85),(R u56 Z2031 56),Z3321,Z4034⟩⟩,⟨⟨Z406,(R Z1389 u92 92),(R u63 Z2388 63),Z3653⟩,⟨(R Z721 u80 80),Z1725,Z2644,Z3858⟩,⟨Z994,(R u101 Z1896 101),(R u121 Z2940 121),Z3969⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z3420,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1231 u120 120),(R (R Z2191 u44 44) u59 59),Z3515⟩,⟨(R u76 Z489 76),(R u62 Z1519 62),Z2444,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),Z1774,(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨Z151,Z4118,Z151,Z151⟩,Z1294,Z2325,Z3570⟩,⟨(R u76 (R u75 Z547 75) 76),(R u63 Z1573 63),(R u121 Z2516 121),Z3764⟩,⟨(R Z934 u66 66),Z1818,(R u56 Z2813 56),Z3910⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4018⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4143,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1338 u92 92),Z2359,Z3610⟩,⟨Z675,Z1659,Z2593,Z3792⟩,⟨Z970,(R Z1868 u108 108),(R u57 Z2927 57),Z3953⟩,⟨(R u85 Z1110 85),Z2046,Z3327,Z4039⟩⟩,⟨⟨(R u65 Z441 65),Z1409,(R u63 Z2394 63),Z3660⟩,⟨(R Z747 u11 11),Z1729,Z2676,Z3862⟩,⟨Z1006,Z1905,(R u121 Z2945 121),Z3973⟩,⟨(R u85 Z1169 85),Z2135,Z3469,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

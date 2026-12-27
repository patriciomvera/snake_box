import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 5839151123) (lf 9445881521099734106334)) (node (lf 92919001391241) (lf 12550856883) (lf 191323345494100) (lf 3326241)) (node (lf 5838675987) (lf 12685058221) (lf 16040911047) (lf 1179664)) (node (lf 1315079681447600132) (lf 56630687899719) (lf 1007667) (lf 123157516910646))) (node (node (lf 10000343173) (lf 11879702695) (lf 990910679573217428) (lf 141304224751809)) (node (lf 1187857) (lf 1499191) (lf 16980353229) (lf 3260715)) (node (lf 119307280490633) (lf 11732696719620923899950) (lf 2040009) (lf 100065759117336)) (node (lf 56628540203047) (lf 40136872591368) (lf 17114800375) (lf 117661166649416))) (node (node (lf 13355786375) (lf 26941055115281) (lf 119311441764505) (lf 3219847)) (node (lf 12013707411) (lf 4501284810151336230938) (lf 53332622934096) (lf 3178821)) (node (lf 14832378005) (lf 35738221944865) (lf 16980484301) (lf 1736788)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 8523833403) (lf 131955757547606))) (node (node (lf 40134926016521) (lf 132504104607917) (lf 8265118743802991411352) (lf 3293461)) (node (lf 99516071190675) (lf 68723570810925) (lf 1859683) (lf 3309923)) (node (lf 1297089473536073744) (lf 46734143692805) (lf 131957436235950) (lf 131952670539816)) (node (lf 1433773) (lf 62128917192777) (lf 141304224653501) (lf 139654620758136)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 14295916691) (lf 9445881518900173848766)) (node (lf 7379454317793297612932) (lf 33538661834789) (lf 139103053766869) (lf 3260709)) (node (lf 5838921747) (lf 1564735) (lf 9076870067985174806694) (lf 109960827043856)) (node (lf 12148088997) (lf 6912794631) (lf 67076786634802) (lf 138550679928886))) (node (node (lf 11074183301) (lf 12819226791) (lf 1761367) (lf 141303956250849)) (node (lf 6493974569610265067656) (lf 104465887019174) (lf 8523620447) (lf 3178813)) (node (lf 118757994471572) (lf 106115691372719) (lf 16174882985) (lf 117657945423896)) (node (lf 10847144912192706764806) (lf 119310502125705) (lf 17114783975) (lf 136352864600136))) (node (node (lf 891803995215036551) (lf 62126769446953) (lf 119311441666201) (lf 3293443)) (node (lf 1220629) (lf 12819325083) (lf 141302345490649) (lf 3293509)) (node (lf 990895282853200020) (lf 35738289045536) (lf 1957999) (lf 1966192)) (node (lf 26391030841380) (lf 778311) (lf 16980598971) (lf 126458870415456))) (node (node (lf 79791760605864921497911300) (lf 132504104607889) (lf 14967087323) (lf 3227927)) (node (lf 117110136283283) (lf 106115557187765) (lf 1941669) (lf 3244397)) (node (lf 12953329809) (lf 13758963909) (lf 62129856946225) (lf 105565196386356)) (node (lf 1417261) (lf 123709085556937) (lf 1139548160517701820) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 1744981) (lf 141304359002337)) (node (lf 11611021453) (lf 32988906012692) (lf 139103322218709) (lf 3211559)) (node (lf 1252047979033018374) (lf 69823350956087) (lf 1892521) (lf 126453501706256)) (node (lf 12148056197) (lf 126458200129735) (lf 2023603) (lf 117660629778496))) (node (node (lf 73735) (lf 16040583343) (lf 999917878962176198) (lf 9482770506747171700960)) (node (lf 7674638256168252850312) (lf 135252682399910) (lf 140202833862871) (lf 3326269)) (node (lf 18924920850) (lf 140200551833775) (lf 68727060930605) (lf 136349643374616)) (node (lf 100616656707719) (lf 1794253) (lf 16577781943) (lf 123159530176596))) (node (node (lf 40133852209159) (lf 91882494649641645491191824) (lf 123709622493337) (lf 3178761)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 123709890961569) (lf 3195229)) (node (lf 1318945) (lf 141300197728433) (lf 8523751535) (lf 98967321215016)) (node (lf 11879653543) (lf 778255) (lf 68727732019293) (lf 139653010145376))) (node (node (lf 110510650499207) (lf 3691421747) (lf 14967070875) (lf 3244315)) (node (lf 99516071190661) (lf 139100906021045) (lf 1892455) (lf 3285391)) (node (lf 123705863905425) (lf 14295867589) (lf 508967238280806448) (lf 126455917625396)) (node (lf 4094009381) (lf 132505178579089) (lf 69827176546398) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 46734747664404) (lf 141304358904033)) (node (lf 13758734477) (lf 103366241173652) (lf 16980386013) (lf 3326247)) (node (lf 2214797321) (lf 11732417495893935570990) (lf 15503794345) (lf 139647641436176)) (node (lf 56628003282983) (lf 40136939708425) (lf 1859795) (lf 136352327729216))) (node (node (lf 581639) (lf 26941189333009) (lf 1108007568553951430) (lf 9482761497348356702400)) (node (lf 5570207763) (lf 4094124083) (lf 1843297) (lf 3277119)) (node (lf 10805797013) (lf 1581121) (lf 16175177901) (lf 1474612)) (node (lf 127005875298439) (lf 14832738501) (lf 140754200477912) (lf 138552693194836))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 123709622395033) (lf 3244301)) (node (lf 10182836929063844724740) (lf 68723570860085) (lf 9445746397716005191840) (lf 3342685)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 69826438291503) (lf 116559507521576)) (node (lf 385069) (lf 6510223433) (lf 68727664902204) (lf 139653412798566))) (node (node (lf 92918464454789) (lf 3691405331) (lf 1810525) (lf 3211553)) (node (lf 14295408773) (lf 139101174472885) (lf 60480052543558) (lf 3277179)) (node (lf 29140078370853) (lf 1630279) (lf 17248952557) (lf 105565330604086)) (node (lf 7315365933) (lf 1080987069898653896) (lf 141304358887615) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 1522263958689046546) (lf 9445881521099734106302)) (node (lf 110511187435657) (lf 12282388627) (lf 123709890978005) (lf 3178789)) (node (lf 3691192327) (lf 139100905971885) (lf 16040911015) (lf 98965710602256)) (node (lf 99517413531813) (lf 47833655336967) (lf 811091) (lf 126456051843126))) (node (node (lf 11074084997) (lf 12819243183) (lf 972894631594852500) (lf 141304224686305)) (node (lf 2951695233922430500872) (lf 3691405351) (lf 1826911) (lf 3309867)) (node (lf 119307817394313) (lf 11732696719070832541742) (lf 2039977) (lf 105563317338136)) (node (lf 56628540137479) (lf 43985364631560) (lf 16712130791) (lf 123158724870216))) (node (node (lf 11208351879) (lf 62125695672361) (lf 123709622509769) (lf 3227907)) (node (lf 12013756563) (lf 12819341499) (lf 53332622934048) (lf 3195205)) (node (lf 12684796045) (lf 292768064666468384) (lf 16980484269) (lf 1753174)) (node (lf 22542605918217) (lf 663623) (lf 1702429936701104186) (lf 136353804124246))) (node (node (lf 40134926082057) (lf 132503030833297) (lf 9150562459341049888920) (lf 3326229)) (node (lf 117108257235091) (lf 11658630518499585720364) (lf 23757373539) (lf 3342691)) (node (lf 10805780625) (lf 178125716103172) (lf 139654084812974) (lf 138549740404776)) (node (lf 1532077) (lf 53331750363153) (lf 1153060609606910172) (lf 139654889193596)))) (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 14698602707) (lf 9408965512754617893054)) (node (lf 147337511018500) (lf 29140480991253) (lf 14832853205) (lf 3309861)) (node (lf 5838921735) (lf 35738356244535) (lf 1974503) (lf 116557896908816)) (node (lf 99517413499013) (lf 127008023060679) (lf 2056439) (lf 139650191573046))) (node (node (lf 13221666949) (lf 11745419407) (lf 6376054855) (lf 141303956250817)) (node (lf 7674566190327676371080) (lf 1107989974220161190) (lf 8523604055) (lf 3244349)) (node (lf 118757524668552) (lf 140200686117047) (lf 16711753897) (lf 123155503644696)) (node (lf 10847144912193109417990) (lf 13490512009) (lf 17114783959) (lf 138551887888456))) (node (node (lf 1122313) (lf 62125695639569) (lf 136903762043033) (lf 3318163)) (node (lf 29138736029715) (lf 16845889723) (lf 123710025179297) (lf 3342661)) (node (lf 990895282853200012) (lf 35738154827808) (lf 69826572574823) (lf 2031736)) (node (lf 22542538801160) (lf 909383) (lf 17114816731) (lf 131956428636256))) (node (node (lf 79791760605869319544422404) (lf 8855301943827497320616) (lf 14832853147) (lf 3277079)) (node (lf 10268876933) (lf 12953559227) (lf 1613989) (lf 3260781)) (node (lf 15100813457) (lf 112713432342661) (lf 62129722499121) (lf 109963242962996)) (node (lf 3288703013) (lf 114912724066449) (lf 1153060608667254972) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 51132995510293) (lf 141304359002305)) (node (lf 13758505101) (lf 29140413874196) (lf 15101305045) (lf 3227943)) (node (lf 1253401) (lf 69823350956079) (lf 16175128777) (lf 131951059927056)) (node (lf 810742502202318980) (lf 126457260597382) (lf 2056419) (lf 123158187999296))) (node (node (lf 2617319431) (lf 16040452239) (lf 1108007568621101266) (lf 9482770506747171700928)) (node (lf 7674638256168252833928) (lf 1107989974220161190) (lf 140202699612375) (lf 3162431)) (node (lf 14698111123) (lf 864796144299327662) (lf 200118633340972) (lf 138548666662936)) (node (lf 127005875314855) (lf 1786060) (lf 16577650871) (lf 126458065109076))) (node (node (lf 40134925950983) (lf 106114751783081) (lf 119311307448473) (lf 3211529)) (node (lf 46730922074117) (lf 1548349) (lf 141302345441489) (lf 3244381)) (node (lf 35736342700049) (lf 869299194305052832) (lf 69826572574767) (lf 100066832859176)) (node (lf 11342766217) (lf 909327) (lf 68727731888189) (lf 131956831289446))) (node (node (lf 92919001325703) (lf 3959857203) (lf 14698569883) (lf 3277083)) (node (lf 117108257235077) (lf 16980091067) (lf 61029808365639) (lf 3252619)) (node (lf 123708011454617) (lf 13758931077) (lf 62129789599792) (lf 131953475846196)) (node (lf 3020201997) (lf 132506252353737) (lf 69827176546366) (lf 3020201997)))) (node (node (node (lf 4630683653) (lf 4228243471) (lf 50583239688212) (lf 141304358904001)) (node (lf 918828891648401540) (lf 99517749035156) (lf 139103053717709) (lf 3162411)) (node (lf 18143619751945) (lf 96114251527134608856891438) (lf 2040049) (lf 1245208)) (node (lf 30239321546759) (lf 44535120453641) (lf 1859763) (lf 138551351017536))) (node (node (lf 4765048839) (lf 62125695688745) (lf 123709622509781) (lf 3162371)) (node (lf 221203) (lf 8254890043) (lf 53332690051105) (lf 3309887)) (node (lf 12684894363) (lf 35738356260913) (lf 139104396091597) (lf 1490998)) (node (lf 819750800968704134) (lf 15906480325) (lf 2056315) (lf 139652204838996))) (node (node (lf 40134925950981) (lf 106114751766697) (lf 136904298930329) (lf 3178773)) (node (lf 10182981044251920580612) (lf 35738221977645) (lf 9445746397716005126304) (lf 3318163)) (node (lf 1297071879269580816) (lf 1153027620231053472) (lf 140203907735783) (lf 117659019165736)) (node (lf 483373) (lf 7583965257) (lf 68727664771132) (lf 136355548954736))) (node (node (lf 110510650499205) (lf 12282405043) (lf 68725987057749) (lf 3244321)) (node (lf 14295670933) (lf 12953559213) (lf 60480052543526) (lf 3309947)) (node (lf 29139809902597) (lf 5839069255) (lf 9445818464107209818288) (lf 109963377180726)) (node (lf 11879686309) (lf 1728595) (lf 141304358756543) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 14430150867) (lf 9445881521099733975230)) (node (lf 110512261243017) (lf 837769598330101906) (lf 139103322218715) (lf 3195173)) (node (lf 5838675975) (lf 16980091061) (lf 15503777959) (lf 100065222246416)) (node (lf 11611218085) (lf 56629748359175) (lf 811059) (lf 131953610063926))) (node (node (lf 11074117765) (lf 11879702671) (lf 990909030104334484) (lf 141304224686273)) (node (lf 2951695242168969052172) (lf 4228309031) (lf 6510338135) (lf 3326251)) (node (lf 87971199090824) (lf 106115691405495) (lf 1646761) (lf 109961363914776)) (node (lf 10846928735012546469894) (lf 43985364615176) (lf 16712130775) (lf 126457259802696))) (node (node (lf 13355835527) (lf 62126769446957) (lf 136904298930391) (lf 3252619)) (node (lf 14161240211) (lf 12685107355) (lf 53332622835744) (lf 3227973)) (node (lf 846764701211852940) (lf 35738289143856) (lf 15906480301) (lf 1835104)) (node (lf 26940786663433) (lf 778321) (lf 17114833147) (lf 138552827412566))) (node (node (lf 79790579942186610048679940) (lf 106114751733905) (lf 9150593986187843141784) (lf 3162391)) (node (lf 12147925139) (lf 11658900736126696767532) (lf 1892579) (lf 3178861)) (node (lf 12953329817) (lf 178126521409540) (lf 1974385) (lf 139649252048936)) (node (lf 1532079) (lf 62127843385361) (lf 1153060609606910140) (lf 1532079)))) (node (node (node (lf 1204359) (lf 1433647) (lf 14430134419) (lf 141304359002361)) (node (lf 9731940485) (lf 33538661720085) (lf 16980353243) (lf 3326245)) (node (lf 1252030384833708038) (lf 69823350956091) (lf 2040039) (lf 117657408552976)) (node (lf 12148121765) (lf 118210990497927) (lf 2023651) (lf 109964048269376))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 51682885648454) (lf 141303956119745)) (node (lf 7674638247921714299016) (lf 135252682399922) (lf 123710025195735) (lf 3277117)) (node (lf 118757994471560) (lf 140200686117039) (lf 1117024664419893416) (lf 126454038577176)) (node (lf 100617059377319) (lf 14564335817) (lf 17114783927) (lf 139651399532616))) (node (node (lf 22541129293831) (lf 62126769446929) (lf 123709622493385) (lf 3326211)) (node (lf 46730922074131) (lf 12550824091) (lf 141302345490641) (lf 3277139)) (node (lf 990895282450497676) (lf 106115691421873) (lf 7584211047) (lf 2064508)) (node (lf 26391030841352) (lf 581647) (lf 17114816699) (lf 136354475212896))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 14967070931) (lf 3293463)) (node (lf 12147957909) (lf 139101174472891) (lf 15906414757) (lf 3309933)) (node (lf 15101075617) (lf 14295834821) (lf 62129789829200) (lf 116560312827956)) (node (lf 4094042157) (lf 132506252353741) (lf 2089087) (lf 4094042157)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 50583239802948) (lf 141304358969569)) (node (lf 112711552868493) (lf 32988905898004) (lf 139103322218701) (lf 3260711)) (node (lf 2214797333) (lf 69823216705591) (lf 16175128745) (lf 136349106503696)) (node (lf 1368103) (lf 1646665) (lf 2056403) (lf 126456722931776))) (node (node (lf 4764803079) (lf 1450033) (lf 1108004270019068102) (lf 9482770506746634698944)) (node (lf 1204243) (lf 1531963) (lf 123160269373654) (lf 3211583)) (node (lf 14698373275) (lf 1144019871287689390) (lf 200119438647340) (lf 139648178307096)) (node (lf 100617059360903) (lf 14832771277) (lf 2039929) (lf 131955623329876))) (node (node (lf 40133315338245) (lf 97318524493969) (lf 136903762026649) (lf 3326217)) (node (lf 46732801155093) (lf 35738222026805) (lf 9445746397716005191888) (lf 3277149)) (node (lf 53328528744465) (lf 1153027620231151792) (lf 7584210991) (lf 105564391079976)) (node (lf 97318121808009) (lf 495447641426542606) (lf 68726792364093) (lf 136354877866086))) (node (node (lf 110511187370119) (lf 3557187603) (lf 16846119067) (lf 3326235)) (node (lf 117110136316053) (lf 106115557138605) (lf 56631493189671) (lf 3187075)) (node (lf 123708011454609) (lf 14295801989) (lf 62129655382064) (lf 138550545711156)) (node (lf 7315234853) (lf 123709085524113) (lf 69827176415294) (lf 7315234853)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 121510330785941) (lf 141304358772929)) (node (lf 96216999387271) (lf 846776247694688404) (lf 14832804045) (lf 3195179)) (node (lf 17593863929864) (lf 11732696719620923932726) (lf 1974473) (lf 92369177608216)) (node (lf 56628540153895) (lf 44535120437257) (lf 1728691) (lf 139650862661696))) (node (node (lf 9597689991) (lf 62126769446959) (lf 119311441764553) (lf 3187075)) (node (lf 417811) (lf 4228341811) (lf 53332689952801) (lf 3326271)) (node (lf 10805747853) (lf 35738356260897) (lf 139104396091565) (lf 1572928)) (node (lf 1035923583082487942) (lf 13758931085) (lf 8523849851) (lf 123159664394326))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 136903761928345) (lf 3227925)) (node (lf 10182981059645083369476) (lf 68723839311925) (lf 9445746397715736690848) (lf 3162467)) (node (lf 1297089471455625232) (lf 1153027620096835744) (lf 140203907735727) (lf 123156577386536)) (node (lf 483375) (lf 7584096337) (lf 68726725247036) (lf 138554572243056))) (node (node (lf 92919001325701) (lf 12550840499) (lf 191321466445908) (lf 3277089)) (node (lf 117110136283269) (lf 139101174472877) (lf 56631426072614) (lf 3342715)) (node (lf 29140078338053) (lf 6912811079) (lf 1007715) (lf 116560447045686)) (node (lf 12685025453) (lf 5839167571) (lf 140204578824383) (lf 12685025453))))) (node (node (node (node (lf 141838207991812) (lf 15906349229) (lf 14698586323) (lf 9445881521099197104318)) (node (lf 7379454313395251101828) (lf 1482805) (lf 15101305051) (lf 3227941)) (node (lf 5838921753) (lf 16980091053) (lf 131407143297191) (lf 105562780467216)) (node (lf 99517145063557) (lf 6912925767) (lf 679987) (lf 136351656640566))) (node (node (lf 13221601413) (lf 16040468655) (lf 990910679573102740) (lf 141304224555201)) (node (lf 114910844559501) (lf 34088551858214) (lf 69825498701911) (lf 3178801)) (node (lf 972865490711117960) (lf 140200686117051) (lf 16712081609) (lf 116558433779736)) (node (lf 10847144907794660253702) (lf 119311039013063) (lf 16712130743) (lf 131954818023496))) (node (node (lf 13356032135) (lf 35737416572945) (lf 123709622509721) (lf 3260675)) (node (lf 945853788618653843) (lf 16845873339) (lf 53332488618016) (lf 3260741)) (node (lf 990879889287708812) (lf 35738289143840) (lf 139104127393965) (lf 1884262)) (node (lf 26940786647049) (lf 909393) (lf 16980599003) (lf 139652339056726))) (node (node (lf 79791760533807327459983364) (lf 132504104607913) (lf 9150593986187708924056) (lf 3211543)) (node (lf 14295408787) (lf 11658900734477227950124) (lf 1941701) (lf 3195245)) (node (lf 15100813465) (lf 117111747322053) (lf 62129856946257) (lf 100067638165556)) (node (lf 12483674284) (lf 62128917192721) (lf 1153060609606779068) (lf 12483674284)))) (node (node (node (lf 9798992004) (lf 3288719399) (lf 14698569875) (lf 141304359002353)) (node (lf 95117487743109) (lf 32988906012708) (lf 123709890928845) (lf 3162407)) (node (lf 1252047977019752454) (lf 35738356211759) (lf 1892553) (lf 123154966773776)) (node (lf 11611185285) (lf 127008023044231) (lf 2023635) (lf 116561118134336))) (node (node (lf 1105927) (lf 12819226767) (lf 9076798002144061571270) (lf 141303419248833)) (node (lf 7674638256168252850316) (lf 135252212596902) (lf 140202833862875) (lf 3309885)) (node (lf 972865490711117960) (lf 140200551866551) (lf 1941613) (lf 131951596797976)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 16577781975) (lf 117661971955796))) (node (node (lf 22541666164743) (lf 91880723694654925561987088) (lf 136904298930389) (lf 3350935)) (node (lf 46732801122323) (lf 16845856923) (lf 141302345490593) (lf 3178845)) (node (lf 990895282853150860) (lf 106115691421857) (lf 62129856897071) (lf 2080894)) (node (lf 26391030824968) (lf 909407) (lf 2072701) (lf 138553498501216))) (node (node (lf 92918464454791) (lf 1466419) (lf 16846151899) (lf 3162395)) (node (lf 14295441557) (lf 12685107381) (lf 129757540286628) (lf 3342701)) (node (lf 106113677861009) (lf 117111478853765) (lf 62129789829168) (lf 123157382692916)) (node (lf 7315267629) (lf 123709085556881) (lf 69826438225983) (lf 7315267629)))) (node (node (node (lf 4630618117) (lf 3154436111) (lf 50583239802900) (lf 141304358969537)) (node (lf 13758472325) (lf 103366241173668) (lf 15101305037) (lf 3309863)) (node (lf 1677893641) (lf 69823216672815) (lf 16711999689) (lf 138548129792016)) (node (lf 30239724216359) (lf 44535120453701) (lf 2056371) (lf 131954281152576))) (node (node (lf 319495) (lf 35737416622121) (lf 1108007568621101254) (lf 9482770504547611443392)) (node (lf 172051) (lf 4228358203) (lf 139653010940122) (lf 3244351)) (node (lf 119859250946194) (lf 1144019321196298414) (lf 16980517101) (lf 1376296)) (node (lf 127005875364007) (lf 15906513101) (lf 17249018073) (lf 136353669906516))) (node (node (lf 22541666164741) (lf 106114751783057) (lf 136904298930377) (lf 3178765)) (node (lf 46732801122309) (lf 68723839311931) (lf 8302034753247350751392) (lf 3293533)) (node (lf 53330676293657) (lf 1153027620231151776) (lf 8523735143) (lf 109962437656616)) (node (lf 792726454291169416) (lf 1712209) (lf 68727664902236) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 3959873587) (lf 9224371956933029675162) (lf 3178785)) (node (lf 12147925125) (lf 12953559221) (lf 61029808136231) (lf 3219847)) (node (lf 1351717) (lf 954875284611965060) (lf 17248952559) (lf 139650057355316)) (node (lf 4094009357) (lf 132506252353681) (lf 69826371108926) (lf 4094009357)))) (node (node (node (lf 9463472261) (lf 4058562945784431820814) (lf 990910679573217476) (lf 141304224751841)) (node (lf 11678113926) (lf 103366241058964) (lf 16980353237) (lf 3244331)) (node (lf 119307817394325) (lf 11732696719620923932718) (lf 1974441) (lf 98966247473176)) (node (lf 56627600613383) (lf 43985364631620) (lf 1126035161941164210) (lf 116561655005256))) (node (node (lf 11208302727) (lf 35737416605737) (lf 136903762043093) (lf 3195139)) (node (lf 679955) (lf 8254906427) (lf 53332555735073) (lf 3350935)) (node (lf 12684894357) (lf 35738356162593) (lf 132507057627309) (lf 1638472)) (node (lf 1384489) (lf 15906611405) (lf 8389615675) (lf 126458199326806))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 9150593986187843240136) (lf 3277077)) (node (lf 10268876947) (lf 68723839311917) (lf 9445746396616225063072) (lf 3228003)) (node (lf 1297089473536073752) (lf 1613893) (lf 140203773452463) (lf 126455112319016)) (node (lf 163831125229612) (lf 6510223377) (lf 141304224768189) (lf 139654083887216))) (node (node (lf 110511187370117) (lf 12148170899) (lf 191323345518685) (lf 3293473)) (node (lf 3691192339) (lf 16980123837) (lf 60480052314150) (lf 83572547584016)) (node (lf 1315075283132653572) (lf 4899528711) (lf 1007699) (lf 117659958689846)) (node (lf 15906250925) (lf 5704933395) (lf 140203773386943) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10b23f2c3810859 0xac23f3c387094a 0xa7a154c2a90b22 0xac607b818b0602) (w 0x17d23f4c27b0559 0x80c0a247eb8b7a 0x15fc20a47ed8402 0xcb40f347ef8bae)) (q (w 0x15fc2fa4327864e 0x1fce03f800e8fe3 0x35414847f580ea 0xa623fcc2710fef) (w 0x65c15347fb85ee 0x1a7c0bf81df062e 0x190c31e86450d06 0x17ca3fec0070c76))) (q (q (w 0x165430047ff8a96 0x14dc2f148018b1e 0x4da402c5c71007 0xb160a3814f058a) (w 0x1082403c0e7001d 0x178a404c5e30b2a 0xff420b480b8b8a 0x203e2d58432901b)) (q (w 0x10c6218858f086d 0x1a5221bc36f0845 0x183440546958de2 0x1dcc29b87749023) (w 0x117422d87a29027 0x1f3422c87a8902b 0x115c39547a9902a 0x1ea63d487310e4a)))) (q (q (q (w 0x1f362e286130bcd 0x1e6a40bc0f50841 0x1e7240cc6170c1a 0x206640c87e30c42) (w 0x1baa40dc5371015 0x5cc3a246eb8de2 0x207e2e285e6903b 0x1362410c2f90f99)) (q (w 0x11243de48238c3a 0x11643d048258f46 0x1cc2412c825088e 0xe2c21a48278a42) (w 0x10b42bf85f09053 0x1e3422c87929057 0x1eb422c87d0905b 0x1cfc22c8744905f))) (q (q (w 0x20ce2e285e49063 0x17d241ac38d0861 0x184440f48378622 0x20ee0b2873c9073) (w 0x1ce241ec6670219 0x164414c483f81da 0x210e333810e9083 0xa9a422c25b03cd)) (q (w 0x109a10bc21b042e 0xfcc26f421b86ce 0x21261388292908f 0x212e3cf80f50ed5) (w 0x19b2426c5370bd5 0x3d43dd464b8c96 0x3d43da466d8eee 0x16942dc484f8ee6))))) (q (q (q (q (w 0x214e0d882ae90a3 0xa6242ac5a70b71 0x2166074885784fe 0x20aa42dc0e9001d) (w 0x3a1e9c3cd07a6 0x60c14f482b871a 0x217e17c85e690bb 0x1a960ef864f0d49)) (q (w 0xab2430c4050841 0x6c415448638b5a 0x219e18285e690cb 0xd22434c5c903cd) (w 0x1bcc334486b8612 0x3b4077876c8cd3 0x21b624f84208edb 0x21be245849d0765))) (q (q (w 0x17aa438c1fb03cd 0x109a439c4a10a76 0x21d61b3849d01ce 0xa6243bc283001d) (w 0x6b41544879860a 0x21f619781e690f7 0x21fe3b781730ed1 0x22060b381650f25)) (q (w 0x1062441c1670e89 0x12b441a488587fa 0x22260b38126910f 0x222e2c7859d055d) (w 0xaba446c5c708ed 0x12341d9488f8b5a 0x224e2c384189123 0x16e2351c6a303bd)))) (q (q (q (w 0x126443348958b42 0x21de43b82ae912f 0x4ce207813308ed 0x103e0b280ed025d) (w 0x21e244cc5b3055d 0xbfc1ae487984f6 0x3f442d489b82ca 0x22761b883b290b7)) (q (w 0x3a44fc36d0845 0x49a450c0f301c6 0x9241a448a38106 0x229e0a8834a914b) (w 0xd22454c5bd0bb5 0xdc420f48ab8622 0xa9a457c3b3115b 0x8841a948b18622))) (q (q (w 0x37c00748b38452 0x22a245bc0eb116b 0x3ac09748b985ba 0x22f62c382909177) (w 0x20da456c49b1159 0x22fe25388b10b02 0x1bfa460c5c50c01 0x1bcc32148c380c2)) (q (w 0x79a462c0070d3e 0x11e421248c78606 0xbc617888c69193 0x20f2463c01d0395) (w 0x1906003863f0c82 0xa6a41ec271051d 0x129c21648cb84f6 0x233e13882a6919b)))))) (q (q (q (q (q (w 0x79a468c0930155 0x2242469c2f3060e 0x8ac04f48918942 0x1936327864c91ab) (w 0x193e07b80e5001d 0x235e31e86c106c5 0x17d242bc0e510ad 0x79a46cc3090b76)) (q (w 0x3dc43c48db8502 0x237e1fe842c91bb 0x233a470c5bd0bad 0x171c2cf48e38622) (w 0x239e2a083b291cb 0xa4a474c32506ad 0x176a475c0d50b0e 0xf8426348ed85ba))) (q (q (w 0x23c616e834691df 0xd2a479c5cd03cd 0x73247ac15705ba 0xf841d148f78492) (w 0x1cea47dc06311f3 0xde447d48fd820e 0x240629885d891ff 0x1762481c3e10989)) (q (w 0xf9c26245698ad2 0x19143218006920b 0x19162c384168c87 0x241e114822106a9) (w 0x176a322c6450525 0x1b94299490985a6 0x6dc46d82ac9217 0x243e13d8296921b)))) (q (q (q (w 0x243414082cb0b3d 0x3a165c1b703ce 0x354424491184fe 0x245613283529227) (w 0x2442462c8c503bd 0x244614f82990322 0x131a48bc18d121d 0x1604148491987c6)) (q (w 0x23b416e80d51237 0x247e1388290923b 0xf841cf492185ba 0x1a7e34f81de9247) (w 0x175a492c585054d 0xe82493c4170afe 0xba40f3492980c6 0xc0417781e69257))) (q (q (w 0x24be2bf85da925b 0x224c1494931882a 0x24d606a811c9267 0xa4a49bc2010531) (w 0x1a0c0bf493981aa 0x1c31d863d1277 0x24fe0ab873c927b 0x1c22061c0c30509)) (q (w 0x53a142c3e107ce 0x150c2f44941811a 0x25161af84189287 0x1a4a3c5810be9) (w 0x40c31ec63d0c76 0x1c46b863a9293 0x235e25388de8c77 0x130a4a5c35f0829))))) (q (q (q (q (w 0x188439e494d8946 0x254635a8318929f 0x180a4a9c60d0e9d 0x41c3a149558b8a) (w 0x2566068811c92af 0x256e24d84890765 0x176a4aec4a70989 0x19ba4afc2910b02)) (q (w 0xf8439f466f8dea 0x258e13782ac92c3 0x107a4b2c375084d 0x25843a4496786da) (w 0xa44064842492c3 0x1d6c253876492d3 0x1024141859e92d7 0x2c404983f892db))) (q (q (w 0x101421943f98152 0xb3c166859e92df 0x14c417085d892e3 0x6ec197860a92e7) (w 0x4ba0ddc1e50b9a 0x5643804975810a 0x25e61f0874892ef 0x1d3a4bdc3e10981)) (q (w 0xbd4495497d894e 0x25fe0c8829a9257 0x136a4c0c5530be1 0x1d124c1c47902a2) (w 0x5dc14a49858962 0x26261af8426930f 0x108a4c5c52f0add 0x18c0e6498d880a)))) (q (q (q (w 0x26462c184f8931f 0xa5a4c9c54b0ae5 0x16444cac5e509d2 0xc9a4cbc5b90b16) (w 0xbdc1ab835d04be 0x214622288509333 0x17942cb81fb052d 0xf941d1499b83fe)) (q (w 0x267e2a585f0933b 0x9aa4d0c44f0b71 0x268e111833503c6 0x26960f081e30669) (w 0x269e192832903cd 0x9b24d4c55f03cd 0xd6c1ab822703fa 0x26b631688509357))) (q (q (w 0xd5c0fe82eb03cd 0x12b421749af86b6 0x103421a49b18816 0x7ec14f49b38b66) (w 0x17438449b586ba 0xbec0f349b780c6 0x1bdc36149b985d6 0x26ee0b6835c8d87)) (q (w 0x13f24dec047055d 0x8a40de49bf8b06 0x270e0ce84fe9383 0x27024e2c03f0259) (w 0x10d415782ad137a 0xd7419489b89383 0x26e447449c786b6 0x271c130825903ce))))))) (q (q (q (q (q (q (w 0x27262be84f891d3 0x272e24a83e909bd 0x13624e6c5bd0be1 0x22ea4e7c4ad090e) (w 0x13ac21148bb80fe 0x4b4010812889d7 0x274e23c842693a3 0xe924eac0ed053d)) (q (w 0x8841ad49d787ca 0x276e2cb829893b3 0x106423c80c90bce 0x9840f349dd882a) (w 0xd5c1ae83250652 0x278624c85e693bf 0xaaa4f1c32503cd 0x25ba4f2c5ad0656))) (q (q (w 0x8c14f49e78876 0x14bc27740238042 0x27ae29b85e493d3 0x9f4438c22310e1) (w 0x27b61ae8299053e 0x27324f7c0f50845 0x166c14b49f18a96 0x27d61af83a493e7)) (q (w 0x27ba4fbc59b0535 0x89c30149ef880a 0x27ee1db84de93f3 0xe92326c64d000d) (w 0x96449549fd80c2 0xca44ec82aa93ff 0x28060dc82ae93b3 0xd741ad83291255)))) (q (q (q (w 0x1f7c12587189407 0x281e1fa80b0940b 0xcd2504c38109fd 0xcc443e4a0b8586) (w 0x283611682aa90fb 0x16b42e283310c06 0x1fa411482ae941f 0xf944c94a1184f6)) (q (w 0x284e2d887e89327 0x282e3f48a111415 0x203a49bc9370535 0xc241544a158962) (w 0x15ba50cc195142f 0x15243054a1b8a96 0x9241238712943b 0x288618482aa943f))) (q (q (w 0x1fa2511c2210551 0x16ec2f44a2590fa 0x7ec1354a278a5e 0x9ec505829883f7) (w 0x28962d68a249417 0x2822514c2050bd5 0x283c1784a098a96 0x23cc3014a0f84f6)) (q (w 0x28b631688549457 0x28be01f80430151 0x1bfa518c50d0e59 0x12442104a3387ca) (w 0xbf417681e6946b 0x28dc1138954946f 0x28ee2cb86029473 0x288e1948a2306b5))))) (q (q (q (q (w 0x1e5a51ec5490a11 0x17ca51fc7070496 0x15744794a418b7a 0x277a521c6090c0a) (w 0x13ba4ffca0313fe 0x29162f18a038b26 0x27b617c89ed06ad 0x181e303858b0c11)) (q (w 0x1fa2304c04311a9 0xb3406148d58b4e 0xb3622089ee8187 0x266a3fdc0ed0ff5) (w 0x16c4486499b8606 0xf4e25583d2921b 0xb2a1a8c3511471 0x192400342cb8b62))) (q (q (w 0x18fe31f80068c93 0x77a003c647000d 0x1a740ef46478d36 0x77e35081de8d37) (w 0x138a201c6cd0805 0x1b8c271469d8dbe 0x1b3637084e28d43 0x170a271c6dd09c5)) (q (w 0x1bf42e146dd8df2 0x170e37d85c28dbf 0x1992359c6f50d65 0x1bd434746658dea) (w 0x191e37a86468d1f 0x1a12271c6f509c5 0x1bdc36846858dee 0x1b8637b86e68da3)))) (q (q (q (w 0x1a6a31fc6f70c7d 0x1bcc32e469b8dee 0x1a1e37986868cbb 0x1b12349c6f30d25) (w 0x1bcc34e46c58de6 0x1a2637886888d3b 0x1a363c6f10d8d 0x1bc40ef40078de2)) (q (w 0x198636d866083bf 0x1b2233fc6db0cfd 0x1b6c36b46c98db6 0x192636d86488daf) (w 0x1a3235ec6bf0d79 0x1afc33a468d8d7e 0x1a6635f86988ceb 0x198a32ac6bf0ca9))) (q (q (w 0x1afc35846638d7e 0x1a0635f86808d63 0xd4235fc90d0551 0x16cc4e0434d869a) (w 0x1b6e2c2829286a3 0x1b8e13a82731189 0x1b9e14a829102f6 0x179a378c4af0765)) (q (w 0x9fc14d46f3840e 0x21f443146f58312 0x181411883328def 0xd2237cc5c51182) (w 0x61c14d46fb849a 0xcb41ad46fd84f6 0xd3651b834d121b 0xd5c12b825f13c5)))))) (q (q (q (q (q (w 0xca41ad49c186ba 0x270451b825713c7 0x28e61af842493df 0x17ca1a6c34d06ad) (w 0x55c4774a478a92 0x88c11780a89493 0x293601482969497 0xa42527c3e10749)) (q (w 0x7fc43448939126 0x2312434c5eb0bce 0x1812528c199033e 0x6540e44a538b8a) (w 0x97c12b81e694ab 0x296607f864294af 0x4c252dc30906a5 0x165421a40bb8176))) (q (q (w 0x297e15281cc94bb 0x19aa530c2490695 0x29960888a63800e 0xc82533c5ab14a5) (w 0x1d3a0eec31d03ba 0xeca18ec73b0656 0x17242f343218966 0x29ae0ef86ac94d3)) (q (w 0x1c32f4a6d85ce 0x29c60ce84fc94df 0x29ce24f80fb0841 0xa9a513ca270be1) (w 0x184c5294a758b02 0x29e6297856c94ef 0x232252cc10314b1 0x5a438048c98192)))) (q (q (q (w 0x29f623d84c694f7 0x29fe32386a905c5 0xc7c540c1df0d71 0x1082542c2b71507) (w 0xc241ac4a878192 0x2a2e21e84209513 0x182a546c5bf0bb5 0x84c2f94a8f8b56)) (q (w 0x84c2fb4a918422 0x184c4194a938422 0x83c53a8a90952b 0x191c3534a758422) (w 0x10ba128c2510d4f 0xa6254bc5af0716 0x10f42194a9984f6 0x299a54ec4051537))) (q (q (w 0x8b41784a9f8c1e 0xd5417a8a429543 0x13f2551c61b0656 0x8441534aa58b0a) (w 0x2aa60f685dc954f 0x372555c2d71519 0xe427e4a6f94de 0x15c069811c955b)) (q (w 0x2ac61e784f8955f 0x2ab2559c2f91531 0xc241534aad806e 0x1de43128784956b) (w 0xc642f94ab78f12 0x2a2e2028a8a9573 0x2aee14e85970bcd 0xc3455ec5c10be9))))) (q (q (q (q (w 0x183c3098796957f 0x1e7431287de9583 0x186c3f14ac39582 0x2b0e56187dd0f36) (w 0x1092562c55b0c0d 0xb4c1a34ac7880a 0x2b2e29785e29593 0x17c2566c0630745)) (q (w 0x2b3e25484c5078e 0xe8a568c30d068d 0x2dc5374ad387b2 0x2b56031811c94df) (w 0x72a56bc3e30749 0x7bc5544ad98032 0x182c2ad86389553 0x16cc3f44adb8c0a))) (q (q (w 0x2b7e25187ea95bb 0x1092570c61b06b1 0x17d2571c40501f6 0x128c2184ae58612) (w 0x12a42fa4ae786f2 0x2bae2e085f295d3 0x20ca576c49f0e81 0x207a577c3030a7a)) (q (w 0x6541594af18c1e 0x2b4616b8ad095e7 0x2bd611b823f0d45 0x290a57bc60f15dd) (w 0x16b41958aa304c2 0x1ae41914aa38c36 0x2bee2d9843295f3 0x2bf62d9838d0869)))) (q (q (q (w 0x183c577887d0c09 0x101421c4aef8b8a 0x186c1938a4295ff 0x9641938a2a9603) (w 0x2a62515c61b04c2 0x72a581c2f701f6 0x171c1d94b05833a 0x10f42028a96960f)) (q (w 0x2c261bc8430952f 0x1082585c5c90bc9 0x20ca586c405087e 0x11ec2614b0f8c1a) (w 0x98412c81e69623 0x2c562cb829a9627 0x1e2258bc3790871 0xbdc14f4b1988f6))) (q (q (w 0x2c7616f834a9637 0xa6258fc38b0861 0x6740e44a4d949a 0x2c8e11885609643) (w 0x3a533ca671182 0x24c0a74b25881a 0x14ec24d880a964f 0x3ec49682989653)) (q (w 0x2b5e02f8ad69657 0xf641cf83c90989 0x24262dd8908965b 0x1bb2558c37d1561) (w 0x2cbe29983630d92 0x2cc618781a1054d 0x13e2599ca590d3d 0x3a59ac3c70786)))))))) (q (q (q (q (q (q (q (w 0xaaa03cc06f00f2 0x12cc2174b37835a 0x182c2a484fa9673 0x2cee2ed85bb0afa) (w 0x16e259ec2dd0bb1 0x242a59fc5a50896 0xf8c262490b8c8e 0xc441a34b4182aa)) (q (w 0x2d160ca82a89687 0x22525a3c61f0b71 0x1d40074b498c2a 0xc9c17a89b49697) (w 0x16b44aa49b58c3a 0x2d3e31185e2969b 0x2d4622d85a7168d 0xd325a9c491084d))) (q (q (w 0x278a1a6c32b0b5a 0x277c1768a371626 0x28062d88a0093bf 0xcac4d7ca23135d) (w 0x156c5154b558c3a 0x1041c94b578b52 0x2d225adc43516b3 0x185c44a4b4988b6)) (q (w 0xabc01f812a912b 0x2d7e2a185e496bb 0x25521a6c6130699 0x18944ef4b618c26) (w 0x2d8e03b812e93bf 0x10d25b2c6210b71 0xe4c21a4b679116 0x2dae2d2840d16d3)))) (q (q (q (w 0x2db62a6837d09f1 0xd5a5b7c54b0bed 0x97c1a94b71864e 0x2dd617d835296e7) (w 0x6544dfc9bf0fc9 0xe043f583090552 0x13b6276842496ef 0xa642cb859d0bd2)) (q (w 0x2dee27485e496f3 0x10d2506c2311419 0xdb42134b7d880a 0xbfc24f87cc96ff) (w 0x2e0e2a885f09703 0x2e1608081050c99 0xdec1eac3d307a9 0xd7c20f4b878aa2))) (q (q (w 0x2e2e202841e9713 0x23ca5c6c5a114a5 0x21f43038605141a 0x259e2268966971f) (w 0x21825bfc44d16fd 0x17c4eb4b918876 0x88611081bc9727 0x26725cac4910bd5)) (q (w 0x5d44f74b9780be 0x2e66064893693df 0x13725cdc301122d 0x2e7e2218b9d87e6) (w 0x21c25d0c6251099 0x2e8e1ae83570592 0x13625d2c4e50b3d 0xac2104ba78c5a))))) (q (q (q (q (w 0x15a42f9402b883e 0x2ea6310885e8ad3 0x135240bc451102d 0x109a1f9c3f30886) (w 0x136a1b7c0f906de 0x62414f4bab87ee 0x2ebe04b82c4975b 0x17aa5d8c5af0869)) (q (w 0x2ed629b8bb385fe 0x20a25dbc2671135 0xbfc2f348298b5e 0xa7a5ddc6131773) (w 0x127c2f44ba39746 0x171417e85e4977b 0x171444b4bbf8a86 0x2f0e2a085e89783))) (q (q (w 0x3ac0a7801f024d 0x2f1630f8896803f 0x10ca5e3c1730251 0x18345c64bc9887e) (w 0x10841dc8422971b 0x2f360b281289797 0x18125e7c2470691 0x20da167c2cf0592)) (q (w 0xc443ff4bd18b7a 0x2f56247842697a7 0x2f262d284051791 0x2c8e3008b230c09) (w 0x67445f4bd78b42 0x2f462538bd0917f 0x21b25ecc0c90521 0x1014220886d81de)))) (q (q (q (w 0x2f7604982c497b7 0x2f7e2c585950865 0x13624fdc9fb0bd5 0x2dfa5f0c62702e6) (w 0xfa426b4b7f8926 0xfa41b483ae97c7 0x2f9e2a58a4097cb 0xeca5f4c2f71759)) (q (w 0x10242104887910e 0x2c2e29b8b0a97d7 0x221a5f6c2230af5 0x221e03a838d17ca) (w 0x22325f2c409113d 0x189c42f488d895a 0x2fc6188834497df 0x2fce25785cb08ed))) (q (q (w 0x24025fac07f075d 0x102c219490185be 0x2fe6124857297ef 0x4a25fdc40d1051) (w 0x24c0594bfd81da 0x3006182884c97ff 0x300e2e2830513d5 0x5260b280ed0291)) (q (w 0x301607a844110c1 0x2f925c5c36d1715 0x1d40964be581c6 0x30262978574980f) (w 0x188c4264c0b8bd2 0x303e2d982b2981b 0x171429b860f0bc5 0x304e30685b89823)))))) (q (q (q (q (q (w 0x107a60ac32b0551 0x18444054c178922 0x6cc1574c198922 0x307607a829a9837) (w 0x16cc01f804116cd 0x25be2d9896e983f 0x4b2610c4790bd1 0x309622c8c23810a)) (q (w 0x232a613c6930355 0xe3c5924c298312 0x2c962d784310866 0x30ae24b8093028d) (w 0x2cc418580b71189 0x9f414b48c5854e 0x94c4224c2d8312 0x30be2d882aa908b))) (q (q (w 0x13e427e82190349 0xe8c08c84c49863 0x9ec07d829a9867 0x30de0ab871a986b) (w 0x30e606780d70c99 0x14d2498c47b1261 0x102c4464c3b85ba 0xfa41d9488d890a)) (q (w 0x2d3643e8b4c87d3 0x178c10382c303cd 0x127c3da4c3d8bce 0x1b8c1484c3f81aa) (w 0x16ac2058b388dc7 0x4a4041845e9673 0x743204c41824a 0xa4414a827104ea)))) (q (q (q (w 0x111c2184c438826 0x15162a284ee988b 0x311e2c982ff0bc9 0x3126351810b0c91) (w 0x1582625c1f50bb9 0x312c1474c4d8466 0x165c4ec4c4f85c2 0x2c409e80ac93b3)) (q (w 0x4f65cc8416815b 0x31125ccc9371449 0x17408e4c518962 0x307e60f812c98a7) (w 0x227a62ac59d0535 0x255262bc405087a 0x19a62cc55b0b52 0xb4c2f446558caa))) (q (q (w 0x15d41a584790a5e 0x9341f38159098e 0x31762ca843898b7 0xbd41934c5f8c16) (w 0x16f425385f098c3 0x319623d880c98c7 0x30b2633c5330bb1 0x5444a642e985d2)) (q (w 0x227e229889e929b 0x1092616c0730249 0x11644234c6986da 0x31ae3118802908f) (w 0x25d2636c2ff06ad 0x21422f497588b2 0x1312637c129024a 0x183c4f54c7182b6))))) (q (q (q (q (w 0xd8c36386ac98e7 0x127c2f346ad85ca 0xf0c2bf88cc98eb 0x11ec4af4c77959e) (w 0x20a6224882898f3 0x13724fdc49513f5 0x28d263dc17107ee 0x181263ec4050876)) (q (w 0x124c2104c7f8b76 0x2efe3098bbe9903 0x304a62cc60f18b1 0x10f45c54c138b42) (w 0x2f962298be49717 0x214a5fdc44917f5 0x183c60148538b66 0x52617b81489807))) (q (q (w 0x2012615c16b1855 0x16cc5b348058912 0x2dae0068b6a96cf 0x2bba443c449110d) (w 0x16ac5334aef8b5a 0x27be31389ee94cf 0x30ea641c16516a9 0x5b45aa4c3b83e2)) (q (w 0x2e1e2558b8696ab 0x2b6a5c7c5ad171d 0x129c3f24adb8b52 0x2e1e1ed8b86990b) (w 0x13b2600c4991801 0x179c2f58abb0b2a 0x13b607d8305093e 0x230e4db88c30e49)))) (q (q (q (w 0x72a4dbc2b70d3d 0x230255dc19f009e 0x18645d54c878c22 0x32261dd85ea9757) (w 0xae615b82b9054d 0x844492c92509f5 0xe0427c4c8b8426 0xe7c1fd8a38991b)) (q (w 0x16b42cf4a39885a 0x111c63d4c8f8b8a 0x160c20b4c7b8962 0x324e1c3842c9923) (w 0x32562d5840b0871 0x325e31e865b01b1 0xdec46f83c50745 0x326e0f581809933))) (q (q (w 0x4ba64ec6830301 0x1d0a64fc45102e6 0x26a42844ca192fa 0xf8c3d349a98b52) (w 0x18344604ca387ce 0x4240858c96994b 0x12c421c4ca7820e 0x125c26d4ca98b56)) (q (w 0x8642b94cab87da 0x15fc5c14cad841e 0x32be21d8c169707 0x32c61538037021d) (w 0x10c2659c0470861 0xe2c4d84cb58082 0x9cc3fb49b18b5e 0x32de1f783b28fef))))))) (q (q (q (q (q (q (w 0x1f0a65cc5990849 0x1ca23e1c7310882 0x1f0e3e1843f08aa 0x1c9a65dc5a30f05) (w 0x69a65ec7af0896 0x12da65fc6490d2e 0xe1427e4cc188d2 0x16d43e18cbc9987)) (q (w 0x32f61f087a08f87 0x532662c5210f49 0x2c0148025026e 0x331e31e8650829b) (w 0x33260b180810259 0x332e34f86930349 0x2d1a666c4ab0bed 0xf842b94ccf888a))) (q (q (w 0x1b7425385f699a3 0xc2c57a46dd8b12 0xe7a669c3470696 0x26ea66ac3d906f6) (w 0x5a41ac49bb9372 0x33665df832699af 0x1cca66dc40d15f5 0x337623c847b0bd2)) (q (w 0x27a2644c3b91911 0x28cc39249e98b36 0x111c26f4a338e5e 0x81c0a74cdf82e6) (w 0x32d40934ce18412 0x16742c782ac99c7 0xa4400c893c99cb 0x23c0544ce7851e)))) (q (q (q (w 0x15b2047c07714ae 0x33a62a885f1078a 0x12ac675c37b0859 0x2be60ef8af899db) (w 0x325a677c4491145 0x6b446d4cf1816e 0x25fa46dc2a90dee 0x21f43054cf381e2)) (q (w 0x306e2d88c1a99eb 0x1faa67bc453084d 0x6744674cf99942 0x33f658484fe99f7) (w 0x327a67fc19d0399 0x16a43014c9f81e6 0x340e02e81cc9a03 0x1622682c4010b11))) (q (q (w 0x3ac0924d078d3a 0x2d862d48b609a13 0x342e0b188b7024d 0x32ba686c947054d) (w 0x222c2194caf880a 0x1a440f8869a9117 0xb5416d86a49a1f 0x1fc63f887e49a23)) (q (w 0xd22689c47b1239 0x2a944584d1582ae 0x18fc4214d17833a 0x34660bd81ce9087) (w 0x19a4dfc381137d 0x2a941534067998e 0x164414b4aa5833a 0x346e2518d0c998f))))) (q (q (q (q (w 0x49a68ec063039d 0x190268fc43516b2 0x11c1c94d21819e 0x3496146834a9a47) (w 0x30ca693c5bd0bb1 0x240a619c3e10702 0xc445f34d29894e 0x34b647f842e9a57)) (q (w 0x3232697c19d1411 0x224a698c7e50b06 0x3bc0944d3381aa 0x34de036812c9a6b) (w 0x2cca69cc0450725 0xa40c94d3b81a2 0x64e2538b768053 0xa9a5bbc273051d))) (q (q (w 0x155c2f84d3d84ee 0x6c5374d3f8952 0x350e13a8a649a83 0x10b26a2c30d15d5) (w 0x340a6a3c3c31706 0x15442b94d03842a 0x352e1fa84d69a93 0x190a6a6c2150399)) (q (w 0xd126a7c69f0336 0x4544064d518492 0x35561ee84c49aa7 0x355e2df82d90bb1) (w 0xd126acc3090c0d 0x15b26adc2df048a 0x357e2b98d5d83de 0xd1a6b0c1310581)))) (q (q (q (w 0xf241cf4d638612 0x359e1af8d65878a 0x35a6189830d0d45 0x2eca6b5c9c90ffd) (w 0x31ba6b6c6270932 0x15f427d4d6f81da 0x35ce2a5899f1ae3 0x26fa6bac0610745)) (q (w 0x42c3214d77833a 0x35ee0e088ce9af3 0x35f610a821d09f5 0x330a6bfc0f30255) (w 0x7041474d81833e 0x36161a28d83919e 0x15d2531ca631961 0x11246114cb183f2))) (q (q (w 0x34d60b28d349847 0x2f3a6c3c59d0871 0x35c3214bcf82b2 0xf3c1e285729b13) (w 0x363601c8cf09b17 0x73a6c7c3fd085a 0x18445294d91803a 0xadc0f886a29b27)) (q (w 0x7340e78649042a 0x45c08283490696 0x18ec20a4d95822a 0x3340698d949b2f) (w 0xc40e64d998492 0x1b246b48ccc9b37 0x4541a34d9d86c6 0x16fc16b8589057a)))))) (q (q (q (q (q (w 0x34c1fe86490d46 0xf2c4e642bd819a 0x12ac6d0c42d1b3f 0x2e1436c847e9b47) (w 0x13141e1842c9b4b 0x29e43cb4da787fa 0x1e742e28af10bd2 0x1f64509878a9b53)) (q (w 0xc146d4831d0f9a 0x4645498d4c9b53 0x17dc26285c10632 0x11e423f8da90be2) (w 0x83c0d54da98b9e 0xeca6d5c1cb039e 0x36be2438dad892e 0x36961fe8da5082d))) (q (q (w 0x4046d8c37b0c75 0x17c26d9c42d020a 0x30026dac5e90b76 0x1f443ef8c018c46) (w 0x36e641c87449b6f 0x300c3c54db79b6e 0xc146db4dbb8f0a 0x36fe2df8c669b7b)) (q (w 0x11fc6e0c5bf0bb1 0x1b4437085330d36 0x83c3488249047e 0x36ac0e781570682) (w 0x5400e8aaf0396 0x106439e83871b66 0x41c1fe842d082e 0x7640d54dc3820a)))) (q (q (q (w 0x36ac64d8181039a 0x2afc57a8d949b8b 0x371e08081050c92 0x7640f883230685) (w 0xd0e64d818103b6 0xc146db84990e89 0x36dc15e874c9b6f 0x73c0cc84f5047e)) (q (w 0x36646e383430396 0x1a2c6e2873d1b4e 0x18fc32486910d6a 0x370c0698115022e) (w 0x4140808107050e 0x1d1215ec3fd085a 0xff464943438c4e 0xf0c1e58da889eb))) (q (q (w 0x1a4434986d10d6e 0x36cc00a801d1b56 0x10b4082810709ea 0xff420b84190672) (w 0xc7417b83529927 0xf2c3a689cd1b53 0x2abc0e78151046a 0x324c6d98015003a)) (q (w 0xff421681070832 0x370e0bb829e9927 0x37126e3c61d0f01 0x1924348868b070e) (w 0x324c06981170c7e 0x41c0808105057a 0xaf614383fd085a 0x40431d83c51599))))) (q (q (q (q (w 0x12ac6db4c938856 0x372625d873d0492 0x191c05dc0bb0581 0x176429986e50cde) (w 0x13e43a685850afa 0x92411f833f079e 0x10ac6e4873d0682 0x740e781cb041e)) (q (w 0x4146498aaf002a 0xaf41fe84170832 0x37046db874c8cdf 0x92411f85330d36) (w 0x1b84255873d0682 0x41c3378dab0d22 0x72c1078aaf0976 0x324c00a801d039e))) (q (q (w 0x106415e8105082e 0x12ac6d4466f87fa 0x19bc0e7823502a2 0x324c00a801d155e) (w 0x106408282bd020e 0xb5c6df466f87fa 0x365457a823f1b6f 0x129423f873d1b32)) (q (w 0x192431e86cf0dda 0xaf408280d3019a 0x4146494d958cde 0xff46ca84151927) (w 0x365633780d3057a 0x73a6ccc16d0e89 0x36646d482351b86 0x41c25284ab05ee)))) (q (q (q (w 0x45c06482bd1b2a 0xc442f942bd8cde 0x1e24410878a8cdf 0x72c64d81cc9b2b) (w 0x541cc863a9937 0xaf615e87369b53 0x1abc17181d9063d 0x1abe31f86490d6a)) (q (w 0xabc2d885ad0fb1 0xff46d984189b7f 0x29ae53582e49b67 0x13dc2fb4dc383da) (w 0xd0414a87389b93 0x7455781cf0e7a 0xff420c8db3002a 0x373606a87389b97))) (q (q (w 0x36ca6e5c2bd1b96 0x9cc6e14db39b9a 0xce439c8939052a 0x367c18e83529b87) (w 0x370c39c829505a6 0x72c0e78235041e 0x2abc20c8151003a 0x372c6d980d300ae)) (q (w 0xaf41fe842d020e 0xff464984189b67 0xaf46e64c939b66 0x15045834c939926) (w 0x35b417f85e71b87 0x1ce26b6c6270932 0x13e46d542bd857a 0x83c34d83cf0d22))))))))) (q (q (q (q (q (q (q (q (w 0x7b46e5c1cb039e 0x24e414a858504e6 0x7421581cf057a 0x34c02b8419020e) (w 0xff46d98c930002 0x24e61e585f6857b 0x1cda649c6491ad2 0x188c4234db3857a)) (q (w 0x1d3c3088bc09b9f 0x374628987469783 0x374e0dc80e1001d 0x374a6e8cdd10e7d) (w 0x2a642d882af149a 0x1b4c23f4dd384f6 0x1a826eac3630d8a 0x3b443c4dd78d1a))) (q (q (w 0x1a0c34c8dc490f3 0x375234cc4e30d42 0xff42168dd586f6 0x16c46e487949bb3) (w 0x9ec15482af0612 0x143c3ca4dc9832a 0x1e346e48779033a 0x37261fe842d0ed2)) (q (w 0x1a6c34883870355 0x377618889389bb7 0x372455f823f1bb6 0x740e781cb041e) (w 0xe46ec8361002a 0x10b46cf83fd085a 0xc1441c4dc987fa 0x1ce26ecc4790e9e)))) (q (q (q (w 0x2f063a2874d1782 0x1f226edc64b0219 0x37863d18ddf8a1e 0x2e625e0cdc91781) (w 0x1e743bc80ed04f6 0x6040e44de38ed2 0xd1419181d9042a 0x16242df85d315ea)) (q (w 0x1b2435984e30d1a 0xe1c05e86c10d96 0x379601c863b06c6 0x1a6a6f3c2d71b81) (w 0x1a446dbc6e11b6e 0x8fc12483871b56 0x740e781cb041e 0xdec6f24de9802a))) (q (q (w 0xe41fe8de31bd2 0x674463863a9bc7 0x1d22463cda90702 0xf2c39e8bf91ba2) (w 0x424463837b0786 0x10646e48bc11bc6 0xff42168039082e 0x1e225e0cdb30e36)) (q (w 0xd7417c892b1446 0x189c31787dc9447 0x2e82511c1731446 0x288c3e787cb05f2) (w 0x21fc6e787729447 0x288c3b7876b0eea 0x1a3c3468dc490ff 0x288e1b186c10d96))))) (q (q (q (q (w 0x90c5d0c5350ad9 0xf0c1e5887f1b8b 0x36ac11a86910dc2 0xce4511801d039e) (w 0x21fe01c847906f6 0xbe43c08dd30f91 0x16ec39c874d17de 0x2f436084e30b12)) (q (w 0x541cc8da906c6 0xe423c84f510fe 0x333227ac3fd085a 0x740e582a50796) (w 0xe40848da90c76 0x10b427a837b10ff 0x37643e844f587fa 0x11e43a687391042))) (q (q (w 0xbe4313835c9b93 0x13d627a8dc89b9f 0x1e2a6d0c3fd1b41 0xbdc5d18a991b8e) (w 0xce444080ed0292 0x1ddc5aa87669b8f 0x2ff25aacdc70ede 0x31841ad4dc7905e)) (q (w 0x5cc6e3861d06ba 0x371e39c8de118c3 0x18ec00e81cf046a 0x2d54084837b118e) (w 0x10b401c84791b42 0x2d526e4c4f507fa 0x36a408483cb139a 0x1c6c5e084f51b92)))) (q (q (q (w 0x105c20c84791b66 0x13d61fe842d0072 0x337443385790c6d 0x1ccc18284b908f2) (w 0x21e43bc457988f6 0xcfc6664bc18f36 0x37261e183cb098a 0x1e2a613cc270d3d)) (q (w 0xaec2c44dd190f2 0x16ec1e585f09ba7 0x15e62da85ed0af2 0x14bc12483c30ae9) (w 0x17146018cdd0e5e 0x1c8c18285790e6a 0x10b423d871f0e66 0x1954365457987fa))) (q (q (w 0x364232ac3631446 0x56432a8a23802a 0x37243f383c3098a 0x10b41bd887f0072) (w 0x2f043b44cdd87fa 0xdec23d887f19ba 0x2f062bc83fd085a 0x1e5c1e183cb14f1)) (q (w 0x1e742e28c030bd2 0x29e63b4879b060a 0x2fe43a688791b75 0x337623d83c30796) (w 0x36463d6850f0fb1 0x37263d3850f0fa5 0x30443d5850f0fad 0x2fe46c8cd911b92)))))) (q (q (q (q (q (w 0x42446383c30796 0x11ec01c847919ba 0x1f9c2878770918f 0x2f0453c88c70ed6) (w 0x11e46d9837b0af2 0x15e623d83fd085a 0x9b2463c32b0559 0xc6431281ff041a)) (q (w 0xafc6da835706a6 0x17c405081510612 0x19543a684c5199a 0x1f9c1e183cb0d66) (w 0xce401c83630d82 0xd4a32ac42d10fe 0xc2449c487f82ca 0x73c11a887f14f3))) (q (q (w 0xbdc32a8015003a 0x195639c842d0e36 0x365443fc27b0ff5 0x14d4375867c9783) (w 0x90c33ec56d02b6 0x5441ae8ac30496 0xf2c0e78235098a 0x36a431d801d0786)) (q (w 0x36cc17b8bc10212 0xff4216803908f2 0x2eea5e0c33908f6 0x1dd43bb8bbb8b8a) (w 0xdec32a871b1782 0xff42168db30af2 0x106427a847b08f2 0x2dba27ac3fd082e)))) (q (q (q (w 0xab22bccd731432 0x19562c585bb15ca 0x15ca50cc9a70559 0x2b625e0c3cb1b8a) (w 0x640e74ad98022 0x37742164ccd8022 0x376c57a4cdd87fa 0xe405b8ccd1b2b)) (q (w 0x1cf455f8cdd0c82 0xe427a80b71b66 0x225a6dac3fd085a 0x9ec4474dc58c22) (w 0x21f4670857a9b93 0x2eac30c82b30bfe 0x9ec2d683f702d6 0x1cd439086ff0e5e))) (q (q (w 0x37243f14ce18e56 0xe1c6df4dd98f12 0x1dea6dfc19504f6 0x59c30c884706f6) (w 0x36fc3c587810f0a 0x91c124819519c2 0x6466681cb046a 0x11e40648d8f0022)) (q (w 0x1cfa670c3fd085a 0x59c3a48619108e 0x1c6c3a7837b1bc2 0x33340e58249033a) (w 0x11e46c780110032 0x211e67083fd085a 0x13d46d98db50e7a 0x36fe6e887349b6b))))) (q (q (q (q (w 0x9246df8dc91b75 0x189c44d4dd19bb2 0x1f226ecc7810e42 0x16442cd85f7147a) (w 0x6744ee82990c4e 0xbe45598dd9054a 0x6541fe842d06f2 0xbdc54c878893bb)) (q (w 0xa1c27a80c91b3e 0x1d3251ec3fd085a 0x277451e82a50fd6 0x6466681cb046a) (w 0x3246d98d8f0022 0xa1c6da84f50826 0x28f601c864093bb 0x1a7a559c3fd085a))) (q (q (w 0x36cc38d4db58472 0x373e0b98dce9bb3 0x1054216801b1b19 0x363627a8db307fa) (w 0xa524eec9dd050e 0x251a6eec17905b6 0xa4c14a81cf0676 0x34826f0c015003a)) (q (w 0x37846494de381ae 0x2fc2649c4191bba 0x192434f8af505b6 0x277439c4de18c86) (w 0x5e40f6829493bb 0x37a619d89389bcb 0xe641c081ab0399 0x1a7c364869306c6)))) (q (q (q (w 0x37a449c83131ad2 0xa440bc873d157e 0xe455982750526 0x37a61fe8419085a) (w 0x10b401c81091b61 0x37a46f5c3fd0832 0x1a4c4cf8daa9bd3 0x83c606869f0f2e)) (q (w 0x160413982d303da 0xa540e781cb0f26 0x5464988490526 0x11e46f4800302f6) (w 0x10b401c84170832 0xe46904de987fa 0x348606b83fd085a 0x2204094837b1059))) (q (q (w 0x65c6f0482d8192 0xe44168abf11c6 0x33c06b83fd085a 0x27746f48de313ba) (w 0x10b401c8db31bb2 0x5ec6f5482d87fa 0x165c50c4de19092 0x150c2f387850b16)) (q (w 0x37a631385eb181a 0x26042fa869d136d 0xe1c2f385bb0b12 0xa440bc82d31bd2) (w 0x10b455982750526 0xff420b84790c4e 0x1a444cf81aa9303 0x7b4107869b1bd2))))))) (q (q (q (q (q (q (w 0x72c2c0827305a6 0x541498295039e 0x10b401c898102f6 0xff420b84790832) (w 0xe046d549819bc2 0x35c32049b78732 0x34844c04de98072 0x29605280669bd7)) (q (w 0x1b2c6f6c37b06c5 0x2af26f7c0d71872 0x5e43fe4abd862a 0x16ec2f34df184e2) (w 0x67435085891be7 0xb4c17281ed0392 0x11e455e8df1051e 0x37ac1388def082a))) (q (q (w 0x33c61c86430d56 0x36cc313898101ae 0x173c1fe842d0072 0x20b64ee882d0672) (w 0x1d124c0c54309dd 0x367c3a6482d905a 0xb924eec3fd085a 0x1aa46d584f7139a)) (q (w 0x379434f86470d26 0x72c0e78273041e 0x5ec00a8293052a 0xff420c842d0072) (w 0xb8418b869e8d53 0x20b44ee4deb8fd6 0x1a543f38daa905b 0x1a4c6d5466b8cd6)))) (q (q (q (w 0x4324eec69f070e 0x363c00880190cd6 0x2dc1fe842d0072 0x72c15289388cd7) (w 0x19ac6c780110032 0xff42168db309ea 0xadc2fa466b905a 0x36743564def8b82)) (q (w 0xa446f783cb06f6 0x5ec0bc8ab304ea 0x105c23d8419085a 0x1aa455946ad87fa) (w 0x1ab414982751926 0x378c1fe842d0072 0x1aa61fe842d0072 0xa9417281ed0391))) (q (q (w 0xa3c6f589390622 0x190c3558abd1be2 0x9c40848de101ae 0xe46d9866b0d52) (w 0x19ae41683fd085a 0x1e12354c3c30989 0x15c2356c78b1036 0x15c611d81cd0432)) (q (w 0x1902416c9b70c75 0x73a4dbc03902f6 0x9cc51e80151b2a 0x26de01c89b70526) (w 0x36c251ec5ad118d 0x1a444164ab382f6 0x10b401c84190c7e 0x83c4ee482d87fa))))) (q (q (q (q (w 0x72c0e78de51927 0xa4c139882d002a 0x10b401c84191566 0xe1c271482d87fa) (w 0x16241bd83630d82 0xff4559cdd50ba6 0x20b400182750522 0xff421684170832)) (q (w 0x16b4159482d89ea 0x367617f87789b2b 0x1e743e8882f178d 0x8ec34f482f8e6a) (w 0x9046da4db18486 0x36d646989ea8483 0x72a6f0c4990f45 0x1a7c120820f00ce))) (q (q (w 0xb645bb42418c86 0x2d565aa871a96ef 0x7326f4c0b71bd1 0x9040e440a5814a) (w 0x37a42164deb94a2 0x20b46d98d209bd3 0x37d605b86409a43 0x37de1fe842d0072)) (q (w 0x1c0c22c81711145 0x33843b7871f0ed6 0x6c6668415048e 0x19ac6d9837b1bee) (w 0xff4216882d0192 0x2d5439e41719a42 0x37dc00d841508f2 0xff4416866b1b66)))) (q (q (q (w 0x1a7a0b8c1711a42 0x20b60e48703832e 0x2312451c63b0831 0x11fc6cb4b55833a) (w 0x348615d86de99c3 0x21226cbc4990e99 0x228a6fbc0d702f6 0x37dc1fe8df986f6)) (q (w 0xb5457a882c9bf7 0x20b6138828f05b6 0x338632686d919c1 0xc3c34f4dfd87fa) (w 0x91c2c48345057e 0x334c5aa815d0d9a 0x9c441682dd02f2 0x1c0c0524b558cf6))) (q (q (w 0xf342c4808b0b7e 0x196432483c30d9a 0x84434f47038c86 0x16240e085bf119e) (w 0x5e41c386cd0e06 0x192432183fd04e2 0x9046f587029bff 0x37fc14782d905c2)) (q (w 0xff41388b5502be 0x37f4321867b0c92 0x36cc6fb8dfb06f6 0x1d22120c10b0212) (w 0x13d2381c74d1036 0xff421682411b1e 0x175a40dc1711b66 0xff46754deb8b02)))))) (q (q (q (q (q (w 0x211e42387389bfb 0x211c39e8dc70e35 0x333411a8db31bfa 0x6400881cb033a) (w 0x13d440d801b082a 0x5c4335842d0482 0x138c36e417187fa 0x1b0436382d5067a)) (q (w 0xf2c1b18291098a 0xc13a87e70786 0x104c1fe842d136e 0xe40848dfa8483) (w 0x37f41fe842d0482 0x36a468c42418826 0x1f9c36646c78c76 0x1ac417282bb0b12))) (q (q (w 0xa4c36586c902f2 0xc13a83630522 0x72c1398c928dbb 0x5ec6fb8de50526) (w 0x1b7431d8da90d8e 0x10b401c84130482 0xd12120cdfd07fa 0x20b40e6828d054a)) (q (w 0x369c0ac864100ce 0x2dc06b86490c86 0x19e1fe842d0072 0xcfc1478d7b0c81) (w 0x2bd46d3827305aa 0xe405b80d70c92 0x37f403383fd085a 0x19e1fe82410832)))) (q (q (q (w 0x22c0e180a318e1 0xafc0ed828f119e 0x9c42c486df1a42 0xf0c1e686cd1bea) (w 0x19ec32c86490fce 0x10b401c80b70c86 0x348415f8d828cb3 0x37d413885890dbe)) (q (w 0x19c3f386590d9a 0x2dc06b8c390c92 0x10b401c82410832 0x35c31d406787fa) (w 0x19c20b8415016e 0x37f41fe842d0072 0x19e6d9866b02e2 0x19c23d83c30981))) (q (q (w 0x19e0b883fd085a 0x1ddc3ba8c110ee5 0x6741bd8d908483 0x9240ca82411ba2) (w 0x640e781cb085a 0x36cc1fe8d8f0022 0x5c423d84790cd6 0xd7232cc06709ea)) (q (w 0x1cf417b871b02ca 0x73c11a8ac30482 0x9066c780110032 0xf0c1e5867d0989) (w 0x10b412082430496 0x363c0088019039e 0x19c27a8db307fa 0x5c423d84790cb2))))) (q (q (q (q (w 0x19c6c641718cd6 0x594474406782e2 0x16b443e8a5282e3 0x200c2f187850a86) (w 0x183c3e542418b8a 0x183c3a444f58c22 0x11e4251874d0482 0x291232cc3fd082e)) (q (w 0x188c335c2d3130e 0x213233ec537181a 0xd8a335c5370cd6 0x12943e846c78746) (w 0x19643f187df0cfa 0x105c20c847906be 0x15746da465987fa 0xe8c11a83d70af6))) (q (q (w 0x190401b8031039a 0x1cfc29b85c50856 0x35c3a4860f0a3a 0x11645ce467d819e) (w 0x196433e874c8dbb 0x2d3a32ccdb300ce 0x188c0b38cab160e 0x32843e8467d8932)) (q (w 0x1f8c3ef85370cfa 0x36cc21486590e6a 0x72a32cc0670946 0x19a33ec0370062) (w 0x196632c881b8956 0x1f2c3cb8c830f09 0x1e4a416c72f0fbe 0x362a423c6230c4a)))) (q (q (q (w 0x196403389878492 0x16b41958a768cb3 0x291652884fa936f 0x1cf430986270fa1) (w 0x367424c881e960f 0x31b25a7ca770b5a 0xc745a7873502e6 0x1f3a5a7c73d0e8a)) (q (w 0x1e6c39987891906 0x2c1c5a74b9d8fc6 0x1cea5a7c4a3173a 0xc7453b8b9d8b5a) (w 0x12c0e64a778e7a 0x128c53b8ca098db 0x36cc2148b4f0e9a 0x196640d865900ce))) (q (q (w 0x11fc36781090c79 0x2d3e084864294ef 0x37dc20b84a514ed 0x1b7a53bc3fd0216) (w 0x13fc3508589057e 0x162236fc271119e 0x70c350828f1a42 0x33841d186df033a)) (q (w 0x9c41e483c5079e 0x31c61fe80cf1872 0x67467d85ef09fd 0x29dc2558c709927) (w 0x19640858df700ce 0x29de2ad8d008cb3 0x196603384a50cb1 0x1b94638cd8b0a65)))))))) (q (q (q (q (q (q (q (w 0x3774373863d046e 0xa4413a829502f6 0x1b9411b864699c3 0xc401b8533039a) (w 0x33841e283cf17f2 0xa442c082730bb2 0x1902670c2dd1bba 0x70c1d14d0184ea)) (q (w 0x1b2c350836309fe 0x71c0e1821e9a33 0x138c0cc84fe9a43 0x34841d183630d82) (w 0x346435e86a503ba 0xf141e883cf0956 0xb642e98ab30b12 0x3404149829102f2))) (q (q (w 0x106420b8ce108f6 0x36c463346bd87fa 0xd8c36486c50dda 0xc401b83a3039a) (w 0x9cc14483c9078a 0xa2633e81790b02 0x13fc1b186c90d99 0xf3c01880370746)) (q (w 0x174c5598589078a 0x11ec35e82890522 0xa261fe8419082e 0xb8410789dd1b95) (w 0x72c0e7858504e6 0x5ec00a8293052a 0xff420c82890002 0x1af633e86408513)))) (q (q (q (w 0xa2e06780d70516 0x1af606780d70d79 0x1772145c28b0511 0x220436e49dd98e2) (w 0x1b7639187930f1a 0x22062d6832b0c09 0x1e0a633cde30511 0xc7444086050b52)) (q (w 0x14cc2ee46dd8dba 0x16242df8db118e3 0x1b2436284e30dda 0x73427f83630d82) (w 0xf3c01880370746 0x104c06b83c9078a 0xff433e828d02f2 0x1964144828b18ce))) (q (q (w 0xe82271cdb300ce 0xd1a1c1c38300a6 0x19fc35c815d0646 0x1ba233ec6a303be) (w 0x1624633c5330d3a 0x8dc33e85bf1b82 0xdc0e684ff048e 0xf3c2558bf90062)) (q (w 0x11ec1fe83c9078a 0x162463385d899c3 0x1e4c30d888098cf 0x186436e48818f02) (w 0x20b463385bb1102 0x1a7c0ee8d608dbb 0x162434e86b70ce2 0x1b742b6823b0ba2))))) (q (q (q (q (w 0xdc41781cd09fe 0xf141e784ab0062 0x378c1c18ce10792 0x11ec35e8179051a) (w 0x33c14584e3082a 0x128c6d982890192 0xa261fe865900ce 0xf141e7864d1a31)) (q (w 0x174c55985890212 0x1064424829108f6 0x9c40858df7082e 0x844052428b87fa) (w 0x22c6248197119e 0x22e31e865702f2 0x16fc04585d3051d 0x57c4e186a10b12))) (q (q (w 0xf441e7839f16aa 0x11ec20983c9078a 0x19dc32186491872 0x42c14580cf0c7a) (w 0x22e6fb83fd04e2 0xa3c0bc81c713b9 0x8440e440a584e2 0xb843518197119e)) (q (w 0x16242df80a5051a 0xd8c1d189c30d42 0x10541e483c5079e 0x192436586ef0116) (w 0x36cc14580cf1872 0x42c6fb865900ce 0x22e14483fd04e2 0x1a2a052c6230e91)))) (q (q (q (w 0x326c0afc3630d92 0xf1401880370746 0x1e12144c0010792 0x1c6a145c7810c46) (w 0x1d3439c873b10f2 0x321a271c08b1b66 0x195e17885a90abe 0x17142f388030fa6)) (q (w 0x196440187ca8cb3 0x1f7a32cc5c509ea 0x261c32c87d90a16 0x128c1e483cf1386) (w 0x195c3ca46598956 0x195e3a788211072 0x195c3e888210f25 0x128c1e483cf1386))) (q (q (w 0x11e439c86590956 0x195e3a683fd082e 0x19663b8850b0ee5 0x1f443ce817313d9) (w 0xd5a35bcb070e6a 0x18fa35ec173136a 0x22c39c46dd8216 0x20be1248574905b)) (q (w 0x15242c28ab50c0d 0x22060ce89c309fa 0x6c4dac08b194d 0x125424283b293bb) (w 0x138c4ee8656892b 0x36f24eec0670116 0xff420a8479130e 0x261e416806713ba)))))) (q (q (q (q (q (w 0x1d324eec01b194d 0x261e03384ab130e 0x1ce235bc6b70eed 0x1adc39e8ab39042) (w 0x277420a84790192 0x138c15e80670cae 0x22c2e7898707fa 0x6fc03384ab037e)) (q (w 0x195e13b858889c7 0x138a583cad9192d 0x138e0df8067094a 0x19a5aac1bf1369) (w 0x326a64bc1bf094a 0x197c34480370062 0x366002800101b2 0x646d58ddb0d2d))) (q (q (w 0x3646fa80030022 0x197e0df82bd0116 0x1f2a344c01b16aa 0x318434bc7c90a16) (w 0x3186285872c96ab 0x1a925aacb550e5e 0x162435086750176 0x90c2b685d10baa)) (q (w 0x2ec5aa86588177 0x65c15182a50e7a 0x329c6668ad9046a 0x105464b82bd0116) (w 0x1a241cf84ab079e 0x6fc03383c9078a 0x138c3a683fd0cbe 0x17462df86568177)))) (q (q (q (w 0x28f232bc81d0e35 0xbdc54c465984f6 0x19d643f873a8cbf 0x1cf433a865f0e41) (w 0x6fc04582bd0e72 0xaf4583465f8192 0x42408581bf0116 0x2ee32f80bb033a)) (q (w 0x20c232fc23506a5 0x494094804b0746 0xf1407681650ceb 0x6fc63280670792) (w 0x118a344c0bb0e7a 0x5b426d84d9075a 0x1a2439587350c3a 0xaf42da84290822))) (q (q (w 0x1cf40df80670946 0xff420b847918ca 0x6fc41640bb8176 0x2ee271874d0176) (w 0x2ee05d81bf1035 0x6fc15e808b19e1 0x4346db8666875b 0x43611b823f0492)) (q (w 0x3641d68003199a 0x2ec0df82bd0116 0x22c4ee841481b3 0xeb60df83fd01b2) (w 0x138e0df89b501b1 0xb5c2e98d070d3d 0x57433f8af48d13 0x1a2463383470b7e))))) (q (q (q (q (w 0x674151c2a3054a 0x8dc11f82470492 0xeb42718ccd15b2 0x2ec0df82bd07fa) (w 0xd2206cc0d9192e 0x18410a83ad82ba 0x1b240c083630392 0x1b3411b868d0d02)) (q (w 0xb7c34c86890d42 0xeb2271c5d30b12 0xc8c1d18061038a 0x1b2c33f86b906c6) (w 0x66435286a303be 0x190405e84e309fe 0xa241e483c5079e 0x19f21d6c2df05ae))) (q (q (w 0xd8a271c237048e 0x19fc364815d00c2 0x7240e681810d16 0x19f410a8c268cfb) (w 0x16fc27183450696 0x5741a544e398ce 0xe8c03081c50cfb 0x1bb434086c906c6)) (q (w 0x15f42ec85330dde 0x71627184f909fe 0x19fc1b18d7502b9 0xc8c35a86bb0d86) (w 0x76411f83450696 0x190405e81c503b6 0xf241e283cf17f2 0xaf404583ad0512)))) (q (q (q (w 0x105c63280670832 0x6fc05d83fd01b2 0x5408681ce817b 0x10641448003003a) (w 0x19c04580bb01b2 0x4361fe81bf057a 0x19c08684ab0179 0xc3c35140bd837e)) (q (w 0x334c1a482df021b 0x1842e8815d15ea 0x192464c86790d9a 0x22c14488a30dba) (w 0xf2408483cf1386 0xaf406c8c650832 0xff40df80bb00ce 0x91c151408b817a))) (q (q (w 0x73c0e58237047e 0x2fe4045801d002a 0xf241e283cf1386 0xff420b8c650832) (w 0x19c06c80bb017a 0x261a045c1bf057a 0x19c05d808b094a 0x283467a4067837e)) (q (w 0x2ee06a84168117 0x26e205ec7690e46 0x18741ad835704a6 0x42c61c40d98656) (w 0xa6c4f485dc82bb 0x7165d6818905a6 0x20346ec80c917d1 0xa8e6e6871a8513))))))) (q (q (q (q (q (q (w 0xd5c1ae825b064d 0x203414482a2857b 0xc8e03387368513 0x19d21d6cc4f19cd) (w 0x12940b283c9078a 0x1cf440682890192 0x16b443e8a428513 0xc9c422835a89c7)) (q (w 0xaf417e82ed0ba3 0x32440646758c26 0x1a660b286748d13 0x211236ec2e91089) (w 0x206e1ae8357064a 0xbb451b884513c5 0x9f437c42ed9036 0x354390481b8b22))) (q (q (w 0xeb2418c767105b 0xb7408580cf04e2 0x21fe5568c30875b 0x1e224c3c2dd0bb9) (w 0x54463741c5838a 0x27762c0828e936b 0x23b639988ed0e3d 0x32403381c50ea5)) (q (w 0xff420a835f101a 0x105400d8287194e 0x1e0a0e2c80d07fa 0xf241e784f90a22) (w 0x1d9c16e85db0afa 0xa240e280670ea6 0xff41d6841693c7 0x71403389e30e72)))) (q (q (q (w 0x7ac1a243ad8512 0x1b324f1c28f19ce 0x170c34f85890342 0xa944f182d505b6) (w 0xff41e483cf0dbe 0x9c4324864300ce 0xb5416d86a28b87 0x57408585c28d9b)) (q (w 0xeb43c48775019e 0x71420b84150036 0x1d920e2c3fd0512 0x203406480671732) (w 0x32461481c504f6 0x1dba1d6c1c5101a 0x1cb22e1c72b01aa 0xf241e784f90a22))) (q (q (w 0xeb414488ed0afa 0xe8c31d46df9bb2 0xf241e28117020a 0x105400d86df019a) (w 0x176a36fc80d07fa 0xeb439c48ed93ba 0xc436486c6875b 0xf241e2817f0d16)) (q (w 0x378c2c08c4f051e 0x44c1d682dd0bb6 0x203420a801b0dbe 0xa84144806707fa) (w 0x1a2461441c5838a 0x7160e2874c875b 0x1a260c4881b0535 0x1a244fb85e109dd))))) (q (q (q (q (w 0x1d3c19c8189175a 0xd7c06484a30646 0xa241fe8417082a 0x16b404545e1838a) (w 0x24dc1788ca10b8a 0x10a440680c90532 0x2e3a045c27b0946 0x1d943ae8611027a)) (q (w 0xeb413d806707fa 0x71425185e10116 0x22c15184168117 0x14743a4413d87fa) (w 0x1ce22f0c73f075b 0x934032408b8116 0x19440338d8b1932 0x1a26067810b0c7a))) (q (q (w 0x1d142e784990e05 0x33c31d868909ea 0x129439d808b0216 0x105c20a801b038a) (w 0x4f408983fd0512 0x58c380408b8e9e 0xa26292873e827b 0x365c27ac8d3103d)) (q (w 0x184452983310b9e 0x12943a286898b5a 0x1d3c04581c50946 0x7160c4890e8117) (w 0x23f438d46c7860a 0x1c0e637875c8dbf 0x4940258c990e7d 0x3b4381832312ea)))) (q (q (q (w 0x19c2da84290822 0x1b7c25287039106 0x206e5cd8a248dbf 0x21724f1c87d166d) (w 0x2176198887d125a 0x223a36fc81b0dbd 0x1b7c39c481b8362 0xbac17d85d08dbf)) (q (w 0x13d215ec61d057a 0x745a744f58c22 0x9c40ae82930832 0xa8a2e8c3fd0216) (w 0x12943a242a3850e 0x1b642e886d2911f 0x5b439e45d188fe 0x27de06c873c93d3))) (q (q (w 0x1cec6ec888f13d2 0x18f40fa893a94a7 0xa542c0801d0bb2 0x4140808d330522) (w 0x1c6c54cc06701aa 0x294e36f8a5305ba 0x9cc05181ed05c9 0xa54358868102c2)) (q (w 0x5c36c811d0526 0xf4423f8015003a 0x3546d28419078a 0x12e436f808b07fa) (w 0x6a410f4017911e 0xcf416d868f0c8e 0x1b3c13984f90682 0xa541e483d1079e)))))) (q (q (q (q (q (w 0x11fc08e82930db6 0x369400a801d0002 0x1c6c06a8419002e 0x22c03383fd14a6) (w 0x5e44784b90dbe 0x6a63a982bd0ef1 0x6a44fb8c830ea9 0x1e520d4c4b91106)) (q (w 0x19c0d443d18a22 0x1dea0d4c88f002e 0x32420989751aca 0x1a3e287877a8d03) (w 0xc427c83a30f06 0x10641488c430b0a 0xf241e283cf0d02 0x5c0b3811307fa))) (q (q (w 0x22c0338753111e 0x1a060d486df05ba 0xf3c12286eb1741 0x1ab423f8d8b0daa) (w 0x136c1eb878908f2 0x128c34087890c22 0x6a40b384b908f2 0x1a06045888f002e)) (q (w 0x104c4ba8d650e7d 0x13e43a346ad8192 0xa4413785851836 0xf241e787370d5a) (w 0x223c00b816700ce 0x1b7c16e808b0d02 0x1a243a640178352 0x223c2518681002e)))) (q (q (q (w 0x1de433a8788802f 0x106400e863a8353 0x25d433ac0c91092 0xb8449d4681872a) (w 0xd8462188490c7a 0x1a0439f8d650826 0xff408580670212 0x5c083871b02ce)) (q (w 0xc8c447808b0dbe 0x7cc0f580a28d03 0x22c34085d08d13 0x1b7c00b888f0972) (w 0x5b417640178e9e 0xe46a986408117 0x105421684c30036 0xbb61fe880d016e))) (q (q (w 0x1d3441086c70ef1 0x174623d84791bb2 0x17443b48bbb0ee9 0x1746176847b08f2) (w 0x1c7c39986c70e41 0x55c35446419bb2 0x174421686410d03 0x5c1fe82ed08f6)) (q (w 0x174612d8b7485db 0x544195864191b6 0x37646328b111062 0x96c46d46ad850e) (w 0x236a363c32b06aa 0xcac30986c705fa 0x1ab405d87210e66 0xa1c6ec83fd017a))))) (q (q (q (q (w 0x10b40a886a8817b 0xc7432046ad87fa 0x376435681a90e7a 0x5c17680bd08f6) (w 0xdec2928724817b 0x5c1fe842d1bb2 0xff405e842d0d02 0x41c38d40bd802e)) (q (w 0x117a05ec0bd0353 0x494094803f0fe6 0xa0c20b80c902ca 0x16b419588c70552) (w 0x10a420887530eaa 0x19c25c85b507fa 0x3244da84c285db 0x16d42148411101a))) (q (q (w 0x21f446d46418972 0xbb632082ec8d5b 0x1d543b181650699 0x5942e846c78ea6) (w 0x1a643c4832b0d5a 0x202a2e8c0670d8e 0x1b6e56087970a7a 0x58c26283e70e0d)) (q (w 0x7fc0eb46df82a2 0x3c0d885e9040a 0xc1c09280eb01be 0x117c06f812883ff) (w 0x1f40398085001e 0x1ab436d86df03fe 0x12e42da84290822 0x17443cd87790b8a)))) (q (q (q (w 0xbb423c847b0d8e 0x7445141ff80ce 0x21433a8124840b 0xdec3d542ed872a) (w 0x10b46b7877505da 0x424085869902ca 0x16d41fe84290822 0xc8c320847b0972)) (q (w 0x1cf400b80bd03fe 0x6c1cb863a83ff 0x20342608415016e 0xbb61fe842d0072) (w 0xbb42e8c47b0e99 0x5644824641802e 0x11e460887488ceb 0xbb6320801705da))) (q (q (w 0x149422f8cc90e11 0x12e42da84290822 0x2f41fe842d06f6 0x7fc17686750646) (w 0x2e6c35640bd802e 0x6a439c8dd90e76 0xbb613d881a83ff 0x7fc05e87030e71)) (q (w 0x190616e8a9883ff 0x378a34cc0bd0e89 0x746fc46ad8226 0xa4414a841904ea) (w 0x28c33e46c787fa 0x339c03581f303d6 0xa3c1e183cd06f6 0x194c33c86ad04e2)))))))))) (q (q (q (q (w 0x1b1c05b80d70c7e 0xe4089806705ba 0x1064102829283e7 0x1cec6cc80d8879b) (w 0x1a646ec80bd0e7a 0x378c36340d98352 0x190601c82dd0c82 0x378a33ec4af11cd)) (q (w 0x1ab6216803901aa 0x1b1e0ff801707fa 0x1f5a36dc2d31071 0x13ec3a346df8a22) (w 0xacc2a481950366 0x9bc2d6887d169a 0x1c0e1e685430b0a 0x1dd61c085110e8d))) (q (q (w 0x1d34308880b0e06 0x10b432080391bb2 0x4041fe841708f2 0x364363871b0e76) (w 0x6a400b81ff0d32 0x59c15e873c81b3 0x36434c80670e6e 0x25d43ba873e8c83)) (q (w 0x220c06480670e6e 0x5c34c83fd085a 0xa52363c0d9017a 0x309439f4205840a) (w 0x11e436d8c428e07 0x44c38183810dbe 0xff420c84170072 0x10b40f988830646)))) (w 0x2f434c80d9002e 0x7fc32083fd0d8e 0x178e9e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,69277353435221),(15,8117540273316546420869),(17,103366240837765),(20,810742502202318997),(21,990910679573217413),(51,66526292647977),(60,92918531629193),(69,9445872500153026797737),(71,477901076598062975933941399685),(82,141304224555120),(86,7674638250120938897544),(93,414377900465627161),(97,100067639189659),(134,14905261980171605827628),(153,1126021967399051411),(158,10805780496),(164,990898033041555609),(166,8117549280517546090629),(174,15089828512194930057237),(175,161083285872644),(184,1153054008711504025),(201,55313042283370591749333065),(212,10201260087),(221,631423777755100320911433457798),(226,103366375415977),(238,1432213955031851062),(239,220455974060076),(249,3103518190942075129997240587264053),(253,8855301943827497287845),(258,1724207860240045462391212921208838),(267,30239925592079),(269,8117540287063462060180),(272,1035925232349929606),(288,77380661434346625332805686),(296,33852284393686771224117264),(322,900799097895395409),(324,1384520),(325,9482765964655509372982),(337,83568588398613),(340,12752183462),(344,12148121733),(348,33539064520742),(350,1148541612990996640),(354,8117549265121833009292),(357,8523413691030601826471),(358,968391031027835033),(359,9445881518899099820187),(372,106115422920873),(374,1148518522441506951),(376,139100905971886),(398,106115690905654),(400,140202699579596),(401,92367097618517),(403,140200686117036),(417,141304224292960),(422,1148557006153900192),(424,69521204589670400959856808),(439,990910679573143685),(449,391853304319385607),(470,1646704),(486,210474592314386611514491682822),(488,105564458500160),(489,8523538447),(490,4685968442364122497094),(500,123709689569481),(505,77380144799411771899830473),(508,594278926082371302174263197832),(513,1801487135586017298),(519,972883634532065416),(536,122060287959238),(539,7969952822025367224453),(586,16980386013),(625,9445881516150320717996),(629,972894631594598548),(630,140754468642997),(634,1148557008301686958),(674,1017926228882333860),(692,38388007008284184792236081),(696,4169450593401734242312),(700,824228558381310046),(737,8264952076524132671509),(744,138544975421525),(752,917576),(771,1153061708313116862),(772,1368207),(797,324297107529842692),(798,213856219611140),(799,216055242866692),(801,218254266122244),(802,414377898519330836),(803,213858904293420),(804,222652312633348),(805,3318039),(806,224851335888900),(807,12147925126),(810,1130504123730354270),(811,106113677393944),(812,140200686051509),(814,3252501),(815,869299194304921649),(816,3318037),(817,3350805),(818,3186967),(820,3252503),(821,77380587593326033843429396),(822,9371635122109512581172),(823,572024230267854903),(826,508960090515578897),(830,1148557009107034335),(831,3318049),(832,436900845666705433),(834,3219749),(835,3252517),(836,2951681734118866010120),(838,3350821),(839,127005807411254),(841,3252519),(842,3285287),(843,123152819339360),(845,216057927548972),(846,26643054691),(847,217707194990636),(848,27381252195),(849,222105241501740),(850,224854020571180),(851,167679415926828),(852,53332622762016),(854,28412966877263662995120149),(855,2555742085427971425037309714677764),(856,3350845),(857,3187007),(859,628950009975867557095984758808),(862,633902377437019264621860823188),(863,127006345191596),(865,3219781),(866,3252549),(868,3318085),(870,1819489987679658030),(872,3219805),(875,3318109),(878,106115020234921),(880,3219821),(881,18135842856281024290144260),(883,18135842856281025699545094),(885,3285357),(888,140202833862860),(889,9445872513899875238061),(890,99517144924307),(891,140200014921900),(892,633902378470275642222282490038),(893,508942496181780497),(894,824258248953725061),(950,84122639433780),(954,92914571616327),(980,977347096280104984),(993,1121515609998917656),(998,1148557007965921468),(1010,463922444504809545),(1011,56631359103058),(1012,135252682399925),(1013,69827377741886),(1014,779213455983067284),(1015,563009333223923780),(1016,4685936917166730846270),(1018,110511187443849),(1019,382838957635182617),(1020,382838957366747161),(1021,106115020243097),(1022,2576009637332894140240437096529924),(1023,572024230469492798),(1024,1153061708313116883),(1025,1153060609606951132),(1026,1153060609002791125),(1027,117107988676740),(1028,77380587570808037050065044),(1029,1153061709319864540),(1030,50583374045204),(1031,1148539965267435730),(1032,1148557009912430812),(1033,1067452076055724084),(1034,1121515614495309896),(1035,8302025742199402438809),(1036,1157562001888608320),(1038,106113677860960),(1039,1153061709319733436),(1041,77077323035185857238147232),(1042,977365238222078024),(1043,110511120121880),(1044,1040449725517078681),(1045,968384434159108228),(1046,6715299436706505596949),(1047,508966136890007593),(1049,1153061709319864508),(1050,999917878962102407),(1051,572024229194113079),(1052,1148557008301686972),(1053,10805780544),(1054,32989040255012),(1055,10268876852),(1056,135802303979668),(1057,387322763301404676),(1058,106115355779241),(1059,1157564208629153856),(1060,30240126828564),(1061,7379386762146062336052),(1062,1153060609002799292),(1063,8855126288044705611828),(1064,140754200305879),(1065,968374537145360519),(1066,140754200232119),(1067,12617949331),(1068,117110606307475),(1069,117110136283270),(1070,9408699765738161119380),(1071,9445872513898734166197),(1072,990910679707459732),(1073,140200484724914),(1074,104465886945415),(1075,1153060609606779061),(1076,9445872497403912134830),(1077,105007722922016),(1078,1139529467276443801),(1079,1810645),(1080,105015844151461),(1081,1153060609002676412),(1082,972894631259349139),(1083,1107986124788252804),(1084,139100503318681),(1085,104465886994601),(1086,140200551833772),(1087,10847149439983603335208),(1088,77380661294669605875671081),(1089,10805780576),(1090,47834460618772),(1091,1013428127148482695),(1092,1013428673683030152),(1093,9076798002144061350054),(1094,1139534415481462938),(1096,2072797),(1097,382843355748802580),(1098,140204444418241),(1099,1153060609606820021),(1100,118209782366374),(1101,1153060605781213337),(1102,14631477445),(1103,959382182840967316),(1104,117108257235078),(1105,25692699257109127823933444),(1106,508942496181854240),(1107,88515048603696),(1108,69827377725500),(1109,571992890495336480),(1110,1139529467276443853),(1111,990911779286196434),(1112,571992890495352870),(1113,869298093920936096),(1114,84122639843460),(1115,10268876934),(1116,572025878327337013),(1117,972888031169290373),(1118,45633759518740),(1119,38387195238940657437827113),(1120,9445881522749001547998),(1121,900803498021822473),(1122,2089249138005804045390101610545156),(1124,959382182504931349),(1125,100617461989524),(1126,572010484829143110),(1127,34088551882790),(1128,7674768860557446594696),(1129,16980091054),(1130,136901949841589),(1131,572010484829167686),(1132,138001528119390),(1134,139100503318661),(1135,51682885673030),(1136,69827377856604),(1137,571992890495377446),(1138,9335160511064878760114),(1139,16980484314),(1140,1153054008711504032),(1141,382851601616109593),(1142,563000534983155748),(1143,508960090381426720),(1144,562985691710398496),(1145,140204578291884),(1146,4612122903328927907865),(1147,508942494772543496),(1148,508960089106333704),(1149,4169401049959085973529),(1150,12214525977),(1151,7342313101425507639321),(1152,563017031214440493),(1153,508960090515644448),(1154,508960090515308561),(1155,1153027620096827559),(1156,138001393885276),(1157,504463085541900332),(1158,9445881489758954578080),(1159,103366375415972),(1160,103366240927878),(1161,382836208453320729),(1162,7121298999746523037841),(1163,103366375415981),(1164,436899746289025041),(1165,67623992074260),(1166,4612100396326712680473),(1167,32989040254996),(1168,562985691240636436),(1169,508960089106333764),(1170,495452588020785190),(1171,563009333223923732),(1172,328801260268757017),(1173,106115557138606),(1174,12685058222),(1175,68725651431484),(1176,563003285440069692),(1177,382843355278901268),(1178,382835107532316680),(1179,99517749108884),(1180,69825297178686),(1181,1747420847360221188),(1182,1623493642813708484612),(1183,105559626096665),(1184,8117414157133011886213),(1185,1139548159443697837),(1186,108307600261140),(1187,69825297104947),(1188,1751930493294755844),(1189,108308070047826),(1190,122606351818844),(1191,141304224751680),(1192,14462535618802949210158),(1193,141304224751742),(1194,9445881522749001547966),(1195,14361747481),(1196,238708374114467845),(1197,16980353237),(1198,572010484829126688),(1199,563000534983155732),(1200,131954817900625),(1201,135252682399795),(1202,990910679572709509),(1203,1013430876733325513),(1204,66498779337643682792120370),(1205,9371909852130196578344),(1206,9224480046622218576019),(1207,999917878962200759),(1208,1108009767241474203),(1209,563017031214342189),(1210,8301940149613870915732),(1211,79171347292193),(1212,131947905556553),(1213,508960090515800137),(1214,139644487065687),(1215,99517748904069),(1216,1139534963693428900),(1217,9445746397715198877729),(1218,140202699579488),(1219,563009333223759925),(1220,990910679572709445),(1221,130299712094256),(1222,972895731307806868),(1223,328789163828887577),(1224,60480052420678),(1225,4685981958109867147281),(1226,9445872513896586584242),(1227,9445872513348709875893),(1228,9445881489759289999505),(1229,1153060604975915181),(1230,508946894765039624),(1231,572024230469492830),(1232,1153058410315129045),(1233,9372026958920956649640),(1234,139650863194285),(1235,106115691372716),(1236,77077544414117043620905126),(1237,633897844481704544924962390160),(1238,136904298913985),(1239,1153027620231110816),(1240,8523409192380991725769),(1241,972895730301067411),(1243,1148557008100139191),(1244,12953559214),(1245,1153045212618424494),(1246,1107994922022486151),(1247,463922444504735782),(1248,9445602263833748177041),(1249,495452588557656105),(1250,972869339471618183),(1251,1153027619761291424),(1252,67627347927110),(1253,77380587521266241387438240),(1254,69827377872990),(1255,9445746396066469306528),(1256,118757994471557),(1257,972894630654935133),(1258,103366241058969),(1259,508946894630821896),(1260,77380513828852892863684768),(1261,138001327235220),(1262,67623992074276),(1263,1139543209829392544),(1264,1153060609606820028),(1265,77078097622773475076047017),(1266,1148524020133937318),(1267,1108009218291196117),(1268,15100813376),(1269,1153060609606951100),(1270,9445872482560035258516),(1271,1139534413736370321),(1272,572025879736934494),(1273,124807187701924),(1274,108307264643080),(1276,77380661420849018577494191),(1277,77380587521266241387331744),(1278,360328106927792145),(1279,9445818439364641202336),(1280,127005875388551),(1281,138004548583588),(1282,9372026932528314458153),(1283,68009493737162027396350088),(1284,4685981958110806876198),(1285,9372053980518184034452),(1286,1108016912255041711),(1287,9445881522745175892149),(1288,135252212621487),(1289,127006345191605),(1290,1148541614534877394),(1291,12282282047),(1292,1107991623487602860),(1293,572019282331623472),(1294,9408965512753543889007),(1295,1080943079768596521),(1296,1107986125593821247),(1297,37936372719621),(1298,140200014946476),(1299,76472675504764283819761758),(1300,9445872497403912102053),(1301,9408947495607329104049),(1302,1121520016770474167),(1303,6494006103054195196039),(1304,136899399041048),(1305,8855337958878606925848),(1306,9335065929974743187604),(1307,139101174472878),(1308,544757998046121431976292982854),(1309,9445881518900173586611),(1310,140200686051506),(1311,8855301925678172479529),(1312,69827377872958),(1313,77380661402831873436532908),(1314,272377942098461808596523040772),(1315,131400163344446),(1316,4169401060404647960601),(1317,7047444454062500708488),(1318,103366241173637),(1319,508960089106317320),(1320,31131979875570177766735876),(1322,91812442480676),(1323,106115355779217),(1324,218256749305860),(1325,869298093987987519),(1326,1130538760897487046),(1327,283757016315666440),(1328,508942496047636512),(1329,212944427136656475319624056836),(1330,387339255975821316),(1331,77380661434356521609445591),(1332,1153060607593251003),(1333,4575080794195117850668),(1334,4575067281746565644332),(1335,378330957410779140),(1336,463924642386993193),(1337,1139529467276443829),(1338,69822679752751),(1339,9445881521099398504638),(1340,105011884048455),(1341,12953329680),(1342,563003285440167968),(1343,2361457992901419450412),(1344,175375997321260),(1345,4648867771589467684908),(1346,4648867771589669011500),(1347,990910679573217301),(1348,9445602263833278414911),(1349,990910129817329812),(1350,68725651243067),(1351,9408965508355497582782),(1352,69827176046639),(1353,69825296998447),(1354,1148557009039663292),(1355,1040453574143418569),(1357,9076798001594171539657),(1358,1108007568553976009),(1359,9408979020803647135934),(1360,1139542110049312935),(1361,9408924967160811806901),(1362,463909248687333417),(1363,247725470584791078),(1364,68725651152941),(1365,68725651284027),(1366,6913015815),(1367,382828510462550021),(1368,56631426277449),(1369,1148557007965921332),(1370,105007051849766),(1371,9482446177196128600118),(1372,787368252881775604444546121774),(1373,463893304023654407),(1374,69825297080375),(1375,69825297129531),(1377,1157494381789184064),(1378,9445881516150925017278),(1379,990910129817288852),(1380,103908211408928),(1381,1153060609606778989),(1382,360328107062009881),(1383,69827176439840),(1384,572025876515348512),(1385,53331213467656),(1386,328785314934104084),(1387,436889300592959505),(1388,22542538678277),(1389,5172638446277990141194655717916862),(1390,118210252169397),(1391,122604070346814),(1392,77077913200375332196450464),(1393,990910129817288885),(1394,105011884277854),(1395,118761684983879),(1396,69827176439870),(1397,69826370846779),(1398,16980353108),(1399,9408979020803646873781),(1400,1148557009375428796),(1401,1107989974220161063),(1402,1819489987478298665),(1403,1148557009375109293),(1404,4648863265240792809516),(1405,999917878962176183),(1406,7969961829224622252167),(1407,1108007568553976006),(1408,9408947495606255362220),(1409,117110941868213),(1410,463901000940683272),(1412,122060287959111),(1413,1153060609002537147),(1414,1121517267924459668),(1415,1148557009912430780),(1416,563003286044188704),(1417,132504104681649),(1418,138000857333908),(1419,1108007568553951303),(1420,9297978721614351212598),(1421,106115020128404),(1422,562985690770808864),(1423,1040453574210543817),(1424,463901001410486308),(1425,77380661420849021933371614),(1426,1040453574210543748),(1427,8117490733720645304465),(1428,9445881522748665798861),(1429,117110136520878),(1430,53331213451296),(1431,4132561604457372418052),(1432,463906499438460975),(1433,2140070035821533798404),(1434,6913015889),(1435,9076653868811560542377),(1436,1148538315999994054),(1437,5172623582532897679568312717508646),(1438,563017030878896181),(1439,140754200223897),(1440,436900845800595473),(1441,571992890830938144),(1442,12752183335),(1443,1139547611433017560),(1444,140204444491929),(1445,905307647540011140),(1446,9445881522748464226476),(1448,1139547610023387289),(1449,9335065929974743072916),(1451,1148550411634352305),(1452,126457260597385),(1453,74357424381469331744686217),(1454,74356907723996135383269511),(1455,1153060609606516909),(1456,9408979019154983493822),(1457,7969714099905478402181),(1458,1139547611432943809),(1459,972895730301067430),(1460,74357424381469331744686214),(1461,9187514495383337762963),(1462,62129319985225),(1463,572019281996005438),(1464,9445881489759759859872),(1465,7121298999746791473297),(1467,68723436593188),(1468,76472675617387814373859476),(1469,1153060609606516901),(1470,1108004270019092678),(1471,123709353959572),(1472,140204712829121),(1473,69826572435539),(1474,224855966556164),(1475,69826572378185),(1476,990910679573217349),(1477,120960709206217),(1478,1148557009912316094),(1479,9445881505702342967468),(1480,1013430876867567764),(1481,508946894630887441),(1482,9445872506202488479932),(1483,508946894765105169),(1486,17114783798),(1487,77380144799411771564171424),(1489,77378373745324965554774164),(1490,1126035162276708530),(1491,75263934305763913476087968),(1492,9335178538107838931125),(1493,77077913344508114605703313),(1494,103366241099924),(1495,66498963782546636447826053),(1496,1040450275608510662),(1497,1153060608667254977),(1498,1153060609002799297),(1499,9445872508949119705241),(1500,1153060609606779073),(1501,140204712886465),(1502,1139548160517644476),(1503,140204712665261),(1504,13429788194142123778089),(1505,1139548159443837116),(1506,1139548161390158005),(1507,1013428676367425684),(1508,136904097587413),(1509,972894631594926228),(1510,118760209064084),(1511,436884902143926289),(1512,4686035998007800373303),(1513,4686022496006085025847),(1514,8302007727800557535380),(1515,77380661420850671200813278),(1516,81917643235378),(1517,139102651064473),(1518,66498963782546636447826065),(1519,138003609223383),(1520,76472860125378542650794137),(1521,68010268698602297154412704),(1522,117111478493331),(1523,572025879736934462),(1524,106115020169364),(1525,990910679572709523),(1526,77380144857966262831538351),(1527,9335178524913699397813),(1528,571992890830938160),(1529,9408852908469007302810),(1530,65289669010057028514816133),(1531,1108007568822436055),(1532,508967236401635369),(1533,1040449724912705683),(1534,118759403815065),(1535,7674768869354546274440),(1536,139104395993269),(1537,140204713058485),(1538,990910129817165977),(1539,972888031169290375),(1540,130299711848496),(1541,76473782453557429774450736),(1542,1139543211977179324),(1543,968378385771675814),(1544,140204713058524),(1545,140204713124056),(1546,140200686051494),(1547,9335065929974743187652),(1548,1148557009039925461),(1549,127005875388585),(1550,959366238378950809),(1551,7969961814378463568007),(1552,1139548160517439581),(1553,968384432145957017),(1554,1013420428419661977),(1555,30829748465705265861550086),(1556,100617462030484),(1557,1013422626436186257),(1558,761196308224704647),(1559,1040435979809603750),(1561,34155954870293305093595161),(1562,117110270763172),(1563,83569393803297),(1565,13429720613758158938149),(1566,9445872513898734149806),(1567,76473413523137769741950997),(1568,614085967227608350223638888593),(1569,28110661563314022130057222),(1570,1013431976379072665),(1571,1153060608667312321),(1572,26296276646654006083600388),(1573,563000534983090213),(1574,131957436235919),(1575,563000534513369133),(1576,1148541614467629209),(1577,184665178586120209),(1578,116010624778388),(1579,118211795820692),(1580,1148557009375518910),(1581,9335178463332792803345),(1582,1130538761300140230),(1583,77078097870495646521802942),(1584,132501352529944),(1585,572025879535558743),(1588,990909030104375444),(1589,1139548160853287132),(1590,75319768064038),(1591,614085967227608355171911016596),(1592,13429792697192800550956),(1593,1148557009979580604),(1594,1153060609606721724),(1595,572010484829134880),(1596,4612122914324513988628),(1597,77380661380305078736593041),(1598,1139534415213011092),(1599,9445881518899099844731),(1600,1013428677710069908),(1602,4685936918815998361673),(1603,9408979023553500029150),(1604,1153060606586691772),(1605,463901001477644326),(1606,495452590436966473),(1607,9408979012556504359090),(1608,54432000286740),(1609,38387195229924111663145001),(1610,1148539965468762310),(1613,10773132748769539981316),(1614,1747425245675167748),(1615,8301994206003068993669),(1616,139652338819167),(1617,1080973868241920017),(1618,9408979025203304448222),(1620,1148541614467727558),(1621,9445818456959444689056),(1622,62127776063527),(1623,1139534415213011140),(1624,508950742452011053),(1625,999917878961823879),(1626,999917878961578119),(1627,123709689569425),(1628,1022438075987951764),(1629,1121532109115932726),(1630,7896107245602079424593),(1631,30829305680793252013326340),(1632,139653010940125),(1633,463924642588180487),(1634,136904633532488),(1635,135802303979684),(1637,17531416839961858464342022),(1638,26391030702085),(1639,1139547611433017559),(1640,508967237542551600),(1642,53332153016388),(1643,9445602264933595480209),(1644,140204712665279),(1645,999917878961954963),(1646,4685896380921659531319),(1647,77379554481079565961142425),(1649,67103352950413652806238343),(1650,14161526967),(1651,18135842874295424141901830),(1652,69827176570988),(1653,51682885648457),(1654,69824827506761),(1655,7933005263191407755409),(1656,234200376172134404),(1657,99517748945029),(1658,77078245480485829779841196),(1659,8117526769666905809044),(1660,9371909829592087273534),(1661,463904850171043881),(1662,8191327264451435749414),(1663,463901001410486280),(1665,2324505951910792208401),(1666,549493036447842323),(1668,87971198992517),(1669,972861641883451526),(1670,572008833883758630),(1671,1328595429071634469),(1672,1842007985816510510),(1673,4612122914324849532953),(1674,436884902143983641),(1675,4685936903971114770473),(1677,1004372540053184550),(1678,328789163828871193),(1679,4990042280206309504225031604084884),(1681,126457260597415),(1682,2398315446753254703125),(1683,69827377856572),(1684,4685981954812271992864),(1685,4686036006804967137335),(1686,40878264100173258244856219515085987865),(1687,38387564200843729929953321),(1688,495452590168531017),(1689,382843355748802585),(1690,118761551569049),(1691,972865490711093383),(1692,126457260597391),(1693,17531453764976303054987285),(1694,34088820334630),(1695,69827176489057),(1696,378340305340112902),(1697,3173083204198401622020),(1698,69826370871355),(1699,572019281391968337),(1700,69826572320816),(1701,68010268698602296885641361),(1702,283753167957860360),(1703,143617668984422448746939432964),(1704,508942496182009897),(1706,62128917299232),(1707,68726724976693),(1708,1153061708313116735),(1709,563012080190865453),(1710,508967236401504301),(1711,62129789599789),(1713,105007723020320),(1714,6375940164),(1715,13221224521),(1716,1819524072808636460),(1717,4685981961960171290686),(1718,16980385985),(1720,67627347927078),(1721,572019281996005414),(1723,3800452665382795665449),(1724,1787976884513030148),(1726,56631426015279),(1727,972894627769155717),(1728,463924642588205063),(1730,19647332235249081842548777),(1731,1108007568553853107),(1732,14647097629632178044934),(1733,7584079920),(1737,9408979023552627589310),(1738,1148522370866495654),(1739,15101304956),(1740,12953329760),(1741,26391030841351),(1743,69827377741895),(1744,572025878461734997),(1745,69827377684562),(1748,319793507902496774),(1749,88859811120683203371794438),(1750,15101305050),(1751,1843421),(1752,1783487578738401321),(1753,92364815900697),(1756,1148557007965880416),(1757,9334872255943473496118),(1759,9372085499664435429400),(1761,16980599021),(1762,1148557009979449525),(1764,140200014946470),(1767,9335065917328211706009),(1769,441397847553171506),(1770,37480242601798255516360708),(1771,19663732835),(1772,92369177993301),(1774,292763115857453076),(1775,123158792028256),(1776,1139532215182164040),(1777,3136189716049170702342),(1779,68726725025851),(1780,232759024658543927256024285205),(1781,68726725247027),(1782,1459214112789143556),(1783,69825297096763),(1784,2576009637333004807194080471728132),(1785,1153060607593250939),(1786,243207575426875396),(1787,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x306a05ec54f0ae5 0x8f41a440d984f6 0xd841d041ff861e 0x129c08a86a88c83) (w 0xbdc0e2873a8d33 0x1ce439e81a90646 0xbe44ed885e8d53 0x22e313808a8d8f)) (q (w 0x1aa419180ed17d1 0x75a354c7390e7a 0x284236dc1af00e6 0x116460346df8b62) (w 0x1fce66e80168e07 0x17ca40dc5250ef5 0x3643a348218aa6 0x20c64ba873e81b3))) (q (q (w 0x33b242fc4ab002d 0x231e00b888f87fa 0x36246dcda1002d 0x10b4191881b070e) (w 0x1fcc42f88c707fa 0x36639c86a910be 0xc8e1fe86810859 0x20c2340cde30831)) (q (w 0x1aa620c80c91106 0x206e06488830249 0x23a2418c1f5051d 0xc2443249758c5e) (w 0x26d6548834490cb 0x15ba4fbcb870e91 0x217c46d4a538aa6 0x1e5404587d691b7)))) (q (q (q (w 0x1ab420c408b8366 0x1ab642f80d907fa 0x1e9254cc3611ba9 0x220c0d98c25070e) (w 0x24e454c83090552 0x5c1fe842d0972 0x2a6635688db10be 0x47400e833d0529)) (q (w 0xff40808da91146 0x1c6c451c0390826 0x36400b88c71272 0x2b0642f83fd085a) (w 0xe1c0458a790551 0x22e1fe842d002e 0xff4216838707a1 0x1a6c4a843d190be))) (q (q (w 0x217c560808a92a3 0x22e54c86ad11b6 0x54453cc4c50f91 0x3a28ac9df0a2a) (w 0x6cc53c4a9980e6 0xc2414882a9067a 0xf2c2f885f70b02 0x29e620983870786)) (q (w 0x1eac3d38625176d 0x14a43a44ac18f1a 0xa0c54c4ac19582 0x59460d801f025a) (w 0x1e343d587a505fe 0x2194007401f88be 0xf2c07580df0bee 0x14643ca816518de))))) (q (q (q (q (w 0x15e423c8411003e 0x10b44638a791582 0x5c2da83fd0852 0x1ab446d885f01b2) (w 0x228c49c401f8116 0xcf462148658e56 0xf0c1e584c50bee 0xe443283231147)) (q (w 0x1452191c3fd085a 0x1e543eb87d30786 0x10b439f8519070e 0x223c46d832307fa) (w 0x1ab400f808b002e 0x18c228ac0d910be 0x21ec1ad8353146e 0x15cc0a88309046a))) (q (q (w 0xf0c1e584c50bee 0x1d1428a856507a2 0x10b42f685b50646 0x7c06c888f07fa) (w 0x5c42f86ad0116 0xe4451401f8e76 0x2ec42f8de88117 0x36400f83fd082e)) (q (w 0x35a436b847e803f 0x1a0449c8c4305b6 0x36cc06c801703e6 0xff421680391bb2) (w 0x2ee00f84b910be 0x1c0c09489d11169 0x116405d875502e6 0x7c6ec88c70eae)))) (q (q (q (w 0x378c20b40bb80ce 0x36cc06c80bb03e7 0x7c1fe842d0072 0x7c40bf40bb90be) (w 0x15cc184865e8647 0x1d841e183cb0bee 0x1d540b282ff13be 0x11ec35687630116)) (q (w 0x1d4c6ec8db3002e 0x2ec3ae885f085a 0x19c00f80d907fa 0xe46d980d903e6) (w 0x217c00f83fd085a 0x22e25c86a8803f 0x190c34f83171271 0x2ee6f7801d03e2))) (q (q (w 0x22c2098c430526 0x217c46f8109118e 0xff408582710226 0x6a400f80d9002e) (w 0x2ec148408b803e 0x2ee13884190526 0x28a0f9c88318dd 0xa3a051c1f703da)) (q (w 0x1a7c0ad80a30d12 0xf4c18b8315098a 0x237c13889390786 0x7cc2e140a38cf6) (w 0x18f4328806b0146 0x2ec06480d70c86 0x237c3f98109118e 0x1044045885f020e)))))) (q (q (q (q (q (w 0xa1c03385b50852 0x36400b83fd0216 0x37b446f4017803e 0x35c0ae86cb10be) (w 0xff400b8415082e 0x19c39b801f01b2 0x59c22d8128802f 0xff434c842c803f)) (q (w 0x24dc50c8a0a80cf 0x7e453f406b84f6 0x28e00b874a8117 0x207a05dc4a31439) (w 0x187c4f040d98c1a 0x7ce0ac891882bb 0x7de17488451b9d 0x79a1e8c30513a9))) (q (q (w 0x5a41a943d38a86 0x145623d841688b3 0x1946076892d053d 0x2d1a340c5230145) (w 0xc144ed468988b6 0x8340f34699978a 0x1ab625387ea8d53 0x17ca381c2ff0ed1)) (q (w 0x32b465f475d8432 0x15d41e3856e8ed3 0x217e11888d28fe7 0x1f443c984611129) (w 0x21ee18989b490cb 0x223e16e891b1679 0x224a451c23d14a5 0x11ec45c48c7803a)))) (q (q (q (w 0x24664de800e91b7 0x235a40dc04b1035 0xb4c52d48d78702 0x26d610a8a849237) (w 0x27560aa83e7098d 0xaf24edc3ed09bd 0x26e41ae42bd82da 0xf9c2b949e182ca)) (q (w 0xa4c16d817e943b 0x19246b44a538522 0x436185810c94b7 0xeca27ac49909e9) (w 0x8144494a7987da 0x224e0f88a6a840b 0xc445b74a99856e 0x2c1e46b87469583))) (q (q (w 0xf3246fc38111bd 0x424085827107fa 0x2d3e46985e6879b 0x69a5aac5a10e9d) (w 0x14843ab41a79a1e 0x2dd60bd8df08eaf 0x2e66092823518d9 0x32438d889b02ca)) (q (w 0x148c3ab819d079a 0x2e6e649842c8eaf 0xd741ab822310d1 0xe045cd87369743) (w 0x1d5e29183fd0eae 0x2e6e34485a30e8d 0x28c25dbc50d0f91 0x33aa5cdcbb71736))))) (q (q (q (q (w 0x1d5c5cd83fd094e 0x2ede11a81ce9737 0x145e39285170e59 0x2f3422e850d0f49) (w 0x2e6c28b83cd0192 0x11821e6c73d0eae 0x16d420884b9104e 0x145e21485a716ca)) (q (w 0x230c28d8a330745 0x1ea422b89ef0702 0x2d9451885170e56 0x16d438e87210b4e) (w 0x145e286878288af 0x11e4623894b09dd 0x21c44d388690a86 0xd5c1118517064a))) (q (q (w 0x115c17f889b02ca 0x145e1fe83cd0a46 0x1dea3abc3e313f9 0x146c29087a70af2) (w 0xff425387e5094e 0x1d1228bc517079a 0x115c28b873b16a2 0x1e5222bc3cd0a46)) (q (w 0x11743c688d70a1a 0x2d442d387930b72 0xf3422b87230ef2 0x115e66c8604879b) (w 0xbfc22ec16516e1 0x33ec18e4517977e 0xd5c184850d0fb2 0x1ea63b282ff02ca)))) (q (q (q (w 0x1176419854308b9 0x1c6c29185170f51 0x2dea1e6c73d079a 0x148439f45178b2e) (w 0x2d9426884608f53 0xbe44f686c71082 0x145c14c44d18e3e 0x32143b74517853e)) (q (w 0x143428b86c78ee2 0x1dda38fc68907fa 0x1dc238fc71f0a2e 0x1ddc3b7850d190a) (w 0x1a2438f876f85f2 0x2824409471f87fa 0x1ddc3b88767033a 0x173c42085e50ea2))) (q (q (w 0x1c7c2d385a30b16 0x146c50487729027 0x1ddc3b88767033a 0x169c40982f90ea2) (w 0x1044268871f0b46 0x2652268c3950852 0x266c0f385c904fa 0x1c7c36387768e3f)) (q (w 0xd5c1ae82230a1a 0x1a2408f876f07fa 0x1d1208fc3fd16ca 0x116c3a78747190a) (w 0x168c1fe8739132e 0xbe439c411f823e 0x134438d811f0b47 0x47e1e685230f52))))))) (q (q (q (q (q (q (w 0x47c38d85a308b9 0x47e4a7873d079a 0x11821e6c15518a5 0x10a420885b90a42) (w 0x12e4310811f0226 0x73c3498db088bb 0x41c3a944619b56 0x1d1c3f2873e89a3)) (q (w 0x143429084ab07fa 0x1b1e083877a8d13 0x117238fc22d0551 0x47a22ec68916aa) (w 0x132c1a64751820e 0x1484432873b136e 0x10443a8874f0b72 0x188408f81130852))) (q (q (w 0x1e2a1a6c45d0d12 0xd342d085a7020e 0x47e39e8689023e 0x251a1a6c22d0ac1) (w 0x28a22ec26f1442 0x239c419411f823e 0x1d466f985f08997 0x2d823b7cb0b1625)) (q (w 0x1dc666c8a370abe 0x1d22409c6130e9d 0x150441948278c4a 0x21962be899e9067) (w 0xc8e48983230ff1 0x2d3246bc48d0bcd 0x252e46983070aba 0x1d2a4a7c4791019)))) (q (q (q (w 0x12342f449958a36 0x126441c448d8b8e 0x266e6ee86e6932f 0x27be5a6855f11a5) (w 0x1312504c55f1699 0x192436643df87be 0xf4e2e483d29463 0x2c2e2a084a10bc5)) (q (w 0x33ea5aac6f109b1 0xc4c3734b618622 0x2dee25185f696cb 0x2b52033c4a700cd) (w 0x15245fc4b9b82ae 0x237e46f8746977f 0x2efc6524bc58a1a 0xf84251897d0b42))) (q (q (w 0x1cdc5e28749023e 0x2efe0b580b092fb 0x17aa4a7c94f1879 0xf4e46985e707a6) (w 0x32945c68231129d 0x1f241c0842d0946 0x253e1fe85a10b8a 0x16845a886f10df1)) (q (w 0x1714585815d05e6 0xbce11884f482bb 0x237c2518ca5171a 0xa8a27ac5a1129e) (w 0x47c19c874502ba 0x25f4286874f09ea 0x1d142868b0682bb 0x79c2a385ea89eb))))) (q (q (q (q (w 0x1b344cd454791a6 0x12ac46f46f98c92 0x80610084ee91bf 0x5760ae850d11bd) (w 0x23e246fc1630249 0x924668494f80a6 0x266e286874692fb 0x57430f84f512a5)) (q (w 0x13d611e86cc82bb 0x26543d4815d0e71 0x254e24c83d282bb 0x12841f580930781) (w 0x1d2a1b4c54106d2 0x5e414743c182ba 0x25060758940960f 0x4da5c6c6f10c09))) (q (q (w 0x14c0e64bc588e2 0x2fa6036800e979b 0x26c260dc1790d45 0x12cc64a49b18886) (w 0x30c62d28cce984b 0x33ca4b7c44112dd 0x186463d4c3984f6 0x311e2d68cf49887)) (q (w 0x25d2445c5b31115 0x183c4a5497582da 0x1af630e86bc9297 0x1952629c1a11915) (w 0xf146a346558b2e 0x1abe15b86ae98cb 0x2de242bc30510ad 0xc1407d829f093e)))) (q (q (q (w 0x163c273841e96f3 0x162c24885e3089e 0x36a230fc61f1342 0x5bc04749a1806a) (w 0x319e58583b2811f 0x3b618280ed1081 0x1714406847910cd 0x20360ae874f0c1a)) (q (w 0x27da433cb490e89 0x22fc3a34b498a36 0x9243a44c6d823e 0x20345a487a898df) (w 0x17c08e480d8d02 0xaca63dc1531693 0x32162c58c838b2e 0x15ba406c80d0e95))) (q (q (w 0x5ec1494c8b83f2 0x325624a8b549927 0x47c0ae83391415 0x47e2d3880d0192) (w 0x1cdc39d850d18d9 0x1d2c08f87450e9e 0x31b60ce87d2823f 0x203406483050a2d)) (q (w 0x1d2c08f860d0782 0xf0625284c2823f 0x47c40680c90d31 0x2d4439d411f82ba) (w 0x1a0408f874a82bb 0x16342cd82ac823f 0x47e00b811e8a2f 0x40408e89a11199)))))) (q (q (q (q (q (w 0x16361fe8157110a 0x1a061788a6903cd 0xa4a34cc5930bcd 0x47c3a0480d84ea) (w 0x29a6286874a910b 0x325e25189b712d5 0x1f325d9c49f1765 0x95c43447cd8ee2)) (q (w 0x47c5764c9986b2 0xd2c0e3829495db 0x329e2538654994b 0x329c3d685130fbd) (w 0x329416985e70b8a 0x1ce408e806315da 0xab42cb8b5e994f 0xb4c68a83090d7e))) (q (q (w 0x16c465382490696 0x127c40f878a96bf 0x2bd436683490626 0x40432482d305aa) (w 0x41408e8057194a 0x47c5af87670efa 0x1714379880a903f 0x207e40f87368de7)) (q (w 0x2b5439f85130e91 0x2d7e2538d548a27 0x2d7c653c7cd0e9d 0xf0423c873d0a26) (w 0x32621e0c737103e 0x179a289c71305fe 0x129c17f8c9911b2 0x24fc5768ca70e02)))) (q (q (q (w 0xf061e0815502a2 0x183c2f4898b0e91 0x874156874f0b2e 0x127c1a483091ad2) (w 0x329416986cd046e 0x1cf439c8ddd0c92 0x47402b8101110a 0x207e2d883c1020a)) (q (w 0x1cda46cc30912c5 0x143c3d3481f903e 0x2d7c28787ac92c7 0x31dc262496392c6) (w 0x189456a89629317 0x35543b049638c26 0x207c3128963192e 0x207e39d83c10852))) (q (q (w 0x258e14a8def08c1 0x118623082730525 0x1b9a576c3dd0981 0x15d42b88db11bde) (w 0x1b9457684bf0a6a 0x15c6253863d0c86 0x15c263bc26f0565 0x4644b1817902f6)) (q (w 0x1d3c25385cf0202 0x184c08287390e92 0xf04278893f0c4a 0x31da1e0c737103e) (w 0x28dc14889a7036e 0xbf62d882d305fa 0x1c6a2b8c1b703cd 0x150c16543c18782))))) (q (q (q (q (w 0xb2e2ca8597055e 0x16c434c85e70bd6 0x127c39e8ca505a6 0x207e08e811f0e82) (w 0x1cda4b1c5431729 0x36e43a7481f903e 0x2bd41a44c77893e 0x329432482d51ad2)) (q (w 0xd22423c8471bba 0x37743a4824914b6 0x325e287878c94b7 0x1d0463b884714b6) (w 0x329464b4847823e 0x2b5402b884705a6 0x207c08e81050202 0xd1c27a8348903f))) (q (q (w 0xf0440f873689eb 0x179a40fc73b0e72 0x16c45ca86990596 0x8dc37142cb8922) (w 0x5ec1568309068a 0xb4c148829504de 0x16c46ee87450596 0x6aa165c7410e7a)) (q (w 0x1a444d282810d52 0x65431f82a9055e 0x9240e781cd02f6 0x1d1430886230e92) (w 0x36aa34cc5b109e2 0x1a6439e46a982f6 0x47c08283c10596 0x1ce440f81190202)))) (q (q (q (w 0x1a66287873e8597 0x207e04680f9029d 0x1a3a165c2cb0e6d 0x1922347c75300c6) (w 0x1b9c366884782f6 0x254c3c2820d08c2 0x1d9c6ee84f10a16 0x30ec451420d8ea6)) (q (w 0x1a446b481ab068a 0x2e1431f86490dde 0x11843c581cd02f6 0x83414586110492) (w 0x4146ee868f0202 0x1d4c3b387810ef2 0x6ae27883c10596 0x179c43481b71909))) (q (q (w 0xf043a2420d86b2 0x83617e820c8517 0xc9451b896303cd 0x189c248820d0652) (w 0x174380420d8e72 0x5440ba811d0e6e 0x6ac442828b041a 0x79a02ec71b11fa)) (q (w 0x171463a41ab8446 0x178c10389ee841b 0x124441c85c50c22 0x176288805c840f) (w 0xa2e16983411815 0x2ee2165c2730521 0x189c24889670b2a 0x176083805c85fb)))))))) (q (q (q (q (q (q (q (w 0xb6c14a81eb0695 0x17602e871a864b 0x30ba1e0c49f169d 0x11862dd8ae50b2e) (w 0x73c14681150695 0x1cfc39e824900c6 0x142c28787370e92 0xf4a347c51100ba)) (q (w 0x55c1a343d3836e 0x165427384248ea7 0xbfc24f8bb30bce 0x1d9e347805d0192) (w 0x1d02434c11516bd 0xd0c3b3c11f0ece 0x21a43a443438d1e 0x1d9c02e83430c4a))) (q (q (w 0x11944c443438d1e 0x1a3e1ca8063149e 0x31221a1c3430e71 0x34940e7476782f2) (w 0xd1c1868af490d3 0x81c3a748858696 0x41c39d83430e8a 0xf02103c11f0e82)) (q (w 0x171424f86f31412 0x228e09983b28783 0x21ca4a9c3430e9d 0x45c52748739296) (w 0xe54232842706be 0x127c25c80c90852 0x81e02e82070e92 0x21a228cc5190e7d)))) (q (q (q (w 0x45439e87370492 0x81c28c8749022e 0x1d044a9805d1702 0x183c1e0405d823e) (w 0x23f402e83430e9e 0x12d202ec11f0e82 0x143402e42078762 0x196c06d405d8e72)) (q (w 0x17438d43438c7a 0x14c01b88f680bb 0x9246668df50783 0xc5c0cb88ce896b) (w 0x14bc1eb882e8a33 0xd124a9c5e309be 0x1cf24b1cddd16ca 0x4a24c4c4a317c2))) (q (q (w 0x269622880ef02ce 0x29e24f7c74500ba 0x114424884df100a 0x1afa402c1670c46) (w 0xf4c2304a09934e 0xf4e253849f0bce 0x72466680331be9 0xce1248295039e)) (q (w 0x11862448407083d 0x1cfa244c5830859 0xa5a52dc70107c6 0x78c19b4b4f8306) (w 0x161c3f2433783c2 0x2d962d38cba96bf 0x107a5cac49f1771 0x3243354bb38b2a))))) (q (q (q (q (w 0xa42124bb9884a 0x3d414c402989de 0x1144203886c884b 0x1a8a605c3b317c3) (w 0x8dc1a44c2f862a 0x2e0439e4c498626 0x165444e8bb898ef 0x13b439c88030b8e)) (q (w 0x5bc64c4803893e 0x325e40187489773 0x1c0a64cc2ff0e79 0x4241a14703860a) (w 0x1d3c64c820c994b 0x267c15f8318841b 0x16ec56542bf96de 0x267c2bf87e48633))) (q (q (w 0xdb4229841e9597 0x2ee43898ca3194f 0x16542dd85f50612 0x130c26284790bce) (w 0x11945438ad49977 0x2a1e39785b50f4e 0x3241e68a7b0a25 0x16544d38a8718d2)) (q (w 0x11e42f585e70a86 0x10a408384c30f0a 0x129c65d872f094e 0x200c1068c990e6e) (w 0x329c5dc87088a27 0x172401c5e70b2a 0xc24401874709da 0x179c2dd899f0bea)))) (q (q (q (w 0x240c261890508f2 0x326410684a70a26 0x54424f8ba0841b 0x200e5d985e68a27) (w 0x35ca482c2351511 0x32642894a87833a 0xa3a106c73d041a 0x424138810b108e)) (q (w 0x298439b4513821a 0x211e64b82d3041a 0x144e2898271160d 0x15bc2a48b9d12a9) (w 0x1d3c4aac80b0a5e 0xc24289849f0492 0xb4c39c8249068a 0x14d450d451389da))) (q (q (w 0xf0425a89629513 0x1a643a343c18492 0x1bbc54483c1096b 0x173c01981790d4a) (w 0xc4c5f884a7157e 0x1cdc12483450a26 0xb4c64b884702ae 0xce2768739041a)) (q (w 0x1d3a1e0c21d15f1 0xcc24f85e70b8a 0x1cec1e987468a27 0x1d442dd854b106e) (w 0x144c24f84a70bce 0x1d141068033192e 0x267c18c8a1a8067 0xd1c122810c841b)))))) (q (q (q (q (q (w 0x15c4ac43198696 0x144e02e879487a7 0xafa3a8c4a71315 0xafe6b98b6f042a) (w 0x131241bc6250e79 0x3bc213484792f2 0x28e24bcc45312c7 0x130423c80ef06f6)) (q (w 0x3d439c4a8987c2 0x13bc272852c973b 0x73c1af852f02ee 0x92c03089fd0aea) (w 0x2a2441349fd872a 0x184c65084b90066 0x1cf425c80330852 0xfec5c483a09513))) (q (q (w 0x1e125c4c7e50702 0x1f4c02e8b03020e 0x129c031849f1712 0x173c3b08ac30e5e) (w 0x10a42da8a8908ca 0x12e40198625072a 0x17458184d08ec3 0x1c744b58c330ebe)) (q (w 0x3ec02e44d18852 0x30cc34787d90e3b 0x11e425c84290e6a 0x2ef23afc3e10982) (w 0x3ec2ca842709ce 0x1cb417f805d14e6 0x1a3c38e852c92d7 0x11e43af8acb12d6)))) (q (q (q (w 0x13441f086250982 0x16d423280330c26 0x1c761ca84b90852 0x129c39a842b11f5) (w 0x184c3b084d10e3a 0x134625c8a890066 0x129c5c4850b0f29 0x127c2e78ac30f2e)) (q (w 0xe0407d85128e3b 0x127c38e88fb0d1e 0x13443aa872300c6 0x10a41ca8a8908ca) (w 0x134625c80330b6a 0xdb4229849f12c5 0x134626885138e7e 0x129c4cf857f0fcd))) (q (q (w 0x12e441380328d1f 0x12e440980328e3b 0x1d7e02e87468eab 0x1c6c3af8b0311f9) (w 0x134438e87550d1e 0x160c43f44d18e7a 0xeba347c7e50702 0xf64262471d9696)) (q (w 0x1d7e481873e8eab 0x262c1ec851d0f59 0xcc3a4860f098a 0x129426283dd0972) (w 0x1004029863c8ec3 0x1b3c21683a3002a 0x1006240837b19aa 0x13023f3c50b0e8d))))) (q (q (q (q (w 0x47c2e784018802 0x147439f83d90e6e 0xf8420048138e92 0x33da200c11f0b9e) (w 0x1004077873f06da 0x30dc24f87371026 0x3282200c4d10ec2 0x14b2409c4290c1e)) (q (w 0x1524184860b0b52 0x9245fc828b068a 0xe5424f87370e92 0x204c31b85c50946) (w 0xce43b08401097a 0x12e401985b509a2 0x13443b08c370a26 0x1a4436884808067))) (q (q (w 0x147c019428b8d1e 0x13465d687388803 0x11e407787751471 0x10043a483e10982) (w 0xa2401945138066 0x131a289c5130513 0x213c614468f88f2 0x35e2348c7850ee6)) (q (w 0x2de439c46d18212 0xe7c00a83648ec3 0x129428947758746 0x204e00c817e8a27) (w 0x209e06880cb0c99 0x41c427c5130e35 0xc0c4f182f090ff 0x1d224b1c5ad04f6)))) (q (q (q (w 0xa2c14444018802 0xcc0df887f0986 0x1743a385cf023e 0xbfc32f42898a26) (w 0xa2625282888517 0xa224b5c87f0e75 0x55c63b428996f2 0x24524c5c84f0512)) (q (w 0x15e448ac719063a 0x1a540d249e385fe 0x35cc54986b9006e 0x18dc24f820d057e) (w 0x10042b289e30f3a 0x6fc25c85b51316 0x55c0a8887f0066 0x25ac427828902aa))) (q (q (w 0x1e7417f8914834b 0x8360a884a718ee 0x17410681a50e8d 0x55c43f85130066) (w 0x2de4427828902aa 0x6961c089288067 0x1cfa106c0330e89 0xa2144c35f034a)) (q (w 0xa243a340298402 0x165439b871b0052 0x14dc6068c6b0b26 0x13b41068491100a) (w 0xa628e820d0c46 0x1f941af83fb182d 0x13641eb84a3073e 0x12440b9845109be))))))) (q (q (q (q (q (q (w 0x150460542018702 0x262456542899832 0x16d4014852c857f 0x13b6313873c8803) (w 0x1082289cb850d95 0x16146be469581de 0x152c63285728d73 0x2e041448722900b)) (q (w 0xdb423083b2909f 0x16542f18541089a 0x13b4248846192ce 0x924453895290ff) (w 0xdb440182d30e92 0x12444b38595089a 0x100439b820d10fe 0x19b439a48a78052))) (q (q (w 0x924402874e8cdb 0x21fc45386110e92 0x10040148737041a 0x100601f82b28053) (w 0x2cda014c0290e8d 0x16742c78a37069e 0x10ac27c434f9006 0x7ac50d48038afa)) (q (w 0x21fe00d83a0900b 0x2d4a453c16b1a95 0x1c6c2288be1113a 0x20e4169891f0192) (w 0x16b45c649158922 0x18442a082890e42 0x1c824a9c5c51832 0x150c48a895310fa)))) (q (q (q (w 0x8343a78c190512 0x254e15284fe922b 0x152c2f9857d1919 0x1d242a5895292d7) (w 0x147c292873f0702 0x8024c5c9150052 0x26242bc42018c4e 0x124410087970ef2)) (q (w 0x147c292873f08a2 0x24544c5871b0052 0x8043d34989841a 0x323439f42018f2e) (w 0x8042a585f30afa 0x1c6c014851f0a4a 0x80648a820d1312 0x262618884ab0fe1))) (q (q (w 0x152c3ff880316dd 0x200e18889890f4e 0x332c1eb82450ae5 0x13fc251803709ae) (w 0xc343c2854b1596 0x13fa4c4c3810626 0x26243a4854b168a 0xc2422881bf0702)) (q (w 0x12c09649898e7e 0x128c26b83d70746 0x114424883810fe2 0x200c44189890e7e) (w 0x245429284910066 0xa4106851f0402 0x19b435b42018e36 0x1ade019811f109e))))) (q (q (q (q (w 0x1dce3b981f70f2d 0xafc3b581f70f19 0x124410086b70ee6 0x149410684510a3e) (w 0x62462a41f78052 0x11443368777146a 0xc444b58748857f 0x62462a88168cdb)) (q (w 0x1a4235bc76b1096 0xafc35b866d170e 0x47c29281f70512 0x83428f84910402) (w 0x1d3a0fbc71b0052 0x80628f89f718ee 0x31dc3ce82fd0f59 0x259c1a784d88513))) (q (q (w 0x128c39f844d06da 0x1244313873b0af2 0xa2408387490e7a 0x7dc106851f0402) (w 0x19f412042018052 0x12443ef8c190c22 0x9142c28ce68483 0x15244aa8c8d020a)) (q (w 0xb4c39d8b4d10fa 0x124430888390de6 0xc1c10542898202 0xa243a742bf8122) (w 0x83428f81070482 0x118439f4241837e 0x80412084910c22 0x1d3c01481f7041a)))) (q (q (q (w 0x13e4255886483ef 0x7dc3a4854b070e 0x1ce2014c0290a3e 0xa43b041898312) (w 0xc4c1a240298e8e 0xbc4514868083ef 0x90605b83428403 0xce014803313dd)) (q (w 0xbe45f78dc30bd5 0xcc24884ed0e7a 0x101c44e4289841a 0x114407a881716a6) (w 0xc1401940f58922 0x18c63781ce85fb 0xa7c0bb87370e36 0x3d424882fd181a))) (q (q (w 0x3ec10682890066 0xa4288873f0066 0x4ba014c0290a1e 0x1582019c04b027a) (w 0x321421c822d0a0e 0x16b430286070b2a 0x8360b584da81eb 0x2c3a144cd230551)) (q (w 0xbf6507890f09d2 0xd3e202843b085d 0x2dea230c44b1825 0x13b6154888b0612) (w 0x2e9a313c40d16b5 0x22f420b466d82da 0x1a0606886428cfb 0x1d3a348c1971a9d)))))) (q (q (q (q (q (w 0xf1424446b79152 0x5642624489966a 0x1dae3088a668de7 0x4ee446813b0bcd) (w 0x4ec3b9c11f0e85 0x4ee24284d90b8e 0x101c51a813908ed 0x13643a084850b8e)) (q (w 0xe8a09cc13b090a 0x9c46a1413b962e 0x474148803100b2 0x1216014874088ef) (w 0x9d410247778e86 0x54c38042058b0e 0xaca401c73d0fe3 0x47c242484b808e))) (q (q (w 0x21966b885f2909f 0x241c155488b8a96 0x13942b88508911b 0x22f62d58c868ae3) (w 0x2972483c177039d 0x12da48ac5e30b16 0x11b6218843508da 0x255625485510bed)) (q (w 0x2c724c4c53119cd 0x12c46c9498b847e 0x171431b49e38b56 0x2c1a4f7c5eb0bd2) (w 0x32946fa49f785c2 0x28d607d8b909453 0x31e2068283018d 0x29763bf811f0ef9)))) (q (q (q (w 0x27f2539c0170f21 0x1bbc29a4a8987ca 0x129c5654b078d4a 0x2c7616e8344961f) (w 0x1ec259bc54d0ad9 0xa3a5a2c11f0052 0x1b740eb4b4d85ba 0x2d4e22384dc8dbb)) (q (w 0x1dd25adc49309ad 0x12c445e4b798ad6 0x10142d98b68917b 0x15042774b698882) (w 0x2e162e28c7296f7 0x2f0a5c4c49717c5 0x35c5314b8d8942 0x3622531c271019e))) (q (q (w 0xe1427f4b91819e 0xffc20b4ba18346 0x10e25d6c0cf174f 0x24bc20b4bb38726) (w 0x18742588b529773 0x46c4fa8ac696a7 0x1a9c12749f58192 0x1a9e18a8aea849f)) (q (w 0x174e2c085d30521 0x279a5dec493084d 0x120c26c4bc38962 0x54c1a54be1895a) (w 0x124c51a4153849a 0xc442b48bf0946b 0x9ec64745698b7a 0x334069864897c7))))) (q (q (q (q (w 0xd5c438835c97df 0x303623d84c09817 0x15c24e9c0c913a5 0x11445de4571941a) (w 0x208e0b98822941b 0x4e24bfc27b12fd 0x15444e641398c22 0x32c31f4bbd9b16)) (q (w 0x305e23d87e29827 0x202621384e71011 0x177e2cb85df0531 0x72260cc2571371) (w 0x92458e4c298492 0x2c94234889c9867 0x31960318b0498ab 0x4ea340c0cb0d01))) (q (q (w 0x123c4ed4c6980c6 0x276c5f083b293b7 0x7e40f7834a97c3 0x11ae235813698d7) (w 0x2d32637c2d90d21 0x85457c4b4d84e2 0x131c1e284c298e7 0x32162568bf698ef)) (q (w 0x2832647c48b0841 0x11540944a0d81de 0x7b40f58294992f 0x329630f874c9933) (w 0x104423c876d0841 0x2f561b88bd48edb 0x2ebe1d88497175d 0xae24d5c9ab0c05)))) (q (q (q (w 0x10ec5f04ca7997e 0x59448689e097c3 0xc5418b8a7e9977 0x32fe121857494ff) (w 0x27064e38c191381 0x96612c8a370edd 0x304219846f0b3d 0x108462a84228183)) (q (w 0x13942d784050182 0x14432140c18016 0x1104217442380b2 0xc4453f446f880a) (w 0x28de2a58d6a8edf 0x115a12cc62504b1 0x2e2a22bc6130b56 0x12c43b54a7f92b6))) (q (q (w 0x2dce5b986be8ed7 0x106260cc26919ad 0x31560c083610032 0xf642f883cb073d) (w 0xf642604cc98952 0x16ac5804ccf8952 0x2ec61c78bb099a7 0xaba5a1c1571685)) (q (w 0x131266ac5b30506 0x222266bc4330946 0x3e4403488981de 0x336624783b2900f) (w 0xe8266ec1ed0691 0x172c5914ce186ca 0x2b1630d8ac499d7 0x2ca2676c00b0589))))))))) (q (q (q (q (q (q (q (q (w 0x8c44604b298c1e 0x23062e28605187a 0x230261ec16b09ad 0x1840ad4cf38c1e) (w 0x33de1888bce99eb 0x158a680c3111115 0x3ac5d745638462 0x232a683c1670016)) (q (w 0x343e51280e1031a 0x9e01383bd06ed 0x182a1bbc0d11825 0x304e2d683bd9906) (w 0x6aa1e1c3c30911 0x6ae0eb82c303fa 0xb0e21a83ab16b1 0xeae480858113ed))) (q (q (w 0x256406880131091 0x256628587488913 0x2dea472c40b11c9 0xdce0c883b306e6) (w 0x3a5acc3ef177d 0x16c41574b7b99aa 0x1d0a5dfc50504f6 0xc0c14e4c83802e)) (q (w 0x15c40f34d19831a 0x2efc13d85b10ae3 0x24dc16385709a43 0x3a45df827b10b2) (w 0xb1e27285b112da 0x15122b8c49b0bd1 0x21f42b14545831a 0x269c495891690b3)))) (q (q (q (w 0x25b613d8a00922f 0x25b400780fd12fd 0x284448b40fd858e 0x3a163c5b11426) (w 0x25b613d8c391402 0x65428488590565 0x16c40bb818d0392 0x2efc285827b09ca)) (q (w 0x21664ac82491196 0x9ec49b86f71415 0x180c258863892ff 0x303c28181b90376) (w 0x16c4690887d0b9a 0x142c288850d04f6 0x216439b41bb858e 0xf6c5fc45038a22))) (q (q (w 0x193c0dc85090a92 0x25b242cc73f0b62 0xfec4a24a1381c2 0x17f41d9859f0a8a) (w 0x29043b28c250376 0x142415985490612 0x5c3ad864f0372 0x16c442c87590ec6)) (q (w 0x2efc287827b09ca 0x324288895901fa 0xb1c39e41bb8a06 0x284c50541bb8376) (w 0xb1c2d8896d1a1e 0x6ee0dd8a68858f 0x1512281c7730e81 0x34841d983031912))))) (q (q (q (q (w 0x10e423385c90992 0x239420689b30b3e 0x2efc07e82c70a06 0x9ec0dd850f0a1a) (w 0xaca2cfc5b109ca 0x3c0dc85090ac6 0x3f428188e506e6 0x9ec0dd850b177e)) (q (w 0x158e2cf85b109ca 0x28fa2fec18d1301 0x230c0e68759943e 0x14242ff82b28eb7) (w 0xdcc00781b90ec7 0x2efc07e850311ca 0x16c4272827b0376 0x119a1b9c5630b3e))) (q (q (w 0x17141b984311b8a 0x6ec16385030ac6 0x143c2868bbf01fa 0x6ee195835281fb) (w 0x1d02163c0170e81 0xf3c2f9437381aa 0x22a2b1c5bd0bea 0x22c2045c5db056e)) (q (w 0xfdc106459f8b02 0x17d60b58baa841b 0x2f0a3b2ca350e71 0x184446047738b56) (w 0x2396583856c90b3 0x25163f5821d1399 0x4e24acc621167d 0x78c0474139895e)))) (q (q (q (w 0x25060b18940811f 0x2d4a4b6c2f5169d 0x1144444498182e6 0x245e19489169113) (w 0xbf22a3c4a10a8d 0x2c5d742fd8c1a 0x28d62e28b8c9427 0x4a2406c0cb1019)) (q (w 0x6fc5444a3f8892 0x2ac112809e94d3 0x47c3a642258166 0x349c0fa883c9513) (w 0x11ec2ed4b4f85c2 0x2166258885896a7 0x78c0f28561188d 0x16cc0068bb283cb))) (q (q (w 0x269e4d382aa971b 0x1e64539ca730f1d 0x2a9e55381c89757 0x2faa5d7c0f1053d) (w 0x32dc26f4bbf81ce 0xa43d94bc3939e 0x16cc3c14beb823e 0x322625683b2981f)) (q (w 0x2732687c3c91b3d 0x13fa690c3c7078a 0x3402692c215043a 0x120c4b34d01833a) (w 0x112458f4d43880e 0x26ac4ec826c963f 0xcac1ad835703fa 0x3f607e873883fb)))))) (q (q (q (q (q (w 0x9b62038483102d 0x9ec07880e11231 0x26ae2248c06902f 0x28524ecc27b1131) (w 0x28c2603c447081a 0xaec5744d478912 0x40c6a381ed14da 0xc4407f88ab14ea)) (q (w 0x2ba26a3c1571686 0x351e1888d470b7a 0x25126a5c4a51aa9 0x2ec2b94d4f894e) (w 0x112409640bb8982 0x29f60ab8a7c9aa7 0x35862a7819909f5 0x342a569c37b15a5))) (q (q (w 0x342e218838d0106 0x55c6b4c47b11dd 0x1584479860a9ad7 0x16f404588e09adf) (w 0x10e4283860a8117 0x35ce2e286388a0f 0x2d8a685c4491a15 0x256c6794b6381d6)) (q (w 0x83c10984fe99e7 0x35e669283491aeb 0x13f42a481950779 0x2ba1dec5ad09f2) (w 0x27040fe4d7b8126 0xaf630e82bd03fb 0x160c6c1cb1709f9 0xc3c3234d8987f6)))) (q (q (q (w 0x32fe2988cbe9b1b 0xe926c7cb091a2d 0x124c61e4d9180b2 0x15cc0f7824e987b) (w 0x38414c41ef8ada 0x65c553424f84fe 0x272e4e58c94954f 0x325624184af1045)) (q (w 0x13e2495c92b0e71 0xba439c4d938792 0x6742cf85f285d3 0xa43a6459f8622) (w 0x367e64283b29b3b 0x36a6d0c58f12fd 0x5fc34586610212 0x55c1a5468b8032))) (q (q (w 0x369e5d8800e9b4b 0x1cfa60ec27b1839 0xd72293c7490a4e 0x33aa17cc2f904b2) (w 0x3e421b4da98966 0x31e606a8c78886f 0xeca6d5c9f71215 0x146c3a44db38b96)) (q (w 0x212408b81ca9b6b 0xc5407f810316ea 0x87a6dbc19d119e 0x85c2ac81a118a6) (w 0x122452c4db9862e 0xa408f87b49b7b 0x12cc099882a9b83 0xb6454641338b96))))) (q (q (q (q (w 0x74017863a951b 0x145420d800f07fe 0x32406f80eb1092 0x745974dc388f6) (w 0x371642489270836 0x11245fd838b0e39 0x22ec5a581268e3b 0x16ac2598bf69177)) (q (w 0x86e247821a9697 0xd426e3cc570f81 0x3c1418bfb081a 0x11244d58c2313a2) (w 0x26ae13a8d0486a3 0xeba611c4ab0fd5 0x138a682c047007e 0x5c3dd4dcb8962))) (q (q (w 0x1d0a6e7c7c71b9b 0x25d43a44dd1858e 0x27fe4ff873892eb 0x32aa10dc44d0435) (w 0x2a8c39c4dd582da 0x514235814e9547 0x2c0c39c446b85f6 0x37660fa82949607)) (q (w 0x2eba6edc2e11a4e 0x1fec39c4baf8316 0x1fac48d88a88ff7 0x378e5f587be9237) (w 0x1cfa5a2cb450f79 0x25443f54de58a3a 0x37b616a87f69bd3 0x24d603181571269)))) (q (q (q (w 0x221662486cd1109 0x339a6f8c4550e35 0x1ed2673c2910196 0x37ce39787dd1a26) (w 0x21aa47ac24911e9 0x11143a24df9986e 0x37f616e8a609bf7 0x37fe1b78bbf001d)) (q (w 0x1a9226fc3ef09bd 0x5b415e4e0185be 0x28b62278a2c857b 0x7f266bc3e119ad) (w 0x24b40a741fd8c2e 0x9fc074829c9c07 0x49c5b18be89c0b 0x101421f841e96c7))) (q (q (w 0x1ce407d8b1a97d3 0x298e01b8a629637 0x9c418888e30526 0x9c453182a69c0f) (w 0x36161388d8494c7 0x36bc26c4e0985ba 0xb846374e0b82ce 0x38360b28bfc98df)) (q (w 0x1ce2203c407191d 0x112c5fe42998532 0x323e67b870a97fb 0x2302707c4a10589) (w 0x2ff439c48c18c1a 0x92c0e74bfd82c6 0x137e0b584de9c23 0x34525e1c16b1785))))))) (q (q (q (q (q (q (w 0x328c3894e138492 0xae615c8a6c8e27 0x136a651caaf14b1 0x137c5aa4e1587de) (w 0xb8441885d889bf 0x27dc69d891e9063 0x22e43a64b5584e2 0x2efe2498bbe9173)) (q (w 0x3632614c19d1851 0x16ac6754d8d8616 0xbde17b87389c2f 0x13024c6c3751319) (w 0x2ffa70cc3dd094a 0x227a5ffc16904d2 0x293439c489f81de 0x154c5498572949b))) (q (q (w 0x386e07d87389527 0x180a70ec6150b71 0x1d525f6c55d17da 0xdc42134e1f894a) (w 0x388e0778e21893a 0x1ce2712c2dd12bd 0x9fc39c48d591aa 0x389e2c3883084ff)) (q (w 0x15ca07dc0fb1c05 0x339a701c5531522 0x16f44b982d904e6 0x38a60fa8a1a99cf) (w 0xd2c59e81eb13b9 0x1ce24eec2db18d6 0x62c39c43018602 0x60e0c187388317)))) (q (q (q (w 0x1ce214bc2970e71 0xac439c429b8536 0x1fa63f487388563 0x1ce217ac2f50e71) (w 0xa7c39c429d853a 0x3de07b8738853f 0x1ce2072c0e50e71 0x3a439c40e181c2)) (q (w 0x3c6078873881d3 0x1ce20c3c1870e71 0x9f439c427b84f6 0xbbe177873884fb) (w 0x1ce20c6c18d0e71 0xc1439c41918322 0xc0e1818738860b 0x1ce2207c40f0e71))) (q (q (w 0x237439c490f921e 0x24b6496873891bb 0x30a465c8cb0e71 0x8c39c40c3850e) (w 0xb3616687388047 0x1ce249bc9370e71 0x282c39c42f185e2 0x283e50787389417)) (q (w 0x1ce2512ca250e71 0x27cc39c4a119422 0x1bf637e873893e7 0x1ce24f6c9ed0e71) (w 0x2b7439c46f58dea 0x2bbe577873895bb 0x1ce257bcaf70e71 0x2a8439c4ae395c6))))) (q (q (q (q (w 0x216e42d87389543 0x1ce2595cb2b0e71 0x193c39c4897912e 0x2e8e5d187388c9f) (w 0x1ce25d4cba90e71 0x52439c4c039806 0x301660287388293 0x1ce261acc350e71)) (q (w 0x331c39c4c019802 0x30e661c8738998f 0x1ce26ddcdbb0e71 0x21e439c4dbf9b7e) (w 0x1af635e873890f3 0x1ce26e4cdc90e71 0xa1c2e1406b80d6 0x196632c87388b87))) (q (q (w 0x1ce236fc6df0e71 0x217439c41c5838a 0x2106420873890bb 0x1ce2328c6510e71) (w 0x3b439c43d187a2 0x215e42b873881db 0x1ce2212c4250e71 0x258c39c496d92da)) (q (w 0x806100873892c7 0x1ce236ec6dd0e71 0xa1c02e42fd85fa 0xa1e176873880bb) (w 0x1ce2176c5df0e71 0x245c39c45df97c6 0x25fe4bf8738922f 0x1ce22a2c5450e71)))) (q (q (q (w 0x244439c4be39a32 0x17f62fe87389223 0x1ce2136c26d0e71 0x2c5439c49d993b2) (w 0x205e40b8738962b 0x1ce260ecc1d0e71 0x368439c42f985f2 0x368670287389a33)) (q (w 0x1ce25d7cbaf0e71 0x383439c424f849e 0x26664cc87389c0b 0x106207dc0fb0e71) (w 0x5600a801311d6 0x1ce63db850d0f65 0xe8a3dbc2e91089 0xd6a422cd211a1e))) (q (q (w 0x231c14a48eb9732 0x16d453448c781ae 0x5e414a4b998aca 0x38ae28c8b329c1b) (w 0x324a716c58309f5 0xc547154c9381a2 0x38ae0bd8179119e 0x6f2674c5bd19d1)) (q (w 0x4b415789c503a6 0x182c6b986069c5f 0x47c3df4d738b52 0xbcc45e47398e72) (w 0xbbc14e42f393c6 0x5ec52242ef84fa 0x26c470b4a458a9a 0x12c426e8b9f07d2)))))) (q (q (q (q (q (w 0x10ec20288ae89bb 0x2bfe2d58afe915f 0x1c725cfc2d71c01 0x192238ec38b17ea) (w 0x17d25fac691179a 0x2592700c4af090e 0x120c1d9496581e6 0x1802241cb8b091e)) (q (w 0x385e2d585cb0966 0x1d14718cd6d0e79 0x2272719c3130e9a 0x38d621d8caf190a) (w 0x2bea314c629167d 0x164414d4d199a32 0xffc55688428537 0x11ae0f1846a9c6f))) (q (q (w 0x132621a84c90871 0x12c44c083b51045 0x1d422481269047 0x38e635886ee9303) (w 0x2cf271dc0250135 0x13c0e74b3d8a66 0x95c0b78352809f 0x24ee6c6893a84af)) (q (w 0x38f606b8a63107a 0x2fe271fc18907a1 0x20fc14c4e418a96 0x160c71b4e43860a) (w 0x7f62d381fc9c6f 0x391610c821d119d 0x131a723c23b0ae6 0x14cc6ab4cbd997a)))) (q (q (q (w 0x8240164e4983b6 0x4aa0c7c18f09de 0x2f943fa8453083a 0x10762c085d88413) (w 0x8261b6820912f1 0x5ec2c28d610dc5 0x25e614a829102f2 0x227a05ec23b0179)) (q (w 0x12445a242098412 0x23f44ab877e8923 0x2f960aa870c913f 0x10b26b0c0290e85) (w 0x12942a683871322 0x10b601a864c870f 0x62e180818b0539 0x2b3a379c3e30de5))) (q (q (w 0x333a4c8c5bd02ae 0x16844604e4b8baa 0xa3c0fa856e9183 0x332a726c2db048a) (w 0xb541654ccb8076 0x11ec72588e09c9f 0x31ea470c5bd16a6 0xf846064c7b81aa)) (q (w 0x392e0f5883c981b 0x15b2728c3e10ad9 0x111c57d4e5387b6 0x395e03681249cab) (w 0x3212531c0d514c5 0x35c272cc5a5088a 0x396e2a58e03195a 0x35c266eccdd068d))))) (q (q (q (q (w 0x362a72eca91041e 0x3d26aec3c51aba 0x397e0c68dcb10fa 0x10e2730c5591481) (w 0x233a731c5b3081a 0x313c71e4e65806e 0x38f616e8e2504e2 0x14cc260823d1b15)) (q (w 0x1a3432386ef07b2 0x23b44c3817f0d06 0x35c16e8b530b7e 0x16046274e679c4a) (w 0x399e16e8b531cce 0x194c6b286f300c9 0x17aa032c0cf0c7e 0x184445e89e310be))) (q (q (w 0xd4032485f8932 0x1961f08a4f073e 0xa6245ec99b0e95 0xa7a6b2c27f0b46) (w 0x2fd43514e69830e 0x233a5fac30f0616 0x22123aec3170eba 0x1cda1e9c3d30c92)) (q (w 0x4dc0a5407980f2 0x1cbc6fe8732910b 0x16d44fe4dfd8e46 0x60c37b49fd837e) (w 0x258e13d8963121e 0x27c20d5c1ab0555 0x12ac1ea4e6b8956 0x1cda1eacd210aae)))) (q (q (q (w 0x110c45345118a22 0x7160e28736914f 0xb5c55584130595 0x2e4401d84f89cdb) (w 0x257c34f857d1ae2 0xee16e8aab0bb6 0x5ec4bc8a511985 0xa542c2827304ea)) (q (w 0x133405649798522 0xabc2188043007e 0x146c22288511346 0x2b613d85a7137a) (w 0xe941cf80110859 0x10b647980ba873f 0x2522266c47b124d 0x2d3c617492781fe))) (q (q (w 0x2c643be4949862e 0x1eec08f87c69347 0x2c666f98796937b 0x30be3be80170efd) (w 0x1cda661c4471c15 0x291c2bd41898312 0x37ce2208d34948f 0x4bc705c2f70045)) (q (w 0x3c43a28173088e 0x1bd439b4e6f8e86 0x39c631289ec8deb 0x3a739c2f7053d) (w 0x93e17b8e6f049e 0x2b72737c4a31399 0xefc54a4e75922e 0xeba1dfc5a31566)))))))) (q (q (q (q (q (q (q (w 0x1e021dbc3bb076e 0x166c14c4a95922e 0xd4c0bb8bb69567 0x1cc39b82f7053e) (w 0xa5a5dbc1250096 0x20fc5db4e7782ee 0x10e42fd8336976f 0x331c36e859d008e)) (q (w 0xba40f3818312da 0xa8403987b706ba 0xa9c13787fa85d3 0xc241748737033a) (w 0x27842bb87ca85d3 0x73c28482350496 0x5dc387804b007e 0x194472b81251566))) (q (q (w 0x1f241c785af107e 0x1f242888bb705d2 0x10d2174cbb705d2 0x1242cc8ab30242) (w 0xcde2d7838f0a12 0x12c0398b050e6d 0xde455281888aef 0x19460bb85770092)) (q (w 0x674153826f052d 0x1f2432886db0e6e 0x8c41178223066e 0x2edc18482e91166) (w 0x93c40e8bb7152a 0x1d1a111c2f70e86 0x20fc094422f99fe 0x88c0b984470463)))) (q (q (q (w 0x11ec3a042238e86 0x3c13f87fa849f 0x167414c42e99c16 0xb4c25188410872) (w 0xcde12788a91236 0x1fec25185911b0d 0x1c6423d83e30982 0x10419b87bb0f5a)) (q (w 0x110409082e900da 0x4860b282350462 0xa7c118c18d064d 0x59441f82f706a6) (w 0x3812090c2350242 0x1d0c09082e98892 0x20fc73941218446 0x1cdc0e78177066f))) (q (q (w 0x2eba090c1210096 0x1124207459185ea 0x1d02207c1210e86 0xa1438946519be6) (w 0x5bc52d84c6850b 0x194423d812502a2 0x1d0c090840f107e 0x150404d41218446)) (q (w 0x130423c85e9029e 0x49402084390946 0x6440c68285001e 0x27b473882ed0b3a) (w 0x215c72183d101da 0x1d0c2d1883f02ca 0x26e090874d0446 0x3592076c62505f1))))) (q (q (q (q (w 0x292c0f3419181c2 0x8c2c8802506a6 0x395c13e800f14ae 0x5bc41f8e4307a2) (w 0x1d340c885a30136 0x8e3a182e90242 0xc9c1a981d50249 0xbdc0b283370306)) (q (w 0xa142634025907e 0x9601280228137 0x522090c51f0045 0x20fc17b81651746) (w 0x52623c84b90c62 0x168c7348c2d001d 0x38fc0a441918322 0x5bc04d41498b6a))) (q (q (w 0x14940a4809b82a2 0x75441f819083ab 0x26e04d835c8323 0x1edc04d82d30d6d) (w 0x16d425c86310292 0x48429281910e9a 0x1d2c1118023004a 0xd5c13e88708047)) (q (w 0xcdc3fd802586ba 0x167414b409b82ca 0x52613e82d08243 0x1d0c011844b1c09) (w 0x6460b78d368047 0xd520eac5970531 0x63419381e713f2 0x9f43a586170447)))) (q (q (q (w 0xa7c0ea88410532 0x210430d822285a3 0xa6413e829f03aa 0xba6104873e8447) (w 0x5143f68a571c75 0x17ec1038bc506a6 0x80c23542079816 0x594103860b064e)) (q (w 0x75442080230852 0x9fc13e829f0d7a 0x384438842038532 0x1cec024804b0aee) (w 0x1cdc21482090722 0x1d243a0891102ee 0x8b411984d1002e 0xa7c0f382570abe))) (q (q (w 0xa6413d827d0046 0x634101822305a2 0x80e14f8231053e 0x4a2103c5230e6d) (w 0x59410186310b6e 0x1d843a0409b8136 0x26e011809b023e 0x8c111c2c70e95)) (q (w 0x8ce5e3809a8463 0x8cc228845b0461 0x10a467c409b8136 0x2c4c1a983090e8a) (w 0x117c212874f04fa 0x3b43a682030852 0x3b609480230136 0x3b414c862b0049)))))) (q (q (q (q (q (w 0x960b2809b053e 0x3b63a6862513d5 0x1fea118c1511621 0xd4a119cb1304fa) (w 0x16f4118823315ca 0x8c410487408463 0x26c01287451942 0x1d3c01184290406)) (q (w 0x26c0ea80ed0406 0x302c13e82988047 0x26c01181730c5e 0x14743d14023853e) (w 0x8e17b8022804b 0x26e2558d211471 0x1cda011c83f0045 0x205444a407380e6))) (q (q (w 0x33ec18488ea81db 0x1dec0ce84170192 0x185c011816503fa 0x11ec29187370aca) (w 0x149c4cd83fd01da 0x12943f240ed8a42 0x3b44cd81fd87fa 0x3b6344874f10ce)) (q (w 0x3a101c6170b71 0x8c660f8b6b13a2 0x8ce0308cff0f15 0x8c6225850d0461) (w 0x148c39b8a050465 0x80c38c87d90aca 0x112c28681650462 0xe5407687430b4a)))) (q (q (q (w 0x146c3ef42038f52 0x3b43a1844b112a 0x64400742038406 0x112c2868b6b13a2) (w 0x3b43a1819182de 0x80e10187a9072a 0x8c624b83ed19bd 0x264a119c9f10e8d)) (q (w 0x14343a387010496 0x1d0c29181910e6e 0x80c6da839501da 0x25643a640ed8f52) (w 0x1d040768a890e86 0x646516873a81db 0x3b607684551a69 0x82a101c2b715d5))) (q (q (w 0x38cc410424b84c2 0x90600c824084af 0x6b40d542d19cca 0x1bf4526802105e2) (w 0x1d320d5c18704f6 0x2892176c74f0ac6 0x20fc13d82990602 0xfbc6bd42f9986e)) (q (w 0x52c23a860a866f 0x36bc2b083b30de2 0x28bc055826307de 0x98e021803f0122) (w 0xe461fb88d10765 0xecc20384d319d5 0x2d6405886f107ee 0x89c23a8c4687ef))))) (q (q (q (q (w 0x51c16286f103c2 0x3405383ef01f6 0x311a053ce1b0926 0x17d413582271b66) (w 0x2ac04880930de2 0x124c70d83f7014e 0x3c437e40a78b5a 0x3842d6897e844f)) (q (w 0xa1c19c8227001e 0x88c3a142278e36 0x3144228845b0447 0x37240de8047138a) (w 0x5443a285ad1422 0x11e113871b05f2 0x73439f804b140d 0x18643a48249131e))) (q (q (w 0xcdc1d942278c0e 0x8ac1168227095e 0x6540de82210662 0x193c0a742218e6e) (w 0x54411082ae829f 0x11c13d87f10b5a 0x10402280aa8443 0x1d0c2198c2509a6)) (q (w 0x11cc30a874b002e 0x2f1409b85f519d6 0x36bc07d814b0e82 0xcbc19883010122) (w 0x11600685ad10fa 0x134c1c8826b0161 0x12c46598c250c0a 0x98c00b88f30e86)))) (q (q (q (w 0x1d2c053892d0e82 0x212c01f8043036a 0x88402282b311aa 0x54419c827b0fe2) (w 0x3a022c0470b5a 0x21740d882b101ca 0x1143f482af144a 0x55c3a285ad04f6)) (q (w 0x30dc3a24045808e 0x29e07e8044808f 0x1c3438a80170e15 0x111c228822281f7) (w 0x20fc0a8801f0252 0x4de4bb8744803f 0x1d120dac5a700d5 0xcfc0e74221803e))) (q (q (w 0x2043a187370d5a 0x64c38642238096 0x56411187110e12 0x110443c874d024a) (w 0x1d3c0a8812908a6 0x2cac36f8c1d02ee 0x88441f80a704f6 0x31042d98a0a82b3)) (q (w 0x20fc0ac8137036a 0x7c19c80a702a2 0x80444580a4803f 0x1fa450881950612) (w 0x28042d9874713b2 0xc14487800f0a06 0x365c42b88dd0ec2 0xbb2052c27b0e9a))))))) (q (q (q (q (q (q (w 0x1d3c05283090b9e 0xf520acc7e9014e 0x113439f82018702 0x1d042498e1b0842) (w 0x16cc3a38743002e 0x2940ac858f0b62 0x7c02380a70e9e 0x88600f804682b3)) (q (w 0x7e3f8801f0e35 0x1d1c3a4896b0e85 0xfd4056873f0e9e 0x10c0d881fb0162) (w 0x54419c800f007e 0x3dc184850d014e 0x146c496890f01ca 0x23540da82af1422))) (q (q (w 0x884053827b0b4e 0x7e0ac874b003e 0x3a01fc37b0135 0x10e42981ab10ae) (w 0xc144cb80a50e9d 0xc24445409b8e9a 0x1d3c4ec87e9032a 0x1fa2052c5b312c6)) (q (w 0x1cdc1248d150612 0x16cc07e8747014a 0x14844be873e814b 0x2943a240a78a96) (w 0x1ea204dc74d0136 0x187c3a787451a52 0x140c427874b05fa 0x1d3400f809b0e86)))) (q (q (q (w 0x29663e87408137 0x337415a8c4914d9 0xc2419a874f068e 0xce43f48a111806) (w 0x1cdc3a185b3003e 0x1d2428d874b109e 0x16cc021874d0136 0x146c3a5884f0e86)) (q (w 0x9ec3a6809b0e92 0x26e21183a28087 0x354056cc9116d9 0xf3c11e88e481cb) (w 0xc9423b82d51b16 0x5c1f08157098a 0x280c2f4415981aa 0x6d61d88e0e8357))) (q (q (w 0x1cda0fdc5b31441 0x8c38d42218a52 0x89e6f187388447 0x3872115c5ab1b51) (w 0xfc45ff426388b6 0xa1e22184dc84d7 0x2f5a158c4471045 0x5a44e042b38a1a)) (q (w 0xbb62e28456856b 0x2e3217cc27b134d 0x18646e5432f881a 0xcde2d38b5c866b) (w 0x34621c8c4490e39 0x143456d43b18046 0xfd62d5885887ab 0x39721fbc16b09bd))))) (q (q (q (q (w 0x14346b943fd8426 0x114e2d48506881f 0x2d8a22bc5bd10f5 0x5ec3b3446b82c6) (w 0x56069801488e7 0x1cda069cdc3107d 0x97439b425b84b6 0x60e0c1873684bb)) (q (w 0x1cda129c2530e6d 0x99c39b426584ca 0x11d6295873684cf 0x1cda24bc51f0e6d) (w 0x95439b44af8a4a 0x7460e8873684ab 0x1cda040c0810e6d 0x1f439b4085810a))) (q (q (w 0x1be037873680fb 0x1cda0c3c1870e6d 0x6b439b41d383a6 0x6be0d78736835b) (w 0x1cda0d9c1b30e6d 0x6c439b4185830a 0x75e0eb87368363 0x14b20dec1bf0379)) (q (w 0x6fc04344d1837e 0x2260df8088810f 0x29a20dfc00d1109 0x15944fe44dd8aca) (w 0x1e34104878e89bf 0x16b451d82aa8a0f 0x186c1338cba8a3f 0x23b446482948a47)))) (q (q (q (w 0x149e1f183a28a4b 0x176423c858112d1 0x5dc277852f0bba 0x9ec21245258a4a) (w 0x14a60d982a8884b 0x1e6a295cddb12a1 0x582296c7dd17f2 0x1f45bd45778cf2)) (q (w 0x18fc13a8a528b23 0x165c22945b18d0a 0x114e6728c15147a 0x3de2cb80f70315) (w 0x62e5f78ba70c91 0x16de2e382ff11ad 0x143439680ed0f29 0x1a0c001817e8beb))) (q (q (w 0xb6c3258647021e 0xa4414986cd05aa 0x9c41538a630346 0x68e23d8986821f) (w 0x22dc1c681b116cd 0x21604284490256 0x1f403981d310ed 0x187e307887283a7)) (q (w 0x27922a0c54113dd 0x224112462b8366 0x1a262a68e528ca3 0x193436583db0ee9) (w 0x2ba326c05900a2 0x22201ec0b3007a 0x38c09440218042 0x2ce03e8c9e8113)))))) (q (q (q (q (q (w 0x1cfa071ccb909dd 0xa439346b7970e 0xa411346bd8e66 0x3a02ec42900ba) (w 0x2cc044812d00e6 0x2ce014879e8113 0x9cc5bb88130521 0x1b6e342869b05b2)) (q (w 0x4a44e88c1f1169 0x2df236fc1650dbb 0xd6a144c5b30512 0x21bc1b7435b8656) (w 0x2ce4245813286df 0x1d8c218413386de 0x20a41c5859d0b32 0x17ec2dc448b8b56))) (q (q (w 0x2bec21a8d230552 0x6f221ac5a10a1a 0x81c19885fb1966 0x143442a82af10c6) (w 0x315c3d846fd8b42 0x3a385c0c901aa 0xcde2ce8409066e 0x15242c28ab5151d)) (q (w 0x10260ce89c314e2 0xb32386c07d1afd 0x6c460a471386ea 0x1c761958adc8e2b) (w 0x13b4251819519f9 0x1082276c54b0af2 0x2b9c51b47379982 0x346c6c7473996de)))) (q (q (q (w 0x3c40c3829e8ec7 0x307419b84ea81e3 0x1045be4187973a 0xab411481bc8ecf) (w 0x61a114c28319aa 0x1cc45041879872 0x22da3dbc129025a 0x1fb6094812d00e6)) (q (w 0xa0415481ad03cd 0x29023fdc6f710fa 0x204e1c0855712a6 0x158a40ac1891195) (w 0xa0c51e481d8622 0x7400d88489047 0x247c16c84729053 0xb6416544739092))) (q (q (w 0x210628587c88597 0x8fc57a810d1a79 0x21060ce884090a7 0x1b8a42cc3131cc1) (w 0x226a002c0050196 0x6b417c485d84ce 0x2fb217cc2f51256 0x20cc2f182f1076a)) (q (w 0x30421dac5c50a76 0xe9c612453b9122 0xd8449e43a79696 0x15740d6851e8bc7) (w 0x219e220880e8a3f 0x16440078d231365 0x48e039807d0246 0x202a2c8c5a30bc9))))) (q (q (q (q (w 0xbb44ad84b311ce 0x202e0ce89248bcb 0x184438c24719fd 0xec640b83b090e7) (w 0x34ca40bcd6d0f1d 0x213433582d306be 0x21de390866b81aa 0xfca43dc887001d)) (q (w 0xeca1f9c4b11b5e 0x2852158c22b0562 0x36cc30248858876 0x15244008ca8910f) (w 0x12c4440880b06f2 0x276c64a83b29003 0x15ea445c45102e6 0x212c654457b8a7e))) (q (q (w 0x5cc0444895801e 0x8c41d9408988a2 0xfe2118c173139e 0x15246268573046a) (w 0xa4446c83469137 0x131c23c85e905a6 0xafa459c285026e 0x17142d588b304ba)) (q (w 0x3243a2873d0ff6 0x74c0928543030a 0x18e42d5873b0ff6 0x6241e841258b6a) (w 0x4962da8639024a 0x22642fd81951b05 0x166c2cc84e10a2e 0x1f400741d38b56)))) (q (q (q (w 0x3082039c07300fb 0x54414284c7060e 0x18e42e281630a86 0x285a15fc7fb0b6a) (w 0x1c3c10586fb03a2 0x1e4c3e58163060e 0x6142778027057e 0x1fec2da86390a86)) (q (w 0x4943a381d302a2 0x16d431c85030e76 0x60e0c1890e824b 0x13d2070c0e112fd) (w 0x5643a441858c92 0x1e9c62d806882b3 0xc42d8865302b2 0x1c6c06a811d002a))) (q (q (w 0x1d0461b85c50b9e 0x16d431c87450e7a 0x6c44ec4069824a 0x5661818182824b) (w 0xaac0d682f10389 0x1a413d815910fa 0x16d431c873b0b5a 0x8ac2a383b280d3)) (q (w 0x1cec3fd81e103c6 0x399a0acc50300d2 0x1d0439f874d08f6 0x5663a281590e7a) (w 0x5c23d8e670f41 0x6b650781c48307 0x5c23d8cbd0f81 0x6c600f87450e82)))))))))) (q (q (q (q (w 0x564092864f1029 0x6c453941d18e76 0x5640d681d10e9a 0x247a034c0690e76) (w 0x35742098b0705aa 0x131c596854d0d12 0x9c459883e11206 0x1cfc3a3874902b3)) (q (w 0x2cc419e810e835b 0x104c03241b184e2 0xc2419f80bb00cb 0x6c448f88c714c6) (w 0x1d2439f874707c2 0x173c2d58429035a 0x2cc408741ad8b8a 0x44c0d6410f84e2))) (q (q (w 0x104c1cf41ad8e82 0x7b465841d1819e 0x1a40d6873c83a7 0x1d3423d8e3c835b) (w 0x1cf43a084290226 0x6b63a28069035a 0x5440d88bd90251 0x1efc3e087a102b2)) (q (w 0x9c408980170306 0xe1c3d7415994e6 0x5643d987b50307 0x16d40d6845f0e8a) (w 0x6240eb415980d2 0x27bc1858ac8835b 0x35742b6852f160e 0x7fc2638479079e)))) (q (w 0x6c61f085b51206 0x11e40f1c30513dd 0xcfc2ba80bb0a5e 0x17142d585b50612) (w 0x3c400740bb87c2 0x20fc18288571cae 0x316c0d881510e02 0x3c63a4874d0b8a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,18135842856281024625795076),(3,220453289377796),(10,382835107062423557),(11,8120885333),(15,100609676443681),(16,7379382258549992243241),(17,12953264180),(18,132506184319048),(19,116561655931021),(20,139102516093015),(21,990910679573217413),(25,972861642083794953),(29,2535573578398336025481854035804204),(30,7674638256168252833927),(31,66498779058382577106346057),(33,824226905892225049),(34,9408875406115842981921),(35,123155503390753),(39,216195324518277127),(46,9334737114967692730421),(50,153823748624187642601982668702929125548036),(51,4685909891720541315093),(52,42374010713469195589204255813686181928),(53,1144049557564457012),(55,79723788034088),(57,84122438541352),(60,80274080735272),(62,689131016531525672),(64,84122371432488),(66,968384433085423656),(67,7379346223155702169641),(68,1013427027099983912),(69,38388006873149258003284014),(71,7121222419309793493125),(77,14647075122632445861906),(81,16643711061),(82,1139534415212478548),(83,75260318252968777603358761),(86,4169428082003217555476),(89,9334953287748799856712),(93,190836766440957332454400034352565059112090335141330977),(94,508963388110790697),(96,8523382169133892935827),(97,100067571884085),(99,968374535534575763),(105,46246910292996816818995255),(108,1148557009912299708),(112,9076662876009137332276),(113,8707854111820072910996),(114,34155954847770358214729753),(116,117107988783156),(118,16711688345),(120,23295358739309994270223627613775207720905423093800),(122,77380661375799829842084023),(123,138000320208948),(125,1117010369560313872),(126,15503646772),(134,1819489987813892140),(135,2089301140554951161867718759874584),(143,16979255381),(144,116011094540340),(145,569517405213601089508321861672),(146,968374534258720808),(153,9408825884671951413449),(155,123154966519841),(156,1148557008301678808),(157,74357129229057795260227592),(158,10805780496),(164,9224227824150619832372),(166,8117549280517546090629),(167,8117414157132474925108),(169,508942496047505425),(172,347127895764739650266761263643313884799016),(174,1139547610023141430),(175,161083285872644),(184,1153054008711504025),(193,7896161288798010613844),(194,279794096210699653364920139780),(195,9187451443337139265588),(196,11073388584),(197,14942277077601376845828),(198,11611185204),(199,8338811121961370976389),(200,1121520016569147446),(201,55313042283370591749333065),(209,4612172460519162650677),(210,3800421132488487018521),(211,252558206272996199300352745478),(212,10201260087),(213,9335115471768526487716),(214,792724803009544232),(215,96218475716648),(216,2821370975908646339996442681359848454354296864),(217,127005875298344),(218,9334975827191507599500),(221,9408708775686329204896),(222,1035923583015108649),(223,66498963705999737238945927),(226,103366374359080),(232,123616096532843496781291541),(233,62127776178221),(234,138001326964788),(235,792724804889280552),(238,1432213955031851062),(239,220455974060076),(241,626472622134718654160500686900),(242,77078245453459833969139895),(247,279807697290302658488111005712),(249,436899746289295377),(251,571992890830880815),(253,968374537145335871),(254,463924093772275785),(255,508942495712141344),(256,572025879065714761),(257,69826370838587),(258,25692330268202602261020678),(259,2039848),(260,14295834777),(262,9445818456959444811921),(267,30239925592079),(269,1013427027905683604),(272,16174882856),(273,12952436760),(274,7674566190327542120582),(275,1139537163924963430),(276,74357424376948135702872105),(277,9445881515601102069975),(279,1035858154086539272),(280,77380144799408473029222553),(281,1035897741673111646),(288,378322711275020294),(293,72846488364282292471103628),(295,116556621946973),(296,33852284393686771224117264),(297,106114751782952),(298,97318524297256),(299,4686031508153813434415),(300,139104395731121),(301,106114751766568),(302,97318390079528),(305,1148554810687758489),(306,106114751537192),(307,132504104607784),(309,1085480223091335304),(310,1013430326977044532),(317,12282388532),(318,12550823988),(319,12013690932),(322,1080973871396167761),(323,9445881507353758081184),(324,69521204589672051368247479),(325,1139516821348810801),(331,103366039732276),(332,103366039601204),(333,135800693096500),(334,846774597487591476),(335,103365100077108),(337,83568588398613),(340,12752183462),(344,633902377990588240362607222937),(345,9445881521099935449310),(346,140750441865361),(348,37478951158557066876256294),(350,9408947495056700874935),(353,9076834030941080535177),(354,8117549265121833009292),(355,14228070487),(357,68723436593172),(358,968391031027605556),(359,9445881518899099820187),(360,25389729855899471699968021),(372,14295441480),(374,1148557008100319425),(375,102815344263220),(377,140204712927447),(378,106115557072948),(379,12953559092),(380,9076667382909312073768),(382,1148557009911996468),(384,12684992564),(385,139100905906228),(386,16980090932),(396,14905478154053365456928),(398,106115690905654),(400,140202699579596),(401,88254721026087579625398276),(402,292763115857379348),(403,140200686117036),(407,8486502191234593251475),(410,9408924968811555643564),(411,616559429417641902412424970372),(417,3099161102320341663748),(422,131957436235943),(423,9076811516241478590662),(424,968384433085481113),(429,9445881489759424348320),(436,139101979877521),(439,118761551634565),(441,116551789518869),(443,1769943792292634630),(449,391853304319385607),(451,62129319977047),(456,8523364150336397279385),(467,1148538315932836041),(469,4612194960922965811241),(470,1646704),(472,609133602681357530345665404980),(474,77380661434359820882386996),(475,8744729581171271843976),(478,77077212210585878355787846),(479,1148557006959288372),(480,4649079440771954163756),(481,6912925777),(486,436871705521192977),(488,139099228020788),(489,314456416978594864540265103366),(490,631425591586592153365460287678),(495,53332622442513),(500,123709689569481),(505,9445881516150522306761),(506,1148557008301686999),(507,9445881507354093748369),(508,594278926082371302174263197832),(510,69825900978223),(512,9076653868811560231047),(513,1801487135586017298),(515,120411020501140),(516,631424986090592553798444965929),(519,631421964366411451708906930366),(526,68726724984883),(529,1787969185918369801),(530,959370087005102132),(534,42374132308876501307519803347486507056),(536,122060287959238),(538,77078208451877048350736567),(539,972894631594893445),(553,77077544396111991430168759),(555,572025876515356719),(556,869299194305052817),(558,9076622334264896897075),(560,1148557009912258713),(565,972861642084860049),(566,9372053998112584949958),(567,9076798001594171441305),(569,309511305987302251089151295506),(570,16711753768),(571,25994598616594405698773012),(577,123709488275657),(578,139096341798996),(580,247727118711201797),(581,631419243471588509309004464281),(582,139104060399804),(584,9335047914476721348704),(586,16980386013),(587,1974312),(599,1646632),(602,835656),(612,9482734463104530923718),(613,1153061709319717052),(614,563009333559468052),(616,1117024664419893289),(622,1116954834894135313),(623,4464621016580968751121),(625,9445881516150320717996),(629,972894631594598548),(630,7969961814376248647783),(641,16980295892),(643,864775246732394560),(648,1892392),(649,178676478189572),(650,563003285440184340),(651,15235268791),(652,571987392802971689),(655,77380661380285835135803432),(657,1148550409083887656),(658,68312168067065630916313141),(659,436889300727111688),(660,127006345191464),(661,2576175524018721153735848651767828),(662,76171181937636324149952553),(669,17114833137),(672,626472622134664608764942352572),(674,1017926228882333748),(689,8523849790),(692,4686036006802416959543),(696,9335178530960543686844),(699,1765463834782605328),(700,824228558381310046),(701,77380144857950869467300013),(710,38386973832974677137629204),(712,9445872513899807907892),(719,4685968447310448222249),(721,139101174472756),(731,140754468692161),(737,8264825944947502260245),(744,138544975421525),(745,563017579627978772),(751,9408979012556504358964),(752,917576),(753,210471872120571476263527661574),(754,9445881522746920968385),(762,136896043286552),(766,1139534963693428788),(771,1153061708313116862),(772,1368207),(783,1148557009375305911),(787,74357424381469331073163401),(788,1121528813467656345),(789,9408879915220948369448),(797,324297107529842692),(798,213856219611140),(799,216055242866692),(800,382846105198592005),(801,218254266122244),(802,414377898519330836),(803,213858904293420),(804,222652312633348),(805,3318039),(806,34155253785918914773008393),(807,10000318516),(808,4219236421937902848173483385454633),(810,138000991248478),(811,106113677393944),(812,140200686051380),(814,3252501),(815,869299194304921649),(816,3318037),(817,3350805),(818,3186967),(820,3252503),(821,77380587593326026394345497),(822,9187491980684071469249),(823,572024230267854903),(826,508960090515578897),(830,414377898989232148),(831,3318049),(832,1787958190802116614),(834,3219749),(835,3252517),(836,62129655570505),(837,215426956307208103529487204373),(838,3350821),(839,121502545084448),(840,17531453724441157293981700),(841,3252519),(842,990910679573217433),(843,123152819339360),(844,1892424),(845,216057927548972),(846,26643054691),(847,217707194990636),(848,27381252195),(849,222105241501740),(850,224854020571180),(851,69826370822199),(852,727939572700690847966047551493),(854,572025878663061566),(855,311980235037594164794558038020),(856,3350845),(857,3187007),(859,109959686529111),(860,56629077106735),(862,5608368711287790272536),(863,127006345191596),(865,3219781),(866,3252549),(867,900819986871287833),(868,3318085),(870,1819489987679658030),(872,218258897035268),(875,3318109),(877,14499703821029274386472),(878,972895729294246041),(879,972895729965523097),(880,3219821),(881,18135842856281024290144260),(883,18135842856281025699545094),(885,3285357),(888,140202833862860),(889,436900845800923153),(890,81373725884456),(891,140200014921900),(892,160948225071494442935776231428),(894,9408960992660772282546),(897,139100905013300),(901,67707778903647234107318293),(902,972894627769131048),(905,968391028141760564),(906,1148524020133584936),(910,1148536115432972340),(911,131404391702703),(923,76775054691295452928295060),(924,7969961783588983463998),(936,69825498636320),(937,436884902144081945),(938,53332622778400),(939,436889300593090577),(940,1080969473349263401),(941,72542928739281935305875494),(942,572024226576769071),(943,900782054391398432),(944,16980287540),(945,4381532826992848619902537696616486),(946,123709488275508),(947,9076770979996406718599),(948,279805279438555332391464910852),(949,9408979020254428274903),(950,7969952822022145548340),(951,4685756755037546512428),(952,1148557008704118973),(953,140202833797333),(954,1459212464125714502),(955,139102583201876),(980,2039880),(987,972894628239056936),(993,1121515609998917656),(998,1148557008704340161),(1010,463922444504809545),(1011,1974374),(1012,135252682399796),(1013,69827377741886),(1014,118757994471464),(1015,563009333223923780),(1016,79169199546393),(1017,7584186416),(1018,110511187443849),(1019,382838957635182617),(1020,382838957366747161),(1021,140200014872616),(1022,2576009637332894140240437096529924),(1023,572024230469492798),(1024,633902377437118297076432035881),(1025,105562780213273),(1026,4685981960860659458085),(1027,14295408774),(1028,9445872497405791477908),(1029,495452588020785193),(1030,29139474259987),(1031,1148539965267435730),(1032,1148557009912430812),(1033,4686036001306335322167),(1034,100615246479400),(1035,1139534415010627648),(1036,1157562001888608320),(1037,84119082147849),(1038,69827377504311),(1039,8117526762517664243845),(1040,572024230469156911),(1041,140200686051475),(1042,977365238222078024),(1043,1842001386330562566),(1044,37936842579973),(1045,968384434159108228),(1046,6715299436706505596949),(1047,508966136890007593),(1048,563017027187785773),(1049,1153061709319610556),(1050,999917878962102407),(1051,141304224686144),(1052,1148557008301686972),(1053,10805780544),(1054,32989040255012),(1055,10268876852),(1056,8892339502624784326695),(1057,387322763301404676),(1058,69827377569800),(1059,1080917243191697440),(1060,30240126828564),(1061,9076694405056833142919),(1062,1153060609002799292),(1063,16979533911),(1064,140754200305879),(1065,14905261975772955222054),(1066,140754200232119),(1068,572025879065534511),(1069,117107988676660),(1070,9445872508949119574056),(1071,1148557009039925463),(1072,990910679707459732),(1073,140200484724914),(1074,572017632728301606),(1075,9408839394920943468697),(1076,19647000139804861551255560),(1077,105007722922016),(1078,1139529467276443801),(1079,1810645),(1080,3800322043399268081672),(1081,3800358077694784905233),(1082,972894631259349139),(1083,5192923329040604049862136034672693),(1084,139100503089204),(1085,8302003217600370327684),(1086,140200551833772),(1087,328801257114370053),(1088,77380661294669605875671081),(1089,10805780576),(1090,1148541614467752146),(1091,9445881518899099959486),(1092,123709353566344),(1093,77380661380305078602703001),(1094,633899656173320000190058741935),(1095,563009331411722260),(1096,2072797),(1097,4575080794195117850661),(1098,42374132395544696949446846597471289476),(1099,1153060609606819892),(1101,39881687938962874232937166036769054800),(1102,14631477445),(1103,14362787865),(1104,117108257235078),(1105,1126021967398928531),(1106,508942496181854240),(1107,8302034753247283585169),(1108,69827377725500),(1109,571992890495336480),(1110,1139529467276443853),(1111,1013430877068910805),(1112,571992890495352870),(1115,10268876934),(1116,1134976931260276789),(1117,7969898751338826858642),(1118,983142),(1119,38387195238940657437827113),(1120,1148557009912316124),(1121,900803498021822473),(1122,2089249138005804045390101610545156),(1123,46733271146501),(1126,572010484829143110),(1127,34088551882790),(1129,16980091054),(1130,136901949841460),(1133,4686035998007666155573),(1135,84122572824712),(1136,572025878663045193),(1137,571992890495377446),(1139,16980484314),(1140,1153054008711504032),(1142,563000534983155748),(1143,508960090381426720),(1144,562985691710398496),(1145,140204578291884),(1146,37783101264002721608179737),(1147,508942494772543496),(1148,508960089106333704),(1149,4169401049959085973529),(1150,12214525977),(1151,7342313101425507639321),(1152,563017031214440493),(1153,508960090515644448),(1154,9445602263832203878449),(1155,90712930852872),(1156,138001393885276),(1157,504463085541900332),(1158,9445881489758954578080),(1161,382836208453320729),(1162,77380587570808037050081478),(1163,106115691372596),(1164,9076694401208206639236),(1166,4612100396326712680473),(1167,32989040254996),(1168,562985691240636436),(1169,508960089106333764),(1171,213858702794756),(1172,328801260268757017),(1174,12685000756),(1175,68725651431484),(1176,563003285440069692),(1177,382843355278901268),(1178,29319587400945798593454105),(1179,97868145918004),(1180,69825297178686),(1181,19647369106213182938324996),(1183,105559626096665),(1184,990895282383364229),(1185,1139548159443697837),(1186,69827377741871),(1187,69825297104947),(1188,14905541237433698803765),(1189,1148557009375174839),(1190,122606351818844),(1191,4169401049959085973511),(1192,2361467000100808409132),(1194,69826572460094),(1195,14361747481),(1197,16980353237),(1198,572010484829126688),(1199,563000534983155732),(1200,131954817900625),(1202,990910679572750469),(1203,1013430876733325513),(1207,999917329071923353),(1208,1108009767241474203),(1209,563017031214342189),(1210,123708011634800),(1211,79171347292193),(1212,279805581411845898707698786324),(1213,508960090515800137),(1214,4169459609948582846505),(1215,1107991073731543092),(1216,7933005263191407755399),(1217,9445746397715198877729),(1218,140202699579488),(1220,2535581007850779731441294495596550),(1221,562985690569449504),(1222,972895731307413637),(1223,328789163828887577),(1224,572025878662881305),(1225,4685981958109867147281),(1226,1974392),(1228,9445881489757880590388),(1229,2039910),(1230,508946894765039624),(1231,572024230469492830),(1232,39037293445129),(1233,9298113876332685008950),(1234,15101239449),(1236,77077544414117043620905126),(1237,549493036447866899),(1238,136904298913985),(1239,1153027620231110816),(1240,1040455223679312073),(1242,4648867771589668995111),(1243,1148557008100139191),(1244,12953559214),(1245,1153045212618424494),(1246,1144053407936053374),(1247,463922444504735782),(1249,495452588557656105),(1251,1153027619761291424),(1252,67627347927110),(1253,77380661434348274332541088),(1254,69827377872990),(1256,118757994471557),(1257,972894630654484501),(1258,508960090381033489),(1259,508946894630821896),(1260,118209782267956),(1262,562985691106353184),(1263,1139543209829392544),(1265,1148557008301646014),(1267,1108009218291196117),(1268,15100813376),(1271,626472622134718654160500687036),(1272,572025879736934494),(1273,124807187562548),(1274,544758604907044910778602954773),(1275,562979093835259945),(1277,77380587521266241387331744),(1279,9445818439364641030196),(1281,138004548583588),(1284,127006546518188),(1286,123709353918617),(1288,135252212572212),(1289,1013422626838839429),(1290,1148541614534877394),(1292,1107991623487602860),(1293,572019282331623472),(1294,508967237542346769),(1295,1080943079768596521),(1297,37936372719621),(1299,76472675504764283819761758),(1300,3210111784389709971460),(1301,9408947495607329104049),(1303,6494006103054195196039),(1304,19647295310230786880356356),(1305,8855337958878606925848),(1306,140204712763580),(1307,572019281995808830),(1308,544757998046121431976292982854),(1310,140200686051506),(1311,968384431541919892),(1312,69827377872958),(1313,77380661402831873436532908),(1314,2292167330481554187828605961412626),(1315,633898146602546530435076145214),(1316,4169401060404647960601),(1317,7047444454062500708488),(1319,508960089106317320),(1320,31131979875570177766735876),(1321,88253983147315782721110020),(1322,91812442480676),(1323,106115355779217),(1324,218256749305860),(1326,1139528367697477686),(1327,283757016315666440),(1328,508942496047636512),(1329,3173222820734921252885),(1330,387339255975821316),(1331,77380661434356521609445591),(1333,4575080794195117850668),(1334,4575067281746565644332),(1335,378330957410779140),(1337,963886881375723584),(1338,69822679752751),(1339,9445881521099398504638),(1340,132506252427473),(1341,12953329680),(1342,4612122914325856264217),(1343,139102651064521),(1344,175375997321260),(1345,4648867771589467684908),(1346,4648867771589669011500),(1347,4685981958111276490793),(1348,8322211925),(1349,990910129817329812),(1350,68725651234869),(1351,9408965508355497582782),(1352,69827176046639),(1353,572019281391910959),(1355,1040453574143418569),(1356,4575080795294830805029),(1357,9076798001594171539657),(1358,1108007568553976009),(1359,9408979020803647135934),(1360,1139542110049198132),(1361,9408924967160811806772),(1362,463909248687333417),(1363,247725470450524196),(1364,68725651152941),(1365,68725651284027),(1366,6913015815),(1367,382828510462550021),(1368,56631426277449),(1371,9482446177196128600118),(1372,787368252881775604444546121774),(1373,463893304023654407),(1374,69825297080375),(1375,69825297129531),(1376,4685981958111276572727),(1377,1157494381789184064),(1378,9408924972110560370878),(1379,990910129817288852),(1381,4685981958111276752969),(1382,360328107062009881),(1383,69827176439840),(1384,572025876515348512),(1385,53332153016328),(1386,328785314934104084),(1387,436889300592959505),(1388,22542538678277),(1391,122604070346814),(1392,77077913200375332196450464),(1393,990910129817288756),(1395,118761684983879),(1396,69827176439870),(1398,62128917299292),(1399,9408979020803646873652),(1400,1148557009375428796),(1401,1107989974220161063),(1403,1148557009375043636),(1404,4648863265240792809516),(1405,999917878962176183),(1406,7969961829224622252167),(1407,1148539965200310470),(1408,9408947495606255362220),(1409,117110941868084),(1411,558506281070346284),(1412,122060287959111),(1413,140754468946125),(1414,1121517267924459668),(1415,4685981958111478079561),(1416,563003286044188704),(1418,137999716352052),(1419,1108007568553951303),(1420,623994323171292798251346698293),(1421,117110941712436),(1422,562985691710398512),(1423,1040453574143320217),(1424,463901001410486308),(1425,77380661420849021933371614),(1426,1040453574210543748),(1427,8117490733720645304465),(1428,1148557009375371469),(1430,53331213451296),(1431,4132561604457372418052),(1432,463906499438460975),(1433,2140070035821533798404),(1434,6913015889),(1435,62129655570512),(1436,1148538315999994054),(1437,5172623582532897679568312717508646),(1438,110016861820450413839032364),(1439,140754200223897),(1440,436900845800595473),(1441,4685909879624235933721),(1442,1139533865389334624),(1443,1139547611433017560),(1444,328780366661976081),(1445,140202431152343),(1446,562985691240636452),(1447,572025875844210733),(1448,1139547610023387289),(1449,563017030140862524),(1450,309503145848709327832360493081),(1451,1148550411634352305),(1453,8302034751048126169248),(1455,463922444504735795),(1456,4685936901221664596009),(1458,136905774383158),(1460,69521167687169556727668870),(1462,62129319985225),(1463,572019281996005438),(1464,9445881489759759859872),(1465,69822587381744582301843601),(1466,314454301432251563378183651334),(1467,68723436593188),(1468,97927160843884165281136689),(1470,1108004270019092678),(1471,123709353959572),(1472,140204712829121),(1473,69826572435539),(1474,140204713058492),(1475,69826572378185),(1476,8302034751047589240992),(1477,120960709206217),(1479,9445881505702342967468),(1480,1787975784867209222),(1481,508946894630887441),(1482,1153060609606721729),(1483,508946894765105169),(1484,544997682218082321),(1485,3578997148809330630676),(1486,117108257234996),(1487,1842040971433844782),(1488,495452588758982663),(1490,1126035162276708530),(1491,50583239294995),(1492,9335178538107838930996),(1493,1117010369560707136),(1494,50583239565331),(1496,1040450275608510599),(1497,74357424408490929508909190),(1498,1153060609002799297),(1500,563000536660934676),(1501,140204712886465),(1502,69827377897520),(1503,123709555384467),(1504,13429788194142123778089),(1505,9445746396616225120401),(1506,122608030015634),(1508,136904097587413),(1509,972894631594926228),(1510,328789163828887559),(1511,436884902143926289),(1512,4686035998007800373303),(1513,4686022496006085025847),(1514,1013428677710028948),(1517,139102651064473),(1518,66498963782546636447826065),(1519,138003609223383),(1520,9445818456958974992544),(1521,1139508573870653492),(1522,7895855035226115022873),(1523,572025879736934462),(1524,1121517267924459716),(1525,1139537157682937943),(1527,1824004580007124998),(1528,571992890830938160),(1529,9408852908469007302810),(1530,1480776852314290057359377903534084),(1531,1108007568822436055),(1532,508967236401635369),(1533,1040449724912705683),(1534,1121514514984083508),(1536,139104395993140),(1538,990910129816936500),(1539,1148541614467260563),(1540,130299711848496),(1542,4612194978517903646793),(1543,1112515566226948150),(1545,9408911456361728368806),(1546,140200686051494),(1547,9372080965826292457557),(1548,9445818439365111021713),(1549,14905230449475850674213),(1550,959367336950964276),(1551,7969961814378463568007),(1553,69827377684542),(1554,140202431144134),(1555,30829748465705265861550086),(1556,4169428067157797052452),(1557,1013422626436186257),(1559,963886880704634934),(1560,139104932864215),(1561,4612194960923569856553),(1562,117110270623796),(1563,83569393803297),(1564,100615582687284),(1565,13429720613758158938149),(1566,8302034751048126169233),(1567,76473413523137769741950997),(1569,9408924968811555397777),(1570,1013431976379072665),(1571,9408965508355497320620),(1572,571992889958408224),(1573,563000534983090213),(1574,131957436235919),(1575,563000534513369133),(1576,1148541614467629209),(1577,56628540219439),(1578,88254721147695765486141477),(1579,118211795820692),(1580,1148557009375518910),(1581,9335178463332792803345),(1582,1130538761300140230),(1583,77078097870495646521802942),(1584,132501352529944),(1585,572025879535558743),(1586,3800358072196287201305),(1587,140754468946138),(1588,609133602644441458771784704025),(1589,59927746158624),(1590,8855473044871222468647),(1591,309503447969474753250602401796),(1592,13429792697192800550956),(1593,4648863265240792793127),(1594,1153060609606721724),(1595,6510313504),(1596,4612122914324513988633),(1597,3136275291041106698257),(1598,1139534415213011092),(1599,9445881518899099844731),(1600,1013428677710069908),(1601,14362288213),(1602,1108009218089877719),(1603,9408979023553500029150),(1604,123710025162956),(1605,508967235126427693),(1606,495452590436966473),(1607,524930102672417253277450035241),(1608,54432000286740),(1609,238718270792998917),(1611,1121513415942283412),(1612,29140346839060),(1613,10773132748769539981316),(1614,1747425245675167748),(1617,14647097630733031964697),(1618,136904298897532),(1619,2068956826090948387987620001529860),(1620,1148541614467727558),(1621,9445818456959444689056),(1622,62127776063527),(1623,1139534415213011140),(1625,999917878961823879),(1626,999917878961578119),(1627,123709689569425),(1629,1153061705292841113),(1631,563012081197359145),(1633,1153045214564901017),(1634,136904633532488),(1635,135802303840308),(1636,572024229395505220),(1637,21460573363691889757585447),(1638,26391030702085),(1639,69825498677321),(1640,508967237542551600),(1641,9408924967162288283820),(1642,118209782268051),(1643,609131789255712054971575377952),(1644,123709890969813),(1645,999917878961954963),(1646,35738289020960),(1648,11953868502269360668676),(1649,67103352950413652806238343),(1651,314474553079579449162203340806),(1652,69827377897580),(1654,8117549265121832960133),(1655,7933005263191407755409),(1656,234200376172134404),(1657,9408979023553701331157),(1658,87045352525140980528250889),(1659,4685909879623900274705),(1661,463904850171043881),(1663,463901001410486280),(1664,4685981958109330333737),(1665,2324505951910792208401),(1666,7969930299079092658311),(1667,123708816695429),(1668,87971198992517),(1669,999917328266371217),(1670,572008833883758630),(1671,8523849799),(1672,1842007985816510510),(1673,4612122914324849532953),(1674,436884902143983641),(1675,4685936903971114770473),(1678,328789163828871193),(1679,4990042280206309504225031604084884),(1680,8523849809),(1682,56629546967087),(1683,69827377856572),(1685,4686036006804967137335),(1686,40878264100173258244856219515085987865),(1687,38387564200843729929953321),(1688,495452590168531017),(1689,382843355748802585),(1692,126457260597391),(1693,17531453764976303054987285),(1695,69827176489057),(1696,378340305340112902),(1697,123709756711113),(1698,69826370871355),(1699,572010483352526873),(1700,69826572320816),(1701,62128917241888),(1702,283753167957860360),(1703,572025878663061551),(1704,508942496182009897),(1705,968384431541919880),(1706,62128917299232),(1707,68726724976693),(1708,1153061708313116735),(1709,563012080190865453),(1711,62129789599789),(1712,139102583955577),(1713,105007723020320),(1715,13221224521),(1716,4612194978517299568672),(1717,37783101264013718066831385),(1718,16980385985),(1719,631423777828923345246220566700),(1720,67627347927078),(1722,56629546852399),(1723,3800452665382795665449),(1724,463909248888594464),(1726,56631426015279),(1728,463924642588205063),(1730,2398355985748178935849),(1732,9076798001586788524070),(1733,7584079920),(1734,1751935993403334700),(1735,549710667369639997507639894057),(1736,360328106927661061),(1737,60480052543583),(1738,1148522370866495654),(1739,15101304956),(1740,12953329760),(1741,26391030841351),(1742,117106310848599),(1743,1108009217888542924),(1744,959370085729984564),(1745,69827377684562),(1746,436884902009765913),(1747,8523368657784918917252),(1749,309518863765945724329156526121),(1750,15101305050),(1751,1843421),(1752,1783487578738401321),(1753,17114816716),(1754,2039920),(1755,4685936895723972141081),(1756,572013781216280623),(1757,9334872225705963733044),(1758,1787959292192882713),(1759,9372085469423033810968),(1760,1139542655241158743),(1762,2535578526833688850093398754164756),(1763,8855396532612066312278),(1766,1144030862041358423),(1767,1144031967324389497),(1768,14363033721),(1769,441397847553171506),(1770,9445818456959444689089),(1771,19663732835),(1772,490925348289355796),(1773,572025875709927444),(1774,292763115857453076),(1775,123158792028256),(1776,1139532215182164040),(1778,1974344),(1779,68726725025851),(1780,314474552378625695109095997484),(1781,68726725247027),(1782,382841706414252057),(1783,69825297096763),(1784,136903762026520),(1785,118211795755161),(1786,243207575426875396),(1787,382836208453361669),(1788,860271098221568048),(1789,136903762042976),(1790,623994322433242836887278977048),(1791,990910679573143686),(1792,1148550411231912081),(1793,572024230469304367),(1795,314462765019847561098163421208),(1796,4611978786491718869033),(1798,270245117720600596),(1801,4169401045560502591513),(1802,77379554490089513793355921),(1803,1153061708313092311),(1804,62128917282903),(1805,14295408692),(1807,53332153016352),(1808,118761551667348),(1809,118761551667353),(1810,563000535318700052),(1811,563017029201076269),(1812,4685981958108189401125),(1813,38385424153325907137044505),(1814,60480052420646),(1815,609136020532852632870462947481),(1816,16980385856),(1817,572025328839942191),(1818,1139545960756207829),(1819,3800416635486935908356),(1820,2990397),(1824,4685981958110337048617),(1825,139100167544884),(1826,61026586763311),(1827,4169324478868675223593),(1828,1639378991356272693),(1829,270246217769164845),(1830,4169459592355054501933),(1831,35738087759892),(1832,508967238280945737),(1834,8302034750498168823961),(1836,136904298946775),(1837,572019281995890735),(1839,633902377437149883854595858484),(1841,999917328065290387),(1842,34088551882759),(1845,572025879736934487),(1846,4612068862333228113973),(1847,122604070346862),(1850,118210453495860),(1851,103366038814757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c0c48b150c01 0x544380883f0102 0xf8460684c70946 0x1d2423d81f30b56) (w 0x16d407885cf0c72 0x1d0439f80170e86 0x1d1439e806902b2 0x3c607f81848103)) (q (w 0x56619189270d05 0x11c03481b10e99 0x1c6a0c2c7490102 0xf1453e42ab9ad6) (w 0xaac39781571622 0x61639f8081030a 0x15242b68d5f160d 0xc24185830f0c16))) (q (q (w 0x14bc34442ab8946 0x1d4c16985e9057f 0x11e41f085ab0556 0x60c2e281571206) (w 0x1b2418c41838f72 0xf243448b790baa 0x55c48181831b16 0x1c9c3d987b51492)) (q (w 0x20403481850f3e 0x31da034c7450e7a 0x125c034408188f6 0x60e1928b3280d3) (w 0x6160ab801f0e41 0x6447889dd1275 0x2ab2178c921169a 0x59c09643078afa)))) (q (q (q (w 0xc8e179874c8633 0x301c03984470631 0x1a218cc0691906 0x12641fb43258646) (w 0x1d3463d80fb0c22 0x16d419284630e52 0x3ee18c8069002e 0x1a343778b6d1679)) (q (w 0xa540fa858502fe 0x247444785d30522 0xb74463871b01aa 0x8f42aa8572864b) (w 0x5fc341864707b6 0x37b4447829503ea 0xb743e9872d01aa 0x3ec16e88c7064a))) (q (q (w 0x16145b640fb8632 0x2a0418d43258522 0x1a242ea8c908637 0xf16192839f96da) (w 0x1c8c06a82f30f36 0x3ec5d587950f2e 0x3ee03485b50632 0x1eac25c8de107e9)) (q (w 0x4b218cc0170f42 0x2094603816700e6 0xfd600b87a10972 0xe262a6838909f1) (w 0x3541488585040a 0xb743d383f50e4a 0x153401d42058f4a 0x1e3410283188077))))) (q (q (q (q (w 0x225a07dc06901f6 0x1d34102c6110b8a 0x4ba18cc0fb00d2 0x20fc0b38ce300fa) (w 0x3ec2588c07088e 0x1bc054407d80d2 0x24b43278143013a 0xf404983b28153)) (q (w 0x2740f3412f996e 0x134c01e80b10122 0x1bc097822b190a 0x102c5d941438b56) (w 0x132426d43f58b56 0x30ac1f7800f018a 0x3161d983931426 0xfbe32781250e75))) (q (q (w 0xfbe1f788150e75 0x4bc2e681350291 0x193c0b580a90286 0x4d62b08a8e8153) (w 0x2a412e825511e6 0x2fca054c7010962 0x50c09782c90816 0xe941b08006825f)) (q (w 0x15ac09881190ce6 0x16fc6f382770582 0xdf404d400781fe 0xf6c3888c530d3e) (w 0x54411a812f000e 0x356c1a3834501fe 0x40c23c80a90612 0xfbc064864f1772)))) (q (q (q (w 0x9540f3400782a6 0x624177814304ba 0x5ac380409b8e02 0x4be0a987008153) (w 0x12c46d783f50189 0x54c054812f0b56 0x54c05480070136 0x1052003c7490e36)) (q (w 0x15bc2c183970baa 0x153c6be8d790ae6 0xb7c19e833b15f2 0x71439d409b85ae) (w 0x108c08e40c585a6 0x40c351869f17de 0x4541cf412f83fe 0xb7c16b80ff025e))) (q (q (w 0x1c3a480c50e8e 0x3ec034807d0e36 0x1062003cc830632 0x1c39e4069873a) (w 0x358c15640078e7e 0x125c003874080fb 0x15741678332800f 0x102c2438e1717e6)) (q (w 0x3162d584b10c32 0x83438388031691 0x2dc207dc0d51b5e 0xbfc0b2812f84b6) (w 0x1d3400386131976 0x3c0398d088287 0x1cec0b287151046 0x33c4c486888293)))))) (q (q (q (q (q (w 0x2d4a12ac271123e 0x10b212ac255060e 0xd4c11a825b04a6 0xc24531839e84bb) (w 0xf8412a82d304ba 0x1d242d5842908f6 0x52401181650e8a 0x1c0a1873f0e8e)) (q (w 0x184c2e28c668287 0x119c0038b4b0e9a 0xe8a0a4c5b50286 0x23bc056811b06fa) (w 0x1c6c3a4847b07c2 0x5243a3873f0e8a 0x14ec3a641438286 0x95628f89b88293))) (q (q (w 0x1d320a1c4970285 0x9762f6831d13c6 0x1e12156c2bd0e41 0x16ac15e80d5078a) (w 0xb2415e87828593 0xac42d5825d055a 0x4bc1ae425d8c3a 0x4be30e816d05ee)) (q (w 0x35b43a6425d84ba 0xb2602a89d6855b 0x3543a4839f0e8d 0x31fa167c71b0ff2) (w 0xb4c17a85db064e 0xab4167812e85df 0x50c30e82b104ba 0x1d0424b873f000e)))) (q (q (q (w 0x4c0088848800f 0x2cda008c829149e 0x1c641412f8baa 0xedc4f740078e82) (w 0x2d2c41583b30287 0x37c075813f0282 0x11242da812b0892 0x544040874d1aa6)) (q (w 0x313c6e2425d9aa6 0x93450e42ad84e2 0x12cc29e84e2849b 0x183c44883b30bd6) (w 0x294a167c61f1296 0x9d41ff841902be 0x5600a803114ca 0xfca003c4af000d))) (q (q (w 0xa8c490415f8c32 0x2e242d58d9e860f 0x2cca18cc4b10886 0x1d4c6d2830b048a) (w 0x9160ab848903fe 0xcce165890b111d 0xb2c14886b915f1 0xe7e1108748872f)) (q (w 0x12c42d583b118a1 0x17141158c668763 0x8ac26543c58c26 0xe2431d43ef8c26) (w 0x11ec49885db0afa 0xfce13284588713 0x1a1f7c5a307dd 0x36f434f40078a22))))) (q (q (q (q (w 0x441f0876887eb 0x10b644887cc8817 0x1cea22cc0d50999 0x140c3a6445f81fa) (w 0xb446c6865a88c7 0x352a243c01901b6 0x1294481449982ae 0xcc438f8c468993)) (q (w 0x67c5e641e183c2 0x9242a68cd08663 0x1d24265c73f0e8e 0xb2269c0070e8a) (w 0xdac04b82d3029a 0x22dc1a584a103ca 0x287c1d9882b0fea 0x342c66d8431106a))) (q (q (w 0x11245a585c5000e 0x25da016cd0b026e 0x128c1d98d5506d2 0x112439d8b4b005a) (w 0x362c6aa402d89a6 0x4d204bc249008e 0xb404b413583c2 0x1d0c3a28749000e)) (q (w 0x324677402d823e 0x389438d815112ee 0x1d3423d8d130102 0x5362da84d1012f) (w 0x30cc3df8d7d15f1 0x5c3e0436b802e 0x5e42be85bf06d6 0x11ec16e88ed0bb6)))) (q (q (q (w 0x1c2f6814d0e9a 0x1c6a016c745005a 0x12c34f825d14b2 0x33fc185817902f6) (w 0x1d1c5988cfb1852 0x924016833904e2 0x53600384cb000e 0x9763a287490a06)) (q (w 0xc241bc8c5d0c09 0xdae2d58cfb1102 0x11ec4fb8b310075 0x5c0a6874d0f7e) (w 0x974003802d04e2 0x68c185890a8077 0x1f745988cfb13ee 0xb4138803b0fa6))) (q (q (w 0x170a01dc25d000e 0x9244908cff1036 0xec3e487cb0f9e 0xb6003802d04ba) (w 0x1cf201dc385129d 0xf143a1414d805a 0x2c212ec14d023e 0x2d2c1d38c250752)) (q (w 0x7943058a57189a 0x5a419585ab0b96 0x31343048c128163 0x336a055c32b0156) (w 0x1c40078e630752 0xfac055407180f6 0x5a405883b30126 0x303439f407180e2))))))) (q (q (q (q (q (q (w 0x4d203dc4a30e9a 0xc7439d8a3d0b2e 0x53412e807b0bda 0x112436f873a8157) (w 0x14c42c18a448163 0xb2c28a8645174e 0x268c3c4882d099a 0xf340388700826b)) (q (w 0x1c058871b0546 0x1d3423d8aec80e3 0x2c409a80710946 0x534003825d0156) (w 0x1c63a380170e86 0x1454542828d154d 0x1d3423d89f71676 0x9c42f6807b1b12))) (q (q (w 0x33ec184819d0b56 0x16541bc84088157 0x2c62d584330862 0xf9c0698cef0e01) (w 0x59405884a30982 0xe54224874d08f6 0x119c05840ab8156 0x34e00385b500f6)) (q (w 0x4d6081863b0835 0xa8c23d8c9301fe 0x34c1ca874d0e36 0x974016873d0156) (w 0x1d1c0388271000e 0xec00888428157 0x14540bd8e3681a7 0x3494542414d9092)))) (q (q (q (w 0x35c42183890072 0x27dc00b80d3029a 0x11ec5d68cfb04e2 0x39464981348073) (w 0x11ec5d6803901aa 0x9c4055874d0f7e 0x1c2f6801700e2 0x1d143a4825d005a)) (q (w 0x6f201cc323005b 0x212c3058d95045a 0x1cf41848c3280e3 0x39542ca859d00e2) (w 0x12c42d5873b18a2 0xe60038039005a 0xb401c861d0561 0x15bc297885e8073))) (q (q (w 0x12c42d58c870a92 0x1cf400382490e9a 0xa8c1cb4071805a 0x17b416e83ab1866) (w 0xe400380710e7a 0x1c619580f48073 0xe4016861d0962 0xc1c39e40398e76)) (q (w 0x187405884470e9a 0x12c401c836b0c22 0x1d1c3a48007005a 0x14bc4f7402d9906) (w 0x1d12055c56f0073 0xc24207854919a2 0x27ba072c2491aa2 0xf84417852f1122))))) (q (q (q (q (w 0xb4c00389b70b6a 0x26dc01680e50e8a 0x1cf439f80070e76 0xb458f873b136e) (w 0xa4406481b481cb 0x2c9a09ac26f0506 0x234c45b814d82c6 0x4d46ca81b70372)) (q (w 0x5444bb83090126 0x20ba09aca611aa2 0xce42da83e10072 0x1fd40a140398e8a) (w 0x1cfc1c5844917f6 0x224409a82d30072 0xb42da83390e8a 0x12cc1d9873b000e))) (q (q (w 0x184c419413581ca 0xecc09a873d0ee2 0x39601680e50966 0x1d3209ac32b08a5) (w 0xc2407a40e581ca 0x173c19c8c330c72 0x3d409a873c81eb 0x25c03d40f58b6a)) (q (w 0x4d65c886e2812f 0xf6c029837f0745 0x173c04b87448287 0x122c0dc8224812f) (w 0x1c1c04984490106 0x23c00741b58f1a 0xd440dc8609050a 0x6d44118c151412)))) (q (q (q (w 0x130c1eb83e702a2 0x23e23d8c0d0982 0x26445b8bc50289 0x28240dc828105f6) (w 0x5944118c15147a 0xecc04b808f0f26 0x39407a84a30966 0x23e003802d0e76)) (q (w 0xa3c1858179160d 0x391c41782d31aa2 0x1a6413883e10072 0x1c016874d1122) (w 0xd8c49840398e8a 0x4345fa86c90e8a 0xb7461980cf01ae 0x92401c892113ee))) (q (q (w 0xe60478271000e 0x228c612838f001d 0x25e1d985cb0766 0xb404cc42d0e79) (w 0x74c54240e58072 0x396072874c81eb 0xb640a2c5bf16a5 0x210c11d8d9a836b)) (q (w 0x6d434888cf1506 0x3944fb847b175a 0x9c408984290bda 0x1c0478df70072) (w 0x2643a640398e8a 0xce46fc840e811f 0x6de023890281cb 0x33442a480e50946)))))) (q (q (q (q (q (w 0xb434c80070492 0x23e016808f0072 0x119c03d8d2d0e7d 0xa8c28a83fb0a1e) (w 0x23c2e785b50e36 0xe4003802d0b52 0x3fc34840398e8a 0x3fc637408f931e)) (q (w 0xe43a440e5931e 0x2d2c68383b28073 0xb42238b25088e 0xe2016c0390962) (w 0x1cfa0f2c74d05e6 0x2be44538215131e 0x1fc448e87f708f2 0xeac6198a610e36))) (q (q (w 0x12c42f6824905ba 0x1874038422d800e 0x794116873b0e7a 0x1c601680390962) (w 0x4343488d9b0c91 0x30cc46380cf0616 0x27dc12482dd1242 0x1c038827103ca)) (q (w 0x39452c8db0845b 0x39418c878c81cb 0x3543fc8c930596 0x976138872313d2) (w 0x1fe464982cb01c9 0xa1c38d82a30e7e 0x8b412e861d1b32 0xb4038827103ca)))) (q (q (q (w 0x1d2401c84b9000e 0x218a016c0170e86 0xe613d801f10d6 0x2ec0fa82b91aa1) (w 0xf840d880bd105e 0x1d1c39f8c29033a 0x92401c873b0046 0x1c6016874d000e)) (q (w 0x2c425983690765 0x1c422487470e02 0x316c12480390e76 0xb43a685c5000e) (w 0x12341d940398e8a 0x20bc2978305146a 0x78a038c74d07c2 0xedc1f583910772))) (q (q (w 0x11240418b390766 0x1c04038873f0716 0x171462d80230b6a 0xb401c80070e9a) (w 0xb4011873d0e8a 0x1c6c021873a8073 0x15bc0fc8a6d03fe 0xc2415b8a8f0a92)) (q (w 0x9240238a610692 0x14d471c82e680e3 0xe403840bb83f2 0x1c62e2802d000e) (w 0x2a3c2a480bb0add 0x29841a48309056e 0x11e42a040bb8492 0xce42da81b18986))))) (q (q (q (q (w 0x11c3a28a6105a6 0xe403884a30642 0xf742b941e3800e 0x78e0f1874c83cb) (w 0x78c01683ef0e79 0x46467f41e38e9a 0x78c0388098845b 0x298416981b080e3)) (q (w 0xefc39e85b5008e 0x1c03884a30642 0x1d343a28039005a 0x1c667885148073) (w 0x22046c48013006a 0x1d1c614819d19fe 0x7c0ab82490e76 0xce431c80810b56))) (q (q (w 0xb401c85cf0b6a 0x26041124035800e 0x24c1f58083107e 0xc8403d8047026e) (w 0xb40408151006a 0x1cf201ac0390b9e 0xd401680818046 0x11ec1ee84c68133)) (q (w 0x78e38e873a8363 0x89601a873d005a 0x6746c481150a29 0x6c4112871b0e8e) (w 0xe42d580070132 0x14542b38e2c8133 0x78c0ce8115099a 0x1d1c23d84c10e36)))) (q (q (q (w 0x128c26180810e7a 0x1c01680350132 0x1cea01ac03908f6 0xf3c2604099803e) (w 0x2041ee847b17f2 0x6c601c8007005a 0x119c58441e38e36 0x1a642da839511f6)) (q (w 0x78c01a81b1000e 0x6c4287807a8363 0x1d1401c85cf006a 0xe6124822c806b) (w 0x4343f985d50315 0x924530834905be 0x53a03dcaaf0206 0x2604680091b5e))) (q (q (w 0x24b42af8a4b151d 0x12c403b808d0012 0xeca03bcd071b66 0xec439d414f9362) (w 0x6c60168035088e 0x26720f1c4b10161 0x1e9438883790096 0x2c4218846b024e)) (q (w 0xb441f80070362 0xd460384b1088e 0x1dc5cc87008363 0x3c00381b10e7e) (w 0x111c016883f19c6 0x22ec01a8c070962 0xd42238c07107e 0x1de01a8167005a)))))))) (q (q (q (q (q (q (q (w 0x53e2218b89029d 0x1cfc1a4809b14c1 0x92439d801f0e8e 0x1dac3a6802d0bda) (w 0x1cf204dc007006a 0xb404d873b0cb2 0xb422f80350632 0x173452b86fe8137)) (q (w 0xc24302835909ba 0x16ac39687251002 0x18742da80070962 0x89603b871a8363) (w 0x1f5c3d5806319fd 0x924031822e845b 0x8be11280070136 0x1ec11780390f49))) (q (q (w 0x1c04d8249045a 0x1cf411280350ed6 0x2004482898e8073 0x18743a3873f033a) (w 0xb401c82f70362 0xd4003809b00ee 0x110c0f187468073 0x1c01a809b0072)) (q (w 0x2fe403481ce8073 0xa642a481770192 0x16741fd8a8f052e 0x1422034c2490b2a) (w 0xa5c2fc817714aa 0x9242d5859d00d2 0x36bc70a809680d3 0x1a465440978962)))) (q (q (q (w 0x27cc14f864f071e 0x92468e81770962 0xb4c1528d5080d3 0x26c016898f00d2) (w 0x1c1248039006a 0xe3c0908ca880d3 0x356204dc29f0c9e 0xb4c4968d510abe)) (q (w 0x347403481770136 0x12c401682490e7e 0x8940038039006a 0x2404b40698e7a) (w 0xbdc30e8b990e02 0xe400380690e7e 0x12c40a7802d006a 0x442004c039006a))) (q (q (w 0x27a201cc0370852 0x199c01c8a5f0692 0x47405b80370c7e 0x5ac3ad87591186) (w 0x2438d8151155e 0x5b4003803500ee 0x1e6a01cc009006a 0x2be2034c7890086)) (q (w 0xb5c16f80a91a06 0x5442f68a610692 0x8143ac806913d2 0x894004802d02d6) (w 0x1f5a016c007006a 0x544179879500f6 0xe422181e30012 0xb40038035044a))))) (q (q (q (q (w 0x240b680390a1e 0xec2004c749006a 0x2fbc56a402d888e 0xf2c55240358206) (w 0x214c01a833f1016 0x320a01cc19d131e 0xffc2c440098012 0x18444e5406984f2)) (q (w 0xe8c1e58bf880ef 0x1d0203dc06307b6 0x2e42c440098012 0x1a9406d85bb0d42) (w 0xc3c66686610c0a 0xdac08683090616 0x9c41d58c331242 0x326a04bc2490b56))) (q (q (w 0x2b6449381170d06 0x295c4dc81ba8137 0x28f42cb828103c2 0x18c56940b982de) (w 0x42c1a184728243 0x5ae0318a5e829f 0x5be0008ccd0dcd 0x6c6619801f0691)) (q (w 0x6ee1ff83630831 0x24ca0f0c003019e 0x78e0bd80d71446 0x1d0c3a682cf0e75) (w 0x52400442058012 0x8545e6863c8293 0x14cc5978af90dca 0x23b473681a302f2)))) (q (q (q (w 0x35c067892f082a 0x89616e847b12be 0x54409b8cef0e7d 0x15942f68224845b) (w 0x1d140a480070012 0x1cec00f8c76844b 0x1d140a4822508f6 0x5e46be831a844b)) (q (w 0x8be2ed88ed0afa 0x2d5c53b890906b1 0x160c146851484bb 0xc6c5288d7d0392) (w 0x78c0da822f05c2 0x5c2117c47b175a 0x5c63ca872d0c36 0x186c551894d13fd))) (q (q (w 0x142c0b842798012 0x14ca143c73b050b 0xa1c63c845905c2 0x1b840048565045e) (w 0x17b411281dd0d6a 0x1cf2117c149000e 0x8bc143c73b04f2 0x1d140a4847b044a)) (q (w 0x13141e789c2844b 0x78420c839d0732 0x4d436083ff067a 0x363434f88c51086) (w 0x67401881c902f2 0x37dc187830b19fe 0x31643a641e184e2 0x1c0f0822f8e8e)))))) (q (q (q (q (q (w 0x10a411283090012 0x55c6ee83f483c3 0xc2c00381e101aa 0xc820f0c225061e) (w 0x16ac3078a9f076a 0x784151c74d0533 0x68a0f0c3090012 0x3272152c2711b56)) (q (w 0xb7c62542b19b1a 0x6740e480130562 0x11ec638401399fe 0x11ec00987e68563) (w 0xc2c18781e1054a 0x1c0048565044a 0x18c15640139906 0x37dc018884301aa))) (q (q (w 0x27dc34881cd175a 0x37dc13881b5175a 0x315455341e188f6 0x1bbc59786470d1a) (w 0x33342c085bf0dca 0x24c415885dd125e 0xa9623d8bb90bb6 0xb8a156c5330999)) (q (w 0x7240c086870d56 0xa9615282b7136a 0xae65118ccd0835 0x11ec15c81e10549) (w 0x1840ad84c6854b 0x62c167c363073a 0x1ad435d86c30cfe 0x7240e7819b063e)))) (q (q (q (w 0xae449885dd03ea 0x62e0ec81db08f6 0x334361867f059d 0xc7c35786b50d76) (w 0x73c26687ef0336 0x62c0f881f90392 0x7640ed847b0572 0x17b421481e1054a)) (q (w 0x89400380090aca 0x4e64181490026 0x1d12066c90b0bb1 0x21040e440138026) (w 0x263c0ca8d948317 0x1ccc2cb851d0f56 0x18143c485951caa 0x18642d589e30962))) (q (q (w 0x4c1848009000e 0x176a0cac0170e86 0x7220e7c34b1306 0xb5c57c82151cee) (w 0x17b40e782d305ba 0x16ec2cb8195000e 0x18142e583b307da 0xc2430c84b10b56)) (q (w 0x65664180090026 0x15943c489750f35 0x375439141d98012 0x1b9435981dc83c3) (w 0x7762b285d90a66 0x280c013c0270495 0x89629f87790a3a 0xa96004861903c1))))) (q (q (q (q (w 0x18c4ba851d0f19 0x5dc1128e55054a 0xc6c10a81c9039a 0x17b40ee82d3056e) (w 0x172c1d985bb0b2a 0x12c452181d90c0a 0xc244f186190b56 0x5c00485650e86)) (q (w 0x6560038013032a 0xb740ecc18d052d 0x1d341f681cf05a6 0x165c2dd85cb0766) (w 0x278c2588a430c0a 0x1d0c00486190b56 0x328c0f041cf8612 0x136c374844702a2))) (q (q (w 0x176423c853309aa 0x7761f685650bb6 0x7663ca836b03b1 0x14fc2a2818d004d) (w 0x9841aa40278a3a 0x1c0ee82d303b2 0x181c2ad85bb0b2e 0x290c30285cb0766)) (q (w 0x5c3a184b10b56 0x1d340ecc0090c32 0x6540e7874313c6 0x6561848013002e) (w 0x18642d584b11485 0x6540f48743039f 0x241848013002e 0x26616e80988027)))) (q (q (q (w 0x4c1a48345040a 0x268427e4195802e 0xa3420b841b0b06 0x29440e481cd1676) (w 0x11ec5d681e3036a 0x6560ca873c83bb 0x2b1400381dd0e8d 0x9e439d41dd8012)) (q (w 0x6543a2847b03ba 0x1cea0eec1490b56 0x544004861b11d2 0x1d14251847b0986) (w 0x6560a481dd032a 0x316414c8cfb0e8d 0x1c00980090e9a 0xc46c4807083bb))) (q (q (w 0x11ec15c8cff033a 0x34540f0c7e700e3 0x77416e85ab0012 0x6540098007068a) (w 0x15241bc8c5e83c7 0x8962d5880b154a 0xf542cb8e770315 0x240f182250f92)) (q (w 0xb742e782d30672 0x4c003834503ba 0xf64116418b832a 0xb7423d84c1107e) (w 0x78e1a48047068a 0x7740c584a30e8a 0x8ba0c5c1950026 0xa8c004800719f6))))))) (q (q (q (q (q (q (w 0x2eb434841dd8012 0x8b623d88cf036a 0x164c2e580270765 0x186c66982ef0c0a) (w 0x142c2d580090f2a 0x1a5c23d82b9045a 0x1c0048565044a 0x4c0ca818b03ba)) (q (w 0x33ec1168696804f 0xf1c40542259bee 0x1cf430d825c845b 0x13040a8822d0e8e) (w 0x4c004847b0986 0x9c3a284a3000e 0x4c0ca818b03ba 0x62e43e873a804f))) (q (q (w 0xb4c0cacb850011 0x7763a68013068a 0x14ec3c4832b0f35 0x8b601381dd0012) (w 0x2661a480990689 0x8be2f6831d0e79 0x9c009822d0132 0x16ac0f080088133)) (q (w 0x34540ca874d05ba 0x4c003834505a6 0x78425181e283c3 0xd1416981950e9a) (w 0x7863a280990026 0x1c408b8d890a29 0x243f38cff033a 0x1c600381490b56)))) (q (q (q (w 0xc9c51583d70af5 0x17fc39e84c10766 0x1c425185fb0966 0x15940a4847b044a) (w 0x9c2d580130012 0x1d140f08099000e 0x1d32013c0170e86 0xd1416982df032a)) (q (w 0x23b2038c0270026 0x5e40a4847b05c2 0x11ec1434099800e 0x1c43a281490132) (w 0x9c44fb4071804e 0x176c0fc85d68133 0x6743f38008832b 0x11ec0ca8581054e))) (q (q (w 0x1c01380130292 0x221a013c74500e2 0x1c625885ab0c32 0x32ac03880c50765) (w 0x18641a48151003e 0x2c7425883390012 0x320c009802703ba 0x7762588cc2818b)) (q (w 0x3ee0af80fb0f19 0xa946ea84b10c32 0x12c430c807103ba 0xcbc44a41dd8012) (w 0x156c0e7815f01ee 0x18142cb85950c0e 0x1de42d586190962 0x2400b874303ba))))) (q (q (q (q (w 0x1c46ea8027018a 0x5c3a184b10c32 0x330a038c009004e 0x1c8a07bc4b10c32) (w 0x3ee258861901f6 0xc9c19682611375 0x2430c80f701f6 0xc74062873c81ef)) (q (w 0x1f9a038c0710bda 0x4c03880071002 0x9c30c80170e86 0x242c6f540138012) (w 0x6d448581a2804f 0x31600b820480e3 0x2ddc0e3837d0741 0x15f46c040fb9cda))) (q (q (w 0x3ec34f80cd026a 0xb74463823f046e 0x1c43e4802501f7 0x31411f82370aca) (w 0x9600380130012 0x1e22038c0090546 0x3162b285ed1b76 0x31443e8af70e99)) (q (w 0x96012800900e2 0x1b94158834118ed 0x1c623d8aab0c8e 0x159411b823f0e8a) (w 0x9400980070012 0x294402681ca804b 0x35c1468b9102e2 0x1b9415682b101aa)))) (q (q (q (w 0x159434f864704a2 0x4c5548bad0012 0x13623d8007151a 0x31e42ed8d7102e1) (w 0x26840e540c588f6 0x160c28a8415051a 0x11ec5d684fb1aea 0x2b8206bc213041e)) (q (w 0x35c388879502d2 0x84c11c80c505a6 0x2439d804d041e 0x8bc0038013046a) (w 0x940a4847b050e 0x9600b87430e8a 0x11ec554823700e1 0x1c00485650026))) (q (q (w 0x9e13b8026809b 0xa9c5418a850289 0x2aa40ce8c53004e 0x17b4026874708f6) (w 0x1c00980090aca 0x142c01281490e8a 0x36bc10640258012 0x2430c8709004f)) (q (w 0x1c42026c0250962 0x159402680fb004e 0x4c12380090c32 0x52400380250962) (w 0x36b2013c0090a3a 0x1864382820d1c02 0x2b5437f40718962 0x24dc10580c90122)))))) (q (q (q (q (q (w 0x9ec022802d0602 0xcd429c84b11cbe 0x1864123802700e2 0x940048013046a) (w 0x91c0264027800e 0x14740138013000e 0x142c00440278012 0x1c42013c027005b)) (q (w 0x2462184470162 0x2202022c4b1000e 0x136258872d06fa 0x186402680390e8d) (w 0x91c01380450012 0x1cfc0128013000e 0x142c012800902be 0x772013cc830012))) (q (q (w 0x2a8c39e403981ee 0x1d0c01c84b10e76 0x240128027002e 0x1c05887468073) (w 0x9400b87430962 0x7a418481d8808b 0x1cb4026ccd31002 0x12c40a486190e46)) (q (w 0x1c01c8045088e 0x5c00480270e86 0x7ac0ec4045804a 0x4c4008c650612) (w 0x9c3a181490c32 0x1c01280170012 0x4e01c80450e8e 0x18643c6804d0f49)))) (q (q (q (w 0x9c3a184b10292 0x1c01280170012 0x1d0c0af80130072 0xb401280170012) (w 0xb745aa40078e82 0x15c2009c30f0616 0x3241dd891f05a6 0x9624d8bcb083e)) (q (w 0x94013c3210865 0x1c22084050b56 0x101440740258b8a 0x324710402d800e) (w 0xc84012874d1242 0x1cf40038441005a 0xee401340258e76 0x16ac01282cd180a))) (q (q (w 0x960038441080a 0x14d2013c37915fd 0x1a2436a8c6b0dd6 0x29240ab80398902) (w 0x1e0c3bc877b0e42 0x1c20887850f02 0xaac07840458b9e 0x441f089030206)) (q (w 0x173c61b87490e36 0x60a026c5ab0b8a 0x1c60ab82711662 0xfd2026c04d0e89) (w 0x2cc40ab82db05aa 0x1e8c3d28725048a 0x1cf402682710f4e 0x6b2026c025008a))))) (q (q (q (q (w 0x8d429789ef1542 0x16d42a48cd10ada 0x250a062c47907c2 0x314547818b0606) (w 0x11e4251813b0096 0xf840c28a491206 0x1e043bc877b0e42 0x9420285ab0f0a)) (q (w 0x13602680070b8a 0xd1c16982bf13dd 0x240c26384790556 0xf842e285cf0b6a) (w 0x1cbc3968047018b 0x357c59940d78b56 0xc3c305854901ef 0x1a8a07dc3090616))) (q (q (w 0x3374324823d194e 0x3ec07f87531a2a 0x31409d805100b2 0x1c20285ab07c2) (w 0x1d24062c1570b8a 0x16d431c804d01ae 0x1312026c73f004a 0x134251804712c2)) (q (w 0x13639e8745004a 0x1922012c0250e35 0x393419d810d000a 0xc24303854919a2) (w 0x128c13880f103fe 0x1dd2002c1571206 0x357c08686c906fa 0x128c18486070a92)))) (q (q (q (w 0x1a7c16b848081af 0x3374211823d0da6 0x104407f87531a2a 0x1dd2078c157000e) (w 0x4341e480fb8d92 0x18143eb85bb1202 0x314078830901ae 0x240c251813b0e76)) (q (w 0x16ac2088a4907c2 0x55c0268007080a 0x1d1439f8749004a 0x21bc20f40258e7a) (w 0xecc1b3843d080a 0x29fc026c6390456 0x9600385b5004a 0x1c062c96f0e35))) (q (q (w 0x3c6220828881af 0x43639781b70e49 0x4aa06bc0d70049 0x11043b3813581de) (w 0x5162d5800716d2 0x9406b84a3021a 0x35e01281450e56 0x1cfc3a3803911dd)) (q (w 0x173c0ab80070822 0x193201cc0d70e92 0xb7423b80cb06fa 0xf8409d87470e9a) (w 0x1c20285ab0822 0x43639f81570852 0x4945c7885b126d 0x1d24003810d04f6))))))))) (q (q (q (q (q (q (q (q (w 0x942da80390c72 0x128c3af402581ae 0x9401cc74902ae 0x9639e874501ae) (w 0x9453f85b50099 0x16ac6794025800e 0x35e02382f0809b 0x122448f82d500e1)) (q (w 0x9c43f407182ae 0x1c208811d14de 0x4963b98006821b 0x1c20288850049) (w 0x5163098a668277 0x219a0a4c12f123d 0x1c6c0afc007080a 0x94c1938d6e8307))) (q (q (w 0xfe4380418b84b6 0xf841d1805f14f6 0xe4c02083790e8a 0x17c29340419a72) (w 0x62c02084388347 0x16ac00384050276 0x1063a4873f0306 0x46408b814911dd)) (q (w 0x16ac21c83790746 0x4ee1f08007080a 0x1c020843b0059 0x10607486f4805b) (w 0xb4074c5ab1539 0x256c015402d800e 0xae2028441164a 0x12016c5110059)))) (q (q (q (w 0x102a002c0110206 0x52607f88cf1cca 0xeca015c02b0e35 0xdbc099882b10ea) (w 0x1343a64133887a 0x10f4099842e809b 0xb624b802c8317 0x6b62d58b170811)) (q (w 0x1f4c3d2897d0f29 0x1143058549035a 0x1c20285ab0b8a 0x120dac15f005a) (w 0x1f743d5879b0c72 0x6de2da87330f12 0x1f4c3ca8e130e59 0x1140da81ad0612))) (q (q (w 0x1c20281b70b8a 0x6b2022c02d02be 0x1f3c3c087c90b8a 0x6d658b88fa835b) (w 0x51439987dd0f56 0x10142d581ad008a 0x116016815f000e 0x1cbc39080970e45)) (q (w 0x1e1447a8778812f 0x1e940028794828b 0x25c0a2836b0fa6 0x1601680070822) (w 0x143c0836b0f91 0xb40af85b50c72 0x1c82002c0450b9e 0x25e3c2877b036a))))) (q (q (q (q (w 0x3d43734145880a 0xec1f080b71c8e 0x1cb439280d319f6 0x1cfa01dc0990e5e) (w 0x6d43d240d38276 0x1c20285ab01a6 0x1ba472440d3805a 0x73452c8c531666)) (q (w 0x1f4c3d3819d00c6 0x26401d8c9301a6 0x17b4214814504e2 0xce401685ab000e) (w 0x57c02280050e8a 0x1c20285ab0316 0x2c94079898c800b 0x14003803b8882))) (q (q (w 0x10142d58096808b 0x31a4022871a812f 0x1c20285ab07c2 0x1c54b873f005a) (w 0x163a28749000a 0x1cfa009c0131c11 0x21a456a4045836a 0x11438d40d380c6)) (q (w 0x144b784050b56 0x6d2002c02d000e 0x1d22022c4050b56 0x10142d5818b000a) (w 0x134002c745000e 0x2dc24340f3800e 0x1c2088b4d1242 0xdac63040f58132)))) (q (q (q (w 0x1c8407a87230c36 0x3cc002802d02be 0x16ac1ec8c6881eb 0x4ee0168007080a) (w 0x4ec3bd80130f19 0xdac3a34013805a 0x142c30d802d0e76 0x1407980f50026)) (q (w 0x1c6a009c0050a3a 0x1c009896f0276 0x1d14002851d0e7e 0x1e1405887d2800b) (w 0xb341bc835f1246 0x16ac003844108de 0x4e002871b005a 0x31a404d83e118d9))) (q (q (w 0x1c20285ab15aa 0x1d843cd409b805a 0x25c04d81570163 0x1400380130226) (w 0xac3a64013805a 0x40c086402b800e 0xb403181570137 0x44c04b80b101e7)) (q (w 0x1400380130056 0x1cfc003804d005a 0x2f8c43e83bc8027 0x138456a80c9004e) (w 0x1e5c3e985df003e 0x1c6c07e81b50fba 0x1c4b784050b56 0x1c026802d04f6)))))) (q (q (q (q (q (w 0x7c05d87a68057 0x1eac3c685c515de 0x1401680130056 0x4c176874c8027) (w 0x1c20285ab1536 0xd7c49187488027 0x1c23782cd06f2 0x1cfc002871b0b56)) (q (w 0x1360da87848057 0x13404bc0f30e79 0xb400384050b56 0x386c0ea8604809b) (w 0x34546d2830905a6 0x1343d3878d0492 0x1c2da86390056 0x4c2e780050b56))) (q (q (w 0x4e0028223005a 0xae0168045000d 0x11601680630135 0x1cfc009802b0e91) (w 0xae33186ca8027 0x9c0008ce101ba 0x9e56a810d016e 0x1c2088779030a)) (q (w 0x25c01680630226 0x5540488700809b 0x14e4125873b008a 0x13458082f5031a) (w 0x4c00285ab0306 0x3a406280138e7e 0x7c0134045800e 0xb403180070822)))) (q (q (q (w 0x4c022871d0e7a 0x1cfc002800701d2 0x4943a2800701d2 0x1c220871a800b) (w 0x1d3445680068027 0x12cc1d98007080a 0x184c2f24027800a 0x4c013402d8e9a)) (q (w 0x1d1402388468027 0x12c4251873d0226 0x2ca43a64027800a 0x4c25983b3004e) (w 0x1c0168007000a 0x9e29480f08027 0x4a2016c89d158d 0x248437980c9027a))) (q (q (w 0x1c22080050946 0x14258873b0e8a 0x1c8a022c0130e7a 0x4c39d804501ae) (w 0x1d12022c0050962 0x1cf408980470eaa 0x1425884a3008a 0x1c6c6f98006808b)) (q (w 0x2e943a3404d808a 0x6fc09780c30b9a 0x3244dc891f0296 0x28bc02482c5013a) (w 0x9941f0800d00de 0x1c437802c8093 0x1d1a037c0050966 0x247c0978049071e))))) (q (q (q (q (w 0x130403780c9100e 0x1d2438083e10126 0x16ac437884702a2 0x4c25983b3080a) (w 0x1c39d8b41008a 0x1d1402680050946 0x27a009c0050962 0x12601e80af121a)) (q (w 0x122037c9850009 0x186c1338a7b0126 0x1345a0870107e2 0x128c022801300de) (w 0x4e00284b30766 0x6cc3868cd51b4d 0x101438d80250882 0x9600284b1000e))) (q (q (w 0x11643788070059 0x9419580270e35 0x960098395000e 0x941ca80390e79) (w 0x12cc0224025800a 0x9438a8007000a 0x1425887450026 0x1c6c2208694804b)) (q (w 0x12cc1d9849d080a 0x1d52013c007000a 0x44c258873d008e 0x1d1401380050946) (w 0xd5201cc0050962 0xcac133861b04aa 0x4e00980250072 0x10142208b9d1795)))) (q (q (q (w 0x12cc1d9871b004b 0xe60038013000a 0x1c0470d886f17b9 0x240c0a881550082) (w 0xecc25180390e92 0x4c00380050966 0x142588745092e 0x1c2208e228027)) (q (w 0xe600284b30766 0xe438d893f108d 0x25e201cc0050946 0x1061f08cbf025e) (w 0x1160038b810e99 0xb4c0a589711789 0x1043a384e50a4a 0x101401689f501ce))) (q (q (w 0x29ec260835f07c2 0x240c527809310de 0x1143a4870107c2 0x1c01380631682) (w 0x12cc1d984a30b56 0xe601c8013000a 0x130c06484790059 0x21bc571402d95aa)) (q (w 0x12cc0038039113a 0x846764039800a 0x24c24e803d0ca2 0x1c041f8826904d6) (w 0x44c1d98151127e 0xe40138b41005a 0x1425984a3000e 0x1f3a009c013072a))))))) (q (q (q (q (q (q (w 0x1d12010c2dd17b6 0x1600284b10026 0x1cfc21e813316f9 0x1600280070b56) (w 0x12a448140138e9e 0x1d34312885c804f 0x12a4009402d8e7a 0x2124449891e8073)) (q (w 0xe601c8754807b 0x10632180b714a5 0x17aa01cc0390e7d 0x11616983411812) (w 0x1940d9845d0521 0x16cc2bc88c70e8e 0x1d243a6873b008a 0x236c25d84bf08f2))) (q (q (w 0x16d400283390c6e 0x69c48f40458972 0x17dc531810f1c8a 0x381c4718311006e) (w 0x125c0224049957e 0x333c21484bb0092 0x1d22022c0390026 0x197c2b9404992aa)) (q (w 0x21240f882e4809b 0x19635881d1123e 0xc242b9828b0e99 0x1cf43a489550aa2) (w 0x1be25f847b02a2 0xf418b8e450bed 0x4c022806e8123 0x11ec016406f8072)))) (q (q (q (w 0x4a016c06f008a 0x1c6c0168045999e 0x17bc026402d8e7e 0x37bc3fb404d8612) (w 0x2a4c2a881ee80df 0x2adc43b406f80de 0x277c3a640938f12 0x11ec03787490126)) (q (w 0x44c23c84bf0976 0xb40ab81550e9e 0x333c002803902a2 0xe4002874f127e) (w 0xd840ac406f805a 0x24e25f8119074a 0x24c5d685e30835 0x1fe4489810303e2))) (q (q (w 0xb406a803900de 0x11ec55e8090805b 0xb439f40398976 0x152c0a4402d8e82) (w 0x3902037c6a7062a 0x1344016409187c2 0x80c53540938b6a 0x2fe41e08c32812f)) (q (w 0x2765138e508137 0x27e13781fb128d 0xf8439e855117f1 0x128c28284388163) (w 0x16542cb8655055e 0x2c417f8a091286 0x1cec2d78ccf08f2 0x24e049802d0026))))) (q (q (q (q (w 0xad41f085510a59 0x1e241f084df0e2e 0x16d4049863111c2 0x4c01684b9000a) (w 0x17bc12640938e92 0x1cfa058c675179e 0x8a400740938126 0x155c1be89c88177)) (q (w 0x31600980c39a7e 0x1cfc06287e70125 0x24e425f83a28127 0x381c0e181c10692) (w 0x4c18888e30952 0x24c0168429126a 0xe42e08ace818b 0xe628c847b007a))) (q (q (w 0x248c03286ef1781 0xc543a4847b07c2 0x10a401c8a630826 0x314049802d0026) (w 0x2b0c5da879c80cb 0x19ea06bc5650fc6 0xe940ad80531722 0x104c3ab83d9165a)) (q (w 0x19406b803901aa 0x1423c847b018a 0xe60228093005a 0xc446c28e651461) (w 0xe439f40458a32 0x154c11d8cd08073 0xa4454c829280a7 0x1b241b28cc880cb)))) (q (q (q (w 0x39245bb86ed02f6 0x2c2c19040938b7a 0x316460860d0b8a 0x1cfa06bc8c10e9d) (w 0x12a46aa40e788ea 0x3c6103874a81d3 0x1cfa079c3210e9d 0x2c3406480f59736)) (q (w 0x3c423d874b0e82 0x2e2c3a0410d88f2 0x43623c847b021a 0x1c6a087c0ef0e69) (w 0x4343a08b0d01de 0x43623c847b0e96 0x1d3a092c44b0db9 0x1d34097c479018a))) (q (q (w 0x1bf42ce84348267 0x4ca09dc44b0a42 0x4340788749014e 0x1d2c28d88bd0e96) (w 0x43672c8a78814f 0x18542588bdf0565 0x51618887388267 0x2fe2053c0a70e89)) (q (w 0x30c4053414987ae 0x143400682288297 0x362c4f8400d8b4a 0x14343a387490492) (w 0x4ce222813282b3 0x1d3428d81590e9e 0x29e10380a70296 0x12c4099810d09a9)))))) (q (q (q (q (q (w 0x1e02086c4450c2a 0x1d2a099cb6109da 0x10fc3a040a7814e 0x9c471582928297) (w 0x17443a24159833a 0xca4446415f8e82 0x267c25d80e88307 0xbfc2f385bb0e8e)) (q (w 0x3a6310850d08f2 0xbfc2f585b711cd 0x29c39e84790c42 0x150c0c181e68317) (w 0x179c2f585970b92 0x56439d41838c42 0x2dbc3a341598e8e 0xa241848749034f))) (q (q (w 0x2f24251850d15fa 0x10fc23c8b0d100e 0x3242868159080a 0x1cba0acc479161a) (w 0x564396873313e2 0x128c28d818b0a1a 0x1ed20acc2071792 0x1d320d6c7dd08f6)) (q (w 0xb8470641b5849e 0x62c0ac815e836f 0x57e5dd878a82b3 0x2fa45e4837101e5) (w 0x305c3dd40f388f2 0x165c1a686028317 0x143419588630552 0x6d20dfc6170b4a)))) (q (q (q (w 0x1d140ac812f01e6 0x741b240f38e96 0xbac5e28146803b 0x2c0b4881f011a) (w 0x344149400b81f2 0x22ba00ec365003a 0xd846c8408d895a 0x1d24119874e81f3)) (q (w 0x35b43a6866d0946 0x1d2c08684450a1a 0x29c39e80f308f2 0x2f82079c74b0a36) (w 0x18bc118410d8c5e 0x3b439e412f888e 0x3cc3a580a7028f 0xb64170869e814f))) (q (q (w 0x3fc5ba891281e7 0x3544af82d90206 0x6d62a58cd082b3 0x70668f840d08d5) (w 0x1ffa0e1ca490e35 0x105c2c3857f00ca 0xf842e7899b017a 0x10fc3a080d51492)) (q (w 0x73e2de8d3e80cb 0x1c6c032899b0e9a 0xff40e640658e7e 0x1943a441d18332) (w 0x29c078874f1bf6 0x29243c740658e96 0x76628683c483ab 0x77649f80d515a9))))) (q (q (q (q (w 0x70c39141e18e82 0x10fc0ec81e10e5e 0x1d34079895e8387 0x1cec06a8a59017a) (w 0x14343a383e101f2 0x1c6c3a481bf0296 0x7740ea40bd8386 0x30dc6fe40f99632)) (q (w 0x70c05e80f90e46 0x3c43a2873f087e 0x1d2c053844500ca 0x2f647f843080cb) (w 0xf8405e84a30981 0x29c078871b0e92 0x1e5a05ec73f00ca 0x336404640f9923a))) (q (q (w 0x6fe72c8bc90297 0x70e3a580bd0e8a 0x2f43a285a5168d 0x1e0a0eac74b00ca) (w 0x5663ec87b302b2 0x5b46d78e6f09b1 0x21540ac874f0a96 0x1cf20acc50d0c5a)) (q (w 0x5660ac8741123a 0x5643da89ad01f1 0x29c3a281d50e9a 0x1d2c07880bd00ca) (w 0x1d12032c71b0386 0x185442840bd817a 0x1963a58065017a 0x51c4cd8b610e9d)))) (q (q (q (w 0x1c640b18124817b 0x266c0f980910f16 0x1f42048c147017a 0x2443e487930266) (w 0x24628680ed0896 0x1d2c03280bd01e1 0x3e60ae88b8817b 0x49416e815114c1)) (q (w 0x3e43c58b510e9a 0x3c40488147017a 0x1d24053874b00ca 0x2f644880c48123) (w 0x1c0409e80c90381 0x1d143a681f31c4a 0x143422585a5017a 0x185459f40bd828e))) (q (q (w 0x1940538091017a 0x1d2c290873f0e96 0x246241874480cb 0x1963a5851b00c9) (w 0x2bc2053c5651b69 0x2c3c3c640bd9296 0x1d0a07cc7970f2a 0x3b439a412580ca)) (q (w 0x3b43cd41338f3a 0x3b43c741598e66 0x3b438d415d8e4e 0x18843a641c18e7a) (w 0x1e04587815e8387 0x162c0c186c7020e 0xbfc24f8621172a 0x1d2c03287430e9a)))))))) (q (q (q (q (q (q (w 0x2e04099415f917a 0x1d143928159161e 0x1d0c07688bd02be 0x2b32076c0650e96) (w 0x115440441338702 0x127c099872301de 0x1e543cd83e11032 0x3b43c9878d01f2)) (q (w 0x1943a587430a1a 0x14843a540ed81e2 0x15e452e40ed81da 0x14341138107094e) (w 0x26f44488bba8267 0x1ec43c7815d0266 0x1d0c54480ed0f72 0x3b63a480650e96))) (q (q (w 0x4ce1f0815712b9 0x325a06bc49f01ad 0x13140a8804701de 0xf8458780d70946) (w 0x1d2c3a1899b01ce 0x1d3407680650e8a 0x3641698a6081af 0x14340ab81330fb2)) (q (w 0x36624f850d198a 0x1ea4073c38111f5 0x1d2c032874301b2 0x1d143a680ed01ae) (w 0x4ce4b2833681b3 0x43c3c5845510da 0x43e24f874b0e6a 0x1be20acc7a90e95)))) (q (q (q (w 0x334402d854f0686 0x9240858cff0212 0x43c604881082bb 0x56458783e102ba) (w 0x1d0c544849f117a 0x1d1406b82490e96 0x1d34076806501b2 0x35c032846281af)) (q (w 0x3bc09940d78e92 0x1d2c65280d681b3 0x1943a18a890e82 0x3b625489f081af) (w 0x49445e80e70e7d 0x1d143a5852101e2 0x37c43a540e78e92 0x5fc41e410f81ce))) (q (q (w 0x51c073871a8267 0x36439d41478e96 0x12944bd84790842 0x266c38d80ef02ba) (w 0x51c3a58743021e 0x39c032874501e2 0x1d2c290873f0822 0x41c09240d98e92)) (q (w 0x3640c8873c81cf 0x135a073c0e70e96 0x152c56584a30292 0xb740a980a90e9e) (w 0xfdc38040a98926 0x54c0548615021f 0x1cfc16e844f0926 0x35c0738125117a))))) (q (q (q (q (w 0x2a63a580f101b2 0x2a4073c9a50e35 0x1d243a5852101b2 0x1cfc0fe87408153) (w 0x1943a187450152 0x1963a58521117a 0x1f62054c8fd0249 0x1e0c5b282bd170e)) (q (w 0x14343d28795020e 0xc744c9870081b3 0x271c15a89af046a 0x27a439e82a10c5a) (w 0xaf473587ac828f 0x2a42d381470f1a 0x35c3a5812501b2 0x14843a581c100ca))) (q (q (w 0x15345fc40658e96 0x1944cd873f07b6 0x1d2c290874b01e2 0x1963a580a70e92) (w 0x1b9a053cdb50e95 0x4041e940a988ae 0x1d1a06bc157020a 0x152c07b40d98a22)) (q (w 0x646dc83e100de 0x3c61388291107a 0xb040988a590ce1 0x20f400c85c1062a) (w 0x3de13882910196 0x29aa078c0f10e91 0x3b41f0806f03a6 0x3c43a482711b72)))) (q (q (q (w 0x39146298cd080df 0x1be037874e81e3 0x1b341228b430fbd 0x34406581030c92) (w 0x9c403780711662 0x2ccc0fa880480df 0x9c441e82910032 0x9c46dc803c8033)) (q (w 0x72080c54b0d4e 0x5842ea8b93015a 0x646de810119d2 0x1a8c33f869f0d8a) (w 0x9c46dc854b0d4e 0x9c46dc869f0d02 0x762a586a71742 0x119a056c1ed1915))) (q (q (w 0x18dc3e785bb18ea 0xce4695866f028a 0x6416980ad003a 0x36e408386a70f7a) (w 0x1bc3e587d10a96 0x36413883950b6a 0x29ac099406f80ca 0x357c34f86870022)) (q (w 0x3b402086a707c2 0x2e84353869f0d0e 0x442a580f11abe 0x1cbc395873507c2) (w 0x1be13880d900de 0x17c2078c95112a9 0x1704080c5510952 0x12a454940f181e2)))))) (q (q (q (w 0x27d2078c3e101e2 0x15446af4125893e 0x1bc3a483e101e2 0x1d240ab802680df) (w 0xe8a037c74f00de 0x1d12078c38500a2 0x1d02037c71b00de 0x2af401e80d5024a)) (q (w 0x9c02983e10952 0x1d34032884f0e86 0x3dc5aa403d80de 0x3dc16c80e481ef) (w 0x1bc0298011007a 0x37bc535403d8e76 0x27c14881d301ef 0x201c21c81b90946))) (w 0x101424f8125158e 0xd7c47d837907c2 0x9c0298063149e 0x538b66)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114521721),(3,17114497145),(4,140203840405625),(5,8228238765903423086725),(6,1121514516997365801),(8,4169401049958079438853),(9,14429438073),(10,14290925137787168719852531456728530953),(11,8120885333),(12,2576145825244694365387993024675865),(14,21103786600415417127077826228631470105),(15,100609676443681),(16,554662125221656728397125492789),(17,12953264180),(18,968391031631585332),(19,572019281593180192),(20,139102516093015),(21,2662677),(22,64987585124560023427915816),(25,972861642083794953),(26,122406875511266746682310681),(28,64987585124560023428177973),(29,1040453574143418521),(30,2832521348507708896797629612502650500640317465),(31,66498779058382577106346057),(32,983012645175739254052625629188),(33,824226905892225049),(34,38385793097221177853755396),(35,123155503390753),(36,131949918953534),(38,477901680581208796550788677695),(39,216195324518277127),(41,189338178920804865150639288119369119039475403196801049),(46,9334737114967692730421),(50,983093),(51,4685909891720541315093),(52,549493036313665555),(53,1144049557564457012),(55,76775644991574217492701224),(56,31133418816191216807518228),(57,84122438541352),(59,9408979012007151345824),(60,80274080735272),(61,508946894429691929),(62,9076622340857805635616),(64,10268180532),(66,968384433085423656),(67,7379346223155702169641),(68,1013427027099983912),(69,38388006873149258003284014),(70,1013432526470570197),(71,180756777189407977340477317124),(72,118211795820640),(73,2576175538527085484812447072559145),(75,38387970060725903742582828),(76,562980193548214313),(77,20937876514611511250264157367522656297),(78,5131994380165357688429141170045001),(81,16643711061),(82,1139534415212478548),(83,983152),(84,2576175524320841905651567187623942),(85,42041865998558596915161175307383062576),(86,62129789444141),(88,4685981954810795335697),(89,9334953287748799856712),(92,9408839382824301830289),(93,74357424376948134830440489),(94,1148557009375428791),(96,8523382169133892935827),(97,69825901371465),(98,1148557009912299735),(99,968374535534575763),(102,37783433372947294347182124),(105,22065294523413735961526297),(107,38386973832963681216176153),(108,835624),(112,9076662876009137332276),(113,8707854111820072910996),(114,20771479527182207147364574256085278724),(115,15101239320),(116,76473745438438557311836253),(118,572025879736934497),(120,463914746983424007),(121,1783494176009527342),(122,7379134514384555155476),(123,38387969988668309704654892),(124,594280739471172763566899650624),(125,1824004033942724678),(126,15503646772),(128,69827176570977),(134,8892344071655957995680),(135,9445881507354093748240),(143,16979255381),(144,436896997510029337),(145,569517405213601089508321861672),(151,1085491219684401305),(154,118761551241352),(155,123154966519841),(156,1148557008301678808),(157,1148554808607039641),(158,10805780496),(161,62127306252295),(162,65289926931160952537096247),(165,1013432526336352469),(166,8117490733720175542417),(167,20770952211765379494974515999617990660),(169,508942496047505425),(181,2693508391777910202393),(183,18135842865289324667412485),(184,77077913367004664346181656),(194,5608247083309310836769),(195,9187451443337139265588),(196,11073388584),(197,9372081013107238641757),(198,11611185204),(199,8338811121961370976389),(201,55313042283370591749333065),(202,68727664771117),(209,436889300727177233),(210,3800421132488487018521),(211,1035897740867649598),(212,10201260087),(213,9335115471768526487716),(214,9298239993615932465245),(215,96218475716648),(216,55312968442330208312623145),(217,127005875298344),(218,4685981958111477964848),(219,562979093499682836),(221,11953873005315876872196),(222,1035923583015108649),(223,136904298914005),(224,16710631448),(225,141303955857532),(226,103366374359080),(231,69827377815649),(232,572013780679335944),(233,62127776178221),(235,792724804889280552),(239,220455974060076),(242,62129789739056),(247,279807697290302658488111005712),(251,571992890830880815),(254,463924093772275785),(256,572025879065714761),(257,69826370838587),(259,2039848),(260,14295834777),(267,30239925592079),(269,1013427027905683604),(272,16174882856),(273,12952436760),(275,1139537163924963430),(288,378322711275020294),(296,33852284393686771224117264),(297,106114751782952),(299,4686031508153813434415),(300,139104395731121),(305,1148554810687758489),(306,106114751537192),(307,132504104607784),(310,1013430326977044532),(317,12282388532),(318,12550823988),(319,12013690932),(322,9408924945714227183640),(331,103366039732276),(333,135800693096500),(334,846774597487591476),(335,103365100077108),(350,9408947495056700874935),(353,9076834030941080535177),(355,14228070487),(356,508946894630821893),(357,68723436593172),(358,968391031027605556),(360,25389729855899471699968021),(372,14295441480),(379,12953559092),(380,9076667382909312073768),(382,1148557009911996468),(400,140202699579596),(402,4169428071556179206164),(408,463910897015136263),(409,37783064226392788573716500),(423,9076811516241478590662),(429,9445881489759424348320),(441,116551789518869),(443,1769943792292634630),(449,391853304319385607),(451,62129319977047),(463,13489799208),(470,1646704),(481,6912925777),(488,139099228020788),(495,53332622442513),(500,123709689569481),(505,869299194304798760),(510,69825900978223),(512,9076653868811560231047),(513,1801487135586017298),(515,120411020501140),(526,68726724984883),(529,1787969185918369801),(530,959370087005102132),(536,122060287959238),(539,972894631594893445),(555,572025876515356719),(560,1148557009912258713),(566,9372053998112584949958),(569,309511305987302251089151295506),(571,25994598616594405698773012),(577,123709488275657),(578,139096341798996),(580,247727118711201797),(584,9335047914476721348704),(586,16980386013),(587,1974312),(588,508960090045816857),(599,1646632),(602,835656),(612,508960090045882400),(622,1116954834894135313),(629,972894631594598548),(641,16980295892),(643,864775246732394560),(648,1892392),(649,178676478189572),(651,15235268791),(652,571987392802971689),(657,1148550409083887656),(660,127006345191464),(661,2576175524018721153735848651767828),(689,8523849790),(692,4686036006802416959543),(699,1765463834782605328),(710,38386973832974677137629204),(712,9445872513899807907892),(719,4685968447310448222249),(721,139101174472756),(744,138544975421525),(752,917576),(762,136896043286552),(766,1139534963693428788),(772,1368207),(787,74357424381469331073163401),(788,1121528813467656345),(789,9408879915220948369448),(798,213856219611140),(800,382846105198592005),(801,218254266122244),(803,213858904293420),(804,222652312633348),(805,3318039),(806,34155253785918914773008393),(807,10000318516),(811,106113677393944),(814,3252501),(818,3186967),(820,3252503),(821,77380587593326026394345497),(823,572024230267854903),(830,414377898989232148),(831,3318049),(834,3219749),(835,3252517),(837,215426956307208103529487204373),(839,121502545084448),(841,3252519),(844,1892424),(845,216057927548972),(846,26643054691),(847,217707194990636),(848,27381252195),(849,222105241501740),(850,224854020571180),(851,69826370822199),(852,727939572700690847966047551493),(854,572025878663061566),(859,109959686529111),(862,5608368711287790272536),(863,127006345191596),(865,3219781),(866,3252549),(868,3318085),(870,1819489987679658030),(872,218258897035268),(875,3318109),(877,14499703821029274386472),(879,972895729965523097),(883,18135842856281025699545094),(888,140202833862860),(889,436900845800923153),(891,140200014921900),(897,139100905013300),(901,67707778903647234107318293),(905,968391028141760564),(906,1148524020133584936),(923,76775054691295452928295060),(936,69825498636320),(938,53332622778400),(942,572024226576769071),(944,16980287540),(945,4381532826992848619902537696616486),(946,123709488275508),(950,7969952822022145548340),(951,4685756755037546512428),(954,1459212464125714502),(955,139102583201876),(987,972894628239056936),(993,1121515609998917656),(1010,463922444504809545),(1011,1974374),(1012,135252682399796),(1013,69827377741886),(1014,118757994471464),(1016,79169199546393),(1017,7584186416),(1018,110511187443849),(1019,382838957635182617),(1020,382838957366747161),(1021,140200014872616),(1022,2576009637332894140240437096529924),(1023,572024230469492798),(1030,29139474259987),(1033,4686036001306335322167),(1034,100615246479400),(1035,1139534415010627648),(1036,1157562001888608320),(1038,69827377504311),(1040,572024230469156911),(1041,140200686051475),(1042,977365238222078024),(1043,1842001386330562566),(1044,37936842579973),(1045,968384434159108228),(1048,563017027187785773),(1051,141304224686144),(1052,1148557008301686972),(1053,10805780544),(1054,32989040255012),(1055,10268876852),(1058,69827377569800),(1060,30240126828564),(1062,1153060609002799292),(1063,16979533911),(1064,140754200305879),(1068,572025879065534511),(1072,990910679707459732),(1074,572017632728301606),(1080,3800322043399268081672),(1081,3800358077694784905233),(1084,139100503089204),(1085,8302003217600370327684),(1089,10805780576),(1092,123709353566344),(1093,77380661380305078602703001),(1102,14631477445),(1103,14362787865),(1104,117108257235078),(1106,508942496181854240),(1108,69827377725500),(1109,571992890495336480),(1112,571992890495352870),(1119,38387195238940657437827113),(1121,900803498021822473),(1126,572010484829143110),(1127,34088551882790),(1130,136901949841460),(1135,84122572824712),(1137,571992890495377446),(1140,1153054008711504032),(1147,508942494772543496),(1148,508960089106333704),(1149,4169401049959085973529),(1150,12214525977),(1152,563017031214440493),(1153,508960090515644448),(1155,90712930852872),(1162,77380587570808037050081478),(1163,106115691372596),(1164,9076694401208206639236),(1167,32989040254996),(1168,562985691240636436),(1172,328801260268757017),(1184,990895282383364229),(1185,1139548159443697837),(1186,69827377741871),(1188,14905541237433698803765),(1192,2361467000100808409132),(1195,14361747481),(1203,1013430876733325513),(1207,999917329071923353),(1209,563017031214342189),(1210,123708011634800),(1213,508960090515800137),(1215,1107991073731543092),(1221,562985690569449504),(1223,328789163828887577),(1224,572025878662881305),(1226,1974392),(1228,9445881489757880590388),(1231,572024230469492830),(1233,9298113876332685008950),(1234,15101239449),(1236,77077544414117043620905126),(1237,549493036447866899),(1238,136904298913985),(1246,1144053407936053374),(1247,463922444504735782),(1249,495452588557656105),(1254,69827377872990),(1256,118757994471557),(1257,972894630654484501),(1258,508960090381033489),(1260,118209782267956),(1267,1108009218291196117),(1272,572025879736934494),(1273,124807187562548),(1275,562979093835259945),(1277,77380587521266241387331744),(1286,123709353918617),(1288,135252212572212),(1290,1148541614534877394),(1292,1107991623487602860),(1293,572019282331623472),(1297,37936372719621),(1300,3210111784389709971460),(1305,8855337958878606925848),(1307,572019281995808830),(1308,544757998046121431976292982854),(1311,968384431541919892),(1312,69827377872958),(1315,633898146602546530435076145214),(1316,4169401060404647960601),(1321,88253983147315782721110020),(1328,508942496047636512),(1329,3173222820734921252885),(1330,387339255975821316),(1333,4575080794195117850668),(1334,4575067281746565644332),(1337,963886881375723584),(1338,69822679752751),(1341,12953329680),(1343,139102651064521),(1347,4685981958111276490793),(1348,8322211925),(1349,990910129817329812),(1350,68725651234869),(1352,69827176046639),(1363,247725470450524196),(1366,6913015815),(1367,382828510462550021),(1368,56631426277449),(1372,787368252881775604444546121774),(1373,463893304023654407),(1374,69825297080375),(1376,4685981958111276572727),(1379,990910129817288852),(1382,360328107062009881),(1383,69827176439840),(1384,572025876515348512),(1385,53332153016328),(1386,328785314934104084),(1387,436889300592959505),(1391,122604070346814),(1393,990910129817288756),(1395,118761684983879),(1396,69827176439870),(1401,1107989974220161063),(1404,4648863265240792809516),(1405,999917878962176183),(1406,7969961829224622252167),(1409,117110941868084),(1411,558506281070346284),(1416,563003286044188704),(1421,117110941712436),(1424,463901001410486308),(1425,77380661420849021933371614),(1426,1040453574210543748),(1430,53331213451296),(1432,463906499438460975),(1433,2140070035821533798404),(1434,6913015889),(1439,140754200223897),(1442,1139533865389334624),(1444,328780366661976081),(1446,562985691240636452),(1447,572025875844210733),(1449,563017030140862524),(1453,8302034751048126169248),(1455,463922444504735795),(1456,4685936901221664596009),(1465,69822587381744582301843601),(1467,68723436593188),(1470,1108004270019092678),(1471,123709353959572),(1473,69826572435539),(1480,1787975784867209222),(1481,508946894630887441),(1483,508946894765105169),(1484,544997682218082321),(1486,117108257234996),(1487,1842040971433844782),(1488,495452588758982663),(1491,50583239294995),(1492,9335178538107838930996),(1493,1117010369560707136),(1494,50583239565331),(1496,1040450275608510599),(1502,69827377897520),(1503,123709555384467),(1505,9445746396616225120401),(1508,136904097587413),(1511,436884902143926289),(1512,4686035998007800373303),(1513,4686022496006085025847),(1514,1013428677710028948),(1517,139102651064473),(1522,7895855035226115022873),(1523,572025879736934462),(1525,1139537157682937943),(1527,1824004580007124998),(1528,571992890830938160),(1531,1108007568822436055),(1533,1040449724912705683),(1534,1121514514984083508),(1536,139104395993140),(1538,990910129816936500),(1543,1112515566226948150),(1545,9408911456361728368806),(1548,9445818439365111021713),(1549,14905230449475850674213),(1550,959367336950964276),(1551,7969961814378463568007),(1553,69827377684542),(1555,30829748465705265861550086),(1559,963886880704634934),(1561,4612194960923569856553),(1562,117110270623796),(1564,100615582687284),(1565,13429720613758158938149),(1566,8302034751048126169233),(1567,76473413523137769741950997),(1570,1013431976379072665),(1572,571992889958408224),(1577,56628540219439),(1579,118211795820692),(1585,572025879535558743),(1593,4648863265240792793127),(1598,1139534415213011092),(1600,1013428677710069908),(1601,14362288213),(1602,1108009218089877719),(1604,123710025162956),(1606,495452590436966473),(1607,524930102672417253277450035241),(1609,238718270792998917),(1612,29140346839060),(1622,62127776063527),(1623,1139534415213011140),(1625,999917878961823879),(1626,999917878961578119),(1627,123709689569425),(1635,135802303840308),(1637,21460573363691889757585447),(1638,26391030702085),(1639,69825498677321),(1640,508967237542551600),(1642,118209782268051),(1643,609131789255712054971575377952),(1648,11953868502269360668676),(1649,67103352950413652806238343),(1651,314474553079579449162203340806),(1652,69827377897580),(1658,87045352525140980528250889),(1659,4685909879623900274705),(1664,4685981958109330333737),(1666,7969930299079092658311),(1670,572008833883758630),(1671,8523849799),(1672,1842007985816510510),(1675,4685936903971114770473),(1678,328789163828871193),(1680,8523849809),(1682,56629546967087),(1683,69827377856572),(1685,4686036006804967137335),(1687,38387564200843729929953321),(1688,495452590168531017),(1689,382843355748802585),(1693,17531453764976303054987285),(1696,378340305340112902),(1697,123709756711113),(1698,69826370871355),(1699,572010483352526873),(1700,69826572320816),(1702,283753167957860360),(1703,572025878663061551),(1704,508942496182009897),(1707,68726724976693),(1711,62129789599789),(1712,139102583955577),(1715,13221224521),(1716,4612194978517299568672),(1718,16980385985),(1720,67627347927078),(1723,3800452665382795665449),(1726,56631426015279),(1730,2398355985748178935849),(1733,7584079920),(1735,549710667369639997507639894057),(1737,60480052543583),(1739,15101304956),(1742,117106310848599),(1744,959370085729984564),(1745,69827377684562),(1749,309518863765945724329156526121),(1751,1843421),(1754,2039920),(1755,4685936895723972141081),(1756,572013781216280623),(1759,9372085469423033810968),(1760,1139542655241158743),(1763,8855396532612066312278),(1766,1144030862041358423),(1767,1144031967324389497),(1768,14363033721),(1769,441397847553171506),(1771,19663732835),(1772,490925348289355796),(1773,572025875709927444),(1774,292763115857453076),(1775,123158792028256),(1778,1974344),(1780,314474552378625695109095997484),(1782,382841706414252057),(1783,69825297096763),(1785,118211795755161),(1786,243207575426875396),(1787,382836208453361669),(1791,990910679573143686),(1793,572024230469304367),(1804,62128917282903),(1805,14295408692),(1807,53332153016352),(1811,563017029201076269),(1812,4685981958108189401125),(1815,609136020532852632870462947481),(1816,16980385856),(1817,572025328839942191),(1818,1139545960756207829),(1825,139100167544884),(1826,61026586763311),(1827,4169324478868675223593),(1828,1639378991356272693),(1829,270246217769164845),(1831,35738087759892),(1837,572019281995890735),(1842,34088551882759),(1845,572025879736934487),(1850,118210453495860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c04fc0390e81 0x1d0c03283950e8e 0x1bc3a6806500ba 0x1bc47d8d0f007a) (w 0xe43da403d8e9e 0xd7c596405380ca 0x2b540648c3f158e 0x1946e087c100a6)) (q (w 0xf43a44053872a 0x14c4c887dc807b 0x55c06982490fbe 0x23ea01ec06f007a) (w 0x1bc01e805386fa 0x208201ec7450e92 0x58202ec23b1a9a 0xb2c34d867900f6))) (q (q (w 0x16f402e897301aa 0x3484566406f80c6 0xf438d40d386fa 0x49621581a2807b) (w 0x19401e8005113d 0x4ce00287428263 0xbec4d4414780ca 0xa041f98c130a02)) (q (w 0x6cc195862b0b36 0x4943a3873d0e02 0x240c25181470932 0x14a2092c131007a) (w 0x55c39e87470656 0x1d2401e8131024a 0xb2c4e98a8c824b 0x1409087428263)))) (q (q (q (w 0x4860328125007a 0xf841d181190991 0x143a187490702 0xf60328121007a) (w 0x1d1208cc0030221 0xf6c566403d807a 0xf438d412186f6 0x391c084814e807b)) (q (w 0x1dd2092c3e10022 0x51e33c86c306f6 0x32020a4c5af181d 0x38c401e41598192) (w 0x57e6b6879082bb 0xd7c494837916f9 0x6aa0c1c43b195e 0x106429782d306be))) (q (q (w 0x8541ff856f1aa2 0x12546138a650432 0x3546f68037011e 0x5e40bb898f0e82) (w 0xde1248d1d02f6 0xdc3a185af0305 0xf406c815d0e8e 0x339c59940378e9a)) (q (w 0x25cc08184890eba 0x123c005408f8b7a 0x2d41d9800f0e02 0x29944f38c851762) (w 0x2d2408e805100b2 0x2d6a005c43b080a 0x380c4e683d70946 0x2a05ac5bd0aa6))))) (q (q (q (q (w 0x23c0a4874702b2 0x2e3a784050876 0x10ec2498bc30e01 0x1cf431982dd02a6) (w 0x173c03285b50016 0x20a416481608017 0xb2c3518b330cfe 0x4542de875d169e)) (q (w 0xd3a081c4b90e9e 0x5842518b9706f2 0x1a8c4a8867f0fd6 0x2e4c2bb41538972) (w 0x54c098835f0db6 0x5442de8973016a 0x12e400581030292 0x1fc205ac74f0876))) (q (q (w 0x1d3c45484791786 0x2d419c82dd0c66 0x10ec2e780650b6a 0x1622005c7430016) (w 0x20341ff817f1bae 0x14402c8a6504ea 0x16f44b980d5023a 0xf4005808f0e82)) (q (w 0x14443ec400b806e 0x2e5a005c00b011f 0x2a445de40b59a1e 0x2d40b086790db6) (w 0x12e400585bd12e6 0x2ef2081c037007a 0xdc0818563067e 0x2182005c08f0016)))) (q (q (q (w 0x3543a0843b0926 0x2cca047cad50192 0x324c08a81038596 0x36bc046413184e2) (w 0x25cc098814913ce 0x23c03185bd00ba 0x1d3c01b800b007a 0x1d0405a806e80bb)) (q (w 0x1fe2037c03d0972 0x3541658df701ca 0x19fc6198160816b 0x32b2072c6a315f2) (w 0x39411d898f07b6 0x35416581b71732 0x1bc3dd80b500ca 0xf425c808f00ba))) (q (q (w 0x2e3a1800b006e 0x1a1c21182750081 0x164101869f14d6 0x152c08e847700a2) (w 0x32463e874c806f 0x11da028c0370083 0x152c02880ad0082 0x1461ed8e5a8083)) (q (w 0x35423b80ad006d 0x152c02880410e82 0x32647148294806f 0x124c0468c3c8083) (w 0x1040648c7d0e2e 0x357c05683d707ca 0x1d0a02cc43b0a96 0xde005803d006e)))))) (q (q (q (q (q (w 0x17ca02ec8170f71 0xa442c0827312a2 0x1be2a5801d012e 0x236188837d146d) (w 0x23e27c8ccb09f5 0x15f4148833d0ffd 0x3514046808f0b0a 0x1442a5806f016b)) (q (w 0x2943a6406f8972 0x1be03780c901aa 0x2b402c83730081 0x2d202cc54b00de) (w 0xe14670406f8a96 0x46c072c649016b 0x1bc06a80d10196 0x152c6a286a30d92))) (q (q (w 0xf402c874280df 0x23a01bc0370016 0x25c148858504e6 0x23e0af87c480b3) (w 0x1d3a020c0ad0081 0xe6c6924037806e 0xb7400e89511cb6 0x2f9c165811d08ee)) (q (w 0xe8a08dc5bd12e6 0x3541be8d210c9a 0x46e08d81318196 0x1a14332811902fd) (w 0x58414986790cee 0x34941f28585070a 0x744a88e5b1afa 0x46c2de897317ce)))) (q (q (q (w 0x2164037401d8596 0x1be08d85bd12e6 0x1d3c03781310039 0x2c01e80370972) (w 0xe140cf84fe803b 0x1be04b86e6806f 0x1ba020c54b0081 0x104028854b006e)) (q (w 0x92461d8a1a8233 0x1bbc088880d0232 0x80c35186a50c96 0xdc6db80410dce) (w 0x17208cc0510a96 0x347208dc08f18fa 0x46c1248d451836 0x344065874d0c92))) (q (q (w 0x14408c80c901aa 0xf43a7854b006e 0x1d3a01bc01d0016 0x2c00e803701a6) (w 0x762d682bc8017 0x2e03281330015 0xde34986a90c85 0x2c1ca86b70e9d)) (q (w 0x34e2898ce080a3 0x2c0288d9d0011 0x1074148411980ca 0x2c09080d88263) (w 0x7600e87048267 0x9941ad88fd0015 0x14430e801d02ea 0xe045cb803d020e))))) (q (q (q (q (w 0xc9200ec00b0266 0x45c069403d85ba 0xf601e873c80a3 0x5c01e80d100a1) (w 0x2c00e838100ca 0x2c09081330232 0x25442b1400b8e92 0x2e005871a803b)) (q (w 0x1ff201ec5b31c69 0x3cc34e80690286 0x25cc48f88490596 0x37dc28c82710b7a) (w 0x17c0aa811c80d3 0x34e009806480bf 0x4c3a141178e86 0x1dfc002878a8233))) (q (q (w 0x1f6400287be8243 0x1f8c00287c48267 0x19401c87b28293 0x5663f3800a82a7) (w 0x766ed82cb0039 0x5763ce80050f21 0x57e3de80050fa1 0x29020bac4970015)) (q (w 0x60e4a8817f8aae 0x2cca072c6c901c9 0x4c20c8c2711662 0x29aa098c2e11bb2) (w 0xa5413983fd1932 0x55c0bd8c931a3a 0x13cc6e941a395aa 0xa440bc809714d6)))) (q (q (q (w 0x299413a880d017e 0x18c0e88db70346 0x2fe1c28ad502ae 0x25440e684f71481) (w 0x2fc16581b704a2 0x17c03181d11b6e 0xa4205fcad502ae 0x2ab412885851bde)) (q (w 0x3dc37341a38662 0x326468e40f78346 0xb2c6f441a382f2 0x2fc56684bd01ee) (w 0x68c56a805f02ae 0x2fe03181d11b6e 0x1b9c14885851559 0x3dc2ab809681ef))) (q (q (w 0x6ae03181a303a2 0x190c670847f1759 0x1b2436b83311446 0x393c36683410d3e) (w 0x2b541be89290356 0x68c0e880f7017e 0xb640c140bf80c6 0x74407b80bf05ba)) (q (w 0x4640d180631b6e 0x56400580650aca 0x39435140bf82ea 0x32c06880d500c6) (w 0x1d3408d874481cb 0x3de06180d50192 0x1bb431e86c90169 0x39407b8e490dca))))))) (q (q (q (q (q (q (w 0x32c06880d50aca 0x2ae205ac06303a2 0x1ad42c08ce109ee 0x209c1bb828f0d96) (w 0x347455d81cb03da 0x35405a81db02f2 0x18c0e88db701a2 0x32e2ab8d44816b)) (q (w 0x3940bc823f1a39 0x18c0e880b50196 0x2c05f80650232 0x2b32005c17502b2) (w 0x5d400583810786 0x7c4424400b82b2 0x2c38d40b5923e 0x2fe1888a628017))) (q (q (w 0x32e16d8e4b17e1 0x34618a82d116ed 0x20f473280bf0481 0x2fe16e83111242) (w 0x3962d982831431 0x15fc64683cf0fc9 0x3de13888310afa 0xa4408dc4a516bd)) (q (w 0x16f471388cc82b3 0x2b4c33c8cf482eb 0x129c04987550d36 0x24e03280171a9e) (w 0x19400b83c30ee9 0x5e635286cb0702 0x1294120819f137d 0x19400b82cb16ee)))) (q (q (q (w 0x1bb41e180fa833f 0xe0403280171c92 0x8dc692834481f7 0x3ee07d81788347) (w 0x1ef20d5cb070fe5 0x1743d8408f811e 0x1eec24f8a8a8367 0x1f420dbc7c70f5a)) (q (w 0x52404780051ada 0x2c1c1ee856c8293 0x2c2f041b99a8a 0x7663f3874883ab) (w 0x4720edc4a907bd 0x1d040ab80d5002a 0x776005873e802b 0x7720f0c0390f3d))) (q (q (w 0x1dea0eec7470a1e 0x1604080403d807a 0x25a0f1c0d50526 0x152c3538019015a) (w 0x1cfa00cc2711b72 0xe7a056c00b14fe 0x774005873f0032 0x16200cc0650232)) (q (w 0x396a02cc54b0082 0x7741b9805907ba 0x64056800b0bc2 0x213c3a180650232) (w 0x2b43a1401980ca 0x1920f4c0650052 0x7a43a041e183c2 0x4740e381e483e3))))) (q (q (q (q (w 0x7920e3c0d50a96 0x7962a580970476 0x19f42c084bb133d 0x78c0e381e50522) (w 0x7c40e3c0d50082 0x2c2f081dd0032 0xe1c0e387ae83c7 0x10a40f18118838f)) (q (w 0x71c2f041e380ca 0x7a400381e3137a 0x77400580650032 0xd1c16a81908033) (w 0x6da0c8c3110196 0x64403880c901aa 0x1421481570912 0x2b400a419180ca))) (q (q (w 0x77400c81910852 0x358403240158016 0x1e84544879e8323 0x540c88502836f) (w 0xb6c16a8d3a802b 0x34ea0c8c2711662 0xd1c41e81eb0616 0x55c03881910696)) (q (w 0x26f2038c2711662 0xb6c0dc4191800e 0x7820dcc54b14c2 0x2c0dc80ad075a) (w 0x640ee81571892 0x14743e040ad802a 0x312406b81b90f42 0x77400580ad02ae)))) (q (q (q (w 0x2aa056c0150032 0xb6c16a8af9043a 0x924530834905a6 0x4843e380bd0f82) (w 0x6440388029093e 0xce425c85b501a6 0x54056806502ae 0x1e8a00ac1dd0032)) (q (w 0x66048878d1ada 0x152c038c4970e91 0x1fe405a8db9012e 0x640d980d504e2) (w 0x396c2be8b348123 0x2442f0805904ae 0x16600c81b301aa 0x23c00b802900b9))) (q (q (w 0x19402c808f968a 0x1a8c364836280b3 0x6646b882568123 0x15c0e8806e8157) (w 0x1be020854b0002 0x24604b80911a65 0x242055c54b0155 0x1bc05580970fee)) (q (w 0x3542f0854b0082 0x23c02c80190366 0x38cc432401980ca 0x572020c5590332) (w 0x23c21480190292 0x15f46c9401980ca 0xc4433780598bee 0x64047c55700df)))))) (q (q (q (q (q (w 0x25e00081108123 0x393c351864b0006 0x9d455686488007 0x1a0c0018a530b0a) (w 0xe72786a30c8e 0x9d40be8aad14c9 0xb6c14882950b0a 0x10a404880038006)) (q (w 0x1c2c3d140918032 0x5404880c9014a 0x17ca048c00b03ba 0x1662ac831300b2) (w 0x24406a808f0005 0x5400c842900b2 0x1e82048c1dd0016 0x2960328485095e))) (q (q (w 0x35404780590005 0x19404880a5002e 0x2c0ee80150032 0x2bf421b80ba8007) (w 0x1e0421e84050b66 0x16627887a30f62 0x1d0201ec03d0f3d 0x2d8402c803d0906)) (q (w 0x9240d5403d8032 0x188c24a866a80b3 0x37743a280590e92 0x10401e80d51bda) (w 0x2cc3d040198032 0x19400c8776807b 0x5400180191906 0xe005806503ba)))) (q (q (q (w 0x1eb43e884830f75 0x4fc10d4019800a 0x1dc1f484d50de2 0x1f1c41c81390c22) (w 0xf40148491089a 0x19400c8191168a 0x19454481188033 0x2c00a80030032)) (q (w 0xb2c29540038e9a 0x6608a8750802b 0xf63d080050f59 0x1d0a020c0070f75) (w 0xf0c262405998ae 0x143c3a34077894a 0x1d24110873e8123 0x1e344ba877a814b))) (q (q (w 0x1cf44ba873a8157 0x2ae05587a2815b 0x1f2a059c4af0e7d 0x2c05940b58a3a) (w 0x2ee24187428167 0x1cfa05ec0070e9d 0x2ef205dc00b0176 0x115c19980d78492)) (q (w 0x44616e80d50262 0x8ec6c541158e82 0xb2c09889f10306 0x35408a80ad0122) (w 0xc05980bb0e82 0x37dc3ae8102815b 0x1d0406a8131015a 0xc05980bb0b7a))))) (q (q (q (q (w 0x25442a88a40815b 0x45411d8bbc822b 0x2ae16581310156 0x4c46fb85190205) (w 0x35408880ab01aa 0x12e405d80ad0f3e 0x2ae00180b30016 0x1d14056c5bd0201)) (q (w 0x14bc07140bb875a 0x2ddc6ab847902ee 0x2ec00140d5951a 0x2ae005873f0156) (w 0xcca054c2dd0151 0x15c01b40bb8262 0x2f9c35089ab0c92 0x5435186a50d3e))) (q (q (w 0x25cc08280a90596 0x12ac4a240158b7a 0x3245bf4015802a 0x5608383ad002a) (w 0xde08281310151 0x368a02bc2c700c9 0x15a071c4ab1706 0x2cc055873f002a)) (q (w 0x7200ac00b0006 0x41c01b87451a9e 0x7400c80b4803b 0x2ac00a873f01c6) (w 0xe05980030016 0x25ca00ac0650232 0x1cea00cc9f70b02 0x16746828107055e)))) (q (q (q (w 0x124c4b38dff0b1e 0x11341b68d4307d2 0xc00a80170082 0xe005873f00ca) (w 0x7543a283870121 0x2c39f80150006 0x2a2435e40038e36 0x2a1c57389c28017)) (q (w 0x760b9810c802b 0x1cf201bc7ed0005 0xa020c0030112 0x1edc001405781de) (w 0xa3c12082908123 0xa055c0030226 0x42c05540b38412 0x1541d240b584e2))) (q (q (w 0x99c318405587c6 0xc24169835306ae 0x16d43f580b502ca 0x19425385ed0972) (w 0x59401b40e38006 0x3914692821e806f 0x9c40d0821718a6 0x44c07b868a8207)) (q (w 0x2d3449084110006 0x1d3406c873d0e7e 0x1d2207bc0650052 0xc36880110a46) (w 0x40c05a874f01e6 0x1cfc20880d90702 0x3dc03280290e9a 0x5cc22880908023)))))))) (q (q (q (q (q (q (q (w 0x3dc00887450006 0x4600182090e86 0xc4670802b01b5 0x2aa000c0b70002) (w 0xe040ac80010236 0x104439f80030226 0xae39e80d905ba 0xc22881670121)) (q (w 0x1d3401580318e8a 0xc10480650052 0x46008873a8057 0xac3a785230005) (w 0x145c1ba818e8157 0x2284039800f0ff6 0xc38a88230656 0x1f641c387de81b7))) (q (q (w 0x1d1428880ab01b6 0xc01580110112 0x204c3c640118e86 0xc44611402b8ef2) (w 0x1dea015c0d90056 0x4406c802b0402 0xae03280290e9a 0x38c3c185571399)) (q (w 0x1d12044c511094e 0x4420880890082 0xac19c80650052 0x82403280290e9a) (w 0x64c39f402b8006 0xac00880d90062 0xa43a680030412 0x194163874300ca)))) (q (q (q (w 0x23c3a340118e86 0x10a408c873b0a22 0xa639e80650022 0xda015ca3f0005) (w 0xc600880030892 0x110401bc0370005 0x440328031005a 0x1d12018c0290006)) (q (w 0x1d12020c74d1ada 0xc01b8089888e 0xa601480310022 0xc60088003010a) (w 0x110404881230269 0xa40328511005a 0x1ca016c0110006 0xa42d985110c4e))) (q (q (w 0x4b2014c0110006 0xb400180291106 0xc401680890062 0x1e3a008c0110006) (w 0x2452014c77d191e 0xf5c3a683af09ce 0x128c26184c508f6 0x3ac014882b0862)) (q (w 0x4ac0b1814101be 0x44001812d02a2 0x1428e86370166 0x10a408c80650b6a) (w 0x33dc380402980ca 0xac41d80110e76 0x3c041800301be 0xc014807f00ea))))) (q (q (q (q (w 0x57443887188057 0x2fec01587d90242 0x20c03f8075001e 0x10a400180290096) (w 0xa60328011000a 0x57c3c98b611bbd 0x4421480290f02 0x2d843c7402980ca)) (q (w 0x440a980390efa 0x2f6c3eb402b80ca 0xc0898b61017e 0xac39d84290022) (w 0x33dc09e402b8e7a 0x4f2016c0110006 0x128c016877b0de6 0x2ec4450803b0252))) (q (q (w 0xac39e8003080a 0xa4032809f0052 0xa603284290232 0x2e44022847f174d) (w 0x1a7c3d886d91bee 0x361416a80211a22 0x146418880bf0336 0x57c3c980cb11c6)) (q (w 0x10a400181130f02 0x27a010c0650022 0xa4015c4410892 0x8603280030042) (w 0xc25b80ef080d 0xc4b78065000a 0xe3423640298042 0xb62d98065000a)))) (q (q (q (w 0x4f2018c1db0e01 0x54401880378142 0x31c007807f024e 0x1457d84b708e2) (w 0x8401680650006 0x1c0405883ac805b 0x1fd409380370022 0xb6001802d081a)) (q (w 0x37c075882b08d9 0xb403280050006 0x27c39e80210b66 0x863a280650052) (w 0xa6008823703ed 0xa010c02101a5 0x1d1403280210056 0x377401486e68043))) (q (q (w 0x111c09440298022 0xae001802102ce 0x1d22016c87b0005 0x188c39f870109ba) (w 0x12b41d9874d13f6 0x16d4096806d196a 0xb4c0168167088e 0x3c01780a90052)) (q (w 0x3ac03280111bba 0xac064800301be 0x19421481190042 0x5400840218e7a) (w 0x1d2439d80158a96 0x46400184490a3a 0x143c3a380650852 0x8422486de8053)))))) (q (q (q (q (q (w 0x192014c0290006 0x1d1a015c029013e 0xb6014873f0186 0xc016801d0e89) (w 0x4bc3a2401d8042 0x7401080030056 0x7603284290232 0x743a380150e91)) (q (w 0x111c0158744802b 0x46400180150882 0x5639d80650852 0x2ec445087370075) (w 0x1940028441080a 0x7625c8003002a 0xec3a28c850295 0xc22080150b5e))) (q (q (w 0xae015801d803a 0x1d22016c0210082 0xac3a28021025e 0x743a0402b8006) (w 0x25240a18648803b 0x1cfc0348a63019e 0x5427880290852 0x4400e8df70056)) (q (w 0x1942148119005a 0x37cc04f40158e76 0xa401080650006 0x254057401d8e8a) (w 0x335412f86090766 0x21c0078cb701ca 0x32144e8812d183e 0x4400e8173088e)))) (q (q (q (w 0x542d980210052 0x36743a140158006 0x1cf200ec01500ca 0x7400a874317a2) (w 0x1cf416e80b48043 0x104400e8021022e 0x36ac2c38da28043 0x318c693830d0aa2)) (q (w 0xb740088d4f0d5a 0x86010873a8053 0x114402b88830251 0x8601080030e8a) (w 0xc08980d10595 0x5600a87428057 0x942016c2e90005 0x11cc4148ccd00aa))) (q (q (w 0xb6407981090da2 0xbe05a80110132 0x734030815b1c3d 0x5ec31e82110cee) (w 0x65c5538109119e 0x42c0018113005e 0x54016801104e2 0xba2017c4110672)) (q (w 0x44c008802f024a 0xbe20880150006 0x26ac0a7805b1089 0x1464015869f0d3a) (w 0x4404c88130b7a 0x104401680030226 0x222c3a7402b802a 0x1d143a480030c5e))))) (q (q (q (q (w 0x74010802b005e 0x1374249810e8063 0x114403280110b6a 0xba43a7861d0006) (w 0x1d14018802b0006 0x8600e8021005e 0x44c049837b02e9 0x1cea015c0110006)) (q (w 0x27dc0bc40218042 0x26fc10c819f0b0e 0x240c0a3815a805f 0xc61f080030226) (w 0x19401082c70029 0xde203889c8043 0x8fc66680011be9 0xe040d180fb0176))) (q (q (w 0xb7400b80210542 0x4400a80030226 0x7401681d900ca 0xd7c1c18a288003) (w 0x87472780d502de 0xb41f08cd10136 0xa400b811301de 0x6412480210542)) (q (w 0xc3a280011866 0xb740088065002a 0x10044444019803a 0x1084007858f0b3a) (w 0x3bc2288375177e 0x842498003141a 0x461983090032 0x23a2000c011003a)))) (q (q (q (w 0xac00a40198c36 0x142c1c081708053 0x44c1f180610746 0x5400880210006) (w 0xac00c87068057 0xc41d80210e9e 0x401680290e92 0x1d3a015c745003a)) (q (w 0xbc69840398052 0x4400181130fca 0xa1401c402f802a 0xbc00180210226) (w 0x841958b728073 0xec17d86be8077 0x1f7c3cb87d30656 0x84014802f0072))) (q (q (w 0x1cf2014c00302c6 0xc0b1874f0032 0xb401484a70e92 0x54010801d0056) (w 0x1c0200cc7450002 0x442da802d09ba 0x2e439e401180ca 0x2b401884a30e9e)) (q (w 0x44050802d003a 0x400b80210032 0xc03280150e8a 0x44d280028003) (w 0x19400a80170e82 0xc440ce87628003 0x462ab859e8007 0x560008455030d))))))) (q (q (q (q (q (q (w 0x2b541c0801b00a1 0x1d843a64019834a 0x67447b401b8002 0x11a45fb401d80c6) (w 0x3014010c29b0766 0x82014cb9d0882 0x2e742208c05004a 0x8600081890e36)) (q (w 0x9400081890051 0x843a140298002 0x2f4428880f88043 0xae00d8209092e) (w 0x6c0158bd10e45 0x39c3a240218042 0x411140218042 0x3a010c0210057))) (q (q (w 0xb4c09e8ce31b42 0x1fac4548bcf0946 0x1014220876d173a 0x1c4c5ce84eb0002) (w 0x400d84050882 0x1cf401087430622 0x363c3b287c8805b 0x418887eb0946)) (q (w 0x3c060889c805f 0xb3422084051762 0x110401780010e26 0xb401087430036) (w 0x2f4400d400f8e7a 0xb623c803e8043 0x141c35683170116 0x2e7400d84110042)))) (q (q (q (w 0x9b41d940218002 0x1d142288b9d17aa 0x3c0008021005f 0x1d1a007c02b0e36) (w 0x1d143a18071070e 0x862888029134a 0x4643f384a51aed 0xdec23c8a388053)) (q (w 0x1d241f084a51c32 0x4641748029173a 0x3e000800f0042 0xba010c0010101) (w 0x1c6c3a58001001e 0x16f408087a2801f 0x464052801b095e 0xae58d87948053))) (q (q (w 0x456b8d4100bd 0x3c4188831503de 0xf847018be70a96 0x4015402f8b7a) (w 0x10440178d470a22 0x1d14000801b0312 0xae00780710052 0x240c23c8d6715c5)) (q (w 0xbe00081571492 0x109a018c0011635 0xbc23c8465006e 0x386c018815d1492) (w 0xe54038802b02be 0x3c0c481130052 0xa600781070002 0xa72015c7650f41))))) (q (q (q (q (w 0x100c2c4826f1c36 0xb5c5cf81df0d42 0x2f9c07f882105a6 0x16f418885691202) (w 0x400d81890822 0xc43c8402f8232 0x62401780010eca 0xa403881070002)) (q (w 0x345a014c74b001e 0xac3d1402f9a1e 0x315c39f402b8002 0xc63a180011c36) (w 0x6c01bc0631089 0x46400780290062 0x3e3a5800f020e 0x42d98b9d00d5))) (q (q (w 0x1d0c002873b0e36 0x3c39d4005801e 0x470d8b7e8053 0x1e9400f80768063) (w 0x104401182090a0e 0xe638d800101fa 0xb4c5ce802d1151 0x1d3a016c001084a)) (q (w 0x30740c6802d0dee 0x1c6c000827b0036 0x1401487450072 0x386c40a400581ce) (w 0x371c3d3402d8002 0x1ef407687be8073 0x3f400d803118ae 0xaa01dc0011c36)))) (q (q (q (w 0x6c01d87a501da 0xf2015c00101fa 0x379401c802b00b2 0x372015c0011c36) (w 0x2dc32e8669012e 0x262c6248ad10d3e 0x1cf4000801f15aa 0xb4581801b0822)) (q (w 0xa408c80010056 0x1d22015c005001e 0x140158de50932 0x1d1c73587488073) (w 0x1e9c01887ca8077 0x5dc63981c88063 0x6c416982d7053a 0xec018824914c2))) (q (q (w 0x7c4c580391bca 0xa4016827b01fa 0x386c00d802b001e 0xa4581873d0002) (w 0x643a3400f8002 0x1cf200cc001003e 0x3f400c80011606 0xb4015800f0822)) (q (w 0x1d2c00080050052 0x941908bc8800b 0x6631a85b8801f 0x1438d8001001d) (w 0x960e08004801f 0x1cba014c51b0009 0xae390872d17a6 0x6c2e7800f0031)))))) (q (q (q (q (q (w 0x146c01283390b4a 0x1f0c3a181bf000a 0x1d22007c0050822 0x335a00cc73f003a) (w 0x1e943e987c902ae 0x1e140c28cd68037 0x6c00c877b0f02 0x169421f84050226)) (q (w 0x1d9200cc0010a1a 0x81c01480190002 0x3c3a180050a42 0x1cf42758b1a801f) (w 0x421f84051c36 0x26b439e4019800a 0x1d0c00780188037 0x661038004801f))) (q (q (w 0x1c9200ec5210009 0xcc47b403185d2 0x6a4439819d0e92 0xa400e80311c36) (w 0x1d1c000800f0032 0x6a200cc0050a1a 0x14007801908aa 0x7600e873e8033)) (q (w 0x1cec00781070031 0x1cec0078107004a 0x1400a871a801f 0x241c61a4015801e) (w 0x18c3a482490002 0xa4016801d002a 0x245c46a4015801e 0x3c00280150e7a)))) (q (q (q (w 0xf443a640058002 0x6b2007c0010312 0x173c45489a30ad2 0x25ec2be8ab0802b) (w 0xf409987df0bb6 0xa7c16980150316 0x42e78005107e 0x1f6c69587d4802b)) (q (w 0x144400a87870fc2 0x125c2578189001e 0x243a540158002 0x1c6c24b8015000a) (w 0x1d340e781188013 0x5440e8132802b 0xf4200ac50b0e9a 0x237c38c40198002))) (q (q (w 0x20fc721826f1162 0x72c123804b0002 0x1d1c003819d1642 0x5400c81770a16) (w 0x243a5873b000a 0x143a040098e36 0x241888048802b 0x843a5873b0232)) (q (w 0x12a454340098e36 0x1cc401187988033 0x22fc2858bea803b 0x146178bd10e9a) (w 0x1c24b8dcd0852 0x30ba012c009000a 0x10a4002800f17a2 0x3e00280071b9a))))) (q (q (q (q (w 0x2af41f081d314d9 0x65c28781b717e2 0x2b041248beb1a1a 0x2f44188874d1b82) (w 0x42538429000a 0x5e00b877c8053 0x3c00b80291b99 0x140038009004a)) (q (w 0x1cd45e8800a801f 0x14003800f0e42 0x29ca005c74b0012 0x400284290046) (w 0x7400580090e36 0x1632004c0010016 0x41c3be878b00ce 0xaec567400b800e))) (q (q (w 0x40f6847b14da 0x3c25484c2801f 0xc44455834714ea 0x1cec00a811902ae) (w 0x2e00280090016 0x174438188371099 0x4005801508f2 0x6543b78ae8801f)) (q (w 0x543a685bd16a6 0x1cf2007c001001e 0xfc41d940178016 0xd641848a470e02) (w 0x16ec2d1815102aa 0x431285910b8e 0x18942c885bb159e 0x3c29b801704b2)))) (q (q (q (w 0x2f2007c0010012 0x1cec0078017800a 0x1d340568748801f 0x14003874f001e) (w 0xb0c5f2811c803b 0x75c233804b00f2 0x12e40d78511095e 0x40c480050226)) (q (w 0x960f382530c9e 0x167413f827d1286 0xa5c66380c90b2e 0x11e4381873d053e) (w 0xa60008189023e 0x106c1af85fd0049 0x3242ce827f04fa 0xa7c14b8cc713e6))) (q (q (w 0x47c014873d0b46 0x1a62012c0010312 0xf2c04e4027804e 0x143c39f806311f2) (w 0x11e43a380270976 0x438187490032 0x9400c84b4804f 0x240058015003a)) (q (w 0x940138749199e 0x54005800f003a 0x14003874f0012 0x146c004c74b0e76) (w 0x1484004400b8e92 0xc444528206801f 0x31200cc0090016 0x1c9439a83e10d1e))))))))) (q (q (q (q (q (q (w 0x11843a7401d8a42 0x2a243a18019003a 0x2c00a80090e9a 0x1cfc0fe87468033) (w 0x35a439f401d8e86 0x540058019001e 0x12e45fe81368033 0x81c00440258002)) (q (w 0x1434012801c804f 0x5400780190012 0x6625c8019008e 0x6600c81c10011) (w 0x7600081691331 0x229200cc0190e75 0x1cfc124815702d6 0x64007800b004e))) (q (q (w 0x14c3c6400f8e76 0x3a402987aa804b 0x8d40e1835c8053 0x275453d873f036a) (w 0x148401282f70052 0x14343a381cf0002 0x165c2748296804b 0x20643a68ba90bd6)) (q (w 0x417b847908f6 0x744ea87088053 0xa402987ad0c2e 0x9429080150e7a) (w 0x2428680270e8e 0x2600780190016 0x9ea005c001053d 0x40c0400f8002)))) (q (q (q (w 0x7600088d48033 0x3002012c0011421 0x461c40278002 0xb60008dbe8053) (w 0xbf2018c00110f1 0x448b40338002 0xee000897e8073 0x276201ec00101f9)) (q (w 0x4045403f8002 0x116000883e8083 0x622023c00105ed 0x401140498002) (w 0x10e00080428047 0x71200fc001003d 0x473a404b8002 0x14e00080e080a3))) (q (q (w 0x1fa202ac00105f1 0x243a240018002 0x111c001801280af 0xe314874b0042) (w 0x1c6e780111755 0x1401189950b6a 0xe24b80570006 0xd6446182350399)) (q (w 0x18bc0b680471832 0x1d24001871a800f 0x322459240038fce 0x1142238941029a) (w 0xe00187488023 0x1902013c0270e99 0x1a7c1be86490846 0xbc3a340598d46))))) (q (q (q (q (w 0x15c24b80270a16 0x255c28d874b0026 0x38c43a640138006 0x4c017c057004f) (w 0x5fc184800680b7 0x15c0ce80370f1a 0x125c089851d0026 0x1e92003c05b0006)) (q (w 0x16c003850b006e 0x46400184970a3a 0xe28d874b0852 0x29c003c0051ba1) (w 0xe39d87490006 0x152c54383c91385 0x1e3441281448027 0x9a02dc4290e4a))) (q (q (w 0x15c6b6805b011a 0x24001874d095e 0x2a02dc5110e8e 0xc2b482d3008a) (w 0x2e011873d0092 0x11c1f98a330099 0x2f9c32b83090aca 0x152c69589cd0e46)) (q (w 0x16c004800b0e5a 0x2e28884af0006 0x126001854b00dd 0x1b3c23e404d805e) (w 0x33a429886470082 0xc5c2a586a70012 0x162020c00317ce 0x14c439f8ba101fe)))) (q (q (q (w 0xc5c2a586a719d2 0x124026804117ce 0x1d1c00584af0006 0x34043a3400b8a22) (w 0x15c013800b0006 0xb4c6cb8010804f 0x9c5cc87011aa2 0x2c001831100ae)) (q (w 0x1d2c01386990e36 0x1a62008c0270a1a 0x9c008800300f6 0xf6c6a440118016) (w 0x46008802e804f 0xbe33f81610069 0x9c121823b0d45 0x35c0054027805e))) (q (q (w 0x1d1a017c0030022 0x1a64001800b0026 0x8c01b87268027 0x4401780050f1e) (w 0x1c6a011c0130016 0xc5401340218042 0x8c26e80210ac6 0x2c00485b50026)) (q (w 0x1d2c01780030022 0x2e02b802f0036 0x81c003c74b000e 0x1cfc29080068023) (w 0x17468082268027 0x1d0c286874d1512 0x15c0058011000e 0x4a200dc0050006)))))) (q (q (q (q (q (w 0xac22d8883008a 0x15c28685650012 0x6c00180070b7a 0x6c69785f48037) (w 0x4c00880070e86 0x1d0c08380030016 0x1d2c00b80078016 0x1e003874e8017)) (q (w 0x12c450a85951645 0x15c22280070c2a 0x143400185650b4a 0x98c0d440038016) (w 0x1d143a180070b42 0x1cec001800b0012 0xb4c007807c8007 0x1e001801f0096))) (q (q (w 0x16cc004c0550e79 0x1a005c0030096 0x5464180030b66 0xc2400e40078e96) (w 0x1e10380068023 0x11c5d5400b8016 0x1c001804b000a 0x169c00440058016)) (q (w 0xc0258007000a 0xc2d9803a800b 0x1c6c0188002800f 0x2600180430e9a) (w 0xea005c5bd159d 0xce4005872b008a 0x2e001801f0b66 0x2fbc3248ad50375)))) (q (q (q (w 0xf43e48abb0027 0x2c4200dc0050006 0x2abc00c801b0952 0x1a8c34386c50016) (w 0x262c5688c490d3e 0x140018015003e 0xa448c8c448017 0x6e00185b3001e)) (q (w 0x4029830915be 0xce438d80030b66 0x4c00240018016 0x13c19d85628017) (w 0x6436286a30016 0x334557869f0d0e 0x3124568898b0b7a 0xc00f80150002))) (q (q (w 0x13c0054013800a 0x1b1400c80130492 0x2abc34f86a30d0e 0x44c58ad11892) (w 0x140018015003e 0x63a58009002e 0x133c71740099b6a 0xf400780250036)) (q (w 0xb2005c0030b66 0x400180330542 0x32cc31a84a3034e 0x1c6c09d844b167e) (w 0xfc0128309037a 0x159419c85b3003a 0x401e80050012 0x3d43a240138006))))) (q (q (q (w 0x32429080050026 0x1e19c8001000e 0xd241848af3131d 0x2144005871b0e7e) (w 0x241248007088a 0x16cc0008521001a 0xc00f8005001e 0x28c00a40018e86)) (q (w 0x146c000c001000f 0x441a440098e92 0x7c00480010492 0x639e80050006) (w 0x1c001874300a2 0x401c801c800b 0x3000a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h28 h39 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u39 (R u37 Z1873 37) 39)
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u103 := (R u39 Z1958 39)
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
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),(R u57 Z2080 57),Z3258⟩,⟨Z184,(R u121 Z1274 121),(R (R (R Z2354 u14 14) u38 38) u45 45),Z3475⟩,⟨(R u11 Z516 11),(R u78 Z1543 78),(R u116 Z2626 116),(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z908 u17 17) u50 50),Z1773,(R u57 Z2925 57),Z4056⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),(R Z2166 u122 122),Z3303⟩,⟨Z353,Z1341,(R u78 Z2375 78),Z3522⟩,⟨Z606,(R Z1578 u15 15),(R u116 (R u114 Z2687 114) 116),Z3924⟩,⟨Z954,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z3026 121),Z4104⟩⟩,⟨⟨(R u65 Z118 65),Z1194,Z2253,Z3320⟩,⟨(R u65 Z440 65),(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u78 Z710 78),Z1620,(R u114 Z2796 114),(R (R Z3970 u15 15) u79 79)⟩,⟨Z990,Z1957,(R u57 Z3118 57),Z4129⟩⟩,⟨⟨Z160,Z1223,Z2271,Z3418⟩,⟨Z488,Z1518,Z2488,Z3773⟩,⟨(R (R Z801 u14 14) u15 15),Z1727,(R (R Z2855 u103 103) u117 117),Z4030⟩,⟨(R u85 Z1060 85),Z2028,Z3199,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R u121 Z2100 121),Z3262⟩,⟨Z191,Z1293,Z2361,Z3493⟩,⟨(R u11 Z528 11),Z1553,Z2646,Z3906⟩,⟨(R u114 Z924 114),(R u39 Z1784 39),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4063⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),Z2170,Z3307⟩,⟨Z400,(R (R Z1388 u75 75) u92 92),(R u39 Z2390 39),Z3598⟩,⟨(R (R Z614 u75 75) u92 92),Z1584,(R u116 Z2692 116),Z3930⟩,⟨(R Z960 u17 17),Z1853,(R u121 Z3036 121),Z4111⟩⟩,⟨⟨(R Z139 u75 75),Z1200,Z2258,Z3325⟩,⟨Z459,(R u85 Z1487 85),Z2467,Z3639⟩,⟨(R u78 Z720 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u39 (R u37 Z1969 37) 39),(R u121 Z3138 121),Z4134⟩⟩,⟨⟨Z164,Z1228,(R u101 Z2304 101),Z3425⟩,⟨Z495,Z1527,(R u116 (R u114 Z2580 114) 116),Z3813⟩,⟨(R u78 Z817 78),(R u114 Z1750 114),Z2863,Z4035⟩,⟨Z1076,Z2048,(R Z3209 u122 122),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),Z2117,Z3293⟩,⟨(R u78 Z287 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2367,Z3500⟩,⟨(R (R u11 Z538 11) u15 15),Z1560,(R u116 (R u114 Z2677 114) 116),Z3911⟩,⟨(R u114 Z929 114),(R (R Z1812 u97 97) u103 103),(R u121 Z2938 121),Z4069⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u85 Z1170 85),(R Z2218 u75 75),Z3311⟩,⟨Z404,(R (R Z1392 u75 75) u92 92),Z2414,Z3604⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),Z1597,Z2768,Z3937⟩,⟨Z970,(R u101 Z1891 101),(R u121 Z3040 121),Z4115⟩⟩,⟨⟨Z150,Z1206,Z2262,Z3351⟩,⟨Z473,Z1496,Z2474,Z3743⟩,⟨Z777,Z1647,(R u39 Z2814 39),Z4017⟩,⟨(R u116 Z1022 116),(R u39 (R u37 Z1973 37) 39),Z3166,Z4140⟩⟩,⟨⟨Z174,(R u57 Z1239 57),(R u101 Z2317 101),Z3445⟩,⟨Z499,Z1533,Z2594,Z3823⟩,⟨Z821,(R u114 Z1755 114),(R (R Z2882 u52 52) u184 184),Z4043⟩,⟨(R u21 Z1081 21),Z2053,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3298⟩,⟨(R u78 Z293 78),(R (R Z1337 u92 92) u122 122),(R u78 Z2371 78),Z3506⟩,⟨(R u11 Z570 11),(R Z1574 u15 15),(R u116 Z2683 116),Z3917⟩,⟨Z943,Z1822,(R u121 Z2942 121),Z4076⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1188,(R Z2222 u75 75),Z3316⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),Z2435,Z3610⟩,⟨(R u78 Z698 78),Z1606,(R u114 Z2792 114),(R (R Z3964 u15 15) u79 79)⟩,⟨Z982,(R u101 Z1936 101),(R (R Z3101 u92 92) u122 122),Z4122⟩⟩,⟨⟨Z156,Z1217,Z2267,Z3375⟩,⟨(R Z480 u14 14),Z1507,Z2484,Z3749⟩,⟨Z797,Z1656,Z2824,Z4023⟩,⟨(R u21 Z1044 21),(R u39 Z2016 39),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4153⟩⟩,⟨⟨Z179,(R u57 Z1251 57),Z2329,Z3470⟩,⟨(R u78 Z503 78),Z1539,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3870⟩,⟨Z894,Z1765,(R u116 Z2896 116),Z4050⟩,⟨(R u21 Z1085 21),(R Z2058 u103 103),Z3246,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),(R (R Z2086 u33 33) u45 45),Z3259⟩,⟨Z185,(R u121 Z1277 121),Z2356,Z3488⟩,⟨(R u11 Z520 11),Z1544,(R u116 Z2627 116),Z3901⟩,⟨Z920,Z1774,(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),(R Z2167 u122 122),Z3304⟩,⟨(R Z376 u136 136),(R u11 Z1355 11),Z2382,Z3524⟩,⟨Z609,(R Z1579 u15 15),(R u116 (R u114 Z2688 114) 116),Z3925⟩,⟨Z956,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z3027 121),Z4105⟩⟩,⟨⟨(R u65 Z126 65),Z1195,Z2254,Z3321⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u78 Z714 78),(R (R Z1627 u28 28) u160 160),(R u114 Z2797 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z992,(R u39 (R u37 Z1959 37) 39),(R (R Z3129 u45 45) u53 53),Z4130⟩⟩,⟨⟨Z161,Z1224,Z2273,Z3420⟩,⟨Z489,(R Z1521 u14 14),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨(R u78 Z814 78),(R (R (R Z1735 u33 33) u38 38) u50 50),(R (R Z2856 u103 103) u117 117),Z4032⟩,⟨(R u85 Z1062 85),Z2029,(R Z3205 u122 122),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1128,(R u121 Z2102 121),Z3263⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z1296,(R u78 Z2362 78),Z3495⟩,⟨(R u11 Z532 11),Z1554,(R u116 (R u114 Z2674 114) 116),Z3907⟩,⟨Z926,Z1799,(R u121 Z2935 121),Z4064⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R u11 Z2188 11),Z3308⟩,⟨Z401,(R Z1389 u92 92),(R u39 Z2399 39),Z3601⟩,⟨(R (R Z615 u75 75) u92 92),Z1586,(R u116 Z2693 116),Z3931⟩,⟨(R Z962 u17 17),(R u116 Z1854 116),(R u121 Z3037 121),Z4112⟩⟩,⟨⟨Z141,Z1201,Z2259,Z3326⟩,⟨Z462,(R u85 Z1488 85),Z2468,Z3641⟩,⟨(R u78 Z721 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2811,(R (R Z3978 u15 15) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u39 (R u37 Z1970 37) 39),(R u121 Z3143 121),Z4137⟩⟩,⟨⟨Z165,Z1230,(R u101 Z2311 101),Z3427⟩,⟨(R u78 Z496 78),(R u78 Z1529 78),(R u116 (R u114 Z2583 114) 116),Z3814⟩,⟨(R u78 Z818 78),Z1751,Z2875,Z4038⟩,⟨(R u21 Z1077 21),Z2050,(R Z3210 u122 122),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),Z2135,Z3294⟩,⟨(R u78 Z288 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3501⟩,⟨Z565,Z1562,(R u116 Z2679 116),Z3914⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u103 103),(R u121 Z2939 121),Z4070⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1171 85),(R Z2219 u75 75),Z3312⟩,⟨Z405,(R Z1393 u75 75),Z2420,Z3606⟩,⟨(R u78 Z651 78),(R Z1600 u79 79),(R (R (R Z2776 u38 38) u50 50) u53 53),Z3938⟩,⟨Z971,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u121 Z3041 121),Z4117⟩⟩,⟨⟨Z151,Z1213,Z2264,Z3352⟩,⟨Z474,Z1500,Z2478,Z3745⟩,⟨Z794,(R Z1653 u92 92),Z2815,Z4018⟩,⟨(R u116 Z1025 116),(R u39 (R u37 Z1974 37) 39),Z3168,Z4150⟩⟩,⟨⟨Z175,(R u57 Z1242 57),(R u101 Z2320 101),Z3446⟩,⟨Z500,(R u78 Z1536 78),Z2606,Z3854⟩,⟨Z822,(R u114 Z1757 114),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩,⟨(R u21 Z1082 21),Z2054,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3299⟩,⟨(R Z296 u69 69),(R (R Z1338 u92 92) u122 122),Z2372,Z3517⟩,⟨Z576,Z1575,(R u116 (R u114 Z2684 114) 116),(R (R Z3919 u15 15) u79 79)⟩,⟨Z944,Z1825,(R u121 Z2943 121),Z4077⟩⟩,⟨⟨(R u1 Z104 1),Z1189,Z2250,Z3317⟩,⟨(R u11 (R u1 Z417 1) 11),(R u21 Z1456 21),Z2439,Z3611⟩,⟨(R u78 Z700 78),Z1608,Z2793,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z3105,Z4123⟩⟩,⟨⟨Z157,Z1219,Z2268,Z3412⟩,⟨(R Z481 u14 14),Z1511,Z2485,Z3756⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1657 u92 92),Z2837,Z4024⟩,⟨(R u21 Z1046 21),(R u39 Z2017 39),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4162⟩⟩,⟨⟨Z180,(R u121 Z1265 121),Z2341,Z3471⟩,⟨(R u78 Z504 78),(R u78 Z1540 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3871⟩,⟨Z897,(R u39 Z1770 39),Z2909,Z4053⟩,⟨(R u85 Z1103 85),Z2064,Z3247,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),(R u121 Z2093 121),Z3260⟩,⟨Z187,(R Z1282 u81 81),Z2358,Z3489⟩,⟨(R u11 Z521 11),(R u78 Z1545 78),(R u116 Z2630 116),Z3902⟩,⟨(R u114 Z922 114),Z1775,(R u57 Z2927 57),Z4061⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1158 85),(R Z2168 u122 122),Z3305⟩,⟨(R Z377 u136 136),(R u11 Z1358 11),(R u39 Z2387 39),Z3525⟩,⟨(R (R Z612 u75 75) u92 92),Z1580,(R u116 (R u114 Z2689 114) 116),Z3928⟩,⟨(R Z957 u17 17),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3028 121),Z4107⟩⟩,⟨⟨(R u65 Z127 65),Z1197,Z2255,Z3322⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u78 Z718 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2798 114),(R (R Z3972 u15 15) u79 79)⟩,⟨Z995,(R u39 (R u37 Z1960 37) 39),(R u121 Z3132 121),Z4131⟩⟩,⟨⟨Z162,Z1225,Z2274,Z3422⟩,⟨(R u78 Z491 78),(R Z1524 u14 14),(R u121 (R u114 Z2516 114) 121),Z3810⟩,⟨(R u78 Z815 78),(R (R (R Z1737 u33 33) u38 38) u50 50),Z2859,Z4033⟩,⟨(R u85 Z1066 85),Z2030,(R Z3206 u122 122),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,(R u121 Z2106 121),Z3291⟩,⟨(R u78 Z284 78),Z1305,(R u78 Z2365 78),Z3496⟩,⟨(R (R u11 Z533 11) u15 15),Z1557,(R u116 (R u114 Z2675 114) 116),Z3908⟩,⟨(R u114 Z927 114),Z1800,(R u121 Z2936 121),Z4067⟩⟩,⟨⟨Z87,(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3309⟩,⟨Z402,(R (R Z1390 u75 75) u92 92),Z2409,Z3602⟩,⟨(R (R Z616 u75 75) u92 92),Z1588,(R u116 Z2698 116),Z3933⟩,⟨Z967,(R u116 Z1861 116),(R u121 Z3038 121),Z4113⟩⟩,⟨⟨Z147,Z1202,Z2260,Z3327⟩,⟨Z463,(R u85 Z1490 85),Z2469,Z3703⟩,⟨(R u78 Z722 78),Z1634,(R u39 Z2812 39),(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u39 (R u37 Z1971 37) 39),(R u121 Z3144 121),Z4138⟩⟩,⟨⟨Z172,Z1231,(R u101 Z2313 101),Z3428⟩,⟨(R u78 Z497 78),Z1530,(R u114 Z2586 114),Z3816⟩,⟨(R u78 Z819 78),(R u114 Z1752 114),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4039⟩,⟨(R u21 Z1078 21),Z2051,Z3211,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3296⟩,⟨Z289,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2369,Z3503⟩,⟨(R u11 Z566 11),Z1566,(R u116 Z2680 116),Z3915⟩,⟨Z936,Z1818,(R u121 Z2940 121),Z4072⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R Z2220 u75 75),Z3314⟩,⟨Z406,Z1447,(R (R Z2430 u79 79) u103 103),Z3608⟩,⟨(R u78 Z654 78),(R Z1603 u79 79),(R (R (R Z2778 u38 38) u50 50) u53 53),Z3939⟩,⟨Z979,(R u101 Z1933 101),Z3052,Z4120⟩⟩,⟨⟨Z154,Z1214,Z2265,Z3359⟩,⟨Z475,Z1501,Z2482,Z3746⟩,⟨Z795,(R Z1654 u92 92),(R u39 Z2816 39),Z4019⟩,⟨Z1027,(R (R u39 Z1983 39) u167 167),Z3178,Z4151⟩⟩,⟨⟨Z176,(R u57 Z1245 57),(R u101 Z2322 101),Z3449⟩,⟨Z501,Z1537,Z2610,Z3866⟩,⟨Z823,(R u114 Z1758 114),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4048⟩,⟨(R u21 Z1083 21),Z2055,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1144 21),Z2150,Z3300⟩,⟨Z332,(R Z1339 u122 122),(R u78 Z2373 78),Z3519⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1576 u15 15),(R u116 (R u114 Z2685 114) 116),Z3922⟩,⟨Z945,Z1831,(R u121 Z2944 121),Z4078⟩⟩,⟨⟨(R u65 Z115 65),Z1191,Z2251,Z3318⟩,⟨(R u11 (R u1 Z420 1) 11),(R u21 Z1458 21),Z2444,Z3612⟩,⟨(R u78 Z708 78),Z1609,Z2794,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),(R u57 Z3106 57),Z4124⟩⟩,⟨⟨Z158,Z1220,Z2269,Z3415⟩,⟨(R Z484 u14 14),Z1513,Z2486,Z3765⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1658 u92 92),Z2841,Z4025⟩,⟨(R u21 Z1050 21),(R u39 Z2019 39),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4163⟩⟩,⟨⟨Z181,(R u121 Z1268 121),(R (R (R Z2351 u14 14) u38 38) u45 45),Z3472⟩,⟨Z505,Z1541,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3872⟩,⟨Z900,(R u39 Z1771 39),(R u57 Z2923 57),Z4054⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),Z3252,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1111 85),(R u121 Z2096 121),Z3261⟩,⟨Z190,Z1288,(R u78 Z2359 78),Z3491⟩,⟨(R u11 Z522 11),(R u78 Z1546 78),Z2639,Z3903⟩,⟨Z923,(R u39 Z1782 39),(R u57 Z2928 57),Z4062⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),(R Z2169 u122 122),Z3306⟩,⟨Z395,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3545⟩,⟨(R Z613 u75 75),Z1583,(R u116 Z2690 116),Z3929⟩,⟨(R Z959 u17 17),Z1849,(R u121 Z3029 121),Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2256,Z3323⟩,⟨(R Z455 u75 75),(R u85 Z1482 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3637⟩,⟨(R u78 Z719 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2799,(R (R Z3974 u15 15) u79 79)⟩,⟨Z1001,(R u39 (R u37 Z1961 37) 39),(R u121 Z3137 121),Z4132⟩⟩,⟨⟨Z163,Z1226,Z2275,Z3424⟩,⟨(R u78 Z492 78),(R Z1525 u14 14),(R u116 (R u114 Z2579 114) 116),Z3811⟩,⟨(R u78 Z816 78),Z1749,Z2862,Z4034⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R Z3207 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1130 21),(R u121 Z2109 121),Z3292⟩,⟨Z285,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3498⟩,⟨(R (R u11 Z534 11) u15 15),Z1558,(R u116 (R u114 Z2676 114) 116),Z3909⟩,⟨(R u114 Z928 114),Z1811,(R u121 Z2937 121),Z4068⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2217,Z3310⟩,⟨Z403,(R (R Z1391 u75 75) u92 92),Z2411,Z3603⟩,⟨(R Z617 u92 92),Z1592,Z2753,Z3936⟩,⟨Z968,Z1866,(R u121 Z3039 121),Z4114⟩⟩,⟨⟨Z149,Z1203,Z2261,Z3328⟩,⟨Z469,(R u85 Z1493 85),Z2471,Z3742⟩,⟨(R u78 Z723 78),Z1635,Z2813,(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u39 (R u37 Z1972 37) 39),Z3158,Z4139⟩⟩,⟨⟨Z173,Z1235,(R u101 Z2316 101),Z3441⟩,⟨(R u78 Z498 78),(R u78 Z1532 78),(R (R u114 Z2592 114) u122 122),Z3817⟩,⟨Z820,Z1753,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4041⟩,⟨(R u21 Z1080 21),Z2052,Z3231,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1141 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3297⟩,⟨(R u78 Z291 78),(R (R Z1336 u92 92) u122 122),(R u78 Z2370 78),Z3505⟩,⟨(R u11 Z567 11),Z1571,(R u116 Z2681 116),Z3916⟩,⟨Z941,Z1819,(R u121 Z2941 121),Z4075⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1187,(R Z2221 u75 75),Z3315⟩,⟨(R u11 (R u1 Z408 1) 11),(R u21 Z1449 21),(R (R Z2432 u79 79) u103 103),Z3609⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1605 u79 79),(R u114 Z2790 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z980,(R u101 Z1934 101),(R u116 Z3095 116),Z4121⟩⟩,⟨⟨Z155,Z1216,Z2266,Z3372⟩,⟨Z479,Z1504,Z2483,Z3747⟩,⟨Z796,(R Z1655 u92 92),(R u39 Z2823 39),Z4022⟩,⟨(R Z1036 u92 92),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨Z178,(R u57 Z1248 57),Z2325,Z3469⟩,⟨(R u78 Z502 78),(R u78 Z1538 78),Z2613,Z3868⟩,⟨Z883,(R Z1760 u97 97),(R u116 Z2890 116),Z4049⟩,⟨(R u21 Z1084 21),Z2057,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1154 u151 151),(R Z2164 u122 122),Z3302⟩,⟨(R (R (R Z352 u69 69) u79 79) u103 103),(R (R Z1340 u92 92) u122 122),(R u78 Z2374 78),Z3521⟩,⟨Z604,(R Z1577 u15 15),(R u116 (R u114 Z2686 114) 116),Z3923⟩,⟨Z946,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R u121 Z2945 121) u122 122),Z4103⟩⟩,⟨⟨(R u65 Z117 65),Z1193,Z2252,Z3319⟩,⟨(R u11 (R u1 Z421 1) 11),(R u21 Z1462 21),Z2450,Z3613⟩,⟨(R u78 Z709 78),Z1614,Z2795,(R (R Z3969 u15 15) u79 79)⟩,⟨Z989,(R u101 Z1939 101),(R u57 Z3112 57),Z4126⟩⟩,⟨⟨Z159,Z1222,Z2270,Z3417⟩,⟨(R u78 Z486 78),Z1515,Z2487,Z3769⟩,⟨(R (R Z800 u14 14) u15 15),Z1712,Z2850,Z4027⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u39 Z2020 39),Z3188,Z4164⟩⟩,⟨⟨Z182,(R u121 Z1271 121),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3473⟩,⟨(R u11 Z515 11),(R u78 Z1542 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3895⟩,⟨(R (R Z906 u17 17) u50 50),(R u39 Z1772 39),(R u57 Z2924 57),Z4055⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3257,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

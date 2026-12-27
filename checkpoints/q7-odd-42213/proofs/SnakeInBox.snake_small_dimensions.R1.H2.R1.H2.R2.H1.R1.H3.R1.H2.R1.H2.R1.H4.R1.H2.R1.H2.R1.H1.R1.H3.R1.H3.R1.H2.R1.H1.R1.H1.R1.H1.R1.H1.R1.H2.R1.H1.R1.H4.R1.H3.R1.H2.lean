import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2590470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 1925293) (lf 16040845519) (lf 17249050849)) (node (node (lf 110511187370117) (lf 138554572243056) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607913) (lf 15101272265) (lf 3309867)) (node (lf 47830433718291) (lf 1135011022429913260) (lf 141302345474209) (lf 3318163)) (node (lf 12953329809) (lf 113263053914246) (lf 909359) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 114912858284177) (lf 3293443)) (node (lf 13892706439) (lf 1387141674136125460) (lf 68725718605909) (lf 3506487)) (node (lf 1261021641035644936) (lf 1441187619047702560) (lf 7047012391) (lf 3342701)) (node (lf 29139809902597) (lf 114912455614601) (lf 141303419347121) (lf 1335324))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 5839167571) (lf 3391763)) (node (lf 1220629) (lf 4228358203) (lf 123709890928845) (lf 3375433)) (node (lf 12550627475) (lf 1153027620231053472) (lf 1908937) (lf 3219847)) (node (lf 2751782919) (lf 1794243) (lf 2105561) (lf 12080021539))) (node (node (node (lf 22541666164741) (lf 15772319828) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446953) (lf 120960776315028) (lf 3211553)) (node (lf 46732801122309) (lf 35738221912093) (lf 12913153249393756520526) (lf 3424597)) (node (lf 1318945) (lf 14295834821) (lf 68727060930605) (lf 9663905808)) (node (lf 10920940892388331929608) (lf 15906480325) (lf 141304224653533) (lf 1335403)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 62128917192783) (lf 141304224555201)) (node (lf 110512261177481) (lf 8855301943827497320616) (lf 1008925627771322520) (lf 3211569)) (node (lf 5838659603) (lf 4362592303) (lf 9445746397716005191840) (lf 3473761)) (node (lf 123705863905425) (lf 40136939708425) (lf 62129856946257) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 15772155968) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 132505178579145) (lf 3449251)) (node (lf 82209907429036952849072136) (lf 103366241058964) (lf 68725987057749) (lf 3375425)) (node (lf 119307817394325) (lf 106115691421873) (lf 1612349146718289958) (lf 3441009)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 548892))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 5839151123) (lf 3375385)) (node (lf 29139004465171) (lf 12819325083) (lf 1008927827197329612) (lf 3490121)) (node (lf 33537051025429) (lf 581699) (lf 16175145129) (lf 3441021)) (node (lf 95668787273890) (lf 5436448837) (lf 1024123) (lf 1597475))) (node (node (node (lf 40133852274697) (lf 876630) (lf 40133852274697) (lf 40133852274697)) (lf 91882494649641645491191824) (lf 52232641372183) (lf 3227941)) (node (lf 99516071190675) (lf 68723570810925) (lf 53332690051105) (lf 3359063)) (node (lf 35736342732817) (lf 14295801989) (lf 16175177933) (lf 98965710602256)) (node (lf 128104984289445) (lf 7449747535) (lf 140754468831452) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 62128917192781) (lf 141303419248833)) (node (lf 112161729912964) (lf 3959857203) (lf 14967087323) (lf 3424565)) (node (lf 10268893319) (lf 516143) (lf 15906709669) (lf 3359079)) (node (lf 303139) (lf 57729259970569) (lf 13577312605488510992464) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 132506252353737) (lf 3383707)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 68725987057693) (lf 3506497)) (node (lf 972861642219094152) (lf 106115557105825) (lf 1908841) (lf 3539313)) (node (lf 12148121765) (lf 12175328519692063703106) (lf 1007715) (lf 704540))) (node (node (node (lf 13355901063) (lf 123158724870216) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 1531274456545771540) (lf 3490073)) (node (lf 29139004497941) (lf 35738222026781) (lf 1826911) (lf 3244363)) (node (lf 51131384602653) (lf 1630403) (lf 893035) (lf 3359103)) (node (lf 22542605918217) (lf 7315497029) (lf 1007675) (lf 13423108168))) (node (node (node (lf 84122371432583) (lf 15033262176) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783057) (lf 1540282755446259734) (lf 3424553)) (node (lf 117108257235077) (lf 106115557187765) (lf 1585320401457348640) (lf 3490135)) (node (lf 53328528744465) (lf 5302198343) (lf 16980484269) (lf 109960827043856)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1153060608667254972) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 62127843385361) (lf 3195139)) (node (lf 1216014783430647814) (lf 1482805) (lf 1810525) (lf 3359031)) (node (lf 18143619768329) (lf 35738356260897) (lf 129757942939812) (lf 3506535)) (node (lf 1351843) (lf 99135754491495030974873608) (lf 13577312605488242360368) (lf 15771828248))) (node (node (node (lf 1543577607) (lf 1597526) (lf 1543577607) (lf 1543577607)) (lf 91277957943850287122137102) (lf 8855446076609906966728) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 170427658059798) (lf 105181121531399715726917660) (lf 3260741)) (node (lf 1270046982634954770) (lf 869299194305052832) (lf 62129453998121) (lf 3539315)) (node (lf 3154452519) (lf 1925325) (lf 811059) (lf 16107044892))) (node (node (node (lf 22541666164743) (lf 138551887888456) (lf 22541666164743) (lf 22541666164743)) (lf 26941055115281) (lf 121510599237829) (lf 3277083)) (node (lf 46732801155093) (lf 68723570860061) (lf 6510338135) (lf 3359055)) (node (lf 999887088542466190) (lf 11953832472922519257092) (lf 1941739) (lf 3473791)) (node (lf 57727649128485) (lf 14832771277) (lf 1711436586065690684) (lf 1335382))) (node (node (node (lf 110512261111943) (lf 16107044971) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 123709622493337) (lf 3162411)) (node (lf 954846693886673028) (lf 139101174472885) (lf 141302345490653) (lf 3178845)) (node (lf 10625756950164750401552) (lf 5839118407) (lf 7584211023) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 210014908956734) (lf 11274993704))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 1433763) (lf 1712209) (lf 17249050817)) (node (lf 110512261111941) (lf 132503030800529) (lf 123709622395033) (lf 3326251)) (node (lf 1677910023) (lf 1564735) (lf 141302345375905) (lf 3375457)) (node (lf 15100813457) (lf 1646665) (lf 131407344681134) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 12885606464) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 132506252353743) (lf 3326211)) (node (lf 927837190414786694) (lf 1387137825643986964) (lf 51133398294557) (lf 3522871)) (node (lf 1261025489527685128) (lf 11806208975238779502624) (lf 7449894951) (lf 3285391)) (node (lf 10773096719422698307588) (lf 119311039013061) (lf 141303419117745) (lf 11274616860))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 6107603027) (lf 3178773)) (node (lf 15944596496403) (lf 94905178124558541550665754) (lf 139103322218709) (lf 3408201)) (node (lf 14698111123) (lf 1153027620096835744) (lf 1908905) (lf 3375485)) (node (lf 385063) (lf 1925339) (lf 1908953) (lf 12080930868))) (node (node (node (lf 40133852209157) (lf 131955623329876) (lf 40133852209157) (lf 40133852209157)) (lf 62125695639569) (lf 118761551593620) (lf 3244321)) (node (lf 83417800140907063963435012) (lf 68723839311917) (lf 15101321435) (lf 3473749)) (node (lf 18143888220177) (lf 117111478853765) (lf 13429734148749316948012) (lf 9663963152)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 141304224653501) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 53331750395977) (lf 17248952545)) (node (lf 110512261243017) (lf 8855234388183685070992) (lf 6376104027) (lf 3309873)) (node (lf 5838659591) (lf 532543) (lf 9445746397715736690848) (lf 3490145)) (node (lf 123708011454617) (lf 57729796874311) (lf 62129856946225) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 131954281152576) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 114912724066449) (lf 3482023)) (node (lf 82209907429036952849055752) (lf 12617949348) (lf 53332555767837) (lf 3408193)) (node (lf 720660063086346376) (lf 141300197744829) (lf 1612345847780524070) (lf 3457393)) (node (lf 99517145063557) (lf 8560262138234951729288) (lf 9445818464107209818288) (lf 1597468))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 1744981) (lf 3408153)) (node (lf 46731190509587) (lf 104466222637210) (lf 1135030266232520916) (lf 3539273)) (node (lf 51131384569883) (lf 680003) (lf 132506789159081) (lf 3473789)) (node (lf 95668720124038) (lf 6241787981) (lf 8389615707) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 1925206) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 1540282755446358086) (lf 3309861)) (node (lf 117108257235091) (lf 68723570810909) (lf 53332555735073) (lf 3408215)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 16175177901) (lf 105562780467216)) (node (lf 128104447385737) (lf 6375989319) (lf 140754468831420) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 12080472116) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 53331750395921) (lf 1157563658807279808)) (node (lf 1171471) (lf 3557187603) (lf 14832853147) (lf 3473717)) (node (lf 1253401) (lf 12953575611) (lf 15637979301) (lf 3408231)) (node (lf 319523) (lf 57729796874249) (lf 13577312605488510992432) (lf 10201251864))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 123709085524113) (lf 3457287)) (node (lf 1543675923) (lf 4228177943) (lf 68725718556749) (lf 3522881)) (node (lf 972865490711134344) (lf 141300197728433) (lf 7584161865) (lf 3359091)) (node (lf 12148056197) (lf 1695949) (lf 1007699) (lf 15033171996))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 1531270608053633044) (lf 3522841)) (node (lf 46731190542357) (lf 68723839311931) (lf 53332690034775) (lf 3260747)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 909419) (lf 3383707)) (node (lf 57727112241189) (lf 7315628109) (lf 2072701) (lf 14227767331))) (node (node (node (lf 92918464454791) (lf 15772418144) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 12617996332616565440534) (lf 3457321)) (node (lf 117110136316053) (lf 139101174472891) (lf 12986944728738600452128) (lf 3539287)) (node (lf 53330676293657) (lf 5839069255) (lf 9298240007368015970476) (lf 116557896908816)) (node (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 7449862207) (lf 13087604776)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 62128917192721) (lf 3227907)) (node (lf 9731956871) (lf 33538661834773) (lf 53332555817045) (lf 3408183)) (node (lf 10330320810210796666888) (lf 35738221944865) (lf 15570862244) (lf 3539303)) (node (lf 1368227) (lf 12101532526851584983048) (lf 13577312604388730732592) (lf 131951596797976))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 8265082710607389065360) (lf 3293455)) (node (lf 10134659219) (lf 170428463366166) (lf 123709890978005) (lf 3293509)) (node (lf 1270064574820999186) (lf 1153027620231151792) (lf 1974505) (lf 3252619)) (node (lf 3154452519) (lf 1695939) (lf 679987) (lf 16912449564))) (node (node (node (lf 40133852209159) (lf 14227783764) (lf 40133852209159) (lf 40133852209159)) (lf 62125695672361) (lf 121510599237781) (lf 3293467)) (node (lf 29139004465157) (lf 35738221977645) (lf 6510338127) (lf 3457359)) (node (lf 999903581619568790) (lf 11953868503918561476612) (lf 1958123) (lf 3506559)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1711436586065559612) (lf 15033172003))) (node (node (node (lf 84122371432581) (lf 16108052592) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 14564368585) (lf 3195179)) (node (lf 954862087049461892) (lf 139101174472877) (lf 141302345490593) (lf 3277149)) (node (lf 10805780625) (lf 5839052807) (lf 7584211023) (lf 131951059927056)) (node (lf 1433773) (lf 14027448463) (lf 210014103650366) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 1532079) (lf 53331750412361) (lf 141304224686305)) (node (lf 92919001391241) (lf 132504104607889) (lf 15101272217) (lf 3457327)) (node (lf 47830433718279) (lf 4362592315) (lf 9445746397716005191888) (lf 3408225)) (node (lf 15101075617) (lf 44535120453701) (lf 1974385) (lf 92369177608216))) (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 12684992653) (lf 123709085573265) (lf 3350935)) (node (lf 18143082831881) (lf 11363464594523139899412) (lf 68725718605853) (lf 3391803)) (node (lf 1261025489527668744) (lf 1441187619047604256) (lf 7449665575) (lf 3375473)) (node (lf 10773132750418740527108) (lf 119311039013001) (lf 9445818464107210014928) (lf 12080021532))) (node (node (node (lf 79187223900077411688054791) (lf 16107044931) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040452263) (lf 5704933395) (lf 3277077)) (node (lf 29138736029715) (lf 12819341499) (lf 139103322218701) (lf 3424585)) (node (lf 119859250946194) (lf 1597507) (lf 15638012073) (lf 3391869)) (node (lf 319495) (lf 1053962173398220994) (lf 17248887001) (lf 12885426211))) (node (node (node (lf 40134925950981) (lf 138552693194836) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446929) (lf 990910679573102740) (lf 3293473)) (node (lf 83418980732527781374738436) (lf 68723839311901) (lf 15101321423) (lf 3490133)) (node (lf 35736342732825) (lf 13490495621) (lf 13429788191944845393964) (lf 10939924496)) (node (lf 97318121824421) (lf 5436465223) (lf 141304224522429) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 62127843418185) (lf 17248952513)) (node (lf 6198790635083801870468) (lf 8855301943827497320592) (lf 6376087635) (lf 3375413)) (node (lf 10256777027746147745798) (lf 4362592303) (lf 9445746396616225063072) (lf 3514795)) (node (lf 123708011454609) (lf 57729796874309) (lf 62129856716849) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 132506252353741) (lf 3514795)) (node (lf 6493974569610265067656) (lf 12617949332) (lf 68725987057741) (lf 3440961)) (node (lf 7969714099905612644488) (lf 106115691323553) (lf 1612349146718060582) (lf 3482023)) (node (lf 12148088997) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 13422362652))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 51132995510293) (lf 3424537)) (node (lf 46732801122323) (lf 1548349) (lf 1135030266232520908) (lf 3162443)) (node (lf 33537319477269) (lf 811075) (lf 15638012073) (lf 3506557)) (node (lf 1384489) (lf 7315529805) (lf 8389615675) (lf 1597603))) (node (node (node (lf 40134926082057) (lf 16107044950) (lf 40134926082057) (lf 40134926082057)) (lf 97318524493969) (lf 1540282755446358038) (lf 3375401)) (node (lf 117110136283283) (lf 68723570745373) (lf 1585320401457348688) (lf 3424599)) (node (lf 53330676293661) (lf 1630279) (lf 139104396091565) (lf 9664225296)) (node (lf 128104984289417) (lf 5302181903) (lf 140754468700348) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 62128917192777) (lf 3162371)) (node (lf 1215997189231337478) (lf 483379) (lf 14967070875) (lf 3506485)) (node (lf 18143619768341) (lf 12953575599) (lf 15839592644) (lf 3424615)) (node (lf 417827) (lf 12101532530700077023300) (lf 111225344864161882050265136) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 132505178546321) (lf 3178761)) (node (lf 1812111379) (lf 170428463464486) (lf 68725718556701) (lf 3547567)) (node (lf 972865490711117960) (lf 141300197728417) (lf 7584161833) (lf 3391859)) (node (lf 6641602578041397330052) (lf 1679555) (lf 1007667) (lf 876572))) (node (node (node (lf 1122313) (lf 15772221512) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 12544200348022960848916) (lf 3162395)) (node (lf 29138736029701) (lf 33539064504349) (lf 6510338139) (lf 3293515)) (node (lf 14966546583) (lf 46734412161093) (lf 876643) (lf 3408255)) (node (lf 26940786663433) (lf 7315496973) (lf 68726792364093) (lf 14228414548))) (node (node (node (lf 92919001325703) (lf 131956428636256) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 123709622493385) (lf 3506473)) (node (lf 117110136283269) (lf 139100906021045) (lf 1585320401457250336) (lf 3391835)) (node (lf 53330676293649) (lf 47833655336967) (lf 1957999) (lf 9664380944)) (node (lf 1044931881915957384) (lf 14027448519) (lf 210014909087838) (lf 109962437656616)))) (node (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 123709085573321) (lf 3252619)) (node (lf 96216999387271) (lf 33538661720085) (lf 68725987057755) (lf 3424567)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 7449944135) (lf 3178861)) (node (lf 1351717) (lf 12101532530700077023240) (lf 132507057856689) (lf 138548666662936))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 8855378520966094717072) (lf 3490065)) (node (lf 10403094675) (lf 1396149972701069334) (lf 139103322218715) (lf 3342661)) (node (lf 1270064576834273307) (lf 1153027620231151776) (lf 16175145161) (lf 3449251)) (node (lf 2751782919) (lf 1794255) (lf 1666398938913718322) (lf 11274616867))) (node (node (node (lf 40134925950983) (lf 123159530176596) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446957) (lf 119311307415701) (lf 3440925)) (node (lf 46731190509573) (lf 35738221977629) (lf 6376087639) (lf 3375445)) (node (lf 999903581619568782) (lf 117111747322053) (lf 1941613) (lf 3539327)) (node (lf 10920940892388331929636) (lf 14027432077) (lf 14020088513050138345532) (lf 15033720928))) (node (node (node (lf 92918464454789) (lf 16912449643) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 119311307448473) (lf 3244331)) (node (lf 1237015) (lf 139100905971885) (lf 123709890961569) (lf 3342685)) (node (lf 12953329817) (lf 98530627489893313900199942) (lf 7584210991) (lf 138548129792016)) (node (lf 1417379) (lf 14966972615) (lf 1720442135247568958) (lf 11275165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 62127843434569) (lf 141304224686273)) (node (lf 110511187435657) (lf 7084346957107568115856) (lf 14564270233) (lf 3178801)) (node (lf 5838675991) (lf 4362592315) (lf 8302034753247350751392) (lf 3440993)) (node (lf 106113677861009) (lf 57729259987013) (lf 62129856946281) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 12885778496) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 123709085556937) (lf 3416479)) (node (lf 26940249612297) (lf 1387141674136010772) (lf 53332555767885) (lf 3178813)) (node (lf 119307280507017) (lf 1441187618913386528) (lf 1612349146718289990) (lf 3408241)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 9445818464107210014896) (lf 12885426204))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 6107619411) (lf 3277079)) (node (lf 46730922074131) (lf 12685107355) (lf 139103053717709) (lf 3457353)) (node (lf 33537319477275) (lf 565315) (lf 16175145161) (lf 3416479)) (node (lf 96218610196615) (lf 1679437) (lf 17181769944) (lf 12886237248))) (node (node (node (lf 22541666230281) (lf 15033172054) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 52232641470535) (lf 3178789)) (node (lf 83418980840616371454885892) (lf 33538661785629) (lf 1843297) (lf 3539285)) (node (lf 53328528777241) (lf 14295867589) (lf 16980517101) (lf 92368640737296)) (node (lf 128104984289447) (lf 6376005711) (lf 139104127525053) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 12080300084) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 44535388905489) (lf 17248821441)) (node (lf 7379454313395251101828) (lf 434227) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 10268893331) (lf 516155) (lf 15906709701) (lf 3539297)) (node (lf 1335331) (lf 44535120437257) (lf 62129722695761) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 123709085556881) (lf 3547567)) (node (lf 7674638256168252850316) (lf 12148048020) (lf 53332555702301) (lf 3473729)) (node (lf 972865490711134356) (lf 141300197744817) (lf 1612349146315407398) (lf 3506545)) (node (lf 11342749829) (lf 8560262142083443753096) (lf 9445818463007429755056) (lf 14227767324))) (node (node (node (lf 11208417415) (lf 13422477384) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 1531274456545771588) (lf 3473689)) (node (lf 15944596496389) (lf 35738222026805) (lf 1135030266232471756) (lf 3195211)) (node (lf 51129505521685) (lf 1614019) (lf 1925227) (lf 3539325)) (node (lf 26940786663461) (lf 6241755205) (lf 1007707) (lf 13422362659))) (node (node (node (lf 79791760533807327459983364) (lf 16912449622) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849705) (lf 1540278906820018198) (lf 3408169)) (node (lf 99516071190661) (lf 95507501207548606221221916) (lf 12986944728738600452128) (lf 3473751)) (node (lf 35736342700049) (lf 47834058006599) (lf 16980484301) (lf 13087408144)) (node (lf 1044931881915957412) (lf 7449862223) (lf 139104060407996) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 53331750363153) (lf 3187075)) (node (lf 1216014781417381894) (lf 417811) (lf 122060556427418) (lf 3522869)) (node (lf 13745439023113) (lf 1581121) (lf 15839592612) (lf 3457383)) (node (lf 811043) (lf 12101424440460528091144) (lf 13577312605488510795824) (lf 10201423896))) (node (node (node (lf 1105927) (lf 704579) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 132506252353681) (lf 3211535)) (node (lf 5570224147) (lf 170428463464470) (lf 68725718491165) (lf 3178821)) (node (lf 1269787) (lf 141300197630113) (lf 7047028777) (lf 3506547)) (node (lf 1368103) (lf 1794253) (lf 811091) (lf 1925148))) (node (node (node (lf 22541129293831) (lf 131954818023496) (lf 22541129293831) (lf 22541129293831)) (lf 35737416605737) (lf 1531274456545656852) (lf 3195163)) (node (lf 46730922074117) (lf 68723570860085) (lf 53332690001999) (lf 3342667)) (node (lf 855771900466610318) (lf 46734143692805) (lf 1007723) (lf 3441023)) (node (lf 26940786647049) (lf 14027432133) (lf 1711436586065690716) (lf 704547))) (node (node (node (lf 110511187370119) (lf 138553498501216) (lf 110511187370119) (lf 110511187370119)) (lf 97318390276241) (lf 15101272277) (lf 3522857)) (node (lf 810731505810817156) (lf 106115557138605) (lf 1585320401323032608) (lf 3440987)) (node (lf 10625612834976674545680) (lf 4899528711) (lf 925807) (lf 123154966773776)) (node (lf 1044931881915941000) (lf 14966989007) (lf 210014909087806) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 132505178595529) (lf 3260675)) (node (lf 11745239183) (lf 1387141674136125476) (lf 53332555816989) (lf 3473719)) (node (lf 1261025489527685140) (lf 1441187619047702576) (lf 7449944103) (lf 3309933)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 141303419347153) (lf 286748))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 8855446076609906966672) (lf 3522833)) (node (lf 10403111059) (lf 1531963) (lf 139103053766869) (lf 3342663)) (node (lf 1270064576834265106) (lf 9445602264933595480224) (lf 16175145129) (lf 3187075)) (node (lf 335911) (lf 1925327) (lf 2105577) (lf 11275624488))) (node (node (node (lf 22541129293829) (lf 14227955796) (lf 22541129293829) (lf 22541129293829)) (lf 35737416572945) (lf 120960776315076) (lf 3522845)) (node (lf 46732801187861) (lf 68723839311925) (lf 6376054863) (lf 3391829)) (node (lf 999903581619536014) (lf 13758963909) (lf 68727060930637) (lf 83572547584016)) (node (lf 10920940888539839889416) (lf 14832738501) (lf 1711436585126035516) (lf 1925155))) (node (node (node (lf 92919001325701) (lf 16913358972) (lf 92919001325701) (lf 92919001325701)) (lf 106114751733905) (lf 14564368537) (lf 3260715)) (node (lf 1677910035) (lf 1135012671898730668) (lf 141302345474257) (lf 3211615)) (node (lf 15100813465) (lf 113812943986823) (lf 909391) (lf 10200776728)) (node (lf 1532077) (lf 16040714439) (lf 17249050865) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa441c37308d5 0x1c1a442c37909ae 0x17e2383c64d0e7a 0x110423648878b92) (w 0x175c2d9844e9113 0x22362d985f89117 0x192431886e908e1 0xa82448c123111f)) (q (w 0x1ba2449c28f01b2 0x225e36088958ea6 0x1a8429585b90571 0x1bc4315862d0e2e) (w 0x14dc0df84710dde 0x1d4c34c462b86e6 0xadc44dc6491133 0x36444ec28f023e))) (q (q (w 0x22863a38744913f 0x22962eb88a38e0a 0x6e415a48a789e2 0x19f40d181f90622) (w 0x186c30b861d0cce 0x47a454c0070c2a 0x15dc2fb48ab820e 0x22be2b385e8915b)) (q (w 0x11b4458c8950c91 0x22d603481231167 0x17e445bc5b5056d 0x18a431687570d42) (w 0xf1245cc6ed0de2 0x11b245dc4e509c6 0x110422848bd8b76 0x23063a98750917f)))) (q (q (q (w 0x44400d48c38e86 0xd8c23148c5821e 0x23264508726918f 0xa82465c5910bae) (w 0x16ec16e88cd81a2 0x205c2b38818919f 0x234e2b3886491a3 0x180441248d590c6)) (q (w 0x183c41648d78c06 0x20b246cc8d710ee 0x4ca46dc877030a 0xc5410648dd82fe) (w 0x5f409943158626 0x202c23d880c91bf 0x207c23d882091c3 0x11fc243884c91c7))) (q (q (w 0x1e3c23d879091cb 0x121442848e791ca 0x12043ca48e9890e 0x1182475c8e90f1e) (w 0x15342e348ed81e6 0x1fb440c860111df 0x1b72478c80b1022 0x1972479c6e90ea6)) (q (w 0x1aaa32ec6910e7a 0x1d0436748f58e8e 0x23de3a987028d9f 0x23ee27a88f98ea2) (w 0x16f247ec8f308a5 0x1a42399c6310e66 0x237c41248ff8e7a 0x1bba480c13302fe))))) (q (q (q (q (w 0x241638b89038e5a 0x1b7a483c8990d19 0x242e38289098e8e 0x1e3a486c5430fdd) (w 0xd841d5490f8a82 0x244e2a285149223 0x13bc47bc8f70dd1 0x245e47b846a922b)) (q (w 0x1ac448cc70d0e15 0x1a3a48ec4f51237 0x1cf4370491f91ea 0x248e2d985f49243) (w 0xd7422f492588d6 0x249e18585f886bb 0x195a494c7530d51 0x237c3d346578e82))) (q (q (w 0x24b644c86a89257 0x171a497c325056a 0x3cc3d749318a8e 0x9d410649338f4a) (w 0x24de243880a926b 0x8ce11a82330569 0x202a49cc28f0545 0x1c9249dc84d01e6)) (q (w 0x24fe388893d8ea6 0x20624a0c5670be1 0xaaa4a1c86501e6 0x6b40fb4945835a) (w 0x205c0798862928f 0x1a0438086d49293 0x24924a5c1f90762 0x17b21f6c3ed07e2)))) (q (q (q (w 0xb342f643f185f2 0x1a0a4a6c499124b 0x11aa341c1f90c4a 0xf5c1d6494f911a) (w 0x86c10649518756 0x25563a3868e92a7 0x1b944abc70d0d29 0x256e22982a312b3)) (q (w 0x121c427495d851e 0x258639686e292bf 0x13d24b1c90b09ed 0x24a43a8496589b2) (w 0x259e38686e49253 0x25a6408818b1009 0x25ae42e818b1041 0x25b6433818b1045))) (q (q (w 0x7ca4b7c28103ed 0x8324b8c1990336 0x1d4c3884973843e 0x25de2e785f892eb) (w 0x7e24bcc5bb08a5 0x24f43a846818d02 0x25ee2498508927b 0xff424883df0789)) (q (w 0x11b24bec50b0a1a 0x189c34d497f911a 0x23124c0c68f056e 0x7d2462c7d91072) (w 0xc824c1c54b0502 0x23fc3a44985925a 0xbac2ed82a111ff 0x176a4c3c0d10962)))))) (q (q (q (q (q (w 0x12c42ed498991fe 0x21bc30188229317 0x118a4c6c2eb05ba 0x21c096498f86c2) (w 0x6742ae85169323 0x9340b083269327 0x265e0b584f2932b 0x176a4ccc0870265)) (q (w 0xda4231499b8932 0xad444c8742933b 0x267e2e4830b0bb6 0xad24d0c3db0a29) (w 0x1aa419049a38616 0xc2c4c282b4934b 0x26a647a8744934f 0x1cf435649ab8642))) (q (q (w 0xf842b949ad8ce2 0x26c61b0851a935f 0xbac2588989053d 0x26d62dd82a09367) (w 0x7724dbc47b131d 0x1bc44a749b9833a 0x1a84314862d0eae 0xc2c26c82b50d3a)) (q (w 0x26ee0ce8516929f 0x1d5c4dec73d0dd9 0x249c4e0c46b137f 0x13644a785b50b76) (w 0x270e39e86c4929f 0x1a763ab873d0d39 0x1d7a4e2c5f9056a 0x1cec30d49c780d6)))) (q (q (q (w 0x272e003867d1393 0x145428d82230ae5 0x87c11181f6939b 0xbf410649cf8ae6) (w 0x19c639e867093a3 0xbd44e849d38e52 0x1c4e486d093a3 0x15742ec49c98762)) (q (w 0x275e01381de93ab 0x176a452c8a509d9 0x176a4ecc6270e8a 0x277627b89db9146) (w 0x277e31886990571 0x11aa4f0c28f053d 0x1d1c36149e389b2 0x1f40fb49e58dbe))) (q (q (w 0x24be185892e93cf 0xaaa4f4c28f0569 0x6b428b41b18362 0x27b647c85f893d7) (w 0x26ba311c6250c45 0x7dc28d821f0b42 0x13b2312c1ad0a2e 0x27be3ad89af9232)) (q (w 0x1bc24f8c8950e85 0x27d635089f38e1a 0x1ade30b86b706b1 0x221a4fbc3b10d9a) (w 0x1d5c27885db0632 0x18c431487030e86 0x110423586e90dda 0x27a24fcc4a90b92))))) (q (q (q (q (w 0xc2c4e249fb8616 0x12ac06f845093fb 0x28061a9851a93ff 0x176a501c5c90bb5) (w 0x246c1904a058e86 0x13c2504c4f1140f 0x242c2784917922e 0x18a43a485d69417)) (q (w 0x11aa506c4510dc2 0x26ac2ed4a0f8882 0x284648f83209357 0x105427b4a138542) (w 0x285e4ed84f0942b 0x1e9250cc8f709e1 0x12c43d74a1b85ca 0x287e4d485d8943b))) (q (q (w 0xa3c0b982df134d 0x288e4fa82b89443 0x2896083828f08e2 0x192a513c5610bb1) (w 0x1c343644a299142 0x1762516c6751457 0x18bc3294a2f8b16 0x28c620d84f48ca7)) (q (w 0x1d22519c0d30f49 0x175c22b8a359242 0x145c28d855d06a6 0x176c2d98450946f) (w 0x18b43a486e51473 0x18b634886950c52 0x186e30e861b000d 0x16ec31486e108a1)))) (q (q (q (w 0x18b42ed82a10e92 0x18a647989e28c3b 0x1692348c44108a2 0xb342ed46e18876) (w 0x28ee03381228dcb 0x28f606c82df0c39 0x158a51fc3d10bad 0xec436686170e3a)) (q (w 0x19de31786769483 0xad4351c62f0d45 0x105429c839c9487 0x24e2523c06d148b) (w 0x18bc34b493981b2 0x1a5e4e581f88c5f 0x14544e5c55d0bad 0x292631383530e8a))) (q (q (w 0x16d4316c62d0541 0x28f416f80d91497 0x19f633e81f8947b 0x175a526c5b90569) (w 0x1b743a184510b66 0x1b4636883b0949f 0x176a528c2f10419 0x1d142278a538b66)) (q (w 0x1caa3a2c6270dbe 0x2956384872b8e5a 0x192a52bc4f70b36 0x1eb2347c68f0e8e) (w 0x34c3d64a5985ba 0x297611082ac94b7 0xa8a52fc9071345 0x34c3dc4a6181b2))))))) (q (q (q (q (q (q (w 0x5cc0b387a694c7 0x299e39686c694cb 0x3645194a698c9e 0x29ae16e87b69467) (w 0x249a536ca690249 0x1d444d18a6f8b6a 0x1dc2318c6310d32 0x1d9a3a8c4150836)) (q (w 0x13da538c06d00d2 0x145a539c1250e0e 0x16d42fc4a758ae2 0xaec44d812294ef) (w 0x29e6484864a9137 0x1a53dc4a7089d 0x1eea30bc6170c2a 0x1b7c2284a7d8956))) (q (q (w 0x12ac22846278c4e 0x1a32540c7bb14ff 0x1cb43394a83912a 0x1852542c64f0ce7) (w 0x11ba30ac0070d6e 0x41c35bc8ab1162 0x13c2544c441150f 0x59c2784a8b8956)) (q (w 0x2a3e511846e951b 0x27e2548c107051e 0x29e408f49f989b2 0x114254ac4511527) (w 0x6545304a9794f2 0xd4c2274a998322 0x40c0914a9b8a2a 0x2a7e06987a6953b)))) (q (q (q (w 0x1932550c4ab0f4d 0x2a8e356864d8e7a 0x12ac3d24aa5823e 0x2aa626c8916954f) (w 0x1b7a555c44113c5 0x12ac3d846df91ea 0x2ab64ff87a691eb 0x1ec2557c1810ee9)) (q (w 0xa3c15c4ab185ba 0x30424c84609567 0x2ade38184f0956b 0x11ba55cc3690a35) (w 0xc2c4d54abb8b76 0x12c455b49ab8b92 0x3540924ab782ce 0x2afe4c289e8957b))) (q (q (w 0x1952560c5b50bb5 0xb7c55f46558e7e 0x19444ab82a0957f 0x2b0e07e82b892af) (w 0x13d20f2c1e50a2d 0x2b1e2388ac591ee 0x1192564c8f713c5 0xd8422f4acb86d2)) (q (w 0x2b3e26c87f8959b 0x13da568c4b10f49 0x1d4c3604ad39236 0x37c255869095ab) (w 0x19b256cc7bb15af 0x1a6634c8adb8ea6 0x27fa56ec0850161 0x258e22084ab12c6))))) (q (q (q (q (w 0x4ca56fc4870b8d 0x18b2570c08702f6 0xa7a316c2eb01be 0xba42ec4a119422) (w 0x1b3c37f4ae38ac2 0x22c09a46cf8762 0xc9a572c4870dff 0x13dc385870d0d62)) (q (w 0x2b9e12f83268e17 0xaf4574c9f508dd 0x2bb60b687a495d7 0xbfa528c2f714a1) (w 0x2b72577c1fb040a 0x241c1504add8506 0xc9449682ba95e3 0x146c1f0851695e7))) (q (q (w 0x2bde516839a95eb 0x2be606981651511 0x78257dca35089d 0x2a941934afd93a6) (w 0x2bfe0b287b2954b 0x1ecc316c4b50c59 0x12d430e4b01851e 0x28d42ed4b0385d6)) (q (w 0x12d4583c8bf160b 0x492584c2eb01be 0x14e40f08b0b950a 0x1b40f04b0d80da) (w 0x171a588c539161f 0x16c42fe4b138a82 0x16dc2934b158a4e 0x9c45284b1788de)))) (q (q (q (w 0x22fa58cc341067a 0x2c760698b1b896a 0x11dc58fc4c308bd 0x17ac28882aa9643) (w 0x87c2f545118b8e 0x12d458284509647 0x17d2592c5c9160b 0x12d42284b278aee)) (q (w 0x2cae49e85989653 0x1cf43ab4b2d8bea 0x27964f2839e965f 0x1bb439e8757110d) (w 0x1ba656d86e88ddb 0x2cc644488f308a1 0x2cce03680670ee1 0x2cd617c887f14a1))) (q (q (w 0x47259bc70d0e31 0x24142374a97952e 0x2cdc3644b398a5a 0x2cde0698b248d93) (w 0x2cee1ce8a690239 0x2cf62bf85811295 0xe6a59fc5b70a55 0x1cf43944897912e)) (q (w 0x2d0e38a85931683 0xc3c18884dd1295 0x17d41f383cd0ac2 0x1d5c2cc85930bee) (w 0x1c543a9873d0e4a 0x17240df852d0e22 0x1c942cc4b458aee 0x2d0e5a18528968f)))))) (q (q (q (q (q (w 0x11ba5a4c04b0265 0x11041b988bf11e6 0x4d401682ae9697 0x1c642954b4d81de) (w 0x1bc637885b90e1a 0x149a5a7c0fd1695 0x12d42ed4b518b62 0x11bc3788aea96a7)) (q (w 0x2d5627181448de3 0x14325abc5410fa1 0x17725acc4c5084e 0xbe428845dd946a) (w 0x2cbe5978714946b 0x22ea596c5c91659 0xc5245dc809102a 0x2d6e19e834304fa))) (q (q (w 0x22025aec72d0e2d 0x108c2854b5f8a76 0x2b6e56d871096c3 0x2d8e426854710c5) (w 0x14325b2c51308c5 0xac0974b678806 0x2d043624b698266 0xc5411d83408d8b)) (q (w 0xc525a0c2f714a2 0x2dae19e834304f6 0xc54138809f0495 0x2dac17b8a511682) (w 0x2d0659f846e8497 0x218a5b6c5670bd5 0xdcc42b4b6f8aee 0x8f44a94b7190da)))) (q (q (q (w 0x2dce079846292a7 0x1a1edc3db0a19 0x258422746238c46 0xc0c19e46c78d8e) (w 0xdcc3784961859a 0x2dde29d85c696eb 0x16ba5bcc1b30551 0x100c2854b7b8a7a)) (q (w 0x2dfe49485fa96fb 0xe725c0c5770646 0x10642bb85990d8a 0x297652e82ae8d8b) (w 0x2e0e130825f0ef5 0x1e6a359c6b50d65 0x2ce25c2c75f04c6 0x22225c3c57706e6))) (q (q (w 0x220238bc7171206 0x2c92481c77d04c6 0x2e2e0698b898882 0x2e3642b82630ee1) (w 0x2e3e0c283150681 0x1c463888ad50735 0x1c5256acb2f0bf5 0x130c23047158e7a)) (q (w 0x2e4626885088e7b 0x2e4e17d82f30419 0x2cc25cac0df1651 0xbc2314b318882) (w 0x2e660788135172f 0x1dac5cdc2631055 0x2e7e28785e8973b 0x17da5d0c4c31642))))) (q (q (q (q (w 0x12044984ba38b92 0x216417287ac974b 0xbdc13e8342974f 0x2eae17c82ac9753) (w 0x160a0e4c19b0391 0xd441c045838ab6 0xdae1a7836a8703 0x15ca0e5c19b0395)) (q (w 0x6640da45738ab2 0x254e0cc8952836b 0x15925d2c60b1749 0x15442b145658aa2) (w 0xd6e1a3835a8ac7 0xdf21acc34706b1 0x6440d1437d8692 0x6960c881a48347))) (q (q (w 0x23c217ec2fd1645 0xd3c4be48f191d2 0x273e2ac89ce92fb 0x2daa581c0df1605) (w 0x18045d04b238302 0xfb626f83ec96d7 0x2cf25c3c533170d 0x6041254b3d8aa6)) (q (w 0x1b1629986c48497 0x22a25a2c5351689 0x188400348a98322 0x186630c80068c43) (w 0x112003c61f000d 0x190405c40458c66 0x187e33c81f88173 0x7e2319c67b03f1)))) (q (q (q (w 0x1a1411c41f98cfe 0xb0e35282c28473 0xec2320c6cd0761 0x1b541d846798da6) (w 0xec636b83b08cf7 0xfca33fc6d907e5 0x1bd424743f38db6 0x123e37b848e8d0b)) (q (w 0x16f2352c7350b79 0x1cdc2de46cd8e72 0x19fe3a9867e8b7b 0xb0a05cc7470171) (w 0x1d1c34242c38e8e 0x1a963a386a48d0b 0x8e2022c72d0089 0x1cb41f942398e5a))) (q (q (w 0x18f6386863c87e7 0x197a328c70d0ca1 0x1ad431f465f8d6a 0x187e39f861e8c7f) (w 0x1862320c73f0c81 0x1d0431946198e82 0x19a639d86688c67 0x1a35ac7230d71)) (q (w 0x1c8c0fc40078e46 0x19e6391867883f3 0x196a31dc7010c75 0x1c04332465b8e02) (w 0x1ae638086ba8ccb 0x19ea310c7010c41 0x210c00d467b8e02 0xeee1dd801a8d77)))))))) (q (q (q (q (q (q (q (w 0x6a1a7c34f0035 0x210400d46d38f92 0xd161a2801a8dab 0x6a1a8c3510035) (w 0xf0400d43b5876a 0x1b5e3f9801a8783 0x6a36cc8310035 0x207400d46db906a)) (q (w 0x1bde425801a8deb 0x6a380c8470035 0x1e3400d470d9072 0x1cb641e801a8e47) (w 0x6a39ac8090035 0x1eac00d47378ede 0x6600c83c48037 0xf1239cc7cd0789))) (q (q (w 0x541e2400f801e 0xf163f18738802b 0x1b4a35dc7e30d75 0x1f8436a46d3831e) (w 0xd163e583448dab 0x1b6236bc7bf0dad 0x1f5436d46d98fa2 0x1bd63e386f48db7)) (q (w 0x1c0237bc7eb0ded 0x1f6438647018fce 0x1c8e3c187228e1b 0x1cd2396c7dd0e59) (w 0x1d9439b47358f86 0x6e3d0801a8e6f 0x1eea312c5430c49 0x1a5a39cc2dd05be)))) (q (q (q (w 0xa840d082930522 0xd941d7473b854e 0x1d0635182b68e7f 0x6b415747478eba) (w 0x3ac07886d68ea7 0x1dbe1b9880a8ecb 0x286a3c6c577102d 0x22e444447ab85be)) (q (w 0x1f364d681dc8f93 0x2b23f9c1731429 0xaaa404c23d048e 0x110c4e4481d8062) (w 0x10541cf4831888a 0x20e653c8456906b 0x25e4150483d824a 0x1872420c9551212))) (q (q (w 0x70434b461d9496 0x9c410646978376 0x3fc30d427184f6 0x210e26a897684f7) (w 0x211e20484110761 0x164a425c0cf0249 0x7724bbc5510aa6 0xec24bcc1930322)) (q (w 0x1c7c2b249c98936 0x23e42784a1b8cf6 0x126c26a88431497 0x2eb614b82b69743) (w 0x3042294baf81fe 0x2ece26a84f09763 0x127c5d94bb58936 0x2ede0df852a9767))))) (q (q (q (q (w 0x2ee607680f50689 0xd721d4c37f0751 0x30c3104bbb898e 0x5400c86f4977b) (w 0x16d415a4bbf801e 0x2f0e0de82b89783 0x9ea5e2c5770a4d 0x1b4091427b8206)) (q (w 0x2f2625484f6978f 0x15442ab85d910f9 0xbbe35382ee9797 0x175a353c11508a1) (w 0x17342ed4bcd8aae 0x8b411785f6979f 0xd2c1a3844e97a3 0x8ac5e08bd097a7))) (q (q (w 0xc3c15a4bc1845a 0x16e42954bd5852a 0x2f362a88bcc97af 0x2f660c9819103bd) (w 0x2f3a108c2110bbd 0x35c0924bdb85a6 0xbe43dd4bdd80c2 0x2f8620286d097bf)) (q (w 0x2f8e2ab85530be9 0xe725f2c5d10bf1 0xfa42fa4be780da 0xc821f4c4db09ea) (w 0xd41a74be9860e 0x2a7602c8a9c97d7 0x11425f6c02303bd 0x84205bc0c7016e)))) (q (q (q (w 0x3d437b42118426 0x2fc633981e097df 0x1fac59a4bf38c9e 0x6645f54b3585f2) (w 0x2efe4148bbe97d7 0x13325fac5d10bed 0x2fa25fbc46307be 0x95c3404be985a6)) (q (w 0x543864bf9849e 0x2fee4358019001e 0x2ff619289ad03c1 0xc825ffc0ed131d) (w 0x1ab41904c018d66 0x2a8c0924c038c9a 0x30165bf83249547 0x22644608a6f056d))) (q (q (w 0x301e56d81e094df 0x77a2fcc8c10bf1 0x60419f4c09837e 0xc44340433f850a) (w 0x30361de84cc9817 0x77a525ca4b110d 0x172450b4c0f950a 0x304e351871a9823)) (q (w 0x287c1904c15856a 0x136c26a867a943f 0x136c26a86d0982f 0x306e48484529833) (w 0x13c260ec75d0bf5 0x194408d491b9236 0x7845428122983f 0x2c641248a50950b)))))) (q (q (q (q (q (w 0x92e0c08b230496 0x832610c4b109e1 0xaaa13ec27d04e6 0x3d400d4c238332) (w 0x2154125877081eb 0x92c3b94c258fa2 0x1dea613c7d510c2 0xada614c87b0496)) (q (w 0x3d2615c6a91132 0xc2c53740f581da 0xeb44a8843e94df 0x29bc354832492a3) (w 0x97c5cd4a6f8616 0x30b60df8af29737 0x118a617c8990575 0x6fc5fe4c3181da))) (q (q (w 0x26e633889b89867 0x13c4485c90b08a1 0x207640e82ac986b 0x17d261bc0d30c4d) (w 0x17d261cc4f111f2 0x2f4c4194c3b8b92 0xd6435c871e987b 0x70c15a471f8ac6)) (q (w 0x71415c4c3f8612 0x19f4310827b1883 0x1f437a4c438d02 0xe54417407d80e6) (w 0x2ba622c349068e 0x1762014c0b10052 0x105427640af85be 0x133c1db84ca988f)))) (q (q (q (w 0x133e1b08b728997 0x31262a3860d0b8d 0x2a2a625c47b1261 0x12d43d14a8b82da) (w 0x139420e850a989b 0x15dc2e488ca989f 0x56412380a298a3 0x28e1de84e302b6)) (q (w 0xe020adc6a50ea9 0x3bc09a43fd87fa 0x44436b4c538102 0x440474c55821e) (w 0x1d6c2fd4c5781f6 0x27cc3ad85f698b3 0x1b161b986c498b7 0x266a62ec2c70289))) (q (q (w 0x16cc236499b859a 0x13c447b846c98bf 0x17244ec875498c3 0x276625882eb110e) (w 0x295a631c07b0269 0x1ec36b4a578836 0x4bc09a810f0222 0x319e088813298cb)) (q (w 0x149a634c07102f6 0x17ea635c57906e2 0x3a436b4c6d8aee 0x166452a84f698df) (w 0x31ce3018a3498e3 0x31d609780490269 0x220a63bc5b318c1 0x1c0c2764b3f967e))))) (q (q (q (q (w 0x15dc4f98c5898f3 0x16aa63dc88318b3 0x164a2d5c55d0806 0x27b42784c7d849a) (w 0xdbc1f6867e93db 0xfb646088950af6 0x14aa33fc9050a4d 0x24f42c84c7f920a)) (q (w 0x6c617b81b09903 0x1b12641c4751599 0x25d458b4c8580d2 0x1b041ce4b17912a) (w 0x322621885ae990f 0x2e1a645c9bf164d 0x8441934c8d8882 0x10c4285421185c6))) (q (q (w 0x122c2468450991f 0x64c0ca82b4891b 0x324e083846e9923 0xe5c64ac0690ed9) (w 0xd1c1a48403086e 0x325664a8122992f 0xa8264cc0d30f51 0x183c2844c9b851e)) (q (w 0x117c0198460993b 0x20e641c811e993f 0x1db2650c18b1939 0x15403481f504fe) (w 0x32962548bd29947 0x1ea2653c0d1023d 0xda41a24ca982ce 0x32b62a181f29957)))) (q (q (q (w 0x32be64e830b1035 0x2a2264ccc991511 0x11ec64f4cb181a6 0x34c25584569967) (w 0x32de05e8344996b 0x124c23d8cb308c2 0x136418588b89967 0x32d665a87a89973)) (q (w 0x2edc3f84cbb9066 0xe5420a88450a92 0xd341a383490a62 0x32da65ecb5d14ce) (w 0x124c23f8461193e 0x33060bf8508997f 0x1d0c18f8a2f0bed 0x1a9439986ab0eaa))) (q (q (w 0xd341a5828f05be 0x280a517c30b0b92 0x1ea425a82e515f6 0x324a57dc3470696) (w 0x3302661c34b0692 0x330c3c58cc5890a 0xd24555883b0c02 0x33163008cc4998f)) (q (w 0x22aa545c4d91515 0x33143c5816501a6 0x194c3818a8b1076 0x1ea466386f3112a) (w 0x2bec4248493092a 0x1fc45dc875295f7 0xaec14781bf100e 0x324c37986a3056e))))))) (q (q (q (q (q (q (w 0x20cc65f878b020e 0xd2c1a4830b15f6 0x1db41258806998f 0x136408f88b501a2) (w 0x11dc2e0883b1952 0x50c3d48345193e 0x41c64986f30ca6 0x32cc65f882f0f16)) (q (w 0xd2c41f87cb0692 0x22d6663881b0926 0x32a62f682f9100d 0xd1c1a580d308a5) (w 0x330c37589090f52 0x2f4e25a8bd29967 0x328265fc60307e1 0x2b5c3d44ca1890a))) (q (q (w 0x32944248cbf100e 0x20ec4f186eb1212 0x20cc659878b1942 0x20dc663881b116a) (w 0x124c24a834b0692 0x32ce4ac82a0916b 0xd1265bc0f1196d 0x37c3d44cc781de)) (q (w 0x332e5e987a89993 0x242465a4ccd9092 0x333e0b687a8996b 0x2692668c431105d) (w 0x5842e4830b0e66 0xa3c1a6834b0a0e 0x1ccc5024cd385be 0xd341a5828f05be)))) (q (q (q (w 0xd2c1a4846e940b 0x64007834499ab 0xf6466cc42319af 0x1541cd4cdb907e) (w 0x142c1fd815e99bb 0x337e06f82a087f7 0x4ba670c2230369 0x33242294ce382fa)) (q (w 0x33961a3834b1993 0x339e1a68349176d 0x331a66cc42d19b1 0x325c6684cc7817a) (w 0x1d063a086f2992f 0x41c4f184d91171 0xc2c41b834b0692 0x11dc2618c9e99a3))) (q (q (w 0x32ac2314ce9868a 0x33443c580f108fe 0x32ae1a28ce91076 0xc822f7c56f0bdd) (w 0x37c16e84550dbe 0x201a36fc3470696 0xc2c36fc6df103a 0x514255816d058e)) (q (w 0x2aaa668c81b0f52 0x20dc675c6dd112a 0xd1c1a58349089e 0x13d42c685fa99db) (w 0x1acc381875b064a 0x1364379889513e6 0x14ec422458d9556 0x20cc668834499df))))) (q (q (q (q (w 0x334645a881b1956 0x41c0b280d31071 0xd1c24288370f16 0x1db40b486de9073) (w 0x1394185850b084a 0x20da36fc4991072 0x5fc3c580d31512 0x131400786df02c2)) (q (w 0x180462e87a90bda 0x32ac4198cd11076 0xd1445a883f0692 0x109428546df9036) (w 0x334666188369957 0x112c26481850679 0x171a678c3e30c06 0x2a1c41b4cf38a86))) (q (q (w 0xd240b38a8781a2 0x5f419e4cf58696 0x20ec67a878b19ef 0x201c678883319d2) (w 0xb2440e85ed0bd6 0x180c3d48145058e 0x1b7e45a83450dbe 0x2076242818b025d)) (q (w 0xcf41a1823d12e5 0x5f44b9c83f0f96 0x58454387a899d3 0xd241568973100e) (w 0x25ce674878b0696 0xd2c1a481670d6d 0x17ac0a089728d6f 0x2aa24b9c0bd0c06)))) (q (q (q (w 0x131441d87a902da 0x17bc1a583490932 0x26460bd89908bdf 0x2a1e1a583491551) (w 0x32aa674c499199e 0x5840b4876d09ca 0xa8432e81529957 0xa3c16e80df0cbb)) (q (w 0x20cc65582ad100e 0x20ec30084c30f52 0x2f409b849919d2 0x2114667858c9957) (w 0x18042ff88331076 0xd2465585ed08c2 0x201a2c6c30b017a 0x1a8c15b828f055a))) (q (q (w 0x20cc4ff88069957 0x41c3c5847f055a 0x1bcc37589091956 0x278c3d4883b0696) (w 0xc2c1a583491076 0x2f42f780190b1a 0x20e43d44cab907e 0x11dc2f688330932)) (q (w 0x642c68cab0c02 0x25cc40d88370bde 0x9ac047458d907e 0xd04095848704e2) (w 0x2e4c18a817d025e 0x20fc3e5860305f6 0x21409545ef858e 0x150c3f8483982f6)))))) (q (q (q (q (q (w 0x32ae2558a8692e7 0x11fc41d8833199e 0x2a1a667c7a9090a 0x32ac41984610932) (w 0x4bc0b0817f1076 0x1ea405f80bd199e 0x2c2f788371036 0x2fe2c680bf017a)) (q (w 0x17be1a48af90f51 0xb34359830b0641 0x1ea464986f302ca 0x2a1e41b834b0692) (w 0x1cf235bc1070d6d 0x21043754af988ee 0x20ec57c88331986 0x20dc06883470d6e))) (q (q (w 0x206c17c87a9100e 0xb3405f878b150e 0x22d436f80bd0b1a 0xbac068865c817b) (w 0xf7c23140bf851e 0xc9c40d458d88c2 0x1fc40fa8ca3049a 0x48c02a8cbd00da)) (q (w 0x1ade5fb84608cbb 0x6dc32e882f08f6 0x41c32986b30dde 0xd241a58c930de6) (w 0x2fc4038bb9106e 0x59c42484b1026e 0x2a3a32ec7a91076 0x2284083865d1582)))) (q (q (q (w 0xd241a58c930dd6 0x1ea441d84b1106e 0xb34156465d9092 0x201c5dc865d0dbf) (w 0x21242588137017e 0x2fe3d4883b02ce 0x32dc09bc47f0d6d 0x1fc205fc0bf0f16)) (q (w 0x22d405f465d99ce 0x14dc67340bf817a 0x2a1e61583208d6f 0x152432e4ac185be) (w 0x97c192465d8a62 0x20dc6758ca49773 0xd2441d80bf1066 0x336205fc0bd1092))) (q (q (w 0x17244934bf7907e 0x12645fb8cd29957 0x17245178a05108a 0x297416382fe940b) (w 0x28144038cc7055a 0x297630785c6940b 0x56c6554cb7890a 0x2cbc2934cc78b92)) (q (w 0xd242bb88ad199f 0x12145024cd3869a 0x2f442480bf062e 0x17246694a05916a) (w 0x5540994cd99092 0x14d441787f10116 0x14c42e384fb0a66 0xc2c05f848519b2))))) (q (q (q (q (w 0x171a0aac0bd140a 0x554422860b0cba 0x172449387570e2a 0x2f442480bf090a) (w 0xd020aaca0509a2 0x197612684fb8606 0x1c943ac85990bee 0x15dc293897516ba)) (q (w 0x142c2018cdb108a 0x12141a683491942 0x32dc298818b0c1e 0x2c9a502c8490b92) (w 0xd341a48577199e 0x14c46778ca18b92 0x206c50284d1196e 0x2f442488b502aa))) (q (q (w 0xa3c3524155817e 0x242458e87a8916b 0x20dc4198c930dd6 0x28161a5834908ee) (w 0x1fc4673806d0e21 0x20bc50285c70a92 0x182c1a38349174a 0x15dc33f8cd48e23)) (q (w 0xd341a48837020e 0x1e2c3888845140b 0x2f442480bf02aa 0x333e08384728e23) (w 0x32ac3ab89bd19a1 0xd246674cd99036 0xc2c4564ccf8696 0x182c40d884519b7)))) (q (q (q (w 0x20ca674c5c70c1e 0x172467484771996 0x1d6c37589090a62 0x21243888cd113e6) (w 0x2fc0aa878b017a 0x2fe2998844817b 0x334a0aac53519a5 0x159c28b47118616)) (q (w 0xd2c06c84529997 0x14cc3884ce9868e 0x2124422881b0b92 0x1c46300860b0c1e) (w 0x114c675c0c10ea5 0x1adc3f883470696 0x33a440386ef16ba 0x20cc66186eb1212))) (q (q (w 0x20bc242878b08ee 0x171a678c83b0902 0x2bec40d4b6b96d6 0x144416382f9028a) (w 0x1c445b588330e22 0x2bee41d8cf10022 0x51407b84951989 0x2400885ed058e)) (q (w 0x20ec2618afb0e22 0x525b5c83b15f2 0x143424a83f7085a 0x33143c54cf58a12) (w 0xd245078cc309a2 0x1bac4848cc8998b 0x20ec1a3834b198a 0x331657d88071066))))))))) (q (q (q (q (q (q (q (q (w 0x3f43c5817f02bd 0x139444a8b4b1986 0x1b7405082c901be 0x30f40a287a9002a) (w 0x331424c8493098a 0x2bec4038b6b1066 0x2bee41d8011107e 0x3f43f8807511b9)) (q (w 0x330c66a86b70f16 0x30f436e889512ea 0x2dae678883b0896 0x33160bf811102bd) (w 0x3252664c0690245 0xe5264ac1610306 0x100c21180bf817e 0x194c5338c950a16))) (q (q (w 0xd2464986f30dde 0x41c27283470696 0x2841648cc50f16 0x130400a814509ca) (w 0x12642498b6b1066 0x1c446788011107e 0x100c05f44939076 0x299c64a850d19ea)) (q (w 0x324c37986ef0ca6 0xd2c41f8349020e 0x14cc65040bf868e 0x142467a84d1108a) (w 0x20fc05f878b02fe 0x1c4457d88490926 0x2fe41b8cf11076 0x5543f880790c49)))) (q (q (q (w 0x1724517830b100e 0x183c42488451036 0x1e641f86010c16 0x1c6c249c6a31345) (w 0x55429785b515f7 0x6fc1a683490aee 0x1e45894b6b8616 0x20ec67880bf105e)) (q (w 0x253a03cc0bd106e 0x32d437540bf837e 0x11ec3c588331926 0xd2c1a48b13090e) (w 0x325603c8837068e 0x1adc38c89f313c5 0x278a650c34b0692 0x16b265ac34b0692))) (q (q (w 0x15d43b688450506 0x149c2018417082a 0xd341a38349072a 0x14bc0db81f4998b) (w 0xa0c03985ad0aea 0xd2420184170eda 0x33142998845069a 0x1bbc5338b5d197a)) (q (w 0x5d44b24073996a 0xa0c140876d1036 0x206a4b2c533108a 0xb1c16489fb0676) (w 0x6b40d4820d100e 0x7d40fb81b7038e 0x1544b2883f0f96 0x1c0c6628073072e))))) (q (q (q (q (w 0x1a8c5338b5d197a 0x32d437986ef112a 0x32544178ca10fe2 0x20dc05e83470692) (w 0x1364655407380f2 0x26fc306881b017b 0xd242ff884913c6 0x180c40d42c78696)) (q (w 0x17ec2e4830b1092 0x26fc26c8577164e 0xb1c42289e312cb 0xa8264ac34b0692) (w 0x32540394ca18182 0x28c2039c83700f2 0xbac150407982e2 0x32d620184ec992b))) (q (q (w 0x263a1edc3db0be1 0x59419045f18182 0x3356088812a998b 0x25ea678c28f1929) (w 0x545fb4495892a 0x2fde0bf850c92f7 0xd0266bc01519ad 0x25ea67ac1ef0486)) (q (w 0x335a4bdc423107e 0x12f424b4cd7907e 0x33ee659845299f3 0x139467ec4e319ad) (w 0x34061b083a699ff 0x141a681c3d708bd 0x1dc1c04d0582fe 0x341e2a083af074e)))) (q (q (q (w 0x34161d98d0507be 0x20bc388817f0a15 0x23cc5e94d059a0a 0x21243d4883708d6) (w 0xd2426084c51066 0x341668284d10696 0x1c44417835f1a0d 0x1c466828bf70766)) (q (w 0x21244228a2f1035 0x28be300860b0c1e 0x2fde24c84c11879 0x32660b083491931) (w 0x20cc08f80c10b19 0x2fdc28681611932 0x1bcc37586531212 0x1c443c58ccf020e))) (q (q (w 0x21225fbc4d1106e 0x2fdc300860f19b2 0x2fde388878b09a2 0x22b2513c2e3144d) (w 0x59419086a91182 0xc2c2e487a905ca 0x183c42488451036 0x1c443c586010c16)) (q (w 0x1b7444a8cd09933 0x20cc3d480d308aa 0x326428284990982 0xd2c388878b17ee) (w 0x25d46734455868e 0xada388c9730a62 0x32661478bf78616 0x1c442e34ccf820e)))))) (q (q (q (q (q (w 0x334667f850a8e23 0x2dae5b5881b030a 0x336613284190b31 0x6240c5876d1036) (w 0x20bc502878b19a2 0x15dc5b587f111de 0x14c4388872508aa 0x2ddc42247118b8e)) (q (w 0x89c2b947118e22 0x6b428b82ab140b 0x334c0aa85310fe2 0x55642485c9108a) (w 0x28bc40d88070616 0x1c44300860b0c1e 0x25d435b445588aa 0x14e403583990d82))) (q (q (w 0x1094422882f0eda 0xd2466b897b083a 0x2f4a1ccc403068e 0x20bc35b87131212) (w 0x13fc41987a91626 0x115403984970976 0x16521ccc4550732 0x98c2bb86b7127e)) (q (w 0x2114417876d0a72 0x335c4bd841d084a 0x1cc2f484970aba 0x301a039c6010806) (w 0x14e413186b700d6 0x1094422882f0eda 0x12f466b897b083a 0xe6442481bf00e6)))) (q (q (q (w 0xfdc67e407388aa 0x1ce22a80730733 0x125e38c8a2b1889 0xd241c185330a4e) (w 0x20ba2cac577069a 0x1154201859511de 0x2c0a388c0730fe2 0x15242e3476d8b92)) (q (w 0x1fc4388884512f7 0x554403407380e6 0x13fc2818a2f195e 0x115403986010c16) (w 0x2112039c4550732 0x109c41784030b2a 0x1ce22a8073085a 0x324c37589091999))) (q (q (w 0x1e2c41b83490696 0x1cc23b8833090a 0x9044e885ea82ab 0x159c29d85a50b5e) (w 0x180441f87cb192e 0xd242998bc48483 0x9044228399869a 0x2d74674880702aa)) (q (w 0x1bac377890914ce 0x20cc3c5882f1926 0x11dc2428481106e 0x1ce1a5834900e6) (w 0x105429884970d6d 0x1cc41d8541105e 0x25d41cc415592e6 0x1b042998c448483))))) (q (q (q (q (w 0x20ec41784150482 0x33a4654439980e6 0x30f442488330932 0xc2c2e4847b1036) (w 0x1d6c2fd85f511de 0x330c37589f31212 0x15dc039883b09b2 0x2b7c3c544558732)) (q (w 0x5541cc8455092f 0x2d7429a8ce68733 0x2b7c3c58cc30dde 0x5561cc87f102aa) (w 0x14e462282410d81 0x1fc40aa882f082a 0x556039883b0732 0x20da120c2610b31))) (q (q (w 0x2594235415582aa 0x20ec26c834b0692 0x330a0aac15500e6 0x20cc3c58ca511e6) (w 0x11563518c1c8733 0x20da27fc8fb0bf5 0x1364663415582aa 0x1cc41d834d0696)) (q (w 0xe621a6c837051e 0x1cc41d848708f6 0x133c3c54399906e 0x20cc3ab89bd1986) (w 0xe6426c89f91956 0x20ec1a4834d100e 0x24c21a6c83700e6 0x55442284cf8bfe)))) (q (q (q (w 0x1e2c2f788328b2b 0x21242ca848708f6 0x171a1a6c837069a 0x206c30685470732) (w 0xe660aa8845069a 0x21242ca847b1975 0x330c37589090732 0x20dc039883b068e)) (q (w 0xd3440d860d092e 0xd360aa88450a8e 0x20da1ccc15519dd 0x2114039883b058e) (w 0xe661cc85c702aa 0x2124457849919d9 0x278c3758909194a 0x11fc41b8833058e))) (q (q (w 0x20ec1a583490732 0xe660aa884500e6 0x112c24bc4890b8d 0x146c22e82ae8b2b) (w 0x171c388c1ad0bdf 0xd040b0889091e7 0x32e440d82811946 0xd2c54881b709b2)) (q (w 0xa3c15b83030692 0x23cc40386f30d46 0x1bbc65e85951066 0x55442282c71986) (w 0x1cc41d834d105e 0x1ce1cc878b020e 0x2d7403986b70fe1 0xe643c58cc30dde))))))) (q (q (q (q (q (q (w 0x482039c34d105e 0x1cc41b415594f2 0xb1e1668b6c80e7 0x4b21a6c16d0641) (w 0x5b4509412d80ee 0x165621883ae8733 0xeba35bc0eb131d 0x3cc157478b8116)) (q (w 0x23ce0bf812e9067 0x24c60d680e9055d 0xb2a4b2c08b0265 0x117428d41418282) (w 0x117616f83208597 0xae24b9c0d91155 0x6436d4a2f917a 0x2a464308015001e))) (q (q (w 0x2c0e07480ef0db5 0x269c4cf84e91389 0x24d2274c30b0b92 0x122c1d8493584d6) (w 0xc444a54b6b87a6 0x17244534bc5861e 0xd40da4bd38952 0x30762ff88ae980f)) (q (w 0x30f60b881071991 0x31160fb823b03e5 0x325e25485c91871 0x188a635c53318d5) (w 0x1d12651c0cd01c2 0x6439147458952 0x32963cc800f002a 0x52164c2c90289)))) (q (q (q (w 0xada654c41d084e 0x225444c8107117a 0x8c3118b6a995f 0xa7c2ed82a10bb2) (w 0x56616481589977 0xb262e482eb1315 0xd724c5c2e90bb5 0x2f0c0d1435d8982)) (q (w 0x19f431086690216 0x85c2ef46698d02 0x22844aa82e9053e 0x268c34c8978997b) (w 0xc2c26c897e9987 0x14ac56d8978998f 0x14ec3f2837304c2 0x33360cb81930a62))) (q (q (w 0x33460c98373129d 0x1f4c4f984411925 0x121423b86a10f02 0x33443ed89a306e6) (w 0x2222668c1950326 0x37c3cf4cd393e6 0x12a43998c7899af 0x1f4c20a844109b2)) (q (w 0x121c23f87cf0fae 0x339e2e48197032a 0x110426c8cd30b79 0x76a2dec197032a) (w 0x1d8c3de867304c6 0xae403d807f0d3e 0x44409a86d300aa 0x6540c9817d021e))))) (q (q (q (q (w 0x339c67180fd0322 0x18343ed87e90fca 0x1f5a669c60f0c06 0xc2c4e28ce789b2) (w 0x1f140ca819319d3 0x124c3874ced8b92 0x33be3e281950326 0x14e45ec8a2d073d)) (q (w 0x1d8c02a88390f7a 0x11340b081750256 0x136467784ed09ea 0x1f3c3eb87d3082a) (w 0x1f943e2848708fe 0x334c67687e90bfe 0x98466148398182 0x6540c984929987))) (q (q (w 0x105404387ce8927 0x1c3c51884f50ec6 0x4c409781610926 0x2143de449389b2) (w 0x33be13282610ec6 0x1f5c3e280c10925 0x1fa42ff87e51072 0x124e0608cd319da)) (q (w 0x23ca41cc5430f79 0x30424987db090a 0x1ef433981da8927 0x1b4c15c807f0d3e) (w 0x6440ca8193021e 0x126024805501fa 0x1fa43ed85c919d1 0x33bc3f285ff0c16)))) (q (q (q (w 0x1f140ca81930092 0x331c3e2404999a6 0x1d7435089f319a6 0x6540c982b90d46) (w 0x334e0bf81348da7 0x1b4c3ed8ce9890a 0x124c02480fd0fae 0x126459840498182)) (q (w 0x12c41728a168927 0x300e601811e8da7 0x14aa676c5410f9d 0x33be0cb819306e6) (w 0x11fc5b94cfd92ea 0x34162bb852899ff 0x144e419851316e5 0x11b2683c26312f1))) (q (q (w 0x19c09249239246 0x342e5ae85289a13 0x15dc3e785470fc9 0x65c0c9852919de) (w 0x268c3e24d0d8a62 0x1c6c351851105f2 0x64c30085c71a1a 0x2372687c7d7032a)) (q (w 0x12146874d1181fa 0xae408387d69a1f 0x34560d689b09a27 0x1104181837315d5) (w 0x41c3e9833d0f9e 0x1f5c23b84fd0902 0x64c17c85c707e2 0x18046878781032a)))))) (q (q (q (q (q (w 0x120466887ce95d7 0x1f14668c5c70fae 0x18042988aeb95d6 0x346666587e49a2f) (w 0x1504575c60115d5 0x347608382b89a37 0x77c33688991a25 0x64c68d87cf00da)) (q (w 0x343c3c08191032a 0x2bae57588391a2e 0x6b42e385ef0911 0x2bac1c181130a86) (w 0x343e511846c8bdf 0x345e2208d1389b2 0x11ec3eb87d3020e 0x64c2f787cf11de))) (q (q (w 0x17be57587db032a 0x222268dc2f91289 0x6b468c4a239446 0x1bbc5ae8cef0a66) (w 0x1f3c26c8373141e 0x171c23f84870fa6 0x17bc3c087d70a86 0x1e022f7caeb0fb6)) (q (w 0x11c43e9810708fe 0x33bc38c89f31556 0x346626c853706e6 0x1e043e981071445) (w 0x34643e7848708f6 0x64c2e387d709b2 0x17bc3de8a23832a 0x33b268ccaeb0fb6)))) (q (q (q (w 0x1a7c33981df00da 0x6540c981070572 0x14c42f787bd0322 0x5f41a14d1f9a32) (w 0x348e12682f91a43 0x151c692ccef0f9d 0x348c3e282610fca 0x1a7c3398b5d12f2)) (q (w 0x346429885ef0f7a 0x268a2f7cd1f0f02 0x33da68cc1950326 0xc0c68c87c505f2) (w 0x347c3c085ef1922 0xbe45b645ef8fae 0x15dc67385fa9a3f 0x17fc3f28aeb0fb6))) (q (q (w 0x268c351875d0bde 0x2bae18581950326 0x1f122f7c6030bdd 0x1f3a2f7c5ef15d6) (w 0x1f92575c7d31a2a 0x180c2ff87c51986 0x14a2661c1950326 0x274c2cc4ad595aa)) (q (w 0x339e34e85f693a7 0xf841b54d158616 0x349e0608a369a47 0x41c3e98c8d0f9d) (w 0x171c3c084770902 0x34a63078193196e 0x19dc683824b0ec5 0x1ef43e78cef0e36))))) (q (q (q (q (w 0x1f7c0c785430a82 0x1f5c69485310c1e 0x1a943758c92831f 0x11dc3e985c90882) (w 0x65465b85c70f02 0x183c2f787e9032e 0x1f945d287cf06e6 0xd023efc7d7031e)) (q (w 0x1b412687810316 0x32445ec89790606 0x1ef438d86a30cee 0x1f7c298854919de) (w 0x63c3f28ba50f9e 0x1f120c7c7d70c1e 0x1f923efc18f1a32 0x17dc668860b0aee))) (q (q (w 0x1d7468685c90616 0x1f7c34f86a316ba 0x17bc3f4818f0f8a 0x1104352418f8fae) (w 0x4ca3efc197032a 0xc0c07e83410b8a 0x6540c98c910572 0x1a7c5ae8cee97b3)) (q (w 0x242445f4cd18a62 0x1f4c4bc84a90cde 0x2f6423f80c1049a 0x17bc3f488df0256) (w 0x3f4298818f0fb6 0xae4083878102fa 0x2f663eb81950326 0x1540ef8cfd0cd9)))) (q (q (q (w 0x6440c98cd117b2 0x15043e785310fae 0x2f6466687c497b3 0x20e43eb85410f9e) (w 0x172426c8b269073 0x2806500844e97b3 0x33460ca81931a39 0x65e0cb81931a09)) (q (w 0x17d267ec7570e2a 0x2f62682c5c909b2 0x1f5c0c787db19fa 0x1ef267ec5ef0fd2) (w 0x14d429987df15d6 0x1fa42e48bd90eaa 0x63c3ed87d70bde 0x27f2575ccfd1072))) (q (q (w 0x6540c985c909b2 0x1fa40c787db0fae 0x41c2de49fd8bde 0x121c3e987810b92) (w 0x1f1430685c71896 0x1f5c2f787e913fa 0x1f9441c818f0fb6 0x1c4424445bd95d6)) (q (w 0x1ef42e385bd0226 0x2bac3f2860d1446 0x1c4641c818f0fb6 0x1f4c3ef86eb141d) (w 0xdcc388878108fe 0x18342e385c909b2 0x1f9441c85ef0fd2 0x1f6c2de87cf15d6)))))))) (q (q (q (q (q (q (q (w 0x1f120c7c7d7031e 0x13da0c7c18f13fa 0x12a445f45bd8962 0x146c1f089ce8bdf) (w 0xbc44a247118a2e 0x20e60b181248fbf 0x64414f82eb0f3d 0x6540c787c112aa)) (q (w 0x1f6c5ec87e493fb 0x1a6c6684a238c1a 0x27ec3e24aeb93fa 0x27f4389819699fb) (w 0x171c3068cfc9a33 0x11fc68c87e51a1a 0x1a6c0c787c10326 0x33f63e989fd0e26))) (q (q (w 0x18343ed8a210f89 0x1f040c98c4b174a 0x27f43898d25031e 0x288667e87810fa6) (w 0x1c4c51081970fc9 0x32dc511419793fa 0x11fc2e389fb0f8a 0x65c2988aeb0f02)) (q (w 0x1f4c4fe869b0eaa 0x65e0c787c10326 0x1f040ca862d0f3d 0xa8a0cbc197031e) (w 0x9fc0fa49fd99ae 0x288e2a18cb69443 0x3342575c4850b8d 0x1f040c88939120e)))) (q (q (q (w 0x12042e34cd7831e 0x343630288ae99fb 0x27f237fc4830dfd 0x654677871b0c5e) (w 0x14c40c787c10322 0x2b5c3cf49fd99da 0x121c3ed87cf06e6 0x1f044fe85c7090a)) (q (w 0x27f666b8781031e 0x1e02666cccd0f9d 0x65454c82a30092 0x1260c787c10322) (w 0x2a66346889913f5 0x63c3e081930092 0x1fa44fe86030f8a 0x32dc3c04049832e))) (q (q (w 0x22644fd8cd10f8a 0xb3406082a70d1a 0x11dc26185ed08c2 0x1f040c881930c02) (w 0x1fa402487d3031e 0xdcc51249fd832e 0x11fc3e7878109b2 0x1f040c985c708f6)) (q (w 0x1f6c02487d3031e 0x65c3f4860313fa 0xa7c16e879e8093 0x64c4d1869b12aa) (w 0x63c3e08191032a 0x150c024c0490f8a 0x1242a08ccc831f 0x1d8c0c383408323))))) (q (q (q (q (w 0x341c3c08303049a 0x19dc6688c9112f2 0x1f14677871b0d46 0x15040c887e50f9e) (w 0x63c3de8cc30a76 0x65c3f480490a62 0x63e1fb850c8093 0xfa41f285b313c5)) (q (w 0x32244ca850c8323 0x12602487d68327 0x6562e4874f0bb5 0x4d20cbc4a90c39) (w 0xfe42c1476380fe 0x77a3c0c5a70b5e 0xd41b5479f80aa 0x1ef62618c82806b))) (q (q (w 0x2c0a1edc4c507b5 0x11f435b47c181e6 0x1f161ec8d028d6f 0x22ba3e7c55116d5) (w 0x18042e347d3897e 0x1f6e2a88a1a8faf 0x33d23f2c7e71851 0xecc60647e984d6)) (q (w 0xfb626f83ec92f3 0x31ea3ebc4770fad 0x101c1f6499589b2 0x328c4e4844e87db) (w 0x102c202805d1062 0x12407083950736 0x126c25383b09393 0x1240678bbc93fb)))) (q (q (q (w 0x2ccc4e3878e819f 0x8641608b3c938f 0x1d6c2eb88870bea 0x1bac4f988a10d0a) (w 0x1cc08480b51112 0x302a05ac0490882 0x175c44382190582 0x27cc450875b179a)) (q (w 0x220c50dc0490dd6 0x124039810b0c42 0x123c0a481389607 0x1c742b1857b0cf6) (w 0x86416083110c3e 0x2f342eb88870bea 0x286c450875b0cb6 0x222437589f3137a))) (q (q (w 0x110403980b51606 0x2d6024835506ae 0x114209cc8951105 0x1d0c36e85db016a) (w 0x1b7205ac4410272 0x2d4227865b8272 0x1640ef40b58882 0x12430a41c18382)) (q (w 0x286e0838b308c2b 0x209426c8aa10f12 0x238c41184870902 0x11fc2894aa18706) (w 0x209426c862a8a27 0x14ec41181070fae 0x226444a8a2e9607 0x19242f8811e9667)))))) (q (q (q (q (q (w 0x207c47181bf1666 0x299422587ef1606 0x41c3eb882509b2 0x17c629d87891046) (w 0x251c03e80ed0ea5 0x194c61e876b0506 0x207c1b984710de6 0x136408385f11896)) (q (w 0x14ec3eb88251046 0x27aa03ec7890bfe 0x324a2f8c53b0ace 0x1f5e1b981211162) (w 0x14324a3c10700da 0x1dac41284990866 0x5840b18a6508a2 0x1bac3298909023e))) (q (q (w 0x11043d380d30de6 0x58441e4b03820e 0x142c24c805506a6 0x10c428283ad074e) (w 0xdb426884d9104a 0x2a845818c931112 0x1e9c0698947103e 0x41c22085f10fde)) (q (w 0x1f441085ff0a76 0xd203ec8230f12 0x307428a851707be 0x11fc24385f18ace) (w 0x17fc29d807d0b8e 0x47c458888880fb 0x2a862a181ee9163 0x14a2581c1071695)))) (q (q (q (w 0x8bc1168a4d949a 0x2ef61b9852696d7 0x302e21884750a09 0x3036008800901f5) (w 0x113a614c37308dd 0x188c30a83b10942 0xa5c15c4c3d8092 0x28fc2274c898212)) (q (w 0x28fe45089090966 0x12430b864301c5 0x69610781a481c7 0x1d4a631c0ef18c5) (w 0x43c3964c9181e6 0x9c43b84cc38222 0x333620a841b10aa 0x334620d841710ad))) (q (q (w 0x13a614782df09d1 0x5400780190e6d 0x63c2844cd78ef2 0x13b447b8888831f) (w 0x42c07148f78952 0x2c9a676c1070212 0x30ac18f4cef91f6 0x432615c30b051e)) (q (w 0x43615b82b5007e 0x17d2595cb2b0bf5 0x252a67ac5cf09ba 0x340e02484dd09be) (w 0x341e27a83cb09e1 0x2cf25a2c0491689 0x12439d4b3d8092 0x1a5e02486968e77))))) (q (q (q (q (w 0x1a30bc0490c2d 0x12430c40078092 0x20c602488308c33 0x186a311c0490c45) (w 0x124310461b8092 0x1a0602486808c43 0x19f2341c0490d05 0x12430f467d8092)) (q (w 0x18ce02486328c3f 0x252a0fcc04903f1 0x1245fc494b8092 0x9ee024827a97f3) (w 0x2f12621c0491885 0x12465d4bc58092 0x328e0248ca29977 0x252a024c0490cd1))) (q (q (w 0x11fc3c94669880a 0x21942ff88629a33 0x349631086809a3b 0x7da694cd1910b5) (w 0x1df2695c54d0116 0xec2696c859082e 0x34c62298d2f9946 0x1d72699c5830b51)) (q (w 0x185c31a4c019802 0x68c310866a8c6b 0x34d620a85988cd7 0x34de269849b1869) (w 0x22c269cc4d90bf5 0x34f60698d3b820e 0x6400780150e59 0x188c1d84d3f90e6)))) (q (q (q (w 0xc9c1828bf89a83 0xdbc1ca4d438642 0x5b46104d45880a 0x351e2dc85289843) (w 0x1a8c6a4c9750572 0xc4467389e89a97 0x1eba6a6c1c30b02 0x354606c8d4f81a2)) (q (w 0x354e58485b50c59 0xa7c15080230cd5 0x135c26986d08cd7 0x337e16e8cde9aab) (w 0x11926abc3551a81 0x19c43ab446588fa 0x6fc2fb81dd1ab3 0x356e2e485770a6a))) (q (q (w 0x35761478107056d 0x17aa6afc0510d75 0xd428b4d618ab2 0xd62ac83b90a2a) (w 0x2de26b1c0f30559 0x136405a4b7981de 0x1bb455540b58b92 0x215469f837309b2)) (q (w 0x11fc243848510c2 0xc0c1e183bf0772 0xcbc1948d6110fe 0x14ec14546ed90d6) (w 0xaac35d81e918d2 0x8042e382ad01d2 0xcbc1948b79040e 0x1b1443541e98dda))))))) (q (q (q (q (q (q (w 0x4cc05d813496f3 0x359634c81e08177 0x7b43ff81bf13d2 0x359e298824d00aa) (w 0x4cc05d81110d75 0x205419683031ace 0x35a619785c703d2 0x1edc6b08c9510fd)) (q (w 0x25546b381350182 0x3f414782b70d36 0xc0c6b485c716d2 0x2054194832f065a) (w 0x6fc4f441e983d2 0x21ac2208994865b 0x121443088551a7e 0xefc1dc847f090e))) (q (q (w 0x35a61818d678786 0xee42ad82850dc1 0x7a26b5c559077e 0x172445641e98dda) (w 0x15641b085148ddb 0x35726b7c8551adb 0x21ac2e4857719ce 0x21ec28b81ad102a)) (q (w 0xc0c2ac82810a86 0xefc1e181e9194a 0xca46b0887f0772 0x150428b4329865e) (w 0x774588819d10aa 0x41c5fd4ce78ab2 0x339c33688990576 0xf0c1df83b9037e)))) (q (q (q (w 0xd2673c5350606 0xe8c21d8d7188ee 0x14ec2d285c70a2a 0x1ffc673887b050a) (w 0xcbc0f48ca50652 0xefc1dc855b049a 0x35aa0f4c5590786 0x16942e383a31ae2)) (q (w 0x156c306853b0a2a 0x16fc28b43298ab2 0x14d42ac81dd033a 0x1ffa21dc7ff10f6) (w 0xca4126843b037e 0x15dc6828bfa8877 0x180c307887f1a7e 0xee421d866d1182))) (q (q (w 0xca443d83c3077e 0x339e2a08d6c8877 0x58445086e50679 0x13646828c970eaa) (w 0x21ac372c4a90b92 0x35b437288609ad7 0x13645968ccd0a82 0x7a410587e3049a)) (q (w 0x1f8e2b0894a8dcb 0xefc1dc86e517f5 0x10ec3ff85350786 0x1b96194887b0aee) (w 0x2d12666c54119f9 0x333442a8cfd86e6 0x934372887310d6 0x10ec3ff883f0a9e))))) (q (q (q (q (w 0x2ef2372c32910f6 0x25d41508d718b72 0x1b9c36e8d738c5e 0x215422080df08a2) (w 0xb342618ccd10c2 0x15642f484991ac2 0x10544d7872e9aeb 0x339c42a4d779a6a)) (q (w 0x34fc26484d91aee 0x12641e183bf0772 0x17a42bb85351aea 0x20545fd87b70ab2) (w 0x1b9443f8d6105f2 0xf0c1df83b9049a 0x10ec194887b0ffe 0x10ee3018d608653))) (q (q (w 0x81c43f8b351ac1 0x2cd623d88548dcb 0x35da673c4c310c1 0x23bc69f885509b2) (w 0xefc1dc847f0986 0x15642f484990786 0x2d3c42a4d7790d6 0x12140f6854d0266)) (q (w 0x218426480df196e 0x126419883c30772 0x1b9440a85590bd2 0x180c435843b0f6e) (w 0x9346bb832910fe 0x180c140887b0aee 0x2152198c32910fe 0x14c429985c7090e)))) (q (q (q (w 0xca4140887b0662 0x1322198c87f0c06 0x171c42a84811ada 0xf0c1dc85310a66) (w 0x120423d84c88877 0x2de2264c3c30772 0x33cc264885500d2 0x180c2f48331194a)) (q (w 0x335c2ac824d10fe 0xee41e183bf04fe 0xcc6194828110f6 0xd4c43583730729) (w 0x270c2ac85430a2a 0x14cc20c85990e52 0x35ac4304b4f8aee 0x2154240847b1a7e))) (q (q (w 0xefc1dc8cf3169e 0x7a412685770786 0xf0c1df827f19ae 0xa0443d83310772) (w 0xcc46241e98652 0x2cb409983af09b2 0x15340458ae5090e 0x34fc21f88550836)) (q (w 0xefc66b860f169e 0x21ec2bb83b90786 0x4cc6af8950969f 0x2b9424380330176) (w 0x215428a860f0116 0x9345a785310a66 0x21ec13f8559077e 0xcdc19883290502)))))) (q (q (q (q (q (w 0x5c461c495183d2 0x21ac69f84a909b2 0x21546b6860f10c2 0xefc1dc85310a66) (w 0x2d3e2e485770786 0x106c59684d917f5 0xefc1dc860f1a7e 0x21ec5a785770786)) (q (w 0xcc40f48951194a 0xca413f828119ae 0xf0c1df83b9049a 0xca60838b3283d3) (w 0x782198c10708e1 0x16ec649495180ce 0x15642f44b2d8572 0x145c6038514969f))) (q (q (w 0x335e22486a496f3 0x1eda673cce710e5 0x4242364d5f8592 0x3a4087812e9ad7) (w 0x13e0278b489adb 0x21cc30584370b49 0x2d2617287b6886f 0x35de227802519d9)) (q (w 0x5ec53781070f31 0x7a4414824d02c2 0x5cc0838a6e9af3 0x32e42384a6f89b2) (w 0x15644f54d7b89b2 0x230453b82b493d7 0x35fe23482ba9afb 0xd26c0c9eb1029)))) (q (q (q (w 0x34d201ac4770902 0x17fc3704d838aee 0x27e443d887f0506 0x21542208373132a) (w 0xee42ad848710d6 0x7a44148559077e 0x29bc43543b990e6 0xc2c1dc83bf8f32)) (q (w 0x7a44148873049a 0x220a1dcc03510c2 0x1b8644a88c1111a 0x11fc1df488d8d52) (w 0x93401a88730772 0xc7a1dcc1e91052 0x2d3c43f491f923e 0x30ac083886a9b0b))) (q (q (w 0x20a4126881514d6 0xbfa6c3c9eb03d2 0x3cc47682ad0bca 0x171c0f4820b0402) (w 0x32ac26f8cba8417 0xa3c41f854f0b92 0x21cc2bb8d389977 0x21fc2ff860110f6)) (q (w 0x23044aa88a11976 0x1aa435581090216 0x2054535831f1856 0x934435830b0416) (w 0x82e2e381e91052 0x4d405d80310d75 0x7cc26c8d7918d2 0xa34439808510d6))))) (q (q (q (q (w 0x81c10085ff0c02 0x361c3cc85c703d2 0x328c3e746bb8772 0x176450181c50afe) (w 0x27a42fb89270542 0x226446089551142 0xa3c18f86a90d56 0x1f3e16f85c90616)) (q (w 0x93441f86bb10fe 0x1e6410588611052 0x82e0f483b91b0e 0x360217fc2ff0555) (w 0x21c1d6420b8416 0xdb41b9879910aa 0x21cc435894f14de 0x9342e3860b0b46))) (q (q (w 0x1ffc0df81e91052 0x7a41008289050e 0x32d21dcc20b040e 0x17fc5a785a50932) (w 0x27e444a887f0e06 0x136422083731106 0x121c430886b10aa 0x20a42ac855b08fe)) (q (w 0x20a412683bf03d2 0x81c0f482010512 0x156c21b820b0772 0x82c14482870ab2) (w 0x82e10381e90402 0xa1e1be86230d7d 0xdf616982e31295 0x2cfa1dcca8b0f6d)))) (q (q (q (w 0x18d403743bf86e6 0xdec0858b4080df 0x12642548d84886f 0x1aee5a4887e8c6b) (w 0x25d435fcbd70569 0x14ec144494f8d46 0x7a410382010a86 0x58419241e98416)) (q (w 0x82e03681e28403 0xefa144c6a31afd 0x7921dfc89512ea 0x7240f4855903ce) (w 0x21aa0e4c1e9040e 0x26146ae41e589b2 0xd040b08aa883cf 0x35a431a844106e6))) (q (q (w 0x21cc430886b10aa 0x21ec65b847f090e 0x15642ad81c90b4e 0x59c67341e98b8e) (w 0x1924346811f1126 0xdcc2bb8107162e 0x34442a843b10d6 0x205416687b70992)) (w 0x21fc3728d610bd2 0x156c0e485a710f6 0x103c5c70ab2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(20,7674638256168252850309),(26,129208187363545),(34,128450951049373550557331463),(36,421967749017640905964050751747907429482500),(39,972869339471618183),(55,178283313818643190094904737796),(57,67),(60,12987016787982039588881),(62,1139543209762267200),(81,68010157747887788702957702),(87,14020088513050138124341),(90,4612122918174616887369),(91,12544200348019135275027),(92,126033542186047456325828627),(93,972865490711109768),(94,1720443783642538049),(95,436896997308899369),(103,14942159953224739758086),(113,163423802254450952530827460612),(122,959366236432547868),(134,93702007797182399720390674),(150,65289410570967669760229511),(155,9298167939327207874708),(156,1860038328989663305),(160,104466222637203),(170,1535741218305245192),(172,67103426629303556386209934),(173,1724945734069534770),(199,9445746396616225054880),(200,945892588104166460805685567520),(201,3568467720956407339791542307979041972538581052),(202,237502900961340),(203,4612122914324513988628),(209,1315075283132653572),(210,1315079681783144452),(216,12953493677),(218,810742502202318980),(224,10920940888539705581575),(228,1925297),(229,11678310534),(242,15771377759),(243,26296534932603932594405401),(244,1153050712793948313),(252,1806001728584532012),(256,1441240395807178800),(259,9445791439208024342553),(261,89464347903039054343864345),(264,114859759342597481028755488),(281,170427658133519),(284,128452426897000134244352014),(288,111225344864159681416273961),(293,9445786914167115235473),(312,8633945523490613641361),(317,1787965337627713540),(318,8892384591956164354210),(323,212949263467218831024366600196),(324,15975308257630592942118),(353,126035017979635242799349786),(355,140754468872253),(356,1711436584387518493),(357,1044954424857100437),(375,117268165960611931365933084),(382,1153060604975915181),(383,9298023806544798646436),(394,1053948428495978658),(404,1860038328989302809),(406,170428463489065),(408,1540282755446259737),(415,9445818439365111021713),(418,80273342496835),(422,11806353092076257116189),(423,887298196832829572),(424,896305396087570564),(428,1459208065542299652),(429,1459212463857246212),(430,1013428677710029001),(437,954875284611965060),(446,2535563670948496279326200072478766),(448,13826056326),(460,240180014953599021312559521812),(468,65289669037080275546341511),(472,15053020595190753755202),(474,923326993851793540),(476,12987566227136109518913),(477,932334193106534532),(479,15237479030928221741094),(480,986377388634980484),(482,119860593524899),(493,77380587521266241387331744),(500,14094897806459651350560),(502,1860048774350102601),(504,1153060607593291957),(505,128452427041132916653998094),(509,633893310382795283698187239574),(510,14966907014),(539,13209409045029043093511),(554,170981440864318),(558,11806479192865823432736),(562,8117526769666905809044),(582,1531276106215890964),(583,126941712488478997090025498),(585,8153884266779054882836),(586,9445746396066468855963),(587,9445777924012371411096),(613,138553499295956),(615,139104395919561),(628,563003284097769510),(637,1153027619291398207),(639,4058720597062372016160),(648,1153060607324815541),(649,128107400306841),(689,1639371844329504812),(690,1639378441399271468),(697,1135039063399170220),(705,16040706222),(710,118761551667348),(714,72846340934460285912645768),(725,9445818464103182475345),(734,12987070831176628568093),(750,12581242475300793319484),(759,12544348973408069525524),(760,1139543212446875848),(764,227057339187262),(778,22972247214609227875139588),(779,1751936540138848260),(780,1769950938648330244),(781,1787965337157812228),(782,4612100396326377136148),(783,1751958533056086060),(784,1823994134176776196),(785,1842008532686258180),(786,9482761489647815434376),(787,1878051627853299732),(788,1535780805086429254),(789,423386198627917846),(790,562996686222671901),(791,3547445),(792,227055459901478),(793,1769972931565568044),(797,3318031),(798,3514641),(799,3547409),(800,14352044320389790793794),(806,3449113),(808,3514649),(809,3547417),(810,3186971),(811,3219739),(813,1535779155818987593),(814,1153027618216861745),(815,3547421),(818,3318049),(820,17614238560735380151456110419145769004),(821,6247145584145743035067464222392326),(824,3449129),(825,3481897),(827,3547433),(828,14794766178158820032578),(829,14942340130748496445506),(830,1783483730447679532),(831,1544795152307732550),(832,1819512527466643500),(833,1842030525603495980),(834,126035018123768025208995866),(839,2531609),(840,3579082729299831734292),(843,262463237744544753136515039236),(844,2548009),(846,3137847),(849,3547447),(850,1878068121400131634),(851,102762089251004092925550615),(857,3547457),(858,3285317),(859,117111478493331),(860,3318085),(861,138554236215357),(863,13209264929839826583590),(866,4169356013961335676936),(867,1481734860644696132),(868,2941257),(870,1945622115810689074),(871,12950091770787864870978),(872,14610298737421724516418),(873,37783433305411992103944221),(874,80273342496875),(875,756685010740740136),(876,900800198816596040),(877,954843394345042004),(879,12147916861),(880,1860038328989589566),(884,2810153),(886,210015110438974),(888,31435281412782840516755478),(890,864771401797632064),(891,1134987379439861884),(895,8301940149613870915732),(896,1080944183911415920),(899,2892057),(901,29319845686888028388589600),(902,80273342496854),(904,9298240004614874497160),(906,3449191),(907,1616843949111681046),(911,33853944681730844303654916),(913,684627416702812184),(917,3481969),(918,1008886589873487968),(921,1860053722890649650),(922,810728206269186100),(923,657604719426961424),(924,138542827675701),(925,51177427936563469212387987541813526534),(926,1139534415280119956),(927,8560262142083443261573),(928,188570405322774),(930,15385147560759206117436),(931,210560637878294),(936,900799097895395409),(937,12148088980),(945,7969754636150751002757),(946,7859069664260307075112),(950,68725181423645),(951,900818887359651892),(960,9445818463007429492910),(965,70125667467947571225632921),(966,131953475838004),(975,10921089541962360733732),(981,98964435640381),(990,139103322153161),(992,815235655193903188),(994,118761551700173),(996,423386199433396246),(998,11843278096073809510436),(999,4612068860683960623152),(1001,1153060609002791125),(1003,26297162171422791086276616),(1005,37480722203628425615786028),(1007,106115422920873),(1009,20771479616327491572077834781940203566),(1010,9445813935764879048720),(1012,77379812613877415105822880),(1017,106389641527147772022104089),(1028,7047444454062500708488),(1038,1013416029299327124),(1048,262468981064678267941168398340),(1049,117110136406169),(1050,99136086640987943144554504),(1052,10330307299411780313096),(1054,27808430103891370167140360),(1056,15384967400829514850324),(1057,210013231210558),(1059,123314603042287727034376258),(1061,10330320812410021150725),(1089,1540282755446358089),(1090,1540284404713799759),(1091,210015110283326),(1092,1540282755446382614),(1093,114860497212369227316109380),(1094,1445707163271503934),(1095,1265563178176659478),(1096,28412966809682178847457288),(1097,1387155418501259289),(1098,3383639),(1099,12654934849062871531528),(1100,3383607),(1101,2287567419519688425480),(1102,2287634973514098982932),(1103,3136225744846726570006),(1104,3416445),(1105,3121505),(1106,37783433354953239219109968),(1107,37783433354953239219109920),(1108,51509734935509093607014656500949893124),(1109,1261055726567235604),(1110,210014909112382),(1111,140754468872412),(1112,28412966877236173258014740),(1113,1265563178176757782),(1114,1878068121400131637),(1115,170432557203478),(1116,188572552904726),(1117,1013432525396541492),(1118,1540282755446104086),(1119,1531274456680013844),(1120,3383679),(1121,3137917),(1122,84122774044758),(1123,972894630990479493),(1124,3121521),(1125,309521886228302930912586989648),(1126,11363464594523139842073),(1127,11363568183911840456729),(1128,1067452076055724084),(1129,1085497816552276052),(1130,1067469668241768532),(1131,141304223498304),(1132,141295566454848),(1133,1134995625105686592),(1134,1013428673683046536),(1135,972883632652992648),(1136,977380080823631924),(1137,977386677893398592),(1138,119307279958088),(1139,119302649348120),(1140,119307280056392),(1141,119303454654488),(1142,990910679572979865),(1143,140751985516713),(1144,54407307144844003168911400),(1145,1013428673683046548),(1146,53332555776085),(1147,37782510954693660796125206),(1148,3137889),(1149,1724931989905735712),(1150,1544781406935744532),(1151,3121461),(1152,7969682573058013659200),(1153,9298239956233342033961),(1154,2941271),(1155,2548021),(1156,3416405),(1157,1589821251701587988),(1158,128105990062120),(1159,128103305773080),(1160,8560262144832222838920),(1161,129755862565033),(1162,12654903335411828523040),(1163,29319919527919614859722784),(1164,3514721),(1165,1445708813008863264),(1166,1445708813008764960),(1167,1391648023146627120),(1168,3449173),(1169,14094852763866106617878),(1170,140754468700221),(1171,210014908956737),(1172,3137857),(1173,7969682573058013397020),(1174,2629943),(1175,292761466791313440),(1176,99517144965267),(1177,689132662241525788),(1178,8633945523490613698722),(1179,977380085454143540),(1180,1387155418031357977),(1181,7379386762146062336052),(1182,3137905),(1183,3023207),(1184,1153060609002799292),(1185,9297848145814540156980),(1186,12617949353),(1187,3210102804129832443924),(1188,8855126288044705611828),(1189,262470492037476332793191841836),(1190,140754467659837),(1191,15976740411657878487078),(1192,89464347790445215167488017),(1193,1053947328648847525),(1194,3416373),(1195,1265544484197122068),(1196,2793781),(1197,25692699239112873404039188),(1198,3136315825087020564500),(1199,119307279974472),(1200,1153027618216861757),(1201,29319661241973535297241117),(1202,7969898756287098986646),(1203,3514709),(1204,6641553030194527731764),(1205,7822144650911939199040),(1206,725163659089330240),(1207,8892375584755768656008),(1208,127554691555464),(1209,10330568541177731350553),(1210,3383655),(1211,1657386792460812336),(1212,138553499295951),(1213,140753663361193),(1214,633896030576569881606447734944),(1215,14094852755069543628822),(1216,169878707650582),(1217,8892235973167320187016),(1219,37783433305389451108917273),(1220,1391681012522254396),(1221,14020088513049064284205),(1222,1157472387328286749),(1223,118761551634580),(1224,7969898747490334834833),(1225,15570149413),(1226,4169401057656472936510),(1227,106389051217826614903808017),(1228,7969898751338826875025),(1229,1711489367120257146),(1230,118761551200389),(1231,4612100385331260833830),(1232,127557376254148),(1233,170428664791078),(1234,1855518784765788192),(1235,292766964483670048),(1236,3121473),(1237,563000535318757408),(1238,2629929),(1239,1932097572764876880),(1240,127557644656804),(1241,37783433305389451108974621),(1242,1387154318989631508),(1243,14295834772),(1244,15532901661179784798246),(1245,15839592485),(1246,3449175),(1247,3137879),(1248,1724930340168548422),(1249,3449161),(1250,549490835746865190),(1251,900803498021822473),(1252,31060567259791251540050830394205915729809016954901),(1253,1711498158918287452),(1254,9298240005718614311108),(1255,76171182140357687318487176),(1256,9335106447525834768546),(1257,10957874947021486030896),(1258,1711498158918287420),(1259,89464347885020807342129157),(1260,4612122919272450531357),(1261,1589839396126556220),(1262,37783433305410893599178784),(1263,227052506890262),(1264,169328817643556),(1265,1540284404713799750),(1266,12581147876616525348872),(1267,8560081976655388745861),(1268,170428463489062),(1269,129208187003049),(1270,4501442454832206561312),(1271,1724931989905834064),(1272,3121495),(1273,3514711),(1274,2810167),(1275,262470492037476336092465086468),(1276,4612122915425703477313),(1277,170428664815654),(1278,123314344747336099095494722),(1279,12544222866021097578525),(1280,12544830895402173243474),(1281,208915598639164),(1282,1135039063399170237),(1283,1589806406750928928),(1284,29319919527907518889558048),(1285,1535780805556273184),(1286,37783433354950489835978772),(1287,1540282755446382662),(1288,19647332235247982129479712),(1289,19647332235247982129446932),(1290,12987016787981905764384),(1291,37783433305411993916112928),(1292,1544788004811014176),(1293,3468402264857574055956),(1294,954831846989602900),(1295,37783433354935644885319712),(1296,8560158537849188262024),(1297,123708011520153),(1298,3468379737511440990233),(1299,14020088513050473668653),(1300,3121433),(1301,3514697),(1302,2695465),(1303,12618969113984703447062),(1304,12987016787982039646225),(1305,98961750958101),(1306,1153060607324856501),(1307,70123748632721698671206420),(1308,114860497212360430753120276),(1309,10330361346455935041553),(1310,4612100396326712680473),(1311,15385147574503101579341),(1312,277331515939624790701357154348),(1313,238048428572710),(1314,99136086609449551411879944),(1315,99136086609449551411879961),(1316,15385629461314980773957),(1317,4612122919274463871008),(1318,13209264933140643168294),(1319,15200680126069894455316),(1320,8633945525140149616802),(1321,1711436584052219964),(1322,3023201),(1323,279807093712985204191117180945),(1324,900759512255275061),(1325,900766659550322709),(1326,127558450086081),(1327,169878908977190),(1328,11363577184513824161817),(1329,1080925488924532757),(1330,105559626096665),(1331,3481929),(1332,2695449),(1333,129196978839605),(1334,1481701871268823048),(1335,436896996973215769),(1336,756683907134595081),(1337,29319845686869884097691656),(1338,139103791587492),(1339,210013029646387),(1340,2793753),(1341,12544222866021097775172),(1342,1134975282328608853),(1343,12544222866021097381908),(1344,102767992384756315276853268),(1345,2810165),(1346,257506036793998641153001570312),(1347,2398355985747843219478),(1348,3210116313278843133972),(1349,12986944724889839869981),(1350,12986944728738600034329),(1351,3210102802481169088534),(1352,981901280825409620),(1353,1535745066797285396),(1354,27808430166941764950343700),(1355,227806659927586938473215590408),(1356,169878909001766),(1357,12544848947184078069842),(1358,1261030437799796743),(1359,864737861994487829),(1360,96768366002340),(1361,1445673074249859080),(1362,19647258394216945212899348),(1363,810701265482457140),(1364,3579082729299630407712),(1365,1540284404713824326),(1366,102765778653863682920415285),(1367,106113677312016),(1368,47283362570293),(1369,170427859386390),(1370,118761550749717),(1371,15200680120022714261529),(1372,127557644353669),(1373,1540278906014556182),(1374,10330415389651463372805),(1375,4611978786491584528416),(1376,37781330218939061262090262),(1377,170434436153382),(1378,1544788004810915872),(1379,29319919505397767626555414),(1380,1589824000614875206),(1381,990910679572709509),(1382,120960776315081),(1383,92365487071272),(1384,810716658913746996),(1385,1445708812874547232),(1386,4058752124459726389286),(1387,3579060210201176481821),(1388,76166901865148916290863157),(1389,2941225),(1390,72845455238512379174199438),(1391,140753059258521),(1392,972888030699503761),(1393,14020088513050473570349),(1394,905316444572688532),(1395,11806208974137992675345),(1396,1400667318371532822),(1397,140753059455129),(1398,810701263603138593),(1399,138551351550127),(1400,1400652473018236948),(1401,2398355979149968146454),(1402,15570935972),(1403,10957834394281592782856),(1404,139103322153108),(1405,197366699671590),(1406,13614165527149926465544),(1407,1008859097451470873),(1408,1008875042450874421),(1409,3394592769464282062868),(1410,37783433251362199170162708),(1411,37783433282890147018801172),(1412,4612235505416387600413),(1413,1337586683192967176),(1414,279796513545776008663348224020),(1415,89464347903039054343880729),(1416,89464679944432381115809817),(1417,17181638857),(1418,115465624137407002147602494),(1419,15237506058023544078358),(1420,633896029395861152452834492561),(1421,12544348967910376710164),(1422,12544348967910376710169),(1423,1139534415280120004),(1424,139103322153156),(1425,9445786914167584997521),(1426,4612068869479717904404),(1427,210014909112414),(1428,12544348966810663755796),(1429,34156213156235533949059120),(1430,103374594950228147397926934),(1431,3137895),(1432,3468402264857574031380),(1433,1860038328989302806),(1434,129207180632136),(1435,4612068869479717904409),(1436,33249297354027886147059734),(1437,2109568691251538281200733216997384),(1438,4095582550115855319084),(1441,34156213174255431224524838),(1442,309519165886850777280309231657),(1443,15200626083974682902576),(1445,3394592769464282038292),(1446,972877036053012613),(1448,1612356293946572870),(1449,14020088513048594579485),(1450,1013432524188377234),(1451,15637700680),(1452,77380587521266241387438240),(1453,77380144839928223479644320),(1454,3481959),(1455,138554102481008),(1456,77380144799411771631329440),(1457,1049455268926750792),(1458,1049457474728665236),(1459,9445746396616224669777),(1460,972865490711134341),(1461,13209264929838417174566),(1462,140754468872380),(1463,131955623321684),(1464,131954818023495),(1465,972894630655205529),(1466,31435281412784489784197142),(1467,17181843672),(1468,1062977067489263784),(1469,9445818463005819084976),(1470,9445746397715736297553),(1471,176478999003198),(1472,34155622684767196247621664),(1473,1080943079768596521),(1474,8855121781692070961176),(1475,4169356018910815895574),(1476,4612077878328240087060),(1477,4612077878328240087065),(1478,8855337954475728314409),(1479,77379886544978794094362786),(1480,9445746396616224669791),(1481,9335106449725394895010),(1482,12544348966810663952413),(1483,972894627433619589),(1484,972894628239057029),(1485,1080969466973855761),(1486,8855301925678172479529),(1487,1153060608465928389),(1488,436899197338763296),(1489,210015110414398),(1490,16175079625),(1491,1135017062092513341),(1492,9445818439364506919072),(1493,139101174407316),(1494,170428463235091),(1495,170428463259667),(1496,1531305792627163204),(1497,1585320401255530525),(1498,1585320401255964704),(1499,1612345847780524073),(1500,11806208975237504303121),(1501,1139529467276402889),(1502,13208364209916231737417),(1503,981897982156210240),(1504,210027525054511),(1505,1396143375027191815),(1506,32039854985043497655459884),(1507,10330505466592283009046),(1508,12987070831176964505632),(1509,208924121587772),(1510,208915598762076),(1511,1711436584052031547),(1512,210014908588079),(1513,4612172460519766794272),(1514,20804231206),(1516,1720443784716361815),(1517,1711436584052072507),(1518,10330559509787811454981),(1519,869298644079050780),(1520,980480551227314684194674253890),(1521,25636462686),(1522,210013029646395),(1523,99135754491495030974652441),(1524,1441220604597854240),(1525,108312969494662),(1526,89464347758918367367462917),(1527,76170185763930494244798588),(1528,15680200863405396246536),(1529,10367538570177045381128),(1530,210014103388219),(1531,170428664791062),(1532,14905446628855839596585),(1533,119860593524822),(1534,257511175503540295367743766536),(1535,972894630990749843),(1536,1724914395572043808),(1537,19647332235236435579551764),(1538,4058707070319363227680),(1539,887308094182588581),(1540,1333122667058069512),(1541,77380144799411771899814089),(1542,116560313360519),(1543,10367538566328553340936),(1544,4612122919274463854624),(1545,2941239),(1546,197366498344998),(1547,14942340134597927993410),(1548,14610298741271156064322),(1549,1878047779361161236),(1550,16980517084),(1551,15827450544176243048456),(1552,12987070831177568362525),(1553,12617949347),(1554,9445633791779783901200),(1555,9445687834975312445456),(1556,1540278906820042774),(1557,292766964685078550),(1558,2398355979150169473046),(1559,227053312196630),(1560,972894630655205523),(1561,31434469665959508711833608),(1562,29319919527918515347783700),(1563,15384998935374231478297),(1564,4501501003276764282912),(1565,210015110414430),(1566,3791296842547661555304992802129661419673665540),(1567,170428664791087),(1568,170427657928711),(1569,51509734935509093607023667548965191684),(1570,1044931332160127112),(1571,12987016787982040137801),(1572,132505648308417),(1573,140753663336649),(1574,756673463116800040),(1575,9445746394416597770400),(1576,4612194984565888745552),(1577,7969898762884168753285),(1578,756688860172288040),(1579,524947029589566521212081873028),(1580,188573828235326),(1581,188574432346174),(1582,119859452272786),(1583,1540298698834763798),(1584,29319919527919614859411478),(1585,7969808679346279424133),(1586,65288193085858804795580456),(1587,972865490711019655),(1588,118757524643975),(1589,1612350795582922825),(1590,210014304976958),(1591,54710092132703402162421800),(1592,279807698175895011507852148768),(1593,139102718009525),(1594,972865490711117959),(1595,37178048044889095121666070),(1596,1855536379099578448),(1597,4169387546857590825022),(1598,13577600837514064396392),(1599,1544791853369966630),(1600,14130714927699797540944),(1601,123709823819977),(1602,4169356013961335742481),(1603,15200585535083281694728),(1604,170430141087763),(1605,188574432370782),(1606,4169356020560083337238),(1607,77380144799411771631280288),(1608,117110136447129),(1609,1540278906820018201),(1610,11363757328498918924308),(1611,4612181467719021535264),(1612,170428664815638),(1613,169328817643540),(1614,8302034753247350628512),(1615,120960776315013),(1616,1387190602873348146),(1617,15089819494550180372486),(1618,981897982155882520),(1619,10330415389651731947542),(1620,8634089656273023344775),(1621,210015110283329),(1622,92919873962120),(1623,1860038328989499417),(1624,3210116313278843166745),(1625,1535760461839351828),(1627,127558449897625),(1628,1544788004341030934),(1630,15385147558008279416877),(1631,139102986444981),(1632,9445746397716005191833),(1633,1008890439305035872),(1634,11806208975238779346969),(1635,14094852756718811095062),(1636,10330505461644010897425),(1637,139104396050596),(1638,17181712585),(1639,1396163717603172377),(1640,1080973868241920017),(1641,1013428673683030152),(1642,720660062952030343),(1643,15385134050510213890067),(1644,111225344864159680946511889),(1645,210014909112385),(1646,12101681162681919782980),(1647,11363577191111095369757),(1648,1067452079008948356),(1649,972883632652992660),(1650,186922681524277),(1652,123705326993544),(1653,12148088853),(1654,26296571781038489540403204),(1655,4501514514075646296096),(1656,1387177408263856148),(1657,17181638825),(1658,210014103625815),(1659,1153027620231151769),(1660,1139534415682822298),(1661,25692699239116721896177684),(1662,309519165886850778929576673321),(1663,117111143178393),(1664,8560262144832692625606),(1665,262472003526792244406432153644),(1666,1720443784515035223),(1667,1585320401457225760),(1668,10330361346455935025169),(1669,1914090321752113190),(1670,139104395993308),(1671,3468379744108309430294),(1672,1013428673682931735),(1673,3579060208550566739990),(1674,170982246301761),(1675,3579060210199834181654),(1676,119311306506264),(1677,139101174407337),(1678,1157541660789178452),(1679,1153060609002578101),(1680,1153027620096835737),(1681,1067469673342738564),(1682,262463237744553761983627837444),(1683,70123748740809741008863317),(1684,119302783664152),(1685,905320293467455641),(1686,9298059812248247607377),(1687,2150158272886700134584118252052486),(1688,462801633109047799366691630839095225655302),(1689,72846488539933675269521582),(1690,111225344864159682557190192),(1691,29319808824936074953621524),(1693,3468379745756368805908),(1694,3468379745756368838681),(1695,1008926177124515936),(1696,262470492037476332790507159556),(1697,122113314174702019414401056),(1698,99135754568063921825587268),(1699,1612349146717904934),(1700,15238406781248693649430),(1701,15976740414958694875158),(1702,8187715631),(1703,954809304047886357),(1704,116551789518869),(1705,562997787881807901),(1706,119687567288493311217205314),(1707,17614096571487847391846150224063021060),(1708,3137833),(1709,4612194959273362792484),(1710,1396163717401845785),(1711,1711497059406454837),(1712,140754468823228),(1713,117110606307481),(1714,11474343214599618478088),(1715,1058465219712262206),(1717,1540282755446358035),(1718,972877036053012627),(1719,129208187265096),(1720,13208364209915493425203),(1721,8783305930102920371699164157222932),(1722,5192923327227399463595368052596765),(1723,56494056017969720086977076164397555733),(1725,436896997308899350),(1726,1860157076715061286),(1729,13577312602189237657648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2590470,get4 s2590470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2590470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c443083731669 0x34143ab89bd1112 0x21ac2bb84d9020e 0x7242d3887b0877) (w 0x81c2e385590ab6 0x171a0f4c1e90f32 0x7a401ac873006a 0x169c6b3887a83d3)) (q (w 0x171c2ac855b0392 0x12640f28a08840f 0x15646b085e9059a 0xc2c103879902e6) (w 0x21fa0f2c1e91052 0x169c43d81e50876 0x171c2ac855b0392 0x20a418582070f32))) (q (q (w 0x4da01ac03503d2 0x242454d413781e6 0x15642208d050eaa 0x12a4306887b0aee) (w 0x180c43f860f10e6 0x357c40a41e5806a 0x1d5443088a1026e 0xf0c4358d0503ca)) (q (w 0x21cc2bb860310fe 0xd4306887b0c1e 0xdcc6b741378f32 0x1d5c4de810708e2) (w 0x180c43f85771a0a 0x183443d813709b2 0x79601a860f10e6 0x110464b86a71111)))) (q (q (q (w 0x26f40f288610952 0x34143aa87571212 0x15dc301887f09b2 0x183443d860f10e6) (w 0x4de4358137006a 0xb345358d631029 0x1d740b686b30642 0x20a418585fb0f6e)) (q (w 0x17fc43d8577026e 0x1804439886b09b2 0x24641dc41e5806a 0x218418585fb0eb6) (w 0x21ec2bb81371052 0x21cc43584d90bfe 0x7960f280350c02 0x1c0c2d889751779))) (q (q (w 0x105429984f519de 0x17ea0f4c4d90aee 0xc2c65c88bd0e8e 0x15dc103c4d9020e) (w 0x7943cc85ff10f6 0x180443981371052 0x9744a541e5806a 0x7960f2886a8773)) (q (w 0x26ba1e1c2610ffd 0x32ac230875b0932 0x21fc414847f01e6 0x79430985a90806) (w 0x72409b803509ce 0x21ac26c85590ab6 0x1c0c4608caa8877 0x10ec43084a909da))))) (q (q (q (q (w 0x16a4201887f1052 0xd427381e50c26 0x15642ad81c9026e 0x7ba21dc86b09b2) (w 0x18bc3ff829f033a 0x13a43ae81b7037e 0xb7c0e48cab051e 0x4dc414886b09b2)) (q (w 0x10ec40a81e510fe 0xadc059866a8877 0x714147832d0542 0x172416f89fb144e) (w 0x22843ae862f0d46 0x2ce18586ed0eaa 0xf0e18f89eb0785 0x4dc41481e50d75))) (q (q (w 0x1acc05988150786 0x20fc18586ed0eba 0x182c43d81371052 0x21fc01a843b10e6) (w 0x6dc4fd43c383ca 0x22f429289c48877 0x81c26c8cb91af6 0x1ffa264c1070616)) (q (w 0x2cc0df881513d6 0x22b43ae86a30576 0x1324439860b10f6 0x1724435830b020e) (w 0x4dc4148035107e 0xf0c3cc81e510fe 0x4de24e8b3c806b 0x26ba0f2c19d054d)))) (q (q (q (w 0x21cc38c84d9082a 0x15dc1b98d750a5a 0x1ffc43d8855037e 0x14c42a1853b0a82) (w 0x15642f48499006a 0xbe43db881510d6 0x1bb21e1c6031ac2 0x41c64645598606)) (q (w 0x60427d455b837e 0x98c3ac87790dda 0xdcc2968b4516ba 0x153c4358577037e) (w 0x21fc29881c9107e 0x21ec2a187ff0786 0xd42a088550a76 0x220c2db8bbc8393))) (q (q (w 0x34143ab89bd0e2a 0x16fc0e443c389b2 0x14ec43d41c9806a 0x136427645a9806a) (w 0x24fc5de4635882a 0x1aee266845e8d4f 0x1b9601a85430ffd 0x19223bcc91b064d)) (q (w 0x22f43a34799962e 0x41c65587479172 0x270459347b78616 0x2056166831e8fff) (w 0x1d5c2db87151779 0xdcc2bb8b270ffe 0x1acc40a8d6090c3 0x14b45a2871b10fe)))))) (q (q (q (q (q (w 0x21ac18581bf06e6 0x150442a85770b7e 0xd4298883f0a9e 0x72441485a904c2) (w 0xc2c61940358dca 0x1bb46ac8b108393 0x153e130830b037e 0x16a63768929063d)) (q (w 0xa82372c27b0cf9 0x13641984815859a 0x20a614a82b48663 0x20fe26d857f0be9) (w 0x48242ac61f0e39 0x13da435c101018e 0xe7e205839f079e 0x188a439c30717e9))) (q (q (w 0x2c9a43dc101020a 0x97418f487f8b92 0x129c4a548b985c6 0x11760b9845c917b) (w 0x2cb248dc4b11519 0x2616083803d0076 0x16424d7c3cb0b35 0x1a021e5c5d70796)) (q (w 0x14b2183c30d060e 0x2d4445649eb8aee 0x28fa546c57714d7 0xbc09a4a9b8882) (w 0x2cb60d088a89623 0x2c9c59ac5b10a51 0x6fc1df4b3f8aee 0x2d26085861a9683)))) (q (q (q (w 0xa7a21bc1c5086d 0x18bc18f89e9039e 0x191a0e7c6b30d46 0xdaa003c10d000e) (w 0xe3c276410d805e 0x237a323c9c9089a 0x5d45dc49c98116 0x1640828120969f)) (q (w 0xfbc1f3859896a3 0x2f5e0a6831e87cf 0x113a619c10b0c45 0x1bec25c4cb58c2a) (w 0x1640904cbb8cf2 0x33be02181de99cf 0x17da69cc26103c1 0x6940f04d598616))) (q (q (w 0xe2430a41a583be 0xe244fb4d5f8042 0x11bc09083eb0042 0x114c1e78889091a) (w 0x1e8a1c4c44108a2 0x14942fd448d81a6 0x172454d83b09ac3 0x17b26b3c4dd09be)) (q (w 0x1dc37b4d698c12 0x2dea6bac0e91adf 0x275c30a4b7b8ace 0x275e6af8373037e) (w 0x357e1ab836f1a81 0x35e617c86090685 0x1cca5f6c01d17d9 0x19f2399c5570aaa))))) (q (q (q (q (w 0xb6c153425184a2 0x37c3d34d7f833e 0x361606f877e9b03 0x22a25f2c30f17c9) (w 0x1eca6c3c28f033e 0xdbc1ac4d8981be 0x1be437d86410d6a 0x19f235ac3cf0972)) (q (w 0x1b42129c25b04a6 0x94237dc4b30942 0x1bc0ef425184b2 0x186c33e82510456) (w 0x1cc34b81dd00e6 0x114c1e7861484b3 0x8d404c469788a2 0xd541ba8d5e8133))) (q (q (w 0x362e06f87ba9abf 0x77a677c03d19dd 0x33bc237803f0072 0x32ec1e989ae99df) (w 0xa9a4d7c3e70916 0xce26c6c19f05ce 0x42430b421f843e 0x12e435a86f908de)) (q (w 0x17cc2964339879e 0xae237cc1bf065a 0x122c25c4d8f837e 0xdd402e839a8973) (w 0x364e0df852c9b23 0x6d25d6c1091759 0xd41064d958ae2 0x25f601a897c841b)))) (q (q (q (w 0x189218ac0350629 0xd44e64625806a 0x294601a8a50939b 0x254a5adc03516b5) (w 0xd45914953806a 0x2e3e01a8b8e9647 0x27425c9c0351725 0xd458c49d1806a)) (q (w 0x3e01a800e9633 0x52138c03504e1 0xd400c4015806a 0x92e01a824a8033) (w 0x24d213ec03504f9 0xd46544935806a 0x7545ea8250806b 0x756039861b00de))) (q (q (w 0x4bc128c10f0ded 0x5f40c2879497ab 0x365e0c587b29953 0xbba6ccc00f0e69) (w 0x3a437a42ef8c3e 0x367600c86f69b37 0x109c20e8035001e 0x36862ba85ac9b3f)) (q (w 0x1eca6d1c1850f65 0x1e1a6d2c79501a6 0x36626d3ca331b0a 0x145a6ccc019002a) (w 0x36a629f81a90ad6 0x1ee26d5c0df0f45 0x37c6cb4dad81be 0x1d40e54daf92d2))))))) (q (q (q (q (q (q (w 0x3c00c86d69b63 0x36d649a83409b67 0x36de6bc87df1269 0x444050815902bd) (w 0x56601e846e8143 0x367600780151b39 0xa7c335820f063d 0xb3c16d86808cd7)) (q (w 0x36ee6c588189b73 0x1d826dec2e50f45 0xdd42374dbf82de 0x370e0cc82ae9b83) (w 0x1eca6e0c10b1b81 0x5ec3b04dc582fe 0xa0c2a581f49b8f 0x9bc13c820c9b93))) (q (q (w 0x372e2a283aa84df 0x1a5a6e6c41b0ed5 0x5400d4697804e 0x28c26e7c00f0032) (w 0x172c3424dd182ea 0x374e24188dc8d0b 0x375622986970545 0xa9a6ebc0d91b09)) (q (w 0x546d946978d2e 0x21ec1f283b09b67 0x35c27a8bb51a0e 0xf961a484d9022a) (w 0x2ed663682b3167d 0x27526eccb1d0f49 0x7da4eac517059a 0x6b43ef8545126a)))) (q (q (q (w 0x335603a8cd48fbf 0xd0c13ac2750629 0x24d45c74cf799ee 0x25026edc2fb05e6) (w 0x308c6db49418932 0x377629f81f49b6f 0x355a096c4830259 0x35c3114d5786ae)) (q (w 0x37861c48ddf818e 0x27da4eac9d50551 0x15f42fb4de3868e 0x2ef42d888ac9bcb) (w 0x374e0458dd29bcf 0x37a64848da708a5 0x30406f8dc50255 0x85e10b829e9bd7))) (q (q (w 0x1bea6f6cbd1063d 0x113c06680e10c36 0x225c2354def88a6 0x1d436c489786e6) (w 0x12d417585dc9be3 0x7ac09a45dd972a 0x24164828c2883d7 0x16626f9c48111dd)) (q (w 0x106c6384a5594aa 0x22241f2846a9beb 0xf9622089f31232 0xb0411b821905dd) (w 0x221c61d85db0bae 0x32ea6fbc5c90952 0x12ac4854df9879e 0x37ee220890b9516))))) (q (q (q (q (w 0x2c162e482e51609 0x15dc3768b2f0a59 0x37fe6ab84529bfb 0x27cc5ae875b167d) (w 0x121c4b24e018dde 0x29d60d48a7492cb 0x37da6e4c0891b91 0x1d6c2ed8cab029a)) (q (w 0x318437589f31142 0x13642548b311112 0x33720a6c5c90882 0x29e44554cdd94ce) (w 0x324a53cc44108a6 0x2a4c5944c7f98fe 0x50c0514a9382ca 0x136465c88888147))) (q (q (w 0x2ca64f983888287 0x1a6c35089090ca2 0x176c16682aa9bef 0x159c29f85169c07) (w 0x25164e889448a7f 0x2512702c3df06d5 0x25160f981f70476 0x381e0d6808b0a8a)) (q (w 0x300e0b2830b1805 0x382603a811111b9 0x1524705c60b0b8d 0x5fc66a8bd49c1b) (w 0x2d625480b497ab 0x383e03f80750ded 0x150c28d8d230a2d 0x6b43a980ef0896)))) (q (q (q (w 0x384e31285c69c23 0x384a70ac61b1aa9 0x38442a6808b090e 0x385e02a88dc9c27) (w 0x18d270cc6b30e61 0x178c28b4ac99592 0x6b44b889449c37 0x38762a6808b128b)) (q (w 0x37c2708ce131c22 0x1a6c15b4df180fe 0x30a44df88ac9c27 0x15242ff85c69c3f) (w 0x145c0198d229c43 0x6b4691c2af0a36 0x112c712c5431c47 0xdec0e286f09c4f))) (q (q (w 0xadc2da85f69c53 0x26140914e2b9182 0x38b62548a94930b 0x38be28b835f1409) (w 0x2e941558e318a36 0x2752719c1ad0a9a 0x242445084510182 0x172426c88870eaa)) (q (w 0x275625484410616 0x1e523f1c55f0fc5 0x6b42a6879d13aa 0x2a4c3d949d59c66) (w 0x3042208877020e 0x38d6044877c9527 0x2a4c71bc1070285 0x27563a98e3313aa)))))) (q (q (q (q (q (w 0x259c2e4874d1c05 0x1e743ca84a908a2 0x1d4c0608e33035a 0x12d40b18a969527) (w 0x15404487770f66 0x1f7441281070fbe 0x2a5e060844110ee 0x38d2701c4a914f9)) (q (w 0x20b463087df02e2 0x11040a684d90fd6 0x2a4c54b8e03020e 0x1104719875313aa) (w 0x37ca4eace271c22 0x12ac5044a938c02 0xc2c0b4879509b2 0xb3417c877f0f12))) (q (q (w 0x28260d682ab0ebe 0xbe43d98c031049 0x1d4c15580c1059a 0x1e9a54bc1ad020e) (w 0x300e24c84ab197e 0x380e0b381710ec1 0x41c70184d918c1 0x282454b8e371806)) (q (w 0x27544a280891526 0x38442208e270a9a 0x300e5498e3293ab 0xd0a708c10f0e69) (w 0x38ce0c28b8f0442 0x355c4848bb1025d 0x5fc07e81090216 0x387c26f84dd0eaa)))) (q (q (q (w 0x172418587ff0dda 0x3834402876f102e 0x202c2208485196e 0x2d44084bb18a86) (w 0x206403987871762 0x37625d8c9d51016 0x30a46ecc6eb1212 0x41c40588190882)) (q (w 0x1e925d8c9d51762 0x5fc57280c1160a 0x15342208cb7100a 0x20143d58a169c3f) (w 0x3f409988df02c2 0x12a426c814d0b92 0x24dc0458e1f1022 0x2ec41c189d51032))) (q (q (w 0x38d670c83249c3f 0x24246b389bd1bc1 0x1d743aa87570ca6 0xc2c3db8e290dda) (w 0x37cc3078817100a 0x20640398441174a 0x387c3c381071762 0x5344084bb193aa)) (q (w 0x387c3c381071762 0x33ca0a6c9d51032 0x37863008bb1890a 0x1e1c6498de90dd5) (w 0x355a6f4c4410ede 0x33d41c7840710d6 0x32342bb81c50b22 0xd4c28a855d11a2))))) (q (q (q (q (w 0x1d6c2a18de9020e 0x1bbc4f986530e56 0x37843c38c930de6 0x1104549880b0ede) (w 0x27540a685d300e6 0x14540d78e04871f 0x205c4688c1d0a7e 0x2aaa435c5430ba6)) (q (w 0x1e345de4de98ede 0x2d743ad8b270b62 0x13646f486ef13e6 0x202c225886b0b0a) (w 0x246454587a490d7 0x20141858c6d0eb6 0x171c7108603102e 0x150c43584d9090e))) (q (q (w 0xe3c408814d0f0e 0x50c402486b93aa 0x59c6304de9820e 0x381660e87a50932) (w 0x13b45988ddf108d 0x2cfc67a81c5154e 0x1d6c70288170f1a 0x22544f98b5d0e06)) (q (w 0x41c26c88890dde 0x5341c7881110d6 0x5364ea80730882 0x556229801f02a9) (w 0x27321c7c02108a5 0x5943d2486b86d6 0x22543b78c9293ab 0x1d6c58a4aa78dba)))) (q (q (q (w 0x11ac37789f316ba 0x2c561bc84df0afe 0x23ba6efc4851c19 0x35c415b4e05890e) (w 0x1bcc37786a316ba 0x12ac54a4d719852 0x16bc1d185149c3f 0x12f42628d988747)) (q (w 0xcf42b883149c73 0x6146ed85718bd6 0x32ac4df8a0e9bb7 0x37b24dfc4df06de) (w 0x43c3804ded861a 0x224c4838d5c9c77 0x38f63cd89078616 0x2f560bf876317a9))) (q (q (w 0xe0271fc11104a1 0x39061d583af07ea 0x357243dc87b0761 0x390e18581071bee) (w 0x30407e89810541 0x26061478bd51ba6 0x1462028c0510ded 0x2f562a281af06ca)) (q (w 0xadc35089f31851 0x3916185828f0882 0x19aa723c4df1aad 0x355a724c6b30c5e) (w 0x1d3c6f78a030942 0x4244df8e490dce 0x11041858e450216 0x328a725c28f05be)))))))) (q (q (q (q (q (q (q (w 0x2d744f982a1086e 0x1a7c35089551ace 0xc2c15b87c90d36 0xe226b3c28f05be) (w 0x1a5444a865112ce 0x393644983898d1a 0x3f40a680731acd 0x3946584877e9c9f)) (q (w 0x392a729cb370f59 0x215a72ac073039a 0x39546e980730166 0x1cc0594e55829a) (w 0xb7c72a8e3d0167 0x41c7264e3d829a 0x393c71e4e4d81b2 0x337c3dd4e3d8c16))) (q (q (w 0xc2c15b869b12aa 0x42467a8dfe9c9f 0x35c446089670216 0x2c5442c868d0d2a) (w 0x260406f8cdf0aee 0x1ce43dd828f0616 0x21240a68441090a 0x1e7406c8e429303)) (q (w 0x38f442488811302 0x146a4c0c14d0c16 0x22226ffc1af06ca 0x37c6fd49f193e2) (w 0x25664ac8cde9c7b 0x1eca72ac28f13fe 0x39662e48e579612 0x396e4c08b010299)))) (q (q (q (w 0x7cc72ec23b0395 0x39243ae4e5f83ee 0x50c18580bd007e 0x1874066828f09d2) (w 0x1cc0e684a905be 0x396e72d8e61829a 0x113a44bc055112d 0x210c3418d5713fa)) (q (w 0x1d6c16d82cf187e 0x27cc72486a31212 0x42408586f30dd6 0xc2c6bd8aab162a) (w 0x53414781cd0882 0x39543dd4d7b86e6 0x11040a6898110ee 0x2c243d349819cb6))) (q (q (w 0x39643078e5b8b92 0x2b8c5e285f69cb3 0x13743a18a9b0eb6 0x2c5c37589f309be) (w 0x15dc614886106e6 0x17da571c5c90882 0x25d4460852d0566 0x4246ab84530dba)) (q (w 0xdcc57184df09ba 0x1724220857710c2 0x37ac66e86e29cc7 0x42c6ab8e631bde) (w 0x2b8c26f84dd0212 0x1cc220886106e6 0x260472c4cdd8b92 0x2c5c6434def829a))))) (q (q (q (q (w 0x55272cc57706e6 0x187c33381a3004e 0x26046f788d882ab 0x1546ab839a9bdf) (w 0x215642a85629cc7 0x3996147862d0f4d 0x399e4c0882d029a 0x258a388c1af0e21)) (q (w 0x24ac0b0817b1b9a 0x24ae243808b0266 0x16245064dcd903e 0x12a422085c91a0a) (w 0x39ae31687b89cd3 0x150c3884e6d851e 0x5dc33286808e23 0xc3c375841b197a))) (q (q (w 0x222463088f70622 0x242465a46658f92 0x13b445287050abe 0x1c1473484ec914b) (w 0x114436e89091182 0x199247bc4a90882 0x18b426c84a90882 0x15dc64b4665851e)) (q (w 0x229426c841b02ee 0x199408586190cc2 0x23dc31680cd01c2 0xa3c05a85c909b2) (w 0x53422084a91cda 0x18346f789810c33 0x1bda330c0731cce 0x4440878e0f0e22)))) (q (q (q (w 0x19843ce8e670c1a 0x220c2d8867e8ccb 0x136433fc86106e6 0x229622087118aee) (w 0x229442c84871391 0x1984440879d0cca 0x1986733860d1bde 0x1d34332c2c90f71)) (q (w 0x364254845112ce 0x136447b49818882 0x5c420d84f691ef 0x36447b89809393) (w 0x12ac0b38a0a9303 0x13643dd8a0b93fe 0x183433089810882 0x19860a68def1cce))) (q (q (w 0x256614789591729 0x32d650188c30179 0x16aa65ec42d0a19 0x34142eb84ed0aea) (w 0xc822d5c5c909b2 0x25643bf4aa39546 0x53422087891bdf 0x7cc1a988969ccf)) (q (w 0xc440db851b1a06 0xae416b82e9033a 0x37dc44989391aba 0x3642a484410712) (w 0x225e083814d051e 0x1cc44b84b31605 0x377c733814d01b2 0x359e0838d66912f)))))) (q (q (q (q (q (w 0x13442494e6980e6 0x10c4083850b0a1a 0x225c734881f0902 0x19840a68e6701b2) (w 0x120464744939bbe 0x323e6ef8e66912f 0x25ca733c14d1cd2 0x1e9c5ca86e70ca6)) (q (w 0x5840a684411cce 0x390a249cc8f0926 0x377c3ce80d91092 0x124e249882d029a) (w 0x1e6a647c6611761 0x323e647814d0166 0x19846478bb10f11 0x2ec43ce44938926))) (q (q (w 0x552249c6610926 0x24e46ae82b90462 0xe246fb82d705d2 0x1cc14781071c9a) (w 0x124c06c81cd0882 0xf3c25c4155829a 0x2a5453c8d3b0dfa 0x357418483190d06)) (q (w 0xb7416d82cf1bee 0x212441681071c9a 0x139c24980d902aa 0x21420aac14d0882) (w 0x7343ca8e051c96 0x5343308e6100e6 0x1cc0aa814d1ace 0x381405a881e8927)))) (q (q (q (w 0x124c41286610f12 0x136459844b982aa 0x36453cc1070dfb 0x124c41284a90972) (w 0x2162249c155029a 0x19843ce8e051af6 0x20b4424815510ee 0xc2445e44b98926)) (q (w 0xfac26982db059e 0x34ec726889f152a 0x5cc45ec1071512 0x212441684b901b2) (w 0x11040aa849310ee 0x66c0f74155829a 0x5841a144938332 0x323e0ce82a48973))) (q (q (w 0x1b9c2ae862f0a2e 0x17765ca82eb0bba 0x377c1478da70efe 0x359e2a482990882) (w 0xa3c6c485dd0f65 0x17242a484411ace 0x359e31687ac8bbb 0x18b43bf4e43851e)) (q (w 0x2d47218e05051e 0x1776330814d0bba 0x21d457180fd19b9 0x1cc2a18e51196e) (w 0x17240a681550bba 0x2b8c4758cf295c7 0xc5c30c4ae38cc2 0x2b8c2ee807302aa))))) (q (q (q (q (w 0xc0c6d1833c8bbb 0x393415b82cd05d6 0x1cc14781071bee 0x177406c81550cc2) (w 0x58419e4619829a 0x33761668ae38606 0x23044c082810b55 0x1d3448487050dba)) (q (w 0x364254845112ce 0x5342ee86190882 0x2b622d5c1550cc2 0x2164511887706e6) (w 0x19840a6879d1c0a 0x224a2eec5ab02aa 0x18bc6ae897319ba 0x186637386a30ca6))) (q (q (w 0x41c0ce838914c1 0xd4c2a1851b051e 0x1984220861908a6 0x3642d5884902aa) (w 0xe6a0aac14d0bba 0x1a8c53388a9003e 0x1b9c37182db059e 0xa3c4ae845319f6)) (q (w 0x13742e788608b57 0x42c08485ab1aae 0xdcc2bb8b151ae2 0x37522eec30b0882) (w 0x37fa30cc9551212 0x99419246618a8a 0x129c4fb497382ea 0x186422984510006)))) (q (q (q (w 0x195433349819212 0xb3c0d1849b027a 0xc08480b905b6 0x186415082a308a2) (w 0x395414789551212 0xc2c63d413d8882 0x126c6af41a38882 0x11bc01386b48cab)) (q (w 0x337c151845308a2 0x1a844aa890913e6 0xa3c22082b70d36 0x9dc136820c8d6b) (w 0x9de3a0888884db 0x106c0ba891d12e5 0x1bac0ac81208e83 0x11420acc1050c96))) (q (q (w 0x21ea530c4531bf2 0xe541cd840d00c6 0x355c22986e314ce 0x2a3a43dc1010882) (w 0x36d256cc1c506f6 0x33dc17d82f3062a 0xc2c35a4cdd82fa 0x9945c046b589ba)) (q (w 0x242434b88409703 0x1a5e19386ab12aa 0xc64379862f1125 0x36469d888904ee) (w 0x2a5218cc107051e 0x7da6dac4ab02ce 0x36240a64dd58112 0x21426c4c1550c02))))))) (q (q (q (q (q (q (w 0x284c6ab816112ca 0x4243d982dd19f6 0x362435a80fd0216 0x137c41d84410f2a) (w 0xc2c0a6828f09ba 0x55430085d311b2 0x37e608386b49b13 0x23640a68d8901b2)) (q (w 0x554300883b0ba6 0x37ac04588509b13 0x53418c87950346 0xdbc2e78d568347) (w 0x2594507892710a2 0x1a340b088951182 0xb7466f8cfb1426 0x42c08481a30f66))) (q (q (w 0xc2c3e4879501fa 0x21d46c4828f0632 0x53422088d91076 0x5542ff86010ba6) (w 0x1ee26c4c4d90347 0x1ee26f5c1550bfe 0x29546e84e439c7a 0x1bd2725c41b04ca)) (q (w 0x2ab2728c10f0222 0x1bac35189091932 0x180c22088890de6 0x5346c481a302aa) (w 0x68c71e8dea955b 0x22940d14deb829a 0x18643aa4e559bd6 0xa3c2208e6198da)))) (q (q (q (w 0x39543d64e678616 0x37ac3a08dc712ca 0x38f455680fd1b12 0x37ae185814d0346) (w 0x5340d18e3d0efd 0x10ec0f94deb9bd6 0x2574373819d0d46 0x106c4b1443b88a6)) (q (w 0x20ac4528dcc92bb 0x2ab407e8deb0f12 0x5542ff8603029a 0x362418c8aad8346) (w 0x282c3d34dcd829a 0x68c6c48aad0882 0x37340aa8603029a 0x4bc24287b28347))) (q (q (w 0x1dfc06f80c11b8a 0x37c7228a0b81fa 0x2ab60a680d909b2 0x32ea6c4ce2110ad) (w 0x1b041ca844f081a 0x12142854cbb8dba 0x37ae13286c49b9b 0x2ab43bf8e050f59)) (q (w 0x53406f80d90346 0xc2c5058276955b 0x53406f80d9051e 0x15dc33f4a0b955a) (w 0x2ab60398d7a8cff 0x68c70287ad1416 0x3646c2814d01be 0x355c2d54a0b829a))))) (q (q (q (q (w 0x23ac6c445ab80e6 0x42423485aa9af7 0x137c26e86b50216 0x5542e9814d0882) (w 0x27ea6c2c0731416 0x1d6c35285fd0a46 0x1bac4f985cf0d46 0x2c5450785ab0de6)) (q (w 0x9dc085810906e6 0xc2c6bd8d850b57 0x11040898e05051e 0x282c0d18155029a) (w 0xa3c18585aa8d4b 0x3614505814d0882 0x1e6c4758e208b57 0x1a962d586a502aa))) (q (q (w 0x5343528df90631 0x5540398a0b0ba6 0x283a556caad0d4b 0x1bac3aa89fb1ac2) (w 0x282c0e6813d0d36 0xc2c55684d900e6 0x53435281430216 0x2ab6324811e8d4b)) (q (w 0x1a9422087110b55 0x1c4c3aa8a8c8b57 0x42c08484690c32 0x5542e984410d6a) (w 0x53414786a51416 0x5562d580730616 0x9dc08581091cc1 0x1a94505844102aa)))) (q (q (q (w 0x1cc185814d051e 0x42473341558b56 0x55426c81430216 0x282c35280730b56) (w 0x25341504155829a 0x207c3e88cdc8b57 0x66429f87e68d4b 0x282c66e87a69417)) (q (w 0x68c2208ad70e22 0x1e6a546c373029a 0x2a342448e210e22 0x139c220844b0706) (w 0x1a9670286a4951b 0x323a6b0c3150679 0x323e5b6853f059a 0x23046478bb50f35))) (q (q (w 0x1b9c36e862f12ea 0x369c25589ff1662 0xa3c14c84410efe 0x53454686a509b2) (w 0x1e0c6ed4a8d8346 0x2a343c487950346 0x32dc3ee8cdc976b 0x171a647c1a30a86)) (q (w 0x323c4128485121a 0x68c5468bb5039a 0x1540ce8cac921b 0xae40908939036e) (w 0x1bcc35186530c5e 0xa3c06c844108da 0x9d419e4a8d820e 0x2a3626c8a8c84eb)))))) (q (q (q (q (q (w 0x1bcc31789251125 0x1364598846d0932 0x2c8a492c0d90882 0x18bc3bb8893059a) (w 0x114454a86e702c6 0x39325dac7dd01b2 0x323e24c85ed059a 0x41c22087b3176a)) (q (w 0x9d41a14bb580e6 0x32b63e88dda84eb 0x2ed62e38bb50902 0x2ed42a68cad10a1) (w 0xb345718d5c976b 0xdcc7268df71512 0x41c06c81a3176a 0x2c0a571c073029a))) (q (q (w 0x20946f9881f191e 0x243454680d915c6 0x2436039814d0346 0x2c4a13ac18504e9) (w 0x2b8e3c28a8d890e 0x129c2284bb58fea 0x33ec34a89d712ce 0x275e14784410542)) (q (w 0x774647c1a11b0d 0xb3419d8cad849a 0x278c181830f13ae 0x1a6c33786eb065a) (w 0x1104084810b0c32 0x338a4ebc1bf051e 0x3046d387ad090e 0x343c07e89d701be)))) (q (q (q (w 0x110426c8bb5037e 0x275e147829900e6 0x2ed63fa8ccd0ff5 0x83c5964cfb93ae) (w 0xcb40f081df061e 0x4cc34d866f00aa 0x424085817d0c32 0x6fc147844101fa)) (q (w 0xc1e789f6965b 0x242430c845108a6 0x343c34d837909ba 0x2cb456c82b9151e) (w 0xa3c0398441121e 0x2b624fbc1bf11d6 0xbec5c74ad98216 0x9341a187b30f42))) (q (q (w 0xae434f867303c2 0x4bc09a80fd00aa 0x30406f890f1b5e 0x171c67d81bf13ee) (w 0xa6448689d711d6 0x191c0ef490f851e 0x2b641878c8f0546 0x1e8c0df832d1912)) (q (w 0x18bc4848a670e06 0x1bbc44a86a30cee 0x2b5c4f186f30dd6 0xdcc147844109b2) (w 0x2e3c1388c568c8f 0x15c44ebc2fb05e6 0x3f4480881d16d2 0x1fec242818b0f7e))))) (q (q (q (q (w 0x36ac2d58b4a93ef 0x15dc4fb8b170d1a 0x1fec65b853b1002 0xa3c14c844b0f0a) (w 0x11aa2d5c3730706 0x226444a89750df2 0xa844a684508df3 0x30440e87b2929b)) (q (w 0x253406f877f01be 0x3f437c868d0dba 0x191c2d581bf151e 0x2434220890f06e6) (w 0x114a2d5c28f00e6 0x259c4f184510caa 0x11043468695112a 0x19564b389fe8c8f))) (q (q (w 0x243e0de8375151d 0x1a540ea8967071d 0x323c15181dd03be 0x1a6c337832d061e) (w 0x6fc14780730c32 0xe3e2d58d8083ab 0x1a4441582cd1281 0x191c1b987110542)) (q (w 0x1364687810903aa 0x11041478ad900e6 0x52c19c4647837e 0x27cc150845108a6) (w 0x13744aa89090172 0x3224687869b0d42 0xa3c22080030212 0x63c2718bbe8007)))) (q (q (q (w 0xb3424c83db0a12 0x1b74150845102fe 0x7541b986f90d1a 0x191c41284850006) (w 0x1fbc56c81bf071e 0x110414785ab0f12 0xe039890d0ba6 0x2c4a05ccbab0f0d)) (q (w 0xab40a5c80b126e 0x2e140b08a568673 0x1e6c12585710ebe 0x2db424c855d11d6) (w 0xbe41f885eb0a22 0xe3e3c187850f0e 0x15c21edc2fd0629 0x1f44094c5110252))) (q (q (w 0xce619c8a8d1016 0xe3c19c82f90295 0x205a0a5c003121a 0xe3e40883398e22) (w 0x2e1c40880fd1039 0x6fc46885ab8e22 0x110415685eb0fda 0x23445bc46478ba6)) (q (w 0x234665b88110e22 0x234429d85ab102d 0xbec17c87ed037e 0x174c22080b90c8e) (w 0x35e41ed833c8b57 0xbe43c18ca907b7 0xbe4288848909ce 0x15c2323c3830f0e))))))))) (q (q (q (q (q (q (q (q (w 0x2db43e1838f0316 0x25346118128929b 0x275c09941298882 0x2e1c0c580fd16d2) (w 0x170c29d8817071e 0x1fb43e181bf11a2 0x191c09482fb05f2 0x112c0a583830b56)) (q (w 0xc48685d30882 0x137c26e8e628297 0x28ac4f9846b11ba 0x1c6407e810b0212) (w 0x20946c98b39090a 0xdcc3888577037e 0x1f44158a8d103e 0x52c3c487ef100a))) (q (q (w 0x1cc48684410006 0x1dac4ae87a68007 0x7520a5c16102f6 0x3f4084812f0182) (w 0xa3c0a58ad91a1e 0x6fc38884d90f12 0x1dc6cd414b8882 0x314c7288133025e)) (q (w 0x106c52a8a3083ab 0x5840bd876b1736 0x207c0a5880503aa 0x13642e087110aee) (w 0x235c41587890fde 0x110400185ff0c06 0x5c451d4003921a 0xe3e08389248297)))) (q (q (q (w 0x36822d5c1711a11 0x1da42948285086a 0x16e4405814b0a8e 0x2ccc687862b0c92) (w 0x1bba323c107037e 0x343c44485b91a16 0x11043c681bf020e 0xa3c6fb8d8e8e33)) (q (w 0x249606c88d1820e 0x24924a6c1631619 0xd1c6ab495d80e6 0x27de4a3880a93af) (w 0xe3e0018603071d 0x1c6408387170c8d 0x15c2323c4d90882 0x1c6669d871782c2))) (q (q (w 0xab424c80c11435 0x180c32382f907e2 0x191e1c7800309b2 0x41c06087171161) (w 0x1fb43df82f9055a 0x243426c838f0c8e 0xa1c7c6030006 0xb342b8464792ba)) (q (w 0x1efc3fd81851c9a 0x180c001890d0c8e 0x22aa323c38f00e6 0x1ddc0b08067181e) (w 0x3040ce824b0ae2 0x6fc17c82ad0556 0x1c5e30187dd1022 0x15c2458c6031999))))) (q (q (q (q (w 0x25761f8851109fa 0x28cc4fb4a2b85f2 0x308c4ae49f78882 0x1c5c45889f705f2) (w 0x191c1c780030c06 0x1efc51587fa8e2f 0xe3c32387170fda 0xae21c7c603121a)) (q (w 0x191e083828f1bee 0xe3c40d89250fdd 0x1e9a38bc90d0006 0x322a4aec4411b6a) (w 0x343c444882b0b6a 0x1c5c6f484d900fa 0x24343f781bf0882 0x1c5e001838f020e))) (q (q (w 0x2fc2323c0d90c8d 0x1dac32780671736 0x27de0b08183023e 0x2efc271849519f1) (w 0x12044fb8c4f16b2 0x1e9c2ad80d3103e 0x191c402807d1056 0x41c38b88d7104a)) (q (w 0xe3c3f7881b037e 0x17f2001c90d0006 0x1d5423685290566 0x214a1c7c6eb0e26) (w 0xbe41568a8d0252 0x155c2aa88b51026 0x3582094c6030882 0x88c3f08d3b02c2)))) (q (q (q (w 0xab415587970182 0x204c17c85eb0252 0x110426c838f116a 0x180c2aa85530aae) (w 0x12040c285088253 0x134422888530932 0x1c4c1c786dd177a 0xa3c45a80df0e66)) (q (w 0x15542a985570882 0x180c2428510871f 0x6146b0449585f2 0xe3c51588128ab7) (w 0x180c09488710f6a 0xe00187e1104e 0xfcc31986370129 0x126c49c8981042a))) (q (q (w 0x70c29086eb0dde 0xe240b884eb0582 0x343c13b88891662 0x41c69d8e4d15b2) (w 0x36426c8441051e 0x41c54f895c812b 0xe240e989388253 0x74e06c81070c8e)) (q (w 0x8563c284870fe9 0x17ac19d856d0629 0xbec17c8c0684ef 0x159c5b685150a2e) (w 0x215a1c7c6030f36 0x14dc1c784870be2 0x180c2e381cd0a6a 0x17c4400438f8a62)))))) (q (q (q (q (q (w 0x1e1410a84870a66 0xa041d143f38a62 0x180c2b6c5670747 0xd0413f875e8bfb) (w 0x2e231bc16102d6 0x242461a89ff0182 0xc5431b84f10e0a 0x136453a877f0956)) (q (w 0x2e630184410f06 0x1a942998a0b19b9 0x171c1c783f30172 0x180c00185310896) (w 0x1e6c24288748173 0x23ac1c185330be2 0x14c422580b90b8e 0x202a05cc6030006))) (q (q (w 0xe3e4088817174a 0x34f20e9c07303a5 0xe3c3d284d902ce 0x120426c887487e7) (w 0x126406088571436 0xbe465f82ad16da 0x74c30185c707e6 0x74e29885350a6e)) (q (w 0x148419e81611511 0x357415c82cd0606 0xa3c6fb83890542 0x17c21c4c0d9020e) (w 0xfce30185c70bfa 0x2e430180730711 0x2b3c38c43898006 0x14cc3fa84810ff6)))) (q (q (q (w 0xab45b680c11002 0x171c3df87ed05f2 0x29fa2fec5310c06 0x1bac48487a51b4e) (w 0x120440884d91112 0x110440b85331016 0x14c430185c70226 0x17f41f98d1b020e)) (q (w 0xfce00185310896 0xc05c81d30712 0x74e2ff8a8c8173 0x14d429b882b103e) (w 0x17c4299882a8713 0x24aa2fec531103e 0x235c402882b1ca2 0x2a347038dff1c42))) (q (q (w 0xe243f785fd090e 0xc298844b0f12 0x20121c4c0b90f8e 0x20ac323807d80fa) (w 0x1cc0018535037e 0x343a31bc3890172 0x110414780950a3e 0x47204ac4d9020e)) (q (w 0x15404480c11c06 0x20140d68945055e 0x22243798653012a 0xe0c549882509b2) (w 0x41c31b87ef0bfa 0x112c03980b90712 0x21e204ac0030a62 0x121c42985330be2))))) (q (q (q (q (w 0x2e630185310b8e 0x1bac15c85211925 0x110414788b50d36 0x2db443c4389820e) (w 0x204c1f982f90a6a 0x180c05c87970712 0x2542ab8555104e 0x343a001c44b0006)) (q (w 0x30d204ac10b037a 0x1dc09540b982d6 0x14546ca851a837b 0xd940d9851a8713) (w 0x17f617d831487e7 0x1e0c3e8808b12e1 0x191e38284ec8c6f 0x2cfa352c75d167d))) (q (q (w 0x2dea38bc9751182 0x5436c47198862 0x204a40dc019001e 0x1a3c153490d916a) (w 0xfee27283fa9257 0x8ee122823b0b4d 0x269c190892914ed 0x86c2d742458616)) (q (w 0x2de4110851692bb 0x14ec2ff856716da 0x2de44ae851692e3 0x26061b980be92bb) (w 0x11bc23581051c8d 0xa841498d5f0882 0x192c3248955112a 0x11be0b284a3024a)))) (q (q (q (w 0x33ba251c5ff16d9 0x27de6518677112a 0x1d0407e89910ecd 0x1aaa505c30b0286) (w 0x1a5c19383471082 0x110455281050202 0xd243148ce48d2f 0x186434d46298882)) (q (w 0x6fc04a89e90212 0x1104147830b0286 0x286e001862909b2 0x42c636813d0ea9) (w 0x286c400830b0286 0x18a6314800309b2 0x286e43c88451249 0x1eca515c3190005))) (q (q (w 0x28ee0018a3185ba 0xc7c6bf830d0e75 0x2424359862f02b2 0x1a5c0b28a610dce) (w 0x28ac26f84dd1476 0x984666883b10e2 0xc2e984411436 0x296400141598c52)) (q (w 0x1a5c0b287ac8e77 0x215c00182610e76 0x296418f415982b2 0x42434bc6190d56) (w 0xa3c22087c9012a 0x1a5a39dc0030616 0x1cec35a81090216 0x215c130828f0616))))))) (q (q (q (q (q (q (w 0x1cc4758b1310a6 0xc2e9844102b2 0x18a45da89710c52 0x1a744fd415992e2) (w 0x36e42be81b90bf6 0x1e1410a8a0a8c53 0x1cee34e8c6c8d2f 0x282e18587c9865a)) (q (w 0x1a6412c4a1b8006 0x14d456c832d0f6a 0xa3c14e82db059e 0x2fd4647829e84b3) (w 0x1ccc167c57712aa 0x1aa435588991182 0x964615831f0216 0x1ee4130828f0616))) (q (q (w 0x38406f80030882 0x1e8c06c8073019a 0x5664b8815901be 0x189a12cce430005) (w 0x2cac602875509d6 0x98429a857718da 0xc505825885b7 0xc71e87a309b2)) (q (w 0x13ae50d87fa84b3 0x164c313c3cd0fb5 0x1a6c19646998482 0x1ad4084810b0c32) (w 0x21c4275828f0616 0x96443a87fb1076 0x180400185d30882 0x384310862884b3)))) (q (q (q (w 0x13ae26c8073019a 0x2f8a314c4d90129 0x13ac2ab855502b6 0xc220829b0c52) (w 0x2304636415b89b2 0x13640ad831f0d52 0xc185800304c2 0x56c34b87f482b7)) (q (w 0x30400184d91b5a 0x21d20adc25901b2 0xc18587fb0f92 0x25c05283248537) (w 0x19cc11c86a903b6 0x6e44fd869f1132 0x186c6dc86390afa 0xa7418582610c42))) (q (q (w 0x226446082ce812f 0x25c18f86a90d56 0xc2c14d84df15b2 0x1fec4388261051e) (w 0x334039815b10ea 0x564300825901c2 0x25e4b880030882 0x205c220830b05b5)) (q (w 0x29ba052c4d90006 0x1da20acc00304c2 0x392c0adc0fd1322 0x24dc3c685350286) (w 0x29406081590f0e 0x136400188171016 0x14245ac88ba83b7 0xa6e666881084b3))))) (q (q (q (q (w 0x9666278e3904b1 0x25c440581db0535 0x20420edc0970fda 0x56a052c601014a) (w 0x136418581430e82 0x3040ac8787126e 0x205c001880b014a 0x1fb40ed86011022)) (q (w 0x220a04bc971012e 0x259c45f40a593ea 0x355c65d41598d2a 0x1ee429c871082b7) (w 0x76e00184411c7a 0x18bc3958d7f0d31 0xa6e13086e70dc6 0x20ec43885390bb9))) (q (q (w 0x76e00181db10ea 0x2424420846f117d 0x1b40b281250c96 0x21143dc879b05ba) (w 0x41443d42cf90f2 0x1554353897688df 0x1cc2ee44eb8aa6 0xb3c29c826109d6)) (q (w 0x1a3466f42cf8006 0x14dc1b9828f0df2 0x337a2bec4410f72 0x33d414d4629851e) (w 0x1b7446083ed0aee 0xc29c80730ba6 0x19fc2688cc08537 0x14e414d88bf0932)))) (q (q (q (w 0x76c16784850afa 0x2b220edc0030882 0x229214dc44106e6 0x2b640ad42cf8a72) (w 0x137c26e828f0df2 0x13ac16783730cfe 0x11046d6853904c2 0x33406f80030ba6)) (q (w 0x17720adc1db00e6 0x20043f887fd0a66 0x56c6d5800302b6 0x36446a28d2e82b7) (w 0x76e22684a70936 0x355c6af805d1489 0x113c27684d709a6 0x24244e1891903b6))) (q (q (w 0x110439387290e5e 0x17606684150a72 0x18040018e4310e9 0x260400142cf82b6) (w 0x15f670c831e889b 0x113441d88710bb9 0x177600185390c02 0x1b2c360819f13ed)) (q (w 0x76c2bd87db0762 0x9042cd84a70936 0x174c220805d0536 0x105403982610a72) (w 0x24f44bb405d8006 0x14e426c805d17c6 0x2d1a02ec00304c2 0x76e20383ed0af6)))))) (q (q (q (q (q (w 0x177406f805d0f65 0x1760ad8601059e 0x18043fd8e3d0f45 0x17602e800302b6) (w 0xce20adc9751b25 0xa6e22088170a72 0x14346e684c51175 0xb3e0bf84850c02)) (q (w 0x1104036846f0fad 0x205c29c88071026 0x90219cc3830ede 0xb3c2018d93127e) (w 0x1e1c6d3833888df 0x1dbc33f84dd08de 0x76c14d88110f1a 0x205c3f6853904c2))) (q (q (w 0x110404b838300ba 0xa7a02ec9710006 0x247c150429b833e 0x243a19cc28f0616) (w 0x182c44b446f8216 0x181630287188bbb 0x38a31cc34b1061 0xd1c30a40e380e6)) (q (w 0x1be039806e868f 0x38ca051c0110145 0x4405046158332 0x1a5e0be8cf68143) (w 0x38a234cc5510fc5 0x14ec2f846a78216 0x1b2e0e18b6a8be3 0x218237cc4471a6d)))) (q (q (q (w 0x14cc33f47118a66 0x1c664bb89ae8cff 0x171a394c6391879 0x17a423b845f0a1e) (w 0x36da287c6010986 0xef4050473385f2 0x1f8e3048dda8143 0x20c628b89b90d59)) (q (w 0x3f433b8e1703c1 0x21862208c349083 0x21ee54481650f45 0x225e0b084d10bb9) (w 0xaea452c1611721 0xc2c43881bf1bee 0x243e00181070286 0xdb43b084330759))) (q (q (w 0x324c0b7816500aa 0x19444f988ab0242 0x12040df82bb0d42 0x1cc2208541121e) (w 0x243e08380030616 0x192444c81bf0575 0x243c3d681651156 0x243e001830b020e)) (q (w 0x37ec48fc8eb0b8d 0x17fc2a38adf0efe 0xb6a49ec90f0006 0x290a16dc44109b2) (w 0x31b456a875d0b72 0xb6c48f493f8aee 0xc1858adf0f36 0x247e487893d0a82))))) (q (q (q (q (w 0x25de3cd82db0f29 0xc2c16d8dfb0f71 0x1abc1008132935f 0x1cb433980770222) (w 0xab40ce80e903ba 0x20c418f42018556 0x80416685e31063 0x26bc43a853504c2)) (q (w 0x6fc4bb848707e6 0x24f42a0891f0c02 0x17448780030616 0x247e22585f08403) (w 0xb342be493d8402 0x142c20185110482 0x23ac42884d102fe 0x14d42bb82db127e))) (q (q (w 0x243c3c7830b037e 0xc49e885704c2 0x21422bec20100ba 0x215c2be860105b6) (w 0xc1858201127a 0x50c5d287fa8403 0x226471542db820e 0x15dc0b288ab0c92)) (q (w 0x200418581070f46 0x2b7a16dc00305b6 0x2b843b3457d8a8e 0x13640a1874101fa) (w 0x200454686010ff6 0x1e1410a830b03a6 0xc10087f505b6 0xb6e1c1891e8403)))) (q (q (q (w 0x1ee2487c441128d 0x242e22088751216 0x24f620680651a81 0x1cac2c986270b31) (w 0xb840a884570dc6 0x1aaa0a8c31f064a 0x21d20a8c1511836 0x1c6422b46279302)) (q (w 0x275c484872502a2 0x1374084871312ea 0x31ec2bb8b870a5a 0x5460df83730d4e) (w 0x14e40ed84eb089a 0x174c16d862704c2 0xc18580730882 0x9840ed81508c4f))) (q (q (w 0x11043cb879b0a72 0x1bca0a8c30b00e6 0x6fc441862b1082 0x13ac43c41db8882) (w 0x1c664eb845289d7 0x24245d68dc109d6 0x1aa43558899112a 0x137c275c441063e)) (q (w 0x76e18581db09ba 0x31a409780e90e01 0x6fc1b986f101fa 0x9845c1818918c6) (w 0x144429882cd03b6 0xb6c0a884850b8e 0xc2c31384e70c02 0x243c00184410ba6)))))))) (q (q (q (q (q (q (w 0x19fc2f8880082a3 0xe0c220844b09b2 0x21ec00141db82a2 0x31ba16dc15106e6) (w 0x2d34097876700e2 0x3f40bf826511ba 0x15dc26e8d7109d6 0x144440082cd0cfe)) (q (w 0x171c2988b150be2 0x180416d8785090a 0x54418581db0ff6 0x112c02e82010706) (w 0x5520a8c0030882 0x76e298854d10a6 0x1a8c2ab85550d99 0xa3c18c8d5d0d6a))) (q (q (w 0x50c039830b0882 0x14846174201820e 0x5844558a890c92 0x1804240814d04b2) (w 0x80440888131016 0xc2c2e981070286 0x14844f142598006 0x4f434d86eb13d2)) (q (w 0x734220879702aa 0x50c08580730616 0x371c3a087b8827b 0x1eb470289650bfe) (w 0x50c71e80fd027a 0x4f6001830b09b2 0xe0416dcc69087d 0xebc28a83f50ade)))) (q (q (q (w 0x22c21d83530756 0x171c30088510f2a 0x110409e88eb1c42 0x54412c800303b6) (w 0x3f46e38964827b 0x24642368a8b1ba2 0x17ec3ab875b137a 0x388426c88170f1a)) (q (w 0x1e1c40588f1126e 0x174c1858259027a 0x5440e680030882 0x50c5498a96827b) (w 0x112c71281070006 0x2240458a0884b3 0xc27381db128a 0x25144988df08633))) (q (q (w 0xc0ed83190f1e 0x1f7470387948633 0x23ac2e3860110a2 0x76c09e82590632) (w 0x49209ec1510006 0x114a0edc16f00d2 0x41c22087d70722 0x804409814d154e)) (q (w 0xc1c184410ba6 0xe0c2f8890a8403 0x4f429980030896 0x13643aa8be284b3) (w 0x15544098871116a 0x110412c81550aae 0x22fa12cc1510006 0x1a544b388af0932))))) (q (q (q (q (w 0xa3c25182cd0542 0x55429987870f36 0x9643008aeb0f2e 0x54409e85430402) (w 0x4f41c18e250006 0x1b7209ec44b02a2 0x14aa0a8c6e7129e 0x24f41cd42019826)) (q (w 0x77212cc539072a 0x59408f43198a6a 0x10ee4ef8648872b 0x13d409cc1390e05) (w 0x5b40b9877e887f 0x1cc676814289d7 0xc295c0d301ae 0x5b412246278532))) (q (q (w 0x1e143bf84d9037e 0xab41668da50a56 0x14ae14c80030182 0x41c63f85b9151d) (w 0x4f429580968d6b 0x26043c240978706 0x369400186270f1e 0x25e09e809700ba)) (q (w 0x2e0c0e4851d1809 0x2fc02a808702c2 0x50c07e8131025e 0x14ae18584d9090e) (w 0x3f43b3817b025d 0x14ac40081430e82 0x121c06084d90616 0x722295c00303a6)))) (q (q (q (w 0x4c4097805502c2 0x1b362a083aa8c4f 0x1cb41b6808106ca 0x3f4088810f0de2) (w 0x6fc13085350c4e 0x14ac3fd88750616 0x304220800303a6 0x25e04b8487027a)) (q (w 0x215c0df8535127d 0x136422681d38616 0x19fc400444d8006 0x136448f844d0fea) (w 0x2f5c192444d8882 0xdcc0df89ea8a57 0x14ac35489750c4f 0x14e413087b30de3))) (q (q (w 0x1fec185891f10ea 0x25c001844d10a2 0x22646be4097827a 0x12362468784889b) (w 0x5d420d8ad312e5 0x1f5e52d878e8e83 0x2dd2420c6011999 0x1f5c43dc1bf0a6e)) (q (w 0xc2c22081071082 0x33343c748418006 0x14e437848b58c02 0xe0c2f8879b04c2) (w 0xc2c420877f116a 0x25c09e844b091a 0x1f3429546f18006 0x1eb442b8261037e)))))) (q (q (q (q (q (w 0x23ca3e6c30b0fea 0x110443d884181fa 0x35c245ac30b0182 0x22d440085771082) (w 0xabc0ce830b0f9a 0x171c54685f10a62 0x110422586f1090a 0x25c300813d0182)) (q (w 0x202a02ec05d0006 0x1afa04bc7ad01be 0x1bcc37786a316ba 0x1bc659a88ac8d7f) (w 0x226444a864d1309 0x30fa3e6c6a90d5a 0x1156185858108aa 0x4f2420cdb91c91))) (q (q (w 0x50c6e248b59b4e 0x3f4572800301be 0x30402e808b0262 0x23c645a8487027a) (w 0x13641858c5908d9 0x3f44788811102e 0x121c04585ff0262 0x4f406084411c0a)) (q (w 0x23c6001805d116a 0x278c22a88410de5 0xc2c43c887509b2 0x3612420c28f15b2) (w 0x265463d853310e2 0x2b6431085f11082 0x734220844b06e6 0x384066807300ba)))) (q (q (q (w 0xc185828f027a 0xe478813d012e 0x202c2f88533102d 0x23c40018813029a) (w 0x22d46f0805d0896 0x33ac09e400380ba 0xf92001c05d0006 0x384202ec4d917c6)) (q (w 0x298c3cd413d8222 0x404459811e9083 0x223c08f41018892 0x14243e288ba911f) (w 0x12fc2638db29167 0x6460c884f4916b 0x1eba478c1670f45 0x131454848f382ca))) (q (q (w 0x8f410644c5897a 0x243e2618d0c9217 0x83248fc4c30f5d 0xb84340493d8442) (w 0x173c24742d185a2 0x1a02247c4dd088e 0x28524a2c2d505ce 0x641a747078e0e)) (q (w 0xda41b383c5002a 0xd241a5846a878b 0xa7614e831e8693 0x1221a5c107198d) (w 0x1a744bf4049833e 0x13641858c991972 0x1cc147804888d7 0x185c32180e48093))))) (q (q (q (q (w 0x11246b540e580e6 0x13d45d98be08893 0x6e44f446439a0e 0x9943b341b98622) (w 0x3c4396494784c2 0x274056494f81d6 0x25de0858bc2813b 0x251406480db0c41)) (q (w 0xd0c1218b92928b 0x144c2e349858682 0x265625f845e8a27 0x326a4d7c0eb0e01) (w 0x47a347c11f0d1e 0x41c0b380d112ae 0xa0419d4957851e 0x277e083814a9373))) (q (q (w 0x9da4f1c1a70555 0xd0a13bc2f90502 0x4922cec5eb0b3a 0x116428a492b9256) (w 0x27d62b38c1d13d7 0x38824fbcb331559 0x11fc7104a0993ea 0xae42db82009417)) (q (w 0x11fc6794201951e 0x286e23d88ee942b 0x802289c47f0a25 0x282235ac6b50b76) (w 0x58c6644a098a92 0x28ee26188ae9457 0x1ad2521c47d1775 0x29560df86b5820e)))) (q (q (q (w 0x1ad60df83730d69 0x2761e080710139 0x295e23a841d0a09 0x11d623a84270a09) (w 0x171a52ccaf11ab9 0x32b41a04a5b88fe 0x2652530c303061e 0x5845b34a6f973e)) (q (w 0x14dc29a885694eb 0x200429987f494ef 0x16ec6144a7f94ee 0x2a7e14181f4952f) (w 0x2e4a552c5370d69 0xb446a14aa784e6 0x102c25784f685a3 0xc241278324955b))) (w 0x168c2d1049f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,6287759922768338561930628631150596),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(20,7674638256168252850309),(26,1013429776953188487),(34,128450951049373550557331463),(36,51509734987502575367690101888523583492),(39,972869339471618183),(40,9298055312498387615868),(46,129671387903038291399876629),(55,21761550277852453192908804),(57,67),(60,12987016787982039588881),(62,1139543209761308724),(74,3468379744108309454855),(75,900818887225442325),(76,1216014784571498502),(78,36391186522030295863961056291794813060),(80,999912927468396679),(81,8302021209458690121872),(82,1400671166997872713),(87,14020088513050138124341),(89,68727060570165),(90,563003285574426697),(91,12544200348019135275027),(92,240188780772708477728842743825),(93,972865490711109768),(94,1720443783642538049),(95,436896997308899369),(103,14942159953224739758086),(113,15717068780756244143063044),(114,25388475337673277540712452),(122,959366236432547868),(128,3468379716618840866835),(134,954875284611965065),(148,7083986621302783344665),(150,68009493665100585403318407),(155,309518561091926601535249137708),(156,1589822351347433545),(158,810732055700734004),(160,104466222637203),(161,436896998315532310),(165,10330613552982870114321),(166,6235476935654773530676),(168,1535784652236111910),(170,6235476935654773530689),(172,1391662868231528468),(173,1860047126223437865),(199,9445746396616225054880),(200,945892588104166464654378917920),(201,3568467720956407339791542307979041972538581052),(202,237502900961340),(203,4612122914324513988628),(209,9482387620504831451221),(210,732948758678933967724783665156),(216,12953493677),(218,810742502202318980),(220,170427859460137),(222,7416311777694326096007),(224,10920940888539705581575),(228,3837215527698396610568),(229,11678310534),(231,130868618329269356206637097),(233,8855337926987937751081),(234,65289410715098251670003776),(237,10330505479785952739345),(242,1387199398966370324),(243,26296534932603932594405401),(244,508960090045882400),(245,70427898747191049426509972),(252,1806001728584532012),(256,3837314618985430695958),(259,495449291163705369),(261,89464347903039054343864345),(262,102266259734690),(264,114859759342597481028755488),(266,977373482948296728),(267,11363685274753373192237),(271,8744625990132632494240),(281,170427658133519),(284,128452426897000134244352014),(285,9445818463007429484711),(288,111225344864159681416273961),(290,423374103127572512),(293,1153027619626958993),(295,1441187618040913952),(296,9297848146914723266684),(297,14610330271413866733609),(300,3657476037802967013552518815928230494878187526),(310,837766848812695697),(311,1085469776657326242),(312,869296994543485073),(314,9445746381770938720418),(315,77380587593311189430771874),(317,1787965337627713540),(318,1085473625552068770),(323,212949263467218831024366600196),(324,15975308257630592942118),(333,11363464594523139973161),(334,96716463925152233394839573),(353,126035017979635242799349786),(355,140754468872253),(356,1711436584387518493),(357,1044954424857100437),(359,9335065925574481616948),(360,122113314174702018139258909),(365,594278926672815756613399027847),(375,262462633392378466706752110620),(382,1153060604975915181),(383,9298023806544798646436),(387,1819512527936544812),(394,106115691282594),(396,10920981424784978264100),(404,1860038328989302809),(406,170428463489065),(408,1540284404713701401),(412,292766964685078548),(415,9445818439365111021713),(418,80273342496835),(419,2804229396311381688324),(420,188022797295683),(421,14094852756718811095065),(422,11806353092076257116189),(423,887298196832829572),(424,896305396087570564),(428,1459208065542299652),(429,1459212463857246212),(430,1013428677710029001),(437,954875284611965060),(446,2535563670948496279326200072478766),(448,13826056326),(452,9335097444174803566724),(455,810709512020885556),(458,10330469431197724491796),(460,240180014953599021312559521812),(463,871608923411475771952847912968),(465,633898146602654639371088044201),(468,65289669037080275546341511),(472,15053020595190753755202),(474,923326993851793540),(476,18777495598732707710884520403124232238),(477,932334193106534532),(479,15237479030928221741094),(480,986377388634980484),(481,4612181471567513575497),(482,119861063303365),(485,7708226811039982178460666365280333),(493,633901772974109457307273543840),(498,1062184593820167800035664404501),(499,13577312602189103489072),(500,14094897806459651350560),(502,1860048774350102601),(504,1153060607593291957),(505,127556839186565),(509,77379554463060768196919446),(510,14966907014),(539,1612476690067021831),(541,154484739457046),(543,29319919505398867809607712),(548,188022797295635),(550,227055459876902),(554,51681408991279),(558,96718677692073663508422681),(562,8117526769666905809044),(565,436896996973256726),(567,3210102804130436554759),(570,77379554490089514330595529),(582,756688305986535445),(583,1891562427138105370),(585,127555161366691),(586,1139534413736353945),(587,9445777924012371411096),(593,16980517052),(604,1153027620096835617),(610,9335065932723455115348),(612,549492486692151321),(613,138553499295956),(615,139104395919561),(628,563003284097769510),(629,83569393803297),(637,1153027619291398207),(639,4058720597062372016160),(647,16980386005),(648,1153060607324815541),(649,140751784026265),(661,11806208975237974040597),(671,139104395534500),(679,4612194965321817595929),(684,210019539722353),(685,9445746381770938744994),(689,1639371844329504812),(690,1639378441399271468),(694,633901773564580923995707678889),(696,9445872482560505036960),(697,1135039063399170220),(702,140753663238297),(705,16040706222),(710,118761551667348),(714,72846340934460285912645768),(718,77380587593333180468789408),(724,4612194960923569913904),(725,10330613552982870097937),(734,12987070831176628568093),(750,1085491220154228896),(759,12544348973408069525524),(760,139104395886792),(764,227057339187262),(766,1139516821416157346),(770,1139543211977023664),(778,1153045212618424485),(779,1751936540138848260),(780,69287733488148979809861342941117825030),(781,1787965337157812228),(782,4612100396326377136148),(783,1751958533056086060),(784,1823994134176776196),(785,1842008532686258180),(786,1157563654847406216),(787,13208377720714375536681),(788,1387155418836803613),(789,423386198627917846),(790,562996686222671901),(791,3547445),(792,227055459901478),(793,1769972931565568044),(794,12987016787981905879113),(795,1044928033221836824),(796,32039670540121858879045636),(797,3318031),(798,3514641),(799,3547409),(800,14352044320389790793794),(801,8032705744873831707113114852130845),(803,1873550777609060432),(806,3449113),(808,3514649),(809,3547417),(810,15827743311141397766173),(811,3219739),(813,1535779155818987593),(814,1153027618216861745),(815,3547421),(816,13490266245),(818,14020606428656821870645),(820,17614238560735380151456110419145769004),(821,435612606275438937280907693534607654928390),(824,3449129),(825,3481897),(827,3547433),(828,14794766178158820032578),(829,14942340130748496445506),(830,1783483730447679532),(831,508958440778514505),(832,1819512527466643500),(833,1842030525603495980),(834,126035128804232467466305562),(839,2213847997219260776468),(840,3579082729299831734292),(843,9445602263832808669337),(844,309519165997544756919495245870),(846,3137847),(849,3547447),(850,15939599230481038295078),(851,468422195505774599),(857,3547457),(858,468422194901622809),(859,117111478493331),(860,3318085),(861,76170591758970140204040388),(863,1544791851490852902),(866,4169356013961335676936),(867,1481734860644696132),(868,2941257),(869,1612459097880666159),(870,972888033719779464),(871,12950091770787864870978),(872,14610298737421724516418),(873,37783433305411992103944221),(874,80273342496875),(875,756685010740740136),(876,900800198816596040),(877,954843394345042004),(879,12147916861),(880,1860038328989589566),(882,262463237744553761984097738756),(884,2810153),(886,210015110438974),(888,115465624150921100235620390),(890,864771401797632064),(891,1134987379439861884),(892,3579078225700204052500),(893,119688268305299409180672066),(894,3579082729299831341076),(895,8301940149613870915732),(896,1080944183911415920),(899,10367579129515149434912),(901,29319845686888028388589600),(902,80273342496854),(904,549501283255115849),(906,3449191),(907,1860048775491076134),(908,56494339979131811446129347815173931014),(911,33853944681730844303654916),(913,684627416702812184),(916,462804790350056340991316879557594156417028),(917,3481969),(918,1008886589873487968),(921,9335065917328211648672),(922,810728206269186100),(923,657604719426961424),(924,138542827675701),(925,170981642190910),(926,1139534415280119956),(927,8560262142083443261573),(928,4169401060404111065105),(930,15385147560759206117436),(931,1724930340168384534),(936,900799097895395409),(937,12148088980),(945,7969754636150751002757),(946,7859069664260307075112),(950,68725181423645),(951,900818887359651892),(956,29319919527907518755242016),(960,9445818463007429492910),(965,70125667467947571225632921),(966,131953475838004),(972,10367565622564222451734),(975,10921089541962360733732),(981,98964435640381),(987,563001636306821145),(990,139103322153161),(992,815235655193903188),(994,118761551700173),(996,508958439100555305),(998,11843201526082977316871),(999,4612068860683960623152),(1001,1153060609002791125),(1003,900803494062653461),(1005,37480722203628425615786028),(1007,7416460411876467294344),(1009,1139534413736255650),(1010,9445813935764879048720),(1012,77379812613877415105822880),(1017,106389641527147772022104089),(1023,4501514512425909108806),(1028,7047444454062500708488),(1034,1387212592636117012),(1037,981897982156275784),(1038,1013416029299327124),(1044,170428463538214),(1048,4787223102074492302465210748575782),(1049,117110136406169),(1050,99136086640987943144554504),(1052,10330307299411780313096),(1054,27808430103891370167140360),(1055,210014908981327),(1056,1080947480969519125),(1057,210013231210558),(1059,123314603042287727034376258),(1061,10330320812410021150725),(1066,33853944816841031409844268),(1072,29319919527919615060738068),(1077,76171182117828694065610884),(1081,210014103412795),(1085,3210102804131241861142),(1087,210015110439006),(1089,1540282755446358089),(1090,1540284404713799759),(1091,210015110283326),(1092,1540282755446382614),(1093,114860497212369227316109380),(1094,1445707163271503934),(1095,28412966809682178847457300),(1096,28412966809682178847457288),(1097,1387155418501259289),(1098,3383639),(1099,1085491218744074273),(1100,3383607),(1101,2287567419519688425480),(1102,2287634973514098982932),(1103,3136225744846726570006),(1104,3416445),(1105,3121505),(1106,9445746396616224137249),(1107,37783433354953239219109920),(1108,51509734935509093607014656500949893124),(1109,1261055726567235604),(1110,210014909112382),(1111,140754468872412),(1112,139103322054849),(1113,5192853998051396081280279746183220),(1114,9335047913926496157736),(1115,170432557203478),(1116,11806479219254303899693),(1117,1013432525396541492),(1118,144295842228706910723218198822562061033492),(1119,1531274456680013844),(1120,3383679),(1121,3137917),(1122,84122774044758),(1123,972894630990479493),(1124,3121521),(1125,309521886228302930912586989648),(1126,11363464594523139842073),(1127,11363568183911840456729),(1128,262469585601320995709004226580),(1129,1085497816552276052),(1130,1067469668241768532),(1131,141304223498304),(1132,141295566454848),(1133,1134995625105686592),(1134,1013428673683046536),(1135,972883632652992648),(1136,977380080823631924),(1137,977386677893398592),(1138,119307279958088),(1139,119302649348120),(1140,119307280056392),(1141,119303454654488),(1142,990910679572979865),(1143,140751985516713),(1144,756658066396815385),(1145,954809304853258265),(1146,53332555776085),(1147,4612194978517433884692),(1148,3137889),(1149,1724931989905735712),(1150,1544781406935744532),(1151,3121461),(1152,7969682573058013659200),(1153,9298239956233342033961),(1154,1616840100485341206),(1155,3210116310531943342105),(1156,3416405),(1157,860289795288826018),(1158,15385395272484083482706),(1159,139104395993301),(1160,8560262144832222838920),(1161,129755862565033),(1162,12654903335411828523040),(1163,29319919527919614859722784),(1164,3514721),(1165,12987070831177568067609),(1166,1445708813008764960),(1167,1139534415614607388),(1168,3449173),(1169,14094852763866106617878),(1170,32039744336098754359009305),(1171,210014908956737),(1172,3137857),(1173,18135842811238431282331656),(1174,2629943),(1175,292761466791313440),(1176,99517144965267),(1177,689132662241525788),(1178,869296994543542434),(1179,977380085454143540),(1180,1387155418031357977),(1181,7379386762146062336052),(1182,851282595832701090),(1183,508963938806251558),(1184,1153060609002537053),(1185,9297848145814540156980),(1186,262463237855265752723526688774),(1187,756683909819277361),(1188,8855126288044705611828),(1189,262470492037476332793191841836),(1190,2292093038966997062968499383730193),(1191,8265100695865148883040),(1192,89464347790445215167488017),(1193,105015844151461),(1194,3416373),(1195,3579060196456140087321),(1196,4612068869480053645341),(1197,25692699239112873404039188),(1198,77380144848956864553451688),(1199,119307279974472),(1200,1153027618216861757),(1201,29319661241973535297241117),(1202,905316444572688534),(1203,3514709),(1204,6641553030194527731764),(1205,7822144650911939199040),(1206,725163659089330240),(1207,8892375584755768656008),(1208,139104395624616),(1209,11806425167262682431505),(1210,3383655),(1211,1396163716596441095),(1212,138553499295951),(1213,140753663361193),(1214,77379554463061318557016224),(1215,14094852755069543628822),(1216,436896997510225961),(1217,8892235973167320187016),(1218,77380587377129060528570528),(1219,37783433305389451108917273),(1220,1391681012522254396),(1221,14020088513049064284205),(1222,1157472387328286749),(1223,118761551634580),(1224,7969898747490334834833),(1225,15570149413),(1226,1139531116745236676),(1227,106389051217826614903808017),(1228,7969898751338826875025),(1229,1711489367120257146),(1230,118761551200389),(1231,4612100385331260833830),(1232,127557376254148),(1233,170428664791078),(1234,1855518784765788192),(1235,292766964483670048),(1236,3121473),(1237,563000535318757408),(1238,2629929),(1239,72543408178985816348983408),(1240,127557644656804),(1241,37783433305389451108974621),(1242,1387154318989631508),(1243,14295834772),(1244,9445818439365111021737),(1245,15839592485),(1246,3449175),(1247,4612077878329515515969),(1248,1724930340168548422),(1249,3449161),(1250,549490835746865190),(1251,900803498021822473),(1252,12987016787981905371153),(1253,1711498158918287452),(1254,1135039063063625924),(1255,76171182140357687318487176),(1256,1139514621721690274),(1257,10957874947021486030896),(1258,810683670544523289),(1259,262470492295739760873408970758),(1260,4612122919272450531357),(1261,1589839396126556220),(1262,37783433305410893599178784),(1263,10330613578272711319569),(1264,169328817643556),(1265,103366241132713),(1266,12581147876616525348872),(1267,8560081976655388745861),(1268,170428463489062),(1269,1062977070241095893),(1270,4501442454832206561312),(1271,1724931989905834064),(1272,1715923140913831958),(1273,3514711),(1274,1139543212446916821),(1275,28412966665566990771601428),(1276,4612122915425703477313),(1277,170428664815654),(1278,123314344747336099095494722),(1279,12544222866021097578525),(1280,12544830895402173243474),(1281,208915598639164),(1282,1135039063399170237),(1283,1589806406750928928),(1284,139104395894953),(1285,1139543211171455129),(1286,37783433354950489835978772),(1287,1540282755446382662),(1288,19647332235247982129479712),(1289,19647332235247982129446932),(1290,140751783927961),(1291,37783433305411993916112928),(1292,1544788004811014176),(1293,140751784190121),(1294,954831846989602900),(1295,37783433354935644885319712),(1296,8560158537849188262024),(1297,123708011520153),(1298,3468379737511440990233),(1299,14020088513050473668653),(1300,3121433),(1301,10330505459994743455761),(1302,2695465),(1303,12618969113984703447062),(1304,1008859097451700277),(1305,98961750958101),(1306,1153060607324856501),(1307,70123748632721698671206420),(1308,114860497212360430753120276),(1309,1153060609002840277),(1310,4612100396326712680473),(1311,15385147574503101579341),(1312,277331515939624790701357154348),(1313,1139527817472057497),(1314,99136086609449551411879944),(1315,99136086609449551411879961),(1316,15385629461314980773957),(1317,4612122919274463871008),(1318,13209264933140643168294),(1319,15200680126069894455316),(1320,869298644079460514),(1321,1711436584052219964),(1322,468422194700296217),(1323,77379554490089514330611913),(1324,26296424243128442590273556),(1325,140753059356825),(1326,127558450086081),(1327,169878908977190),(1328,231996580512209642867168460056281663263865630634426374),(1329,1080925488924532757),(1330,105559626096665),(1331,3481929),(1332,2695449),(1333,115465624150921100235685950),(1334,1481701871268823048),(1335,77380587557297238369304789),(1336,756683907134595081),(1337,29319845686869884097691656),(1338,9445746396616224022561),(1339,131954817966121),(1340,3579082729299831365652),(1341,12544222866021097775172),(1342,1134975282328608853),(1343,131954818482281),(1344,102767992384756315276853268),(1345,2810165),(1346,257506036793998641153001570312),(1347,2398355985747843219478),(1348,3210116313278843133972),(1349,12986944724889839869981),(1350,17181515929),(1351,3210102802481169088534),(1352,981901280825409620),(1353,139103322054825),(1354,27808430166941764950343700),(1355,1540278906215882774),(1356,169878909001766),(1357,15385147574503235821645),(1358,1261030437799796743),(1359,8892375571561427640456),(1360,96768366002340),(1361,19647332235236435579535368),(1362,47833655091225),(1363,9335137974922786513058),(1364,3579082729299630407712),(1365,1540284404713824326),(1366,12986944719391476154397),(1367,106113677312016),(1368,47283362570293),(1369,170427859386390),(1370,118761550749717),(1371,15200680120022714261529),(1372,127557644353669),(1373,1540278906014556182),(1374,10330415389651463372805),(1375,4611978786491584528416),(1376,37781330218939061262090262),(1377,170434436153382),(1378,1544788004810915872),(1379,29319919505397767626555414),(1381,990910679572709509),(1382,120960776315081),(1383,92365487071272),(1384,810716658913746996),(1388,47834259144711),(1389,2941225),(1390,72845455238512379174199438),(1391,140753059258521),(1393,1153032016800055320),(1394,905316444572688532),(1395,11806208974137992675345),(1396,1400667318371532822),(1397,140753059455129),(1398,810701263603138593),(1399,138551351550127),(1401,2398355979149968146454),(1402,15570935972),(1403,10957834394281592782856),(1404,139103322153108),(1405,197366699671590),(1406,13614165527149926465544),(1407,1008859097451470873),(1408,1008875042450874421),(1409,3394592769464282062868),(1410,4612068869480053448724),(1411,37783433282890147018801172),(1412,4612235505416387600413),(1413,1337586683192967176),(1415,89464347903039054343880729),(1416,7969880736940317376645),(1417,17181638857),(1418,468422195505913918),(1419,15237506058023544078358),(1420,77378373754332164943773841),(1421,12544348967910376710164),(1422,12544348967910376710169),(1423,1139534415280120004),(1424,139103322153156),(1425,1153027620096721041),(1426,4612068869479717904404),(1427,210014909112414),(1428,71286747986509816996559848368960094228),(1429,34156213156235533949059120),(1431,3137895),(1432,3468402264857574031380),(1433,1860038328989302806),(1434,1612356293946572838),(1435,4612068869479717904409),(1437,2109568691251538281200733216997384),(1438,4095582550115855319084),(1439,14094924823110083133478),(1440,15237479030928221741097),(1441,34156213174255431224524838),(1442,309519165886850777280309231657),(1444,14647106643978392584196),(1446,972877036053012613),(1447,11806353092076256960529),(1448,10330568516986596392967),(1449,14020088513048594579485),(1450,1013432524188377234),(1451,15637700680),(1452,77380587521266241387438240),(1453,9445818439364976591008),(1454,3481959),(1455,138554102481008),(1456,77380144799411771631329440),(1457,1049455268926750792),(1458,1049457474728665236),(1460,972865490711134341),(1462,140754468872380),(1463,131955623321684),(1464,131954818023495),(1465,972894630655205529),(1467,17181843672),(1468,1062977067489263784),(1470,9445746397715736297553),(1471,176478999003198),(1472,34155622684767196247490577),(1473,1080943079768596521),(1474,8855121781692070961176),(1476,4612077878328240087060),(1477,4612077878328240087065),(1478,8855337954475728314409),(1479,9445746381770133438626),(1481,1139516821281816738),(1482,12544348966810663952413),(1483,972894627433619589),(1484,972894628239057029),(1486,8855301925678172479529),(1488,436899197338763296),(1489,210015110414398),(1490,16175079625),(1491,1135017062092513341),(1492,9445818439364506919072),(1493,139101174407316),(1494,170430141284371),(1495,170428463259667),(1496,140752589234329),(1497,1585320401255530525),(1499,1612345847780524073),(1500,11806208975237504303121),(1502,13208364209916231737417),(1504,210027525054511),(1506,32039854985043497655459884),(1507,10330505466592283009046),(1508,12987070831176964505632),(1509,208924121587772),(1510,208915598762076),(1511,1711436584052031547),(1512,210014908588079),(1513,4612172460519766794272),(1514,129755862343813),(1516,1720443784716361815),(1517,1711436584052072507),(1518,10330559509787811454981),(1519,869298644079050780),(1521,25636462686),(1522,25636356155),(1523,99135754491495030974652441),(1524,1441220604597854240),(1525,108312969494662),(1526,10920940888539839766533),(1527,76170185763930494244798588),(1529,10367538570177045381128),(1530,210014103388219),(1531,170428664791062),(1532,14905446628855839596585),(1533,119860593524822),(1534,257511175503540295367743766536),(1535,972894630990749843),(1536,1724914395572043808),(1537,123708548489385),(1540,1333122667058069512),(1541,77380144799411771899814089),(1542,116560313360519),(1544,4612122919274463854624),(1545,2941239),(1546,197366498344998),(1547,14942340134597927993410),(1548,14610298741271156064322),(1550,16980517084),(1551,15827450544176243048456),(1552,12987070831177568362525),(1553,12617949347),(1554,9445633791779783901200),(1555,9445687834975312445456),(1556,1540278906820042774),(1557,292766964685078550),(1558,2398355979150169473046),(1560,972894630655205523),(1561,15089828501747421822980),(1562,29319919527918515347783700),(1563,15384998935374231478297),(1564,4501501003276764282912),(1565,210015110414430),(1567,170428664791087),(1568,170427657928711),(1569,51509734935509093607023667548965191684),(1570,1044931332160127112),(1571,12987016787982040137801),(1572,132505648308417),(1573,140753663336649),(1574,756673463116800040),(1575,9445746394416597770400),(1576,4612194984565888745552),(1577,7969898762884168753285),(1578,756688860172288040),(1579,524947029589566521212081873028),(1581,188574432346174),(1582,119859452272786),(1583,1540298698834763798),(1584,29319919527919614859411478),(1585,7969808679346279424133),(1586,65288193085858804795580456),(1587,972865490711019655),(1588,118757524643975),(1589,1612350795582922825),(1590,210014304976958),(1592,279807698175895011507852148768),(1593,139102718009525),(1594,972865490711117959),(1595,37178048044889095121666070),(1596,1855536379099578448),(1598,13577600837514064396392),(1600,14130714927699797540944),(1601,123709823819977),(1602,4169356013961335742481),(1603,15200585535083281694728),(1604,170430141087763),(1606,4169356020560083337238),(1607,6287809440369762416709180925820934),(1608,117110136447129),(1609,1540278906820018201),(1610,11363757328498918924308),(1611,4612181467719021535264),(1612,170428664815638),(1613,169328817643540),(1614,8302034753247350628512),(1615,120960776315013),(1616,1387190602873348146),(1617,15089819494550180372486),(1618,981897982155882520),(1619,10330415389651731947542),(1620,106113677393944),(1621,210015110283329),(1623,1860038328989499417),(1624,3210116313278843166745),(1625,1535760461839351828),(1626,4612122918174616723516),(1627,127558449897625),(1628,1544788004341030934),(1630,77380144799410672119685280),(1631,139102986444981),(1633,1008890439305035872),(1634,11806208975238779346969),(1637,139104396050596),(1638,17181712585),(1639,1396163717603172377),(1640,1080973868241920017),(1641,1013428673683030152),(1642,761196308224704647),(1643,15385134050510213890067),(1644,111225344864159680946511889),(1645,210014909112385),(1646,9445872482559229968537),(1647,11363577191111095369757),(1648,1067452079008948356),(1649,972883632652992660),(1651,10330361342607443001351),(1652,123705326993544),(1656,1387177408263856148),(1657,17181638825),(1658,210014103625815),(1662,309519165886850778929576673321),(1663,117111143178393),(1664,8560262144832692625606),(1665,262472003526792244406432153644),(1666,1720443784515035223),(1667,1585320401457225760),(1670,139104395993308),(1671,3468379744108309430294),(1672,1013428673682931735),(1673,3579060208550566739990),(1674,170982246301761),(1675,3579060210199834181654),(1676,119311306506264),(1678,1157541660789178452),(1679,1153060609002578101),(1680,1153027620096835737),(1681,1044951675205755044),(1682,262463237744553761983627837444),(1683,70123748740809741008863317),(1684,119302783664152),(1685,905320293467455641),(1686,9298059812248247607377),(1688,462801633109047799366691630839095225655302),(1689,72846488539933675269521582),(1690,111225344864159682557190192),(1692,89464680084053315413131272),(1693,3468379745756368805908),(1695,1008926177124515936),(1696,262470492037476332790507159556),(1697,122113314174702019414401056),(1699,1612349146717904934),(1700,15238406781248693649430),(1701,15976740414958694875158),(1702,8187715631),(1703,954809304047886357),(1704,116551789518869),(1705,562997787881807901),(1706,119687567288493311217205314),(1708,210014909087809),(1709,4612194959273362792484),(1713,117110606307481),(1714,11474343214599618478088),(1715,7379260626171318411314),(1716,1139534415548391612),(1718,972877036053012627),(1719,76169742915970285777748092),(1720,33249297354027886348582934),(1721,8783305930102920371699164157222932),(1722,623982535000677781013844230268),(1723,56494056017969720086977076164397555733),(1729,13577312602189237657648),(1733,1134975281522974741),(1734,11363433064927097757716),(1735,170427658084374),(1737,1612349146718060585),(1739,869283249036984348),(1740,981897982156111924),(1742,1135026966690889852),(1743,9298172442926567202940),(1745,106113677393948),(1747,98966247743509),(1748,16174653609),(1752,783719255103447177),(1753,981897982156013608),(1756,14905446628856040955950),(1757,1135006070466060309),(1758,756673461237555240),(1759,648554082684076057),(1760,1540278906820042759),(1761,12148039828),(1762,88520954478620),(1763,88520953921552),(1764,1085478022457639057),(1765,7969898772232433639560),(1766,9445746397715199426713),(1767,119860593524764),(1769,1013420428419604630),(1770,8560194570494699405457),(1771,83568588398613),(1772,103672030422818775051436057),(1774,1085464278562291848),(1775,132506252026009),(1777,32039854985043498058162180),(1778,1720442135448633391),(1779,945894393044345653131880243262),(1781,4169356013962476527624),(1782,14094753691269427855407),(1783,45943793214225388692480024),(1785,140752589496489),(1786,279807698175895011505704534033),(1787,770030744179842629739735072788),(1789,3579060210200840740884),(1790,4612194982364583542822),(1792,1544796801575141414),(1794,140750978621593),(1796,1013428674756812935),(1797,132506722246872),(1798,132506252411049),(1799,9297920205609078169724),(1801,228702579736598),(1802,2150175607069896720337864199553028),(1804,3023169),(1805,1157564208025936036),(1806,1139521218791415961),(1807,240186060320440743421431431188),(1808,139104395919529),(1809,1044951675205755049),(1810,116561655799977),(1811,109963310866517),(1814,309514329408786528776199782420),(1815,76171182117822646281805988),(1816,9298240004617022185636),(1818,1661864000788758560),(1819,436896998315532313),(1821,8855126289145694027888),(1823,1134991228871409788),(1824,8560262138234817020038),(1828,71945804071843358302318007261224648710),(1831,76166901811093623986864150),(1832,864775251229179968),(1833,60450903049600939258773529),(1835,67704458133929598107951157),(1836,34155991718737758717657096),(1837,7084112722092349718581),(1838,11879637126),(1839,1044928033289470086),(1842,864759853636649013),(1845,8855000166912361930802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2590470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22aa564c10f069d 0x16cc33f4ad382ce 0x11f422f467f8e22 0x59c3dc471186c2) (w 0x2b5e0df871695ab 0xc1a570cc230f85 0x2bc6193832104ba 0xd261a484491865)) (q (w 0x2af2425c0611095 0x22540c84abd80c2 0x95c19341919182 0x1ec36c42e185c2) (w 0x11961b08464961b 0x211a596c1610681 0x127e27a84f1093e 0x26ba423c57719e9))) (q (q (w 0x8c07249af81e2 0x22c2a283ae9673 0x2d225a3c36108fa 0x36e45784b498212) (w 0x41c6534af18cf6 0x9de30382769697 0x149a5b3c0890fbd 0x11c2233c5b708ce)) (q (w 0x2dae44a8b330a42 0xfd41c08a430029 0x22c5a389950756 0x1fba521c36108fa) (w 0x1341d34b47830a 0x2d246204b75875e 0xc14183867d0c42 0x4141bd8470860b)))) (q (q (q (w 0x2c5c159852c820b 0x23046f3467d92ea 0x1d9a5bdc57712ea 0x187c3434a2b9456) (w 0x304c15b461f84ce 0x1182233c5bb08ce 0x32e462f45e58bca 0x132626c81070992)) (q (w 0x2fe418382911421 0x1ec71d429184ae 0x31a44d78135025e 0xf1422f468782f6) (w 0x2e464da8450970f 0x2e6e25882eb142d 0x12940724b9f82ce 0x1cc30d86d10df6))) (q (q (w 0x21dc3058880976b 0x17dc2c580ae9777 0x1a3431788c10e9e 0x172414782a10672) (w 0x18bc024829e8673 0x34d25dfc28f0d46 0x26ec0ee4bc38a72 0xf442b149bb8ce6)) (q (w 0x2f86178827c97af 0x2fc65d48b5b171e 0x2ca632889671651 0x2e5606f8cb31729) (w 0x30160d0835712b5 0x175c0a4856105dd 0x128424785db08a2 0x10f20a4c5c90882))))) (q (q (q (q (w 0xbbe1db83bd0fa6 0x10f2247c4bd1906 0x12f41db83bd1a1a 0x165e70c85968fa7) (w 0x15dc132830b064a 0x10c4411886d0eea 0x1f4c2f4855d0806 0xbbc46947d3897a)) (q (w 0x174c1db83bd087a 0x15dc2cb832285df 0x1dcc431830b04ca 0xbbc218848f1042) (w 0xb342ae87d30006 0x100c0b085ed0bd2 0x14240c181850a0a 0xc40742ef897a))) (q (q (w 0x2132247c80d0647 0x1ec225ec77300d2 0xc3ea459781a2 0xc54847d38fb2) (w 0x8422b48d397f6 0x1c3c32980d7024a 0x47a603c7051212 0x2ebc3118123003a)) (q (w 0x1aa435688990c9a 0x1da4043880a8c9b 0x2040878736981f 0x43c5864737810e) (w 0x4bc63a87370ee2 0xbcc0a04737826a 0x7fc102828a8283 0x816174829a83ff)))) (q (q (q (w 0xec2145c1b31571 0x8431c429b893a 0x49422b84510072 0x1c842b24039823e) (w 0x17c443245658d06 0x2c3626c867e8c73 0x1eba2fcc5f90d51 0x13744414c1b93b2)) (q (w 0xbc4e74c23888e 0x166420c8776805f 0xecc1eb8d32985f 0x29661478a5887af) (w 0x255444a88cf1851 0x3441ca864b0c92 0x12d42208a94919f 0x25be2a4896e9867))) (q (q (w 0x14ec28d8ce10a29 0x1f4e28787d2987b 0x1772249c2810925 0xd7c2b94c4182c2) (w 0xbfa62cc51b0a2e 0xbfe104819903fa 0x7bc72f80850519 0x66c0cc801303fa)) (q (w 0x1f02101c5430406 0x4c15782ff0006 0x19aa146c7d90332 0x27ec5d6832d038a) (w 0x1d3c35986a30c5e 0xc2c2e4828f0bb2 0x15742b387eb05be 0x1f2c0cc853b0a2e)))))) (q (q (q (q (q (w 0xa3439a87d90dea 0xbfe00b800d0026 0x1d7437842038406 0x14d434f86a316ba) (w 0x80c36b81bf065a 0x1cd437a85770616 0x5c0068013051a 0x80e3c182ff0fce)) (q (w 0x1f42146c6cf09c1 0x38400342ff9362 0x4ba003c28f019a 0x1e0c101817d01f6) (w 0xa6400680170896 0x66429e89b089c3 0x3400b870c8cd7 0x325400d46cf8026))) (q (q (w 0x4c00680170182 0x317c47f82c898bf 0x6fc64781de91ff 0x1efa3e5c7e10f96) (w 0x2f943e587e18a86 0x230433984370892 0x1a4c44c889512ea 0x1b5a21bc5310d1a)) (q (w 0xc0c3f381ed0f92 0xb3419e859d0686 0x180c52d84370542 0xa3c26c88ff0fd6) (w 0x3400b80130036 0x4cc02a812f0182 0x10de3c1820308fe 0x7b444c832d0dad)))) (q (q (q (w 0xcf41a1868d0606 0x32dc3f5830118be 0x10dc3ee87d30c1e 0x7f423f812f0266) (w 0x824009800d002e 0x1e0c0be828f0532 0x2c343f341ed8406 0x32dc31b84930fba)) (q (w 0x1f82104c2030f06 0xa3c1b98201037e 0x7b407e8b570a62 0x19fc17f41ed8d9e) (w 0x1f7430684d90fce 0x6640f68cb714b6 0x7b636782030f06 0x2a342a0860d18b1))) (q (q (w 0x7f454783730fa2 0xa3c10187830332 0xbfe0df84410006 0x14d426c87170db9) (w 0x183406087e708a2 0x12a422085c7025e 0x80c3c18cb70fba 0x1b62180c0030fd6)) (q (w 0x1f741808487016a 0x4c0068017196e 0xc3f582030f06 0x2d43f54301837e) (w 0x121427044378006 0x1f5436b82ff01fa 0x4c006878303da 0x1f72270c6cf002e))))) (q (q (q (q (w 0x3436c84e1086e 0x7b43ea80170026 0x3f418085410d9e 0x3400b86d705fe) (w 0x80c3c1817d0026 0x7b636781ed0faa 0x1b3c0f685430411 0x82620a85bc83db)) (q (w 0x2b8217fc60d0af9 0x1f62180c7c305f2 0x20cc3ea87a11712 0x66415780c10fd6) (w 0x1f0c1808ae1059a 0x7b63c1820303da 0x34d2101c19915e9 0x80c2b944379c6a))) (q (q (w 0x2c3438644e18a2e 0x1676009800d002e 0x7f60cc81fd09c1 0x13863e180f50561) (w 0x1a622dec30f17e9 0x15040fe46378622 0x1f442c285d30d9f 0xc38647838b3a)) (q (w 0x5c2a089b10faa 0x1f2e0cc8013001a 0x1e0c3f5859d0fa2 0x1b3e3e586ce8b3b) (w 0x324a3c1c60f1be5 0x1f4c3ee47cb9506 0x1ad43ec459d8b3a 0x16740fe85430dae)))) (q (q (q (w 0x1b3c36c853303da 0x5c009800d0b0a 0xc9c17287a083fb 0xb94270459d82c2) (w 0x66400982cd05be 0x1b3e25d850889c3 0x2b023d0c1991065 0x35c31047dd851e)) (q (w 0x14d456b47e1818e 0x1a8c5ae86a491ff 0x16144e646a58d3e 0x150465b4a83869e) (w 0x2b5e2a089cc9583 0xd3c1da85850ba6 0x15041c44ae183fa 0xa641a78ae10dee))) (q (q (w 0xf0440d81fd039a 0x2b860fe83b50776 0x118c07b808b1b95 0xa6440d8351069e) (w 0xed41dd8ae10dae 0x206c23d81fd0782 0x7f41da83bb0782 0xd3c2c28ad695c3)) (q (w 0x2b844698af59036 0x7f41dd83b50782 0xeec1e08af495c3 0x2bd62e981fd076a) (w 0x13c25abc47b08bd 0x2b4c329870f09b2 0x12643918d3f02ce 0x2dcc58f80c101ea))))))) (q (q (q (q (q (q (w 0x234c23d846316ae 0x2fec1a78af50dee 0xed41dd83c11036 0x3d6570873503fa) (w 0xed45414ae18a66 0x2732541c54303fa 0x2c3469f4af58a86 0x53436d8a830a1e)) (q (w 0x3d457082990daa 0xf041da83bb17f6 0x1ad436b4a8383fa 0x33fc3918a8315c2) (w 0xeec5fd80f5069e 0x1ad60fe83c1076a 0x234c37b84b51b9d 0xeec1da86b50db6))) (q (q (w 0x962469c1fd0782 0x42c08489d70d8e 0x323426f84dd0882 0xdcc0df88d30cfe) (w 0x2a0c36b86b50db6 0xeec5fd83450daa 0x3d40fe83c1076a 0x1cd46a98dce84b3)) (q (w 0x2fec00186f704b2 0x7f41e083b50776 0x16142e98af4868b 0x1ad60fe83b5069e) (w 0x1bdc5868b211a7d 0xeec5fd834f0d6a 0x3d40fe83c1076a 0x1d0a35ac3450db6)))) (q (q (q (w 0x15dc2ed874f1ae6 0x30437b82eb0b92 0x118c58f801b0932 0x2fec1a7847708be) (w 0x7f41e083b50776 0xd1436d82590e6a 0x3d435a86d70a72 0x34fc5868bfa868b)) (q (w 0xf041da83bb068a 0x1aea1a2c0f503fa 0x15dc5de46b588fe 0x13940bf80a08d77) (w 0x1b564d089cc8d8f 0x3c423146d7874e 0x3a4077870c8e6b 0x1ec038870c91a7))) (q (q (w 0x1d403f870c80f7 0x11043e588929343 0x2a0e0ba8ae68f97 0x13da570c2eb1729) (w 0x1e02573c40b095a 0x86e0fd821b0446 0x14523c0c1bf1565 0xc62559c53b0ad2)) (q (w 0xb7c508431984c2 0x6fc1b982009423 0x135c2028ac68403 0xd04110831495eb) (w 0x8860c08b2304fe 0x33ca590c1a90629 0xc41c44b898c1e 0x2e560368c088713))))) (q (q (q (q (w 0xb425dec4c11979 0xc43b14c09819e 0xd6e1e4835a98b3 0x317e1728169064d) (w 0x1cd2637c60b16ed 0x109c4e7436386c6 0x1cd61b28bd5075e 0xa3c0b280d11425)) (q (w 0x32ac1f785f6939f 0x32401f88c1176a 0x2a1c25b86a90046 0x26ac1908a111426) (w 0x273c2e4828f134e 0x1d4a011c2e50616 0x2c425eac8191286 0x2c4664f84630a02))) (q (q (w 0x1aa463dc8990659 0x97c0b4831d18ff 0xc763dd830b0e72 0x2b6e0f08adb1b25) (w 0x31bc44089030aee 0x32dc2988373037e 0x21643be831d105a 0x383c03b80711006)) (q (w 0x15407589430dee 0x5fc099812f16d2 0xc76225850f090a 0x3ac37b886f0222) (w 0x2202645c50f01e2 0x32562878c8d98de 0x31fe1308c7f063d 0xf1463a810f0775)))) (q (q (q (w 0x2c4418e84bb0a02 0x171c437846108c6 0x121464587eb0a86 0x1ce463f45018a1e) (w 0xc2c2808c951006 0x2f54280c50f090a 0x20c2588c44b0a1e 0x28140df85350616)) (q (w 0xab42df858d059a 0x182c2258943090a 0x20642898bbb04c2 0x2c4440184e70a02) (w 0x31d456445018a1e 0x2e64645831d08c6 0x1404416818b10de 0xc76242850f0fd6))) (q (q (w 0x176a280cc170d01 0x15046804147828e 0x20c626c8c108b1b 0x16a24a1cc771871) (w 0x5a45fe4ac98616 0x22cc1674b1180d6 0x5fc23f86010986 0x22ce2428c6e859f)) (q (w 0x15663ac85590681 0x2f5621784251b31 0x1fb413087ab1591 0x304629d88171762) (w 0x364c1268b5d0ab1 0x203c3c6876f168a 0x201c608880512d2 0x2ec43f684e71026)))))) (q (q (q (q (q (w 0x14ec40b85410a62 0x2064167848e8ab3 0x1d722acc559059f 0x1bb449f8b450512) (w 0x22cc40b853504c2 0x1fb40df8813100e 0x2014185880f1762 0xa261678559196e)) (q (w 0x6fc29a8d471345 0xd8456b42cf8aee 0xf34681435d86ba 0x16642c982bf08e6) (w 0x4cc126826d01fa 0x6240428a2703ea 0x1da42db81b70386 0x1dbc66c86bb0a5a))) (q (q (w 0x534406835d1016 0x172440988070f86 0x26f43aa88a10aee 0x121440787590e56) (w 0x1c5416787ed0a86 0x1bb43ae86a30eae 0x201430088190616 0xa2430588170c1e)) (q (w 0x9343d585a8857f 0x202c04581b703ea 0x1c5416787ed0a66 0x1bb43ae86a30eae) (w 0x201430088190616 0x11ce30588170c1e 0x140c37f80bb01f5 0x16e4297836d075a)))) (q (q (q (w 0x22c6888577057a 0x1d5c38a82cf0fda 0xc2c376875d0d46 0xd7423988171032) (w 0xafc299880b0cc2 0x1c5416787ed0a86 0x1bb43ae87570d46 0x182c40b84850616)) (q (w 0x180440c860f100a 0x92410642898512 0xaf619188188493 0x14d470086a5145d) (w 0x180c58942bf837e 0x202c15e881911c2 0xc2c0df893e8647 0x20143f684738a6a))) (q (q (w 0x143c40884d90646 0xc8e15e880d1032 0x203a297c5ff1895 0x206429788170646) (w 0xc8e15e880d1016 0x20141038a430f0d 0x1ef440c42078c06 0x14be40582bd101a)) (q (w 0xc8c40c88e11c41 0x81c50d4559857a 0x14bc40885590f1a 0x2034191854d101e) (w 0x81e40c880b057a 0x205a15ecb0d102d 0x123c1038b0d1412 0x25c415e43239032))))) (q (q (q (q (w 0x81e40c82070646 0x16cc4a58355089d 0x242446088ad17ea 0x97412a87050e06) (w 0x2e842998c7109ee 0x10542bb84ff09b6 0xc8e16684a2857b 0x3da103c207101d)) (q (w 0x1c54526452f8012 0x10b46cc45598d46 0x99464245a98846 0x2064287848e8d77) (w 0x202a103c2071022 0x1e1c3f68541154a 0x123e2a1880f0512 0x20342208dd91925))) (q (q (w 0x1e0c3b785c708ee 0xa243c382070c1e 0x2aca37fc48f101e 0x177445d871586be) (w 0x98c4dd476f830a 0x31443b486e30aba 0x12642018433089e 0x1b5c64e850b06a6)) (q (w 0xafc1b6818509a2 0x14d44068a550882 0x174c3b7881706ba 0x12040df8107040e) (w 0x183c2478aa51016 0x203c14487870fda 0x89c124448f8dfe 0x92616285af0b5a)))) (q (q (q (w 0x160e2d282730b05 0xba371c27f13cd 0x6bc28b851b07c2 0x1c0c4608b26805f) (w 0x81c2e486350dff 0x81c2e486fe8edf 0x291c364852c8f87 0x14ec52d46c98a6e)) (q (w 0x106c37f84f2915b 0x61c3d287690962 0x1bfe10385c902c2 0x1e9425484410171) (w 0x30407a80eb101a 0x2da40978c0f00ee 0x1e9205cc80b0266 0x3d620d84f302d6))) (q (q (w 0x1bf440680f10279 0x3d460781350182 0x1bfc05c80fd0f86 0xbfc40b880f09b2) (w 0x2e6103880b090e 0x12c4406893308c9 0x202c05c84990952 0x183462540b9840e)) (q (w 0x4f6254886081eb 0x1e1c3d28da702ce 0x12a44ed84ec88cb 0x1d3c6a5874289e7) (w 0x1bfe13189508dfb 0x41c15fc4d9057d 0x160e2c185ae90c3 0x17dc3ae85590ead)))))))) (q (q (q (q (q (q (q (w 0x2e443087868ab3 0x81c40b880f0786 0x24fe3068b769177 0x24fc3c648bb9176) (w 0x14d440b48bb9176 0x22ec29885c70c1a 0xcc42908a2e9177 0x1d5c08386a3137a)) (q (w 0x136468287870eba 0x1e34299880f0172 0x2d5a05cc585040e 0xd8448989cd07c6) (w 0xf0c0a6880b101a 0x2e42a1878d101e 0x81c2e988130b0a 0x25ea05cc8bb0fda))) (q (q (w 0x1fb405c88170c1a 0x100c63c40b99176 0x1e942d688950962 0xdcc3c385750662) (w 0x2034470847f0786 0x204c40784d9029a 0xa0430680b9040e 0x136423248bb8a92)) (q (w 0x11964708937101e 0x81a4a8c0b9040e 0x25444b4c80f016a 0x1c0c48d87a492a3) (w 0x1e1c08384d916d6 0x2544406847f101e 0x22ee05c82071176 0x1e1c45d8aa50fd9)))) (q (q (q (w 0x22ee05c880f08fe 0x20323a3c747110d 0x2e423288bb12d2 0x2b443b74465840e) (w 0x205c103880f09b2 0x41c4f8476f88ca 0x1e1c40785d709b2 0x1dbc47089370952)) (q (w 0x81c2e488070d32 0xc3c23288170172 0x24240a448bb8622 0xf9437589bd0e9a) (w 0x203c0838b311112 0x105447089370f0e 0x127426a87c309da 0xc4418782071026))) (q (q (w 0x1e1c1b783308293 0x2034470847f101e 0x26f448c84ed0952 0x136c61d87570eb6) (w 0xf96103857b0812 0xf9418b81491175 0x52605c8465102e 0xf9626c81070e8d)) (q (w 0x1dbc49b880f0f0e 0x2e605c82070292 0x2e605c848f1021 0x5261398b9316d9) (w 0x16e031805b0c35 0x3902031c5670475 0xdc44eb423b86ca 0x1aec405436586ee))))) (q (q (q (q (w 0x2f5420e88170ed2 0x1e1c1ec8d990b52 0x102605c88050512 0x20343d58da7160d) (w 0xa2424c84090976 0x81c05c88050b92 0x81a204c811101e 0x203c38188c1017a)) (q (w 0x12642018aed09ee 0x102605c88050812 0x15dc4ba88c114d5 0x123e20d899688cb) (w 0x5222a5c54b0f15 0x946f141498c0e 0x16a645b8d588af7 0x24230dc35514f5))) (q (q (w 0x10242844225844a 0x3c45cb44098a16 0x46008852e8d77 0xd6e1ce835b0735) (w 0x2e6a297c30b169d 0x26d44ff47698b92 0x2424387862f01be 0x16c45a1476f8e0a)) (q (w 0x1e2e18585770ab2 0x6423e1c30b0649 0x874485419189b2 0x165c3c9421d858a) (w 0x1b4e0b686d28b2f 0xd1a45bc085153d 0xf3e2298451079e 0x22ee28d8ab9069d)))) (q (q (q (w 0x6cc380c3450e01 0x7f43f341b39176 0x82e4d6820a9177 0x23863fc8d3910d9) (w 0x242e3c880030f25 0x24de3fb80030ff1 0x14524a8cb831739 0x18b43d843c5878a)) (q (w 0x18b642d880f10de 0x25a64268d6710b1 0x22024bdc44115c1 0x36ca4cbc8631cd6) (w 0x252a4d6c4bb0982 0xc842ef822d079a 0x8461088bdb064e 0x61417c860907b5))) (q (q (w 0xf6e0688838845b 0x1f9a39bc8e70e6d 0x19a20fec1fd0cd6 0x341c27884f5093a) (w 0xc7c10985d88cd3 0x8dc61d466b85c6 0x26a450147e7910e 0x20e618582e5063e)) (q (w 0x11040838ae90575 0x131626184c49353 0x278a249c4931175 0x5f466a49b585ee) (w 0x11d62608474939b 0x16320a0c3130281 0x152445b458d88f6 0x278e3038b6c916f)))))) (q (q (q (q (q (w 0x29ba0cdc19b1309 0x15442b24985897e 0x6660cc82208acb 0x2dea110c21d0491) (w 0x181c45742498a66 0x18463088bf093cf 0xd721ebc3e107ad 0xdbc57a435d88f6)) (q (w 0x282629b8b9493e3 0x27da513c5331cb1 0x14dc10049f7820e 0x1cde08987368403) (w 0x30ca517c0e11809 0x20c39a4a4781a6 0x1e03980068107 0xeb2108cbcd0421))) (q (q (w 0x22c3ef44838906 0x155c2aa890c8e6b 0x1e7406c88188aab 0x11445e6857a8aaf) (w 0x1c022bdca9b089e 0x122c2ed490d801e 0x26f42364a4d8b96 0x2c9c61c8757022a)) (q (w 0x1d8a236c4d90aee 0xbac4664a6b81de 0x214c0a6884e919b 0x29bc2988e2294df) (w 0x202c648880b109a 0x183c5d3881e94df 0x1fd41308ac90c02 0x207c42c885714de)))) (q (q (q (w 0x29be30786010c16 0x1d0c37e84690e2d 0xb3425a8b451406 0x92c19e87ad171a) (w 0x1564181830b103e 0x21642bb817f0b92 0x6fc459800310ae 0x14c43fa8513109a)) (q (w 0x29bc42785c71762 0x20bc42987d1090a 0x30046ac4a6f9016 0x2ee253dc1650616) (w 0x22646c74a9f82d2 0x41c55cc6491567 0xa3c5594ac9851e 0x3222568c1071567))) (q (q (w 0x24e41e781d11bee 0x184568868d0dba 0x3645648b510242 0x41c220882f10a6) (w 0x2b260838d8e83a3 0x1bac48487d708a1 0x216425481130882 0x5323ebc8510006)) (q (w 0x1f5c649852112d2 0xc220844b10a6 0x41c15c8ac90fea 0x9d41668e528faf) (w 0x1f5c185881f0c1e 0x1f4415b8ac90fea 0x41c00188590882 0x147c62d8c9284eb))))) (q (q (q (q (w 0x389c405451f8a42 0x375213ac275051e 0x8dc296452184fe 0x258415047d78462) (w 0x4b24b0c28f056e 0x138c367412d981a 0x25a660f86948d9f 0x2b2606f87391425)) (q (w 0x23f622088fd1851 0x62c4168ac90f75 0x552564c28f02c2 0x220443288590a66) (w 0x377c18e8dd3105a 0x21bc401887d196e 0x2b44083879c95a3 0x2b46401854310de))) (q (q (w 0x21f429981a31761 0x216256bcddf1102 0x21bc4018ad71ba6 0x155c6fb8c9895d3) (w 0x1e0c4168c031032 0x1e74401884910fa 0x146c0ce893895db 0x36422983530a86)) (q (w 0x1bac0a6862f1212 0x21f461485330de6 0x1e7440188590882 0x2b444328ae915da) (w 0xe44090493990de 0x1e74712855711fa 0x110461486f30ca6 0x25821c8c85910ca)))) (q (q (q (w 0x53441680d911b6 0x1a8c317839102aa 0x2eec1c8cc290de6 0x1e7457688591272) (w 0x21f4432844115d2 0x2b44437880309ce 0xc2c2338d7091b7 0x33cc46c84678cfe)) (q (w 0x23f62bb886f0a66 0x2d7435187590b51 0x21622d4c30b0e36 0x383444088fd06ba) (w 0x200c27388db08ee 0x2b5c432475995a2 0x37cc42c886f063a 0x11041c848db9006))) (q (q (w 0x3f4273887d10ca 0x216446d879d0eb2 0xe4643788031be6 0x200c1c8847719e5) (w 0x15dc29984668723 0x2eec46c875901fa 0x2164437839109ce 0x2ec70486f691b7)) (q (w 0x300c04188191592 0x22c185854d0902 0x219247ec31d10ca 0x236c47e8aed06ba) (w 0x3f41c888d90c16 0x200c273886f0eb2 0xdcc35f88828723 0x1d6622081bf0a6e))))))) (q (q (q (q (q (q (w 0x1b1246dcaa50721 0xe44646825f00d6 0x35b437b46c5890a 0x1df40c48c6318d2) (w 0x1c620c4c4850d8a 0x1d6458a815109ba 0x11040df853706e6 0x11bc43e81091b76)) (q (w 0xe442208819051e 0x2064147830b1c9e 0x62646d879d0312 0x219418e8aa50f39) (w 0x20b40c4c3910312 0x1d660c488588e33 0x6fc44186e903c1 0x14e403584d10dd3))) (q (q (w 0x2204481877d0a12 0xe44216842f07b2 0x2194220817f090a 0x10b64378859063a) (w 0x6fc2bb837315b5 0x2204481877d00d6 0x14c46ce8423084a 0x367c42c85c7085a)) (q (w 0x10b643784850722 0xa8246dcc6f0879 0xb3414780df02b2 0x236c1258b231032) (w 0x1fac42c8189105a 0x1eec1db83bd10de 0x142424c86cf10ca 0x5fc242842d09c6)))) (q (q (q (w 0x2da462b4159951a 0x2cc407e812f11ba 0x73440c80df151a 0x1264268886f0722) (w 0x36743dd84c110ca 0x14346e684e309ca 0xede242817f02b2 0x240a216ca8d011d)) (q (w 0x624374882d0c22 0x154216807710b2 0x13441c881cd0fd6 0x367426088650882) (w 0x14346e684e309ca 0x171c298886f02b2 0x12141db817f169a 0x237408886f6885b))) (q (q (w 0xedc5a6842d0176 0x22fa1dbc17f090a 0x126426880df0cb6 0x21bc43284410f76) (w 0x13946ce84c110b2 0x5642868dcd09c6 0x1c620acc48502fe 0x21640ac82070496)) (q (w 0x2a341db886f0fd6 0x3f439c8c2a82b3 0x139c46c8bbb04c2 0x1bda1dbc1590722) (w 0x2da40518299025a 0x140c2428d9f0866 0x139c46c875902b2 0x112c43783b702b2))))) (q (q (q (q (w 0x2164362877c8147 0x1bdc03b807110de 0x4cc0978b6901d2 0x56446c8485025b) (w 0x9421dbc20709ce 0x946088848518a6 0x10b642c818910dd 0x56427388d904a2)) (q (w 0x140c0518207076e 0x20439f40a382b2 0x1504088810f0dee 0x1214437818910b2) (w 0x139c0ac88d90146 0x1e2c2ae89ba8147 0x1a7c29a81bf04c2 0x21642a0832d04a3))) (q (q (w 0xe44185886f0312 0x5642738bbb11b2 0x22644ba82ce8313 0x9840b083250d52) (w 0x236418583911776 0x81c096815909ce 0x236424280a30312 0x2192051c15909ce)) (q (w 0xd72051c0a3063a 0x2a94437412d974a 0x566051879d0722 0x6260ac812d10b1) (w 0x16d42a082511345 0x6fc2bb85350ab2 0x48a128c3910616 0x222402a84d11882)))) (q (q (q (w 0xdb432889f3075a 0x41c15d89a90d42 0x10c4437830b037e 0x120412888810a8e) (w 0x2194051879d0722 0x1562051c42d0312 0x33320c4c1bf0aee 0x139c051825191b2)) (q (w 0x320a051c15910b2 0x149449141598976 0x8601083ce859f 0x378a1c8c2810681) (w 0xc2c63d43b78792 0xa7c22a8db8885b 0x1a3406680e10c42 0x11041478095085a))) (q (q (w 0x76414e409589b2 0xc2c21686a9012a 0xbfc29b8858812b 0x21f42ab8095105a) (w 0x220405188771092 0xbfc3ce40959032 0x21f429b88d110b2 0x76640c88031092)) (q (w 0x20b4216cdfb0f75 0x21dc401809503b2 0x266204ac8810146 0x14bc545877d1b8e) (w 0x1d743ad86b31232 0x147442c85fb090e 0x1e7407e80bf0a6e 0x136471b830b0286)))))) (q (q (q (q (q (w 0x1df20ecc0a310ee 0x115632489df0496 0x216417f879d0652 0x20b43068537037e) (w 0x1fac440809503b2 0x28c43b84d91006 0x94a04ac8030a6a 0x840ef41d99692)) (q (w 0x226433989671912 0xa8c34686930d2a 0xa3c56c81bf12b6 0x98c03740218882) (w 0x82037c1df03ba 0x206440180951b16 0x94e0518877161a 0x12ee0518b0d10ed))) (q (q (w 0x226430c86a90539 0x98418382b50d36 0x67c147887d105a 0xa7642481a10c42) (w 0x136438b86dd079d 0xa740be812f0182 0x6fc04a80fd0212 0x28c43b828f15b2)) (q (w 0x12ec42c84870882 0x6fc68988030342 0x11040518877051e 0x155c468429d9006) (w 0x21f4129829d0f3a 0x94e40c88031092 0x6fc0518d1710ed 0xcb461f8304853b)))) (q (q (q (w 0x186417f869b105a 0x6842208ad910b2 0x1e7414e8109033e 0xa3c43e884911a2) (w 0xcb418788a8860b 0x6840cf828f10fa 0x355444143cf9092 0x1a8448489f30c36)) (q (w 0x2d2418283cf0d36 0x212443e829d0212 0x28c43b828f15b2 0x280214ec1a10882) (w 0x24244f9888513fa 0x328c1e7869b0d42 0x67429d829d019a 0x94c440884910fa))) (q (q (w 0x20641478ad91006 0x94e22080a310ee 0xefa14ec60d16b5 0x841ab83551c2a) (w 0x362c4ad82a30d1a 0x6fc04a884910fa 0x20641478ad91006 0x94c22080a310ee)) (q (w 0x3341008020860b 0x200c12983050212 0x8640c828f012a 0x21dc3068e371059) (w 0xafc43b42538146 0x220440181070146 0x2ccc22a882c857f 0xafc12984d91c6e))))) (q (q (q (q (w 0x8405188770fd6 0x94e4018107037e 0x35ba15fc0c11501 0x35d409743058102) (w 0x10b21aac17d11be 0x28c43b83578182 0x58412f8bfc879f 0x4c4097877d00aa)) (q (w 0x20b418583cf1322 0x121c2a083f306aa 0x1e7440181bf012a 0xd5607e802104a6) (w 0xdcc05180bf10ed 0x34b4306824a885b 0x154522839d1102 0x10b4416817d0256))) (q (q (w 0xefc36086dd057e 0x3f41aa885906e6 0x28c43b84410fd6 0x1e7440181bf012a) (w 0x2162010c02104a6 0xafe01088030c56 0x20b417f8b3f1101 0x200c0df8095057e)) (q (w 0x1bbc5ae82530f3a 0x8444489f30eb6 0x28c43b80210286 0x86051887709b2) (w 0x216204aca7d18c1 0x68c7028253961a 0x21dc010879d10fa 0x258c3dd42bf8146)))) (q (q (q (w 0x1421aac0a310ee 0x2b944b280bb0066 0x121c1d683af02f6 0x10543be8859010a) (w 0x14c41aa84030836 0x1e740518877057e 0xcc37b40518042 0x10d42a580bb009e)) (q (w 0x22dc042848715ca 0x2944fd42bf8f3a 0x22dc0db82bf10b2 0x20b43ce80210882) (w 0x14426c88810c1a 0x10fa052c0a310ee 0x216426c8441082e 0x21dc23580fd12ca))) (q (q (w 0x2943be80210146 0x22043ce860d105a 0x29f443b40a580a2 0x4e427742bf8146) (w 0xd0c1108403057e 0x55441682810722 0x152422087eb10fa 0x1e74010857d10b2)) (q (w 0x4e6051887709b2 0x1c14555838b09dd 0x136436e8909112a 0xe3448a8aaa857f) (w 0x110415f844f070e 0x42c02242bf89b2 0x22dc0498ca3036e 0x34b456e83b108a6))))))))) (q (q (q (q (q (q (q (q (w 0x100c2028393071a 0x1104424887d158a 0x4e415f84a70936 0x2942be885909b2) (w 0x1e7402888810042 0x242437780a310ee 0xe1c69840458dd6 0x2424022837506de)) (q (w 0x1104424887d0dd6 0x4e415f84a70936 0x2204052857d10b2 0x28c43b879d00a2) (w 0x21dc22084d91106 0x2942be88590146 0x1163ce80511102 0x21f40aa817d1059))) (q (q (w 0x11602280210f3a 0x21dc42c8a7d057d 0xd5c09840938146 0x1e74051887701fa) (w 0xbfc243882d012a 0x136402280930116 0x21dc22080511102 0x1163ce80210146)) (q (w 0xc441686e30ef9 0x1eec07d816d02d6 0x15342438ae50176 0x82028c1610116) (w 0x18d444040938a86 0x24c0fb81990c1a 0x1df4382808504fe 0x27fc0b5882d1212)))) (q (q (q (w 0x216422084ab02da 0xa643ce804500a2 0x112c05188770042 0x68c2e340458f76) (w 0x1224299802110fa 0x44c051844b0706 0x2bc2028c0450126 0x135c18484a70d62)) (q (w 0x34ec44f8a950ca2 0x1be422081071156 0x220441680d902e6 0x11443e884910ee) (w 0x22451040958146 0x136469d81710efa 0x41c6fb82b9036e 0x212443e8095051e))) (q (q (w 0x24c01080a310ee 0x14442c804501b2 0x110445e40519102 0x212443e817301b2) (w 0x25602280a310ee 0x29605184d910ed 0x5c40db8dc90ef9 0x41c0528d3b1a1e)) (q (w 0x18342e38489051e 0x24c0288095105a 0x112c022811301b2 0x8405188770882) (w 0x59c5ef8342808b 0x1543ef405182c2 0xab2049c7eb023a 0x24c06080d317be))))) (q (q (q (q (w 0x2224379865300a2 0x112c08981070912 0xa04051887709b2 0x534298860d0b8e) (w 0x114103802110fa 0x1e7456f8e2480a3 0x81c225860d00a2 0x84022814d0a62)) (q (w 0x14cc42c405190fa 0x1fac39a40939102 0x1e45b3877c812b 0x41c44488950e06) (w 0x220404980950f3a 0x21dc3f584d900a2 0x1140a682070146 0x20b2028c87d0042))) (q (q (w 0x81c3a98051079e 0x38fa022c021008a 0x14609781350d76 0x14203cc0a310ed) (w 0x2ffc182405181e6 0x262049c0f30262 0x2d3c16880a90c76 0xdd438786b30c7e)) (q (w 0x27c412f8ac709ea 0x216469684d900d6 0x1df441687bb10fa 0x5ec0b08079118e) (w 0x1d4c4018e3f01fa 0x1440be80f310de 0x24c4c08858812b 0x5f4416809500f2)))) (q (q (q (w 0x14407987531006 0x21ba028c47f10de 0x144049c865008a 0x110c22289d680a3) (w 0x24204ac45708a2 0x29f4432409187ba 0x29626c87e68133 0x2f2208ec26518bd)) (q (w 0x13643db413982e6 0x14d40df855882ab 0x20441c78ba50f1a 0x20142e4830b02aa) (w 0x81c552880b0172 0xb4c14a8a86857f 0xc1608387cc85a3 0xec01e89a901cd))) (q (q (w 0x140838123023e 0x10c55d40018002 0x226444a82bb056e 0x7e432280010c92) (w 0xc94190825505ca 0x41c16883051172 0x225455d82b68003 0x1eac10340059132)) (q (w 0xec201dc0b9100a 0x22842af83eb149a 0x193450f8caf000a 0xc842da86a90d56) (w 0x204c000803b150e 0x2e44028207100e 0x2e440289d5020e 0x2012000c2890f0e)))))) (q (q (q (q (q (w 0x600080b90616 0x1fb414482bf0f0d 0x193425b83b08077 0x1eac19089ab060a) (w 0x137420481610f4a 0xc2c3db84d109be 0x201c4098477020e 0x1e1c05c8805040e)) (q (w 0x440b860b0512 0x14743ae8d588003 0x147c15d89a90d46 0x172418581070882) (w 0x2014409814d040e 0x1e1c000880d0172 0x20e2000c03b0512 0x12d44d5403b896a))) (q (q (w 0x6000880e807b 0x10e3ae86b30a5d 0x1aa435889190321 0x1e943d5834c81cf) (w 0xc2c05e875d0d66 0x203c05c8805040e 0x1c2a000c0011022 0x2e60b682e50962)) (q (w 0x16e42dd8905176d 0x110422741918402 0x10c05e41f98952 0x81e185834c8087) (w 0x13da144c40509e9 0x84625882e50422 0x12b427683cd0bad 0xafe0128346856f)))) (q (q (q (w 0x72a108c16d0421 0x96443641cb8096 0xbfc6298c690176 0x21c1c1817d12be) (w 0x10e41fb80a085a3 0x1c405880ad07ba 0x3a415640718136 0x26c038870c8137)) (q (w 0xb440be832f0656 0x1c63ec824b0c1a 0x1f6458c85c118d1 0x2314097409b830e) (w 0x11fc0798c630143 0x3a40504305830e 0x2860c38c630e1a 0x31741ee83bd0871))) (q (q (w 0x49c0878029015a 0x13440ae815f118a 0x294419984f3013e 0x2842e482ad059a) (w 0x105404d830510b6 0x144427860d10da 0x61c3ec8b190c06 0xa604d88d310ce)) (q (w 0x91c40480910161 0x24652882f7043a 0x356a038c0ef00e1 0xaac43687f9033a) (w 0x144126828504fe 0x1c430784950686 0x3bc3ec83030122 0x1c6074807b030e))))) (q (q (q (q (w 0x2c6430782d10051 0xa63ec818700e2 0x1c617c86030679 0x183419e8be10681) (w 0xbe40a48d208123 0x26ca04dc7d90c0e 0x2944000409f8b92 0x2b617c80008143)) (q (w 0xaa2058c0ed17dd 0x41c235415d8596 0x252c6f28a40830f 0x87644385f707de) (w 0x91e4a582551481 0x2bc1f7858b1481 0x1d3c44385f7063e 0x255431788c10d56))) (q (q (w 0x281c3f942558d1a 0x162432342a982e6 0x12a42288a0d1212 0x27fc2d989dc8597) (w 0x13dc382890905d6 0x24404b42d18952 0x88422887d102fa 0x13cc3a484031242)) (q (w 0x5f45ad82cd0bb6 0x1f442e184d90b92 0x121c42b860d0882 0x257c00180450952) (w 0x215a04bc8e511d2 0x319a182c097127e 0x3284097430980ee 0x20411d4325851e)))) (q (q (q (w 0xc24192810f0e02 0xbac164874f0c5e 0x22040be85410f72 0x2a34307860310ea) (w 0xc9618282ff012e 0xc24195c10f0e01 0xc1404b8308865f 0x3a4197812e868f)) (q (w 0x462983470e02 0xc1417f8097064a 0xc54048409782fa 0x3e217fc60d1752) (w 0x1f446e18c4908f6 0x3e617f8017001a 0x1ee442081671c59 0x114220879b020e))) (q (q (w 0xbfe43a886d0006 0x183c66643058902 0x1f921a3c875064b 0x41c2208a9502c6) (w 0x12d417f860f10da 0x31cc44087b91082 0xbfe3cd8001060a 0xca4182c5250661)) (q (w 0x246c61c8703112a 0x17243dc81670962 0x31cc440886d09b2 0x218c1a3835588f6) (w 0x3e442b879b05fe 0x2c7a07cc0970002 0x218c05182ff86c2 0x1a6c4aa88d1119a))))))) (q (q (q (q (q (q (w 0x211443c81bf0572 0x41c14780d10902 0x25c07c87b90f36 0x21b442b87831002) (w 0x26c41c486d686af 0xdb44318361131e 0x150426c83311112 0x6fc15c86a113e6)) (q (w 0x41c14788010532 0xdbe477879b10da 0x29e21bac10712c1 0xc02283878952) (w 0xe2e431838981b2 0x1e6c1b7847b10da 0x12a4228436f90ea 0x18bc3a78664871b))) (q (q (w 0x21d41b786031102 0x3e442b809706ae 0x1ee40688cf0871f 0x180c440879b071e) (w 0x25c42b835706de 0x90c49e435781f2 0x8841d2898312de 0x23bc1a08343058a)) (q (w 0x151c30682810926 0x13cc0b887728487 0x18b2162c5c909fe 0xa6416284d9051e) (w 0x169c2ba80930606 0x10d418a82fb044e 0xd0c16682210806 0x183462585470682)))) (q (q (q (w 0x65e06c81968443 0x1ebc26c81710ed1 0x24c0cb885b0ee6 0xc4c19e82cd05e6) (w 0x312c110827d050a 0x18bc1ba41978c1a 0x1142f786e70d46 0x1f543ec80d90006)) (q (w 0x65e3068c4b032e 0x2cca110c0d9070d 0x89e26c8107037e 0x216c16689570f5d) (w 0xcfc0a5877284fb 0x1d1c11383030c92 0x24a0a5c4d9020e 0x216c13e814b13c6))) (q (q (w 0x26c40188c3c8297 0x11ec2a38361131e 0x3e40cb8356844f 0x1944569884e832f) (w 0x1eb406888cd0d2a 0x9f607c8197051e 0xb3442789570f59 0xb1630682810686)) (q (w 0x169c2d783f91035 0x5242b384bf098e 0x744426853b13ce 0x7463fa87d10c1a) (w 0x9ec60c4313909e 0x21641628312867f 0xd5c07c819704fa 0x24c570877e832f))))) (q (q (q (q (w 0x112c3c9890b0882 0x65c07c827d851e 0x89c3c842c5812e 0x90c07c8299058a) (w 0xd5c04b81970f1e 0x15a46278ca4832f 0x12442a3829912ba 0x18342ee84310a1a)) (q (w 0x1e543c788eb0f06 0xff40268594858b 0x151c2c6843112fa 0xdbe2ee84810862) (w 0x2a421bac0d91661 0x12642688375189e 0x1834218850d0922 0xdbc08385dd0902))) (q (q (w 0x25a4466436f8c1a 0x1dcc3d780d102c6 0x16bc02a828506ea 0xf7c1f180a30b2a) (w 0x41c1b78b590982 0x1774268828f0a8e 0x1834218850d0932 0xf8c2c142858902)) (q (w 0x10c428685470766 0x2fea1b7c4810c1a 0x1244142836f189e 0x120430684310a1a) (w 0x249442e42858bba 0x1fec4388299044e 0x90c142807310ce 0x3e41ab8197058a)))) (q (q (q (w 0x2b843d64227812e 0x213c001844110b2 0x90e1478477109a 0x1a6c4aa88cd0f59) (w 0x2164142c1bf0572 0x1fd4147810703a2 0x89c42882431c1a 0xd5c04b8197058a)) (q (w 0x3e6113884f01f2 0x1a543288b4b109d 0x17c42b389ea832f 0x65c4668859115e) (w 0x15242e38161051e 0xa120cbc7ad0c1a 0x1fd4427828f020e 0x61424441d1832e))) (q (q (w 0x7460e880f8844f 0x216407c81970625 0xa644b8419783a2 0x1fe411087f683a3) (w 0x23343d842438ff6 0xa3c3258955050b 0xb142d58aae858b 0xb1642d886701b2)) (q (w 0x110454a84b51b45 0xc4e083816101b2 0xc4e189818510b9 0x3e418982210295) (w 0x24c12182c50c1a 0x7443068c4b174a 0x21720a5c0f9032e 0x5844338107148e)))))) (q (q (q (q (q (w 0x1d3c3178c9a8487 0xbac12182c9058b 0x8846d1424381a2 0x88612187b10f5e) (w 0x882121c4d90279 0x8863068a1b0f06 0x3e4110856d0125 0x52c4778a1b0a8e)) (q (w 0x34920a5c60d032e 0xba416b82370082 0x318406680e113da 0x2aa42e48831192e) (w 0x12a422084d90486 0x23ac3c9890b008a 0x18346258c490f22 0x5843c7879700e6))) (q (q (w 0x10604b814b01f2 0x90c41880c10dbd 0x23ac022814b8952 0x31243c987911216) (w 0x65e306878f1896 0x52c0838a470f65 0x24c5d28161032e 0x1fda0a5c60d1896)) (q (w 0x194c1d18c2713be 0x246c453870f0aba 0x217426c87af0962 0x5840cb85c90296) (w 0x24c2a38c49174a 0x27b20a5c60d1896 0x88626c8c610b66 0x1264083885d0606)))) (q (q (q (w 0x5241f880030676 0x2e940a5830105f2 0x40cb860d1896 0x2504110414b82c2) (w 0xbe40a4833b0606 0x26e43fa42218c1a 0x285c61289df059a 0x27b438783030ca6)) (q (w 0x17243d684b11236 0x584083822110b2 0x214426c860d0fa2 0x65c49f822708ee) (w 0x25c07c814b02c2 0x192a0a5c0410002 0x19c2d5883d1492 0x92c3d8877501a6))) (q (q (w 0x347c04985c90952 0x183442d87d902c2 0x19642de813e8443 0x16b433c81530aea) (w 0x111420184130cbe 0x136c4ee88c10e9e 0x293c2eb8a0d09aa 0x12ac2e48bd3059a)) (q (w 0x24c3ba89b901a6 0x9dc12583150f62 0x20dc43487d902c2 0x26d42ae828110b6) (w 0x219c11087f90746 0x151c6258c49174a 0x40cb814b109e 0x58404b860d0082))))) (q (q (q (q (w 0x2104716404181f2 0x218c00184411102 0x1e6c0b0810706aa 0x10442b80f9068e) (w 0x4fe020886d012e 0x220426c87690f71 0xe2a0a5c1610c06 0x21d4436814b1436)) (q (w 0x2ae45a5414b8f06 0x1e6c0838001051e 0x52c40081610f72 0x25c3cd813f0002) (w 0x21b402080f910ae 0x1b2c11c414b8082 0xc4411985810386 0x70c5e0823882a7))) (q (q (w 0x65e18882330b02 0xe9a110c3d10e3d 0xa4c66b422786fe 0x20e2a280828467) (w 0x8de0008a331a9d 0x143211cc76d0f61 0x1eb2121c50b0922 0x1e7213bc8a10592)) (q (w 0x12a450e42f980a2 0x4de25681368603 0xc4e1278db91a85 0x172426c8b9f0f4d) (w 0xd5606c85ee868f 0x20821abc8c11a09 0xc433436f9cca 0xdfe50c847086eb)))) (q (q (q (w 0x1ec21c5c2e30d05 0x1dea1c7c7af0006 0x5ac3b443938d0e 0x1b7416583568747) (w 0x1364220835501b2 0x15740c942cb8b92 0x1d3c50180af0932 0x10c44aa862f0d56)) (q (w 0x305a0c9c2df0b92 0x221a1aac669073e 0xe7e22e83579252 0xe9600185ef0089) (w 0x326a1d9c47f08c1 0xcac09743bd85be 0x1d0c4608bd8879f 0xf7647c8d0487a3))) (q (q (w 0xf7e3c98cb710cd 0xe621f1c30b0671 0x1a1ccc0df131a 0x35dc2f74007807e) (w 0x1d5416f89090286 0x110403980bd196a 0x1c64c403f8952 0x13a4501874f0d46)) (q (w 0x2172003c2df0616 0x25643d940bd86ea 0x73e14781ce8287 0x1ec2156c2ad0001) (w 0x318c1e740b98172 0x2e2a1bac17b18d2 0x36f440143eb85ca 0xb943d843fd8fde)))))))) (q (q (q (q (q (q (w 0x5448644099046 0xc411442d8032 0x2f7469244399042 0x2fa41278baf153a) (w 0x1cc35986a30ca6 0x33443bd443f8616 0x11760aa885a88ab 0x17da238c47b109d)) (q (w 0x1d343ad85d70c6e 0x259c2de85c900e6 0x1ca2248c6dd1182 0x216a063c0c701ae) (w 0x11ec42c40d788e2 0xb744e7449b8126 0x208c3d8830b0977 0x172468a8c98897f))) (q (q (w 0x138e06089b6898f 0x207a213c4270859 0xb3425c44ef8296 0x1aac3a7866a8973) (w 0x12844aa862f04aa 0xb7c03988930966 0x284212ac30b0b92 0x140e16f8a1f1326)) (q (w 0x34417582c50bb1 0xba410b85d8858b 0x33cc23b884c842f 0x176c40f84b50c1e) (w 0x14762e482eb0166 0xaac40f82cd14f5 0x213423b85c70c1e 0x6b43c781071112)))) (q (q (q (w 0x150c28e800114de 0x26f43aa88a10aee 0x215c2e48b270eae 0x14763d6884f09a2) (w 0x208228fc0b30001 0x22842ed84b506ba 0x1e9c43f82eb0eaa 0x17243c180010a3e)) (q (w 0x14742688c030146 0x53c150451f8146 0xb9414780231406 0x14966018000829f) (w 0x1d5431788a1029e 0x20ac3dc8cab0eba 0x14743c1851f10f2 0x213a0a7c0a309a2))) (q (q (w 0x1476287884d0006 0x1cec667451f829e 0x37cc28f45458616 0x2e940a7c14f0c02) (w 0x53c23b8e0c8a3f 0xc3db80a28a97 0x207c2a5884d109e 0x377c0a5851f0f1e)) (q (w 0x53e268814f0b0a 0x1eb2017c02f10d5 0x9d228fc84d07d6 0x408380d91bee) (w 0x2134429882f1c4a 0x11dc27388eb109e 0x12d46e2850884eb 0x15dc27388cb0932))))) (q (q (q (q (w 0x28a2a5cb7d0b92 0x147442b881f0166 0x150c5378ddf196e 0x213c28f881e8aaf) (w 0x14742e380a30c1e 0x155c3c7854304ea 0x1eb45d38cc48a3f 0x3564185875d0d66)) (q (w 0x9d470688570aee 0x147c28780a30b92 0x147c5c4881e8a3f 0x155c3c7427584ea) (w 0x174c1ae427584ea 0x155e2c2851f84ea 0x2bac23a8a571949 0x1e430084c305de))) (q (q (w 0x15340a784e70aae 0x242a2abc2750902 0x14922b4c60115d6 0x155c2b480a30166) (w 0x3ea2abc2750a9a 0x5fc57280bb0106 0x1204549808b0b0a 0x9d429282750532)) (q (w 0x155c3c48a9306ba 0x20e13a87830b0a 0x382419780311cbd 0x22c0bf8ae512ca) (w 0x9d4240854d1bbe 0x1e6c30588ee81f7 0x9d4240808301f6 0x3ee30082ee8107)))) (q (q (q (w 0xbbe16f80d907c5 0x21e464d82551311 0xb7c2e480d905de 0x67451b42ef8106) (w 0x64c28282a70932 0xb7c177860b0862 0x15340a780a30b92 0x20c06c82750902)) (q (w 0xc2c25d838e8327 0x23320c9c0830326 0xbbe25a82eb1312 0x28c2e4828f0f4e) (w 0x9d40c987830872 0x64e13a85250106 0x8dc3d782dd14b1 0x43c188210616))) (q (q (w 0xc2c3ee42379806 0x64c11b885a86bb 0x147c041c08304ea 0x26ac0b28dbe8327) (w 0xa3c1858a12846f 0x1204706819287c7 0x302c216419384ea 0x130c07d847514ae)) (q (w 0x20c0c980790c02 0x9d4240814f09ce 0x312404587888107 0xd7c2f18a050c4a) (w 0x6b428d85170556 0x25920a7c8ef0a9a 0xb243d74193918a 0x217468287551142)))))) (q (q (q (q (w 0x1ec213acb6f10b6 0xa3c2e482cb05de 0x161c1ee84ec8597 0x2f342eb81a30b1e) (w 0x12a42e484d907a2 0x26cc0ce8d2a8347 0x1e4c0c987b1066e 0x33cc14782cb0346)) (q (w 0x64e0a585c90cc2 0x9d40c98b010001 0x312467986030126 0x20b20c9c0010106) (w 0x40c9836f0872 0x20841c388228327 0x3040498c49104a 0x145c15785e3140a))) (q (q (w 0x53c28d82ab06be 0x20c0c988ef035a 0x11b447b414f8a9a 0x64e2e484a90882) (w 0x20020d1c1bf0631 0x10cc2188767023a 0xc58d8044823b 0x374353862284eb)) (q (w 0x9d45e283b10196 0x152c24885610abe 0x134426f84dd02fe 0x1fc42e487ff0aee) (w 0xdcc22084850ffa 0xc03c87a3096a 0xe0c53f880109ce 0x134433f87f88197)))) (q (q (w 0xbbe06c8b028597 0x14ec5bc821b0a2d 0x41c0b3837e8633 0x1fe43c28acf06e6) (w 0x104306853b14b6 0x1fe219bc4b10b0a 0x1fdc2c28041016a 0xcde3d187fb066e)) (q (w 0x169c1fc88b50be1 0x22bc2b381490b5e 0x18343df88030a76 0xcdc2c280410706) (w 0x293 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(2,1860034479557951510),(3,2535541388632547240725591913332757),(7,119860593524869),(8,98966248267911),(10,119860593524871),(12,119860593524883),(13,80273342496796),(16,1134999473396310101),(17,4612163435725574111261),(20,7121258448107080917078),(23,76171182117828694065610921),(26,1013429776953188487),(28,56497869158019043824780075127055523860),(29,562996687027961885),(30,4612068860133869092893),(31,4612122915425703436316),(32,132504104075336),(33,4612122915424361062417),(34,138546787311701),(36,51509734987502575367690101888523583492),(39,972869339471618183),(40,138550613057660),(45,14647043593583743614985),(46,129671387903038291399876629),(49,9445872508951737000103),(55,402913099889380477215662886066372529405956),(56,1139516821348982944),(57,67),(60,16912449632),(61,689131017068421206),(62,1139543209761308724),(65,15100878920),(72,8892199942721839055008),(73,16913170556),(74,841831266642862133021270769670),(75,106113140654152),(76,1135023662652203101),(77,9335137974922249445462),(78,36391186522030295863961056291794813060),(79,4612122896731656716317),(80,869298643609600052),(81,16913277052),(82,1720443783642538031),(86,139101174472756),(87,14020088513050138124341),(88,9298118379386046562428),(89,68727060570165),(90,563003285574426697),(91,12544200348019135275027),(92,4612122914875612078128),(93,972865490711109768),(94,139103255036000),(95,436896997308899369),(99,462804790350056340991316879557594626301958),(101,5192891137761960759492682843758632),(103,14942159953224739758086),(107,119302783664200),(113,15717068780756244143063044),(114,25388475337673277540712452),(115,1445708812538994720),(122,132505446981825),(124,106113610416200),(125,1139534415682822360),(128,3468379716618840866835),(130,1540282755445891079),(134,954875284611965065),(142,6490928209360003379442291872956445),(148,7083986621302783344665),(150,138553566339273),(155,37783027477041820805316652),(156,106390084249001693230407705),(158,37782510954693660795731988),(159,106115019702344),(160,139101174456467),(161,67704458016829960146657333),(163,114852565098897933273899035),(164,1085490668451987496),(165,12952928328),(166,6235476935654773530676),(167,7969948313475789422656),(168,1535784652236111910),(169,15681344921750999547951),(170,563003285574262809),(172,123709756711113),(173,1860047126223437865),(174,8560266648430977654948),(195,436896996973256729),(196,549501283925999657),(199,9445746396616225054880),(200,3837314620636040339478),(201,4612194978517433884697),(202,237502900961340),(203,1914239869157523503),(204,1153027618821677201),(205,9445872482559699771552),(209,1333127616471048228),(210,732948758678933967724783665156),(216,12953493677),(217,72544109425494189019381894),(218,810742502202318980),(220,170427859460137),(222,7416311777694326096007),(224,10920940888539705581575),(228,3837215527698396610568),(229,11678310537),(231,15975173135897138208809),(232,139104395526197),(233,8855337926987937751081),(234,65289410715098251670003776),(236,2292174754797539066595951394349060),(237,10330505479785952739345),(242,1387199398966370324),(243,26296534932603932594405401),(244,508960090045882400),(245,70427898747191049426509972),(246,1335320),(252,12544348973408069525572),(254,14295834787),(255,1080966726785761424),(256,391853303111426070),(257,15570935971),(258,11363757328498919055401),(259,1441205211435073565),(260,106390084321065883868069917),(261,97020134275630486685777945),(262,102266259734690),(264,63145470000283397004500115044417675293),(266,977373482948296728),(267,114859316620756203868667949),(269,1153054011328667813),(270,519972228317351986096473502793351947567148),(271,8744625990132632494240),(272,4132561604457372418052),(274,112162870763652),(275,70125667467950870096281735),(278,1139534413736353954),(281,15385134050510213914643),(283,5313225293763669622809),(284,68725248794677),(285,8560262138230790471813),(288,111225344864159681416273961),(289,9445746396066469249184),(290,423374103127572512),(291,18112881600840249774432616872984059948),(292,1860048774350053438),(293,1153027619626958993),(295,1441187618040913952),(296,1013420425399238720),(297,9298059801252393132119),(298,37782842991582287086657561),(300,815231805896556657),(310,837766848812695697),(311,1085469776657326242),(312,869296994543485073),(314,1531271707766267924),(315,15385485346125227032629),(317,1787965337627713540),(318,83568588398616),(322,11363757346641062281241),(323,212949263467218831024366600196),(324,12986944728737727979552),(325,127557644492933),(326,262472306053458114634320543810),(328,8194355942810861768637258406330400),(333,1010196854899879905402200621122),(334,1085473625686163616),(340,279803768724151304958333386777),(342,12617678900),(347,114860939934234693262360653),(350,18777495616068099833321414528212647968),(351,2804229396311583113222),(353,126035017979635242799349786),(354,4612235516959112011801),(355,140754468872253),(356,1711436584387518493),(357,1004395083464253480),(359,115465033769529702011428886),(360,37782510914157413711216669),(365,594278926672815756613399027847),(368,11806208965891655467037),(375,3394592769464282292249),(380,138550612819992),(382,1153060604975915181),(383,1139534415280120009),(384,116556621946973),(386,12618072899308124168217),(387,1819512527936544812),(388,972888031169290375),(393,122113314174702018944639008),(394,106115691282594),(396,1153054011597160616),(398,123709353566332),(401,16980516925),(402,15101141185),(404,1860038328989302809),(405,1080948033342980228),(406,170428463489065),(407,72543519075629089309253764),(408,1540284404713701401),(412,37783101119885884734742548),(415,262472608284849956898157551620),(418,80273342496881),(419,58033051464417624679948313),(420,15090976935049859096580),(421,14094852756718811095065),(422,11806353092076257116189),(423,887298196832829572),(424,896305396087570564),(426,303089136210449680339779787353305731703059949199556616),(427,176480005636158),(428,1459208065542299652),(429,812186592599899355134134648836),(430,562985691106246678),(433,972894630990520453),(434,32039855016567046115205138),(437,954875284611965060),(442,8855410032416167985297),(446,2535563670948496279326200072478766),(448,13826056326),(452,436896998315434009),(453,123617277219031559224901678),(454,12544348973407935283220),(455,16980279324),(456,9445818439365110866080),(457,8855410050008353734672),(458,10330469431197724491796),(460,5212819454501142023702896087285789),(463,37782510954681564624494617),(465,4612122919271846354961),(466,1531277205459083284),(468,65289669037080275546341511),(472,15053020595190753755202),(473,120960574496916),(474,923326993851793540),(475,32039854998555396451901444),(476,18777495598732707710884520403124232238),(477,932334193106534532),(478,1387177409069359124),(479,15237479030928221741094),(480,986377388634980484),(481,4612181471567513575497),(482,1062977070039736526),(485,7708226811039982178460666365280333),(487,72543518890977655960682628),(488,1715940185088991319),(491,8892375591354717569198),(493,10330415388002196004872),(495,1044941222865190936),(497,292766964684947476),(498,563003285574238233),(499,13577312602189103489072),(500,14094897806459651350560),(501,4612077878328575631385),(502,1860048774350102601),(504,1153060607593291957),(505,127556839186565),(509,77379554463060768196919446),(510,1135012670488420392),(516,105561505579069),(531,8855450585157538005193),(534,131956026753228),(539,2292184663456931848695686485114912),(540,139102449565760),(541,154484739457046),(543,8782592875430665097676256128008217),(548,188022797295635),(550,227055459876902),(554,8855337954478413062225),(558,7821982490538222821401),(562,1860048775490879550),(563,34156213156231685188624406),(565,436896996973256726),(567,3210102804130436554759),(568,119311306506312),(569,62128715735081),(577,70125999509340898131648648),(582,756688305986535445),(583,106389641527148872808505361),(584,103065538317132801738752078),(585,127556302217379),(586,1139534413736353945),(587,9445777924012371411096),(589,138553028739144),(591,8276094662233603991441753449431069),(593,16980517052),(604,1153027619290587169),(606,7822320286348798533641),(607,105558888063001),(610,1139534415615606868),(611,563010430923350038),(612,53332152950809),(613,138553499295956),(615,139104395919561),(624,959356339216719933),(625,14295834645),(628,563003284097769510),(629,83569393803297),(631,109958679560256),(633,37783433305411993446514748),(637,1153027619291398207),(639,4058720597062372016160),(640,262472608284849956900372332588),(641,574441961661577726764230524960),(647,16980386005),(648,1153060607324815541),(649,140751784026265),(654,139103322046536),(656,8560194579840548241553),(661,11806208975237974040597),(663,1441205211434917905),(671,139104395534500),(674,4169387546856449810457),(679,4612194965321817595929),(682,229260254863442),(684,549499634658557990),(685,9445746381770938744994),(689,1639371844329504812),(690,4575283464424686731308),(696,9445872482560505036960),(697,1135039063399170220),(701,4650222659586080175619220846754989846456549448),(702,140753663238297),(715,83568655507477),(718,11806650382432449601584),(724,197369719693334),(734,25636487227),(750,1085491220154228896),(754,9482765983353985802388),(760,139104395886792),(764,176479804309566),(766,1139516821416157346),(770,1139543211977023664),(776,8892344059559182352544),(778,1153045212618424485),(779,1751936540138848260),(782,4612100396326377136148),(783,277330607474187983474303238160),(784,1823994134176776196),(785,1842008532686258180),(786,1157563654847406216),(787,13208377720714375536681),(788,1387155418836803613),(790,1135023666410209330),(791,3547445),(792,227055459901478),(793,1769972931565568044),(796,1085484071851622484),(798,3514641),(800,14352044320389790793794),(801,8032705744873831707113114852130845),(808,3514649),(809,3547417),(810,15827743311141397766173),(811,3219739),(814,1153027618216861745),(821,114859759342613973703311405),(824,3449129),(825,3481897),(827,3547433),(829,14942340130748496445506),(830,15237506058023544078399),(831,62128715915337),(832,1819512527466643500),(833,1842030525603495980),(834,126035128804232467466305562),(835,8855410050008354005104),(839,2213847997219260776468),(840,3579082729299831734292),(843,9445602263832808669337),(844,309519165997544756919495245870),(846,3137847),(849,3547447),(850,1400681613499285542),(851,468422195505774599),(857,3547457),(858,76170591758968490332553369),(859,117111478493331),(860,3318085),(861,972894627769163909),(863,1544791851490852902),(867,123708950913159),(868,279807697917532495987616301081),(870,972888033719779464),(871,9445746396066469290144),(872,14610298737421724516418),(873,4612235510914549817373),(874,1135039063063666884),(876,900800198816596040),(877,954843394345042004),(880,1860038328989589566),(882,262463237744553761984097738756),(886,210015110438974),(888,115465624150921100235620390),(890,864771401797632064),(891,1134987379439861884),(893,119688268305299409180672066),(894,1715931938147319830),(895,89464680084040121072164881),(896,131951194325124),(899,10367579129515149434912),(902,80273342496854),(904,120960574890137),(906,16174915785),(907,1860048775491076134),(913,684627416702812184),(917,3481969),(918,1008886589873487968),(921,9335065917328211648672),(923,5903647235699542392848),(926,1139534415280119956),(928,4169401060404111065105),(930,15385147560759206117436),(936,900799097895395409),(945,7969754636150751002757),(946,7859069664260307075112),(948,4612122919271846379549),(950,68725181423645),(951,13023838211936069525533),(956,29319919527907518755242016),(960,170427859410966),(961,123708548587689),(972,10367565622564222451734),(975,10921089541962360733732),(976,117110136397977),(987,563001636306821145),(990,139103322153161),(992,815235655193903188),(993,175926222913568),(994,118761551700173),(996,508958439100555305),(997,3210116313280722411545),(999,4612068860683960623152),(1001,16980385955),(1003,1612345845901418543),(1005,37480722203628425615786028),(1008,14942245541958624911366),(1009,1139534413736255650),(1012,77379812613877415105822880),(1023,4501514512425909108806),(1034,1387212592636117012),(1038,1013416029299327124),(1044,170428463538214),(1048,4612122918174616682528),(1049,117110136406169),(1050,99136086640987943144554504),(1054,27808430103891370167140360),(1055,210014908981327),(1057,210013231210558),(1059,210014304952407),(1061,10330361346456203501573),(1066,33853944816841031409844268),(1072,508960090045620249),(1081,210014103412795),(1085,3210102804131241861142),(1087,210015110439006),(1091,210015110283326),(1093,114860497212369227316109380),(1094,1445707163271503934),(1095,28412966809682178847457300),(1096,28412966809682178847457288),(1098,3383639),(1099,1085491218744074273),(1100,3383607),(1101,2287567419519688425480),(1102,2287634973514098982932),(1104,3416445),(1105,3121505),(1106,9445746396616224137249),(1110,140753663336601),(1111,140754468872412),(1112,139103322054849),(1113,16175079577),(1114,9335047913926496157736),(1115,1085460430070161553),(1117,1966243),(1119,1531274456680013844),(1120,3383679),(1121,3137917),(1122,84122774044758),(1124,3121521),(1125,309521886228302930912586989648),(1126,11363757328498918924313),(1127,26296830094016060927975446),(1128,262469585601320995709004226580),(1129,815235655193903190),(1130,1067469668241768532),(1131,141304223498304),(1132,141295566454848),(1134,1013428673683046536),(1135,972883632652992648),(1136,732933045004696430901782167560),(1137,977386677893398592),(1138,119307279958088),(1139,119302649348120),(1140,119307280056392),(1141,119303454654488),(1142,990910679572979865),(1143,140751985516713),(1144,756658066396815385),(1145,954809304853258265),(1146,53332555776085),(1147,4612194978517433884692),(1149,1724931989905735712),(1151,227056735207465),(1152,7969682573058013659200),(1155,3210116310531943342105),(1156,3416405),(1157,139102449238040),(1159,139104395993301),(1160,8560262144832222838920),(1161,129755862565033),(1163,29319919527919614859722784),(1164,3514721),(1165,12987070831177568067609),(1166,1445708813008764960),(1167,1139534415614607388),(1168,3449173),(1169,14094852763866106617878),(1171,210014908956737),(1173,18135842811238431282331656),(1174,2629943),(1175,292761466791313440),(1176,99517144965267),(1177,689132662241525788),(1178,869296994543542434),(1179,139102449369128),(1181,7379386762146062336052),(1185,33249039131141550303870998),(1186,262463237855265752723526688774),(1187,756683909819277361),(1188,8855126288044705611828),(1189,262470492037476332793191841836),(1190,2292093038966997062968499383730193),(1191,8265100695865148883040),(1192,1080969473349263401),(1193,105015844151461),(1194,3416373),(1195,3579060196456140087321),(1197,25692699239112873404039188),(1199,119307279974472),(1202,905316444572688534),(1203,3514709),(1205,7822144650911939199040),(1206,725163659089330240),(1209,11806425167262682431505),(1210,3383655),(1211,1396163716596441095),(1212,138553499295951),(1213,4612077878327770497053),(1215,14094852755069543628822),(1216,436896997510225961),(1218,9445872504552818409685),(1219,37783433305389451108917273),(1220,1391681012522254396),(1221,14020088513049064284205),(1222,1157472387328286749),(1223,118761551634580),(1226,1139531116745236676),(1227,9298239993615932104754),(1229,1711489367120257146),(1230,118761551200389),(1231,4612100385331260833830),(1232,761192459464155222),(1233,170428664791078),(1234,1855518784765788192),(1235,292766964483670048),(1236,3210116313280856506393),(1237,563000535318757408),(1238,8302030245798761267240),(1239,8855396506223854534768),(1240,127557644656804),(1246,3449175),(1247,4612077878329515515969),(1248,1724930340168548422),(1249,3449161),(1250,549490835746865190),(1251,900803498021822473),(1252,12987016787981905371153),(1253,1711498158918287452),(1254,869287647083921543),(1256,1139514621721690274),(1257,10957874947021486030896),(1259,262470492295739760873408970758),(1260,4612122919272450531357),(1261,1589839396126556220),(1262,37783433305410893599178784),(1264,169328817643556),(1266,12581147876616525348872),(1268,170428463489062),(1271,1724931989905834064),(1273,3514711),(1274,1139543212446916821),(1275,3468379719917845553172),(1276,4612122915425703477313),(1277,170428664815654),(1281,208915598639164),(1282,1135039063399170237),(1284,1333105624627839001),(1285,1139543211171455129),(1286,37783433354950489835978772),(1287,1540282755446382662),(1290,140751783927961),(1291,37783433305411993916112928),(1293,140751784190121),(1295,37783433354935644885319712),(1297,123708011520153),(1298,3468379737511440990233),(1299,4169356017811304136712),(1300,3121433),(1301,693297202197227846362175053846),(1302,2695465),(1303,25692699261630871540932613),(1304,1008859097451700277),(1306,1153060607324856501),(1307,70123748632721698671206420),(1308,114860497212360430753120276),(1309,1153060609002840277),(1310,4612100396326712680473),(1311,15385147574503101579341),(1312,277331515939624790701357154348),(1313,9335097453522061697177),(1317,4612122919274463871008),(1318,1711436584253612092),(1321,1711436584052219964),(1322,468422194700296217),(1324,3210012724991264759828),(1325,140753059356825),(1326,127558450086081),(1327,169878908977190),(1328,231996580512209642867168460056281663263865630634426374),(1329,1080925488924532757),(1330,105559626096665),(1331,3481929),(1332,2695449),(1333,7969808684294551576709),(1334,1481701871268823048),(1335,1013419877589385268),(1336,756683907134595081),(1337,29319845686869884097691656),(1338,9445746396616224022561),(1339,131954817966121),(1341,4501500985682296021017),(1343,131954818482281),(1345,11806353092076122742801),(1346,257506036793998641153001570312),(1347,2398355985747843219478),(1348,3210116313278843133972),(1350,17181515929),(1351,3210102802481169088534),(1354,27808430166941764950343700),(1355,1540278906215882774),(1356,169878909001766),(1357,15385147574503235821645),(1358,1261030437799796743),(1359,11806208975237504278545),(1360,96768366002340),(1361,19647332235236435579535368),(1362,47833655091225),(1363,9335137974922786513058),(1365,1540284404713824326),(1366,12986944719391476154397),(1368,47283362570293),(1369,227052708241430),(1370,118761550749717),(1371,15200680120022714261529),(1374,10330415394599735599109),(1375,4611978786491584528416),(1376,123708548587673),(1377,170434436153382),(1381,990910679572709509),(1382,120960776315081),(1383,92365487071272),(1386,1080925489729904665),(1388,47834259144711),(1391,140753059258521),(1392,4612068869479248314397),(1393,1153032016800055320),(1395,12987070831176427577376),(1399,138551351550127),(1401,2398355979149968146454),(1403,10957834394281592782856),(1404,139103322153108),(1405,197366699671590),(1406,13614165527149926465544),(1407,1008859097451470873),(1409,3394592769464282062868),(1410,4612068869480053448724),(1412,4612235505416387600413),(1413,1337586683192967176),(1414,62128917241929),(1415,89464347903039054343880729),(1416,2109551357672841570808838131785745),(1418,468422195505913918),(1419,15237506058023544078358),(1420,77378373754332164943773841),(1422,12544348967910376710169),(1424,869299742785708194),(1425,1153027620096721041),(1426,4612068869479717904404),(1427,210014909112414),(1428,1062184593451192374615928389652),(1429,34156213156235533949059120),(1430,1153027620231053345),(1431,3137895),(1432,3468402264857574031380),(1433,1860038328989302806),(1434,1612356293946572838),(1435,4612068869479717904409),(1436,25388807397082652290990086),(1437,2109568691251538281200733216997384),(1438,4095582550115855319084),(1440,15237479030928221741097),(1442,309519165886850777280309231657),(1443,1013402285940146216),(1444,1787976885251268612),(1445,10330568523584135995417),(1447,11806353092076256960529),(1449,14020088513048594579485),(1450,1013432524188377234),(1453,9445818439364976591008),(1454,3481959),(1455,138554102481008),(1456,77380144799411771631329440),(1457,1049455268926750792),(1458,1049457474728665236),(1460,972865490711134341),(1463,131955623321684),(1464,131954818023495),(1465,972894630655205529),(1466,8560262142083443753095),(1471,176478999003198),(1472,34155622684767196247490577),(1474,8855121781692070961176),(1475,990911779286196430),(1477,4612077878328240087065),(1479,9445746381770133438626),(1480,102770058275970783923052564),(1481,1139516821281816738),(1484,972894628239057029),(1487,37783433305411991298613273),(1488,436899197338763296),(1489,210015110414398),(1490,16175079625),(1491,1135017062092513341),(1492,9445818439364506919072),(1493,139101174407316),(1494,170430141284371),(1495,170428463259667),(1497,1585320401255530525),(1498,20771337599837721755763337266649415684),(1499,1612345847780524073),(1502,77380144799408472895103136),(1503,71946615422696261560994911438455848964),(1505,111225344864155832655675433),(1506,32039854985043497655459884),(1507,10330505466592283009046),(1509,208924121587772),(1511,1711436584052031547),(1512,210014908588079),(1515,1639371844329447468),(1516,1720443784716361815),(1517,1711436584052072507),(1521,25636462686),(1522,25636356155),(1523,99135754491495030974652441),(1524,1441220604597854240),(1525,108312969494662),(1526,10920940888539839766533),(1529,10367538570177045381128),(1531,170428664791062),(1532,14905446628855839596585),(1534,257511175503540295367743766536),(1539,13023815693936053395461),(1540,53171269930242353736233300007479058438),(1541,77380144799411771899814089),(1542,116560313360519),(1545,2941239),(1546,197366498344998),(1547,14942340134597927993410),(1548,14610298741271156064322),(1549,64077680562494620186427445),(1550,16980517084),(1552,12987070831177568362525),(1553,188022595969097),(1554,9445633791779783901200),(1555,9445687834975312445456),(1557,292766964685078550),(1558,2398355979150169473046),(1559,7464481374806913532116191987441712),(1560,972894630655205523),(1562,29319919527918515347783700),(1563,15384998935374231478297),(1564,4501501003276764282912),(1565,210015110414430),(1566,1085475274416783492),(1569,51509734935509093607023667548965191684),(1570,1044931332160127112),(1571,12987016787982040137801),(1573,140753663336649),(1574,756673463116800040),(1576,4612194984565888745552),(1577,7969898762884168753285),(1578,756688860172288040),(1580,7969754638899999875205),(1585,7969808679346279424133),(1586,65288193085858804795580456),(1588,118757524643975),(1589,1612350795582922825),(1590,210014304976958),(1591,16175079640),(1594,972865490711117959),(1598,13577600837514064396392),(1600,14130714927699797540944),(1601,123709823819977),(1602,4169356013961335742481),(1603,15200585535083281694728),(1604,170430141087763),(1607,6287809440369762416709180925820934),(1608,117110136447129),(1612,170428664815638),(1613,169328817643540),(1617,15089819494550180372486),(1620,106113677393944),(1621,210015110283329),(1624,3210116313278843166745),(1626,4612122918174616723516),(1627,127558449897625),(1631,139102986444981),(1633,1008890439305035872),(1634,11806208975238779346969),(1637,139104396050596),(1638,17181712585),(1639,1396163717603172377),(1641,1013428673683030152),(1645,210014909112385),(1646,9445872482559229968537),(1647,11363577191111095369757),(1649,972883632652992660),(1651,10330361342607443001351),(1652,123705326993544),(1657,17181638825),(1658,210014103625815),(1662,309519165886850778929576673321),(1665,262472003526792244406432153644),(1666,1720443784515035223),(1670,139104395993308),(1676,119311306506264),(1678,1157541660789178452),(1681,1044951675205755044),(1683,70123748740809741008863317),(1684,119302783664152),(1696,262470492037476332790507159556),(1700,15238406781248693649430),(1702,8187715631),(1704,116551789518869),(1708,210014909087809),(1713,117110606307481),(1714,11474343214599618478088),(1716,1139534415548391612),(1729,13577312602189237657648),(1734,11363433064927097757716),(1737,1612349146718060585),(1739,869283249036984348),(1745,106113677393948),(1748,16174653609),(1752,783719255103447177),(1756,14905446628856040955950),(1760,1540278906820042759),(1762,88520954478620),(1763,88520953921552),(1766,9445746397715199426713),(1771,83568588398613),(1774,1085464278562291848),(1775,132506252026009),(1781,4169356013962476527624),(1782,14094753691269427855407),(1783,45943793214225388692480024),(1785,140752589496489),(1786,279807698175895011505704534033),(1787,770030744179842629739735072788),(1790,4612194982364583542822),(1792,1544796801575141414),(1794,140750978621593),(1797,132506722246872),(1798,132506252411049),(1801,228702579736598),(1805,1157564208025936036),(1806,1139521218791415961),(1807,240186060320440743421431431188),(1808,139104395919529),(1810,116561655799977),(1815,76171182117822646281805988),(1816,9298240004617022185636),(1819,436896998315532313),(1824,8560262138234817020038),(1828,71945804071843358302318007261224648710),(1832,864775251229179968),(1835,67704458133929598107951157),(1837,7084112722092349718581),(1838,11879637126),(1839,1044928033289470086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2590470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52419bc47718dd 0xbbe25a82ee86bf 0x21b7cc6f0291 0x1efc30887a305de) (w 0x12143c285850082 0xdbc49b87f90042 0x2d1c1af87f70292 0x2c0a010c3170292)) (q (w 0x200c3d1848d096a 0x8406580030f0a 0x109451540cb8c1e 0x14242858649135a) (w 0x41c1658b170f46 0x11dc1b98533030a 0x32c3fb860f0aee 0x2ea0a4c0211002))) (q (q (w 0x10943638345011e 0xb2e284850b135a 0xb2a177c9ad170d 0x1e145cc82ef09ca) (w 0x1fdc23b86cf0292 0x183c01088010196 0x32e3fc8383030a 0x183c0658ccd0fe9)) (q (w 0x52633f87f48197 0x1fe423d81930fed 0x21fa10ac7f5042a 0x2c343fc42cb93de) (w 0x32c3fd821505df 0x1fea10ac0211002 0x8440080cb05de 0x11ec00187f685df)))) (q (q (q (w 0x200c17787f50ff2 0x1db43d14215842a 0x23c43fd42ef8002 0x3a412c435f8196) (w 0x1d9c1ba8c6918c6 0x8440087a302d6 0x58410a80cb0ff6 0x9661af878505de)) (q (w 0x1724177cacf1871 0x12a401088010aee 0x96612c80cb0ff6 0x21afc5130001) (w 0x1d94632436f9ac6 0x5ac3c2876718d2 0x32c3fd87a302ce 0x58412c87f7042a))) (q (q (w 0x1e8c25882ee84b3 0x9642e485770ff6 0x96601088010196 0x20045868acd0fe9) (w 0xdfe2d98c3885df 0x136408381671285 0x12643d18ae3070f 0x15dc58687f505de)) (q (w 0x32c3fd80211002 0x1fe449b82150c06 0x15ea010c2591006 0x32e22088a11212) (w 0x8561a08aa70679 0x1872177c5771001 0x127450b43dd85be 0x1aec62a43f98b96))))) (q (q (q (q (w 0x1fba219c135025e 0xd32236c0210616 0x1fbc567846d06ae 0xb221abc7a30042) (w 0xd5a23ac87f1186 0xd5e401802107fa 0x1236373874f1471 0x20d3c1a70001)) (q (w 0xabc00042ab8556 0xbc61788000855f 0x217bc2f70001 0xac400040f381e6) (w 0x3de14c80f68563 0x2074c0e90001 0x3bc00040ed81da 0x6ae0d5800081df))) (q (q (w 0x217ac2f50001 0xa640da41ad835a 0x12ee4768000836b 0x2289c6250001) (w 0x2ea400045118a22 0x14965b980008a3f 0x217ec2fd0001 0x2c64000454b93a2)) (q (w 0x15a661380008aaf 0x2125c24b0001 0x314c000456d984a 0xfc61f880008af7) (w 0x22c1cbab0001 0x24c400045878f82 0x162e41980008b13 0x30322c6cc910001)))) (q (q (q (w 0x1ccc000458f8532 0x169e65f80008b2b 0x22d5ce1d0001 0x389400045af9a46) (w 0x7560ea80008b87 0x224ac4950001 0x28d400043f387e6 0xa2e14580008b97)) (q (w 0x30f22f7c6110001 0x1e8400046118532 0x186e61880008c33 0x2116c22d0001) (w 0xa642aa41b38366 0x189614c862c8aab 0x2008c2990021 0x144000462b94d6))) (q (q (w 0xbe617c800080a3 0x2048c0910001 0x234c000409b8136 0xa601480008c5b) (w 0x2038c0710001 0x2c4000415d82ba 0x4fe09f80008163 0xc621bac3750001)) (q (w 0x6c400042998532 0x6c63078dcc8003 0x4bc09980770c59 0x163e2c78c748633) (w 0x339a1fdcac307f5 0xfbc14646358206 0xa362e485f7110e 0x21ba1edc06907b5)))))) (q (q (q (q (q (w 0x29b441a4637850a 0x6e4372463b82ce 0x17b231fc28f0572 0xc3c64746458c06) (w 0x19362cb88148c8f 0x15ca142c28f0509 0x145c1f08a05043e 0xc3c31f421f8a36)) (q (w 0xf860d0819f13d2 0x14d40df83030ab1 0x31f419d45738aee 0x19342f5855d0ae6) (w 0x2d7439585290b62 0x21bc30183e10d3e 0x20dc4348577050a 0x14d40df828f0226))) (q (q (w 0x21b40e88636850b 0xa160e6828f050a 0xa3c08985970545 0x2e4a142c2850ae7) (w 0x18ec2f68055188a 0x150c28d835308b2 0x143c433860319e6 0x67414287f90fb2)) (q (w 0x122222cc5330ae6 0x44c3ec8cf30fc6 0x84c28045738c06 0x16642de8aad09ea) (w 0x1cac0a989190b22 0x59c44c89751182 0x1a343498695082a 0x21a4287845910ce)))) (q (q (q (w 0x15dc299828f106e 0x19cc1f08a0888b3 0xa1434686931132 0x20dc43485eb837e) (w 0x165c22c87b08c6f 0x180c3f18cf30912 0x1fe408987d910de 0x1a6231dc84f0c6e)) (q (w 0x1ec417582c5149a 0xdc42d8863b10fe 0x14cc2bb852d0a52 0x23044ba884f106e) (w 0xc3c188862f0e9e 0x14a6346889913d2 0x1ec40c083db0ee9 0x21b430682810682))) (q (q (w 0x1fe44f483030a52 0x1a54328884f0c6e 0x1dd2294c68d1132 0x6dc1ed81ef0332) (w 0xa0434a85290ca2 0x18dc3fc85490c1a 0xb1c495463b909e 0x7d40f78055033a)) (q (w 0xcec0318b928c7f 0x192444c89e90606 0x66c0c0877507b6 0x219c0b3863f036e) (w 0x18ec466886f0fc6 0x1834140828f0fb2 0x213c31b87f90a92 0xe0c08985970f62))))) (q (q (q (q (w 0x261a031c86d0296 0x21bc433819b8b92 0x18921edc6030c1e 0x18dc3fc8cf308ee) (w 0xa3c2e98ccd109e 0x143c3c185728c77 0xa1466685288c7f 0x21bc31f87f9037e)) (q (w 0x18462145298c76 0x7740ef80ff04b6 0x54c1f082b90b7a 0x22644ba88c10ce6) (w 0xa1429a868d0d26 0xa3c41b8869037e 0x15ca0a9c0630aee 0x165c3d8884f08b2))) (q (q (w 0x44c03181530ff2 0x6660cc852083bb 0xb541738c071885 0x1dbc35188c1032e) (w 0x272438787030e12 0x35c25581990eea 0x21a41c1854d11de 0x1ec41ed8167106e)) (q (w 0x18c0a987f9051e 0x3fc2228e1e80c7 0xe0c477806301ae 0xf6c0cd886f03ba) (w 0x1fe43d8859702ce 0x18e147811302a6 0x18c433860f0a51 0x21fc2de850080c7)))) (q (q (q (w 0x320463641538aee 0x142428684d10806 0x107421341978aee 0xebc02681b28333) (w 0xae2026c61b074e 0x136438b41b39aca 0xa16169838a83bb 0x2b2a1c5c2e50bb5)) (q (w 0x30c08043db81e2 0x4062d986d28187 0x7221f0c14b1055 0x16e45db441d84be) (w 0x4ba15ac975056a 0x15ec184832f0b0e 0x290222cc17d084f 0x176441f84ad093a))) (q (q (w 0x4ba24ec5c90bb6 0xc02245019a52 0x14861758b52808b 0x15ce4aa89091721) (w 0x161e0fb8db103dd 0x16ce14782dd150d 0x6d231dc5ff10d9 0x145423180310446)) (q (w 0x263c42d463f8a36 0x26aa326c38301ae 0x178424c886f0812 0x35c2e3851508be) (w 0xd842a083170706 0x3cc3c987b102ca 0xd6a2f0c85b0c9a 0x18841bb81c1145a))))))) (q (q (q (q (q (q (w 0x70603685370d72 0x70418982910415 0x14dc49580d5018a 0x228424e41c180da) (w 0x82e35486ab1182 0x176c05783d30ac5 0x24641aa429185be 0xa443a4874d1386)) (q (w 0xc4c5f486830e42 0x7040cf820b049e 0xb7c2e4817300da 0x6fc274419f8a6e) (w 0x208a105c7f90383 0x2314280424f82fa 0x26742258113049e 0x8542fe8b5a849f))) (q (q (w 0x27ec15742158c0e 0x6fc0f0866d1132 0xa463fc805504be 0x21b414782630365) (w 0x31bc15780fd037e 0x14dc1488823103a 0x1ec3fc884f0eea 0xac016807f0102)) (q (w 0x2c433848500aa 0xbac2b8886e8017 0x1a6c4aa82a1059a 0x33cc3fc81bf0572) (w 0x183c242828f0fb2 0x3f4060862d0f62 0x208c4b68b69026a 0x1ee004848509ce)))) (q (q (q (w 0xc401985430a35 0x337a018c48519a6 0xce0df828f1532 0x3c4316885b0f62) (w 0x1ec01887f919d2 0x26273800b0012 0x13442cc84030361 0x19b433b88ff0e62)) (q (w 0x93446e805503c2 0x15641818341118a 0x62c00484850b92 0x44c1ef85310c1e) (w 0x15dc3fc84e7037e 0xbec1388b8e8017 0x2ec0478b230282 0xc7424a858f0e1a))) (q (q (w 0x3334436800b10de 0x1f640c5860f18de 0x2cd2004c009090a 0xc2c2ac85b515f6) (w 0x21b453b85770017 0x6fc2428c6f199a 0x15645ae8b348063 0x27ec2bb807b8d3e)) (q (w 0xc43fc41418616 0xc2c2ac40319046 0x6ce2bb81b1837e 0xd562e482918a6a) (w 0x1804305886f10da 0x1fe400488230062 0x16244d085128013 0x180443780b30063))))) (q (q (q (q (w 0x21b41ef85c71046 0x12140048ddf0a86 0x1dd2004c11309ce 0x140c0db8175116e) (w 0x24433828f09d2 0xc42a485c90616 0x1c1ee40318ba6 0xc430940078952)) (q (w 0xc62e988230012 0x21b442d854914b5 0x219c08980b3000e 0x2d9415740078012) (w 0x34641e9c0f314b6 0x381400385c30226 0xaba003c8230062 0x121c2f840318182))) (q (q (w 0xaf21efc44b1c42 0x21a40b682bd8616 0x219c24ec7b1106e 0x13a61ef886d0012) (w 0x23d427485ab109d 0x219a274c00910ce 0x1ec2280c00911ea 0x257c477830b0732)) (q (w 0xa3c0048867109e 0x21b428084e9093a 0x208c004886707be 0x1c321ccc00710de) (w 0x31a405d813501e2 0x10da1efc08502f6 0x1dd20bac26502ea 0x24433817507be)))) (q (q (q (w 0x21b429985770616 0x216c411886f1416 0x1c08983991a52 0x213c2a68a4282eb) (w 0x21bc1cc885b02ea 0x1fa42c34007800e 0x1c3018cdc82eb 0x2c840ba42658fb2)) (q (w 0xa0430685490722 0x1d520bac0070fb2 0xd4c37682cd0e8a 0x136c28a8bc50d2e) (w 0xb2c2ae856109aa 0xbc25483c71196 0x150c6798a5b1a52 0x38144278533082a))) (q (q (w 0x44c41b87d910d2 0x99443785c9000e 0x21b42bb800910ce 0x5ac168402f82ea) (w 0x1dd43a887b110b6 0x2684042862d01d6 0x237c097896500ea 0x219c132886f000e)) (q (w 0x17040ba886d0012 0x316472f4175805e 0x43c46281111342 0xbc2df85c102ea) (w 0xa62003c00702fa 0x180c003809b0ace 0x106c1318b2a805f 0x171a0bac5350aee)))))) (q (q (q (q (q (w 0x17fc29d85f11a32 0x14bc22686a884cb 0x5d4436802f1046 0x1fe40df800910ce) (w 0x15f41324175800e 0x5844d542d18bfe 0x208c3d884b10812 0xe46004886702fa)) (q (w 0x1ab433881bf11c1 0x208c16e8a830733 0x1ac29b87b102fa 0x5ec3ba80070ff2) (w 0xe0c132800910ce 0xf1e089839110de 0xaaa1ccc3990ff1 0x78e3fc81e3033a))) (q (q (w 0x166c1ea82350ac9 0x18f439880ab0152 0xb340f186750cee 0x2d3c19382e10582) (w 0x21b43fc825f0732 0x1ac20b8265078e 0x219c08983830a6e 0x58400387f90012)) (q (w 0x1dd43d8817d1046 0x2a61c8886f02f6 0x14c429a863b15bd 0xe4443780070ff2) (w 0x2eda055c0a9109e 0x17c2dc8297050e 0x2ac5fe89a300ae 0x1aa426d889912ea)))) (q (q (q (w 0x6fc185852f02ea 0x5840048867106e 0x1fe40bd877504be 0x2a40be8823000e) (w 0x21b202bc39110de 0x1fe40df814103a2 0x82c437405f800e 0x24433805f0153)) (q (w 0x98405c405f800e 0x21b40e880a88157 0x24433805f0a6a 0x21ba02fc0070ff2) (w 0x2a6436811305a2 0x24cc42d8d2908c1 0x44c24c84b10952 0x26aa05cc00910ce))) (q (q (w 0x1ec4204817582da 0x2e418b800910ce 0x2312054c05f0152 0x213c4af83190af6) (w 0x1fe20f1c05f00ae 0x78c20a80070156 0x2ae00488670152 0x2a441b88690579)) (q (w 0x12ac0f1800910ce 0x2a6004886702da 0xd7c07985e506dd 0x1ec4054885b1a52) (w 0x44c02f80ab10de 0x8f40ff820c80bf 0x2b4014834305fa 0x160c30180710136))))) (q (q (q (q (w 0x208c02b80070fb2 0x254c155407180be 0xcf4014800703fe 0x17c41180570686) (w 0x208c02b87d9053a 0x98c6fa409b80be 0x21b42bb85350153 0x1dd40b5809b0c1a)) (q (w 0x1fe400488670052 0x2e402f8823000e 0xa6156807110de 0x23a04dc7d90629) (w 0x31d4157802d0a82 0x1662016c5c7026a 0x17242bb85db1192 0x9343ba85350836))) (q (q (w 0x2441a0855710da 0x1fe400488670136 0x21bc05c8057000e 0xbdc3ec82cd00e2) (w 0x26e02f88230052 0x164c208825b02a5 0x13542de869918a2 0x2304395887f107e)) (q (w 0x21a42ed87430e96 0x2e40048867106e 0x15dc038886f0b92 0x21b400387f90a6a) (w 0x284114809b0c1a 0x208c3ec8029059a 0x30464d402980be 0x216c0898d29049e)))) (q (q (q (w 0x1834456407180be 0x1d3c31780708137 0x2443382eb0592 0xbc43740718052) (w 0x17c4118071005f 0x6fc03d832c8157 0x55c4c2814480f7 0xbcc097823f01d6)) (q (w 0xd0419e88c51726 0x21b42bb807b0606 0x296c5cc85310156 0x34a4038886f0c06) (w 0x1fe408987d910b6 0x17c4118057000e 0x15cc39340718052 0xcf412682cd1786))) (q (q (w 0x112c31286030682 0x67404f40ab8aee 0x1504301821f10de 0x15c055884f151a) (w 0x219c255805f1046 0x37c14785850012 0x1c400387f90052 0x9346c1884e813f)) (q (w 0xb344c68343151a 0x1a7c4aa872b0542 0x27c181832d0d36 0x15c0048867051e) (w 0x1c406f805f1046 0x1c3fc85350052 0x12ac175861c800f 0x1c436802f01be)))))))) (q (q (q (q (q (q (q (w 0x24433802900e2 0x1e3d8805f1046 0xa60a586370ff1 0x10b2017c1850bdd) (w 0x56426080350752 0x1c0403b871106c2 0xd623e83630d6e 0x1c0401a83f505b5)) (q (w 0xf6423e83630d6e 0x1c0403b86cd0e22 0xd8423e83630d6e 0xd42a083ae806b) (w 0xd8435b870100ee 0xd4201ac47d06c6 0x15e1d783a700ee 0xd441d5808b0c21))) (q (q (w 0xd8429286b703fa 0xd429e847d06c6 0x38142d18ddc80bf 0xd8c02b85250c7e) (w 0xeac02981fd0d6e 0xd429e847d00ee 0xf1201ac05f06c2 0x286a02bc4cd0ace)) (q (w 0x2341b089130b3e 0xe9c21a898f0056 0x14f401a83610756 0xe0c041863e8057) (w 0x169202fc53d06c2 0x17c4bc85670bfe 0x39041c083a107fe 0xae29e83610056)))) (q (q (q (w 0xd40158011131d 0x89a008c36108be 0x15a015c015083e 0xeec1d3845f0862) (w 0x14f40fe8351076a 0x15e1b080110c36 0x15c015842916e9 0x14f400883f306c2)) (q (w 0x14542cf8c4a8057 0xfcc01583c116ea 0xd840fe80110c36 0x41c34740118a7a) (w 0xca416783308057 0x230444a84d9020e 0x4623d801080af 0x17e44a88c11245))) (q (q (w 0x41c0df8bf30235 0x236341849e80e3 0x230444a84d91245 0x13642bb805e813f) (w 0x1fd40bd842680bf 0x1d9c16e88e70f0a 0x25cc19084c903d2 0x1fbc0b6844b0616)) (q (w 0x13fa055c5850042 0x29ec3d140b9882a 0x3cc21940df8f0a 0x843f7817f0166) (w 0x843f780df08ee 0x76a06fc5770b92 0xd4c060839714d2 0x29c41b9845f08c2))))) (q (q (q (q (w 0x100c3fa87850ece 0x1414605817f0306 0x1fe401087ef0a12 0x1e1208dc60b08ee) (w 0x142c0bf8183046e 0x46c24c89ad0846 0x1fbc06f88010c16 0x841fe84770042)) (q (w 0x32143fa40df8ba6 0x6644a387850ece 0x1414400817f0306 0x130c07d811b0a12) (w 0x1fbc06f80a30c02 0x37e23b87f90042 0x843f784c90ff1 0x1d7435980aa81f7))) (q (q (w 0x1fec56787f918da 0x843f7830b01be 0x17fc0e8835e8157 0x3ec3c280ab1002) (w 0x1e8c06f87fb06ae 0x1fec0cc804c8157 0x26543c284c90a8a 0x1efc2a08361006a)) (q (w 0x13443fc80210fde 0x37e23d85850156 0x1fd405584d10cfd 0x169206fc7f901be) (w 0x22bc45a83f70802 0x17fc055853b0ace 0x1fba06fc0df1002 0x13443fc80210f6e)))) (q (q (q (w 0x3ee06f88030156 0x7143518bad1c91 0xa3c65589c50eba 0x1e141af830b05be) (w 0x1fbc3f885c901f6 0x2ac26887f90042 0x320a07dc0df1006 0xd5c3fd80fb09f2)) (q (w 0x20040a480ab01be 0xd5c3fd80fb0c16 0x1fe405584d101be 0x22846268a028157) (w 0x2ac3fb887f0eaa 0x37e12c85d307fa 0x1fdc07dc0450ff1 0x5cc05c411b8156))) (q (q (w 0x164c10c831e8173 0x37c08d414584ba 0xd5c45987fa81bf 0x1e1406f8801183a) (w 0x200c3db87f88237 0x46c06f8801183a 0x46e1fe8a0281bf 0x37e06f80210fdd)) (q (w 0x16420a4c4b50715 0x8ac59a4153880e 0x21cc34c41c597a2 0x200453f82ef18a2) (w 0x141c3058403023a 0x1e14242817f0a12 0x23044908ded163a 0x1d3c3a187490d66)))))) (q (q (q (q (q (w 0x1e8c1fe84b50bb6 0x1fec26e84df0b92 0x11401083570fde 0x37c26887f9126e) (w 0x37e05587f70fe2 0x52423682490e85 0x2ac3fb80450b92 0x1fd43fc80210fde)) (q (w 0x47645988010f46 0x5943fc83731961 0x2ac3fb811d0f0a 0x843f787a30fea) (w 0x52616e83e2823b 0x47406f85d30995 0x2ac3fb80fb0156 0x37c49b84ca81f7))) (q (q (w 0xe208ec0ab09ce 0x11201cc4570792 0x228408d403f807e 0x37c24c8b270eaa) (w 0x1142e480210006 0x11208dc0ab0fee 0x1d5466d40cb8196 0xe0c06f84990196)) (q (w 0x1142e480210fde 0x3ec08d84df09ba 0x2002010c0ab0fee 0x1fec07d8021174a) (w 0x112010c7f9023a 0xc00440ab87d6 0x130c30483f08197 0x130c0c2818e81bf)))) (q (q (q (w 0x242c07dc4770c12 0xc0c35183fa8237 0x6fc6c9807b0e36 0x218c2bb8cf30042) (w 0x12141b988b30a62 0x32c003884d196e 0x22c4304811b0316 0x8207dc0fb051e)) (q (w 0x18c08dcaa50fc6 0x3ec458851d0fa6 0x476552884c81f7 0x22ec45887e314fd) (w 0x63c48785f0831f 0x1314686418f9162 0x14a43c941d18006 0x3ec30481d10012))) (q (q (w 0x35446eb87908013 0x216c08d884c83a3 0x242c00488bb1162 0xc294411b8a1e) (w 0x46c287890b0c12 0x32c2628d688237 0x13ea0edc0fb0236 0x15bc21e819704e2)) (q (w 0x121428688631176 0x13142f4855d0316 0x3ec45886090196 0xbcc08d8009031e) (w 0x3ac04e418f83b6 0x89421682710e7a 0x14341ed87c5087a 0xbcc5c9818f08f2))))) (q (q (q (q (w 0x62c06584c503b6 0x3ec00488bb0236 0x1254004c8b10c12 0x2cec0608582813b) (w 0x32e1b985330832 0x218c70684fd0b4d 0x6343b984bd0196 0x2a94010859502c2)) (q (w 0x1e44004885b020e 0x276458884d013a 0x27604e800901bd 0xc3ec80090459) (w 0x41c4474009813a 0x41c2bb84668197 0x3ee05a804481bf 0x46e55e86210625))) (q (q (w 0x15dc4ba88c10de1 0x63e586879a831b 0x185a0cbcab50bb5 0x26207fc0ff0206) (w 0x228444540998602 0x2b645da41db9212 0x17244508a9b1406 0x384147844105be)) (q (w 0x29c1cb41e3819a 0x1b444eb8179081e 0x2d2426e84690cc6 0xc7c64c8dc1124e) (w 0x1b0c37587550642 0x3340f186ab0d36 0x2c2422082df01c2 0x29e4df80b50b92)))) (q (q (q (w 0x114c057866b17ad 0x259c355874f0e3a 0x1a544aa862f0c82 0x326c19c84a10966) (w 0x17244df80a707ba 0x1dd2053c44105be 0x2a52057c7730006 0x22645fb80b58b76)) (q (w 0x34c0b283950c92 0x1d0405741798956 0x2a84137826d10da 0x6fc1598021035a) (w 0x12ac17a87d9036e 0xe3c056843902f2 0x2be42d80071216 0xe3c2dd8c370d55))) (q (q (w 0x5cc16689a70642 0x63433641798616 0xc2c29a81a303c7 0x68c251886c8347) (w 0x14ec28b41a3833a 0x33342f841e98ace 0x4642d441ff8c02 0x19b459a87c311c2)) (q (w 0x15dc0c681b10d52 0x1e4c436853504c2 0x4660e6830b000e 0x7fe60e84c303fd) (w 0x18606a80611255 0x256a105c0070b2d 0x111435c84a706b2 0x46c1898293016e))))))) (q (q (q (q (q (q (w 0x24ac036805900c2 0x47c4aa86ab12ce 0x5cc15386950ca2 0x21a4495806d01ae) (w 0x7fc4338173106e 0x17fc29d85c70f26 0x1661058323000e 0x14ec02c819d1995)) (q (w 0x1b45858a0880b3 0x17840bc81a280c3 0x1e4c60e84990022 0x6fc0ff8867000e) (w 0x1ec202cc1e900b2 0x19443578a9d1812 0x282403086750ce6 0x7a40ce8059109e))) (q (q (w 0x1e4c0b9883710d2 0x1660ff8867000e 0x186156845b0bd9 0x16405bc1ad0041) (w 0x81a08dcab101af 0x1ec415389550d56 0x67406b811b0b2e 0x14fc00381ff10ce)) (q (w 0x160a02cc0590042 0x3884244845b00c6 0xe0c003879303fe 0x161402c88230082) (w 0x179c14c40d7983a 0x16441185ff015a 0x1e4a08dc0d7183a 0xa62c280070052)))) (q (q (q (w 0xa42e580610911 0x1041c185ff0236 0x7fc2c280591046 0x1e4a014c0d7000e) (w 0x2b4020c00700c6 0x2a43ba40598c8a 0x1f6402085770496 0xa443680210a6a)) (q (w 0x1ec443381670c06 0x16424c80070f26 0xdfc61a40418012 0x208c0df811880b3) (w 0x10601480210082 0x5e2030cdf30b85 0x18443384ab015e 0x104003879310b6))) (q (q (w 0x2a60d682aa80c3 0x2b441180610f61 0xee2030c0410152 0xaa421b84db095e) (w 0xc2c05c85cf0ba2 0x152c411822914f6 0x20dc43482cd015a 0x1ec40b387d90aee)) (q (w 0x213c014886d0a66 0x18428788671436 0x2a400387930082 0x2a402040298082) (w 0x2a62a1851680c3 0xa403085e3035a 0x12fc3c940298082 0x1060148317000e))))) (q (q (q (q (w 0x1e4c02080631045 0x82014c029000e 0x3a4157404183ee 0x18e3a8845480c3) (w 0x112057cc13176d 0x4440de40b983f2 0x121c2bd870081af 0x92c01640d781ae)) (q (w 0x44c242860f03da 0x7ac157411b8316 0x46c0c58cb7090a 0x5e630c87d48237) (w 0x172426c89db091d 0x68e3d787730602 0x144166800706be 0xd7c42e41ad815a))) (q (q (w 0x33f447441ad835a 0x93449a8021005a 0x21c465483150682 0xbdc003811300e6) (w 0x46c2c288bb05e2 0xb615680ad00a2 0x17240dec3d10bb5 0x1c0d6802d0952)) (q (w 0x46c0568051059a 0x161445d824b055a 0x24407d8874805b 0x3e607c81ed062a) (w 0xab417b80070226 0x6b60be802d0236 0xd04139835f10c5 0x6b40bc80a1062a)))) (q (q (q (w 0xb415682f702fa 0x12641d98300805b 0x4d435d808e82f3 0x11fc22c837518ea) (w 0x183415683350896 0x68c431408f805a 0x43c06b806309e6 0x213206bc375025e)) (q (w 0x3e20d1cb6f0786 0x121c53b81a3037a 0xbdc166811301ae 0x1c26c85c9066a) (w 0x5e4010802d0c1a 0x46c04780ad00a2 0x18ac19540d7855a 0xab4016833519c6))) (q (q (w 0x6ac0fb40f9939a 0x49e08781270e02 0x4ac03f85890e01 0x273407c85c5024e) (w 0xcd4199860d01ae 0xcba06bc2ad005a 0x3e6243812f0af6 0x176c010815b0e85)) (q (w 0x23a093c4b5029a 0xdcc093885d0b1a 0x15dc2e488510a66 0x1c306887501f2) (w 0xcd40568051059a 0x35c3d98871005a 0x542016c11b055a 0x6fc5078d930be6)))))) (q (q (q (q (q (w 0x1b74010889512ea 0x21e43dc8275029a 0x14c4637837310c6 0x1c65b8485027e) (w 0x23e01680f30182 0x57c0ab82f116a9 0x11c00083150ab6 0x44c0f681110266)) (q (w 0x3a404783450316 0x1214307802d01de 0x121c0be8308808f 0xb407780e9068a) (w 0x17c4047c383012e 0x292a06bc02d01e6 0x5f40b580910606 0x35c02880990ad2))) (q (q (w 0x2c3426c89490c1a 0x24ec499811303da 0x1c023885d011e 0x87206bc02d01e6) (w 0x340c4ba88c10fae 0xb6436e84dd0abe 0x19fc2998a0d05da 0x12d4592827506e6)) (q (w 0x23dc43887b310a2 0x1cc02284410b92 0x23c023802d0182 0x1a42047c00701ae) (w 0x3e602280ef8602 0x5f4048851f0629 0x3cc06080f910ea 0x35c08981ed005a)))) (q (q (q (w 0x23c04b8373008e 0x3bc43a4091800e 0x25c1b980910c1a 0xb407980c1011e) (w 0x1c06b8045008e 0x11e03a8020805b 0x23e14782010041 0x242435e835903f1)) (q (w 0xdec3aa84111946 0x2c343ff8b270596 0x13642e484a90882 0xb403988f701c2) (w 0x24407d80968123 0xb45118e568123 0x1eca06bc5c90122 0xa3c2208ae10122))) (q (q (w 0x191c1964091805a 0x25542aa88990546 0x1540f0866f0cda 0x42440e81330182) (w 0x1cc0df808f01fa 0x11bc65b8531090a 0x84016828f0882 0x54437d88be81df)) (q (w 0xd040608303162a 0x3f45a4824d103a 0x6fc047837301de 0x2b840be80730f6a) (w 0x24465b85310c1e 0x35c1478021145e 0x1eb2047c02d0882 0xa3c2208ae11582))))) (q (q (q (q (w 0x23e0478091005a 0x14d443f8b2f1b25 0x172429040918aee 0x23e047800681af) (w 0x23e0478045000d 0x2204586803510b1 0x1e400380930c1a 0x3e601a809281df)) (q (w 0x3e442c8b0d16bd 0x24c03c80ef14b6 0x18c1ce40ef800e 0x237c34386c100aa) (w 0x6fc26c80fd077e 0x25c5b888750402 0xb4147847f000e 0x3f43cf813281f3))) (q (q (w 0x322415c817d0c8e 0x19b4352885312ee 0x1cc0ee84d9161a 0x15dc03d81bf051e) (w 0x1c94617411b805a 0x934179897504e2 0xdcc1a0833d1b26 0xc0c08d885102fa)) (q (w 0x44c0f6857700f6 0x1c29d80f908fe 0x296c2988021005a 0x3e618e80ef0c06) (w 0x3e407786031429 0x2a3442640f9806a 0x180c0038b0d0237 0x3e4077809d10ba)))) (q (q (q (w 0xe0c2f8409d811e 0x3e404e809710c6 0x175a04ec08f01de 0x15741878217026e) (w 0xf0c4e287430d1a 0x14dc0df8b410532 0x13642e4828f039a 0x5f418a834081df)) (q (w 0x36a4140811303da 0x32dc42e80ef0042 0x218c30680070a76 0x2740168073012e) (w 0x23940a74097811e 0x32dc42e8b0d109a 0x23c18b8543000e 0x2fb415140ef812e))) (q (q (w 0xdec644864700de 0x244352866d0d1a 0x1cc58684d903ba 0x6fc2e48559051e) (w 0x1be01085350aee 0x44c307885d000e 0x25c016885f013a 0x1ba07cc08f01de)) (q (w 0xb442f809d0226 0x1c04780ef012e 0x2d1432e855880df 0x1bc4b585c90aee) (w 0x2a34426800706e6 0x8429a81bf01f2 0x274039831701de 0x1be04b808f10be))))))))) (q (q (q (q (q (q (q (q (w 0x9dc3aa408f806a 0x15dc0168b0d1a0a 0x25e003809d011e 0x21fc67a84df1789) (w 0x3be2bb88c10dda 0x3e62ed8ab50549 0x1a3407c82eb0f65 0xa3c0ce80ef0e86)) (q (w 0x1c679860f0152 0x15742af8561012e 0x11fc01680730aa2 0x25e04e85c900de) (w 0x365c3d9860f0685 0x16442c98415049a 0xb3417587ad0a66 0x2743a187250bb2))) (q (q (w 0x44448040a9805a 0x1c0400380751a0a 0x27418b80eb01e2 0xf3a03ac06f08fe) (w 0x32a43b180ef98ea 0x3e6037847f0226 0x1d407c84d9000d 0x2a4460887f0b0a)) (q (w 0x17242bb808f012e 0x1c941e54075813a 0x96c34c894b1142 0x137c26e871312ea) (w 0xdcc048852d168a 0x1cc438803510a2 0x6fc29a85770b92 0x22840cb8c9a8123)))) (q (q (q (w 0x11a443f409792aa 0x1c4c3aa82b91b26 0x6fc29a85770d36 0x183c19e82cd012e) (w 0xc3c65480070122 0xa3c6a6807b0606 0x1bc23f802d0226 0x14d42bb809d0b92)) (q (w 0x1eb203ac0750042 0x1d5445082c9011e 0x1d40038d05161a 0x1d604e802d0aee) (w 0x1ee203dc09b00dd 0xb4343877b0746 0x1364037847f013a 0x1bc04d8075000e))) (q (q (w 0x62c5cc80ee811f 0x1bc047887508fe 0x2982048c07500f6 0x2264339832d1912) (w 0x6fc64d868d0d26 0x183c0c5887900e6 0xbac65b8531000e 0x27404788750f72)) (q (w 0x26bc01b80c1005a 0x1d4037807b0122 0x1be2a18020806f 0x1ec43a8cb7006e) (w 0x8201bc075011e 0x59c4ee407583e6 0x2bfc3ca407b8962 0x1104582408f89d6))))) (q (q (q (q (w 0x217405e886700a2 0x26e287838e8123 0x2760108aa50db1 0x17742d6824d0b39) (w 0x32ac2fb84d10aea 0x226435186a90eba 0x6fc2e4830b0576 0x182c0a585470f8e)) (q (w 0x41c04e83830862 0x841a287010e1a 0x31bc380409d869e 0x20c04e40a988ee) (w 0x14ec101836b0706 0x1b6c0f68701008a 0x20e1a7870d0152 0x5cc2e4830b143d))) (q (q (w 0x1d3402e870c813b 0x28dc0ed85d70eaa 0xd4c0f685170aba 0x1b6c25485c9069e) (w 0x332c37b80830e5a 0x27202ec70117d6 0x20c39685170aba 0x7b424987c709c2)) (q (w 0x14ec66586f7069e 0x1c32041c70117d6 0x7b40418021154a 0x1741a781fd0db2) (w 0x66202ec7010a76 0x2c7402240838862 0x2a64fc8044813b 0x112077cb8b0089)))) (q (q (q (w 0x4f402240f99536 0x4ae2a88854824f 0x2d0209ec02d03a9 0x1544520413f8a6e) (w 0x53e4df8044829b 0x1220abc22f0389 0x84c12340498342 0x1d34220865482b7)) (q (w 0x57e02285c90a42 0x820bcc5490041 0x69c010417d84f2 0x65e13580208317) (w 0x820ccc27f0041 0x153401041a18502 0x69e14180208347 0x82042c0850041))) (q (q (w 0x22c01040898112 0x1fe03f80208117 0x820d5c1c70041 0x6bc01041a98352) (w 0x6be0f78020835b 0x820dec1f50041 0x7340da402183e2 0x159c29d8514836b)) (q (w 0x71637b805d0e02 0x6d20e3c0b70a35 0x73628a851b0446 0x75640f80351041) (w 0x1c040e3c179038d 0x121470541db80ba 0xdcc05441dd82f2 0x1c3439686d90db6)))))) (q (q (q (q (q (w 0x1bd4242848708fe 0xb9465a40a9806e 0x12a438681eb807e 0x182c39686b50db6) (w 0x174c02e87010b8e 0xed401b86f5038a 0x2a408981ed0782 0x732054c7010a76)) (q (w 0xb7c4d541cd8a76 0x17407b846283db 0x6a07bc4770152 0x7142e484d9173e) (w 0x1cb438680a90e46 0x12e43e5401b81ee 0x52c30683731512 0x36438683450342))) (q (q (w 0x2a4391801b0db6 0x241c38640f78e02 0x1c8c00d86db05be 0x3dc37a81c50152) (w 0x6e02e8701039a 0x1c8a07bcba50e01 0x3dc36c80a9154a 0x6c02e8701038e)) (q (w 0x17407d872c80bb 0x52c26486f4838f 0xd1402e872d038e 0x76a02ec0a90e46) (w 0x55437a401b8036 0xd1400d8aa50296 0x6e0548723038a 0x2a940aac1790b8d)))) (q (q (q (w 0x11dc30580f70db2 0x1c8c380801b0e5a 0x1c3402e86db0152 0x1765e8861e8037) (w 0x354090801f0545 0x3de2bc8152803f 0x43e088810f0035 0xd842a086d50099)) (q (w 0x11844cd82ac82a7 0x2be057832c838b 0x171a0e3c5ff02a9 0x2dc2c541cd80de) (w 0x13c0d6801a83b7 0x5840de80410176 0xa3c3e78503049a 0x145a027c30b0b92))) (q (q (w 0x6f205dc0410b42 0x184c2e341ad836e 0x14d40f181e083df 0x28c41f141e384c2) (w 0x21d20f8c037104a 0x1ddc43b8deb038e 0x37140bd80550046 0xda4661812f0262)) (q (w 0x21c40f880c108c6 0x7c601b882510a2 0x4bc0998047129d 0x7cc5cc8cc283e7) (w 0x7cc0b081f083e7 0x2dc2d741f183b6 0x2443d941f380de 0x7c40f940918182))))) (q (q (q (q (w 0x217402284410286 0x7c601b882503e2 0x7d60208e5d00e9 0xaba0fbc5331bf9) (w 0x7e601b88250122 0xc2c053c0a70089 0x21c441d81f903fb 0x214401b88250226)) (q (w 0x7e60f8847f10ba 0x11401b81431049 0x11fc42e80b70882 0x184a0a1c1f903e2) (w 0xeac2d18361017a 0x1040fa8053075a 0x171c045803700ea 0x1120f8c4870346))) (q (q (w 0x2dc01a885d009e 0x22c01b88251076 0x50c0f884870346 0xcb40798090809f) (w 0x1ddc54f86a91132 0x4c40998dc502f6 0x44411d40918616 0xdc41280911986)) (q (w 0x2462a08487009e 0xec0748dc5025d 0x330c01a885d0f9e 0x21d42be85ff10ee) (w 0x6fc12f830b03c6 0x21c04087770036 0x20ec048805500ee 0x121c0278037104a)))) (q (q (q (w 0x7457b8bec8077 0x113c22984b501c6 0x21ec353810913ae 0x5440228441029e) (w 0xdcc18586bf1846 0x1dda00ec1bf0a6e 0x5840bd8055083a 0x80203bc12f0262)) (q (w 0x3cc03b80fd152e 0x1afc00e885d08fe 0x44c43881bf0616 0x13c29b8037104a) (w 0x7601d885106e6 0xa8c43b819d03d1 0xd6a03bc28f077a 0x1af429589e103ae))) (q (q (w 0x188431180e51b72 0x364c2c0807717da 0x19cc5338b5d0d52 0x2264085810912aa) (w 0x21d4100869b0d3e 0x50414789fb014e 0x21c441d81bf0616 0x214400e83730a6e)) (q (w 0xdc412804f0076 0x10343ed401d8226 0x2fe418388288077 0x16045d1404f84ae) (w 0x6fc0a04077861a 0x4442840818a6a 0x8340c58040810f 0x6a048c1ab0096))))))) (q (q (q (q (q (q (w 0x3e00780150032 0x332a004c0091041 0x6ba00ac179016e 0x139400740198122) (w 0x219a053c6cf0123 0xa5416140e3803a 0x195c319813b0b9a 0x6a072c2670d12)) (q (w 0x3600b800d0026 0x24244508a530719 0x14c0fa40138952 0x224020401780ea) (w 0x38c3ca40538332 0x45c33381a480eb 0x88207ecbed01fe 0x4c3a285df004a))) (q (q (w 0x812009c4a91142 0xb5c5e74025851e 0x44609585d681ff 0x2a208bc2df039d) (w 0x35419f40a981e2 0xc2c1f1835d073e 0x1d52078c17305be 0x17e41904131812e)) (q (w 0x1094217800e8267 0x2094254882c8277 0x50e30681548283 0x20fa0a0c1411041) (w 0xd920a7c40511f6 0x326a0aac4450886 0xddc04a418b9312 0x25d4490852718d6)))) (q (q (q (w 0x6ae0068314834b 0x2c8a050c00d0141 0x345c741cf801a 0x78e0068b9283af) (w 0xba0f4c00d0495 0x3410a402f801a 0x136006804c83e3 0x620a9c00d02a5)) (q (w 0x2bf45e1400d801a 0x6629c8577037e 0x1d0c3a485b70349 0x36417580d7166e) (w 0x78206bc5330aee 0x115a06cc1bb02ae 0x5545f3415793ca 0x193c4848a6708a2))) (q (q (w 0x55603681570c96 0x21e40aa8385176d 0x25d422885b70e0e 0x20f432586491212) (w 0x142a0aac06d024a 0x454709413b8276 0x7b4185818b012e 0x55e16f828f0b92)) (q (w 0x6520d2ca3d10b9 0x45e18582df022e 0x4320ddc2dd040d 0x6a4020851907ae) (w 0x4360fd817d0ad6 0x5f60d781cb0081 0x27120d4c6e70129 0x2f12057c0af0b62))))) (q (q (q (q (w 0x2964346856107da 0x129425b88cd058a 0xbac14785c901a2 0x148c1198c428397) (w 0xae45f28217003e 0x30ec45085c9051e 0x1a844f98104803f 0x85c3408c430c42)) (q (w 0x31402b87430d1a 0x13642e4828f01aa 0x15e1f2830f0622 0x39206ac30307c9) (w 0x255445080c5042e 0x131c34d8a59045e 0x41c667830b1856 0x3162e482df051e))) (q (q (w 0x255444a8a970541 0x396090864b0c92 0x12c416488a3188d 0xd040cb81e2820b) (w 0x6fc05741e3867a 0x2be14783730a6e 0xdcc29b813f190d 0x17d2035c41700d6)) (q (w 0x1a740dc41f99382 0x24740dd41b9814a 0x173c6a041ff82da 0x4cc073840b01b6) (w 0xb740dd81ff0292 0x42418584d902da 0xd32073c46b0216 0x2a2100c4d9111a)))) (q (q (q (w 0x40448b40a981d6 0x4d2075c16d0962 0x189a054cc690152 0x2d2437d41018a72) (w 0x113c61189d68407 0xdcc22081510d7e 0x5a60b4802282a3 0x21bc4408b0d0935)) (q (w 0xbac25889dc840b 0x1a420c8a26840f 0x2514151420b820e 0x2c343d6420d853e) (w 0x82c42842138f72 0x1e6a105c07510ea 0x41c3c742159696 0x85410bcb0d00be))) (q (q (w 0x13d438787030ca6 0x2c343b8421589b2 0x8663ba877b0eee 0x21b43d88105109d) (w 0x20ac586881e820b 0x87e0688148843b 0x87c3cb80e70f1d 0x233a10fc073043a)) (q (w 0x87c1094221820e 0x209429980de843f 0x87c03a887510a2 0x1da4109421f8052) (w 0x10541034105820a 0x172443687b1109e 0x8540c08062840f 0x87c014821302c2)))))) (q (q (q (q (q (w 0x82c10c421582c2 0x85410f80290302 0x81c437420b82c2 0x4141298880840f) (w 0xaa082c20709b2 0x1ecc03c80d105d6 0x82c082807510ce 0x21e4073420b82c2)) (q (w 0x5ec03181fe842b 0x84c01b84d9043a 0x18e1058007003a 0x32a0bdcb0d0051) (w 0x5ec3cd8b7101a2 0x63a0bdc02909b2 0xa4109817b02ce 0x85c3248b4a82f7))) (q (q (w 0x5ec42b878f02ce 0x1e620bdc0290426 0x14cc2bb8b4b020e 0x214403a887506e6) (w 0xbec0d5418f8052 0x2a940d5c1e3039e 0x58c41288d70eee 0x21443d9818f02ca)) (q (w 0x18c014817b00ea 0x1e4c0b3820682f7 0x5ec082418f8f62 0x1e6c586878e839f) (w 0x63c10981cf02ce 0x72c0c5418f82f6 0x62e2e482eb01a2 0x21c443387b300f2)))) (q (q (q (w 0x1d443a88511076 0x7fa0bdc17b031e 0x85400384d9082a 0x1c0398037043a) (w 0x1cda0c7c0070426 0x52418580c11702 0x1c26c816d05ba 0x874001818f10ae)) (q (w 0x4140038213006e 0x74109821d02da 0x18c0bd8037000e 0x21423f80a880c7) (w 0x1e4c147819a810b 0x2a6014886f000e 0x23043878be30119 0x227432486530462))) (q (q (w 0x2d2c16a82e713ee 0x4160688957020e 0x17e08f805f0c91 0x1e22082c0730209) (w 0x171c301817b83aa 0x68c022838311ce 0xc2c5bf81ba831f 0x209a0c7c18f0aee)) (q (w 0x2320e5c797006e 0x1c0c188830f1b1a 0x23647f87c90d1a 0xae406d8349093d) (w 0x1a94700808d0e06 0xa3c03981cb11fe 0x23604081bf0a6a 0x68c0f7418f831e))))) (q (q (q (q (w 0x63c3ce808d006e 0x1141c188e709b2 0x18c05484d9020a 0x218c2718148811b) (w 0x18c1c1808d07c2 0x1daa046c0a9008a 0x1e2421c8105810a 0x20b20a4c1610c06)) (q (w 0x171a0c7c79d006e 0x8320a4c1a30292 0xc3c4bb8c890092 0x1f24352868d0622) (w 0x14d414781bf11fe 0x13640c781490093 0x5ac47383e10396 0xe0c046816702da))) (q (q (w 0x2a4039804500c6 0x52601a879c811b 0x11d20b5c0350f35 0x20820e7c3e109b2) (w 0x73a0f1c791006e 0x68c2e341ef8706 0x26aa103c48703ff 0x18c0f784b105d6)) (q (w 0x73a0f7c0a9011a 0x18c1c181ef02da 0x17a046c08d0152 0x7fc30187bb00ae) (w 0x41c3d7847b10c2 0x1e9c3da87a90712 0x1eba02fc7b90992 0x1dfc3d88045006a)))) (q (q (q (w 0xdc05987a68153 0x17c054c77f0152 0x2343dc87b100c6 0xae434e887e80bf) (w 0x180c0db84d90f76 0x66423d85c7037a 0x21843d781a30112 0x1dfc1478389020e)) (q (w 0x1dfc0b88761006e 0x29940544089806e 0x1ec43dc805f0112 0x7fa02fc063011a) (w 0x1e0446c885d08f6 0x242444c88cd013a 0xa3c325864912aa 0x15044884089820e))) (q (q (w 0x11ec29a8a5506da 0x1e446c885d0356 0x6b2046c825008a 0x1e0415c81a30332) (w 0x234466868d1132 0x5840b180550eee 0x41c0448b4b0242 0x22641280d1051e)) (q (w 0x22416e808f0055 0x21d443387b301a2 0x18c02f80e300ea 0x18e23b81cc80bf) (w 0x18c42d84b501ad 0x183c014886f10d2 0x9340c283408113 0x6fc19681e10606)))))))) (q (q (q (q (q (q (w 0x2264339808900da 0x34464d868d0d26 0xa443782eb0a66 0x21b442788230c1e) (w 0x23628780088113 0x139c03c8089008a 0x183c0e640a980be 0x209c0c540d788ee)) (q (w 0x217c0c54121903e 0x27409080d7109a 0x34464d869512ce 0x1a32090c07305d6) (w 0x3440838c9b1566 0x6b617580890317 0x58c1a081990ef5 0x183c015830302c2))) (q (q (w 0x6b4090882b14b2 0x22406880a905d6 0xc046408980be 0x23627380790052) (w 0x4ea054c0070f25 0x32a42688b850d9e 0x1cc2738049168a 0x183c0e5847700c6)) (q (w 0x2a401b878f06e6 0x1244bd87908093 0x2340548037051e 0x1bb2024c05f0112) (w 0x18e2bb88c10cfa 0x16f42ec84df0d31 0x23043a7887f108e 0x3534150868d0c5e)))) (q (q (q (w 0x4862e48577051e 0x394209dc0a900e6 0x5fc09a812f00fe 0x1214175813b0182) (w 0xc3c5df41358f12 0x353438d80c901b6 0x1724080812103ee 0x4d40df837305d6)) (q (w 0x2a440f81cb00e6 0x2082064c05f0112 0x12406440db92f6 0x1e6a024c05f011a) (w 0x124046c82b006e 0x2cc03c40498112 0x16ca044c4e70052 0x2240b281070616))) (q (q (w 0x215a044c05f0092 0x124044886d0442 0xc8453a85908113 0xc2c23286a90e4a) (w 0x130c2f4855d0aee 0x326299860108ee 0x32448584850399 0x1e4040860106e6)) (q (w 0x2cc05482dd09ce 0x326044804900be 0x1e4022850f1099 0x17c06480b309ce) (w 0x32604480a90092 0x1e4022850f10c5 0x5a41c9410189ce 0x1214147899710f2))))) (q (q (q (q (w 0x3243cd81010ba6 0x17c02480890152 0x17c27382508093 0x59418581e68113) (w 0xa410387bd1216 0x1e404082dd0c02 0x124044805f09ce 0x20417f88628103)) (q (w 0x139c03c80290006 0x20602f80490902 0x226240860f03fd 0x1cc17580d10241) (w 0xa3c06d844b02f6 0xe0c1f080891046 0x36e19288228193 0x62a080c5d30259))) (q (q (w 0x1db40f1412185d6 0x32406d81010242 0x326040805f0092 0x36e06480b30101) (w 0x5840b280850f35 0x21e40b480230ef6 0x18a431781948047 0x36c0118863096a)) (q (w 0x8e064808105d6 0x174c024812d00bd 0xcc43140498102 0x32404080490166) (w 0x4b43d640238046 0xdc3bf80d7154a 0x1cbc07b894a8067 0x175416b82e90386)))) (q (q (q (w 0x2a3c59484b30942 0xa3c0838b030f96 0x1eb429983730882 0x1dfc3da87a90112) (w 0x1ebc0e888d1006e 0x1dfc04d87bb0066 0x1ed43d487b1006e 0x139c04d80788067)) (q (w 0x1ee2024c02300be 0xcc02487a70166 0x8e01187b900be 0x3a019c02910dd) (w 0x52442c40498842 0x1e3c01b881e80bf 0x213c2f588228103 0x312042c07310d2))) (q (q (w 0x1edc1ae84dd02de 0x297c1de4089820e 0x1ec204dc28f037e 0x11dc433828f0336) (w 0x8c01988230286 0x3c425681ec8167 0x136c0a740c582e6 0x21a441b80c48193)) (q (w 0x31642d80b30066 0x1d5419088a51955 0x55c04b84990d56 0x219c30584770616) (w 0xb7c01185c9018a 0x2ce42d80b30066 0x8c41180f50109 0x213a042c0b310b6)))))) (q (q (q (w 0x8c2c2819f0022 0x2cc42d8869106e 0x8a042c0850066 0x219c059c47718de) (w 0x5f2042c85b010a 0x31630a81d703f6 0x21604282390065 0x32a06bc10701c9)) (q (w 0x1dac26c81f102c2 0x21401187770efa 0x18bc0f2802081b7 0xcc451286f3036e) (w 0x6040d5402189b2 0x8403c882501cb 0x15403480db034e 0xdcc011817901ae))) (q (q (w 0x13644484021810a 0x1d843d9806902e2 0x2141b9810701a2 0x1e9c07287ba80ab) (w 0x8402ac0d100aa 0x17fc306882c8043 0x35e083889c80d3 0x58402a8303010a)) (q (w 0xb340d083430676 0x8601180690042 0xdcc02a8a650195 0x214010882509b2) (w 0x10c02300d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953428020),(1,16979255381),(2,1860034479557951510),(3,1253462),(4,1139534415010627648),(5,60480119382054),(6,70124560519167615516966952),(7,14631420108),(8,16174981321),(9,1032479775828377674836450181164),(10,139104394575912),(11,1044944525963886632),(12,4169401049957609578504),(13,9798992004),(14,123155570753623),(15,312071342385323152129140238768874906591104600365015062),(16,67704421019747474479579161),(17,1966133),(18,1387177408263987241),(20,2072662),(21,3210003713942310035476),(22,12953264180),(23,132506252222516),(24,11006279701),(25,1015894),(26,14295834777),(27,1581209),(28,56497869158019043824793587025449263124),(29,2515298598248234991777954761556012),(30,4612068860133869092893),(31,436896998315532316),(32,1044931881580167208),(33,4612122915424361062417),(34,8322211925),(35,84121834545192),(36,981899631423725713),(38,594281344524473001369568575540),(39,122112945239820544485171238),(40,138548733771828),(41,8560194579840212541480),(43,309517049934625056152585707541),(44,33249039131141550169653268),(45,14647043593583743614985),(46,7748182559818357654923888069771280),(47,1135024212407812120),(48,90170222338100),(49,15237573616966897950790),(52,141303418421312),(53,3579091736498280931345),(55,1908776),(56,257517824079007811618270773256),(57,67),(58,15033171992),(59,210015110045743),(60,16912449632),(61,37783433305404295186980889),(62,1139543209761308724),(63,84121834528808),(64,109955995140120),(65,123709689569481),(66,5771796505),(67,1085490669793574984),(68,2535578531065002974194597928075289),(69,110511187370024),(70,131948912050200),(71,123155503390753),(72,123710025187532),(73,16913170556),(74,841831266642862133021270769670),(75,126038486647600382283841589),(76,138552692973661),(77,562985691106320404),(78,1531271707766267929),(79,1860047125753815062),(80,106115557081140),(81,16913277052),(82,1720443783642538031),(83,77379554494590914934702240),(84,704536),(85,391859901187727385),(86,139101174472756),(87,3468379739161312534569),(88,9298118361792853803060),(89,15101239349),(90,27808430027330176501858324),(91,11073388584),(92,1531277205459083332),(93,9482711948951261610024),(94,139103255036000),(95,436896997308899369),(97,3468379716619109343251),(98,9445777924560851959848),(99,462804790350056340991316879557594626301958),(100,549492486155345952),(103,14942159953224739758086),(106,860256254814773273),(107,3210012721141564776468),(108,115465624975076529684160520),(111,4169432582853260484633),(113,15033639008),(115,262472607989688540922607214621),(116,84122639949876),(117,37782510954693659789369373),(118,117107988783156),(119,391859900852183065),(121,117108257234996),(124,1878068120661958733),(125,53332153114697),(126,6003850754158260474279089695547413),(127,1711436584052023349),(130,64382384164863365335023632),(134,8892375595203209568296),(135,10268893316),(136,7707625171273826089460332090474540),(139,563000535318700073),(140,1080911193931325478),(141,1153038063107735624),(142,7822320255012717273113),(147,3579091736499086163988),(148,7083986621302783344665),(149,4132561606655657492524),(152,115762617180876034298839093),(153,4501428928088392564768),(155,37783027477041820805316652),(156,106390084249001693230407705),(158,7969898751338826170420),(159,1860038328989589545),(160,9298167936027263213632),(161,132505648242728),(162,911220587149068666456068571181),(163,114852565098897933273899035),(165,12952928328),(166,33853944744784538091667500),(168,144297005404620223210159605897061793415174),(169,9298239995821734567988),(170,39878949484334432012328489969550303252),(172,123709756711113),(173,2211045117290069552543044051877937),(174,8560266648430977515572),(175,436896998315434013),(181,1080981022047076376),(186,4612122918173140287517),(188,16175145000),(190,1044931882251485224),(195,436896996973256729),(196,549501283925999657),(198,1860048775490813990),(199,138546787123224),(200,3837314620636040339478),(201,4612194978517433884697),(203,106114751782952),(208,132504104607784),(209,15638011944),(210,554661215280408353074579939353),(211,132503030603816),(212,1069612233871372103602709626886),(215,1044931881714614312),(216,549499634658582569),(217,549501283926024233),(218,774709854475821097),(220,4612122915423555805225),(221,1441205211435016221),(224,563003284097769513),(226,114855922816177707003363380),(227,139104395919400),(228,3837215527698396610568),(229,7181172760),(233,8855337926987937751081),(234,864775246732394560),(235,1153045212618424492),(236,2292174754797539066595951394349060),(237,117108256440360),(238,132506251894824),(241,116553870213144),(244,140750441553972),(245,4612122918174616887361),(249,116561654743080),(250,1044925282631335976),(252,4501501001627026997318),(254,262469585601352528054832242712),(256,29319661187922094035795997),(257,2535563671855522725969492508336132),(258,1135039062056337505),(259,140750978490408),(260,106390084321065883868069917),(264,63145470000283397004500115044417675293),(265,1080973868241969180),(269,1153054011328667813),(288,111225344864159681416273961),(289,9445746396066469249184),(290,423374103127572512),(297,9298059801252393132119),(298,37782842991582287086657561),(317,1787965337627713540),(318,83568588398616),(322,15089999660526313381934),(324,12986944728737727979552),(325,127557644099636),(326,7748189985644835847037650700091454),(328,67077793128489),(333,1010196854899879905402200621122),(341,12617809972),(342,12617678900),(343,11007066164),(344,103365100077108),(346,124833028324949010525003814),(347,114860939934234693262360653),(351,2804229396311583113222),(355,140754468872253),(368,11806208965891655467037),(376,106115557187636),(380,138546787024920),(386,12618072899308124168217),(388,972888031169290375),(408,1540284404713701401),(411,16175079637),(419,58033051464417624679948313),(421,14094852756718811095065),(426,68727060570153),(430,562985691106246678),(431,140751783796788),(442,8855410017022669627444),(446,2535563670948496279326200072478766),(451,4058720595963329880089),(452,436896998315434009),(455,16980279324),(465,4612122919271846354961),(466,1531277205459083284),(472,15053020595190753755202),(475,32039854998555396451901444),(481,4612181471567513575497),(489,1153040266158088244),(496,131948912115776),(498,563003285574238233),(499,13577312602189103489072),(500,14094897806459651350560),(508,4612122919274396745760),(516,105561505579069),(526,3837215523849501810696),(541,154484739457046),(543,8782592875430665097676256128008217),(548,188022797295635),(558,7821982490538222821401),(565,436896996973256726),(568,119311306506312),(569,62128715735081),(577,70125999509340898131648648),(582,15938549880221713530900),(584,103065538317132801738752078),(587,9445777924012371411096),(589,138553028739144),(605,990910679572750388),(612,53332152950809),(615,139104395919561),(631,109958679560256),(647,16980386005),(648,1153060607324815412),(663,1441205211434917905),(679,4612194965321817595929),(684,549499634658557990),(694,9445633791772468871184),(701,7969898751338826735668),(702,140753663238297),(723,139102986444852),(727,1044951675205615668),(750,1085491220154228896),(760,139104395886792),(770,1139543211977023664),(785,1842008532686258180),(792,227055459901478),(794,1261030437329993735),(796,1085484071851622484),(801,8032705744873831707113114852130845),(808,3514649),(809,3547417),(821,114859759342613973703311405),(825,3481897),(827,3547433),(829,14942340130748496445506),(831,62128715915337),(832,1819512527466643500),(833,1842030525603495980),(834,126035128804232467466305562),(835,8855410050008354005104),(839,2213847997219260776468),(844,309519165997544756919495245870),(849,3547447),(857,3547457),(868,279807697917532495987616301081),(871,9445746396066469290144),(880,1860038328989589566),(886,210015110438974),(894,1715931938147319830),(895,89464680084040121072164881),(906,16174915785),(923,5903647235699542392848),(948,4612122919271846379549),(950,68725181423645),(956,29319919527907518755242016),(993,175926222913568),(1008,14942245541958624911366),(1023,4501514512425909108806),(1048,4612122918174616682528),(1057,210013231210558),(1061,10330361346456203501573),(1072,508960090045620249),(1096,28412966809682178847457288),(1098,3383639),(1099,1085491218744074273),(1100,3383607),(1101,2287567419519688425480),(1104,3416445),(1106,9445746396616224137249),(1111,140754468872412),(1113,16175079577),(1120,3383679),(1127,26296830094016060927975446),(1130,1067469668241768532),(1132,141295566454848),(1137,977386677893398592),(1139,119302649348120),(1141,119303454654488),(1145,954809304853258265),(1147,4612194978517433884692),(1155,3210116310531943342105),(1156,3416405),(1164,3514721),(1165,12987070831177568067609),(1167,1139534415614607388),(1168,3449173),(1174,2629943),(1175,292761466791313440),(1177,689132662241525788),(1190,2292093038966997062968499383730193),(1192,1080969473349263401),(1194,3416373),(1203,3514709),(1210,3383655),(1213,4612077878327770497053),(1215,14094852755069543628822),(1216,436896997510225961),(1221,14020088513049064284205),(1226,1139531116745236676),(1231,4612100385331260833830),(1233,170428664791078),(1234,1855518784765788192),(1235,292766964483670048),(1236,3210116313280856506393),(1237,563000535318757408),(1240,127557644656804),(1246,3449175),(1251,900803498021822473),(1253,1711498158918287452),(1257,10957874947021486030896),(1260,4612122919272450531357),(1262,37783433305410893599178784),(1264,169328817643556),(1273,3514711),(1274,1139543212446916821),(1282,1135039063399170237),(1284,1333105624627839001),(1295,37783433354935644885319712),(1300,3121433),(1309,1153060609002840277),(1311,15385147574503101579341),(1324,3210012724991264759828),(1325,140753059356825),(1326,127558450086081),(1329,1080925488924532757),(1330,105559626096665),(1335,1013419877589385268),(1337,29319845686869884097691656),(1339,131954817966121),(1346,257506036793998641153001570312),(1354,27808430166941764950343700),(1361,19647332235236435579535368),(1362,47833655091225),(1365,1540284404713824326),(1366,12986944719391476154397),(1371,15200680120022714261529),(1375,4611978786491584528416),(1386,1080925489729904665),(1388,47834259144711),(1391,140753059258521),(1395,12987070831176427577376),(1399,138551351550127),(1401,2398355979149968146454),(1404,139103322153108),(1414,62128917241929),(1415,89464347903039054343880729),(1416,2109551357672841570808838131785745),(1430,1153027620231053345),(1432,3468402264857574031380),(1433,1860038328989302806),(1434,1612356293946572838),(1436,25388807397082652290990086),(1438,4095582550115855319084),(1442,309519165886850777280309231657),(1444,1787976885251268612),(1456,77380144799411771631329440),(1457,1049455268926750792),(1463,131955623321684),(1488,436899197338763296),(1489,210015110414398),(1490,16175079625),(1491,1135017062092513341),(1495,170428463259667),(1497,1585320401255530525),(1498,20771337599837721755763337266649415684),(1502,77380144799408472895103136),(1507,10330505466592283009046),(1509,208924121587772),(1516,1720443784716361815),(1517,1711436584052072507),(1532,14905446628855839596585),(1534,257511175503540295367743766536),(1546,197366498344998),(1547,14942340134597927993410),(1548,14610298741271156064322),(1549,64077680562494620186427445),(1552,12987070831177568362525),(1553,188022595969097),(1558,2398355979150169473046),(1573,140753663336649),(1576,4612194984565888745552),(1591,16175079640),(1621,210015110283329),(1634,11806208975238779346969),(1638,17181712585),(1639,1396163717603172377),(1678,1157541660789178452),(1683,70123748740809741008863317),(1700,15238406781248693649430),(1702,8187715631),(1704,116551789518869),(1708,210014909087809),(1745,106113677393948),(1763,88520953921552),(1783,45943793214225388692480024),(1787,770030744179842629739735072788),(1805,1157564208025936036),(1815,76171182117822646281805988),(1816,9298240004617022185636),(1819,436896998315532313),(1837,7084112722092349718581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2590470 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x225404f83051665 0x44410405589b2 0x32e0a5881f013f 0x8601185850042) (w 0x840518a3b0011 0x2cb2010c02300d2 0x296401580db8606 0xcec06a8da28057)) (q (w 0x35616682eb0686 0x15402b87431795 0x3443d981070ba6 0x1cc04280d50056) (w 0x7a02bc0230342 0x192434686a30eb6 0x15437986eb13e6 0xdcc6a681070662))) (q (q (w 0x15c412882709b2 0x32c03980850b92 0x7e01080230b0a 0x183441283470109) (w 0x7e0108023003e 0x35443d782eb0055 0x2140a181a108ee 0x171a015c0230c16)) (q (w 0x182c015882108ee 0x8c0bc8021003e 0x12240bc80c4803f 0xe0c22581130286) (w 0x8c0d085850296 0x21472d80448043 0x2092010c01f0042 0x84305860d0712)))) (q (q (q (w 0x7e0428023003e 0xd2c08388cf0f65 0x1a844f986a30eba 0x21c00f8085199e) (w 0x27cc3ae834b10ba 0x8c66786a10d46 0x247a010c085003e 0x7c01188af119e)) (q (w 0x1a6a015c085020e 0xb7c66785c9012e 0x7c042805788ee 0x25c46787ae812f) (w 0x139c00f802b00f2 0xae04281070042 0x28e0518a3b0045 0x17740b08d5101ad))) (q (q (w 0x27cc3ae897f09a2 0x333c18586a10d46 0x7c01180a3109a 0xac04281070042) (w 0x41c6a8868e8057 0x25c00f82df010a 0x25c47980210056 0x86010801f0056)) (q (w 0xae02282df120d 0x86042801f0042 0xd7204bc18700f1 0x842ff8097020e) (w 0x28e00f80850046 0x5cc0b288710111 0x7c2c280970146 0x8c010860b0bfe))))) (q (q (q (q (w 0x7e0428aa5010a 0x52c40f8389013d 0x2140118585003e 0x29c5b0800e8043) (w 0x3e23b8bbd0d9e 0x52c40f8ba51049 0x8c2c28021003e 0x8426480848043)) (q (w 0x143c62588508113 0x2e9442640978bfe 0x11403c8097017a 0x25c02b8086812f) (w 0x214010801f0112 0x9540d240578046 0x2132043c87110ba 0x15c0438ba50056))) (q (q (w 0x8400f8089012e 0x7e200fc0850046 0x8626f857f06f2 0x171a015c4d307f1) (w 0x36c4ec405793ea 0x1dfc02b818f0ed2 0x171c23f87890342 0x2a426c802302f2)) (q (w 0x5840824085803e 0x1e243d387690746 0x1364011860d00d2 0x78c042801f0152) (w 0x2ce44f04085803e 0x1dfa043c28f0542 0x7c011817914b6 0x1cc52d879701ce)))) (q (q (q (w 0x2a4042802302f2 0x39c3dd4089803e 0x7c054807310fa 0x21a04bc0230bfe) (w 0x1b84084810b0d1a 0x3ac16f830b08d6 0x7c054837309b2 0x2140448097013f)) (q (w 0x22404f86388113 0x2160118383010a 0x145410d83690369 0x1a40c785670a2e) (w 0x1a6011853b003e 0xadc18781370221 0xf0c01280af0372 0x1a3438180690b92))) (q (q (w 0x8c2c2813f0e86 0x2a426c853700e6 0x21400f81e3003e 0x7c4c080a8804b) (w 0x4c2012c025010a 0x1a665582df0b92 0x8c00f80110101 0x7c26c80a8810b)) (q (w 0x7c0e3805e8113 0x1a404240978046 0x7c4738089012e 0x306c68e4069804a) (w 0x1e4426c830b040e 0x52c0348821109a 0x2a401280230b0a 0x133c3ce4069803e)))))) (q (q (q (q (q (w 0x216011801f0f1e 0x8c2c2814b03a9 0x6ec16380868113 0x1a6c44c89550d52) (w 0x11ac4d1837b0212 0x7c054828f017e 0x8c2ff8069037e 0x7c47380850112)) (q (w 0x9400f805f004a 0x7c0e0878880bf 0x8c2c2814b03aa 0x1a4012805f0382) (w 0x15d421a85a480bf 0x14bc2fd88d50ee6 0x226435186a90eba 0xc2c0e089a31a3a))) (q (q (w 0x2a4011858509b2 0x213400f81bf051e 0x1a402f882116c6 0x8c2c280250296) (w 0x12644528abe804b 0xa3c185899f015e 0x1d202fc1bf05be 0x1a600f80250166)) (q (w 0x1a4042c8b30f21 0x7c011802500ea 0x175c052812a804b 0x28fc3ad80ff1316) (w 0x172437589f31142 0x110401185851556 0x7c05480450952 0x7c0548373004a)))) (q (q (q (w 0x112c08681d680d3 0x5e43058383004a 0x1d40ee87890342 0x21e011801f00d2) (w 0x1d40ee84411bdd 0x114043802300d2 0x21e00f80a9004a 0x226012801f04f9)) (q (w 0x25ec04480370f4d 0x2a40128045051e 0x1e5c0fe4097803e 0x27e00f80a900e6) (w 0x25c04f848500bd 0x21c011860b008a 0x2a4012806900ea 0x57c3d3405f803e))) (q (q (w 0x742c2805f0296 0x7c05480890046 0x1db401f4069804a 0x9400f80a9008a) (w 0x2a4044801d00d2 0x12cc5da403f803e 0x45c56c80cd01c2 0x2240ee828f0136)) (q (w 0x1104010803f0046 0x9402285c9012e 0x17c429801f0152 0x22401f860b0afa) (w 0x24432401f8046 0x8e02d86428013 0x2ecc60b82890cf5 0x10ac0244025955a))))) (q (q (q (q (w 0x126256829a807f 0x5202fc09d0f65 0x7c0ed4015803e 0x7c2ff835e80d3) (w 0x13644c081d2810f 0x1c0348035010e 0x11e426184ba810f 0x21e00f808701c6)) (q (w 0x2be40468b0d0039 0x1c043881f00fa 0x3cc0168051006a 0xaba00ec01f0226) (w 0x6bc020804b0162 0x7c05b81790342 0xd607e8bc6805b 0x94a028c4c900f1))) (q (q (w 0xb4440820502a6 0x1e740198051105a 0xb600f8079003a 0x1e74028c4c90065) (w 0x1f64168079003a 0x7c42c849b02a5 0x1614552814a810f 0x220458680868113)) (q (w 0x1e4016807d0112 0xb6019801d0f3a 0x1e603785ff00ad 0x1e6c58689b10f1d) (w 0x1bc287807500f2 0x15a03ec01f016e 0x11ca02bc5ff0a76 0x180c288408789b2)))) (q (q (q (w 0x21c4738789015a 0x112c02b879b161a 0x1d400e803300fa 0x7600f802d0a1e) (w 0x7c03780b71361 0x207c24c85a680fb 0x1eb42bb84c9070e 0x21e00f885710a2)) (q (w 0x225444887030045 0xdcc43c8331020e 0x59c06180730cfe 0x171a011c21309b2) (w 0x209446c80ad02ba 0x8c43a853301be 0x1bc03c807d010e 0x143c019801d016e))) (q (q (w 0x2142011c01f005a 0x21e55280798992 0x226264886107c1 0x58c13180671509) (w 0xfc08381bf0eee 0x150402689950f66 0x214429a847b06c2 0x7c287808910ea)) (q (w 0x740118057154a 0xaaa00ec02d0066 0xba011c01f015a 0xb940ba402d803e) (w 0xfe44c82b4805f 0xaba02bc1470d09 0x2b9c1be409781da 0x1c3c03b88430642))))))) (q (q (q (q (q (q (w 0x194432988c10d62 0x1de2e480c90c92 0x269204bc01f012d 0xf340a64005800a) (w 0x13c5738c168137 0x19d444c86311232 0x226c09280fd0cda 0x6fc29b81c900ee)) (q (w 0xc2c0b9806d00e6 0x306448d4077803e 0x9ec33a891915ce 0x1cc092884b01fa) (w 0x14dc0df816700da 0x1a2c134409f803e 0x13dc012820f082e 0x1c3c06c8a0903c2))) (q (q (w 0x194c4ba88c10ce6 0x1b403986490c9e 0x9629b81bf02ce 0x1b4012809f0245) (w 0x287a012c4b102ce 0xfbc25b848b02b6 0x26ac1228bfd052a 0x59418589a70362)) (q (w 0x17240df807305ca 0xa2c025801a813f 0x5e40d08041035e 0x10600f80b7012e) (w 0x6c2025c1b30f35 0x172429b80770aa6 0x28142d0817c80ef 0x146c28b836715de)))) (q (q (q (w 0x2dc03782ab0b8e 0x28e00f801d0ba6 0x1b429b809f0f61 0x21a400e8011109e) (w 0xc5c05181bf0232 0xc4551409f8152 0x2ebc5738c1900b6 0x1aa435888991232)) (q (w 0x172418581330642 0x2dc0b9801d10d2 0x281428b4031803e 0x742e9851b06ce) (w 0x574166803080b7 0x11c403980b700de 0x2a404f847710ce 0x11dc4338077003e))) (q (q (w 0x2a400e809f08e2 0x1de02088228063 0x11dc43380250f61 0x208c427860d0b8e) (w 0x4429d807710d2 0xc4054801d0b0a 0xccc178800c804b 0x1de00f85c70556)) (q (w 0xbc405081970019 0x6c03b815d001b 0x1bc04b88230516 0x29ca04fc01f016e) (w 0x1243d88167019e 0xddc12d86810d06 0x1054364801906e2 0xc3c427806d10d2))))) (q (q (q (q (w 0x14d42bb85590622 0x1bfa00cc5c9037e 0x1dd4126841913a6 0x183c0c281e90682) (w 0x1564181801910ce 0x54c42785c90aee 0x14d40df801d0ba6 0xd200cc01f10da)) (q (w 0x29cc38786530cee 0x1ec40b384b10412 0x11dc0368867082a 0x6fc29a801908e2) (w 0x9404f882310da 0x1cc00e80a90062 0x8043bf4019803e 0x2dc0ae82cd0616))) (q (q (w 0x1a403e878f00de 0x6400f847700ea 0x23a012c3170146 0xdcc002403180d2) (w 0x64083830b00f2 0xc401282cd00fa 0x28c05b815d08ee 0x1600f806f062e)) (q (w 0xba012cdc70e6d 0x26043d6802f8962 0x1d7c4e3841c8063 0x14dc00781610306) (w 0x1d430583d30f1e 0x3312007c01f0062 0x1eb45d382bb125a 0x3c0838aa5037e)))) (q (q (q (w 0x7400280190ba6 0x1d2007c0110616 0x21c01ac8e71302 0x112c008800f08ee) (w 0x5aa007c0050032 0x7426c803108e6 0x1340ac80828063 0x13600f83610a82)) (q (w 0x1a1c3bd89511621 0x12c0d98a6f0f72 0xc403a804d14ee 0x1418b8019037e) (w 0x3c185801d0b92 0x11dc01a4031803e 0x1400c844b0062 0x215c02688748063))) (q (q (w 0xaec351875d0dda 0xf940838aa5037e 0x21a01ac30b003a 0xc401a847708f6) (w 0x160028019001e 0x3522007c3730321 0x1043c440319132 0x9c1cd403580d2)) (q (w 0x1b04336806503be 0x308c02b86ea804f 0x102c0bb83b1088e 0x198c02484ed09e2) (w 0x1c0c0138b490c46 0x1ac09f857f0e86 0xdcc2e484d90786 0x4240858537037e)))))) (q (q (q (q (q (w 0x20401a8537001e 0x64039801d0022 0x20201ac0050396 0x174c22588e702a6) (w 0x2c34024c01f003a 0x1400c8035011a 0x15455b87a6806b 0x1400e804109b2)) (q (w 0x12e00c8035020e 0x440258aa509dd 0x6401a80050b0a 0x6c03b80a28097) (w 0x1bc14580b7012e 0x16c0ae4055803e 0x12c05b806f00aa 0x11ec0a94057803e))) (q (q (w 0x16e00f801d0ba6 0x6401a8aa50111 0x209201ac0570096 0x106020805508ee) (w 0x104552833700e9 0x462c2801109de 0x3cc5a2837512a1 0x2340e5801d0f12)) (q (w 0x7c23b804906e6 0x412681d68083 0x154020860f168a 0x234024837308ee) (w 0x1cc00e81cb00ea 0x2092000c01f0022 0xa2c23b801b001a 0x1bc02a809702ba)))) (q (q (q (w 0x2092006c01f016e 0x112c40f88e3009a 0x3040b180708083 0x71403382630f5a) (w 0x17242bb86fd0ada 0x16c42884770c1e 0x6fc1f085350082 0x41c008801d154a)) (q (w 0xd400680190002 0x7d2000c01f000a 0x7aa002c01b00fe 0x4a006c0450952) (w 0x30843bc870504ae 0x46172816d0952 0xe9422780dd076d 0x6602284a90882))) (q (q (w 0x259c359874d0421 0x12a427b80190dce 0x5b402282e50056 0x1acc17080128033) (w 0x135c00c870f0e0a 0x1140b682e50022 0x13dc26a809a8023 0x145a009c3e909e2)) (q (w 0x2cf200cc8a11396 0x4e46ac805d0826 0x1aac38287550f86 0xb4c1718ba10032) (w 0x2dc0b989ab0616 0xac200ec01f0b92 0x4c2eb402b9a4e 0x10fc387874f0eba))))) (q (q (q (q (w 0x5cc2e489ab05c6 0xae00f802a8027 0xd608f80b50875 0x1063c88d1d15bd) (w 0x104024c0450151 0x218a020c0010a82 0x10417c80010be2 0x2ea020c049003e)) (q (w 0x12600f80b70116 0x10c01789330049 0x218c56f80070092 0xe0c00081e30f22) (w 0x2b7a012c01f0a82 0x1e22021c5410092 0x10e0548043001a 0x20c406082cd0559))) (q (q (w 0x3409e8161024e 0x7c24384a909b2 0x1260208025000e 0x1e2405480110efd) (w 0x1cc02180490f2e 0x10401283830296 0x1e6c3098ade8023 0xe0c2a0814b0022)) (q (w 0x4602085d309ce 0xdcc26c80eb0f5d 0x1c00081e3109a 0x3ec0068080804b) (w 0x1040088025001b 0x3ec0544007800e 0x1c3c880110f1e 0x14441040078002)))) (q (q (q (w 0x461c1814b0002 0x44012c0450065 0x431c4011800e 0x1172008c011004a) (w 0xbc3d740438002 0x10c410402f8002 0x21a400e40438002 0x10c29d84a91c6e)) (q (w 0x4a00ec3830296 0x4e2548e3710d2 0xe0c0a58043003a 0x740948822803b) (w 0x761c1814b0086 0x42021c2cd0055 0x760038073003a 0x10e2e480431355))) (q (q (w 0x12a40b9853b016e 0xbc009801f005e 0x1263068496805f 0x5f420b81a70ed5) (w 0xb345328aef13ba 0x50405b85c90056 0x14ec02488210ba6 0x7c00084e70226)) (q (w 0x248431a80948097 0x176c24687490ca6 0x12c5528822809b 0x44039802f09de) (w 0x44c29d801d0092 0x4600084e7000e 0x76000802510c5 0x2a540608e310561)))))))) (q (q (q (q (q (q (w 0x2dc43681070882 0x7c2a0800110c6 0x742e984a90026 0x218c1c183e102e6) (w 0x40f980138002 0x7c03980070022 0x29dc5318154805f 0x12a40098857005e)) (q (w 0x218c0398007003a 0xaa009c0110002 0x7600f80b700de 0x1c0088ad50025) (w 0x2dc70d82aa800f 0x2b7c01984d908e6 0x216a008c01f0a82 0x2134009c001161a))) (q (q (w 0x78c17c80010022 0x4600f80010f22 0x400986130235 0x78c18b858509ce) (w 0x442e980010f22 0x6fc0c64011800e 0x40f940138616 0x34054402b803e)) (q (w 0x2e422482be801b 0x242451f89bd06f6 0x23dc3aa87570ffe 0x11042e48bd909b2) (w 0x341c180a9008a 0x24ba006c0070022 0x6fc13082910b6a 0x4264885a8023)))) (q (q (q (w 0x12a4021402f801a 0xbc0b98e370066 0x7c0068541016e 0x460b98010805f) (w 0x7cc003800d005e 0x1c008801f0002 0x2641c34011801a 0x2dc011885b0f5e)) (q (w 0x7c2c2800116de 0x4430885a8047 0x8e00088210046 0x1ec43ba841b00f5) (w 0x208c00e8053059a 0x1bc05b81930b92 0x8c00f80250952 0x16bc00680070022))) (q (q (w 0x7c00080b700de 0x31445148038805f 0x135434c84910bae 0xc3c188805909b6) (w 0x1ec42ac80d302ce 0x14d4430857710d2 0x942e484a9037e 0x1c039802f0046)) (q (w 0x212003c011001a 0x4431885d0002 0x7c155400d800e 0x8e00f80e88023) (w 0x15ea017c01f0ad9 0x7c2d74039803e 0x12e00f813c8087 0x7a2028c01f14dd))))) (q (q (q (q (w 0x7c05b4053803e 0x7e00f806080ab 0x1d402184310905 0x7c0028047002e) (w 0x5e402a80070002 0x182c6668042800b 0x1540bc80050f2a 0x1d2002c0070002)) (q (w 0x22845ed4017800e 0x7e0278bf90d36 0x5a01fc1bf007d 0x9c10140179166) (w 0x84185803f02a2 0xdcc22081bf0b92 0x14dc00781090216 0xfc0168788807f))) (q (q (w 0x1e543c98c6f11d6 0x1cc00280170f2e 0x16020800d000e 0x1bc0218e310021) (w 0x174c02a8001002f 0x4ba023c0050082 0xe4087801b0046 0xfc42b401b8612)) (q (w 0x1214436817f0036 0x1e6c01b882b008e 0x104002887510f2 0x16006800700e6) (w 0x1acc351804f063d 0xec4142828d0eba 0x6fc2c0857f0cf6 0x3625984a10616)))) (q (q (q (w 0x19cc504819d0031 0x44200cc69b0d3e 0x228451f86af0cd6 0x1eca00dc66f0ce6) (w 0x4003885d0156 0x52c1c180488047 0x14ec4338023104a 0x44c003800110ea)) (q (w 0x544324023800a 0x1f840d440158002 0x95c00f8103087e 0x1b41858bfd1136) (w 0x6c18d8b0e803f 0x4542dd8295009a 0x172418582bb1346 0xc2c1268c2c8037))) (q (q (w 0x54552884d0c0a 0xe3c083800302ca 0xe00080930052 0x37dc48480f9018d) (w 0x26a415d837b0d36 0x40214015820e 0xa65d2817900aa 0x93457940378046)) (q (w 0x15d42ee85ad02c2 0x1d746558ba309a2 0x6fc08382bb0d46 0x10c4185885b0c16) (w 0x560df80148073 0x5842ee82430121 0xfe240860b0862 0xfc204803d0f61)))))) (q (q (q (q (q (w 0x1ed400a403d862e 0xf422080ab0042 0x1c541c185c90616 0x1cc000853d0072) (w 0xdc00280230006 0xf608e885a8073 0x3400c801b003d 0x14dc0d885810afe)) (q (w 0x1c0398869109e 0x1401e81bf0b92 0x214c00a400d8002 0x342208aa50042) (w 0x140398001007a 0xe429d85c90616 0x140118003006e 0xd444b8b308007))) (q (q (w 0x13bc3d380d3096a 0x41c01481bf154a 0x44108823004a 0x140118003005a) (w 0x218c05587b88007 0x1bc021400d8002 0xf841c18aa500aa 0xc436800d0002)) (q (w 0xf9c01d4003800a 0x9042c985cf028a 0x11cc14886a90e4a 0x98418580130aee) (w 0xb3400e40058a72 0x21743d984b501de 0x24c2e4807510ce 0x360008007017a)))) (q (q (q (w 0x14d401886dd00bd 0x41c00681bf0aee 0x442e886700ea 0x1e3a003c003000e) (w 0x305459a400d80a2 0x38ba009c5590b6a 0x171c28d80110c02 0x442681a30902)) (q (w 0x174c00b401180aa 0x402a8011004a 0x4600380030b0a 0x2082005c00b0011) (w 0x2c2e4829114ba 0x15040df85770a6a 0x2e000884d0902 0x4400583550049))) (q (q (w 0x12a00ac003000e 0x1e9a00bc48102fe 0x41c01886dd013a 0x15dc29a80170f12) (w 0x150452e8823037e 0x1c008800b0902 0x1bfa005c0150006 0x15dc01780310cda)) (q (w 0x41c3078a77037e 0x2c427800d103e 0xc2c28011002a 0xe0c015400b800e) (w 0x34c4a6400d8016 0x14c3d8824d0eea 0xc0c30781850682 0x15dc2a780131046))))) (q (q (w 0x216c0548033037e 0x1400440118a72 0x340088073008a 0x400180070016) (w 0xc1aa800c800b 0xc3c0ec4009800a 0x6245a28063004e 0x72c0df8373001e)) (q (w 0x4429c80730012 0x4003800b001a 0x2a9400180050b92 0xc000800d0022) (w 0xb000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h63 h64 h78 h79 h92 h114 h123 h124 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2590470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R u124 Z3302 124)⟩,⟨⟨Z182,Z4163,Z182,Z182⟩,Z1226,(R u124 Z2266 124),Z3524⟩,⟨Z516,(R Z1551 u78 78),Z2477,Z3756⟩,⟨(R u79 Z811 79),(R (R Z1817 u107 107) u115 115),(R u63 (R u51 Z2824 51) 63),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2044,Z3325⟩,⟨(R u79 Z344 79),(R (R Z1311 u28 28) u58 58),Z2335,Z3578⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),(R u51 Z2604 51),Z3817⟩,⟨Z897,Z1851,Z2900,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u57 Z2067 57),Z3403⟩,⟨Z459,(R u21 Z1449 21),Z2366,Z3652⟩,⟨(R u79 Z656 79),(R Z1657 u92 92),(R u124 (R u114 Z2687 114) 124),Z3868⟩,⟨(R u51 Z946 51),(R u101 Z1898 101),(R u124 (R u123 Z3084 123) 124),Z3983⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,Z1200,(R (R Z2166 u105 105) u122 122),Z3470⟩,⟨Z479,Z1514,(R Z2404 u15 15),Z3710⟩,⟨Z777,(R u114 Z1752 114),Z2768,(R Z3896 u78 78)⟩,⟨(R Z1014 u28 28),(R u101 Z1937 101),Z3198,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),Z2019,Z3306⟩,⟨Z186,Z1230,(R Z2271 u107 107),Z3546⟩,⟨(R u27 Z528 27),(R u27 Z1558 27),Z2484,Z3761⟩,⟨Z821,Z1822,Z2862,Z3925⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2049,Z3333⟩,⟨Z378,(R (R Z1335 u89 89) u92 92),Z2341,Z3614⟩,⟨Z604,Z1634,(R (R u51 Z2616 51) u59 59),Z3828⟩,⟨(R u114 Z922 114),Z1866,Z2908,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3432⟩,⟨Z465,(R u85 Z1487 85),(R Z2377 u78 78),Z3658⟩,⟨Z677,(R u37 (R u1 Z1672 1) 37),(R u124 Z2691 124),Z3876⟩,⟨(R (R Z984 u91 91) u115 115),(R u37 Z1906 37),(R u63 (R u57 Z3106 57) 63),Z3990⟩⟩,⟨⟨⟨Z159,(R Z4127 u107 107),Z159,Z159⟩,Z1206,Z2188,Z3491⟩,⟨Z488,Z1518,Z2439,Z3716⟩,⟨Z791,(R u114 Z1758 114),(R u114 Z2791 114),Z3901⟩,⟨Z1028,(R u37 Z1961 37),(R (R Z3205 u122 122) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z2025,Z3310⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1242 57),(R u101 Z2304 101),Z3566⟩,⟨(R u79 Z543 79),(R u63 (R u27 Z1571 27) 63),(R u114 Z2580 114),Z3784⟩,⟨(R u21 (R u1 Z836 1) 21),Z1834,(R Z2880 u64 64),Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z2054,Z3341⟩,⟨Z404,(R (R Z1339 u89 89) u122 122),Z2345,Z3618⟩,⟨(R Z615 u92 92),Z1646,Z2647,Z3832⟩,⟨(R u114 Z927 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),(R (R Z3951 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R (R Z2140 u44 44) u58 58),Z3437⟩,⟨Z471,Z1503,Z2382,Z3665⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨Z992,(R u37 Z1911 37),(R u63 (R u57 Z3118 57) 63),Z3994⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,Z1216,(R (R Z2195 u44 44) u59 59),Z3510⟩,⟨Z500,Z1527,(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨Z795,(R u51 Z1771 51),(R u114 Z2797 114),Z3906⟩,⟨Z1038,(R u37 Z1974 37),(R Z3210 u122 122),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2030,Z3319⟩,⟨(R (R Z326 u5 5) u15 15),Z1288,Z2329,Z3572⟩,⟨Z570,Z1609,(R u114 (R Z2590 u113 113) 114),Z3791⟩,⟨(R u85 (R u65 Z862 65) 85),Z1841,(R Z2884 u64 64),Z3935⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4084 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1154,Z2058,Z3385⟩,⟨Z429,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2353,Z3637⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1653 u92 92),Z2666,Z3841⟩,⟨(R u27 Z941 27),(R u101 Z1892 101),(R u57 Z2927 57),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z149,Z4112,Z149,Z149⟩,Z1194,Z2154,Z3446⟩,⟨Z475,Z1510,(R u63 Z2388 63),Z3680⟩,⟨(R u79 Z772 79),(R Z1735 u50 50),(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨Z1002,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z177,Z4154,Z177,Z177⟩,Z1221,Z2262,Z3517⟩,⟨(R Z507 u78 78),Z1539,Z2464,Z3742⟩,⟨(R Z799 u15 15),(R u51 Z1782 51),(R u51 Z2812 51),Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1065 85),Z2011,(R u124 Z3303 124)⟩,⟨Z183,Z1227,Z2267,Z3525⟩,⟨(R u27 Z520 27),Z1553,Z2481,Z3758⟩,⟨(R u79 Z812 79),Z1818,(R (R Z2858 u115 115) u127 127),Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4069 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),Z2045,Z3327⟩,⟨(R Z349 u69 69),(R (R Z1312 u28 28) u58 58),Z2336,Z3579⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1630 u64 64),(R u51 Z2607 51),Z3823⟩,⟨(R Z906 u50 50),Z1855,Z2905,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z3412⟩,⟨Z460,Z1470,Z2367,Z3653⟩,⟨(R u79 Z657 79),(R Z1658 u92 92),(R u124 (R u114 Z2688 114) 124),Z3873⟩,⟨(R u51 (R u27 Z954 27) 51),(R u101 Z1901 101),(R u124 (R u123 Z3086 123) 124),Z3984⟩⟩,⟨⟨⟨Z156,Z4120,Z156,Z156⟩,Z1201,(R (R Z2167 u105 105) u122 122),Z3471⟩,⟨Z480,Z1515,(R u79 Z2412 79),Z3712⟩,⟨Z788,Z1753,(R Z2776 u50 50),Z3898⟩,⟨(R Z1015 u28 28),(R u101 Z1939 101),Z3199,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),Z2022,(R u124 Z3307 124)⟩,⟨Z187,Z1231,(R u37 Z2278 37),Z3550⟩,⟨(R u27 Z532 27),(R u63 (R u27 Z1560 27) 63),Z2486,Z3762⟩,⟨Z822,Z1824,Z2863,Z3926⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),Z2050,Z3335⟩,⟨Z379,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2342,Z3615⟩,⟨(R Z612 u92 92),Z1636,(R (R u51 Z2618 51) u59 59),Z3829⟩,⟨Z923,Z1868,Z2909,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,Z2117,Z3433⟩,⟨Z466,(R (R Z1496 u89 89) u125 125),(R Z2378 u78 78),Z3660⟩,⟨Z681,(R u37 (R u1 Z1677 1) 37),Z2692,Z3877⟩,⟨(R (R Z988 u91 91) u115 115),(R u37 Z1907 37),(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨Z160,(R Z4128 u107 107),Z160,Z160⟩,Z1213,(R (R Z2191 u44 44) u59 59),Z3495⟩,⟨Z489,Z1519,Z2450,Z3718⟩,⟨Z792,Z1760,(R u114 Z2792 114),Z3903⟩,⟨Z1031,(R u37 Z1969 37),(R (R Z3206 u122 122) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),Z2026,(R Z3314 u127 127)⟩,⟨Z300,(R u57 Z1245 57),(R u101 Z2311 101),Z3568⟩,⟨Z565,(R u79 Z1582 79),(R u114 Z2583 114),Z3786⟩,⟨(R u21 (R u1 Z842 1) 21),Z1837,(R Z2881 u64 64),(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4081,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z2055,Z3345⟩,⟨(R u1 Z408 1),(R u27 Z1358 27),Z2346,Z3619⟩,⟨(R Z616 u92 92),Z1647,(R u51 Z2653 51),Z3833⟩,⟨(R u114 Z929 114),(R u101 Z1889 101),(R u57 Z2924 57),(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R (R Z2141 u44 44) u58 58),Z3439⟩,⟨Z472,Z1504,Z2383,Z3666⟩,⟨Z694,Z1712,(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨Z993,(R u37 Z1913 37),Z3158,Z3995⟩⟩,⟨⟨⟨Z173,Z4136,Z173,Z173⟩,Z1217,(R Z2196 u59 59),Z3512⟩,⟨Z501,Z1530,(R Z2459 u64 64),Z3724⟩,⟨Z796,(R u51 Z1773 51),Z2803,Z3907⟩,⟨(R Z1039 u92 92),Z1983,(R u63 Z3231 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),Z2031,Z3321⟩,⟨(R u79 Z331 79),Z1294,Z2330,Z3574⟩,⟨(R Z586 u28 28),Z1620,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3792⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1842 u44 44),(R Z2885 u64 64),Z3936⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z2059,Z3388⟩,⟨(R u65 Z434 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2356,Z3639⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1654 u92 92),(R u124 (R u114 Z2684 114) 124),Z3854⟩,⟨(R u51 Z943 51),(R u101 Z1894 101),(R u57 Z2928 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z150,(R Z4114 u107 107),Z150,Z150⟩,Z1195,Z2156,Z3447⟩,⟨Z476,Z1511,(R u63 Z2390 63),Z3684⟩,⟨(R u79 Z773 79),(R Z1737 u50 50),(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R (R Z3181 u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨Z178,Z4155,Z178,Z178⟩,Z1222,(R u124 Z2263 124),Z3519⟩,⟨(R Z510 u78 78),Z1541,Z2471,Z3746⟩,⟨(R u79 Z808 79),(R u51 Z1785 51),(R u63 Z2814 63),Z3914⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z2016,Z3304⟩,⟨Z184,Z1228,(R u124 Z2268 124),Z3540⟩,⟨Z521,(R u27 Z1554 27),Z2482,Z3759⟩,⟨(R u79 Z813 79),Z1819,Z2859,Z3922⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1110 85),Z2046,Z3328⟩,⟨Z358,(R Z1313 u58 58),Z2339,Z3591⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R u51 Z2613 51),Z3826⟩,⟨(R Z908 u50 50),Z1862,Z2906,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z113,Z4095,Z113,Z113⟩,(R u85 Z1168 85),(R u57 Z2074 57),Z3417⟩,⟨Z462,(R u85 Z1475 85),Z2369,Z3654⟩,⟨(R (R Z669 u69 69) u78 78),Z1659,(R u114 Z2689 114),Z3874⟩,⟨(R u51 (R u27 Z956 27) 51),(R u101 (R Z1904 u69 69) 101),(R u124 Z3095 124),Z3987⟩⟩,⟨⟨⟨Z157,Z4122,Z157,Z157⟩,Z1202,(R Z2169 u122 122),Z3473⟩,⟨Z481,Z1516,(R u79 Z2417 79),Z3713⟩,⟨Z789,(R u114 Z1754 114),(R Z2778 u50 50),Z3899⟩,⟨Z1016,(R u37 Z1959 37),Z3200,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2023,(R u124 Z3308 124)⟩,⟨Z188,Z1232,(R u37 Z2287 37),Z3563⟩,⟨(R Z534 u15 15),(R u63 Z1562 63),Z2487,Z3763⟩,⟨Z823,Z1830,Z2869,Z3927⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),Z2051,Z3337⟩,⟨Z400,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2343,Z3616⟩,⟨Z613,Z1640,(R (R u51 Z2619 51) u59 59),Z3830⟩,⟨(R u114 Z924 114),Z1869,Z2910,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2135,Z3434⟩,⟨Z469,Z1500,(R Z2379 u78 78),Z3661⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),(R u124 Z2693 124),Z3878⟩,⟨Z989,(R u37 Z1908 37),(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨Z161,(R Z4129 u107 107),Z161,Z161⟩,Z1214,(R (R Z2193 u44 44) u59 59),Z3508⟩,⟨Z495,Z1520,(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨Z793,Z1765,Z2794,Z3904⟩,⟨Z1034,(R u37 Z1971 37),(R (R Z3207 u122 122) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),Z2028,Z3317⟩,⟨(R (R Z321 u5 5) u15 15),(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),Z3569⟩,⟨Z566,(R u79 Z1587 79),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3787⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1839 u44 44),Z2882,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),Z2056,Z3351⟩,⟨(R u1 Z411 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2348,Z3620⟩,⟨(R Z617 u92 92),Z1648,(R u51 Z2654 51),Z3835⟩,⟨Z930,(R u101 Z1890 101),(R u57 Z2925 57),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,Z1191,(R Z2142 u58 58),Z3441⟩,⟨Z473,Z1506,(R u63 Z2385 63),Z3668⟩,⟨(R u79 Z763 79),Z1723,(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨Z995,(R u37 Z1915 37),Z3178,Z3996⟩⟩,⟨⟨⟨Z175,Z4137,Z175,Z175⟩,Z1219,Z2260,Z3514⟩,⟨Z505,Z1533,(R (R Z2460 u44 44) u64 64),Z3735⟩,⟨Z797,Z1774,Z2806,(R Z3908 u107 107)⟩,⟨(R Z1040 u92 92),(R u101 Z1985 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),Z2042,Z3322⟩,⟨Z332,Z1305,Z2332,Z3575⟩,⟨(R Z587 u44 44),(R Z1627 u28 28),(R u51 Z2600 51),Z3810⟩,⟨Z883,(R Z1843 u44 44),Z2898,Z3938⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),Z2060,Z3397⟩,⟨(R u65 Z437 65),(R (R u27 Z1367 27) u59 59),Z2358,Z3641⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1655 u92 92),(R u114 Z2685 114),Z3861⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3981⟩⟩,⟨⟨⟨Z151,Z4115,Z151,Z151⟩,Z1197,Z2158,Z3454⟩,⟨Z477,Z1512,(R u63 Z2394 63),Z3707⟩,⟨(R u79 Z774 79),Z1749,Z2753,Z3886⟩,⟨(R Z1011 u28 28),(R u101 Z1935 101),(R Z3183 u58 58),Z4000⟩⟩,⟨⟨⟨Z179,Z4158,Z179,Z179⟩,Z1223,Z2264,Z3521⟩,⟨Z512,Z1544,Z2474,Z3749⟩,⟨(R u79 Z809 79),Z1787,(R u63 Z2815 63),Z3916⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),(R u63 (R Z3237 u59 59) 63),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2017,Z3305⟩,⟨Z185,Z1229,(R u124 Z2269 124),Z3545⟩,⟨(R u27 Z522 27),(R u63 Z1557 63),Z2483,Z3760⟩,⟨Z820,Z1821,Z2860,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2048,Z3331⟩,⟨Z370,(R (R Z1314 u28 28) u58 58),Z2340,Z3598⟩,⟨Z600,(R (R Z1632 u28 28) u64 64),(R (R u51 Z2615 51) u59 59),Z3827⟩,⟨Z920,Z1865,Z2907,(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R u57 Z2076 57),Z3427⟩,⟨Z463,(R u85 Z1481 85),Z2372,Z3656⟩,⟨Z674,(R u37 (R u1 Z1666 1) 37),(R u124 Z2690 124),Z3875⟩,⟨Z968,Z1905,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3988⟩⟩,⟨⟨⟨Z158,(R Z4124 u107 107),Z158,Z158⟩,Z1205,Z2181,Z3488⟩,⟨Z484,Z1517,Z2435,Z3715⟩,⟨Z790,(R u114 Z1755 114),(R u114 Z2790 114),Z3900⟩,⟨Z1022,(R u37 Z1960 37),Z3204,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z2024,(R u124 Z3309 124)⟩,⟨Z190,(R u57 (R u27 Z1239 27) 57),Z2299,Z3564⟩,⟨(R u79 Z539 79),(R u63 (R u27 Z1566 27) 63),(R u114 Z2579 114),Z3764⟩,⟨Z830,Z1831,Z2871,Z3928⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),Z2052,Z3339⟩,⟨Z403,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2344,Z3617⟩,⟨(R Z614 u92 92),Z1641,(R (R u51 Z2620 51) u59 59),Z3831⟩,⟨(R u114 Z925 114),Z1870,Z2911,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R (R Z2138 u44 44) u58 58),Z3436⟩,⟨Z470,Z1501,(R Z2381 u78 78),Z3663⟩,⟨Z684,(R u101 (R u65 Z1692 65) 101),Z2700,Z3879⟩,⟨Z990,(R u37 Z1910 37),(R u63 (R u57 Z3117 57) 63),Z3993⟩⟩,⟨⟨⟨Z163,(R Z4131 u107 107),Z163,Z163⟩,Z1215,(R (R Z2194 u44 44) u59 59),Z3509⟩,⟨Z499,Z1521,(R Z2457 u44 44),Z3721⟩,⟨Z794,Z1770,(R u114 Z2796 114),Z3905⟩,⟨(R Z1037 u92 92),(R u37 Z1972 37),(R (R Z3209 u122 122) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),Z2029,Z3318⟩,⟨(R (R Z322 u5 5) u15 15),(R u57 (R u27 Z1251 27) 57),(R (R Z2325 u105 105) u125 125),Z3570⟩,⟨Z567,Z1606,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),(R Z2883 u64 64),Z3934⟩⟩,⟨⟨⟨Z88,(R Z4083 u107 107),Z88,Z88⟩,(R u21 Z1144 21),Z2057,Z3384⟩,⟨(R u1 Z421 1),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2349,Z3632⟩,⟨Z618,Z1652,(R u51 Z2657 51),Z3840⟩,⟨Z936,(R u101 Z1891 101),(R u57 Z2926 57),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z147,Z4110,Z147,Z147⟩,Z1193,(R (R Z2143 u44 44) u58 58),Z3443⟩,⟨Z474,Z1507,Z2387,Z3670⟩,⟨(R u79 Z771 79),Z1727,(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨Z1001,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,Z1220,(R u124 Z2261 124),Z3515⟩,⟨(R Z506 u78 78),Z1537,(R (R Z2461 u44 44) u64 64),Z3737⟩,⟨(R Z798 u15 15),(R u51 Z1775 51),(R u63 (R u51 Z2811 51) 63),Z3909⟩,⟨(R Z1041 u92 92),(R u101 Z1986 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2043,Z3323⟩,⟨(R u79 Z334 79),(R (R Z1310 u28 28) u58 58),Z2333,Z3577⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u51 Z2601 51),Z3816⟩,⟨Z894,(R Z1844 u44 44),Z2899,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),Z2061,Z3399⟩,⟨(R u65 Z443 65),Z1447,Z2361,Z3651⟩,⟨(R (R Z644 u5 5) u15 15),Z1656,(R u114 Z2686 114),Z3866⟩,⟨(R u51 (R u27 Z945 27) 51),(R u101 Z1896 101),(R u124 (R u123 Z3083 123) 124),Z3982⟩⟩,⟨⟨⟨Z153,Z4118,Z153,Z153⟩,Z1199,(R (R Z2164 u105 105) u122 122),Z3458⟩,⟨Z478,Z1513,(R u63 Z2399 63),Z3708⟩,⟨(R u79 Z775 79),(R u114 Z1750 114),Z2767,Z3895⟩,⟨(R Z1013 u28 28),(R u101 Z1936 101),(R (R Z3184 u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨Z181,Z4159,Z181,Z181⟩,Z1225,(R u124 Z2265 124),Z3522⟩,⟨(R u27 Z515 27),(R Z1550 u78 78),Z2475,Z3752⟩,⟨(R u79 Z810 79),Z1798,(R u63 (R u51 Z2823 51) 63),(R Z3918 u78 78)⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u124 Z3301 124),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

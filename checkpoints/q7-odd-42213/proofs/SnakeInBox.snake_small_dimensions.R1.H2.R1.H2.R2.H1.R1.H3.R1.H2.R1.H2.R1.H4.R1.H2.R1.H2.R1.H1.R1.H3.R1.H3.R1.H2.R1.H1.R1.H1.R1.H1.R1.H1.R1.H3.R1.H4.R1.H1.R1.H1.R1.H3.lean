import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2543045 : Store4 := (node (node (node (node (node (lf 57349) (lf 11215908654132681343016) (lf 16711753881) (lf 3178845)) (node (lf 7674638247921714299016) (lf 1548349) (lf 13208364209916567371846) (lf 138548666662936)) (node (lf 85837127663781805736230924) (lf 869299194305052832) (lf 2056403) (lf 13087801408)) (node (lf 6912548903) (lf 6376005711) (lf 3358995) (lf 6912548903))) (node (node (lf 2483200005) (lf 1466419) (lf 12839492372788972978204) (lf 3211631)) (node (lf 29138736029701) (lf 103916399665309) (lf 1925347) (lf 11274616867)) (node (lf 1318945) (lf 1613957) (lf 8523833435) (lf 15435874371)) (node (lf 792726454291169416) (lf 53331750395977) (lf 3309861) (lf 792726454291169416))) (node (node (lf 13355786375) (lf 103916265447589) (lf 53332690001999) (lf 3359103)) (node (lf 47830433718291) (lf 4362592315) (lf 13503516619794991923246) (lf 1335403)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 1139548160517701820) (lf 123159664394326)) (node (lf 7315234853) (lf 1794259) (lf 3375413) (lf 7315234853))) (node (node (lf 110510650499207) (lf 101716973658265) (lf 1585320401457348688) (lf 16644177936)) (node (lf 13745439023113) (lf 105565935583406) (lf 130857723101360) (lf 11275165736)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 3187075) (lf 139653412798566)) (node (lf 4228243495) (lf 16577650887) (lf 3522881) (lf 4228243495)))) (node (node (node (lf 1204357) (lf 11879702697) (lf 6241869851) (lf 3318163)) (node (lf 1204243) (lf 68723570860085) (lf 131407143297191) (lf 92369446043676)) (node (lf 8117288054694580748428) (lf 581699) (lf 1126035161941164210) (lf 126456722931776)) (node (lf 96218610196615) (lf 7449862223) (lf 3408153) (lf 96218610196615))) (node (node (lf 11074084997) (lf 483379) (lf 16980386013) (lf 3482023)) (node (lf 99516071190675) (lf 106115557138589) (lf 1639370194860736556) (lf 12885426211)) (node (lf 6509830173) (lf 56630687899719) (lf 17114816731) (lf 2031811)) (node (lf 483375) (lf 15101206735) (lf 3375401) (lf 483375))) (node (node (lf 1122313) (lf 846777897163571348) (lf 6510338127) (lf 3539327)) (node (lf 1677910023) (lf 532543) (lf 16040911023) (lf 16912449571)) (node (lf 123708011454621) (lf 12101532530700077023240) (lf 1720444884832075838) (lf 16644751446)) (node (lf 12684992677) (lf 1810629) (lf 3522869) (lf 12684992677))) (node (node (lf 92919001391241) (lf 136902151184553) (lf 1585320401323032608) (lf 10939990040)) (node (lf 1261025489527685128) (lf 11806208975238779502624) (lf 1007715) (lf 105565196386356)) (node (lf 99517413531813) (lf 5436448781) (lf 3260675) (lf 17046683755)) (node (lf 11879702695) (lf 2040023) (lf 3162443) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 106114751766697) (lf 16846119067) (lf 3490145)) (node (lf 10403111059) (lf 35738221912093) (lf 1108012517094375590) (lf 13087506460)) (node (lf 6375858203) (lf 1630403) (lf 17114783975) (lf 138551351017536)) (node (lf 783718705347707014) (lf 14027448463) (lf 3522841) (lf 783718705347707014))) (node (node (lf 1006706695) (lf 837768498751226002) (lf 16980353229) (lf 3187075)) (node (lf 10537345173) (lf 139101174472861) (lf 16980484301) (lf 13422362659)) (node (lf 6509830161) (lf 56630687883271) (lf 1711436586065690716) (lf 17047249022)) (node (lf 1532079) (lf 14027432081) (lf 3162411) (lf 1532079))) (node (node (lf 13745036271621) (lf 170428463464486) (lf 8523604055) (lf 10939924496)) (node (lf 5838659603) (lf 8523358271) (lf 140203773452495) (lf 98967321215016)) (node (lf 319523) (lf 14027399305) (lf 140204578824415) (lf 15033262176)) (node (lf 15906349229) (lf 120960373522580) (lf 3473719) (lf 15906349229))) (node (node (lf 112710479126669) (lf 1116994424494424216) (lf 15235326117) (lf 10201096216)) (node (lf 1946378259) (lf 1441187618913386528) (lf 811059) (lf 117659824472116)) (node (lf 12148121765) (lf 14832771277) (lf 3416479) (lf 139654889193596)) (node (lf 16040452263) (lf 16711868569) (lf 3293515) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 106114751733905) (lf 53332555816989) (lf 3457383)) (node (lf 29138736029715) (lf 68723570810909) (lf 909419) (lf 126454307012636)) (node (lf 10551960982613844508694) (lf 13758963909) (lf 2056315) (lf 14362001475)) (node (lf 10920940888539839889416) (lf 16040845519) (lf 3490079) (lf 10920940888539839889416))) (node (node (lf 1543626759) (lf 1387141674136125460) (lf 1826911) (lf 3416479)) (node (lf 12147925125) (lf 139100905906333) (lf 1957999) (lf 15033172003)) (node (lf 53330676293661) (lf 118211393151111) (lf 1711436585126035516) (lf 13422649416)) (node (lf 1417261) (lf 1728595) (lf 3326251) (lf 1417261))) (node (node (lf 40133852274697) (lf 1396149972701069334) (lf 140202699579599) (lf 9664225296)) (node (lf 712727) (lf 8523341871) (lf 16040960209) (lf 109962437656616)) (node (lf 1368227) (lf 1695949) (lf 1148555359906676926) (lf 139653010145376)) (node (lf 3288719399) (lf 1540278906820018198) (lf 3408193) (lf 3288719399))) (node (node (lf 9961593105863934074886) (lf 12819325107) (lf 15168209060) (lf 123155503644696)) (node (lf 119859250946194) (lf 106115557171361) (lf 2023651) (lf 16644472884)) (node (lf 1368103) (lf 14832738445) (lf 3547567) (lf 1368103)) (node (lf 1450033) (lf 2040009) (lf 3424599) (lf 1450033))))) (node (node (node (node (lf 155655) (lf 11215841098488869093392) (lf 1117015867253129368) (lf 3277149)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 13208364209916567371814) (lf 139648178307096)) (node (lf 88521223397525) (lf 869299194036617376) (lf 2056371) (lf 109964048269376)) (node (lf 6912598055) (lf 7449747535) (lf 3178773) (lf 6912598055))) (node (node (lf 4630814725) (lf 434227) (lf 16980353243) (lf 3244399)) (node (lf 29139004465157) (lf 139100906021045) (lf 2056427) (lf 11275624488)) (node (lf 2214830105) (lf 1630279) (lf 17114833147) (lf 15436636262)) (node (lf 828759099802173576) (lf 53331750395921) (lf 3211559) (lf 828759099802173576))) (node (node (lf 13355835527) (lf 103916265447573) (lf 69825498701911) (lf 3383707)) (node (lf 1677910023) (lf 4362592315) (lf 13503584176538449985582) (lf 1925283)) (node (lf 106113677893785) (lf 1646665) (lf 139104060407996) (lf 126458199326806)) (node (lf 11879686309) (lf 1728659) (lf 3391797) (lf 11879686309))) (node (node (lf 110512261111943) (lf 136901614280873) (lf 12986944728738600452128) (lf 139647641436176)) (node (lf 10330320810210796666888) (lf 139650863194298) (lf 130857723101360) (lf 16644374568)) (node (lf 29139809902597) (lf 1679437) (lf 3195139) (lf 2031723)) (node (lf 4228243471) (lf 9076798001593970114710) (lf 3547567) (lf 4228243471)))) (node (node (node (lf 1335429) (lf 106114751783057) (lf 14967087323) (lf 3375457)) (node (lf 1812111379) (lf 35738221977645) (lf 1108016365720846534) (lf 98966515908636)) (node (lf 8117414157133615939732) (lf 680003) (lf 17114800375) (lf 12885778496)) (node (lf 127005338443943) (lf 14027448519) (lf 3424537) (lf 127005338443943))) (node (node (lf 11074183301) (lf 417811) (lf 15101304989) (lf 3506547)) (node (lf 10537312403) (lf 139101174472885) (lf 2072813) (lf 12886237248)) (node (lf 2214797329) (lf 47833655336967) (lf 17114816699) (lf 16912449603)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 3424553) (lf 10994736881380318609442))) (node (node (lf 13745036271623) (lf 828761849185206420) (lf 8523620447) (lf 83572547584016)) (node (lf 47830433718279) (lf 8523358271) (lf 17114718415) (lf 16912769148)) (node (lf 106113677861009) (lf 12101532530700077006856) (lf 1720444884831944766) (lf 138552827412566)) (node (lf 11611185293) (lf 1810581) (lf 3359031) (lf 11611185293))) (node (node (lf 7379454317793297612932) (lf 136902151184537) (lf 15101321377) (lf 92369177608216)) (node (lf 1261025489527668744) (lf 1441187619047702576) (lf 1007699) (lf 12080144436)) (node (lf 11611218085) (lf 6241755205) (lf 3293443) (lf 17047576702)) (node (lf 12819243183) (lf 1761433) (lf 3195211) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 9224371956933029675162) (lf 3514795)) (node (lf 12013756563) (lf 68723839311917) (lf 1108016365720617126) (lf 109961632350236)) (node (lf 6375858199) (lf 1728707) (lf 17114783959) (lf 139650862661696)) (node (lf 1035923583015338118) (lf 14966972615) (lf 3244315) (lf 1035923583015338118))) (node (node (lf 1543577607) (lf 1482805) (lf 14832738461) (lf 3219847)) (node (lf 12147957909) (lf 103915996946589) (lf 16980484269) (lf 13423108168)) (node (lf 6510092321) (lf 127007486189767) (lf 1711436586065690684) (lf 117661166649416)) (node (lf 1925295) (lf 14027399313) (lf 3195179) (lf 1925295))) (node (node (lf 22541666164741) (lf 170428463464470) (lf 140202833862875) (lf 92368640737296)) (node (lf 5838659603) (lf 516155) (lf 140203773452463) (lf 105564391079976)) (node (lf 417827) (lf 936859236700815496) (lf 1148555360443678942) (lf 15772418144)) (node (lf 15906218125) (lf 1761367) (lf 3506487) (lf 15906218125))) (node (node (lf 918828891648401540) (lf 1116998273120665752) (lf 15906414757) (lf 13087473688)) (node (lf 6107144219) (lf 106115691421881) (lf 679987) (lf 123157382692916)) (node (lf 11611185285) (lf 15906513101) (lf 3449251) (lf 11611185285)) (node (lf 16040583343) (lf 1843401) (lf 3342667) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 12953460905) (lf 68725987057741) (lf 3506535)) (node (lf 29139004465171) (lf 106115557187765) (lf 1007723) (lf 10469859356)) (node (lf 10551960982613844508686) (lf 1646789) (lf 8523849851) (lf 14362894422)) (node (lf 10920940892388331929608) (lf 16040714383) (lf 3522847) (lf 10920940892388331929608))) (node (node (lf 9597689991) (lf 1387137825643986964) (lf 53332690034775) (lf 3441021)) (node (lf 6641530511650192507012) (lf 7084401006900703232156) (lf 69826438291535) (lf 15033720928)) (node (lf 35736342700049) (lf 127007486173319) (lf 139105000063196) (lf 16644636744)) (node (lf 3288703013) (lf 6107619411) (lf 3178801) (lf 3288703013))) (node (node (lf 40134926016521) (lf 106115288703145) (lf 1008928926708973774) (lf 13087408144)) (node (lf 5838659591) (lf 1040447) (lf 16040960177) (lf 117659019165736)) (node (lf 1466531) (lf 1794253) (lf 1148553160883421374) (lf 15435915366)) (node (lf 4228259887) (lf 1540282755446259734) (lf 3440961) (lf 4228259887))) (node (node (lf 113811198713999) (lf 12550824091) (lf 15839297700) (lf 126454038577176)) (node (lf 1286173) (lf 7121298999747529801888) (lf 2023635) (lf 138550545711156)) (node (lf 3154452519) (lf 15906480269) (lf 3383707) (lf 3154452519)) (node (lf 35737416622121) (lf 1646745) (lf 3473751) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440767492) (lf 11215908654132681342992) (lf 1794139) (lf 3293533)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 13208337187768711561254) (lf 10469269532)) (node (lf 121508719730829) (lf 869298094524989600) (lf 1859795) (lf 117660629778496)) (node (lf 6912532487) (lf 6375989319) (lf 3277077) (lf 6912532487))) (node (node (lf 9463472261) (lf 3959857203) (lf 14832853149) (lf 3285391)) (node (lf 10182728842672787832836) (lf 139100906021021) (lf 1941613) (lf 12080021539)) (node (lf 2214830097) (lf 47834058006599) (lf 16980599003) (lf 1597547)) (node (lf 828759099802157192) (lf 53331750363153) (lf 3227943) (lf 828759099802157192))) (node (node (lf 11208417415) (lf 103915996881045) (lf 6510338135) (lf 3441023)) (node (lf 204823) (lf 69823350956091) (lf 17114718439) (lf 2031651)) (node (lf 106113677893777) (lf 57729796874249) (lf 2089087) (lf 14362173526)) (node (lf 12685025453) (lf 14698602707) (lf 3424565) (lf 12685025453))) (node (node (lf 92918464454789) (lf 136901614280857) (lf 1585320401457348640) (lf 85772107743256)) (node (lf 1261025489527685140) (lf 139650863194286) (lf 15973613744) (lf 138549740404776)) (node (lf 10773096719422698307588) (lf 6241787981) (lf 3227907) (lf 2031851)) (node (lf 7449600047) (lf 1843415) (lf 3424585) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 12953460911) (lf 14832853147) (lf 3408225)) (node (lf 82814444134824463330082835) (lf 35738221977629) (lf 1108016365720846502) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 811075) (lf 16712130791) (lf 15772155968)) (node (lf 127004935774343) (lf 14966989007) (lf 3473689) (lf 127004935774343))) (node (node (lf 13221798021) (lf 12550840499) (lf 123709890863261) (lf 3252619)) (node (lf 12147925139) (lf 106115557073053) (lf 1941709) (lf 1335363)) (node (lf 4362346521) (lf 56629748359175) (lf 16846119099) (lf 16913031292)) (node (lf 1433773) (lf 14027432137) (lf 3457321) (lf 1433773))) (node (node (lf 22541666164743) (lf 846776247694688404) (lf 69825364451415) (lf 85771570872336)) (node (lf 5838675991) (lf 4362592303) (lf 17114718383) (lf 17046683683)) (node (lf 123708011454609) (lf 14027399367) (lf 1720444884026638398) (lf 139652339056726)) (node (lf 15906218149) (lf 1613973) (lf 3408183) (lf 15906218149))) (node (node (lf 86321394720901) (lf 136901614182553) (lf 1013431976714698912) (lf 98966247473176)) (node (lf 6789122479188201341064) (lf 1441187619047702560) (lf 1007667) (lf 13087703092)) (node (lf 12148088997) (lf 7315628109) (lf 3326211) (lf 16913465468)) (node (lf 16040468655) (lf 16711950551) (lf 3244363) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 1810525) (lf 3539297)) (node (lf 1220629) (lf 68723839311901) (lf 57731273269289) (lf 117658213859356)) (node (lf 6375858191) (lf 1859779) (lf 16577781975) (lf 13422362691)) (node (lf 1384489) (lf 16040714439) (lf 3522845) (lf 1384489))) (node (node (lf 2617319431) (lf 11363464594523139899412) (lf 16980353181) (lf 3375485)) (node (lf 10537312389) (lf 139100905971885) (lf 16980484301) (lf 14362001443)) (node (lf 35736342732825) (lf 113812943986823) (lf 1711436586065559612) (lf 123158724870216)) (node (lf 1925307) (lf 15101206673) (lf 3244331) (lf 1925307))) (node (node (lf 40133852209157) (lf 170427658059798) (lf 140202833862863) (lf 98965710602256)) (node (lf 188423) (lf 8523341883) (lf 131407143362735) (lf 11274838056)) (node (lf 811043) (lf 647245) (lf 1148555360443678910) (lf 16644833376)) (node (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3522871) (lf 8707709976289488437388))) (node (node (lf 918828892453732493) (lf 12819341499) (lf 15839543492) (lf 109961363914776)) (node (lf 10404369013426366930962) (lf 106115691389105) (lf 1666398938913718322) (lf 126455917625396)) (node (lf 12148056197) (lf 14832738501) (lf 3482023) (lf 12148056197)) (node (lf 16040452239) (lf 2040033) (lf 3359063) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 11879653521) (lf 53332555702301) (lf 3539303)) (node (lf 15944596496389) (lf 106115557187741) (lf 1941739) (lf 16644276252)) (node (lf 10551960982613844475918) (lf 13490495621) (lf 8389615707) (lf 15033172035)) (node (lf 101716705222823) (lf 1712209) (lf 3178789) (lf 101716705222823))) (node (node (lf 10134560903) (lf 1387141674136010772) (lf 69825498701915) (lf 3506557)) (node (lf 1677910035) (lf 9298023808194401632412) (lf 69826438291503) (lf 15435874339)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 139105000063164) (lf 138551887888456)) (node (lf 4094042157) (lf 5839151123) (lf 3211569) (lf 4094042157))) (node (node (lf 40134926082057) (lf 106115288703129) (lf 1843297) (lf 109960827043856)) (node (lf 117657878806662) (lf 140200686117051) (lf 15973843152) (lf 123156577386536)) (node (lf 1859747) (lf 1925325) (lf 9408965512754617893054) (lf 16644882534)) (node (lf 3288719375) (lf 12617996332616565440534) (lf 3473729) (lf 3288719375))) (node (node (lf 82209907429036952849072136) (lf 16845856923) (lf 1892455) (lf 15771828248)) (node (lf 51129237069845) (lf 869299194305118384) (lf 2023603) (lf 139650057355316)) (node (lf 56628003282983) (lf 1695823) (lf 3211535) (lf 56628003282983)) (node (lf 35737416605737) (lf 2039961) (lf 3490135) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 6376104027) (lf 3342685)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 13208364209366475784230) (lf 10940022812)) (node (lf 6936696433977169445004) (lf 1597507) (lf 1859763) (lf 123158187999296)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 3375385) (lf 88859811084653856798556166))) (node (node (lf 10000343173) (lf 3557187603) (lf 15101305037) (lf 3342703)) (node (lf 10182836931262867980292) (lf 106115557138605) (lf 68726792233005) (lf 12080930868)) (node (lf 4362346525) (lf 56630151028807) (lf 16980598971) (lf 2031683)) (node (lf 385069) (lf 14027448521) (lf 3309863) (lf 385069))) (node (node (lf 13356032135) (lf 846777897163571364) (lf 69825498701903) (lf 3506559)) (node (lf 5838675991) (lf 4362592303) (lf 16040911055) (lf 2031779)) (node (lf 123705863938193) (lf 12101424440460528091144) (lf 1720444884832075870) (lf 15772336214)) (node (lf 15906250925) (lf 1728709) (lf 3506485) (lf 15906250925))) (node (node (lf 92919001325701) (lf 106115288604825) (lf 1585320401457250336) (lf 10200834072)) (node (lf 1261021641035644936) (lf 1581121) (lf 15839396016) (lf 139649252048936)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 3252619) (lf 16912449643)) (node (lf 7449468943) (lf 1761481) (lf 3457353) (lf 7449468943)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 14967070875) (lf 3440993)) (node (lf 10134659219) (lf 68723839311925) (lf 1071983720075411622) (lf 10469531676)) (node (lf 8117414157133615890572) (lf 1614019) (lf 16712130775) (lf 16644571200)) (node (lf 127005338427527) (lf 16040730831) (lf 3490073) (lf 127005338427527))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 139103322218653) (lf 3449251)) (node (lf 99516339658901) (lf 139101174472877) (lf 1941677) (lf 1597603)) (node (lf 6509830169) (lf 56630687948871) (lf 2072701) (lf 17046683715)) (node (lf 1532077) (lf 15101206733) (lf 3506473) (lf 1532077))) (node (node (lf 40133852209159) (lf 846777897163456660) (lf 6376087639) (lf 9663963152)) (node (lf 188435) (lf 69823350956079) (lf 16040714415) (lf 17046986878)) (node (lf 303139) (lf 14027399365) (lf 14093884496544365527102) (lf 126458870415456)) (node (lf 12684992653) (lf 14832672917) (lf 3424567) (lf 12684992653))) (node (node (lf 95118293082253) (lf 864792845361676440) (lf 1892579) (lf 105563317338136)) (node (lf 1269787) (lf 1441187619047604256) (lf 811091) (lf 109963242962996)) (node (lf 11342749829) (lf 14027432133) (lf 3350935) (lf 17047683198)) (node (lf 12819226791) (lf 16711868617) (lf 3260747) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 12953460909) (lf 68725987057755) (lf 3359079)) (node (lf 15944596496403) (lf 68723570810925) (lf 893035) (lf 123155772080156)) (node (lf 10551960966120767406094) (lf 1613893) (lf 16712122552) (lf 13423370312)) (node (lf 26940786663461) (lf 13893165199) (lf 3359007) (lf 26940786663461))) (node (node (lf 4764803079) (lf 1387141674136125476) (lf 9298167940976811278492) (lf 3391869)) (node (lf 12147990677) (lf 139100905971869) (lf 16980484269) (lf 14362632278)) (node (lf 53328528777241) (lf 127008023109831) (lf 14020088513050138345532) (lf 126457259802696)) (node (lf 1053944579064430754) (lf 8265082710607389065360) (lf 3309867) (lf 1053944579064430754))) (node (node (lf 22541666230281) (lf 170428463366166) (lf 140202699612375) (lf 105562780467216)) (node (lf 5838659591) (lf 516143) (lf 140203773255855) (lf 13087604776)) (node (lf 1351843) (lf 12175328519692063703106) (lf 1148555360443547838) (lf 138553498501216)) (node (lf 1433647) (lf 1540282755446358038) (lf 3375425) (lf 1433647))) (node (node (lf 918828892453707908) (lf 12685107379) (lf 15839543460) (lf 117657945423896)) (node (lf 120407060603027) (lf 106115557171377) (lf 2056439) (lf 12080472116)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 3514795) (lf 6641602578041397330052)) (node (lf 8781505959783715618958) (lf 1843353) (lf 3408215) (lf 8781505959783715618958)))) (node (node (node (lf 2483101701) (lf 12953460881) (lf 68725987057693) (lf 3178861)) (node (lf 29139004497941) (lf 139101174472891) (lf 1958123) (lf 139648446742556)) (node (lf 10551960982613441822734) (lf 1679557) (lf 8389615675) (lf 15033983072)) (node (lf 828759099802173604) (lf 53331750412361) (lf 3227941) (lf 828759099802173604))) (node (node (lf 11208302727) (lf 103915996995749) (lf 6510338139) (lf 3539325)) (node (lf 1677910035) (lf 1564735) (lf 69826438094895) (lf 15436374118)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 139104999932092) (lf 139651399532616)) (node (lf 7315267629) (lf 1761491) (lf 3309873) (lf 7315267629))) (node (node (lf 92918464454791) (lf 136902151184565) (lf 53332689952801) (lf 123154966773776)) (node (lf 1253401) (lf 140200686117039) (lf 15973843120) (lf 126455112319016)) (node (lf 1351717) (lf 1925327) (lf 3162371) (lf 138553901154406)) (node (lf 7449485359) (lf 14967038151) (lf 3506497) (lf 7449485359))) (node (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 61029808136231) (lf 16644243480)) (node (lf 85837127663781805736280084) (lf 869299194305118368) (lf 2056419) (lf 12885450816)) (node (lf 2751782919) (lf 5436465223) (lf 3457297) (lf 2751782919)) (node (lf 35737416572945) (lf 16711950537) (lf 3539287) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x49c3b9c2c905d9 0x1dde19483d48eeb 0x1de6197844107a9 0xa342a084350d39) (w 0x18bc307477b8502 0x1dfe232877d8b16 0xb6c3c0c51b0a95 0xb7416f81b68f07)) (q (w 0x1e16275854a85bb 0x161c2bd85f507b5 0x11143c4c0e90f0f 0x1e3622283da8f17) (w 0x9523c7c6430be9 0x18642e9848509e2 0x17ec2fe85750aee 0xca424a818107b6))) (q (q (w 0x1e4632185ca8aeb 0x39412987938b0e 0x112c3c147958446 0x1e5e31c86368f07) (w 0x119429887998c1a 0xb640bd82508f37 0x16742da81650356 0x157c2b285610ace)) (q (w 0x33407242d9800a 0x1e7e255853a8f3b 0x1e3c2c347a18a4a 0x94a3d2c3d70f47) (w 0x174c3d3c54b09da 0x17f42b985770c8a 0x13cc1eb47a98bf2 0x36411182528f57)))) (q (q (q (w 0x1ebe291853a8f5b 0x18d43d8c6430c81 0x146c22885350a96 0x1ed604f82388f67) (w 0x1e323dbc4f3051a 0x9b4369478d818e 0x13dc29d47b98e1e 0x1ef61fc86ee8f77)) (q (w 0xfe438147bf8df2 0xfec39d47c18e1e 0xfe433a47c387fa 0x1f0c3e3c67f0f8b) (w 0x1f26291853e8f87 0x1ee23e5c6390bb1 0x18cc2f547cd84d6 0x1f3413386e28bd7))) (q (q (w 0x190c30547b98f72 0x119c3e7c6410f9b 0x98413286e28fa3 0x99631785c484c3) (w 0x171630c86290bf5 0x11d23e9c7910b81 0x1f342fa47d58956 0x18423e6c3d50beb)) (q (w 0x1f662ef87d78c26 0x1f2c2e147db88ce 0x15c42e1823a8fbb 0x19bc134867e8fbf) (w 0x151a3f0c7b90cd6 0x9b437c47e389d6 0x14f2130c2610da2 0xb2c2a547e58a46))))) (q (q (q (q (w 0x1fa632185d68fcf 0x9223f5c7910bad 0x8440db47ed89fa 0x8d611182348423) (w 0x1fbe285850f0e99 0x6923f8c4ab0a85 0x18242f847f382da 0x1fd60d583570b6e)) (q (w 0x16e23fbc4cd036d 0xf522dcc1ab0ade 0x149c0db47f98f0a 0x1ff60e181b68ff7) (w 0x623ffc6390b85 0x171a394c6c70e52 0x1fa432048018c26 0x200e28585168fd3))) (q (q (w 0x185a402c2630a2d 0x14842a546178c86 0x16de2db81aa900f 0xf5a404c4290f91) (w 0x1fac176480b8f0a 0x996132863a901b 0x107c14c85350472 0x107c29a463b813e)) (q (w 0xdbc1b98474901f 0x2046165825086df 0x18da409c5d705d9 0x205617687cb8f96) (w 0x16ae2d5862f0bb5 0x142240bc31b08f1 0x4cc23248198a5a 0xd5c2f586209037)))) (q (q (q (w 0x17f43fc45eb8982 0x174c2b985770c8a 0xb2c22182510b9e 0x1fe631785f88aef) (w 0x13cc3f383d50c8a 0x15de221857709da 0x207609982d105dd 0x1796307862f0bc9)) (q (w 0x207e233860f8692 0x173a410c5230aa5 0x9442e7c6450c5e 0x36412a48238a96) (w 0x16e02d864a904b 0x209e0ac81950321 0xa8e15182b5036d 0x14d215ac2d10f01))) (q (q (w 0x14d2414c5710c6e 0x20b6234882b8f32 0x20be2bd85cb04a9 0xf52418c223046d) (w 0x12d423b48338886 0x20de1118250906b 0xae615282b9036d 0x119c41cc7cf0a95)) (q (w 0x20ee16881330896 0x6422b6c56f0ad9 0x184c2fe456f82b2 0x137a41ec5d30bfb) (w 0x146c29a483f894a 0x112c16d88229083 0x1e6423448438a36 0x1f663ec82ec8f33)))))) (q (q (q (q (q (w 0x1f34232484588ca 0x211e14083008f9b 0xbb240ac8150a69 0x212611c87dd8fba) (w 0x1372425c82b08c9 0x1192426c4e5038e 0x20f41ed484f8bea 0x214e294845a90a3)) (q (w 0x6421a6c34d09c9 0x6da0c8c1e9033a 0x1f2c299419d8a56 0x215641e82548f97) (w 0x215e066822307b6 0xcf442cc38b09c9 0x1e2a1a6c311069a 0x16423c5c12f018e))) (q (q (w 0x216e07585918af2 0x11a242ec50d0a2d 0x1594002485f873a 0xedc26e45658ace) (w 0x1dfe3bf80ea8acf 0x2062430c05701d1 0x129427043c5878a 0x158430f84a89033)) (q (w 0x1752431c3570bd2 0x62c0db45d58af2 0x15e62bc85c890cb 0xd5a2dac5b50355) (w 0xa6c0db45c98bda 0xacc15081b68bdb 0x219e1d286628567 0x1622434c4ab08ed)))) (q (q (q (w 0x3ac31cc5c30c72 0x21b60e4824890d7 0x16342f3c6290bcd 0x24e049823090df) (w 0x2044118c4ed0fcd 0x19062bd85cb0c82 0x11a2438c5db05dd 0x11da439c0eb0efa)) (q (w 0x31412b4875896e 0x4fc09b868c90ef 0x21ee276854a90f3 0x21f612b879301d1) (w 0x157e2b0855f0009 0x16b22b0c2db10ed 0x21de2c685ad8c52 0xf6243fc13708c9))) (q (q (w 0x334111885590aa 0x676251819c9103 0x172c441c0c504a9 0x324074457b8af6) (w 0x221609780e88b97 0x176c2c5c62f0b15 0x221e16482568c5f 0x642444c5230aa9)) (q (w 0xfe419e419182b2 0x223631c823a9117 0x952447c05501d5 0xfa41a648918446) (w 0x11c28685170322 0xc5c1a3434d8912 0xb44176431787a2 0x224e222874c8913))))) (q (q (q (q (w 0x17e42b986450f05 0x17e630584648ae7 0xf6244ac32108f1 0x18bc074489789e6) (w 0x107c2fc489985e2 0x28407545f9826e 0x227603780829137 0x18dc11c84ed0a69)) (q (w 0x221a2b8c5710b86 0x200411c45c3818a 0x17d423346378b1e 0x21bc074480187b6) (w 0xc441f4888a90df 0x216e42d86149117 0x14223eec7dd046d 0x118213ec27d04f6))) (q (q (w 0x177c178489f8742 0x184623486110c26 0x96612c883d07b1 0x1d5a2f6c2a70bd9) (w 0x1f4c11c475787ea 0xbbc3f582568fa7 0x228609680e8907b 0x137a451c4510fcd)) (q (w 0x21f21b9c4e506e6 0x21dc07548a5818a 0xca422883da914f 0xbfc10585ec9153) (w 0x85416e48ab8606 0x124210ac2ff060a 0x1972456c50d08de 0x6da457c05d00ae)))) (q (q (q (w 0xc12458c29d055a 0x83418148b38292 0x18663148618916b 0x22de0bc83230921) (w 0x14f245cc3b907b1 0x7ac3fe48bb8956 0xc14124824f045a 0x22f627f85548ffb)) (q (w 0x92a45fc507048d 0x7b42aa48c18a0e 0x1de1bd807683db 0x12321bdc56d0009) (w 0x6c415e456d8a22 0x23163f4854c9187 0x372436c86d0495 0x178206ec009000e))) (q (q (w 0x6742aa45e18bc6 0xabc14f81b6918f 0x2326237848a853f 0x15222cdc5e30b35) (w 0x146c45148cb8a36 0x155c266819c9147 0x85c18248cd8ab6 0x127429e48cf854e)) (q (w 0xbfc12487fd0a06 0x13dc2ad47fd8556 0xc441a045598ab2 0xcfe188833e8683) (w 0x64a19ec3110679 0x55c0bb419382b2 0x24e13d809282ef 0x61a13dc4970951))))))) (q (q (q (q (q (q (w 0x1264261418782a2 0x130624c84c08953 0x59a0b2c14f02c9 0x31c4544167829e) (w 0x156e06c88868987 0x1216cc14f05b1 0x158c002456b8ad6 0x162b480048ac7)) (q (w 0x6aa046c5810119 0x16cc0d545698b62 0x16062f483568357 0xd5a2d8c5ef06ad) (w 0x17cc1ab45b38be2 0x13d631584f486af 0x2322cbc6430b2d 0x18a42bf408d8c86))) (q (q (w 0x163e309858e8aff 0x16522ccc6130b31 0x18c42b445958bc6 0x160631885808ad3) (w 0x6aa2b1c6330ac5 0x18b42cf41ab8c66 0x169631685a48b3f 0x16c2002c6250009)) (q (w 0x182430245b18c4a 0x15ae304856a8bc7 0x622d9c6090b65 0xc3c00c43138626) (w 0x17a63928018861f 0x62183c3070031 0xc5400c43118622 0x17be36b8018862b)))) (q (q (q (w 0x622f8c7170031 0x1cb400c45f38e02 0x182639880188c0b 0x62309c71b0031) (w 0x19cc00c46258e46 0x18ae38f80188c53 0x62316c6ed0031 0x1a4400c46318cb6)) (q (w 0x5e00b83608033 0xd82319c6af06c1 0x4c1b0400d801a 0xd8636186328027) (w 0x17a2049c15b0125 0x1ab418345e98d82 0xc560ae8314860f 0x17c22f7c6a30bdd))) (q (q (w 0x1aac2f945f18d66 0x181636586048be7 0x184a304c6cf0c11 0x1afc31246138d6e) (w 0x18a633486288c4b 0x18b2315c6bb0c55 0x1944318462d8d4e 0x6634380188c63)) (q (w 0x3400980170e51 0x36412946338eca 0x175412946438592 0xebc26e46518c92) (w 0x74429f465b895a 0x21b415e82488ce7 0x92a348c5030a56 0x1bd2356c16d045e))))) (q (q (q (q (w 0x1592357c6ef0652 0xf5c1ed83bd0656 0x1b0e11186428d83 0x1fea365c2df0605) (w 0x71e2a1853f038e 0x159236bc5230aad 0x10f440346ed817e 0x1c5e04e80ea8e03)) (q (w 0x94a38dc43f08c9 0x1c8e05f871f8456 0x18ca392c43d08c9 0x13cc129472d88ae) (w 0x1600285848e63 0x12122c2c4190e49 0x25c2b547258302 0x4c00b85f28ff7))) (q (q (w 0x5fc12a4807801a 0x34009860890db 0x1342e548878ed6 0x1bb606486ec9153) (w 0x94a468c05d01d1 0x166c08c48d3818a 0x1ec43d348d58c92 0x1e9e30a860b0baa)) (q (w 0x125c24d85330ecd 0x236615f830091af 0x14d224dc49b0a61 0x77c2a4451f8a3e) (w 0x15a42dd48db83b6 0x76412b48dd840a 0x125c24d48df83b6 0x23860de85388937)))) (q (q (q (w 0x29a471c2870a3d 0xe242404005800a 0x131427240a7870a 0x180c04b8420870b) (w 0x23962e485b10aca 0x239e12685030a7d 0x7760ed81dd0239 0xf42474c4c50ab1)) (q (w 0xe0c2a348eb877e 0xbb2476c44708ce 0xb418748ef858a 0xa1c16182ec91e3) (w 0x23d61d2834a91e7 0x238247bc0210331 0x2e430248e1837e 0x23b627488ec91f3))) (q (q (w 0x201a478c15711e1 0x188c26048078e1a 0x189e31384c091f7 0x23ba47ec77d01d1) (w 0x7f42db48ef850e 0x17941a548ff83f6 0x16ac0cd434b88ce 0xa5434e45ab85de)) (q (w 0x24062f082ec8bcb 0x11a2481c3bf07c5 0x176c176460f8c1e 0x18bc07549058b16) (w 0x231646282ee8c5f 0x94a483c5270a81 0x8c63c887b10462 0x231a484c2dd1199)))))) (q (q (q (q (q (w 0x231e10b820d05ba 0x662485c7b10a95 0x1e4c2b0490d8302 0x7c40db490f81d2) (w 0x13fc29384910916 0x24462a1853f0966 0x18ca487c0c5121d 0x1e0a489c3a7075a)) (q (w 0x15862b089158b9e 0x212a48bc5270a79 0x13fc24649198a36 0x122a48dc4c50aa6) (w 0x13141a6855309fe 0x175430e491b9236 0x107c14a8814923b 0x1f2e3e582ec902b))) (q (q (w 0x247e223843d0b65 0x1722490c79304ad 0x221a491c447087a 0x2292443c76b002e) (w 0x21dc07448a58592 0xe542ae48778336 0xe8e1d18468924b 0x249e10b820d036d)) (q (w 0x119a2bdc57b0b0d 0x62494c0eb0efa 0x94a495c0b70172 0xc42496c5d70f22) (w 0x2b4495492f815a 0x8c616582309257 0x124424581f10add 0x21c62c588708adf)))) (q (q (q (w 0xb2c11885d705dd 0x20f60c0883c9263 0x151a2d5c1810b55 0x151a3e7c4650f9e) (w 0x1c408749338a36 0x12c421887ae926b 0x23d602c88f4926f 0x24e606282c904a5)) (q (w 0x472053c0a708cd 0x94208ec0c50592 0x95249dc2c70306 0x16d42b586ed030a) (w 0xdfc240493d8b6e 0x17ca053c0a70706 0x12a2032c05f00ca 0x94041437f8c42))) (q (q (w 0x11242334025810a 0x122c1a6848c8903 0x14ca254c50b069b 0xe942334621851e) (w 0x6c4172493f827a 0xe4c1a042e385c6 0x144426288c685cb 0x250e25684e69283)) (q (w 0xf5a4a2c4eb07ad 0x212a4a3c4650bea 0x12ac3f2494989d6 0x233c16e82fe9297) (w 0x253e2758946929b 0x1e6429c49519096 0x254e27c84788f33 0x11da4aac3c107a1))))) (q (q (q (q (w 0xf424abc4af02e2 0x11bc23b495988e6 0x2576237847492b7 0x1f224afc32907b5) (w 0x258e1588961886a 0xd3241cc83908c9 0x145a4b2c50d08de 0x12123ddc4ab0f76)) (q (w 0x142c36b49678b8a 0x25ae1dd894692d3 0xbc24b6c4170876 0x25be14988e191c2) (w 0x14224b8c0cd07b1 0x88c11c497388de 0x166c16d811892eb 0x1e0e3c1844b0c92))) (q (q (w 0x19624bbc13708d1 0x12402c81a30432 0x25e62c880e48cb3 0x3924bdc09f01c9) (w 0x17436a497d827e 0x1bfa4bfc26301d2 0xb2c3d449819272 0x12e44b249838886)) (q (w 0xc244b849858a9a 0x13342ac49878616 0x262e062897a9313 0x122a4c6c3b508d9) (w 0x13142a943338666 0x148c3cf498f8a22 0x264e22a85589323 0x150a4cac1cd02ed)))) (q (q (q (w 0x266625589978562 0x266e18683090e49 0x15024cec2b10a7d 0xabc29e499f886a) (w 0x3924d0c4b70a46 0x27c3c687a38f46 0x3143d384649347 0xf723d3c13f0592)) (q (w 0x33409b809f0f46 0x9ac12f86710dd6 0x9221eec30b0612 0x88c46947a384be) (w 0x266e24a899a91a7 0xbb24d2c13f0dfd 0x269e147892d925a 0x234a4d4c12f08c9))) (q (q (w 0x88c27a49ab85b6 0xc3628d830d0616 0x46427ac5990ba5 0x26b606289390592) (w 0x26924c0c2691301 0x26624bfc97f04be 0xf7434789a5886a 0x94c39582cb0dfe)) (q (w 0x25fc3758223061a 0x17f428b85d50b22 0x110c41980cd0bfe 0xfd41fe871d0ce2) (w 0x143418583090e2a 0x90423b430d8e32 0x3a229ec53d07bb 0x6042bb468f80b2)))))))) (q (q (q (q (q (q (q (w 0x25fe06680e88e57 0x5244d7c2a90215 0x26ce09682ec9363 0x3144bc49b58592) (w 0x245e255891692f3 0x11e24dbc1eb09c5 0x31407249b988de 0xe341c785589377)) (q (w 0x88c1658252937b 0x25ca4e0c0cd137f 0xfd439349c38a1a 0x271e1478236938b) (w 0x15824e4c7d10a99 0xf3412549cb8302 0x13f40b68479139b 0x201413189cf89f2))) (q (q (w 0xc0c090878893a3 0x260c37f821b0cb2 0x145c285872f0886 0xc24185888102f2) (w 0x17541118253057e 0x261c4e886eb0bfe 0x271438e83f90e2a 0x19661fe8671019a)) (q (w 0xec437fc071010d 0x88c4c086588e3b 0x17fc2ea89d10dd6 0x19661fe8671130e) (w 0x2594262830d0e5d 0x196436a899b0e42 0xf4c4c385fb0c32 0xfe438a83fd0ce2)))) (q (q (q (w 0x17ee12f8516861b 0xc3618683e90e31 0x137a32cc3a709c9 0x137a338c4e7071e) (w 0x4e41764715899e 0x220622284648e43 0x204a186c30d0e4d 0x11d24c0c28d0272)) (q (w 0x261e2828479132a 0x11e24cac0b30495 0xa3c176499b879a 0x27463d58254938b) (w 0x274e0b6822d048d 0x137a103c2070421 0x150c15c84c90412 0x2756288848a8423))) (q (q (w 0x724016c02d02ed 0x13fc23b89d788ea 0x276625587f10a76 0x276e09e80cd0d1d) (w 0x241e0db82b9120d 0x3400980170c51 0x1eac12949dd8cfa 0x277e3c78791019a)) (q (w 0x14ec0e88275036d 0x48c4bd41d18a7e 0x146c14c880e92f7 0xe940988466901f) (w 0x36c436816493c3 0x16dc2da856b0b3e 0x8dc0e085388b3f 0x7063cb87ff052e))))) (q (q (q (q (w 0xb2c436c4431015 0x1af4194857693c7 0x544285850d0d9a 0x27961fa86b88aef) (w 0x271e0a78153138d 0x279e20f82951095 0x1e2a482c90501c9 0x12124f4c05d0652)) (q (w 0x5560aa81510652 0xf5a4f5c12f01c9 0x12c43f247e38fc6 0x27be255895a93db) (w 0x199a4f8c0cd04a9 0x17f41ed80cd07fa 0x125419481550c36 0xfe435841558886))) (q (q (w 0x1b3435a86bd02aa 0x145c285850f0a1a 0x186e0b8887482ab 0x22224f9c05d1149) (w 0x27de26289f58a22 0x20924fcc50f0a2d 0x27c2412c15302a2 0x145a4f8c15302a2)) (q (w 0x97c0aa86a1139e 0x1a820aac3f50d72 0x163c074805d100a 0x27c409f85d30aee) (w 0x1aa41fe8667019a 0x1ae41fc86b102aa 0x1b141f486b507ea 0x96c14d89d282ab)))) (q (q (q (w 0x17b416e88b48aef 0xcf245ac94d119e 0x253624688cf872a 0x24fa4e7c3fd0d89) (w 0x31c222805911fa 0x193e09081450c9e 0x271e0aa89c70d49 0x145a4e9c31b07a1)) (q (w 0x193c18249fb84d2 0x1b144f282690436 0xfd409786b88c9f 0x1a8402e80e90d8a) (w 0xfe4362464f8c9e 0x1a142c7864f0d62 0x95404f82810ba6 0x1aa4066823b046e))) (q (q (w 0x5444e78667138e 0x554352814f02a6 0x4bc440464f8ffe 0x19624e3c7d71103) (w 0x173441246598996 0x1314254464f8c9e 0x276421a8684904b 0x1ac402e80e7013e)) (q (w 0x3342e9858f07f2 0x9a433386a113e2 0x1b240aa86a504d6 0xca442b46a18c9e) (w 0x1af435886670886 0x14341fc83fd0d9a 0x1a940a885170a16 0x1a841fa86b902aa)))))) (q (q (q (q (q (w 0x14fc140823682a3 0x10d44f186cd0a46 0x19244be809f0d0a 0x17543ff858f0bfa) (w 0x27c406685cd0ba6 0x554352814f02a6 0x25720a7c64f0d92 0x53c33341538792)) (q (w 0x1aa41fa86b907fa 0x1f7c2e6414f82a2 0x55621a853e82a3 0x1b12327c4cd053d) (w 0xd94210414f829e 0x53c1f486b48ccf 0x142c2fd414f8d8a 0x1a8628885168d0b))) (q (q (w 0xd32352c5111235 0x148c34846a98a1a 0x476096811c8d23 0x26b2358c1391029) (w 0x13e424946b5825a 0x18c394448f891e 0x2743fd44938dc6 0x14044ac46b9829e)) (q (w 0x10d429f854311ce 0x19d235ec0b7056e 0x150a02dc8af00b6 0x108c40346c586ee) (w 0x131c15189110862 0x27440bc848f0992 0x161c28687910f1e 0x1e2407487090646)))) (q (q (q (w 0x1c34355805d0aea 0x1c1c22286bd10f2 0xfa438280cd07ea 0x1e443c789d08d93) (w 0x1b4c36487c08d9b 0x2b435646c98cde 0x195c10e87f300ca 0xf6c2ff859113b6)) (q (w 0x143438187090652 0x1b24131880507f2 0x1c1c3828445019a 0xff433783f507d2) (w 0x1ab606680e680cb 0xf62364c0c107ad 0x2e449743d98652 0x34c11582548fbf))) (q (q (w 0x59e0dd81668fe7 0xf24017837900e9 0xde6225889280eb 0x202a2fac5f507b5) (w 0x1fee06c845105b6 0x193609481310c99 0x10b61d7842d08d9 0x113e063844f07ad)) (q (w 0x2282403c50507a1 0xd942324815818e 0x53c2af489388ce 0x158e0a785628abf) (w 0x15921bdc14f06f5 0x53c2b54565829e 0x16de0a785b68ad7 0x16d22dcc14f0b71))))) (q (q (q (q (w 0x53c2b445b5829e 0x6ae0a781aa8ad3 0x1fd2360c14f0d81 0x53c47f47f5829e) (w 0x22be0a788dc9143 0x1246ec14f11c9 0x53c3764005829e 0x23960a7893c8ddb)) (q (w 0x116a0a7c14f0b3d 0xe7c3fa459f8816 0x23fe16889b291cf 0x244633f83eb0e91) (w 0x24441f483fd0ced 0x21ec09988489223 0x180a43dc2d10896 0x180e33385b18b62))) (q (q (w 0x46408d803906f5 0x199c05180fd0136 0xe0c1ab85810c02 0x126423284671126) (w 0x177c3eb85d70b2e 0x1c0443d82ed061a 0xb442a681330f02 0x240432440398896)) (q (w 0x4cc16880390137 0x7340e184e08073 0x5942b585a08147 0x46e285882081fb) (w 0x596285850d0ec1 0x22821c1c37b06ad 0x138617682f10582 0xc022c0c8b11165)))) (q (q (q (w 0x12ac2734597828a 0xdd61ba86c48b43 0x2192300c64f1111 0x8407e464f82b2) (w 0xaea07ec2370472 0x17220d8c1ad0362 0x1dd2333c4410876 0x2e41e846c58fd6)) (q (w 0x88c06682528eeb 0x1234023848a90cb 0x22ce0c0883690f7 0xd7424f821f0acd) (w 0xd3c1fa849d06be 0x127424f847509ba 0x15521a7c7650942 0x163c4bd435d8a16))) (q (q (w 0x1286288855486bf 0x159e3c787b10ff5 0xf6a3fdc0cd0d99 0x13cc4b84901819a) (w 0xb423a491b84aa 0x334498492f88ee 0xf6a498c443027e 0x11b249ec4431306)) (q (w 0x1cc44b849598856 0x128c1708554935b 0xd3c0da81b3093e 0x1d920d9c7650a16) (w 0xa2c2dc41b587ea 0x1e143bb42e18506 0x128e2eb878f0f62 0xff43a389310cf9))))))) (q (q (q (q (q (q (w 0x7e40da875307d2 0x1dac3b2834f0e1a 0xa4c3fa41b38366 0xbba1a7c287036b) (w 0x31c3c4467d827e 0xcfa3a3c12d0e1b 0x6cc26f4753808e 0x21920d9c49d093e)) (q (w 0x19442a6449d901a 0x33416589830f56 0x11fc411449f8886 0x110c4c1893d0f56) (w 0x127e06682cb093e 0xa3c11182c90fb9 0x19463d586508ecb 0x33415a876b8f52))) (q (q (w 0xb2c2d547778596 0x2036021833e8b57 0x942411c4431201 0x12ec2a342518452) (w 0x15a430f4547888e 0x24c645082f08c3f 0x9c24d9c0530ad5 0x5fc2b249cf8466)) (q (w 0x32c1bd49d18b6a 0x4fc4e249db8182 0x21fe20f887e938b 0x33401b80351235) (w 0x246e2178996806f 0x190a274c4e90905 0x279622280d90f56 0x27921d1c41b0745)))) (q (q (q (w 0x65c11b49e58f1e 0x17542bc82eb106e 0xb2c2a449f18bc2 0x6640b3819a93fb) (w 0x66600e88f682cf 0xb66111816105b1 0x23de262846f13a9 0x16d24ffc4ab08f5)) (q (w 0x16d2161c2c3059a 0x264437d42cd82f6 0x280e12e824e9403 0x233441082750fed) (w 0x11d40ab81c909f2 0x148c45d84ab13fe 0x131425047f78366 0x11bc262848c8943))) (q (q (w 0x13fc23a4a058a22 0x34e069871e940f 0x6da16ec1b305b9 0x6cc15c41b78366) (w 0xace0d982b28573 0x22c22f6c1b30bd9 0x6cc14f471f8366 0xa8e0d982a2853f)) (q (w 0x32455c1b31155 0x6cc10a400d8366 0x71e0d981c6842b 0x5a009c1b30025) (w 0x6cc46340178366 0x231e0d989089163 0x22d2484c1b3124d 0x6cc4a048b58366))))) (q (q (q (q (w 0x7460d981d0924f 0x842103c1b3040d 0x6cc48342118366 0x16060d98580920f) (w 0x1802327c1b30c9d 0x281435f41b38366 0x18b2300c1590d9e 0xb1c2db462d801a)) (q (w 0x250615382dc8d7f 0x18b600b80130c59 0x17be00680170bdd 0x14e2017c06d005d) (w 0x13b411b4a09851e 0x3f40dd82ea9417 0xa2c2db4a0d846e 0x282c29a4a0f8506))) (q (q (w 0x56c0ab824a9417 0x284e0b689b89423 0x3a250ac0910215 0x84c0db4a178096) (w 0x31c4bd4a198412 0xe4c1ca855292f7 0x4c2f743418682 0x286e25582108bdf)) (q (w 0x34c0f0c1e1030d 0x81c0d247f38fe6 0x11b2103c16d0aee 0x12ac50345778752) (w 0x25342484a078f3e 0x17162e283d8929b 0x21d250ec01b0ad5 0x13242464a1f82d6)))) (q (q (q (w 0x259e4b389709443 0x1ca2511c12f128d 0x12dc0db4a25807e 0x2bc159824e944f) (w 0x28ae40187709453 0x288a516c8030d05 0x21c40744a23888a 0x28be265863290e3)) (q (w 0x7ce41081f303a1 0x28c6256831908f5 0x28ce22984550c65 0x288251ac46f1049) (w 0x39251bc1b70c9e 0x12e42474a39825a 0x28f63d582389477 0x28362f085791419))) (q (q (w 0x39240dc4451035 0x28343244a3f8c72 0x9ee30f827a941b 0xbb2161c5650585) (w 0x1e44361461f8c5e 0x4b4072862f8b0e 0x1c7c18246c3818e 0x5640cf4a418286)) (q (w 0x14344a64a4382ae 0xcc41978382948b 0x28ee1918a3a865f 0x1f9a35fc2c10d7d) (w 0x1fc428c8281141a 0x1f9e16582230f3e 0x47a423c2bf108d 0x161c07240f581ea)))))) (q (q (q (q (q (w 0x28360638a38823f 0x21a251cc2b90a7d 0x10043354a4782ae 0xb660b182d88803) (w 0x2772524c1eb038d 0xb7226ac1b709aa 0xe6436b49a19342 0x1ba236bc5230aaa)) (q (w 0x233c2b7406580ca 0x218609e88608adf 0x22b619181791159 0x18b2467c2810479) (w 0xb6411d4a4b8816 0x293625982dc85b3 0x1f92527c1c902ed 0x293426f47e5949a))) (q (q (w 0x293649384c513ee 0x27d248bc9171211 0x27d64d0829f09a6 0x273a528c4d30919) (w 0x4c2f84a53832a 0x236252ac017001a 0x18e411e48d98242 0x6dc3278a5094af)) (q (w 0xd840db4a518a22 0x149c35484c9098e 0x12c425984ff0a4a 0x1314263888694b3) (w 0x83e10784e4910f 0x12ce25981c509bd 0x137a199c4c70665 0x133c26e4a5b83d2)))) (q (q (q (w 0x7c60f88a5a94bb 0x1a5a52dc26f1459 0x70c23b4a5f826a 0x5e451d4a61925e) (w 0x299644386a894c7 0x283a395c3290e55 0x149c5134a678ad6 0x27b4525853e944f)) (q (w 0xafc14089690dae 0x142c291867d05e2 0x1340744a4b827e 0x14fc513854294d3) (w 0xaea513c2b90a87 0x277c2c342bb84ea 0x29b60b0823694d7 0x291a537c40f01f1))) (q (q (w 0xeec2274a4782ba 0x81e12d8206889f 0x1d2197c309065d 0xc3f940758796) (w 0x1fce0638a228007 0x14f2356c05d0d59 0x4b433f453d8956 0x247648e84849447)) (q (w 0x161a538c13501c9 0x4fc332482f905e 0x13c442a4a738272 0x21c24b3c0cd12ce) (w 0xd4a438c0570276 0x12a253ac0e90092 0x175a254c46f09a2 0x29e633e8a7793be))))) (q (q (q (q (w 0x256a53dc8030e7d 0x8424adc46f13ae 0x84652384ab085e 0x57436784c50ad9) (w 0x3418a456d82b2 0x1e924ebc013002e 0x19823d2ca0d018e 0xfd439a4a7d80ae)) (q (w 0x2a0651f823a94ff 0x392060c2270182 0xfd436e42278f0e 0x12ac0a989d88f0f) (w 0x12ac4ad87f09507 0x108c21885ee92b7 0x119c3be80e48bdf 0x2a160978445018e))) (q (q (w 0x1f224cbc435132d 0x82c0e349f593ea 0xfcc3aa41c78602 0x2a1e3be88808417) (w 0x19ce29186730f5d 0x43a0aac1550cc9 0x205a3d7c06d016a 0x29241824a8988de)) (q (w 0x21b43b74a4985fe 0x108c218863290db 0x7ae0f581b69517 0x14fa546ca0d0e1d) (w 0x10d450d4a5994b2 0x2a3e47f876e9437 0x16da548c26910b9 0x1f8a142c2850522)))) (q (q (q (w 0x298e41186cd14c6 0x2834549c3f50e1d 0x1e444df8a92952b 0x2a560668a950b0e) (w 0x394506812f0e0d 0x28ec3f14a97819a 0x5e438384431046 0x1e3c3d88255137e)) (q (w 0x2a5454b85870f22 0x190a54ac223019a 0x28342c38a978f22 0xd1a549c2231526) (w 0x61c234832b06d6 0x16d43fa85a50742 0xbc21a3c43b0882 0x2a66145823d0376))) (q (q (w 0x401b83470d81 0xc342da85a5030e 0xafc4fb4001819a 0x161c3c88865006f) (w 0x1c1c389812f01ca 0x33454a8a930d86 0x1e3c3d88a62830f 0x152a1a3c443019a)) (q (w 0x219422885d50c92 0x71c29f82bf0a32 0x1a720e3c4290d8e 0x19840e382b112f6) (w 0x16406680e50242 0x71e54880cd01ce 0x71e0e385670b0d 0x2a440e3820b0e75))))))))) (q (q (q (q (q (q (q (q (w 0x3344f541c788ba 0x161a2b3c1c70eaa 0x71c3aa8567068e 0x3943c98864838f) (w 0x1d5436b8137057e 0x27d434e84291516 0x71c3b7851112c6 0x3340c38a910d8e)) (q (w 0xb24096849c830f 0x8a40de8000838f 0x4fc1298257120a 0x18542c685e70f1e) (w 0x161c3c888df0b22 0x1efc01b80cd12fa 0xd1c2ef86fd1496 0x1bcc4be85870b1e))) (q (q (w 0x1bdc54883f50dd2 0x11f40ca81870df2 0xef416c4001819a 0xc3422182d507ae) (w 0xde111825502fe 0x1b62000c0011505 0xfe439a417f87f2 0x6f61b187f4830f)) (q (w 0x55216ac0010cfd 0x26120aac281051a 0x1f9a16cc2cb0886 0x34c0ca8443061a) (w 0x17544df80db0596 0x34e33782d90c92 0x10d423281390cc9 0x191c3eb80d3082a)))) (q (q (q (w 0x34e337844305b2 0x1434069826f0a2d 0x19b416a83f50cf2 0x2a4454140d38002) (w 0x34e16a80d301b7 0xf1c29f82771385 0x21d44dc8a510792 0x19a411a815f08de)) (q (w 0x28e20aac52302aa 0x2a5c2e04235886a 0xb640aa8a5a85b3 0x1a0c33682230cde) (w 0x55600082d501a6 0x108c21884a913b9 0x34c341815513ea 0x6000866905aa))) (q (q (w 0x12341ca80130679 0xf44327831f0922 0x13dc28085270a4a 0x34e21483f308de) (w 0xc3a0aac1471319 0xc7c1b08013002e 0xc2c1ea42d58642 0xe1c47d42d98612)) (q (w 0xc261ed87e30d82 0xc2e027832b0f11 0x246c29f84b701a5 0xcae0a48a4881a7) (w 0xc2a1b1c0cb14d1 0x7943c243958196 0xc2618487e307ae 0x256a1eac0cd13c5))))) (q (q (q (q (w 0x19241ea87550422 0x26fc2e985d50bfa 0x27c34e870f086a 0x84600086f9019a) (w 0x34a0a7c161029d 0x21b2069c4350562 0x21943d485d50c92 0xb6c22180cd0a8a)) (q (w 0xf4c06984918eaa 0x1244158832a81a7 0x34c13886c7086a 0x27c10880950d3a) (w 0x202a069c6f90002 0xb2c4df89830b9e 0x1ec418442118886 0x286c54142718f1e))) (q (q (w 0xfd434b86bb0613 0x1aac50d868c8657 0x29644cb44919522 0x2a0a2b3c4350562) (w 0x34c19582110922 0xcae0668001013e 0xc22248c13b0d1d 0x2282184c32b0d4e)) (q (w 0x173e17882ed058a 0x224c2c2839f11b9 0xc2c305846708ca 0x27409b80cd068e) (w 0x14bc3df83090d16 0x1bcc22186eb0dee 0xcac00080d307ea 0xc34111814e81a7)))) (q (q (q (w 0xc2619188b8829f 0x277c14085d71369 0xafc21c853f0e1e 0x27dc4c7843512c6) (w 0x34c3b7869d0a46 0x9ba195c001013e 0x159e42e85671436 0x27c06986cf0d3e)) (q (w 0x772361c0010656 0x12742e98a0f0b32 0xafc34687ad14f2 0xc2c2b589f7149a) (w 0x1a5c349812f088a 0x31c18686870d36 0x193c0088a4483bb 0x2174269826f046a))) (q (q (w 0x258c1fc846f12ca 0x10d429f82a50ce6 0x1b0c1fc81dd0a46 0x28404f83d307ea) (w 0x619580010132 0x26d20eec4310c59 0x10a43cf42a58bc2 0x34c37e830b8a46)) (q (w 0x29dc176432b8002 0x27d429f86e90502 0x111409785230d4e 0x27dc15f832b0de6) (w 0x134e06980010dfa 0x108c22d839311ed 0xf4c195898f09a6 0x34c00086fd0a46)))))) (q (q (q (q (q (w 0x77621181dc81a7 0xcae22683bb07ad 0xc342af85830149 0x159406b86c0814b) (w 0x1136069867e81af 0x15340bc8a3b1065 0x1e3c3d888110f0a 0x260416584430f22)) (q (w 0x19ba22dc2230596 0x159c332845b01b6 0xfd433c86690cda 0x36e0698683089a) (w 0x105429f81b103a1 0x19bc1468139108a 0x159c52682bf0cca 0x1114291866913ee))) (q (q (w 0x36c22683f50cf2 0x189a069c0d30cda 0x1ffc3db40db8b72 0x27c4bd87a50b12) (w 0x39431c89748363 0x27c31b80e483a3 0x113611180cd026e 0x161c3ff878f1479)) (q (w 0x174a22dc0e50b12 0xd7e06c886506be 0xb6c06c88510f59 0x364428864289a7) (w 0x10d44c845678446 0x189e06688608b07 0x1cea31bc79113c9 0x6ca321c66100b2)))) (q (q (q (w 0x1f940d9c2af05ba 0x22c35a464f8a16 0x27ec368408b8456 0x1a1e16d835e8ce7) (w 0x1e443c7803713bd 0xde2c485870ffe 0x1ad634189e90e7d 0x27c361ca5701d5)) (q (w 0x10d44ce4785851a 0x1e961e484748f27 0x47a3f2c4ab0f76 0x13e43f2411f8d9a) (w 0x21bc1a447e58a2e 0x281c29282d48693 0x1e8416a47e78f3e 0x25944ae84c70792))) (q (q (w 0x13bc48e47a18956 0x1ab2408c85504aa 0xde0668443006e 0x198a428c0590cc5) (w 0x204210cc1a30432 0x263a331c96709e6 0xa7c2a1445388a6 0x286438a81b68a87)) (q (w 0x12ac27f8527143e 0x215616f89928e2b 0x1f9a269c45109a5 0x1c56523879f0e2a) (w 0xca4331c0cd0cc5 0x135c42a486d8302 0x1f4e3e9886489af 0x21564ef85871029))))) (q (q (q (q (w 0xf72356c88d0d59 0x1eec3f889d909fe 0x1d3a1eec4ab0f3e 0xd84189486f8652) (w 0xb245358a0c86c3 0x223627983d890eb 0x2156165845110a9 0x1e443c783231359)) (q (w 0x3a40bc8587091e 0x1d1a247c0cd10fa 0x1254436474788a2 0x83e266820e90db) (w 0x138245cc5b31141 0x10742344285850a 0x7ec17744e18742 0xa1614282c703f7))) (q (q (w 0x3643d486511015 0x182c40d465185b6 0xc743ba47a98c6e 0x7ee16781fa863b) (w 0x13fc15782ab125d 0xabe255879f0fe2 0x1e723bac7d71035 0x110c328480b826e)) (q (w 0x1946228865091bb 0x34636080d101ad 0x276a06bc5b10841 0x14c38b45b180a6) (w 0x14e029889a8e2f 0xa4614881fd05e1 0x237e050809906f5 0xf6a47dc31b06a5)))) (q (q (q (w 0x1b2248dc0cb0662 0x12cc15d46c9877a 0x1ae444742bb8996 0x12ce2d185a70ac6) (w 0x1e722d1c12301d1 0x15a42dd45a7826a 0x10643e6479d8406 0x2744ed83570776)) (q (w 0x127c4c189448777 0x1fd224fc443019a 0x131c464488f858a 0x107c14c884a9193) (w 0x5ec4e8491d826e 0x25160a08466925f 0x28449786ed04a9 0x24224adc2230132))) (q (q (w 0x20fc29b49678536 0x1dce3b987128a6f 0x1132410c5131041 0xcdc4ea483f8532) (w 0x74072497b89a2 0x13d42ad401d81d2 0x140188035023a 0x161c045801d01d2)) (q (w 0x334222863710ea 0x23dc0238a048063 0x47614b8a6c806b 0x13d60ba88c11129) (w 0xe22adc90b0bad 0x107c422490b851a 0x1f4a422c127088a 0x1edc1ec47d38446))))))) (q (q (q (q (q (q (w 0x16242c387ff0f1e 0x18b21ecc09f14e2 0x290a316c45908ae 0xff436347b78436) (w 0x444a646698cd2 0x11da0acc15d02b2 0x205a4a6c15d02ae 0xcfa0aec15d02ae)) (q (w 0x1124230433f8716 0x11260c088828717 0x220e353892b0499 0x19f612987eb0cf9) (w 0xa0414782951105 0x1fae0ab801102b6 0x55c0ad825d1329 0x220e11189a682b7))) (q (q (w 0x106c20b84410fe9 0x107c49583d09303 0xff4069492b882a 0x2636328876e930b) (w 0x158a4cbc0c510c1 0x1e5c29c45638132 0x1ffc3cb8a0a933b 0x76c1608980934f)) (q (w 0xbc4176846908ce 0x26b60b686fc9303 0x1cfc1f4886d0e99 0x11a24dfc6e707f2) (w 0x161a4e8c3a10836 0x21743b049d58c6e 0x3a44ea871293b3 0x4bc06389d904be)))) (q (q (q (w 0x1d643a6805d137e 0xfe41fa83e90e7e 0x23224dfc6e70d06 0x21b439f4337866e) (w 0xff44d689be93b3 0x1e124d6c76f0dfa 0x6044484785826a 0x1dc414789a69123)) (q (w 0x10543c2869f086a 0x278e4f48760937f 0x1ab24f2c6b50ec1 0x25744f146ad8446) (w 0xac1e68177039a 0x1d341fa87590466 0x1a0c1fc873f07d2 0x25744f249eb8dce))) (q (q (w 0x7341fc83e90e9a 0x104404989c293eb 0x1ad43b086a9110e 0xc7c08687590466) (w 0x27d41e383c908e2 0x8cc0bb81c90396 0xfa43a683f50eb2 0x1c4c3c2869f13d6)) (q (w 0xfe439f805d02be 0x2792049c6e70d06 0xf0423a84ad14ca 0x43619083d1100e) (w 0x4344df85891029 0x1a0c39f805d0eb2 0xfa43a683f50126 0xfe40af871313d6))))) (q (q (q (q (w 0xe4403f40938dce 0x3aa086c145010e 0x17404f8137150e 0xb3412a43918d06) (w 0x88c06686ad12b6 0x1cbc3b485870f22 0x1744bf8289052e 0x269c30642cd8ee2)) (q (w 0x20c431c80e88823 0x1741668471819a 0x18e64438964859b 0x1a7c21a812f0599) (w 0x1d640af84150722 0x1cfc1f4874d07ea 0xb36373868307f2 0xf441e0863913c5))) (q (q (w 0xfe439f86830dce 0x139a31cc3e90e9a 0x59419188c9076e 0x51435a878b0ec2) (w 0x70c0e481cb021e 0x1d6431c802d08e6 0x1cfc02e83e90e9a 0xb6373868307f2)) (q (w 0x201c0e4c4ad08e9 0xe42016c02d063e 0xb434f4391883e 0x1b9c11987710722) (w 0xfe439f83f50eb2 0x24c4f583e90e9a 0x34c4f2402d859a 0xfe41f4874d005a)))) (q (q (q (w 0x8cc3b783f50eb2 0xa3c3ee402d8dce 0x60419488108127 0x1dbc1fe802c859b) (w 0xe461fe876e805b 0x18e6220839f1001 0x13c0c2882f01d1 0x18640ef8486830b)) (q (w 0x9642e8867d09de 0x3340c1893b058e 0x2640508a6684b3 0xca40c28a8104b2) (w 0x1d6439f80cd0446 0xb2424e83f507f2 0xfa43a680d30ec2 0x57c3978769025a))) (q (q (w 0x27ea243c6830466 0x121c389879309ee 0x121e1c8802d0ede 0x12402c81790431) (w 0x1d641bc878b10ae 0x2a443b0832907ea 0x1d3413483f90e7e 0x1d9210cc68307d2)) (q (w 0x1dc410c8713025a 0xb43b7815f090e 0x1dca243c3910d06 0x8f43ff85d90246) (w 0x27c0af82e7051a 0x13bc10c871289df 0xe44243869f0d06 0xb63b789ad005a)))))) (q (q (q (q (q (w 0x172a10cc05d1219 0xe462e48565009e 0x121e21984250019 0x23e0478091020d) (w 0x246087840d01f1 0x80a07cc6b90509 0x15ac2de80cb142e 0xbb40ed85b70356)) (q (w 0x17440f40cb85e2 0xc840174203826e 0x11bc0b2834c805f 0xc862218918850b) (w 0xf6a1a6c94f0f9d 0x3343c787fb116e 0x277c3058880881b 0x268415d88ba89df))) (q (q (w 0x280421a81dd0dae 0x1bec291850b0d4e 0x19b424f86e88577 0x172e0ca826104d2) (w 0x216a2e8c7e50df5 0x1e2423283a10776 0xdf402e81370406 0x10d40ee866d0d16)) (q (w 0xca41ee83fd082a 0x110c37b86eb092a 0x1bec36882bb0dfa 0x261437a41dd8f7e) (w 0x1bd20eec6fb03ba 0x17440ee89850b96 0x77615d86fd0df6 0x774101c3e90de1)))) (q (q (q (w 0xaee00380ba83bb 0x7741ddc3f50de5 0x172e40186f883bb 0x1aa2230c82b08c1) (w 0x1ef22e8c50b117a 0x1bc451a86f510da 0x9a4368826b0cda 0x18b22e5c6f90b96)) (q (w 0x1314352892706e6 0x8c2b545d98d4e 0x12142db88f5065a 0x13c411581bb115e) (w 0x179c12a82190336 0xb5c3c886170b5a 0x21f42c3858d05a6 0x1bbc02e88d1092a))) (q (q (w 0x1bac062818107de 0x176437a82e70dee 0x172c1f686f3025e 0x1be428586730df2) (w 0xcb63658a408047 0x1be401183f10cd9 0x50c19640238b96 0x143c46e86f0865b)) (q (w 0x9a401186fd0a2e 0x1dac3c043ed8df2 0x1216264896487df 0xfbc15f83010e3e) (w 0x4dc32a868b043e 0x161c46888610242 0x33443686f5068e 0xff4378866d0886))))) (q (q (q (q (w 0x8c37e86a707d2 0xfb436886f903ba 0x3341f740238f7e 0x11c0c843ed8886) (w 0xeea023c48b091a 0x250a011c6f90046 0xa7c48b4191875a 0x145419b43bb841a)) (q (w 0xb54256895c866f 0x15402785648b97 0x23dc01a833c8bb3 0x18b620a87a88c33) (w 0x1fd232ac4af12b9 0x87c2cb46738ef2 0x132c22c88208b2f 0x1a2e28988c68cfb))) (q (q (w 0x1a9e1e180ab13a5 0x1ad6031833511f5 0x21a35cc43f0fe9 0x26a2043c14b043e) (w 0x3c15d46cb8896 0xaee09e868e801f 0x7ce29181f30aad 0x1724240c39f0901)) (q (w 0x1a3e05e80c30aca 0xf7e1ef83e10ab9 0xf86372826d0d01 0x7aa2aec0a10ac5) (w 0x1a520e2c275038a 0x279a0f5c677013e 0xe4c49242758272 0x30c161433d867a)))) (q (q (q (w 0xb5423a42c3817a 0x158e18d86548727 0x14e40ed83670fe9 0x25bc47182f105da) (w 0xd8e1b1856486cf 0x1194233841711cd 0x27443fa46559126 0x94c0f082548da3)) (q (w 0xbac0df853283c3 0x79449942eb8526 0x11f414245338f02 0x10be2178154850b) (w 0xba27ac0b909e9 0x126406d402f816a 0x18e6192863881b7 0x1b0210cc4950431))) (q (q (w 0x7fc43846c185b2 0x30604c80c083ff 0x47a068c2d901a1 0xd94301411f819a) (w 0xd9614a884485b3 0xb32277c44509dd 0x3240c242cd892a 0xd9e24d8366830b)) (q (w 0x1232229c52908a5 0x144427f819d03d2 0x7a60d688c2833b 0x123628e84070a69) (w 0x126e45187e911fd 0x232229ac2990f69 0x11bc0e480130676 0x26c4fe433b8a1a)))))))) (q (q (q (q (q (q (q (w 0x217204dc1350596 0x156c244460384be 0x156e02e88548913 0xb32254c4a90c31) (w 0x21b439e46ef81b2 0x13142e846f58ebe 0x1bde1fe876c8ba3 0x22d237dc0c7044d)) (q (w 0x1743bf472f84ba 0x3942d880ea8ecb 0x1dae22187768b63 0x8a614382291259) (w 0x1e443c7889704a5 0xa1e21c870c84a7 0x184237ec76b0df9 0x184609c8295083e))) (q (q (w 0x13c427985c50e49 0x17d440d45c5859a 0x13ac41445f5888a 0x111440d87cd0c1a) (w 0x1dde16587208ee7 0x77437888250df9 0x1ba41fa86f30cda 0xff423783e90046)) (q (w 0xc620f80308de3 0x1bac06386fd8bea 0xfd4379813f03ba 0x1abc33680230dd2) (w 0x8e10186f107fa 0x1be401183430f7d 0x77620f89768047 0x1da101c39f08cd)))) (q (q (q (w 0xfc0c9407783a6 0x74e1cb880c8327 0xc0a1cbc52d04fd 0x8a17fc2ff12ce) (w 0x11542bb466d8e5e 0x17b62f680228aef 0x1abe15584290fe1 0x23e2374c2ab0045)) (q (w 0x11bc4ab46eb815a 0x22fc4cd824e8de3 0x1ff41e58a488de7 0x35405242ab8556) (w 0x21244968021019e 0x8616482230126 0x260c22187ab1259 0x3341084093827e))) (q (q (w 0x33e22c872c814b 0x26ba06ac6910045 0x105420f8693016e 0x146c3c1883901de) (w 0x1cd41bc873d025e 0xafc1fa83e90556 0xbfc06288b50e7e 0x3be1fc867504be)) (q (w 0x3be07783f90d65 0x8a108c47f1045 0x265a077c3fd01de 0x161c31342ab8af6) (w 0xbfe22180cd0d9a 0xfe436c89cb0e6d 0xfb61f6873288ff 0xfa4399457b87d2))))) (q (q (q (q (w 0x1be626d8a608d23 0x1be418082bf0af5 0x259423784c90e3e 0x146c31d869308fe) (w 0x3bc11186b30466 0x1314142447f87f2 0x26f42948a548af7 0xdcc25782dd06ba)) (q (w 0x1acc45884df09ca 0x202c348463b8a16 0x27c29a85c70b1e 0x88c359871f0d26) (w 0x87c155865c8e5b 0xaae36c82230602 0xec4087842514a9 0x16c349809500de))) (q (q (w 0x163c43e853501ca 0x4bc06284e70ffe 0x22cc25785cd0ba6 0xaac15f82f505ba) (w 0x18ec26684cb0e5a 0x200c2bd87370302 0x1cfc36c82230d66 0x3bc1fc83fd08fe)) (q (w 0xafc28783ec8557 0x200c18185170e7e 0xfe415582690436 0x1ccc22686928557) (w 0xc1428782810562 0xac6134821b0a2e 0x137c273838f14a9 0xeec25584230862)))) (q (q (q (w 0xac4157c6b3055e 0x3bc1fc82ab0e7a 0xaae1f486da81df 0xfe453f80ef0f85) (w 0x171c2c7898a81df 0x1e7c25587a48563 0x88c15885350e7a 0x48428b84f709f2)) (q (w 0x13dc3c942b184d2 0xb6c1f742f58a2e 0x1ccc1bc873f019a 0xbd439e83e91006) (w 0xac434981490e6a 0x24544d542b184d2 0x27c435853485eb 0x5240a6869300b6))) (q (q (w 0x14d202dc2230242 0x536111809f147e 0x189c34843ed818a 0x15ec224873688ff) (w 0x161c3c889ab0e7e 0x1a4c0a2865d08fe 0x1cd4111812107da 0x3bc15886d900b6)) (q (w 0xac4157405b87fa 0xfe402d873d01de 0x20e202dc3fd0f8a 0x3be221894709d6) (w 0x29ea08fc181023d 0x8c12f83f90ca2 0x27e439942af80b6 0x8c15783f904be)))))) (q (q (q (q (q (w 0x1754398405b80b6 0x40e081827e855f 0x2461568091020d 0x1392083c43f06ad) (w 0x283c2e74047808e 0x1044232427f83f6 0xfb627686208563 0xf6a132c2650c41)) (q (w 0x99411c4411909e 0x99614784f309d6 0x121f6c3ed0471 0x7407284eb04ea) (w 0x1b2430a8591128e 0x4fc232860b0f1e 0x176431c85c884eb 0x2072224c09901c2))) (q (q (w 0x234223fc44b0fb6 0x112c3b244ed825e 0x173e1ce88008a1f 0x93231dc8050045) (w 0x2a2232ec22f015a 0x214444c46b3805a 0x4fc14781f9043a 0x6ec065472d819a)) (q (w 0x8dc00e82f10132 0x1ffc2c785d712ea 0xc342e685d30f22 0x334147892d0582) (w 0x2602397c13f0446 0x177c30a87f50742 0x11c42c785910376 0x68402480e91132)))) (q (q (q (w 0x1cb4397825502f2 0x25b449682c70582 0x34c1118771051e 0x33431c88050046) (w 0x1b9c1fe8683027e 0xb43b4830d0a1a 0x1d641f4874d0e26 0x952396c6b30e7e)) (q (w 0x11c444c8791032e 0x1dc4074828f0b0e 0x34c02e813f019a 0xff401182230d06) (w 0x1d641f4874d0e26 0x65e39686b30e7e 0x25ca396c4c705a9 0x1bc40db822d0a5a))) (q (q (w 0x143435484c90e5a 0x65c23783c70d9e 0x161c468419787ea 0x10e4180840d0242) (w 0x1424209827904ee 0x12140db852d04fa 0x221c37c80cd0a1a 0xa1423b831f095e)) (q (w 0x1a0c1e386e708de 0x14342fd83fd1522 0x1acc39f802d0d9e 0xfa43a64197832e) (w 0xb44dc83c9032e 0x9e621c86a4832f 0x163c3cb85df11c1 0x8a2142c2930b12))))) (q (q (q (q (w 0xd9401042298582 0xafc011828f0266 0x1a842e888050fc2 0x1182149c1950a1a) (w 0x1bca1b2c4170a3a 0xe40cb43c782da 0x98c011828f0526 0xa4e48881950fc2)) (q (w 0xa4c1f080d31221 0x82149c263032a 0xa4a1f0c28f0266 0xfd433c429384da) (w 0x21741368293081b 0xa4e164892c84db 0x69c431441381b2 0x13444c941a78bd6))) (q (q (w 0x10361fe840c88c3 0x69a242c22313e1 0x1524203836d0712 0x210446b8621056a) (w 0x146c242863f0c92 0x65a0d3c28f061a 0x4a441c42b58ca2 0x22aa1b6c44b05b6)) (q (w 0xad21c4c2151282 0x101e1e983430952 0xff420383e90ced 0x101e1fe866f00b6) (w 0xad623788250569 0x65a242c3fd0cee 0xafc16584d18ba2 0x12122a4c4070a5b)))) (q (q (q (w 0x172c4ee43f187e2 0x13240db822d078a 0x259419b802312ae 0xfc433581a708de) (w 0x9b4334850d08fa 0x152424284070a5e 0x69c2bd8196834f 0x9bc237853c834f)) (q (w 0x69c340885d05ce 0x13521f8c26d080e 0x19a41f885250a4e 0x2174137861b12ca) (w 0x1a0420382e704da 0xdd21f8c46f034e 0x12d441a895d0482 0x9b442e826f07e2))) (q (q (w 0x69c340840705ce 0x8fc2a041a788de 0x149421183c112e6 0x906099847e847f) (w 0x1a520d3c3fd034d 0xa5404d426d886a 0xd8600683608137 0x184c2b680cd1279)) (q (w 0xc8c18885f30c56 0x3be16580ee8623 0x2344381876b0e79 0xdd606683470b0e) (w 0xcee26382d50675 0x146c34a809b0e09 0xfc612985868137 0x3ba118c2310b0d))))))) (q (q (q (q (q (q (w 0x25c2077c0cd027e 0x17543fc8257115a 0xb2c4fe86490c8a 0x192212bc1a7019a) (w 0xb2c4fe8257055e 0x95e28d81a7019a 0x21ec24583ab1115 0x2174286846f008e)) (q (w 0x1b7429681ff0cbe 0x1c1c1f48741019a 0x95a023c3f5034e 0x28d40cb80470972) (w 0xfd41f487410e0e 0x28dc13b89cc808f 0x1bc41e38a1302da 0x11c13181ff88de))) (q (q (w 0xfd435d80230a1a 0x12ac0a983dc808f 0x11c3ab885d04c6 0x180c01140478046) (w 0x8c301804682a7 0x1b943b584d0808f 0x11c2c388d10da6 0x95e0d380cd02a6)) (q (w 0x9de2e88347032d 0x11c0d386bd04ae 0x69c023812f0046 0x98c0ac81fe84af) (w 0x8c1a183d30a1a 0x9f41cb415984ae 0xacc0db83c1045a 0x25942b784c90676)))) (q (q (q (w 0xfa435b846f0de2 0x5641a180230a1a 0x7fe286863a82b3 0x4c1b0415982b2) (w 0x54c51a82e284af 0x110c0cb415982b2 0x69c24789df098a 0xafc13b427d808e)) (q (w 0x23442c3805d04fa 0x11c0a9815910f2 0x9f213bc1a7019a 0x1e4400185d90a5a) (w 0x11c43c830d08fa 0x5640a986d3034e 0x25c2ec40038b4a 0xc2c385a701d2))) (q (q (w 0x11c43c830d0b92 0x54c36981a7019a 0xe0ac86890dc2 0x9f621d841912d5) (w 0x12cc0f082790f55 0x169c0748097009e 0x65c2ea85910f1e 0x138407786150c16)) (q (w 0x18e413e8003083a 0x33413b86d30d12 0x56443c830d08fa 0xe02381a702a6) (w 0x1e840cb809b0e95 0xc4b284b90952 0x5640a98343034e 0x65a001c1ff07d2))))) (q (q (q (q (w 0x1e841ba809b8952 0xfe41f486d90e66 0x7fc0d38047027e 0xe001805b0f82) (w 0x1cf2023c3f90d21 0x163c07340ef87f2 0x16c38141538ba6 0x171c2c789ba82b3)) (q (w 0x2642ec41978a6a 0xb2444141e181d2 0x9de09f80c503ff 0x1d2c00182f50135) (w 0x69c1fa87410f42 0x3a2001c3e907f2 0x444046409b8bb2 0x58c0a786c1077a))) (q (q (w 0xc342da895b0d5a 0x9540bd88650f1e 0x23611180cd0f22 0x44604f82990fa5) (w 0x236111811d0119 0x8a001c2b50005 0x1e4449c411d84c6 0xaa4011414f8b82)) (q (w 0x5ee1e982aa82c7 0x7dc1ae807b10a5 0xab438f88c7099a 0x95415f81790b2e) (w 0x334285822310ca 0x97c1c4407b843e 0x194c0a2807b0046 0x17fc2ea85910576)))) (q (q (q (w 0x1b7c19486a30f1a 0x1b6c066805b0006 0x268c011407b8dba 0x1ec34481370d0a) (w 0xc36f83290dba 0xfd436d80cd00b6 0x1ec3f0851680f7 0x1ee0bd850b05ce)) (q (w 0xaaa0bdc25f0045 0x1ee03d86e70ca2 0x20da0a6c1230299 0x4dc1a641a78baa) (w 0x1bfa0fbc443019a 0x8a12fc145043e 0x28407342639256 0x10419f427980aa))) (q (q (w 0x74c037889d00fe 0x1fe25c88188083 0x1b8a0e9c48d06cd 0x2dc011427d87ea) (w 0x12ac16a895c816f 0x13344db85548553 0xabe2ec889a8557 0x19ca15ac4410405)) (q (w 0xbc4279822503b6 0x8e454c8417138a 0x1ffc2b8878f0bbe 0xa3c2c485870b1e) (w 0x2bc01141db827e 0x76c20d8570815f 0x8bc01142258b12 0x116c2248788845f)))))) (q (q (q (q (q (w 0x4fc0ed80ea85c7 0x147420b884a83b7 0x104419882748677 0x33401884450266) (w 0x1b7c36a83fd0cd6 0x1ec36981330006 0xcbc171817e8063 0x1b7c37086d50836)) (q (w 0x28404c833b0006 0x1ec369828f08b6 0x5fc4a487f282ff 0x11141478133018e) (w 0x10040bfc07b0da6 0xca43b942758062 0xc36f82750db2 0x1b4c018828f0266))) (q (q (w 0x107c010427580f6 0xc4147817f04ea 0x1b6c03d86d30266 0x8a018c6e507d2) (w 0x5a4011417f84ba 0x91e123802282d3 0x8a125c24b0045 0xa6c01142498492)) (q (w 0x9d6153802284bb 0x8a059c0b30045 0x93c011424d849a 0x2ee11980ba849f) (w 0x8a054c0a90045 0x90c01140ad815a 0x2e605c80228487 0x8a12dc25b0045)))) (q (q (q (w 0xa84011422d845a 0x5b60b680228537 0x8a0b8c1710045 0x8cc137417582ea) (w 0x5de119817684df 0x8a122c2450045 0xacc01142a1856e 0xa8e1518022854f)) (q (w 0x8a159c8ab0045 0x1e8c01142b79182 0xcbe4d8802285c7 0x261a198c9950045) (w 0x1af4011433f8466 0xd363ef8022868f 0x8a103c2070045 0x2844011435d8fda))) (q (q (w 0xd9e514802286c3 0x8a000c2330001 0x56c011437589ea 0x34e11980d282b7) (w 0x293a1c4ca030045 0x17ec01143978466 0xef64ab80228757 0x8a007c233001d)) (q (w 0x197401142338de6 0xc7618e8022878f 0x8a200c6eb0045 0x1bc401144078d5e) (w 0x8e11f80228893 0x8f211fc0d903fd 0x22143a0416182c2 0x174c2c7805d07ea))))) (q (q (q (q (w 0x3140c0822304aa 0x16c0bd80030e86 0x95223fc2690db6 0x48c3ca415382a6) (w 0x1a540f580c505b6 0x1d02091c7ef01be 0xfd43a5848585ea 0x1fbc27b81230f26)) (q (w 0x14ac11685088247 0x8b414d824c8917 0x123e15b8478891b 0x18ca254c5131205) (w 0xfb2259c40b06e2 0x19b21f6c7ff0f2e 0x115c2a944b58296 0x92a268c5130a52))) (q (q (w 0x6bc04844d589fa 0x6be18c81c88123 0x726111828d1259 0xa3c146826d0e95) (w 0x11fc135867684db 0xc661fe874884d7 0x200a279c0df1221 0x137a135c74904d6)) (q (w 0x223a0e2c889038a 0x4e439081fb0522 0x9ae13587048523 0x15c2136c26d0e09) (w 0xe4a27ac299083e 0x142621b89d70956 0xcfc18983a70d69 0xc6c0ae83c304ae)))) (q (q (q (w 0x143622189288627 0x142621a84230a11 0x14761e183c104ad 0x642293c0cd03a1) (w 0x10e4463452d8436 0x12bc0b8847a8a6b 0x63e0c78a208a7b 0x264426e83990a11)) (q (w 0xc6c25589370fee 0x1054403450987e6 0x4bc07284ef012a 0xc4e1e0831289df) (w 0x146c3e7807f0f35 0x18dc2c384ee80ff 0xfba277c2bf019a 0x1c3c16e876f06f2))) (q (q (w 0x1d540ae82bf09de 0x33418d853d07e6 0x1f0c1f383f90e92 0x18c10344ef8686) (w 0x1dbc29a87fa840f 0xbfe31382ff0b0e 0x204042814500ed 0x87c03083530086)) (q (w 0x1b8c0c082ff0cc2 0xd0c3e1815d040e 0xf9c3a483f30eaa 0xc6c23d89530a7a) (w 0xfe40038a890eba 0x162420f899c8087 0x2dc140897d0d3a 0x12942478233012a)))))))))) (q (q (q (q (q (w 0xc8c37e406188f6 0x184139806306a6 0x33402187c1027e 0x1c9c1a187c307f6) (w 0xfe43a483f30eaa 0x18f2021c31b07ce 0x18614085390eea 0x14141318729078e)) (q (w 0x2e4030824c80c7 0x1d241a187c100c6 0x11ec252850707ce 0xfe43aa804304c6) (w 0x205c282831b07e6 0x1dbc25c81f680c3 0xbcc20588cd09ca 0x92c106869d086e))) (q (q (w 0x2b42f68163100e 0x18e2838755078e 0xbfc0fa80250cc1 0xbe417b818109ca) (w 0x96c12686e30bda 0x18c39483750172 0x574021826300c2 0xfcc3aa83430f86)) (q (w 0xc6c4a9852f0a7a 0x1d24544875d1462 0x141428383f907ce 0x121c03a4025902e) (w 0xc843b74043863a 0xa0440384b30aa6 0x98c39483c7015a 0x1b8a030c50509fe)))) (q (q (q (w 0x185410385910c4e 0x110c3b584670e1e 0x18427785550ede 0xf9c3a4895302ba) (w 0x11ec26c839d09fe 0xd0c3e18661027a 0x10c1f983f90eaa 0x941d983a706a2)) (q (w 0xc6c29e88170a0a 0x10e2228748804b 0xfe41f9875507ce 0x18e2c88a7480c3) (w 0x119420886150646 0x33409b841f00eb 0xcd403140778e92 0xf5c39482570bfe))) (q (q (w 0x25541dc83c3035e 0x1d420a89d3100e 0x1dc34e80b7019a 0x9418d806102ea) (w 0xfcc3aa83e70e92 0x4bc1fc83430f86 0xfe41f987550f86 0x4f442f40618686)) (q (w 0x198443085910c2a 0x5b437180610766 0xf9c3a480cd004a 0x1f0c1f983f90eaa) (w 0x2dc34e40258686 0x9420a841f13a6 0x1841d683a70a3a 0x961f983f90eaa))))) (q (q (q (q (w 0x1864e982450a81 0xe9c45d8a5d0545 0x13fc28280611516 0x1db425589ff08ea) (w 0xfe418d815d004a 0x15e446788ba804b 0x1dbc22184650c2a 0x13fc2848137013e)) (q (w 0x11d40af83a70d3a 0x12ac4ff8a8b086a 0x1d541a187c30636 0xf9c1fc874907e6) (w 0x18f2030c415004a 0x18e2528a09138e 0x231c2aa840b145d 0x4bc3cd407785ba))) (q (q (w 0x1dc3b7851b0886 0x129425780630e1e 0x28c440b847b09fe 0x1f0c18d815d12a6) (w 0x1d241f987550686 0x1843b6841507ce 0x287203bc02507f2 0x5dc3c7891b0182)) (q (w 0x182c0f280db0b6e 0x1f3c14482970436 0xc8403f84651072 0x57c3b18727025e) (w 0xdf448984430a36 0x20c33040818c66 0x1fc1cd8121027a 0x2040e180a30396)))) (w 0x109421989130c66 0x146c221891d0d3a 0x3fc4150ede 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335092916379678318617),(1,2040039),(2,19949194611137382822494212),(6,119860593524869),(7,702645114753835061),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1261025489527685125),(16,37781330209931860799356952),(17,76473634951686080750198836),(18,1646644),(22,17047003262),(23,738676660283441285),(24,1135044006570106920),(26,17114652807),(27,2576128492271751832375075084115988),(28,572010483352567861),(32,569512871704852527901645709457),(33,136353803935839),(35,16710811720),(41,10330415394599735599109),(45,16711688264),(48,16980353225),(49,586821361132215936762383867929),(50,1139547607807819828),(58,34564005140039962000651184336758054934),(59,14832705700),(61,136902151045160),(63,345768095342453043910419290685864581439513),(64,185595547136486991838333986807620821242920142018879513),(67,7674714813513627435144),(69,423374100778622995),(70,68627642574071256218776735125933989913),(71,6936696433976968110220),(72,58337054090517623159799948),(73,314466089639638481471992438806),(77,983009018693486852242999001106),(82,4685909891719199367193),(83,886471457437845056170932953120),(84,84122639949876),(86,10000425012),(87,86321931657268),(89,10268876852),(91,10537312308),(93,5756068780064155664437),(96,3209972179399069605907),(101,239478005721006349672821270983615739864671376789094404),(103,1148554259388358860),(104,14648255077280830267396),(105,1139537709519003701),(106,77078282130749906077515828),(107,307041169708493860410606764060),(109,4095636594410358423596),(110,14362534021),(119,138555176222792),(122,47525620721578902731620965680362438670),(124,53171269930242353736233300007479058438),(126,6247145584145743035067464222392326),(129,619027450555939875047811031189),(131,123314344747337198137344066),(134,62569032400989367489888392),(136,4612077865683386605593),(141,1148557009912447198),(142,136901614182452),(143,31133308234798268361678868),(145,75264745926459507545120793),(166,562979092425809942),(167,169878908977177),(168,1400648624526098452),(169,1844845557902167146504),(170,1013431976714281105),(172,136902620020800),(173,106113812078644),(174,1646755),(176,11363464594522804396052),(177,106115556941876),(178,136905774579814),(179,732948758678933967724783665156),(180,95119098552372),(182,11342749748),(184,11611185204),(186,11074052148),(187,774711505958502453),(189,136902151184436),(191,106115288473652),(194,3800358069446904061959),(195,136904230830152),(199,1108012517094187143),(200,13758963888),(201,126455515504777),(203,37780887443026550422970388),(204,10920940888539839766533),(206,77078282337941328869294242),(211,238048428597286),(213,1769972931565568044),(215,15168282825),(216,3468379734762661847065),(217,9408979023550479835298),(218,20771337592410081520240230993746149422),(219,102266259734690),(222,507587455961990950708201242668),(224,15385147558008279416877),(226,77078356160950272976724130),(227,391848905736101913),(228,2398355981898344538134),(232,2213847997219260776468),(233,517282369375194297971451155817807286337568),(237,1393940871747516479141375800033539079272562696),(238,12987070831176628543513),(240,8052809881137044388154088483897365),(244,1135012671898640540),(245,7895909108658213396501),(246,9408965512751396298927),(248,15839125671),(249,9408979023552426246306),(253,11806488200064071442464),(255,562985691106246678),(257,12986944728737727979552),(261,16644644960),(263,140201692618897),(264,846789374361613980964590247961),(266,77076142290422957662797969),(268,10920936402532599889945),(274,3133424859191373293143475735843297000618663956),(275,28412966809682178847457300),(276,562985691508899862),(278,12550823988),(279,12013690932),(280,1265581320588238870),(281,103366442385460),(282,1139548156356477085),(287,562997786539630624),(288,572010484359241776),(289,103916265185332),(291,846777896962129972),(292,846777896961998900),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(296,170428463538214),(297,1860034479557951510),(300,255044967753962747923567861785),(301,106115288604724),(302,106115557187636),(303,7674768878700193783944),(304,101715093651496),(306,4612172452821238980628),(309,140202094542912),(310,8154424756458767228981),(311,864792844556238901),(312,8376949633909195151592244694401028),(314,106115557072948),(315,563003284097769497),(316,10330505473188882989061),(317,4021867631414518071340),(318,15100870696),(319,1000352270494106844472881258528),(322,10367633169960086642720),(323,8227639708527095914504),(328,3568292112821534100119627774984186879459794973),(329,292766964483620886),(333,103916399468596),(335,1139516821281816738),(336,139100905775156),(337,1139514621251829812),(338,238048629981209),(339,851275997957562420),(340,139103724847310),(341,9408965512754483560623),(343,8052809881137044388154088483864581),(344,309514329740872973494287368224),(345,58337681387905269925814324),(346,12986944724889437282336),(347,1022418281489924148),(348,1139514621251829917),(349,10330613570575056158737),(353,262463238002884740209696759812),(358,3800421132487279058966),(362,14631420101),(364,307041169708493862060008423452),(366,1148524020670759074),(368,15089914069593136472110),(369,9187347846801478811700),(370,1035950524204638342),(373,114859759342613973703311405),(378,572025878662783001),(387,80273342496835),(388,1540347084392816662),(389,17114833121),(390,67),(391,887298196832829572),(392,4685791280266009736590368900677657),(393,950371685051170869),(394,124804368744580),(395,812155164439587352626661474312),(396,14362550358),(400,38388006895682650913603616),(405,1540300897656692758),(406,77076142272404161106780313),(407,68010194789996373361197108),(408,828760198978150452),(409,1108012517094449353),(411,15503909071),(413,4612122919274396745760),(414,631424986976031819071848169606),(415,950367284790067253),(416,77078245480481431196590214),(419,16979828788),(420,257515709381291294091886379016),(421,257520848090832965900827885576),(422,896305396288897076),(423,2535563670948496279326200072478766),(427,15053020595190753755202),(430,1112492474402766900),(431,391847255998701593),(432,101166009712692),(433,8052809885368284702762095066890244),(434,4612122919274396909628),(435,55617007907890002828402740),(438,572024229395660829),(439,15168315597),(441,15973589168),(442,12349120564),(444,139652338819167),(445,1842008532686258180),(447,1765480330611507246),(449,262470492037476332790507159556),(450,140203236393136),(452,7121289979352054923316),(453,1585320401323032655),(456,381133865048005235161358487813151174836228),(457,129757540466894),(458,3468379739159299039239),(459,851272699623800885),(465,12987070831176427241489),(469,136905708019764),(477,139101174374562),(478,15168020532),(482,9076816018191838306482),(490,115465033918153988346748953),(492,255041944922882352690147565590),(494,139104932823208),(495,9408965508355027689662),(496,4612122903328927744024),(502,126035128867268016761905172),(503,4686035996358532907030),(504,1265559328745046038),(512,1134989028707237940),(515,139103321989172),(518,16710893592),(521,391848905736077344),(534,1013431975707672733),(535,1139534415682314385),(548,15503564852),(550,3579060196456140087321),(551,188022595969049),(553,140203236532443),(557,232759023736076107084845989908),(560,1148544913673674942),(568,26296350424617603303677960),(575,9187442425142901915673),(576,1585320400450560032),(578,67707741676908659396223001),(580,38387896201692564689485856),(581,9408947487359112798260),(582,842263300809064500),(584,10330505479785952755729),(585,9150490364358582894632),(589,4686035992508765798425),(590,26296534932603932594405401),(591,4685936918815998222361),(592,140204511649982),(593,97020982960991158001016894),(596,1148539965200187542),(601,1117015317967151310),(602,9408708761390664523828),(608,1648378493358686254),(609,12618144960200697258009),(616,140203706245335),(617,69824827408437),(618,1112490274037334068),(619,1148541613930717359),(624,12986944719391476154397),(628,13208422760010325221414),(630,10330613570576129925142),(633,1253462),(634,15385147560757058314260),(646,314466089639706018971379728392),(647,314466089824141939459355779092),(654,14161658060),(655,1711436584052031547),(659,3210003713942310035476),(662,112713432309929),(665,1720444885033271343),(667,114856734306271119425634364),(673,1139531664957227170),(675,14093884496543895789647),(684,140203706269886),(685,4685864848026344169497),(686,14499438108649850052614),(687,1751936540138848260),(688,572025878662660121),(689,15503794349),(690,1787965337157812228),(691,423386198426787893),(692,1751958533056086060),(693,1823994134176776196),(694,15503483006),(697,188574768013409),(698,3800452665382795550742),(699,1148541614803247264),(700,3547445),(703,3481873),(704,68009198625294443101831325),(705,17114833053),(706,12987079838376621506589),(709,3449113),(711,3514649),(712,3547417),(714,3547421),(715,869299194304897169),(716,3514655),(717,3547423),(719,1008928926910300366),(720,16980246704),(721,1261023840260243464),(725,314468205850118609733897420808),(726,3481897),(728,1012719580152844817852717539348),(729,14942340130748496445506),(730,1783483730447679532),(732,1842030525603495980),(737,170428664692761),(738,31435871731112847163596822),(740,14610298737421724516418),(741,127008224428237),(743,63169953166600872457928726),(746,3547447),(748,14647043593583743614985),(752,3547457),(753,3318109),(754,1116978477883990077),(755,3481929),(756,80273342496875),(757,274854729019115366590001463342),(758,869298643609600052),(759,1139532215585407016),(760,900800198816596040),(761,864771401797632064),(762,3579082729298825060374),(764,15200680120022714261529),(766,3514711),(768,10939777126),(770,1134987379439861884),(772,1143994578694602878),(775,257520848017045989606123896840),(776,4612122911576070422557),(777,963850593599782998),(779,3383655),(780,1148544912935469256),(783,19647332235236435579535368),(786,1035908187637710950),(788,684627416702812184),(789,1008886589873487968),(790,121502545141825),(791,154487222706229),(792,657604719426961424),(793,136354073264332),(795,227055661408321),(796,3579060206902842753046),(797,136905707823156),(800,1860056471401144358),(801,1117002668414541833),(806,85771571437601),(807,9408979025199747293346),(808,1040471),(810,479138343962291102634094280808997119688736),(812,140201625723056),(813,15973753037),(817,3837386685926659637273),(819,119687567288493311217205314),(820,1335320),(824,15839387824),(830,140204712845519),(835,572004984988868633),(837,9408839394919600980130),(839,479135186863242090425314916847728757760004),(851,120959769223315),(856,4612235510912603635741),(860,2150175607069564678944540112306220),(863,1819512527936544812),(865,18135842811238431282331656),(866,170978420686877),(868,1540282755445891091),(869,1585336894333091865),(870,1860038328989302806),(872,3925101313739088702876491449669232917922283552),(875,1148557009710866622),(884,139101174472756),(886,1787965337627713540),(887,463918595274326057),(890,76170813038783645434060825),(891,16912687228),(893,3468379737510031597588),(896,1720444883154198590),(902,3468379737510031597576),(906,16980345001),(907,10330361346456203501573),(909,1585320401323122720),(910,7563957791726800871560),(911,869298643609600157),(912,11806353092076257116189),(913,170428463259667),(914,13208337187768711561257),(916,136349240836228),(917,38387195238940657974779945),(931,4685864846377076596744),(937,1035941177416278183),(939,138555176222816),(946,240188780772654411993527296020),(949,4686035998007800373273),(955,11806488217657465602077),(956,12618036870511105556559),(957,76473782579684604398510133),(958,2892057),(960,1720444885033271358),(963,136900472733736),(964,28412966809682178847457288),(965,436896997308571656),(966,1540284404713701401),(967,3383639),(968,3383607),(969,139104999710877),(970,2287634973514098982932),(971,3416445),(972,37782916796576829731733536),(974,32038674262801896899411984),(975,16980590812),(979,4685909895569302102041),(982,170430141284405),(983,8117414157133615865989),(984,3383679),(985,4686035995259021279292),(987,106115221495971),(988,101715093749800),(989,139104932823224),(992,12885491776),(993,589848),(995,10201137176),(996,140204712886460),(997,37783433354935644885319712),(1000,1724931989905735712),(1002,16980394180),(1003,3514721),(1004,1589806406750928928),(1008,101709120864280),(1009,115465033918161135642271766),(1010,16980582584),(1011,16980345038),(1013,89618586804285),(1016,16980345020),(1018,262470492037476332793191841836),(1023,3416373),(1024,29319919505397767626555414),(1025,17114800312),(1027,124809335308436),(1028,140204712927420),(1031,14020097521897922011165),(1032,31435871731111196553953302),(1033,1855518784765788192),(1034,1261055728781828104),(1035,15168250020),(1043,95668719894569),(1046,37783433305410893599178784),(1047,154484739457046),(1048,169328817643556),(1049,12618144956902162448454),(1053,572024229395562561),(1054,31132238211055851418157078),(1055,4612122915423555657753),(1057,572025878662758438),(1059,869291495843684413),(1062,15973613741),(1067,3468379737511440990233),(1068,130855776870576),(1073,32947139699609123953328172),(1074,1396163717401845785),(1075,9371594577066536345673),(1076,16980394148),(1078,463918595274252313),(1079,8486511133005321936967),(1081,29319845686869884097691656),(1082,423386198090915860),(1083,257506036793998641153001570312),(1085,1108016365720846471),(1086,2287567419519688425480),(1087,12987070831177568067609),(1094,12618036865012607639574),(1096,1396172512890789910),(1097,1585320401457225760),(1098,15167946885),(1103,12986944728738600427593),(1104,14905446628855839596585),(1106,292754868647698440),(1107,1337586683192967176),(1108,1261030437799796743),(1113,1396172513494868009),(1116,2150158270771006118245676664365097),(1122,38387453479834795660148768),(1123,9408947485158948569250),(1125,1720444885033402430),(1126,9408947485158747242658),(1128,10330505466592283009046),(1129,170428463489049),(1130,14130629332913497522198),(1132,869298093987192865),(1133,1720444884831576111),(1135,15089733919008555704326),(1138,421967749342159459622477478531062644752388),(1140,140203236507838),(1141,120960709066900),(1142,115465402853036562720612384),(1143,11806488233050628382752),(1144,108312969494662),(1145,1441220604597854240),(1147,17114652870),(1150,1589788262325731336),(1152,1540282755446259737),(1154,19647332235236435579551764),(1155,76473265944715673285705885),(1156,106115355779234),(1157,572010483352510493),(1159,571978045544669192),(1160,704536),(1161,136354073288905),(1166,37783433305411991298613273),(1167,122408425186410819356295234),(1168,154485544763414),(1169,119688342092277903713206338),(1171,1148544911525945506),(1172,29319919473846178935898120),(1174,2398355985747843219478),(1175,262463237744544753136515039236),(1176,1000352269719158943043914375200),(1178,66498484090639526938181777),(1179,17114833101),(1180,170428664791065),(1183,12986944728737324933137),(1186,12986944728737795022865),(1189,17114833084),(1190,1933475),(1192,309514329740872988338164072470),(1193,16577495204),(1194,120960977502356),(1196,1013431975908999325),(1198,15839584452),(1199,12618036868861838041110),(1200,140204712624285),(1201,140204712665245),(1204,1148557009912316094),(1206,4612122917624860639254),(1210,169328817643540),(1212,238046415101972),(1213,1148544913740849359),(1214,10330613566177009647636),(1220,140202632265903),(1222,17047683159),(1223,140204511650014),(1224,17114833116),(1228,139102986444957),(1231,1139548160517439645),(1234,16980123805),(1237,170432825565209),(1241,122406174390860263425384454),(1242,175926223011865),(1246,140201759989950),(1248,11437553330685716373529),(1250,96718677692073663508422681),(1252,38387453493361538668937248),(1255,1116994423688986677),(1256,12987070831176427577376),(1257,120960373563540),(1258,154487893975105),(1260,76774168810668620150808601),(1261,15089828501747556081668),(1263,1860038328989499417),(1264,1585320401457192977),(1268,3800466176181677662233),(1270,140204712763580),(1271,16980435108),(1273,2693517391279912386585),(1277,136905708019881),(1279,16980148388),(1282,17114652838),(1283,16980345028),(1287,14905446628856040955950),(1290,66497856775238581576958099),(1296,1108012517094187174),(1297,136349642924065),(1298,1116984526607818884),(1299,1139531663682060445),(1301,1135044007644086396),(1302,1121497472486588440),(1305,1148554259522642124),(1318,1148557008704118946),(1321,1116994422614433833),(1327,8264843959344669401113),(1335,122608030015634),(1336,10330469431197724491796),(1337,702645111263600673),(1342,1116971875176751113),(1346,436896997979660308),(1348,15503794340),(1349,139104865722574),(1350,10331293679543891730452),(1351,11807060257823269552153),(1356,96725429056282854917668884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543045,get4 s2543045 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543045 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c34e82bf0221 0x13fc48984b3084a 0x11d4273865909f2 0x1fc18d84af0386) (w 0x94030876d00ee 0xfcc3aa83e70e92 0x2161fc83430f86 0x1db4212883f0d39)) (q (w 0x87c53e86c28147 0x27c29681910dc6 0x1a7421b81370532 0x1d205cc76d0eaa) (w 0x132c2ac8439018e 0x2e4219812f0c66 0x21416e80a31226 0x1f0c18d815d00fe))) (q (q (w 0x1d241f987550686 0x1db420a802507ce 0x1dc0af83f900c2 0x4fc22282b080eb) (w 0x57c03a87c1051e 0x1054030876d00ee 0xfcc3aa83430f86 0x941f383f90e92)) (q (w 0x201c0d7851c80c3 0x1d6030831b13a6 0x159423383a30ccd 0x171c02580510fae) (w 0x1d404a823d0d86 0xe741d983a70cc2 0x30414787630e4e 0xd0c3e187c1027e)))) (q (q (q (w 0xfe43a483f30eaa 0xc22025c02507ce 0x17044e983530f1e 0x11c441880950092) (w 0x1d2418d80cd03a2 0x1f0c09f806107ce 0xa3c1f983f90eaa 0x12c1a187c1004a)) (q (w 0x1d7424f876e8097 0x12c3b680011322 0xd0c3e183fb0f82 0xfe43a483f30eaa) (w 0x57c030802507ce 0x25409785268003 0x219446c80e480a3 0x17042e387910b1e))) (q (q (w 0x88c028823b0502 0xc4c4e98095019a 0x1d541a187c30322 0x57c1f3874907e6) (w 0x5bc01283f900c2 0x2a12028c0010436 0x5444594077873a 0xbf203fc2bf0446)) (q (w 0x70c1cb8085939e 0x5dc2b1875d00fe 0x1b8c19f89d3012a 0xc6c03083fb00a2) (w 0xfe4012815f0002 0x28e14c852680ff 0x17242c880c106c5 0x105c20d85ff025e))))) (q (q (q (q (w 0x231c3b780811066 0xccc1a9832305ca 0xf040d7837d074e 0x201c03a84fb0772) (w 0xac0b9802913a6 0x1b8c03f80070036 0x4503876d00a2 0x1f0c18d815d02be)) (q (w 0x1d543b187270686 0xf9c1fc874907e6 0x212000c061004a 0x155426684db0e3e) (w 0xd0c09787c2800f 0x6e1f983f90eaa 0x25405580a30d39 0xd4c1a0876e8053))) (q (q (w 0x107c14c80270642 0x1d2434e800f0176 0x1e16e8006801f 0x1c3b78443023d) (w 0x1d743a48029001e 0x1552003c6e3012a 0x15c286876f05ba 0xe741d984d90cc2)) (q (w 0x1f0c0ae801b000e 0x1d241f987550686 0x1db4544895307ce 0x11ec25784ff13fe) (w 0x440b8807012a 0x941fd80610636 0xd5a003c3f90dc6 0x8942fb87790b62)))) (q (q (q (w 0xfb413284170836 0x1f0409f8063051e 0xd0c3e186e3000e 0xfcc3aa87630e4e) (w 0x1d7401283e70e92 0xfe44ff876d1512 0x201c04a847b094a 0x18418d8001102e)) (q (w 0xd5c00f89da800f 0x17dc3bc81db01ca 0x99420b841b044a 0x12c031828f07da) (w 0x1c9c1a187c30f82 0x1d241f987550ec6 0x2a243ae802507ce 0x12941fc89ff0eda))) (q (q (w 0x205c403809508f6 0x3e030831b0002 0x6840728179105d 0x1a7435380b50926) (w 0x33411185270532 0xd0c3e1800f0436 0x1db41f38749004a 0x201c04a83f913fe)) (q (w 0x18418d8001102e 0x600d8007032a 0x1ec43c784430fc5 0x3e1d28944800f) (w 0x1a3a00dc4331269 0xfa4371401f8b0a 0xb2406c81c8804b 0x7cc26585ee804f)))))) (q (q (q (q (q (w 0xc4351850b0236 0xa6371827d0dba 0x1b7c1fe849f0cd5 0x1ec36986db0006) (w 0x9401486e70dc6 0x1372012c27d0dba 0xf742f7838d0732 0x9637180250956)) (q (w 0x1b8c01280310f0d 0x236c0ec84e8804b 0xae47884768053 0xc61c0828f03a5) (w 0x2022025c09f0d39 0xb6c3b784d7053e 0x31402587950d8e 0x12e1fa81210292))) (q (q (w 0xafc22a89bd08d9 0x1a74343835f0ede 0xfd41f284290e92 0x26343a4404b8096) (w 0xfd41f2804b12c6 0x1cec4af87488097 0x12c1fa867e80a3 0x99c012404b87ee)) (q (w 0x12c21487e680af 0x9a030c4070097 0xb4c3d64063824e 0x31416d879480f7) (w 0x15ac13f407f825e 0x120435c405380a6 0x3242af40818caa 0xf2423d4085817e)))) (q (q (q (w 0x2ae25583dd0147 0x2aa051c4ab0145 0x229c10c40ab832a 0x3e434a40b980ba) (w 0x163c2ee88a9086a 0x86405c85af0b5a 0x2ac0af80010e66 0x1c643a2819507ba)) (q (w 0x19dc09f80030e86 0x2ae1fa87410632 0x3942708055003d 0x7e2c787d701d6) (w 0x2ac05cc16d0049 0xa0413687f08177 0x9205fc0bb05ce 0x8f2060c0ab0e2a))) (q (q (w 0x30421a81eb029e 0x57c05d8223017e 0x1c5405183190cee 0x1eea051c0ab004a) (w 0x19dc051870508fe 0x1ba417140ab8632 0x145c27e83cb0246 0x1c1418c867708fe)) (q (w 0x152a051c0ab0146 0x69401240ab91aa 0x2fe0b1824e8177 0x2a4060c22f0495) (w 0x32620f836c8153 0x92207cc5030491 0x7b417e411182fe 0xd740b882dd036e))))) (q (q (q (q (w 0xe240ab817f01f2 0xb207cc111045a 0x3641f741118ca2 0xe2407c8110823f) (w 0x194427940f989e6 0x146c064869c8223 0x13cc32887588193 0x26f403a83b68247)) (q (w 0x12d4266837309ca 0x3e413a85ed05ba 0x37c334890907ee 0x254203ac0f904ba) (w 0x197a093c41f01b2 0x4963268697024a 0xde41fe811f0edd 0x56c1598123057e))) (q (q (w 0x1bdc27983d302fe 0x1d41fb80f90dd2 0x49c34f411f8296 0x13cc1e983790222) (w 0x1ba437b81630502 0x47c09280750246 0x2cc07c816307ee 0x1864493885880eb)) (q (w 0x263a07cc8f7098a 0x44622c897b09fe 0xbc416281fd0b71 0x47e0fd82e105da) (w 0x19e2091c2dd0601 0x19e2092c133025a 0x197a093ca7314be 0x19e2096c64b027e)))) (q (q (q (w 0x19fa09dc13b0282 0x1f5209ac69d026a 0xae18a84ab0056 0x1eda09ec3f50e51) (w 0xb2c3e5414f84d2 0x1aac3f5813f0a36 0x189424a8025029e 0x129436380030cd2)) (q (w 0xc3c0ae894d0be2 0x21a4302813d0c56 0x8fa0a8c31511e2 0x18ec3558157827e) (w 0x184c24a8025029e 0x142c0ae83e90be2 0x1b3c30086690d8e 0xc54434860502a2))) (q (q (w 0x4f4315830f11e2 0x4f40ab862a82a3 0xfa4309814f0d56 0x21a4302830f0cd2) (w 0x184a0a7c31511e2 0x53c012886d07d2 0x17c400186690c4a 0xd820a7c30f02ba)) (q (w 0x6040124157879a 0x5440ab811d0cc6 0xfa430983290cd2 0x5742f880030c4a) (w 0x53e394814f061e 0x18120a8c9fb0049 0x4ec096402b8056 0x4ee1ac85ca825b))))))) (q (q (q (q (q (q (w 0x9ea0abc3b104bd 0x12642f5415b892e 0x5b624b886282bb 0xa2049c2cb0125) (w 0x84c012402983be 0x5a60b4802482e3 0x920b9c21b0049 0x96c012417f84d2)) (q (w 0x69610e80248323 0x920d7c2090049 0x19c012406980d2 0x17e02f802480cf) (w 0x920c4c1890049 0x634012418b8316 0x5ae0b58024831b 0x920b7c16f0049))) (q (q (w 0x67c012411d823a 0x68e0d18024833f 0x5da012c1a10049 0x6541394177832a) (w 0x1ae0ca806a8343 0x1c6a0cac19504dd 0x2e423c41c3882e 0x74e1f487288397)) (q (w 0x11d423c81cd02ed 0x73602b832c82ef 0x72a0edc1ef104d 0x1ca20f2c315029e) (w 0x1e3431441eb87fa 0xc312832903d6 0x5dc0bf41ed80b6 0xafc10f81450606)))) (q (q (q (w 0x191c49f87810c62 0x7b43c785fd0c16 0x146c221891d0032 0x18a418a814f0056) (w 0x74c309805b03d6 0x142c0bb81508033 0x17cc39480190c12 0x4f43158315029e)) (q (w 0x106c25387988033 0x15ac1ab86bf0742 0x17c40c2863906f6 0x25b4050809907f2) (w 0x88c066892d0a4e 0x18a409f85e9060e 0x18ac00c828f03d6 0xc312802b027a))) (q (q (w 0x79439481d30c26 0x21b41fc85f08033 0x18940f586290032 0x184a00cc7290006) (w 0x1e9a00cc01903a6 0xff433d402b8896 0x6bc0db413d8006 0xca4480414f82e2)) (q (w 0x11ea0bbc73b0e92 0x4ea0e9c4ad063e 0x163c54641e586b6 0x1c3c147823d0b8e) (w 0x139a0f5c0950cfe 0x21b41d784ad02e6 0xfdc33f83e50e92 0xfd43ae83f30e76))))) (q (q (q (q (w 0xfdc436867e83db 0x1cec1f287490eba 0x1db20f7c3f507e6 0x57c05c853b03d6) (w 0xe4c23d84ff100e 0xfdc1ad8359095a 0x109c18f83e50e92 0x7ae0f781ed07ea)) (q (w 0x1ffc3c8807b0119 0x7aa046c5890b0e 0x2dc05f41e583ca 0x11bc0b78894817f) (w 0x7b6000873483d7 0x1d520f7c15f0049 0x1afc12841f587fa 0x232a0fbc1fd1142))) (q (q (w 0xaaa0fdc2cf097a 0x27b429d82a306e2 0x2ea0fec5230962 0x62401f81b702d2) (w 0x27c4d2869e82d3 0x826000873e840f 0x91c28183cb0a7d 0x8363748191049e)) (q (w 0x2882109c4ff10d1 0x5c00c421b8316 0x139a006c00d0026 0x11ea009c4af02e2) (w 0x21340ce40178172 0x1d7a0b8c4c5070a 0x524216419d90da 0x5a60b4819e843b)))) (q (q (q (w 0xe141b983a90019 0x896262845302e6 0xc0c1808a530485 0x138c1bb83d108d6) (w 0x242421383af07ee 0x1404295800d0ada 0x151447484a108c2 0x8ee11284c508a6)) (q (w 0x8f625b816b08ed 0x5a405d80670031 0x2bc1b3848d035e 0x19e05c82610152) (w 0x62054c39f0715 0x2e00a800b0022 0x32008c1f50cf1 0x5626284d10222))) (q (q (w 0x19f40fe84d10019 0x6bc0c581a2815f 0x13141b980148223 0x6da121c17303fb) (w 0x8b41e242458916 0x2064e88080848f 0x214070859d02cd 0xd40ed40858332)) (q (w 0xa2428f40e1940a 0x2bc26682a282cf 0x32057c5131296 0x66626284530cb6) (w 0x7cc0edc4230019 0x92628989370cfa 0x9463a9804507c5 0xf4012c0b90049)))))) (q (q (q (q (q (w 0xf619c83e3008a 0x912017c16f005d 0x281423784490316 0x3142d140458016) (w 0x62e16a88ea82df 0x15c17d4245812a 0x47c1ab40578286 0x47e21e83a108be)) (q (w 0x95e2f085791531 0x231432481d9034d 0xb2c22384bf0a9a 0x7664c8876e834f) (w 0x111c1cf84bb1391 0x192447680a684b7 0x8f2053c6150c3a 0x12ac2a0890709fe))) (q (q (w 0x25f211ec00b0572 0xdbc006425d9242 0x139c26f84ff099e 0x7cc49b80ce84bf) (w 0x1f62131c00b0a26 0x69c303846705c2 0x35c2108447073e 0x69e39387630596)) (q (w 0x3c14582830f39 0x17843eb82ed05de 0x10f438086490c8e 0x36e0ef80da84cb) (w 0xe441d85190ef5 0xe84131876f0956 0x77e20a80010e76 0x8f40eb82d104c9)))) (q (q (q (w 0x439d876f0ec6 0xfac33f813f04c6 0x4ee09d8632847b 0x1cec0ef823d034d) (w 0x1054131876f0002 0x19fc09f80fb0a5e 0x177a0d3c3e907d6 0x7e09c8777003e)) (q (w 0x1a74131890b0edd 0x4e61f481a7082a 0x1db2010c28f0041 0x31414941a787c2) (w 0x9dc0d341df8446 0x4e609c876d083e 0x1bb20d3c1e11209 0x17240d380bd055e))) (q (q (w 0x177c2c587d70902 0x4fc14789c50bb6 0x7861228928834f 0x4ea09cc3e90271) (w 0x9dc1f0413b866e 0x2284120423d883e 0x35c210839f0bc6 0x272406d8240848b)) (q (w 0x36e16883550742 0x914202813b0eb9 0xe4145828301b6 0x1dbc09f87270ec6) (w 0x8f43b6843904c6 0x409c873b082a 0x1db420a81f28483 0x1d741208515047a))))) (q (q (q (q (w 0x101409d42418016 0xa2c14180db048a 0x9043b7844b0072 0x4fc3938763047a) (w 0x4e43ae83e70e76 0xb641b5834a81b7 0x16440294241848a 0x30c05e80538bc2)) (q (w 0x102438080ab0c92 0xa0c12d82410a42 0x17409f803905a2 0x98c3b78039892a) (w 0x1c9c3b184150872 0x4e439d823d0eda 0x144c0f940ab81b6 0x2c11e876d082a))) (q (q (w 0x1dbc22580388483 0x4e439d80ab0482 0x36c11e87270ec6 0x57c4f740398002) (w 0x4fc39d805d0d86 0x2ae1f3809f051a 0x177c3b780a70521 0x3ac2c7859104c6)) (q (w 0x1d8c39d805d092a 0x1d74000813f0e4e 0x1064146809f0156 0x4e420a8039083a) (w 0x19fa01cc23d0eda 0xe61f4803907d6 0xfa4053c3e50ea9 0x12ac12f40398072)))) (q (q (q (w 0xa5c0b040ab8f3e 0x10544cc870e81b7 0x149405541398072 0x2c2a181730f3e) (w 0x27c03f87548157 0xfa433f81390d3a 0x1fc131876e80ff 0x1db203fc3e9082a)) (q (w 0x1d5433f807f05ea 0x1f442a3413987d2 0x29bc0844161873e 0x5143d7806d053a) (w 0xeda004c0b50012 0x7540e9838f00de 0x12bc0b5801309be 0x48a009c173055a))) (q (q (w 0x141c38f81b70206 0x62c1c984cd0aa2 0x115c22c84ad06e6 0x4c34582dd019e) (w 0x4e005817307ce 0x1e5414482d70fe9 0x3141ab88df03a2 0x237c14b81d080db)) (q (w 0x1b6062835700da 0x2d602481570c85 0x1b4193839f0691 0x4bc11180c5030a) (w 0x107c009869c80db 0x10543aa807f0eda 0xe438781390ede 0x3843ae401387d2)))))))) (q (q (q (q (q (q (q (w 0x1d8c529806d05fa 0x1cec33f805d0e4e 0x1a2c10b82ad07ce 0x1740f0406d8016) (w 0x4bc20a83e70e76 0x20c01d806a8207 0x87c004815700e2 0xe741d28661028a)) (q (w 0x33c22b84590206 0x105c20d806d0872 0xf9c39d80390e1e 0x107c34e867f0026) (w 0x1fc3b681390ede 0x261f484150eaa 0x131400a892706e5 0x1cec00484950eba))) (q (q (w 0x4e43b7801307ce 0x2c01c83e90e1e 0xf4c488400987ca 0x2600480df0027) (w 0x27c09b89790c29 0x12ac3388a8a802b 0x168201cc1730156 0x5409b8469073a)) (q (w 0x5634e81730012 0x4dc00a81970ed9 0x1d54111869d013e 0x109400640158cfe) (w 0xe94439403b8866 0x1ae39d86610c86 0x1b614482970b69 0xe9403e811508c5)))) (q (q (q (w 0x1984097873b0c86 0x16ec10083e700e3 0x15fc30a85970ad2 0x16342c882bf05ae) (w 0x1e541408289052e 0x1d8c00481d101ca 0x1f6062812f05ce 0x8040dd806d1061)) (q (w 0x1854469807105ae 0x16443ff87910afe 0xaec2c485870b1a 0x1cec06287630cc2) (w 0x13341b980ce80e3 0x5cc2cb871f1312 0x23c254407f8016 0x10400d8091019e))) (q (q (w 0x1fc16e82ad00de 0x15942de8071028a 0xf9c39d81850aba 0x1f404a80a10132) (w 0x5cc17387270012 0x90c3ae812f0446 0x19fc00582f50ede 0xe43b680150eaa)) (q (w 0x119421c8248802b 0x164427a86150eda 0x6e00580090b12 0x119427080a9020d) (w 0x95c16187208083 0xdec02086150bc2 0x3ac0198055017a 0x242c3b7801b14e2))))) (q (q (q (q (w 0x4fc39387630012 0x1a74387809f051a 0x1cec3aa867f002a 0xae004802a8067) (w 0x11a2020c43504c5 0x177c30a84650062 0x16242c785910f2e 0xb2421f81a68063)) (q (w 0x1d8c004846513a2 0x1043b6813f0e4e 0x1bc152861480df 0x1dbc020876d051e) (w 0x1cec3aa870f0056 0x1724089809a8057 0x274405481c3034e 0x1be09f803108ca))) (q (q (w 0x19fc00a802b0065 0x1b2c3b7401587ce 0x3ac2c8801b0c2a 0x54004873b00ba) (w 0x19fc04f8755026e 0x143a00dc69d0002 0xae020876f025e 0x14c4019c9d102d9)) (q (w 0x1ffc3cb861501b6 0x10f422385890b22 0x146c02e876501d6 0xab4529830480e3) (w 0x51421c876f0d16 0x1ac3b28071043e 0x1cec015876d025e 0x1d5433f87270012)))) (q (q (q (w 0x4005801b002a 0x47c3b7402b8e1e 0x1db42348041073e 0x164401885df0c2a) (w 0x1743b280eb0b1e 0x1c9c3b180090e76 0x19fc0158001027e 0xae00d80150eaa)) (q (w 0x20449782d710f9 0x1e5c0e0861502ce 0x31446885890b22 0x17404c80a10446) (w 0x1cec4d2876d025e 0x1c3c39387630012 0x4bc47e86ca80d7 0x1d54000806a80e3))) (q (q (w 0x1854061805280d7 0x14e09f86cb00e2 0x17842b588f31261 0x1bc46886150186) (w 0x1043b68031051e 0x1cec02e80530ede 0x4fc39387630012 0x28404c806b07ce)) (q (w 0x1d5433f801b0056 0x2c16e4009802a 0x6e00581b6802b 0x1c7a015c00b054d) (w 0x2c46640318016 0x14e00582148083 0x249a035c00b118d 0x2c1a6406f8016)))))) (q (q (q (q (q (w 0x1f6005858080e3 0x289a03fc00b1499 0x2c32740818016 0x23e00581b28107) (w 0x8d2048c00b0a85 0x2c0f9409b8016 0x2ae00583ba8153 0x3e205ec00b0389)) (q (w 0x2c03340c38016 0x36e00581cc80cf 0x5a207cc00b029d 0x2c0b841038016) (w 0x2e00580ae820f 0xf4c27983e50011 0x2be03781fc8013 0xa60be80290335))) (q (q (w 0x1c22084c13f03bd 0x22089c00302a2 0x64c05d400987d2 0x19443a44115833e) (w 0x48e3b78009023f 0x116a021c0090085 0xe5431c835711be 0x53e14081c68273)) (q (w 0x1ffc129884712e9 0x55e07385890b0e 0x59e15d877d127d 0xe0a0b4c0c30edd) (w 0x3cc0788369073e 0x107c07f810108c6 0x15401c876d0532 0x1c9c04f80e3009e)))) (q (q (q (w 0x4bc063870f0ec6 0x243a484450cfe 0xa5c0f7883081c7 0x2644b188e50eda) (w 0x1dbc0bc81830092 0x215c3c580e504f2 0x1c9c11184d300f6 0x19fc09780c70ec6)) (q (w 0x243a48329088a 0x38c34e870f02e6 0x15e42ca860b13d2 0x17fc3c785d50b22) (w 0x111433f875d02ee 0x1ee004873b0e92 0x1db433f82f502d1 0x1c3c004874901a6))) (q (q (w 0xc5a03dc00100f6 0x55c2c680950bce 0x14741ce864301d2 0x15dc10e895902aa) (w 0xca4269876f0856 0x53434e81490e76 0x1db40048749018e 0x1d54387867f00c2)) (q (w 0x2d414340e380f6 0x134c3b780e31466 0x53434e873b0652 0x1db40048749018e) (w 0x1c3c03d875500c2 0x79451940b58cfe 0xca4269876f12b2 0x53434e81490e76))))) (q (q (q (q (w 0x1db40048749018e 0x19841da870f00c2 0x1d5433f80b50256 0x1c3c0b9875d00f6) (w 0x6a40f380f4816b 0x3442c986230982 0x9e422786c90a9e 0x161c2cc85fd0c92)) (q (w 0xc944ef85d30baa 0x134c0a682db1356 0x346228851b018e 0x2d423e82250ede) (w 0x1db433f80090e92 0x1c3c03d875500c2 0xb7c03e40b58e76 0x1a743b7823b00de))) (q (q (w 0x21b40a680d10eba 0x243a480c714a6 0x1d54030876d0cfe 0x2d439d870f00f6) (w 0x1bc03d820a80df 0x4640f1807880df 0x224c06b8409022e 0x1d8c39386390bea)) (q (w 0x224c09c4079888a 0x15f403c828f12da 0x1642ae859b0c16 0xe5411385ff0f1e) (w 0x11140d8878d0f16 0x1c9c3ae8329018e 0x2439d87490ec6 0x19fc0378755027e)))) (q (q (q (w 0x254420d813880f3 0x1d243b18727019a 0xa3c09f833b0e76 0x111433f800900de) (w 0x1d2403c80d30eda 0x76203cc7550012 0x1db403c842908a2 0x2a3a03dc0090e92)) (q (w 0x15ac0eb8a33141e 0x10bc0a381a50e3a 0x15404c80810bc2 0x1a742ff80490c86) (w 0x5dc1ca8789044e 0x1c9c51180c70362 0x10a433f806f0ec6 0x34c3ae832900f2))) (q (q (w 0x1cec00487490eda 0x288c386407d80f6 0xca403d807d00ba 0x1d243b680d30eba) (w 0x19fc004873b00de 0x4d404f852680f7 0x19fc00487490d3a 0x1f6037807b051e)) (q (w 0x1ffc3c7888d0471 0x20607385890b0e 0x1bc33f862f1029 0x256205ac0090e92) (w 0x2d432183b5028e 0x10e403c867f00fa 0x2424d8748816b 0x1bc03d828f0cfe))))))) (q (q (q (q (q (q (w 0xca447b875c80f7 0x288c06387890646 0x1bc3a4807b0ede 0x2d433f80090e76) (w 0x1c74519895880df 0x1ec3b7807d028e 0x190c02e83b5034a 0x1cec03c806f0092)) (q (w 0x1c3a037c0010cfe 0xf2404840398072 0x12ac4ae84df0992 0x1d242ba875d0156) (w 0x1d24221873b0012 0x204203cc0010012 0x14203dc2230302 0x174c2fe80010086))) (q (q (w 0x1dbc03f875d1122 0x243b6803900f2 0x227c0ae40438e1e 0xf6c1958533070e) (w 0x1ec400387d700a2 0x203c31a863d0f1e 0x110c39d8727083e 0x1e600487490ede)) (q (w 0x21c18181cf0029 0xe94330814b00a6 0x1e3c3058463073a 0x5cc061875d00a2) (w 0x131429b40158e76 0x1441eb875d09d6 0x183430587970f1e 0x1a433083a508c6)))) (q (q (q (w 0x107c0948079002a 0x111439d817300de 0x1ca200ac0090e92 0x374018818d142a) (w 0x1443ae81110346 0x3b422281730ae6 0xc63a481430162 0x198402b81050219)) (q (w 0xc843d98131057e 0x5cc01884150076 0x5cc06d40318e92 0x1c299815c80a3) (w 0x182c20d83290f62 0xd9441686391002 0x11141d2813113c2 0x1a401840538a36))) (q (q (w 0x1443b780530cc2 0x1c9c39d80150d3a 0xfec03780090e92 0x1c3c03787b900de) (w 0x30c3ae40158086 0x1d2411182cd0063 0x1d244c6873b0012 0x125403d40438012)) (q (w 0x243a4873b0652 0x54000804280a7 0x3643a440158e1e 0x14a00ac0150012) (w 0x1fc01c875d01b2 0x1c3c00487490eda 0x14c01840398246 0xa6434e805101b2))))) (q (q (q (q (w 0x243a481230072 0x400a870f00de 0x5043ec800e802b 0x110c2518720801f) (w 0x1d2403180148063 0xa0420940398012 0x10e3a484350f92 0x48c021823f0ed9)) (q (w 0x2401c869d0e92 0x5409980150446 0x1d541fb806e802b 0x33409e4015802a) (w 0x10e1fe86828073 0x1d2a028c3190ced 0x21b43a740538146 0x18e194874680af))) (q (q (w 0x1a620d83a10c1d 0x1bba037c3fd0ce9 0x19440b240798446 0x1f64ec876080f7) (w 0x9ac3a683f50909 0x1fe00a800900a6 0x1d02043c44702c1 0x1fc14783f50212)) (q (w 0x1fe00a800900a6 0x1a62048c1ad0229 0x13dc22680a38f26 0x44c3a7875f0e12) (w 0x2ae03f80150006 0x134a040c0cd0101 0x1fc05580b18652 0x2d6058807e8157)))) (q (q (q (w 0x1fc063c0cd0f29 0x28c3af40d3857e 0x484069809f016a 0x54418282fd09ee) (w 0xa04001817302fe 0x1c22051c0150156 0x5400180a3016a 0x1240bc81528147)) (q (w 0x2ec0cf8223019a 0x200c3b8802d040e 0x5403f817302fe 0x2d6226868c8157) (w 0x2d404d8077041d 0x1fc04080590cae 0x148c00a80030e12 0x27c2c1868c80ef))) (q (q (w 0x1c4c4a5828100ee 0x28c05587070e22 0x1c10886cc80ef 0x1f02003c4430f1e) (w 0x5403b808180b6 0x1fa03bc01507ea 0x20403f80b101a2 0x1e2a04fc077002a)) (q (w 0xb419480bb0092 0x54440181650eb2 0x1fc00a817302fe 0x111409786fa8147) (w 0x20c40d281ee8157 0x60c2bc865700da 0x12402c85d902f2 0x1e343c588570bfe)))))) (q (q (q (q (q (w 0xca40558099088a 0x28c38387090e16 0x5403f8003061a 0x54040809f00ee) (w 0x1b61fa801480b3 0x16600a83f500b1 0xf5400184c30e9d 0x174c2fe85d50c92)) (q (w 0x5402c807f1382 0x17f432483d503da 0x1644e085d30baa 0xa044b0407780fe) (w 0x72424e8699013f 0x1d7c3b0813f0592 0x33400a80030e9e 0xde411340a380fe))) (q (q (w 0xca40048759027e 0x16403f80cd0146 0x14a40de800c8157 0x155c26581b90ece) (w 0x11042ac804112d2 0xb0416384390876 0x4fc0638227057e 0x1fc0668015061a)) (q (w 0x10d40a7853e8083 0x1043ab86970a46 0x28c1ec83290156 0x5402c807f019a) (w 0x10d4109879e8083 0xf643b8802d0d3e 0xb602c807f019a 0x1fc34d8a0f038d)))) (q (q (q (w 0x10e42e784e48157 0x26c05484cd035e 0x6142b580ab086a 0xca4111813f04b2) (w 0x16403f80cd07b2 0x10e42b3409b8a46 0x1a5c21a80a90157 0x3341ec83290136)) (q (w 0x159a04dc05900fe 0xb404d8757088a 0xc3402080a10132 0x5403b80a30652) (w 0xb2020c05900fe 0x1dc05180410a16 0x1a4a016c059002a 0xb240e4849d013e))) (q (q (w 0xfe40778735027e 0x33400a80590412 0xb603b802d00fe 0xa3c06f81250a4d) (w 0x1de13b80588083 0x1afc12985c101f9 0x88c0c28329019a 0x8dc0dd82e88137)) (q (w 0x17343c887ff0bae 0x15ac04d89390592 0x2640508223030a 0x1dc3a781250ea2) (w 0x1fc18680df0082 0x16414780150006 0x1cd409f81fe8083 0x33400a804107f2))))) (q (q (q (q (w 0xb6016805900fe 0x46c05484cb03b5 0xb2020c9370a16 0x9c42c3402d80da) (w 0xe401b88d10142 0xb400a80030eb6 0x27a403f8443061a 0x204097807f005a)) (q (w 0x12c3844037802a 0x21b400a80030e9e 0x672025c02d00fe 0x1fc01b804b01a2) (w 0x21b401680150006 0x1c1a025c07f005a 0x12c02d870307fe 0x1d3a01bc015006e))) (q (q (w 0xdc052804b87ea 0x18c00a800300fe 0xb401b807f00ba 0xc1fc873680b3) (w 0x1fa036c01500c7 0xdc02c806d093e 0x1b61fa8186806f 0xde00a8059006e)) (q (w 0x23c36b859f0f91 0xb202cc0830082 0xc03f875b011a 0x1640ce84ed002a) (w 0x1c243b081650072 0xb400a80030012 0x27a422e807f006e 0xc025802d00fe)))) (q (q (q (w 0xb403f886d002a 0xc40187608073 0xb9c0ca8037002a 0x21b406f802d0072) (w 0x82201cc02d00fe 0x65401b80599006 0xb400a803900b6 0x2c4021402d81be)) (q (w 0x240168051027a 0x1f844014037802a 0x14405580408073 0x10e00a8009005a) (w 0x1a0409980270041 0x14409e83290086 0xff401680390012 0x4f2010c015006e))) (q (q (w 0x8403c8015005a 0x1f0c004802d00a2 0x54016840d005a 0x56135874c8013) (w 0x161448f82030b65 0xcdc154402189c2 0xb621881da804f 0xde30c80e108c1)) (q (w 0xea422a8107131d 0xa844cf40398332 0x18b44c840438012 0xc6432883fd0ede) (w 0x1441fb81f480a3 0x144032870e80a3 0x2403a86f707d6 0x16e004824680a3))))))))) (q (q (q (q (q (q (q (w 0x86c0e582d50036 0x14542378449066e 0xf0c18840778012 0x23dc28881eb008a) (w 0x62022c009006a 0x2ec01f84010182 0x2e40b98375033e 0x1e638880090322)) (q (w 0x242a083cf0499 0x62402f802480ff 0x27ba02fc009035e 0x12ac28a80270046) (w 0x2410640238012 0x2061f4876c804f 0xe42041c3e90e75 0x162c3eb870109c2))) (q (q (w 0x177c04b809d0f62 0x1c8400f85d70bb6 0x10c03f869d0502 0x1d7427f850704b6) (w 0x12ac03b801710d2 0x1d8c387813f0596 0x4041830d0172 0xfa4005876f0012)) (q (w 0x5e04080130012 0x5c00480b9004d 0x5e1f480a70102 0x17400fc181121d) (w 0x1dbc009870f027e 0x204011875d0016 0x2400b80010e76 0x7a009c3e9014e)))) (q (q (q (w 0xd1c3ae869d026e 0x17400580230ede 0x403087550e76 0x204028867f0012) (w 0x2e1f48013002e 0x11742014013823e 0x2c0288001002f 0x7c1858754803f)) (q (w 0x4e3b680130ede 0xc3af849f1455 0x1e4004811d0eae 0x144340800b00a6) (w 0x437a401f8026 0x2c00980530006 0x7e00f80510d02 0x8e004811d0fc9))) (q (q (w 0x440bd872b0cdd 0x19ec3e383f50fca 0x14c00480230006 0x2c00f801300a2) (w 0x2f41cc802c804f 0x12ac4a589910082 0x9c341802d8a16 0x9e00f801300a2)) (q (w 0x10600f80230025 0x10e39b849f0e69 0x110c066823111a1 0x194093804300ae) (w 0x43f2834702f6 0x10400483f50006 0x2c029802700a2 0x1f2020c01f0026))))) (q (q (q (q (w 0xc0008023005a 0x2408e85168047 0x9c0208022805b 0x2c0098053003e) (w 0x19c1de82bc8017 0x57c12640138012 0x8b4009401f8442 0x98419882b7049e)) (q (w 0x2cc005852f0172 0xbba009c00900ea 0x224c47982b51172 0x4cc4b685d70c16) (w 0xc340fa8637088a 0x1c3c1fb82c901b2 0xfec3b1873b00ea 0x2252011c0090016))) (q (q (w 0x2442013c00902ea 0x4e33f80130046 0x8e11780ad0495 0x1060048191017d) (w 0x210a028c0c50025 0x14012822b02f2 0x39400e8049009e 0xc34005805101d2)) (q (w 0x4c09f80010e76 0x1a7405b848d01f2 0x1b42029c0090172 0x7ec38088ef05d6) (w 0x1e5c3d885df0c2a 0x16242c3858f0b22 0xb2c3b1830d00a6 0x1d7428d813f010e)))) (q (q (q (w 0x4c005873b00ee 0x27441a740538002 0x18540fd870105da 0x163c2c887b10bbe) (w 0x15e28d80870b0e 0x146c16586b100a5 0x322029c7550016 0x2c029870f0082)) (q (w 0x10600480b90eaa 0x224394803d04a1 0x190c002802f004a 0x39400e8049009e) (w 0x1cec009830d01d2 0x3e403b83bf0002 0x2e434e80b7091a 0x60c0da402f8012))) (q (q (w 0x170c4da81c30902 0x185409f89d1061a 0x163c2c887910bbe 0x144114802f0b0e) (w 0x1d74000873b0ec6 0x74c067851300ee 0x4c09f800b0172 0x1b142e1402f8012)) (q (w 0x2c14a801302f2 0x190c0d28024807b 0x3a2012c0090092 0xf4012813f00a2) (w 0xf60098001005e 0x274416082c702b5 0x177c30a85390e42 0x163c2c882850f2e)))))) (q (q (q (q (q (w 0x107c14a803d0b12 0x1cec005813f005e 0x1aa017c0010026 0x1c3c0c881730122) (w 0x1dbc28980cf005e 0x2e40e980770082 0x1d241f280090eaa 0xe5402a8004805f)) (q (w 0x11143c588750116 0x1cec004813f061a 0xa143fa40058eaa 0x60c01280e900d2) (w 0x1d8c186866302f2 0x4fc31c896d0452 0x9639d8329019a 0x1e5c06581bf0a71))) (q (q (w 0x184430a860d0bc2 0x25f41a2809703ba 0x8a418680e9003a 0xa5420f80cd027e) (w 0x18540198538803b 0x16242c882850f2e 0x107c14a8025003a 0x1143ae8329000a)) (q (w 0xb9c1e98763061a 0x18e44b6876b0ede 0xbc066813f0016 0x1d54000873b0026) (w 0x760048022800b 0xdd405d8a25033d 0x2e40c8801d02e6 0x14011c70f0012)))) (q (q (q (w 0xb241f88490800b 0x1dbc51981550cc2 0x33439d842b0ca2 0xce1298812804b) (w 0x288c06680250bca 0x2c39d832901be 0xb240098001005e 0x2400280b903a6)) (q (w 0x1d7401c898c804b 0x8c002802f004a 0x6c0c78018800b 0x62c085805b01ee) (w 0x112405b81630076 0x145419b846f004e 0x274448f40238012 0x1e4432087d703ee))) (q (q (w 0x3ac04285a90b5e 0x12542d5805710fa 0x4fc02e830d0302 0x72012c0090596) (w 0x21ec0f8872908e6 0x255400d84c91442 0x4ec01d837500b6 0x11bc19b85150892)) (q (w 0x1d8c00580250eba 0xf943aa80b70e76 0x1417381a10002 0x6e004801301be) (w 0x9602e81811149 0x4fc00080050e76 0xbe00983e50eaa 0x1314070852907bd))))) (q (q (q (q (w 0x1d7401cc13b11ee 0x1400d876f005e 0x95400f82188037 0x161c2c687910b5a) (w 0x4bc07480090302 0x1d5405b805d018a 0x2434e816307ca 0x3142258166803f)) (q (w 0x51405786610ede 0x1c3c00f875d0046 0x1d5439d80050036 0x4009869d07ca) (w 0x4dc4f9873a8037 0x248c43f401f8302 0x1bb42d787d713a2 0xc340758717010a))) (q (q (w 0x12540c0813700ba 0x16fc10240238012 0x11a401081bb074a 0x185401482190336) (w 0x164430b87b10b5a 0x17418685870b1a 0x8624a8181026e 0x174010802301d1)) (q (w 0xdfa010c41f026e 0x1c9424181ab064e 0x95410c84f10376 0xb4c3c886170b5a) (w 0x21dc2c3858d05ae 0x84062816f10fa 0x1743b1800b003e 0x604009801b026e)))) (q (q (q (w 0x14000873b092a 0x2c07d80c8803f 0x1dba00dc7490036 0x7c3ae801b0072) (w 0x1d240538749000a 0x6c1e980168037 0x5e000801301be 0xf4c01b855b0edd)) (q (w 0x21b43ae80170eaa 0x1cec00280130036 0x131c006401f8002 0xed40aa84e5081e) (w 0xcbc0878073043e 0x7c38781630292 0x1d742378449004e 0x14009801b10da))) (q (q (w 0x79421580010e76 0x2405b80170eaa 0x5e328801a801b 0x68403880d50679) (w 0x144401a88f701c2 0x37c00b876f0186 0x6c436875d07a6 0x439d80050026)) (q (w 0x62002c009001a 0x2ec0cf8375007e 0x2405c801d02e6 0x4e1f48004801b) (w 0x187c04a84d50059 0x1c8c4e889230bb2 0x175c2ef87910fae 0x146c165848905da))))))) (q (q (q (q (q (w 0x2c3a288030e9a 0x2e4002811d027e 0x47411982810012 0x1d04023830d0172) (w 0x2444009800507ea 0x1d0409f80250012 0x4c3a1804707ea 0x5e48880050006)) (q (w 0xfa408e800d0e09 0x1d0200dc009000a 0x540c083f50ac2 0x2c00d80130e86) (w 0x5c48880050006 0x5602f802a8027 0xc400786650c96 0x7400c82cb0886))) (q (q (w 0x2e4119828106ea 0x19d4001867b023a 0xfd400883fd07f2 0x4c5168009000a) (w 0x24002811d07fa 0x49c00a812c801f 0x2e400e801907fa 0x24002811d06ea)) (q (w 0x10c43780328023 0x5606682cb0126 0xac14d81af0205 0x219c30840178012) (w 0x7a408a81f9034a 0x1643ac80170d3e 0xc005852f1006 0x6417383f50466)))) (q (q (q (w 0x4741ba80b9003a 0xc00a8009000a 0x3c14083f90026 0x2e411983f50022) (w 0x3e0048005023a 0x125406c83290b89 0xff43e1867b0023 0x3c00280030026)) (q (w 0x22c02689b2802b 0x97443e84451142 0x33418682c9107a 0x4fc43687390302) (w 0x21b4036813f0452 0x5400080cd0016 0x6e0028013001e 0x17409f89d501d1))) (q (q (w 0xfd400d80630e9e 0x33400780050006 0x19ba007c013002a 0x141fe811d001a) (w 0x403780110012 0x14007813d0026 0x1c2fc868c8023 0x641198443002e)) (q (w 0x741ba87090e26 0x2e408e800d1006 0x33400780030016 0x2400280130022) (w 0x1c2403d83aa800f 0x4003815910da 0x4400780050006 0x1c1a003c0090026))))) (q (w 0x1408e800d07ea 0x103400240098012 0x2c436804a8017 0xc00081590012) (w 0x3c0038013000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h106 h108 h114 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543045 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1204 u56 56),(R u108 Z2269 108),Z3742⟩,⟨Z402,Z1500,(R Z2615 u59 59),Z3938⟩,⟨Z697,(R Z1656 u128 128),(R u121 Z2940 121),Z4066⟩,⟨(R u27 Z945 27),(R u37 Z1960 37),Z3401,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z43 1),Z1235,(R Z2354 u42 42),Z3820⟩,⟨Z473,Z1532,(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z777,(R u114 (R u106 Z1758 106) 114),(R u57 Z3117 57),Z4089⟩,⟨(R Z1038 u116 116),Z2022,Z3495,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),Z1325,Z2387,Z3880⟩,⟨Z516,(R u27 Z1554 27),(R Z2829 u56 56),Z4007⟩,⟨Z797,Z1817,(R Z3209 u122 122),Z4124⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),Z3563,(R u21 Z1083 21)⟩⟩,⟨⟨Z174,Z1434,(R (R Z2456 u44 44) u64 64),(R Z3915 u60 60)⟩,⟨Z567,(R (R Z1600 u79 79) u91 91),(R u120 (R Z2908 u116 116) 120),Z4028⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z3318,Z4153⟩,⟨(R u21 Z1140 21),(R u108 Z2204 108),Z3619,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1215 120),(R u37 Z2285 37),Z3756⟩,⟨Z406,Z1507,Z2639,Z3943⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4072⟩,⟨Z968,(R u37 Z1972 37),Z3433,Z968⟩⟩,⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1248 27) 57),(R u106 Z2367 106),Z3830⟩,⟨Z488,Z1538,(R (R Z2776 u50 50) u56 56),Z3987⟩,⟨(R u15 Z781 15),Z1773,(R u121 Z3143 121),(R Z4098 u60 60)⟩,⟨(R u21 Z1050 21),(R u120 Z2045 120),Z3508,(R u21 Z1050 21)⟩⟩,⟨⟨Z141,(R Z1337 u122 122),(R u15 Z2391 15),Z3886⟩,⟨(R u27 Z520 27),(R u27 (R u15 Z1559 15) 27),(R u120 Z2839 120),Z4013⟩,⟨Z819,(R Z1843 u44 44),(R (R Z3233 u59 59) u64 64),(R Z4130 u60 60)⟩,⟨(R u85 Z1107 85),(R u108 (R u106 Z2154 106) 108),Z3570,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,Z1438,(R (R Z2461 u44 44) u64 64),Z3921⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1627 u28 28),(R u57 Z2923 57),Z4035⟩,⟨Z920,(R u37 Z1909 37),Z3323,Z4160⟩,⟨(R u85 Z1156 85),(R u108 (R u106 Z2252 106) 108),Z3661,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1219,(R u101 Z2322 101),Z3762⟩,⟨(R u65 Z443 65),Z1514,(R Z2644 u116 116),Z3948⟩,⟨(R u15 Z740 15),(R u101 (R u65 Z1698 65) 101),(R u121 Z3036 121),Z4077⟩,⟨(R Z983 u91 91),(R u101 Z1988 101),Z3439,(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1282 u91 91),(R u106 Z2372 106),Z3866⟩,⟨(R u106 Z498 106),Z1542,(R u120 Z2793 120),Z3993⟩,⟨(R u15 Z786 15),Z1785,(R (R Z3179 u58 58) u64 64),Z4102⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),Z3517,(R u85 Z1066 85)⟩⟩,⟨⟨Z152,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u15 Z2401 15),Z3899⟩,⟨(R u15 Z525 15),(R u15 Z1563 15),Z2849,Z4017⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z1862 108),Z3251,Z4135⟩,⟨(R u85 Z1111 85),(R (R u106 Z2168 106) u122 122),Z3577,(R u85 Z1111 85)⟩⟩,⟨⟨Z288,(R Z1444 u91 91),(R u114 Z2577 114),Z3926⟩,⟨(R u15 Z619 15),(R (R Z1632 u28 28) u64 64),(R u57 Z2927 57),Z4040⟩,⟨(R u114 Z927 114),(R u101 Z1933 101),Z3331,Z4167⟩,⟨(R u85 Z1168 85),(R u108 Z2259 108),Z3668,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1225,Z2333,Z3789⟩,⟨Z462,Z1519,(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨(R u15 Z747 15),(R u114 Z1750 114),Z3105,Z4083⟩,⟨(R Z1013 u28 28),(R u101 Z1998 101),Z3465,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1311 u28 28) u58 58),Z2382,Z3875⟩,⟨(R u106 Z505 106),Z1546,Z2806,Z3999⟩,⟨Z793,Z1809,(R (R Z3184 u58 58) u64 64),Z4108⟩,⟨Z1076,Z2064,Z3525,Z1076⟩⟩,⟨⟨Z159,(R (R u27 Z1367 27) u59 59),Z2425,Z3904⟩,⟨(R u27 (R u15 Z531 15) 27),(R u27 Z1571 27),(R u120 Z2888 120),Z4022⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R Z3261 u128 128),Z4140⟩,⟨(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3615,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1484 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3931⟩,⟨(R (R Z670 u69 69) u79 79),Z1644,(R u121 Z2936 121),(R Z4047 u60 60)⟩,⟨Z936,(R u101 Z1940 101),Z3339,Z936⟩,⟨Z1182,(R u108 (R u106 Z2263 106) 108),Z3719,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1205 u56 56),(R u108 Z2274 108),Z3746⟩,⟨Z403,Z1501,(R Z2616 u59 59),Z3939⟩,⟨Z698,(R Z1657 u128 128),(R u121 Z2941 121),Z4067⟩,⟨(R u27 Z954 27),(R u37 Z1961 37),Z3412,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1239 27) 57),(R u106 Z2361 106),Z3821⟩,⟨Z476,Z1533,(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨(R u15 Z778 15),Z1765,(R u121 Z3132 121),Z4090⟩,⟨(R Z1040 u116 116),Z2026,Z3500,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z127 65),Z1326,Z2388,Z3881⟩,⟨(R u15 Z517 15),(R u15 Z1556 15),(R Z2830 u56 56),Z4008⟩,⟨Z815,Z1818,(R (R Z3210 u122 122) u128 128),Z4126⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),Z3564,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,Z1435,(R Z2457 u44 44),Z3917⟩,⟨(R Z587 u44 44),(R (R Z1602 u79 79) u91 91),(R (R u120 Z2909 120) u128 128),(R Z4031 u60 60)⟩,⟨Z897,Z1905,Z3319,(R Z4156 u60 60)⟩,⟨(R u21 Z1143 21),Z2222,Z3620,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1216,(R u101 Z2304 101),Z3758⟩,⟨(R u1 Z411 1),Z1511,(R Z2641 u116 116),Z3944⟩,⟨Z720,(R u37 (R u1 Z1677 1) 37),(R u121 Z3026 121),Z4073⟩,⟨Z969,(R u101 Z1985 101),Z3434,Z969⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1251 27) 57),(R u106 Z2368 106),Z3840⟩,⟨(R u106 Z492 106),Z1539,(R u120 (R u114 Z2790 114) 120),Z3988⟩,⟨(R u15 Z782 15),Z1774,(R u121 Z3144 121),Z4099⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),Z3510,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z146,(R Z1338 u122 122),(R u15 Z2392 15),Z3895⟩,⟨Z521,(R u27 Z1560 27),(R u120 Z2840 120),Z4014⟩,⟨Z820,(R Z1844 u44 44),(R (R Z3234 u59 59) u64 64),Z4131⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2156 106) 108),Z3572,(R u85 Z1108 85)⟩⟩,⟨⟨Z191,Z1439,(R u108 Z2468 108),Z3922⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u57 Z2924 57),Z4036⟩,⟨(R u114 Z922 114),(R u37 Z1910 37),Z3325,Z4161⟩,⟨(R u85 Z1157 85),(R u108 (R u106 Z2253 106) 108),Z3663,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),Z2325,Z3763⟩,⟨(R u65 Z449 65),Z1515,(R Z2645 u116 116),Z3949⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1703 65) 101),(R u121 Z3037 121),Z4078⟩,⟨(R Z988 u91 91),(R u101 Z1995 101),Z3445,(R Z988 u91 91)⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u106 Z2373 106),Z3868⟩,⟨(R u106 Z501 106),Z1543,(R u120 Z2794 120),Z3994⟩,⟨(R u15 Z787 15),Z1797,(R (R Z3180 u58 58) u64 64),Z4104⟩,⟨(R u85 Z1068 85),(R u120 Z2056 120),Z3519,(R u85 Z1068 85)⟩⟩,⟨⟨Z155,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2411,Z3900⟩,⟨(R u27 Z528 27),(R u27 (R u15 Z1565 15) 27),Z2850,Z4019⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1867 u116 116),(R Z3258 u128 128),Z4136⟩,⟨(R u85 Z1112 85),Z2170,Z3578,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1445 u91 91),(R u114 Z2586 114),Z3927⟩,⟨(R u15 Z622 15),Z1633,(R u57 Z2928 57),Z4041⟩,⟨(R u114 Z928 114),(R u101 Z1934 101),Z3333,(R u114 Z928 114)⟩,⟨(R u85 Z1170 85),(R u108 (R u106 Z2260 106) 108),Z3670,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1226 120),Z2343,Z3791⟩,⟨Z465,Z1527,(R u37 (R u21 Z2720 21) 37),Z3955⟩,⟨(R u15 Z748 15),(R u114 (R u106 Z1752 106) 114),(R u57 Z3106 57),Z4084⟩,⟨(R Z1014 u28 28),(R u101 Z2000 101),Z3467,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1312 u28 28) u58 58),Z2383,Z3876⟩,⟨Z506,Z1547,Z2823,Z4000⟩,⟨Z794,Z1810,(R (R Z3205 u122 122) u128 128),(R Z4111 u60 60)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3545,(R u21 Z1077 21)⟩⟩,⟨⟨Z160,Z1431,(R Z2430 u79 79),Z3905⟩,⟨(R u27 Z532 27),(R u27 (R u15 Z1572 15) 27),(R u120 Z2889 120),Z4024⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R Z3262 u128 128),Z4148⟩,⟨(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3616,(R u21 Z1131 21)⟩⟩,⟨⟨Z336,(R u85 Z1490 85),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3933⟩,⟨Z671,Z1653,(R u121 Z2937 121),Z4048⟩,⟨(R u27 Z941 27),(R u101 Z1941 101),Z3341,(R u27 Z941 27)⟩,⟨Z1187,(R u108 (R u106 Z2264 106) 108),Z3721,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1206 u56 56),Z2276,Z3747⟩,⟨Z404,Z1503,(R Z2618 u59 59),Z3941⟩,⟨Z717,(R Z1658 u128 128),(R u121 Z2942 121),Z4069⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),Z3417,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1242 57),(R u106 Z2362 106),Z3823⟩,⟨(R Z481 u42 42),Z1536,Z2753,Z3983⟩,⟨(R u15 Z779 15),Z1770,(R u121 Z3137 121),Z4093⟩,⟨(R Z1041 u116 116),Z2029,Z3501,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),Z1331,(R u15 Z2389 15),Z3883⟩,⟨(R u27 (R u15 Z518 15) 27),Z1557,(R u120 Z2837 120),(R Z4011 u60 60)⟩,⟨Z817,Z1837,Z3211,Z4127⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3566,(R u85 Z1104 85)⟩⟩,⟨⟨Z179,Z1436,(R (R Z2458 u44 44) u64 64),Z3918⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1604 u79 79) u91 91),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4032⟩,⟨(R Z906 u50 50),(R u37 Z1907 37),Z3321,(R Z4157 u60 60)⟩,⟨(R u21 Z1144 21),(R u108 (R u106 Z2250 106) 108),Z3654,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1217 120),(R u101 Z2311 101),Z3759⟩,⟨Z429,Z1512,(R Z2642 u116 116),Z3946⟩,⟨Z722,(R u37 (R u1 Z1678 1) 37),(R u121 Z3027 121),Z4074⟩,⟨Z972,(R u101 Z1986 101),Z3436,Z972⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2370,Z3854⟩,⟨(R u106 Z495 106),Z1540,(R u120 (R u114 Z2791 114) 120),Z3991⟩,⟨(R u15 Z783 15),Z1775,(R u121 Z3150 121),Z4100⟩,⟨(R u85 Z1060 85),(R u120 Z2049 120),Z3512,(R u85 Z1060 85)⟩⟩,⟨⟨Z149,(R Z1339 u122 122),Z2394,Z3896⟩,⟨(R u27 Z522 27),(R u15 Z1561 15),(R u120 Z2841 120),Z4015⟩,⟨Z823,(R u108 Z1849 108),(R (R Z3236 u59 59) u64 64),Z4132⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2158 106) 108),Z3574,(R u85 Z1109 85)⟩⟩,⟨⟨Z284,Z1440,(R Z2485 u128 128),Z3923⟩,⟨Z612,(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z4037⟩,⟨(R u114 Z924 114),(R u37 Z1913 37),Z3327,(R Z4165 u60 60)⟩,⟨(R u85 Z1159 85),(R u108 Z2255 108),Z3665,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,Z2329,Z3764⟩,⟨Z459,Z1516,Z2657,Z3951⟩,⟨(R u15 Z744 15),(R u101 (R u65 Z1704 65) 101),(R u121 Z3039 121),Z4079⟩,⟨Z989,(R u101 Z1996 101),Z3458,Z989⟩⟩,⟨⟨(R u1 Z91 1),(R Z1309 u28 28),(R u106 Z2374 106),Z3873⟩,⟨(R u106 Z503 106),Z1544,(R u114 Z2796 114),Z3997⟩,⟨Z789,Z1798,(R (R Z3181 u58 58) u64 64),Z4105⟩,⟨(R u85 Z1073 85),(R u120 Z2057 120),Z3521,(R u85 Z1073 85)⟩⟩,⟨⟨Z156,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2416,Z3901⟩,⟨(R u27 (R u15 Z529 15) 27),(R u27 Z1566 27),Z2851,Z4020⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),(R Z3259 u128 128),(R Z4138 u60 60)⟩,⟨Z1128,(R (R Z2191 u44 44) u59 59),Z3579,Z1128⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1475 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3928⟩,⟨(R Z643 u5 5),Z1637,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4043⟩,⟨(R u114 Z929 114),(R u101 Z1936 101),Z3335,(R u114 Z929 114)⟩,⟨(R u85 Z1171 85),(R u108 (R u106 Z2261 106) 108),Z3716,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1227 120),Z2344,Z3792⟩,⟨Z470,Z1529,(R u101 (R u85 Z2736 85) 101),(R Z3958 u60 60)⟩,⟨(R u15 Z749 15),(R u106 Z1753 106),(R u57 Z3111 57),Z4085⟩,⟨Z1020,Z2011,Z3488,Z1020⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1314 u28 28) u58 58),Z2385,Z3878⟩,⟨(R u15 Z513 15),Z1550,Z2824,Z4003⟩,⟨Z795,Z1813,(R (R Z3206 u122 122) u128 128),Z4112⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3546,(R u21 Z1078 21)⟩⟩,⟨⟨Z161,Z1432,Z2435,Z3906⟩,⟨(R (R Z564 u79 79) u91 91),Z1583,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4025⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z3263,(R Z4151 u60 60)⟩,⟨(R u21 Z1132 21),(R Z2196 u59 59),Z3617,(R u21 Z1132 21)⟩⟩,⟨⟨Z378,(R u85 Z1493 85),Z2594,Z3935⟩,⟨Z678,(R Z1654 u128 128),(R u121 Z2938 121),Z4049⟩,⟨Z943,Z1958,Z3384,Z943⟩,⟨Z1193,(R u108 (R u106 Z2265 106) 108),Z3722,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,(R u37 Z2278 37),Z3749⟩,⟨Z405,Z1504,(R Z2620 u59 59),Z3942⟩,⟨Z718,Z1659,(R u121 Z2943 121),Z4070⟩,⟨Z959,(R u37 Z1970 37),Z3432,Z959⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1245 57),(R u106 Z2366 106),Z3825⟩,⟨(R Z484 u42 42),Z1537,Z2773,Z3984⟩,⟨(R u15 Z780 15),Z1771,(R u121 Z3138 121),(R Z4097 u60 60)⟩,⟨(R u21 Z1044 21),(R u120 Z2043 120),Z3505,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u122 122),Z2390,Z3885⟩,⟨(R u15 Z519 15),(R u27 Z1558 27),(R u120 Z2838 120),(R Z4012 u60 60)⟩,⟨Z818,(R Z1840 u44 44),(R (R Z3232 u59 59) u64 64),Z4128⟩,⟨(R u85 Z1106 85),(R u108 (R u106 Z2145 106) 108),Z3569,(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1437,(R (R Z2460 u44 44) u64 64),Z3920⟩,⟨(R (R Z589 u28 28) u44 44),Z1606,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4033⟩,⟨(R Z908 u50 50),(R u37 Z1908 37),Z3322,Z4158⟩,⟨(R u21 Z1145 21),(R u108 (R u106 Z2251 106) 108),Z3656,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1218 120),(R u101 Z2317 101),Z3760⟩,⟨(R u65 Z434 65),Z1513,(R Z2643 u116 116),Z3947⟩,⟨Z723,(R u101 (R u65 Z1692 65) 101),(R u121 Z3028 121),(R Z4076 u60 60)⟩,⟨Z981,(R u101 Z1987 101),Z3437,Z981⟩⟩,⟨⟨Z87,(R u121 Z1271 121),Z2371,Z3861⟩,⟨Z497,Z1541,(R u120 (R u114 Z2792 114) 120),Z3992⟩,⟨(R u15 Z784 15),Z1782,Z3158,Z4101⟩,⟨(R u85 Z1062 85),(R u120 Z2051 120),Z3514,(R u85 Z1062 85)⟩⟩,⟨⟨Z150,(R Z1340 u122 122),(R u15 Z2395 15),Z3898⟩,⟨(R u27 (R u15 Z524 15) 27),Z1562,(R u120 Z2842 120),Z4016⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z1855 108),(R Z3237 u59 59),Z4134⟩,⟨(R u85 Z1110 85),(R u106 Z2161 106),Z3575,(R u85 Z1110 85)⟩⟩,⟨⟨Z287,(R Z1441 u91 91),(R u121 (R u114 Z2516 114) 121),Z3925⟩,⟨Z618,(R (R Z1631 u28 28) u64 64),(R u57 Z2926 57),Z4038⟩,⟨(R u114 Z925 114),(R u101 Z1932 101),Z3328,(R Z4166 u60 60)⟩,⟨(R u85 Z1166 85),(R u108 Z2257 108),Z3666,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1223 120),Z2332,Z3784⟩,⟨Z460,Z1518,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨(R u15 Z746 15),Z1712,(R (R (R Z3100 u116 116) u122 122) u128 128),Z4080⟩,⟨Z990,(R u101 Z1997 101),Z3460,Z990⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1310 u28 28) u58 58),Z2379,Z3874⟩,⟨(R u106 Z504 106),Z1545,(R u114 Z2797 114),Z3998⟩,⟨Z790,Z1808,(R Z3183 u58 58),Z4107⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2059,Z3524,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z158,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2420,Z3903⟩,⟨(R u15 Z530 15),(R u27 (R u15 Z1570 15) 27),Z2852,Z4021⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z3260 u128 128),Z4139⟩,⟨Z1129,(R (R Z2193 u44 44) u59 59),Z3614,Z1129⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1478 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3930⟩,⟨Z651,Z1643,(R u121 Z2935 121),Z4044⟩,⟨Z930,(R u101 Z1937 101),Z3337,Z930⟩,⟨Z1180,(R u108 (R u106 Z2262 106) 108),Z3718,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1228 120),Z2345,Z3810⟩,⟨Z471,Z1530,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨(R u15 Z750 15),(R u114 (R u106 Z1755 106) 114),(R u57 Z3112 57),Z4086⟩,⟨(R Z1037 u116 116),Z2016,Z3491,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z117 65),Z1319,(R u15 Z2386 15),Z3879⟩,⟨(R u27 Z515 27),Z1553,Z2826,Z4004⟩,⟨Z796,Z1814,(R (R Z3207 u122 122) u128 128),Z4113⟩,⟨(R u21 Z1080 21),(R u121 (R u106 Z2093 106) 121),Z3550,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,Z1433,Z2444,Z3909⟩,⟨Z565,Z1588,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4027⟩,⟨Z883,(R u101 Z1896 101),Z3317,Z4152⟩,⟨(R u21 Z1133 21),(R u108 Z2201 108),Z3618,(R u21 Z1133 21)⟩⟩,⟨⟨Z400,Z1496,Z2613,(R Z3937 u60 60)⟩,⟨Z694,(R Z1655 u128 128),(R u121 Z2939 121),Z4065⟩,⟨(R u27 Z944 27),(R u37 Z1959 37),Z3395,(R u27 Z944 27)⟩,⟨Z1199,(R u108 Z2266 108),Z3724,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

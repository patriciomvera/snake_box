import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2612989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 123159664394326) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 16846135515)) (node (node (lf 110512261111943) (lf 3293515) (lf 110512261111943) (lf 110512261111943)) (lf 876603) (lf 127008023044231) (lf 123710025195735)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 5436465223) (lf 1925347)) (node (node (lf 153933305790472) (lf 117659019165736) (lf 153933305790472) (lf 153933305790472)) (lf 136901614182553) (lf 1531274456545656852) (lf 8523833435))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171377) (lf 68725987057749)) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 12101532530700077006856) (lf 193520556802128)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 16040845519) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 15772057652) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026781) (lf 1540278906820018198) (lf 139105067180221))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1543577607) (lf 1543577607)) (lf 10847144907794593103878) (lf 1859779) (lf 121510733455517)) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 647245) (lf 1892579)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 14027448465) (lf 9372022478413690945710)) (node (node (lf 10478164998020038557708) (lf 13422362691) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 139101174472891) (lf 119311441764505) (lf 140203773386943))) (node (node (node (lf 40133852209159) (lf 3522881) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331929608) (lf 1630279) (lf 53332690034775)) (node (node (lf 6493974569610265067656) (lf 3359091) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 5838659603) (lf 13422362659) (lf 5838659603) (lf 5838659603)) (lf 12416622745) (lf 6107619411) (lf 2056419)) (node (node (lf 8117414155484147122316) (lf 116561655005256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697948) (lf 136903761928345) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 16644751446) (lf 123705863905425) (lf 123705863905425)) (lf 1581121) (lf 14967070875)) (node (node (lf 92919001325701) (lf 3178833) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 1646665) (lf 140202833862863)) (node (node (lf 15944596496403) (lf 92368640737296) (lf 15944596496403) (lf 15944596496403)) (lf 12953460881) (lf 6375989319) (lf 1639370194860736556)) (node (node (lf 88520954929289) (lf 16644374568) (lf 88520954929289) (lf 88520954929289)) (lf 4094124059) (lf 121510599237781) (lf 16980598971))) (node (node (node (lf 10000343173) (lf 3457321) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 16913358972) (lf 95119098552453) (lf 95119098552453)) (lf 869299194305118368) (lf 68725987057693)) (node (node (lf 9887797121270329483268) (lf 3490139) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 119311039013063) (lf 123710025179297)) (node (node (lf 83418980732527781374738436) (lf 116558433779736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125476) (lf 53331750412361) (lf 13503516619794991923246)) (node (node (lf 6107144219) (lf 12885450816) (lf 6107144219) (lf 6107144219)) (lf 35738221977645) (lf 122610110881991) (lf 139105000063164))) (node (node (node (lf 10134560903) (lf 3473717) (lf 10134560903) (lf 10134560903)) (lf 15503532199) (lf 11953832472922519257092) (lf 123709890928797)) (node (node (lf 3154255887) (lf 3506535) (lf 3154255887) (lf 3154255887)) (lf 16040468655) (lf 1679555) (lf 15906414757)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (lf 12819308695) (lf 15101206733) (lf 15973843120)) (node (node (lf 86322065875085) (lf 14362001475) (lf 86322065875085) (lf 86322065875085)) (lf 106115557138605) (lf 136903762043081) (lf 140203706269886))) (node (node (node (lf 40133852209157) (lf 3293509) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222823) (lf 47833655336967) (lf 69825498701911)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 7315496973) (lf 130857387704486)) (node (node (lf 10268893319) (lf 15435874339) (lf 10268893319) (lf 10268893319)) (lf 16711688377) (lf 14295916691) (lf 1859763)) (node (node (lf 6375858203) (lf 13422649416) (lf 6375858203) (lf 6375858203)) (lf 1564735) (lf 9150562459341049888920) (lf 3178761)))) (node (node (node (node (lf 106662426886276) (lf 3391773) (lf 106662426886276) (lf 106662426886276)) (node (lf 1008894837687255184) (lf 15033262176) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1441187619047702576) (lf 1810525)) (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 44535120453641) (lf 1144037465621479630)) (node (node (lf 46731190509587) (lf 117657408552976) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 100949364644900102929432590) (lf 16980484301)) (node (node (lf 101715631349897) (lf 12080144436) (lf 101715631349897) (lf 101715631349897)) (lf 12685107355) (lf 990910679573217428) (lf 9372081034554964132026))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 17047683198) (lf 12148121765) (lf 12148121765)) (lf 1597507) (lf 68725718491165)) (node (node (lf 112709673787525) (lf 3342685) (lf 112709673787525) (lf 112709673787525)) (lf 1433647) (lf 119310502109321) (lf 123709622460577)) (node (node (lf 99516339626131) (lf 10201423896) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 53331750395921) (lf 16040911023)) (node (node (lf 120409073885339) (lf 117660629778496) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311917) (lf 999917878962176198) (lf 2089087))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 14295834821) (lf 139103053717709)) (node (node (lf 96216999387271) (lf 3244397) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 1794255) (lf 129757540286628)) (node (node (lf 7822230220957683957892) (lf 10469859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819161239) (lf 123709085524113) (lf 15839396016)) (node (node (lf 121506840682645) (lf 15435874371) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472877) (lf 136904298930389) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173604) (lf 118211393167559) (lf 8523620447)) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 14027432077) (lf 57731273269289)) (node (node (lf 14429642887) (lf 16912449571) (lf 14429642887) (lf 14429642887)) (lf 106115288703145) (lf 8043744303020015894674) (lf 2039992)) (node (node (lf 6375858191) (lf 117661971955796) (lf 6375858191) (lf 6375858191)) (lf 69823350956079) (lf 6376104027) (lf 3211535)))) (node (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 139653010145376) (lf 319523) (lf 319523)) (lf 106115691421873) (lf 68725718605909)) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 46731190542357) (lf 85772107743256) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 14027448463) (lf 16980484269)) (node (node (lf 7969714099905612644488) (lf 117659824472116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845856923) (lf 1761367) (lf 1711436586065559612))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 811075) (lf 123709890978005)) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 936859236700815496) (lf 1013431976714698912)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 1286173) (lf 15772155968) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 999917328870719638) (lf 1720444884831944766))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 117111747289221) (lf 8265136760400524181660)) (node (node (lf 44533509398537) (lf 3285391) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 5436448837) (lf 13208364209916567371846)) (node (node (lf 47830433718291) (lf 11274616867) (lf 47830433718291) (lf 47830433718291)) (lf 104465954029718) (lf 1728595) (lf 811091)) (node (node (lf 103914386137229) (lf 2031811) (lf 103914386137229) (lf 103914386137229)) (lf 139100905971869) (lf 136903762026649) (lf 3293443))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 118210990497927) (lf 69825364418639)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 15906611405) (lf 876643)) (node (node (lf 1261021641035644936) (lf 11274838056) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 1288081174635397134) (lf 15772319828) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 12953575611) (lf 6376087579) (lf 3522833))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 17114325179) (lf 14832853147)) (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 7896134315035445444742) (lf 140202833862875)) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 6376005711) (lf 2056427)) (node (node (lf 153933305774088) (lf 123156577386536) (lf 153933305774088) (lf 153933305774088)) (lf 9150449853405299277976) (lf 121510599237843) (lf 8523833403))) (node (node (node (lf 2483200005) (lf 3375401) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902597) (lf 2031723) (lf 29139809902597) (lf 29139809902597)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 24740152582149) (lf 3490135) (lf 24740152582149) (lf 24740152582149)) (lf 12684992677) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 14966972559) (lf 69826438291503)) (node (node (lf 1269787) (lf 16644472884) (lf 1269787) (lf 1269787)) (lf 68723839311931) (lf 1540282755446259734) (lf 139105067049149))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (lf 11745435815) (lf 1613893) (lf 139103053766813)) (node (node (lf 918828892453732493) (lf 3408231) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 745551) (lf 15906660549)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163456660) (lf 123709085556937) (lf 16040960209)) (node (node (lf 88521223397525) (lf 13423370312) (lf 88521223397525) (lf 88521223397525)) (lf 103916399665309) (lf 123709622509769) (lf 140204511707358))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331913224) (lf 47834058006599) (lf 69825498701915)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 7315497029) (lf 127008828350631)) (node (node (lf 5838659591) (lf 14227767331) (lf 5838659591) (lf 5838659591)) (lf 16711622837) (lf 5839151123) (lf 2056403)) (node (node (lf 8117414157133615890572) (lf 117661166649416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401632412) (lf 9150593986187843240136) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 138552827412566) (lf 123708011454617) (lf 123708011454617)) (lf 1441187619047702576) (lf 14698569883)) (node (node (lf 110511187370117) (lf 3211601) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 7449731143) (lf 2072813)) (node (node (lf 88520954912905) (lf 138549740404776) (lf 88520954912905) (lf 88520954912905)) (lf 4228341787) (lf 119311307415701) (lf 17114816731))) (node (node (node (lf 11074084997) (lf 3506473) (lf 11074084997) (lf 11074084997)) (node (lf 11611218085) (lf 17046683755) (lf 11611218085) (lf 11611218085)) (lf 869299194305052832) (lf 68725718556749)) (node (node (lf 9887797121271134789636) (lf 3178845) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 114912455614601) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125460) (lf 53331750412305) (lf 13503584176538449985582)) (node (node (lf 10404369013426366930962) (lf 13087801408) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977629) (lf 122610110881943) (lf 139104999932092))) (node (node (node (lf 11208302727) (lf 3506485) (lf 11208302727) (lf 11208302727)) (lf 11745419399) (lf 11953868503918561476612) (lf 139103322218701)) (node (node (lf 5301739535) (lf 3539303) (lf 5301739535) (lf 5301739535)) (lf 12819226791) (lf 1794253) (lf 15839543492)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416508055) (lf 123709085556881) (lf 130857723101360)) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (lf 106115557138589) (lf 119311441666201) (lf 1148555359906676926))) (node (node (node (lf 40134925950981) (lf 3342661) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 56629748359175) (lf 6510338135)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 14027432133) (lf 127008761233574)) (node (node (lf 118207768879239) (lf 876579) (lf 118207768879239) (lf 118207768879239)) (lf 12416524441) (lf 14698602707) (lf 1728691)) (node (node (lf 4228046863) (lf 16644636744) (lf 4228046863) (lf 4228046863)) (lf 4362592315) (lf 9150593986187843141784) (lf 3178765)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 1008911880453062808) (lf 15772418144) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 175926223028272) (lf 53332555817045)) (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 57729796874309) (lf 1144036915530088654)) (node (node (lf 46732801122323) (lf 123154966773776) (lf 46732801122323) (lf 46732801122323)) (lf 11289668610479358230546) (lf 14027448519) (lf 16980484269)) (node (node (lf 119309428072601) (lf 13087703092) (lf 119309428072601) (lf 119309428072601)) (lf 16845873339) (lf 972894631594852500) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 139654889193596) (lf 11611185285) (lf 11611185285)) (lf 565315) (lf 105180088500219139439820828)) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 119311039013001) (lf 1013431976714764496)) (node (node (lf 117108525670547) (lf 15771828248) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 53331750363153) (lf 17114718415)) (node (node (lf 119857237680274) (lf 123158187999296) (lf 119857237680274) (lf 119857237680274)) (lf 68723839311901) (lf 999917878962176150) (lf 69826438225983))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 117111478853765) (lf 121510330736797)) (node (node (lf 113811198713999) (lf 3309933) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 1794243) (lf 15839297700)) (node (node (lf 7822230220957885309060) (lf 16644276252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465954128038) (lf 14027399313) (lf 1007715)) (node (node (lf 103914654638221) (lf 15436636262) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472861) (lf 123709622493337) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (lf 828755251310133384) (lf 127007486189767) (lf 69825364451415)) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (lf 12953460911) (lf 14832738501) (lf 1621353597059530792)) (node (node (lf 963853893275631750) (lf 17046683683) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288703129) (lf 1744981) (lf 16711876792)) (node (node (lf 1288081172219478030) (lf 123159530176596) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 8523358271) (lf 6241869907) (lf 3326223)))) (node (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 15435915366) (lf 417827) (lf 417827)) (lf 106115691421857) (lf 51133398294557)) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 99135754491495030974873608) (lf 193520556818524)) (node (node (lf 29138736029701) (lf 10200834072) (lf 29138736029701) (lf 29138736029701)) (lf 1532083) (lf 14966972615) (lf 15906480301)) (node (node (lf 7969822190145161576596) (lf 123157382692916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9224227824150620029082) (lf 52232641372183) (lf 14020088513050138345532))) (node (node (node (lf 7231862348606289805445) (lf 3440943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 25841275035655) (lf 1614019) (lf 139103322218715)) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 972888033719779464) (lf 1013431976446263456)) (node (node (lf 117108525703317) (lf 10469269532) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 14027448521) (lf 140203773452463)) (node (node (lf 51129237069845) (lf 16644571200) (lf 51129237069845) (lf 51129237069845)) (lf 95509714816837451367415836) (lf 123709622509781) (lf 1720444884026638398))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 13758931077) (lf 9298167940976811278492)) (node (node (lf 10035389073414974177288) (lf 3309935) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 35737416622121) (lf 6241787981) (lf 13208364209916567371814)) (node (node (lf 1677910023) (lf 12080021539) (lf 1677910023) (lf 1677910023)) (lf 104465551376534) (lf 5839167571) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 16912449603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 136904298930377) (lf 3326211))) (node (node (node (lf 110510650499207) (lf 3195211) (lf 110510650499207) (lf 110510650499207)) (lf 368675) (lf 127007083520135) (lf 6376054863)) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 14832738445) (lf 1007723)) (node (node (lf 1261021641035644936) (lf 13087604776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288604825) (lf 1531274456545771540) (lf 8523849851)) (node (node (lf 88521223381137) (lf 16644735060) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117051) (lf 104576584825608357357961242) (lf 3522835))))) (node (node (node (node (node (lf 1106053) (lf 3473689) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 14362173526) (lf 123708011454621) (lf 123708011454621)) (lf 17114325167) (lf 14967070931)) (node (node (lf 92918464454789) (lf 3359055) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 8486430125394151096454) (lf 123710025162959)) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460905) (lf 7449747535) (lf 1941613)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 119311307530437) (lf 17114833147))) (node (node (node (lf 4630814725) (lf 3408169) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 2031851) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 24740957921293) (lf 3539287) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 119310502125765) (lf 123710025212065)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 16040714383) (lf 61029808201775)) (node (node (lf 1946378259) (lf 138550545711156) (lf 1946378259) (lf 1946378259)) (lf 33539064504349) (lf 119311441748167) (lf 139104127525053))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 918828892453707908) (lf 3424615) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 12175328519692063703106) (lf 15906660517)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 12416606375) (lf 14027432137) (lf 15906513073)) (node (node (lf 103914654638235) (lf 14227767363) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021045) (lf 136904298930391) (lf 140204511707326))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335525) (lf 56630151028807) (lf 6510338139)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 5167947789) (lf 131407143297191)) (node (node (lf 10268893331) (lf 14362001443) (lf 10268893331) (lf 10268893331)) (lf 12953526441) (lf 14430150867) (lf 2056371)) (node (node (lf 4228079639) (lf 123158724870216) (lf 4228079639) (lf 4228079639)) (lf 9298010295745849426076) (lf 8265118743802991411352) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 139652339056726) (lf 123708011454609) (lf 123708011454609)) (lf 1441187619047702576) (lf 16846119067)) (node (node (lf 110512261111941) (lf 3293521) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 40136939708425) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 109960827043856) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 7449862223) (lf 1941709)) (node (node (lf 119307280490633) (lf 139649252048936) (lf 119307280490633) (lf 119307280490633)) (lf 94905178124558541550665754) (lf 121510330671253) (lf 17114816699))) (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (node (lf 12148088997) (lf 17047576702) (lf 12148088997) (lf 12148088997)) (lf 869299194036617376) (lf 51132995575837)) (node (node (lf 86321394720901) (lf 3277149) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 119310502125705) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 53331750395977) (lf 17114718439)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 119311441649815) (lf 1139548160517701820))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (lf 15503581351) (lf 117111747322053) (lf 123709890863261)) (node (node (lf 5301985295) (lf 3342697) (lf 5301985295) (lf 5301985295)) (lf 11745419407) (lf 1925325) (lf 15839543460)) (node (node (lf 7822122132367603810436) (lf 123155772080156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819259559) (lf 14027432081) (lf 130857723101360)) (node (node (lf 88521223348365) (lf 15033172035) (lf 88521223348365) (lf 88521223348365)) (lf 139101174472885) (lf 136903762043033) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3375433) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 14832771277) (lf 130857387475110)) (node (node (lf 14429659287) (lf 1925155) (lf 14429659287) (lf 14429659287)) (lf 16711622825) (lf 14430134419) (lf 137454121795762)) (node (node (lf 6375530511) (lf 138551887888456) (lf 6375530511) (lf 6375530511)) (lf 69823350956091) (lf 9150593986187708924056) (lf 3244301)))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 872488965) (lf 872488965)) (node (lf 1008911880453062800) (lf 16644833376) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 175926223011888) (lf 68725987057755)) (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 44535120437257) (lf 1843297)) (node (node (lf 15944596496389) (lf 16644177936) (lf 15944596496389) (lf 15944596496389)) (lf 1482931) (lf 14966989007) (lf 15906480301)) (node (node (lf 119309428007049) (lf 109963242962996) (lf 119309428007049) (lf 119309428007049)) (lf 16845889723) (lf 990909030104334484) (lf 1711436586065690716))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (lf 12148056197) (lf 581699) (lf 105181121531399715726917660)) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 972891882211819716) (lf 8302034753247350751392)) (node (node (lf 117110136283283) (lf 16644243480) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 119859250954395) (lf 126456722931776) (lf 119859250954395) (lf 119859250954395)) (lf 33538661785629) (lf 972895731106496662) (lf 1720444884832075870))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 13490495621) (lf 139103053717661)) (node (node (lf 113261375774854) (lf 3211631) (lf 113261375774854) (lf 113261375774854)) (lf 16040452239) (lf 1053962173398220994) (lf 1892455)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 104465954128022) (lf 15101206673) (lf 1007699)) (node (node (lf 121506840682637) (lf 1597547) (lf 121506840682637) (lf 121506840682637)) (lf 103915996946589) (lf 136903762026697) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828759099802173576) (lf 113812943986823) (lf 6376087639)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702673) (lf 15906480325) (lf 893035)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 51132995510293) (lf 16711876792)) (node (node (lf 1288081174635429910) (lf 126458065109076) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 8523341883) (lf 6241869851) (lf 3408145)))) (node (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 811043) (lf 16644882534) (lf 811043) (lf 811043)) (lf 106115691389105) (lf 68725718605853)) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 12101532526851584983048) (lf 1585320401457348688)) (node (node (lf 46730922074117) (lf 92369177608216) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 16040714439) (lf 139104127393965)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 1540282755446358086) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 1630403) (lf 123709890977949)) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 972891882211819656) (lf 1013430876934635680)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163571348) (lf 15101206735) (lf 131407143362735)) (node (node (lf 33537050976269) (lf 138551351017536) (lf 33537050976269) (lf 33537050976269)) (lf 106115557187765) (lf 119311441764553) (lf 14093884496544365527102))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 13745036271623) (lf 13745036271623)) (lf 89464347790445215167578120) (lf 14295801989) (lf 9298154428528259072156)) (node (node (lf 10035389090457605750792) (lf 3342703) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 26941189333009) (lf 7315529805) (lf 13208337187768711561254)) (node (node (lf 5838675991) (lf 12885426211) (lf 5838675991) (lf 5838675991)) (lf 12953526453) (lf 6107603027) (lf 679987)) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084401006900703232156) (lf 123709622395033) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3244363) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 127008023109831) (lf 8523604055)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 8707854109071898083468) (lf 1941739)) (node (node (lf 153933305790484) (lf 109962437656616) (lf 153933305790484) (lf 153933305790484)) (lf 136902151184553) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 106113677893785) (lf 138552693194836) (lf 106113677893785) (lf 106113677893785)) (lf 12953575599) (lf 14967087323) (lf 3178773))))) (node (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 15772336214) (lf 106113677861009) (lf 106113677861009)) (lf 1144019871287689390) (lf 16846151899)) (node (node (lf 110510650499205) (lf 3457359) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 5436465167) (lf 68726792233005)) (node (node (lf 119307280507029) (lf 11275165736) (lf 119307280507029) (lf 119307280507029)) (lf 4228358203) (lf 121510599237829) (lf 16980599003))) (node (node (node (lf 9463472261) (lf 3424553) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 16912449643) (lf 99517413531813) (lf 99517413531813)) (lf 869299194305118384) (lf 53332555702301)) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 1712209) (lf 69826438094895)) (node (node (lf 3959660571) (lf 139650057355316) (lf 3959660571) (lf 3959660571)) (lf 68723570860085) (lf 119311441748119) (lf 139105000063196))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9597689991) (lf 9597689991)) (lf 11342766215) (lf 46734143692805) (lf 139103322218709)) (node (node (lf 1140973575) (lf 3457383) (lf 1140973575) (lf 1140973575)) (lf 11879702671) (lf 1695949) (lf 15235326117)) (node (node (lf 117110136348821) (lf 109961632350236) (lf 117110136348821) (lf 117110136348821)) (lf 12819308711) (lf 114912724066449) (lf 15973843152)) (node (node (lf 121506840682651) (lf 14228676692) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 123709622509721) (lf 140204511576254))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 7315628109) (lf 130857387704518)) (node (node (lf 118207768879251) (lf 15033172003) (lf 118207768879251) (lf 118207768879251)) (lf 12953526425) (lf 14698586323) (lf 1859795)) (node (node (lf 6375563287) (lf 126457259802696) (lf 6375563287) (lf 6375563287)) (lf 9298023808193998979228) (lf 9150593986187843240088) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3326235) (lf 1597587) (lf 1597587)) (node (lf 864779649611399312) (lf 126458870415456) (lf 864779649611399312) (lf 864779649611399312)) (lf 175926223028284) (lf 9224371956933029675162)) (node (node (lf 92919001391241) (lf 3342673) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 57729796874311) (lf 1008928926708973774)) (node (node (lf 29139004465171) (lf 116557896908816) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 7449731087) (lf 1941677)) (node (node (lf 119309428007061) (lf 105565196386356) (lf 119309428007061) (lf 119309428007061)) (lf 12819341499) (lf 990910679573217476) (lf 16846119099))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 16913465468) (lf 11342749829) (lf 11342749829)) (lf 869298094524989600) (lf 68725718556701)) (node (node (lf 95117487743109) (lf 3293533) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 119311039013061) (lf 123709890961569)) (node (node (lf 117108257235091) (lf 126454038577176) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 44535388905489) (lf 16040911055)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 122609976533143) (lf 139104060407996))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (lf 15503515783) (lf 13758963909) (lf 139103322218653)) (node (node (lf 9961593105863934074886) (lf 3178861) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452263) (lf 1695939) (lf 15168209060)) (node (node (lf 7822230220957885309074) (lf 126454307012636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819259543) (lf 15101206729) (lf 15973613744)) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (lf 106115557073053) (lf 123709622493385) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 56630687883271) (lf 6510338127)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 15906513101) (lf 1071983720075411622)) (node (node (lf 14429642899) (lf 2031651) (lf 14429642899) (lf 14429642899)) (lf 16711622809) (lf 14698569875) (lf 2040024)) (node (node (lf 6375858199) (lf 139651399532616) (lf 6375858199) (lf 6375858199)) (lf 4362592303) (lf 1794139) (lf 3293453)))) (node (node (node (node (lf 1409359877) (lf 3522845) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 138553498501216) (lf 303139) (lf 303139)) (lf 106115691421881) (lf 53332555816989)) (node (node (lf 6198790635083801870468) (lf 3490133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 12101532530700077023300) (lf 1585320401457348688)) (node (node (lf 29139004497941) (lf 139647641436176) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 16040730831) (lf 16980484301)) (node (node (lf 6789122479188201341064) (lf 116560312827956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824091) (lf 990910679573102740) (lf 1711436586065690684))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 810742502202318980) (lf 680003) (lf 105181121517887267174711324)) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (lf 3288719375) (lf 7969930299079227113608) (lf 1013431976714764448)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 101716973625493) (lf 12396644407632502292496) (lf 16040714415)) (node (node (lf 119859250946194) (lf 12885778496) (lf 119859250946194) (lf 119859250946194)) (lf 68723570810925) (lf 999917878962077846) (lf 1720444884832075838))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (lf 57727112224777) (lf 14295867589) (lf 139103053652125)) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 1679437) (lf 61029942616103)) (node (node (lf 1677910035) (lf 139648446742556) (lf 1677910035) (lf 1677910035)) (lf 101167016493206) (lf 8265082710607389065360) (lf 1007667)) (node (node (lf 121508719763613) (lf 2031683) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971885) (lf 119311307448473) (lf 3260675))) (node (node (node (lf 84122371432583) (lf 3539273) (lf 84122371432583) (lf 84122371432583)) (lf 828759099802157192) (lf 127008023060679) (lf 8523604059)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 13758931085) (lf 909419)) (node (node (lf 13745439023113) (lf 105564391079976) (lf 13745439023113) (lf 13745439023113)) (lf 101716973658265) (lf 1531274456545771588) (lf 16711876792)) (node (node (lf 1288081174635429902) (lf 14227955796) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 8523341871) (lf 6376087635) (lf 3457297)))) (node (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 53332555767885)) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 12101532530700077023240) (lf 193520556818512)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 13893165199) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 12080472116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026805) (lf 1540282755446358038) (lf 139105067180253))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1006706695) (lf 1006706695)) (lf 56627600613383) (lf 1728707) (lf 139103053766869)) (node (node (lf 774704907479523460) (lf 3539297) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468943) (lf 972891882211803272) (lf 1859683)) (node (node (lf 117108257235077) (lf 98966515908636) (lf 117108257235077) (lf 117108257235077)) (lf 828761849185206420) (lf 123709085573265) (lf 140203773255855)) (node (node (lf 10478164998020038606868) (lf 139650862661696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187741) (lf 136903762043093) (lf 140204578824415))) (node (node (node (lf 22541666164743) (lf 3506497) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 97317584773257) (lf 3482023) (lf 97317584773257) (lf 97317584773257)) (lf 35737416622097) (lf 5436448781) (lf 13208364209916567142438)) (node (node (lf 47830433718279) (lf 548899) (lf 47830433718279) (lf 47830433718279)) (lf 12416622761) (lf 5704933395) (lf 1666398938913718322)) (node (node (lf 8117414157133615939732) (lf 17047249022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697964) (lf 136904298930329) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 3260747) (lf 110511187370119) (lf 110511187370119)) (lf 876591) (lf 118211393151111) (lf 8523604047)) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (lf 12953460909) (lf 1695823) (lf 1958123)) (node (node (lf 1261021641035644936) (lf 116559507521576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184537) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 123705863938201) (lf 139652204838996) (lf 123705863938201) (lf 123705863938201)) (lf 17114341567) (lf 14832853203) (lf 3375385))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x167251ac4670b39 0x254a51bc46d0cce 0xe741d587ad0caa 0x200c47288b89473) (w 0xd5251ec69b1477 0x1dec3dc4a3f862a 0x290e2ad859e9483 0x291615182a503b5)) (q (w 0x291e3ca87550aed 0xfee1fd84010519 0x168a524c7550f71 0x292e3ff87e71136) (w 0x293e3358a4d8302 0x168a060c4f70181 0x47c1954a518cd6 0x295634685b094a7))) (q (q (w 0x21b452bc8f91135 0x296e47788ec94b3 0x297e3ca8a5d916e 0x13cc0f04a618d36) (w 0x1da43744a6389ee 0x299e116834094cb 0x1e9a534c7630f85 0x29b63c38a6b8e16)) (q (w 0x7740f18391036d 0x29c652b87fe94df 0x1bc0c08a738b3e 0x29de3ae859e94eb) (w 0x164401b81330021 0x1d8c2c84a798b1e 0x29f63c287a694f7 0x23da53fc55b0af5)))) (q (q (q (w 0x2a0e4758a8191f2 0x1dec33e87990f72 0x1a1423885b6950b 0x5242298592950f) (w 0x2a2e08b832a9513 0x2942546c75d0756 0xe044bb4a8f82ba 0x29f44d34a919376)) (q (w 0x1c2c4d24a93934a 0x26542ea8996952b 0x17544d74a979346 0x278254cc9bb135a) (w 0x27ea54dc5d90bc2 0x2a6e54d89eb0bae 0x24d449385d51251 0x177c4f24a9d9536))) (q (q (w 0x17744f54a9f8bc2 0x24b254fca9f142a 0x2a7c49a89270bb6 0x204647788109543) (w 0x2242551c7850f55 0x15e4552c89b11f2 0x204a553c55b0b3a 0xc9c0e0884711ca)) (q (w 0x2aa64778858864f 0x21ea1bfc37f1521 0xdec4c44aab91d2 0x2a8a1bfca9106fe) (w 0x23e445a4a91879a 0x1a7c557c8f7155b 0x1674552857c9563 0x1f9c470875e9567))))) (q (q (q (q (w 0xddc1bc89888ebf 0x2ad6472884691c3 0x2ade46388df1141 0x22dc55cc8ef1125) (w 0x156c34c85791577 0x2af638586ca8af3 0x22ea556caad1135 0x2b0642f8abf917a)) (q (w 0x2aa44224ac38d3e 0x2b1e55f869c958b 0x24d2564c4770b69 0xdfc48e892106fa) (w 0x2b3647288949597 0x7042bf8acf9026 0x2b4e3aa87b495a3 0x1a6256ac8f30f31))) (q (q (w 0x11342c74ad79576 0x25d41c089a295b3 0x1e143d448e191c2 0x2b7623c85b695b7) (w 0x23aa56fc8f910ad 0x2ad41984ae191f2 0xa32571c40b10b6 0x17844d14ae585ee)) (q (w 0x11342cb4ae7932a 0x2bae2a786bc95d3 0x2bb64bf814112e9 0x2bbe4d1814113f5) (w 0x1ea2578c70b0f5d 0x1f8c40a4af38eca 0x20dc4598880902b 0xa3257ac283098a)))) (q (q (q (w 0x2be637f8af78e6a 0x4257dc24706ad 0x89c1a14afd88f2 0x2c061e687aa95ff) (w 0x20e614187dd1071 0xd62581c5650b21 0xf643d54b05848e 0x2c263c4828c960f)) (q (w 0x1352585c6550b21 0xa32586c6410ca6 0x23bc4224b0f853a 0x27664ec80109623) (w 0x195c589c7110f5d 0x2c5e45e884a962b 0x15f41968b19912e 0x172c2f08a089637))) (q (q (w 0x27ac2e689e2963b 0x2aec3504b1d963a 0x2c861ec833c963f 0xa32591c24306b1) (w 0x2b7c47b4b258806 0x1052594c413164f 0x2c7c2c04b2b958a 0x2cb645e8896963f)) (q (w 0x2b7257ec43d15f9 0x23e44604add8d02 0x2cc63c087b8965f 0xd5a599c70b0e8d) (w 0x192c3594b358ed6 0x2ce632184d4966f 0xa0a59dc75d0af9 0x14743a04837906e)))))) (q (q (q (q (q (w 0x17f427984d4967b 0x2cfe35d86bd0a36 0x183e2b781af0c1d 0x1d425a0c3050859) (w 0x7025a1c71305f6 0xc545904b458c52 0x7f41e9842e9643 0x2d2655a88f0968f)) (q (w 0x18a41dc87990656 0x2c3453c4b4b822e 0x2c365a4879894f3 0x165a5a6c6290f31) (w 0x44329844d028a 0x29e42b3856909aa 0x2d3e3298ae894f3 0x1e5a5a8c4510b25))) (q (q (w 0x13bc3654a839506 0xd8c48f4b5389d6 0xb0c2124b5586de 0x2aa44764b578596) (w 0x20925adc40f16b3 0x6825aec84511de 0x239442d4b5f826e 0x11443674b61904e)) (q (w 0x1db25b2c21f16c7 0x2c3449b4b678f1e 0x41c30886510662 0x12fa5b4c5930b1e) (w 0x2db62268b6b8a8a 0x2db45b7c02b16c5 0xd8c3ba4b718baa 0x2da25bac5d516e7)))) (q (q (q (w 0x442b4876d0ef2 0x24841d58b6516e2 0x10f42268369068a 0x247c2ea877500b2) (w 0x2da63ae832a96cb 0x1f8444d88470b3a 0x1e6447588f10fce 0xee431481070cd2)) (q (w 0x1e2c49b85911272 0x159c3bc87870c02 0x2dde1a2876c96e3 0x2d9426a856716e2) (w 0x29e448c8b75123e 0x11cc2ea892b0eea 0x164230843d08ee 0x167253cc9330dc6))) (q (q (w 0x19a434d4b658cd6 0x131455588d496e3 0x87c3664aab8e52 0x227e472889e96eb) (w 0xfcc2094b7991fa 0x2df61f98a4896f7 0x1f9c44d88f70b3a 0x1d3c16c8b7b10ae)) (q (w 0x239443848f78cd2 0x127c5bfc8b910e3 0x1f225c1c69f1703 0x23dc49c8b85868e) (w 0x2e1e3c287c291ef 0x23de47b83691241 0x1f4a5c4c0711209 0xc4198b8b91c6))))) (q (q (q (q (w 0x2e3e1eb828c971b 0x2e3a5c8c8e5104d 0xfcc5204b8f878a 0xc5c5887c9727) (w 0xe543c84b8b898a 0x2e5618e876d06aa 0x1e6252fca5f0d2d 0x1e625cbc7df11da)) (q (w 0x2e6e3508b9994ba 0x1dc25cec315067d 0x120c289851b11ee 0x29e43b785bf1256) (w 0x1b9402c8461087a 0x29e6334859c91ef 0x21ba5cfc7050d95 0x1b325d0c89311de))) (q (q (w 0x8c419d4ba38e2e 0xf1c1ed828c974b 0x2ce632b8b38974f 0x1ee25d4c2cd01a9) (w 0x19c434f8bab955e 0x1f743ed4bad87e6 0x1f7618c81048fb7 0x13143f588e710f1)) (q (w 0x2ec618d876c975f 0x1672451c8bd1145 0x11225d9c7e71136 0x21e45dac7cf10ca) (w 0xc6c1464bb7898a 0x1f9c45a869a9773 0x2ef62ce8bbb9136 0x1b3a5dfc6210ab6)))) (q (q (q (w 0x15ea5e0c329043e 0xa325e1c623024a 0x1e1c3c484d50e3a 0x2ce45d387af0f56) (w 0x2f16499824d1673 0x1dec5e3cb9f0f29 0x12945e289370c42 0x10f43b785e508e6)) (q (w 0x23ac2cc86e30d2a 0x1f9c4488bc31232 0x1184334859d1136 0x2f2647b89290ab6) (w 0x2f245e5cb550ee1 0x24dc59c89189793 0x2f3649983ad0756 0x1a825e7c77b0f31))) (q (q (w 0x18843ca8bd194ba 0x1c1426a8787126e 0x1d3c3a4852709de 0x24da5e9c7791266) (w 0x188c3108919178a 0x24da5e2c43d0d42 0xa843cb828d0f12 0x2f1429387470e0a)) (q (w 0x1f7c3f188ed1176 0xb6420a885910be 0x24a449986e517a6 0xda44908bcd11ee) (w 0x10f423e8bcb049a 0x1dc41a2876d0ef2 0x2f24495876f0b4a 0x10a245dc9390dc6))))))) (q (q (q (q (q (q (w 0x16a45c24bc587f2 0x24ac5e4c76f0ee2 0x2ecc4754bcd8ab6 0x16a43bc892b0f32) (w 0xd1c3e487c50cbe 0x2d544908461075a 0x22ec5e6862106d2 0x1dbc37288f71252)) (q (w 0x2b0420748f78ee2 0xd1c3e24bb38d36 0x24da5e6c7850ee2 0x1b9445d8bcd11ee) (w 0x23de55d869a9177 0x103a5e6cb5b0f31 0x2f4e1958ac5958a 0x1d24289871509a9))) (q (q (w 0x1a6a5eac43d0e9e 0x2f1c47687df116e 0x2e6434d4bc78c42 0x17942528bc697af) (w 0x197c3bc876f0b52 0x1a541a387c90f8a 0xa843a34bc78ae6 0x2eec5474bd98e9e)) (q (w 0x1b945e3877097b7 0x146c5c24bc78dc6 0x1dbc3b885d50906 0x2e1602c843d13e2) (w 0x1dba5eec5a90f85 0x2e125efc7c90b52 0x16fc3b74b859792 0x146c3c5868e97c3)))) (q (q (q (w 0x1d3a5f1c7c90f8a 0xd1c3b84be58952 0x1b9434a859917c6 0x2f9e3c6828c97c7) (w 0x1b945e38be31709 0x2f1e5ac8796970b 0x2fa61d68be3882a 0xda41b189b11332)) (q (w 0x1d3c3a382d90e0a 0x175424185130ef6 0x16421e8a0d13e2 0x2a3a5f5c76f0dca) (w 0x293a5f6c7e71136 0x2fbe0398a4f82ba 0x11845f8ca9912ee 0xb6420a4bf38ede))) (q (q (w 0x1c145f14bf58e9e 0x1d3c5f1c74705b2 0x2f925fbc6e50a26 0x2fdc24184a917c6) (w 0x16421e8a97075a 0x2fbc4ba4be38dca 0x2fa4382874697ef 0x2fe416c874e97f3)) (q (w 0x1224241851317ee 0x1dec1b18bf317c6 0xda402c8461087a 0x2f8e372876f17d6) (w 0x27ba43ac8bd10e9 0x26344ff85d517de 0x2fac3b7846117c6 0x149c5d64be38492))))) (q (q (q (q (w 0x2dd41944beb8e9e 0x1c1442c87df108a 0x2fce1d68be9082a 0xaac0c1810703c1) (w 0x1f7c14688010166 0x23b43c7860d0c02 0x1c14277879709aa 0xb9c3a78749121e)) (q (w 0x2d2c4a48bf305b2 0x2022487c3ad13f2 0x2d2e0c188098fca 0x9625f5c77b17d5) (w 0x200c41381830646 0xb6420a885b0fc2 0x265c1d6890f17d6 0x9341a283630eda))) (q (q (w 0x1b8c3728239087a 0x9244bf80730ef6 0xda44d7432393c2 0x2f842d289ff0646) (w 0x1dbc5f1847708fa 0xc8e3b88b851176 0x23c2413c119127d 0x1e542c0890f959a)) (q (w 0x1b3436787050886 0x2fae3aa857a97c7 0x23c444b8bf38f32 0x211c42587e10fc6) (w 0x1f543e9800297ef 0x1f5610f8be28fa7 0x2fdc19583310eae 0x15ea5fcc621075a)))) (q (q (q (w 0x23c43ae87e1112a 0x2fee5fb87990656 0x60a5fec3690ee1 0x30063ef8bff9002) (w 0x1b8c5fc8bfd137d 0xc8c45d811f170a 0x300e5fe89b097f3 0x22443f3889b14f2)) (q (w 0x1884230875d0af6 0x1c1410f86d2980b 0x211c3ea832c980f 0x2e7c3ca88f10fc2) (w 0x29e23f0c77b0c42 0x211e2ad857b154a 0x225c2c084430fc1 0x1f54196884b0fc6))) (q (q (w 0xeb43718477180a 0x1f56310877b17f6 0x1a543f0c5e50edd 0x47c5fc87d50ae6) (w 0xa323eac3231176 0x13bc38784d50f1e 0x1b2a3f1c74f0e92 0xc40f084d509f2)) (q (w 0xe643c78039006a 0x1f8c14e828d046e 0xd144dc89410eda 0x1694126877106d2) (w 0x1b9421e876f17c6 0x109a3f1c47d0dc6 0x1f8a44bc2cb0586 0xee41d6839d0642)))))) (q (q (q (q (q (w 0x2fe4310877b17f6 0xc8c45d8249023e 0x1d742bd47d58faa 0x211444987e3865a) (w 0x28f651e8182973f 0x1e425fcc3630ee1 0x268411b84cb050e 0xd141b1845f0eda)) (q (w 0x1c1436686cb0072 0x26863c9877b0f2a 0x2684602c363134d 0x2686310857311da) (w 0x3014604c6710d35 0x26843ef88b70c42 0x15cc3b785e50b4a 0x9243ea84890d2a))) (q (q (w 0x10f43718b850646 0x19a45ed49a18ee2 0x11844ca84771332 0x1b40c04bdb8c42) (w 0x301660287709817 0x1dc4602836317b5 0x2e1419187d51342 0x13ac22f43239176)) (q (w 0x15ac5b347d58072 0x1c3414684d51343 0x2fea5c2c6fd0e1e 0x1d2a5edc11f075a) (w 0xb642094c0d8e0a 0x1f3c4678708981f 0x1d2a608c4c510f2 0x2ee41aa4c138a4e)))) (q (q (q (w 0xd345c24c15849a 0x1bf4387824d182a 0x132c2668b94869b 0x1b3401c801108be) (w 0x16021a6c34d0d96 0xc5419d44cd820e 0xc6c1ca876c972b 0x305e126828d182a)) (q (w 0x2132416c7e51059 0x2e3414147e58fca 0x2e363828794909b 0x2e7260cc2311729) (w 0x2fdc1954c1b86c6 0x47c60fc757183b 0x25d45edcbdb075a 0x20cc1414c2192ee))) (q (q (w 0x308e039849c9067 0xa3243ec87d0989 0xf0c1464c25877a 0x26e44a08c2787aa) (w 0x30ae3aa87989853 0x1f7c44988ed0aee 0x1e145ee876e985b 0xa343c48bb097bb)) (q (w 0x30be3a78bd90586 0x2f263728bc91465 0x2002618c70b0d99 0x1b2a619c84511de) (w 0x30c4617870b0faa 0x1dbc5ee85a5145a 0x1b8c372843d1792 0x8da3eac4770ae6))))) (q (q (q (q (w 0x1ebc19a8bc98546 0x1b2c01c845f09e6 0x2dda5eec2650ae6 0x1bf438b84d50f0e) (w 0x16943b8843d17ba 0x11f423b86e30ede 0x224c59d832c96ef 0x30d63ef8bdd908a)) (q (w 0x27261bc0350679 0xa8c19e4c398056 0x30f61188c169877 0x21ca61fc11f0659) (w 0x3106402887391be 0x1352413c11f104d 0x2b40f14ba39746 0x31161b18b949887))) (q (q (w 0x104a623c7190f59 0x1bc4844c4990b6 0x28ec3504c4b80e6 0x2e8a627c183189b) (w 0xd8c51f4ba38f0e 0x314e38c86cc98a3 0x13b45ea829f0f5d 0x2e8a62ac71d185e)) (q (w 0x10f41a2876d0e06 0x2e8e23e86e30ee2 0x2e8e5d185a50edd 0x2e8a62bc7570f71) (w 0x2ae44004b7796ee 0x316630f85769747 0x1f3e3e787cd0005 0x2f7410f8b850d99)))) (q (q (q (w 0x1b2a62dc11f087a 0x1f7c62d8443170a 0x269408f81831002 0x1cc21e8363068a) (w 0x16b42d2834c970b 0x9344c58b850eea 0x1b8c02c843d0492 0x1f543d8847d0ae6)) (q (w 0xc8c5bb847713da 0x3dc61e434d9176 0xcf401a801101f6 0xd8c18a86e3188a) (w 0x16b621e80591452 0xe4c62881010ed9 0x8c4008828d071e 0x12942d686cf046a))) (q (q (w 0xd8c18a87750bca 0x16434a843d049a 0x28a41a685730dc6 0x1f5646f88288b5b) (w 0x1f245194829900a 0x11842ce8a790cbe 0x2ed43e64a298dca 0x56430f87cd8006)) (q (w 0x5f4039805f00ce 0x1ffc5cf8bdd0306 0x226c44e87e70fbe 0x9241a3898b1452) (w 0x47c2ad89db12e2 0x28a653885a08fcf 0x110c2be8bed1121 0x156c37184610d9e)))))))) (q (q (q (q (q (q (q (w 0x26943f3821f023e 0x22ec1a68a0b0b5a 0x1f9e2308a8e8b5b 0x1a6a2d6c5ad0ee1) (w 0x19a45df4b778c46 0x2e7e0aa85a2970b 0x5f25dac70317cd 0x2f762bd8bbf9746)) (q (w 0x30fa5f3cba30af5 0x16b25f6c2170436 0x47c42345ad8646 0x316e0f7869a987b) (w 0x216c401c8e51005 0x317e18d839a98bb 0x2eee3348bbb14f1 0x224a630c7850f89))) (q (q (w 0x1b945994aa99552 0x16b43b785e50952 0xd3634a8573069a 0x120a2d6c15d02f9) (w 0x10f44f88c638baa 0x319e289874e98cb 0x1dbc21e8be50906 0x2f9637280590b32)) (q (w 0x2cca634c0690305 0x10f42418c6b8a26 0x226a636c0590b32 0xeac53c841515be) (w 0x2ce461789490ab2 0x12a454b89f913fe 0x31b424484730baa 0xd343718461087a)))) (q (q (q (w 0xd1c63083630ede 0xb643728771049a 0x22ec2308bf117ca 0x12a6124876f069a) (w 0x226e23b85d513e1 0x1e2426a8c550519 0x11f42d2876d0f0e 0x1a5421e89f90bca)) (q (w 0xd161a286e30dca 0xd142df8c6b18c9 0x16412684a91136 0x1dc43b7834d0dca) (w 0x12621a2c77106d2 0xfcc20744a98886 0x226e3358a0c8b4b 0x1b3a56fc5d50ee9))) (q (q (w 0xc8c4fe4b3988ba 0x2fc608d818297cb 0xd361a2834d17c9 0x1a7a5f2c0b301cd) (w 0x1d5c3cc4c2f8cd6 0x21144768c558656 0x216420747df8fbe 0x201c58b832a908b)) (q (w 0x168c556869e91db 0x31066208180962f 0x12fa632c45d0b2d 0x11442c74c6b88a2) (w 0x31be0f7840e98db 0x27b41b68bef1315 0x11cc19187711416 0xd1445d846108fa))))) (q (q (q (q (w 0x1dbc5f08c628647 0x2d2c45f4345887a 0x23cc4258c549177 0xd3419183449697) (w 0xdbc3ba432380b2 0x1a821a6c5d9068b 0x188c4234bef9582 0x49460e4c63824a)) (q (w 0x2b141944c1d8772 0x31c61dc8bd6958b 0x1db2639c5650b65 0x16721cbc399072e) (w 0x19ac5de4399913e 0xe461c883de98eb 0x1dd263bc2e70829 0xf246124c7986f2))) (q (q (w 0x31ee11a833e984b 0xf861f0828707cd 0xc8c1f3c36f0ee1 0x129438d86ca8647) (w 0x146c3b784d50906 0x1f24381878b176a 0x9341a38bdf0f8a 0x1b943718059087a)) (q (w 0x300444944a58ee2 0x3006221857d17bf 0x87c1988b5d04b1 0x28cc1d68c010d9e) (w 0x1d3c3a382d90e16 0x1cc4ff811f137e 0x156c289898d13de 0x176c506848313fe)))) (q (q (q (w 0xda43b785c50ba2 0x9245fc89a70ee2 0xf9c25289391432 0x1b8c02c843d0472) (w 0x164a252c3230dca 0x18bc60e46e38aca 0x19f41f987b896bb 0x307648787989803)) (q (w 0xee4092862f14fe 0x1d3c277874898fb 0x32062df877498ff 0x1dda641c07304c1) (w 0x1d4c3de47778bb6 0x19f42d14c858db2 0x1d6436c4c8788ce 0x29fa645c5a11913))) (q (q (w 0x1dca646c1190c5e 0x1da43684c8f8b8a 0x307660e857a9923 0x32563bd8c938c5e) (w 0x2bd264bc62f0af5 0x1dca64cc1a70352 0xa1c2034c9b8ba2 0x1b043754c9d850a)) (q (w 0x1c0028172993f 0x328e39d828c9943 0x16c25d0cba10941 0x30dc6224ca58d0a) (w 0x1a042d84c37862a 0x15b42da4ca78ad6 0x5bc4ec4ca982de 0xffc34387c69957)))))) (q (q (q (q (q (w 0x16e435485b4995b 0x32c633e8a30995f 0x32ce5218aa50af5 0x2436039806d1219) (w 0x32d61df83cf0519 0x23025f3cbe702f5 0xd5a460c6d915c2 0x2762570c05700b2)) (q (w 0xcf45ca80f7006a 0x1c8c57a4cb7862a 0x1d6436e4cb98e42 0x32f652c849c9977) (w 0x94265fc6c10dd1 0x1dac59a83550596 0x29fc55285a09983 0x10b2552c55b08ce))) (q (q (w 0xff465a4cc385e6 0x2f12662c42d085e 0xbfc179828d196a 0x150c35e4bc5998a) (w 0x243c3cd4cc78c96 0x8601080a89993 0x1aea463c8df118d 0x1ada665c53d0d0a)) (q (w 0x2d7a666c6810c7a 0x32464c4ccf8116 0x31c064884c99a3 0x7d40fc81a7034a) (w 0x335623086ee99a7 0x335e0cf80290335 0x10b266cc6110b2d 0xbfc1464cdb8586)))) (q (q (q (w 0x10a421783f907fa 0x337e126835299bb 0xa32670c54f0e9d 0x110c25b4ce387f2) (w 0x339e1ff835299cb 0x31ca674c6af0b65 0x1c7c3734ceb8b76 0x33be38286d099db)) (q (w 0x2c3a678c70b0f51 0x1343754b0f858a 0x33d60a0859299e7 0x10b267bc7690675) (w 0x159467a4cf98592 0x1f6e3ed800299f7 0x6fc0e080a51931 0x325664a8a3099fb))) (q (q (w 0x309267fc2a10da1 0x336c1a94d0185e6 0x93c1ab4cdb87fa 0x10b41fe8c249a07) (w 0x119c36f4d05885e 0x34261c784069a0f 0x6fa685c54f0ea1 0x2274409859d03ce)) (q (w 0x224c44a88ef11ca 0x22561f98a849127 0xf8a592c4051649 0x1c7c3e24d0d8516) (w 0x344616783529a1f 0x344e3c284050f8a 0xc5451f82cb06ad 0x345e59387ba9a2b))))) (q (q (q (q (w 0x34663c48d150519 0x342651f8d151a11 0xcfa68dc70d0e99 0x1a1c2d94c3b9876) (w 0x2aa655484109a3b 0x1db2672cce513d5 0x18bc44a4d1f8726 0x218c4304d218766)) (q (w 0x240c691c41110c3 0x349e16183589a4b 0x167a694cb25147d 0x34ae33e8c0116f2) (w 0x342419e4d2d8ef6 0xa9c3d74d09862a 0x34c61ff8a3e9a5f 0x2e3a699c4670939))) (q (q (w 0x1f12689c3151a26 0x153c25e4d35976a 0x2c002814c9a6f 0x34ee02a83529a73) (w 0x1642462c8e51189 0x113c36548e58c8e 0xb245da4d3d8e1a 0xf441e0828c9a7f)) (q (w 0x33b62308cec9a83 0xf926a1c125192d 0x31821f2c2850516 0x1f126a2cd410592) (w 0x1b043734d478eca 0xff4693842c9a93 0x32ce2ad8cb29a4f 0xe6647e867d0731)))) (q (q (q (w 0xfcc3bd8d251801 0x206e431881a9a4b 0x1eda541ca831481 0x11ec69b4d4b8ef6) (w 0x353e3bd8c009a9b 0x1f243e387351769 0x353c1f98b289aa3 0x34146808cdc9aa7)) (q (w 0xf2417f842e9a03 0x35563b086d09a0b 0x19f45204d578f4e 0x30601980c09ab3) (w 0x1e425d4c0511751 0x1bfc3a047038e06 0x121e21e84868e83 0x120a242c43d0909))) (q (q (w 0x10fc2b84483887a 0x117e21d845e8ae3 0x2cf23c8c5c3150d 0xd746984a878dfe) (w 0x33ee2e08cfa967b 0x902384c6f50e11 0x86c18942418432 0x112e219844a8627)) (q (w 0x1caa224c4330891 0x1bdc394472b8dee 0x89610b82248e53 0x1dd261bc363186d) (w 0x5746434d318b92 0x2cfe21d8b3e990f 0x31c25eac28917a9 0x1bdc65c4c718c52))))))) (q (q (q (q (q (q (w 0x1f663ec80029973 0xa3e8c7d10005 0x1fec07a40038fae 0x1f5e417828281eb) (w 0xa0a3fdc8310505 0x20ec1604283906a 0xc4e42083128583 0xe32417c84f0719)) (q (w 0x21e4262438d90a2 0x20d643d84c49063 0x131241dc87f0989 0x220c26248419102) (w 0x213e4428510898b 0x17ea288c8870a21 0x22a42fd4851914e 0x206647c88188bf7))) (q (q (w 0x213a417c8f9105d 0x23bc1c6484f91f2 0x21464778850871b 0x14423fbc8df0fed) (w 0x22f4403451191be 0x17ee45e85fa900f 0x1fe240bc863102d 0x218c07a47f990c6)) (q (w 0x1f5e47387d681eb 0x1f42418c8e71061 0x23a43fd47d191d2 0x20d647488348ff7) (w 0x207a40ec8e31039 0x238c433481f91c6 0xe46c800290c7 0x20ea141c8d90505)))) (q (q (q (w 0x22cc3f7483b91b2 0x219e45988688fdf 0x22ba434c8b31119 0x22cc3ec48799166) (w 0x210645988408fb3 0x203a3f9c8550fe5 0x2154410480f90aa 0x133e26780109043)) (q (w 0x4221fc43f0021 0x2754008443b8876 0x10c6218801090ab 0x4221ec43d0021) (w 0x132400844418882 0x134e26980108993 0x4243dc97b0021 0x271c008487f9386))) (q (q (w 0x220e4d580109103 0x42442c9dd0021 0x272c008488793be 0x229e4e98010911b) (w 0x42454c9250021 0x264c00848af939e 0x464a280109167 0x1352007c00f09a9)) (q (w 0x3426a40098012 0x135660a8358801b 0x220a20cc4191a89 0x1e7245ec16902ca) (w 0x164c308876719de 0x1fc6a648d98b2e 0xc44187884c91bf 0xcc4195822311c7))))) (q (q (q (q (w 0x23a62a78c6a91cf 0x24006800f13b1 0x115425f48ef944a 0x59421d48f98a9e) (w 0x5944ec492582d2 0x924375494582d2 0x350c4498aa492f7 0x119c2ad81250772)) (q (w 0x15243a348938c5e 0xaac3d549938e1a 0x270e59283549357 0x271e097813f10f5) (w 0x272e4ca84671339 0x168c2b184690fa5 0x14f435949cf8b3e 0x2c3a4eac68913a7))) (q (q (w 0x9d413983530806 0x2776124872d14ca 0x32c0fa8cd103f1 0x92437449df83f2) (w 0x3346360872d182b 0x10b2677c29f1a7d 0x350420c8d3f8802 0x2cae59583288833)) (q (w 0x10a417882fd19c5 0xff42164ce3885e 0x338c6a082f11a8b 0x106620c842899c7) (w 0x3826a6c52701d5 0x2e2a6adc2c505a2 0x16026aec55f0aba 0x357e0c18ba39746)))) (q (q (q (w 0xcaa6b0c6230232 0x2cee5888ab91676 0x1ebc3d582a11611 0x2fee60f8bfa9613) (w 0x213611e823f1099 0x96a60fc7850f8d 0xa326b1c21f0472 0x2cc26b2c2fd05e2)) (q (w 0x1d8c2da4b318cc6 0x35a608a81829acf 0x1f0a6b5c6650d35 0x96a6b6c71f0cbe) (w 0x245212dc219042e 0x1a6a6b7ca251aca 0x198c5988d71955e 0x198c34d4d738c26))) (q (q (w 0x35aa6bbc6131aeb 0x55c0be4d798c26 0xd745ca4d7b821a 0x2a04524857a9afb) (w 0x1a6c45b88b51572 0x360634588ee9aff 0x360e6308c1f0a42 0x214a6c2c7890f55)) (q (w 0x35d2141c3bb0506 0x13e43d543bb8c2e 0x35d62388a5490a7 0x1eac27c863f11dd) (w 0x2b626c3c78515b6 0x4243ec4ad98ca2 0x3400788829b13 0x344434d8b8012)))))) (q (q (q (q (q (w 0x3aa6c6ca2d0012 0x3826c7c0ad010e 0xd741aa4d918166 0x36561fa87b89b27) (w 0x365e02f815b0301 0x1ffa6ccc0730301 0x206c0fa4d9b9502 0x18843504d9d9206)) (q (w 0x368637d87949b3f 0x1e626d1c5bd0b21 0x5c46554da58efe 0xad415c87b69957) (w 0x36a608381829b4f 0x14d4444c8311111 0x36b623b85b09b57 0x36be18a835d0679))) (q (q (w 0x36c62b285bd0b65 0xffc21383c91aa1 0x1bd46d04db386ba 0xa4e149879c9b43) (w 0x60a6dac3a31b49 0x1b626dbc067023a 0x36ee2848db98a1a 0x1d3a6dec3cd1b5d)) (q (w 0x6ac0fb4dbf8e5a 0x370e039825e9b83 0x2e526e2c52910f9 0x18da6e3c35d079a) (w 0x1f4c456810d0212 0x368a6e4c87d1076 0x1bdc3da4da38aca 0x1e0c3dc4dcb8df6)))) (q (q (q (w 0xadc0fc4dcd87da 0x1cb43e44dcf856a 0x374e2a9874a9ba3 0x127a6eac5650b29) (w 0x14143da4dd780e6 0x376e336869f1bb3 0x364a6eec3ed081d 0xe421d4d93862a)) (q (w 0x378603981829bbf 0x378e1d183eb081d 0x15ea6e0c2b71b81 0xa4a079c10d01e6) (w 0x16f45644293852e 0x20a41314de58aca 0x1d4c6ed4de78306 0x15940a385949bd3))) (q (q (w 0x37b61f487b89bd7 0x1ca24dcc9b91b15 0xfbc2094d8b91ae 0x37c63c187b69bdf) (w 0x37ce2c984f30cb5 0x2b6a6fac733170d 0x37e61eb8df78e26 0x291a6fdc00f0879)) (q (w 0x1ca26fec4d909ba 0x1c4c1574dff91ba 0x149c25e4e018166 0x381651d81809c07) (w 0x20da6eec3a31bb9 0x1ba2703c2db05c2 0x3542704c731049a 0x36ce1ff8db305fe))))) (q (q (q (q (w 0x3c004800d1119 0xff42134a07940e 0x1282706c35d1c17 0x378a5bfc69f16fe) (w 0x2f3a5accdb516b2 0x1d843e54e0f873a 0x384e65585b29c23 0x385623c81710b69)) (q (w 0x23bc2a2844d096d 0x16c42da868b0092 0x113623c85651aea 0x16e270bc861081d) (w 0x2e043504e198aca 0x387611f86dc9c37 0x110c4048da91ba9 0x36a634f8b7f117e))) (q (q (w 0x103a6e6cdcd15e9 0x60a70fc80310b6 0x2a043dd4e2198ba 0x345e68b84129c47) (w 0x389632b864311dd 0x3542713c7890f59 0xfec69a4e2987f6 0x36ba69ac2ff05e6)) (q (w 0x1ee2715c3cb028e 0x15946d64e2d9502 0x1c7c3da4dad8b7a 0x38c639788ee9c5f) (w 0x38ce29d854511dd 0x1ea25adcb5b179d 0x35c45204e358f12 0x38de71084129ae3)))) (q (q (q (w 0x2e3c71cc7130f51 0x36dc3e94e3b851a 0x9826cbcd971af6 0x1dec5eb4e3d8476) (w 0x377a720c6711c7f 0x1d843744e43801a 0x18a41d98bcc9c8b 0x2f1e5e3840e979b)) (q (w 0x391e33686631081 0x392631181191afd 0x102a725cab90af9 0x3c6c64e4d96c2) (w 0x388c45a4a2d945a 0x15942df85909b1b 0x393e560869a9c47 0x984414c8290301))) (q (q (w 0x394e40181789ca3 0x35fa72ac6210d35 0x14c43504e578c42 0x396e314869a9cb3) (w 0x397617f82f30519 0x1a7a72fc1d10299 0x398e0c18e619476 0x39960a381490021)) (q (w 0x37ea733c309085d 0x39926fdc47108f2 0x200c6244e65826a 0x12f401684b49893) (w 0x39ae09a85929cd3 0x1a6c55dcabb0af5 0x214e4298ada9cdb 0x11e4737c1710b6d))))))))) (q (q (q (q (q (q (q (q (w 0x39ce2b6843e9ce3 0x1ed273ac8091195 0x1ed273bc69b155e 0x2d40f14e798ef6) (w 0x39f639a87c49cf7 0x39fe388865114f9 0x3a0633883f31a2d 0x37ba2c6c58d0681)) (q (w 0x46464b4e8385be 0x36ee6dd869e9d0b 0x234a395c72b0db1 0x3a1e384844910ce) (w 0x3a2628285010db1 0x9c0734dbb9b76 0xb9420a4e8b81d2 0x3a3e337869e9d1b))) (q (q (w 0x16c2748c24306a5 0x1c7c36d4e938d16 0x1b9c25286e89d2b 0x1e5a74bc7b1094b) (w 0x16bc2414e99875a 0x1dca2d7c0570a36 0x14cc34f4e9b8b9a 0x3a401380c49d3b)) (q (w 0x14c434e4e9f81ce 0x3a8e29c86ba9d43 0x13e291804f01a9 0x1eaa752c51b090d) (w 0xffc20c4ea78d4a 0x350472e8d448833 0x66a754ccdd0782 0x1cb469a4eab82da)))) (q (q (q (w 0x3abe02684849d5b 0x1d42679c04b19e5 0x297434e4eb18e1a 0xd5c025819c94bb) (w 0x3ad63aa859e9d67 0x3ade34d8aad0b3d 0x31c275cc16d0b65 0x3af63388ebb8ef6)) (q (w 0x3afe3bd8b9711f5 0x3b0631483b91482 0x1eba761c4e50381 0x1d545eb4ec58e32) (w 0x2ae46a183b91d8f 0x3b26310869b116e 0x16416786e504a1 0x3b363118d7e9d97))) (q (q (w 0x2cd42da4ecf824a 0x2ebc0544ed182da 0x3b4e03f843e975f 0x16cc76ac51b0909) (w 0x34141fd84289daf 0x2f5c3aa8eb69db3 0x2f465e8879c9db7 0x28d276ec65f0f8d)) (q (w 0x8c43664cbb9976 0x149c0744edf8e1e 0x1b9c19186e89dc3 0x3b8e36086cc8647) (w 0x1b2a772ca570b3d 0xb4c6884ee78d82 0x3ba60a48c7a9a23 0x21ea775c5650b69))))) (q (q (q (q (w 0x327a776c149026a 0x34ec6284eef849e 0x1d547724d3b862a 0x3b9634f8bad116a) (w 0x339a778c4670b45 0x3bce126873b1a8e 0x1a6a77ac05504a1 0x18443bc8bab9756)) (q (w 0x1b041914ef78f52 0x5640af87da9df3 0x3bee43e84c5139e 0x1b7277ec2a1084d) (w 0x15942c74ab7956e 0x1f1c6888bb49dff 0x31ea780cb250f92 0xf245d24f038286))) (q (q (w 0x3c162e78c6c974b 0x322e52b8b2f1915 0x127a783c2c304a1 0x191c3d7486d90da) (w 0x3c2e32f8a429e13 0x3062671c20d19c5 0x5c47754c1987aa 0x19842b08eb69e1b)) (q (w 0xa4c20a4f0f8c2a 0x1aea788c3b10527 0x3c562e18f138a9e 0x17de2f885f70af5) (w 0x164278bc6c10ed9 0x5f278cc58f006e 0x2245af4ba39746 0x3c6e08b817c96bf)))) (q (q (q (w 0x3c7608c86230b01 0xcaa5bbc66916ed 0x1cd43e44f1f9632 0x3c8e3358eb69e43) (w 0x3c962a785c30d65 0x3c9e0a284530b2d 0x2d6a794c5550d71 0x1b9a795c3b30c5e)) (q (w 0x8b41a14f2d88e6 0x3cc639687c29e5f 0x29aa05dc0bb14dd 0x1a243e44f338f0a) (w 0x4941954f358e66 0x3ce615382369e6f 0x1eba46cc45111b1 0xf4c3d54f3b87a6))) (q (q (w 0x8b41b883429e7b 0x3cfe32a87ac8687 0x1e147a0c3d10f51 0x14fc35d4f438e32) (w 0x3d1e538817c9e8b 0x3d262d9851b0b69 0xcf27a3cf470b41 0x13cc2c9437586ea)) (q (w 0x37cc2c84f4b8b22 0x3d3617384129be7 0x165a7a7c2050d71 0x15c2d94f518c8a) (w 0x11fc2db4f538b62 0x3d5e58a845e9eab 0x16d27acc5c50edd 0x47c2be4f5b80aa)))))) (q (q (q (q (q (w 0x1b327aec433086e 0x1bc0c04f5f866a 0x15942de8ad89ec3 0x3d8e09d8b0a95b3) (w 0x12fa7b2c5650b82 0x1d8c3d54f678a76 0x150c22784b69ed3 0x1c2c18287509ed7)) (q (w 0x1e4456e800c9edb 0x3dbe34386b295bb 0x38d27b8c5690b21 0xb143a64f738e16) (w 0x3d560b58f549eeb 0x2b7247cc08b11f1 0x1fc0b584791ed6 0x3dae2b48b5095bb))) (q (q (w 0x12d27bbcf1f0af9 0x1d8c3d34f7988a2 0x13ac277858f1ef7 0x3dfe23b86ec9efb) (w 0x3d4a7c0c20b0d75 0xa746294f838ad6 0x3e1e1d683289f0b 0x1eea7c4c56d1591)) (q (w 0x2d40754f8b9562 0x2bc27c7c54d1f1b 0xf646784f9187b2 0x1cb477c4f938f0a) (w 0x3e5e29d874e9f2b 0x3e663a885170e91 0x3de6238853b1ef1 0x6627cdc7370e91)))) (q (q (q (w 0x19ac34d4f9d80fe 0x3e8624285b09f3f 0x2c0e0a085c11605 0x16ca77fc4511dfd) (w 0x1d9c3654fa38ad6 0x3e9e3c28cac9f4b 0x29a27d4c31d06ad 0x3ce43654fab8e5a)) (q (w 0x3eb63b38f398d9e 0x9ca7d7c54f097d 0x4bc7b54fb18492 0x3ace0b48eb29ed7) (w 0x2d9621b843516c9 0xd627d9c3e713ad 0x191c2c74fb587fe 0x3ee612483569f6f))) (q (q (w 0x3b427ddc141067d 0x1a427dec04b009a 0x2a046004fbf8996 0x3f0e3b483569f83) (w 0x2b6a7e0c77b1f81 0x177c1a24efd9dfa 0x3f1e2e683449f8b 0xcfa1a2c5e10689)) (q (w 0x67a7e4c22d025a 0x37d27e5c5dd012a 0xa9411b4df58d12 0x3f3e0d781049f9b) (w 0x8e43704fd18ade 0xd7c1168b9c8dc3 0x3f561d6840e9fa7 0x34004800f1101))))) (q (q (q (q (w 0x120473949f993f2 0xcea739c5b70b66 0x2b927ebc22d062e 0xbbc3a44ae585da) (w 0x3f663d78ba70e62 0x12fc28e804d090d 0x23dc5e14fdb896a 0x17c426248f78c46)) (q (w 0x1cb43764fdd89ce 0x3f862e8876e9fbf 0x3f8e310877b14c1 0xa8c7f2c039046d) (w 0x1d843668fe78d96 0x3fa63858af10f4e 0x39da7f5c6c112f5 0x389a7f6c6210ef6))) (q (q (w 0x1f6a713c28d174e 0x30b27f7c113024e 0x3c4544ff18c42 0x24ce4998009001a) (w 0x3fce2b481350fb9 0xa327facb2518c1 0x1eac3d382ab071e 0xc4013826e9fef)) (q (w 0x238e471832a9ff3 0x2d32749c56b1d25 0x16da5a6c77b0772 0xf7a7fdc16d0b8e) (w 0x3e1a1efc2850516 0x2aa7c3c2170436 0xecc5eb40ab89d2 0x387c0be4ffd8c52)))) (q (q (q (w 0x1cc2338a4e9c3f 0x40061fe8e909fff 0x38da801c4430da5 0x39271bc06d05ce) (w 0x16d20e6c0e9039a 0x2fe44b7500582da 0x85c10c8dc2a00f 0x2bee0b88afa9b87)) (q (w 0x5ca804c6871ff5 0x32fa805c24701fa 0x11dc64f4cbf849a 0x2b4e569859ea01b) (w 0x156c4b185cf18d5 0xb6438f8dd2a01f 0x404603681829ba7 0x314a809cfbd033d))) (q (q (w 0x16f45a850158462 0x1cb463050178aca 0xde61bc8e9aa033 0x1ed280dc4f508bd) (w 0x29fa80ec77b0cd2 0x14cc350501f8c42 0xdc41de8fd6a043 0x30941fd8cc2a047)) (q (w 0x2d42682ced91a0a 0xffc5a04ed98bae 0x1ba428e84829683 0x5a403e8196a04b) (w 0x40a62ec8772a04f 0x3e1c4ae836712de 0x401c4ad8b1112c6 0x1bc7028e9ca057))))))) (q (q (q (q (q (q (w 0x804483815d0cd6 0x17444b3896d178a 0xcb408b893b0ee6 0x401c4ad8b11042e) (w 0x3e1c4ad493b8436 0x2b7c4b0496da00e 0x2c444b6895d1276 0x40b622885949277)) (q (w 0x246c4b1893b12dd 0xda44b7493ba056 0x25b44ae893b2057 0x2afc7cf493b9622) (w 0x3e5e3998f9692db 0x3e563788f9512d1 0x2582817c22f04ed 0x3f842ea89671f2a))) (q (q (w 0x17543b750318ede 0x40c46e189612067 0x374c80e8966a063 0x16c4838553201e) (w 0x370c12f82e712c2 0x209410b821904b6 0x87410d875f11f6 0x1dec3cb87051086)) (q (w 0xeb47c387e511ea 0x31b210bd00712b6 0x376424c42198baa 0x20c422184630cf2) (w 0x1c244b488cf1dce 0x8644b080730de2 0x1c144b5895f04f6 0x17cc2738559042e)))) (q (q (q (w 0x2f3c3af87970c22 0x86c81889730ef6 0x23ec4378825043a 0x1f9447a8843075a) (w 0x256c49d896f1f0e 0xdb44ac8963200e 0x85e815895d12de 0x85c48d836f12dd)) (q (w 0x3a5a10bc96f0ee2 0xc6c1a942198e5a 0x9ee1f3896e84b7 0x1dc2483c36d0ee9) (w 0x1b0410c493b86da 0x25646e186f112d2 0x2fb442487d51276 0x212648d900712b6))) (q (q (w 0x401c4ad884317d9 0x257e2ed876e92bb 0x2cb42bd862112ce 0x21244b08bed1096) (w 0x25743af877b12e6 0x47c2ad821d0436 0x9ec48d900712b6 0x2baa10bc96f042e)) (q (w 0x2542f1427b8bba 0x29aa424c19b032e 0x2cb43bc857b0c22 0x2fb4421884b0ebe) (w 0x1dc41b7891b023e 0x25c42ad821d0436 0x401c4ad896f042e 0x86c7f089628437))))) (q (q (q (q (w 0x25760ae8180843b 0x370a4b5c073100e 0x25ae4b5882b1f2a 0x1c2c575c5871dcd) (w 0x370c37889691fd2 0x17544b08959200e 0x1a6c3088fe892d3 0x19a44b4882b157e)) (q (w 0xdb44ac896b12e6 0x1dbc48d85d512c2 0x258c8038771069a 0x259c10b89710436) (w 0x1d8c2ca4217843a 0x87639a8d408437 0x1af24b3c0950331 0x136c31b49698a2a))) (q (q (w 0x85e10b896e92d7 0x25c62a785cf0d79 0x29e24b9c39d15e1 0x370e6ed85010eaa) (w 0x1a7a3f3c7e71fd5 0x2c642bd4dd38a4e 0x258408f8de09bb3 0x25942e685c91236)) (q (w 0x1dbc803895b042e 0x24ec4ac884b100e 0x2fb47e3891a92b3 0x256c10b896512b2) (w 0x2f844b1491ba00e 0x85e10b89651236 0x3e2248dc62117f5 0x145c3a0495982ce)))) (q (q (q (w 0x117a4adc7490ea2 0x15243a849618072 0x172c56449638e22 0x8242aa86ba92cb) (w 0x15942dd88e49593 0x376e1b3819a97db 0x25ba609c71f1825 0x3ecc4914217842e)) (q (w 0x25be1b18d3a9247 0x3bfa69dcf5d1245 0x175c7b54e978b7a 0x25662e589589dff) (w 0x237a474c5cf11d1 0x13b47be48df8bba 0x23e62ee88f89ebb 0x3f727b5c5bd1ef1))) (q (q (w 0xddc7e44f798dea 0x3e1e1b590269efb 0x214a7c4c63f14d9 0x172c56e48538f0a) (w 0x34061ae8d0095bb 0x3b92226c5bd0899 0x1c0a94ee58cd2 0xc647be414f829e)) (q (w 0x3bce2028ef282a7 0x27626fec62b1bf9 0x371a7bec9890102 0x2c72f4f95844e) (w 0x187c2624e5f800a 0x4546c44fb38c26 0x193c7c84d89842e 0x390e0078e429f23)))))) (q (q (q (q (q (w 0x2e264868b89124d 0x3f2611f805f04bd 0x1d423e6c2170f99 0x401e3898fdd8602) (w 0x15ec58ccb190661 0x1e9c3d48611073a 0x409e27a87aea01f 0x258263cc5d918f1)) (q (w 0x40c6366902b89e6 0x119c2b181590b41 0x1ae42a785e8a06b 0x29c452150378d6e) (w 0x4f445e503982fa 0x1e644878c96917b 0x1b62487c7570eba 0xf5c3d7503b88ce))) (q (q (w 0x173c359503d8e26 0x5642cf503f8a9e 0x192410286bca083 0x542821c54f0b9e) (w 0x2e2a822c00b000a 0x290c2ce815908da 0x119c2d04b8b842e 0x41262b585b8a08f)) (q (w 0x412e2e9820b0341 0x161c01d84fb0185 0x30e338889a8077 0x328a44dcaad0b45) (w 0x1ada37fc6ef0dfe 0x1a1c2dc496992d2 0x152432686b89947 0x299e18a8a66a09b)))) (q (q (q (w 0x329a827c3b10f31 0x19cc3da4ca788ee 0xc3c52950518f02 0x414e3b3859494a7) (w 0x415634f84db0d35 0x3262669c21719a5 0x85c67e4c99842e 0x32e610b8cb899fb)) (q (w 0x2132473c21711cd 0x85c3e7484d842e 0xe10b80028f9f 0x35723e8c2170fa1) (w 0x85c3ed4d5d842e 0x1f4e10b87d28fb7 0x20da3ecc2170fb1 0x85c4ef4837842e))) (q (q (w 0x20e610b883893bf 0x1f5a419c2171065 0x85c3fd47d7842e 0x273e10b89ce8ff7) (w 0x2bd26e6c2171b99 0x85c7034af5842e 0xa0e10b82829c0f 0x37226cbc2171b2d)) (q (w 0x85c77d4dc9842e 0x238e10b88e29df7 0x1d4210bc2171fdd 0x2bd27f7c2d90a4e) (w 0x170450450578a52 0x17644955059926a 0x9d282cd0590b7e 0x416e4ec807d048e))))) (q (q (q (q (w 0x41764f885cd1251 0x417e095813713b1 0xfcc3388c5717a5 0x418e41d88aca0c3) (w 0x10c3ed506592d6 0x6ec08781f503ee 0x10c0fb50678242 0x85c0d5804383ea)) (q (w 0x22ac833896b0226 0x14142628831101e 0x1bdc34d869f20aa 0x217c55f88571032) (w 0x1eec20789d7042f 0x1ee43c18b311482 0x25ae83083f30ce2 0x2bd2833c7d9106d))) (q (q (w 0x4172834cdab05ca 0x1844711505da0b2 0x34ec34d89c9138a 0x295c55c8abf16ca) (w 0x215c42c885f042e 0x4184083896b081e 0x290459887b90f06 0x85e33883f30f76)) (q (w 0x30524b5ca6506ad 0x122c36e4b658d82 0x85c70b8902982b 0x90c146421787e6) (w 0x385e3b2878906ae 0xd401881b703c1 0xa743a55061800e 0x1f3c3f4506b854e)))) (q (q (q (w 0x202c6e0407580ea 0x1fa63ec87d3106e 0x22ba6e0c6691afd 0x284c0078009001a) (w 0x41b63ed84c49427 0x24ce32b86431265 0x1b6a837c2010855 0x5bc2d950718eb6)) (q (w 0x13cc81350738ada 0x1ebc3c38658a04f 0x87463050758f52 0x9d40158270843b) (w 0x41e63b287a6a0ef 0x41ee08f81171291 0x41f610585c70d79 0x41fe63e875716b9))) (q (q (w 0x420615682ab03c5 0xd52841c3611a29 0x42163b5816d06ce 0x18ca639c16d18e5) (w 0x16da455c8311156 0x382843ce73090a 0x42260418d65015e 0x40e2845c2330da5)) (q (w 0xa2c1ee508d82ba 0x56c3e9428b850a 0x42461af8b94a11f 0x424e333866110f9) (w 0x2ee284ac2b90e51 0x2ee61ac89c30486 0x2c44317812518a9 0xd8463d4c5594b6)))))))) (q (q (q (q (q (q (q (w 0x2c943e55097827a 0x3cde1d58f36a133 0x12da84dc44520d9 0x427622985970052) (w 0xe6a84fc1490b29 0x167a850c7610ed2 0x429633e90a382ba 0x120a853c0c31481)) (q (w 0x5b41ab50a9809a 0x67c07b81a0a157 0x42be22f86d2a15b 0x1edc52086771971) (w 0x42ce08f817ea163 0x323a85ac80902fd 0x3bd41aa50b786d2 0x3bd41a950b986a6))) (q (q (w 0x412a77ac3151b26 0x4fc0d0504b827e 0x42f623086eca177 0x2e7a85fc21f2005) (w 0x1bbc5cfc35b08c2 0x430e01b845ea183 0x43163668fe50d95 0xa2638086fd0512)) (q (w 0x3aaa37ec137032d 0x4bc0ce470186ce 0x5b40cf4eab82ce 0x4dc095843ca18f) (w 0x1ae2864c1fb0332 0x176c24150cb8c92 0x159478c50cd8b8a 0x2cd42d950cf8c8e)))) (q (q (q (w 0xe7c1d48838a1a3 0x28d286acfb321a7 0x435e52b8a811492 0xc4442650d990ae) (w 0x18845ed50db861e 0x437e1118328a1bb 0x2bd2870c4550971 0x5541ad50e38762)) (q (w 0x119c65d50e587d2 0x439e039895c9977 0x2932874c64714d5 0x5b41ac50eb82ba) (w 0x43be0398262a1db 0x3abe2da8eaf0331 0x32ea7adc0591eb5 0x121265dca57165e))) (q (q (w 0xc9420a50f180b2 0x2fe41b68288864b 0xeb410b42898ee2 0x43d652b9046a1e7) (w 0xcc287bc6151971 0x1d6481d50f9843e 0x227c46290fb946a 0x43f6334901d11fa)) (q (w 0x2cea87fc6690d2d 0x4ec0cd5101823e 0x393e7278414a207 0x40ea882ce210829) (w 0x1dc0cf5107918a 0x41c2218cd8a213 0x10545b0826299b3 0x442e029848496c3))))) (q (q (q (q (w 0x2892886c035046d 0xd7477a42898512 0x3bd665c87b4944b 0x1ed2887c30f0651) (w 0x233a888c66d0e42 0x213436e48cf8fae 0x444e3ec8e06909b 0x14da88ace070829)) (q (w 0x138435045379112 0x20fa444c52d0942 0xba403480610fa2 0x37c61f68df0a22f) (w 0x21f288ccd971065 0x128288dc6771b2e 0x154435a511d80e6 0x5640af87daa23f))) (q (q (w 0x1dfc1d38796a243 0x448e02b84828eff 0x1a82892c30f0719 0x41c7e951278c3e) (w 0xfc41f68836a253 0x44b60168596a257 0x1b4a897c14518c9 0x15543a644a7894e)) (q (w 0x44ce3a986daa263 0x396237ec0890df9 0x4fc0ce4e598c4a 0x44de016845ea26b) (w 0x44e6741852b15e9 0x2f0a881c1fd2205 0x2ae489dcf370eba 0x49c3e9513d8fca)))) (q (q (q (w 0x17c0af817ea27f 0xa04189875ea283 0x11b46dc42818df6 0x1f4c140887d1716) (w 0x2cbc52b855b0006 0x20ec45686348503 0x98c15982408627 0xd40a6463584be)) (q (w 0x2eda3afcdbd1b8e 0x5fc284801b091a 0x138452185f70b42 0x12362ad857b0afa) (w 0x24006800f1165 0x20ee2a784b48a13 0x2c82456c70b0ea1 0xd5a5c5c13906c2))) (q (q (w 0x3ccc4d34db986c2 0x118c8365143934a 0xd9c7da5145888e 0xd9c1ff8354a28f) (w 0x34661448d18a293 0xd528a5c24f0dd5 0xa328a6c7791bda 0xa241aa83f907fa)) (q (w 0x45461b08936a29f 0x20ca8a9c3151b71 0x41c6de515585ba 0x8841d48330a2af) (w 0x36563c18d94a2b3 0x98a8adc7810989 0x177441d515d852e 0x1e0c1c387b8a2bf)))))) (q (q (q (q (q (w 0x45863968d48870f 0x3fd28b1c1ff04f5 0xa245924ff58512 0x18ac30c887c964b) (w 0x459e592835aa2cb 0x1b4a171c2e322a9 0xe9c88751558e16 0xfac1f78832a21f)) (q (w 0x15f427087cca2d3 0x1844799516b8af6 0xe7487c8d56a2db 0x451287cc70b15e2) (w 0x2bda8a2c44508d2 0xa8c6a88b87071e 0xa243c28cf122aa 0x3c4e2ee8f1295ef))) (q (q (w 0x3f328b7c64f22c5 0xffc60f4fcd8062 0x45ce0b185a0a2e3 0x45d611083b50661) (w 0x1f128bbc3110fb5 0x1cb437451798e5a 0xffc3e3517b8d82 0x11a4031849ca2fb)) (q (w 0x45ce2349172a2ff 0x18ec3258df50a11 0xa244cd89a72286 0x46063b086ca8a13) (w 0x460e4ce8a951dcd 0xa321fdc28907f5 0xa2459f428d8512 0x135614484d4967f)))) (q (q (q (w 0x2e9a60bc289182d 0xa246134ba78512 0x30961448c24984f 0x331265ac2891969) (w 0xa246804cc58512 0x2c3e1448b0e9a03 0x350266ec28919b9 0xa245c74d418512)) (q (w 0x344e1448d12971f 0x270a694c2891a51 0xa244ee49c38512 0x26144800893bb) (w 0x3592584c2891611 0xa240064d658512 0x3e144800e801b 0x38ea69ac2891a69))) (q (q (w 0xa247144e3b8512 0x39761448e5c9c53 0x3ab2682c2891a09 0xa247544ead8512) (w 0x106614484189d53 0x37ea5e2c2891789 0xa247804dfb8512 0x2b761448adc9e03)) (q (w 0x3fda671c28919c5 0xa245724ff78512 0x3f661448fd895cb 0x390a713c2891c4d) (w 0xa2484c4e438512 0x42261449088a133 0x2ee210ec2890439 0xa2470b4bb98512))))) (q (q (q (q (w 0x89614c82248513 0x1b9a459c0091165 0x3c4424e178e5a 0x3c00688a6a30b) (w 0x69407a48a78012 0x461e04a8fae81eb 0x30928c4c73519c1 0x34459518b8486)) (q (w 0x1c3c36648b3801e 0x10928c7c22b231b 0x1c3c369519187fe 0x21ea8cac22b2327) (w 0x2b928cbc009001e 0x4666217842907f2 0xf046a08ae51a89 0x402c1a94d45a332))) (q (q (w 0x2ee4146831b0736 0x466e1d6879ca017 0x46128cec7570651 0x259a8c2c009001a) (w 0xea441b49678bba 0xecc49e519f873e 0x24b408f899aa343 0x46768ce8798a347)) (q (w 0x46962ee80951a6d 0x461a8d3c735171d 0x49448f51878bba 0x2a8a8d4c8271232) (w 0x8b484851ab974e 0x3a428d7c3d9235b 0xc541ea8c29164a 0x2c946138afe9853)))) (q (q (q (w 0x91c6dc4aff880a 0x2542ee819c9b73 0x46ae20291aaa363 0x3fda8d9c7850f8e) (w 0x46de3e391b5880a 0xa32582c1691609 0xc4a8dcc2ef05f6 0x46ee27085f10cf6)) (q (w 0x46b278dc15d1e35 0xf4c8cc51bd8796 0x35128dfc365040a 0xf6479751c18416) (w 0x470e0aa8cb29e5f 0x109c17682f72015 0x14743e142f787fe 0x1a3a805c4870a36))) (q (q (w 0x471660f8c610a42 0x45aa5dccb251771 0xa8c3d751c7804a 0x472e0ae8936a393) (w 0x3d2428c77d10a1 0x12413740f58622 0x1cb417d8748a39b 0x471e8e38330a39f)) (q (w 0xa328cbc00d232d 0x188c4ab51d187f2 0x475618a8fb8a3a7 0x475e7dc876912f5) (w 0x415489085010989 0x19a408e869f1aee 0x57449351d9886a 0xc147ed8ce0a3b7))))))) (q (q (q (q (q (q (w 0x477e8dc8274a3bb 0x3e728e8c3fd23a1 0x111c84d4f9d8bba 0x43408e87daa137) (w 0x478e2198bb6a3c3 0x47965c782c504dd 0x477a8f3c77914d5 0x475c7dc84ad0636)) (q (w 0x14f435c51df8492 0x49c3e99164a3d3 0x47ae2be85770226 0x32f62338cbd0b39) (w 0x29ac8c0c70b2301 0x47be29d8740a3db 0x10aa4b3c1ff12cd 0x8145e251f19cba))) (q (q (w 0x47d632791b2a3e7 0x466466282ed1969 0x33228ccc1fd198b 0x33266a1862f0772) (w 0x24d2812d0250dd5 0x299a8fbc9530232 0x2bfc1a98243184e 0x2c9257fc3151462)) (q (w 0x47e61a9826f053e 0x268a8fdc1551a59 0x44a689491fd9276 0x2afc52191d90b39) (w 0x34a28ecc55b1146 0x24043dc51ff928a 0xd4c52183e91146 0x3424121877b02aa)))) (q (q (q (w 0x2c841e58c27137a 0x480618a833d0f62 0xc5461d914f1a11 0x33161028cc4a407) (w 0x6e41e58c29137d 0x40068008c249853 0xc4a902c15d1a59 0x1eec28785f509c2)) (q (w 0x24040fc81f50afa 0x34b41f9881b1572 0x290c452889d1146 0x275c2ad81551966) (w 0xc5434a867d06ae 0x3392189c2470372 0x149c0bd857d092a 0x227477288091572))) (q (q (w 0x12402b8a43114a 0x1256334855b02aa 0xfa472b91af145d 0x179c334849506b2) (w 0x27641238313142a 0x4e40988143126a 0x44a42cc85731fa6 0x2ddc3118aba8627)) (q (w 0xce48f244958ab6 0x91c6908a2f235a 0x4b44ec807d160a 0xecc6494abb827a) (w 0xfc8364c938ef6 0x1eec00d81a50a1e 0x5ec0fa81f90afa 0x202440d8ab91202))))) (q (q (q (q (w 0x186c452889d1146 0x5746598a430c5a 0x2aec49a867d07e6 0x156c18989531fa6) (w 0x2c9201fc9d72252 0x276412383531832 0xc5457f81310286 0x276201fc03f1462)) (q (w 0x4f409689451b72 0xa02189c3151fa6 0x694274801508de 0x6fc0e085a10f3a) (w 0x19d440b8a5711e6 0x32cc44c8891165a 0x156c3178c9717ce 0x3dc650814c8503))) (q (q (w 0x186e2cc857309d3 0xa04596875315a9 0x2e3c517862f192e 0x5744eb855b073a) (w 0x475468a8a1d235a 0xc4c49a8fd30c36 0xfe894803f12a6 0xd4c16291cd02e5)) (q (w 0xce418a8c270486 0x5ce2cc91ad0262 0xfa0c3c1870ee5 0x5a40a6403f9276) (w 0x532140c0f7000a 0x89c8e8414d830e 0xc4e8de89ba830f 0xcf4614867d2401)))) (q (q (q (w 0x4e40b9461b862a 0x31140c3888282e7 0x34541ab8c27048e 0x4c40a1817318a2) (w 0xfc18a83130c36 0x1dec6738a308287 0xe7461287990486 0x23cc5338173862a)) (q (w 0x28bc3178c97165a 0x5cc8d641879b7a 0x18bc64b8b2d11e6 0x276409e875f145e) (w 0x61c2b980f70502 0x5ce2ad89bb12a6 0xf2461291d11645 0x4244113914e830f))) (q (q (w 0xc544dd8173030e 0x3f4c45e84e882e7 0x3a420c3c5990ae6 0xdd461d8c2523a2) (w 0xc548004281862a 0xc4c61b814c8627 0x15cc0c3828101ee 0x3e7c4d9414d82e6)) (q (w 0x1b7423389ad0eee 0x22dc47987990ea6 0x224455c8b2d165e 0x2e3c4de862f192e) (w 0x26d48d6855b073a 0x8e468a91d51282 0x61e18a817306ae 0xc4c8a782271889)))))) (q (q (q (q (q (w 0x50c0b9814d030e 0x47f48948315007e 0x50e8548274807f 0x147414682fb23be) (w 0x29944bd877505a6 0xd5c18d876906b2 0x5ce1cc8d4e829b 0x1f620c3c28f15e9)) (q (w 0x188c65942818026 0xdb41af89a28627 0x1ba201fc03f06eb 0x18f447743998e62) (w 0x14fc2a588ee89d3 0x1a0c32688ee8a7f 0x2efc64b461b8d12 0x22f62aa86bc8ea7))) (q (q (w 0x2f72533c7370e99 0x276255dc93523ee 0x1c641464ad580fa 0x2efe629828c95ff) (w 0x2efa60cc4f308bd 0xb0c5c78fd719ee 0x10925dfc27304ee 0x8b45df4c298402)) (q (w 0x30de85a88a4977f 0x1b3c36680372035 0x325e3108bdc988b 0x23ba624cc490301) (w 0xb4c7fb4ce58e66 0x395e12389d89b73 0x2cfa7e9d0f50ffd 0x461c8d2820b0a9e)))) (q (q (q (w 0x22403e84409faf 0x8b40a98bbf1862 0x13a632684e882a7 0x2efe386844f0da5) (w 0x4006341868911dd 0x19620a9c37702a5 0x33dc62243778bfa 0x46e40a143438686)) (q (w 0x475c18d8a650a3a 0x254a0a1c2491f72 0x33de7e581ff1a42 0x7fc5af8945033d) (w 0x27ac34a8a9f012a 0x12fc289848696bf 0x9240a6501b8976 0xfa46918876a123))) (q (q (w 0x1ce42414d23893e 0x42d69028a30a153 0x150c47751298ab6 0x201c596848ca35f) (w 0x1236421884b14ae 0x1b04812c2492049 0x47367f58057237b 0x6459d880102fd)) (q (w 0x441c47e51d5804a 0x11547d8901aa20f 0xdac4a28169045e 0x259c4a94fb1812a) (w 0x3c8a4b3c107024a 0x18842ad91df82aa 0x21bc69989eaa3cb 0x9dc7f8805b012a))))) (q (q (q (q (w 0xbec8ca822b0886 0xdac6688bb9143a 0x47f6619817c9a67 0x1252900cae10879) (w 0x119c63a4495824a 0x481e335908c98eb 0x110c7255209823e 0x482e117826e9c97)) (q (w 0x2762906cfeb1439 0xd947da520f863a 0x233e46787089f6b 0x1674231914523d5) (w 0x23f430c8ab9113e 0x22540b0816311f6 0x47ae6968d4f0cfa 0xdac8fd8cf713d6))) (q (q (w 0x28bc1d689d70ab6 0x343a67bca15007e 0xd4417d86df176a 0x9cc13b82390486) (w 0x411c45088c7045e 0x156c4ee8a1d08ce 0x2514044836b02aa 0x2a847d889ea9a1f)) (q (w 0x33dc51885991a1e 0x416a687c9bb126a 0x7fc37e81970256 0x277450e889312a6) (w 0x3ec61b58bb905f6 0x1d4482dc54908bd 0x3ec4044870f232a 0xdac5dc857305f6)))) (q (q (q (w 0x28c4517803f0912 0x3ec650a89bb19ee 0x27748fdcf97090d 0x2541b582fb234a) (w 0x27ac5af91b1208a 0xdac6878bb91f62 0xfc19085990ae6 0x24d467b8a31142a)) (q (w 0x1c3c3a649dd9376 0x28c267bc73316bf 0x1f4c8b44d0fa1e6 0x46c68f28a2e9f63) (w 0xfc1d68d33145d 0x277468791b1145e 0xfc51789bb126a 0x411c6688a1c93bb))) (q (q (w 0x156c0be87ff14ae 0x44a401f815d023e 0x29dc33d8bb699a3 0x295c198832b004a) (w 0x18ac30c8b111676 0x5f45ee88010ffe 0x47c1d689d70ab6 0x28bc01f8cd102ba)) (q (w 0x28724eec9bb13ba 0x1674230846723ae 0x22446598a5702aa 0x254c0928d430c5e) (w 0x28c433e855b178a 0x94c565820b1682 0x254a5dbc9350812 0x1dec63e8cd1a332)))))))))) (q (q (q (q (q (q (w 0x24d420482531596 0x2f0c2998ad698fb 0x7f41038953122a 0x28c43358b4115af) (w 0x2edc50a862118fa 0x10241298acb0ab6 0x2a847eb4bb7926a 0x31f64f58935142a)) (q (w 0x94c5658ebd19a1 0x470a668c9350812 0xa8c4a98bb9024a 0xffc5a0842703fa) (w 0x24d420482531596 0x3344518866b060a 0x25413b8c7d0c42 0x2b2c1828bb713d6))) (q (q (w 0xfc49a840904a6 0x1af25dbc9dd145e 0x19f481c4c7d8a92 0x34ce5188cd182ba) (w 0x1d4c4a94fd7823e 0x2d061b28b40a073 0x2454317806f17cd 0x2d04102820d12a6)) (q (w 0x47c2ad8fd702ba 0x2f9c24886989683 0x22dc0ae866b151e 0x15ec4488ab914ae) (w 0x156c5a08a150c42 0x10b25a0c03f023e 0x24043de83e906ca 0x57433e8a431146)))) (q (q (q (w 0x1dec6648953040a 0x1c14182855b1462 0x40dc3e0842a8f7b 0x40e439a84e9196a) (w 0x5d42ad85990ae6 0x3f5e0ae8305023e 0x5747eb82052071 0x342c38f87bd1f2e)) (q (w 0xc1408f855b19c2 0x3f5e2a287508f7b 0x1a64230805b1c05 0x5743358a8f17ce) (w 0x224455c8a57116e 0x28542f386210af6 0x15cc5a089eb0f7a 0x2774517855b0b32))) (q (q (w 0xfc5db811f02ea 0x1ef61b28cc48bcf 0x103a4eec68311dd 0x156c9024b419c42) (w 0x179e49d85e6976f 0x10ba662c62f1231 0x41b2701c1fd196a 0x3ee281bc46f08da)) (q (w 0x373237ec6fd241e 0x7e43dd8507057e 0x2294451881b1202 0x3b947918a4309b6) (w 0xfcc6b986690ab6 0x11842218ab29dcb 0x23de47b89529567 0x168482384612419))))) (q (q (q (q (w 0x197c8d98cb0a073 0x192c47751298c9e 0x145c47751b18c76 0x1bf465e8a1ca367) (w 0x2a8466346fd80b6 0x65a65eca1513d6 0x1bf61b58f870dfa 0x331e10b83a91dc9)) (q (w 0x6ac42b881903ed 0x202c0648e831dcb 0x35cc3ec87d3106e 0xfcc0b183a9073e) (w 0x275c0fd8915042e 0x44c518849512a6 0x44a44a9480b824e 0x179c01f9129824a))) (q (q (w 0x47e456d51d7942a 0x2c941a783510e32 0x8bc33e8a31183e 0x197c1b589450112) (w 0x23bc39c8a1ca3cb 0x184431d864b154a 0x2e1c60f82851fee 0x27ac65887851772)) (q (w 0x3f2e1b5865f1f96 0x168405080a7206d 0x3d452b8a1d0382 0x22644488739102e) (w 0x18ec325857b11de 0x307c1428ff70c22 0x28c43c28bb9170e 0x24541d5867d0cea)))) (q (q (q (w 0x3f2c0ff820912a6 0x275c01f855b06d6 0x479432f85e7126a 0x28542f3893523ae) (w 0x6fc567857a9f97 0x3fdc1d581e70c22 0x47d460f828512a6 0x55432f87851772)) (q (w 0x156c1b591291962 0x179c49a803f1f96 0x1d846184acf942a 0x254c3278cb194d6) (w 0x32c27e5ca15024a 0x8bc7e58cb30c22 0x47b27e5c935128a 0x7fc37e91298886))) (q (q (w 0x259c4a989eb0c9e 0x1bf62ad8107024a 0x259e2be86112251 0x227455c86fd1966) (w 0x28547e5855b1486 0x8ac14446fd926a 0xa2638587a71962 0x28742ce846713d5)) (q (w 0x14743978a57234a 0x14f42bd87471122 0x192c4a988ef024a 0xa24308864f0c76) (w 0x1bf40aa855b0e16 0x1bf650a893506d6 0x254c0928dd91e6d 0x1bf26ecc6110c9e)))))) (q (q (q (q (q (w 0x1bf62f3803f159e 0x1bf44dd8acb2381 0x24d42f38253142a 0x2122567c66b0dfb) (w 0x554083880b9016 0x2bc43088eb71b82 0x1ec410b83f3073a 0xfc2ad85990ae6)) (q (w 0x2b3c37e86950bce 0x482a424c93506d6 0x90c4a282c90112 0xf6c5d38bb91fea) (w 0x190c59291c49b83 0x2b6c3d587191f97 0x23dc3c28dc12253 0x16641b588491462))) (q (q (w 0x24d42f3803f0ab6 0x212656786fd0d2a 0xf1c5d391b91f35 0x3dcc8dc8f98959f) (w 0x3db2567c70b159e 0x19ac45b86990a4e 0x254c5e186231572 0x26ec565855b2332)) (q (w 0x94c49a86fd1092 0x29da37ec5e7007e 0xe74195857d2376 0x2a8c5888ab914ae) (w 0x2f7451888010ffe 0x193c0ae8cd102fa 0x275c3c9855b0372 0x179c01f86fd023e)))) (q (q (q (w 0x40e42244849942a 0x2cec52b91d510c6 0x20043ff833110fa 0x2aec0be848d0c5a) (w 0x47c0ba89d70ab6 0x2cea246c9530756 0x37065888ab9238e 0x3cdc7fb8edd14ed)) (q (w 0x2a8c5888a570516 0x184440087ff0f0a 0x334455d817d1462 0x156c424895302ba) (w 0x102408f81750642 0x48242f3803f0dfa 0x28c2424c03f0dfa 0x2aee32f867d22e2))) (q (q (w 0x174032806f0f99 0x3d455c817b0afa 0x18b4452889d1012 0x47c2ad8cb31486) (w 0x275c01f80f582ba 0x24548df89530dfa 0x26ec1b28abb19c6 0x18b650a85e71092)) (q (w 0xc1438991d1084d 0x1e1417b4edd86ca 0x3b743d742f786ca 0x19ac1e98cb30c22) (w 0x3db418989529edb 0xc4e08f866b02ba 0x1bf442489bb0c5a 0x424201fc5e7007e))))) (q (q (q (w 0xe745d945e786da 0x1bf65d387aa8c5b 0x1ae2424c2c51611 0x24827b6c51b0a26) (w 0xfea81ccbfd07ce 0x148460f50919e86 0x263a8ddc7850f8a 0x30dc52151bf97f2)) (q (w 0x30de61b90469487 0x290a8e0c39d0661 0x471e0ae91c58cfa 0x471a84dc4332135) (w 0x8c48e851d580e6 0x479608c8cd0a3af 0x47e61a988972171 0x30da905d2092071))) (q (q (w 0x197c8464c3782ba 0x483e38f8322a41b 0x26b2908c61117b9 0x482c4d9895f23aa) (w 0x40e408f893b12ee 0x1cc521521397fa 0x47c4bb895f135a 0x482c4d9893b2072)) (q (w 0x48446dc4a4397fa 0x290c32f8c1f170e 0x1e1481c811f0ab6 0x5745fe9213137e) (w 0x290e5fe91bf2072 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(16,9887797135016103903245),(29,36724325193856739998499791847440842885),(31,9150346227178059522133),(33,1288081174635429895),(39,122607224676495),(58,178283314408939000453610389508),(85,9887945740058838016004),(93,544759511306622050728527675525),(96,108313439240333),(97,139652338819167),(121,12544200348019135275027),(122,232759024658471869110619938833),(161,8523359642337582325910),(166,75264155630644206608105622),(167,954862087519273109),(169,139100369002649),(185,4686035992509906731073),(195,428359293447726618612752400430),(230,62870636581021727692275848),(267,572010483352567861),(268,140204444541154),(269,1130524467044843668),(270,1148557006153957565),(274,1315111018065862660),(288,1324114368627269638),(301,104466155503782),(317,1013430875927609497),(320,1824030971037630470),(321,307041168527758110209454997532),(324,1139531664353206422),(325,864795044384989340),(326,12483674284),(329,114859759342597481028878381),(352,126941269622481847775969294),(369,14610298719827592028177),(379,77078356016810342667853976),(393,5132063706320264398674774364430361),(401,1121527164602957921),(402,11806208970290171781141),(403,227799103071384261606796066828),(417,524947030069271958365014401188),(418,16711753881),(422,16711852185),(442,12416524340),(443,8265145769249046364316),(444,136903627546777),(447,101715093749800),(451,1720444882952626235),(454,126035017979635242799349786),(456,9298023808193998979227),(459,124258908332187),(460,127008761045158),(477,1585336894333083677),(495,1135012671898681519),(496,1135012671898681500),(498,1135011022027219100),(499,2039961),(509,140200686117036),(524,1148557006153908384),(536,80273342496835),(541,108311694327940),(542,109411205955716),(543,116008275722372),(544,124804368744580),(548,1459208065542299652),(549,1459212463857246212),(550,9408956488511255027847),(559,954875284611965060),(577,963883583378350214),(578,1035941177416278150),(579,1035945575865442438),(582,2765522461419931900031081249975073491791323158),(586,4685909891720541544477),(594,1121527164602957950),(595,1062960026334036105),(596,12101951365465422479368),(610,15053020595190753755202),(612,112709740839044),(614,1531305793096949828),(615,113809252466820),(617,120406322233476),(618,1040435979876663446),(628,1117016417478754461),(644,9334863218507514642484),(648,128452427041132916653998094),(667,262472305868950137102397882384),(671,1117016417277452433),(696,981902380739747986),(700,240188780772717486580787871764),(710,66801010733996155004666020),(722,175930383802428),(726,153937466564628),(727,122608969900183),(755,1121523315170943126),(763,1531276106215890964),(765,129661795582611912733114394),(775,9224371956933029240979),(781,9408956494009484419229),(790,6973306160709286502462),(794,732949363142068955020605325318),(880,13208620918393862373446),(881,972895731307806868),(894,1139548159443583133),(895,77077544414117043620905126),(896,7969961819876021706900),(897,1144052860663316666),(900,200118431744044),(916,1648378493358686254),(917,7424248318089640411994315257593902),(928,1144045712428351662),(937,37782068178760806374227988),(943,76472380379406792505098386),(955,136904298799288),(959,1711436585125765173),(968,1013428127551529110),(990,123708011520157),(998,22972247214609227875139588),(999,1751936540138848260),(1000,1769950938648330244),(1001,1787965337157812228),(1002,3481897),(1003,1751958533056086060),(1004,1823994134176776196),(1005,1842008532686258180),(1006,7748447747163028619411),(1007,15385147558008749203476),(1008,9187487472685860585624),(1009,102770058275970783453151252),(1010,3547445),(1011,12618613370846498709529),(1012,26125523834746536901935366280785028203013233229828),(1015,3318029),(1017,3350799),(1019,3481873),(1020,3547409),(1021,1769972931565568044),(1025,3449113),(1027,3514649),(1028,3547417),(1029,7013010138844897385719786231027793662304467892776827857587805805862903829),(1031,3350811),(1032,3416349),(1034,3514653),(1035,3547421),(1036,3383583),(1037,3547423),(1038,3252517),(1039,3252519),(1040,3350823),(1043,810733700538114069),(1044,163279154626568),(1046,3547433),(1047,124826092160020613624643610),(1048,14352044320389790793794),(1049,1783483730447679532),(1050,14499618272979467206722),(1051,1819512527466643500),(1052,1842030525603495980),(1053,1013428676904665284),(1056,14942340130748496445506),(1058,228702781161532),(1059,38386973855493776128655380),(1060,1139531664823124145),(1062,3991977687542609296293890848450006720660520964),(1063,124825649582289029129879566),(1064,126035128804232467466305562),(1065,140204712763580),(1066,80273342496875),(1072,3547457),(1073,3252549),(1075,3318085),(1076,3318097),(1078,15200585535083281694728),(1080,3449161),(1081,3481929),(1082,3514697),(1084,3318109),(1085,756685010740740136),(1086,14610298737421724516418),(1087,900800198816596040),(1088,954843394345042004),(1089,864771401797632064),(1090,1134987379439861884),(1091,1143994578694602878),(1092,106397573658627413568462856),(1094,963850593599782998),(1097,37782732284096247601995805),(1098,4686035995259021303868),(1099,869298094524981415),(1101,1589822351347335190),(1103,3449175),(1105,3514711),(1107,1035947774888738918),(1108,684627416702812184),(1109,2150173130585465956269840052797468),(1110,16980246704),(1111,1008886589873487968),(1113,981897982156111924),(1117,194065480187912),(1118,1013430876934242449),(1120,14056914437307206746182),(1122,3449191),(1123,3481959),(1127,4021867631414518071340),(1132,940899719710366487994025615420),(1135,1040455222470844551),(1136,101715093651496),(1137,51177427936563469212387987540404125700),(1138,9335065929974743187604),(1139,51177427936563469212387987541813526534),(1140,123709353959560),(1142,1265544484197122068),(1143,136354073264332),(1147,74959156637158852818255925),(1148,123708548259973),(1155,16711876777),(1158,900799093062967305),(1159,37782326446705681365180436),(1165,4612122914324513988628),(1169,548888),(1170,108312164229252),(1177,9335047910074916995096),(1181,2039977),(1186,136349710737540),(1196,1040449724912705683),(1197,1144044063160664238),(1198,153937466564616),(1199,16711950537),(1200,954875284611965093),(1201,139103322087600),(1202,8523364151435908554902),(1203,12544925431961215451156),(1204,1013430876934627488),(1205,1071983717256577174),(1206,235851754471511),(1207,136901949825159),(1208,1013430876733251744),(1209,16980344893),(1213,127008761233577),(1225,15973753037),(1232,1017933926738911410),(1237,1139548160584810669),(1244,981897982156210240),(1249,1148519071996018838),(1251,7859069664260307075112),(1253,8486403092793753395252),(1255,983027757818548728225922727940),(1257,1013431976714764495),(1258,1148541614803321039),(1260,136349240836228),(1262,9408956494009484296396),(1263,47522051017484428944849675546773340177),(1276,981901280825409620),(1283,981902380337037398),(1289,1008926177124515936),(1298,8486371573100229017768),(1300,1265559329550417942),(1302,1144034165945630846),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,626473226892776360596723966005),(1309,2892057),(1310,3579091739243838603272),(1311,104465954152598),(1312,1720444885033271358),(1313,1139547600761561152),(1314,6383316631413488566420),(1315,114860497212369227316109380),(1316,1720444882952806462),(1317,1265563178176659478),(1318,3468379737509561810952),(1319,436896997308571656),(1320,1540284404713701398),(1321,11363577188362718978073),(1322,9408812373322977894598),(1323,3383639),(1324,2810185),(1325,3416445),(1326,1715924790651093072),(1327,37783433354953239219109968),(1328,4612235516962065334364),(1329,7564052382712138514580),(1330,130857387319462),(1331,1062963875161702575),(1332,140203706269907),(1333,16980590812),(1334,16980345051),(1335,66498963579883003948712076),(1336,2810137),(1337,1265563178176757782),(1338,28412966863747914364272657),(1339,1540282755446104086),(1340,12618144956902162448454),(1341,1130524467246309524),(1342,140204713017564),(1343,1531274456680013844),(1344,3383679),(1345,38388007008281438160666684),(1346,4686035995259021279292),(1347,1144045712428294318),(1348,7969952822025367494789),(1349,11363464594523139842073),(1350,11363568183911840456729),(1351,1540284404713701401),(1352,1148557007965921461),(1353,8707854093673433104436),(1354,130304208502836),(1355,977380080823631924),(1356,977386677893398592),(1357,119307279958088),(1358,119302649348120),(1359,119307280056392),(1360,119303454654488),(1361,140204712886460),(1362,31133234447846165530722324),(1363,28413151353713249686683668),(1364,1535763211222482992),(1365,274854729019115366590001463342),(1366,2892119),(1367,3137889),(1368,210562987049040),(1369,60151327966379042438529044),(1370,3449141),(1371,12654934865557425012774),(1372,3416405),(1373,1139547058119368791),(1374,16980394180),(1375,3514721),(1376,2892097),(1377,176478126587984),(1378,2398355985748044693540),(1379,1932097572764876880),(1380,1013431976445812881),(1381,101709120864280),(1382,3449173),(1383,139102113833117),(1384,227806659927749087301724176396),(1385,115465033918161135642271766),(1386,9150346253019401756804),(1387,337592178876816052010961207455785266257973),(1388,1139528917520589001),(1389,140204713017532),(1390,1013428127148482695),(1391,136903493492920),(1392,109413756452999),(1393,19647332235247981995261972),(1394,106115355779241),(1395,977380085454143540),(1396,8117540287063462060180),(1397,1062976520485282005),(1398,6198795141428650868776),(1399,1116976830227316788),(1400,16980345020),(1401,139104060145843),(1402,262470492037476332793191841836),(1403,140204712902852),(1404,140203773083820),(1405,968375086901174407),(1406,968384434159108228),(1407,139104127238318),(1408,1139548159443738805),(1409,990910129817165977),(1410,855785095612801159),(1411,1139548159443640477),(1412,1139531664621707438),(1413,9335025395928627650708),(1414,1391681012522254396),(1415,105015844151461),(1416,3416373),(1417,139102986543292),(1418,139101979771037),(1419,3579091736498750930966),(1420,1535760461839237140),(1421,25692699239112873404039188),(1422,119307279974472),(1423,3579082728199984545812),(1424,1139511872942481556),(1425,855785096015585430),(1426,17114325164),(1427,3137857),(1428,210560839303216),(1429,2398346974700297912356),(1430,3514709),(1431,3383655),(1432,1720444883154198590),(1433,16980492496),(1434,116010826121366),(1435,9335065933273479381197),(1436,124259109470341),(1437,15384967400829514850324),(1438,140200686035094),(1439,8302007725051375820960),(1440,2398355985746165399560),(1441,139102180974761),(1442,85838345315539249942134796),(1443,9334921797191997825177),(1444,3121461),(1445,15790975927630359339028),(1446,14020097521897922011165),(1447,7969952819276588228756),(1448,972894631594893460),(1449,15168315597),(1450,136901613223960),(1451,7121289990348647751840),(1452,68725651284027),(1453,4686035995257544884284),(1454,562996686222671901),(1455,130855843791021),(1456,31434469656952309457125384),(1457,124259109773476),(1458,15973802153),(1459,1017933926403367090),(1460,1387154318989631508),(1461,972890232944361608),(1462,972894631259349128),(1463,1017930627264094341),(1464,1585336894333091927),(1465,16711876789),(1466,15839543333),(1467,12987079838376353505309),(1468,3137879),(1469,175930383802416),(1470,1720444882952806465),(1471,31435650401713008532815880),(1472,13023869734385554604040),(1473,31435650401713008532832264),(1474,4686035998007800537158),(1475,140204713033950),(1476,900803498021822473),(1477,139100368904345),(1478,1711498158918287452),(1479,139100905971886),(1480,3449129),(1481,1720444885033271361),(1482,103366442524836),(1483,1878069772278267964),(1484,1589839396126556220),(1485,4612235510914415722556),(1486,101167217803412),(1487,103370500236973927715029079),(1488,12581147876616525348872),(1489,3394583752915957235732),(1490,869295895300423853),(1491,139100905914525),(1492,13825794191),(1493,4686022487209388245054),(1494,572024229395562561),(1495,2150158270771006118234128973406212),(1496,137454121795771),(1497,3579091739246523301948),(1498,140204578291884),(1499,4686035992510108016665),(1500,1148519071593341078),(1501,4685909894469455069254),(1502,3579091739247999860806),(1503,13758963876),(1504,11364212270677036015666),(1505,12544222866021097578525),(1506,106115221422237),(1507,4612235516959917588540),(1508,851279296895164548),(1509,16710533144),(1510,4612235510912603635741),(1511,1711437685778513980),(1512,4612172460519632535612),(1513,2398355985748044693524),(1514,1071976571437711533),(1515,4612235510914550038588),(1516,15973613741),(1517,4612100396326712680473),(1518,3394583760612538630164),(1519,187468410421256),(1520,16711868629),(1521,68310359903299754909147156),(1522,62870636653085369849487502),(1523,27808430166937916458303496),(1524,4612235516959917514800),(1525,1531291499445788692),(1526,1139534415213011092),(1527,176478126571600),(1528,1261037034399662085),(1529,114860497212360430753120276),(1530,1441282736601440316),(1531,11400650838089163833364),(1532,2039989),(1533,4612100396326377136148),(1534,2040001),(1535,228700096462856),(1536,1720444884831887425),(1537,136903559659584),(1538,139654687866932),(1539,13154230309),(1540,193522570109020),(1541,1261030437330010129),(1542,130855843790957),(1543,175933739245630),(1544,32947139699609123953328172),(1545,129754184147025),(1546,886396504000112933669085683750),(1547,69823804956923239918264470),(1548,995412079304810628),(1549,136901345706132),(1550,37783433282889047305846804),(1551,140204712902846),(1552,475423382946137693177195593753),(1553,99135754459968184181399577),(1554,106115557138606),(1555,103915996954781),(1556,58337681405931764137042065),(1557,1711436584052219964),(1558,15385147558010427047996),(1559,193520556761168),(1560,16980394148),(1561,2531609),(1562,15384967400829044949012),(1563,31133049957880830007345160),(1564,7379454324941129851014),(1565,828761849185280148),(1566,314466089824205014045945143321),(1567,11363577184513824161817),(1568,180871340670984),(1569,66497856775238581375606917),(1570,1017930077441392789),(1571,1139548159443697837),(1572,2398355979149095649288),(1573,756683907134595081),(1574,154487894016080),(1575,3579082725447514095624),(1576,136901949825174),(1577,139103388934308),(1578,15385147554160458506269),(1579,1720444882952634419),(1580,12544222866021097775172),(1581,1585320401322893335),(1582,2629913),(1583,1126004373065261210),(1584,140204713033918),(1585,38386973832974677473402909),(1586,990910679572709509),(1587,130855776870576),(1588,1261048029516038149),(1589,972894631460675720),(1590,990910679573217481),(1591,1441204111923445783),(1592,4612235510914549719069),(1593,999917878962200729),(1594,3800466178931396591689),(1595,1441187618913329169),(1596,136903493329049),(1597,828761849185075333),(1598,1013430876934611104),(1599,15973589168),(1600,136903627808952),(1601,89464347903039054343880729),(1602,7748766872050519959116362566647870),(1603,12618144960200697258009),(1604,13208364209916567248966),(1605,124825649627337670324174870),(1606,12544348967910376710169),(1607,136904298913976),(1608,129755526881444),(1609,38388006841633956350369812),(1610,628948497969858156137304793108),(1611,37782510914158511343714324),(1612,262466865186185465618499870747),(1613,136904298897592),(1614,139650863194285),(1615,15503769766),(1616,117657945956485),(1617,9408852905719624155286),(1618,8302007728900404797638),(1619,8523409192380991725769),(1620,118761685827731),(1621,136353871487108),(1622,1148555359034204353),(1623,8302003222551192674454),(1624,16980344996),(1625,3468402264857574031380),(1626,106115557081245),(1627,9150431838457100951686),(1628,314470321470415540720478142508),(1629,124825428261900238379884582),(1630,76473708599011746221981720),(1631,15973802159),(1632,8486452634594114191494),(1633,869299194036609184),(1634,5756068766866458976280),(1635,2576128492271751886425419048984598),(1636,37783433354946641343717405),(1637,1013428677844263072),(1638,8302021240249377882269),(1639,65289410679057909577621637),(1640,572004987136319508),(1641,47522051017481406482645613344060481540),(1642,1071983720075149383),(1643,7969822190145161576581),(1644,972894623742074901),(1645,869295895099072672),(1646,106115490054304),(1647,1040435979876712623),(1648,130856984846512),(1649,1139534413736378513),(1650,1148554260462125260),(1651,1148524020201046182),(1652,68010268703105347361185942),(1653,1013431976379195542),(1654,127008760520775),(1655,1148555909729329329),(1656,16980590780),(1657,127008760733831),(1658,7969952822025031950489),(1659,1148532268081741997),(1660,8818412966427202281632),(1661,968391031027835033),(1662,386578382959305069783817540949021120692241),(1663,1017921279804940452),(1664,12953493664),(1665,1040432680938946695),(1666,1148524020201070752),(1667,108202919607636519171989542),(1668,9371810781740125044884),(1669,129757473218736),(1670,9298023808193663434908),(1671,9372062950878026932277),(1672,131403989008559),(1673,1148557005885472949),(1674,101167217893526),(1675,4685968442362645954608),(1676,9335183005970720981142),(1677,130855844028592),(1678,9408852906269715611798),(1679,1017928977191755954),(1680,4686035992510108016669),(1681,3874197750006850342286161172889608),(1682,4686035992508765798448),(1683,869295894897623190),(1684,1148519072197345430),(1685,4686022481711024578582),(1686,4686035992509906690070),(1687,1139531664621674661),(1688,136903627710648),(1689,9372062929986500370452),(1690,140203706032305),(1691,1013428676904665224),(1692,954848893111279751),(1693,186922681524277),(1694,15168282825),(1695,9408708773486836179104),(1696,139101174472878),(1697,12544348966810663952413),(1698,1139516820946231456),(1699,140203706007731),(1700,15973802182),(1701,1720444885033402430),(1702,6493974569610130817105),(1703,1720444885033214017),(1704,140202632265900),(1705,572025877991792688),(1706,138004548583588),(1707,1139540462862368932),(1708,1720444885033214014),(1709,7047444454062500708488),(1710,262468981064678267941168398340),(1711,3394583752915957219336),(1712,3579051193653321211912),(1713,10921224683490514436137),(1714,106115355779217),(1715,1130522268155822230),(1716,1261023840260128773),(1717,193520556802139),(1718,140204510666847),(1719,1116998822943662096),(1720,4686035998008270356542),(1721,572010485097603134),(1722,9408812373322977894601),(1723,1585336894333083733),(1724,193520556793941),(1725,153937332346899),(1726,106115490029732),(1727,38386973864503724162400276),(1728,9408956492909435797708),(1729,9408979024651467980990),(1730,139102986404027),(1731,9408979024651333779644),(1732,14942159953224739758086),(1733,1783486482179801134),(1734,1589840494832894014),(1735,62871559003799854209179781),(1736,53199119357155448965939336),(1737,106115624247446),(1738,210015244501051),(1739,14647975849154721423385),(1740,1261048030589820950),(1741,3137817),(1742,1724930338490368022),(1743,1585335794821406800),(1744,208915598762076),(1745,990910129817329812),(1746,1711436584052031547),(1747,1720444884831576111),(1748,36558131129543863999969552932295352328),(1749,262470492148165809933201719312),(1750,1040453574143418569),(1751,106115490029716),(1752,999917329072070806),(1753,140202632290485),(1754,1711436584052072507),(1755,1261054627659587589),(1757,108211847831768195333365839),(1758,139101174407316),(1759,140203236393136),(1760,69287733488148979809892869787776860166),(1761,945892588104301574292467490895),(1762,980480551227314684194674253890),(1763,139101174407332),(1764,168797668150216573936684183442075429158916),(1765,210015244607582),(1766,519972560299795235629690440237428496515116),(1767,1288081173763186710),(1768,140203236507838),(1769,193528073035870),(1770,990910129817288852),(1771,99135754491495030974652441),(1772,5132063715993589362929527905755186),(1773,7969862722541807911060),(1774,1441221708136063035),(1775,108312969494662),(1776,1261048030589820948),(1777,175930249584699),(1778,1040449725718405270),(1779,31433842382078812268691464),(1780,14094897809208564785231),(1781,8117535783463230546077),(1782,1720480069539807326),(1783,175926222913583),(1784,1720444884026400827),(1785,623989487689483388551901184148),(1786,140204712927439),(1787,140204712624301),(1788,140204712566957),(1789,8043748802220925706372),(1790,14021056788617746849869),(1791,1837529677708247086),(1792,76471494859125663271723153),(1793,7121271971552024567961),(1794,194065480204296),(1795,14905446628855839596585),(1796,15503999151),(1797,869298094524989615),(1798,869298094323663023),(1799,1711471770773463132),(1800,1148548762098712766),(1801,9150584978438899777668),(1802,972895731106521223),(1803,140203236540614),(1804,999917329072046230),(1805,31435650392705809278091272),(1806,108202698242201285109817351),(1807,2398355985746165415956),(1808,176473294143496),(1809,1121517267924459668),(1810,1139547059999326365),(1811,9335115471767049961629),(1812,140202632290476),(1813,117110941851805),(1814,1860056473280430142),(1815,1720506457818873950),(1816,1117024114731335884),(1817,136354073288905),(1818,139104060145851),(1819,2398355975300804935697),(1820,139104999669933),(1821,1139548157161939118),(1822,89464347790448513903558663),(1823,4686035998008270356540),(1824,572025878663102524),(1825,981897982156251301),(1826,138004683088038),(1827,122408425186410819356295234),(1828,38386973864499874327928857),(1829,1878109352213757972),(1830,1337604827618181168),(1831,3579091739246523285552),(1832,31433842382079911780335624),(1833,1896029188494884872),(1834,1585335794821480533),(1835,1116985627528806532),(1836,1585335794821341201),(1837,1585335794821480477),(1838,12953534641),(1839,8154415732221512163463),(1840,154487894032464),(1841,3579091732646768836616),(1842,959366236432547868),(1843,869298094524858513),(1844,972891882211819653),(1845,7969952822025031950483),(1846,3579091739247865643028),(1847,999917878962077831),(1848,999917878962102407),(1849,8523395679932774531204),(1850,2941209),(1851,4686022494356415168604),(1852,1720444885033402462),(1853,66498484090639526938181777),(1854,140204511314095),(1855,140204712829133),(1856,572017632325673008),(1857,175926222905361),(1858,12544348966810663755801),(1859,4021732521227411881988),(1860,13208337187768711651407),(1861,7674638256168252850309),(1862,1441187618913361937),(1863,193520556703823),(1864,855785096216961193),(1865,1148538315999994054),(1866,13208945174268498165798),(1867,120960709206217),(1868,14020088513050138124341),(1869,136903627571353),(1870,1585320401457192977),(1871,515044718053547161499015979150),(1872,12986944728738600427537),(1873,8302034751047723458720),(1874,1035950524204638342),(1875,9335178524913900683425),(1876,139101174431904),(1877,65289927318509556509859976),(1878,140203236270257),(1879,38219686411668413205998678092641648788),(1880,13960323248),(1881,7969822200040766210183),(1882,1540298698834763798),(1883,3579091739247999860758),(1884,999917878962176153),(1885,4686035998008270037021),(1886,572025878662783005),(1887,1724948484660625468),(1888,38388006895683748747452445),(1889,85837127740363342447091732),(1890,139102986404013),(1891,4612122919274464043068),(1892,4612122919273994035229),(1893,131404995559591),(1894,38386973864499874327928852),(1895,38386973864499874328125469),(1896,7969961822626411495577),(1897,7785431306752970793092),(1898,1035950523265114246),(1899,569517707998579934010404946054),(1900,959382182840967316),(1901,37782510954696409709248534),(1902,1139541010806177961),(1903,15168086189),(1904,6493974569610265034833),(1905,15839584420),(1906,6511351709367420614694228707131406),(1907,15839584452),(1908,959367887847833733),(1909,972895731307823254),(1910,7859128219301800099880),(1911,15503769735),(1912,12618036868861838041110),(1913,1148544911526002863),(1914,63473212966837899587181743815665336364),(1915,626468994656067309355330682942),(1916,136905171460193),(1917,465523892125557326400555437718122614956036),(1918,77078355922233101225754797),(1919,117111478493331),(1920,1148539963119648940),(1921,828761849185149061),(1922,1013430876733325513),(1923,1035925232349929606),(1924,1139540463198052540),(1925,1540353673946374166),(1926,972895731307823239),(1927,563003285842878486),(1928,14020966716625669070893),(1929,1013431975439237273),(1930,1013431976379097248),(1931,137454457340082),(1932,990910679573217413),(1933,1261055727976554521),(1934,12544222866020157857817),(1935,1535760461839351828),(1936,140202632265903),(1937,436899747228958742),(1938,1013431976714756297),(1939,8117540287063193264261),(1940,1013431976714305681),(1941,4686035991409254187037),(1942,1071983720075485385),(1943,9334881263145614286996),(1944,140204511650014),(1945,17114833116),(1946,140202833731774),(1947,11363577191111095369757),(1948,1017921280006226052),(1949,1139540462862344349),(1950,1139548159443738781),(1951,9335178530960543547549),(1952,1139548160517480621),(1953,140204712665261),(1954,8302034751047723122833),(1955,3210102802479491235860),(1956,972895731106570390),(1957,972894631594926228),(1958,1441187619047546897),(1959,8302034753246813757597),(1960,8302007727800557535380),(1961,999917878962176135),(1962,8191327264457945718919),(1963,76472380410940788137238660),(1964,16711950551),(1965,972895731106242695),(1966,1139529467276435661),(1967,1062973769558466741),(1968,1261048029516054545),(1969,9335025395928627650713),(1970,1139528917520195737),(1971,972891332455989384),(1972,139102986592444),(1973,118211795869897),(1974,1013430876330582176),(1975,9408852908468806017232),(1976,990910679572709523),(1977,16980082875),(1978,1071986467646464175),(1979,25692699239116721896177684),(1980,15053034108739421585474),(1981,139104060408019),(1982,9150490364358582894632),(1983,1071983719337238694),(1984,8302034751047790502041),(1985,999919528296767623),(1986,139103388967085),(1987,761196308224704647),(1988,16980336853),(1989,4685968444013859700798),(1990,62871706577752443885592712),(1991,7563957791726800871560),(1992,139103321890973),(1993,140204712566941),(1994,1139516820744937641),(1995,140201625723056),(1996,15839387824),(1997,129756265054383),(1998,68009493665100585403318407),(1999,193520556802135),(2000,569519521424225367597751271558),(2001,999919528296767638),(2002,15839420612),(2003,1148557008301646017),(2004,101166211055763),(2005,140203236507859),(2006,950367285595668612),(2007,1013428676904648840),(2008,262463238002884740209226858500),(2009,123314344747336099095494722),(2010,1148524019194314902),(2011,9335065929974743187652),(2012,1040432680939102358),(2013,7859141737249454194841),(2014,7969961814927749488775),(2015,1144037465621381325),(2016,1860056473481699393),(2017,124806919143574),(2018,16711950489),(2019,16711868569),(2020,89464348038143194538647559),(2021,77078356061861733849202845),(2022,98967322140813),(2023,66196437058138960729112723),(2024,8080475631340185878675),(2025,10367534088020646502422),(2026,1441220604597878837),(2027,129756131041456),(2028,9335115477817450897565),(2029,72241804197143180798927044),(2030,129756332138641),(2031,140203236311206),(2032,16711950549),(2033,4686036004055785652309),(2034,887308094182588581),(2035,8707881120222623891621),(2036,139102986338472),(2037,15503769769),(2038,4686036005155297280085),(2039,15838355505),(2040,15385147560759206117436),(2041,959366236768223379),(2042,140204713033900),(2043,1139548159443722414),(2044,6789194545579405975685),(2045,1013431976379072665),(2046,4612235510914549817373),(2047,3800466176181677662233),(2048,1148554259522642124),(2049,15839035461),(2050,972895731106496665),(2051,139102180974737),(2052,1148541614467629209),(2053,9408965503956914069638),(2054,127008023060646),(2055,626473226449374387265144651796),(2056,1261030437329993745),(2057,65289927187891973176606855),(2058,139103388999853),(2059,118211795820692),(2060,140204712976574),(2061,69521204585161854402232454),(2062,14093884498193632993367),(2063,12544348973408069525524),(2064,1585320401322975249),(2065,106115422920873),(2066,8523413693230765908102),(2067,139101979844796),(2068,136903493353625),(2069,995412079304810661),(2070,990909030104375444),(2071,828759099801927813),(2072,8707881137816957681861),(2073,16711852233),(2074,12618036865012607426579),(2075,2150190460839210870385628521054212),(2077,108202919607636519910301769),(2078,139102986346669),(2079,1013431976714739913),(2080,12617996332616565071891),(2081,1013427027637182621),(2082,954862087519248519),(2083,12618036865013211799574),(2084,999919528229519510),(2085,68009936535594184767242373),(2086,1013431975707672733),(2087,14020088513049064382509),(2088,1720444884026613847),(2089,1022438075987951764),(2090,193520556818509),(2091,17614238560735380151456110419145769004),(2092,119311306506264),(2093,8301989711202689261700),(2094,1121515609998917656),(2095,1116979029519540358),(2096,66498963705999737574629509),(2097,12876304794493026664514),(2098,20605184100368234344513846969725632540),(2099,262463237744553761983627837444),(2100,144294679032498808326202026140991415001134),(2101,130855843766437),(2102,262470492037476332790507159556),(2103,7121298999746992775313),(2104,13208364209916566986790),(2105,122060287959187),(2106,76473265962750964663812252),(2107,828759099802173573),(2108,139104060407987),(2109,954848886466486293),(2110,8302025743298779947161),(2111,562997787881807901),(2112,8744747577974843482260),(2113,99517547618454),(2114,968389931314954393),(2115,549710667369995835210221011076),(2116,477901076598062975933941399685),(2117,129755526832261),(2118,423386199433093140),(2119,14647012045846229434372),(2120,140204712665279),(2121,119687567288493311217205314),(2122,1648378493358686257),(2123,99517748945029),(2124,1148555359906676908),(2125,262470492295739760873408970758),(2126,66498890031625530464845957),(2127,8117526774614708363397),(2128,1022421581635739802),(2129,1540282755446358041),(2130,1540300897388216345),(2131,115461787683026678271713342),(2132,77077839584549018143350918),(2133,968375086901149849),(2134,7969822190145161552008),(2135,8707818078075520057476),(2136,63473212974271282552515532387802103852),(2137,10330559516384411435016),(2138,76775939693587300212023321),(2139,136904298913985),(2140,8486358059002610696360),(2141,65289853400915678338285701),(2142,130857387212871),(2143,15838257189),(2144,6937173413731375992848760355668055),(2145,954875284611965077),(2146,1062973768954380456),(2147,7969961814928219381896),(2148,534850246823776878918754173062),(2149,8302034749398522790045),(2150,9187491977934352736390),(2151,9335065929974877429893),(2152,8191327264456402321558),(2153,15089914069593136472110),(2154,17614238568164229386743457245607403566),(2155,124826276812127629019258942),(2156,97020982960991158001016894),(2157,2150190453584401461496005454520324),(2158,4612122914324849532953),(2159,11363464594523139940357),(2160,936859236700323973),(2161,20771337592410081520240230993746149422),(2162,97867675459607),(2163,1261055729318830105),(2164,139104999973077),(2165,423386198426460168),(2166,968378385838686361),(2167,89464347903039054343864345),(2168,1035941177416278183),(2169,572025878662881333),(2170,15237474523479968129046),(2171,21104030009139818081447655068085469228),(2172,11364333881070241357844),(2173,886468435344661454830715985993),(2174,314474552969101674194794111049),(2175,12987079838376689066064),(2176,15384967400829514850329),(2177,65289853441461269392728214),(2178,2398346971949840891912),(2179,115758705980227952252215369),(2180,65288783381669163635449991),(2181,1035941177416278159),(2182,810742502202318997),(2183,1387177408666705956),(2184,14093884496543895789647),(2185,2150098845719447346883892655210500),(2186,122113314174702019414540329),(2187,12130544221903226470881691335905116169),(2188,5679337158002905117586178705793049),(2189,46525555980963722766791369219669041177),(2190,99135754491495030840434713),(2191,68010268698602296885641361),(2192,15089828501747556081668),(2193,963883583378350231),(2194,126035017979635242799374362),(2195,1585320400853270605),(2196,77078356178956973428408477),(2197,14905541226988472623148),(2198,8117540287059636330629),(2199,990910679572783237),(2200,1071986468787191953),(2201,13208422760010325221414),(2202,65289853400911829846261893),(2203,954875284611965065),(2204,435579043897361968613270922097335309008913),(2205,102770058298488782395449373),(2206,130881604994736979389620253),(2207,119989023840511190087385094),(2208,10330568516986596392967),(2209,990890882524741684),(2210,2150158273491421285300415744196626),(2211,1148524018992881814),(2212,1148524019798188182),(2213,127008761233543),(2214,115461676867482286417764446),(2215,869295895099048086),(2216,1135008823070654488),(2217,99516943638678),(2218,16980148388),(2219,139101174407189),(2220,11363487112520941248532),(2221,123315119627687931564097602),(2222,89464532510089730620424200),(2223,1013420430366113945),(2224,17114652870),(2225,1013430875927584921),(2226,119688268305299409180672066),(2227,1148515773058433174),(2228,1783483730917580844),(2229,6896229739833882389283882276012036),(2230,17114832989),(2231,1139534414273028249),(2232,140204712902849),(2233,1540278906820042759),(2234,11363433064927097757716),(2235,15089733919010300411908),(2236,140204511649982),(2237,17114652838),(2238,140204511576257),(2239,99135754523020228232028167),(2240,16980598980),(2241,882804491333451828),(2242,1135026966690889852),(2243,1013420430231675033),(2244,1148541613527924911),(2245,869298644079419559),(2246,15168020644),(2247,15168020649),(2248,9408708775686396313760),(2249,13154754724),(2250,13154754729),(2251,981897982156013608),(2252,869295894494945433),(2253,14020088505352482988085),(2254,114859316620739711664037924),(2255,14905446628856040955950),(2256,6198808639032118452264),(2257,8264952076524132671509),(2258,1013420430365892761),(2259,1148557009240957109),(2260,810733705034899477),(2261,1148557007965905053),(2262,12617949353),(2263,9150598490336890831049),(2264,1139547060267884750),(2265,1117024113858846924),(2266,1148557009979408575),(2267,1148557009979424988),(2268,12483698857),(2269,140204712779966),(2270,1040449175089913990),(2271,136902083084340),(2272,1387212592636002324),(2273,5571340099208631459860),(2274,38386604889053015457300488),(2275,4685864854620729409544),(2276,1139540462862180517),(2277,1134990677303287831),(2278,1040449175089914007),(2279,1148547662855119017),(2280,12953575596),(2281,9371648620262064889941),(2282,38386604889079405011476500),(2283,106115691356325),(2284,8701468188776658409987367395074069),(2285,900803494196871191),(2286,4665511347147453021144332090482857),(2287,680096876221620306),(2288,15089819494548301324294),(2289,32039854985043498058162180),(2290,572004987136352281),(2291,16980344955),(2292,1013431976714690720),(2293,172884213733421723996520405304915589038133),(2294,16980345028),(2295,9372022476213258363054),(2296,869299194305134752),(2297,123708011643037),(2298,1148557008301703325),(2299,1116978479696093205),(2300,69520355926840925075423400),(2301,77077507466587350813245574),(2302,169876224393236),(2303,77078171414255018607583364),(2304,896317492863058052),(2305,1144015472569794708),(2306,4686035992509906690073),(2307,436896998315204628),(2308,436896998315434009),(2310,1004350551363887124),(2311,1121523315975774305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612989,get4 s2612989 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612989 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfea6dcd1e51281 0x30cc0bf50398e26 0x24742f0897ca3cb 0x406481c8adaa417) (w 0x48462fe88eea073 0x350456d8aa309f2 0x307c63091bb0e76 0x409a7a1cf4307f6)) (q (w 0xe47f2845f07a2 0x1b0438586cb0d9a 0x48561b38934a427 0x188c8e152179486) (w 0x7f43118952a433 0x3e148e84ad795ae 0x32fa7c2c429085e 0xf446a091d119f2))) (q (q (w 0x82c67cc6c11f0a 0x23da7c2c935142a 0x24d43348cf903fa 0x290c50e92170ab6) (w 0xd9c1058ea8a42f 0x487649a8a152437 0x24d490b83671f09 0x28c27c2ca43143a)) (q (w 0x290c50e8f851e86 0x28fc0c28cf89f0b 0x1b0480a91d11b7a 0x1fc4ec418586e6) (w 0x115411a86ce99f3 0x8d4813845ea42f 0x1b0438586cd0d96 0x6144d1521f8912)))) (q (q (q (w 0x290c49a8a1d1f0a 0x2d0e2938b42830b 0x113c721853b0ea1 0x1b3436587871cba) (w 0x3e167b98e5c9c87 0x390a910cae504e9 0x1c2c6788f730ec2 0x350439d8c609c87)) (q (w 0x390c4f55223a122 0x13b43a852259486 0x489e3858af120ea 0x1a6448a853119f9) (w 0x205c45b8ea9040e 0x318c44c8ab908da 0x487433486231786 0x49449a89230ab6))) (q (q (w 0x11b61588a23242a 0xb3c50a921906b1 0x10647fa865f0416 0x11b451883fb22e2) (w 0xf441ce8185242a 0x254c0928d41126a 0x48941e689a307a6 0x29c67e41859486)) (q (w 0x19a456b446d8382 0x33742ad820b142a 0x19ac56b453186ce 0x2b5e2ad820b142a) (w 0x28c41b390910851 0x24d40c28ad70a62 0x475c19d45319486 0x33c472e8765084e))))) (q (q (q (q (w 0x14c44d183731ee6 0x330a298ca43126a 0x268c56b836723a2 0x14c41e883cd1a82) (w 0x6165218935030a 0x19f44a980f51229 0x351450a8205041a 0x334207ac3650626)) (q (w 0xc4e1e683d3104e 0x22b2298c66b1429 0xc4c0c248ad8a9e 0x48348b84313a44a) (w 0x61441383131462 0x290c91283cd07a6 0x34ec188916a8627 0x30ce619833095af))) (q (q (w 0xc4a631c61121f1 0x290c4d1811f23aa 0x3d44c44cc3830a 0x290c4eb89a31986) (w 0x487c50e40f5830a 0xb646f34cc38de2 0xf3411891d1084e 0x371c10f835d00e6)) (q (w 0x6142b98cc322ae 0x290c07a83cd0626 0xdc411683429987 0x12242b98cc31312) (w 0x290c07a83cd0626 0x3d0c61b8a1c81eb 0x268c08f855b00e6 0x8761ff821c8687)))) (q (q (q (w 0x16641a1898905ee 0x397c65b434382ea 0xd746de8b3d0832 0x28c41a18a91079a) (w 0x6140ba8a430ae6 0x473a07ac0f50626 0x290c4dd41858e26 0x1c443a840f581ea)) (q (w 0x1cb43978a2c8627 0x382457f87ae8687 0x28b63d587610f12 0x1d22521c2f50e9d) (w 0x3fd4548c713053e 0xafc7724c378e5a 0x20dc4068e8116f6 0x58c3ec80031c0e))) (q (q (w 0x331c1d4839f1ae6 0x125433483f3042e 0x33e215fc113024e 0x1cbc7964cc38116) (w 0x33e6161874899a3 0x46a449c83db1f95 0x16643d2900f023e 0x1cd47fa4cfd8ab6)) (q (w 0x33f667e87a69b7b 0x36f65d383db1b79 0x33e272fc7370e8d 0x2c9c62b4cf9859e) (w 0x1ccc90887c698af 0x1c4c3888ff5164a 0x3b963c28adb0f56 0x12bc796c29d0ea1)))))) (q (q (q (q (q (w 0x3b9c7a1d0c50d9a 0x16b44974fcb8d82 0x16642b985e51f96 0x1dc41b7876f0e16) (w 0x156c2bd88991012 0x2a828abcfe90c22 0x455c34a916b8b5a 0x15ec44c88090ede)) (q (w 0x455e7f486110ab6 0x47c4978fcb124d 0x1dc43b7836f22ae 0x3f2c81851578e16) (w 0x3f2e3608ee70ede 0x1d842a990072189 0x1c2c56d87a9122e 0x12bc38f8746a063))) (q (q (w 0x95c3ad86d30db6 0x33f4195821f04aa 0x60c818839d0f46 0x1f94404870b2022) (w 0x15ec4488b2f1132 0x17947f486110ab6 0x1dbc2cc85730d2a 0x307a67ec77106de)) (q (w 0x1d442fe829f164a 0x1b4c5df84af0cb2 0x2b6c6de900f043e 0x156c67e89390f0a) (w 0x1a542f28fe90e16 0xdbc3b785990ae6 0x2ae445b8b710ee2 0x3fa4308855b0af6)))) (q (q (q (w 0x33f67a186ca96e3 0x22644048b7122d5 0x3fa4308855b0af6 0x2e9a5b8d1570ede) (w 0x1d843a38cf10e6e 0x249c4998cfd0a76 0xdbc5b8811f2352 0x1dbc3b88fe90e16)) (q (w 0x2dc6903899a9267 0x19a475b90e51765 0x2e9c6de8cf9134e 0x33c41ce8b71104e) (w 0x33f44cd87610ed2 0x2b9c4ca891f12be 0x3fa4308876f1266 0x24ce38580f50ab6))) (q (q (w 0x17bc18884df206d 0x3ddc5688aa70af2 0x1b4c5df84430cb2 0x254c10f8223143a) (w 0x403c308839d186e 0x1e147998adb1b7a 0x288c385855b0ae6 0x15e6335869513ae)) (q (w 0x2a9e8628f2d0d99 0x1ea432187611c66 0x85a573c70b0f5e 0x254c5738b71873a) (w 0x3d42bc8a31092a 0x37d48d845799346 0xa743664c379e66 0x2a7c5644f2da18a))))) (q (q (q (q (w 0xc2c1c790b90706 0x193c14f852107ba 0x1b045358cf10e82 0x30dc79687610ed2) (w 0x22b42a787470592 0x2a7e4f5870b142a 0x36f47a1c2171461 0x254c573839d1eef)) (q (w 0x102454f8579024a 0x24cc4f589a301ea 0x1e1c32187ac8af3 0x1dbc904920a9267) (w 0x25f44ba895f1306 0x17922bcc5791312 0x2a7e3b8876f06de 0x1d6c188830f1099))) (q (q (w 0x1ed41f68cb895cf 0xd0c19150318f72 0x455e3278aa2a1cb 0xa328b5cb890939) (w 0x1d843c491cf9c12 0x1b348138960a3ab 0x1c2c67887610d96 0x2429280e2a3af)) (q (w 0x1b4c22f8033005a 0x403c14f830b043e 0x46a414587470ea2 0x18ec32786ad0d5e) (w 0x166454f836f0c96 0x1c2c07a84090ab6 0x475c3d187710ede 0x1224903cfe90ae6)))) (q (q (q (w 0x14248d491c6a417 0x2d5434a864f00e6 0x16642b98a9f06de 0x482c3b884890f26) (w 0x25d2284c5791fd2 0x15e42448509240e 0xe47ab92268a13 0x1b2c3668f2d0546)) (q (w 0x2a7e38586c1218a 0x184451882bf108d 0x288c07a8af115b6 0x119c50a870b13ae) (w 0x3ddc4a942bf943a 0x28d444e8ab91786 0x285407a855b0cd6 0x2a7c15f839d143a))) (q (q (w 0x268c4c485730912 0xcc215fc5790a12 0x15ec44c87e516ea 0x193c4a981250756) (w 0x33c457887610c22 0x211e38580f50ab6 0xf6c53587612189 0xafc423870b0c9e)) (q (w 0x213254fc5091346 0x3b8c50e86f108ce 0x87c1108223165e 0xc44187900f1122) (w 0x37643d1857b0eb6 0x275c511855b0c22 0x1e8e423870b01ea 0x1e241ee82a30d99))))))) (q (q (q (q (q (q (w 0x10243d18a6b0ec2 0x494423870b01ea 0xafc54f89a312a6 0xafe2bc85091312) (w 0x14267fa873b174d 0x14222bcc73b1fe9 0x1b46f3450987b6 0x1e8e3c48afe8e77)) (q (w 0x1e9a423c7852251 0x44aa54fc7170cae 0xd1448e4aff9082 0x376602f818096eb) (w 0x37da7abc0731cc5 0x1e8c3d74f7787b6 0x403e5d387a38f56 0x4412894c38f07b9))) (q (q (w 0x4724629510580e6 0xfcc3dd4c538e32 0x47260ba8b54a38f 0x13f2903c64f201d) (w 0x113c32b8547016a 0x277435b45478e2e 0x482e110832893bb 0x2f4a621c1371885)) (q (w 0x18240db4c5798ae 0x40c30585708c13 0xc6c5d8839b0207 0x329e2e18ca68c17) (w 0x31ca824c68b2091 0xc5484b4c738b82 0x433e2dd90cea12f 0x3aaa582c36b1609)))) (q (q (q (w 0x10dc6ae4eab8b82 0x1f3621987cc9abb 0x46628c1c7932305 0xd946a2519986ce) (w 0x243e317890e9a8b 0x40da8a2c4352289 0x162401d5037886a 0x16263b2914c8077)) (q (w 0x422220cc3670831 0xee462a5089840e 0x45360ae8f2298ab 0xafa906c0731bcd) (w 0x156c736521197f2 0x14ec39b874ea42b 0x487649d9210a433 0x1dda90fc06f0305))) (q (q (w 0x34cc49a477786d2 0x1d941ad5225a43a 0x34ce90e8d32a44f 0x184460f91ab0919) (w 0x2f7432f86750cf6 0x156c699815d211a 0x24d415f8a2301ea 0x3892246d21d1346)) (q (w 0x461a567cf33159e 0x2ace2ad91a51566 0xe74699c61115e1 0x19f450a82171afe) (w 0x268c07a8a3107e6 0x147489151a5a43a 0x50e5b28feb0286 0x227455c89670af5))))) (q (q (q (q (w 0x27ac0a18a1d146a 0x19f42ad85991566 0x28c415f848d06d6 0x3b924b3d1a5243a) (w 0x2d0c34c4ab39b7a 0x2ae40aa88b71772 0x254c3118bc31966 0x19ac4d1855b1566)) (q (w 0x12341b5921d142a 0x259c61b8967057e 0x8c468c448da43a 0x259e18a8cf10676) (w 0x25144b39083171d 0x12349128361212e 0x14e40044ab3a43a 0x1cc45c745438a86))) (q (q (w 0x117c2a490270e8e 0x1b0477186cb046a 0x469c7fa4b438e16 0x24d25b2cdf91dca) (w 0x34a261bd21d211a 0x344c4a2833b0462 0x487461b8361212e 0xcee559848d062a)) (q (w 0x10145928b8f1bed 0x123419d865f0f8e 0xcb219dcab30f0a 0xd9c75444058446) (w 0x27764b489dc891b 0x27748d886891d45 0x277650a89eb197a 0x1eea559cc57081d)))) (q (q (q (w 0x12c25c4c3799da 0x31260368c4898af 0xb6c17083870505 0x9621c3c413081e) (w 0xfcc1c34cbd9c0e 0x4648ec885f1202 0xcec3c98935023e 0x3d433489891446)) (q (w 0x36547038410870f 0x2a0402287d907e6 0x22d45dd8eb710c2 0x2ddc311839d117e) (w 0x254c19e81230222 0x156c1b08b8b062a 0x275c511833b020e 0xe1c15f80f50cd2))) (q (q (w 0x48444c48a151462 0x60402d84b88223 0xcec7c991f68247 0xe1e9088111057e) (w 0xc5484b8c3b23fd 0x20c0cc4b7786c2 0x41c5bb838699db 0x484408882bf0676)) (q (w 0x247408c893c8223 0x344e162874e870f 0x1dbc35186a71fee 0x1e1479890190e5a) (w 0x28c40ae8d2a8d47 0xf6458391570ef2 0x47c32780f51346 0xcec2ad893523ee)))))) (q (q (q (q (q (w 0x1f22583d2110222 0x14f4399874d058a 0x2b6c8d88b8f0d12 0x259a695c70b1e66) (w 0x25141b082c9171e 0x22b447c854f0e8e 0x1d324b3c70b13d6 0x29ac16c91b10a7a)) (q (w 0x25141ce8d190816 0xc5484b8c3b067a 0x321438f870b06c2 0x228c43088c71202) (w 0x119c51a88a51142 0x12245a18a1d0de2 0x28c433e83f312ce 0x41c2ad85731a56))) (q (q (w 0x2c1c4c481110676 0x44607a82bf2422 0xafe08f893506d6 0x15cc2cc81551015) (w 0x47c49a8a23020e 0x331c50a8a310cd2 0xd7c088480b9462 0x41c59091f692cf)) (q (w 0x22583d21d0676 0xafc19d471d8e3a 0x288c40542bfa43a 0xafc5678a1513ae) (w 0x3d419d812512a6 0x268a07ad21d0222 0x202e90e80f512ce 0x268c0888153160d)))) (q (q (q (w 0x3d6405921d01ea 0x47b465880391289 0x254c15f864f0512 0x24d408880f5024a) (w 0x268c90e833b023e 0xa264b380f5a43a 0x44419d81071e5d 0x442144c28901ea)) (q (w 0xcec14491f702a6 0x1ea207ad21d01ea 0x1cb459287131522 0x117a088c7852032) (w 0xa26251815389d6 0x3b8a15fc76906a9 0x167219dc6c11fce 0x202e1f9867d186e))) (q (q (w 0x61680c81851649 0x1c7c1ad83e90f75 0x55437586ed0ed2 0x2a0453c859f08c2) (w 0x3f624b3c66914ae 0xa32548c70b0c9e 0x1102567cb8f1b0a 0x2c1e006800f0012)) (q (w 0x29ca590c6692145 0x24525a1c5ad02ba 0x3f844f24c3780da 0x32c64f589e1190b) (w 0xcb2539ca7302f9 0x331e188815923fa 0x29ce2b1815914e5 0x27ca525ca4b02f9))))) (q (q (q (q (w 0x34ae4fd8d1992be 0x1b043b7870b19f9 0x3fa457585e499fb 0x2bfa575c76f0e16) (w 0x3d5c3dd90550a52 0x1ffc540866920a2 0x1cc0c18809117e 0x1a5467e8aea95ff)) (q (w 0x40cc6954d858b32 0x2bac7f08fca9bf3 0x37e4575c70b1fd2 0x361607a85991b0a) (w 0x2af26fcc56711dd 0x3d44fd86c108a2 0x2bfc6098f569dcb 0x4447968a310cd2))) (q (q (w 0x275c51186c10e16 0x60c4008b1122b2 0x2bfe77289eb00e6 0x191c385833b15e1) (w 0x27ec57f8c13942a 0x465a57fcd8501ea 0x2baa6c2c63f0ca2 0x26244bf8ee5a066)) (q (w 0x2bfe07a859915fe 0x2bfc4d18ee5132d 0x24a257fc0f50b32 0x166457f89351dca) (w 0x2ff44d74aff81ea 0x4cc2b48b0a9e5f 0x1dce1b487729f27 0x326a7e5c3ff2375)))) (q (q (q (w 0x28ec0be4c9b86d2 0x19ac0ae869f1477 0x16647728f2e9fb3 0x3cea57fcaff01ea) (w 0x1cc43a74f3b8caa 0x3e2422b8e309fcf 0x1c2c3658f2d0e92 0x2bfc07a89fb0d82)) (q (w 0x38c601a859695ff 0x3f9a796c45d1672 0x25c45168d410846 0x2c224b8c6470a9e) (w 0x29f27fbc42b05e2 0x1a7a4d5c7851356 0x35940734dc39b86 0x10d421b8a78a033))) (q (q (w 0x18d61118634a04f 0x4146056814503c5 0x428e31d864b13f1 0x4742891c6c116c5) (w 0x212421751578e32 0x19f475a48498852 0x24ec4fd4eb59802 0x15c4bd51a581ea)) (q (w 0x295c3f3497ba04a 0x2bfc0ae817d0ffe 0x18fc32888ee8fcf 0xcac3ae8b42a04b) (w 0x46ae162828ca34f 0xdb456f91cd0299 0x16648d287e7142a 0x2b4a0a6caff0492)))))))) (q (q (q (q (q (q (q (w 0x1bb452b8a810e3e 0x2c5c34f8461116a 0x2c448d347e78cd2 0x28c28d2c17d1002) (w 0x6141ce91a78b4a 0x30045184185945a 0x191c3d58aa30ef2 0x46928e6c0f513f6)) (q (w 0xfa43c287c70cbe 0xe742d28e1f1462 0x201c540885f239a 0x26ec0ae85ad0ffe) (w 0x2aca8e6c93b1346 0x47340a651d987e6 0x3b743a8414d95fe 0x28c43f38527060a))) (q (q (w 0x24ec124859905ee 0x24c03c91bc85ef 0xf4c1e082112442 0x9241b28d4505ee) (w 0x5742cc893b142a 0xd944b881428127 0x166449d89fb0126 0x24e57f814d01ea)) (q (w 0x1c7c3768a65173d 0x1d5452487b507d2 0x2a0452b866912ce 0x191c3278948829b) (w 0x72e0e580e085ef 0xe861d083af106d 0x1bb61d283b5106d 0xcaa3f3c31b06b5)))) (q (q (q (w 0x1da41a94967861e 0x118438f83e90dde 0x167c2d18ad31492 0x1672377ca571502) (w 0x1eec524871f19aa 0x24c49d893492e3 0x3cf40a5409395fe 0x3c142cb87630ad2)) (q (w 0x2bfe22885cf0c8e 0x10525cfc13313b1 0x33561d483310522 0x1bf276ed1bb2049) (w 0x38bc86046fd8caa 0x37b43b087650ef2 0x37b63bc8a571502 0x24c08b8a9112a5))) (q (q (w 0x80c7944a91942a 0x3cf617382629c5f 0x115c006800f0875 0x93480750c188ba) (w 0x27ec5488c12a37b 0x9240a64a9181ea 0x26ec32a81849827 0x45c609885712a6)) (q (w 0x1bba0c2ca910126 0x344c1a94c1382ba 0x22d434f852714ca 0x46f480787311826) (w 0x6141c189530caa 0x2a443348093022e 0x16720c2c0f513f6 0x362a21bc435086e))))) (q (q (q (q (w 0x168c56989cf0a16 0x2a4602b83588a17 0x11a603084691499 0x3fda424c2051091) (w 0x78c84080c123a2 0x40b42f540c187a6 0x165458580c1040a 0x195479d87ab0ec6)) (q (w 0x16644fd895307a6 0x24c08b810701ea 0x57c6ec40c1830a 0x11a60af8468830b) (w 0x2922609c24d1bd9 0x142c569859f057a 0x30606089a28a17 0x3022cfc3d31091))) (q (q (w 0xc9413148499276 0x114c2b4843c864b 0x12f425f859108f6 0x33cc21f4ad38baa) (w 0x165c01687670ad2 0x2b4e2ea8ad30b22 0x212406085991dc9 0x293439890bc9a27)) (q (w 0x403c8de815d0cfa 0x34ac65882f700e6 0x32c607a894913e6 0x295c5408b7d1641) (w 0xe745fa4b218cd2 0x18448078a2d0e62 0x22d434f869b0a4e 0x32c43348b2110ae)))) (q (q (q (w 0x344c4a4897f1e5e 0x24c08b80c101ea 0x2a0428547319092 0x452c21f450b94ae) (w 0x114c3b385690946 0x128e2cb859115a6 0x105420783ed1c0d 0x166449d8aea9093)) (q (w 0x265c516c76f0baa 0x30639880c101ea 0x19544d585790df9 0x36f458a45798f0a) (w 0x28c42bc89528dfb 0x27ec04981170182 0x1754251457981ea 0x218441683248947))) (q (q (w 0x1cc7f5898c864b 0x22fc23088090302 0x1664061869f162e 0xbd47f3473182ba) (w 0x149c2998917201e 0x286425189ef0e62 0x195408385791fc2 0x24c08b80c112ae)) (q (w 0x1cc673081808947 0x245e26384cb0d1d 0x27ca088c1110945 0x142442344a38d46) (w 0x25242cc84a30d2a 0x3044ff8093022e 0x24e08880f50af2 0x265a088c6511165)))))) (q (q (q (q (q (w 0x269c3c280f521d2 0x3fd2251c0930182 0x24c4d3872d1356 0x146c8b045098182) (w 0x3cc4284863f0d1e 0x3d44cb85990946 0x30404989a70f0a 0x44631f81108183)) (q (w 0x248c3e787fd0251 0x1f4c0b189ce8253 0x142606089348947 0x415434f83bb1b89) (w 0x30451689288af3 0x3ad2060c50901ea 0xcc537450982aa 0x1a8e0448ad48d1f))) (q (q (w 0x3c21f843b1f6d 0x3e242a4800d0012 0x174c32386bd12d2 0x2a048f38c008ffb) (w 0xfcc1d5840f10ae 0x191c51889bb12a6 0x3043fe81ff0416 0x26ae41c8dfe908f)) (q (w 0x285226ad1d109a9 0x3041a689a3108e 0x28b601e88e6908f 0x3f1407a884713f5) (w 0x30407a884713e6 0x10bc1658d4094df 0x3e945a84ad3885a 0x163a56ac70b08a2)))) (q (q (q (w 0x2a32575c63f0ace 0x3c6c5a188011622 0x488c81c4b21822e 0xc141bd84269687) (w 0x23b6476817c96fb 0x46925fac70b0675 0x1d642ce4cb1822e 0xc141b884269a27)) (q (w 0x16362c686d09a57 0x362e48a806f13d5 0x3716389829f0e99 0x52c2ca4dd98a2a) (w 0x3c004800d087e 0x29e26f6c7172182 0x3ffc4f74dff8eba 0x30cc0c14e619272))) (q (q (w 0x3ad61d581171867 0x127a772c5870d95 0x29b48604c419882 0x3be4773872f0b0e) (w 0x163a536c76f0e16 0x14843a64ef98ec6 0x3cee29e91e91e37 0x3e96368910d0b29)) (q (w 0xf046a08e5d14cd 0x3fd46ec8b868783 0x1a0c7984a678e66 0x3f9e87389ea9bb3) (w 0x1e8a489c5411225 0x5748d247a39a82 0x173c29c86b29fd7 0x40e607b814a9fef))))) (q (q (q (q (w 0x37e67828ff71bf1 0x2bc47f487611ebd 0x3d7e3858a6b0ee2 0x43046f68f7b1f6d) (w 0x3421f4ded8c8e 0x3e4c8978763153e 0x191c8608ded1f6e 0x3dee81e8ace9bdb)) (q (w 0xf027c9c67d21d5 0x3d7c8eb90a30a7a 0x1e1c3d34fb78e16 0x1d4429e90a313f2) (w 0x3fde385830512c6 0x3502521c7351485 0x2f64592503d85e6 0x14b429484c4a103))) (q (q (w 0x42f6103848ca147 0x2102886c8411c0d 0x189c35051bd8a52 0xb6c20951cd8a5a) (w 0x3cf60388f3ca3cf 0x479a84fc453213d 0xaa474f51e787e2 0xf3486251fd81ce)) (q (w 0x29ac578876107a2 0xce42ca51ff8e16 0xbd414652119aae 0x488604884b6a43b) (w 0x488e10383670859 0x489622885d70b1d 0x1eaa914c24f06a5 0x5842514ef99df2)))) (q (q (q (w 0x418c31b44a3939e 0x48ae0339120a0c7 0x2fc26b4c0671ad1 0x295c6e1522d80ce) (w 0xb8420a4dc39502 0xaf439443af875e 0x1f3c43247b58f6a 0x185c3138dc88f9f)) (q (w 0x37261fb87ba90cb 0x127c24b801b0895 0x46c08587daa45f 0x48ce22884b8a463) (w 0x374a8b6d16d0d35 0x9941ad4dd3957e 0x4702132c769057e 0x1d8482987ad020e))) (q (q (w 0x308e2338c22a46b 0x300433e87551469 0x3eea600ca8114ae 0x110c6ab4fbb86c2) (w 0x48de6c483a09aaf 0x48e625f804d0969 0x1dac6a0841b1d21 0x48ee1d5840e9d23)) (q (w 0x2291ec10b14e5 0x168a91fc53b0a8a 0x4102920c15f08de 0x80c88f45638ac6) (w 0x447e1fc8c5ea083 0x2b3e5c78d2f159d 0x31a66c48c690fb1 0x20f2697c4570b29))))))) (q (q (q (q (q (q (w 0x29323ebc2e90fae 0x490e0af805f08de 0x13142b086171779 0x2bd2922c1152242) (w 0xfcc518524787da 0x25960b68964a493 0x38243738bd50519 0x1f143b0878b0f1a)) (q (w 0x492e1ff872d1d5a 0x2cd289ac08b2269 0x1dc451145a78b4e 0x240078854966b) (w 0x307c8dd868b001a 0x254454f8f77164a 0x20045888ab92276 0x1e1408f80730306))) (q (q (w 0x1dba7bbd0dd144e 0x3ddc4f4913b8b92 0x3ddc5f089f69eef 0xda44c3899f136e) (w 0x33c27bbc36d06c6 0x3ddc511524d8f0a 0x24c459a8a051456 0x2cd67ac8a229457)) (q (w 0x28ae5028a2b1422 0x288a7bbc36f1445 0x28145158f771d36 0x3a6e3978d489457) (w 0xeb447a88610b49 0x2cd45024f779d32 0x493e860858e966b 0x288a928ce690875)))) (q (q (q (w 0x2da42bd525397f2 0x3fa43088e76a4ab 0x495e37b86fb1276 0x3a644db83691901) (w 0x27dc6e588fb14b6 0x1bd492b8a271fc6 0x288c338899f0df6 0x320608f817c8df7)) (q (w 0x2cd450892530df5 0x41aa37dca051456 0xa1426385450e82 0x3f8e3828e989457) (w 0x21f48b2861d0251 0xd6a094c9230fa6 0x138c384525382da 0x3a242818d12a4af))) (q (q (w 0x49478f8d429a27 0x1e1c31d8a6a9e3f 0x49661b28b228c77 0x37063ae83111b81) (w 0x1eba92dc05906b5 0x266292ec71307a2 0x45f292fc99701ea 0xda475452618d06)) (q (w 0x4744214526393f6 0x371c1ae83cd0462 0x43a68749262a4cb 0x3e942108f3b2181) (w 0xf446a087a119b6 0x1d943b08d450c76 0x2bc43b1864724ca 0x1e8687492630c8e))))) (q (q (q (q (w 0x2c046e38c13159d 0x1ffc2338a1d108e 0x28c40378f61149a 0x1aa42e7917113d6) (w 0x57410689150c8e 0x326c34a8abb126a 0x3c243648ef8908f 0x1b263238dc7079a)) (q (w 0x2bfc29c851b2139 0x2b3e26386471bf2 0x27ac03784671499 0x3046f68a1d159e) (w 0x326c49a863b0d92 0x2b3e57284268d93 0x57455d88470d91 0x83464d8935122a))) (q (q (w 0x1e867fb86c98f42 0x1e844fd87771f6d 0x3e1421346c98d92 0x371c1e6823123a2) (w 0x11c42d8477786ba 0x27c485b89fa8f43 0x1a146f648478d92 0x15942dd90cf1c26)) (q (w 0x211c31d8c9b1412 0x453a364c6c90eee 0xc547ca875f02de 0xfe40da475f86ca) (w 0x15b40b78355020a 0x1c743d74847863a 0x16cc2da86a5087a 0x3b1238ec5c30f22)))) (q (q (q (w 0x43c434285b30d5e 0x351431d871d195e 0x1c743b18e388e3b 0xd548a783570836) (w 0x211c6a28afb1f72 0x1c7631d83650f7a 0xd9420d8b231a81 0x3a9c67487aa9577)) (q (w 0x1c743b2876b1576 0xd3c567471d9a8a 0x2b921a7c3650636 0x1ea48ab84270736) (w 0x18ec3de81b306ca 0x3fe415741b3869e 0x1e7c2d8843d0452 0x3b143b186a50d5e))) (q (q (w 0x2b9421391d106a2 0x35141b281b30f12 0x1ef41b2884702e2 0xb5a0d9c71d0c76) (w 0x10f4004851f0a3a 0x192c35286af0b62 0x144c2778008869f 0x22352c5b10d66)) (q (w 0x1a9635286850e2e 0x1a9426784c911dd 0x9d2352c34f191e 0x1a942e190770132) (w 0x90c1a9834f20f2 0x106c2118d411d22 0x211c38e81710366 0x3514671875f029e)))))) (q (q (q (q (q (w 0x1b242b9863b0f7a 0x14743a6414f86ca 0x3d449d8a088367 0x43120a7c14f0d92) (w 0x35921a7c6cd054a 0x2822210c4211c6a 0x108e36480f517fa 0xff46a08ec523a1)) (q (w 0x1a142e187a08d4b 0x268c10f87e28e3b 0x1ea43b087770da2 0x18446af84430e32) (w 0x20045888ab90d4a 0x42dc90391f70306 0x35048e884230d92 0x38f2352c06d07fa))) (q (q (w 0x111484d8af505ba 0xcac38e83a513d6 0x1d742ac855f0aba 0x2ae43ea91750af6) (w 0x357c40088051622 0x46c44a984ff0306 0x1b44eb86110c9e 0x25cc195475f823e)) (q (w 0x43e23cfc11f1622 0x1d742be87a18886 0x47c55c8b110f3e 0x42dc1ae89a30ebe) (w 0x1b2407a8b350846 0xd744d1811f17fe 0x42dc48a806d0d92 0x225c1a9479f8846)))) (q (q (q (w 0x1eac21387651612 0x1b243d08b3a8fc7 0x1b40c188011622 0x1e841e689a28f43) (w 0x167c8fb87e3073a 0x1a9421190b70d92 0x1d7c3bb89a28b3f 0x3d459a879f0b3e)) (q (w 0x108c85b89150d92 0x489c167874c8b3f 0x10843d38d41082e 0x16ac47787170f5e) (w 0x83435c86bd0d0a 0x167c671863b0a7e 0x98220bc423216e 0x2104376823b1b4e))) (q (q (w 0x1d542ae8d5d0656 0x2a043ea857b0eba 0x111c2228b111572 0x357c40087ff100a) (w 0x27ac039811f0306 0x13fc34286bb0b86 0x184432791b112a6 0x14fc1ae89a3082e)) (q (w 0x18ec2cf820d19c6 0x275c36480f5166a 0x108c85b8fa71462 0x108c85b814f1312) (w 0x41cc734843e8477 0x14e4238871d1ce2 0x484a20bc6850b86 0x27ac3788a1d0eee))))) (q (q (q (q (w 0x15cc8ff91b1082e 0x262449a823b0d92 0x53e21190b7029e 0x8ee2e186851d45) (w 0x2421d8dfb1075 0x10862e1800d001e 0x12120a7d21b029d 0x3d12211c513001a)) (q (w 0x359c3d345398d0a 0x16d430286908b3f 0x6c2c046918b6e 0x22fc404811d0306) (w 0x1b4a352c8b71572 0x11f437346c988a2 0x5bc21d46ed8e72 0x5c0be471d82e2))) (q (q (w 0xec45b040178302 0x2b94203473985c2 0xd641ab82c50636 0x458402c917a858b) (w 0x4304322858e880f 0x1dde1b391f28ebf 0x3d2a3cfc3b72415 0x185426247a18ed6)) (q (w 0x10400d8d5c8fc7 0x5f40c185810af6 0x25ce16f8daa908f 0x15b418e816f0209) (w 0x2b3e71688569577 0x33ca57fc3ab042d 0x483c73c4b019f86 0x19ac3148bb29613)))) (q (q (q (w 0x1c472682629647 0xc6c72e4b3585ce 0x304e2998b8296c3 0x295c6458d6d0b45) (w 0x326e65a8428991f 0x32be2b086731469 0x87c3ab8fe30da5 0x336e1d683310656)) (q (w 0x2c4452b8a8d208d 0x45c0be88010ffe 0x338e34588b2951b 0x3d6c9284ce98d1a) (w 0x11dc4ac85cb096a 0x35163858ee299e7 0x16d26b2c4e71155 0x15940b68c731daa))) (q (q (w 0x119424b4d6d8b82 0x44fa6f6ce891b8f 0x2d245a64df98226 0x38d624285b89c5b) (w 0x1f1c3e487630e66 0x38f628984849c73 0x165a726c66f0d2d 0x1a1c6754e918c92)) (q (w 0x1a0431c86b69d47 0x3b567b684829d4f 0x3be6086811d0fb1 0x42ca79dc5bf0b25) (w 0x16ec2c74f4580e6 0x10b467784289e97 0x39942ca4cef8f92 0x1db2732c6110c52))))))))) (q (q (q (q (q (q (q (q (w 0xa7467f4f6d862a 0x3a462e98e9099ff 0xd7e1af824704dd 0x339a7cac13f0b25) (w 0xc541ae8b3d00aa 0x5940b4888c9f4b 0x3ede0a0833c9f4f 0x3faa3e8c10b0fa1)) (q (w 0x1d7460e4fc3823e 0x2fde5fb832f0eae 0x30765888a5b2339 0x98a78fc3b91e3d) (w 0x189435048299052 0x1cc3984fe38a5a 0x3fde23e8e9a8e63 0xa1414e82a712b5))) (q (q (w 0x30166028a3092b7 0x195451983ad1839 0x3fe63088eb512ae 0x288283bcfff1441) (w 0xe4718509d9cc2 0x42ce2288fac9c63 0x30ca636ce3118da 0x1dbc51850b7875a)) (q (w 0xa9c7739076a1d3 0xc8401a858b046e 0x16fc5068fe11432 0x263449c85d513de) (w 0x2834773909ca0ef 0x44fe15385d50b7e 0x221c52784611ddd 0x28841918343035e)))) (q (q (q (w 0x27bc0398a191cc2 0x26fc75a89571272 0x78449c89ef00e6 0x44fc2c386c708ae) (w 0xc8411b82a3054a 0x16fc5068fe11432 0x26fc75a895720ee 0x17544f78073043e)) (q (w 0x42720d7c98d1272 0x159c365870d21ca 0xd0e22e859520a6 0xd0c7fc880112b9) (w 0x24e44f780731432 0x16fc5068fe1035e 0x175410f89bf20ee 0x146407041af931a))) (q (q (w 0x307445b434381d6 0x6be5fe81ae8d8f 0x43a24abc70d0d95 0x2d420d7ca31035e) (w 0xeb45624e61a166 0x14cc5f78c76958b 0x28c41a681ae97df 0x199c2948b16835f)) (q (w 0xe401a8f3a9ff3 0x24ec5184f3b8aca 0x6be4ff8c05035e 0x30168a7831b0519) (w 0x16d42fe851b2181 0x16da739c5651ce6 0x2283bc51d0a42 0x329284ec6530c82))))) (q (q (q (q (w 0x191463e4ca588fa 0x45c1dc833098fb 0x78c30181b6a167 0x39ae2b48e6a836f) (w 0x1a8434d85030a69 0x43a66c48e06a1cb 0x78a89fc0c30d35 0x112a1c8c1dd0722)) (q (w 0xecc20a515789b2 0x404e1b39012a2e3 0x15f42bd844318c5 0x45ee3408fa298c7) (w 0x2e0a8cec6c10d9d 0x11dc41d51ff80e6 0x3e562298f949077 0x3a42903c6410b21))) (q (q (w 0x1d746644e918276 0x44f445b520b8eae 0x13943e6513d917e 0x1604079805f00e6) (w 0x5f46b481830382 0x4644038815165a 0x139672191d68233 0x10f2252c6c10949)) (q (w 0x8da3e6c03501f2 0x381c6f74a45948a 0x14b4294884115ea 0x36d478886a11af2) (w 0x202452d885f117e 0x37be3108801100e 0x1df43ca904f0e11 0x1884296852910fa)))) (q (q (q (w 0x104a907ca5b11a2 0x21847889213a2d2 0x381c90786a1117e 0x483e3108a5b1b6a) (w 0x22dc3508d792145 0x56c3ec87db241e 0x365c6bd8db71b32 0x20da6dbc6211bde)) (q (w 0x3f5a6f7d1e71c8e 0x134432d4fd78e2a 0x19a471f50a3898e 0x37ec23880089c7f) (w 0x145427688b29bf7 0x115c7a8520f8bfa 0x132c32680ba9ea3 0xb5616a80d48177))) (q (q (w 0x22f290dc3f316b5 0xb9c6a948bd8412 0x2b6c335862ca4a3 0xfa4592898f0e32) (w 0x4444cd91bb1f96 0x26648a186110c8e 0x18b64d287b117c2 0x2c9460f91bb19c5)) (q (w 0x4832671c7170e32 0x87c3788b55104e 0x1d44369899505b2 0x3b9c4ce87712276) (w 0x483c45984f30cae 0x25d460f91bb0d16 0x3582413cce31276 0x2d542218ce380e6)))))) (q (q (q (q (q (w 0x265c4ca87710da6 0x497c89d893b12ea 0x2e1a8a1c9a50c5a 0x190c459868d0e7e) (w 0x450c49f8a9f174e 0x1e143d88a9315b6 0x1cfe4d2862d24be 0xe3c8a1c2d30519)) (q (w 0x209a8ddcc1f170e 0x195c4cb8d412252 0x1cfc15191bb19d2 0x2694316925f15b6) (w 0x483654a87b11526 0x48341459091104d 0xa8c8dd8ce90cae 0x2a545498adb0e7e))) (q (q (w 0x18b492f89970f62 0x3d644cd473f934a 0x2694316925f0e7e 0x15cc89d925e8c5b) (w 0x265239fc9a5132a 0x1cfe39f89972066 0x1a6c29692451175 0x13fc03991ff149a)) (q (w 0x1954088891f127e 0x1dbc7af85d90c22 0x267c4c886f108ce 0x25d431689a70cd2) (w 0x1cfc4d2859924be 0x26748e480c08223 0xdb43b889a50222 0x153418941118ee2)))) (q (q (q (w 0x209e14587408627 0x22ee2998c4d243d 0x2f7c78e84432305 0x25d439f8073134a) (w 0x1cc5ef4a939276 0x2b6e39f893b12ea 0x1d441b48517104d 0x87c6f382d90e92)) (q (w 0x110c3b891d70da6 0x1bc454a8adb1e3a 0x18b44d28a930daa 0x25d439f80730912) (w 0x5d48d485731276 0x140a5462d927e 0x18b45f08996904f 0x2662316c1111332))) (q (q (w 0x18b448f81111f8e 0x18b41e984e48c5b 0x4444cc8be1134a 0xbd47cd88b289cb) (w 0x2fbc32b890b0c86 0x3fa41ce8ba70c22 0x25d424485bf23ae 0x4444cc862d1276)) (q (w 0x13944c789a50e7e 0x22ca088c76f152a 0x497a17ac53d0a92 0x4444cd89a51fc2) (w 0x446088899b1eb2 0x1d443a782ab2285 0xbcc3a044e5871e 0x197c5eb462d8e8e))))) (q (q (q (q (w 0x22ce31092148e7f 0x156c310914d123d 0x156c310914c9217 0x2a4e5cc8696927f) (w 0xe5a54accb50855 0x2d842134adb8206 0x7f469f8e0296c3 0xda61b489a29733)) (q (w 0x268a316c62d0ea1 0x3b521b4c3690ee2 0x1b046a486e900b2 0x18343814bdf92be) (w 0x3ac2674c3970eda 0x11848244d3f8a8a 0xfe61fc87e69a93 0x1f9e1798d411f09))) (q (q (w 0x1db218fc31f0209 0x3dc07c85b30c0e 0x39cc07f876c8c0f 0x181c2c885930c02) (w 0x3b9a07fc6c10aca 0x379e86086078e1a 0x3bba07fc00701fd 0x3e0c2424e038902)) (q (w 0x149416a4e739d26 0x1a403087d285ab 0x3e161178b629f07 0x120a7cdc5cb1d71) (w 0x426a203d161080e 0x2952848c46b08ca 0x3d644cc4a5594d2 0x145c2898a5494d3)))) (q (q (q (w 0x460e49d8974a287 0x19406d801d0305 0x46ee3878ee680cb 0x104a8ffca3715e9) (w 0x218c91747e98fd2 0x471e33891c690c7 0x16da906c6711335 0x22c769520f9bf6)) (q (w 0x3efe2638fbe9da7 0x2e1a837c30920dd 0x316290ac7330d1a 0x1ed43dc4c59888a) (w 0x19b429486968f6b 0x4916115826ea45f 0xd5a92fc4810b69 0x40b2931c31d02de))) (q (q (w 0x499e2b492658266 0x48ce04084752465 0x44b2898c3092261 0x199457a512d827e) (w 0x49ae8e48774a4d3 0x1272413c00b104d 0x37528abc49f22ae 0xfbc871526d88ba)) (q (w 0x438e6f18413082a 0x1ad28dbc785236d 0x14a4747526f8406 0x2be657c90989d1f) (w 0x2f0a938cf8310f9 0x22fc3f2812516d2 0x1f2a5b4c8b71572 0x41642c845a98b52))))))) (q (q (q (q (q (q (w 0x1c09b80ba8f97 0x13dc22f40bb83fe 0x46c3e840338066 0x1f0c3c691b889ef) (w 0x140468947d18e9e 0x344e3348dc28a03 0x370e0b481651101 0x46ae1c7829f2355)) (q (w 0x46e649581171295 0x49ce22c80b109f9 0x49d60ab815b1f61 0x452a847c157211d) (w 0x1b0476f447b88f6 0x2d9e2b78b66a4ef 0xc5419e834b0fb9 0x32fc169835a8fbb))) (q (q (w 0x34f42415279849a 0x1bac28e927b801e 0x15bc2b6800b0d82 0xe3c1a3833ca4fb) (w 0x3344007527f862a 0x1b3427a845f2503 0x182c51f83350d9e 0x15a43b180070d82)) (q (w 0x4062b781010ada 0x40493f927d0dd1 0x49ea07dc6c101f6 0x1ba41ad851d02de) (w 0xe543c7800b0dd6 0x1b0418a80fb0eda 0x1b3427a92808203 0x28fc19b8c450d9e)))) (q (q (q (w 0x4043ee813501ee 0xe5c1c9878f072a 0xc5436080fb0eda 0x93476f828c81f7) (w 0x4632080c0fb0d82 0x49e41ab828d066e 0x40407d831501ee 0xaac1a0456f8d82)) (q (w 0x28223eec2310d9a 0x27ec50a8a31170a 0x49ee6a78a00a31b 0x15bc3ee83990519) (w 0xc5436080fb0202 0x485c6228c7a81f7 0x15c468f4101846a 0x1c3c2688341051a))) (q (q (w 0x485c3668483188a 0x28ba1ccc005046a 0x3064365456fa31a 0x2e3c38591d50f56) (w 0x93c375805724f2 0x1b0480a831508f6 0x220407a888c8f57 0xd0260cc0fb0f56)) (q (w 0x32846229279171e 0x1b0460c8235242e 0x1b2a60cc361062a 0x4043d5870b0876) (w 0x3ec18a86c11832 0x30660ae91508f57 0x24e22b7c7ab0add 0x574494892d1fda))))) (q (q (q (q (w 0xd845048c190b36 0x10fc64e8c168b37 0x5542cd8101147e 0x93c3d580fb062a) (w 0x1b042b784610dd6 0x26bc7f689b28b37 0x28bc5188d2d0cfa 0xa341c9876d0ab2)) (q (w 0x31143ee83411412 0x166c4ec8235242e 0x1184375824d049e 0x3ec18a86c10ade) (w 0x4744914456f8f56 0x40407d9277110a 0x166e360831506ba 0x305c33e86212385))) (q (q (w 0x221c4578231020e 0x36bc440888d087e 0x1bac612824f1afa 0x40407d92011c12) (w 0x166c360831506ba 0x10f22b7c56f0f56 0x1b9c65f824f0732 0x3ec18a86c10dd2)) (q (w 0x10ea2cdc72d0733 0x1b3c01b8c4508f6 0xc5436082310fba 0x1d0c35947ab81f6) (w 0x17fc265845f0d96 0xe543b685710c0a 0xd841ad85e90ade 0x1bac570805706c6)))) (q (q (q (w 0xc54360847b049e 0x1f761cc871f01f6 0x1f74443cbf913b1 0x1eac2cd828d01f6) (w 0x18142ff86b28fbb 0x1cbc3a1876d0012 0xd042b785e90726 0x1b34622836308b6)) (q (w 0x8d490b81010d9e 0xa342cd87dd212e 0xe6438f83150d82 0x485c24141018f56) (w 0x49e43758057087a 0x1b04080824d0e7a 0x4061cc80fb062a 0x159c86089570019))) (q (q (w 0x15c1ad83950eda 0xa3418a86e50906 0x4043608e091dbe 0x8d44ec43958e5e) (w 0x2ce421d4399849e 0x2fe41cc44838d9e 0xe54375824f0906 0xe5608086c101f6)) (q (w 0x93c21e82350905 0x3ec36086e90dce 0x485c44341018202 0x1b04080839508f6) (w 0x8d4443410181f6 0x1b0407d8483072b 0x120e240914a8733 0x10ec22d872f0011)))))) (q (q (q (q (q (w 0x15bc1ca86ce8adf 0x9343d5828d1342 0x3ec18a86eb0dce 0x1b0408084830732) (w 0x244d091ce872b 0x10f411a86cf08b6 0xe6407d83150f56 0xe5423e86c10906)) (q (w 0x1cc7c940fb8202 0x8c41eb83408203 0xe666a7898c872b 0x27b44f18d4f13dd) (w 0x30941188d7c87af 0x5c4681456fa3a2 0x30ec4e18d088b37 0x3d44c04605862a))) (q (q (w 0xd9c8c8473d92fe 0x2d74092890e8f57 0x221e86086ca8fbb 0x22364fd80f51411) (w 0x1e842c78653104d 0x1904413490f8ed6 0x164e2b385930b1e 0x21462ae861910a1)) (q (w 0xd6c1ac83150705 0x2c3e18d8b0e9673 0x44d25aec2e722e1 0x11448dd4c178bae) (w 0xad426e8af49833 0x36d420a840f0f3a 0x83429c4c459e22 0x32fe08b81828a73)))) (q (q (q (w 0x35a4681c1850fa5 0x3b9c8158d449a13 0x185482b4d1f8e16 0x3b7e82a869b0d3e) (w 0x2bec7dc84850b69 0x103414b87969f27 0xaf473c4fb98762 0x2c642be50159482)) (q (w 0x18e432288ee9633 0x3e9e0b68fa6a057 0x422282bc3fd24b1 0x7ec6215089850e) (w 0x44d63278e2e9887 0x20ea8a5c78b24c1 0x1a348a1483b8b86 0x15be1fe856ea287))) (q (q (w 0x308a636c5d518d9 0x46ac2724c238de2 0x404e0b4901289cb 0x1f7252ac68d14a9) (w 0x1bdc4d547dd8772 0x277655089dc9357 0x273a7fcc4631ff1 0xb9c39d49cf886e)) (q (w 0x31261738c488e77 0x128a663c10b198d 0x48443d74437886e 0x136e26d90648947) (w 0x25ca3d7c3b31645 0x3d24757427f84fe 0x1a3e01b868e92e7 0x311213fc27f20d1))))) (q (q (q (q (w 0x4cc5744b239b42 0x38c16380d495d3 0x47c4d242c781d6 0x301c60e49a5926e) (w 0x296c22185752336 0x1c3c6854c07875a 0x32d40d8911e988b 0x82c78941b18f1e)) (q (w 0x181e22786069b43 0x3c7a6ecc78b1bb1 0xc747e84eafa416 0x36842fe827a9fa3) (w 0x2c946a850658416 0x96e592825a9aa3 0x36fa746c3b11d19 0xb0c37450699d5a))) (q (q (w 0x1ed288fc761176a 0x456c46e84c50ce6 0x329c227842091bb 0x343241dc83b1fee) (w 0x10fc8024d0d850a 0x17c43cc5005887a 0x2c9c2d245f18efa 0x14b489351519a9e)) (q (w 0x2f438a84fca24f 0x2c0b78e34a2b7 0xd748e883529c6b 0x2a2e1dc8a8aa2e3) (w 0x1c2c8c6cd5519e1 0x46ee3438f52a323 0x274a7b8c1331ee1 0x2b3c2d249d38d0a)))) (q (q (q (w 0xa328e1c3f3159f 0x463e3b4831b231e 0x473e35b84ed0d75 0x25728eac93b1315) (w 0x472c8238a570ffe 0x1cc08880fb143e 0x3f1449b91d513da 0x27f42e28a0b0ab6)) (q (w 0x29c47a251cb8ba2 0x574538c55b208e 0x282c8ea8a1f2417 0x27f47e289370b8a) (w 0x2ff44de52118ba2 0x3c5c3069060a453 0xd40f08103072e 0x8dc1868955073a))) (q (q (w 0xa9c1968eb50662 0x4674773821f1f9a 0x15f453f84430c22 0x60c4008b111572) (w 0x94c90886c12452 0x156c8ea89ed00e6 0x47c19085c51416 0x27f48e58fc5126e)) (q (w 0x1f3c8ab43978ba2 0x3f361b186048f9f 0x3eba1cbc3970edd 0x257c1cb5061967e) (w 0x159c31c8f04872f 0x408c57282709e0b 0x344a1b8c371045a 0x2b963ff8809117e)))))))) (q (q (q (q (q (q (q (w 0x225a811c397145d 0x47c846489787ca 0x28bc5fc8110a397 0x477e8ef8604a3ab) (w 0x315e7658c5704a1 0xc8449b89a52119 0x19ac517834523aa 0x28ba846d023142e)) (q (w 0x15cc2cc87e107ce 0x1f868468a2f2046 0x365a725ce4b1001 0x31e451750239012) (w 0x1e3c2b38f1698f3 0x334414691850636 0x181c60c86c11c12 0x4f40969200a11b))) (q (q (w 0x157c84d5185862a 0x47562c0857b0aba 0x3472908c31506ad 0x34762e381670ada) (w 0x27f43f083791415 0x37aa63cca2f18f2 0xf4477e4deb8caa 0x16a676585a89dfb)) (q (w 0x60a51ec0731479 0x4052765c17d2456 0x30443ca52298cd2 0x365c909522b94b6) (w 0x49666cb9168a427 0x1d8417a90810f89 0xbd610c872d1bb2 0x42e2930c4590b2d)))) (q (q (q (w 0x197c87552779a22 0x49f62218c22a4f3 0x265a90ec3012439 0xbd47f089a7176e) (w 0x247c1b4898f0222 0x28a44ae42f59f8a 0x3f844cb855b02ba 0x25d47e2891f00e6)) (q (w 0xbd424489cb1276 0xbd44af899485eb 0x19c45d542f594d2 0x479c88c49cb87e6) (w 0x11e404890c894d3 0x1d9c5b78faca193 0x479c593922896df 0x217c55f8d12a453))) (q (q (w 0x1dec4e54d1390ae 0x18842ad8576a4ff 0x226e44d8f9ea503 0x1d545cb52838cd6) (w 0x2e5e7cf8bbd116e 0x5d45e552858cd6 0x8c1208cbc9797 0x208476592291bba)) (q (w 0x25ec2f340238002 0x3bec7c1802312ea 0x14a4262884110fa 0x227c55f85630d3e) (w 0x18944308809105a 0x240c47e89010c2a 0xc8c38f901d1cee 0x8644d3877b0cd2))))) (q (q (q (q (w 0x4444c8899f1332 0xbd44cd891f132a 0x8e36a8369131e 0x395445a8a811611) (w 0x4444cb82f51336 0x90417a920c8483 0x8c4d3876f0b7e 0x118c5c140238432)) (q (w 0x1b0401142418a52 0x15845de40239796 0x3ffc8c145e78cc2 0x265448f82f51336) (w 0x8e011899d1796 0x25d2410c70f1fb9 0x26444cf893b1b6e 0x266c5e5891f132a))) (q (q (w 0x265c1b4898f05ea 0x1dbc01189990b7e 0x178448540238222 0x2a5c17a899b0222) (w 0x8c2e489990912 0x3fea011c9a30ede 0x272a088c47d0d0a 0x1a8217ac77b0c42)) (q (w 0xb6c41943698c52 0x28ac8c382368bc3 0x242e5df844f11f2 0x60c0c0815b23c1) (w 0x35ec262887d1f06 0x25d6294869e923f 0x35e48938e8f123d 0x25ee8c78354923f)))) (q (q (q (w 0x4a0a4c7c13719d9 0x2c8c350499188c2 0x1b7a4cac6290766 0x7ca36fc2b30572) (w 0x168a077c0cf01de 0x5c81b499782ba 0x1a5c26e8794802f 0x37f46d544dd8c4a)) (q (w 0x5742b180169333 0x16a200bc66b151e 0x451c2dc8eb90eca 0xffc0b690852292) (w 0x25ee82b897a8b53 0x12824cdc08d205d 0x3f6c4c944a180d2 0x267e324926e933b))) (q (q (w 0x31228fc51f2215 0xbc46ad80e909e2 0x1a248f440c5850a 0xbc6612802281d3) (w 0x4772278c54f20d1 0xf3401149a38a9e 0x1a0c3448a06934f 0x28ae2dd8ea6940f)) (q (w 0x27f254bc66b0e61 0x1c7c5ec4b098c46 0x30961b086049797 0x29043db850d1821) (w 0x6f400e80aa997b 0x1a346c0401d8536 0x6f607d80228157 0x497a14dc64524c1)))))) (q (q (q (q (q (w 0xc547dd4ced82d6 0x2f0c3aa8b9a9ab7 0x1a8445b8ab90772 0x1f844fe4d818c42) (w 0x18842bd4ea79416 0x2a0e3bd8a829df7 0x3ce248dc11f1235 0x11445a88b63006a)) (q (w 0xb4c8f74fbb8baa 0xb4e20e87490ea2 0x2cfc752804d1f5d 0x47c659441d8a9e) (w 0x32ce3388d7e967f 0x1d227edc6691165 0x419a7eec75123de 0xedc1d382bd008a))) (q (q (w 0x3adc08981271756 0x2eec3bd8e3f1fda 0x18842ad86691fb6 0x2eee71690b2808b) (w 0x1e2c345860f15f9 0x38b62718e868c1f 0x2c32743c68b1f45 0x12d2586c3b90c5e)) (q (w 0x462c1b8447588ea 0x70e0e1839a86e3 0x35421aec35d0045 0x225c6024fa38d0e) (w 0x225e8e88d9306b2 0x39a25b0cb6123f1 0x1b465f4fed88ee 0x3f5e17f8fd69ff7)))) (q (q (q (w 0x40be35d85fd0d79 0xd62833c705217d 0x37ea834c04b0092 0x170c0b78ca922f6) (w 0x36ce6d980229953 0x6de1e781b703b5 0x10b285fcf5b228d 0x38ac011510b87fe)) (q (w 0x38ee71d80229c57 0x34612580d105ad 0x131216bc31d1f9d 0xdc48d64fcf8cca) (w 0x460e1fb8af486e3 0x25228c3cc79126d 0x3c1a8c5c6210c52 0x34ae2138d2b1d5a))) (q (q (w 0x3e7a87bc62521ed 0x1dec7bb518f916e 0x477668f8f5e9eef 0xca282dc03920b5) (w 0x23f43f2889f1bfe 0x47726ffd01d1206 0x3d5a8eeca6d19fa 0x479c6f78af50a52)) (q (w 0x294e1cf8a529bdf 0x45648938d771bde 0x2024588885f117e 0x47c0c18801100e) (w 0x479c41c4d7780e6 0x217c46e91591be2 0x2b942968b111502 0x3d5c40087ff100e))))) (q (q (q (q (w 0x37be33480730306 0x21268f3919f1091 0x2a0455f905511b9 0x212442b885f1a26) (w 0x46c08587d90fb6 0x282c33484691bde 0x276c6bb89fd0b7e 0x172475348dd944e)) (q (w 0x24dc46e89ed211a 0x1dc43b7898b06de 0x3ec01186d51276 0x86451983230e3e) (w 0x2a4477748dd8d82 0x2b146ef83e9049e 0x3ec011830d063a 0x43cc0d74a91843e))) (q (q (w 0x8c10c8ac58d9a 0x3a6bbc6c101f6 0x26842f24b6796ce 0x10ec22e84550012) (w 0x1c3c386828d16ce 0x1cbc70486951aee 0x43740ba86c10646 0x252a5b3c0fb0046)) (q (w 0x87c0d781e11bfe 0x1c14366833b069e 0x1de43068bc7179a 0x161c2c290c11e2e) (w 0x179423083e90b16 0x120c777805706b6 0x1a545b3824f08f6 0xeb439782190e3e)))) (q (q (q (w 0x5d436083231276 0xd3e07d802321ba 0x159c540901d13e1 0x1e3c74c876d11d6) (w 0x24146877b1342 0x255c382870f035e 0xd3c773919d1e72 0x1cbc70482190e3e)) (q (w 0x437436083231276 0x2b121a7c0fb0046 0xd3c18d828d0e1e 0x43743608e090432) (w 0x24e21a7c0fb0046 0x8c2ec847ba1e6 0x18361f389288b0b 0x3afc80e45858b0a))) (q (q (w 0xc8c38f83e71272 0x8c1d686c10432 0x8a4abc62101f6 0xd3c07d821908f6) (w 0x283223dc8dd0d82 0x255c23d85cd21e6 0x1b0410c834f0b0a 0x1dbc07d802311ba)) (q (w 0x11ee6038c2c869f 0x47722c2c6c70d35 0xd3e07d834f1276 0x3ec49d8bf523ad) (w 0xc6c4d080088d8f 0x431414682370e1a 0x1b2c0a98aa691bb 0x2f8c46e870f0466))))))) (q (q (q (q (q (w 0xdbc49085e5023e 0x3ec01187710ede 0x26f43bd89af1c12 0x1b0410c89bf0d8e) (w 0xc8c397869517fa 0x1b1c4de86210d82 0x439a0a9cbfd135e 0x26c480e89031012)) (q (w 0xc8c4bb871f0b7e 0x8644df8a6d137a 0xd34490876f0d82 0xd3c49d89ad02a6) (w 0xd2c2da415397fa 0x34c480684770ad6 0x47c80f434b8b92 0x26bc2b38fba91bb))) (q (q (w 0x407447d8ab911ba 0x26f44dc834b1362 0xd1467e86071242 0x1cbc4df893b02a6) (w 0x3ec011821917fa 0xd3c36083230e3e 0xc8e22d800882a7 0x1c141a5c7571d31)) (q (w 0x1f9447986cd0656 0x2c6444c8b2d043e 0xeb408f855b0afa 0xe5e1cb8a16869f) (w 0x3d7c67e8ee50d8d 0x3ec360870b0ede 0x28641d691508d8f 0x17442df89b31402)))) (q (q (q (w 0x8645fe80fb0046 0x255e36383970d82 0xcc48d185cd24f5 0x23d447587e51502) (w 0x27cc1d6877b1d32 0x268601189b31432 0x202c49c811f13fd 0x3a644758a571502)) (q (w 0xca419887570eba 0x439c49c480b875a 0x2a0440383d71a9e 0xe624dcc8431096) (w 0x202c42189b91502 0xe647bb8a0c8733 0x202e5a48e988733 0x47121ccc3990045))) (q (q (w 0x26c40ae8073023e 0x24844d789ad137e 0xe66011839912ee 0xe62305c78f0c15) (w 0x26842ed85df0b8a 0x3b9c8ce8705043e 0x1b0410c8bfd01f6 0xe664ab86c7072e)) (q (w 0x2686366905b154d 0x1ab4358874317bd 0xd1c30546ad8b8a 0xf8429086eb0012) (w 0xe4435c8bdf1daa 0x182e00280fb0d82 0x1ac64f8915113fd 0x23ec0c18c4b07ad))))) (q (q (q (q (w 0xf5e08f8b3b1002 0x24ac49c92511209 0xf5e35883d7123a 0x26fc4d8867d1f85) (w 0x80c1eb8921135e 0xf5e011839d07c2 0x24844d78db91361 0x12943a782d917d2)) (q (w 0x1de43c783230e5e 0x327a252c0fb0046 0x15c41a384d1219a 0x7842528f170736) (w 0x1b1c10c860b07ae 0xcc3b885df0886 0x1c18d90c30e0a 0x1ab4386845f000a))) (q (q (w 0x2684387828d15b6 0x17142ed8e0901f6 0x17fc78b41e18d82 0xe4c0ed439b8f1e) (w 0xe6c2b8865d1762 0x1c56d81e10d5e 0xa34861845f0636 0xcc4d0870f0e1a)) (q (w 0x382407d85db0b8a 0x23aa0f0c6c70d82 0x26cc10c8a191f82 0x2ff4363839703c2) (w 0xe6e1cc89570d82 0x1c0c0818a910ed9 0x117c08384cb14c6 0x87c01c82871632)))) (q (w 0x1c1436690c50676 0x12241b7839b1d32 0x156c1a78aa1125a 0x25343bd83ad1402) (w 0x86450c89f30fba 0x255c0f089b30d82 0xe5c1cc844317fa 0x40e07d80230d8e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,6937277362911205783909408464011289),(14,1207024627612819469),(16,9887797135016103903245),(17,1474612),(25,116561655931021),(29,4482949852765715331848118853501061),(31,9150346227178059522133),(33,1288081174635429895),(34,314474552821496187610827604021),(39,122607224676495),(50,84634842762101855451463685),(58,178283314408939000453610389508),(73,76473081297118850762317849),(85,1148554259388358860),(93,1013422626637553797),(96,1139537711398584407),(97,139652338819167),(98,3914977999496187675971710406951044),(104,8781505959783715446919),(116,1148541614803247264),(119,47525377332660031543659090632039858182),(121,12544200348019135275027),(122,16979255381),(125,1892533),(127,8523382169133892935827),(128,4685864848026679713817),(129,9187518999532653576288),(136,1040455223410811033),(140,129660688737417497971761177),(145,84632482123891095309066262),(148,20771337599837721755763337266649415684),(161,1040449175090036905),(166,15238051027666000945239),(167,16980385985),(169,16711999585),(185,4686035992509906731073),(194,1261055727171215367),(195,428359293447726618612752400430),(215,139649050722388),(216,986394433817002141),(217,1062963875161890992),(219,477901076598062978133166014604),(222,1892404),(225,619027450555939875047811031189),(229,467994533489602041545992814728),(230,62870636581021727692275848),(240,5050891987617499976372185772392573),(267,572010483352567861),(269,1130524467044843668),(270,140204712665277),(274,1315111018065862660),(285,1013428127551529120),(288,31435650401716857226207240),(301,1148520721666113702),(306,1022421580360491158),(317,1013430875927609497),(319,17614096561584327188257083269163991089),(320,1824030971037630470),(321,307041168527758110209454997532),(324,954878033323925636),(325,864795044384989340),(326,12483674284),(329,114859759342597481028878381),(333,8302007727800557142149),(351,124807321944214),(352,126941269622481847775969294),(354,9371774749094010208406),(355,62871743399174749788635270),(361,76775497444670171669586105),(362,16040190086),(363,8080619746528261734547),(369,14610298719827592028177),(376,106115557081140),(378,572025878663045185),(379,1139534415614607388),(393,139101979672721),(399,7748474768760792842387),(401,119860593467525),(402,1072087508490764745174706987016),(403,227799103071384261606796066828),(417,7637744768020833730696),(418,16711753881),(421,14020088505350670950451),(422,16711852185),(430,12953526324),(431,6678514081137014407303),(436,1585335794821365789),(440,12953493673),(442,12416524340),(443,8265145769249046364316),(444,136903627546777),(447,101715093749800),(451,6198808653876867432469),(454,126035017979635242799349786),(456,5111711971772587458231506138464396),(458,1139510223473844372),(459,138555176222816),(460,9187518999531445616736),(464,14905446628856040898589),(471,1441187617906696221),(477,1585336894333083677),(480,9335115465172194959549),(495,1135012671898681519),(496,1135012671898681500),(498,1135011022027219100),(499,2039961),(508,106115422797974),(509,140200686117036),(514,11363433067675876753413),(515,1148544912935469256),(523,123709488226505),(524,1148557006153711769),(526,569520428376849001399881097376),(528,8302016736099391078601),(529,8486484173537817460935),(536,80273342496835),(539,14648255077280830267396),(541,108311694327940),(542,109411205955716),(543,116008275722372),(544,124804368744580),(548,1459208065542299652),(549,1459212463857246212),(550,9408956488511255027847),(559,954875284611965060),(564,423386198627786759),(566,47189744013587044282383003896950980625),(570,7969930302377963323527),(573,1032479775090453857696618029077),(577,127008761372807),(578,1035941177416278150),(579,1035945575865442438),(582,139101174235289),(586,4685909891720541544477),(592,99135754491495030840303621),(593,76473265944737116312862901),(595,1062960026334036105),(596,12101951365465422479368),(610,15053020595190753755202),(612,112709740839044),(614,1531305793096949828),(615,113809252466820),(617,120406322233476),(618,1040437629144105110),(621,2515281262251981731508037960089628),(622,114860939934234693262360653),(626,13960208573),(628,1117016417478754461),(632,1148544913673625793),(635,14499438108649850052614),(640,108211478896886720404004943),(644,14094852786408309579841),(645,8376949633909195151592244694401028),(648,128452427041132916653998094),(655,126457260597391),(664,136354475008087),(667,262472305868950137102397882384),(668,8302007728900203356305),(671,1117016417277452433),(673,1013429776953188485),(675,1139523419156750481),(689,1540282755445891091),(695,12953575605),(700,8032705751221024315005589015511069),(706,37782510954696407897251876),(708,14094442976985704554590),(710,584376011005927966967250436260),(713,66196658576715274691739783),(717,1040449723772059783),(719,76473265944738765915865238),(722,175930383802428),(723,977399330800861350),(724,9408839394919600947353),(726,153937466564628),(727,122608969900183),(752,119687567144357779625836585),(755,436899747497435206),(760,1711436584253612092),(763,1531276106215890964),(765,129661795582611912733114394),(770,864792295672823956),(771,15503827145),(772,122608030015634),(774,136903425425432),(775,631415919036265033522105000068),(781,9408956494009484419229),(790,9372008965414309183681),(794,6004321182859828933574743132520453),(797,16980386011),(839,66498963746517840032841861),(840,76775054659769705311027350),(849,1116985626589282441),(850,1589821251701121029),(867,139104932913320),(868,129756667912356),(879,13208337187766832341039),(880,13208620918393862373446),(881,972895731307806868),(886,1148544913740849359),(887,1022608294704956338390071697430),(893,876630),(894,140204712763549),(895,77077544414117043620905126),(896,7969961819876021706900),(900,200118431744044),(910,118210721669252),(916,1648378493358686254),(917,7424248318089640411994315257593902),(920,29319919473868719998050326),(924,37782769078483210838769672),(925,31434469571377318393446417),(926,1139528367697362984),(927,8227810873904600940604),(928,1144045712428351662),(937,37782068178760806374227988),(943,68010121106633660036661453),(953,16711876801),(955,123708011421849),(959,1711436585125765173),(968,1013428127551529110),(975,11363757328498919055401),(976,972894631259168916),(977,139102986444974),(981,9408708775685859311769),(983,4612122915424361234461),(986,115465919361883271307444302),(990,123708011520157),(997,8117526774611486359576),(998,896314743211597958),(999,54500457405776322641773450942004379652),(1000,1148548761763053737),(1001,1787965337157812228),(1002,3481897),(1003,32038674262801896899411984),(1004,1823994134176776196),(1005,1842008532686258180),(1006,68725181423645),(1007,15385147558008749203476),(1008,138546787311701),(1009,1010196854899879905402200621122),(1010,3547445),(1011,16980123825),(1012,239478553784129880655393665787366088541920606415798276),(1015,3318029),(1017,3350799),(1019,3481873),(1020,3547409),(1021,1769972931565568044),(1022,1139534415078359193),(1025,3449113),(1027,3514649),(1028,3547417),(1029,11400650854583381794869),(1031,3350811),(1032,3416349),(1034,3514653),(1035,3547421),(1036,3383583),(1037,3547423),(1038,3252517),(1039,3252519),(1040,13960061073),(1043,810733705035423879),(1044,31433842382078812268707848),(1046,3547433),(1047,124826092160020613624643610),(1048,14352044320389790793794),(1049,1783483730447679532),(1050,14499618272979467206722),(1051,1819512527466643500),(1052,1842030525603495980),(1053,127008694264009),(1056,14942340130748496445506),(1058,228702781161532),(1059,6896712543703496560642099014475796),(1060,122113314269300151913193513),(1062,3991977687542609296293890848450006720660520964),(1063,124825649582289029129879566),(1064,15385147559110341468186),(1065,140204712763580),(1066,80273342496875),(1072,3547457),(1073,983023526947101451548082380870),(1074,168797668231353639991157475904853425307652),(1075,3318085),(1076,3318097),(1078,15200585535083281694728),(1080,3449161),(1081,3481929),(1082,3514697),(1084,3318109),(1085,756685010740740136),(1086,14610298737421724516418),(1087,900800198816596040),(1088,954843394345042004),(1089,864771401797632064),(1090,1134987379439861884),(1091,1062973771504853198),(1092,106397573658627413568462856),(1094,139104865665236),(1097,37782732284096247601995805),(1098,4686035995259021303868),(1099,9298028309044310278294),(1101,3579091739247999762454),(1103,3449175),(1105,3514711),(1107,1035947774888738918),(1108,684627416702812184),(1109,2150173130585465956269840052797468),(1110,139103322054832),(1111,1008886589873487968),(1113,4612122919274128515092),(1117,3579082721599223398417),(1118,1013430876934185105),(1120,14056914437307206746182),(1122,3449191),(1123,3481959),(1127,4021867631414518071340),(1132,940899719710366487994025615420),(1134,102763306790158905553362969),(1135,1040455222470844551),(1136,101715093651496),(1137,51177427936563469212387987540404125700),(1138,9335065929974743187604),(1139,51177427936563469212387987541813526534),(1140,123709353959560),(1142,2213848007114865426452),(1143,136354073264332),(1147,74959156637158852818255925),(1148,123708548259973),(1155,16711876777),(1157,76775276061225488578150553),(1158,900799093062967305),(1159,534854479835226632475915780231),(1161,1008921229388414992),(1163,123160269340877),(1165,4612122914324513988633),(1167,871594416375427377095636434969),(1169,548888),(1170,108312164229252),(1177,1139540462795194525),(1181,2039977),(1183,563003285574426649),(1186,136349710737540),(1195,9187518999532586467424),(1196,1040449724912705683),(1197,139653413183653),(1198,153937466564616),(1199,16711950537),(1200,954875284611965093),(1201,139103322087600),(1202,1040449725517078681),(1203,1387141674538803220),(1204,1013430876934627488),(1205,1071983717256577174),(1206,235851754471511),(1207,136901949825159),(1208,7748727289405614060789395989651518),(1209,4665489063924366819391797042790548),(1210,1585320401457242185),(1213,869299194036560022),(1223,65287897924442826694860933),(1224,896269658335404054),(1225,15973753037),(1226,63145470000283397004500115044417675293),(1227,1540282755446259737),(1228,517285692445210994337682371364177278681104),(1229,905324691983769733),(1230,569520428118585573870426202308),(1231,68010268680586249578455185),(1233,569520428118585570021531459753),(1234,9297969744653746610197),(1235,139101174472756),(1237,4095636594410358423596),(1249,1148519071996018838),(1251,7859069664260307075112),(1253,572024229395660865),(1255,119998505593084561550655492),(1257,1013430876934693071),(1258,1148541614803321039),(1260,136349240836228),(1262,77078356169914581881782296),(1263,47522051017484428944849675546773340177),(1276,981901280825409620),(1283,9408852910117939150934),(1289,1008926177124515936),(1298,8486371573100229017768),(1300,1265559329550417942),(1301,1013430327111753888),(1302,51178016225478991900676069276831260692),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,626473226892776360596723966005),(1309,194065480204308),(1310,29319919527911915526496276),(1311,104465954152598),(1312,1720444885033271358),(1313,140201692618897),(1314,445709195115306919975552450692),(1315,114860497212369227316109380),(1316,1720444882952806462),(1317,3468379737509561810964),(1318,3468379737509561810952),(1319,436896997308571656),(1320,1540284404713701398),(1321,11363577191111498047513),(1322,9408911453064871403718),(1323,3383639),(1324,2810185),(1325,3416445),(1326,1715924790651093072),(1327,37783433354953239219109968),(1328,4612235516962065334364),(1330,130857387319462),(1331,140204712779965),(1332,435607955214782193932870705013816843116569),(1333,16980590812),(1335,9372085527155850346583),(1336,255041945365640239257001074710),(1337,423386195406520339),(1338,28412966863747914364272657),(1339,1540282755446104086),(1340,12618144956902162448454),(1341,1130524467246309524),(1342,140204713017564),(1343,1531274456680013844),(1344,3383679),(1345,4686036004055584063548),(1346,4686035995259021279292),(1347,1144045712428294318),(1348,7969952822025367494789),(1349,11363757328498918924313),(1350,255041944922882352690147565590),(1351,1540284404713701401),(1353,37783433305411993916276796),(1354,7121298993149788815517),(1355,29319661219451688064327702),(1356,977386677893398592),(1357,119307279958088),(1358,119302649348120),(1359,139104999809181),(1361,140204712886460),(1362,31133234447846165530722324),(1364,1535763211222482992),(1365,274854729019115366590001463342),(1366,2892119),(1367,3137889),(1368,210562987049040),(1369,38386863053418398359134228),(1370,3449141),(1371,12654934865557425012774),(1372,3416405),(1373,118207835963539),(1374,16980394180),(1375,3514721),(1376,2892097),(1377,176478126587984),(1379,1932097572764876880),(1380,1013431976445812881),(1381,101709120864280),(1382,3449173),(1383,4686022485558174400572),(1384,227806659927749087301724176396),(1385,9334921797191997907104),(1386,1139529467276370068),(1387,6896229739833882330754129684643844),(1388,1139528917520589001),(1390,1013428127148482695),(1391,136903493492920),(1392,109413756452999),(1393,19647332235247981995261972),(1394,1265581320789745743),(1395,487301963811353665401371977905545115148292),(1396,66498890031623881197068435),(1397,1139531116745236676),(1398,6198795141428650868776),(1399,1116976830227316788),(1400,16980345020),(1401,139104060145843),(1402,262470492037476332793191841836),(1403,140204712902852),(1404,1148555358832640172),(1405,968375086901174407),(1406,968384434159108228),(1407,572010483352510493),(1408,8523224515654781575303),(1409,990910129817165977),(1410,104464947290247),(1411,124809201172684),(1412,9298113844446847803421),(1413,9335025395928627650708),(1414,11400650854581838192669),(1415,105015374389413),(1416,3416373),(1417,139102986543292),(1418,139101979771037),(1419,3579091736498750930966),(1421,25692699239112873404039188),(1422,119307279974472),(1423,3579082728199984545812),(1424,3468379734762661847065),(1425,63144820480369490933441471402446692412),(1426,17114325164),(1427,3137857),(1428,210560839303216),(1429,2398346974700297912356),(1430,3514709),(1431,3383655),(1432,1720444883154198590),(1433,16980492496),(1434,257513593465923049908695498769),(1435,9335065933273479381197),(1436,74960485221607612618047638),(1437,15384967400829514850324),(1438,140200686035094),(1439,28413151353713248545480726),(1440,2398355985746165399560),(1441,140204712976577),(1442,85838345315539249942134796),(1443,9334921797191997825177),(1445,15790975927630359339028),(1446,14020097521897922011165),(1447,7969952819276588228756),(1448,972894631594893460),(1449,15168315597),(1450,136901613223960),(1451,7121289990348647751840),(1452,68725651284027),(1453,4686035995257544884284),(1454,11806479192864413949969),(1455,130855843791021),(1456,8486371573100698861736),(1457,124259109773476),(1458,140204713115829),(1460,13023838211936069525533),(1461,972890232944361608),(1462,972894631259349128),(1463,64383085325809398305849481),(1464,851250155071479861),(1465,16711876789),(1466,1121506819408461848),(1467,1148554256569278612),(1468,3137879),(1469,175930383802416),(1470,869299194304995481),(1471,31435650401713008532815880),(1472,13023869734385554604040),(1473,31435650401713008532832264),(1474,4686035998007800537158),(1475,140204713033950),(1476,900803498021822473),(1477,139100368904345),(1478,1711498158918287452),(1479,139100905971886),(1480,3449129),(1481,1720444885033271361),(1482,103366442524836),(1483,37782510954696409709330492),(1484,9408708773486836031641),(1485,4612235510914415722556),(1486,101167217803412),(1487,9150544413602230616196),(1488,12581147876616525348872),(1489,3394583752915957235732),(1490,869295895300423853),(1491,139100905914525),(1492,13825794191),(1493,4686022487209388245054),(1494,572024229395562561),(1495,2150158270771006118234128973406212),(1497,3579091739246523301948),(1498,140204578291884),(1499,4686035992510108016665),(1500,1148519071593341078),(1501,38388006895661207014055961),(1502,3579091739247999860806),(1503,13758963876),(1504,11364212270677036015666),(1505,12544222866021097578525),(1506,106115221422237),(1507,4612235516959917588540),(1508,851279296895164548),(1509,13960061039),(1510,4612235510912603635741),(1511,1711437685778513980),(1512,4612172460519632535612),(1513,2398355985748044693524),(1514,1071976571437711533),(1515,4612235510914550038588),(1516,15973613741),(1517,4612100396326712680473),(1518,3394583760612538630164),(1520,16711868629),(1522,62870636653085369849487502),(1523,27808430166937916458303496),(1524,4612235516959917514800),(1525,1531291499445788692),(1526,1139534415213011092),(1527,29319845655362830996938769),(1528,1261037034399662085),(1529,114860497212360430753120276),(1531,37782326446705681499455508),(1532,2039989),(1533,4612100396326377136148),(1534,2040001),(1535,228700096462856),(1536,15237582618667453587521),(1537,136903559659584),(1538,869295894830612630),(1540,193522570109020),(1541,1261030437330010129),(1542,130855843790957),(1543,175933739245630),(1544,32947139699609123953328172),(1545,31435650401709160040374280),(1546,886396504000112933669085683750),(1547,7859218300090709098629),(1548,127007888842925),(1549,136901345706132),(1550,15385147558008749203492),(1551,140204712902846),(1552,475423382946137693177195593753),(1553,99135717629532080812924953),(1554,864790644526334100),(1555,103915996954781),(1556,58337681405931764137042065),(1557,1711436584052219964),(1558,15385147558010427047996),(1559,193520556761168),(1560,16980394148),(1561,2213847999418284015624),(1562,15384967400829044949012),(1563,1116971875176751113),(1564,7379454324941129851014),(1565,828761849185280148),(1566,314466089824205014045945143321),(1567,11363577184513824161817),(1568,31435023117833409453539336),(1569,8117414155484079988869),(1570,123708548448429),(1571,1139548159443697837),(1572,2398355975300804952081),(1574,154487894016080),(1575,3579082725447514095624),(1576,136901949825174),(1577,139103389319341),(1578,1878069769794920477),(1579,591804859687790478531419766951),(1580,12544222866021097775177),(1581,1585320401322893335),(1582,2629913),(1583,1126004373065261210),(1584,140204713033918),(1585,102770059001050325406097428),(1586,990910679572709509),(1587,130855776870576),(1588,1002816059322052934992117514246),(1589,972894631460675720),(1590,75263749797780331957649573),(1591,1441204111923445783),(1592,4612235510914549719069),(1593,122060220833945),(1594,3800466178931396591689),(1595,1441187618913329169),(1596,138550613057660),(1597,828761849185075333),(1598,1013428677710028960),(1599,15973589168),(1600,1261054628464893974),(1601,89464347903039054343880729),(1602,1121513418626170952),(1603,12618144960200697258009),(1604,13208364209916567248966),(1605,124825649627337670324174870),(1606,12544348967910376710169),(1607,1022615550694565007523274342422),(1608,129755526881444),(1609,38388006841633956350369812),(1610,628948497969858156137304793108),(1611,37782510914158511343714324),(1612,262466865186185465618499870747),(1613,7121298997547835326621),(1614,139650863194285),(1615,15503769766),(1616,117657945956485),(1617,9408852905719624155286),(1618,8523409190731657134287),(1619,1040455223679312073),(1620,1013428127350202515),(1621,136353871487108),(1622,1148555359034204353),(1623,12618144960200965808201),(1624,28412966764657727714304022),(1625,4685909894469320687636),(1626,106115557081245),(1627,9150431838457100951686),(1628,314470321470415540720478142508),(1629,124825428261900238379884582),(1630,519972560685230348484702883481329345216556),(1631,1261037034668236808),(1632,8486452634594114191494),(1633,1117003218775326857),(1634,5756068766866458976280),(1635,391842307055493139),(1636,37783433354946641343717405),(1637,1013428677844263072),(1638,8302021240249377882269),(1639,65289410679057909577621637),(1640,127008761307337),(1641,47522051017481406482645613344060481540),(1642,11807303351597028188180),(1643,7969822190145161576581),(1644,972894623742074901),(1645,114859316940513427484745748),(1646,106115490054304),(1647,1040435979876712623),(1648,130856984846512),(1649,29319587400947447055491097),(1650,1148554260462125260),(1651,1148524020201046182),(1652,9372081020809457844379),(1653,1013431976379195542),(1654,8523368657784918974599),(1655,77078282265862844982952096),(1656,16980590780),(1657,69823399128566814393819289),(1658,7969952822025031950489),(1659,1148532268081741997),(1660,15839125671),(1661,968391031027835033),(1663,124257968726189),(1664,12953493664),(1665,983009019209995691254668738564),(1666,1148524020201070752),(1667,108202919607636519171989542),(1668,983009019209995691254937231378),(1669,129757473218736),(1670,1135012671898640540),(1671,9372062950878026932277),(1672,131403989008559),(1673,1445725305884565583),(1674,101167217893526),(1675,4685968442362645954608),(1676,1121512868937465940),(1677,130855844028592),(1678,1148541614467260563),(1679,1139537714150539464),(1680,4686035992510108016669),(1681,3874197750006850342286161172889608),(1682,4686035992508765798448),(1683,869295894897623190),(1684,1148519072197345430),(1685,631407757716949871963026022534),(1686,4686035992509906690070),(1687,990909030104408212),(1688,136903627710648),(1689,16980082781),(1690,140203706032305),(1691,1013428676904665224),(1692,954848893111279751),(1693,186922681524277),(1694,15168282825),(1695,13758963888),(1696,139101174472878),(1697,12544348966810663952413),(1698,16980435108),(1699,140203706007731),(1700,1148538315932352583),(1701,1720444885033402430),(1702,6493974569610130817105),(1703,1720444885033214017),(1704,17114579116),(1705,572025877991792688),(1706,138004548583588),(1707,1139540462862106693),(1708,1720444885033214014),(1709,117110136406169),(1710,32039670540121858879045636),(1711,3394583752915957219336),(1712,3579051193653321211912),(1713,10921224683490514436137),(1714,2211045119104011747347490360803356),(1715,1130522268155822230),(1716,1261030437598470149),(1717,193520556802139),(1718,8486470664937689784454),(1719,1116998822943662096),(1720,4686035998008270356542),(1721,572010485097603134),(1722,9408812373322977894601),(1724,193520556793941),(1725,153937332346899),(1726,106115490029732),(1727,38386973864503724162400276),(1728,4612122914325856165917),(1729,9408979024651467980990),(1730,9335047913926496157736),(1731,9408979024651333779644),(1732,14942159953224739758086),(1733,1117002668414541833),(1734,1589840494832894014),(1735,62871559003799854209179781),(1736,53199119357155448965939336),(1737,106115624247446),(1738,210015244501051),(1739,14647975849154721423385),(1740,1261048030589820950),(1741,3137817),(1742,1724930338490368022),(1743,1585335794821406800),(1744,1013431975439507609),(1745,990910129817329812),(1746,1711436584052031547),(1747,1720444884831576111),(1748,36558131129543863999969552932295352328),(1749,262470492148165809933201719312),(1750,1040453574143418569),(1751,106115490029716),(1752,999917329072070806),(1753,140202632290356),(1754,1711436584052072507),(1755,2535563673064374704558034179661849),(1757,108211847831768195333365839),(1758,140204712632477),(1759,140203236393136),(1760,8457975276292525074958909565992966),(1761,954847243776589908),(1762,1139541561568633005),(1763,99135754595081671299113028),(1764,1720444884026638383),(1765,210015244607582),(1766,519972560299795235629690440237428496515116),(1767,1288081173763186710),(1768,140203236507838),(1769,235859270705246),(1770,990910129817288852),(1771,99135754491495030974652441),(1772,140203236532443),(1773,7969862722541807911060),(1774,1441221708136063035),(1775,108312969494662),(1776,1261048030589820948),(1777,175930249584699),(1778,1040449725718405270),(1779,1040451374985887949),(1780,14094897809208564785231),(1781,9335020892328060952733),(1782,886464203882927368394676707396),(1784,1720444884026400827),(1785,623989487689483388551901184148),(1786,140204712927439),(1787,140204712624301),(1788,14647097636781151133702),(1789,981902929958609095),(1790,14021056788617746849869),(1791,2576175537922622588514282166984740),(1792,76471494859125663271723153),(1793,15503908999),(1794,194065480204296),(1795,14905446628855839596585),(1796,15503999151),(1797,869298094524989615),(1798,869298094323663023),(1799,1711471770773463132),(1800,1148548762098712766),(1801,9150584978438899777668),(1802,972895731106521223),(1803,140203236540614),(1804,999917329072046230),(1805,31435650392705809278091272),(1806,108202698242201285109817351),(1807,2398355985746165415956),(1808,176473294143496),(1809,1121517267924459668),(1810,1139547059999326365),(1811,9335115471767049961629),(1812,140202632290476),(1813,117110941655092),(1814,490931946432856068),(1815,1013431976714281105),(1816,990910679572848773),(1817,136354073288905),(1818,69521425950599287018160275),(1819,2398355975300804935697),(1820,631418941461494533986939224198),(1821,1139548157161881652),(1822,1035942826683719814),(1823,4686035998008136097852),(1824,572025878663102524),(1825,139101711376572),(1826,138004683088038),(1827,122408425186410819356295234),(1828,38386973864499874327928857),(1829,1265619802891370516),(1830,1585320401323032655),(1831,3579091739246523285552),(1832,31433842382079911780335624),(1833,1896029188494884872),(1834,1585335794821480533),(1835,1116985627528806532),(1836,1585335794821341201),(1837,1585335794821480477),(1838,12953534641),(1839,129756332417199),(1840,65289853477487868126593156),(1841,3579091732646768836616),(1842,527425932573040667241065750621),(1843,869298094524858513),(1844,972891882211819653),(1845,972894630655205523),(1846,3579091739247865643028),(1847,999917878962077831),(1848,999917878962102407),(1849,631418941461512557183219908808),(1850,2941209),(1851,4686022494356415168604),(1852,1720444885033402462),(1853,66498484090639526938181777),(1854,140204511314095),(1855,140204712829133),(1856,572017632325673008),(1857,175926222905361),(1858,12544348966810663755801),(1859,1148538315999994006),(1860,13208337187768711651407),(1861,7674638256168252850309),(1862,1441220604597739537),(1863,193520556695625),(1864,1013427027301343385),(1865,1148538315999994054),(1866,13208945174268498165798),(1867,120960709206217),(1869,15503843526),(1870,1585320401457192977),(1871,515044718053547161499015979150),(1872,12986944728738600427537),(1873,1148541614467752086),(1874,1035950524204638342),(1875,138552828133500),(1876,139101174431904),(1877,7933059319581075726472),(1878,140203236270257),(1879,4612172453921891459101),(1880,13960323248),(1881,7969822200040766210183),(1882,2398315440155648008200),(1883,3579091739247999860758),(1884,999917878962176153),(1885,4686035998008270037021),(1886,572025878662783005),(1888,38388006895683748747452445),(1889,85837127740363342447091732),(1890,139102986404013),(1891,4612122919274464043068),(1892,4612122919273994035229),(1893,123622995624126564679229460),(1894,38386973864499874327928852),(1895,38386973864499874328125469),(1896,7969961822626411495577),(1897,950370032562618505),(1899,569517707998579934010404946054),(1900,959382182840967316),(1901,37782510954696409709248534),(1902,9408979024651870707902),(1903,58488567378209363114513462012817031212),(1904,6493974569610265034833),(1905,15839584420),(1907,15839584452),(1908,959367887847833733),(1909,972895731307823254),(1910,7859128219301800099880),(1912,12618036868861838041110),(1913,1148544911526002863),(1914,63473212966837899587181743815665336364),(1915,626468994656067309355330682942),(1916,14942245541958624911366),(1917,12544348973407935283220),(1918,9408978994413220331693),(1919,117111478493331),(1920,1148539963119648940),(1921,828761849185149061),(1922,123709756711113),(1923,1035925232349929606),(1924,1139540463198052540),(1925,1540353673946374166),(1926,972895731307823239),(1927,563003285842878486),(1928,14020966716625669070893),(1929,1013431975439237273),(1930,1013431976379097248),(1931,137454457340082),(1932,990910679573217413),(1933,1062972121566273712),(1934,12544222866020157857817),(1935,4612068869479248314397),(1936,140202632265903),(1937,436899747228958742),(1938,1013431976714756297),(1939,8117540287063193264261),(1940,1013431976714305681),(1941,4686035991409254187037),(1942,1017934476562047109),(1943,136903425425472),(1944,140204511650014),(1945,17114833116),(1946,140202833731774),(1947,11363577191111095369757),(1948,1017921280006226052),(1949,1121514519010779269),(1950,89464347903048400192700433),(1951,9335178530960543547549),(1952,1139548160517480621),(1953,9372062935482716618805),(1954,84627943648308485461057558),(1955,3210102802479491235860),(1956,972895731106570390),(1957,8302025743299115630788),(1958,1441187619047546897),(1959,8302034753246813757597),(1960,1013428677710028948),(1961,999917878962176135),(1962,8191327264457945718919),(1964,16711950551),(1965,972895731106242695),(1966,1139529467276435661),(1967,139104932823208),(1968,1261048029516054545),(1969,9335025395928627650713),(1970,1139528917520195737),(1971,972891332455989384),(1972,139102986592444),(1973,118211795869897),(1974,137454121795765),(1975,9408852908468806017232),(1976,990910679572783251),(1977,16980082875),(1978,1071986467646464175),(1979,572025879401078837),(1980,15053034108739421585474),(1981,139102986346670),(1982,9150490364358582894632),(1983,1071983719337238694),(1984,8302034751047790502041),(1985,14647043593583743614985),(1986,1017930627264356485),(1987,761196308224704647),(1988,16980336853),(1989,4685968444013859700798),(1990,62871706577752443885592712),(1991,7563957791726800871560),(1992,139103321890973),(1993,4381532852081860014238305399152790),(1994,7969952822025367265413),(1995,140201625723056),(1996,15839387824),(1997,999917328870744217),(1998,68009493665100585403318407),(1999,193520556802135),(2000,569519521424225367597751271558),(2001,140202833797292),(2002,140200686035079),(2003,84122774044758),(2004,101166211055763),(2005,140203236507859),(2006,950367285595668612),(2007,1013428676904648840),(2008,262463238002884740209226858500),(2009,123314344747336099095494722),(2010,1148524019194314902),(2011,7859159753297432559769),(2012,114859759342613973703311405),(2014,7969961814927749488775),(2015,139653010940109),(2017,3468379745758248083481),(2018,16711950489),(2019,16711868569),(2020,89464348038143194538647559),(2021,140204712779969),(2022,1121501872479453332),(2023,123314344747337198137344066),(2024,986374640124461203),(2025,10367534088020646502422),(2026,1441220604597878837),(2027,112713432309933),(2028,436896997979660308),(2029,4686035998007800537108),(2030,9372008965413839175854),(2031,140203236311206),(2032,16711950549),(2033,1585335794821341257),(2034,887308094182588581),(2035,10331293683941938372633),(2036,139102986338472),(2037,3468379732013882744852),(2038,8523368657784785150085),(2039,15838355505),(2040,15385147560759206117436),(2041,959366236768223379),(2042,140204713033900),(2043,15503909071),(2044,436896997912944662),(2045,10330415394599534272529),(2046,4612235510914549817373),(2047,3800466176181677662233),(2048,1148554259522642124),(2049,15839035461),(2050,7969961797884849471620),(2051,139102180974737),(2052,1148541614467629209),(2053,9408965503956914069638),(2055,139102986289309),(2056,1261030437329993745),(2057,7969961819876021706887),(2058,1720444885033271343),(2059,118211795820692),(2060,62871263900930670324727948),(2061,69521204585161854402232454),(2063,12544348973408069525524),(2064,1585320401322975249),(2065,15976668343618211487769),(2066,1139547059999383758),(2067,1540300898059345987),(2068,136903493353625),(2069,1117016417478811854),(2070,990909030104375444),(2071,1013430327178821792),(2072,63473212966837899587181743815665393708),(2073,16711852233),(2074,12618036865012607426579),(2075,262474421489161483201370275844),(2076,6641530511650326749316),(2077,108202919607636519910301769),(2078,139101174472881),(2079,1013431976714739913),(2080,68010268698602296885616785),(2081,1013427027637182621),(2082,954862087519248519),(2083,12618036865013211799574),(2084,1148538315932745878),(2085,68009936535594184767242373),(2086,1013431975707672733),(2087,14020088513049064382509),(2088,66498779238544706290983045),(2089,1022438075987951764),(2090,193520556818509),(2091,106114617516182),(2092,119311306506264),(2094,1121515609998917656),(2095,1116979029519540358),(2096,68010047283621970371149960),(2097,2515281262251981731506388558430236),(2098,1013430326172065945),(2099,7315431461),(2100,104465953792135),(2101,130855843766437),(2102,262470492037476332790507159556),(2103,869299194304897169),(2104,13208364209916566986790),(2105,122060287959187),(2106,76473265962750964663812252),(2107,1076479072627450006),(2108,139104060407987),(2109,954848886466486293),(2110,8302025743298779947161),(2111,562997787881807901),(2112,140203706155199),(2113,99517547618454),(2114,968389931314954393),(2115,549710667369995835210221011076),(2116,7121222419309793493125),(2117,129755526832261),(2119,1787965337627713540),(2120,262474421489152474352848510994),(2121,119687567288493311217205314),(2122,1648378493358686257),(2123,12147957893),(2124,1148555359906676908),(2125,262470492295739760873408970758),(2126,995412629462950021),(2127,8117526774615043907717),(2128,1022421581635739802),(2129,1135030266232430748),(2130,1540300897388216345),(2131,115461787683026678271713342),(2132,77077839584549018143350918),(2133,968375086901149849),(2134,7969822190145161552008),(2135,8707818078075520057476),(2136,63473212974271282552515532387802103852),(2137,11363757328497979400217),(2138,76775939693587300212023321),(2139,37781330178397317089099784),(2140,8486358059002610696360),(2141,65289853400915678338285701),(2142,139101174177937),(2143,631414709962848943903983452295),(2144,119861063303365),(2145,954875284611965077),(2147,7969961814928219381896),(2148,534855084150575985353580265617),(2149,8302034749398522790045),(2151,1139534415213011077),(2152,8191327264456402321558),(2153,15089914069593136472110),(2154,17614238568164229386743457245607403566),(2155,124826276812127629019258942),(2156,97020982960991158001016894),(2157,2150190453584401461496005454520324),(2158,4612122914324849532953),(2159,11363464594523139940357),(2160,936859236700323973),(2161,6490680590218210865775342848057392),(2162,106397868775004646683508752),(2163,1261055729318830105),(2164,17613609744133712665672854680073576454),(2165,423386198426460168),(2166,968378385838686361),(2167,89464347903039054343864345),(2168,1035941177416278183),(2169,572025878662881333),(2170,15237474523479968129046),(2171,2576175538225075449395465035399212),(2172,11364333881070241357844),(2173,886468435344661454830715985993),(2174,314474552969101674194794111049),(2175,12987079838376689066064),(2176,15384967400829514850329),(2177,65289853441461269392728214),(2178,22065294554938933353062420),(2179,115758705980227952252215369),(2180,65288783381669163635449991),(2181,1148524020201029792),(2182,2150158270771006118245676664365097),(2183,1387177408666705956),(2184,14093884496543895789647),(2185,2150098845719447346883892655210500),(2186,122113314174702019414540329),(2187,12130544221903226470881691335905116169),(2188,5679337158002905117586178705793049),(2189,46525555980963722766791369219669041177),(2190,99135754491495030840434713),(2191,9408970011955728621740),(2192,15089828501747556081668),(2193,127007888842916),(2194,126035017979635242799374362),(2195,1585320400853246025),(2196,7084410015749225414812),(2197,14905541226988472623148),(2198,8117540287059971874949),(2199,990910679572783237),(2200,1071986468787331217),(2201,13208422760010325221414),(2202,1139534415682314385),(2203,954875284611965065),(2204,435579043897361968613270922097335309008913),(2205,16711868617),(2206,13023838211936405069853),(2207,1585406721173233756),(2208,10330568516986596392967),(2209,1148536666665394383),(2210,262470492369558262365773406226),(2211,1148524018992881814),(2212,1148524019798188182),(2213,140202833830081),(2214,436899747228958745),(2215,869295895099048086),(2216,572025877991792700),(2217,99516943638678),(2218,16980148388),(2219,812186592599899355134134648836),(2220,11363487112520941248532),(2221,8117504253867792375965),(2222,89464532510089730620424200),(2223,1013420430366113945),(2224,17114652870),(2225,1013430875927584921),(2226,119688268305299409180672066),(2227,1148515773058433174),(2228,1783483730917580844),(2229,6653125571957956327228293180325929),(2230,1585407273546293342),(2231,1139534414273028249),(2232,869294245831606438),(2233,1540278906820042759),(2234,11363433064927097757716),(2235,15089733919010300411908),(2236,140204511649982),(2237,1013430327178879126),(2238,140204511576257),(2239,99135754523020228232028167),(2240,16980598980),(2241,2576128490155799620174094440808492),(2242,896317493064442005),(2243,138550612819992),(2244,1148541613527924911),(2245,954848891298914397),(2246,1139540461251690660),(2247,228704928890967),(2248,139101375791268),(2249,13154754724),(2250,13154754729),(2251,981897982156013608),(2252,106114214764697),(2253,14020088505352482988085),(2255,14905446628856040955950),(2256,6198808639032118452264),(2257,8264952076524132671509),(2258,28412966764657727445843988),(2259,1441291535378817084),(2260,810733705034899477),(2261,12819341489),(2262,12617949353),(2263,9150598490336890831049),(2264,1139547060267884750),(2265,1117024113858846924),(2266,1148557009979408575),(2267,140204712902876),(2268,7895909108658213396501),(2269,9408852906269715611783),(2270,1002763471934451529142858489922),(2271,136902083084340),(2272,1387212592636002324),(2273,572024229194113084),(2275,1720444884026662977),(2276,136901614051380),(2277,423386199433322521),(2278,1585320400316342301),(2279,1013431976446238880),(2280,12953575596),(2281,9371648620262064889941),(2282,841831266642862133021270769670),(2283,139102449631420),(2284,4685896368825353805844),(2285,900803494196871191),(2287,475424592351676239263497379922),(2288,15089819494548301324294),(2289,32039854985043498058162180),(2290,1391626030229389320),(2291,1441221704109383721),(2293,172884213733421723996520405304915589038133),(2294,16980345028),(2296,869299194305134752),(2297,123708011643037),(2298,1148557008301703325),(2299,1116978479696093205),(2301,77077507466587350813245574),(2302,515044718533180521813973803150),(2303,3813571725788089097428966604677465285943738412),(2304,896317492863058052),(2305,1144015472569794708),(2306,4686035992509906690073),(2307,8080646798916378140820),(2308,436896998315434009),(2309,31133049971391630768676889),(2311,67103426741923787264565398),(2312,101167217819798),(2313,53174799168554637821301394886822797337),(2314,140204712845519),(2315,124258304303237),(2316,113812943798447),(2317,572025878327337020),(2318,12483698833),(2319,1261048029516038161),(2320,65289669010057028514816145),(2321,869299193499558033),(2322,990909030104375449),(2323,138001461330070),(2325,69288544883578605848372787587114876972),(2326,1261037035473543173),(2327,12987079838376689000521),(2328,15089733919008555704326),(2329,7859249837935705792647),(2330,6247608626919592062976466960687140),(2331,2150098845719558013830939430526982),(2332,972891882211803271),(2333,1441187619047645213),(2334,423386197285609491),(2335,119860794826885),(2336,12618036868861837647879),(2337,3800452665380647936007),(2338,6789194547778630762632),(2339,21103644591356310488466182758950354988),(2340,139654620258367),(2341,17114652865),(2342,17114833084),(2343,8117549295912521187534),(2344,4686035992508765642769),(2345,968378385436033177),(2346,102770058275970783923052564),(2347,200118431686700),(2348,5679337158002905149120721946222617),(2349,896320791397974151),(2350,139102986444973),(2352,8117540287063461625989),(2353,118209849376915),(2354,8117526774615043711123),(2355,990909029500035219),(2356,2150175607069564678944540112306220),(2357,136903694426164),(2358,990910129816895621),(2360,2150158270771006149771421596925961),(2361,71334740884036637108084869),(2362,262463238002884740209696759812),(2363,8818579599613415014568),(2364,1004350550357254152),(2366,99139185689483229163495449),(2367,572025878663102529),(2368,12544348973408069525572),(2369,436899747228860438),(2370,4612122918174616764476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612989 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279459d807317fd 0x3f1c2e4892d2346 0x26cc4f983ad0206 0xe6422181e11306) (w 0x2ff407d802312ae 0x54c3b786c7072e 0x158c68440fb9276 0x54e2a586bc8207)) (q (w 0xcaa0f0c3b11071 0xeb43ae87551016 0xcee1a5832a8433 0xe741e68e41230d) (w 0xd3e1fe8cde8697 0x105417082db1dbd 0x21f21ccc66b1bc6 0x42c0bb8f831ff2))) (q (q (w 0x19c45618b7a82ef 0xf361ff8efc8737 0x41821ebc15d152d 0x197c8e544a58a9e) (w 0x15c63388a3c8ac7 0x177e321865713f1 0x29022ffc2bd1355 0x1f82305cfd5164e)) (q (w 0x1f82356c0f5127e 0x247a357c0f5203e 0x17c44ca46b1957e 0xc6409a83408d8f) (w 0x1cbe1c58af48e07 0x6644c78077087d 0x1e3e70384128edb 0x202e004909d24c1)))) (q (q (q (w 0x201c52d885f0525 0x2a4a149c3b11002 0x2fea48fc6150efa 0x11ee31083ad08f6) (w 0x481a4abc5331b01 0xccc3d6498f8ace 0x1e1c31f85671e2e 0x150e2a18e688667)) (q (w 0x262a4cac009087d 0x54a4d0c9772342 0x3d44d841538406 0x17144d849b9935e) (w 0x344ca49b19366 0x3a9c2e489ec932b 0x17542df89e2937f 0x285e430841293f3))) (q (q (w 0x298e4be85c91301 0x27e44f085c913e1 0x29b66c6869a93f3 0x26fe4df85d513d9) (w 0x3e2a548cab923a9 0x2a5e2948a938e4e 0x27c2550c39f17a5 0x28ec6cf4aa7a1ba)) (q (w 0x6040858f829477 0x2b167c181809587 0x2a2e08b91e51515 0x197256dc77b17d1) (w 0x131c35986bb03fe 0x19247b84b1989a2 0x156c0ae8f46964f 0x2d2607d898508ce))))) (q (q (q (q (w 0x30e416380b5232d 0x1a0c35386a91212 0x3c047b0896f0d12 0x306c18a8c3b164a) (w 0x47c011836316e6 0x22944048b49020e 0x12242ad815d0b42 0x247407d898508ce)) (q (w 0x2d2632a8f5e8d4f 0x422a0a9c64d02a5 0x487474542a18542 0xf2e1e5802296cf) (w 0x1b8a5d8c5410781 0x1c3c7144bdf88ba 0x8041848f8c97c7 0x194c2de8ae897d3))) (q (q (w 0x2fd60a2926c95d3 0x382603ce650045 0x4ec76c4c3985aa 0x337e5fe89889897) (w 0x33f6216903d0851 0x2f94070804d1c79 0x30326bbc51f0166 0x373c0774d8d8e3e)) (q (w 0x1847c1908f02fa 0x17c459140ef80d2 0x307e1f48c1e9647 0xeb40a3c1470045) (w 0x36e64bb87931342 0x2cda417c1a7105d 0x43047734b378a92 0x3dd43e24dcf8e16)))) (q (q (q (w 0x37148944def8e6a 0x2472732c7850f8a 0x2ff44bb90dd1f8e 0x2fe40114e6992fe) (w 0x262c5f08e6917f3 0x103c1f4896e9cd3 0x216c40185ac9d17 0x3bb448e8e8b1302)) (q (w 0x25dc0838db915da 0x3a2e011857317fa 0x3f3274cc5d5169d 0x34ba75fcbfd02aa) (w 0x3b568238d2f8ab2 0x2004588845719b5 0x44847c1811b17e2 0x261c4bc84c510fa))) (q (q (w 0x34bc51b4cdb89ae 0x2ff44bb8ed519b6 0x3a644be90350ca6 0x179a697c0fb130a) (w 0x3e0c5f845e78c2a 0x131443e91211dab 0x3b9633389749db3 0x3b9443e8ed91589)) (q (w 0x23d44798809157e 0x261c4bc90351a5e 0x25f423385e709ae 0x34be07d89851d32) (w 0x3b660be81770301 0x3b9476c815919b5 0x295c4048a5b116a 0x179c69788a5113a)))))) (q (q (q (q (q (w 0x25e474c897d08ce 0x3ec4c284d7130e 0x1f4a66dcbfd12ee 0x57c0ac9093002a) (w 0x5f40c18e5b168a 0x2d2c40088b7102a 0x34be31481170fbe 0x1d7418782b523fd)) (q (w 0x335430a8fd5082a 0x1f7c52b885f0656 0x20043ff88071622 0x41c2d68e99875a) (w 0x25e4697893d19b6 0x135c07d8985130e 0x336e5fe8977075a 0x198433382950e5d))) (q (q (w 0x396c5a281bf056a 0x22dc40a840f082a 0x18a43ef8b4b10b2 0x115c2cb4295875a) (w 0x24f409d872f8ca6 0x135c4c38979052a 0x24742ec8bfd12ee 0xeb49424d2f99b6)) (q (w 0x3ff276ccbfd12ee 0x3b6481b877d0cc2 0x261c314810f0242 0x2ff44bb80fb130a) (w 0x3b64397893c9db3 0x24742ec84d7020e 0x2fe44c08d2f19b6 0x477a66dce691316)))) (q (q (q (w 0x8c4708d2f97fa 0x25fc4c586210ab6 0x3b66734898119b6 0x4a145eb877d206d) (w 0x2fec08981270cd6 0x25dc4c38ed9075a 0x3ec4c284d717fa 0x336c4bf898b0c42)) (q (w 0x14d276cce691302 0x6046cf8f8300ba 0x295c4458809116a 0x1f4c2d08835114a) (w 0x43481b86672126 0x2f747878eb7023a 0x3b6448e8c211d7e 0x135c5fe898712f2))) (q (q (w 0x18842ad80fb130a 0x260466d897f1316 0x2ae48c7405d9cd2 0x4364c086210d5e) (w 0x43229ac1390045 0xeb45fd4835820e 0x25fc41a805c9117 0x1764c58e6919b6)) (q (w 0x24f44d086c71cb5 0x28dc44580230272 0x218452b88b711e6 0x22644488ab9165a) (w 0x25e42ad86210d5e 0x25dc07d89851316 0x702357c10717fa 0x22dc40a86a109be))))) (q (q (q (q (w 0x18a414a87df1696 0x2bb46dc813b127a 0x261c4bc86af12fe 0x41c5fe89771316) (w 0x1a2c879898c852b 0x3d4c0b58f49232e 0x25fc5768565138e 0x1b1e3108e408d5f)) (q (w 0x3a1c8cb868d1ea9 0x21ec0b586c7131a 0x4f409c812d1342 0x1abc310888b0046) (w 0x262c14a89810b9a 0x41c02e8bfd12ee 0xa5662880228273 0x19ac70f91a507d2))) (q (q (w 0x36e44c0897702ba 0x2ff4083810d12fe 0x3a6431287de8d5f 0x25e474586c79002) (w 0x25dc07d8985130e 0x4344bf8db91302 0x1aba086cbfd020e 0x41c086817d02aa)) (q (w 0x218440d87e8821b 0x157c2ae83b10746 0x39b45d988bf0d4a 0x732352c6211caa) (w 0x22642a08861181e 0x15642b58efb232e 0x6e4352865f0b72 0x34e4570804b00a2)))) (q (q (q (w 0x484468a8251007a 0x31441b1831507d2 0x41c07d898712f2 0x1884610810d12ee) (w 0x55448e8bfd12fe 0x25fc31088bb1212 0x16fc2cc8a63020e 0x4e448e810d0ede)) (q (w 0x48aa02ec98b00ba 0x157429488010526 0x325c51d817d0eaa 0x41c4c3897900ba) (w 0x16645318bfd12ee 0x1dbc2df897f0c42 0x262c09c891d021a 0x11142968b1e80bb))) (q (q (w 0x298c4bf862100ba 0x4342cc876f0b7e 0x262c0838139123a 0xc5461d8d5080bb) (w 0x1a2c739410d86c6 0xc64011413989a2 0x119c75f889a839b 0x8c07d898512fa)) (q (w 0x1a9647090288633 0x438a357cb730045 0x2184404881b01de 0x21f429988a50fe6) (w 0x2c5c52685a3098a 0xc642338ff90c4a 0x3c3c35785d512fa 0x8c352891d1d7e))))))) (q (q (q (q (q (q (w 0x2ff44bb898712f2 0x3be32f80fb130a 0x293c0ae81772349 0x46940bb8a4c8633) (w 0x2e5c312831882ef 0x25f448e84670bce 0x261c4bc85d50bb2 0xeb432f80fb130a)) (q (w 0x3aca18ccbfd12ee 0x18545eb436f86de 0xc643b746a58efa 0x260402e898b01de) (w 0xa448b440ef9cd2 0xeb45d98e4f0b0a 0x156c79181631bf2 0x25e4148c6211116))) (q (q (w 0x197c5fe8977130e 0x24fc5aa8d2e8633 0x156c31083190046 0x1744c580ef12fe) (w 0x2632077ce691302 0xcf41ce9151021a 0x25dc0118363062a 0x31b446c410d97fa)) (q (w 0x22744be8a5b0baa 0x189481b85a302ee 0x26144c389790c22 0x42c352832101f6) (w 0x25dc1d691a50236 0x3b1c8a6417797fa 0x25fc1d6815d02ee 0x25e44c3866b0522)))) (q (q (q (w 0x2dd40bbcbfd12ee 0x119c9424319821a 0x3ec4c2831912fa 0x2ff44bb810d075a) (w 0xdbc897887a8633 0x164449e876b0ad2 0x176418c86110c52 0xa444bf8177123a)) (q (w 0x261c4bc866b021a 0x3162086cbfd12ee 0x3bc08641779572 0x262c02e8e691302) (w 0x2f343ab8bd280bb 0x4fc14d40ef8756 0xdcc011410d8ba6 0x226447a8bf28523))) (q (q (w 0xa6c40b81c08537 0xf5401143198c5e 0x89e113802286df 0x8a19fc33f0045) (w 0xcf40114373947e 0xd8e1b18022867b 0x8a1dec3bd0045 0x50401143c98792)) (q (w 0xd061a080228283 0x5420a5c3210295 0x4c401141518642 0x4b609680228263) (w 0x8a09ac1350045 0x524011413d827a 0xcde19b80228293 0x8a1b0c3610045))))) (q (q (q (q (w 0xc841ee4315862a 0xc5e18b802287ab 0x8a1e1c3c30045 0x8b401143c5878a) (w 0x8c61188022845b 0xe0a11ac2350045 0xc8411b43838642 0xf7619083e0846f)) (q (w 0x8a19ac3350045 0xf6401143398672 0xf865ca802287b3 0x8a357c3211841) (w 0x306c01147e9984e 0x20d659e80228fe7 0x8a45dccf50045 0x2e3c01148d999f6))) (q (q (w 0x242665b802291c3 0x8a4bccd290045 0xc841f2498798f6 0x271e6c9802287cb) (w 0x8a51dce0d0045 0x36bc0114a3f9afa 0x2a26544802294c7 0x8a4b7c96f0045)) (q (w 0x3c0c0114aed9a0a 0x2cf61908fe8963f 0x8a1efc32107bd 0xc847d64b559fe6) (w 0x2dd65ce802296e7 0x8a581cb030045 0xc847f24b8f9f22 0x2e761909044972b)))) (q (q (q (w 0x8a512ca250045 0x425c0114bcda106 0xa2e190828a97e7 0x8a5c5cb8b0045) (w 0x480c0114bfba2a6 0x306e19091a2981f 0x8a610c3212351 0x34040114c27a35a)) (q (w 0x2d965b280229877 0x8a5bbcb770045 0xc840494c51a42e 0x16362c680228127) (w 0x29ba636c3212251 0x128c0114a6f8642 0x31ee7bd80228947 0x30264bc3211e71))) (q (q (w 0xc8481c40c18642 0xde61bc8022996f 0xe4266dcfb70045 0x3db401143918642) (w 0x2f261908bc899eb 0x8a1afc35f0045 0x3e940114cfb9cd6 0x29161908a449a03)) (q (w 0x26922b7c56f0045 0xc8448749a58642 0x18163028022921f 0x164a1cac3950045) (w 0xc8441345938642 0x34167748022904f 0x242a68ad1710045 0x4844011490b8642)))))) (q (q (q (q (q (w 0x31e663c80229a53 0x2dba697cdeb0045 0x46140114b6f8642 0x356e6ad80229a73) (w 0x8a1b8c3710045 0x1c0c0114c25984a 0x35f684f80228e07 0x3982695cd2b0045)) (q (w 0xd2c0114d938642 0xcce19980228697 0x3992011cba50045 0x1d7461f43218642) (w 0x6c00c857d8afa 0x27ec07d89f4974b 0x36e62e381389b5f 0x13f264dcd271935))) (q (q (w 0xcc2693c0b5089e 0x1bc65f4deb8442 0x38368c08cf0997f 0x1c343a884eb0da5) (w 0x101608d840489d7 0x39866d780f51405 0xc5e18b83c30681 0x1adc1e1c20512a5)) (q (w 0x6d2732c6110c5e 0x1a1c78a41b58c06 0x33348d786bc9cd7 0x39ce11d85c309d2) (w 0x3a2e2dd8565249d 0x7826f0cde113d5 0x1a1481541e18746 0x3ace27688ee9d33)))) (q (q (q (w 0x29745a64eb78bfa 0x3c9c5cf4a5d8c52 0x1a0c31e8e2e973f 0x15942de8d748d07) (w 0xdce1b083729d7f 0x4042632c13f18c9 0x218440491e7246e 0xb9c34d8e4f117e)) (q (w 0x295c40181029d8f 0x44aa081c85710b6 0x21f4081840f075e 0x189c30b86691082) (w 0x1f4c6c48a729db3 0xfb48958833030a 0x103c1d791e71ad2 0x19a476c8d1315ca))) (q (q (w 0xeec82a8dcc830b 0x20245728a81117e 0x2b968f383af0ffe 0x28ba539c10914e5) (w 0x22fc5188e5b22da 0x40c684880915ca 0x40e53989d71446 0x2d9451783b31db5)) (q (w 0x3ff2572cb2102ba 0x295c2844b658eaa 0x296c19d45099502 0x4764518433b9622) (w 0x36263bd90b09a13 0x18e43228f6b0841 0x1a2c3e144219d2e 0x12c42d84dcd8f16))))) (q (q (q (q (w 0x1c2c78444a7894e 0x16c682a887c8963 0x1f8276cc11b0fa6 0x5b461240f581ea) (w 0x12240a18a1c8fc3 0x1a5a774c3650b32 0x2ae445a92810926 0x156c51a889d14ae)) (q (w 0x288c01f80f50c42 0x114518403f9dd2 0x288c07a81bd2496 0x24d234bca1d13ae) (w 0x298a774c3671ffe 0x47dc46e8eed8796 0x3bbe08380f5126a 0x2ddc531834b1461))) (q (q (w 0x20c48a434b82ea 0x376c0d089451d3a 0xd2c092895303fa 0x407c0838ee91dde) (w 0x227452b8ab9116a 0xfc4c48697146a 0x1a5433586210bc6 0x156c2cc84890ae6)) (q (w 0x1ddc50a403f81ea 0x49464a41a1807e 0x178e07a83b90ab6 0x30140aa8a771e3d) (w 0x3bcc2168429053e 0x28d450e85e307fe 0x224452b820b06ce 0xfc50a855b1a86)))) (q (q (q (w 0x68607a81a112a6 0x28c41ff8cef22f9 0xd9c0d0865f0cfa 0x30ec01f8a150416) (w 0x68601f8a150416 0x50c4a988931439 0x166424483650f7a 0x50e01f8a1501ea)) (q (w 0x295c53f8f0b1cc9 0x3d1440087ff1572 0x285407a81431312 0x15cc2cc85e9007e) (w 0x24d408f815d0912 0x3bb48fb403f8342 0x2294404817f020e 0x1cc0de8a1d208e))) (q (q (w 0x57401f83711312 0xfe2ad81a1126a 0x26c2a580b72031 0x3d2406a8f9311de) (w 0x82c2e3917b033e 0x453c14382850ada 0x5b41b389d9063a 0x417c76689528287)) (q (w 0xd541f48ddb020e 0x50c50a867106ce 0x276418e91491462 0x19c476741a182da) (w 0x3547598be486e3 0x148c5f24429850a 0x10a423e85b90a2a 0x26c16b80b303c6)))))))) (q (q (q (q (q (q (q (w 0x27642b6816d031a 0x10a682f819685af 0xdc44a983cf05ae 0xd541f491491462) (w 0x9440d08143142a 0xc748a7828524c6 0x6860b6836713b2 0x2a0482f8a4911ed)) (q (w 0x3a7404d88b5032e 0xa1c0d08d6f05fa 0xd9c1aa83e9229e 0x12240a18a150ce2) (w 0x276418e91491462 0x46644a941a182da 0xd541f481a106e2 0x12240a18a1506ce))) (q (q (w 0x276418e91491462 0x3b3c4a941a182da 0x285433881a103fa 0xd5451883e90286) (w 0x12244ec831d2292 0x20ba0a1c16d06ce 0x37417183f5074a 0x157c22380cb0fa6)) (q (w 0x16048ea875d0eaa 0x22d43fc8ab91786 0x19c434c88bf116e 0x1c431181250a66) (w 0x127c23291d48343 0x22e43788ab910e2 0x93c34c8a1d116e 0x28c42d491470cbe)))) (q (q (q (w 0x275c4c480710342 0x2454299803d02da 0x254c3118125040e 0xb5e1058a1503fa) (w 0x3af415387a9145d 0xb14518841b04de 0x3ed45828765180a 0x2bec82b82470d46)) (q (w 0x7f450a895305ae 0x2c0b683670416 0x24540d08a3085af 0x26240258077228e) (w 0x6e40a88f87032e 0x2c1b389d70ae6 0xab43684077807a 0x3efc52281db08be))) (q (q (w 0x63402685b90c12 0x1ec400584890ae6 0x311c51741518b8e 0x19c46bf86110c42) (w 0xf3c0a88197020e 0xfa48e887650ed2 0xfe42d3835906ae 0x404c2e38a1502da)) (q (w 0x36420a8c3670286 0x76e14389151ade 0x1884156cea9145d 0x22dc55c846523aa) (w 0x14cc0388e9d1706 0x3014378810703b6 0x12c1258a1d032e 0x19c40a88051049e))))) (q (q (q (q (w 0x1dc4a9803d06ce 0xb5c80985c7142a 0x5464c4816d0286 0x54451883ff1935) (w 0x285403b895306ce 0x50c16b90130b8e 0xb14922407782da 0x91c3518fb5180a)) (q (w 0x50c005807720ae 0x6da03bc16d06ce 0x474464d4143850e 0x417c0cb80270286) (w 0x9e002800706ce 0xd645ab8ea907c9 0x28c20a1d1d1180a 0xa7c5178ebd2216))) (q (q (w 0x255c6b7415187a2 0x6de20c87ab145e 0x6dc5188ebd0559 0x254c0a1828702a2) (w 0x335c2e38a15004e 0x9e03b816d06ce 0x110c11987192319 0x28bc45b8ab90b02)) (q (w 0x4943388ebd0d32 0x360451741438c46 0x50c51883cd02a3 0x14cc0fe895306ce) (w 0x82c50a8207122a 0x50c1e881508287 0x254c10389150a66 0x50e1058a1503fa)))) (q (q (q (w 0x2e020a8c7c51461 0x19c40d0869908d6 0x2624378807102a2 0x287482b82cf0eca) (w 0x1354602914f06b2 0x14cc311814323a2 0x7f450a891512a6 0x1dc013820b040e)) (q (w 0x9e4eb836702da 0x1de5888ab924a9 0x288c01f80271411 0xfe110915c804f) (w 0x131c268865d12d1 0x332c8d886bc8287 0x4dc09584c882a3 0x12244fc876e826f))) (q (q (w 0x6de17984268343 0x28220edd23f097d 0x46ac3a4424f87ce 0x2dc48eb42ad98c2) (w 0x479c1d79246858b 0x2df45b042cf881e 0x2bfc4a942d786ce 0x3b4c2eb8c6a86e3)) (q (w 0x13b432d43d19dfe 0x19ac5638b4a87f3 0x18a43ef44198772 0x144c4ca447d8772) (w 0x114436584bb09de 0x3b4c2b387670bae 0x28ba1e8c3d11dfe 0xd1450a89530832)))))) (q (q (q (q (q (w 0x10f21a2c24f020e 0x106625f84b500fe 0x110425d8095192d 0x114445d8eff087a) (w 0x13be2eb83d11f2a 0x12ec31f84790689 0x22ec277807f001a 0x149c3088b511896)) (q (w 0x14ec2a7922509da 0x175c1e88f950832 0x221a1a2c4511dfe 0xf4632d8b070e16) (w 0x28bc4a986691d75 0x1d0c3e190331462 0x9b413383568833 0x282220cc4190d92))) (q (q (w 0x28520d0c5730342 0x153c0d08419120e 0x25c65b80f90b6e 0x18045a880290296) (w 0xf442b385fd0c7e 0x13b42a785530a76 0xd1422884bb096a 0x266c65b897a81f3)) (q (w 0x46541a2836523a2 0xf4220cc30508a2 0x3dac2288ad915d6 0xd4182823689df) (w 0x148e5df8d3f1fae 0x8345a88029012d 0x3a944d186bb16de 0x23a42a7834508a2)))) (q (q (q (w 0x1aec06f874e8b4f 0xa45b78b5081bf 0x8da2d4c451011a 0x19c452e45e384d6) (w 0x28bc50a89531462 0x149c3a18be11b9a 0xd40ed84bf0da6 0x108480b84510052)) (q (w 0x1a5c839843c8d2f 0x3bc0f281788d2f 0x204c4dd8807037e 0x42cc55a85231096) (w 0x405c08386110ede 0x16c32d8bbf043e 0x13bc2fe83f9097e 0x28541dc84510842))) (q (q (w 0x1dbc49a8a2f12a6 0xd1421084ef0d2e 0x181c24341e581f2 0x1c148cd43f9898e) (w 0x9ac3f2874b11ea 0x41ac4dd82372166 0x16a4851851d0b4e 0x114480d84870956)) (q (w 0x24d40f280f90c22 0x28bc10f8953068a 0x2d443e68f1684d7 0x40ac1e885670c02) (w 0x3e41fc826b08e6 0x178c3a5426b83ca 0xd428e901b20d6 0x1c2c81280931c66))))) (q (q (q (q (w 0x11441358aeb15aa 0x28241a2893501f2 0x1f44518409383ca 0x25c38282d915b6) (w 0x169c4dd874f01be 0x12ac2d490a30a3a 0x406c7528487145e 0x24c89191550da6)) (q (w 0x79407c834508a2 0x23a432d4093a066 0x364c3b380811a7a 0x209c2c98b5115aa) (w 0xd142288093000a 0x15a4796814a8127 0x24c2c785970ece 0x32049c34508a2))) (q (q (w 0x10fc69e80811ece 0x3dc43b3856716e6 0x24c228858f225e 0x10fc29d923281bf) (w 0x11442b4899516e6 0x3429d847481f3 0x9b456f89d883cb 0x12d45b18553012e)) (q (w 0x4cc21e84410976 0x7941a280f916a2 0x24c06f86530c82 0x16a40ed409788a2) (w 0x24c06f8641012e 0x3144267409388a2 0x263c3b3899503ca 0x33ec0a38b4f16a2)))) (q (q (q (w 0xf4204bc4510126 0x10fc25a858f0a9e 0x33ec21e84c9099e 0x25e04b84510126) (w 0x37e0f285452471 0x76e62887671511 0x76c22880df012d 0xcdc90040978126)) (q (w 0x76c3b48b510da6 0x159c228809319f6 0x19a452f40df812e 0x28bc50a8a310ef6) (w 0x1c143a187c30342 0x18445758f0501be 0x3d4c91c85270c02 0x17f467d81db09a6))) (q (q (w 0x159c22880930b1e 0x398a06fc76f012e 0x313480841a18cd2 0x24d450a891503cb) (w 0x1dbc06f84bb1efa 0x2d440838f05068a 0x149c2b3858f0c22 0x25c26992390aa6)) (q (w 0x11440498cfb03b6 0x26240f2893481bf 0x2b7c0f2ca15122a 0x37c5b1822d066e) (w 0x184491c85270aa6 0x134c5a8858f020e 0x76c04b8f050ace 0xd14228809319f6))))))) (q (q (q (q (q (q (w 0x25e59287c48127 0x37e32a863f07a1 0x76e2b485671329 0x34fa135c64124c9) (w 0x1241ad43d1860a 0x496a1fcc4b90096 0x8c4369443d80ae 0x51c82944738e1e)) (q (w 0x1d1c29080de88eb 0x1c2c73f8af71e66 0x12ae04985cf08a2 0x317a07cc56701f1) (w 0x180c7148af907ba 0x2c943c586410bfa 0x39dc6c68a6087bb 0x10f41fc44bb8ef6))) (q (q (w 0x2c9485381ae87f3 0x227c00b44bf87d2 0x23f42f986251012 0x2904902927f1206) (w 0x47445188a990186 0x2a741fc83e9164a 0x285451185730912 0x287422884730b9e)) (q (w 0x17542de8a092246 0x5e5b187690126 0x1e74061c96d11e5 0x276438184ef873a) (w 0xd0228ec767180e 0x282428e814909de 0x1b4c38287690b7a 0x175450a8017180e)))) (q (q (q (w 0x1d9c22880930b9e 0x427401d401796c6 0xc5c4a9403b9afa 0x40441468b5d020e) (w 0xd6c4e3824b1532 0x29041f4818102aa 0x22d443088091502 0x1b4334869f117e)) (q (w 0x14741af8989153a 0x245401d80971462 0x14ec25987450e86 0x1c1400b85270aa6) (w 0x1b4c3b087690ece 0x28542b9848916c6 0x16f42ea8a090b9e 0x5e22884730126))) (q (q (w 0x554531839d1db5 0x180c7638b551376 0x4d4135905312a6 0x275c2288c0713b2) (w 0x8b44c482351446 0x14ec0ed8e33002e 0x22d452b92410a8a 0x149c2a989150d3e)) (q (w 0x19a42b98489153a 0x16f450485cf142a 0x24c2ea81bd143a 0x28941258d148077) (w 0x1b5c12c424b862a 0x92c54c82e704c6 0x2a0425f8e790076 0x1a7c45f88b5105a))))) (q (q (q (q (w 0x87c22884730cd2 0x16f450481bd143a 0x1b42e78a150a4e 0x8b44c48553122a) (w 0x24c54e85d5002e 0x11d201dc5730912 0xcdc576424b8c82 0x2b9482982111376)) (q (w 0x18a46a8865f1d6e 0xec518824b12a6 0x15cc2448a9d068a 0x114423985cf142a) (w 0x154c2de8a09002e 0x24c2ea8e330a76 0x254c31481e48077 0x79650a8107028e))) (q (q (w 0xe741d98a631375 0x1a8445b8a5b0f3a 0x40b4308864112a6 0xec365870503ca) (w 0x151429d8e3303b6 0x28541a285270aa6 0x114404985d50b9e 0x298201dc017045a)) (q (w 0x1e520f2c77b0cd2 0x22dc52d8cf50ef2 0x18442c18f9f0497 0x175450485cf142a) (w 0x3e7c50442598b7a 0x173c2ea8a150b7a 0x15a4125426b8126 0x2a0425f83f913b2)))) (q (q (q (w 0xc542b9826b116a 0x16f401d86cb0e0a 0x11442398017046a 0x24c2e785d5142a) (w 0xfe459290b48497 0x40b42ac856913b2 0x92c3148953028e 0x28542b98489153a)) (q (w 0x1c1412c83150b9e 0x16f4504803b0d96 0x11cc00b82350baa 0x792125c4510126) (w 0x34d43a742598c52 0x254c12c8a3124ee 0x26ec715856f06ba 0x114436587050496))) (q (q (w 0x5c11685cf142a 0x16f450481bd062a 0x92e01d80930baa 0x289493b82f30e95) (w 0xc540de856f06ba 0xd4c783874a84b3 0x3f4850426ba4ee 0xb24783828d1672)) (q (w 0x9ac19a87470ea2 0x17541a283f913b2 0x8d422884730126 0x1b1412c8315037a) (w 0x5c116803b0496 0x1d4416c8d5281fb 0x2a6407e8b251462 0xec12586c504b2)))))) (q (q (q (q (q (w 0x16f450485730912 0x5c116845108e6 0x282200bc0930baa 0x28542de803b8cd6) (w 0x3f604985d50b9e 0x22fc23088090245 0x1eb2091c69b1136 0x2382125d02d0672)) (q (w 0x409429d8cf11cbe 0x1b2c3b087670496 0x5c517870b22aa 0x5e04985d508a2) (w 0x22fc3f291c119e1 0x45c51886690d36 0x14ec4a987610956 0x409432a86cb043e))) (q (q (w 0x2a74228870b22aa 0x173c50a85730912 0x24c2de85d51412 0x466a125c611002e) (w 0x3392061c7050186 0xfec71487c50bfa 0x9640f28a3084b3 0x1c1438780c31376)) (q (w 0x2efc5b186d30ec2 0x28242e78a1508a2 0x92c51786110b7a 0x79600b80930baa) (w 0x295c9208cc70501 0xaf44d58837046e 0xe9c1db8305116a 0x12ec34d8bab1cee)))) (q (q (q (w 0x87c51189d71c7e 0x13fc71986690ef6 0xa7425d425991de 0x19043298e3304b2) (w 0x1dec3348c7112a6 0x45f2135c6111462 0x1d447cb87611d6e 0x1144387829d0d96)) (q (w 0x92c51781e504d6 0x28542de8a09002e 0x15cc2448a9d0b9e 0x30ca140c0930baa) (w 0x34fc4c48309186e 0x196c1dc811707a2 0x48a14eca2f12a6 0x1ccc3e4865f02ba))) (q (q (w 0x38cc14e865311de 0x9ac14083fb07ba 0x15cc2448a9d08a2 0x16f450485cf142a) (w 0x92c5178611002e 0x79410f80930baa 0xeb433585848247 0x79410f81231532)) (q (w 0x1224308824b145e 0x28242e78a150ae6 0x5c04985bd0baa 0x414c69e81da8247) (w 0x7960918451205a 0x3302125c1071fd5 0x147c28ca10706 0x79469e8cd101f2))))) (q (q (q (q (w 0x3f4125902d20a6 0x16f4504834508a2 0xeb42ea8a9d0246 0x24c2b98a99002e) (w 0xfa413240fd8912 0x21645e48509081e 0x2c443d68a39006a 0x28c43b090531086)) (q (w 0x1c2c79986cb246a 0x114454c80fd145e 0x175450485730912 0x48c00b80930b7a) (w 0x2ee4518424b843e 0x73c4a98cb71776 0x47441b28427085a 0xd1469f80f9205a))) (q (q (w 0x28542b98489153a 0x47b4517821f0b9e 0x5c04985d50246 0xc141178451232a) (w 0x149c7ec40f98496 0xffc169426587f2 0x366c0be426584ca 0xffc518815d1ab2)) (q (w 0x99485c426b87d2 0x1da4142926713b2 0x3064135870f0d96 0x2dcc8168107046e) (w 0x48c8f68a2f01f2 0x282400b824b08a2 0x2a742e78a150b7a 0x24c2ea85730912)))) (q (q (q (w 0x32dc128835a84cb 0x1da41358265104e 0x306438781070d96 0x2dcc11b902d050a) (w 0x28242b98489153a 0x92c8f68a2f0b7a 0x5c1a284510246 0x99604985d501f2)) (q (w 0x21f44048cc71a05 0x29e430a8625114a 0x3a947148a3104b2 0x14ec66884b908c2) (w 0x15642b38d3d09fe 0xac816905303ca 0x1400980350466 0x28bc07c898904ca))) (q (q (w 0x114410f824b23da 0x275c2b98489153a 0x28242e78a151446 0x5c04985bd0baa) (w 0x1d0c1fc40f98246 0x30dc73141e58f8a 0x92e1fc85270aa6 0x1f148b3873518ad)) (q (w 0xee471f8a3107f6 0x4cc07b89530c52 0x12e48058a3081ef 0x18a41dc80291c7e) (w 0x28244a988270296 0x7961fd81e48297 0x28c433491d10495 0x52c0a289d903ca))))))))) (q (q (q (q (q (q (q (q (w 0x26240838a0901ee 0x28c41fd87c481ef 0x1d0c48a806d0342 0x2a7407b85270aa6) (w 0x173c50a85730912 0x28bc89185bd1412 0x1c3c3b4876122aa 0x2d8c82981070da6)) (q (w 0xd14091845101f2 0x24c2ea8989002e 0x28dc76584c481ef 0x185431286c7113a) (w 0x30c1d6833b0432 0x2a744c480f71532 0x288c4eb85730912 0x16f450485cf142a))) (q (q (w 0x28bc8918a1d002e 0x1c1404985d522aa 0x2d8c82981070da6 0x30e091845101f2) (w 0x17548aa80fd145d 0x3de22880f90126 0xd4c4cd92671cad 0x17548e883650832)) (q (w 0x414c3b480170126 0x1b4c387812316c6 0x30c182845101f2 0x574414401781ee) (w 0x1e148da4093843e 0x95486d832c8187 0x19dc33f88aa81ef 0x3f676c832a81f3)))) (q (q (q (w 0x602091c2310681 0x19c46ca414ba11e 0x39a47ac89828343 0x8667f0898883cb) (w 0x2e1c8db87331b09 0x262410c898300ba 0x25dc57f8bf88497 0x92c4c6898917fa)) (q (w 0x24f2125c2191306 0x260c02e824b1692 0x1d1a10cc9890432 0x3d7c6c285150a42) (w 0x8664c482190e16 0x86402e8fe11305 0x257c4be42199312 0x26044c1855b146a))) (q (q (w 0x26247af81e500ba 0x92e10c897f113e 0x92c47e8b931315 0x92c7af89888497) (w 0x96666f89768497 0x1c5c8cb424b8496 0x1cf453e868d0d16 0x8644c4805d236e)) (q (w 0x46da132c24b131a 0x9ae10c873d0d0e 0x9944c18f591311 0xa7608f921e8503) (w 0x24f215ecfc51311 0xaf448e8e850d4e 0x119c2ce889d1572 0x156c4c4895f12fa))))) (q (q (q (q (w 0x9ac4c582811302 0x92c4c682651306 0x2622125c21912fe 0x92e125898501f6) (w 0x15f2132c5c71d71 0x1b2c3668443043e 0x3d7c0f2426b823e 0x1114296849683cb)) (q (w 0x3cdc3ae8c628503 0x14346f842d3824a 0x44ca196cc11119e 0x2622159cda70566) (w 0x1744c441e583ca 0xa6c4308c6e866b 0xe1c4d0862f17ba 0x25fc07a855b127a))) (q (q (w 0x1a9c48e89770432 0x92c4af897d057a 0x260c5fe897f1302 0x79439e898900ba) (w 0x19f44c643378432 0x92c0f28981066e 0x92e69080f483cb 0x2fe219bd07f01e9)) (q (w 0x3d644c080f520fe 0x262449e821912fe 0x15b40b785b886bf 0x171423f8e6e870f) (w 0x48144c643d18d0a 0x26042ad83dd8d4e 0x193431e919707a2 0x24740f2864f1316)))) (q (q (q (w 0x262a1e8c21912fe 0x24740f2864f07ba 0x260410c897f0ab6 0x25f415e835f1312) (w 0x41cc58f887a87bb 0x1a142e2831506c6 0x1abc4c483d107ba 0x25fc20482bd123a)) (q (w 0x262c4be86110432 0x193431e91970c9e 0x96612c81e506be 0x9644c187930669) (w 0xcd640486b0857b 0x1c2c47087350559 0xaf44c5878519e2 0x197c60f840e86bf))) (q (q (w 0x44f403b869b10b2 0x8644bf81250756 0x465a1e8ccdf12ee 0x24f43218657242a) (w 0x794308835f07a2 0x26044c582591306 0x8644bf82bd01ea 0xd7e6fc91d483cb)) (q (w 0x2ff48eb8b7112ed 0x86412c89831312 0x7944c682bd1316 0x7945fc898883cb) (w 0x160426c884683cb 0x86489d873c84b3 0x1764c481e500ba 0x86628183ad1645)))))) (q (q (q (q (q (w 0x262215ec4cd0681 0x1744c181e512be 0x37ec3998a5480bb 0x36606c841483cb) (w 0x1d743aa8b0d1e6d 0xf465a58b2d0afe 0x28221eec64b1625 0x1721fcc9eb1de2)) (q (w 0x3ec453437b86f6 0x1ff4446441991de 0x11d634088ee88a3 0x11fe83d8c211251) (w 0x131c74f80d30519 0x165c4928c248957 0x12ce6ad81411c62 0x212225ccedd1e65))) (q (q (w 0x40c225dd22d0fb2 0x14dc431432d865a 0xa437144bf90fa 0x13be2e19040899b) (w 0x49a2284cc2700b9 0x2252286cedf1d1e 0x2c244aa451d8c22 0x42a43754523a316)) (q (w 0x296c52345378dd2 0xeb48f545459572 0x1d843d445678ab6 0x2ffa2bec70b0d9a) (w 0xe74308858380ee 0x278c8eb8f5f00e6 0x1dbc4f885db023e 0x93c4958bf91fc2)))) (q (q (q (w 0x2e522c9c93b00ba 0x49342be8e0d12b6 0x94c1ce859781f6 0x46c0338c328b4f) (w 0x165e129859680cf 0x46e44f886551679 0x93c129892b023e 0x187c2248b1a8b53)) (q (w 0xc44079855f10ce 0x17c03384bb1092 0x21645968c3300e6 0x212c403817d1622) (w 0x110c62b405f8662 0x252c18d8f1d06b6 0x290c6308ba7051a 0x1394803805f141a))) (q (q (w 0x27e40be855302aa 0x201c596891113c6 0x30cc425806d00e6 0x3ec4e48a050662) (w 0x1dbc49585931402 0x165c2d3824f04a6 0x3a543a3405f8b52 0x12bc461825704aa)) (q (w 0x27c42f280771abe 0x184422185870d7e 0x1c2c7af86d30d9a 0x169c2d4805f043e) (w 0x164c07d8a030ede 0x2fe4127892b04a6 0x3ce116805c80bf 0x17c116c93b00b9))))) (q (q (q (q (w 0x131c268865880bf 0x17e02f8c028893 0xf42257c11f11d9 0x32c0fb43d1824a) (w 0x36743dc45878cfe 0x165e104827a8b27 0x17225bd23f096d 0x73419f427784ee)) (q (w 0x15bc4e345a7825a 0x1756127816d0b53 0x176e4f08623128d 0x27622f1c16d1799) (w 0x44220b3c16702d6 0x206c66945f3840e 0x180e33589f28bfb 0x27ea303c34513d5))) (q (q (w 0x40a48c5463f802e 0x5945f988ae8cb3 0x474450a829512de 0xd2a14aca630792) (w 0x269c63c82952316 0xa565fc8a630796 0x29421a5c60d13f5 0x196e2ea883502aa)) (q (w 0x1966314865912a5 0x1dec33bcb771461 0x1a5e53189a718f2 0x2afc32d8c09035d) (w 0x1e6447588f314ae 0x356c2b9839d0d2e 0x269c63c82950cb2 0x119c1488a630796)))) (q (q (q (w 0x181c14a41af8baa 0x6bc50e429597f2 0x298c178834f17f2 0x285414a83150522) (w 0x82c61d41af97f2 0x28c20d7c1af0523 0x2bbc41a8c791fb6 0x16644a28a15111a)) (q (w 0x50409e81070baa 0x4f61488bfd035e 0x1720d7c3e91ae1 0x146406a407d80fa) (w 0xa1417e908901d6 0x41f2041c083040e 0x1062148c64d0a92 0x404c6b642958ebe))) (q (q (w 0x40140b590be85fb 0x107c5438b5e869f 0x67c1ac91d107fa 0x3d247df8afd0aae) (w 0xd3c7a98f5b1dd6 0x5ac0cf820b0be6 0x40146768eab200a 0x9cc02e416b9d56)) (q (w 0x101c7568c6684e7 0x3cc21a7d1610e5a 0x106634686ed0ec2 0x25e220fc36721d9) (w 0x20e228cc16d06c2 0x103c20a83ed05c2 0xaba2ead1e721a6 0xfec21545f385fe))))))) (q (q (q (q (q (q (w 0x19663898f408c0f 0x196e20a8c5d1b31 0x444928e911b85 0x177a008c16502d2) (w 0x154c91045df8caa 0x1a8e5fe89d88d2f 0x41ba2f8c5f10d49 0x87492646a787fe)) (q (w 0x1741be87708d5f 0x1b263438a068d8b 0x3d236bcc8d01e9 0x237407a46e3970a) (w 0x1c5e0a2880a8e07 0x2fa239ec4c71bcd 0x10040db47438a9a 0x10062008e7c836f))) (q (q (w 0x3d23a2ce5501e9 0xc5468a475f9166 0x1ee62b68e348f57 0x233a3dec3611a71) (w 0x4f43f047cd8dea 0x20e00280828fa3 0x2aaa3f0c89301e9 0x1bd4608480b8dee)) (q (w 0x20a62e590c89027 0x312120c6670481 0x191c06f40c585a2 0xace15c82b281bf) (w 0x12ca168c3ad0675 0x1c347433b827a 0x1a3e08f8bdc8967 0x1db2022c04501e9)))) (q (q (q (w 0x4745d2476d83f6 0xf461dc83d0905f 0x1721c0c38100b9 0xbec02e42f985f2) (w 0x8a6114805c85f7 0x172113c22700b9 0xc0c02e42ed85da 0xc16182805c8607)) (q (w 0x1721b6c36d00b9 0xd9402e437d86fa 0xc1e183805c86cb 0x172177c2ef00b9) (w 0x23c02e426984d2 0x25604a805c811f 0x172044c08900b9 0x1e402e4085810a))) (q (q (w 0x206040805c80f3 0x1721b5c36b00b9 0x90c02e437586ea 0x916122805c8487) (w 0x172124c24900b9 0x8bc02e422b8456 0x236046805c845f 0x172133c26700b9)) (q (w 0x91c02e426d84da 0x9c6138805c848f 0x172137c26f00b9 0x94c128405d84ea) (w 0x8de129823684a3 0x26a13ac2530615 0x94c04e409b84a6 0x94e1298382813b))))) (q (q (q (q (w 0x32f2185c3ad0d8d 0x110455e43838dea 0x35aa363c8850876 0x20d643e86f58c2a) (w 0x220a421c0f30d9d 0x2f844ec4847a1ba 0x22a41bc89d890c7 0x215443188811b6e)) (q (w 0x2762218c6c70862 0x10c621888af1eb2 0x10c621886a31105 0x1b2c36782a7046d) (w 0x10ec2208431054f 0x1a8e12486ea8863 0x211a375c30500b9 0x16fc3b8888106fa))) (q (q (w 0xdf645486c713b2 0x210c1be876f13b1 0x1dd21bec4410876 0xdf22e6c5cd0702) (w 0x134c7ac8a130862 0x44ec43f84c9099e 0xa9c2e6437d93b2 0x11044ec837d06f2)) (q (w 0xffc16b43798876 0x10c66a3835286fb 0x336a264c22315cd 0x1dc2267c31506c2) (w 0x47221c0c9d90702 0x110421d8771054e 0x10b21c0c38113b2 0xa9c11644d386ca)))) (q (q (q (w 0xa9e4ec84410876 0x498c21dc9d917f2 0x1baa136c02b04da 0x1d7456b444186ca) (w 0x1b1e1b590aa8b9b 0x2b42375c2470875 0x6c00a83270eba 0x2ff44db40158032)) (q (w 0x2ff44da40199446 0xbbc146401b81f6 0x2c74907432785f6 0x1344263859913d6) (w 0x211e310919a9087 0x417c23c82471da1 0x2542e5816d033a 0x25425e447986d6))) (q (q (w 0x2824233899690ab 0xeb4684486393d6 0x1a1423a4867945e 0x11640a2859488eb) (w 0xd9467344598aca 0x115c369487b8492 0x15947a5487f8e1a 0x220e18287509103)) (q (w 0x16b2442c4cb0e79 0xeb4198884b100e 0x224e08389351376 0x414c3d38a2f1106) (w 0x87c07988870ec2 0x1bc42a4887f0e1a 0x28244f58885143a 0x115c44084cb098e)))))) (q (q (q (q (q (w 0x17442e785d30c8a 0x1c7c1fd87c8910b 0x265c6458a310cbe 0x295c233815d190e) (w 0x152438688829137 0x8dc71580be9107 0x42848f848a78062 0x2fc10281d90392)) (q (w 0x229c3689053005e 0x39d436c402fa3a2 0x28fc38f86bf197e 0xaa43a689530da2) (w 0xbc17f80bd054a 0x221448a854909fa 0x174c49a888308ce 0x282450e85cf13d6))) (q (q (w 0x174432284571102 0xf94128402f8e1a 0x32dc215882706b6 0x1da482983091876) (w 0x8340a785d30da2 0x2f411b8c3a817b 0x13f405a80b723a2 0xbc106854b24e6)) (q (w 0x191422b88830e1a 0x187428084be805f 0x21cc1d981c1093e 0x28bc4088a57165e) (w 0xf7440087ff100a 0x135c08383390306 0x119c4eb8a230d2a 0x140c25f40bd80e6)))) (q (q (q (w 0x70451a849f0c3a 0x20144088a5710e6 0x119c0c188010ffe 0x21dc4048fe68393) (w 0x4243ed886b22ae 0xf41d981c9022a 0x15642b4843f145e 0x2f410d85950f4e)) (q (w 0x15cc34a84d7046e 0x119c4eb8a23110a 0x24d4039802f1376 0x28742e789eb0ba6) (w 0x191422b88811412 0x141425f40bd8ba2 0x21cc2b0903b093e 0x1ffc40281c9165e))) (q (q (w 0x41c51781830766 0x355435f90530f4e 0x2dc4a980bd0da2 0x49cc27e809f016a) (w 0x22142b9869509ae 0x287423389d71446 0x191422b88811412 0x27ac039802f1376)) (q (w 0x17442e989350b9e 0x1f3a05ec54b01ae 0x320c131823f004a 0x119c44f8b91206a) (w 0x4264388c2300e6 0xd0205ec70d0179 0x254c18a81470126 0xf745178b5d075a))))) (q (q (q (q (w 0x216c1738c77073a 0x2f448a82e70212 0x275c442857300e6 0x282450e85d3126a) (w 0x27ac32284571102 0x174401789bb0b9e 0x1e9c4498a2e8127 0x1d84829821f01e6)) (q (w 0x131c38688870da6 0x220450485d30996 0xbc2e8864508ae 0xbe265873d0126) (w 0x24e075804701cd 0x13f41528031046d 0xc62a4870d0da2 0x412a05ec12f1bb5))) (q (q (w 0x5a421d41098112 0x2f208ad0ad033e 0x41a421d40bd82ca 0x1da44b841c9822a) (w 0x5541ac835707d2 0x2a0452b82490dde 0x45403e843a83b3 0x403586348437)) (q (w 0x10ea000c81f086e 0x335c809806b8256 0x5b41b381fd0e02 0x98e114826e8257) (w 0xa96123817106b1 0x1aa19cc08f033d 0x5b40cf819b1f7a 0x67e1ff84d280d7)))) (q (q (q (w 0x183a21fd09d1e4d 0x3afc21f8e930c82 0x132e1b38bc4897f 0x25a0d6c1ad063d) (w 0x9441a940978e3e 0x134e2a680e4863f 0x9da280c45d11b1 0x3b5c775454b860e)) (q (w 0x173e78c8cb68b2b 0xd9c0028fbd02d5 0xc6c193416b8aca 0x17461b586c700ba) (w 0x452307c44f16d5 0x3c3421d4635a176 0x3cec3f946efa402 0x2ca43db47018292))) (q (q (w 0x16562b285948f9f 0x13323f9c04d1dd5 0x1243f944cd805a 0x207e1b08c0e8fe7) (w 0x498c1aa82cb04a1 0x172165c31d02de 0x21de1ac8357161e 0xc6c1ac82430519)) (q (w 0x9da440c9c3164a 0x2adc8b9488585f6 0x224e23386f1047e 0x17244fc0f316e9) (w 0x2bc04148a78492 0x2be18e91488107 0x2ba454c3a712cd 0x139c3e640af82ca)))))))) (q (q (q (q (q (q (q (w 0x22be1f38a149157 0x204459c87704e5 0x46ac13848bb848e 0x2142a548cf86a6) (w 0xfc43918d4a8a97 0x11bc514914091b3 0x144c0d9446f82be 0x150478d85b88a27)) (q (w 0xdec5a348dd8a26 0x34ac1a948e9860a 0xffc1ae83151a02 0x301402a825091ef) (w 0xc1472e82ff04b6 0x241e1ff8427036e 0xf2417882430f55 0x23842768dee8793))) (q (q (w 0x1e1438888530f4e 0xb4e55c82d28f57 0x16da429c365120d 0x16de2428e190bda) (w 0x3e6c0b684852091 0xa922f6c68b0ad6 0x110248ec3ff06ca 0x9da040c081048e)) (q (w 0x914025828d044e 0x1f143968250848b 0x5b48a487650802 0x1d3a492c3ff083e) (w 0x10c23a7c7332286 0x6da218c7350486 0x5c4f741b787ca 0x24f628a85b89277)))) (q (q (q (w 0x25824aac9a70f51 0xc9c3658c3112c6 0x2bc453583930ec2 0x1ef43e843938e16) (w 0x371413a874c8f7b 0x3b146a847d18e82 0x258e01c823692af 0x259e38782fb0ea1)) (q (w 0x3e824b4c53d1631 0x10ea4b6c6872376 0x23e668e88f915ba 0x1d9c05f803112cd) (w 0x1c342c784fd0282 0x43445e90c11ea2 0x174c63e81ff0a92 0x36fc5ec911e817f))) (q (q (w 0xa404c458f8e5a 0x8cc22d8d548053 0x81482642338e36 0x1c6e29e8cf688b7) (w 0x9c24b7c2051529 0x2421d4245848a 0x3e02004c00f001a 0x10f4651400d8ba6)) (q (w 0x3e8c11982a702e2 0x32b43dc87630eca 0xffc79a80090d0e 0x1cd468d400fa296) (w 0x23dc1de82f11cba 0x191422b803085e3 0x31f400440318ec2 0x14f431c8008877b))))) (q (q (q (q (w 0x82c0068c7d0d6e 0xc6c18f400d8ba6 0x7241828e5d000a 0x72605e8367085a) (w 0x2f41b381090435 0xef2084c5d30416 0x86e2dd8ccb1456 0xc7e15582a31dc5)) (q (w 0x332c66682910011 0x1c3c77142918416 0x1af427c8008877b 0x8ee2e1823b205e) (w 0x8ac05982f9055d 0x1c6411586cc85f3 0x1f404482a689f3 0x21dc11486ea80fb))) (q (q (w 0x18e618e807c854f 0x4b60b2812d0c09 0xdd412381711a51 0x1ee62948e4c8dd7) (w 0x1b22332c66510a1 0x21463c291f5153e 0x2243bc36b218d 0x1c4400448f7966e)) (q (w 0x7fc8e7800892e3 0x1a1c2e38db912d2 0x25ee0568d4c92ef 0xffc42984311969) (w 0x214e38790ae8863 0x423c03a8e831065 0x1d64178d7b02b6 0x24345864312ad)))) (q (q (q (w 0x1bf690a86fd1b7a 0x33545298d3b00e9 0x1f341684075823e 0x333c08a482f9152) (w 0x17740ff809506d6 0xbe638c82f8822b 0x4022113c2271109 0x1da415e47198f7a)) (q (w 0xaf636986cd0886 0x193431e81e50011 0x7963438f250b86 0x2ae452d8c2b1df5) (w 0xc0c614463d8c42 0x9dc25386d28607 0x15ac714822b0e1e 0x3e5c69f80090d16))) (q (q (w 0x129469b44a7860a 0x129604a85dd0416 0x4342366c8af1259 0x1ef62e3816d06d6) (w 0x229a442cd1f1e65 0x594201807d064e 0x29941b5896b06a6 0x22201c72d0492)) (q (w 0x1d842c786ed0a92 0x1bb66ec86871e62 0x1a8e43d87690d45 0xd6435180570a6d) (w 0x1da41b2824907fe 0x1064004453790f6 0x2220cc72d1b9a 0x1a8e90a87ab1b9a)))))) (q (q (q (q (q (w 0xc143968c7f0831 0x1eae34387bc8833 0x41ca3ded1731f61 0x1ec1bc8387095a) (w 0x7ec73d407b810e 0xde66fc88e2810f 0x1d8c3c58ca50011 0x48e1b78122870f)) (q (w 0xdbe1ec82311c01 0x488a256cfe30a19 0x3a3c420487b87fe 0x45a24abcd79224e) (w 0xdca1bcc3ef06f2 0x138c3e6437382da 0x3fc492b879c92d7 0xde24bec62114b6))) (q (q (w 0x2cc2f9497f847e 0x18c84d49818e1e 0x37d431d88f69307 0x1e2c00448f78d0e) (w 0x26163438f350f8e 0x26261f58957106d 0x211c7f88db512d5 0x25ae1d68a5b0c42)) (q (w 0x23824c5c3a71b49 0x1a8e92686a30e6a 0x22286c3eb0a19 0x80c341904d0e36) (w 0x264c004498d8602 0xbc24cac72d1bb2 0x3cd40048549001e 0x3852007d14b07fe)))) (q (q (q (w 0xbc61ff8925210a 0x46da492c06f222d 0x265e73f921501be 0x15687880550b71) (w 0x266e046822f04ed 0x9f613e88130efd 0x1ccc18d90f106b5 0x2ed23bfd09915f2)) (q (w 0x1dfe3bf92270486 0x1f0c3c683270e9d 0x10842b2896d0e66 0x214072474f8b76) (w 0x1bb6376874e9343 0xe023a7c13f17bd 0x43046ea4381827e 0x21ea4fcc1071347))) (q (q (w 0x5c493487b8612 0x7dc07881aa940f 0x474c4ff40f183f2 0x1744931807c83f3) (w 0x90c6a04a138492 0x28a618388a6944b 0x8ac2f980330da5 0xdec21245f38e1e)) (q (w 0x17547d9437b83fa 0x131251fc66d146f 0x290e331852d0baa 0x260e24b8983093d) (w 0xcc5d3813703c5 0x1b047738e090906 0x258477340338e22 0x347c6a2870b0066))))) (q (q (q (q (w 0x32e46e48af48067 0xdb41b58934826f 0x25861878aa08907 0x216c42f88030d61) (w 0x1ac466a89888d63 0x200458883ef023e 0x1b7a4c4c809117e 0x202446281830922)) (q (w 0x14a448188fd15ea 0x32e47c58d170f76 0x12464b08ab30752 0x320236fc36d1a61) (w 0x20243f28ab900ea 0x398c45f88b710c2 0x24d203ac11f0d3e 0x478a36fc6df08f2))) (q (q (w 0x2c4459d8331004a 0x21843f28cd4804b 0x29163368a9691fb 0x4552523cf331461) (w 0x2cec1988443043e 0x2164524cb11023e 0xba450b4a51881e 0x398c34f806f117e)) (q (w 0x1fec7238529107e 0x29441d4919f15ea 0x275c51183f312c2 0xcd44804a17823e) (w 0x104c84a87bb1206 0x47c33884910d62 0x1bf45188a1707e2 0x288c4eb884111b6)))) (q (q (q (w 0x2914309861f045a 0x1bf45188a1707e2 0x184c30f822d13d6 0xadc40d80f0866b) (w 0x1c8c09b8d171206 0xade33880f184f2 0x19b429487211f15 0x1c2c17c8e268923)) (q (w 0x3e2c29982f9922a 0xe7c8698cb90562 0x19c410b839d0752 0x284c50e84911f66) (w 0xcd4241893507e6 0x1bf451889d71446 0x184c30f822d13d6 0x37a46dd43358c22))) (q (q (w 0x232e45f88cb1206 0x8b4522c6fd2491 0x434c012884494ab 0x9630f86131f66) (w 0x141429582e91d01 0xea43fd883f00ea 0x288c012866d1566 0x122437e8a3113ae)) (q (w 0x1b7c08f8a5512c2 0x3dfa174c22d066a 0x287474082490e3e 0x19c403a80f104fe) (w 0x184c0dc8fb3101e 0x28c44eb8a230c3e 0x47c4b084890dfa 0x14ac17c40758dbe))))))) (q (w 0x1d433687271f16 0x295417482b1174e 0x8b437e8a31066a 0x435410b40758c22) (w 0x284c1f98a1d0922 0x184c50b8483126a 0x28c44eb8a230c3e 0x2e98dfa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1805979735667294212),(4,14631420108),(6,1013431976244813977),(7,9408875429215654707393),(8,8301723966934272868380),(10,227806659116024777021059047429),(11,1745097),(12,876608),(13,16710942784),(14,1207024627612819469),(16,9887797135016103903245),(17,869295895099056180),(18,1182071540534487999581583500826211281266917396),(19,9150454339406364483637),(20,7379382258550462029958),(23,123709622493389),(24,9261278952030099382313),(25,626467483277539988711807361177),(29,136353803935839),(31,89464532510094128935411720),(33,1288081174635429895),(34,38387305919405101037404213),(39,122607224676495),(42,569519521387309359252769136775),(46,828759099600601128),(47,139104932773974),(50,84634842762101855451463685),(51,2213848002167801323525),(53,65289927187891973445066884),(58,42041196473507357575730665415864918056),(59,15384998935372755279892),(60,79723788034088),(61,999917328266305673),(62,689131016530862120),(64,110513871708200),(65,869289846107152517),(66,79723788017704),(67,66498484090637877402304657),(68,84121834528808),(70,110510113595432),(71,84122371432488),(73,7674638256168252833927),(74,110511187370024),(75,140204511166575),(77,7379346223155702169641),(78,7379382251952721133609),(85,1148554259388358860),(87,140200685805715),(93,1013422626637553797),(94,7969952812676766965907),(95,68010194902617153861165209),(96,1139537709519003701),(97,140204712886463),(98,477902587829124472164515381380),(104,8781505959783715446919),(108,11806281034482084618249),(111,1139532216055480524),(116,1148541614803247264),(119,37782510824075525559132180),(120,211029054255711108461383086262315783107970575255330844),(121,11073388584),(122,8322211925),(123,419245490406791950403391823703690264518660),(124,2576128491969815615465634470051868),(125,2040039),(126,263425806174914808112259227325391812529505440630980614),(127,8523382169133892935827),(128,4685864848026679713817),(129,8052730660229118212312928069328921),(132,1013427027099983912),(134,1013427027905290373),(136,1040455223410811033),(138,1013420427614298152),(140,129660688737417497971761177),(145,801735851965055028),(148,20771337599837721755763337266649415684),(149,972895729965310105),(150,864792293793751092),(152,86321663205428),(154,117107988783156),(155,519972560299817519759766127567471764783148),(156,9408875425917187055816),(158,12953264180),(160,117108257234996),(161,76170628643448888942133404),(163,117108525670452),(164,117107988668468),(165,14647975838706609225732),(166,15238051027666000945239),(167,16980385985),(168,76473708689114533082038432),(169,1013428677172764817),(179,1117010915356762244),(181,7969961830873352577159),(185,4686035992509906731073),(187,15385021453372368724041),(194,172881056634404904272801227475779668123673),(195,428359293447726618612752400430),(207,1148524019664027688),(208,210015244525627),(214,7748474770410060284051),(215,7047228262035711836252),(216,986394433817002141),(217,1062963875161890992),(218,121508518396059),(219,77078319028741654399123509),(222,1892404),(225,619027450555939875047811031189),(228,569517707924716391022665662617),(229,467994533489602041545992814728),(230,12013690932),(236,124830114099704672834740264),(237,117112150016204),(240,15089999660526313381934),(242,1148541614467653789),(252,9371900838335818244189),(267,572010483352567861),(268,7708107968795214563182757821292597),(269,123709488275616),(270,140204712665277),(274,1315111018065862660),(275,828757448319205416),(276,95118829854760),(277,11611185192),(278,2039848),(279,11074052136),(280,11611185204),(281,138002468020357),(282,11074052148),(283,774709854475821097),(285,8744770119065946103968),(288,3837359664329499680776),(289,11745419304),(290,56221839806623085169639464),(291,11208286248),(292,15503515688),(293,572004987136647197),(295,14362550358),(296,1035923583015108649),(297,9150449853403419287593),(300,6896712543703496560643748416135188),(301,1148520721666113702),(305,55617081735400891926749224),(306,1013431976379170969),(307,91820295004200),(308,101716705206312),(309,102770058924566647511883801),(310,7932847639952155000872),(311,6789194543930004275240),(312,828759099600830504),(313,828753601908244520),(314,7084346957107567919145),(315,828759099466383400),(317,1013430875927609497),(318,940872212109517221909569691701),(319,17614096561584327188257083269163991089),(320,99135754568062822179741766),(321,307041168527758110209454997532),(324,954878033323925636),(325,864795044049289269),(326,12483674284),(328,8302007728899263537305),(329,1265580220942393389),(330,68010121106633660036661350),(333,15938549880221713530900),(334,10330559527381406785553),(336,107764019208325),(338,968378385838432296),(339,55616971018898857228566568),(342,1148557009174233277),(345,115465624213968196416708655),(347,211029054255711108959843584681659235446898222860460060),(350,102767402377213166832230452),(351,124807321944214),(352,126941269622481847775969294),(354,76472380410902299122606133),(355,62871743399174749788635270),(357,8486470648991214256169),(359,435582533303392589543607963695422059651101),(360,15385147566805177770004),(361,126041881028631935878340637),(362,16040190086),(363,1035934029919518873),(369,14610298719827592028177),(372,2821381863448296363575889708592069007907340328),(374,106114751782952),(375,11879702568),(376,77076990962256886170329129),(378,572025878663045185),(379,1139534415614607388),(381,11879686184),(382,569517707998593444808884486297),(385,58337681405931762861875240),(386,12953460776),(387,11879456808),(389,46691668915620048241965111134101348372),(393,139101979672721),(394,1466420),(395,842263300809064500),(396,4612068857383009550348),(399,15503696045),(400,631425893375221598867894272053),(401,119860593467525),(402,1072087508490764745174706987016),(403,12483698728),(406,4259615216634682837613948167347618413067747372),(409,76473265994280010949894196),(411,47834460495901),(412,65288783381669163635449896),(413,990910679572750388),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,7637744768020833730696),(418,14295834777),(421,14227767320),(422,16711852185),(423,1148544912935420097),(430,12953526324),(431,65969835572562788519445135619644628998),(432,12416393268),(433,16711622708),(434,12953526312),(436,1585335794821365789),(437,12416393256),(438,16711622696),(439,9334845229949743407156),(440,9150287691927305855029),(441,118210251923508),(442,12415565864),(443,8265145769249046364316),(444,419245490041708581165140276767419340472324),(445,58337681405927364815429672),(446,1148544361770221721),(447,101715093749800),(448,959350843269857414),(449,63473212974271282773939517164926517292),(451,77078282306412835560415436),(454,126035017979635242799349786),(456,5111711971772292256281481385705525),(457,9335065932173699252264),(458,1139508573870653492),(459,138555176222816),(460,479170744280076426255796091080669873537065),(461,572010484359241776),(464,14905446628856040898589),(471,1441187617906696221),(477,1585336894333083677),(478,15503564964),(480,9335115465172194959549),(481,1117016415599337500),(482,139100906020916),(484,106115556081704),(485,106115556941876),(486,1148557006153908397),(488,37782326446710080351412253),(490,7084401006900166230069),(491,3579060207452598640665),(492,139100905775156),(494,139103322087612),(495,1135012671898640437),(496,103366442385460),(498,1135011021691519029),(499,2039961),(508,103372308125991632708026390),(509,140200686117036),(512,140204511338671),(513,1148544908840575016),(514,11363433067675876794373),(515,1148544912935469256),(523,123709488226505),(524,1148544913002471464),(526,569520428376849001399881097376),(527,968380035508781209),(528,123709488275657),(529,8486484173537817460935),(532,614073875976916142143262752902),(536,9408875411621387935784),(539,14648255077280830267396),(541,9798992004),(542,109414159106183),(543,7969952819826344042629),(544,106114013265960),(548,1008927826794635420),(549,1459212463857246212),(550,9408956488511255027847),(552,9335169517714041733273),(556,8117535783463834329221),(557,1013431975707943069),(559,954875284611965060),(564,423386198627786759),(566,47189744013587044282383003896950980625),(567,31133049957863237821300743),(569,13154754612),(570,1117016417613045964),(572,9150553444991278194728),(573,15385147560759206092853),(574,15385147560757058314260),(575,954848893110493205),(577,12415467544),(578,1035941177416278150),(579,1035945575865442438),(582,139101174235289),(584,4685936918815461417022),(586,4685909891720541544477),(592,99135754491495030840303621),(593,76473265944737116312862772),(594,1013420430030217256),(595,9408807862025628090408),(596,12101951365465422479368),(597,515045625116864774940935815313),(598,7139717697535322551235190590914604),(599,3136216737648679788566),(600,139103322153148),(601,8117549285463603519621),(603,65894427067769522454855813),(604,1148557009845133502),(605,435607955214782188190436114303638191620102),(607,77077101647232625978974365),(610,15053020595190753755202),(612,487301963811353665401371977905545115148325),(613,106113610784921),(614,972895731307323525),(615,117110606078004),(617,7563957783479456989320),(618,1040437629144105110),(621,2515281262251981731508037960089628),(622,114860939934234693262360653),(626,13960208573),(628,1117016417478754461),(629,13758759076),(631,68010268698601747129802897),(632,1148544913673625793),(635,14499438108649850052614),(636,139103388934184),(640,968391028141760564),(644,12616892456),(645,8376949633909195151592244694401028),(646,479138343962291097193928092547015265075244),(648,128452427041132916653998094),(649,129756265242800),(652,1148536114023440436),(654,8154032906457613606972),(655,126457260597391),(657,1135023664799686749),(664,136354475008087),(666,86321931657268),(667,9408879926766961434664),(668,8302007728900203356305),(671,1117016417277452433),(673,8302016736648811298949),(674,15385147566806989971524),(675,1139523419156750481),(677,828752501121523752),(689,1004350551364116505),(691,2576175536713327825012629216698421),(695,12953575476),(696,38386973855486076594102292),(700,8032705751221024315005589015511069),(702,16980082852),(705,27808430067874118020268040),(706,37782510954696407897251876),(707,10552109610749409837073),(708,14094442976985704554590),(710,584376011005927966967048994868),(711,140204578758864),(713,4686022485557972779030),(714,69521204589672051367919750),(715,1013430875927552145),(717,1040449723772059783),(719,76473265944738765915865238),(722,175930383802428),(723,828752501658509364),(724,12953239604),(726,153937466564628),(727,122608969900183),(728,980554900497293909560847351874),(731,41210733378205472860082304990200381574),(742,841824919044295263234681782276),(743,4462664967283387007182228157538357),(744,968365189618532392),(746,123624471543818438381576233),(749,7822320292946741272648),(751,1139532215585316948),(752,119687567144357779625836585),(753,118209245290548),(755,563003285842878534),(758,77077507489113046001066118),(760,1711436584387829820),(761,7822320313293813948456),(763,1531276106215890964),(765,129661795582611912733114394),(766,71946615440029235647253068076711813124),(767,4095636594410694066220),(769,1008922871139590228),(770,864792293592432692),(771,9408708775685859410080),(772,122608030015634),(773,4686035996357056512053),(774,136903425425432),(775,118761014763656),(781,9408956494009484419229),(790,9372008965414309183681),(794,7969952807728964640904),(796,806228455133192232),(797,16980386011),(798,15385147560759206051860),(799,16644644948),(812,139104999710893),(813,22065294554938933353062422),(818,15385147560759608909850),(827,1116976830160551988),(833,1148541614735728785),(839,3394583760614417702934),(840,76775054659769705311027350),(843,7969898772232433508497),(849,140204712845364),(850,563003286044237884),(851,1148524020469309585),(854,53332153114649),(855,17114833089),(856,97020208170713515693719577),(866,16711688232),(867,968371787560853544),(868,1148541615004549206),(870,15033171992),(875,1531271707766267929),(879,968384431339667480),(880,13208620918393862373446),(881,572010484829167686),(885,118206560108584),(886,9408852909568250519592),(887,65289927318509558187573380),(890,193522435891291),(893,876630),(894,140204712845469),(895,77077544414117043620905126),(896,1121514519010517044),(897,12544222867120810532889),(900,200118431744044),(907,8043753310768690602117),(908,1148541614467260468),(909,1148541613930578093),(910,118210721669252),(916,1648378493358686254),(917,7424248318089640411994315257593902),(919,972894631258988692),(920,29319919473868719998050326),(924,37782769078483210838769672),(925,31434469571377318393446417),(926,127008224485581),(927,8227810873904600940604),(928,1144045712428351662),(929,923344037020311688),(930,1585320401457307733),(935,972895731307454597),(937,37782068178760806374227988),(943,436900846740611092),(950,534853873601235722806479700113),(953,16711876801),(955,123708011421849),(959,5172583968452009815595196687237160),(967,122113314174702019548758057),(968,1013428127551529110),(975,11363757328498919055401),(976,972894631259168916),(977,139102986444974),(981,9408852905716670996520),(983,4612122915424361234461),(986,115465919361883271307444302),(988,1585320401323024457),(990,465523891983560647902682038612027393589252),(997,8117526774611486359576),(998,490934144717930540),(999,4686022494354267422768),(1000,345768926414258358594878222341092171448361),(1001,1787965337157812228),(1002,3481897),(1003,32038674262801896899411984),(1004,1823994134176776196),(1005,1842008532686258180),(1006,68725181423645),(1007,15385147558008749203476),(1008,3800421139085892427805),(1009,1010196854899879905402200621122),(1010,3547445),(1011,16980123825),(1012,103915527053364),(1015,3318029),(1017,972895731307323527),(1019,3481873),(1020,3547409),(1021,1769972931565568044),(1022,1139534415078359193),(1025,3449113),(1027,3514649),(1028,3547417),(1029,33551455035463848864268334),(1031,3350811),(1032,3416349),(1033,4021795574921199894572),(1034,3514653),(1035,3547421),(1036,3383583),(1037,3547423),(1038,3252517),(1039,1143998428059172916),(1040,13960061073),(1043,702645114753835061),(1044,64987179291706597158600849),(1046,3547433),(1047,8458527413568682421854823132790804),(1048,14352044320389790793794),(1049,1783483730447679532),(1050,980554901198310718406918766658),(1051,1819512527466643500),(1052,1842030525603495980),(1053,127008694264009),(1056,14942340130748496445506),(1057,74961592138863465479716936),(1059,114852565035850290759737397),(1060,122113314269300151913193513),(1062,3991977687542609296293890848450006720660520964),(1063,124825649582289029129879566),(1064,1148557008301170774),(1065,7822338331539607421060),(1066,7969930299079226761256),(1072,3547457),(1073,103372308125991632708026393),(1074,168797668231353639991157475904853425307652),(1075,76776087821486491204755476),(1076,3318097),(1078,15200585535083281694728),(1080,3449161),(1081,3481929),(1082,3514697),(1083,7969961801733609947176),(1084,3318109),(1085,140200685805713),(1086,14610298737421724516418),(1087,14295867556),(1088,1148519071593185320),(1089,123708817023016),(1090,1148557008704274632),(1091,1062973771504853198),(1092,106397573658627413568462856),(1093,4612100396326712680468),(1094,139104865665236),(1097,31133455808773400778055687),(1098,4686035995259021303868),(1099,9298028309044310278294),(1101,8377249242904642378504770446499865),(1103,101165002293288),(1105,3514711),(1107,1040432680804614184),(1108,1387177408666705940),(1109,490943490566766636),(1110,139103322054832),(1111,15033639008),(1113,828753600968720424),(1117,905324690238660648),(1118,1013430876934185105),(1120,14056914437307206746182),(1122,3449191),(1123,3481959),(1125,15938558894019246301263),(1127,6973698020061322969128),(1132,14093884498193162969135),(1134,71334556403084549428527249),(1135,1040455222470844551),(1136,139100905914420),(1137,51177427936563469212387987540404125700),(1138,9335065929974743187604),(1139,51177427936563469212387987541813526534),(1140,1139516819134160936),(1142,2213848007114865426452),(1143,136354073264332),(1147,1148557008301654231),(1148,1148541614467653785),(1150,1950094376336465940),(1155,1148544361770221752),(1156,9150431838455087546420),(1157,76775276061225488577929269),(1158,900799093062967305),(1159,534854479835226631924347887669),(1161,1008921229388414992),(1163,123160269340877),(1165,4612122914324513988633),(1166,1148536115432579112),(1167,4612122919274396909628),(1169,548888),(1170,1480779323962796200058800211902473),(1177,1139540462795194525),(1181,139652271947848),(1182,7933045822529713258646),(1183,563003285574426649),(1186,136349710737540),(1194,1139548160517480500),(1195,122416726221243987983409218),(1196,1040449724912705683),(1197,139653413183653),(1198,153937466564616),(1199,16711950537),(1200,292768064599400468),(1201,887303695665373225),(1202,1040449725517078681),(1203,13960060968),(1204,76170628670472686065541273),(1205,1032479775274921298433243725868),(1206,631418941572179510276503748808),(1207,8301904132362797957277),(1208,139104127500494),(1209,4665489063924366819391797042790548),(1210,1585320401457242185),(1211,5172638440232512420829926620635289),(1212,1148519071593185332),(1213,53198639728292135961665617),(1214,126043946487514037456699436),(1215,28135088598325862856129281189829694053922877267972),(1216,7121289984300595519633),(1217,446468079780808867878734050117595882135570),(1218,1148541614467678398),(1219,828760197904244788),(1220,46691283527549217101363653676733210649),(1221,1711436584052023349),(1222,9408852909565431488657),(1223,986407079945412756),(1224,896269658335404054),(1225,15973753037),(1226,140203236532430),(1227,1148557008100319445),(1228,517285692445210994337682371364177278681104),(1229,905324691983474728),(1230,569520428118585573870426202308),(1231,68010268680586249578455185),(1232,62870636526974683537514536),(1233,8117549295362765340820),(1234,9297843628468399939605),(1235,139101174472756),(1237,4095636594410358423596),(1240,9187455935386055524416),(1244,1139528367697559616),(1247,1135044009858662472),(1249,1148519071996018838),(1251,106115623993396),(1253,572024229395660865),(1255,119998505593084561550655492),(1257,1013430876934693071),(1258,1148541614803321039),(1260,136349240836228),(1262,77078356169914581881782296),(1263,47522051017484428944849675546773340177),(1276,8117549295362765340693),(1283,117108189495320),(1289,8523364137139035349032),(1298,1139516821281759272),(1300,1040432678724239400),(1301,1013430327111753888),(1302,51178016225478991900676069276831260692),(1306,12618036868861838114889),(1307,435582533303409925237961878011202444369961),(1308,626473226892776360596723966005),(1309,869298093988110388),(1310,29319919527911915526496276),(1311,435582533303409925842719967248893776142377),(1312,1720444885033271358),(1313,3568292112821534112499934936021202642653323305),(1314,9335169512212657610815),(1315,139104865714302),(1316,15385724014912761929753),(1317,3468379737509561810964),(1318,3468379737509561810952),(1319,436896997308571656),(1320,76467694329885890590449689),(1321,11363577191111498047513),(1323,3383639),(1324,2810185),(1325,3416445),(1326,38388006895683749955411997),(1327,37783433354953239219109968),(1328,4612235516962065334364),(1330,130857387319462),(1331,140204712779965),(1332,435607955214782193932870705013816843116569),(1333,16980590812),(1334,4685968444013859799102),(1335,9372085527150213128245),(1336,255041945365640239257001074710),(1337,423386195674996755),(1338,28412966863747914364272657),(1339,1540282755446104086),(1341,1130524467246309524),(1342,140204713017564),(1343,1531274456680013844),(1344,3383679),(1345,4686036004055584063548),(1346,4686035995259021279292),(1347,1144045712428294318),(1349,37780887443024900887068680),(1350,255041944922882352690147565590),(1351,1540284404713701401),(1352,1032474032692810695355735900166),(1353,38386973864497126689980463),(1357,119307279958088),(1361,140204712886460),(1362,31133234447846165530722324),(1363,529902414494705247877689942041),(1364,1535763211222482992),(1366,2892119),(1367,3137889),(1368,210562987049040),(1369,38386863053418398359134228),(1372,3416405),(1373,118207835963539),(1375,3514721),(1376,2892097),(1377,983009018693486863787871092757),(1378,119996218102232281298157586),(1380,1013431976445812881),(1381,101709120864280),(1382,3449173),(1383,4686022485558174400572),(1385,9334921797191997907104),(1389,4686036004053637832752),(1392,109413756452999),(1393,19647332235247981995261972),(1396,7933059331129169125523),(1400,16980345020),(1401,139104060145843),(1402,262470492037476332793191841836),(1407,572010483352510493),(1408,8523224515654781575303),(1409,990910129816936500),(1413,9335025395928627650708),(1416,3416373),(1418,139101979771037),(1419,3579091736498750930966),(1422,119307279974472),(1423,828760198508224564),(1424,3468379734762661847065),(1426,17114325164),(1427,1013428677709635731),(1429,2398346974700297912356),(1431,3383655),(1432,1720444883154198590),(1433,16980492496),(1434,257513593465923049908695498769),(1435,1139534415682797773),(1437,15384967400829514850324),(1439,28413151353713248545480726),(1440,2398355985746165399560),(1441,140204712976577),(1442,85838345315539249942134796),(1445,15790975927630359339028),(1446,14020097521897922011165),(1447,7969952819276588228756),(1449,15168315597),(1452,68725651284027),(1453,4686035995257544884284),(1454,11806479192864413949969),(1458,4612122919273859915805),(1459,7674683292164526555269),(1460,13023838211936069525533),(1462,972894631259349128),(1467,1148554254690189364),(1468,3137879),(1469,175930383802416),(1471,31435650401713008532815880),(1473,31435650401713008532832264),(1476,900803498021822473),(1477,139098758258740),(1478,1711498158918287452),(1479,139103321694260),(1480,3449129),(1483,37782510954696409709330492),(1484,9408708773486836031641),(1485,4612235510914415722556),(1486,954848892909838389),(1487,614084758375580238029186572422),(1488,12581147876616525348872),(1489,3394583752915957235732),(1491,139100905914525),(1492,13825794191),(1494,572024229395562561),(1495,2150158270771006118234128973406212),(1496,9335115464621499588753),(1497,3579091739246523301948),(1499,4686035992510108016665),(1502,3579091739247999860806),(1503,13758963876),(1504,11364212270677036015666),(1505,12544222866021097578525),(1506,106115221422237),(1507,4612235516959917588540),(1509,13960061039),(1511,1711437685778513980),(1512,4612172460519632535612),(1513,2398355985748044693524),(1514,1071976571437711533),(1515,4612235510914550038588),(1516,15973613741),(1517,4612100396326712680473),(1519,972895731307413637),(1520,16711868629),(1521,140203639161025),(1522,62870636653085369849487502),(1523,27808430166937916458303496),(1525,1531291499445788692),(1526,1139534415213011092),(1527,29319845655362830996938769),(1528,1261037034399662085),(1529,10268745780),(1530,990910129816969349),(1531,37782326446705681499455508),(1532,2039860),(1533,91269733990452),(1534,2040001),(1536,15237582618667453587521),(1537,136903559659584),(1538,869295894830612630),(1540,193522570109020),(1541,1261030437330010129),(1542,130855843790957),(1545,31435650401709160040374280),(1546,886396504000112933669085683750),(1547,7859218300090709098629),(1549,8264825944947502260245),(1550,15385147558008749203492),(1551,140204712902719),(1552,702645110458195989),(1553,99135717629532080812924953),(1558,15385147558010427047996),(1559,193520556761168),(1560,16980394148),(1561,2213847999418284015624),(1562,15384967400829044949012),(1564,72239811696543703319511174),(1566,314466089824205014045945143321),(1567,11363577184513824161817),(1568,31435023117833409453539336),(1569,8117414155484079988869),(1570,123708548448429),(1572,2398355975300804952081),(1575,3579082725447514095624),(1577,139103389319341),(1578,1878069769794920477),(1580,12544222866021097775177),(1581,1585320401322893335),(1582,2629913),(1586,990910679572750469),(1588,1002816059322052934992117514246),(1590,7084410015748688412725),(1593,122060220833945),(1594,3800466178931396591689),(1595,1441187618913329169),(1596,138548733771828),(1597,139102986289204),(1598,1013428677710028960),(1599,15973589168),(1600,1261054628464893974),(1601,89464347903039054343880729),(1602,1121513418626170952),(1603,12618144960200697258009),(1604,13208364209916567248966),(1605,124825649627337670324174870),(1607,1022615550694565007523274342422),(1608,129755526881444),(1609,38388006841633956350369812),(1612,262466865186185465618499870747),(1614,139650863194285),(1615,15503769766),(1619,1040455223679312073),(1620,1013428127350202515),(1621,136353871487108),(1623,12618144960200965808201),(1624,28412966764657727714304022),(1625,4685909894469320687636),(1626,106115557081245),(1627,5756068781163868618805),(1628,314470321470415540720478142508),(1629,124825428261900238379884582),(1633,1117003218775326857),(1634,5756068766866458976280),(1636,37783433354946641343717405),(1640,127008761307337),(1641,47522051017481406482645613344060481540),(1642,11807303351597028188180),(1643,7969822190145161576581),(1644,972894623742074901),(1646,106115490054304),(1648,130856984846512),(1649,29319587400947447055491097),(1651,1148524020201046182),(1652,9372081020809457844379),(1653,1013431976379195542),(1654,8523368657784918974599),(1656,16980590780),(1657,69823399128566814393819289),(1660,15839125671),(1662,1139516821349007520),(1663,124257968726189),(1664,140200685658164),(1666,959367887646138420),(1667,108202919607636519171989542),(1668,76775939553963615659139092),(1669,129757473218736),(1670,1135012671898640540),(1671,9372062950878026932277),(1672,131403989008559),(1673,1445725305884565583),(1675,4685968442362645954608),(1676,1121512868937465940),(1679,1139537714150539464),(1681,3874197750006850342286161172889608),(1682,4686035992508765798448),(1683,71334740861516989435453585),(1686,4686035992509906690070),(1687,9335020892328060756020),(1689,16980082781),(1695,13758963888),(1696,139101174472878),(1698,16980435108),(1700,1148538315932352583),(1703,1720444885033214017),(1704,17114579116),(1706,138004548583588),(1707,1139540462862106693),(1710,32039670540121858879045636),(1711,3394583752915957219336),(1712,3579051193653321211912),(1713,10921224683490514436137),(1714,2211045119104011747347490360803356),(1715,1130522268155822230),(1716,1261030437598470149),(1718,8486470664937689784454),(1720,4686035998008270356542),(1721,572010485097603134),(1722,9408812373322977894601),(1723,569512871704852527901645709457),(1727,38386973864503724162400276),(1728,4612122914325856165917),(1729,9408979024651467980990),(1731,9408979024651333779644),(1732,7748194943147648823083879971110956),(1733,1117002668414541833),(1735,62871559003799854209179781),(1739,14647975849154721423385),(1740,1261048030589820950),(1741,3137817),(1743,1585335794821406800),(1744,1013431975439507609),(1745,990910129817329812),(1748,36558131129543863999969552932295352328),(1749,262470492148165809933201719312),(1750,1040453574143418569),(1751,14227914836),(1752,999917329072070806),(1753,140202632290356),(1754,1711436584052072507),(1755,2535563673064374704558034179661849),(1758,140204712632477),(1760,8457975276292525074958909565992966),(1763,99135754595081671299113028),(1765,210015244607582),(1767,1139537713949221070),(1768,140203236507838),(1769,235859270705246),(1770,990910129817288852),(1771,99135754491495030974652441),(1772,140203236532443),(1774,1441221708136063035),(1775,108312969494662),(1776,10331293683938851233812),(1777,175930249584699),(1778,1040449725718405270),(1781,11363464594522804396052),(1782,886464203882927368394676707396),(1783,1148555359772344495),(1785,623989487689483388551901184148),(1787,140204712624301),(1789,981902929958609095),(1790,14021056788617746849869),(1791,2576175537922622588514282166984740),(1793,15503908999),(1794,194065480204296),(1795,14905446628855839596585),(1796,15503999151),(1797,869298094524989615),(1798,16980148412),(1799,1711471770773463132),(1800,1148548762098712766),(1801,9150584978438899777668),(1802,972895731106521223),(1803,140203236540614),(1804,999917329072046230),(1805,31435650392705809278091272),(1806,108202698242201285109817351),(1807,2398355985746165415956),(1808,176473294143496),(1809,1121517267924459668),(1810,1139547059999326365),(1811,9335115471767049961629),(1812,140202632290476),(1814,490931946432856068),(1815,1013431976714281105),(1817,136354073288905),(1819,2398355975300804935697),(1820,631418941461494533986939224198),(1821,1139548157161881652),(1822,1035942826683719814),(1823,4686035998008136097852),(1824,572025878663102524),(1825,139101711376572),(1826,138004683088038),(1827,122408425186410819356295234),(1828,38386973864499874327928857),(1829,1265619802891370516),(1831,3579091739246523285552),(1832,31433842382079911780335624),(1833,1896029188494884872),(1834,1585335794821480533),(1836,1585335794821341201),(1837,1585335794821480477),(1838,12953534641),(1840,1139537163924963430),(1841,3579091732646768836616),(1843,869298094524858513),(1845,1148541614467653792),(1846,3579091739247865643028),(1848,999917878962102407),(1849,9150598488687086141597),(1851,4686022494356415168604),(1852,1720444885033402462),(1855,140204712829133),(1856,572017632325673008),(1859,1148538315999994006),(1860,13208337187768711651407),(1861,8302025744948517314766),(1862,1441220604597739537),(1863,193520556695625),(1864,1013427027301343385),(1865,1148538315999994054),(1867,120960709206217),(1868,9150598493086475280597),(1869,15503843526),(1870,1585320401457192977),(1872,12986944728738600427537),(1873,1148541614467752086),(1875,138552828133500),(1876,139101174431904),(1878,140203236270257),(1879,4612172453921891459101),(1880,13960323248),(1882,2398315440155648008200),(1884,999917878962176153),(1886,572025878662783005),(1887,1148536116775346377),(1888,38388006895683748747452445),(1889,85837127740363342447091732),(1892,4612122919273994035229),(1898,983009018693486863787871059973),(1901,37782510954696409709248534),(1904,6493974569610265034833),(1905,15839584420),(1906,1585320400987480137),(1907,15839584452),(1909,972895731307823254),(1914,63473212966837899587181743815665336364),(1915,626468994656067309355330682942),(1916,14942245541958624911366),(1926,972895731307823239),(1927,563003285842878486),(1928,14020966716625669070893),(1929,1013431975439237273),(1932,990910679573217413),(1936,140202632265903),(1937,436899747228958742),(1940,1013431976714305681),(1941,4686035991409254187037),(1943,136903425425472),(1944,140204511650014),(1945,17114833116),(1946,140202833731774),(1947,11363577191111095369757),(1950,89464347903048400192700433),(1951,9335178530960543547549),(1953,9372062935482716618805),(1955,3210102802479491235860),(1956,972895731106570390),(1958,1441187619047546897),(1959,8302034753246813757597),(1960,1013428677710028948),(1962,8191327264457945718919),(1964,16711950551),(1966,1139529467276435661),(1968,1261048029516054545),(1969,9335025395928627650713),(1970,1139528917520195737),(1972,139102986592444),(1975,9408852908468806017232),(1977,16980082875),(1979,572025879401078837),(1980,15053034108739421585474),(1985,14647043593583743614985),(1988,16980336853),(1989,4685968444013859700798),(1991,7563957791726800871560),(1995,140201625723056),(1996,15839387824),(1998,68009493665100585403318407),(2001,140202833797292),(2003,84122774044758),(2004,101166211055763),(2005,140203236507859),(2007,1013428676904648840),(2009,123314344747336099095494722),(2012,114859759342613973703311405),(2015,139653010940109),(2017,3468379745758248083481),(2018,16711950489),(2019,16711868569),(2020,89464348038143194538647559),(2021,140204712779969),(2023,123314344747337198137344066),(2024,986374640124461203),(2025,10367534088020646502422),(2026,1441220604597878837),(2027,112713432309933),(2030,9372008965413839175854),(2031,140203236311206),(2032,16711950549),(2033,1585335794821341257),(2035,10331293683941938372633),(2037,3468379732013882744852),(2038,8523368657784785150085),(2039,15838355505),(2042,140204713033900),(2043,15503909071),(2044,436896997912944662),(2045,10330415394599534272529),(2047,3800466176181677662233),(2048,1148554259522642124),(2049,15839035461),(2052,1148541614467629209),(2055,139102986289309),(2056,1261030437329993745),(2058,1720444885033271343),(2064,1585320401322975249),(2065,15976668343618211487769),(2066,1139547059999383758),(2067,1540300898059345987),(2069,1117016417478811854),(2073,16711852233),(2075,262474421489161483201370275844),(2079,1013431976714739913),(2081,1013427027637182621),(2083,12618036865013211799574),(2084,1148538315932745878),(2086,1013431975707672733),(2087,14020088513049064382509),(2088,66498779238544706290983045),(2090,193520556818509),(2092,119311306506264),(2094,1121515609998917656),(2095,1116979029519540358),(2097,2515281262251981731506388558430236),(2098,1013430326172065945),(2099,7315431461),(2100,104465953792135),(2101,130855843766437),(2102,262470492037476332790507159556),(2103,869299194304897169),(2104,13208364209916566986790),(2105,122060287959187),(2106,76473265962750964663812252),(2107,1076479072627450006),(2108,139104060407987),(2112,140203706155199),(2115,549710667369995835210221011076),(2119,1787965337627713540),(2120,262474421489152474352848510994),(2125,262470492295739760873408970758),(2130,1540300897388216345),(2139,37781330178397317089099784),(2142,139101174177937),(2144,119861063303365),(2145,954875284611965077),(2149,8302034749398522790045),(2151,1139534415213011077),(2153,15089914069593136472110),(2155,124826276812127629019258942),(2156,97020982960991158001016894),(2157,2150190453584401461496005454520324),(2158,4612122914324849532953),(2159,11363464594523139940357),(2160,936859236700323973),(2161,6490680590218210865775342848057392),(2162,106397868775004646683508752),(2163,1261055729318830105),(2164,17613609744133712665672854680073576454),(2165,423386198426460168),(2167,89464347903039054343864345),(2168,1035941177416278183),(2169,572025878662881333),(2170,15237474523479968129046),(2171,2576175538225075449395465035399212),(2172,11364333881070241357844),(2173,886468435344661454830715985993),(2174,314474552969101674194794111049),(2175,12987079838376689066064),(2176,15384967400829514850329),(2177,65289853441461269392728214),(2178,22065294554938933353062420),(2179,115758705980227952252215369),(2182,2150158270771006118245676664365097),(2183,1387177408666705956),(2184,14093884496543895789647),(2185,2150098845719447346883892655210500),(2186,122113314174702019414540329),(2188,5679337158002905117586178705793049),(2189,46525555980963722766791369219669041177),(2190,99135754491495030840434713),(2192,15089828501747556081668),(2194,126035017979635242799374362),(2197,14905541226988472623148),(2198,8117540287059971874949),(2200,1071986468787331217),(2202,1139534415682314385),(2203,954875284611965065),(2204,435579043897361968613270922097335309008913),(2205,16711868617),(2206,13023838211936405069853),(2207,1585406721173233756),(2210,262470492369558262365773406226),(2211,1148524018992881814),(2212,1148524019798188182),(2213,140202833830081),(2215,869295895099048086),(2216,572025877991792700),(2220,11363487112520941248532),(2221,8117504253867792375965),(2223,1013420430366113945),(2224,17114652870),(2225,1013430875927584921),(2226,119688268305299409180672066),(2227,1148515773058433174),(2228,1783483730917580844),(2229,6653125571957956327228293180325929),(2231,1139534414273028249),(2233,1540278906820042759),(2234,11363433064927097757716),(2235,15089733919010300411908),(2236,140204511649982),(2237,1013430327178879126),(2238,140204511576257),(2239,99135754523020228232028167),(2241,2576128490155799620174094440808492),(2244,1148541613527924911),(2247,228704928890967),(2248,139101375791268),(2249,13154754724),(2253,14020088505352482988085),(2255,14905446628856040955950),(2258,28412966764657727445843988),(2259,1441291535378817084),(2261,12819341489),(2264,1139547060267884750),(2265,1117024113858846924),(2267,140204712902876),(2270,1002763471934451529142858489922),(2271,136902083084340),(2273,572024229194113084),(2275,1720444884026662977),(2277,423386199433322521),(2278,1585320400316342301),(2280,12953575596),(2282,841831266642862133021270769670),(2283,139102449631420),(2284,4685896368825353805844),(2285,900803494196871191),(2288,15089819494548301324294),(2291,1441221704109383721),(2297,123708011643037),(2299,1116978479696093205),(2301,77077507466587350813245574),(2302,515044718533180521813973803150),(2304,896317492863058052),(2308,436896998315434009),(2309,31133049971391630768676889),(2313,53174799168554637821301394886822797337),(2314,140204712845519),(2316,113812943798447),(2317,572025878327337020),(2318,12483698833),(2323,138001461330070),(2326,1261037035473543173),(2327,12987079838376689000521),(2328,15089733919008555704326),(2331,2150098845719558013830939430526982),(2333,1441187619047645213),(2334,423386197285609491),(2337,3800452665380647936007),(2341,17114652865),(2342,17114833084),(2344,4686035992508765642769),(2345,968378385436033177),(2348,5679337158002905149120721946222617),(2350,139102986444973),(2353,118209849376915),(2357,136903694426164),(2358,990910129816895621),(2360,2150158270771006149771421596925961),(2362,262463238002884740209696759812),(2364,1004350550357254152),(2366,99139185689483229163495449),(2369,436899747228860438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612989 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb4713876109f1 0xac417ccba70e16 0xba630882e9066b 0x345c29583a90fad) (w 0x19b43908f8b1566 0x233227cc961004a 0x19b43798ab321a6 0x288c522802509f2)) (q (w 0x1bf4518807513ae 0xba44f586df023e 0x22012c611066a 0x1d243b0873716a6) (w 0x8b401240758ea2 0x46dc73f80aa804b 0x434c8958a9285d3 0x22c443c82170752))) (q (q (w 0x418c31b866d0a52 0x1f5a19ac9d71446 0x104c74e83a9073e 0x24044308abf081e) (w 0x13e63318b311206 0x24546c585331b51 0xae44d546df93d6 0x2eb43bc8a388de7)) (q (w 0xba4518870b042e 0x27ec00b89eb0a5a 0x13e2393c611004a 0x288c17c82b107e6) (w 0xba400b89eb1462 0x13e639e88ee85f3 0x27ac39382f90669 0x18441748a31002e)))) (q (q (q (w 0x944fd81b90f26 0x2bfc5184025845a 0xcd64a982e905f3 0x33b421d472793f6) (w 0x1c9a39ec565025e 0x9430889530c46 0x46dc3458970804b 0x92393d21514fa)) (q (w 0x3a5c2ca4025845a 0x3c323ebccb7104e 0x24d42418d6d15c2 0x20fe2cc89fb20b2) (w 0x211649a813b0f95 0x27ec2b289530b32 0x456c6e9885e919b 0x25861f48b251faa))) (q (q (w 0x268a4b8cac11fa9 0x49c24d5c68d0d16 0x201c55f81831d1e 0xcac476884b02ae) (w 0x10ec123835b061a 0x41c2c5813312c2 0x2ac2d584591356 0xeb44eb8a230cbe)) (q (w 0x387a22cc9eb145e 0x3b54847458b9586 0x3a3c43e858b02ae 0x216c42f8803157e) (w 0x61a2c5c3ad1faa 0x38642db877f09fe 0x16491387c6830f 0x2fd46558e19030e))))) (q (q (q (q (w 0x162c1f483ef07d6 0x275c511869508b2 0x254c4fd86150c4a 0x18a446689eb02ea) (w 0x18440128a2f0c42 0x10f422b890e80b3 0x1c5c6558eeb0b2a 0x4e40ba80ab0d1a)) (q (w 0x116678c8e12830f 0x1642c583e9030e 0x18944eb8a2313d6 0x27ec2b289530c2a) (w 0x18843148a31119a 0x1663088025145e 0x12fc5cf8b4f11dd 0x15942de844d1aea))) (q (q (w 0x38442d7835a830f 0x9247ef86e914ca 0x275c511858b07d2 0x61c02c872d13d6) (w 0x18943088a31119a 0x254c31089fb0c2a 0x1660128a2f0c52 0x90c134874118fd)) (q (w 0x398a134c35b06aa 0xa3c409444d93f2 0x28bc87980588b2b 0xada012c22d004a) (w 0x12447d98af5101e 0x85c1f983a9073e 0x49d202cc61f0c26 0x19bc4048731245a)))) (q (q (q (w 0x143457a88bf0a52 0xade2c583eb07de 0x2cac0aa830d1385 0xa3c17082210cb6) (w 0x275c51183ad056e 0x94e204817504a6 0x1ce227ccff709f1 0x94c687450d8442)) (q (w 0x15942cc884513d6 0x94e4fd8953002e 0x1bc4039850d056d 0x36bc4fb89c513c2) (w 0x189430a825317c2 0x184401286210c52 0x189430a82532276 0x184401286210c52))) (q (q (w 0x1ba482e876e8dd3 0x18a4312861504a6 0x9430885990c42 0x21e4703839a84a7) (w 0x18de83186370a52 0x14b47c586f30735 0x2872260c3f30982 0x130431b85ef09f2)) (q (w 0x288c10b83a9073e 0xba4518857313ae 0x18441298a2f0cbe 0x1ba600b802513d6) (w 0x94c5178611236d 0x13e238bc6e90de7 0xe7c26086370bde 0x28c433882170752)))))) (q (q (q (q (q (w 0x275c51182530e2e 0x1ba46d689eb0ae6 0x2dfa260c025143a 0x138631b84db09c2) (w 0x18de43088090975 0x164c481815b02ae 0x13843c085f51662 0x85c1f9839f0922)) (q (w 0x28c4270c6f100e6 0x288c308865f05d2 0x94c517857313ae 0x1ba6260802513d6) (w 0x28c4270c67109c1 0x944f586e90de6 0x15cc12989d71446 0x3512260c0170982))) (q (q (w 0x1cc61986e9843e 0x1bce08b83ab13d6 0x368c2de85cf1bc9 0x6e42b281750de6) (w 0x28c446582ce8de7 0x201c40482e910be 0x27ac03986f10306 0x287400b89d71446)) (q (w 0x185c1d581170de6 0x9430884c10c4e 0x9aa260c253145e 0x2ae430bc6c10e16) (w 0x47c6f088011622 0x1c2c49988ee8c4f 0x85c7df839d1d36 0x1bf451884770d2a)))) (q (q (q (w 0x1ec8708caa8de7 0x3da448a85b90aa6 0x85c1f9839d1c6e 0x1bcc3138477023e) (w 0x287431386fd1462 0x13044fd862312a6 0x18440128253145e 0x240c811883280f7)) (q (w 0x32e474091c705b6 0x28c410b83a9073e 0x275c51180250dfa 0x187c3098253145e) (w 0x13044fd862312a6 0x3d9419a407b80f6 0x94c30889fb145e 0x3a0219ac07b126a))) (q (q (w 0x41ac48a871f05ce 0x8dc1ce808716a6 0x28c401c821708be 0x3514799870b1dce) (w 0x41c2b98a2f0d82 0xe747b48964810f 0x130637e8a31042e 0x28bc0128611010e)) (q (w 0x254c03d893504a6 0xca043c3350c46 0x28fc74e891503f6 0x110c61a8859116e) (w 0x1c2c773821f1462 0x18444f58d451e66 0x28bc4eb8a23004a 0x15cc03d893504a6))))) (q (q (q (q (w 0x21c19a862312a6 0x94c51786110982 0x188c4a9807b126a 0x291a019ca1d066a) (w 0x275c511861100b2 0xcd43118253145e 0x20a434840598066 0x245427f8c4302ce)) (q (w 0x3a0416d82e715ea 0xe741d4839f1972 0x275c5118695042e 0x27ac58e86fd1462) (w 0x94308859900b2 0x1ec49a8253145e 0x188c4a9861f0c26 0x1b2a019c033066a))) (q (q (w 0x29ac3b08c3112c6 0x403c14280598e16 0x36bc311894f00f7 0x943088a1f17c2) (w 0x21e01980fb04a6 0x202442f88cb146d 0x1c9c4ff4335900e 0x27b2260cbe113fa)) (q (w 0x27f449b801709c2 0xb12270c9db144e 0x6e4270913b17c2 0x94c01980870982) (w 0xcc7e38611004a 0x388c78c87d68983 0x3ec270c5650b7e 0x1e24629828c8aa7)))) (q (q (q (w 0x475c535828b0ec2 0x27f2309d13b0aa6 0x3f1c07d861309c2 0x94c30884c10812) (w 0x184403d44c18066 0x1cc19a818289c3 0x26243c743358de2 0x22fc403885f12ae)) (q (w 0x20045888a531012 0x26fc03981830c27 0x289c4d289370ede 0x13867e384e113b6) (w 0x250c61083351231 0x176c7e3862312a2 0x148c393913b03f2 0x21c260857309c2))) (q (q (w 0x184401282530066 0xce7ac89f2804b 0x8b2043c02517c2 0x7e6807828500b2) (w 0x7e2129c65f23b1 0x317463b43358c22 0x1692270c29d0983 0x130480845db9c42)) (q (w 0x3ec00582ca8983 0xe5c1d685da8017 0x17244f280731836 0x25a2edc92d0ede) (w 0x1b4c36d87610e1e 0x110c3ad90db0d9e 0x2c4459d8b2f0656 0x88411188010ffe))))))) (q (q (q (q (q (q (w 0x28646198183043e 0x279403986f10bb6 0xe5c1d6876f0b92 0x3ec50789cd1422) (w 0xcd4116892d1836 0x3d647e38025010e 0x25e1b68774810f 0x154c01943358b8a)) (q (w 0x1e9c3b08c528067 0x8b41b6c0590e26 0x18444a6862f072e 0x9430880331eb2) (w 0x86a019cfc7010e 0x21e5f684b1039e 0x3ddc56784e701f1 0xeb44eb8a2307e6))) (q (q (w 0x6e40438a2f0ef6 0xcc0128a1513f6 0x15241c38f3081f3 0x73e4ea8f6f12da) (w 0x184407c8a310d0e 0x27ec2dd84210aca 0x3e60128033142a 0xe1e51886870dd9)) (q (w 0x102c221910110b1 0x24540e982e709fa 0x15240a9839d02a2 0x23bc1f98b150e22) (w 0x54e49a863b13a6 0x200410f8d572201 0x1c2c1ce81831866 0x170c4f5807315e2)))) (q (q (q (w 0x54e49a811f02a6 0x15241e383271d61 0x18ec4e988ef162a 0x74c2e1839283a7) (w 0x37820a9c57302a6 0x54a0e9c41318ba 0x3e40128a150c22 0xa6440943c78066)) (q (w 0x19fc42c8b110662 0x275c6848f770b4a 0xeb43d88935023e 0x28bc07c862b0c32) (w 0x214214cc033078e 0x110c8c943c78b32 0xeb46199101043e 0x200437e8fa3145e))) (q (q (w 0x27ac48a8d8b053a 0x24d408f81e51c5e 0x3e414c8a310d0e 0xcc0128a150c22) (w 0x1adc2a4847481f3 0x1dec8e1415182a2 0xeb432f86871462 0x171c0ff8151145e)) (q (w 0x23bc2b582648533 0xa6435a853d0a92 0x3e4132c5c703fe 0xcc3088025142a) (w 0x5d4241806a81f3 0x5d4241816d19ae 0xa6664e8c6c80d7 0xeac32f86871a11))))) (q (q (q (q (w 0x120e4a98935022e 0x28bc4008b1105a5 0x170c4fd862f1bc2 0x45c0128a150b76) (w 0xcc07c8953126a 0x18ec4e9800885a7 0x55472944b1966e 0xeac2d285b310b6)) (q (w 0x28542418935022e 0x18bc4fd8565004a 0x139e01980f912a6 0x1cc27381cf1461) (w 0x27ec2b2842113d6 0xb4c2588a2f0c5e 0x3e4241893512a6 0x18440198025142a))) (q (q (w 0x2f4c8bb84c4839f 0x18443383f30cfe 0x27ac51884e700d2 0x18c44fd84210dda) (w 0x12c4517862f0c3a 0x45c1d589d71446 0x3e42418953126a 0x18440198025142a)) (q (w 0xe4c51742d3839e 0x16ec2e189fb0c5e 0x3e44a981cf05a6 0x18440198025142a) (w 0xb4e2e78590839f 0x1a0434280bf13f5 0x2fe2e384b108ea 0xb9c3e886e915c5)))) (q (q (q (w 0x1b1a273c9150812 0x167c13487470dca 0x139a134c71120f2 0x2fc0b68269024a) (w 0xf741f9828b0532 0x11d410486ab0e22 0x102425881510d0a 0x1ec42e389530756)) (q (w 0x9a61048338817f 0xfcc32f83ab1565 0x4945f689fa8673 0x31cc4fd44e7820e) (w 0xce64a984e70672 0x73c07c8611017d 0x139e0128033142a 0x10c3dd850f0251))) (q (q (w 0x215c40c8a8103ee 0x48ec08781210376 0x288c32f83f31566 0x18c40e781750756) (w 0x3e44a984e7145e 0x27ec0e78c730066 0x254c2738a2f0c5e 0x4e2021c03301f2)) (q (w 0x153c2a480091bb2 0x171c07ccf6f13aa 0x28540e780431462 0x9630880250066) (w 0xce4d986211379 0x26bc31181f91281 0x1b12021c6111366 0x94308804306da)))))) (q (q (q (q (q (w 0x26ba021c76f0b7e 0x10c5fe80338066 0x10e012876f0b7e 0x1d6535870b00e9) (w 0x2bc2087c3b71bd5 0x18444dd81bb87a6 0x24f41e041cf804a 0x1174860871d0a26)) (q (w 0x1f9c53590f90f0e 0x15943088af10e16 0x1cc0c188011622 0x944dd801713d6) (w 0x24d40e78953022e 0xd9470541cf8086 0x1e1c03a41f785da 0x1d63d1830514d6))) (q (q (w 0x73c01289bb0c22 0xf4c69941cf8086 0x73c4fd862312a6 0x9402189bb142a) (w 0x14a45589110839f 0x91c026844083f3 0x2a1c211874a85db 0x1b0c7e8824908ae)) (q (w 0x2aec6ea8ce90486 0x10ec099831d24c6 0xd94182856505da 0x8ac8e842ed97ea) (w 0xd9412382a504e2 0x148428a874a8783 0x33a447784238d86 0xc7455d8fd11baa)))) (q (q (q (w 0x3efc1e0843b0266 0x2fd465582ed0b72 0xbb61828565002e 0x27ac48a8d8b1825) (w 0x1ec417689fa8783 0x254c01289bb0c22 0x285451786210c52 0x8041848ee085db)) (q (w 0x287437883c11706 0x1cc0298481009a 0x6ca026c46113d6 0x13e44d186c31c7a) (w 0x3f446ea8ce91cba 0x4cc18e8abb035a 0x32ac2dc804d0876 0x18442b2801717ea))) (q (q (w 0x18a44a980251376 0x19c43d8862113f6 0x28bc50a893505da 0x4da026c043039e) (w 0x2c4454088a9021e 0x48c40c188010ffe 0x1cc3bd81f9098a 0x6cc7018a1c8367)) (q (w 0x6ce4eb8a23007a 0x33a472e84231345 0x2aec0d68fd11baa 0x6cc21d8133063a) (w 0x5c5fa89eb1956 0x6b651787b10aca 0x2b41df860903b9 0x514003820120a2))))) (q (q (q (q (w 0x2b67e88dfa800f 0x26ec30881ad0099 0x254c30a8625004a 0x19c431089fb0c52) (w 0x24d40e78a2f05da 0x155a026c043142a 0xabc43f85170166 0x1c3c11589670e92)) (q (w 0x181a0a2c305079e 0x1da465a828d0386 0x268c44387350f7e 0x1a2c346870d18fe) (w 0x51471483fb0156 0x18a44a98305030e 0x73c517862113f6 0x1345188611142a))) (q (q (w 0x51602180251376 0x38643b2843d1c71 0xffc655917d2496 0x11320d6c18717ea) (w 0x27ec0c389eb00e6 0x18a44a986110c42 0x39c023809c8367 0xc240038743016a)) (q (w 0x149c29989150402 0x2ac345868d0366 0x944dd81ad0cbe 0x24d40a2818713d6) (w 0x134518862912a6 0x73c517862113f6 0x1e0218611142a 0x16ec2b2861108b1)))) (q (q (q (w 0x28bc4a9862f13f6 0x1c01289bb029e 0x1a043428e8a8087 0x18bc4fd8611008f) (w 0x944dd814f145e 0x10e00389530086 0x16ec2b28bf51c25 0x51622384a0809b)) (q (w 0x16441698827210d 0x16ec4e985651e32 0x18444a9862f13f6 0x26ec003814f145e) (w 0xd948f941ad804a 0x26ec00381ad0367 0x11d20d6c489004a 0x944dd81ad1106))) (q (q (w 0x18bc1e141ad800e 0x170c2a789fb0d7a 0x53c51786110842 0x32e41fb82c08387) (w 0xb748478e50839f 0x11948b28af5047a 0x43c4548145093e 0x20044028b1110e6)) (q (w 0x38bc29389151bc2 0x275c51186111e9e 0x186449a811f00e6 0x81410d89fb0c56) (w 0x1bc40a78a2f0086 0x26ec0e189eb035a 0x39e20a2c007004a 0x2a0408788a91972)))))))) (q (q (q (q (q (q (q (w 0x378440087ff1622 0x18ac30c811f13ae 0x51432f86871462 0x27ec0a78a2f143a) (w 0x6b402182050436 0x26ec0e189eb126a 0x9aa0a2c007004a 0x2c4455c828d0e1e)) (q (w 0x378470488010362 0x1b0408f845b11de 0x81410d89fb1fee 0x2ae413541dd926a) (w 0x1c346f088011622 0x51436081dd08ea 0x81410d89fb023e 0x70c4f581ad0086))) (q (q (w 0x1c01289bb126a 0x51666289288087 0x1e0038f590085 0x3c64097816b0875) (w 0x27ec2b290590f96 0x1c0ba86110b32 0x2c72021c0251376 0x10c0038599004e)) (q (w 0x254c09580251376 0x26ec50a80430c46 0xbf2021c007004a 0x82c2e3813f0e7a) (w 0x28bc31789fb0842 0x944dd8007029e 0x27ec2b287cb0086 0x5d430885990c5e)))) (q (q (q (w 0x26ec003814f145e 0xa4209fc043004a 0x4ac4a941ad8b8e 0x1c02185c7027e) (w 0x1c7e380251376 0x157c2ae9090800f 0x1c2c7cc9024804b 0x3582021c30500ea)) (q (w 0x109a03ac44700d2 0x4fe1b28359144a 0x497438988dd2049 0x1594182813f23a2) (w 0x40943d28bb08387 0x9bc01a80391baa 0xd941828d410486 0x7760e18cab010a))) (q (q (w 0x109c8e8835104c5 0x70c655808503ba 0x41d20e1c365060a 0x11243a0874d0a9a) (w 0xff420d925d0e26 0x21402e41dda3a2 0x4fc6a08cab0486 0x8440e181dd084e)) (q (w 0x70e1b28ea9060a 0xd940e1821d120d 0x153406a89a08387 0xaa4055868d0876) (w 0xd544408e39063a 0x153405880e483bb 0x23ba027c0ab009e 0xaa439982d509a6))))) (q (q (q (q (w 0x45f471487c90f16 0x7746558085009e 0xffc0db84a70422 0x28c40cf8907123a) (w 0x28bc1b283051d7a 0x13e4a98a150386 0x6a426f846d1b55 0xfdc0df81c12222)) (q (w 0x297476088171502 0x1dec33888f511d6 0x9b2042c3b9169a 0x3aa4138821100f2) (w 0xc141b28249114e 0xc342cd4079809e 0x9c410f826d065e 0x1f941b28249114e))) (q (q (w 0x28bc1dc8b4d11ea 0x13c20c8a3100f2 0x285449a8953022e 0x91c1ab404f860a) (w 0x2aec1148cab0876 0x7540e38af3055e 0x474492e871303a2 0xf4c1b28ea9084e)) (q (w 0x2203cc04f060a 0x313a058c6530c82 0x27ac48a8d8b0a66 0xe9c1db8832836f) (w 0x3740f886988387 0x12fc3298008838f 0x61e2de81871d7e 0x10ec05c8229055d)))) (q (q (q (w 0xd54121831d180a 0x2e61b282a506b2 0x20240bd8155035e 0x1a7c1ce8705117e) (w 0x19c43bd8e4114be 0x106421841d1860a 0x14cc0e841d586ca 0x75451889151b16)) (q (w 0x6bc18141d193d6 0x754518867106ca 0x35fc1f480b8835f 0x5c4cd89fb1956) (w 0x6bc1b2830503a2 0x19c43bd8a610e0a 0x7545188e41073a 0x32406d40b9800e))) (q (q (w 0x423c3f681c3003a 0x27ac6c585331ec2 0x46c48a89d71446 0x2e408f89fb002e) (w 0x22fc40487f9035e 0x39046048a61073a 0x28c43bd8671000e 0x11c425b401d83aa)) (q (w 0x10fc046845309a2 0x1e400e8a2e8173 0x7650a8935009e 0xba2027c3f31965) (w 0x265a03cd215204a 0x22fc517869b0cbe 0x1c400880908fa 0x47343dc8fce835f)))))) (q (q (q (q (q (w 0x49d420741d18d36 0x74445f886111fa 0x10403481570fb6 0x28c40d7817d0306) (w 0x275c511800715fe 0x7464dd81170756 0x2944518865f183d 0x2da40038aff0d36)) (q (w 0x27ec86e8a2f0756 0x744dd895303a2 0x7464f58a15126a 0x1a820eac65505d1) (w 0x217c45f869b0432 0x2004403880914b6 0x48547128f3283bb 0x55c49241f1945e))) (q (q (w 0x104c0be81830572 0x29b445f88611012 0xfcc3388c090752 0x27ac4eb8007042e) (w 0x24940a588328423 0x21844048b7b0572 0xea41cf8a6d117e 0x85c1f986711812)) (q (w 0x1c108811b0216 0x28544dd89d71446 0x316c7ea414b93d6 0x1f7c0be8859116e) (w 0x1c4eb81dd075a 0x21f40f78ac48423 0x3f8c3dc86f50b16 0x60210cc1dd0d36)))) (q (q (q (w 0x3c441f7892524ea 0x218452d8fd5082a 0x42c10c88bf116e 0xeb40ee82110236) (w 0x52c51886fd145e 0x26ec4eb8a23000e 0x740e889eb142a 0x2db4055414b926a)) (q (w 0x60c0aa805b1b62 0x2bfc51881af02fa 0x74608b89bb0b7a 0x543f288fd11c5) (w 0x60c44c82b50082 0x96420784151902 0x1a8442c88010a06 0x27ec5b480770d36))) (q (q (w 0x275c511800703a2 0x5608b89bb0756 0x16d40998ae90159 0x2e470a8cab0876) (w 0x544a985650b7a 0x1bf40278a308083 0x47c027d0dd145e 0x26ec003804113f6)) (q (w 0x24d40a5801512a6 0x28c200ec01d142a 0x20240d788bf1812 0x1c4f580730306) (w 0x24d408b8a15003a 0x28c2020c953002e 0x204a056c1d50ae2 0x22fc08787951fc6))))) (q (q (q (q (w 0x20044048b1114b6 0x28f40c186630cda 0x1a9a05cc77b00e6 0x197c5188e29079e) (w 0x28bc0db8a3d0172 0x275c00389eb015a 0x10400e8a15126a 0x28c2056c9bb002e)) (q (w 0x1a840ea85291486 0x77442f88bf145e 0x28f40c188071012 0x288c00389eb00e6) (w 0x24d4056801713ae 0x2b6020801d142a 0x70a05cc6550375 0x2a046cc908f202a))) (q (q (w 0x390445f88b51012 0x4ce08d86711812 0x70c41b82211839 0x1f6417180dd0192) (w 0x36644c5815b211e 0x22dc40487f914b6 0x46c29986a1117e 0x1cfa06ec0730216)) (q (w 0x32d42008f210ef2 0x37448a906f073a 0x28bc0998a3107fe 0x288c00389eb0172) (w 0x302205cc9bb13ae 0x5c05c40dd9c0a 0x218452140b9942a 0x2e6c5eb88f50a52)))) (q (q (q (w 0x4ce1d6877b179e 0x37445f815b0c6d 0x378c88a414b9812 0x56c43087d9035f) (w 0xeb410c8d99117e 0x28c40ea8a2f03ba 0x1c4f580730296 0x28ba0a5c9d71446)) (q (w 0x2c2c51881b7a1e6 0x2e40a585bd030e 0x2b4083811b0216 0x285449a85650082) (w 0x122c4264041803a 0x28743ac855f0926 0x45d42bd83a50d42 0x1dc59788bf0c2e))) (q (q (w 0x1ffc4048b111572 0x378467180751002 0x47c4eb8a2313d6 0x446203ac7dd145e) (w 0xfd41fb8809076a 0x302472488bf16d2 0x1abc51840ad8ce2 0x288c00389bb015a)) (q (w 0x28543ee8a2f13ae 0x1044fd801d126a 0x2b42048014815b 0x285400e800700ea) (w 0x5649a804113f6 0x46444098795145d 0x14a461f821f0442 0xe74350875d0eaa))))))) (q (q (q (q (q (q (w 0x1dc45f857b0bee 0x11145888ab914b6 0x357c40088090886 0x47c4eb8de1147a) (w 0x7400389eb00e6 0x24d402089fb142a 0x1d742028e2c80eb 0x296c2bd85810f2a)) (q (w 0x2b608f8b111572 0x22da05cc3d31c85 0xedc604877b015a 0x2fac056414b9236) (w 0x2452056c11f1572 0x6ee08f90110d4e 0x28c40dd80ad1001 0x246c1db839d0296))) (q (q (w 0x1d424480b9145e 0x285400e80071376 0x254c49a804113f6 0x544a9804f002a) (w 0x1c02089fb023e 0x2eba00aca15126a 0x6fc0e082230352 0x2c448ba88111866)) (q (w 0x7608b81831002 0x34fc3a880ab17c5 0x40ac29f86bc8083 0x8342dd85391456) (w 0x1924023804c809f 0x362c0c1404d802a 0x1e448bd800880eb 0x1f744fd40ad8b86)))) (q (q (q (w 0x52e86d82608173 0x16ec11784cd04ed 0x1aac38a87508377 0x32ac709889708ea) (w 0x15942dd821b0376 0x6cc1b2814f060a 0x11a0ddc0151376 0xb5489841c39d32)) (q (w 0xaa4155809301ce 0x834733842d23a2 0x419c3cd41d18aaa 0x2ae452d832f0b02) (w 0x2f9c400875d1622 0x44dc13b41d582f6 0x17cc38782a30da6 0x220c0ea8155112e))) (q (q (w 0x27ec0d98365060a 0x45c003877b0376 0x362c0a78a2f0772 0x254c182836503a2) (w 0x24d400a89bb0366 0xffc44189848377 0x26ec00a81bb1462 0x9dc6ef8fae8377)) (q (w 0x225a046c43b011a 0x234654816f1fae 0x8ec10283650102 0x6ec2e1854f1a16) (w 0x544dd814f060a 0xfdc33f8cd2811b 0x28405387cd1026 0x43c454879b0352))))) (q (q (q (q (w 0x296c40c81bf0382 0x20043ff88111622 0x1dec1dc811702f2 0x5540e18cea8143) (w 0x275c51180070142 0x234039814f145e 0x254c0278915126a 0x544dd821b040a)) (q (w 0x28c4925800e809f 0x544dd804f001f 0x20046f0404f93d6 0xee40ddc07702f3) (w 0x26ec0a78a2f000e 0x13c4fd811f002a 0x47420e1c08d126a 0x756102842b2326))) (q (q (w 0x2874063823f039d 0x13fc7fb8d5d15ea 0x397417981b111de 0x288c22d81d505b2) (w 0x1b4a063c55d13ae 0x87c06384750e1a 0x15ec1ce875d187e 0x2ae403b810f1152)) (q (w 0x110c22384451622 0x1d46af88011006 0x53c517800701ae 0x13c4fd811f00e6) (w 0x254c046893513d6 0x1d600a89bb0386 0x30fc8e8821f1301 0x15ec1ce875d20de)))) (q (q (q (w 0x47c5888ab900ee 0x1c03a891502f2 0x13c4fd811f1376 0x70c4a9808d126a) (w 0x3e4dd8015001e 0x24540aa806d0141 0x8ec386820d015a 0x288c00387b10c5a)) (q (w 0x20ec20b854f13ae 0x26ec0a78a2f011a 0x13e0078015126a 0x28c47d182ff0081) (w 0x54007854f009e 0x39ca020c9531376 0x26ec0078041040a 0x2f6c4fd400f802a))) (q (q (w 0x28bc026c04d0083 0x191c02384b0809f 0xc1c48a40758b76 0x200429e829d0ea2) (w 0x27ec1c98a492362 0x24d400a870b00ea 0x1c90d408d93d6 0x28600789530756)) (q (w 0x28bc0208015070e 0xeac49a8007011a 0xe4a020c00f12a6 0x1c027864f010e) (w 0x10449a800f002a 0x13e0dd89fa8083 0x3c86784831c25 0x23600a85bb0aca)))))) (q (q (q (q (q (w 0x2c9410783010e35 0x86c322902b130a 0x28bc0508a3101f2 0xeac02785bb011a) (w 0x540038953022e 0x24d4020800f0812 0x54c1e38a308083 0x54327808713f6)) (q (w 0x132027c041001e 0x1040078935000e 0x486a020c04f145e 0x1d02026ca2f075a) (w 0x20ec59982c9082e 0x23dc027c54f115a 0x21e00a80410b86 0x23604380a1145d))) (q (q (w 0x311421d84550541 0x170c7d18e7120e6 0x23451886870082 0x21c026408d802a) (w 0x10404681e51462 0x3e0038015001e 0x10ea00ac1671e91 0x2da4350404181fe)) (q (w 0x21e3468842809b 0x236013810913f5 0x312050c02713f5 0x65c1378d41006a) (w 0x23c5698cfd085e 0x10201ac305040e 0x416467684f90e9e 0x1062b2859902ea)))) (q (q (q (w 0x166482c816b1ad9 0x3c4f580a102ea 0x3c050800f0082 0xbe2062c9bb13d6) (w 0xce451840c780f2 0x15cc00785c711ee 0x254c06380c481f3 0x3fe1b880c4818f)) (q (w 0x85417d80b709a5 0x5b41b588771102 0xebc2948c98816f 0x21641f781bf0d3a) (w 0x11f40778815157e 0x37ca084c3ab1696 0x135c05b8109020e 0x3fc51881390156))) (q (q (w 0x14c32f80c7145e 0x35b46398eeb0fe6 0x1c2cc856520b2 0x254c0ba89d71446) (w 0x5b4062840913d6 0x290a029ca15001e 0x13434d922f10b2 0x4941d58b6900ee)) (q (w 0x13b40478556809b 0x3ccc4b3822b04ee 0x14a46e340c785f6 0x220490a80c681ff) (w 0x20c2063c16d06d6 0x2a40df87eb0bf2 0x14a4299801f102e 0x2fdc764829b0a5a))))) (q (q (q (q (w 0x31c5178d810632 0x288c1b58881051e 0x27ec09283ab13ae 0x285402982f913d6) (w 0x3c4a980c502da 0x8dc369401f800e 0x13cc9298251000a 0x2c941468d830636)) (q (w 0x2a6799870b001e 0x147c276904911dd 0x102a063c0e101d6 0xb9c2998071038e) (w 0x64c0ca80c681c3 0x1f0421e8484818f 0x1da43b38eb90b6a 0x13cc27686d10642))) (q (q (w 0x48540b681390012 0x3ae9268f330e16 0x14570845f1921 0x5b447785ed2092) (w 0x1f0402a82508213 0x1da43b382bf06ae 0x13cc27686d10642 0x245407580c70212)) (q (w 0xa7c15482a301c2 0x3ccc926828b0152 0xbe420492150e16 0x21645b4800f02da) (w 0x1c00f80770fea 0x3141d58a1513d6 0x254c02989fb024a 0x1563ee8a2e803f)))) (q (q (q (w 0x254c02989fb003e 0xd5414c8cf0803f 0x46c47a487630ed6 0x102447b8a31017e) (w 0x7c2e3816d018a 0x28c2029c00f06d6 0x5b40038ea32436 0x69c6c440a9801e)) (q (w 0x70405280a707e6 0x23ac40b8a81037e 0x275c0038bcf11ea 0x27ec09289150756) (w 0x25a487840c792a6 0x28c434390090f56 0x14c51780a9018e 0x3141d5836b04d2))) (q (q (w 0x171c0b68a1d12a6 0x27ea029c00f003e 0xdac50940a98082 0x7c075c00f018f) (w 0x28c402680a88213 0x27ac51189d7000e 0x7c50a8953018a 0x2212026c00f0212)) (q (w 0x13600f804d00f2 0x2e40078041003d 0x7e4a9804d145e 0x13600780c700a5) (w 0x3e4518921b145d 0x254c1d580071d46 0x3c0b680c5003e 0xa7c145827480a7))))))))) (q (q (q (q (q (q (q (q (w 0x2b243a687630f52 0x11d483b853d1e92 0x28c405f864b2362 0x171c20488f70e16) (w 0x314007816d003e 0x14c4fd8055009a 0x256c602401f92a6 0x17413b816d0486)) (q (w 0x3c00f8095060a 0x7c0ba8acb094e 0x7a026c9bb001e 0xb2c4ec4053802e) (w 0x5b42e5816b182e 0x33e420f405586ce 0x1c2c7218fdd0836 0x26ec1b38ea90fce))) (q (q (w 0x28ba03cc00f003e 0x27ec0928079010a 0x275c0038a3100aa 0x7c24489531446) (w 0x1344dd8a1d001e 0x26ec02682f1142a 0x136007801f0b96 0x23ba02ac2f912a5)) (q (w 0x21c7438ba9016e 0x122404a816d0ba2 0x1024007801f0b96 0x1e650a804d00aa) (w 0x34fc04882a304e9 0x37bc3078bbf249a 0x21620487850e22 0x20dc0e087ef0041)))) (q (q (q (w 0xfbc40a8c77075e 0x3bc5a5885907d6 0x21451783d118aa 0x135c02989fb024a) (w 0x21c7438e3311de 0xeac02a807902da 0x254c5118007009a 0x3c00f85cb0912)) (q (w 0x1d9c6684021942a 0x172c0b689650d22 0x7c010804d88ee 0x38cc6794053801e) (w 0x385c7ef8e930ece 0x8423b805300ab 0x86007801f0b96 0x3c0b6890b0159))) (q (q (w 0x3c47c801f0042 0x2762029c01f0042 0x14c4ac88df1fda 0x7c2e580210a9e) (w 0x2ac639401f801e 0x27ec09d883f0f42 0x8600f800f02ea 0x4ec639872f0155)) (q (w 0x14e00f800f13f6 0x1e64b9856d0ed9 0x22dc391817715e9 0xea41cf84910eaa) (w 0x272c6b9869b14da 0x216338821707e6 0x11ac23283251521 0x408470d88bf116e))))) (q (q (q (q (w 0x1bc4038853305ce 0x2de04289fa8153 0x7c0078f65036d 0x288c4eb8007016e) (w 0x31450e8a3113d6 0x1194337884e816f 0x25ac40980c90e4a 0x1d543be8ab918b2)) (q (w 0x2e6c5e888b7116a 0x2e61d685332042 0x3e3c824834311dd 0x23c0fd8d770166) (w 0xa3c17d80b9122a 0x7c40b6836b1102 0x287400f89d7000e 0x27ec05b80c513d6))) (q (q (w 0x25f205fc00f0b82 0x6ba063cc1d0442 0xeb446980c710b2 0x386c2f891bc818f) (w 0x18c52d88710502 0x1f6445b88b908d6 0x44c09380c712ae 0x1bc40f883ad1116)) (q (w 0x1c2e089fb017e 0x7c0078a2313ae 0x2dc06289eb143a 0x8605b802100c7) (w 0x7ec14780b91229 0x5b41b5806b1102 0x275c003802103e2 0x27ac50e801f001e)))) (q (q (q (w 0x8603180b7018a 0x14e0318053016d 0x24540b681fb00f1 0x7c444580a9020e) (w 0x2dc031802100a6 0x288c00389eb018a 0x285450e801f001e 0x14e09589ba8043)) (q (w 0x18e00785cb003e 0x2a600f8479001d 0x24ca031c0630041 0x11c425e40b78e16) (w 0x2e600785cb0a76 0x2afc5988ea1026d 0x215c42f87211502 0x19c41738f4d1d02))) (q (q (w 0x2e434840bf87e6 0x2fc48a80911052 0x5b410b83a9073e 0x288c4eb80071462) (w 0x3c2e58a15003e 0x18c50e80210152 0x88429588128173 0x2afc34e86652336)) (q (w 0x197c0d18a5b183a 0x41cc55d885910be 0x24544ec905f18ee 0x183c048808b00fe) (w 0x7c4eb800709ae 0x22e1d6800f0b96 0x5b40438e8711dd 0x61c51789fb0116)))))) (q (q (q (q (q (w 0x18c05480b90dfa 0x285401084890b96 0x1aa010c01f001e 0x3c01081ff0b8e) (w 0x193c0a84063803e 0x7c0d6802080d7 0x5b403c4087801e 0x21841f98f4d122a)) (q (w 0x28c482f8bcf11ea 0x25dc3428f55075a 0x1ac32484e9145e 0x18c04389bb04ca) (w 0x840ff85c7000e 0x14a031c00f003e 0x3c00f80210b8e 0x13a40b6879080a7))) (q (q (w 0x84031805304ca 0x3ac010c01f001e 0x3c020802080a7 0xc8c144906a8083) (w 0x1b9c7048ee71c4e 0x347c6a2870b016e 0x29b4517839d0e3e 0x19c41f990f3042e)) (q (w 0x22dc4ab40638d82 0x28bc035c0c708f6 0x275c0318a31110a 0x3fdc4fd89eb1446) (w 0x8400f80070082 0x1060628053142a 0x26ec132811109d1 0x7c0078041035a)))) (q (q (q (w 0x134010401f8042 0x152020c00f003e 0x2762026c4770b96 0x10465388df0a86) (w 0x172c4ac8477009a 0x3e0078021003e 0x7e11e82b304c1 0x3872010cc5d1485)) (q (w 0x1062bd91d50eb2 0x15ea026cba10b01 0x1ffc55c8b2f1912 0x357c0c1848b1002) (w 0x15ec0128dd680a7 0x20044028ab910e6 0x14c012c073009a 0x11c3228008809b))) (q (q (w 0xeac2c140478d0a 0x1340c14053823e 0x43744ff404d80e6 0x8b400740559466) (w 0x1e65fe800e80c7 0x102043cf591259 0x2ae459785290916 0x60c40087ff004a)) (q (w 0x26c44d7811f1abe 0x26dc2cc876f0b7e 0x26d4378892100e6 0x18c03c89ad01f6) (w 0x27b2020c00f000e 0x27bc4f090dd058a 0x1e65ed839680c7 0x287a042c0851251))))) (q (q (q (q (w 0x22e4e88a210266 0x1cc51e80210305 0x1ecc46040218a52 0x2f3c21a843917ae) (w 0x1bc4099877b16b6 0x8462740a9875a 0x27444fa811f0043 0x1cc01040b980e6)) (q (w 0x27fc08f85828043 0x1cc8eb839d058a 0x8205fcbe1045a 0x2a44ed89fd023e) (w 0x1bec05f80550172 0x2f8411680fb0b32 0x1d1a02acbe100c6 0x200439b829d1226))) (q (q (w 0x195c32180770012 0x1c2c1b6839d174e 0x1cc029894d23ae 0x14e7ac89f313ca) (w 0x1544f98c1b00f2 0x1561168f5917c2 0x212031d0f3126d 0x249c49c892d17c2)) (q (w 0x1544918931125e 0x27b202ac0fb1eb2 0x15203cc9e121ba 0x156020800f000e) (w 0x2164fa90dd143d 0x5f445b81570431 0x2a60ee83ad0fbe 0x447407f852d0039)))) (q (q (q (w 0x22fc36980e10886 0x87c3fb887310be 0x30cc40288071012 0x252403986f10306) (w 0x764f089f5138a 0x3cdc07b825720e1 0x464425833122b2 0x1cc4e089e7128e)) (q (w 0x2004461922d0306 0x11fc38f801d00ee 0x1c2c37e839d055a 0x1bec5f080fb23ae) (w 0x381a00ec599045a 0x1f6443083251bc6 0x366410c815b117e 0x2a40ee811b0216))) (q (q (w 0x2a603989c513fa 0x43740c189db0c25 0x1cc37880a9023e 0x1bec00e8079010a) (w 0x8b45f080fb0b32 0x1c007804100aa 0xe5c1d68582803b 0x306c116807300a6)) (q (w 0x2f847ac89f313ca 0x3c0208007003a 0xb646b186d2803b 0xc6c18984f306b6) (w 0x2c941ea85ab06ee 0x14e37e870b1aa2 0x117c002802d1871 0xa8c15483130da6))))))) (q (q (q (q (q (q (w 0x3844828053053e 0x44f442c87f5104a 0x11fc48c821300ee 0x1c2c37e839d055a) (w 0x1a54494872723ae 0x24bc49386f117c2 0x1024116876f01f6 0x140358936800b)) (q (w 0x24a449389311246 0x74043822d17c2 0x3c003804100aa 0x3c7e3800f2276) (w 0x1e6c5817a800b 0x28bc007c0171119 0xbc477401d800a 0x19f4504402d852a))) (q (q (w 0xbe0178f508083 0x40da01dc0050075 0x48c48d24053814e 0x1562348ff9098a) (w 0x32c2035c30b02f9 0x1d7487a40798756 0x16b447680878ffe 0x14504815d075a)) (q (w 0x1c0438a8a814f 0x144f58a091b16 0x21c0bf40a9822e 0x7441b280731516) (w 0x282408b80a90612 0x21e49a800513d6 0x4fa054c34f1461 0x3fec48a40b9860a)))) (q (q (q (w 0x1c144048d0b0612 0x28bc36b8eaf1132 0x14504855b029e 0x486447740bf926a) (w 0x41b2062c96f1a7e 0x6a40d284df0a52 0x18a40df81c10d32 0x1a40218a2f0772)) (q (w 0x275c08b817b00c2 0x24d40ae89bb1446 0x1860028a090cd6 0xf4c32a81f7201d) (w 0x1a6466c8498818f 0x24546c5853302f6 0x30343cb40c993d6 0x1c7c87b8527076e))) (q (q (w 0x39e458b877b0342 0x8040cf8a31227e 0x1844a980c7145e 0x5744dd89d7060a) (w 0x2824233866b126a 0x3247ff89fb000a 0x22d4480870313f6 0x205c55c8a5b10e6)) (q (w 0x228452b88a31012 0x119c43188a5113a 0x19ac49a815d143a 0x1a542f589eb1412) (w 0x2de43da4061800a 0x21f408d88db139e 0x22d426e817b1082 0x3fe478788eb0ffe))))) (q (q (q (q (w 0x28c402d877b029a 0xd941248537114e 0x26ec51189d7060a 0x27ac335893502ba) (w 0x1840608a2f0daa 0x2a2063c0051412 0x295c53b84050a16 0x366440087ff1622)) (q (w 0x27ac03086d5018e 0x24d40ae89bb13ae 0x1860028a090cd6 0x19ac49a91cb0c7d) (w 0x18603080051412 0x1d9438f86e119cd 0x197c1ff917d0f92 0x411c1fc8a310eb2))) (q (q (w 0x1ffc52b8b2f190e 0x7444a98117000e 0x287423383650366 0x24d40028a0902ba) (w 0xc144f58061142a 0x12458040079376 0x744138802b0132 0x1c1b28249114e)) (q (w 0x26ec0308a15060a 0x1cc33e8a4c800f 0x57400389eb08ce 0xae49a80051412) (w 0x25bc47780310801 0x28c41ff914b01d2 0x29c44fd86490056 0x21c4a9820513d6)))) (q (q (q (w 0x1c0a78a2f143a 0x24d40028a0902ba 0xae0308a151376 0x245444d87ff1815) (w 0x1bc4015830905fe 0x28240ae89bb143a 0x1c4f58935000a 0x469433e80a88057)) (q (w 0x28240ae81170772 0x28540a78a2f000a 0xac49a89bb00c2 0x38241a3896e8093) (w 0x11848f986c1193e 0x18450a815d149a 0x27ac00380731376 0x1244a9802b126a))) (q (q (w 0x145048a310cfa 0x459c2d786fe810f 0x1d943c683cf049a 0x3744215896f0ec2) (w 0x21c39683ff0f8a 0x1244a982050056 0x21e0308a151376 0x27ec2ac8e9b0059)) (q (w 0x29348e58a7508c2 0x245451881b10cfa 0xc2472e8ead05e6 0x1b540248953010e) (w 0x27ac00380730056 0x24d40028a0902ba 0x1e4dd8061142a 0x1dec31f855b1991)))))) (q (q (q (q (q (w 0x14504814f145e 0xc140038d0b0e0a 0x28544dd81b312a6 0x1aa425a402b80c2) (w 0x23bc15584f51c52 0x3e5c0cf8907090e 0x342c0158a312296 0x1418283650102)) (q (w 0x2854003854f1376 0x2fc31f402b80c2 0x1c4dd8061142a 0x22a477a402d8056) (w 0x228c3f28901021e 0x42943158619114a 0x5743bd867d167e 0x38a2024c11f0ab6))) (q (q (w 0x452c06282ff0ac6 0x27ec0248a3107fe 0xac01689532086 0x1450489d7143a) (w 0x28540a78a2f126a 0xae00389bb00c2 0x57408b83b92349 0x410c8e589fa805b)) (q (w 0x28c433e802d12a6 0x2824003802b09e2 0x53c5178935000a 0x1e4dd8061142a) (w 0x1d243a88f5d2365 0xc2c5f8402b9f12 0x154890923100d2 0x7e42348625098a)))) (q (q (q (w 0xeb43bd86691c7e 0x7d415d80ce8093 0x415483185f503e6 0x288c4eb8ff92506) (w 0x415402a40618cd6 0x1fc403083ad1e1e 0x1bc27b881b116a 0x472c52588a514ae)) (q (w 0x2c845478a4f08d2 0x2874233815d0cd6 0x27ac5048a2313ae 0x24d40038a15000a) (w 0x18944c88fde80c3 0x1a9451880550492 0xeb40ae866b22a2 0x275c03080c1145e))) (q (q (w 0x144f58a091446 0x18649a8007142a 0x136c26292311479 0x18dc452406f8a5a) (w 0x2e0c0ac806f195e 0x3d43348469149a 0x1cc378824108ce 0x21e6de8aa280df)) (q (w 0x28bc0608fff1439 0x24d400289eb1412 0x60a04cc061142a 0x2a608b862903ba) (w 0x1a9429682e1056d 0x57433583d70cb6 0x28540308099075a 0x1c5048a2313ae))))) (q (q (q (q (w 0x18649a800513d6 0x2234323867d148d 0x145048a2f00c2 0x40048cf91a68133) (w 0xc1c7c787d90562 0x403c43091350406 0x16c6c580690216 0x29345258953114a)) (q (w 0x574590886308d2 0x24d40038a2313ae 0x119c030888d0c8e 0x282451780c1143a) (w 0x1a604c89eb000a 0x264034807321d5 0x28bc0608a1d08ce 0x24d400289eb1412))) (q (q (w 0x3cc41248e4480d3 0x29c5188a1d0e5a 0x28244a9811722a2 0xeb449a800513d6) (w 0x26632f800700d2 0x10547bc82971071 0x2f3c3cb88d91bba 0x201c52d8a8110be)) (q (w 0x2fe3bd88010ffe 0x12a2060d0cb0bd1 0x1c3c11586d30a4e 0x3f7a062c46712ce) (w 0x9243968dd917aa 0x354417d80c5143a 0x27ac4ae880510e6 0xeb449a91511462)))) (q (q (q (w 0x1a40028a09000e 0x30435d40c580c2 0x362c2aa82030183 0x24d40028099018a) (w 0x1e5a04cc65f00c2 0x3163bd8bcf1aca 0x2872063d27d1aa9 0x2a34064c21f077a)) (q (w 0x35440ae80731d6a 0x28c432f89eb0132 0x1c1d6893522a2 0x33e03480051412) (w 0x1cc61980a70191 0x197c4f580991aa2 0xeb449a91511462 0x1a40028a09000e))) (q (q (w 0x3263c588ee814f 0xfa479a87c70062 0x38bc48a82e70816 0x29c08f89fb0c92) (w 0x201c42f80cf12a6 0x2648a890e71462 0x144f58a090cbe 0x1a41d68061126a)) (q (w 0x33544554031800e 0x2c443ef82d110be 0xeb40c18801100e 0x29e1f691128133) (w 0x39e461184c30e51 0x21c42258c1d0c66 0x216c11087071502 0x44ac56d885710b2)))))))) (q (w 0x21ac4588e071092 0x13dc91887d911aa 0x26408f811b0216 0x11a456783f107da) (w 0x4cc77b075a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1805979735667294212),(2,1761333),(3,136349642915893),(4,14631420108),(5,1121514517064474665),(6,1013431976244813977),(7,139104865665225),(8,8301723966934272868380),(10,74961370777936233856442500),(11,1745097),(12,876608),(13,16710942784),(14,136352931741749),(15,7748766923128263027132948168384520),(16,172881056634402424161482288060179467673620),(17,869295895099056180),(18,382494994799704625304445704581106295316500),(19,9150454339406364483637),(20,7379382258550462029958),(21,9335169523761490337968),(22,4612109404624673546265),(23,123709353992340),(24,1117002668951986229),(25,9298167936027263213632),(26,626455997338303289746328264744),(29,136345952182325),(31,89464532510094128935411720),(32,136353804181599),(33,1139547059462348840),(34,38387305919405101037404213),(35,1013432526336352469),(36,1416267478904515311246132898013367328699752473),(38,18279035134983241735290215033567649812),(39,1144053408674275529),(41,17614360255194815265542450534684925956),(42,1182071540700742933386846134506686009466626070),(44,1139531663546949673),(46,828759099600601128),(47,139104932773974),(48,1117015866313211957),(49,76167935017930529062690840),(50,84634842762101855451463685),(51,2213848002167801323525),(52,1117002668952223797),(53,170158797820741757707318536198358858645524),(55,11602052036813190164409318060932028972446676910105),(58,139103322169557),(59,15384998935372755279892),(60,28412966787175725851156502),(61,1139531662540316713),(62,689131016530862120),(64,110513871708200),(65,869289846107152517),(66,623991300856338407472222347289),(67,140204712886429),(68,84121834528808),(69,345768760138757386688185252093867606843433),(70,74961702720219023751421992),(71,84122371432488),(73,7674638256168252833927),(74,110511187370024),(75,16711876648),(76,95044101629416458603539236589136799282036168628314120),(77,7379346223155702169641),(78,7379382251952721133609),(80,9150539929794080481333),(83,21103644531931259114162261711701196804),(84,309514328707733704326712074248),(85,1148554259388358860),(86,1013428127350202518),(87,140200685805715),(88,121510330744989),(91,139102919295133),(92,1139516821348728872),(93,1013422626637553797),(94,7969952812676766965907),(95,46691709527481883953912084725322227772),(96,5030594721826571818196774203662488),(97,140204712886463),(98,517250301749823222766139517874676651491356),(99,6653251867230143513190591097020441),(100,1148555910333448396),(104,8781505959783715446919),(108,11806281034482084618249),(110,4685909894465293828104),(111,1139532216055480524),(116,1148541614803247264),(120,211029054255711108461383086262315783107970575255330844),(121,11073388584),(122,8322211925),(125,2040039),(126,263425806174914808112259227325391812529505440630980614),(128,4685864848026679713817),(129,8052730660229118212312928069328921),(134,1013427027905290373),(138,1013420427614298152),(140,129660688737417497971761177),(145,801735851965055028),(148,20771337599837721755763337266649415684),(150,864792293793751092),(152,86321663205428),(154,117107988783156),(158,12953264180),(160,117108257234996),(161,76170628643448888942133404),(162,7822122132365992763416),(163,117108525670452),(164,117107988668468),(165,3300654586388159899672982579552849538878341124),(167,16980385985),(185,4686035992509906731073),(194,172881056634404904272801227475779668123673),(208,210015244525627),(218,121508518396059),(222,1892404),(228,569517707924716391022665662617),(229,467994533489602041545992814728),(230,12013690932),(232,1013416031379914897),(233,614078708174885326958870339604),(236,124830114099704672834740264),(237,117112150016204),(238,84931650950845872730546229),(240,15089999660526313381934),(242,1148541614467653789),(251,106115489980456),(252,38387896242242555669504073),(267,572010483352567861),(268,479138343962291102029631371005531292639250),(270,140204712665277),(274,1315111018065862660),(275,828757448319205416),(276,95118829854760),(277,11611185192),(278,2039848),(279,11074052136),(280,11611185204),(281,138002468020357),(282,11074052148),(283,774709854475821097),(289,11745419304),(290,56221839806623085169639464),(291,11208286248),(292,15503515688),(293,572004987136647197),(295,14362550358),(296,1035923583015108649),(297,8227819849765290942484),(301,1148520721666113702),(307,91820295004200),(311,6789194543930004275240),(312,828759099600830504),(313,828753601908244520),(314,7084346957107567919145),(315,828759099466383400),(317,1013430875927609497),(318,940872212109517221909569691701),(319,17614096561584327188257083269163991089),(321,307041168527758110209454997532),(326,12483674284),(329,1265580220942393389),(333,15938549880221713530900),(334,10330559527381406785553),(339,55616971018898857228566568),(347,1393940870750453478199875775019639134916780057),(350,102767402377213166832230452),(352,126941269622481847775969294),(355,62871743399174749788635270),(359,435582533303392589543607963695422059651101),(363,1035934029919518873),(375,11879702568),(378,572025878663045185),(379,1139534415614607388),(381,11879686184),(386,12953460776),(387,11879456808),(394,1466420),(395,842263300809064500),(396,4612068857383009550348),(399,15503696045),(403,12483698728),(406,4259615216634682837613948167347618413067747372),(409,76473265994280010949894196),(410,136904298913832),(411,47834460495901),(413,990910679572750388),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(418,14295834777),(421,14227767320),(422,16711852185),(430,12953526324),(431,65969835572562788519445135619644628998),(432,12416393268),(433,16711622708),(436,1585335794821365789),(437,12416393256),(439,9334845229949743407156),(441,118210251923508),(442,12415565864),(444,419245490041708581165140276767419340472324),(445,58337681405927364815429672),(446,1148544361770221721),(447,101715093749800),(448,959350843269857414),(449,63473212974271282773939517164926517292),(454,126035017979635242799349786),(456,5111711971772292256281481385705525),(458,1139508573870653492),(459,138555176222816),(460,479170744280076426255796091080669873537065),(461,572010484359241776),(464,14905446628856040898589),(471,1441187617906696221),(477,1585336894333083677),(482,139100906020916),(484,106115556081704),(485,106115556941876),(486,1148557006153908397),(492,139100905775156),(494,139103322087612),(495,1135012671898640437),(496,103366442385460),(498,1135011021691519029),(499,2039961),(508,103372308125991632708026390),(512,140204511338671),(513,1148544908840575016),(515,1148544912935469256),(523,123709488226505),(526,569520428376849001399881097376),(532,614073875976916142143262752902),(539,14648255077280830267396),(541,9798992004),(542,109414159106183),(552,9335169517714041733273),(564,423386198627786759),(567,31133049957863237821300743),(569,13154754612),(570,1117016417613045964),(573,15385147560759206092853),(574,15385147560757058314260),(579,1035945575865442438),(582,139101174235289),(584,4685936918815461417022),(586,4685909891720541544477),(593,76473265944737116312862772),(594,1013420430030217256),(597,515045625116864774940935815313),(598,7139717697535322551235190590914604),(599,3136216737648679788566),(601,8117549285463603519621),(604,1148557009845133502),(605,435607955214782188190436114303638191620102),(608,2398346968101550194705),(610,15053020595190753755202),(612,487301963811353665401371977905545115148325),(613,106113610784921),(615,117110606078004),(618,1040437629144105110),(621,2515281262251981731508037960089628),(624,210471871973069588414983249937),(626,13960208573),(628,1117016417478754461),(629,13758759076),(631,68010268698601747129802897),(640,968391028141760564),(644,12616892456),(645,8376949633909195151592244694401028),(646,37782769078487609153757192),(648,128452427041132916653998094),(652,1148536114023440436),(654,8154032906457613606972),(655,126457260597391),(657,1135023664799686749),(664,136354475008087),(666,86321931657268),(674,15385147566806989971524),(675,1139523419156750481),(677,828752501121523752),(691,2576175536713327825012629216698421),(695,12953575476),(700,8032705751221024315005589015511069),(702,16980082852),(706,37782510954696407897251876),(707,10552109610749409837073),(708,14094442976985704554590),(710,584376011005927966967048994868),(711,140204578758864),(713,4686022485557972779030),(714,6383064391346146607170),(715,1013430875927552145),(722,175930383802428),(723,828752501658509364),(724,12953239604),(726,153937466564628),(728,980554900497293909560847351874),(731,41210733378205472860082304990200381574),(742,841824919044295263234681782276),(746,123624471543818438381576233),(751,1139532215585316948),(752,119687567144357779625836585),(753,118209245290548),(755,563003285842878534),(765,129661795582611912733114394),(766,71946615440029235647253068076711813124),(767,4095636594410694066220),(769,1008922871139590228),(770,864792293592432692),(773,4686035996357056512053),(774,136903425425432),(775,118761014763656),(781,9408956494009484419229),(794,7969952807728964640904),(796,806228455133192232),(798,15385147560759206051860),(799,16644644948),(812,139104999710893),(813,22065294554938933353062422),(827,1116976830160551988),(833,1148541614735728785),(839,3394583760614417702934),(843,7969898772232433508497),(849,140204712845364),(850,563003286044237884),(854,53332153114649),(856,97020208170713515693719577),(868,1148541615004549206),(870,15033171992),(875,1531271707766267929),(879,41210530531823794999465489485427097625),(881,572010484829167686),(885,118206560108584),(887,65289927318509558187573380),(890,193522435891291),(893,876630),(896,1121514519010517044),(900,200118431744044),(908,1148541614467260468),(909,1148541613930578093),(916,1648378493358686254),(917,7424248318089640411994315257593902),(924,37782769078483210838769672),(925,31434469571377318393446417),(930,1585320401457307733),(937,37782068178760806374227988),(943,436900846740611092),(950,534853873601235722806479700113),(953,16711876801),(955,123708011421849),(975,11363757328498919055401),(977,139102986444974),(983,4612122915424361234461),(990,465523891983560647902682038612027393589252),(998,490934144717930540),(999,4686022494354267422768),(1001,1787965337157812228),(1002,3481897),(1004,1823994134176776196),(1005,1842008532686258180),(1006,68725181423645),(1007,15385147558008749203476),(1008,3800421139085892427805),(1009,1010196854899879905402200621122),(1010,3547445),(1011,16980123825),(1012,103915527053364),(1019,3481873),(1020,3547409),(1021,1769972931565568044),(1022,1139534415078359193),(1025,3449113),(1027,3514649),(1028,3547417),(1029,33551455035463848864268334),(1031,3350811),(1033,4021795574921199894572),(1034,3514653),(1035,3547421),(1037,3547423),(1038,3252517),(1039,1143998428059172916),(1040,13960061073),(1046,3547433),(1047,8458527413568682421854823132790804),(1048,14352044320389790793794),(1049,1783483730447679532),(1050,980554901198310718406918766658),(1051,1819512527466643500),(1056,14942340130748496445506),(1059,114852565035850290759737397),(1060,122113314269300151913193513),(1065,7822338331539607421060),(1066,7969930299079226761256),(1072,3547457),(1074,168797668231353639991157475904853425307652),(1076,3318097),(1078,15200585535083281694728),(1080,3449161),(1081,3481929),(1082,3514697),(1085,140200685805713),(1086,14610298737421724516418),(1088,1148519071593185320),(1092,106397573658627413568462856),(1094,139104865665236),(1097,31133455808773400778055687),(1098,4686035995259021303868),(1103,101165002293288),(1105,3514711),(1107,1040432680804614184),(1108,1387177408666705940),(1111,15033639008),(1113,828753600968720424),(1117,905324690238660648),(1118,1013430876934185105),(1122,3449191),(1123,3481959),(1125,15938558894019246301263),(1127,6973698020061322969128),(1132,14093884498193162969135),(1136,139100905914420),(1137,51177427936563469212387987540404125700),(1138,9335065929974743187604),(1139,51177427936563469212387987541813526534),(1140,1139516819134160936),(1142,2213848007114865426452),(1143,136354073264332),(1156,9150431838455087546420),(1158,900799093062967305),(1163,123160269340877),(1167,4612122919274396909628),(1169,548888),(1177,1139540462795194525),(1181,139652271947848),(1183,563003285574426649),(1186,136349710737540),(1194,1139548160517480500),(1197,139653413183653),(1199,16711950537),(1203,13960060968),(1205,1032479775274921298433243725868),(1208,1589839392301105205),(1210,1585320401457242185),(1212,1148519071593185332),(1213,53198639728292135961665617),(1215,28135088598325862856129281189829694053922877267972),(1217,446468079780808867878734050117595882135570),(1218,1148541614467678398),(1219,828760197904244788),(1222,9408852909565431488657),(1223,986407079945412756),(1225,15973753037),(1226,140203236532430),(1228,517285692445210994337682371364177278681104),(1230,569520428118585573870426202308),(1231,68010268680586249578455185),(1235,139101174472756),(1244,1139528367697559616),(1251,106115623993396),(1253,572024229395660865),(1258,1148541614803321039),(1260,136349240836228),(1262,77078356169914581881782296),(1263,47522051017484428944849675546773340177),(1283,117108189495320),(1300,1040432678724239400),(1302,51178016225478991900676069276831260692),(1306,12618036868861838114889),(1309,869298093988110388),(1310,29319919527911915526496276),(1312,1720444885033271358),(1318,3468379737509561810952),(1323,3383639),(1324,2810185),(1325,3416445),(1331,140204712779965),(1332,435607955214782193932870705013816843116569),(1333,16980590812),(1334,4685968444013859799102),(1335,9372085527150213128245),(1337,423386195674996755),(1339,1540282755446104086),(1341,1130524467246309524),(1343,1531274456680013844),(1344,3383679),(1345,4686036004055584063548),(1346,4686035995259021279292),(1350,255041944922882352690147565590),(1351,1540284404713701401),(1357,119307279958088),(1361,140204712886460),(1362,31133234447846165530722324),(1363,529902414494705247877689942041),(1364,1535763211222482992),(1366,2892119),(1367,3137889),(1372,3416405),(1373,118207835963539),(1375,3514721),(1376,2892097),(1380,1013431976445812881),(1382,3449173),(1383,4686022485558174400572),(1389,4686036004053637832752),(1400,16980345020),(1401,139104060145843),(1402,262470492037476332793191841836),(1407,572010483352510493),(1409,990910129816936500),(1416,3416373),(1419,3579091736498750930966),(1423,828760198508224564),(1424,3468379734762661847065),(1426,17114325164),(1427,1013428677709635731),(1431,3383655),(1432,1720444883154198590),(1433,16980492496),(1434,257513593465923049908695498769),(1437,15384967400829514850324),(1440,2398355985746165399560),(1441,140204712976577),(1442,85838345315539249942134796),(1445,15790975927630359339028),(1452,68725651284027),(1453,4686035995257544884284),(1454,11806479192864413949969),(1458,4612122919273859915805),(1459,7674683292164526555269),(1467,1148554254690189364),(1468,3137879),(1469,175930383802416),(1473,31435650401713008532832264),(1476,900803498021822473),(1477,139098758258740),(1478,1711498158918287452),(1479,139103321694260),(1480,3449129),(1483,37782510954696409709330492),(1484,9408708773486836031641),(1486,954848892909838389),(1489,3394583752915957235732),(1492,13825794191),(1494,572024229395562561),(1497,3579091739246523301948),(1499,4686035992510108016665),(1502,3579091739247999860806),(1503,13758963876),(1504,11364212270677036015666),(1505,12544222866021097578525),(1506,106115221422237),(1507,4612235516959917588540),(1509,13960061039),(1511,1711437685778513980),(1515,4612235510914550038588),(1516,15973613741),(1517,4612100396326712680473),(1519,972895731307413637),(1522,62870636653085369849487502),(1523,27808430166937916458303496),(1527,29319845655362830996938769),(1529,10268745780),(1532,2039860),(1533,91269733990452),(1534,2040001),(1536,15237582618667453587521),(1537,136903559659584),(1541,1261030437330010129),(1542,130855843790957),(1546,886396504000112933669085683750),(1552,702645110458195989),(1553,99135717629532080812924953),(1558,15385147558010427047996),(1559,193520556761168),(1561,2213847999418284015624),(1566,314466089824205014045945143321),(1568,31435023117833409453539336),(1569,8117414155484079988869),(1570,123708548448429),(1572,2398355975300804952081),(1581,1585320401322893335),(1582,2629913),(1586,990910679572750469),(1588,1002816059322052934992117514246),(1594,3800466178931396591689),(1595,1441187618913329169),(1596,138548733771828),(1597,139102986289204),(1598,1013428677710028960),(1601,89464347903039054343880729),(1602,1121513418626170952),(1605,124825649627337670324174870),(1607,1022615550694565007523274342422),(1609,38388006841633956350369812),(1612,262466865186185465618499870747),(1621,136353871487108),(1623,12618144960200965808201),(1625,4685909894469320687636),(1629,124825428261900238379884582),(1633,1117003218775326857),(1646,106115490054304),(1648,130856984846512),(1653,1013431976379195542),(1656,16980590780),(1663,124257968726189),(1664,140200685658164),(1666,959367887646138420),(1667,108202919607636519171989542),(1670,1135012671898640540),(1672,131403989008559),(1673,1445725305884565583),(1676,1121512868937465940),(1681,3874197750006850342286161172889608),(1682,4686035992508765798448),(1683,71334740861516989435453585),(1686,4686035992509906690070),(1687,9335020892328060756020),(1695,13758963888),(1698,16980435108),(1700,1148538315932352583),(1703,1720444885033214017),(1704,17114579116),(1706,138004548583588),(1711,3394583752915957219336),(1715,1130522268155822230),(1716,1261030437598470149),(1720,4686035998008270356542),(1721,572010485097603134),(1731,9408979024651333779644),(1732,7748194943147648823083879971110956),(1733,1117002668414541833),(1735,62871559003799854209179781),(1739,14647975849154721423385),(1740,1261048030589820950),(1741,3137817),(1743,1585335794821406800),(1744,1013431975439507609),(1749,262470492148165809933201719312),(1753,140202632290356),(1754,1711436584052072507),(1755,2535563673064374704558034179661849),(1758,140204712632477),(1760,8457975276292525074958909565992966),(1765,210015244607582),(1767,1139537713949221070),(1770,990910129817288852),(1772,140203236532443),(1776,10331293683938851233812),(1777,175930249584699),(1782,886464203882927368394676707396),(1787,140204712624301),(1790,14021056788617746849869),(1791,2576175537922622588514282166984740),(1795,14905446628855839596585),(1798,16980148412),(1799,1711471770773463132),(1804,999917329072046230),(1805,31435650392705809278091272),(1811,9335115471767049961629),(1815,1013431976714281105),(1817,136354073288905),(1821,1139548157161881652),(1822,1035942826683719814),(1823,4686035998008136097852),(1824,572025878663102524),(1827,122408425186410819356295234),(1828,38386973864499874327928857),(1829,1265619802891370516),(1831,3579091739246523285552),(1834,1585335794821480533),(1836,1585335794821341201),(1837,1585335794821480477),(1838,12953534641),(1840,1139537163924963430),(1845,1148541614467653792),(1846,3579091739247865643028),(1851,4686022494356415168604),(1852,1720444885033402462),(1855,140204712829133),(1856,572017632325673008),(1860,13208337187768711651407),(1862,1441220604597739537),(1863,193520556695625),(1864,1013427027301343385),(1869,15503843526),(1870,1585320401457192977),(1875,138552828133500),(1886,572025878662783005),(1889,85837127740363342447091732),(1901,37782510954696409709248534),(1905,15839584420),(1906,1585320400987480137),(1915,626468994656067309355330682942),(1916,14942245541958624911366),(1929,1013431975439237273),(1937,436899747228958742),(1940,1013431976714305681),(1941,4686035991409254187037),(1943,136903425425472),(1944,140204511650014),(1945,17114833116),(1946,140202833731774),(1950,89464347903048400192700433),(1951,9335178530960543547549),(1953,9372062935482716618805),(1955,3210102802479491235860),(1969,9335025395928627650713),(1972,139102986592444),(1977,16980082875),(1985,14647043593583743614985),(1991,7563957791726800871560),(1998,68009493665100585403318407),(2001,140202833797292),(2003,84122774044758),(2004,101166211055763),(2005,140203236507859),(2007,1013428676904648840),(2009,123314344747336099095494722),(2012,114859759342613973703311405),(2017,3468379745758248083481),(2018,16711950489),(2019,16711868569),(2020,89464348038143194538647559),(2021,140204712779969),(2025,10367534088020646502422),(2032,16711950549),(2033,1585335794821341257),(2035,10331293683941938372633),(2037,3468379732013882744852),(2039,15838355505),(2042,140204713033900),(2043,15503909071),(2044,436896997912944662),(2047,3800466176181677662233),(2048,1148554259522642124),(2049,15839035461),(2058,1720444885033271343),(2066,1139547059999383758),(2067,1540300898059345987),(2069,1117016417478811854),(2073,16711852233),(2075,262474421489161483201370275844),(2079,1013431976714739913),(2083,12618036865013211799574),(2084,1148538315932745878),(2086,1013431975707672733),(2087,14020088513049064382509),(2092,119311306506264),(2095,1116979029519540358),(2098,1013430326172065945),(2100,104465953792135),(2112,140203706155199),(2125,262470492295739760873408970758),(2139,37781330178397317089099784),(2142,139101174177937),(2144,119861063303365),(2145,954875284611965077),(2155,124826276812127629019258942),(2156,97020982960991158001016894),(2157,2150190453584401461496005454520324),(2158,4612122914324849532953),(2159,11363464594523139940357),(2161,6490680590218210865775342848057392),(2162,106397868775004646683508752),(2163,1261055729318830105),(2164,17613609744133712665672854680073576454),(2167,89464347903039054343864345),(2169,572025878662881333),(2173,886468435344661454830715985993),(2174,314474552969101674194794111049),(2175,12987079838376689066064),(2176,15384967400829514850329),(2177,65289853441461269392728214),(2178,22065294554938933353062420),(2179,115758705980227952252215369),(2182,2150158270771006118245676664365097),(2183,1387177408666705956),(2184,14093884496543895789647),(2188,5679337158002905117586178705793049),(2189,46525555980963722766791369219669041177),(2192,15089828501747556081668),(2194,126035017979635242799374362),(2197,14905541226988472623148),(2198,8117540287059971874949),(2204,435579043897361968613270922097335309008913),(2207,1585406721173233756),(2210,262470492369558262365773406226),(2211,1148524018992881814),(2212,1148524019798188182),(2215,869295895099048086),(2216,572025877991792700),(2220,11363487112520941248532),(2223,1013420430366113945),(2224,17114652870),(2225,1013430875927584921),(2226,119688268305299409180672066),(2228,1783483730917580844),(2229,6653125571957956327228293180325929),(2231,1139534414273028249),(2233,1540278906820042759),(2236,140204511649982),(2237,1013430327178879126),(2239,99135754523020228232028167),(2241,2576128490155799620174094440808492),(2244,1148541613527924911),(2247,228704928890967),(2261,12819341489),(2271,136902083084340),(2273,572024229194113084),(2278,1585320400316342301),(2280,12953575596),(2283,139102449631420),(2285,900803494196871191),(2288,15089819494548301324294),(2291,1441221704109383721),(2297,123708011643037),(2299,1116978479696093205),(2301,77077507466587350813245574),(2302,515044718533180521813973803150),(2304,896317492863058052),(2308,436896998315434009),(2309,31133049971391630768676889),(2313,53174799168554637821301394886822797337),(2318,12483698833),(2327,12987079838376689000521),(2328,15089733919008555704326),(2331,2150098845719558013830939430526982),(2334,423386197285609491),(2337,3800452665380647936007),(2342,17114833084),(2344,4686035992508765642769),(2348,5679337158002905149120721946222617),(2357,136903694426164),(2358,990910129816895621),(2362,262463238002884740209696759812),(2364,1004350550357254152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612989 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb400291511411 0x2872067c00700d2 0x2934230846722c2 0x28240678a3102ba) (w 0xc449a800513d6 0x2824016895281c3 0x24d40188069000a 0x3e3c80080c0805b)) (q (w 0x33c518802d0406 0x362c0398555060e 0x27ac03080e100b6 0x40fa016c935000a) (w 0x102018c88d0c8e 0x140074041800a 0x36aa034c02d00c3 0x2d141b480d909be))) (q (q (w 0x1f7c40a8abf10b2 0x199c31480a91696 0x2a608b83ab0cc2 0x200455c86d70c7d) (w 0xb40028a090306 0x259a060c935022e 0x3112067cd510a9e 0x33c03689150602)) (q (w 0x24d40168d510182 0x1a451780a9142a 0x275c4a980411462 0x1c0028a091446) (w 0x197c0168489126a 0x28bc018853080d3 0x18fa060c65f1412 0xb4060893521ba)))) (q (q (q (w 0x173206cc007000a 0x45844fd8a1d08de 0x11840678223002e 0xcac0ae875d0b42) (w 0x1ffc5888ab914ae 0x28240c18c331002 0xeb432f8489126a 0x1c002802d0182)) (q (w 0x36450a80411462 0x386324903e8183 0x1a3c10186111e51 0x33c036815d122a) (w 0x156c49a811f0182 0x36450a80e113f6 0x197c03480411462 0x1060028a09005a))) (q (q (w 0x349a034c01d0059 0x3fac504406d8e1a 0xeb40208935000a 0x18fa003c00700d2) (w 0xb449a8007023e 0x31dc62e8c0a800f 0x1064a28196805b 0x26ea034c08f1886)) (q (w 0x10e002888d0086 0x29dc1118121065d 0x119c3f28a570a16 0x3a7458b88bf116a) (w 0x7f448a89530a66 0x275c4f5848d217a 0x145048669000e 0x8741be406180c2))))) (q (q (q (q (w 0x18451880c19686 0x26ec0038a2f0086 0x1865578e9c8087 0x28c44a984950c7d) (w 0x1a067c0051412 0x440c4a940d986ce 0x132a070c9fb1536 0x21b2075c95303fa)) (q (w 0x3be23386f11976 0x18a44a981fd1789 0x1450480d91db6 0x26ec021803b000e) (w 0x5541e688808077 0x435c50e4043945e 0x2e445a83e903b2 0x23a401a89151d3a))) (q (q (w 0x28bc33580431462 0xdfc01d81551376 0x1450489eb000e 0x2bd405180da806b) (w 0x9f421b901503d6 0x296c52b8a8121ae 0x22d4312887d0ff2 0x38fc0fc88bf116e)) (q (w 0x24542998e9d123e 0x4ec0cb805b011e 0x1dec75e895303fa 0x19ac0aa8a2313ae) (w 0x2874003802713f6 0x9da021c0051412 0x220416b807d0546 0x10c51883ff015e)))) (q (q (q (w 0x10e1828155000e 0x229c1248fa900f9 0x27ac01a83050086 0xdfc01d81551376) (w 0x7f42144035800e 0x2bc15388808087 0x9dc0408043019e 0xdfc01a8095060a)) (q (w 0xec0aa89bb000e 0x10e06c89ba806b 0x20623386f11705 0x20450e865909a9) (w 0x3a7445a8a810b12 0x42f448a80710a66 0x28c433489bb145e 0x2be29980ee8147))) (q (q (w 0x1e5c12e829705d5 0x32ec06b88eb1046 0xd6483482390136 0x2a0a04dc6f100b6) (w 0x26c1f491d10b2a 0x1f4c41e80130446 0x1c84391887d1062 0x1dec33486f121fa)) (q (w 0x290403089148137 0x10940f183e90166 0x287426a82ff079e 0x65c0b081630136) (w 0x27ec4a981fd0276 0x185431286210c52 0x19a451189d70c22 0x27ac4dd80a31462)))))) (q (q (q (q (q (w 0xec0aa80350086 0x1860028a09000e 0x1fea04dc6f11975 0x17ec46a828f0716) (w 0x202c39484d50ac2 0xd6411c809b143a 0x43fc91783e90a5a 0x2afc5208e79202a)) (q (w 0x1e6447588f31502 0x19a4051877b00c2 0x1c51189d71462 0x1450489eb02aa) (w 0x26ec01d80350086 0x287403880ae80c3 0x1f1c8bc89150cbe 0xffc43d87650472))) (q (q (w 0x27ac0309149228e 0x26ec00380051412 0x18601a803b02aa 0x2be310862901c1) (w 0x1c0aa84891c7e 0x740028a091462 0x184021803b1376 0x2e60608a2e803b)) (q (w 0x7042ce822300a5 0x1f9440b8a57065e 0x2f0c09288991122 0x254c31f85ef0ab6) (w 0x1ccc50e8b9911de 0x45e448a8e5d122e 0x1d9418d87c70f8a 0x45241ff887b061a)))) (q (q (q (w 0x2e4057866b02c2 0x10c0308489003a 0x288c01d8155006a 0x1a5400380051412) (w 0x1c4c77b401d9376 0x7dc1f491d10f46 0xc143348a2f084e 0x20c02040359376)) (q (w 0x3a7409d8915011e 0x24040138abf13f6 0xdec1f491d11482 0xd41dc895303fa) (w 0xe744dd8007060a 0x28c433489eb003a 0xd602180051412 0x3a74040850b1169))) (q (q (w 0x245400980710a66 0x28c85e8155128a 0x27ac4dd89d7145e 0x109201dca310cd2) (w 0x10618480b323a2 0x19a47fc91830b25 0x36c0f58a4080a7 0x22d402987f91502)) (q (w 0x1c42998e9d117e 0x68c04f8041122a 0x27ec09d81df03c6 0x184431086150c4a) (w 0x19a44f58a2313ae 0x164a029c1fd0ef6 0x1863348ff90bfe 0x35c43fc81eb01b5))))) (q (q (q (q (w 0x20473b88bf00c2 0x245403885331d3a 0x78c0d1809f0082 0x9c4fd813b03be) (w 0x7f43bd866913d6 0xedc1dc895300a6 0x10c01a803b074e 0x26ec00e839d1462)) (q (w 0x1860028a09000e 0x20473b85ff1ae1 0x1dec33480710a66 0x296c60687948107) (w 0xfa42928a4111f6 0x1042a0842501ce 0x13fc04189150612 0x18401389fb0162))) (q (q (w 0xedc4a981fd00a6 0xec3bd83b9074e 0x28c43348043006a 0x741ce89bb000e) (w 0xd60028a0913d6 0x28bc4468fcb1b0d 0x741ce89bb000a 0xee40754035806a)) (q (w 0x26ec00380350077 0x28bc4468017003a 0x330c31a4035800a 0x1061b385d7017a) (w 0x26ec00e803b0069 0x8dc6a2401d800e 0xee1b581d8806b 0x10e33490d9081d)))) (q (q (q (w 0x9241ab86391165 0x4bc1c0405386d6 0x28c457f801c80c3 0x24540fd80688107) (w 0xe7445a86551d3a 0x43cc10b8c01145e 0x119c37189fb0276 0x27ac5188669003a)) (q (w 0x1c1b580051412 0x2452034c08312a6 0x251474e80891452 0x287401d8053116a) (w 0x19a4003836b00d2 0x1450489eb1462 0x1c429980808077 0xeec77284c480d3))) (q (q (w 0x215c45a85d5239a 0x3a745608c768103 0x28e7a1801c813f 0x2be29982e70735) (w 0x310c0f180b30069 0x28c4057891503f6 0x19541ce803b13d6 0xeb4517888d0276)) (q (w 0x254c002801d0146 0x2cc201ac0070106 0x30bc26d8caf16f2 0x300424888b5227e) (w 0x3d401a8a1d07e6 0x27ac04180a3075a 0x28c400e8a2313ae 0x3d8a01ac0051412))))))) (q (q (q (q (q (q (w 0x27ec54d86551ed2 0x1145178953073a 0x275c8798aff042e 0x1c0028a091446) (w 0xd42448a31003a 0x18a45b28bbc806b 0x1ccc6fb8ff48077 0x20e799902514ce)) (q (w 0x1f844fd803b145e 0x1c2018a1d08ce 0x7433589eb006a 0x1ef201dc0051412) (w 0x584170822314ae 0x3b6c7278585116a 0x18a45b28e5b0f5e 0x2eca051c66b0756))) (q (q (w 0x12e41f480c30c22 0xcdc4fd80a3145e 0x275c1d5866b0076 0x27ac00e80351446) (w 0x21a01dc0051412 0x400c24c40878caa 0x1c14115827700b6 0x167417d87550f2e)) (q (w 0x296c52b88711102 0x22dc45a88b902aa 0xeb42998e9d162e 0xdac00e8087145e) (w 0xd42018a1d08ce 0xec4a9866b13d6 0x16e0028a09000e 0x5544a2897b162d)))) (q (q (q (w 0x7ec0478307032e 0x119c335805b122a 0xd4201836b143a 0x4ec0028a0913d6) (w 0x16e003803b12a6 0x1e7c8b48223086d 0x1f9452b840f0652 0xeb445f88b510c2)) (q (w 0x2c4486f84368147 0x215c42c887d14ae 0x28c1cc8fe31dca 0x28e1d6866b0d4a) (w 0x167451a848f0001 0x216c43e8a571722 0xe646178ee510ae 0x61d6866b0d4a))) (q (q (w 0xb6c170846315e9 0x218452b84150b3a 0x189400088bf116a 0x1d5c3ae830f17ae) (w 0x16c33586a50146 0x275c0438a2f075a 0x27ac00e80351446 0xec4a980051412)) (q (w 0x100c63a8a1c8077 0x156c4f58035000e 0xec4fd80f50c42 0x25aa02dc0051412) (w 0x393c45b82b505c2 0xeb431087451766 0x2f633580b981ea 0x7401d89fb00b6))))) (q (q (q (q (w 0xee00b80051412 0x296c61684e3108d 0x22dc0b08127206e 0x3c8c3af86a5177a) (w 0x100c50e866b1caa 0x156c01a80071446 0x27ec07a83ad0c42 0x740028a090076)) (q (w 0x7401d89fb017a 0x164200ec0051412 0x28c44408287036a 0xee1f48aa8806b) (w 0x7450a808d000d 0x184123805c80b7 0x1762e9836b033a 0xfe400985fd1149))) (q (q (w 0xb9402e8155128a 0x435c42b841105b2 0x29bc1f9867d143a 0x288c4eb80831462) (w 0x82448a80051412 0x18d40ff89530756 0x7450a85d306d6 0x27ac02d89bb000e)) (q (w 0x17612388b28027 0x174c1b5819d00c2 0x186003801d142a 0x18c4172881b13bd) (w 0x19f444a8d251206 0x1f1a046c3f31a9e 0x9bc1a88f350192 0x40046a882fb0452)))) (q (q (q (w 0x2514086808d1462 0x4c517806102aa 0x7fc48a89530756 0x288c4eb86350412) (w 0x26ec1b580051412 0x28542e989eb00b6 0x2bd2009c007003a 0xb9440d8587224a)) (q (w 0x23ec30e863105be 0x22543bd8d251206 0xd41d683f31a9e 0x28bc0d181ff12a6) (w 0x245447281050336 0x4bc2b48165063a 0x174c009807d011e 0x145048a2313ae))) (q (q (w 0x1c1b5801d142a 0x4e4f5805b1376 0x156c02d81731375 0x119c00989fb01ea) (w 0x417a01ac053143a 0x254c0ff819700ba 0x28540298a1d0fc2 0x27ec003836b003a)) (q (w 0x1450489eb0026 0x400417d8d5080bb 0x254c11780bb04ee 0x28c42018a1d0fc2) (w 0x1740aa89451a5a 0x1c1b5801d142a 0x3d42ad805b1376 0x28244f5801313f6)))))) (q (q (q (q (q (w 0x59401a405b800a 0x2824003805b00fa 0x214a01ac9eb000a 0xbec133805d89d6) (w 0xd4518888106ae 0x1f40448165063a 0x1c1b5801300b6 0x28c4125863e8027)) (q (w 0x4544a980051412 0x285400384a51376 0x47ea01ac013003a 0xd444088bb05f6) (w 0x21541b5800500a6 0x1c00985dd0a9e 0x121a01ac01d142a 0x9241a88a311e6a))) (q (q (w 0xe44fd82730496 0xd44a2816908a6 0x21544a984a51376 0x153c04a81151f5e) (w 0x28241b580130bba 0x7450a8007000a 0x31f4800800c8027 0x26ea01ac5d30416)) (q (w 0x288c4eb80270ace 0x28c407a89eb000e 0x352013c0051412 0xa7c0598be50126) (w 0xe60f1839107be 0x28242e9833713f5 0x7450a8007000a 0x102c600885680a7)))) (q (q (q (w 0x24541d583f305ce 0x282410582091376 0x28540098007000a 0x1c84288405b803a) (w 0x1e5c29388130196 0x18743188a5b0d7a 0xa3c47d88ff0c22 0xfa48e88a41150a)) (q (w 0x337432f83e50392 0x14c4eb8367001a 0x28bc3bd83b908ce 0x282419b89fb0ffa) (w 0x254c50e805b000a 0x1c00e8a1513d6 0x18c419640619462 0x23645e7803f0c3a))) (q (q (w 0x216c5408a5b1722 0x2d7456d885710b2 0x1dec03089bb05ce 0x27ec3fe8a2f0772) (w 0x1c51189d7066e 0x14504801d142a 0x28c450e805b0de2 0x27ac009807112a6)) (q (w 0xc240e8403f922a 0xee48a8406186ce 0xcdc4fd87fd145e 0x287402d80051412) (w 0x26ec4f589531462 0x7450a803f00c2 0xc7c26a403f800e 0x337431a912d128a))))) (q (q (q (q (w 0x27ac050820b06ce 0x16e00e8a15000e 0x34815851b1d35 0x3600e8a15000e) (w 0x34013c02713f5 0xe0a006c05300b6 0x443c14787cd07e2 0x3194771821f046e)) (q (w 0x2f3c308861d0c62 0x27ec5408b1114b6 0xcdc42b88590e0a 0x26ec1738b5d15b6) (w 0x1c4eb8915001a 0x1dec1dc80530026 0x282400e8a6f145e 0x26ea006ca31000a))) (q (q (w 0x34029c06122a2 0xfc5378a2f0772 0x1c0028a091462 0x364a9801d142a) (w 0x27ac00380350141 0x164201ac01d142a 0x238c083802f03b6 0x884111823f047a)) (q (w 0x2e444ea8f3d04c2 0x216442d85d31622 0x275c19b841513f6 0x1c0028a091446) (w 0x1bc41d5801d142a 0x4c17389eb00e2 0x254c00680351376 0xfe323888c805f)))) (q (q (q (w 0x436c3e68c990719 0x126c130852f047a 0x296c4388b910f36 0x216442d82230886) (w 0x2cd43b0877919fe 0x1f0c147871b0816 0x3cd43998d5107d2 0x275c81584ff0d12)) (q (w 0x282423383ab1446 0xb9c4f580710de2 0x3401a89bb0026 0xfc517861112a6) (w 0x7450a8a1d005e 0x1f844fd402f800a 0x14504802f006b 0xbe4f58a1d12a6))) (q (q (w 0x2b2201fc0831119 0x8242e98c7d2002 0xbc48a803500b7 0x28540038a09143a) (w 0x344a989eb003a 0x163c798402f800a 0x285401786890a7a 0x28544ca800d003a)) (q (w 0x36017800d003a 0x1ff4017d251145d 0x4c0ff80051412 0x285400687771376) (w 0x28c40138007003a 0x2c9c3b68590806b 0x6e426884b30022 0x3a442e9857303fe)))))))) (q (q (q (q (q (q (q (w 0x263c34940118276 0x174c4cf813b0022 0x15540028007001a 0x2454013801d142a) (w 0xeb4504851d006a 0x140ff8451145e 0x285400687771376 0x465188007003a)) (q (w 0x1f1c23386f11a45 0x23bc6ec878b143a 0x3a435c904d0a4e 0x884111897e804f) (w 0x1f942058f3d04c2 0x28d44528861105a 0x156c2038a1d0de2 0x152435e85d313f6))) (q (q (w 0xb9c013865f2002 0x282451189d700e2 0x28bc1d689eb0026 0x1ddc4dd800508a2) (w 0x340ff801101d2 0x9e003801d142a 0xc0490e8ba904b5 0x63c0c6809301c6)) (q (w 0x23bc05a803920be 0x24542aa8683117a 0x11443bb80e9004e 0x44002800703fe) (w 0x9e00e8a15001a 0x40046a8873317b1 0x13a429e80110c9a 0x7450a800d004e)))) (q (q (q (w 0xc401789ba801b 0x32008ca091b42 0x50a007c005001e 0x82c83286930082) (w 0x3c51792511376 0x342ee80130022 0x28c400e8a15000e 0x3e48a80051412)) (q (w 0x28bc92887771375 0x1c48a800f22de 0x3400e8a150026 0x3e0028a091462) (w 0x28244a983b900a5 0x3c1048451145e 0x14003801d142a 0x28b482f40119462))) (q (q (w 0x363c4a28199020e 0x10347dc82d905b6 0x23ec43087e514b6 0xeb46a783f31206) (w 0x1dec00887771376 0x2441048451145e 0x275c518800f0aa2 0x4c0028a091446)) (q (w 0x2854003800d0bba 0xec3e3400f803a 0x49422186010afe 0x27ec7d7865d0ab6) (w 0x1450480170c1e 0x1acc30889530756 0x342ee854f001e 0xfc00e8a15000e))))) (q (q (q (q (w 0x4c10589bb05ce 0x2854003800f000a 0x3eac1284011803a 0x62c18e8357020a) (w 0x1fc66181910312 0xa1414381b50022 0x153c2ee8d510d66 0x2854003800d0026)) (q (w 0x2672008c00f003a 0x4004344844f132a 0x1c2ee80050022 0x2854007800d0a9e) (w 0x10748af4011803a 0x3c4c34485dd132a 0x3c4c13d900109e6 0x3400780050022))) (q (q (w 0x4600e8a15000e 0x1a5c5ce80571f39 0x400427d84f3058e 0x165c56489dd0286) (w 0x2454048820900b6 0x177424481750022 0x3c003800d0a9e 0x3c4a008c01d142a)) (q (w 0x440ff91630c36 0x7450a800d001e 0x88c0334007800e 0x393c0af80a6801b) (w 0x93c495400f9766 0x4e02f8a0a8023 0x280200eca5b0189 0x2145074027954e)))) (q (q (q (w 0xc633681f8805f 0x300a01ac22d000d 0x105201cc007000a 0x217c312882f05b6) (w 0x200440381dd1622 0xeb485b81830442 0x185415b403b80e6 0x14344e48a050c4a)) (q (w 0x40cc4f186f100e6 0xe407d8a0313e2 0x140038013006a 0x86493a8970807f) (w 0x143401f81dd1b32 0x1cc006803b0216 0x272481989e30de2 0x27c407d8a03140a))) (q (q (w 0x4c01c83ad006a 0x280201dc005000e 0x1c4f8803b1fc2 0x94c717403b800a) (w 0x13844a586111222 0xeb408f87dd17b6 0xd40098039004e 0x1c01d8573000a)) (q (w 0x1f540a5832a807f 0x200440282211622 0xb9c14e873b001a 0x10603986f1023e) (w 0x252c38686c91c5d 0x110c308862f0da6 0x200410f910100ee 0x10448881831866)))))) (q (q (q (q (q (w 0x2724039803f141a 0x47c07d8a03140a 0xe401383ad006a 0x1c009803b0ae6) (w 0x257c4f1403f800a 0x15cc01c8027007e 0x1c00280130076 0xe600b89ac804f)) (q (w 0x12201dcbfd000d 0x9fa01fc4670bce 0x218448084152222 0x2c5c2d188a51146) (w 0x1ac08d810b206e 0x38fc31286a50ef6 0x19a430583ed075a 0x1264e089e90083))) (q (q (w 0x8200dc01b000d 0x8608b83ab030a 0x253c029c65500f5 0x274450d801b0042) (w 0x1c07d8027006a 0x1f64689884880af 0x44840ac805b898a 0x189430a800d00aa)) (q (w 0x15c50f808b075a 0x1ec401a866908d2 0x1c07d8a1b13a2 0x283a02ac01b004e) (w 0x3ec02a80579fc2 0x5c4f34055800e 0x15600380fb00aa 0xd202fc3db00b1)))) (q (q (q (w 0x18602a80271ffe 0xec033cfe11365 0x1ba030c00700c2 0x296461140218042) (w 0x372a037c433204e 0x1c637b86f9220e 0x1bc038803f0041 0x2102010c6f10cd2)) (q (w 0x217c611884909b2 0x604402880710e6 0x119c37880731882 0x2d0201fc6790ce6) (w 0xeac882800d014e 0x2532037c073022e 0x1c01a80531fc2 0x5640af807180de))) (q (q (w 0x1540308021007e 0x1c203dc027006a 0x1ec2348a4d02b2 0x184010807308ce) (w 0x1c6013803500aa 0x216203dc54d0011 0x57c25d806f003a 0x19e401f80bf02b2)) (q (w 0x761d680210ce6 0x293404c815900dd 0x119c039801d08d2 0x1c41cb801d8042) (w 0x1840108573000e 0xfe013803500aa 0x1c60038fe11399 0x1c401f8fe11421))))) (q (q (q (q (w 0x1c01a80610042 0xe201fc055004e 0xe6003803f17fa 0x29cc0c2800d001d) (w 0x3e33483ab00f2 0xd48198053128d 0x1c846ff4061800e 0x20dc81b84c50442)) (q (w 0xfb431291210fb2 0x340ac815f07e2 0x1243058e3f0d4a 0x12633489ed075a) (w 0x57c312912100b5 0x38fc352800d02b2 0x10633483ad0082 0xe4007803f00c1))) (q (q (w 0x122007c027006a 0x15401a800f002e 0x3e01c8027007e 0x27a201cc0171381) (w 0xfc01c800f2066 0x5c642400f800e 0x1c01f800f0073 0xfe3b989b8801f)) (q (w 0xec4d780331879 0x1c00d8467007e 0x5d424485e5004e 0xce34a8005001e) (w 0xcc0108e61005d 0x9c00380fb000a 0x8634a800f006a 0x644d48045135d)))) (q (q (q (w 0x1c5fe8027001e 0x393c30880588033 0x27f48958e07051e 0x844fb89c50082) (w 0x3c00380fb13ea 0x9c01a86690172 0x3f2017c01907da 0x2c4455f87570f02)) (q (w 0x216442f8d13159e 0x343ec8849005e 0x490c91e89c513ee 0x1c07d80b913ea) (w 0xd43348019001e 0x256c11b402f804e 0xe74706857d08aa 0x27f44f087b1005e))) (q (q (w 0x844fb89c50082 0x2e400780fb13ea 0x9c00c80350cd2 0x482c7974019800e) (w 0x9c01a80070036 0x257c4d94021801e 0x845fe89ad005f 0x17a010c019000e)) (q (w 0x1ba019c94905ee 0xcc546815902be 0x9c010803523ae 0x27144fb80fb13ea) (w 0x644f980070912 0x747534033801e 0x27d44fb89c50066 0x3c00380fb000a))))))) (q (q (q (q (q (q (w 0x7601a80270042 0x74019cbb701e9 0x278200ec021004e 0x3c003803b9a32) (w 0x9c019801d0032 0x3ffc00d400f8042 0x19a00cc027006a 0x1c797801917fa)) (q (w 0x26b481989ae8033 0x66003801917fa 0x9c01a920b0035 0x482400c401b8032) (w 0x2ff44d6802f004e 0x287a00cc0070036 0x295c0298a770146 0x439c03c87ff129e))) (q (q (w 0xd4013815d0cd6 0x3ec50d89d10032 0x1c07d89f5000e 0x6e01a80271ffe) (w 0x1c07d805713e9 0x3f8450c401d8036 0x2f2c6a8402193fe 0x1ffc32f85271916)) (q (w 0x5748738a4d1882 0x1cc00780070042 0x119c01a86f10036 0x3d1a00dc027003a) (w 0x19d41889101228a 0x439c7e188ed1002 0x1c07d8a1b02ba 0x3d41d6811f0ab6)))) (q (q (q (w 0xd400c801b004e 0x3cd43999080803b 0x6c905801c8043 0x279a00dc035004e) (w 0x7607d89f52066 0x3c00d893b13fd 0x11f445b8e5a801f 0x1a92017c1170152)) (q (w 0x378c0d540338cc2 0x141c430881b03e6 0x20345478b17114a 0x18940019037098a) (w 0x3401992310007 0x27b41d6806b1db6 0x490c91e8947010e 0x27048ed866b00f2))) (q (q (w 0xd40ba903313d2 0x64013801b003a 0x3fd201fc007001e 0x2a8c6fb85df0e66) (w 0x180c59089491b7a 0x3c34a80270032 0x1f6c001400f807e 0x574921923d1db6)) (q (w 0xcc006802f0c06 0x27140078ea7075a 0x1434a803f13ee 0x6c00e8019006a) (w 0xe2001c027000e 0xec00180070036 0xe00d80070006 0x16b42578dc11001))))) (q (q (q (q (w 0x27048ed846f001b 0x47c2ad817513ce 0x283a007c0f5075a 0x3200ec0fb12be) (w 0xeb408f89cd02ba 0x11bc4af80f521ba 0x47c86e800f003a 0x6c00180f50ab6)) (q (w 0x1c01a802701f6 0xd3449c40038032 0x3e5fe8920801b 0x1c1a68003000e) (w 0x6600180070c1a 0xd6c3a4831b2439 0x43ec11c81550e3e 0x295c597809b0b46))) (q (q (w 0xeac021808107d2 0x248c029870b1232 0x241423386f11262 0x3ec497866900d2) (w 0x1c00180050022 0x1a00dc00300c6 0x183400d801d87ce 0xc00c8035000e)) (q (w 0x6c00689fe8037 0x27d2006c003000e 0xc07d892f069a 0x299c06f401b800e) (w 0x9e73f8f33249a 0x189451a8aad0001 0x19ac0518b970eba 0x248c0138937075a)))) (q (q (q (w 0x24c4002801108ce 0x1c006834d0006 0x183400d80350032 0x281a000c003000e) (w 0x4003834d0006 0x1c001860c8003 0x3f8400340018002 0x183400180010d9a)) (q (w 0x24ba000c003000e 0xc00380fb07ce 0x3d4310855b18ea 0x400280030022) (w 0x1b347e2800e801b 0x3e0038003001a 0x3d400789230acd 0x1400889310002))) (q (q (w 0x33416040198006 0xde446287251c0e 0x1b7484d87d911ce 0x1d6c18890db1126) (w 0xcac8ac88a9088e 0x156c4918b111676 0x407a800f075a 0x1400884671262)) (q (w 0x1c07d892f0de2 0x45aa00dc0350006 0x19ec0b08e2f2136 0x28d482391730cbe) (w 0x12242ad886f113a 0x45fa013c6f108ce 0xbe378917314b2 0x1d6c68382550651)))))) (q (q (q (q (q (w 0x125c24e8ded0a0a 0x28d44508873118e 0x15d401781290cf6 0x2c4400d8113024e) (w 0x18ac30c8145004e 0x1b342ad85730c22 0x3d400783ad001a 0x4423389310002)) (q (w 0x3ec49786f1000a 0x6e01a8003000e 0xcac19891590991 0x1dc44c88c30fca) (w 0x3c1d6892314fe 0x119c498800101ea 0x24bc37880050022 0xd4001800701f6))) (q (q (w 0x231c35f872a804f 0x1c2445086cb04f2 0x19d43cd8a350e0a 0x426c46888d70efa) (w 0x3c1d6892306be 0x1bc4233893101ea 0x1c01a80fb125e 0x110c52d80270226)) (q (w 0x156c55c8577088a 0x6400d80050022 0x2f02017c0010006 0x22019c75b0d7e) (w 0x127c4c98b890d06 0x231c36c8e890e3e 0x19ec51a88a110e6 0xcc449802f09fe)))) (q (q (q (w 0x2c4455c85770886 0x3c1d684890ab6 0x1bc4008846701ea 0x1c01a80fb125e) (w 0x400d80271842 0x3436680191272 0x3fba017c003000a 0x35444c1840b0e1e)) (q (w 0x197c33d867503de 0x21bc44e8a35208e 0x9c089802f10b2 0x156c00c89390036) (w 0x407a800f075a 0x1400884671262 0x1c07d892f0de2 0x1b347e280350006))) (q (q (w 0x360038003001a 0xc493895f000d 0x188423d918e801f 0x2ff4490800f0d9a) (w 0x407a8007001a 0x7400280030022 0x391c4ba88408003 0x453a001d1cd0776)) (q (w 0x373a002c16f063a 0x194406f40079fee 0x3e33f8812801b 0x3b0a00cc6250fc5) (w 0x45ec023401b8c62 0xc1d082ce803b 0x9e0b6881e8007 0x14040068fc70029))))) (q (q (q (q (w 0x31e42e085651606 0xf6479f400d8002 0x49ac4f540158002 0xbe00085731536) (w 0x10a019c5d924d5 0x40de8a1d07e6 0xbc1a684cf073a 0x19da017c001068a)) (q (w 0x4127802f0282 0xcea017c0010066 0xbc45785d30c8e 0x46fc4dd402f8002) (w 0x4f463c800d005e 0x4d421d400d8002 0xdd4375889f1a0a 0x3512017c001062a))) (q (q (w 0x438580070666 0x8c451d828c800f 0x52019c7610b1a 0x1bba01ac65514f6) (w 0xc541b187010016 0x28bc2df80970017 0x5245ef40398002 0x24d482c876e8077)) (q (w 0x1d2a01fc599001a 0x2eb436f8527243a 0x23bc71387370ce2 0x48c22b87790f12) (w 0xf6469780151266 0xfc4dd8655028e 0x1bc43518a310e16 0x27ac01c8007143a)))) (q (q (q (w 0x418a802f002e 0x487429384aa802b 0x1e2422b8bad11de 0x1eb46ea87790f0e) (w 0x43518a310e16 0x1c8c0ad92368083 0x29b45d980dd147a 0x2bc48a80410c22)) (q (w 0x34109867107e6 0xbc03989d71446 0x27ac01f89bb0d2a 0x28743518a31002e) (w 0xe5400a8953000e 0x1060008039062a 0x7c1dd91cd0005 0x1f5442f88bf1196))) (q (q (w 0x201c4048b2f1502 0xe37887ff100a 0x56c5d9849110c9 0x1041ce867107e6) (w 0x35a40c18d99020e 0x287400a89530006 0xe435180071462 0xbc03989d71446)) (q (w 0x5c4f5803f1376 0x1d450a40078002 0x2a003c039000e 0x401780070b7e) (w 0x25545798032800f 0x1c2c3f38af11ee6 0xe40038001134e 0xbbc12289d8800f))))))))) (q (q (q (q (q (q (q (w 0x341447083c5026a 0xc541ba8509113e 0x2e517800101e6 0x5600081470069) (w 0x48dc8958783159d 0x479c0c18c691066 0x22fc4308809075e 0x11a40818a730af2)) (q (w 0x1cc4eb8a230cd2 0x7c0418a30803f 0x27ac385801512a6 0x5c34a85eb002e) (w 0x1c504800d126a 0x2e00589bb145e 0x430429e87371665 0x31ec3b187870946))) (q (q (w 0x2854323870b14d6 0x2e0008a2f0016 0x17ac38587e70055 0x28bc00b800b029e) (w 0x3dca003c007001a 0x2fe2005c001078a 0x1e003800d8002 0x560e68135067d)) (q (w 0x5200fc0010075 0x7467540158002 0x504013401d8b76 0x46ac83440278002) (w 0x91c1ba827104e6 0x5c421d402b8002 0x16ec00e801f02de 0xe748a88006803b)))) (q (q (q (w 0x4f44dd8a31099e 0x5045bb80271412 0x2762013c001126a 0x142400a8d050056) (w 0x418a80f306ea 0xbe33891c2802b 0xe8c40780f103c1 0xbc31286150032)) (q (w 0x1dec33883f31396 0x1dec01889d71446 0x1c4f581bd143a 0x400b801d142a) (w 0xc41d9802e8063 0x282400e8a150ef6 0x1943ed402f800e 0x56c0f688030fee))) (q (q (w 0x2174337801901da 0x2fbc01684c110b6 0x662998c77013e 0x75c2a080d316cd) (w 0x40a3926d0162 0xb340e281ca805b 0x276404e835b1576 0x4874068802d1956)) (q (w 0xe7439a8019122a 0x1c18b8341051a 0x5d44f589d71446 0x9c00e8a15002a) (w 0xc540918b25002e 0x438a00cc001028e 0x1bd47478de3221a 0x21d455f885d1112))))) (q (q (q (q (w 0x8e412f882b0faa 0x87c11a8cab06b6 0x1cc4eb8a230032 0x28744f580150de2) (w 0x285400b8027037a 0x48c5928007003a 0x660008147062a 0x197c51e90e91c9d)) (q (w 0xf8c21e83851c32 0xf42048315164a 0x23ba016c00102e2 0x15042a68e1b1a92) (w 0xc0415480930a4e 0x275c5118171005a 0x2fbc48a895300e6 0xc645f84ac805b))) (q (q (w 0x196c404829305b6 0xd6c1c281551b32 0xc543c98b2507c6 0x47f2019c0010812) (w 0x16dc28f8e3d098e 0xfa45d9865f0b72 0xd6000831506b6 0x11742d58d550f8d)) (q (w 0xd46558349003e 0x944019870f0602 0x288c3c98d0d005a 0x6f450e86f113ae) (w 0x18a45f789150aca 0x27ac00389530766 0x84c00b8a15002a 0x9c0ba801d0032)))) (q (q (q (w 0xc200fc0010812 0x202414983ef07d6 0x18a41d981831682 0xc5400f8340805b) (w 0x644a9802d020e 0x54039801d142a 0x275c00b89eb004e 0x7e00080071446)) (q (w 0x222437a8e8f1025 0x296c43a8abf0f3a 0x8e412f88251056 0x1ce45928cab06b6) (w 0x7c10f8231046a 0x1bc4039831513ae 0x6f450e89eb002a 0x18a41d98017004e))) (q (q (w 0x2854003801912a6 0x181200fc001003a 0x7c0838d051956 0x28c400c8953005a) (w 0x275c5118007005e 0x27ac00a8073062a 0x9c504801d142a 0x1e0008409002e)) (q (w 0x8c8a78d051955 0x282400389bb06ba 0x52003c001062a 0x1c23380270202) (w 0x6f450e801713d6 0x21cc06340198002 0x439c3ff8805191e 0x1c3c23386f102ba)))))) (q (q (q (q (q (w 0x28c493c8d510462 0x9c00a80730032 0x5c4f5800708ce 0x2fe400081bd143a) (w 0x2e3415e40078002 0x560008ab914b6 0xcf2009c0f50025 0x41ae40178002)) (q (w 0x7600083408033 0x8c200fc0010629 0x411a40278002 0xbe00089a6805b) (w 0xf82018c00107b1 0x43f440338002 0xe600088e0806b 0x261a01dc0011211))) (q (q (w 0x44e3403d8002 0x1060008e3a807f 0x36ca021c0010505 0x458f40458002) (w 0x1260008b8e808f 0x2e2a029c00117e5 0x45fd40558002 0x166000822480af)) (q (w 0x340202dc00116ed 0x42b7405f8002 0x18e000860480c3 0x4c2032c0010379) (w 0x401140678002 0x1a600083608047 0x14d2035c00106c5 0x41e5406f8002)))) (q (q (q (w 0x1d6000847280e3 0x4f203bc00101e5 0x42d440798002 0x1fe000897880fb) (w 0xdd2040c0010a31 0x42f140838002 0x21e00085a6810b 0x227a044c0010a11)) (q (w 0x4096408b8002 0x23e0008226811b 0xf22048c0010dd5 0x435140938002) (w 0x25e000836e812b 0x1c6204cc0010245 0x41b9409b8002 0x296c70780148003))) (q (q (w 0x462414640158ef6 0x2762a78967064e 0x4e75380131119 0x27e4a991f70ea5) (w 0x28242ad801302ea 0x136317804c8143 0x28bc01c8243119d 0x2240418077003e)) (q (w 0x21c21d4039845a 0xac041807700a6 0x1dc40448077126a 0x1dc44fd40878106) (w 0x9fa051c083000e 0x69420881811f06 0x21f40f481e7034e 0x6fc28184df0bf2))))) (q (q (q (q (w 0x22dc40b83691caa 0xc6414d88591002 0x28544a986210c7a 0x22c083839d13ae) (w 0x1bec01c80a3010e 0x233c12180350b32 0x22400f808300ee 0x29448a40a7801a)) (q (w 0x32ac2a583f31b12 0xa341c2838f06aa 0x1604221801b00ea 0x23c447d8817159a) (w 0x2f3c00a83190536 0x275c0458107073a 0x254c3178065143a 0x1dc4678243006a))) (q (q (w 0x56044801f0106 0x23c04e85550051 0x28c47d1828712ce 0x2440538335002a) (w 0x5d401c80830116 0x285200ac0a3010e 0x1dc4504801b927e 0x28c00a80390106)) (q (w 0x19c21d4029810e 0x20c045801f008e 0x40043c687c6806b 0x153c5df809d09ca) (w 0x28d2033c08900ee 0x19c4f58aa503ce 0x28c440b8a57037e 0x1b5c64988991122)))) (q (q (q (w 0xac01a89530c5e 0x1945048a1d0ab6 0x41c044839d00ee 0xa401c80830116) (w 0x8b404380a3002a 0x22404989ba802b 0x560418771002a 0x2149008d670081)) (q (w 0x1a47d3808d0b8e 0x2c2cc801f00a6 0x1c00689fa8017 0xae00389fa8053) (w 0xfa408386231965 0x154000806312a6 0xa40298069128a 0x389a01ac409142a))) (q (q (w 0x29b400486110e6e 0x245438f8547012e 0x5416c82e70e96 0x38cc33883f30e16) (w 0x16c2004c031016e 0x1c844018abf1b2e 0x2dec740885b10be 0xc61f98d730ce2)) (q (w 0xc40048e4912a5 0x1bec00a83f30ce2 0x28744eb80290b32 0xd449a8a1500ca) (w 0x56c8f08de08013 0x240c2c98fb31012 0x1e0c0d083891396 0x27ac358840f0ce2))))))) (q (q (q (q (q (q (w 0x10a01cc3f313ae 0xb8401c8a690006 0xc424891e7081e 0x1cc4eb83f30d62) (w 0x1bec00a800913d6 0x28540328a1d0b32 0xa45178035126a 0x28bc04a8a308007)) (q (w 0x33c2001c0030013 0x16943db839d0ef2 0x15543a6871f07e6 0x1c2c16c82e7122a) (w 0x201c42f87ff1502 0x24d402491f71bc2 0x13c01484090016 0x3552018c0150f62))) (q (q (w 0xf74678801d2186 0x102c877839d043e 0x7c00383f30062 0x28744f586f10e16) (w 0x217c40287d500ca 0x1248fb8de1100e 0xa4204800b126a 0x28bc00a87b1009e)) (q (w 0x104a001c0090006 0x49646cb8de30bc2 0x1bc79589528013 0x2514000806307d2) (w 0xa4204805300d2 0xbd4001400b8006 0x11d200eca150052 0x254c018c4ef00da)))) (q (q (q (w 0xd62a786110c5e 0xecc4a984e90061 0xa4001803516b6 0x365a018c4170a9e) (w 0xd64198d891b36 0xe8c5e3800f159d 0x275c2cc86fb006a 0x24d40328a1d0ef6)) (q (w 0x5417082db0016 0xa400186190c56 0x3be402c8fc8801f 0x357c2a287d5023a) (w 0x365c2228801100a 0x207400a8073006a 0x2d6c1d18e071066 0x245401889eb001e))) (q (q (w 0x1bec16d82e105ce 0x28744eb80290b32 0x2c49a800300ca 0x4592007c01d002a) (w 0x36d488c40359b2e 0x296c4018035209e 0x216442d87230e42 0x1bec00784130f9e)) (q (w 0x1dec4eb80290b32 0x24d40328a1d0006 0x3e1f980150016 0x1bc44f583f30061) (w 0x540328a1d001e 0x446c5204031803a 0x2b4540880309ae 0x55442b885b0e42))))) (q (q (q (q (w 0x1bec62484130f9e 0x1dec4eb80290b32 0x27ac00589350006 0x19450e800f0de2) (w 0xc448a82e7003a 0x1ea005c3f3002a 0x2162007c0e50a82 0x245417384110c7a)) (q (w 0xecc8d582a9001e 0x14402589530066 0x41c03780272092 0x20490080570876) (w 0x2514000808d00b6 0x5400f805300d2 0x2c51880290812 0x4392007c003142a))) (q (q (w 0x296c45f8d9f1bfa 0x7640088091572 0x381c41988691b2e 0xb9c17082db0c42) (w 0xc63108b591b6e 0xa42cc86fb002a 0x20d201ac9d70006 0x1a6c2818dfd1b2e)) (q (w 0x296c4018abf1b3e 0x216442d885f1572 0x3c49a80350826 0x275c2cc86fb002a) (w 0xa40018a150c42 0x166437d8030801f 0x540018a1513ae 0x3c1f48001126a)))) (q (q (q (w 0x396489c40318052 0x202445f8d9f0dea 0x302a004ce8d0012 0x217c4018abf18b6) (w 0xfac310800910b6 0x484c447801c8013 0x188420a83b103c2 0x140c4cc401d9b6e)) (q (w 0x2afc6cf869b0dea 0x216442f8ab914b6 0x36dc1f78009003a 0x449a80310c42) (w 0x5450a800f07d2 0xa400185990df6 0x2084107400193ae 0x26c0f2854f1cd6))) (q (q (w 0x1c7c02640099f46 0x26343a691f712a6 0xb6417389150aaa 0x1a1c00185990df6) (w 0x24d40148fa30e1e 0x2c51880010136 0x19450e89eb0de2 0x2648fb4003802a)) (q (w 0x74a007c01f020e 0x3c49a80150006 0x28c4000809b1f46 0xd6a00ec0290016) (w 0x320c11982391956 0xfa43ea89850f8e 0x378400e86f1100a 0x3c00489eb0006)))))) (q (q (q (q (q (w 0x26c3438fa3126a 0x102400a801f0002 0x28c40328a1d0052 0x3a9a000c00d0016) (w 0xe0008007111a 0x240455f87450695 0x4433580071a9e 0x16a004c0010d9a)) (q (w 0x24d43af8a31020e 0x1c001800913f6 0x400886cd0cd6 0xe740aa8eda8013) (w 0x39b4083801700c6 0x183407a855b0c42 0x1b34335800900d6 0x44204801f000e))) (q (q (w 0x1bc00b40098002 0x92c8a88953073a 0xac49a8069003e 0x172005c0010022) (w 0x9c019829f188a 0x25140058a3100fe 0xc49a805300d2 0x260068009000e)) (q (w 0x27ec5db80011411 0xe00480070006 0x311469f90011aa1 0x1b439a82748017) (w 0x546a890011326 0x2c2a7802109d2 0x27ac7e98fe68017 0x392c2d6401182ba)))) (q (q (q (w 0x44005800f00ea 0x28743568a150142 0x28240ae855b1462 0x194003800313f6) (w 0x240ba80010812 0x26ea000c00d002a 0xe49a800100f2 0xbc51785231c81)) (q (w 0x32ac01d8047073a 0x18400c803f02e2 0x1c4dd8a09142a 0x3052004c001003e) (w 0x2e8c01287591192 0x37845f386f10232 0x744670890d13d6 0x19450e80150006))) (q (q (w 0x53c517862f0032 0x47dc4a980011376 0x11c1ce8d110586 0x32ac11c803b04a2) (w 0xfc1a9815502e2 0x26ec50480610032 0x7c37d802b0012 0x5d4000801500ca)) (q (w 0x6c00940098006 0x1664001800713f6 0x47cc050400b8012 0x26ec00c89fb02ba) (w 0x1c00485990016 0x3552004c0030002 0x11420080ab0e1a 0xd4c00a806504a2))))) (q (q (w 0xf401b802d00c2 0x1403e81710876 0x28c400c801f0046 0x240008a091376) (w 0xec038809e800b 0x1f400c805f02ba 0x28c407a855b1376 0x1c00489fb000a)) (w 0x3400181750002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h81 h91 h114 h116 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,Z4124,Z817,Z817⟩,Z1588,(R u101 Z2310 101)⟩,⟨⟨Z177,Z3668,Z177,Z177⟩,(R u21 Z1057 21),Z1811,Z2409⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1224 120),(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4024,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1440,(R (R Z2143 u44 44) u58 58),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1643,Z2341⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,(R u85 Z1106 85),(R Z1844 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z476,Z3925,Z476,Z476⟩,Z1288,(R u101 Z1998 101),Z2823⟩,⟨⟨Z617,Z4045,Z617,Z617⟩,Z1503,(R (R Z2194 u44 44) u59 59),Z3193⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u27 27),(R u101 (R u65 Z1704 65) 101),Z2362⟩,⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,(R u37 Z1873 37),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,(R Z1339 u122 122),(R u120 Z2047 120),Z2858⟩,⟨⟨(R Z697 u16 16),Z4079,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1530,Z2253,Z3257⟩⟩,⟨⟨⟨Z150,Z3619,Z150,Z150⟩,(R Z1014 u28 28),Z1765,Z2383⟩,⟨⟨Z400,Z3833,Z400,Z400⟩,Z1193,(R u37 Z1910 37),(R Z2620 u59 59)⟩,⟨⟨(R u15 Z525 15),Z3993,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u91 Z1423 91),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z722,Z4103,Z722,Z722⟩,Z1549,Z2269,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z821,(R Z4130 u60 60),Z821,Z821⟩,Z1606,(R u101 Z2317 101)⟩,⟨⟨Z181,Z3689,Z181,Z181⟩,(R u85 Z1064 85),Z1818,Z2416⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,(R u120 Z1228 120),(R u37 Z1969 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z596,(R Z4031 u60 60),Z596,Z596⟩,(R u21 Z1455 21),Z2156,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,Z4159,Z921,Z921⟩,(R Z1655 u128 128),Z2345⟩,⟨⟨(R Z270 u5 5),Z3739,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),Z1849,Z2468⟩,⟨⟨Z481,Z3929,Z481,Z481⟩,(R (R Z1310 u28 28) u58 58),Z2016,(R Z2829 u56 56)⟩,⟨⟨(R u15 Z622 15),Z4065,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1511,Z2201,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z971 91),(R Z1735 u50 50),Z2368⟩,⟨⟨(R u15 Z308 15),Z3791,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1159 85),(R u101 Z1890 101),(R u114 Z2586 114)⟩,⟨⟨Z505,Z3950,Z505,Z505⟩,(R u91 Z1373 91),(R u120 Z2051 120),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z702,Z4083,Z702,Z702⟩,Z1537,Z2257,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z156,Z3639,Z156,Z156⟩,Z1020,Z1774,Z2388⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,(R Z1205 u56 56),(R u37 Z1915 37),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u91 Z546 91),Z4003,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1427 91),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R u15 Z740 15),Z4108,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1553,Z2273,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3452,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z825 u79 79),Z4135,(R Z825 u79 79),(R Z825 u79 79)⟩,(R (R Z1630 u16 16) u64 64),Z2329⟩,⟨⟨Z185,Z3707,Z185,Z185⟩,(R u21 Z1077 21),Z1825,(R Z2432 u79 79)⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R u57 Z1245 57),Z1983,(R u120 Z2793 120)⟩,⟨⟨Z608,Z4036,Z608,Z608⟩,(R u85 Z1481 85),(R Z2166 u122 122),Z3155⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z927 114),(R Z4166 u60 60),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1659,Z2349⟩,⟨⟨Z286,Z3749,Z286,Z286⟩,Z1129,Z1859,Z2479⟩,⟨⟨Z491,Z3934,Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),Z2026,(R u120 Z2839 120)⟩,⟨⟨Z654,Z4069,Z654,Z654⟩,Z1515,(R Z2217 u123 123),Z3211⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),(R u114 Z1752 114),Z2372⟩,⟨⟨Z332,Z3813,Z332,Z332⟩,(R u85 Z1169 85),(R u101 Z1895 101),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z510,Z3955,Z510,Z510⟩,(R u91 Z1384 91),Z2055,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z710,Z4089,Z710,Z710⟩,Z1541,Z2261,Z3319⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,(R Z1037 u116 116),Z1796,(R u15 Z2392 15)⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,(R u101 Z1935 101),Z2657⟩,⟨⟨(R u91 Z558 91),Z4013,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1431,Z2112,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u15 Z744 15),Z4114,(R u15 Z744 15),(R u15 Z744 15)⟩,Z1562,(R u37 Z2278 37),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4140,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1634,Z2335⟩,⟨⟨Z189,Z3715,Z189,Z189⟩,(R u21 Z1083 21),(R Z1840 u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,(R u121 Z1271 121),(R u101 Z1988 101),(R u114 Z2797 114)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,(R u85 Z1493 85),Z2170,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u37 (R u1 Z1678 1) 37),Z2356⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,(R u21 Z1133 21),(R Z1867 u116 116),(R Z2485 u128 128)⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,Z1331,Z2042,Z2849⟩,⟨⟨Z671,Z4074,Z671,Z671⟩,Z1519,(R Z2222 u123 123),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),Z1756,Z2377⟩,⟨⟨Z372,Z3823,Z372,Z372⟩,Z1182,(R u37 Z1906 37),(R Z2615 u59 59)⟩,⟨⟨Z516,Z3981,Z516,Z516⟩,(R (R u91 Z1392 91) u123 123),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z714,(R Z4098 u60 60),Z714,Z714⟩,Z1545,Z2265,Z3325⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,(R u21 Z1044 21),Z1800,Z2399⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4020,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1436,(R Z2139 u44 44),Z3105⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4119,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,(R u91 Z1580 91),(R u37 Z2291 37),Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z818,Z4126,Z818,Z818⟩,(R u91 Z1592 91),(R u101 Z2311 101)⟩,⟨⟨Z178,Z3670,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),Z1813,Z2411⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4025,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1446,Z2144,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z4156 u60 60),Z897,Z897⟩,Z1646,Z2342⟩,⟨⟨Z259,Z3722,Z259,Z259⟩,(R u85 Z1107 85),Z1845,Z2462⟩,⟨⟨Z477,Z3926,Z477,Z477⟩,Z1296,(R u101 Z1999 101),Z2824⟩,⟨⟨Z618,(R Z4047 u60 60),Z618,Z618⟩,Z1504,(R (R Z2195 u44 44) u59 59),Z3194⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z967 91),Z1712,Z2365⟩,⟨⟨(R Z297 u69 69),Z3786,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),(R u37 Z1879 37),(R u114 Z2573 114)⟩,⟨⟨Z502,Z3947,Z502,Z502⟩,(R Z1340 u122 122),Z2048,(R u120 Z2888 120)⟩,⟨⟨Z698,Z4080,Z698,Z698⟩,Z1532,Z2254,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z151,Z3620,Z151,Z151⟩,(R Z1015 u28 28),Z1770,Z2385⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,Z1194,(R u37 Z1911 37),Z2636⟩,⟨⟨(R u15 Z530 15),Z3995,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u91 Z1424 91),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z723,Z4104,Z723,Z723⟩,Z1550,Z2270,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,Z4131,Z822,Z822⟩,(R (R Z1627 u16 16) u28 28),(R u101 Z2320 101)⟩,⟨⟨Z182,Z3690,Z182,Z182⟩,(R u85 Z1066 85),Z1819,Z2420⟩,⟨⟨Z462,Z3901,Z462,Z462⟩,Z1229,(R u37 Z1970 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z602,Z4032,Z602,Z602⟩,(R u21 Z1461 21),Z2158,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3514,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z922 114),Z4160,(R u114 Z922 114),(R u114 Z922 114)⟩,(R Z1656 u128 128),Z2346⟩,⟨⟨(R Z272 u5 5),Z3742,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),Z1851,Z2470⟩,⟨⟨Z486,Z3930,Z486,Z486⟩,(R (R Z1311 u28 28) u58 58),Z2020,(R Z2830 u56 56)⟩,⟨⟨(R Z643 u5 5),Z4066,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1512,Z2203,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z979 91),(R Z1737 u50 50),Z2369⟩,⟨⟨(R u15 Z309 15),Z3792,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1166 85),(R u101 Z1891 101),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,(R u91 Z1375 91),Z2052,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1538,Z2258,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z157,Z3641,Z157,Z157⟩,Z1027,Z1775,(R u15 Z2389 15)⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,(R Z1206 u56 56),(R u101 Z1932 101),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z547,Z4005,Z547,Z547⟩,(R u91 Z1428 91),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z741 15),(R Z4111 u60 60),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u15 Z1556 15),Z2274,Z3372⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R Z826 u79 79),Z4136,(R Z826 u79 79),(R Z826 u79 79)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2330⟩,⟨⟨Z186,Z3708,Z186,Z186⟩,(R u21 Z1078 21),Z1830,(R Z2434 u79 79)⟩,⟨⟨Z469,Z3909,Z469,Z469⟩,(R Z1256 u27 27),(R u101 Z1985 101),(R u120 Z2794 120)⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R u85 Z1482 85),(R Z2167 u122 122),Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 Z928 114),Z4167,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u37 (R u1 Z1666 1) 37),Z2351⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,(R u21 Z1130 21),Z1862,(R Z2482 u128 128)⟩,⟨⟨Z492,Z3935,Z492,Z492⟩,Z1319,Z2029,(R u120 Z2840 120)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4070,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1516,(R Z2219 u123 123),Z3231⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,Z1753,Z2373⟩,⟨⟨Z336,Z3816,Z336,Z336⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z511,(R Z3958 u60 60),Z511,Z511⟩,(R (R u91 Z1389 91) u123 123),(R u120 Z2056 120),(R u57 Z2923 57)⟩,⟨⟨Z711,Z4090,Z711,Z711⟩,Z1542,Z2262,Z3321⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,(R Z1039 u116 116),Z1797,Z2394⟩,⟨⟨(R u1 Z421 1),Z3878,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1217 120),(R u101 Z1936 101),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R Z560 u79 79),Z4015,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1432,Z2117,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4115,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R u15 Z1563 15),(R u37 Z2281 37),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4148,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1635,Z2336⟩,⟨⟨Z190,Z3716,Z190,Z190⟩,(R u21 Z1085 21),Z1841,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z1995 101),(R u114 Z2798 114)⟩,⟨⟨Z614,Z4041,Z614,Z614⟩,Z1496,Z2188,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z87,Z3539,Z87,Z87⟩,Z942,(R u101 (R u65 Z1692 65) 101),Z2358⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,(R u21 Z1143 21),(R Z1868 u116 116),(R Z2486 u128 128)⟩,⟨⟨Z498,Z3941,Z498,Z498⟩,(R Z1336 u122 122),(R u120 Z2043 120),Z2850⟩,⟨⟨Z678,(R Z4076 u60 60),Z678,Z678⟩,Z1525,Z2250,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,(R Z1011 u28 28),(R u114 Z1757 114),Z2379⟩,⟨⟨(R Z375 u16 16),Z3824,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1187,(R u37 Z1907 37),(R Z2616 u59 59)⟩,⟨⟨(R u15 Z517 15),Z3983,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u91 Z1393 91) u123 123),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z718,Z4099,Z718,Z718⟩,Z1546,Z2266,Z3327⟩⟩,⟨⟨⟨Z174,Z3663,Z174,Z174⟩,(R u21 Z1045 21),Z1801,(R u15 Z2400 15)⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1221 120),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4021,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1437,(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z814,(R Z4121 u60 60),Z814,Z814⟩,Z1583,Z2299,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z4127,Z819,Z819⟩,(R u91 Z1597 91),(R u101 Z2313 101)⟩,⟨⟨Z179,Z3680,Z179,Z179⟩,(R u85 Z1060 85),Z1814,Z2413⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R u120 Z1226 120),(R u37 Z1961 37),Z2753⟩,⟨⟨Z592,Z4027,Z592,Z592⟩,Z1447,Z2145,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z908 u50 50),(R Z4157 u60 60),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1653,Z2343⟩,⟨⟨Z261,Z3724,Z261,Z261⟩,(R u85 Z1108 85),Z1846,Z2465⟩,⟨⟨Z478,Z3927,Z478,Z478⟩,Z1305,(R u101 Z2000 101),Z2825⟩,⟨⟨(R u15 Z619 15),Z4048,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1506,Z2198,Z3204⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,Z1723,Z2366⟩,⟨⟨(R Z298 u69 69),Z3787,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u37 (R Z1888 u5 5) 37),(R u114 Z2574 114)⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R u91 Z1369 91),(R u120 Z2049 120),(R u120 Z2901 120)⟩,⟨⟨Z700,Z4081,Z700,Z700⟩,Z1533,Z2255,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z152,Z3632,Z152,Z152⟩,Z1017,Z1771,(R u15 Z2386 15)⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,Z1196,(R u37 Z1912 37),Z2639⟩,⟨⟨(R u91 Z541 91),Z3997,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1425 91),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R u15 Z736 15),Z4105,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1551,Z2271,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z823,Z4132,Z823,Z823⟩,(R (R Z1628 u28 28) u64 64),(R u101 Z2322 101)⟩,⟨⟨Z183,Z3694,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1822,Z2425⟩,⟨⟨Z463,Z3906,Z463,Z463⟩,Z1235,(R u37 Z1972 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z606,Z4033,Z606,Z606⟩,Z1470,Z2161,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z924 114),Z4161,(R u114 Z924 114),(R u114 Z924 114)⟩,(R Z1657 u128 128),Z2347⟩,⟨⟨Z284,Z3746,Z284,Z284⟩,(R u85 Z1112 85),Z1853,Z2472⟩,⟨⟨Z488,Z3931,Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),Z2022,(R u120 Z2837 120)⟩,⟨⟨Z650,Z4067,Z650,Z650⟩,Z1513,Z2205,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z980 91),Z1749,Z2370⟩,⟨⟨(R u15 Z320 15),Z3800,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u85 Z1167 85),(R u101 Z1892 101),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,(R u91 Z1378 91),(R u120 Z2053 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z708,Z4085,Z708,Z708⟩,Z1539,Z2259,Z3317⟩⟩,⟨⟨⟨Z158,Z3652,Z158,Z158⟩,Z1029,Z1782,Z2390⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R u101 Z1933 101),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u91 Z548 91),Z4006,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1429 91),(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u15 Z742 15),Z4112,(R u15 Z742 15),(R u15 Z742 15)⟩,Z1557,Z2275,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z827 u79 79),(R Z4138 u60 60),(R Z827 u79 79),(R Z827 u79 79)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2332⟩,⟨⟨Z187,Z3710,Z187,Z187⟩,(R u21 Z1079 21),Z1831,Z2435⟩,⟨⟨Z470,(R Z3915 u60 60),Z470,Z470⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z1986 101),(R u120 Z2795 120)⟩,⟨⟨Z611,Z4038,Z611,Z611⟩,(R u85 Z1488 85),(R Z2168 u122 122),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z929 114),(R u37 (R u1 Z1672 1) 37),Z2353⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,(R u21 Z1131 21),(R Z1865 u116 116),Z2483⟩,⟨⟨Z495,(R Z3937 u60 60),Z495,Z495⟩,Z1325,(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4072,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1517,(R Z2220 u123 123),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u114 Z1754 114),Z2374⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3820,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),Z2594⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,(R (R u91 Z1390 91) u123 123),(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨⟨Z712,Z4093,Z712,Z712⟩,Z1543,Z2263,Z3322⟩⟩,⟨⟨⟨Z164,Z3658,Z164,Z164⟩,(R Z1040 u116 116),Z1798,(R u15 Z2395 15)⟩,⟨⟨Z429,Z3879,Z429,Z429⟩,(R u120 Z1218 120),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z565,Z4017,Z565,Z565⟩,Z1433,Z2135,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R (R u15 Z747 15) u16 16),Z4117,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R u15 Z1569 15),(R u37 Z2285 37),Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4151 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1637,Z2339⟩,⟨⟨Z191,Z3718,Z191,Z191⟩,(R u85 Z1103 85),(R Z1842 u44 44),(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z1996 101),Z2799⟩,⟨⟨Z615,Z4043,Z615,Z615⟩,Z1500,(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,Z943,(R u101 (R u65 Z1698 65) 101),Z2359⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,(R u21 Z1144 21),(R Z1869 u116 116),(R Z2487 u128 128)⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,(R Z1337 u122 122),(R u120 Z2045 120),Z2851⟩,⟨⟨Z688,Z4077,Z688,Z688⟩,Z1527,Z2251,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z146,Z3617,Z146,Z146⟩,Z1012,(R u114 Z1758 114),Z2380⟩,⟨⟨(R Z378 u16 16),Z3825,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1188,(R u37 Z1908 37),(R Z2618 u59 59)⟩,⟨⟨(R u15 Z519 15),Z3987,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u91 Z1421 91),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z719,Z4100,Z719,Z719⟩,Z1547,Z2267,Z3328⟩⟩,⟨⟨⟨Z175,Z3665,Z175,Z175⟩,(R u21 Z1046 21),Z1808,(R u15 Z2401 15)⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z1957,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4022,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1438,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z815,Z4122,Z815,Z815⟩,(R u91 Z1584 91),(R u101 Z2304 101),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,Z4128,Z820,Z820⟩,(R Z1603 u79 79),(R u101 Z2316 101)⟩,⟨⟨Z180,Z3684,Z180,Z180⟩,(R u85 Z1062 85),Z1817,Z2414⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,(R u120 Z1227 120),(R u37 Z1962 37),Z2773⟩,⟨⟨Z595,Z4028,Z595,Z595⟩,(R u21 Z1449 21),Z2154,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,Z4158,Z920,Z920⟩,(R Z1654 u128 128),Z2344⟩,⟨⟨Z262,Z3735,Z262,Z262⟩,(R u85 Z1109 85),Z1848,Z2466⟩,⟨⟨Z479,Z3928,Z479,Z479⟩,(R Z1309 u28 28),Z2011,Z2826⟩,⟨⟨(R u15 Z621 15),Z4049,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1507,Z2200,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z970 91),Z1727,Z2367⟩,⟨⟨(R u15 Z305 15),Z3789,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1158 85),(R u101 Z1889 101),(R u114 Z2577 114)⟩,⟨⟨Z504,Z3949,Z504,Z504⟩,(R u91 Z1372 91),Z2050,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z701,Z4082,Z701,Z701⟩,Z1536,Z2256,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z155,Z3635,Z155,Z155⟩,Z1018,Z1773,Z2387⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,Z1199,(R u37 Z1913 37),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z542,Z3999,Z542,Z542⟩,(R u91 Z1426 91),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R u15 Z737 15),Z4107,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1552,Z2272,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3449,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z824 u79 79),Z4134,(R Z824 u79 79),(R Z824 u79 79)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2325⟩,⟨⟨Z184,Z3696,Z184,Z184⟩,Z1076,Z1824,(R Z2430 u79 79)⟩,⟨⟨Z465,Z3907,Z465,Z465⟩,(R u57 Z1242 57),(R u37 Z1974 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z607,Z4035,Z607,Z607⟩,(R u85 Z1475 85),(R Z2164 u122 122),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z925 114),(R Z4165 u60 60),(R u114 Z925 114),(R u114 Z925 114)⟩,(R Z1658 u128 128),Z2348⟩,⟨⟨Z285,Z3747,Z285,Z285⟩,Z1128,Z1855,Z2474⟩,⟨⟨Z489,Z3933,Z489,Z489⟩,(R Z1313 u58 58),Z2024,(R u120 Z2838 120)⟩,⟨⟨Z651,Z4068,Z651,Z651⟩,Z1514,Z2214,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z982 91),(R u114 Z1750 114),Z2371⟩,⟨⟨(R Z323 u5 5),Z3810,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1168 85),(R u101 Z1894 101),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z508,Z3954,Z508,Z508⟩,(R u91 Z1379 91),(R u120 Z2054 120),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1540,Z2260,Z3318⟩⟩,⟨⟨⟨Z159,Z3653,Z159,Z159⟩,Z1036,Z1785,(R u15 Z2391 15)⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1215 120),(R u101 Z1934 101),(R Z2646 u123 123)⟩,⟨⟨(R u91 Z554 91),(R Z4011 u60 60),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1430 91),(R u121 Z2109 121),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u15 Z743 15),Z4113,(R u15 Z743 15),(R u15 Z743 15)⟩,(R u15 Z1561 15),Z2276,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4139,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1633,Z2333⟩,⟨⟨Z188,Z3713,Z188,Z188⟩,(R u21 Z1080 21),(R Z1839 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z471,Z3917,Z471,Z471⟩,(R u121 Z1268 121),(R u101 Z1987 101),(R u114 Z2796 114)⟩,⟨⟨Z612,Z4039,Z612,Z612⟩,(R u85 Z1490 85),(R Z2169 u122 122),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z930 u81 81),(R u37 (R u1 Z1677 1) 37),Z2354⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,(R u21 Z1132 21),Z1866,(R Z2484 u128 128)⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,Z1328,(R Z2035 u56 56),(R u120 Z2842 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4073,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1518,(R Z2221 u123 123),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1005,(R u114 Z1755 114),Z2375⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,Z1180,Z1905,Z2601⟩,⟨⟨(R u15 Z513 15),Z3960,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u91 Z1391 91) u123 123),Z2059,(R u57 Z2925 57)⟩,⟨⟨Z713,(R Z4097 u60 60),Z713,Z713⟩,Z1544,Z2264,Z3323⟩⟩,⟨⟨⟨Z172,Z3660,Z172,Z172⟩,(R Z1041 u116 116),Z1799,(R u15 Z2398 15)⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,Z1434,(R (R Z2138 u44 44) u58 58),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R u15 Z748 15) u16 16),Z4118,(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,(R u15 Z1573 15),(R u37 Z2287 37),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z4152,Z883,Z883⟩,Z1640,Z2340⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,(R u85 Z1104 85),(R Z1843 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z475,Z3923,Z475,Z475⟩,(R u121 Z1280 121),(R u101 Z1997 101),Z2806⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,Z1501,(R (R Z2193 u44 44) u59 59),Z3192⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R u1 Z89 1),(R u1 Z89 1)⟩,Z946,(R u101 (R u65 Z1703 65) 101),Z2361⟩,⟨⟨(R Z294 u69 69),Z3764,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1145 21),(R Z1870 u116 116),Z2488⟩,⟨⟨Z500,Z3944,Z500,Z500⟩,(R Z1338 u122 122),Z2046,Z2852⟩,⟨⟨(R Z694 u16 16),Z4078,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1529,Z2252,Z3251⟩⟩,⟨⟨⟨Z149,Z3618,Z149,Z149⟩,(R Z1013 u28 28),Z1760,Z2382⟩,⟨⟨Z396,Z3830,Z396,Z396⟩,Z1190,(R u37 Z1909 37),(R Z2619 u59 59)⟩,⟨⟨Z521,Z3989,Z521,Z521⟩,(R u91 Z1422 91),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z720,Z4102,Z720,Z720⟩,Z1548,Z2268,Z3331⟩⟩,⟨⟨⟨Z176,Z3666,Z176,Z176⟩,(R u21 Z1052 21),Z1809,(R u15 Z2402 15)⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1223 120),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4023,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1439,(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z816,Z4123,Z816,Z816⟩,(R u91 Z1586 91),(R u101 Z2307 101),Z3432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

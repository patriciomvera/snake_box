import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362673238) (lf 57349) (lf 57349)) (lf 16040468655) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 110512261177481) (lf 123158724870216) (lf 110512261177481) (lf 110512261177481)) (lf 4094009373) (lf 51133398294557) (lf 141304224686305)) (node (lf 2080563219) (lf 56630151028807) (lf 57731139264581) (lf 3342661)) (node (lf 100617059377319) (lf 1679437) (lf 68727060930661) (lf 139647641436176))) (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 97318524493969) (lf 51132995624981) (lf 2039989)) (node (node (lf 26939175837705) (lf 136353669906516) (lf 26939175837705) (lf 26939175837705)) (lf 8523341855) (lf 105181121531399715324264476) (lf 3178761)) (node (lf 163848) (lf 127007083520135) (lf 468430992672604198) (lf 3195229)) (node (lf 11879653513) (lf 6376005711) (lf 139104127590605) (lf 138548935098396))) (node (node (node (lf 1006706695) (lf 15436529766) (lf 1006706695) (lf 1006706695)) (lf 29140413874196) (lf 122610110881943) (lf 2072701)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 565315) (lf 69825364418591) (lf 3293467)) (node (lf 846763051944411276) (lf 468418346611163144) (lf 62129454243913) (lf 3195245)) (node (lf 1925307) (lf 16040714383) (lf 69826438094895) (lf 16643981342))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 4094124083) (lf 136904298930377) (lf 69826371108926)) (node (node (lf 5704491029) (lf 139653412798566) (lf 5704491029) (lf 5704491029)) (lf 97926681115943859833552900) (lf 53332690051153) (lf 3326251)) (node (lf 1351843) (lf 876621) (lf 132506789388457) (lf 11275468816)) (node (lf 12684992677) (lf 62128917192721) (lf 62129856946257) (lf 15033720928)))) (node (node (node (node (lf 548883) (lf 1376363) (lf 548883) (lf 548883)) (lf 12819226767) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (node (lf 112709673787525) (lf 15772221512) (lf 112709673787525) (lf 112709673787525)) (lf 68723570810909) (lf 53332555767837) (lf 1157564758855909600)) (node (lf 5838659591) (lf 56629748359175) (lf 57731139018789) (lf 3342663)) (node (lf 127004935774343) (lf 6241755205) (lf 68727060930605) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 132503030800529) (lf 46734747664404) (lf 1876181)) (node (node (lf 360314359609655304) (lf 125358687682646) (lf 360314359609655304) (lf 360314359609655304)) (lf 140200551866551) (lf 53332690034719) (lf 3326217)) (node (lf 10404369013426366930962) (lf 8486430125394151096454) (lf 131407143297191) (lf 3342685)) (node (lf 385069) (lf 5302181903) (lf 9298240007368016167084) (lf 1490974))) (node (node (node (lf 1543626759) (lf 16644489336) (lf 1543626759) (lf 1543626759)) (lf 12282290327) (lf 122060287959190) (lf 68727664902236)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 1614019) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 279240221072211982) (lf 114912455614601) (lf 66527500738633) (lf 3342701)) (node (lf 4094042157) (lf 44535523123217) (lf 140203907735783) (lf 1376419))) (node (node (node (lf 40133315338247) (lf 1925187) (lf 40133315338247) (lf 40133315338247)) (lf 12819341499) (lf 1794139) (lf 140754603065566)) (node (node (lf 46731190509573) (lf 16644923512) (lf 46731190509573) (lf 46731190509573)) (lf 125908377215173) (lf 6510313552) (lf 3326257)) (node (lf 55528894275589) (lf 745539) (lf 136904835670185) (lf 13087408144)) (node (lf 8707709976289488437388) (lf 123709085573321) (lf 62129722499121) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 16912810108) (lf 1335429) (lf 1335429)) (lf 3288719377) (lf 5839167571) (lf 1007667)) (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 139100905971869) (lf 68725718556749) (lf 3195139)) (node (lf 118209782145159) (lf 98530627489893313900199942) (lf 468429893160960036) (lf 3260747)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 110016824881924623630434348) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 11289668610479358230546) (lf 118761551593620) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358193) (lf 69825498701903) (lf 3244303)) (node (lf 120409073885339) (lf 57729259987013) (lf 127558852591782) (lf 3342687)) (node (lf 876603) (lf 14027448519) (lf 69826572574823) (lf 14227767326))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (lf 16711606453) (lf 119311441764553) (lf 141304224653501)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 55530505183301) (lf 123710025162959) (lf 3227943)) (node (lf 423372451913842702) (lf 7969930299079227113608) (lf 136904835916005) (lf 3309935)) (node (lf 3020201997) (lf 53331750395977) (lf 140203907735727) (lf 1491107))) (node (node (node (lf 4899086345) (lf 16643981379) (lf 4899086345) (lf 4899086345)) (lf 4094124085) (lf 6241869851) (lf 140203706269886)) (node (node (lf 117108525670547) (lf 17047576702) (lf 117108525670547) (lf 117108525670547)) (lf 117111747289221) (lf 1013431976446263456) (lf 3178813)) (node (lf 125905692598437) (lf 1679555) (lf 1925227) (lf 123154966773776)) (node (lf 3288719375) (lf 123709085573265) (lf 508967238012370992) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 7583703085) (lf 5839151123) (lf 67076786634802)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 1543675913) (lf 127007486189767) (lf 1892455) (lf 3211601)) (node (lf 11342766217) (lf 15906480269) (lf 132507057823917) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 14228570196) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 51682885648454) (lf 8389615675)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 4161241136) (lf 52232909938719) (lf 3277079)) (node (lf 270231922305826828) (lf 44535120437257) (lf 62129454243941) (lf 3342691)) (node (lf 1532077) (lf 14966972615) (lf 69826572574767) (lf 15435874334))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 16644489396) (lf 136903762043081) (lf 69826438225983)) (node (node (lf 46731190509587) (lf 15772467302) (lf 46731190509587) (lf 46731190509587)) (lf 55531042086981) (lf 140202699579599) (lf 3195179)) (node (lf 303139) (lf 8560262142083443753096) (lf 132506789404873) (lf 3219847)) (node (lf 11879686309) (lf 62127843418129) (lf 8855513644349823500462) (lf 13423108168))) (node (node (node (lf 110512261111943) (lf 17046683715) (lf 110512261111943) (lf 110512261111943)) (lf 68723570860061) (lf 53332555817045) (lf 141304358969569)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 8412670170696942895236) (lf 1153045214162190496) (lf 3178821)) (node (lf 6641602578041397330052) (lf 1794255) (lf 1007723) (lf 15771762704)) (node (lf 7449600047) (lf 114912724066449) (lf 141303419363537) (lf 1376323))))) (node (node (node (node (node (lf 155653) (lf 15033761888) (lf 155653) (lf 155653)) (lf 12819226791) (lf 123709085524113) (lf 9445818464107210014896)) (node (node (lf 9887797121270329483268) (lf 125357748158536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8389107757) (lf 68725718605853) (lf 141303956250849)) (node (lf 5838659603) (lf 43435608825863) (lf 59930162520101) (lf 3211591)) (node (lf 127005338443943) (lf 5436448837) (lf 62129722662989) (lf 10469228572))) (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 132503030849705) (lf 51132995510293) (lf 2072805)) (node (node (lf 44533509398537) (lf 138552693194836) (lf 44533509398537) (lf 44533509398537)) (lf 69823216705567) (lf 1826911) (lf 3211529)) (node (lf 1269787) (lf 127008023109831) (lf 495453140528185382) (lf 3244381)) (node (lf 15637815465) (lf 7449747535) (lf 139104127590573) (lf 1335326))) (node (node (node (lf 1543577607) (lf 1491051) (lf 1543577607) (lf 1543577607)) (lf 32988905898004) (lf 122609976533143) (lf 68727732019293)) (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 581699) (lf 69825364353055) (lf 3326235)) (node (lf 846764701413179532) (lf 468418346611146760) (lf 66527500755017) (lf 3244397)) (node (lf 1053944579064430754) (lf 1712209) (lf 110620845065368920025317422) (lf 16912449566))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094124059) (lf 1117015867454570708) (lf 141304358887647)) (node (node (lf 3556941829) (lf 16107044971) (lf 3556941829) (lf 3556941829)) (lf 117111747322053) (lf 53332622934096) (lf 3178801)) (node (lf 1368227) (lf 647235) (lf 128108474212521) (lf 98965710602256)) (node (lf 11611185293) (lf 101553310987325458780586000) (lf 62129856946225) (lf 15302156388)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 8265082710607389065360) (lf 9445818463007429755056)) (node (node (lf 95118293082253) (lf 131954818023496) (lf 95118293082253) (lf 95118293082253)) (lf 68723570745373) (lf 68725987057741) (lf 1157563659344281824)) (node (lf 47830836371463) (lf 56630687948871) (lf 59930162274341) (lf 3162443)) (node (lf 127005875364007) (lf 7315497029) (lf 68726792429645) (lf 12215091228))) (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 797232803100295312) (lf 50583239688212) (lf 1876149)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 140200551833775) (lf 53332690001999) (lf 3244301)) (node (lf 10404369013426501148690) (lf 8486466157489704943750) (lf 130857454854342) (lf 3211615)) (node (lf 483373) (lf 7449862223) (lf 8855504637150434525356) (lf 548894))) (node (node (node (lf 2617434119) (lf 16912924796) (lf 2617434119) (lf 2617434119)) (lf 105015642742935) (lf 118761685827734) (lf 68727664902204)) (node (node (lf 10403094675) (lf 15301697636) (lf 10403094675) (lf 10403094675)) (lf 1630403) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 423355409148067854) (lf 128107668906183) (lf 66528037642313) (lf 3211631)) (node (lf 3288702989) (lf 62128917192783) (lf 132507192058063) (lf 12080021539))) (node (node (node (lf 4899020807) (lf 1597547) (lf 4899020807) (lf 4899020807)) (lf 12685107355) (lf 6376104027) (lf 140754603065534)) (node (node (lf 46732801187861) (lf 16912449643) (lf 46732801187861) (lf 46732801187861)) (lf 117111478853765) (lf 141302345490593) (lf 3227955)) (node (lf 10773132750418740527108) (lf 876635) (lf 9150666052579048063176) (lf 109960827043856)) (node (lf 1433647) (lf 132505178595529) (lf 62129454063665) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 17047027838) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 6107603027) (lf 811091)) (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 139100905906333) (lf 51132995575837) (lf 3227907)) (node (lf 100065692762246) (lf 98531217785703672605851654) (lf 486445941139210276) (lf 3293515)) (node (lf 97318121824421) (lf 15906513101) (lf 110016824868412175078228012) (lf 116558702215196))) (node (node (node (lf 10000375941) (lf 1491011) (lf 10000375941) (lf 10000375941)) (lf 1482805) (lf 1761367) (lf 2105593)) (node (node (lf 7674638256168252850316) (lf 136353804124246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4161241136) (lf 53332689936415) (lf 3293455)) (node (lf 102265051635858) (lf 40136939708425) (lf 1071984270166769830) (lf 3162467)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 62129856897103) (lf 14362001438))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 16711606441) (lf 136903762043093) (lf 140754468831420)) (node (node (lf 1946329107) (lf 138553766936676) (lf 1946329107) (lf 1946329107)) (lf 55531042054213) (lf 140202833862871) (lf 3309863)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 128108608659657) (lf 3342703)) (node (lf 7315234853) (lf 62127843418185) (lf 140203773452495) (lf 548899))) (node (node (node (lf 9740205138888510980100) (lf 16644595832) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094124061) (lf 6376087635) (lf 141304359002353)) (node (node (lf 117110136283283) (lf 136355548954736) (lf 117110136283283) (lf 117110136283283)) (lf 125908377182341) (lf 1153045214564909216) (lf 3277117)) (node (lf 125906229469349) (lf 1794253) (lf 893035) (lf 125353990062096)) (node (lf 7449485359) (lf 132505178595473) (lf 508966138500743216) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 62125695672337) (lf 102157552558725185994768402) (lf 2072825)) (node (node (lf 113261375774854) (lf 14227955796) (lf 113261375774854) (lf 113261375774854)) (lf 8523341883) (lf 105181121531399715726983196) (lf 3318163)) (node (lf 180244) (lf 113812943986823) (lf 61029942616135) (lf 3277139)) (node (lf 15637749927) (lf 1062963875027648652) (lf 139104396091597) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 14362787926) (lf 13221798021) (lf 13221798021)) (lf 33538661720085) (lf 51682885648406) (lf 8523833435)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 507952) (lf 69825364451359) (lf 3293463)) (node (lf 88521223397525) (lf 57729259970569) (lf 66527500755045) (lf 3211625)) (node (lf 1433763) (lf 16040714439) (lf 62129856700463) (lf 876574))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 16644473000) (lf 123709622493385) (lf 69827176546398)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 55531042021381) (lf 1144037465621479630) (lf 3244331)) (node (lf 319523) (lf 647245) (lf 132506789404841) (lf 3342715)) (node (lf 12685025453) (lf 62128917192777) (lf 9372026984762365821102) (lf 14227767331))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 4094074925) (lf 68725987057755) (lf 141304358904033)) (node (node (lf 810733704834072708) (lf 139654620758136) (lf 810733704834072708) (lf 810733704834072708)) (lf 8412670172895966150788) (lf 6913040483) (lf 3195205)) (node (lf 8412526040113556504708) (lf 1925327) (lf 1941739) (lf 131951059927056)) (node (lf 11879702695) (lf 132506252353741) (lf 141303419347177) (lf 1597608))))) (node (node (node (node (node (lf 155655) (lf 15302197348) (lf 155655) (lf 155655)) (lf 11745419407) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 9887797121271134789636) (lf 126457259802696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8389107741) (lf 53332555767885) (lf 1157564759124410608)) (node (lf 2080563207) (lf 56630687899719) (lf 55531981545509) (lf 3227975)) (node (lf 100616656707719) (lf 6241787981) (lf 62129722662957) (lf 10940022812))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 97318390276241) (lf 50583239802948) (lf 2072789)) (node (node (lf 216182128902242312) (lf 139652204838996) (lf 216182128902242312) (lf 216182128902242312)) (lf 69823216607263) (lf 53332690034775) (lf 3227913)) (node (lf 10404224882845128286226) (lf 127008023044231) (lf 495452590436827174) (lf 3277149)) (node (lf 15637749897) (lf 6375989319) (lf 130307497500845) (lf 1376286))) (node (node (node (lf 2617319431) (lf 1925302) (lf 2617319431) (lf 2617319431)) (lf 12819292327) (lf 122060287959238) (lf 68727731888189)) (node (node (lf 5570224147) (lf 138553498501216) (lf 5570224147) (lf 5570224147)) (lf 680003) (lf 105785658228184424664186958) (lf 3178789)) (node (lf 34636696838159) (lf 114912455614661) (lf 66528037642341) (lf 3260781)) (node (lf 1417261) (lf 53331750412361) (lf 110621361578709332567638062) (lf 17046683678))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 8254890043) (lf 1117012018962530504) (lf 141304358887615)) (node (node (lf 5704425477) (lf 16108052592) (lf 5704425477) (lf 5704425477)) (lf 125907840344261) (lf 6510329948) (lf 3211569)) (node (lf 1351717) (lf 745551) (lf 136905372803273) (lf 12214992912)) (node (lf 15906218149) (lf 101553901283135817486237712) (lf 62129856716849) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 16107503728) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 8855378520966094717072) (lf 1007715)) (node (node (lf 112710479126669) (lf 136352864600136) (lf 112710479126669) (lf 112710479126669)) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3162371)) (node (lf 10256777031044682629126) (lf 56630151012359) (lf 486445941139456068) (lf 3195211)) (node (lf 127005875298439) (lf 7315628109) (lf 68726792429613) (lf 10469531676))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 3959857203) (lf 14564368581) (lf 1745077)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015844192430) (lf 69825498701911) (lf 3293453)) (node (lf 102814874558611) (lf 1646665) (lf 130857454854310) (lf 3244383)) (node (lf 483375) (lf 7449731087) (lf 9298226494919463764140) (lf 1597470))) (node (node (node (lf 4764917767) (lf 17047142526) (lf 4764917767) (lf 4764917767)) (lf 104465886920854) (lf 122060220711062) (lf 68727664771132)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 123710025195735) (lf 3326245)) (node (lf 423372451913875478) (lf 114912455598217) (lf 13282160193960349040712) (lf 3244399)) (node (lf 7315267629) (lf 53331750412305) (lf 132507192058031) (lf 12080930868))) (node (node (node (lf 1140924421) (lf 16107044931) (lf 1140924421) (lf 1140924421)) (lf 12819325083) (lf 6241869907) (lf 140754602934462)) (node (node (lf 46732801122309) (lf 16913358972) (lf 46732801122309) (lf 46732801122309)) (lf 125907571875973) (lf 141302345441489) (lf 3309875)) (node (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 9150666052579048063144) (lf 116557896908816)) (node (lf 3288719399) (lf 114912858284177) (lf 508967238281003088) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 12215287860) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 5704933395) (lf 811059)) (node (node (lf 17043571204103) (lf 123159530176596) (lf 17043571204103) (lf 17043571204103)) (lf 1135011022429913260) (lf 68725718556701) (lf 3252619)) (node (lf 117657878806662) (lf 98531217821735768159698950) (lf 130307497435301) (lf 3342667)) (node (lf 11342766245) (lf 15906480325) (lf 139104396091621) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 1597622) (lf 11074117765) (lf 11074117765)) (lf 33538661834789) (lf 52232641470535) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4161241136) (lf 69825498701855) (lf 3277077)) (node (lf 119859250946194) (lf 44535120453641) (lf 130857387475110) (lf 3228003)) (node (lf 1433773) (lf 16040730831) (lf 62129856897071) (lf 15033171998))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 16711590057) (lf 123709622509769) (lf 2089087)) (node (node (lf 3556941843) (lf 139653278580836) (lf 3556941843) (lf 3556941843)) (lf 46734143692805) (lf 140202833862863) (lf 3326247)) (node (lf 10805805200) (lf 8560262138234951729288) (lf 128108608659625) (lf 3252619)) (node (lf 4094009357) (lf 62128917192781) (lf 140203773452463) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 8389107771) (lf 4501428942933745877018) (lf 141304359002337)) (node (node (lf 117108525670533) (lf 138554572243056) (lf 117108525670533) (lf 117108525670533)) (lf 7822338331541218279556) (lf 1153045214564843680) (lf 3277119)) (node (lf 125905424130181) (lf 1925325) (lf 909419) (lf 126453501706256)) (node (lf 4228243495) (lf 123709085556937) (lf 141303419363565) (lf 12080971828)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 7583703057) (lf 1744981) (lf 2040037)) (node (node (lf 1187857) (lf 15772319828) (lf 1187857) (lf 1187857)) (lf 4228243487) (lf 105181121531399715726917660) (lf 3326211)) (node (lf 1476558856) (lf 127008023060679) (lf 495453140528414790) (lf 3342675)) (node (lf 11879653541) (lf 1695823) (lf 139104396091565) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 15033876576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32988906012708) (lf 47834259308566) (lf 8523833403)) (node (node (lf 1812111379) (lf 15033262176) (lf 1812111379) (lf 1812111379)) (lf 491568) (lf 69825364418639) (lf 3244315)) (node (lf 103914654638235) (lf 468418346611163204) (lf 57731273498697) (lf 3228009)) (node (lf 1532079) (lf 13893165199) (lf 69826438291535) (lf 1925150))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 1531963) (lf 136904298930389) (lf 69827176546366)) (node (node (lf 1946329093) (lf 136354877866086) (lf 1946329093) (lf 1946329093)) (lf 97926090784102505085681668) (lf 1144036915530088654) (lf 3260715)) (node (lf 417827) (lf 630851) (lf 128108608430249) (lf 9663922192)) (node (lf 11879686285) (lf 53331750363153) (lf 9372022478413690945710) (lf 14228414548))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 4094074909) (lf 53332555816989) (lf 141304224751857)) (node (node (lf 954862087049461892) (lf 139654889193596) (lf 954862087049461892) (lf 954862087049461892)) (lf 1630279) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 1368103) (lf 1794243) (lf 1958123) (lf 136349106503696)) (node (lf 12819243183) (lf 123709085556881) (lf 132507057856721) (lf 13423149128))))) (node (node (node (node (node (lf 548871) (lf 15436415078) (lf 548871) (lf 548871)) (lf 16040452263) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 86321394720901) (lf 13422649416) (lf 86321394720901) (lf 86321394720901)) (lf 68723570810925) (lf 68725987057749) (lf 1157564759124410592)) (node (lf 5838725143) (lf 47833655336967) (lf 59930430971973) (lf 3293511)) (node (lf 127005875314855) (lf 7315529805) (lf 68727060930637) (lf 11275567132))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 132503030833321) (lf 50583239802900) (lf 2072757)) (node (node (lf 360314359609671688) (lf 123159664394326) (lf 360314359609671688) (lf 360314359609671688)) (lf 11732696719070832476190) (lf 69825498701915) (lf 3293449)) (node (lf 10404369013426501156891) (lf 7896134315035445444742) (lf 128108608413863) (lf 3293533)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 139104127393965) (lf 12080021534))) (node (node (node (lf 4764803079) (lf 16107618416) (lf 4764803079) (lf 4764803079)) (lf 12819292311) (lf 999917878962077846) (lf 68726792364093)) (node (node (lf 3025491222364862709779) (lf 139653010145376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 811075) (lf 105784551419033653416149022) (lf 3195173)) (node (lf 52231030431767) (lf 128106595147973) (lf 62129454227529) (lf 3309933)) (node (lf 3288703013) (lf 62127843434569) (lf 110621361574202983892762670) (lf 1376291))) (node (node (node (lf 1140924423) (lf 876611) (lf 1140924423) (lf 1140924423)) (lf 4228341811) (lf 1117015867454554312) (lf 140203773386943)) (node (node (lf 5704687637) (lf 16643981419) (lf 5704687637) (lf 5704687637)) (lf 112713432342661) (lf 6510329936) (lf 3244337)) (node (lf 55528894341157) (lf 876623) (lf 132506789159081) (lf 9664225296)) (node (lf 15906218125) (lf 101553901350691461298487312) (lf 62129722695729) (lf 1335403)))) (node (node (node (node (lf 1204357) (lf 16644374648) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 8855446076609906966672) (lf 1007699)) (node (node (lf 112710479093893) (lf 138551887888456) (lf 112710479093893) (lf 112710479093893)) (lf 139100906021021) (lf 68725987057693) (lf 3187075)) (node (lf 118209782145171) (lf 56630687883271) (lf 486445941139456036) (lf 3244363)) (node (lf 6715398561535624495238) (lf 3984911095072614285324) (lf 110016382146554406048989228) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 3557187603) (lf 14564368533) (lf 1135043460841767092)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139650796044462) (lf 53332690001951) (lf 3162383)) (node (lf 120407060603027) (lf 44535120453701) (lf 1071984270166769830) (lf 3318163)) (node (lf 876591) (lf 4058707078566841466894) (lf 1957999) (lf 13422362654))) (node (node (node (lf 4765048839) (lf 13422362691) (lf 4765048839) (lf 4765048839)) (lf 12282405033) (lf 123709622509781) (lf 68726725247036)) (node (node (lf 84672462880915) (lf 131956697071716) (lf 84672462880915) (lf 84672462880915)) (lf 46734412161093) (lf 140202833862875) (lf 3211559)) (node (lf 423372451913875470) (lf 8560262142083443769540) (lf 132506789404901) (lf 3285391)) (node (lf 4094009381) (lf 62127843434513) (lf 140203907735759) (lf 1490979))) (node (node (node (lf 4899020805) (lf 16107724912) (lf 4899020805) (lf 4899020805)) (lf 1548349) (lf 8255152219) (lf 1153061708313116862)) (node (node (lf 83418980840616371454885892) (lf 17046683755) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 125908377247941) (lf 1153045214564909264) (lf 3326259)) (node (lf 95119098552453) (lf 1695949) (lf 9150666052578913616040) (lf 117657408552976)) (node (lf 4228259887) (lf 132506252353743) (lf 508967238281003056) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 3288702993) (lf 6107619411) (lf 679987)) (node (node (lf 9961593105863934074886) (lf 125358553464916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1564735) (lf 68725718491165) (lf 3260675)) (node (lf 117659959222406) (lf 118211393167559) (lf 1062977070777794724) (lf 3178833)) (node (lf 11879653543) (lf 13758931085) (lf 132507057823949) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 13423263816) (lf 13221601413) (lf 13221601413)) (lf 33538661834773) (lf 52232641372183) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 507964) (lf 69825364451415) (lf 3211543)) (node (lf 1286173) (lf 57729259986953) (lf 1908841) (lf 3309923)) (node (lf 1417379) (lf 14027448463) (lf 69826572574799) (lf 15301640222))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 12215287976) (lf 136904298930391) (lf 69827243663423)) (node (node (lf 5704425491) (lf 15435915366) (lf 5704425491) (lf 5704425491)) (lf 55530236715013) (lf 140202699612375) (lf 3162411)) (node (lf 15033704592) (lf 8560262142083443769480) (lf 136905372803303) (lf 3187075)) (node (lf 7315365933) (lf 53331750395921) (lf 9372026984762366017742) (lf 1597603))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 68723570860085) (lf 14899962010) (lf 141304358969585)) (node (node (lf 117110136348821) (lf 139654083887216) (lf 117110136348821) (lf 117110136348821)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3350935)) (node (lf 125906229502117) (lf 1695939) (lf 876643) (lf 9664552976)) (node (lf 7449468967) (lf 132505178579145) (lf 132507192107217) (lf 1491112)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 11216124826914795126800) (lf 51132995625029) (lf 2040021)) (node (node (lf 26939175854089) (lf 131955623329876) (lf 26939175854089) (lf 26939175854089)) (lf 8523341871) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 180232) (lf 118210990497927) (lf 495453140528414758) (lf 3178845)) (node (lf 15637749925) (lf 5436465223) (lf 132507057627309) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 15302312036) (lf 1105927) (lf 1105927)) (lf 32988906012692) (lf 51682885550102) (lf 114248139091603012690067514)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 1597507) (lf 52232641437727) (lf 3277083)) (node (lf 720662262378037388) (lf 468414498119122952) (lf 66528037642343) (lf 3178861)) (node (lf 1532067) (lf 16040845519) (lf 69826438291503) (lf 16107044894))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 4228358203) (lf 136903762026697) (lf 69827176415294)) (node (node (lf 3557007381) (lf 138553901154406) (lf 3557007381) (lf 3557007381)) (lf 97926681079912863791333380) (lf 1843297) (lf 3309867)) (node (lf 811043) (lf 745549) (lf 132506789388489) (lf 10939924496)) (node (lf 15906250925) (lf 62127843385361) (lf 1974385) (lf 14362632278))) (node (node (node (lf 110512261111941) (lf 117661166649416) (lf 110512261111941) (lf 110512261111941)) (lf 8389107765) (lf 68725718605909) (lf 141304224751841)) (node (lf 1237015) (lf 47834058006599) (lf 1876069) (lf 3293509)) (node (lf 1324083581831888902) (lf 1053962173398220994) (lf 1941613) (lf 138548129792016)) (node (lf 11879702671) (lf 132505178579089) (lf 141303419314353) (lf 14228455508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e231fc5790c7d 0x12ac21c48ff860a 0x14fc42349018616 0x39c08d49039082) (w 0x241e31a865e920b 0x1092484c4110875 0x197a485c6490c1e 0x15741a9490d8c1e)) (q (w 0x18ac31682fa921f 0x244e257843e9223 0x111248ac0e7047d 0x122c272491789b2) (w 0x246e1cb81409233 0xaac33582070499 0x194c14782930386 0x1a3c362816c923b))) (q (q (w 0x197248fc00b0d1a 0x32c09949218b62 0x9ac09a40cb8276 0x47a09dc13f0286) (w 0x133c1bf492380e2 0x1044213492589aa 0x24a631a864c924f 0x24ae2688317088d)) (q (w 0x642489c1071225 0x14720c8c203048a 0x1894408492d89f6 0x1c32498c7ff125f) (w 0x1d3c3a249338eb2 0xc7c03147458e4a 0x24de3098438926b 0x14c249cc6130a21)))) (q (q (q (w 0x24f618e893b830e 0x112a49fc31d0a61 0x18d432d4941863a 0x2516307865a9287) (w 0x104421449478872 0x252e31a865c9293 0x10c24a6c53b1171 0xa5c15d494f85c6)) (q (w 0x254e2ca865292a3 0x228234dc69b0d75 0x255630d86bb8c4a 0x189c4abc6251039) (w 0x1b7c397871292b3 0x70a4adc1b306da 0x1fd24aec57d0ba2 0xeb44a3495f8c42))) (q (q (w 0xc7c00f43a98752 0x6cc34f86e0928f 0x258630a85108dc3 0xd5a4b1c5b10cc1) (w 0x7a4b2c3550722 0x194a439c7ed10e6 0x3c421849678b36 0x61c299496985c6)) (q (w 0x25b615481c292d7 0x194a4a3c2cb128d 0x18ec32f496f8afe 0x25ce30b842892e3) (w 0x177236fc6df0365 0xe5430049758776 0x4be097847692ef 0x182a4bcc6110481))))) (q (q (q (q (w 0x10ea4bdc59d044e 0x1eb400f497d921a 0x12d427347ad8f46 0xc8c18c887e92ff) (w 0x260e13e823e9303 0x261641b82530ff9 0x24a24c3c5810c9d 0x87415e498984fe)) (q (w 0x26360c387fe9317 0x139a4c7c617047d 0x9fc326499187b6 0xdb4499874a9327) (w 0xaea4cbc5c3132b 0x1d5434949998542 0x267600586db1337 0xdb4005899b0e1d))) (q (q (w 0x267e3aa870e9337 0x10e24d0c60d0a1d 0xb4c21249a3895a 0xa3c14981c2934b) (w 0x1a7634f869c934f 0x109434fc6130a19 0x26ae31a86489353 0x26b624480eb084d)) (q (w 0x13924d7c1650481 0x26ce25189b1890e 0x211a4dac2d30855 0x8fa4dbc83f0b02) (w 0xf6c27449b984fe 0x14a44d986689377 0x18240ef86009367 0x26fe30f8838937b)))) (q (q (q (w 0xada4e0c66b048a 0x263441c49c384fe 0x270629489c0938b 0x271e30089bd0b59) (w 0x7ee0fd8197031d 0xaf24d9c9b31381 0x162432549c184fe 0x271630f89c49393)) (q (w 0x139a4e5c0ff023d 0x26c05a49cd87c2 0x1604301882a939f 0x3843c449d18afe) (w 0x27561e184e893a7 0x65c41889d11355 0x121c294852704aa 0x274430e882293a3))) (q (q (w 0x121c4c4884c93a3 0x274612a89d1030e 0x1a4e34a86930015 0x27144d989d11025) (w 0x90430b84268d2b 0x121c4c4869493af 0xe4c2d64695938a 0x19224ecc6030c12)) (q (w 0x244c3d349db8b02 0x274434a895e93bb 0x208a34ac9b3138a 0x1fd24d9c81b05a6) (w 0x46a4e2c4871326 0xb4c41b49d181fe 0x9443fb49df907e 0x271631a89c513c3)))))) (q (q (q (q (q (w 0x27140c382551029 0x271624386351326 0x1fd24f1c38b0c91 0xa5c32e49e5830e) (w 0x26764ce81b293cf 0x19dc3fe89bb1019 0x27ae308823e93d3 0x264e4c9827f01ce)) (q (w 0x121c4c949ed8fea 0x19dc4dd882a93df 0xcf24f8c81b1062 0x1b6c0d949f387b6) (w 0x27d614b86708db7 0x27de213860f0c91 0x27e640981871099 0xdb24fdc60d0a19))) (q (q (w 0x183c326470f8e1e 0x27a24ffc42513fb 0xc7412a8813090e 0x121c4f789c513e2) (w 0x10aa34ac31d0d2a 0xcf24e2c2d301ce 0xf6c4f4c2d30a8e 0x2806032812093e3)) (q (w 0x1e42501c9730481 0x12d43d24a0581c2 0x28260738240940f 0x2c24e9c0e713a5) (w 0x1c43b04a0b8136 0x283e308865e941b 0x2a508c4850849 0x2042346c68f0d1a)))) (q (q (q (w 0x186c347c84b030e 0x122427246958d2a 0x285607389269427 0x3fc21f4a17890e) (w 0x61c50b895e9433 0x276a50dc1871002 0x264c40f4a1d8c6a 0x205250fc621090e)) (q (w 0x188450d8a1f142e 0x5640ae8a089437 0x1a3c34a8a1a943f 0x1a560c388128d1f) (w 0x1a3a50dc0d10235 0x58c0fd468f8c36 0x2886208843c83f7 0x482511c1070f51))) (q (q (w 0x1a3c41c4a2580de 0x139a347c68f131a 0x38c090498d895a 0x28a6308864c944f) (w 0x37c4dc4a2b847e 0x123c514ca291373 0x187c3474a2d84fe 0x28be06a811a8d1f)) (q (w 0x10c2518c1070f49 0xa5c15b4a3385e6 0x1e9a51bc671146b 0x94c4084a39895e) (w 0x94c3fa4a3b9096 0x28fe129895e947b 0x290614480eb047d 0x290e2c482870c95))))) (q (q (q (q (w 0x24ce1b689330e55 0x9ac14a44cb8996 0x63c101866a948b 0x212a523c06102c6) (w 0x252441c4a498c36 0x293610e89c09497 0x205452588b10ede 0x2c406780d11492)) (q (w 0xb341738397003e 0x276449283f506b2 0x18740dc81c104da 0x45c156809b0c36) (w 0x187c335816308c2 0x66433483b9064e 0x7ec52382550306 0x18416585290a4e))) (q (q (w 0x20f208bc68f107a 0x9fc325418389a6 0x45c0c186688383 0x19aa08bc68f0a52) (w 0x45e2948117048a 0x45e08b8695109a 0x13c20c1c2cd0861 0xa1415e41fb8762)) (q (w 0x200c0c3883c85cf 0x1a3c08b89f90cf2 0x1304150865e822f 0x14a624a864c8a4f) (w 0x249a347c6150a1d 0x24960758695892a 0xe4e30483930c05 0x276600d80170229)))) (q (q (q (w 0x27e618284c1087d 0x10f4523c6130a39 0x293e070878a9497 0x196a34ac0e10d29) (w 0x12542134a518b62 0x15462a8853094a7 0x2956007800d0229 0x111252bc08b0285)) (q (w 0x13342224a5989a2 0x2976087844a94b7 0x1f0a52fc10f10e5 0x41c3d84a61820e) (w 0x299627d851e94c7 0x14a237dc7590df5 0xeec2ed45298c6a 0x16f42df895a94cf))) (q (q (w 0x29ae306851c94d3 0x192a536c4cd09e5 0xbf429a4a6f8b02 0x29ce2d7866894e3) (w 0x144a53ac5810a25 0xc1421f4a778672 0x29ee227844894f3 0x63a53ec5af0a55)) (q (w 0x63e101824b00ba 0x29fe44f85b11131 0x14c2540c4c1120d 0x13044844a8380ae) (w 0x1a7634e800a950b 0x25b2543c3050a45 0xc841ab496d8556 0x2a2e26984489513))))))) (q (q (q (q (q (q (w 0x17ca546c5b10bdd 0x13ec2904a8f87be 0x149a549c3051523 0xbf453e45278c6a) (w 0x2a5626087a694fb 0x1e2a54bc0eb14a5 0x1e4254cc84b050a 0x1bf254dc88f050a)) (q (w 0x267e16f836d133e 0x23d254ec5810b0e 0x63a54fc79d14a6 0x15f42ee418f82c6) (w 0x175e2be85d68bbb 0x1762195c2cb0655 0xb2c19445d98afa 0xc9e16583268653))) (q (q (w 0x244217dc2c905f5 0xb2417a49118592 0xbde16482f685eb 0x24aa17cc2c905f1) (w 0x15f42ed492b88aa 0x16ae2bd85aa8bb7 0x16b22d4c57b0b51 0x5840bc45ad8af6)) (q (w 0x5ee0b0817a82f3 0x25d20c8c1630321 0x15f453349758afa 0x164e2b9859294cf) (w 0x163a2c8c5730b21 0x56c0bf458f8ae6 0x5fe0ae823082b7 0xb82118c2c50835)))) (q (q (q (w 0xb0416f42e18582 0xc46161831085bf 0xc4a18ac2c30629 0x5640b543138586) (w 0x106e2ba85c482d7 0x171a16ec2c105b9 0x15d42e145c58aea 0x13f62bb84fc8b87)) (q (w 0x2a4a0b6c15902d9 0x41c4fc45c78a7a 0xea625e83a893f3 0x29a2549c5731539) (w 0x56448f4a698aea 0x1a6634c800a923f 0x2a348c6910015 0x1b5c0d9400b8d2e))) (q (q (w 0x1b5e36c81b28d2f 0x5fa0d9c6dd0365 0x1bb40bf46d98dd6 0x5fe377817e8dbb) (w 0xdb2375c70b06d9 0x1c441b646ed8e1a 0x1c2e389836c8ddf 0x8c21b6c71506d9)) (q (w 0x1c74118470d8e36 0x1c4639a84fc8463 0x13f2389c73909f9 0x1ccc27e47158e6e) (w 0x18fe3ad863e89fb 0x1a5a357c7570d5d 0x1d5c37546978eae 0x13f63ab84fc8dd7))))) (q (q (q (q (w 0x1c82363c7590d8d 0x1d643a0471b8eb2 0x1a463ac86908e3b 0x1bb236bc7590dad) (w 0x1d5435246ed8eb2 0x1b263aa86c88d4b 0x1bf2368c7550da1 0x1d5438246fd8eaa)) (q (w 0x1c863aa873c8e0b 0x1c4236cc7550db1 0x1d3c00547118eaa 0x6ce3a781b28017) (w 0x1a9a377c74f0ddd 0x1cbc35646a78e5e 0x1ace39786b28d5b 0x1bfa360c72f0d81))) (q (q (w 0x1cbc38346ff8e5e 0x1c9e39787268e0f 0x1c2a34cc72f0d31 0x1bdc366470b8e5e) (w 0x1b0e37b86c28d9b 0x1aa236ac6f70da9 0x1bdc37446a98dee 0x5fe37b817e8dd3)) (q (w 0x7a1bbc377003d 0x21ac00f42c98592 0xafe15f801e8def 0x7a165c2cb003d) (w 0xdf400f437186e2 0x1cbe3fd801e86fb 0x7a399c861003d 0x215400f473590a2)))) (q (q (q (w 0x1ce643b801e8e6f 0x7a39ec87b003d 0x216400f474190de 0x1d5641a801e8e9f) (w 0x7a3abc865003d 0x206400f475990ba 0x1da63b4801e8eb7 0xdfa00fc78f003d)) (q (w 0x1f5c1bf401d803a 0x4e009837e8f1f 0x1e3a00cc01906fd 0x1f9c37b437f8fd2) (w 0xafe3ea82be8def 0x1c52389c15f0e25 0x57c27e471582be 0x57e0af871089fb))) (q (q (w 0x1cca388c7c90e5d 0x1f6439a472f8fc6 0x1cd63ee87368e67 0x1cf239bc7f10e71) (w 0x1fac3a047398fe6 0x1d063ef874e8e7b 0x1d5a3a7c7d10ea9 0x1f843ac47558fca)) (q (w 0x1d663e6875a8eaf 0x7a3adc75f0ed1 0xb04549401f8f0a 0x1da630a82408ebf) (w 0x1e823c7c9610479 0x26723ebc27d04fe 0x21ca3f4c22f045a 0x23a40098019003a)))))) (q (q (q (q (q (w 0x206613e82bc8ff7 0x20d626784d50031 0x2a3a428c2a1056d 0xd5a42ac21d0b02) (w 0x214242cc4010ace 0xc14412485d84fa 0x82c15648619036 0x1a4a432c6690cda)) (q (w 0x10ec21f8419060e 0x20ac2d8882490d7 0x21de10e82ba90df 0x21ee41585451045) (w 0x258641f8545108d 0x2676448854911a9 0x2a3e3db85490f5d 0x2a4e2a2854b1105))) (q (q (w 0x2a7641f8549106d 0x2a8644b854910f9 0x2a8e469854511e9 0x2a9644b8545113d) (w 0x2a9e29d854511b5 0x2aa613f82850f11 0x1354555c3ef09dd 0x206c2a48822955b)) (q (w 0x234c2a4888e955f 0x2ace0c3852c9563 0x2ade2b08ab58b92 0xb7255cc5af0cb9) (w 0x18343244abb8df2 0x104c4cd4abd8a1e 0x384215499b882a 0x2b061ed8342957f)))) (q (q (q (w 0x8fa561c489157d 0x129c4b84ac592e6 0xf2c1ea836c958f 0x2b2e32b86189593) (w 0x2b36564863b0cb5 0x1392567c5830bd9 0x128c3344ad18952 0x139a56ac5af15a7)) (q (w 0x2c35c4ad78cb2 0x11e421246b9821a 0x11e425384e495b3 0x2b7623c8ad095b7) (w 0x2b7e06b81010235 0x1bca570c4d70ff5 0x1ad2379c28d0366 0xc5c48b400b8016))) (q (q (w 0x2b8e06986988d6b 0x13ec572c5b10a39 0x4c00c873895cf 0x1f405b4ae991e2) (w 0x15fc2f64aeb810e 0x2bbe1ea84e895db 0x47a578c2a30cbd 0x107c30c4af3820a)) (q (w 0x2bd61d585ec883f 0x2bde3c8831d0f35 0x1ce257cc5b10bd9 0x12d43e04afb8222) (w 0x2bfe2c0850c95fb 0xb04163885f10ea 0x2c0e24384e89603 0x15cc2bc864b11d5))))) (q (q (q (q (w 0x2c1e31a8a6e960b 0x2c262c084871579 0x2c2e1cb803705ed 0x1932586c5790c91) (w 0x9e613c8b0f8c72 0x197252fc11114bd 0x1092588c1ef03e6 0x1982589c2c50582)) (q (w 0x48258ac1ef03e6 0x1cfc2c84b1781a2 0x196a58cc5730dd6 0x2c6e30684fb0b86) (w 0x1c5a58ec6970dc5 0xf961f287178dd6 0x164258fc31d0889 0x1a743804b21839a))) (q (q (w 0x2c8e160802b05ba 0x19a2592c4510891 0x15dc2874b278ce6 0x2cae339866c9653) (w 0x1cda596c6150a41 0xdb2597c111021e 0x15cc58646e98dd2 0x2cc60e4864e961b)) (q (w 0x2cce2c582d91351 0x192259ac275161d 0x2cde2c5838313f6 0x1482005c00b01dd) (w 0x7b453240ef809a 0x13ec2874b3983e6 0x10ac16c899a9677 0x147259ecb13084e)))) (q (q (q (w 0x2d061d28b3f8756 0x1b9a077c04b01dd 0xe1c59046e78d26 0x2d0e2e486089643) (w 0x53a5a2c4fb0a19 0x34c24f4b478252 0x1bbc349872501ae 0x15d432d4b498e1e)) (q (w 0x18f432f4b4b8af2 0x108c5914b4d8536 0x2d461c6850c969f 0x15645a9c31d0a55) (w 0x13ec0774b558b92 0x53e131814e96af 0x196a5acc26f056d 0x2d6e25884e70746))) (q (q (w 0x192a594c5731651 0xada5aec58d0392 0x140c30c4b5f8536 0x192a5b1c64316c3) (w 0x2ec0054b6593f6 0xee01d82c896cf 0xada5b4c6470a25 0x2d1a5b5c2750532)) (q (w 0x7c40a44b4783e2 0xf741a141f183de 0x16344d08b5c96db 0x7400c872e96bb) (w 0x7345984b6f8026 0x2dc61c184249663 0x19b433885c90d15 0x2dd6228894096e7)))))))) (q (q (q (q (q (q (q (w 0xea5bbc5c90a65 0xe1c4d4403b82c2 0x1d342e14b798706 0x2df614e82ba96f7) (w 0x2dfe2b985770a19 0x19a25c0c63d0cb9 0x741654b838b9e 0xe0c1c3890a970b)) (q (w 0x1c2c3a3858e970f 0x2e2e3a985c29713 0x15645c6c5c90a59 0x2d7e13a8b5e971f) (w 0x14b25c8c29f0575 0x2e562e68b938316 0x7400980190e81 0x1bd41534b97915e))) (q (q (w 0x1bd62e4852a854f 0x112a5ccca5f0891 0x2e7618f8b9b8222 0x1fec1fb82e306a1) (w 0x111422584d700a6 0x256a5cfc31f0d6a 0x104c2124ba1969a 0x2e9616b833e9747)) (q (w 0x111a58fc451163d 0xc741ab4ba785fa 0x19225d5c5591753 0x13925d6c4250a0e) (w 0x12d42724baf8742 0x2ece00c803a9763 0x1c2a5dac5c90cd1 0x1c3a5dbc4b1094e)))) (q (q (q (w 0x14ca5dcc4b1094e 0x2b624c0c5cb1302 0x745744ad98826 0x16042f94ae991e2) (w 0x2ef61dd86709777 0x13921ebc3d709d1 0x19a44784bbf891e 0xbf42264bc18afa)) (q (w 0x121c4254bc381fe 0x121c2c089a8978b 0xc5c18f8b84978f 0x7400c873c970b) (w 0x2b242744bc991ca 0x2f3607982ca9797 0xaf25e7c6370c91 0x1dc1ab4bd18506))) (q (q (w 0x259417d835480ef 0xd5c018834e92cb 0x2f5617d834e97a7 0x19b4334820b0bb1) (w 0x2f66029835097af 0x111a5edc6351241 0x271a5eec31f0222 0xa843304bdf8b9e)) (q (w 0x1ba410f4be1896a 0x2db60388b6c8dd3 0x2f8e19e83a509cd 0x2f96402824f107d) (w 0x2f8a5f3c6cd02d5 0x1ac08f4be3878a 0x2fae1088b7c97d3 0xaea5f6c0e114a5))))) (q (q (q (q (w 0xc0459f4bef9672 0xb442c5850c967f 0x2fce364816a97e3 0xc525fac165034d) (w 0xcf25fbc33d00d6 0x2fdc1a14bf98602 0x2d065a084e697ef 0x1d1a5fdc04f0621)) (q (w 0x2ff62c782df0dfe 0x2ffe21381d70056 0x30062c582d91215 0x13a2601c6370c99) (w 0x2c7410f4baf975e 0x301603281a6963b 0x301e1d1839f0a39 0x1d2c20d4b419682))) (q (q (w 0xb0419e884e9813 0x17243024c0b8586 0x85c15e4c0d8ab6 0x304625984e6981f) (w 0x159c18e818716ed 0x305626b84449827 0x2ad260bc1d302d5 0x3942154ab58ab6)) (q (w 0x45c2964c1985b6 0xc9a08bc6550a56 0x306e02f83b90886 0x139a60ec4af0f49) (w 0x16c44a14c1f87ba 0x308e1dc832a9843 0xcfa612c58116c9 0x1545414c2785a6)))) (q (q (q (w 0x2a0e2cb860a80ab 0x261a614c27f1849 0x15144064c2b84fe 0x12bc2724c2d900a) (w 0x30c61f084e8985f 0x112c22483b90651 0x16cc180851c9867 0x2b743668ac8986b)) (q (w 0x30de16d816b09d2 0x30e63fe8543100d 0xb7a5d6c6351759 0x264261dc68d0df2) (w 0x152c4064c3d896a 0x310625784e6987f 0x3ce07c80f30e21 0x2c6255fc2d3157d))) (q (q (w 0x42434e4c4383a6 0x1c3c1b6886b0206 0xea61d483ae988b 0x1c3a1d7c5b705fe) (w 0x1442623c16b0d92 0x41c5424c4985a6 0x312e200860a950b 0x313627d85390a1d)) (q (w 0x11ec627c4a509c9 0x314e24589ba98a3 0x2cc61418b310579 0x11ce2358473084d) (w 0xb0416280e70851 0x315e31a861898ab 0x46a62cc4871625 0x11542774c5b81be)))))) (q (q (q (q (q (w 0x10c262fc40118bb 0x27ca630c0f505d6 0x27ce16082c30a96 0x165442f85490a19) (w 0x318e16382c10afe 0x1a04632c40709e9 0x31a662a885298cf 0x31ae2e983190a55)) (q (w 0x31b616282c31345 0x13c20fdc4d103f5 0x10f2637c4d107d2 0x19ba638c2c50586) (w 0x260a639c5cf09aa 0x2f4c5ea498381d6 0x100422a859b17ab 0x1b240b64c759896))) (q (q (w 0x31e6174851698ef 0x8f227bc3f109ed 0x9b43364c7b84fe 0x111402f844898fb) (w 0x19411481a698ff 0x21b411486089903 0xf741ed85af0ece 0xb0c19e851d0786)) (q (w 0x19ba641c2c70582 0xba42184c858b9e 0x321e2b087f885d3 0x11da644c1fd0c0d) (w 0xb0c19f4c8b899a 0x133c23b4c8d8582 0xb1c1628c56991f 0x14ce18e853298af)))) (q (q (q (w 0x17c24e4c2831391 0x1982648c21d07be 0x23405b4c938946 0xfac3044c9587fe) (w 0x219c3e98b1c992f 0x2c760b285168fa7 0x182264cc31906ad 0xca42224c9b8b9e)) (q (w 0xb0429d850c993b 0xa5c1264c9f858e 0x254e34089529943 0x19a2651c1f70835) (w 0x13545c14ca589a6 0xb1c1618ae49707 0x5e60f1817895cb 0x1eaa653c5430a39))) (q (q (w 0xb0c162843d020e 0x8a45fa4ca990ae 0x19403887670a22 0x18a442f8549191a) (w 0xb1c160855b030e 0x1a1a5fac7f91066 0x74c30385910c82 0xb0464f85110afe)) (q (w 0x21b4318835d058e 0x1814631868686bb 0xd7442f8c871906 0x1c743a9841b0caa) (w 0xf0c0ad86cf0daa 0x302c11485af03ee 0x1c43b3851d0a42 0x2fd44318543191a))))) (q (q (q (q (w 0x213c4f9886d0ff2 0xb0c227845110b6 0x18c4163800706c6 0x93c3fc435d9952) (w 0x214c4198c55102e 0xfbc5ef435d86ba 0x1cd238ec67b06de 0x227400c8013003a)) (q (w 0xe34235836c8ecf 0x14840fb815a97bf 0x150461a4bf58a3a 0x36c076869c986b) (w 0x320e24389fe98c7 0x321e1f483f50031 0x327e2a1854b11b5 0x2f22654c96d0cd5))) (q (q (w 0x8fa5e4c8e50026 0x41c21d47e98fd2 0x69a656c4111957 0x32be03d816f044a) (w 0x1b6a658c5551275 0x74c3274c7798ee 0xa52659c287047a 0xc4a65ac1b5037a)) (q (w 0x57463d4cb7873e 0x25f20acc7cb02b2 0x1f1a0aec4c10542 0xa1415b47c7849e) (w 0x576083815c92fb 0x1f3a4a2c9450875 0x172433547c78f8e 0x32e61c5833c8f9f)))) (q (q (q (w 0x196a386c6ef0e19 0xc9a65dc635095a 0x17b265ec52d0776 0x1f1c0ac4cbf8b5e) (w 0x32f665e893a82b3 0x90264bc5cf192d 0x172408b4cc181a2 0x1f1c50f87ca822f)) (q (w 0xe640f385aa8f8f 0x287e2428aee8f97 0x127a1d9c3b309f1 0xf0c2734cc3870a) (w 0x1f6a663c4a3198b 0x5643f787c70c4a 0x45e2ab811682b3 0x182a2abc59d0ca5))) (q (q (w 0x2c2a3e3c59b07f6 0x1f6e0a184310c52 0x1fbe0a9840315d5 0x57a38ac2c70e29) (w 0xb1c389415f858e 0x13f616384fc8e27 0x1f3a575c5e91641 0x19ec55647cf8ce6)) (q (w 0x2a4629d8a90955b 0x2d5a585c53b14c9 0x11546374b218a76 0x2f7e2b98bde98df) (w 0x2152573c53915cd 0x14ec59d48558a8e 0x30062488c009677 0x2e7a38ec37b0e39))))))) (q (q (q (q (q (q (w 0x151457f4b9f88a2 0x2d760e38b5c95ff 0xeba5e8c21917a1 0x1a0463a43af897a) (w 0x2cce2488b3298eb 0x2cda5bcc38516f1 0x12445c34b37870a 0xebe1e383ae970f)) (q (w 0x332640780810ef9 0x332e407807910e5 0x333623c848506d9 0x2b8e0ac80dd15c5) (w 0x50a5d9c01d1765 0x9023e5c6530f96 0x56461d4ccf82d2 0x334633a86689877))) (q (q (w 0x194a632c67b18c9 0x40c21e4cd3872a 0x335e1828cd58832 0x56410f87d30dcd) (w 0x3366182851c8dcf 0x23345b74cdb89f6 0x100422d84ee96df 0x337e022815a99bb)) (q (w 0x48408f80bb1645 0x40c21d4b2382b2 0x1cae39584c899c3 0xc1421e4ce38dda) (w 0x339e2c1850c99cb 0x2f32674c61305a2 0x278c2124bcd81f2 0x12bc45b4ceb8922)))) (q (q (q (w 0x12b43e24ced896a 0x2642676cced0f66 0x15244454cef895e 0x3132549ca93119e) (w 0x26845374cf18b02 0xf841ee888a9343 0x14340e9859099e7 0x13ca67ac6130a22)) (q (w 0x134c22643b38766 0x7b40fb85f099ef 0xe2c2c2895a99f3 0x33ee0ac85110a1e) (w 0x196a67ec31d14b5 0x251267fc63b096e 0x10ea680c1070982 0xc4a681c1070972))) (q (q (w 0x12f44ad4d058e12 0xcf2683c159096e 0x8b448a4d098a92 0x342e083811e922b) (w 0x3436273838509c9 0x1a32534c15914d1 0x564348468d82b2 0x266e0ac899a8d23)) (q (w 0x1a4a34ec1590d39 0x56434c469382b2 0x1b7e0ac86de8d33 0x1b6a370c1590dc1) (w 0x56434b46db82b2 0x1b5e0ac86d68d2f 0x21aa0d9c1590365 0x56459e486b82b2))))) (q (q (q (q (w 0x1ae60ac86b8967b 0x256a5d0c1591741 0x564379495b82b2 0x2d3e0ac8b4e8de7) (w 0x2a5a4c1591691 0x5645b3400b82b2 0x31160ac8c4496cf 0x318a3f4c1590fd1)) (q (w 0x56463b4c6382b2 0x31de1e2895a82b3 0x1432687c0f10e21 0x16f446d4d1185a2) (w 0x14ec4204d138b6e 0x1c9268bc83f1a2b 0x330e6618d198dde 0x1b7a68dc55316a5))) (q (q (w 0x2f40a64d1d8d32 0x1b140b64d1f8176 0xf9410b895a9a43 0x348e085843a842f) (w 0x34960c385550a59 0x349e039868d0d41 0x1a4c36f86bd168d 0x1b440ad4b478d32)) (q (w 0xf6c2f84d298db6 0x4c00c87569a57 0x1802696c8bf003a 0xdb2697c59b07ee) (w 0x43c2244d318d3a 0x18dc2c5895a9a67 0x34d6326864f0c72 0x34de07380df0f25)))) (q (q (q (w 0x34e6375871f0931 0x8f411f8029123d 0x196c1d085ec923f 0xbfc21c4d3b8b6e) (w 0x41c08d4d3d897a 0x35060b3823c9a7f 0x350e25584a50e1d 0x28aa6a2c1f30b85)) (q (w 0x19c26a3c49501d6 0xb3c6984d4992da 0x10c401783509a97 0x13046554d4d85d6) (w 0x35460c385349a9f 0x15ec243865311d9 0x35562a7852c9aa7 0x355e38787050625))) (q (q (w 0x29a26acc4c10f79 0x356e32e89070976 0x256a6aec0e70239 0x39c4a44d5f8b12) (w 0x358e0a3811a9ac3 0x2862682c69d1a09 0x23b250cc24d05fa 0x61c4224d658c4a)) (q (w 0x2aca6b3c57d0a5a 0x65c4054d698afa 0x35b6312889c9ad7 0x15f46a84d6f93d2) (w 0x35ce10782ba9ae3 0x35926bac2a10f79 0x39c5624d6584fe 0x35e611d842a9aef)))))) (q (q (q (q (q (w 0x3fc14b824d1089 0x2274073811b0576 0x19c26b2c20f1aca 0x23c26bdc57d09a6) (w 0x35f66bd8d759aea 0x35961078d650579 0x35fe414824f1089 0x18ac4664d659aca)) (q (w 0x73c0eb850e9b03 0x14ec31488cc9b07 0xdc01c813a9b0b 0x32962be8ca48073) (w 0x1b826c3c27f0569 0x32726c4c27104f6 0xa0c4ad4d8b98fe 0xa5c07f824c9b1b))) (q (q (w 0x35966b2880a9b1f 0x5ac6c8c6c90db5 0x18dc23f86489b27 0x15f414b866a9b2b) (w 0x366637087529b2f 0xca26b2cd6b1ac9 0x16d44ad4d6b80c2 0x2114129880a9b37)) (q (w 0x367e31a864a9b3b 0x36865fa86990da5 0x368e47f861319b1 0x256a6d2c4b50f79) (w 0x10a26d3c5850b06 0x36ae0738da985a6 0x32941a08305115d 0xdd43bc840b00e2)))) (q (q (q (w 0xdd644483c306f6 0x8bc08e80c50c31 0xd0c16b869301aa 0x8c634e823086f7) (w 0x102e2888c170a19 0x8f260bc0d51a61 0x9fc51b4dad845a 0x18b44144a378afa)) (q (w 0x128c6d8ca371b5f 0x137c320868709ce 0x36742748487113a 0x36d60158b669b67) (w 0x15f430283c31b65 0x36ce4728d650af6 0x128c3728c1f043d 0x34d423d8a370dda))) (q (q (w 0x13ec5ae8bf11682 0x21a42b88561119a 0xadc0f7854311ca 0x3674474827f057a) (w 0x311c2884a379016 0xb4c56c8c191662 0x2fc44348571090e 0x311c316889c988f)) (q (w 0x158446684fb1682 0x3674474854311ca 0x36cc51b880b1052 0x367432084df0d0e) (w 0x311e2ad8d66946f 0x239451b88d91016 0x47c590837a946f 0x1b5c372821f00e2))))) (q (q (q (q (w 0x2d7c15e8b110db6 0x163427d88690ae2 0x3674474827f0c96 0xb4c562437b8c6a) (w 0x21443de4d3581ce 0x12dc6984db384fe 0x36e6365816a9b6f 0xb4c6ddc47f1745)) (q (w 0x105c25b84389b7b 0x36cc6bf4dbf860a 0x239445f867b11e2 0x370e34b873e9b83) (w 0xf9a6e2c22f0d71 0x370440547178e2e 0xa5c4e14a37946e 0x128c6d8889c9b83))) (q (q (w 0x1a1c27484e7090e 0x18141e18401117e 0x35942bd857d0ace 0x36c64448d9d0c82) (w 0xdb26e3c0e70485 0x36c44054dc9897a 0x35fa51bc8e5146e 0x101c1ba88f106f6)) (q (w 0x159c44485370786 0x1584466855b11b2 0x359430186071016 0xdd6472857b0afa) (w 0x121c44e837b1b5d 0x139c2518bc109d2 0x23644668375117e 0x159c2ad85611112)))) (q (q (q (w 0x181c29b83c31016 0x15ec2be8a370c06 0x13a21bac8e51aca 0xdee1e883430712) (w 0x20a45a48b211b01 0x21a42b880e701ca 0x22742428d9d11d2 0x23b408f81210c4a)) (q (w 0x28de2be8b5311b2 0xb7c59284291139 0x31407f8bf509f6 0x1c14349811b0622) (w 0x2ee45a486d10dfa 0x11ac44488690ae2 0x12b445784b10946 0x18a45a288cc9783))) (q (q (w 0x12141c4838d113a 0x28dc03680671782 0x12b44578b5311b2 0x139c3bc846b0962) (w 0x18141e1840509d2 0x15ec2be88890ace 0xa42884bc19aca 0x2c8405d869305ae)) (q (w 0x23a4434811f0242 0x10a26bfc4fb1b3a 0x15c44cd82d301ae 0x1ac3498d6d10d2) (w 0x15c45dc8d7f00de 0x2d442744daf90d2 0x35b26d8c3d105a2 0xcd45fa4dcb95b6))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c3698d7f00d6 0x36bc2738dcb0e16 0x15c427d8b411b62 0x23326bfc8ed10d2) (w 0x1a443724daf8c46 0x372e10f806f00d6 0x36bc6bf8c4711b1 0x22fc33988f11782)) (q (w 0x2f0647288ed0d02 0x266c631899f0851 0x22744148485199a 0x236429d8d851b02) (w 0x2d4c3bc806d00ce 0x15c44448405146e 0x18146ce88e910d2 0x15ec2be8d650a6e))) (q (q (w 0x28dc2a48dae946f 0x11ac25884ad115e 0x18141e184e909ce 0x23c445f8bc10a6e) (w 0x15ec2be86730d02 0x367447488e51aca 0xb4c6b64a3791da 0x101c3bc80710686)) (q (w 0x2b4c47847798786 0x1de445f8d7f09ce 0xf0c44488d9119a 0x14dc2b3855b0ac2) (w 0x202c51b86030c0e 0x15f4472837511da 0x2e021bacd650af6 0x100c278457b8536)))) (q (q (q (w 0x239631388288ef3 0x1ef251bc6e11591 0x1922569c909020e 0x2b225e0c63708d6) (w 0x311e27284e708f6 0x359608181090d39 0x35fe31c82770c95 0x23626c0c27b11c9)) (q (w 0x361629b853f1ad2 0x22726cbc6751b2d 0x3736476862515a6 0x23a26bec2971af9) (w 0x202c1ba8d9d1b0a 0x373e13786529b0b 0x37344578d7d0575 0x365c6ba4dd1917e))) (q (q (w 0x233468888889aeb 0x256c6b48d250aba 0x16c42db85e311b2 0x19845a6860d0c76) (w 0x21a42b8857d0cbe 0xdd410982191016 0x19d46524d119b0a 0x35d46888844994b)) (q (w 0x256a652cca511e2 0x32944574d118392 0x23b445f8dd11b9a 0x35a6011800a994b) (w 0x9fc14280470832 0xaf421f843b0236 0x21a43de8d0b020e 0x1a4a569cca515a6))))) (q (q (q (q (w 0x46c02384190046 0x41c36d843f0876 0x15c43de8d0b16d6 0x84c10c8ca510d2) (w 0x22fa569cad306ea 0x2b4e56988af1afa 0xadc13f824f1051 0x21145698ca51016)) (q (w 0x32962ae8d6695a7 0x22226b3c2190569 0x2b4c4058ca51322 0x7342f64d7586ea) (w 0x1b545648d978be2 0x7d40278d2902b6 0x18ec31e851f0a3a 0x236452885b10c1a))) (q (q (w 0x35d643485711aea 0xaf26e6c2cd1291 0x35b26e8c2191b02 0xa646e8895b15ba) (w 0x34341e587bd053a 0xdd4434857109ce 0x22226e9c8ed15a6 0x329417e88cd13e2)) (q (w 0x202c2be8d711a4a 0x9c447249f186ea 0x84c23c83cb12b6 0x139c68682b70432) (w 0x21a42b882bb09ca 0x374c4768ad306ea 0x21126b8c8ed1ada 0x35d45694d859b0a)))) (q (q (q (w 0x1a2c3354d7586ea 0x15f414b8d7511e2 0x35c432084df0bbe 0x35d61ba8d9d15a6) (w 0x227431689c31051 0x2b4c6b88d751362 0x39c472489d9b0a 0x2b4e6ac889c91cb)) (q (w 0x23c26acc57d19a1 0x23b445f8d5915a6 0x17b2569c89d0946 0x341c1c28d59871a) (w 0xa7c14d82bd0432 0xdd443485710cb2 0xc1c3494d71913a 0xe841e9870a9aeb))) (q (q (w 0x115417e88891ade 0x188c224844d119a 0x93c41482710dbe 0xadc15d8d810426) (w 0xdd443485711afa 0x227423984a31016 0x23b4472811b01fe 0x211445f8ad3115e)) (q (w 0x202a466c8ed1ada 0x245436f48e5849e 0x17c45db826f0426 0x13842428d531ba2) (w 0x1a2444e88690ae2 0xdd42ef8d9d0caa 0xb44cd468989be 0x109c21589d707aa)))))) (q (q (q (q (q (w 0x12c42d8868909d2 0x27c446c88690ae2 0x46c0908043113a 0xdd4472882901ce) (w 0x27c624284e88d13 0x9c4569c21312b5 0xadc15d84b304f6 0x19c423982970f7a)) (q (w 0x1a2441488f101ce 0x21a42b8857d11ca 0xdd450f889d0946 0x35b446688ed108a) (w 0x15146d7457191da 0x367447488ed0ae2 0x100c232457186ea 0x2112344c4f509e6))) (q (q (w 0x239441447bd91ca 0xe142f64845908a 0x24a2434c5870c92 0x23c2466c5711ae2) (w 0xadc14b88cd0ce2 0x2274251857d04fe 0x21164228571115e 0x22be1d083a50679)) (q (w 0x1ef44148db30ae1 0x23c46e08d7a919b 0x21143de8829119a 0x22723dec571117e) (w 0x19a2414c7bd1b4a 0x15f441488f10d16 0x190444e84a30bbe 0xdd42b887bd09be)))) (q (q (q (w 0xa6c36f45719b3a 0x3294444457d853e 0x15c429f854b11b2 0x367447483751016) (w 0x15c62088cea86eb 0xdb23dec0930285 0x3d4519480b874e 0x211636a815a9053)) (q (w 0x256a444c60d0a3d 0x122c1eb489d8746 0x7d40fc851e87af 0x2fac1e6895a917f) (w 0x23661698938919b 0x23964c186171359 0x17c2474c0ed0d25 0x10f2476c3ab0742))) (q (q (w 0x19d433648f1874a 0x1a74187843c9273 0x98415a49ad9aca 0x1092519c6dd04ce) (w 0x18625a8c2d916a2 0xe9c4a14ca588de 0x354e25e843919d7 0x35b637787250939)) (q (w 0x359423987290939 0xe24160843d0872 0x35be20884270852 0xd541a9840108c5) (w 0x35ee1b2849c9ae3 0x10cc17e8a011ae1 0x32de65b84389ae3 0x1e92354c6a900e5))))) (q (q (q (q (w 0x11fc6014d7d9a7e 0xdb468187a49807 0x2d44518843d0616 0x1fe420884fb135a) (w 0x36f41894b519012 0x1e926c0c70906da 0x36764098d8582ba 0x192a6c0c69d1b01)) (q (w 0x342c3d24da58b1a 0x2ccc6c080471b5f 0x10f41d286271022 0x10445a88a311212) (w 0x20243fc80d701ca 0x99c36e4b519afa 0x1c7c1d286ea84cf 0xe24239849d1ade))) (q (q (w 0x35be20884270852 0x12ac08d8d651999 0x24226c0c411084e 0x18e43254db39462) (w 0x374e2f688e29ba3 0x375601383331875 0xe940138333133d 0x4826ebc43d023a)) (q (w 0x10a46c08dd9804e 0x11cc6eb4d818822 0x109c21483891212 0x2dc42744dd78822) (w 0x376e10e85f296e3 0x377634e8047023d 0x2d465a8862b1009 0x2dc26efc38309d1)))) (q (q (q (w 0x90a5b8c36d199a 0x41c3d34de18c8e 0x379634c86dc9bc7 0x379e13d81670485) (w 0x197c330846f1015 0x379c6b286990afa 0x40c1c480e705b6 0x39c6be480b8212)) (q (w 0x2d465a88de98fea 0x12f41b68d650235 0xb6c23984270712 0x37ae20880e70852) (w 0xd3a6d2c2831b49 0x1c4a6f6c5590802 0x157c3054def8d9a 0x9d46e84df18b2a))) (q (q (w 0xb5417f8d309ba3 0x37d60c685309be7 0x3a424084931a61 0x15e42bb861881d3) (w 0x37e62ac8b769bef 0xe7c6fdc3a70bd9 0x2bc631e8af09bfb 0x1bd26ffc5b90cc1)) (q (w 0x1c2c38a454f8a9e 0x38061c685928deb 0x380e248847f0e1d 0x1b6a6d6c2771b59) (w 0x35ea702c299053a 0xe2461d4d7b86b6 0x18fa703c4270852 0x20ba31fc46f04ca))))))) (q (q (q (q (q (q (w 0x19cc4604e098c46 0xc1c6f94e0b8cea 0x42c6314df3859e 0xb3c6f9836d087a) (w 0x12fc25c80db0822 0x5e601a81789c1b 0x35526e4c4b71b91 0x38343954d558b92)) (q (w 0x1cae076899f0dda 0x12ac706c4bf0f69 0x2084340882a9c1f 0xb7c37f86ca9c23) (w 0x20f434088469c27 0x36606c80e89c2b 0x20aa074c5d519a1 0x208c41888251aaa))) (q (q (w 0x70e1ba81c29c2f 0x269a48ec3751239 0xdd44e349a786ea 0x25b61ba896c938f) (w 0x62009c3750025 0xdd400e401986ea 0x20d61ba8834803b 0x32a25c2c3751709)) (q (w 0xdd46434ca986ea 0x2ece1ba8bb2990f 0x1f921bac3751a91 0x1f8c3f987eb1aaa) (w 0x4c3ac4d4982c6 0x36606c84289c33 0x386e009801d0e9d 0x1d5270ec01d0e6d)))) (q (q (q (w 0x387e009801d0032 0x10f2710c55d069d 0x39c3d34e2385fa 0x389e07384269c4b) (w 0x12bc7124e299062 0x7400c8e189c57 0x5c42cc85169c33 0xd7c2644e2d8ac2)) (q (w 0x7438844c986b6 0x17dc3e54e2f8026 0x13d4329862319a2 0x38ce07388149c63) (w 0x104441280d71359 0x38ae71589269c6b 0x193a71bc0ef17e9 0x20544258e3984fe))) (q (q (w 0x1a74023843c9c77 0x35c6b2811f1c7b 0x12ac1b68e3f8822 0x10940158b13094a) (w 0x184411e4e418822 0x10946ef8e409c87 0x2d42720c9270822 0x38f46854e45849e)) (q (w 0x38f620880d7020e 0x20cc723cce306da 0x392425f87a89c93 0x390420884250056) (w 0x12e43d44e49924e 0x18ac41f4e499c92 0x10442128e4905b2 0x4c00c8e1c9c93))))) (q (q (q (q (w 0x14742aa88409c3b 0x20fc1d283ab0a2e 0x8f40b2850b0e56 0x193460186110c1a) (w 0x205471d827f0afe 0x109c4198e410fee 0x10447248425059a 0x392e25f87a68e57)) (q (w 0x1094395838b1c75 0x1b7a395c4111c92 0x20ba71dc27104f6 0x109c3958e4d81ce) (w 0x1e1a395c4111c92 0x39143954e49850a 0x394607388209c9f 0xb6472384bf1c49))) (q (q (w 0x10940158b131c82 0x394e2088e4f124e 0x46408483411875 0x391c1d283a1087a) (w 0xac5898e4101ae 0x394c4938411084a 0x1a845f580729cab 0x1a4c3468d0b0db6)) (q (w 0x2094398830f0992 0x35c17e8cb11c6a 0x359439884c89c6b 0xa0c71a843d020e) (w 0xe2c71c864f1046 0x39047298e55059e 0xac59a8b130e56 0x393c4938411084a)))) (q (q (q (w 0x12e4712472b96a2 0x12e672789270e56 0x142c395ce430c99 0x393c713882e9627) (w 0x189c25cc4110972 0x16562ca85169c6b 0x1eb2720c3070879 0x393e00c8013003a)) (q (w 0x20aa729c4fb0a21 0x38cc2134e5581ce 0x194a72bc4111c6a 0x46c4e98e59934e) (w 0x20ac4b681070b3a 0xaac70587cd0f4e 0x382c3368e271cb7 0x54c3b14e5d8822))) (q (q (w 0x1f344d388771c62 0xaac0738e5f8cea 0x394433a866d052e 0x397449380d113a6) (w 0x39762b38c4a924f 0x1e5c4b689a70aad 0xaac70587e11182 0x128c71589269c17)) (q (w 0x38a472b8e350972 0x38fa25cc4111c6a 0x20cc666892781ca 0x3602714c4b90956) (w 0x38a67228e291066 0x11ac69f80e51c8d 0x124425f88330972 0x189c42587a90972)))))) (q (q (q (q (q (w 0x38d616d84289c57 0x19c2714ce291c55 0x9d415b4e2b8412 0x38a67228e289c7f) (w 0x391e33a89a71c61 0x28e272bc9271b01 0x19c08f4a399c52 0x34fc0728e3c9cc3)) (q (w 0x12e4235836d19c6 0x28e440b8e4b1c7b 0x398e71484b90922 0x399617e8cb110c1) (w 0x34fc0688e5f13a5 0x19b415582971cb6 0x20bc3d388210cea 0x38a440a8a391cc6))) (q (q (w 0x41c3da42ab8946 0x11ac69f8ce29473 0x383472dc491090e 0x216c15582331ca2) (w 0x256a706c4b9090e 0x89c0e14e5f8532 0x159c0d38e638446 0x39a61198e249ccf)) (q (w 0xaac62a84af1b02 0x11ac7078d6c9b03 0x216c20884290712 0x39ae0838c5a9c1f) (w 0x36047288e0f0f6a 0x383415582330972 0x142c0e98d209b03 0x1844016864b0d1a)))) (q (q (q (w 0x40c6bb823f0486 0x2884690c0e70212 0x11ac67183a504fe 0x12446c084df0556) (w 0x38361558c550972 0x10a4707cdd91add 0x104470680e718aa 0x38366c084df0556)) (q (w 0x375c72d8e351add 0x1044073810718e2 0x360426f82ab0972 0x20626b7ce0d097e) (w 0x1fa404188198422 0x1af4095813903a2 0x90c01686930d56 0x424081827d122a))) (q (q (w 0x10a467183a5087a 0x137c235841118aa 0x124c15580eb1b02 0x3ac69f84b91ade) (w 0x3902155c2ab1ade 0x13ec5fa4d6f8216 0x213472288309b03 0x34844784e0d8556)) (q (w 0x121c43c84111c7a 0xaac13f84b90922 0x395c66648f19c1a 0x23c47074e0d8956) (w 0xaac25c88791c1a 0x23c620880e70852 0xacc0e880a10105 0x93409582970272))))) (q (q (q (q (w 0x1a4c0c386ab0d7a 0x90c28e802711c2 0x9f430a822d0242 0x42408188f11306) (w 0xe941d5843d01fe 0x34fc21483891c7a 0x3834714883101ce 0x204c25c846b0822)) (q (w 0x20e155884d10f2 0x249c6b28dd90851 0xe7c66640a18822 0x10e416180a109ce) (w 0x20c20884e51212 0x4ae3678d808143 0x247209cc3bb0cd1 0x18fc30c41d18b3a))) (q (q (w 0x8fc667869d0a0a 0x742155c4290482 0x59428741d18ce6 0x18fe51189088973) (w 0x2422355cb390571 0x391451148f19472 0x20c4848de31212 0x28e61078950924f)) (q (w 0x376633a867b11e9 0x104417f8df301b1 0x9fc69040d98902 0x37ce0168e069a43) (w 0x286050808311e1 0x109c12082ab1be5 0x9ec6a042ab8852 0x348662a8d2091e3)))) (q (q (q (w 0x1ca6a0c0e7124d 0x379c35186df1032 0xb46ea86910d32 0x36411682430242) (w 0x1ee206cc98304fa 0x16bc0be81870a3e 0x18544b68ca9049a 0x84c2da85ee9033)) (q (w 0xb6c68286990dbe 0x7143df87b71bfa 0x8b440c859d0b46 0x1e8c2148c550556) (w 0x32c43db42ab8afe 0xaac18282d30f72 0x19d43c187a3123a 0xbf407f8b510f86))) (q (q (w 0x10a421c8d21009a 0x242408181070822 0x249c0508d410c7e 0xe2408180d90106) (w 0x31546a084270852 0x24242088439009a 0x391a050c083124e 0x380c21240d981d2)) (q (w 0x168e00c8e2e8557 0x1f1240cc0191c35 0x2840418909020e 0x2862da85f08107) (w 0xcfa48ec4c10f49 0x15fc287492785aa 0x157449d4b5182ca 0xb546a54d218eaa)))))))) (q (q (q (q (q (q (q (w 0x352e29387a49a83 0x37f606b80e50d39 0x375a690cd210e65 0x1ea2706c42905a6) (w 0x71c15e4e0f9c8a 0x1972714c1cf1c37 0x360c15c4e2f8b72 0x20c0ae8e0e8573)) (q (w 0x16bc692886e9c1f 0x38f60ae87a69c6b 0x10a2707c0831c1e 0x383c11984111c4a) (w 0xad2720c0830982 0x290c2be865d0bc6 0x391e31a827f0c96 0x395e32e8d450569))) (q (q (w 0x17ba72dcb110569 0x9c5134e6d8b72 0x383c6f58dd71aca 0x12dc1c4836d0846) (w 0x39041608083097a 0x383a50ace0f142a 0x37540904d619ac2 0x108c160880b0206)) (q (w 0x383c041804d0712 0x285448484110872 0x29a433040839ac2 0x383c0418e269017) (w 0x73c0b640838822 0x3586120823f142b 0x235a6ebc3850679 0x15d40be81870a3e)))) (q (q (q (w 0x39144214deb8aee 0x1eea707c083104e 0x383c04180e71a7e 0x299e533852c8107) (w 0x230c707c4af0f81 0x390629387a69c4f 0x1f02722c2fd1275 0x149c3e04e6f8542)) (q (w 0x39ce26087c09ce3 0x14b273ac3891ad9 0xff43fd4e778b9a 0x101c27c4e7987e2) (w 0x16c45354e7b8d02 0x39f64fd89da94d7 0x10fa73fc2190be5 0x357a740c4ab0616))) (q (q (w 0x376c3b14d5f8b0e 0x183467d4e838806 0x17cc1d185ee99f7 0x3a1e0388d0a9d0b) (w 0x2d2744ce7111f5 0x1092745c1a50346 0x82c4d34e8d8822 0x3a4625e84389d1f)) (q (w 0x41c3e04e938616 0x3a5e2e98cd09d2b 0x3a662cb82e50a2d 0x3a6e26784d50ff5) (w 0x47c74ec0710ec5 0x8e42884e9f82a6 0x396e14f8e5a9d43 0x160416989fb14dd))))) (q (q (q (q (w 0x27ae4f581c093f7 0x84c7364ea384fe 0x3a9617e84389cdb 0x16bc2974ea786aa) (w 0x3aae2e983269d53 0x158c0ba82ed0a2d 0x3ab669f87c085db 0xb45624eaf81ce)) (q (w 0x3ace29387b49d63 0x39c75acd3f0f85 0x3ae602285209d6f 0x256a75dc5b712b5) (w 0x10a275ec49108fe 0xb42144ebf8a0a 0x370e6e1858e9d83 0x138a761c6931c09))) (q (q (w 0xfec27c4cb7996e 0x3b1e1fb860a9d8b 0x39c764cd3f0f51 0x3b364f7883c9d97) (w 0x3b3e187830b1a61 0x2942754c2fd1d51 0x17c2768c4b70c76 0x3b047034ed387c2)) (q (w 0x8840e14ec18482 0x1b1c3514221844a 0x10a473a84269dab 0x3b5e10985f29ceb) (w 0x50a76cc2a112c5 0x37cc1214edb84de 0x941214df3958a 0xf761ee83409dbb)))) (q (q (q (w 0x292a76fc3d31ad9 0x3502770c109061e 0xf2c5a44d418582 0x3b9628484289dc7) (w 0x3b9e41e8461106d 0x197c2dc85b719f5 0x23ca67dcaf10cc2 0x1c22774c8d10a8e)) (q (w 0x10442138cb718c6 0x23042a288b8996f 0x299e53385309dd7 0x2342776c3190a5d) (w 0x10046f84eef8c46 0x31541178e069be3 0x4c00c87329c0f 0x14ec4034ef1803a))) (q (q (w 0x233c29f88c89de7 0x3bde2cd860a9deb 0x11da77cc59d0385 0x17446544efb8262) (w 0x29a277ec9a70526 0x3bfe32f865b0536 0xa4c65485d5134d 0x32a6116895a8527)) (q (w 0x269c0e185a70ca5 0x3c0632c85f08b4f 0x366a781c2131c75 0x2341cd4d9b8b66) (w 0x3c162d082e507f2 0x113267ec45519f9 0x157c74c4f0789ae 0x2d3e1c48b4e9d33)))))) (q (q (q (q (q (w 0x33a25c1c6751705 0x1a043e34ce98a8e 0x37c63408df08f8f 0x340a4cdc2c51335) (w 0x14fc5464d03882e 0x30ee1608c3a951b 0x3752682c2c31a09 0x19cc77e4dd58586)) (q (w 0x267e160899e9dfb 0x7426abc2c31aad 0x15cc6af41d1836e 0x369e2b98da69abf) (w 0x366a767c2c31d9d 0x37c463a4d9b8aea 0x336e29e8cda98eb 0x351a6eac0471ba9))) (q (q (w 0x19d47184d478512 0x38c661787a49be3 0x3b266be82531d91 0x3ab2784c0710241) (w 0x388c49d4ead9d92 0x3b266d488d09c47 0x1712785c1d70bdd 0x29f43304f0d9b32)) (q (w 0x3c4607087869e1f 0x278640789e11bd1 0x47c6f4c06506a5 0x27841298e329e27) (w 0x3c564f082551d5a 0x3c5475680e71059 0x86410986e09d5b 0x278412788489e2f)))) (q (q (q (w 0x20124f0cead1e2a 0x189c12d4ead9de6 0x2012779c9e10c62 0x1ff278ac7fd0a92) (w 0x11e46ab4c3f987e 0x10ec0268cb7090a 0x3a942954cb78822 0x3c3c21c4f198946)) (q (w 0x32da787c2a10982 0x15246208439073e 0x21e441887c519da 0x104421988d511de) (w 0x2ed265bc8c70106 0x19cc676c5c91e32 0x20c29b8411196e 0x20c265bc9e10a32))) (q (q (w 0x33b43e28d3f01ce 0x14dc2088cb70d02 0x14ec4704cb78106 0x14ec4124ced91aa) (w 0xe7c6ab4f199046 0x2b7421c8d231a1a 0x22ec3dc84af1882 0x10442a4853b11ae)) (q (w 0x12bc6554d238106 0x104469188b90f6e 0x22ea691c9e1196e 0x3454041494d929a) (w 0x128c6554d1593c2 0x10044bd896d0cda 0x1f9444287b912f7 0x14dc20885490a76))))) (q (q (q (q (w 0x19cc77989e10106 0x150c4bd88829e37 0x3c6c46487e30f6e 0x19cc77985370822) (w 0x25ee4f0808319da 0x32dc4bd8d15107d 0x35946e4497b9a46 0xb6c6b88a210872)) (q (w 0x252421382cd0712 0x18c4208841d01ce 0x32de62a80830a6e 0x268e4d182fd0a61) (w 0x27840ae87bb196d 0x33b47878a8e99db 0x278404185370822 0x1eda676c97b1c7a))) (q (q (w 0x25ec6768d1582ba 0x235c65b888499db 0x278404185490a76 0x25ec6768f191a2a) (w 0x25ee31189e10106 0x1e9a28dc51b0871 0x33b63308cb78542 0x1e624bdc62712f5)) (q (w 0x14ec3f24d158a76 0x14ec4424d238fc6 0x150c4644d718a92 0x1fca6e4cd711106) (w 0x21ea5c6c163171a 0x39c787c961049e 0x2a9e5538ef49e37 0x20c2a28d3f0f7d)))) (q (q (q (w 0x3c7669f87b69deb 0x3c6c4f0897b1dea 0x2784041897b1de6 0x14fc412497b8c46) (w 0x14fc3df49e19056 0x3bd612789029de7 0x3c6e445853f1109 0x1b7a78fc22f0481)) (q (w 0x9ec790c57d1bfe 0x5a43f44f2384e2 0x10ea792cde70486 0x15f415b4f278212) (w 0x3cae30f87fe9e53 0x3cb63408673118d 0x3c0e15b8f030575 0x3d40a14f2f8afa))) (q (q (w 0x6cc1534f31810e 0x7f60fe81c2854f 0x1ec265ec1871979 0x363c15b4f339a7e) (w 0x8642be4f358236 0x3cd613e8f349e6f 0xa5c2d78a190a5d 0x268c307890d0cb6)) (q (w 0x189479949a3895a 0xa0436f4a1992f6 0x3cdc15e427384e6 0x18943d84281856e) (w 0xb441e9838e9e67 0x33a43874f378b06 0x33a621d886b082e 0x144279cc39105ed))))))) (q (q (q (q (q (q (w 0x6a471d4f3b804e 0x8fa140cf2f0502 0x100c1ac4f2f845a 0x3cfe07887589e7b) (w 0x1ed27a0c0f110e5 0x386c1214f439a7e 0x152c2f64e1b84f6 0xba622d82e89e8b)) (q (w 0xb22633c15318cd 0xbbc1bf8019003a 0x5743d842f385e6 0x3d26312897b1e8f) (w 0x1a624d1c1871345 0x4646384f4b80d6 0xb1421c4c8d991a 0xe9c5bd4f4d8586))) (q (q (w 0x2dee21f894510d6 0x34127a7c15d0f51 0x1be41704f51808e 0x3d4e1c1833e8df3) (w 0x24325f4c10917d1 0x2dec4a2843b03f2 0x28f651e8814928b 0x2dee15b82191c09)) (q (w 0x13e426783fd0ecd 0x1db40a980d90766 0x19d43d88d0b00e2 0x22943c9889508ca) (w 0x10cc19686250fba 0x37c7a480d112f6 0x38ec15e40d99432 0x1a64693821d17d6)))) (q (q (q (w 0x128c0a986889eab 0x11c033843f0eda 0x41c6858f550866 0x19d43d8889b10a6) (w 0x22943c98895113e 0x3d244bd80d90c4a 0x286406a80e301be 0x1a2677e896681b3)) (q (w 0x2e0c26787671072 0x22943c98895176a 0x36479686250fba 0x286406f8f4912f6) (w 0x10f42558f5081b3 0x19942964b838876 0x11c7714f2d849a 0x30bc08f84e71a1a))) (q (q (w 0x41c25789131a06 0x214c44d889f0f62 0x38c4bd86410c4a 0x2d1a06cc0d91432) (w 0xaec08f82630082 0x54468181c5056e 0x1ec44b68107029a 0x2ed414b84a31072)) (q (w 0x1f7445286730f9e 0x36431288531136 0x38c06f8f4912f6 0x204a06cca1901aa) (w 0x186c06c426384a6 0x286608a824c81b3 0x2d1e06c897b12ad 0x12dc771c4170875))))) (q (q (q (q (w 0x3d4610e87609e93 0x3d561c883b50031 0xada7abc85d0f49 0x1b845c54f5984fa) (w 0x3d6e3118d229717 0xc9a7aec53b1195 0x1c44464f5f8772 0x37c0904f618efa)) (q (w 0x3d9677e87f69ec7 0x3447b3cd3f0f59 0x3c6e64f8f1a9ed3 0x116c7b5c3e909dd) (w 0x3ee06480fa9edb 0x35f2358c6b1012d 0x135474b4f6f81a2 0x3dc61c582dc9d2f))) (q (q (w 0xf44246c48d09d1 0x3dd627d8b409ee7 0x12327bbc2e31a59 0x346424f448d87aa) (w 0x2d2e5a588ee9a33 0x170a7bcc5af0c09 0x355a7bdc65b03f2 0x355e21c843b009a)) (q (w 0x3c4a7becd450cc1 0x2b22789c2fd086e 0x11f627384e508fa 0x33a27bfc2a50cc1) (w 0x336c46b4ce985fe 0x15d46e94f818aea 0x7dc6044dd38ae6 0x3e0466d85c70dda)))) (q (q (q (w 0xcf401382e09813 0xfb464c4f818682 0x38c06a869c87db 0x28e05182bc9933) (w 0x289e51381691e75 0x224271ece3d1061 0x14ec3db4f3b8a96 0x211c2a588369f07)) (q (w 0x3e1e2a587ae9f0b 0x1efa79dcf3b11ed 0x152c3ce4f879f0e 0x146c67f4f898f22) (w 0x37c79a4f8b882e 0x23842a188909e6b 0x20942a1881a9f1b 0x1a3443386969f1f))) (q (q (w 0x8bc084816d0d8a 0x386c12181ef045a 0xaf415b823f0236 0x4827c8c27d01be) (w 0x37c7c88edd9dba 0x21443d24f9184fa 0x3e566b287009f27 0xd3a7cbc615117d)) (q (w 0x9327ccc35900ae 0x1bc5d249d993b2 0x424187843e974b 0x338620c8ce09f37) (w 0x36861828cd71b41 0x1de27cec24f1061 0x2b94436477982a6 0xb143098da095cb)))))) (q (q (q (q (q (w 0x342c672806b00de 0x2b8c5124f9f820e 0x3e8636786d30d22 0x21027d1c26f10a1) (w 0xc9a7d2c825049e 0x3e9e295852d00c2 0x1a62674cce9087d 0x1f62512cae3144a)) (q (w 0x1b8a7d4c7e30a92 0x33ea7d5c21f0d2e 0x864786497192e2 0x33ee6d385f30bda) (w 0x3eb62a382d3178d 0x238c4438c131159 0x202442188ef11ae 0x134c22a84449827))) (q (q (w 0x3ec633d8bb49f5f 0x3ece47784d311ae 0x23aa7dac96d0cd9 0x93c41381c10c46) (w 0x13d27dbc5790ae6 0x93c4044fb982a6 0xc742ae85309f77 0x238c1ed8dd29f7b)) (q (w 0x1134333852e9f7f 0x3f0e12988089f83 0x91c3364fc59086 0x3edc4044fc789a6) (w 0x38827dbc8431196 0xb4c443831d08aa 0x23ac1e186251136 0x15cc7d981c11ba6)))) (q (q (q (w 0x2dfc16688d70af2 0xc74040890e9c43 0xf6c1f088870eee 0x2ad44718dd30786) (w 0x2dfc1668e21117a 0x210c45688ef1012 0x304a3bbc8d71f6e 0x3f1447385450a92)) (q (w 0x3eec4134b7f9f6e 0x210c5bf87771827 0x2dfe2698b1e8eef 0x7026e9c4870c99) (w 0x23ac710c5730af2 0x304e4218c131f67 0xccc34884150851 0x127c073812100de))) (q (q (w 0x9f40ad86cf0e36 0xd840d78fbb104e 0x1904421886706d6 0xdae31188ca86c3) (w 0x13a438dc32f168a 0xc2428f857306c2 0x15dc2ba85430a3a 0x210c7e18c1311ce)) (q (w 0x1c6c27343618eee 0xa5c7df8b2b0946 0x150c28e8361056e 0x304c2bb85750ae6) (w 0x210c4778fc311ce 0x211438443618eee 0x147428f804f0622 0x15dc2ba81af06ce))))) (q (q (q (q (w 0xdaa1b0c3610eee 0x239c60983610a76 0xd863bb88431f86 0x150c28e82fd19ed) (w 0x115c22a88e7110e 0xd9e45e85770aea 0x3eec1b5c1c1104d 0x22f41b38a8a8e37)) (q (w 0x15e42b9871a86cf 0x211622784448e37 0x23aa38dc71b1085 0xd9c123871b1272) (w 0x210c1b088bd09a6 0xd863bb88ef115a 0x226a1b3c4b50f75 0x1dde073871b8c4a))) (q (q (w 0x239a433c0ff0239 0x15d44a54c139f86 0xd8447587bb0542 0xbf422a88589f6f) (w 0x14fc292888711c6 0x61c6f588d70a86 0x2024126819902fa 0x1ddc4e8865d052e)) (q (w 0x15d42bc8fbb104e 0x210c45683610aee 0x14964218c131f6e 0x2d2a3bbc2a11385) (w 0x22f41b0865506ce 0x15d465343618a4a 0x263c21343678aee 0x15de2bf81c08a4b)))) (q (q (q (w 0x24da42cc38b0b1d 0x1ec249bcc070742 0x10447064c13895e 0x37ae33a8bd6994f) (w 0x334135813d0265 0x794065803c84d7 0xd2416581b903ce 0x111463f85ab068a)) (q (w 0x33413586530c46 0xb4c29e8b448197 0x8742a285f283cf 0x11221a4c8a91162) (w 0x6dc1a480cb8196 0x4f4329857f0b56 0x25ec1e1837308ee 0x100c0aa84010c46))) (q (q (w 0x13ca1a4c4f309de 0x3836277840302aa 0x383409e8aed0ca5 0x16c429f83c309e6) (w 0x100c3bd87750f02 0x33f45eb84ef0802 0x100c1a4876f1916 0x25ec27783790802)) (q (w 0x1e0663f83288693 0x2bb6075827d1589 0x383603880e70241 0x3ede3b7887f103e) (w 0x14b45ca81630385 0x111463f81130652 0x16742fe85f70892 0x322c098813d0ca6)))))))))) (q (q (q (q (q (q (w 0x4bc27784f306f2 0x4f44bd8fb6827b 0xd2427981550c4e 0x14b27dbc4ef080e) (w 0x194c2fe85f70492 0x31fc066826b0226 0xde46458d8b0892 0x3d6470d8e048493)) (q (w 0x17dc127881e8bef 0x2b7c037806b0d26 0x38441d88010242 0x215c456887f0f2a) (w 0x16aa2fbc97b0f66 0x4cc32981b90c46 0x322c22480cd04d6 0x3edc20681530bee))) (q (q (w 0x13bc1b983790692 0x9242d5434989e6 0x4cc32981b90c46 0xdcc22480cd04d6) (w 0x92664584ef09e6 0x9240a9813d0819 0x13bc279837306f2 0x4f430d88b2827b)) (q (w 0x322a124c34912f6 0x186c3f688b30196 0x13cc1b982490802 0x32e1a4897b09de) (w 0x1db44498e8710f9 0x2562124c6250f62 0x39ac3c9426b8196 0x18941a4c7b11126)))) (q (q (q (w 0x13cc124815304d6 0x1db209ec13d0196 0x100444f826f1316 0x13bc09e84030c4a) (w 0x15fc6ed42498196 0x255455282490ca6 0x18943b6889f0c46 0x32c09e84010806)) (q (w 0xd02065c4ef0786 0x371209ec11f1786 0x48411f804300de 0x8bc6f942498236) (w 0x184126426b8c2e 0x20744bd881e8b57 0x18944bd87348bef 0x4400b87df0bfb))) (q (q (w 0xc5c2224bc38036 0x37ce2688f6a9b8b 0x2002735c2d31689 0x11546e24f6b92f6) (w 0x15fc34f4dc589a2 0x35dc13786530852 0x37b27ddc2d31f6f 0x2f2470f82c9170a)) (q (w 0x115400c801d0026 0x3dae7b587fe9f87 0x3f165cb897b0ecd 0x32a27bc4d109ed) (w 0x274c08d4fc9899a 0xed42fc84089f97 0xb227e6c6710cda 0x19ba7e7c111021e))))) (q (q (q (q (w 0x3d7e33d854f1ebe 0x3aa64a18ea90871 0x3f4608f80230235 0x3f4e14182751a0d) (w 0x3f565988b350db5 0x2cf249cc4d31271 0x306408d81210086 0x153c0308d549faf)) (q (w 0x3f6623d836c80c3 0x109c02180271335 0x3f6e08d81210856 0x47c02280470a41) (w 0x84c1f24fdd9642 0x43c0674fdf8422 0x3f8e16584449fc3 0x1cd27f2c8510f59))) (q (q (w 0x4827f3c4870c5a 0x1a1c3054b6796ce 0x20e2606c55b181a 0x164a7f4c83b12f6) (w 0x2b3a2c9c6e10e92 0x21443d84acf87aa 0x2b5421f4feb84fe 0xf7c3b84ad59496)) (q (w 0x83c1128d2b0be2 0x18442bb85169fdb 0x9fc121823f02ca 0x25ec31288948aef) (w 0xc740b185309fdf 0x135c70c4ff18fbe 0x18942fb4ff389b2 0x3fd631b8d9a8bef)))) (q (q (q (w 0x5c008801b0e21 0x83c60287c89fef 0x5841ed8d2b0682 0x11ac21c4c0582c6) (w 0xe246eb4ff9882e 0x16042f48f809baf 0x3ff61c68d389ff7 0x3342499c933098d)) (q (w 0x15543f14fff89a6 0x400e15087aca003 0x1e8a802c55d0e21 0x159c38850078542) (w 0x2fe66038bf8a013 0x13641bf500b92b6 0x3a6439e500d89ae 0x150c29f8d230fb2))) (q (q (w 0x58400b80110036 0xe944ad500f8a32 0x23a606d88e8a023 0x36c809c415084d) (w 0x4056194884481b7 0xca280bc3290899 0x27f421350198762 0x407625984e2a037)) (q (w 0x1fc280fc2530e9d 0x1fca810c6470c46 0x128c2d786590ce2 0xa642655023852e) (w 0x40963f387d512b6 0x176460289e92001 0x1f74812839d074a 0x177c3f986250ce2)))))) (q (q (q (q (q (w 0x264423584a30376 0x84c10c87c9052e 0x152c2f6838d1a56 0x442fe89bb07b6) (w 0x15f2602c0170036 0x40063f387d5176e 0x160439a86290fc5 0x400460287f1090e)) (q (w 0x34ac2f68219071a 0x26ec4c883db2046 0x6c00888730a96 0x2bd44ad4c05802e) (w 0x1f5471f848b0c8e 0x86423582b70fce 0x1f3257ac2bb0426 0x1c2c71d8e3f8c4e))) (q (q (w 0x1f72800c7e70faa 0x4084312872f13d2 0x6c1d583a50bda 0x40861ed80170022) (w 0x1214811c6250e69 0x2bd43f890212002 0x26ec23582bb0426 0x6c2a582b71322)) (q (w 0x2bd61ed80170022 0x4400d82530e21 0x186c3f65001802e 0x954388502195ea) (w 0x40844e187f0a04b 0x408481287cca043 0x1fb400b801b0022 0x40046024af595ea)))) (q (q (q (w 0x4400d874f15ea 0x32fc29a4af5802e 0x1c04366816c980b 0xb3c2c3890aa043) (w 0x40962a580829217 0x11ca813c6230fc5 0x1c0c38486ed1bfa 0x299402783a50622)) (q (w 0x1f9c3ea892d159e 0x1472814d02715ea 0x409a5fdc51f17f6 0x1c3c3828bfb09f6) (w 0x287c57a87e70faa 0x14fc81484e70796 0x4400d80170bfa 0x14fc81484e508f2))) (q (q (w 0x5c00d80110bfa 0x38fe0738e3ea04f 0x386c71d89151b35 0x1f542d9870b0b6a) (w 0x11e431387590fce 0x409c2d98e3f1fb6 0x6c00887e7143e 0x40147f85027802e)) (q (w 0x18943ee90270fca 0x21cc57a87d90bfa 0x401600b801b0022 0x1d3a813c70105b9) (w 0x40ae3e49029849e 0x5c00d80110f9a 0x40be6a1843aa05b 0x1c0437e87df1aca))))) (q (q (w 0x184c21882dd08a2 0x144c287848b059a 0x1f643f387d5157a 0x5c00d80110e6a) (w 0x1bf4084902e957b 0x2d3c22882dd0fbe 0x193c0c1860f0916 0x2af411d8b6514de)) (q (w 0x39c07180d50e6a 0x1f542a28581205a 0x1fc457a87d90fce 0x6c0088873200a) (w 0x55ec0d1002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(28,8043667713235424002181),(29,108312969494662),(42,127558852092039),(48,1148550411634647175),(59,70125667467947571359654023),(65,6980034645),(80,4169432591649823129647),(81,44534247596041),(101,9445872500154973249752),(108,139103723774005),(109,50583239565331),(116,9408979015306290380975),(119,468430992672219143),(121,959366237707739270),(125,810733704968315012),(139,140204444623079),(149,14462715784781162397702),(151,122060488810643),(156,1153061707239252167),(157,8043501078399339872396),(158,8191322699826899525640),(167,3468267142573356998670),(172,32040223829836485148057604),(173,161631296610310),(174,8523538463),(175,218259904036963),(181,1315079681447600132),(182,1315106069726666756),(188,98967322140813),(189,1026919682631049348),(191,1842004136921817106),(193,118761551200325),(199,105014636109975),(200,126456656355462),(217,1806001728584532012),(224,68727664902197),(225,102266259734690),(232,77078356138402034041987222),(243,486445391383535689),(248,220702222344994838),(253,8302007728900203405472),(254,860289795288826018),(267,152464114477142015958780081212700852887598),(272,837766848812695697),(280,222855202075917003446466691076),(292,25994598643619853163020308),(305,139654688333950),(307,1819488887564034066),(309,2028451431934945550567630908325894),(313,1819512527667970077),(316,68725651234845),(320,1819524076030214197),(329,633902378470208070085325897885),(339,38085074311363110877102110),(341,980486293956976729561779175490),(348,3837377684774182060077),(351,80273342496835),(356,887298196832829572),(357,896305396087570564),(366,11953868503918762827780),(367,11953940561512800755716),(368,11953940565911115702276),(371,8389001245),(372,1031448024021803156),(374,1062975419631083653),(377,1031444175731146949),(378,954875284611965060),(379,1026932878649892996),(380,1026937276696404100),(381,1026937276964839556),(392,12027664488512367419398),(393,12027736546106405347334),(394,12027736550504854511622),(403,963883583378350214),(404,1035941177416278150),(405,1035945575865442438),(420,963886878959501365),(430,14563614787),(432,876630),(435,544994385696727110),(437,810716660591591531),(438,15053020595190753755202),(440,923326993851793540),(442,9408911456361258516642),(443,932334193106534532),(445,468427692728459272),(446,986377388634980484),(447,119860593524899),(457,9445818464106941358256),(468,38387453479846891496267846),(471,572019280922140745),(473,1153045214162182304),(491,68725986926609),(494,3837359656632313847816),(498,2271892346101135253292025345753104),(502,70126220906301878401376392),(517,88255422209552704338296836),(525,13503584177088541343790),(527,4501446957881608413234),(569,52232909922324),(574,123314603042287727302688797),(582,62128917159965),(604,743153319124181090),(612,12913288357932668919838),(613,2555846082063747991168796903096350),(635,77379554463065167384281233),(638,213861857525859),(653,4095650118955552137298),(658,414377898989232148),(659,69827377684511),(660,572025877857533981),(665,8781695141207319584934),(679,1148550411634647238),(680,1121523316177813670),(683,1153060609002537133),(696,563017029469773901),(699,8560320682276428357652),(701,8523726907),(702,1819524075560099884),(711,13429734148748914294828),(712,13429788193594314162220),(713,307042076882518952194490089516),(714,9335137996365947764900),(721,119860593524904),(723,77380587431177754084917405),(724,1135039063399366828),(725,896320791733518471),(726,1135037413527748780),(737,13503521126143398363182),(738,13503584176538181550126),(739,463926292795432998),(747,1144046262788341966),(748,1080995317645164718),(749,1144046262788145326),(750,1144045712428351662),(763,139102583685172),(766,1139490979067232343),(799,100061867073621),(836,633902378470253114877692625053),(838,1751936540138848260),(839,486445941139071012),(840,1769950938648330244),(841,1787965337157812228),(842,68725315903517),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,486445941139333188),(850,3252489),(851,3318025),(852,15089760920264280948740),(853,3837386693622704341039),(854,3318029),(855,3186959),(856,14610172612438741082118),(857,3318031),(858,1148536666665377993),(860,25994340227052891329839108),(861,139104864895060),(864,3318043),(865,3350811),(867,3219749),(868,3252517),(870,3350821),(872,3252519),(874,3350823),(875,1769972931565568044),(876,1787960941393371154),(877,1783483730447679532),(878,1819486138784964626),(879,1819512527466643500),(880,1842030525603495980),(883,2271773491464582780496249394085892),(884,18611342099259593226771535723690819600),(885,14352044320389790793794),(886,14499618272979467206722),(887,14794766178158820032578),(889,307041168527758110209454997532),(890,262474119626695511910847709250),(891,80273342496875),(892,14315123807345938309124),(893,3219781),(894,3252549),(895,3318085),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(904,92368775725188),(905,224307217989731),(906,222108194734179),(907,2271892347914856037619194541916176),(909,16979419220),(910,77078319244940828349309135),(912,3252585),(915,3318109),(917,563000534983155748),(919,1026900988382969956),(921,900800198816596040),(922,954843394345042004),(923,1134987379439861884),(924,1143994578694602878),(926,1080944183911415920),(928,963850593599782998),(930,2990429),(935,100065357119620),(938,1035908187637710950),(939,1008886589873487968),(940,810728206269186100),(941,657604719426961424),(943,309519165997544756919897989124),(947,981901280825409620),(948,54429382639636),(955,69827377405983),(956,8302034751047320445073),(960,69521425955105635424600263),(967,3837377668281373466660),(982,80273342496798),(990,505136361888357663348114980996),(995,9335137996365679403184),(997,633901773527669405504108732564),(999,1148557009375518910),(1001,33852395074151213481426960),(1003,138548934582325),(1005,65289853472988666008936596),(1012,2150098844208105591415719610859524),(1015,8301940153461960220805),(1021,1117012568181407864),(1029,2576121063724932449364843182899244),(1036,119860593524918),(1044,1031443076219117701),(1050,1148541615004549255),(1058,1013431976379195590),(1064,8523317279),(1066,563012082606874641),(1068,13429734148748914237484),(1070,69822545387549),(1072,8486403092793753395252),(1074,1153061707239080118),(1075,10133602312),(1076,4612235519711716900941),(1077,119989355976491107170304004),(1079,8855473082259450224692),(1081,1116972980930379896),(1083,7583809553),(1085,8855464075059792781364),(1092,554003234286264358),(1102,2251609936497483573855380341899308),(1111,468426593351049284),(1119,468430992672546863),(1126,17614238560735380151424580822768017425),(1132,3837377677628765970468),(1138,53332018634781),(1140,14647097636781151133702),(1142,508963938873499696),(1144,55528894382125),(1151,463922444504809545),(1152,463924093772251215),(1153,1080990366620917865),(1154,5704687638),(1155,69827377741886),(1156,51682885672982),(1157,4612194975768520532041),(1158,69825297276990),(1159,69823140833611887920095368),(1160,112163407962244),(1161,53332152991775),(1162,46733271195701),(1163,1148536666665377990),(1164,68725987065933),(1165,7564052382712138514580),(1166,92367500337239),(1167,247607957346947703477347958790),(1168,572024230469492798),(1169,4899127313),(1170,562997787881807901),(1171,3837305613436785328133),(1172,69827377725500),(1173,1013428127551529110),(1174,495453140528439366),(1175,14295564412),(1176,11275305044),(1177,2150173131189928875084353894891550),(1178,64987179143083960426365063),(1179,3837386685927398170694),(1180,1148557008301646014),(1181,1044962120432017577),(1182,8560329699926144901289),(1183,1044962121573015718),(1184,1040450275608436886),(1185,69827377872990),(1186,2576143349063638848935083852873732),(1187,7933005284632488460420),(1188,47834460618772),(1189,69827377872958),(1190,8486529217774857560160),(1191,972894631259349140),(1192,1564720),(1193,1139543212245655740),(1194,16979525716),(1195,139100301197364),(1196,16979230772),(1197,262470492037476332793191841836),(1198,9408924976506190790818),(1199,16711483444),(1200,1080989267109290089),(1201,572019281996005438),(1202,574473094970082794893887996036),(1203,1153060609002676412),(1204,7969952819276588228755),(1205,8781695141206178586793),(1206,1148522920622260386),(1207,140754468438125),(1208,21103786607845476247582119300849500191),(1209,46733808001044),(1210,1144045712428294318),(1211,77380144857964063808397509),(1212,67623522172948),(1213,16979255381),(1214,8389115933),(1215,69825498578975),(1216,72846340961476933524832328),(1217,46732801359901),(1218,16711745608),(1219,563012082607030332),(1220,69827377725493),(1221,7583793169),(1222,69825498636368),(1223,45633759518740),(1224,62128917299273),(1225,68725651447861),(1226,13540387581146570522690),(1227,2271904730338006202848682145497134),(1228,8523218975),(1229,32039670540121858879045636),(1230,9371972920119112179817),(1231,262473514794756239832910438404),(1232,37783101313563761207377956),(1233,70126220757662195010773079),(1234,454914145604223049),(1235,1139514621251829917),(1236,3984965149814021595204),(1237,69827377856604),(1238,123616465476733269268643844),(1239,90713266470932),(1240,68725987065941),(1241,8412616116498780954676),(1242,454914145604149268),(1243,1080989267109322861),(1244,68723033915421),(1245,62128917282889),(1246,9445818464106941382829),(1247,16711598164),(1248,8389042224),(1249,8389115957),(1250,454914145604149301),(1251,633901471333153050184327495884),(1252,68727664943149),(1253,1237000),(1254,62128917299217),(1255,515045322516465976012119801990),(1256,1237012),(1257,98966516178965),(1258,14026547292),(1259,414377898519330836),(1260,963874786144207011),(1261,563017031214735452),(1262,810701265079681076),(1263,1026930678417760325),(1264,8855473082259047522356),(1265,563017029805252677),(1266,1040432131317489716),(1267,105011884277870),(1268,4169419070955336572998),(1269,563009331076177940),(1270,810740300292784213),(1271,68725986992181),(1272,53332018856013),(1273,544997683828957251),(1274,140203706269759),(1275,563009333223923732),(1276,572013783363952671),(1277,37783101295547712356819004),(1278,68725651431484),(1279,563000536661000252),(1280,1122324),(1281,382843355278901268),(1282,900805693085909013),(1283,92367500353631),(1284,46732801359908),(1285,515045322516465967765447049350),(1286,92368641007625),(1287,69825297104947),(1288,436895898602676292),(1289,53332622876701),(1290,1315106070867517444),(1291,563003285574426677),(1292,7896062248093343694982),(1293,1220630),(1294,572025879736918108),(1295,62128917225549),(1296,47834460635158),(1297,12214525975),(1298,14942191498763364876294),(1299,468429893160837125),(1300,563000534983155741),(1301,563000534983155732),(1302,68725986730013),(1303,3556950035),(1304,11275001879),(1305,1819482840182947858),(1306,1564732),(1307,2292174757820739162940200808988716),(1308,1564849),(1309,16913473660),(1310,16711581748),(1311,16711606324),(1312,562996686222671901),(1313,563017031214342189),(1314,1135011022027194523),(1315,495453140528291910),(1316,16711598204),(1317,4058752127208035762198),(1318,68727060471825),(1319,100066027806741),(1320,572024230469492830),(1321,562996688168656916),(1322,14362534021),(1323,6936754982421794029713),(1324,1013428677844263110),(1325,1013430327178879174),(1326,972895730301067411),(1327,9150553435095270719608),(1328,138546787311639),(1329,116554071703575),(1330,495453140528439334),(1331,9372026980913873535142),(1332,314470321470415540720478142508),(1333,4686026999605779816518),(1334,9445746396066469306528),(1335,563017031214735420),(1336,130857387212871),(1337,140754602934383),(1338,4612194982366663966756),(1339,32644834507270416788389897),(1340,463922444504735766),(1341,1013431976379195542),(1342,127558851878983),(1343,8855473099851636269140),(1344,572025877991768095),(1345,77380144830940816776732848),(1346,69824827531295),(1347,4058752127208035786790),(1348,70126220906302428157116551),(1349,1148541614534877334),(1350,4686017992406793510960),(1351,1026930674324283422),(1352,544992186539229222),(1353,1080989268317249641),(1354,810717758291107892),(1355,562996688168853533),(1356,138550680191037),(1357,1135017067729715261),(1358,1026930678418055273),(1359,76171181775500138817142804),(1360,8412670170691841892436),(1361,9298240002412830990441),(1362,8855464092651978825812),(1363,1080990369707925609),(1364,98966516506685),(1365,9445818456959444779215),(1366,1148550411231887567),(1367,8412616116501197168692),(1368,9298185943824139755625),(1369,1071984270166646953),(1370,1148550411634270377),(1371,9408924972111030050985),(1372,131400163344446),(1373,14315051745353585434628),(1374,9150319209428384751637),(1375,454914145604149277),(1376,4169432588350818648072),(1377,53332018757661),(1378,382843355748802580),(1379,69825498669118),(1380,123314603042287727034376258),(1381,4685972948162437439538),(1382,8275537589216073184804686313168962),(1383,4169459613798752854093),(1384,53332488708127),(1385,2292174755704676234238832587186220),(1386,77380660763244850986926102),(1387,572018182081609791),(1388,53332421550148),(1389,69825498669141),(1390,53332421550111),(1391,5704507411),(1392,77078171589914098054824056),(1393,1823994134915096582),(1394,1080933736537448515),(1395,572019281996062790),(1396,1144034165945630846),(1397,1639378441399312433),(1398,46733808017437),(1399,62128917282893),(1400,69825297080351),(1401,2080440327),(1403,7932996253789706584092),(1404,4685981960860727042128),(1405,76774722469722402436710526),(1406,1116962534630105183),(1407,4612231016111485501508),(1408,1135032458007085123),(1409,68725986992208),(1410,16912310332),(1411,572025879736918076),(1412,37783101295547713162223652),(1413,544996034964398118),(1414,8389484636),(1415,68725651243067),(1416,69827176046639),(1417,37782953708079374922121269),(1418,69825296998447),(1419,1220616),(1420,307042983687519092713074475052),(1421,906210496284196716207894282286),(1422,1062977070777794597),(1423,1040453574143418569),(1424,544992186538844167),(1425,3099395317541934006278),(1426,999917329072070806),(1427,1148557009375576286),(1428,58830852235300),(1429,1148557009375445182),(1430,468430990793400358),(1431,9298127387684947132540),(1432,8389361709),(1433,563007134804648013),(1434,8389361723),(1435,563007134804615245),(1436,468430992873758767),(1437,544994935452770340),(1438,262473817100029646078455365636),(1439,3837386691975651647561),(1440,468430992672825423),(1441,77380661380308928101482672),(1442,486445941273698372),(1443,139103724535895),(1444,20605184100368234123130393486312914948),(1445,17046528094),(1446,8523595835),(1448,1067443828376248418),(1449,1071984270166909129),(1450,1148550411634532553),(1451,468430992873545735),(1452,1548350),(1453,69827176439887),(1454,563007134804353069),(1455,8523849787),(1456,4501496501875354517541),(1457,37782953708079925550268453),(1458,4612172464368527114300),(1459,207993875794555024664715902980),(1460,37782769240639187515318308),(1461,8389091359),(1462,468427692459982865),(1463,1026940575633997924),(1464,1010191112170163812991679184962),(1465,77078319276465475716628670),(1466,1040449725718405270),(1467,9408924972660920205478),(1468,468429892288651341),(1469,14610330271414000951327),(1470,3221610527),(1471,9408879932815282184393),(1472,69826370846779),(1473,2069045966237253913933491984211972),(1474,65894390187793823386845316),(1475,68725181653069),(1476,2271899778577775274351287710793772),(1477,277332120402588641210264829996),(1478,1085495069048594558),(1479,1148550411634417830),(1480,8523218991),(1481,1071984270166646959),(1482,1085495069048758447),(1483,981902380337037398),(1484,74961592143371465166717048),(1485,972895730301067399),(1486,972895730502393991),(1487,631424382328659081766752018552),(1488,2576128491365168170659189658861612),(1489,50583642480708),(1490,468429891483254789),(1491,999917878961684551),(1492,70126220906306276918108296),(1493,72846304000439192561197192),(1494,38388006931716396070641746),(1495,6510313551),(1496,69825498677279),(1497,981897982156251301),(1498,1153061708514517214),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,4612194982366664065072),(1502,1148539964663324862),(1503,68725987065885),(1504,68726725271643),(1505,16980295843),(1506,1135007168165814357),(1507,37783101295547713162223684),(1508,1080983771162443888),(1509,123314603042287727168667714),(1510,7859209291242790887558),(1511,68726725247067),(1512,8389533741),(1513,8560262142083443769477),(1514,574473094970082798742581878982),(1515,9445881515601102094542),(1516,65289669010057028514799751),(1517,572025879736934462),(1518,8191327264457543311495),(1519,15053034108739421585474),(1520,69826371133471),(1521,468427692862677060),(1522,15302303844),(1523,1842000837849948164),(1524,5839069191),(1525,3154370577),(1526,68725181661213),(1527,468430992873865263),(1528,4612154448320548937801),(1529,1787957642321502212),(1530,10847153946333888954374),(1531,807168341448901064183173947460),(1532,3837386691974577856580),(1533,807170154911494033511581073480),(1534,277331515718200808123054522372),(1535,18611402971251436539972530031500501053),(1536,68726255427661),(1537,68725584339004),(1538,69822771741057691620802640),(1539,468430992672694351),(1540,313080715180081920597080500675855549800514),(1541,109958142754883),(1542,5111781311226195030889929159082153),(1543,4026900497),(1544,53331683303455),(1545,954816453692547156),(1546,1148538315999994054),(1547,2150158270771006118239077111218180),(1548,55531511914501),(1549,122608969900183),(1550,92365487071319),(1551,53332622778385),(1552,572025879736934494),(1553,1035950524204638342),(1554,4612194982366663966780),(1555,3837377677628094857224),(1556,4612194982366663966773),(1557,563012082607030325),(1558,1080989266169765993),(1559,53332488675359),(1560,62128917282833),(1561,8486475169636828758150),(1562,508963389319012425),(1563,1260136400224025753728053108804600303204999199),(1564,1035937876733272169),(1565,30225949719762040749342724),(1566,572019281593180191),(1567,1080973873006977129),(1568,53332153073695),(1569,307042983687519092713074475045),(1570,2150168177918503742550628840783876),(1571,123315045795675641727402050),(1572,3837377684775725768740),(1573,77380144848956865694474416),(1574,508966138433806372),(1575,53332488708183),(1576,68725987041367),(1577,563012082338472009),(1578,5704802357),(1579,69827377520690),(1580,68725986992195),(1581,3557007382),(1582,9445746397715669582025),(1583,9445818456959444771017),(1584,972894630990553221),(1585,15089819494550180372486),(1586,9408924968812025217169),(1587,9335137992517186986129),(1588,14227628085),(1589,1148545463832142025),(1590,69825498636355),(1591,1013428127551529120),(1592,5839020054),(1593,9445881516150522241214),(1594,5132046386948807711423298992128176),(1595,17614238560735380151456110419145769004),(1596,8707908163812835532964),(1597,68723033915428),(1598,1153061707239088283),(1599,122060287959175),(1600,72846340682231216505757705),(1601,563003285440069692),(1602,9445881516150320914622),(1603,1013429776953188487),(1604,77380144857966262831538351),(1605,123709756727450),(1606,468422194901835797),(1607,140202833830042),(1608,508967238012313617),(1609,122604070223934),(1610,72845344589573134576918664),(1611,77380661380308926490812592),(1612,1842008535035191302),(1613,77380661380308926557970608),(1614,69521425955105635424600198),(1615,1080990362527146057),(1616,100616455241791),(1617,13503584177088541343783),(1618,441403896880578610),(1619,32039744336102603521966100),(1620,2150158270771006118239079124811820),(1621,51682885648415),(1622,51682885672991),(1623,8560068465856640852101),(1624,1040457421293019305),(1625,563000534513369133),(1626,138551150149807),(1627,98964569841716),(1628,4021858626415561875526),(1629,572025879535558743),(1630,70126220897290829648175238),(1631,1076422440597127248),(1632,81917173448740),(1633,20605184100368234344513846969725632540),(1634,14026547294),(1635,14966988897),(1636,1117003217701371920),(1637,9150490364358582894712),(1638,123314344747336099095494722),(1639,454892702778163205),(1640,1148557009174143198),(1641,1153060606586691772),(1642,5839044627),(1643,56630687899667),(1644,4058752127208774099017),(1645,495452590638293065),(1646,9445818456959444754633),(1647,161631296610313),(1648,6308945939),(1649,2555846082366163931527589801771038),(1650,463918595878494230),(1651,4169432590551519699012),(1652,2292174759029812583532866251702276),(1653,572025878461669447),(1654,810717759297798196),(1655,508960090045882399),(1656,563012082741321764),(1657,1080973868241920017),(1658,901257829432703996034072281156),(1659,1148541614467629206),(1660,508963937866604583),(1661,1405100772751658089421447498136049586331402286),(1662,1040455223679312073),(1663,69826371084375),(1664,69826371051551),(1665,6107619359),(1666,30830486416546749686530052),(1667,2576128491667288936085707345477676),(1668,4464566973385440542788),(1669,5838725128),(1670,6510329933),(1671,7859069666459330330756),(1672,2150158270771006118243477641109550),(1673,1080990362929848399),(1674,8412417925680926089244),(1675,1035953270835585129),(1676,2515281262251981731506388558430236),(1677,1071983720276877513),(1678,262463237744553761983627837444),(1679,423372451913834515),(1680,490279570148915054280358805576),(1681,1035953269560516713),(1682,1071983720276615337),(1683,21763099804354644795244548),(1684,3910970977696532979718),(1685,4169459613798484222000),(1686,1008926177124515936),(1687,77380587593335931865243849),(1688,262470492037476332790507159556),(1689,999917878961954963),(1690,454910296508039221),(1691,116558701961237),(1692,2150173130585465956269840052797468),(1693,4686022496006420889679),(1694,572004986935435337),(1695,5838725140),(1696,262470492295739760873408970758),(1697,119687567288493311217205314),(1698,13503521126143398363185),(1699,68725181423645),(1700,734156016010969188),(1701,92367500582999),(1702,7969952820925856006277),(1703,69824827506719),(1704,1071983718196240553),(1705,572025877991931983),(1706,1148550411634647206),(1707,2150187986168168849249794175631432),(1708,4169459613798215843917),(1709,21104030036374498170841165133007650847),(1710,46732801130504),(1711,309519165997544756919495245870),(1712,10773348928149528936452),(1713,52231030431764),(1714,1842020080779714564),(1715,62126568210477),(1716,207993875794555023565875388422),(1717,1035941177416278183),(1718,2515281263158786803703400460992540),(1719,391858252457172999),(1720,1035937873579024485),(1721,1450046),(1722,119989097659022580941733892),(1723,46733808074805),(1724,3394583752918373408805),(1725,12839492374438441771036),(1726,11275001876),(1727,68726724976693),(1728,10847153946334090280966),(1729,468429893160902701),(1730,11275329623),(1731,68723637919792),(1732,1842030525804879918),(1733,8486502191785355886792),(1734,2535563670948496279326199804018734),(1735,100616454529047),(1736,1319612968828518444),(1737,32038674276312695781498884),(1738,68726725238869),(1739,508967238012370989),(1740,1652879341253935148),(1741,279808000370424893023302664236),(1742,17047027799),(1743,69827377856572),(1744,257522661627167865631523520516),(1745,4058752127208505663561),(1746,68727664844845),(1747,279807395833728110513388732462),(1748,454910297112125460),(1749,454910297112125493),(1750,68723436593188),(1751,11275001864),(1752,3837377684776531107913),(1753,92365285679189),(1754,207994783005536658841307095046),(1755,21103644603738431038246131261432184836),(1756,1819482839713095684),(1757,68725584339012),(1758,563005484866117705),(1759,572013783632502857),(1760,12818817077),(1761,277331515939669825596911108140),(1762,123709488226505),(1763,46733271146532),(1764,1035953272043544681),(1765,2271810634803806764752605657825289),(1766,108307734503444),(1767,140754468831293),(1768,8389492795),(1769,563017030140862524),(1770,3689691127350883926025),(1771,468425493705203782),(1772,1157565307067269232),(1773,508966138500743185),(1774,15089756444153316786180),(1775,53332488593477),(1776,4612176961917619044372),(1777,98961885397015),(1778,19949416080169151068422148),(1779,55528894341140),(1780,8560226109437932765193),(1781,77078356133924276428062926),(1782,72846304040972138493558980),(1783,161085299392611),(1784,631425892895669301145259712660),(1785,9445746394417134690505),(1786,1044962120432017543),(1787,7181320242),(1788,9408924972109151125670),(1789,4169450606598088679495),(1790,1842018981268070406),(1791,572019281391763503),(1792,13429788191944442880044),(1793,119688268305299409180672066),(1794,1783483730783207455),(1795,2028451434957481429006789376000004),(1796,125906161991732),(1797,631425892858636198657391329308),(1798,46734143561745),(1799,1116958684795887703),(1800,9482765963555997745204),(1801,10810242428942808555524),(1802,1157564204669861984),(1803,54407786769205916978675764),(1804,981897982156111924),(1805,3557138452),(1806,1135026966690889852),(1807,1035947774888738918),(1808,8389484597),(1809,70126220757662192326295574),(1810,98961750999061),(1811,1117015860944035927),(1812,368677),(1813,1148548761762783375),(1814,1085493417432424617),(1815,572024230469156911),(1816,92365487046743),(1817,100067638419477),(1818,594280436612474541299710418996),(1819,10847153946333888954391),(1820,68726725247029),(1821,1819512527668027438),(1822,139650057035828),(1823,139099160354837),(1824,810717760304373812),(1825,67623992074276),(1826,1044962119425269831),(1827,14905541237437054664757),(1828,92369446740029),(1829,810700165568127028),(1830,1135006070466060309),(1831,119860593524766),(1832,1008905279020638229),(1833,468430992873914404),(1834,1080962874132307989),(1835,906210496653181138926179958844),(1836,9445872506199065510045),(1837,69827176136751),(1838,77380144848953015792959657),(1839,2150158270771006118244576347389983),(1840,1476534279),(1841,1085469776657326242),(1842,567036991036003969187728384052),(1843,596747854320938922644857962632),(1844,46732801196053),(1845,3984965150914137202761),(1846,572019282331631663),(1847,136347965653055),(1848,1116962534965837911),(1849,1116962534630088791),(1850,20605184107795874617124120365495451668),(1851,1085495069048692902),(1852,9150598490336890331256),(1853,9335137992516784357521),(1854,37783101313563761207640132),(1855,508966138500743213),(1856,463924093772226582),(1857,4564059680513210906810829341589556),(1858,508966138500735024),(1859,47833655009297),(1860,1144050653183541335),(1861,8597119579990615269518),(1862,50583374045252),(1863,9335128966624020021405),(1864,572004986935435334),(1865,572013783364026447),(1866,136347495620631),(1867,1148557008704381135),(1868,1085493418036633764),(1869,9408956494009484279928),(1870,810727102663262217),(1871,68008718906355283084607510),(1872,31435797993673398306627605),(1873,68726724927508),(1874,109407715909714),(1875,574469467639149535459931775058),(1876,574473999819390250738065793106),(1877,77077839584549018143350918),(1878,1035953269896061033),(1879,1116958684124717109),(1880,3136216737647807332357),(1881,1008876143908749399),(1882,138546787311636),(1883,1134975281657454645),(1884,3837386691973973352455),(1885,21103786620225480697436294949256937516),(1886,2535563671855448907461402672087084),(1887,3726688205987186515988),(1888,16617074155171688346047988177509171206),(1889,262463237929012188374643032068),(1890,9445818456959042035872),(1891,77380144848956864352297136),(1892,74961813071883310419484692),(1893,100061397295157),(1894,1008906380478423093),(1895,262474421489161483201370275844),(1896,572019281995980887),(1897,4169459613798484017169),(1898,2400521),(1899,508966138500743215),(1900,572019281996005407),(1901,720662261975318589),(1902,32988905766917),(1903,168798831488399070400004514319924462108700),(1904,495453140528324615),(1905,51683154124822),(1906,3874271165776117669908),(1907,1121515616441466952),(1908,9150666049822886010953),(1909,8855464099249048592480),(1910,8781695141206782714022),(1911,139104864895076),(1912,981897982156275784),(1913,1080930438069674014),(1914,8855473082812024692841),(1915,77380587593332631719747760),(1916,9335137999111840972962),(1917,122060489056413),(1918,77078356138405333248000157),(1919,314473646016437503046470615084),(1920,38387564205351728073662512),(1921,1819516378978697269),(1922,9335083938325132976273),(1923,1148538315932745878),(1924,4899110929),(1925,4169459613796068098093),(1926,311994441502579288907440308268),(1927,8855464069012478828596),(1928,92369446412309),(1929,70125372288514438923477063),(1930,1026930677478531177),(1931,1842034377115516977),(1932,8486529193585601749044),(1933,1080990367828877417),(1934,125351037165588),(1935,29139474219027),(1936,122106193763037307189280812),(1937,122106193763037307189305397),(1938,262473816140686350512724017158),(1939,51682885648391),(1940,1819524075560075308),(1941,16711483476),(1942,77682892794679635771441302),(1943,32989308690452),(1944,7859159740101682143365),(1945,16979230750),(1946,100616454447133),(1947,4169419074803425943564),(1948,1026935627428962436),(1949,9372026963314640625769),(1950,70125999545369695016329352),(1951,64381941429492603098791988),(1952,74961259836229473207877752),(1953,123151745474580),(1954,4464621033075992297545),(1955,116556756082772),(1956,69825095983126),(1957,14942191498762626605060),(1958,6308945987),(1959,12214853719),(1960,92368641335345),(1961,3837287601237500936200),(1962,1076480171736342663),(1963,92367499993117),(1964,4161183773),(1965,1139537160501665897),(1966,1026887242675462247),(1967,42374031015687956116926990357118828678),(1968,1117002668415320073),(1969,3557007368),(1970,77078356138405332241367197),(1971,657599221734236180),(1972,671116617820700759),(1973,139102583947432),(1974,9445746397715535356105),(1975,11275509847),(1976,11953981098307493601284),(1977,53331481927709),(1978,468430992874152015),(1979,67707889638215354966122592),(1980,8892393620597372223599),(1981,906210496653181138927253831743),(1982,906210496284201217057668710449),(1983,572017632124198943),(1984,802216581217963559589350285382),(1985,1026887242541228062),(1986,1080973873946501225),(1987,1080973869852729374),(1988,8855337961076086874140),(1989,4685945929314257821783),(1990,9371981927318366920809),(1991,8486403092796035375156),(1992,54981420294173),(1993,11275329596),(1994,1463717712080592900),(1995,468430990323638319),(1996,8560262142083443753095),(1997,56631157776391),(1998,1144014922008477748),(1999,468430991934431263),(2000,10883907802547263520774),(2001,12684615711),(2002,126455179427892),(2003,8781695141207252517064),(2004,1026930677142986857),(2005,33853833920188962826453008),(2006,4612194980717128228937),(2007,1148541614467653830),(2008,1148550411634614494),(2009,16912310325),(2010,9445881505702342918306),(2011,633901768509583003671410941972),(2012,9445746397715199402129),(2013,633901768509583003671746486292),(2014,1040449724912836774),(2015,1080922741421121609),(2016,631419546256445733528854118550),(2017,4564081967666118052877509807964262),(2018,9335034403677772824780),(2019,9445881507353757933719),(2020,9445872500154771898583),(2021,98966516178966),(2022,77077286141691661699842238),(2023,7932987261437885997188),(2024,180229),(2025,2576175536713622981926657091674158),(2026,1783494179029745710),(2027,3911164657772029132820),(2028,1010196854899879905402200621122),(2029,3911124121526622322708),(2030,4464580496830585651207),(2031,2150158271677774314972788484874287),(2032,968374535534575763),(2033,67103352950414751847989380),(2034,657599221734563900),(2035,54709280390386419569008733),(2036,139102583947446),(2037,954832948380205109),(2038,554650638950702930466108670025),(2039,139103254085719),(2040,1044962120633180246),(2041,9408843898519966613556),(2042,2535605767862373051751216791896108),(2043,1376419),(2044,51133398310982),(2045,53836269410296945255788731606604759089),(2046,2211045119104011747347490360803356),(2047,1148557009174143191),(2048,16711606435),(2049,657599221734563903),(2050,1139547056106250337),(2051,10939785279),(2052,8892380092751898787972),(2053,1182081070102560481626322915097160767322308652),(2054,1148540514956050595),(2055,923327541929648231),(2056,2150170653798176453410861072367660),(2057,50583239294995),(2058,569520428339951009103414362246),(2059,69521425950597087591841926),(2060,1035942826683719814),(2061,563000536660934676),(2062,436899746759172127),(2063,1121489225746792580),(2064,1463724857429893124),(2065,1139490979067232340),(2066,544997683157966921),(2067,15052921508301967499268),(2068,815244451085598852),(2069,815241152550715524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd257ac47b179d 0x4400d80e70c52 0x18ac3e64b4f802e 0x2af43f18b4f179f) (w 0x1844322823e957b 0x4400d90288c8b 0x37043ac4b4f802e 0x3fc3a78b4f049a)) (q (w 0x1fc455e81630236 0x5c00d8011200a 0x1a3c6674abd9fee 0x400455e4b4f82d2) (w 0x5c008801b0e9e 0x3fde2698a7a957b 0x4400d80172055 0xde42669014a003))) (q (q (w 0x30961668c24a00b 0x294e24a89fd14a5 0x1d3a80ac4230c9d 0x40ae08d82b71b1e) (w 0x1c42816c8510f45 0x6c3a7502f849e 0x2862818c0170022 0x1fc413f9031146a)) (q (w 0x4480087590bfa 0x5c219801b02c6 0x105c25b8f269433 0x37c06a84990d32) (w 0x3c9e39380e301ce 0x40aa818c15d0f45 0x58c00b80110036 0xaec10e875aa057)))) (q (q (q (w 0x24e46f8829702a6 0x9fc13e87f10f0a 0x39c07e902b04de 0x134c80087590fba) (w 0x6c0088a190e82 0x37c655e87e1002e 0x54c27884030fb5 0x1d6c06880df0f0a)) (q (w 0x113c269898b2056 0x6dc14a8abd0fc2 0x18943f8827f037e 0x1d6450c87411be2) (w 0x6c00880172002 0x37c6022811c852b 0x3d2a819c96f0a19 0x46c7e8811f01aa))) (q (q (w 0x1d3c140824d01fe 0x6ec0b18733055e 0x1fcc3f387d5037e 0x448008759052a) (w 0x273a0dfc0170036 0x100c040815318de 0x83c3c2875b0f92 0x26641508f5910ee)) (q (w 0x1d0455e87e10376 0x1d6414a87f31432 0x5c00d80112002 0x1d620dfc7a3037e) (w 0x1c440738295a052 0x1cd467b80ff0236 0x6fc16584d3108a 0x1e164828294855f))))) (q (q (q (q (w 0x1d3c138824f0eb1 0x13941e5847912b6 0x3fc22684a309ce 0xafc37b8a1f0f0a) (w 0x84c10c82b70596 0xabc69682bb0e22 0x6fc1be837106ee 0x26443994785a046)) (q (w 0x113422584a308a2 0x1cd24e7c1bf0596 0x11344e784a31362 0xabc69687370596) (w 0x6fc1be837106ee 0x1e144e187369433 0x2af681787588f0b 0x1cd23c2c74f0f0a))) (q (q (w 0x2f2a637c45313de 0x161c3244bcb95ba 0xa743708bca9e97 0x3f9c5e887ad0532) (w 0x34b43c282bf0dee 0xabc1be837106ee 0x1cdc3168735037e 0x286c2184bcb8c4e)) (q (w 0x1cd40df82c91fcf 0xb2c22580ff13de 0xdc41bb82af1a5a 0x2f2c3ac81bf06fa) (w 0x2864220866ca003 0x34b48008c6f0d16 0xdf41b88377055e 0x1e1414b85df037e)))) (q (q (q (w 0x28663208bcb0eb2 0x3fc31289050e69 0x2f2c3ac8a190e6e 0x139c56e8a369433) (w 0x34843884a379c36 0x1cd40738a3698df 0x34b415f86f7139e 0xdf41b88377055e)) (q (w 0xa642518bcb0eb2 0x286422687ad053a 0xabe3c281bf0596 0x19843aa85af1aa1) (w 0x1c440df82cb12c6 0x273e248890a8f0b 0x1cd408d80e71579 0x1eb425a8d2d089e))) (q (q (w 0x128c2268fe301fe 0xdc41bb82cb06fa 0x1d3c1578739037e 0x286480187849433) (w 0xabe3a782af0e72 0x1e1606b80e50d31 0x14c429582070bb5 0x28de3828bfa9433)) (q (w 0x39c6b14abd8e1e 0x3f740818d269797 0x354627d81210236 0x86c800c4ab12b5) (w 0x17cc273847b042a 0x8561f08c3107ae 0x7cc245847b2001 0x17b42f984e909ce)))))) (q (q (q (q (q (w 0x349c06a8d508437 0x2d147ee8a271646 0xf54487875509f6 0x20416582c90786) (w 0x16046bf82150eb6 0x2e5c2a285fd0e6e 0x3bc437b82bf055e 0x6fc1b8837706fa)) (q (w 0x2d7410d42158e22 0xafc37b82150be6 0x1cdc2c085451afe 0xddc1578b970bfa) (w 0x8560df837d06e2 0x290c14381671c85 0x21cc10a8d2c8437 0xdf4778845f08b6))) (q (q (w 0x10740df837106ee 0xabc7b38b96842b 0x6fc1be837106ee 0x1cbc10a843101a2) (w 0x8560df82c90c52 0x20c29f8d210e9d 0x2dbc30e88731647 0x2e5c39a87110596)) (q (w 0xdc41be82af042a 0x18ba618c1bf06ee 0xdc41be82af1f8a 0x34b2317c1bf06ee) (w 0x13fc317846113de 0x1cd41198ef11862 0xabc10a8fc50e6e 0x6fc1bb837106fa)))) (q (q (q (w 0x2e5c1658b228c5f 0xdc41bb837d055e 0x85439a8711037e 0x204526875a9647) (w 0x2c8c3fd856906aa 0x8547e287370c5e 0xabc16582c90e22 0xdc41bb837d1de2)) (q (w 0x14e40414215837e 0x1c4410a82948ad3 0x144c11d8b64842b 0x2e5a14ac2d31b52) (w 0xdc41bb82af0106 0x8542a381bf06fa 0x1cd2317c61d0e5e 0x18be3178b238c3e))) (q (q (w 0x28a2618cc2f0f59 0x16c466c4a298512 0x366c5e08f9a9a43 0x13ec5d282d11b42) (w 0x35fc1828b4519b6 0x61c2b74d518b02 0x702800c5350a56 0xf1c109895b0c6e)) (q (w 0x16bc2f685ef07a6 0x1d3c6a887552002 0x1cbc2c0821b1afe 0x177c31686290eb2) (w 0xcb416582bf0dee 0x1cdc2a580830e6a 0xddc1578b970bfa 0x21cc0df837d06e2))))) (q (q (q (q (w 0x31fa10ac2150c5e 0x133463f421b89a2 0x3546307843c8bfb 0x36d608f8db50241) (w 0x41c3148a211141 0x32a801c2fd1166 0x16dc4a140cb8cea 0xa2c325502391da)) (q (w 0x2692145c6e11abe 0x1a42814c6490c1e 0x22fc355502f81aa 0x22fc5f746ab89f6) (w 0x3b540394bef89f6 0x3b56002800302d6 0x745e480130c5d 0x13e426783f5190e))) (q (q (w 0x118433c84f30766 0x236646c84248c5f 0x36825e4cbef12b5 0x13a2643c06f00d6) (w 0x40d61e88da18916 0xede05b83b70159 0x29ba81bc4ab087d 0x1ac57950398c22)) (q (w 0x12c08f4af38d26 0x43c57d503b80d6 0x29661918a5895f7 0x23f281ec4cd0891) (w 0x73415e503f8c4a 0xa24121504183ae 0x398410f504381be 0x1b5c34c86e50212)))) (q (q (q (w 0xaf415b81ef0dbe 0x4fc5228142a08b 0x29161c182e0827f 0x13ba76fc3c71dbd) (w 0x2352823c3ef0d06 0xb3412185770a12 0x39c04189490a6e 0xc746f6504984fe)) (q (w 0x7240e38242a097 0x3bbe30d8eeea09b 0x2d0a827c23b1ce9 0x3f1c5454b438cf6) (w 0x121c5c384e89f8f 0x41462cf8ec6970f 0x414e2cb85610c15 0x1e9a82ac0810ec5))) (q (q (w 0xc5c0095057896a 0xfc470c4b85970a 0x83404d505987fa 0x416e5738824841b) (w 0x2af650f8b411579 0x3bda51bca370db5 0x415c2734ef787fe 0xfbc1fd8e18a0bb)) (q (w 0x4440878758a0bf 0xc5c18e8bd6a0c3 0x19e4831c4d3088a 0x1264324506588aa) (w 0xa94151828b1abe 0xdb437789330e4a 0xc2419f50678c6a 0x37ce6f98e18a0d3))))))) (q (q (q (q (q (q (w 0x161454681c71899 0x41b61928b9aa0d7 0x41be2c085391689 0x416e17e831d20b5) (w 0x132a838c487185d 0x29f421c50738796 0xfdc5414a7d9286 0x33f41718e18a0eb)) (q (w 0x3c6283bca592096 0x41de22790770c52 0x41dc83cc629155d 0x2eac032811ea0ef) (w 0x128c662894101fe 0x2abc43d8f19163e 0x114483c4bab8c52 0x18a443d4bab9756))) (q (q (w 0x2eae5d5882120ee 0x112283bcb1512b5 0x1e0460a50799fe6 0x41ee15089068f03) (w 0x83283ec4a30f4e 0x1ac349420d8782 0x20aa840c06f20ff 0xbda841c81b0a96)) (q (w 0x10c41c8834d0c52 0x153c0308326869b 0x421e34a8788a10b 0x245a844d05709c5) (w 0x18a441149178762 0x2074846c5812117 0x424630f882ca11f 0xbf44308c15103d)))) (q (q (q (w 0x84c6948520a127 0xa0c3068d510086 0x2cd432483410be6 0x425629f88270c9e) (w 0x305483c805f2031 0x14648499095103e 0x423c1e18af91062 0x2be61b9881b0a7e)) (q (w 0x113c40f88612129 0xf0c40d840915f2 0x177c1b98379103a 0x208257cd08f0a32) (w 0x14fc57c89d51d06 0x2074848908f0786 0x1d8c2c08dda93ab 0xf0c31484031046))) (q (q (w 0x8645f34af98a7e 0x30d42f9802d06da 0x16046268b4517e2 0x209c40b882309f6) (w 0x206c29f84690786 0x187c416862915f2 0x3b546934ddb903a 0x3f7401682191b6a)) (q (w 0x13ec59d8b450be6 0x205c31488230b02 0x187c416853f0786 0x274204832d103a) (w 0x177c1bc8373081e 0x27546ed8821091e 0x103c4ac882e881f 0x9bc7988aa8881f))))) (q (q (q (q (w 0xb345b28aa902a6 0x3341be8a1b0862 0x113c53d85fd01fe 0x2c7c2c08409081a) (w 0x18a47f9882308ee 0xdcc1bc87cd1756 0x19468549d58bbe 0x32d40ed809b015a)) (q (w 0x21c79880f5027e 0x33ea65ac7a7001a 0x399441185811dae 0x1fd421e84bf102a) (w 0x2c5b5841919c2 0x205c0838d3f1fa2 0x32d43ac803f104e 0x4dc09781530f4e))) (q (q (w 0x102432a84690786 0x207c1b98379081a 0x177c4ac882f13aa 0x102640e840f104a) (w 0x19c42d7908d0bd9 0x10243c4897d052e 0x20744ac882f0786 0x12544e9901a8813)) (q (w 0x1fd2207c137050a 0x274c7ed44198ace 0x3fcc5da49d5904e 0x14dc49d8814996b) (w 0x3c642fb831d0fea 0x33ee3118a3d105a 0x3f226edcbe10f4d 0x17dc4108e1108aa)))) (q (q (q (w 0x3a0e82b88209ccb 0x267a6edc3a31bb5 0x1944e54ed78056 0x1e2424489d49e63) (w 0x154c103853093ab 0x81e2eb85db063a 0x3a0a2ebc4450bed 0x128c2fb85d708aa)) (q (w 0x188c41185f720b6 0x66c12d45d799da 0x176e0278d288337 0x33b65a9855d0fe9) (w 0x16bc5a9819b0a69 0x177c2eb886f063a 0x17da0cdca3d0bee 0x9643fa855d127a))) (q (q (w 0x3f3c40a45d7947a 0x1bec2c182dc927b 0x2b7c3518c4d0a22 0x3f7469380731daa) (w 0x1e9c27d811f1fa2 0x208c07f832d102e 0x28f441685d7104a 0x87410c862319f6)) (q (w 0x1b7c57186f285bb 0x46c7ee825f1b06 0xb7415d82bd17de 0x3fc2eb882509f6) (w 0x208c67d8827102e 0x190451e882d0c46 0x16bc676882485bb 0x16146c185ef09f6)))))) (q (q (q (q (q (w 0x11f447689d48baf 0x205c37086f3026e 0x1e9a676ca1f104e 0x2dd440e8ced053a) (w 0x24e441085d704be 0xb7415e82bb052e 0x188c411819b1062 0x3a0e32085f719f6)) (q (w 0x11f440e84a31649 0x2fbc37086f319da 0x20842eb8e83104a 0xaf414b825f1272) (w 0x208c41388170576 0x66c41882dd0bee 0x175e3208cfb0c46 0x5f42f184b9034d))) (q (q (w 0x209427d8521125a 0x11341a582fd063a 0x208c67d8ff320f2 0x17dc0cd88310c46) (w 0x1fd4040820f05ba 0x2d121a5c21d0ec6 0x266c55e82db0bc6 0x99413086190826)) (q (w 0x3f744ea81370de6 0x209c40b84fb1682 0x208c19685f70866 0x33ec3118625103a) (w 0x8643208a3d105a 0x2d4a132c5d70426 0x243c2268cd30cc6 0x37aa25cc31d0aba)))) (q (q (q (w 0x994410866389a6 0xe041fc84b9104a 0xb742fb834b06de 0x2042ef819b1062) (w 0x175c10e87630fea 0x11e472f426584de 0x139c27287a70796 0x287c41388170946)) (q (w 0x16bc49688248697 0x113433882fd063a 0xa5c49c88210696 0x8641098265056e) (w 0x188c4118cfb0bae 0xb74312881d0bee 0xe6a0cdc19b1062 0x384462f4265811e))) (q (q (w 0x66c41585f71042 0x1e24509895685bb 0x254094814a8697 0x56c71b800507f3) (w 0x1b441a581370a42 0x16fc377870f0d7e 0x24b45a08af11a1a 0x205c26f84db08d2)) (q (w 0xc5c17e8cfb104e 0x208c18e882509f6 0x128c3d387630c46 0x194a18bc6550bee) (w 0x2e141a5c59b1f46 0x1f3418b8e111cca 0x17dc3d3819b1056 0x34bc2d7892c862f))))) (q (q (q (q (w 0x188c4118cfb0ace 0x17dc18e882505fa 0x19cc3fa819b1056 0x3fcc0cd882b1062) (w 0xc5e2fb83171062 0x2b1c53482170571 0xa845788d0d09ce 0x7dc5938831096a)) (q (w 0x24b45a085210b5e 0x33ec1968827102e 0x13ec17e819b1056 0x188c411831d104a) (w 0x1e9c2fb831705ba 0x18145a881a68573 0x1fd42b382290102 0x24b429085af02fa))) (q (q (w 0x209427d82fd19f6 0x188c41185f7063a 0x66c41582b9080a 0xc5e42887a68573) (w 0x38442cd865304de 0x39946f9819b1056 0x208422a819b1c22 0x134c16e44b98bee)) (q (w 0x17dc41084b91062 0x113407f8fca85bb 0x12e62fb82b912b2 0x38643298efb1df1) (w 0x12e43e689a712ce 0x19cc5958b270416 0x12e60cd882b1062 0x8045098e590f11)))) (q (q (q (w 0x19cc3e6860b1a5e 0x66c415859b07ee 0x106416e8625103a 0x20c425c84a31fe6) (w 0x12e60cd882b0bee 0x189440e90571425 0x33d421444db85ba 0x1e46fe8353059a)) (q (w 0x415c16e45d7807e 0x6a458d8d828d7f 0x84410b428d851a 0x1bc43a5828d057a) (w 0x2d3437586ed07ca 0x139c108cddb09ce 0xcb4413881715b6 0x207426d86bf0702))) (q (q (w 0x188c4118cfb0c4a 0x12e416e819b0c82 0x12145bc9088851b 0x188c67d82dd1046) (w 0x1afc509821089b7 0xcb4413881720ba 0xb74234819b1046 0x136c320862319f6)) (q (w 0x12e41468e1912b2 0xa3620c8bd28423 0x20c220cc5cf164d 0x20ac10884190d7e) (w 0xfe46fe44b98336 0xb3467a842901ae 0x1fd42b3807f06a6 0xf9437586c30e7e)))))))) (q (q (q (q (q (q (q (w 0x34345098adb199a 0x1d6457884e509ce 0x3fc0878111103a 0x2054222844d08a2) (w 0x106441884b90f4e 0xcb42fb8827102e 0x1904311882319f6 0xfac1ce82dd0572)) (q (w 0xfe60cd882b0422 0x1d6403f803906a5 0x167432887bc8073 0x4b473186050c12) (w 0x19458b800f1fc2 0xe400782fb06a6 0x1fd42b385d702ae 0xf94375809d0e7e))) (q (q (w 0x284c56d8ccd0f12 0x209c40b8451103a 0xae4411832d0f9a 0xe741bc836f09be) (w 0xefc0cd882b07d6 0x33ec2728d0d09ce 0x17dc26c88310c46 0xb7432084a30422)) (q (w 0x2e7414687588073 0xfac15c803914ba 0x17dc1fc819b1056 0x2c9a01cc8150422) (w 0x28420cdc5cf09b2 0x3dec32f4211859e 0x196c1d3833c851b 0x13ba15cc4b1078a)))) (q (q (q (w 0x13845fb43a7a0be 0x1c143a585c30cb6 0xefe15c870f0dda 0x12c41f5c3c509c5) (w 0x4104714851287f3 0x3944cd84248833 0x205c6da8b6c8973 0x113226dc071007e)) (q (w 0x112a2e1c05b00b2 0x2b1c83b45d7864a 0xaec15b81c915e2 0x209c1e284b50542) (w 0x25fc25a8d0d102e 0x11445ce88148ca3 0x12a44ad46bf9036 0x1bbe07a8f3e8d87))) (q (q (w 0x112c12689e51ad5 0x241c14b88151f9e 0x134470c82f105c6 0x10c425187cd099a) (w 0x144a378c625105e 0x163432587bd839e 0x24645ad847b12b6 0x7e43d382a309ca)) (q (w 0x1bc441089071286 0xb3441788230c6a 0x128c21886250c52 0x20b45d58827102e) (w 0x2d141df46f1947a 0x206c4ad89910b1a 0x2d6c27282eb08f6 0x24647e782a50546))))) (q (q (q (q (w 0x208c40a8635120e 0x18a41668449105e 0x209c40b84310c4a 0x1bc45d584330f9a) (w 0xefe25a8a3d105a 0x1e9a4abc2290fe9 0xdf21dfc821077e 0x2e141758477019a)) (q (w 0x54c554831692ff 0x1c41e1876309e2 0x25fc40d833f067a 0xb342248c7f05fa) (w 0x18944178431088a 0x20b45d587cd077e 0x24f218bc6f1147a 0x11243e6843105e2))) (q (q (w 0x1e9a18bc3170de2 0x41f422443bf8ca2 0x2a42328c625105e 0x3fc50d417d82fa) (w 0x386218bc3170ca2 0x29ea328c4cd09a2 0x24f608d86f181fe 0xaea4ead07f0e1d)) (q (w 0xefc40d49e58392 0xc5c227882108a2 0x10c4171897e862f 0x2c9435f84450dde) (w 0xefe3e6832d08a2 0x47a508ccbf0ce1 0x420408f4abd9ad2 0xb8c3778430962f)))) (q (q (q (w 0x1afe40d86bf08a2 0xe43c4848f105d 0x20847f9881b0d7e 0x2c6e18b883109a6) (w 0x3632593cc0d0fe9 0x2dac15d82bd053a 0x20ac55a88149657 0x2c6c25187f51322)) (q (w 0xc5c41884d31042 0x2d765ae8bc896a3 0x208c17985970735 0x2cac5a8882516ba) (w 0xf0c1e28763011a 0x20ac5b584e7183e 0x28f44168bab1322 0x205c247847b0f12))) (q (q (w 0x135c26c84a3104e 0x134c41083810f4e 0x2c6c18b88311fe6 0x2c6e312882e85e7) (w 0x19ec1d342f385e6 0xbcc18b8831089e 0x16c4ab80b0874f 0x44440a495780ae)) (q (w 0x1d8c4ab8b51889a 0x187c4168bab16da 0x80c296495785e6 0x167c2fd826d0386) (w 0x2c9a101c39b0282 0x9bc10782030732 0x2dcc14b82b70576 0x10b419485c9176a)))))) (q (q (q (q (q (w 0xc5c4188449089a 0x1bbc1df864106de 0x1f34179861f1636 0xdd2101c373074e) (w 0x26c089820d036a 0x8a4058800b0172 0x1fd4032806b011a 0x248c7e8811f0ec6)) (q (w 0x205c10180ff0236 0xdbc18b8831083a 0x1f3417986bf026e 0xffc74e813c8407) (w 0x2eac35f82030786 0x80e179861f105a 0xff42f6868b14e5 0x32fc33443998786))) (q (q (w 0x20ac410868b07b6 0x2c9e0a984f094e7 0x1d8c1cc8a73089e 0x80c415858110aa) (w 0x2eac18b88310d7e 0xbcc30f882d0c82 0x80e31488231636 0x2d941ccc2cd1fcd)) (q (w 0xe9c07f882b0b02 0x123c410844f1516 0xc5c41887891552 0x187c41683731756) (w 0x2f2631488231636 0x1904415858114e5 0x8a42e180b094e7 0x255c6da80650fea)))) (q (q (q (w 0x1d8c0468a7307fe 0x31fc227882109b6 0x4dc35f8203007e 0x2c6c31488231792) (w 0xc5c418841d102e 0xbcc30f882d1756 0x2dac5ae8b2a8407 0x209427d87a71682)) (q (w 0x2eac4138817064a 0x11ec245861f105a 0x2c226dc2f316a2 0xdd44b6820d1f9a) (w 0x21c01e816f0226 0x8a400580b90eb2 0x1d8c3fa806500d6 0x46c4918fd1023e))) (q (q (w 0x4dc3e6881701fe 0x65412645c39036 0xf40b7881512da 0x2c05c8759010e) (w 0x1d8c3fa806500d6 0x205c08d8923023e 0x4dc18b8831083a 0x1f3417983bf1036)) (q (w 0x6561e28c108017 0x40408286930e1e 0x206c41388170016 0x2e943d382f3077e) (w 0x10b42e1844d05fa 0xc5c418841d085e 0x2eac1df881b0406 0x122c179861f105a))))) (q (q (q (q (w 0x2e41084db08f6 0xef404d820d1c55 0x1fd41e182290162 0xc43b182fd067a) (w 0xb3417b803716da 0x1bbc0058431088a 0x80c18b883109b6 0x2eac1df881b1042)) (q (w 0x13fc179861f105a 0xef64ae83748017 0x1894417800b2115 0x31fc65a90048017) (w 0x2c22783a70cf6 0xefc10183171062 0x3a7c278400b85e6 0x102440d844f0de2))) (q (q (w 0x187c41683bf1756 0xbcc20e800b1056 0x26a1d3c3171062 0x29cc58d44098412) (w 0xe9c26dc6291046 0x187c4168bab0016 0xefc40d83171062 0x2c26d43a785e6)) (q (w 0x206c18b88311756 0xbcc30f882d077e 0x7ec07f8e9e8017 0x2c2278a8b108a) (w 0xc5c41883a71c32 0xbcc1df881b0406 0x7ee5698b2a8017 0x1e24410848f1635)))) (q (q (q (w 0x17a441543a78016 0x19ec19e8b6505ce 0xa5c218866d059a 0x20bc554897d1436) (w 0x2eac31480cb1046 0x2c3c4861f105a 0xbf42278a8b01fe 0x20c417983a7108a)) (q (w 0x420438744db862e 0x47c24b848301a6 0xeec7ff882f0236 0x205c26d8e19073a) (w 0x2c3c48203104e 0x2a2c07f82f3108a 0xe9c22783171062 0x206c4bf8fe68017))) (q (q (w 0x211410187cd0016 0x2a2c07f82f318fe 0xe9c22783171062 0xadc2d789f48017) (w 0xefc4118aa9125a 0x20bc18b88310c52 0x2eac58f88250072 0xbac7e78b748407)) (q (w 0xe9e2a38c9085e7 0x29c05283d90109 0x1a4c3568095010b 0xa7414c8e050dbe) (w 0x3f7468e4095843a 0xbd2052c4fb1672 0x36a201bc037072e 0xe5e16985810d3e))))))) (q (q (q (q (q (q (w 0x24da1dfc0e3205d 0x76c0fe44db873e 0x306c12641fd84d2 0x9a62ad81870a5e) (w 0x2ef22e1c5191811 0xe6a35fc3270772 0x3b0a044c2f10112 0x1a4a377c101020a)) (q (w 0x1a5a378c101020a 0x126a49bc29d0532 0x214a24dc4a106be 0x37d2250c8750c4a) (w 0x82c12649578642 0x1f0a0c5c18b1726 0x257647e820b82ba 0x1faa39ec2150e79))) (q (q (w 0x400c3e0497f837e 0x286e7888a5293eb 0x29ce24a82852035 0x18ac0c6855104b5) (w 0x11922a8c73d1962 0x2b4e19283210c52 0x207c45a8a410f29 0x29043c84b399126)) (q (w 0x22c2520c87d111e 0x227c47a879d124a 0x154430e8ad2924b 0x30fc40745518e7a) (w 0x2074041881e95a7 0x22844bd88b296a3 0x5e60bc839a96bb 0x96e315861d04b5)))) (q (q (q (w 0x2e4e41790871039 0x24945dec54b1fd9 0x249659c8b931482 0x290644f89d3153d) (w 0x2a6c502826b1035 0x29045de884f10fa 0x246c27789250c2e 0x27d428b81db0722)) (q (w 0x4d42d28171034e 0x25b415486670cca 0x18a407e8623049a 0x155469282530b5e) (w 0xc8402b805f04b6 0x25fc31584ff064a 0x1cf400c818d007e 0xb4c4d440578aa2))) (q (q (w 0xeac2358996826b 0x197c32e81f30bc6 0xe343208b05056a 0x9fc49486350382) (w 0xb8c1fb8358831b 0x7bc1c3895a83b7 0x2cd415e82b70c9e 0x2bfc41742b59662)) (q (w 0x3d1a2a8c8231056 0xe344ca45a58c4a 0x18d4494864b1cae 0xeac31a864d08d6) (w 0x301248dc94b120e 0x184c21e82fd065e 0x1f22492c5130a1e 0x26563f28b8d0ab6))))) (q (q (q (q (w 0x6fc3f585591719 0x281633d84ee93eb 0x1f32520c4d30802 0x2a7e4e18a9b8c5a) (w 0x2a6a59cc6250fe2 0x2e4e51a8a9b84fe 0x317259cc2971671 0x19ec5dec40109a6)) (q (w 0x30160df87eb1793 0x3026041862b1a45 0x18ac3f18d230149 0xe847ed80d701ca) (w 0x121c4d88b03170e 0x1d0460287e10576 0x9fc14187cd1812 0x5c008801b04ea))) (q (q (w 0x27d43f287e70faa 0x1f7414b8a350caa 0x2b7c0524c099672 0x9c415d87a3144e) (w 0x189c3e68de72056 0x3d6c31187e309f6 0x1f7460487f11c7e 0x19544fa87e51672)) (q (w 0x2ce63f387d5052e 0x1f343f18fa91f75 0x38fc3ec86270c46 0x1fac33986250fba) (w 0x150c6a44c09837e 0x2652606c1bf0a92 0x26560df87eb0caa 0x31765488ca31259)))) (q (q (q (w 0x121c84083e70685 0x3c246d4842b082a 0x1d2c62e83091bfa 0x1c3c1b686ed0e32) (w 0x2ccc6de84fb17f2 0x101c7dc4ca385a6 0x32fe0738bce996b 0x31925e7c993179d)) (q (w 0x334e2698c6582a6 0x7c5e784870fc2 0x32fc7848a730eb6 0x1fac00b80110036) (w 0x30344ca8ca30fc6 0x19543ea87e7037e 0x6fe3ec8c090fe2 0xa5c0df8a9f0fb9))) (q (q (w 0x1f720dfcc090fe2 0x6fc3ef80831726 0x1f6460487f1181a 0x31da0dfc6551672) (w 0x343427284e708f6 0x1e1420a8da88fab 0x1bc36286cb0d1a 0x12e421547df80d6)) (q (w 0x1f8e0ad85228973 0xaea0d6c1ad02b5 0x148c0d686db03ea 0x152c41385e90bc2) (w 0x2820d6cd950b12 0x6b4050cfd50426 0x1b4c349854b104e 0x39406b88170f0a)))))) (q (q (q (q (q (w 0xdb41e380a0835b 0x242c2a58827035a 0x39406b86931bfa 0x84c6c941ad902e) (w 0x36a42c280291332 0x183c31e850d1892 0x207416988270c1a 0x61c53847e7862e)) (q (w 0x16bc2f287f513d2 0x1f9c32e886f1332 0x152c18b881d0bbe 0x17dc26f82dd1036) (w 0xaea16ec2a1105e 0x164c2f645e5996e 0x10923f3c35b078e 0x256c16783d31ab2))) (q (q (w 0x84c3fa8e350fce 0x18d431d85e50432 0x205c413860f0c7a 0x208c18b881d0bbe) (w 0x26ac1c38cb8859f 0x7e44a143879bae 0x2e344bf45e5920e 0x32e26780ca8fcf)) (q (w 0x412a2afc55f20e9 0x152461347eb88aa 0x164e2b985929217 0x2e2a4cac5411a41) (w 0xdfc7e14a738aea 0x2e2e17f90369673 0x21aa46cc2d311b1 0x35478f486b9e9a)))) (q (q (q (w 0x2e4e1c28cc2971b 0x3f7a030c0611ebd 0x3f520d7c217035e 0x179c7fd4217961a) (w 0x2f3e7a68ce88bcf 0x3eda613c53b1fb9 0x2ca44b84c7781ce 0xad658682b492e3)) (q (w 0x26a052c53b0149 0x2be05b80af03fe 0x7fe447854311bd 0x234a594cf830f71) (w 0x2d0a651c8df0a76 0x150c4204cb98802 0x14fc46f4cbf906e 0x4746ea8a209987))) (q (q (w 0x252420884270712 0x33b677987b899d3 0x267a67aca2319d1 0x33a44848003074a) (w 0x37342bb4ce99442 0x20c29b80e719f7 0x348631587f49a3b 0x30b44bd88111a3a)) (q (w 0x14dc67d4d498106 0x15fc58e4cfb8106 0xb342118e390e56 0x330c47a442384fe) (w 0x25ec3158aa2963b 0x393475a4cc38106 0x33a2661c97b1986 0xe24284826b0212))))) (q (q (q (q (w 0x2c14121823f1292 0x9fc07389931806 0x25ec196808318aa 0x352478785099986) (w 0x18ac40a4cc38106 0x352451082fd1962 0x20a674ccc30a12 0x20c67489e11dea)) (q (w 0x330a674c5091a92 0x33a408387a70c56 0x133c7d845098a12 0x2d0c0c98d549987) (w 0x39c27f8cf48327 0x2d0c05c874e9687 0x18ac0c48187102a 0x12f47544b4382ea))) (q (q (w 0x212c42189d71c06 0x25ec419881501ce 0x33a604185370822 0x3b04126861113cd) (w 0x288462a80ff0212 0x28846f180e70822 0xbf416585af0172 0x33a46588d2512ae)) (q (w 0x177c2a687210a6e 0x1464196808309fe 0x33d682488fc93cf 0x2d0c4f38d499062) (w 0x5840b281750326 0x1004041853712f6 0x35220c9c62b0a12 0x20624f3c97b156e)))) (q (q (q (w 0x279c4268c6b1986 0x3a6431580830a6e 0x1bb24f3c5090326 0x18d423485711d22) (w 0xc6442588431032 0x20cc208897b05fa 0xb340cc890e8633 0xc6407384011292)) (q (w 0x3a644f3862b102a 0x177c2a6873b0326 0xcb404184ff0a12 0xb416f41938a32) (w 0x212c31a89490ae2 0x2054073819319d2 0x1cec37d872112f6 0x13fc28485df0a9a))) (q (q (w 0x18ac28c832d0106 0x363c510419393ce 0x298451043199296 0x15364bd8cb105fa) (w 0x349417e85af0632 0x64c65881870df7 0x5e474c419393ce 0x64c40841798b2e)) (q (w 0x2c3476b472192f6 0x1fd239dc425084e 0xdaa487ce2519f6 0x1304487436b8ae6) (w 0x1044315872114fa 0x1c860c980830a6e 0xc05f899f1291 0x99c1308e56921f))))))))) (q (q (q (q (q (q (q (q (w 0x99e5a58d5684c3 0x300c6ca8bff1745 0x279e208835f08fe 0x6400982cb0a9d) (w 0x204a530cae9003a 0x20c29b8a6118d6 0x1c844fa81930a12 0xb94315817894fb)) (q (w 0x64c284840114fa 0x5e4661881282f3 0x5e628481930e42 0x64e4268a850f51) (w 0x2b7c16686930555 0x47c032806d06a6 0x1e2c63287a90eca 0x20c29b84110d2a))) (q (q (w 0x212c28488330802 0x288417e884312f6 0x2884185830f099e 0x288c0bc88410326) (w 0x16646b98c4a8327 0x9840bf472192da 0x1d2c30c8d1d121e 0x1c3c376870b02be)) (q (w 0x18d42b88d5306da 0x104446b886311c2 0x13fc28485df065a 0x1e9a0bfc46902f2) (w 0x130468e87a5049e 0x146c4a142618326 0x104404182610a37 0x41247ce417f82fe)))) (q (q (q (w 0x5fc409819304c3 0xe240138c3a82ff 0x10a409081030212 0x1044070811b084e) (w 0x25ec0bf895c94fb 0xa5c0df872082ff 0x5fc33d84cf0cda 0x142404185370326)) (q (w 0xb947168fb482ff 0x1fc433485cf1c3a 0x3a640ce855e8327 0x64c26a8e1d0e43) (w 0x12dc7c541938cf6 0x2ade1278e4c950b 0x2a1455b8e931ce9 0x137c0c988fd14fa))) (q (q (w 0x13fc284832d0822 0x204443a88eb02fe 0x25ec041817911be 0x20520c9c97b1096) (w 0x3a640b98e3319f6 0x142433d884c94fb 0x213464b8818950b 0x20c29b855f02fe)) (q (w 0x19ba55bca850a12 0x20642e784d512a2 0x29f4284817f109a 0x64c2848ab7041e) (w 0x303a53ec7f7150a 0x3d3c53e4a858506 0x128c65687b894fb 0x3a6470f4ab782f2))))) (q (q (q (q (w 0x3ed44de81770b9e 0x19ec55b8d1d104a 0x20c29b87e511c2 0x5fc0bc85090802) (w 0x168a0bbca7d0326 0x173c11381d91d32 0x10042cc89bd1896 0xdfc0df8c8483b3)) (q (w 0x14dc0ec8fb5201e 0x204c13081928fcb 0x6641264ab794fa 0x308c164811506a6) (w 0x20d41bf801d0026 0x14dc200872109aa 0x6fc4b641158fca 0x66408a8db28333))) (q (q (w 0x2adc0ec87e50946 0x5e428485370866 0x20c0bb8a7d02fe 0x19ec1308812822b) (w 0x29f40c98509022a 0x57468e87a6822b 0x64c08a8a7d049e 0x4560c981151a96)) (q (w 0x252408e82cd1bd1 0x288417e80830a6e 0x5e629b8f1282ef 0x37f46828f5d06d9) (w 0x11fc248811f008e 0x35c0bc82cd084a 0xb0c1d2817701ca 0xcb42088a211212)))) (q (q (q (w 0x45465185090802 0xdb20bcc08312f6 0x40c6b28de51bee 0x15e40d881c10212) (w 0x5fe6b2836d0ae6 0x36544f385071745 0x2ca20c9c08308fe 0x20c08a8179020e)) (q (w 0x7042c6857c82f3 0x1cea0d8c635031a 0x247413341d9975a 0x64c31a8d530ae2) (w 0x15e64bb89c68a0f 0x367c0e082750db9 0x371c51946dd8c6a 0x191c2c781cd03a6))) (q (q (w 0x1cfc30c890f0dba 0x380c375870b02be 0x18d42b881d91196 0x20c20881931aa6) (w 0x2fc061817682bf 0x141c40840bf9466 0x177c196841112f6 0x19540bc85190a12)) (q (w 0xbf449d87a882ef 0x2524072817f1442 0x30046a986190a02 0x20c29b84c10822) (w 0x35144a5417f8c6a 0x1d2c0d8857d017e 0xcb40c986ed0e16 0x369460084111aa6)))))) (q (q (q (q (q (w 0x93c1b540bf8c6a 0x18d40bf80bf1086 0x300428c8d5304ce 0x104419686550326) (w 0x300413384c10f56 0xcb420881931aa6 0x146428484010bbe 0x82c0bb865502f2)) (q (w 0x217c0af40bf92f6 0xcb44bd80bf11a6 0x146408a85090bbe 0x25b431f40bf82f2) (w 0x19ec5da866b0946 0x2fc4fa85090b92 0x2fc426411582f2 0x57e40988fd04c2))) (q (q (w 0x45605f897b022a 0x2fe05f897b02bd 0x2fc2e4867b1379 0x14242008179022a) (w 0x2dba05fc0830a6e 0xfec7788a610a92 0x172466189bd07de 0x6dc33d86550a6e)) (q (w 0x69c0c8866c822b 0x340098031099e 0x182c1f783fb05ea 0x89c2cc8e2d02e2) (w 0x14dc08a8c391b92 0x30343ec40318cf6 0x9fc1278f8e822b 0xfec829820f057a)))) (q (q (q (w 0x30e46e488df1c3e 0x9a40308f1482bf 0x93c40d40618b92 0x414c10782bd04fe) (w 0x150c4478ef107f6 0x18461c8dc902be 0x3ed40cc84d5099e 0x195408a897b0866)) (q (w 0x20c05f80310cf6 0x32fc0414061883a 0x421454e415f817e 0x2fc21984d502be) (w 0x13ba0afc0610106 0x3ec465f417788ca 0x2fc041806102be 0x54006805680c3))) (q (q (w 0xdcc1b78cb1197a 0x223c2a588f482bf 0x351c315908282f3 0x57c7c2417f9526) (w 0x18c456985370866 0x2fc0308f1b1526 0x3a94658415f8106 0x2b4c5498f1b1f0a)) (q (w 0x2fc03086310822 0x54c20641918106 0x93433284f302ee 0x32f402f83bb08ca) (w 0x5de65881871a4a 0x3e120d8c0130e79 0x128c0bf8f8902ee 0x3c6c0bc815f0322))))) (q (q (q (q (w 0x10cc0308ad31526 0x14dc318897b083a 0x1862030c0bf0106 0x3e120afcdf70dea) (w 0x2b4c29b8433197a 0x5de04186311e36 0x62475484c11f0d 0x3c6c0bc8f3b02ee)) (q (w 0x1044318897b15a6 0xc620bbc0830a6e 0x32c469282fd0b5e 0x3504631894882ff) (w 0x5fc421883706da 0x3aa42b88d53096e 0x184404185370822 0x212a0bfcc55045e))) (q (q (w 0xfc4bd817f0a9a 0x25ec67a417f8312 0x76637d8cb08323 0x34f475484b70e15) (w 0x18d42b886190e2a 0x20cc41b884b1086 0x25ec0c8817f03b2 0x146404185370822)) (q (w 0x2fc030818909fe 0x20bc54a8ea882ff 0x624315817f1062 0x20c29b841112f6) (w 0x20246a0417f80c2 0x18ac40d41918ffa 0x57c117819083b3 0x252421382c108fe)))) (q (q (q (w 0x15c427f803f0a32 0x25ec4088d530c6a 0xdb20c8cd210822 0x186425b8237160a) (w 0x318c3a98713051a 0x354c690819118aa 0x177c20886350ae2 0xfc28c806102ee)) (q (w 0x2fc0bf881109fe 0x1840bf881312f6 0x6462608a8e82ff 0x2ac44ce81891d52) (w 0x10444bd817f1e2a 0x18405f80830a6e 0x64c0c8826682ff 0x15c428c81770bbe))) (q (q (w 0x1844ce8d530c6a 0x2fc4bd80831562 0x30c6a041898822 0xcc423f8a2102be) (w 0x15c42088949084e 0xa32061c0830a92 0x57e3a9836d096e 0x217c0af8dfd0185)) (q (w 0x354c0c485491196 0x2ac431a85710822 0x1464041899d12f6 0x2fc03081770bbe) (w 0xc1c0848a208323 0x1ea20c4c1890322 0x20c29b8433197a 0x35bc3d2817f017e))))))) (q (q (q (q (q (q (w 0x13043d741918822 0x354c2b8826704c3 0x64444889e70c6a 0x1840bb85df0822) (w 0x62427f8519017e 0x37f467d81d88323 0x18d46a9857106da 0x221c427889113ce)) (q (w 0x1840bb85df0822 0x2fc0c8818909fe 0x202465e884283b3 0x252416080c284cf) (w 0x30e2088d530c6a 0x32f44198dfd02bd 0x99c06180e71a42 0x20c28c85370866))) (q (q (w 0x18d42b884111aa6 0x5fc03081770bbe 0x76405f81910312 0x204c65e884c82bf) (w 0x20c29b843302be 0x57e0bf8061017e 0x10cc4088cbd1095 0x5fc0418537017e)) (q (w 0x30a0afc97b02be 0x3e3c0738ca70212 0x235c4318cbf049e 0x25ec0ff8c390a86) (w 0x2fc041815f1f1a 0x98428d40c380c2 0x3e340ff80c3110a 0x104405f806102be)))) (q (q (q (w 0x26aa030c08312f6 0x18d46af828b0932 0x2fe375871f06da 0x30e31b846b0c99) (w 0x225a0afc4d30889 0xf444f8417792f6 0x2442cf839a82ff 0x6f42ec83748123)) (q (w 0x43c80b41898372 0x130c3584191802a 0x5340a4806b2102 0x21dc08f8adf03e2) (w 0x50a0a6c9990542 0x19d427941438522 0x134c63f41d989a6 0x9861fe8e1e83e3))) (q (q (w 0x25ec133c6251131 0x53407f903c84d3 0x1ee4201888510c6 0x133464584f10246) (w 0x7644708e7b11b6 0x5360a9897b1156 0xe6a130c3f104c1 0x109446482cd0b42)) (q (w 0x18ec6898d6d134a 0x218c32f8661121a 0xa841c0864111ae 0xf8c2f9428b910a) (w 0x256c6d387190432 0x18ec2dc8d130dda 0x218c5a6865f0cc2 0x236c04e84df11ae))))) (q (q (q (q (w 0xcb447087b90542 0xa2c78288c9154e 0xe04046867f11ba 0x128c2688e1f0f72) (w 0x53413084f109f2 0x137c73d81d911c2 0x25ec4558153026e 0x4dc14587b8829b)) (q (w 0x164c2f641d9811a 0x84c10c857b0517 0xf1c4768d1305a6 0x50c4124307915e) (w 0x3f6a0a1c0d101ce 0x76418384731ada 0x236c64f866311c2 0x4dc26f88d710c6))) (q (q (w 0xdbc22a88850c82 0x54c04681430702 0x22ac0a6845711ba 0x2144470414392f6) (w 0x259c269826f0f72 0x22ac0a1868118ce 0x420436d414392f6 0x3e9407382710242)) (q (w 0x2b7c1098219100e 0x235c431899910a2 0x23843dc81d991b6 0x134463384f50cea) (w 0x54c13081431c3e 0x22ac0a68455110a 0x764470414392f6 0x133463387b90cc6)))) (q (q (q (w 0x1154442814306f2 0x50e4bd88ab029a 0x5361f884d109e1 0x22aa0a1c14304cd) (w 0x8744cc41d984d2 0x1ee2134c8db04c3 0xc1e47088db04c2 0x50c3ba896704d1)) (q (w 0x134c47087b91f46 0x2664470426983b2 0x236c331821d0633 0x9a427783fb0f72) (w 0x7640a1877506de 0x245c1f7830684d3 0x9a470f84d109de 0x7640a187751f92))) (q (q (w 0x87433a831884d3 0x1dd4134868111b6 0x2092134c7b90286 0x226444286271c1a) (w 0x9a40ec8455089e 0x33aa0a1c1430eea 0xe247a54269874a 0xe8c1d08942860f)) (q (w 0xcc6088824c8633 0x7d60fa81f90a45 0xdae1a08a45067d 0x3f1a1f1c0ff1209) (w 0x41a2206c67908ae 0x2fe4387899b2102 0x22d2280c413082a 0x18447c45078416)))))) (q (q (q (q (q (w 0x350c75345099476 0x9c2428693111e 0x40c08480650676 0xb3408d8121084e) (w 0x104443a88eb1292 0x10cc20e84630a6e 0xcee28488c50106 0x1341cf84791691)) (q (w 0x3434273890909ca 0x104443a88eb0872 0x118e0728509118a 0x47c51083371705) (w 0x20c2088d65135a 0x118c25584a516e2 0x23ac19d80e501ae 0x1424462841110ea))) (q (q (w 0xcdc12a8a3c866f 0x11f219bc8111d6e 0x15ec51b433b9a86 0x11f629d8b4488c7) (w 0x10ac6d4838d1335 0x124438b450985a6 0x424440e447f88fe 0xdb45648da08a37)) (q (w 0x153662384ab094a 0x15c662e8bef1b31 0x209417e86291046 0x128c1d08b1f088a) (w 0x13a45988b3509ca 0xc5c228851b1756 0x206c40e88270016 0x167e18289dc8a37)))) (q (q (q (w 0x1bb48408f530681 0x168620d874b0e9a 0x176670c832914b5 0xb9a332c67b19b9) (w 0x1bac55d467f843a 0x1de19080768d63 0xd0a36ecebd0971 0x10c237ac2d1166e)) (q (w 0xbf44f442f185e2 0x34476d46fb94b6 0x1c56259895a8e27 0x139a38fcbe90d39) (w 0x1cee2558721878a 0xada3ecd0411b3d 0x3ef440f47e59552 0x73c5f94835830e))) (q (q (w 0x29d40728d3b1c06 0xe5c2c08a1d14de 0xb4c40b88270c6a 0x20b461e882105ba) (w 0xb3c32e42dd947a 0x208c69285af0542 0x420c40d882b05ba 0x207c18b881d106a)) (q (w 0x28f441688311c7a 0x156c55942dd8f4e 0x38443069032906b 0x197455789b304de) (w 0x20bc01c885117c2 0x20b427f82a11296 0x20d42d787a7147a 0x20d62ef8317103a))))) (q (q (q (q (w 0x188c4178cb71295 0x20d44118d250b5e 0x20c471e881f05ba 0xc6438b42dd8fea) (w 0x20d614f86968e2f 0x344554815314ad 0x33bc69f882f1042 0x232e137881f0bee)) (q (w 0x17dc4928581105d 0x11c6a848d7903e 0x38148228a6f0d26 0x208c0a087e51552) (w 0x69c0b881e303c2 0x7142ae8817104e 0x3f445b5811f00ca 0x242640f8039105e))) (q (q (w 0x3814487c0670d25 0x83c11282bb0ec6 0x1e9c08f8fd11212 0x3fc08780c9019a) (w 0x7140c38817104e 0x10469349098172 0x5040918149013e 0x46c0f181e101a2)) (q (w 0x83c0d387e51fa2 0x378c08f82bb00ca 0x15741968817103e 0x27e14b8039105e) (w 0x1e9c04f831d1f81 0xb7405c8909049a 0x255a04fc55d030e 0x1b7440e41238aba)))) (q (q (q (w 0x19c0fc83d90746 0x17bc2f982cd05d6 0xf415d811f1ba2 0x205c413811b01a2) (w 0xaea0a0c039105e 0x16040a080ff1942 0x20ac176882310f6 0x1d8c10781dd03be)) (q (w 0x1fc65781a71cce 0x27c091875902de 0x61c3e681b9038a 0x20b401c882f0aba) (w 0x10fc40f409f947a 0x25ac251844305fa 0x157412680ff06ea 0x1f3404f896d030e))) (q (q (w 0x3ef452a412385ba 0x27c4b68187049a 0x48a0a0c2dd0f9a 0x20720b7c2dd0b92) (w 0x32c417e8a210c52 0x25b40c3824d01fe 0x6e616e87cd013e 0x83c10e9055034d)) (q (w 0x16040a085ef02f6 0x16bc0dc882310f6 0x20bc2ae81870246 0x27c51e882d0072) (w 0xaba091c16f1056 0x207c088810f0282 0x9340b7882b0246 0xb743e6809f12da)))))))) (q (q (q (q (q (w 0x26ec410409f830e 0x1e2474f800b0247 0x1e1457180ad103a 0x84c0d386df006a) (w 0x205c413820f0432 0x160449c882e806b 0xd469585ef1042 0x175410681c304ba)) (q (w 0x46c00687cd0b5e 0xd608f806b00ca 0xd41ba8c1b12d5 0x93407f89230ec6) (w 0x61c16e87cd12da 0xa9a01ac09f1036 0x7e412f8141828a 0xe9c4c580a70576))) (q (q (w 0xf7c4918071043a 0xd40e28caf0ec6 0x61c16e8655104e 0x50201ac09f1036) (w 0xaec0fc825f03aa 0xe9c4c580a9014e 0xf7c4918071043a 0x16141e385f2814f)) (q (w 0x1d34702829d0b8a 0x209c3d386f10576 0xb7432a8519102e 0x24e2054c09f1036) (w 0x20842c0882f12a2 0xb740548d2b0bde 0x932054c09f1036 0x61c3e681e912da)))) (q (q (q (w 0x50616e819f0346 0x144c4d9833916cd 0x21c0a0857f0bda 0x5ac13782730f12) (w 0x1a6470286c5056e 0x41408086f10d1a 0x206c0538763102e 0x209c16e8655013e)) (q (w 0x84c10c80ff006a 0x20ac41180210152 0xeac1d6814e828b 0x1b6c70285c5056e) (w 0x1e9c37881450e9a 0x209c05482190426 0xb7432a8519102e 0x2a6411882b0042))) (q (q (w 0x48e0058ff70245 0x144c2bf8b590281 0x26cc010816b1c0a 0x47c56f90810fbe) (w 0x20744e98087102e 0xd43d3811b0246 0x20ac05387630152 0x195404f881b1046)) (q (w 0x26cc20c882705ba 0x27c40d8123103a 0x516411882b05ba 0xaf42f981cf14ed) (w 0x25a0a7c2190b0a 0x347c1098149115e 0x24dc34682bb017a 0x12a45a4416f8d5e))))) (q (q (q (q (w 0xf6c274899117c6 0x160c41789391042 0x1b140b5851314ea 0x46c40b882702de) (w 0x208c08f814f00d6 0x38143f2882e82df 0x1e2406990810c4a 0x26cc01e881d010e)) (q (w 0x3440a7816f059a 0x91c3d3811b023e 0x67c0d280a9028a 0x1d8c40b8021006a) (w 0x206c411882b014e 0x209c16e8655013e 0x1c241cf8314806b 0x4646fe833f0686))) (q (q (w 0x1f7c309840a807b 0x2a60908da900de 0x391201ec1050079 0x15fc2f48d090282) (w 0x66404582bb0a26 0xadc13789d30ec6 0x10cc01e816f052e 0x26cc05480e50a32)) (q (w 0x4184091881d102e 0x195441180a7006a 0x27c40d82dd104e 0x50651e882d1056) (w 0x1f7c0a0814f02d5 0x2a4072803d023e 0x208c2198519102e 0x4184091881d1366)))) (q (q (w 0xb7440d882b006a 0xb7455a87a7013e 0xf6830824c806b 0x2b7c15d90811c09) (w 0x3fc2c487a7023e 0x69c107824d0bde 0x209c01e817500f6 0x18a440e8555102e)) (w 0x34942d78c910ec6 0x195401a84ff1c2e 0x206c28c818705ba 0x3d813e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,968391029953372212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,631422266118165427859403776105),(26,571997214854487930260658389044),(27,116561655931021),(28,139101711269940),(29,108312969494662),(30,4685768990091157332216735213617204),(42,127558852092039),(43,42374010715946587046437488984683856004),(48,123703179010133),(59,70126220906302428157190279),(65,6980034645),(66,5435965562736259444524163438542852),(68,8707822583874506072197),(72,8892267504963593543837),(74,153825243458003363206049343902041046581252),(79,8523301086196309237812),(80,980486294215325734282193502288),(81,44534247596041),(82,20106723626711015559700079660293570564),(83,4649088471613594738705),(84,257522056684579659256925945876),(87,62871743399174749788635270),(95,1416267480067650652310865052586768851905495086),(97,68725852823612),(101,1148557008301678808),(108,139103723774005),(109,50583239565331),(116,9408979015306290380975),(119,468430992672219143),(121,959366237707739270),(125,810733704968315012),(138,900809544128471145),(139,140204444623079),(149,14462715784781162397702),(151,122060488810643),(154,3984965149814021595209),(156,1153061707239252167),(157,8043501078399339872396),(158,8191322699826899525640),(159,76168968238295280820322444),(161,1139537164662710374),(166,8302007728900203085969),(172,32040223829836485148057604),(173,161631296610310),(174,8523538463),(175,1148541614534877382),(181,1315079681447600132),(182,1315106069726666756),(187,1139536064278200407),(188,9298239987019668201577),(190,752167665137393734),(191,53332018831433),(193,118761551200325),(196,631421964071223004234954236066),(197,1044962119425319062),(198,4686036000755170132021),(199,105014636109975),(200,69521425950597087592112275),(201,4612190471619271630920),(202,53331616145439),(204,1148522920622260345),(205,1148557009375387855),(214,2007237229158082155545468071184823135835955206),(215,18611342099260499994968271632409772081),(216,8855419053362740609158),(217,1806001728584532012),(223,140200551669881),(224,68727664902197),(225,102266259734690),(232,77078356138402034041987222),(236,139103657705574),(237,72846340893926240267346056),(243,486445391383535689),(248,1148541614534877319),(250,468430990793498671),(253,20771479608895015190356224149467529247),(254,105016045478050),(255,9298194951023394496617),(257,549710365064731426262889316404),(259,76775645059170552631640265),(261,138546988941399),(262,16040190086),(264,436895898602676297),(266,80273342496881),(267,217711691661358),(269,1013428677844263047),(272,837766848812695697),(280,222855202075917003446466691076),(292,25994598643619853163020308),(301,1876136),(304,69826571919377),(305,139654688333950),(306,8707800064226497896581),(307,139103656788052),(308,69827377619015),(309,2028451431934945550567630908325894),(313,1819512527667970077),(316,68725651234845),(320,1819524076030214197),(325,20605326119329653072569700807524859948),(326,110621398517234025747955790),(329,633902378470208070085325897885),(330,309517654655852341341196984373),(339,38085074311363110877102110),(341,980486293956976729561779175490),(346,37782326469235226186367036),(348,38387896246746154290192452),(351,80273342496835),(356,887298196832829572),(357,896305396087570564),(359,35726714513373884415895066603759935540),(366,1144041311227510836),(367,11953940561512800755716),(368,11953940565911115702276),(371,8389001245),(372,1031448024021803156),(376,972894631258914949),(377,69823399142073764716929186),(378,954875284611965060),(379,1026932878649892996),(380,1026937276696404100),(381,1026937276964839556),(387,563017031214538821),(392,12027664488512367419398),(393,12027736546106405347334),(394,12027736550504854511622),(395,968391029953650740),(396,69827377635407),(403,963883583378350214),(404,1035941177416278150),(405,1035945575865442438),(408,968378385771577479),(411,138546787311701),(413,8276203600957061104902096953032733),(420,963886878959501365),(421,9445872508949924667423),(422,7969952821472054550660),(430,14563614787),(432,876630),(435,544994385696727110),(437,802216581217963555740656402436),(438,15053020595190753755202),(440,923326993851793540),(442,9408911456361258516642),(443,932334193106534532),(445,468427692728459272),(446,986377388634980484),(447,119860593524899),(451,4686036001855420047430),(457,9445818464106941358256),(459,37783101295547712356818964),(460,118761550553110),(468,38387453479846891496267846),(471,572019280922140745),(473,1153045214162182304),(475,7637744768020833730696),(478,77077913330977522031362210),(479,1769950940997263366),(491,68725986926609),(494,3837359656632313847816),(497,10134134837),(498,2271892346101135253292025345753104),(501,436900847076106313),(502,70126220906301878401376392),(508,572010485164662857),(516,113262516625542),(517,88255422209552704338296836),(518,1148554809278390455),(519,98964435804189),(525,13503584177088541343790),(527,4501446957881608413234),(529,70126146709430938404036629),(561,172881721430971722681350956225606820675628),(569,52232909922324),(574,544994935452770372),(575,20771459326487225480858085001590751248),(582,62128917159965),(589,12839492374438441811996),(592,8322187331),(604,32039928803546090068017158),(612,12913288357932668919838),(613,2555846082063747991168796903096350),(621,468430991934496847),(635,77379554463065167384281233),(638,213861857525859),(640,144297005627753963531376739884114643533828),(643,138552827437180),(644,2211045120614873819911350741155844),(653,532368623166786651437090275380),(658,414377898989232148),(659,69827377684511),(660,572025877857533981),(665,8781695141207319584934),(678,123315045795675641727344706),(679,1148550411634647238),(680,623994323761534548371153911860),(683,1153060609002537133),(687,9445818459157327061168),(692,508963389520404565),(696,171522419773481582771305854493759403147308),(699,8560320682276428357652),(700,633901471333153050184327495877),(701,8523726907),(702,1819524075560099884),(711,13429734148748914294828),(712,13429788193594314162220),(713,37480722248663321169739820),(714,9335137996365947764900),(719,6641291790629210759220),(720,1405099412452998472800808536927540671334957074),(721,119860593524904),(722,139096744452180),(723,77380587431177754084917405),(724,1135039063399366828),(725,896320791733518471),(726,1135037413527748780),(737,20937612818534210775861838628795260994),(739,463926292795432998),(747,1040450275608019079),(748,38219868955832237306895808844723699764),(749,3911029531088892821543),(750,1144045712428351662),(754,69827377741871),(755,6571810230749138735093132105924657),(763,139102583685172),(766,1013430327178879111),(791,9408961005855583051936),(799,100061867073621),(802,563017579627978772),(808,8302039254097393516596),(817,77078356133924276428005582),(818,9408924968812025651401),(831,68727060275217),(836,633902378470253114877692625053),(838,1751936540138848260),(839,486445941139071012),(840,1769950938648330244),(841,1787965337157812228),(842,68725315903517),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,486445941139333188),(850,3252489),(851,3318025),(852,15089760920264280948740),(853,468430992873848879),(854,3318029),(856,2150158272584468679683760567369732),(857,3318031),(858,1148536666665377993),(860,25994340227052891329839108),(861,139104864895060),(863,9408803357876647608454),(864,3318043),(865,17614238573113873849913672600012554271),(867,3219749),(868,3252517),(870,3350821),(872,3252519),(874,3350823),(875,1769972931565568044),(876,1787960941393371154),(877,1783483730447679532),(879,1819512527466643500),(880,1842030525603495980),(883,2271773491464582780496249394085892),(884,18611342099259593226771535723690819600),(885,14352044320389790793794),(886,14499618272979467206722),(887,32038969473756370651242500),(888,1787965338030366724),(889,307041168527758110209454997532),(890,4612154448319139618824),(891,80273342496875),(892,14315123807345938309124),(893,4564084443848759710052496832069705),(894,3252549),(895,3318085),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(904,92368775725188),(905,720662261437800469),(906,17614238573117500627372516487536672799),(907,21104030011616604817476130392913756176),(909,16979419220),(910,77078319244940828349309135),(911,15089828505598598201348),(912,53332622827593),(915,3318109),(917,563000534983155748),(919,1026900988382969956),(921,900800198816596040),(922,954843394345042004),(923,1134987379439861884),(924,1143994578694602878),(925,53332153065545),(926,131951194325124),(928,963850593599782998),(930,2990429),(935,100065357119620),(938,1035908187637710950),(939,1008886589873487968),(940,810728206269186100),(941,657604719426961424),(943,309519165997544756919897989124),(947,981901280825409620),(948,54429382639636),(955,69827377405983),(956,8302034751047320445073),(960,631418941461512557183219908808),(962,1824004582758588422),(967,3837377668281373466660),(982,80273342496798),(990,3984965149812410785837),(995,9335137996365679403184),(997,633901773527669405504108732564),(999,1148557009375518910),(1001,33852395074151213481426960),(1002,2535563673064706745951360481869868),(1003,138548934582325),(1004,69827377463341),(1005,65289853472988666008936596),(1007,10810246937490305335305),(1009,88860106493802451235618822),(1011,127558852305022),(1012,2150098844208105591415719610859524),(1013,8892371098751414640836),(1015,8301940153461960220805),(1021,1117012568181407864),(1029,2576121063724932449364843182899244),(1036,119860593524918),(1044,1031443076219117701),(1050,14352138904777051815980),(1058,1013431976379195590),(1064,8523317279),(1066,563012082606874641),(1068,13429734148748914237484),(1070,69822545387549),(1072,8486403092793753395252),(1074,1153061707239080118),(1075,10133602312),(1076,4612235519711716900941),(1077,14647138180724011745284),(1079,8855473082259450224692),(1081,1116972980930379896),(1083,7583809553),(1092,554003234286264358),(1102,2251609936497483573855380341899308),(1111,468426593351049284),(1119,468430992672546863),(1125,4340881365886991970684657197285407),(1126,17614238560735380151424580822768017425),(1131,314456467535079145646093518451891868303382),(1132,3837377681477190885412),(1138,53332018634781),(1140,14647097636781151133702),(1142,508963938873499696),(1144,55528894382125),(1151,463922444504809545),(1152,463924093772251215),(1153,1080990366620917865),(1154,5704687638),(1155,69827377741886),(1157,4464566976134219612168),(1158,69825297276990),(1159,14647012041997536010244),(1160,112163407962244),(1161,53332152991775),(1162,46733271195701),(1163,1148536666665394383),(1164,68725987065933),(1165,314474553042897657137050665020),(1167,247607957346947703477347958790),(1168,572024230469492798),(1169,4899127313),(1171,3837305613436785328133),(1172,69827377725500),(1173,1013428127551529110),(1174,495453140528439366),(1175,14295564412),(1176,11275305044),(1177,2150173131189928875084353894891550),(1178,64987179143083960426365063),(1179,1751958533391613983),(1180,1148557008301646014),(1182,1013431976379195412),(1183,1044962121573015718),(1184,1040450275608436886),(1185,69827377872990),(1186,2576143349063638848935083852873732),(1187,7933005284632488460420),(1189,69827377872958),(1190,8486529217774857560160),(1191,972894631259349140),(1192,1564720),(1193,1139543212245655740),(1194,16979525716),(1195,1044962120633344135),(1196,16979230772),(1197,262470492037476332793191841836),(1198,139654889177175),(1199,16711483444),(1200,1080989267109290089),(1201,572019281996005438),(1202,574473094970082794893887996036),(1203,1153060609002676412),(1204,7969952819276588228755),(1206,1148522920622260386),(1207,140754468438125),(1208,2576145825548438615441329004773407),(1209,46733808001044),(1210,1144045712428294318),(1212,67623522172948),(1213,16979255381),(1214,8389115933),(1215,1966243),(1216,72846340961476933524832328),(1217,46732801359901),(1218,16711745608),(1219,563012082607030332),(1220,69827377725493),(1221,7583793169),(1222,69825498636368),(1223,45633759518740),(1224,62128917299273),(1225,68725651447861),(1226,4685981958111545188425),(1227,2271904730338006202848682145497134),(1228,8523218975),(1229,32039670540121858879045636),(1230,9371972920119112179817),(1231,262473514794756239832910438404),(1232,37783101313563761207377956),(1233,70126220757662195010773079),(1234,454914145604223049),(1235,1139514621251829917),(1236,3984965149814021595204),(1237,69827377856604),(1238,123616465476733269268643844),(1239,90713266470932),(1240,68725987065941),(1241,8412616116498780954676),(1242,454914145604149268),(1243,1080989267109322861),(1244,68723033915421),(1245,62128917282889),(1247,16711598164),(1248,8389042224),(1249,8389115957),(1250,454914145604149301),(1251,633901471333153050184327495884),(1252,68727664943149),(1253,1237000),(1254,62128917299217),(1255,563012081533165641),(1256,1237012),(1257,98966516178965),(1258,2150158270771006149771421127090180),(1259,414377898519330836),(1260,963874786144207011),(1261,563017031214735452),(1263,1026930678417760325),(1264,8855473082259047522356),(1265,563017029805252677),(1266,4161249325),(1269,563009331076177940),(1270,810740300292784213),(1271,68725986992181),(1273,544997683828957251),(1275,563009333223923732),(1276,572013783363952671),(1277,37783101295547712356819004),(1278,68725651431484),(1279,563000536661000252),(1280,1122324),(1281,382843355278901268),(1282,9408924968812025675984),(1283,92367500353631),(1284,46732801359908),(1285,515045322516465967765447049350),(1286,92368641007625),(1287,69825297104947),(1288,77077212210547395784409168),(1289,53332622876701),(1290,1315106070867517444),(1291,563003285574426677),(1292,9372026980913873797318),(1293,6198808639033460621341),(1294,572025879736918108),(1295,62128917225549),(1297,12214525975),(1298,14942191498763364876294),(1299,468429893160837125),(1300,68725651185693),(1301,563000534983155732),(1302,68725986730013),(1303,3556950035),(1304,11275001879),(1306,1564732),(1308,1564849),(1309,16913473660),(1310,16711581748),(1311,16711606324),(1312,9408924968811623014601),(1313,563017031214342189),(1315,495453140528291910),(1316,16711598204),(1317,4058752127208035762198),(1318,68727060471825),(1319,100066027806741),(1320,572024230469492830),(1321,562996686692261908),(1324,1040455223477985487),(1325,1013430327178879174),(1326,972895730301067411),(1327,9150553435095270719608),(1329,116554071703575),(1330,495453140528439334),(1331,9372026980913873535142),(1332,314470321470415540720478142508),(1333,4686026999605779816518),(1334,9445746396066469306528),(1335,563017031214735420),(1336,130857387212871),(1337,33854018585804027250196524),(1340,463922444504735766),(1341,1013431976379195542),(1343,8855473099851636269140),(1344,572025877991768095),(1345,77380144830940816776732848),(1346,8388976657),(1347,4058752127208035786790),(1348,70126220906302428157116551),(1349,1148541614534877334),(1350,4686017992406793510960),(1351,1026930674324283422),(1352,544992186539229222),(1353,1080989268317249641),(1355,562996688168853533),(1356,138550680191037),(1357,117108928127037),(1358,1026930678418055273),(1359,117108928127038),(1360,8412670170691841892436),(1361,9298240002412830990441),(1362,8855464092651978825812),(1363,1080990369707925609),(1365,9445818456959444779215),(1366,1148550411231887567),(1367,8412616116501197168692),(1368,9298185943824139755625),(1370,1148550411634270377),(1372,131400163344446),(1374,207993875794555024115832602630),(1375,454914145604149277),(1376,4169432588350818648072),(1377,53332018757661),(1378,382843355748802580),(1379,69825498669118),(1380,123314603042287727034376258),(1381,4685972948162437439538),(1382,8275537589216073184804686313168962),(1383,4169459613798752854093),(1384,53332488708127),(1386,77380660763244850986926102),(1387,572018182081609791),(1388,53332421550148),(1389,69825498669141),(1390,53332421550111),(1391,5704507411),(1392,77078171589914098054824056),(1394,1080933736537448515),(1395,572019281996062790),(1397,1639378441399312433),(1398,46733808017437),(1399,62128917282893),(1400,69825297080351),(1401,14647043593584146268164),(1402,68726725288027),(1403,7932996253789706584092),(1404,37388858052216028316335347375669043252),(1405,9371914363979785339006),(1406,1116962534630105183),(1407,4612231016111485501508),(1408,1135032458007085123),(1409,68725986992208),(1410,16912310332),(1411,572025879736918076),(1412,37783101295547713162223652),(1413,544996034964398118),(1415,68725651243067),(1416,69827176046639),(1417,37782953708079374922121269),(1418,69825296998447),(1419,1787969188669866002),(1420,307042983687519092713074475052),(1421,117110068969524),(1422,9298240003512342618217),(1423,1040453574143418569),(1424,544992186538844167),(1425,1121476580557750356),(1426,999917329072070806),(1427,8302034751047790207121),(1428,1035953266741813278),(1429,309517049676330112222436392991),(1430,468430990793400358),(1431,9298127387684947132540),(1432,8389361709),(1433,563007134804648013),(1434,8389361723),(1436,557138912068617926376648736870),(1437,544994935452770340),(1438,262473817100029646078455365636),(1439,3837386691975651647561),(1440,468430992672825423),(1442,486445941273698372),(1443,139103724535895),(1444,20605184100368234123130393486312914948),(1445,17046528094),(1446,8523595835),(1447,3984965149811403816965),(1448,963886880570277940),(1449,1071984270166909129),(1450,1148550411634532553),(1451,468430992873545735),(1452,1548350),(1453,69827176439887),(1454,1139547059529613432),(1455,8523849787),(1456,4501496501875354517541),(1457,37782953708079925550268453),(1458,4612172464368527114300),(1460,37782769240639187515318308),(1461,8389091359),(1462,468427692459982865),(1465,77078319276465475716628670),(1466,1040449725718405270),(1467,9408924972660920205478),(1468,468429892288651341),(1469,14610330271414000951327),(1470,3221610527),(1471,9408879932815282184393),(1472,69826370846779),(1474,8043748802220925706402),(1475,68725986992205),(1476,2271899778577775274351287710793772),(1477,436896997912944662),(1478,3557064723),(1479,1148550411634417830),(1480,8523218991),(1481,2515281262251981731508037960089628),(1482,1085495069048758447),(1483,981902380337037398),(1484,74961592143371465166717048),(1485,972895730301067399),(1486,972895730502393991),(1487,631424382328659081766752018552),(1488,2576128491365168170659189658861612),(1489,50583642480708),(1490,468429891483254789),(1491,999917878961684551),(1492,70126220906306276918108296),(1493,7933059317379904643124),(1495,6510313551),(1496,69825498677279),(1497,981897982156251301),(1498,1153061708514517214),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,4612194982366664065072),(1502,9445881516150522306761),(1503,68725987065885),(1504,68726725271643),(1505,16980295843),(1506,1135007168165814357),(1507,37783101295547713162223684),(1508,1148550411231879369),(1509,427888698072670239),(1510,7859209291242790887558),(1511,279806489139381418888288976900),(1512,8389533741),(1513,8560262142083443769477),(1514,574473094970082798742581878982),(1515,9445881515601102094542),(1516,65289669010057028514799751),(1517,572025879736934462),(1518,8191327264457543311495),(1519,15053034108739421585474),(1520,69826371133471),(1521,468427692862677060),(1522,15302303844),(1523,1842000837849948164),(1524,5839069191),(1525,3154370577),(1526,68725181661213),(1527,57181517684783),(1528,4612154448320548937801),(1530,10847153946333888954374),(1531,807168341448901064183173947460),(1532,3837386691974577856580),(1533,807170154911494033511581073480),(1534,277331515718200808123054522372),(1536,68726255427661),(1537,68725584339004),(1538,1148541614467653795),(1539,468430992672694351),(1540,1148557006623498361),(1541,109958142754883),(1543,4026900497),(1544,53331683303455),(1545,954816453692547156),(1546,1148538315999994054),(1547,2150158270771006118239077111218180),(1548,55531511914501),(1549,122608969900183),(1550,92365487071319),(1551,53332622778385),(1552,572025879736934494),(1554,7268580177124371767356),(1555,544992186539458567),(1556,4612194982366663966773),(1557,563012082607030325),(1558,1080989266169765993),(1559,53332488675359),(1560,5387052824447534465111),(1561,8486475169636828758150),(1562,508963389319012425),(1563,1260136400224025753728053108804600303204999199),(1567,1080973873006977129),(1568,53332153073695),(1569,307042983687519092713074475045),(1570,2150168177918503742550628840783876),(1572,3837377684775725768740),(1573,77380144848956865694474416),(1574,508966138433806372),(1575,53332488708183),(1576,68725987041367),(1577,563012082338472009),(1578,5704802357),(1579,69827377520690),(1580,68725986992195),(1581,3557007382),(1582,7423673912400549873440004898406470),(1583,9445818456959444771017),(1584,972894630990553221),(1585,15089819494550180372486),(1586,9408924968812025192593),(1587,9335137992517186986129),(1588,14227628085),(1590,69825498636355),(1591,59848580236854343578206280),(1592,5839020054),(1593,9445881516150522241214),(1594,5132046386948807711423298992128176),(1595,77380586976267456502857781),(1596,8707908163812835532964),(1597,68723033915428),(1598,1153061707239088283),(1599,122060287959175),(1600,72846340682231216505757705),(1601,563003285440069692),(1603,31435871780660139847598089),(1604,77380144857966262831538351),(1605,123709756727450),(1606,468422194901835797),(1607,140202833830042),(1608,508967238012313617),(1609,122604070223934),(1610,72845344589573134576918664),(1612,1842008535035191302),(1613,77380661380308926557970608),(1614,69521425955105635424600198),(1616,100616455241791),(1617,9298194966416557285481),(1618,441403896880578610),(1620,2150158270771006118239079124811820),(1621,51682885648415),(1623,8560068465856640852101),(1625,563000534513369133),(1626,9445818456959444295825),(1628,77077913376038260135502000),(1629,572025879535558743),(1630,70126220897290829648175238),(1631,1035937877672796265),(1632,81917173448740),(1633,1148550411634614491),(1634,14026547294),(1635,14966988897),(1636,1117003217701371920),(1637,9150490364358582894712),(1638,123314344747336099095494722),(1639,454892702778163205),(1640,1148557009174143198),(1641,9408924968811555430545),(1642,5839044627),(1643,56630687899667),(1644,4058752127208774099017),(1645,495452590638293065),(1646,9445818456959444754633),(1647,161631296610313),(1648,6308945939),(1649,2555846082366163931527589801771038),(1650,463918595878494230),(1651,4169432590551519699012),(1654,1080990362527146014),(1656,563012082741321764),(1657,1080973868241920017),(1659,1148541614467629206),(1660,508963937866604583),(1662,1040455223679312073),(1663,69826371084375),(1664,69826371051551),(1665,6107619359),(1666,30830486416546749686530052),(1667,2576128491667288936085707345477676),(1668,4464566973385440542788),(1669,5838725128),(1670,6510329933),(1671,7859069666459330330756),(1672,2150158270771006118243477641109550),(1674,8412417925680926089244),(1675,1035953270835585129),(1676,2515281262251981731506388558430236),(1677,1071983720276877513),(1681,1035953269560516713),(1682,1071983720276615337),(1683,21763099804354644795244548),(1684,3910970977696532979718),(1685,4169459613798484222000),(1686,1008926177124515936),(1687,77380587593335931865243849),(1688,262470492037476332790507159556),(1689,999917878961954963),(1690,454910296508039221),(1691,116558701961237),(1692,2150173130585465956269840052797468),(1693,4686022496006420889679),(1695,5838725140),(1697,119687567288493311217205314),(1699,68725181423645),(1701,92367500582999),(1702,7969952820925856006277),(1703,69824827506719),(1704,67625804152854),(1706,1148550411634647206),(1708,4169459613798215843917),(1709,21104030036374498170841165133007650847),(1710,46732801130504),(1711,309519165997544756919495245870),(1712,10773348928149528936452),(1713,52231030431764),(1714,1842020080779714564),(1715,62126568210477),(1717,1035941177416278183),(1718,2515281263158786803703400460992540),(1720,1035937873579024485),(1721,1450046),(1722,119989097659022580941733892),(1723,46733808074805),(1724,3394583752918373408805),(1725,12839492374438441771036),(1726,11275001876),(1727,68726724976693),(1728,10847153946334090280966),(1730,11275329623),(1731,68723637919792),(1732,1842030525804879918),(1733,8486502191785355886792),(1736,1319612968828518444),(1738,68726725238869),(1739,508967238012370989),(1741,279808000370424893023302664236),(1742,17047027799),(1743,69827377856572),(1745,4058752127208505663561),(1746,68727664844845),(1747,279807395833728110513388732462),(1748,454910297112125460),(1749,454910297112125493),(1750,68723436593188),(1751,11275001864),(1752,3837377684776531107913),(1755,21103644603738431038246131261432184836),(1756,1819482839713095684),(1757,68725584339012),(1758,563005484866117705),(1759,572013783632502857),(1760,12818817077),(1761,277331515939669825596911108140),(1762,123709488226505),(1764,1035953272043544681),(1765,2271810634803806764752605657825289),(1767,140754468831293),(1768,8389492795),(1769,563017030140862524),(1771,468425493705203782),(1772,1157565307067269232),(1774,15089756444153316786180),(1775,53332488593477),(1776,4612176961917619044372),(1777,98961885397015),(1779,55528894341140),(1782,72846304040972138493558980),(1783,161085299392611),(1784,21441953300487),(1788,9408924972109151125670),(1789,4169450606598088679495),(1790,1842018981268070406),(1791,572019281391763503),(1792,13429788191944442880044),(1793,119688268305299409180672066),(1794,1783483730783207455),(1795,2028451434957481429006789376000004),(1796,125906161991732),(1797,631425892858636198657391329308),(1798,46734143561745),(1799,1116958684795887703),(1800,9482765963555997745204),(1801,10810242428942808555524),(1802,1157564204669861984),(1803,54407786769205916978675764),(1804,981897982156111924),(1805,3557138452),(1808,8389484597),(1809,70126220757662192326295574),(1811,1117015860944035927),(1814,1085493417432424617),(1815,572024230469156911),(1816,92365487046743),(1817,100067638419477),(1819,10847153946333888954391),(1820,68726725247029),(1821,1819512527668027438),(1823,139099160354837),(1824,810717760304373812),(1825,67623992074276),(1827,14905541237437054664757),(1828,92369446740029),(1829,810700165568127028),(1830,1135006070466060309),(1831,119860593524766),(1832,1008905279020638229),(1833,468430992873914404),(1834,1080962874132307989),(1837,69827176136751),(1838,77380144848953015792959657),(1840,1476534279),(1844,46732801196053),(1845,3984965150914137202761),(1846,572019282331631663),(1847,136347965653055),(1848,1116962534965837911),(1849,1116962534630088791),(1850,20605184107795874617124120365495451668),(1851,1085495069048692902),(1852,9150598490336890331256),(1854,37783101313563761207640132),(1855,508966138500743213),(1856,463924093772226582),(1858,508966138500735024),(1859,47833655009297),(1860,1144050653183541335),(1861,8597119579990615269518),(1862,50583374045252),(1863,9335128966624020021405),(1866,136347495620631),(1867,1148557008704381135),(1868,1085493418036633764),(1869,9408956494009484279928),(1872,31435797993673398306627605),(1873,68726724927508),(1877,77077839584549018143350918),(1878,1035953269896061033),(1879,1116958684124717109),(1880,3136216737647807332357),(1881,1008876143908749399),(1882,138546787311636),(1884,3837386691973973352455),(1885,21103786620225480697436294949256937516),(1886,2535563671855448907461402672087084),(1887,3726688205987186515988),(1890,9445818456959042035872),(1891,77380144848956864352297136),(1892,74961813071883310419484692),(1893,100061397295157),(1894,1008906380478423093),(1895,262474421489161483201370275844),(1896,572019281995980887),(1897,4169459613798484017169),(1900,572019281996005407),(1902,32988905766917),(1903,20605326109423714648438051064108302364),(1904,495453140528324615),(1905,51683154124822),(1906,3874271165776117669908),(1907,1121515616441466952),(1908,9150666049822886010953),(1909,8855464099249048592480),(1910,8781695141206782714022),(1911,16979525732),(1912,981897982156275784),(1915,77380587593332631518183569),(1917,122060489056413),(1918,77078356138405333248000157),(1919,314473646016437503046470615084),(1920,38387564205351728073662512),(1921,1819516378978697269),(1923,1148538315932745878),(1924,4899110929),(1925,4169459613796068098093),(1926,311994441502579288907440308268),(1928,92369446412309),(1930,1026930677478531177),(1931,1842034377115516977),(1932,8486529193585601749044),(1933,1080990367828877417),(1934,125351037165588),(1936,122106193763037307189280812),(1937,122106193763037307189305397),(1938,262473816140686350512724017158),(1939,8214690355266556165292224770646037),(1940,1819524075560075308),(1941,16711483476),(1942,77682892794679635771441302),(1943,32989308690452),(1944,1237129),(1945,16979230750),(1946,100616454447133),(1947,4169419074803425943564),(1948,1026935627428962436),(1950,70125999545369695016329352),(1952,74961259836229473207877752),(1953,123151745474580),(1954,4464621033075992297545),(1956,69825095983126),(1959,12214853719),(1960,92368641335345),(1962,1076480171736342663),(1963,92367499993117),(1964,4161183773),(1968,1117002668415320073),(1969,3557007368),(1970,77078356138405332241367197),(1971,657599221734236180),(1972,671116617820700759),(1973,139102583947432),(1974,9445746397715535356105),(1975,11275509847),(1976,11953981098307493601284),(1977,53331481927709),(1978,468430992874152015),(1979,67707889638215354966122592),(1980,8892393620597372223599),(1982,906210496284201217057668710449),(1983,572017632124198943),(1984,802216581217963559589350285382),(1986,1080973873946501225),(1987,1080973869852729374),(1992,54981420294173),(1993,11275329596),(1994,1463717712080592900),(1995,468430990323638319),(1996,8560262142083443753095),(1997,56631157776391),(1999,468430991934431263),(2000,10883907802547263520774),(2003,8781695141207252517064),(2004,1026930677142986857),(2005,33853833920188962826453008),(2006,4612194980717128228937),(2007,1148541614467653830),(2008,1148550411634614494),(2009,16912310325),(2010,9445881505702342918306),(2015,1080922741421121609),(2018,9335034403677772824780),(2020,9445872500154771898583),(2023,7932987261437885997188),(2024,180229),(2025,2576175536713622981926657091674158),(2027,3911164657772029132820),(2028,1010196854899879905402200621122),(2029,3911124121526622322708),(2032,968374535534575763),(2033,67103352950414751847989380),(2034,657599221734563900),(2035,118761551593494),(2036,139102583947446),(2037,954832948380205109),(2039,139103254085719),(2040,1044962120633180246),(2042,2535605767862373051751216791896108),(2043,1148541614467752086),(2044,51133398310982),(2046,2211045119104011747347490360803356),(2047,1148557009174143191),(2048,614090803816416130057866100919),(2051,10939785279),(2052,8892380092751898787972),(2053,1182081070102560481626322915097160767322308652),(2054,1148540514956050595),(2056,2150170653798176453410861072367660),(2057,50583239294995),(2058,4612172453921019101205),(2062,436899746759172127),(2063,1121489225746792580),(2064,1463724857429893124),(2065,4686036006805034360880),(2066,544997683157966921),(2067,15052921508301967499268),(2068,4612172462718655832137),(2070,10939785276),(2072,10939785303),(2074,68725986926665),(2076,563012082606768179),(2077,4899266567),(2078,1013430327178879126),(2079,139652271947900),(2080,892973),(2081,68723033800733),(2082,2271892345193887405184151401414660),(2083,9187564039927511056591),(2086,29140346839060),(2087,1382790497985034689441634664727682702763139100),(2088,77380144830927622167199917),(2092,8302016732799110881332),(2096,7932924209393097015348),(2097,77380661375801479176839369),(2098,9408961005855583166665),(2099,11602063196714194143742987724867577600077218725951),(2101,4686017992406457950253),(2102,1040450275608289415),(2103,563012082741321796),(2104,563003285574426655),(2105,171521090423769054592253014266890599022622),(2109,69827377741855),(2112,1787969188669833225),(2113,8855337974270226407476),(2114,77077913371533560258347208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc0a987130241 0x11240d3846700ca 0x199c0b882250116 0xf414b8199048e) (w 0x20742aa840f0f12 0x20b464887630c52 0x385c69285af147a 0xb7432a803509fe)) (q (w 0x27c40d8519030e 0x2aba01ac0351c12 0x28f441690831aaa 0xd43148b50807b) (w 0x27c16e8187007a 0x378c0b288d68247 0x207c65e8055034e 0x19540538763044a))) (q (q (w 0x206c0918823104e 0xb740c3803d006a 0x342c3d34141813e 0x342c671414580ca) (w 0x284426f83c70672 0x2f3c2518bc116e6 0x209c5f8855105ae 0x28f44168655102e)) (q (w 0x20bc411882b0b02 0x53c3098e22829f 0x5044b6824d01fe 0xd440f85f70f9a) (w 0x206c16e8187007a 0x5064158123013e 0x2dcc43484df1a71 0x22bc17e90010b5e)))) (q (q (q (w 0x10f423582850946 0x14144ed8a6f0876 0x53c4b6860d0c26 0x205c12680ff11ae) (w 0x17dc417881f0106 0x20ac0c3803d006a 0x27c40d81231046 0x1f344b68827147a)) (q (w 0x4164745414f85ba 0x1a2c02d84cf09d6 0x14d4338866b0d7e 0x1e9a02dca3d0bee) (w 0xf4c109895b1a06 0x16bc2f685ef078e 0x16c0e28817104e 0x1d8c6e88141029e))) (q (q (w 0x16044138655014e 0x20bc41581231046 0xf401a881f0bee 0xb7404f881b030e) (w 0x1e9c46582b680b7 0x1d8c0a7805b052e 0x1954413882b014e 0x27c01e80351036)) (q (w 0x48c41182dd030e 0x1baa01ac2dd156a 0xf66ca85ed078e 0x128c26989b11041) (w 0xd601a87f480b7 0x2dac5c387151361 0x2d64329409f95ba 0x20bc49c859d052e))))) (q (q (q (q (w 0xa5c33640a78cf6 0xb6c323847c8247 0x7a20a0c0a51832 0x38b40b88e5d006e) (w 0x50441187f50b32 0xaec15b820f04de 0x209c5b58adf0246 0x107401a8825102e)) (q (w 0x3ed40e28a3d105a 0x3ed405387cd0cf6 0x11f201bc7cd0cf6 0x194c411857f1366) (w 0x177c01c8e1112a6 0x29e51e882d09be 0xfbc276803f0bb1 0x180c30287850802))) (q (q (w 0x15fc42c85610856 0x1d244d583810fea 0x1b7c75e882314d2 0x16f40a084bb0dc2) (w 0x2dac4838b110b5e 0x29c41786351296 0x214456f826f0392 0x20c41508999041e)) (q (w 0x209440b8827006e 0x177c51e882d006a 0x72431d8a68806f 0x214432f8af10cc2) (w 0xe0415088171332 0x128c26986511062 0xde01a8825006e 0x2c0c2598beb07c9)))) (q (q (q (w 0x2e1c56e89b1013e 0xe441784871662 0x177c40b8827065a 0x37f201fc0371042) (w 0x4204090811f020a 0x29e56f836d0e1e 0x5fc56e8817104e 0x208401f881b032a)) (q (w 0x22243244037806e 0xaec2c781ed03e6 0x2cc44ad829d17de 0xfe385874716d6) (w 0x18419b90711041 0x20b401b881f0bee 0x84c04f4037947a 0x287c2598b2b1662))) (q (q (w 0x209c2438add1362 0x27e01b882b102e 0x1f404386b5015d 0x1f622a81530806) (w 0x21dc702890f0129 0x2b7c03e8763150a 0x103c3c48817104e 0x20b44f08b511056)) (q (w 0x1d640108a3d083a 0x208422a8d3317ba 0x27845a8805b013e 0x10744168035006e) (w 0x380c25c405b947a 0x6b419780a080fb 0x205c4138e0300fa 0x1f651e882d139e)))))) (q (q (q (q (q (w 0x1f41e383010681 0x47c07281050de2 0x56a04ac8170242 0xf1c180852319f2) (w 0x1f4213409f8b66 0x1b4c04f899b1c06 0x1bc03590810d32 0x206c4e78adf012a)) (q (w 0x209440b882700b6 0xd401b89e11056 0x29a02dca3d105a 0x1f656e817f032a) (w 0x15ac830824b195d 0x32443118763089a 0x198c2d781990776 0x20842698fff1272))) (q (q (w 0xe440d87f500fa 0x205c413805b105e 0xdc4f08b511056 0x28f420e882d006a) (w 0xb3c24989a480b7 0x130c307895b0de6 0x24845c0881b0976 0x84c417803912c6)) (q (w 0x2664428894b0432 0x20ac4128817104e 0x107441689e116a2 0x20c443782a1147a) (w 0x1e9c01a803700b6 0x20bc720881e806f 0xdc40e83170bee 0x33845df8abc80b7)))) (q (q (q (w 0x12bc0838d3f061e 0x84c59540959226 0x12a41ea81fa813f 0x13942748b310796) (w 0x25440f800b0a36 0x207440b882716d6 0x209440d8039105e 0x25615a84e88073)) (q (w 0xdc01a80390f4d 0x167c40f40399042 0x2c6a050c4e50016 0xf143d384a9007e) (w 0x2c4dd84e907a2 0x150c40b8827103e 0x28f441680390142 0x209401b881d1042))) (q (q (w 0x42046a140a1806a 0x167c05040a78682 0xd441288210072 0x11ac7cf8ce28073) (w 0x16c40b88271c96 0xc146eb803909be 0xdc40e800b103e 0x209451e882d0a86)) (q (w 0x211440f40a1806a 0x148a0a0c2fd10c2 0x31720a7c1ed03e6 0x5be2a184fb167e) (w 0x2f041d0803f19c5 0x5bc3a4858f1f02 0x2cd459886e10ea6 0x5be2a182170dfa))))) (q (q (q (q (w 0x106c26281071495 0x5bc264835b06be 0x209c37087310ea6 0x2cc459a84df102e) (w 0x5be51e882d0a86 0x5ee0fa814f0575 0x28f4416854302de 0x276c5f88ff482df)) (q (w 0x18a441184fb125a 0x2cc459a881702de 0x20942a18959105e 0x5040508a3d105a) (w 0x16c01c84a3065a 0x28601a8037103a 0x7146a8810b1a51 0xdd440f83070f4e))) (q (q (w 0x313401682030d62 0x7dc2d98dd11782 0x24b457f85810b5e 0x3c6441584fb1522) (w 0x209c31486651046 0x20bc050881b102e 0x20c401c84a312b2 0x1f3401b881d00b6)) (q (w 0x28f44168035104a 0x13ec1cc8afe8283 0x18a433288231056 0x10dc22d8a3d105a) (w 0x50417e8845103e 0xd441280a11036 0xe42518959105e 0xdc40e805b1062)))) (q (q (q (w 0x28f4101882c8143 0x506227844505fa 0xe7404b80bd0295 0xca4491806b2102) (w 0x1b7c35981411036 0x2dac0bd8b31042e 0xbf4417811b023e 0x111407f87a712b2)) (q (w 0x3fdc22784d303e2 0x205c4138bab0016 0xdc40e8035104a 0x28401c805b1062) (w 0x29e2005ca3d105a 0x25e01a88251bc6 0xd4205ecde3087d 0x2f417e845b028a))) (q (q (w 0x28440f80971036 0xdc40e80390016 0x20b43328550817b 0x50641184fb147a) (w 0x2f42008af91055 0x206c3148141059a 0x20c401b881d012e 0x207c050803900b6)) (q (w 0x209400585f7105e 0xde51e882d006a 0x10fc04bcfd11d9d 0x38640838d030702) (w 0xdc26784d50f4e 0x209c005881f19c2 0x16c4188035104a 0x25a005c0a10072))))))) (q (q (q (q (q (q (w 0x12bc489810719c2 0xde083843e806b 0x205201cc17b0d2d 0x1bc1a1400b8016) (w 0x25e3ef816a80b7 0x10a2050c37917ad 0xdfc5c240bd9336 0x139c0e4889c8283)) (q (w 0x2c545638af11a1a 0xa8415d885117c2 0x5be2a288a8828b 0x2e5a0cfc38913c5) (w 0x620d1c4cf09aa 0x1ac20d2c5fd0436 0x1224451402b8056 0x6e634084ee835b))) (q (q (w 0x2e220bbc62502ed 0x21c20eac95b0426 0x21c05841dd86ba 0x78e26c8ae083c3) (w 0x1cf20f4c2f306a9 0x29ac52841fb8bae 0x22d419b88a28407 0x91e26b80a08437)) (q (w 0x92e2438c191679 0x97607a80f10e79 0xabe312897b113d 0xad626b812f128d) (w 0x2ff2167c277161d 0xe8427442d78716 0xbb65d78fd685bb 0xe7c02380351a09)))) (q (q (q (w 0x314448984e71a1a 0xc1e7e8811f095e 0xbc18e856d06b1 0x11541fa82f11a9a) (w 0x43c39e431785d6 0x134c7da43298222 0xd7603087fe865f 0x22921afc0e713ad)) (q (w 0x1e4a1bac8b700c2 0x1d9a1ccc79500c2 0xd3a1d3cb9700c2 0x4440878fcf0596) (w 0x74164834e875b 0xeb481e8b850032 0x2e121d6c4551b8a 0x11540878a5d207a))) (q (q (w 0x17f4495801887a3 0x40221efc4550222 0xf7c20083ad07a2 0xf7e2668c5e875b) (w 0x253a207c5591fe1 0x18444c441988b6 0x74c12144439156 0x13161438d9f0973)) (q (w 0x2a264c4a906d9 0x123c3c9424f849e 0x20c44a44eb890e 0x343468c44ed914e) (w 0x146e7f788a68a0b 0x22a2291c10d0239 0x9543fb455182ee 0x15b64f7800a8ad7))))) (q (q (q (q (w 0x21342cfc7770f51 0x17564c587648b8b 0x305a2b6c2550ad9 0x9c448a45d781c6) (w 0x8fc06a891e8bb3 0x23d44f7889e8bef 0x8f430881c08bfb 0x30ac41f464984fe)) (q (w 0x1c7a328c00b0c3a 0xdb408d80e301aa 0x20ec41b86679716 0x122c41c845308be) (w 0x2c328848708f6 0x212c421883304aa 0x117e1298847107a 0x117a328ca231075))) (q (q (w 0x20e2357c2531446 0x1abc41d84531f5a 0x20f4425861d107e 0x1942229c253108e) (w 0x117c229883708b2 0x2edc140445384a6 0x114e30d845288b3 0x20e441d85470105)) (q (w 0x137c22e84571dce 0x211c30e883f08a6 0x15b441e445384a6 0x26fc30d82531096) (w 0x277c214445f84a6 0x167c005456d9c66 0x94c30d884b04aa 0x18bc0a985d48ca3)))) (q (q (q (w 0x20e42088a970f16 0x2134832861f1076 0x954005827f0ca2 0x211c22f861b1096) (w 0xff440c462f84a6 0x54c52c84f914da 0x351c041878b1076 0x28ec41c88550eca)) (q (w 0x151c30f861b0c66 0x954005861d107e 0x277c34f856c8c67 0x18cc41b456d907e) (w 0x211c229845f0c5e 0xff427c445384a6 0x18be22987f688bf 0x263a319c2830dc1))) (q (q (w 0x16044f5465184fe 0x3a8a34fc27f01ce 0x1ddc3d246af8b02 0x1a7c79546b19026) (w 0x28fc30e8453100a 0xb4c63b462f8c5e 0x1ace30d8a3a8d3f 0x114e229880d0c5e)) (q (w 0x15320fdc32903f5 0x1a742a6462f9aca 0x1b4e2c089a08d7f 0x200a36ec8510f69) (w 0x98a389c83d04a6 0x352c4004263822e 0x114c131861b1476 0x1ac451d426384a6)))))) (q (q (q (q (q (w 0x2c131840d0c36 0x98e129871304a2 0x2c30d859f1475 0x167c08b884c8b3f) (w 0x98c2b5826308a6 0x2c08b85c484c7 0x15ae22987f704aa 0x29222cfc4871d19)) (q (w 0x1ac6129856b8ad6 0x2c4f78feb1149 0x45c30f856b04a2 0x186c408845304c6) (w 0x2d1c43f41178d62 0xc8c2974251911e 0x285c19b42638b96 0x19446d4445392f6))) (q (q (w 0x1294771456b81ce 0x19462c08e7c8b97 0x752358c2f10025 0x193c59a85810b0e) (w 0x3d541ab41d58432 0x1eca38ac3550a5e 0x108414a471f92f6 0x151c2c08651072e)) (q (w 0x16040c18b64852b 0x15602a8a888307 0x1cc63fe82d30ffd 0x1d1e273846b1a31) (w 0x1c523a6ce491021 0x6c238ac05300ba 0x161434741b18032 0x6c600e81b08d1f)))) (q (q (q (w 0x6c222fc15308bd 0x54c22f8a6d09ee 0x1d661fe8b2689ef 0x19a23b1c63b1265) (w 0x42023b2c5d309b2 0x1704330476781a6 0x1e264f788928b83 0x1be23d3c3f50361)) (q (w 0x133c0d846f98dd6 0xece22f84f30766 0x18fa22fc40109dd 0x2ef441d845f0946) (w 0x137c41b8ee71072 0x117e12986790c3e 0x20ea31fc253106d 0x20e4423883f0ad2))) (q (q (w 0x187483282531082 0x45c30f845f0c7e 0x111409c8d8a88bf 0x7b4694413989a6) (w 0x8fa027c5ef009e 0x366a2b4cb65202a 0x18fe2f785f3070a 0x8040da85ad1895)) (q (w 0x10045ea89c712ea 0x28ec12985c48403 0x954005845f0c36 0x117e166857684ab) (w 0x15a22d6c9891475 0x107a2b4c5812072 0x17544234235846a 0x16140b38c4c883f))))) (q (q (q (q (w 0x1f3613f85688bab 0xc142088a310879 0x20423f2c117100e 0x9bc2bf86470ca6) (w 0x14f469a842b1cd6 0x133c05047f581ce 0x248c3b040a1822e 0x1ad42698bd6902b)) (q (w 0x20662288968902f 0x2b2316c62d0015 0x1bc451740ad841a 0x12cc1b6870f0d3a) (w 0xc1e0838306841b 0xc1a40dcce10f4a 0x3184194430799c2 0x47240ecb2508a2))) (q (q (w 0x30b240fc06f01c6 0x133c27948218c52 0x3b1427c83ef0b46 0x12246ef8fda9047) (w 0x20243c38f111586 0x209e2ac8532904b 0x18543098ebf1411 0x53c139482b81ce)) (q (w 0xa320a7c2b70576 0xf1427086ed0e96 0x51625a814484e7 0x343a146c7d90af9) (w 0x9fc31647d981ea 0x20be10c880c905b 0x1c2c2658659029d 0x12bc183414f9ee6)))) (q (q (q (w 0x20c63538072860f 0x1aa656483e10d51 0x21564038117101d 0x118422d835d101d) (w 0xd147bc892c86bb 0x32e21a2c2fd068e 0x30a40b543478ab2 0x128c4b145598a26)) (q (w 0x9fc07b800a90b3 0x200207bc6410e9a 0x39c20688619afa 0x18843ff800b04ae) (w 0x134482342578c3e 0x21be1fd81b8881b 0x21ee269819b0b46 0x22762e88c890cd5))) (q (q (w 0x1ffc243862113d9 0x2fb2465c8110c3e 0x121c71848d793fa 0x243e13f8a2a9213) (w 0x1e0248ec5870c9d 0x8fa3c0c37909ae 0xaf40f78e1b1952 0x11ec272491f856e)) (q (w 0x13bc2698860924b 0x101c0aa48618cf6 0x204c33d88611046 0x24ee3c380df1eae) (w 0xe1c21f8cd51b6d 0x16e458885f09293 0x8b458385f692b3 0x25ae31a8a4304ee)))))))) (q (q (q (q (q (q (q (w 0x35406389b9024d 0x130425b8435045e 0x1b7c43586930d82 0xcd44ac896b0db6) (w 0x1ac31a8a431292 0x31e2a583af18e2 0x23aa093cf010575 0x74c54644358e36)) (q (w 0x21ae06f8e1a8e37 0xaf40e081c71c85 0xd0a4a4c27b2082 0x3f24bac19f07a6) (w 0x244400540fd8466 0x3e607c800a9223 0x2a310c6210015 0x18ac00546278c4e))) (q (q (w 0x5ce0b9800a8c57 0x2a12cc23304b1 0x3cc00542918522 0x25de5f2800a81e7) (w 0x3942005cbcd0015 0x8cc4e9498f8466 0x26961198e549343 0x4fa07dc23301f5)) (q (w 0x8cc726413f8466 0x94611982509367 0x333a119c2330ad9 0x280a16dc2db12e6) (w 0x90a2b6c027004a 0x145a4b9c0ed1d62 0xe462cb860b0722 0x165e2a286291151)))) (q (q (q (w 0x2f0412f8b111a21 0x252c6cf8d3b0bde 0x26f631a88691286 0x271e25d84c320cd) (w 0x274e312897b0f61 0x57a38fc71f0f61 0x205a0afc455063a 0x418a40bc67508aa)) (q (w 0x189433a8b5d08aa 0x13c24ebc6b311f2 0x61c79649db88b6 0x13bc23b80cd1092) (w 0x203c17587fb10e6 0x14dc1ac83ed00ee 0x60c20c8e9b08b6 0x1de14288d108b6))) (q (q (w 0x1dc46e85390305 0x23cc22d89db02aa 0x18a446884191d36 0x1de4eb879f050a) (w 0x1df204ec09d1991 0x2763cf809d0cfe 0x100c1f6c98b0ef9 0x1e7c142809d00ee)) (q (w 0xfb203bc9d711e6 0x106474d845b0ef2 0x275c4798077105a 0x6c426a8f6c80ef) (w 0x1dc33c84190142 0x2761f487a680ef 0xb6483740a189de 0x7e60fc8f0d12b6))))) (q (q (q (q (w 0x3af44ad82d90ca1 0x2ea21f4c5811b2a 0x14e42b443ed88aa 0x9d4319456984fe) (w 0x1946245891c8c67 0x3d0233fc45118c1 0x133c63247a798c2 0x275e22886b4923b)) (q (w 0x18124edc4d30cc9 0x159c2d783590342 0x393c3d2865b05c6 0x241c6cf82a10afe) (w 0x277631a84a304fe 0x278663080f106e1 0x2724f1c1b51415 0x279e22a8d4d14b6))) (q (q (w 0x27a647d88510f81 0x1ee461089dd0f7d 0x13342518dc508aa 0x9324eec4a320f6) (w 0x238415b829702fa 0x21443e1417d91aa 0x1f5c4f4817d13ba 0xfd431288190c3e)) (q (w 0xf4426982fd063a 0x18b46998a5d021e 0x5f631484550036 0x5540da81df1415) (w 0x134c4ed84f10b52 0x1e841cd885d11fa 0x1f0c4f0802f0066 0x2e7431487f10e6e)))) (q (q (q (w 0x18941fa817d1b8a 0x1154171862d0832 0x8844f185a8836b 0x62401780330112) (w 0x25fc39e831702aa 0x2dfc4ed881d09e2 0x11545ce862909a6 0x18941fa817d1b8a)) (q (w 0x27aa044c61f0832 0x1ce4019839b0afe 0xb8c316827f01a2 0x13bc2fd868483bf) (w 0xcc4ee83590736 0x18b430f8625005e 0x2240da81df05c6 0x2e740be83f50832))) (q (q (w 0x18b413f8fe508aa 0x106404481b503be 0x11545ce817d07ea 0x37b46a681fa8113) (w 0xfd40be8455063a 0x1a12044c08905c6 0x55405885ff0312 0x6d627784f106b2)) (q (w 0x6240aa868509e5 0x26c0da84010806 0xbc0198133037a 0x4c21884cd08ee) (w 0x187c63082eb0c4a 0x371422a8b9d0022 0x3f8a017c08902fa 0x241c42884a31536)))))) (q (q (q (q (q (w 0x189439b40338542 0x276c39c80330267 0x2e7401787ad0e7a 0x6c2017c17d08aa) (w 0x33f4019cb390bbe 0x3714044802f0a32 0xbc67e8840805f 0x115452c88408113)) (q (w 0xbc4204155805e 0x554044803282fb 0xd44029873c8067 0x2dd418e89e70192) (w 0xb8c20c817d0fd6 0xce22a803307ea 0x14e18f8bd90895 0x106401780c90225))) (q (q (w 0x11541fa82e300a6 0x556101884c8113 0x5f647c8c2111f5 0x14640be8aa702a9) (w 0x112c25182fd108e 0x18a40448ff714f6 0x187c3128033005e 0x21743d4403388aa)) (q (w 0x1d3a044c84d0f16 0x10640178c6101e2 0x11541fa82e300a6 0x18b4017808880a7) (w 0xce029803313b6 0x44c81e81410895 0xbc22a8dc5034a 0x33423b402f8066)))) (q (q (q (w 0xbc00e84cd0892 0xbe22a80331b8a 0x3ff2019c6351ab5 0x14e4948d9f0186) (w 0xcda044c4d70cd1 0x2da446c40cd92f6 0xe342c7411385a6 0x50613f864d0382)) (q (w 0x3bfa0aacb5b12b5 0x194c45a417d9266 0x180a0c4c26f04fe 0x320a0d2c66b03fa) (w 0x121c487827f0846 0x6f64cd8daa836b 0x16aa0efcf630f2d 0x93c407405f80be))) (q (q (w 0x383c45941fb9092 0xd6681803483fb 0x16cc1858a470871 0x3f4435f42218956) (w 0x3e843f143179f36 0x33449843379dc2 0xe6e3148eac86a3 0x1e92146c28d056d)) (q (w 0x734325860f1956 0xfd65b587a487a3 0x7bc51283d10dbe 0xb9c14282b717d2) (w 0xd4467087f91012 0x3c52142c7870ffa 0x1c5a1e8c02f0c52 0xb3419f833d00e2))))) (q (q (q (q (w 0xe1c08d80d10862 0x204c31282fd1022 0x20242348cc314b6 0x1ff41e884df0ff2) (w 0x108e22785df005e 0x10c41788fcf0fed 0x113c3e4811b01a2 0x34417844f381fe)) (q (w 0x41b408787110236 0x296421185a30fee 0x24ea211c0ff089e 0x1c4417880f901ea) (w 0x168c3fb8111021e 0x18b207cc44f09a2 0x2c9c40a45a981be 0x46c1f785a90f0e))) (q (q (w 0x113c01787fd01fe 0x16a427985a28b53 0x13346c540f981f2 0x108c07c837909e7) (w 0x29ec07cc02f089e 0x189483d88108847 0x128c07c8ff71026 0x1e1a07cc4230f4a)) (q (w 0x1c4407f80f518b6 0x2e6c52e844b01e6 0x1f6442e878681e7 0x80c40383250016) (w 0x1f243fb80f305fa 0x3e440683d1089e 0x2c251893c8017 0x27447fb400b81a2)))) (q (q (q (w 0x3443d2800b1026 0xb3461488048017 0x2044079c62d0c52 0x113c00586250862) (w 0x2e07c880d07a2 0xb9c326863703a9 0x20443fc88090e9a 0x13546ce40f98f0e)) (q (w 0x2c40083f1164e 0x3e4598904483ab 0x9e43fc88090e9a 0x2ab441740f98f0e) (w 0x125c40981ef12b6 0x574173897d16d6 0x340c06e80d301f2 0x18943fc88091a7e))) (q (q (w 0xd440ea8787073a 0x34e3d2800b1002 0x18b206ec67b18e5 0x20347a883511382) (w 0x34c6a58813155a 0x34e005880106a2 0x3e60058d851001 0x34407b89490fd1)) (q (w 0x9c03484310c5a 0xcf41a0817b059a 0x330c403839b060a 0xfec20385a30ec2) (w 0x34c3fc88090786 0x20041a880f91026 0x3a1c3b040698016 0x128c14287a502a6))))))) (q (q (q (q (q (q (w 0x20043fe806909de 0x204c33d88230016 0x344430406981f2 0x199426785a30832) (w 0x3e440980690802 0x3cc218406981a6 0x1a4410880d1ede 0x1a6005880106a2)) (q (w 0x34fc68587671c09 0x202440682190f4a 0xb9c22d87fd0ff2 0x20041a88069056e) (w 0x335c19b40d38016 0x1724403839b060a 0x204c33d866f0b5e 0x34c14284a31b0a))) (q (q (w 0xb9c15b829703de 0x18943fc87870e9a 0xd44034845b0ffa 0x168a069c00b1002) (w 0x283448e8153192a 0x367406e8daf00ca 0x1a422d87fd041e 0xa5c069800b1002)) (q (w 0xd4441682b7057a 0x2012069c00b1002 0x354315816b0da6 0x1b7c36d86990d92) (w 0x3f4403581ef0432 0x41c5b582bd056e 0x20243d28d3f1a16 0x20041a887fd0ff2)))) (q (q (q (w 0x34c61f880d0016 0xd44416806908b6 0x265a005c00b1002 0xa8c01b82ff017e) (w 0x27e468084c1054a 0x206a034ca811a06 0xd4440484ab0e76 0x377205fc00b1006)) (q (w 0xdb4518843f1fa2 0x33842728d0d08f6 0x200c1a887f91012 0x200c60e80bf0016) (w 0x5143d240bf8016 0x2c516880281a7 0x2f7c0ca82a681e7 0x1f5413f81c10c9a))) (q (q (w 0x5b207bc1ef0dc2 0x38c06a8807014a 0x184463d823f16e6 0x1b6c25186c901ee) (w 0x18c43fc88090faa 0x7bc14b88130c82 0x25244e1827f057a 0x29440240f79006)) (q (w 0x1c447e886290172 0x2c9463f880701fe 0x1fe44048b1f0cfe 0x2fe05f880108a2) (w 0x2b240d783cd043d 0x128c49284e71a1a 0x3dc37187fd017e 0x25241fa86970dc2))))) (q (q (q (q (w 0x1e1c4e182bd03de 0x1fe4404827f01e6 0x55205fc00b1006 0x122c23d81cd16be) (w 0x24a40e08e5b057a 0x2492079c63504fe 0x3cc05f40f7894e 0x20243fc800b1006)) (q (w 0x34a005c92f0c5a 0x2fe40187f91012 0x203a069c0d31025 0x1e92005c00b0c3e) (w 0x29e207cc4a320f6 0x3d444cc4155820e 0x1e920eac1530f4a 0x9c479742039db2))) (q (q (w 0xa161378f9284f3 0x286a151c6f10db5 0x2c3ff87870e9a 0xcd40bd42a59022) (w 0x11541f18a8a866f 0x39c22f8d7686a3 0x4204090439b84fe 0xf4614f8dfe873b)) (q (w 0x17b21f1c3db1e89 0x37841af43f5878e 0x1c0c5fb435f81ce 0x117e22b84f28847) (w 0x16c44ac8cf91111 0x16a64f282b689ab 0x16ae25d84c306d9 0x2fea2fdc20f1331)))) (q (q (q (w 0x197436b860d0e06 0x7b444445ff9702 0x1a0462f46039622 0x19fe073862a8c9b) (w 0x1e1c412848905b9 0x148216ec00b0ffe 0x19c02283e50a7e 0x109408f8613008e)) (q (w 0x3946fe899f0de2 0x1afe1b6870f1fb6 0x1ff2369c03f0995 0xde422f47118fca) (w 0x16fc4a54379822e 0x1c5e087844c88bf 0x163c271821311d9 0x1a5c3758749078a))) (q (q (w 0x14dc0b686c50d9a 0x6d439582111c72 0x374c30786370c72 0x243c076827f09fe) (w 0x8443088cb28423 0xfa108c27f1ba6 0x138a01fc4a90966 0x3944cf44e3940e)) (q (w 0x163e21284270706 0xe0e21583831fb5 0x1ffc3c3874d11ad 0x30da395c6410016) (w 0x2f1c5848bd11c72 0x320a3b3c581090e 0x121c13f8e391626 0x259c44e89a68fb3)))))) (q (q (q (q (q (w 0x168c3f1c3f70b36 0x1fae20d8bfa8fcb 0xf923fbc61b1195 0x13a45bc8c0715ba) (w 0x1ffc3fc88091d5a 0x201440384fb0016 0x19cc3f243e584b6 0xfa3f2c7c90336)) (q (w 0x201c1f28ead07ae 0x96c24389b116aa 0x51440985df065a 0x2c3ff87f7101e) (w 0x7421f2c8090ff2 0x70c432811b01fe 0x11dc09880e70ba2 0x1f9426b86270112))) (q (q (w 0x204c1f288110ce6 0x1f2440487a5028a 0xf9600587ff0ff2 0x1e94409834b0b45) (w 0x1a0426684d309a2 0xd2e1f288030c9a 0xadc32f86330b55 0x26644a581f31802)) (q (w 0x20242d5c2a10c6a 0x1ffc12d88050ff2 0x204c1a588110016 0x134c502434b8f4a) (w 0x1154200834b0c9b 0x17ba1a5c3e51006 0x2a146ca8e8503f2 0x16046168b6b0576)))) (q (q (q (w 0x3d44408880f0f4a 0x1de433a86790ec2 0x1ffc3fc880909de 0x203412d88050016) (w 0x134c22a86550696 0x204429c8bba83f3 0x3d4467e80cb100e 0x7e41e18403013a)) (q (w 0x203412d880508aa 0x1fdc40141f98696 0x8343d243e583f2 0x10c23c86a909ce) (w 0x2414513812105da 0x1fe440480e71056 0x287c196825b100a 0x30b4313800b0ffe))) (q (q (w 0x200c1f2880f04b6 0x8361a5880d03f2 0x26c43b38af520e5 0x100e50f85811606) (w 0x30b4201820d1021 0x7e440183e5101e 0x20143fc88090caa 0x10cc00587ff04b6)) (q (w 0x34c0fcc34b101a 0x26f2069c8090ff2 0x45c2db880f185a 0x308479088070e16) (w 0x20142c087f91012 0x2152106c80d04b6 0x96c4028c2d0a72 0x408c49943e5901a))))) (q (q (q (q (w 0x1de47a8820d1332 0x36546e8849101f2 0x1fe44048a1d1392 0x1154219800b0ffe) (w 0x16041f280d31006 0xd2c406825b100a 0x20440fc88130c6a 0x3d441e1812681f3)) (q (w 0x754251877909e2 0x16dc31d904e83ab 0x197c4b8890d0de6 0xa8442885a90cc2) (w 0x7545a683d10f4a 0x11541f280f90c82 0x7e440980d31006 0x1fe4404834b101a))) (q (q (w 0x2c3ff825b100a 0x8ec6d440d3826e 0x16a44b8890d0de6 0x20243d282a110a2) (w 0x1ffc1e88b4d0ff2 0x96c40285470016 0x190406987fd026e 0x1ffc073862681f3)) (q (w 0x34ec1f441d58016 0x18d44e48dd11cda 0xa46d441f98b02 0x144c309882b02d6) (w 0x11ac07c420d8a1a 0x7e440887311746 0x201406987fd0a8e 0x1fe400587ff04b6)))) (q (q (q (w 0x84c15d434b9012 0x197e6d38403853e 0x197c7368d910419 0xbf4485465f8a8e) (w 0x83610687df0a56 0x160c2f086ed0845 0x24842d78807041a 0x197c31e857b0536)) (q (w 0x1ffc21987f91012 0x96c40285470016 0x18f61ed8ede8847 0x161410c81350be6) (w 0x22bc07c41358a8e 0x4dc1a581350846 0x177c318856f0e62 0x1ff42a381f91022))) (q (q (w 0x1ffc12d880501a6 0x3e640487f90016 0x142209ac7df0815 0x7e6073854717c6) (w 0x3ffc49c8e8f0ca5 0x11c0fc434b8cea 0x7e62a383db067a 0x7e4076c0ed05b5)) (q (w 0x189c1a588031582 0x20242bf85811022 0x2c3ff87310f92 0x201406987fd0a8e) (w 0x3e607c881304b6 0x1cc407c882b0a19 0x1ff42a3800b0ffe 0x7e612d880501a6))))))))) (q (q (q (q (q (q (q (q (w 0x83436285af0079 0x20444e789c90ab2 0x15bc3fc88090c4e 0x39ac40385df0c62) (w 0x184c6d480290c1a 0x1cc407c85130a1a 0x1ff42a3800b0ffe 0x7e412d880501a6)) (q (w 0x3e63138810807b 0x186c408858103cd 0x1ff4402800b0ffe 0x34c12d8117100e) (w 0x3d9201ec03d101e 0x7e601e880d0f92 0x19b4432859d0331 0x135c23b81310ca6))) (q (q (w 0x66c0fc89670b46 0x203c01e880d0ce6 0x22bc1f541f98fee 0xa40b586c50dd6) (w 0x300421588d90506 0x204424387d91906 0x203c78a8ad903f2 0x1cc43fc88090fee)) (q (w 0x34c3fe825b100a 0x2f9a0fcc00b0ffe 0x10ac1b680290476 0x162c2c688d915b2) (w 0x26ac49483f91e2a 0x20444658487101e 0x201439887f91012 0x2c3ff87fd04b6)))) (q (q (q (w 0x75e0eb87bc841b 0xae216dcd7911b1 0x144c2888b190c1a 0xae458c850c87d7) (w 0x8ec214860f0c26 0x189c16d848507d6 0xfae56c864103ae 0x1c0c306827317ed)) (q (w 0x2c643768e6b0a1a 0x23a43a14273890a 0xcf428683030b22 0x9cc15c83c50c1a) (w 0x2de42714273890a 0x9cc4d483f91632 0x2024562878f02ce 0x201456c84330ff2))) (q (q (w 0x189c00587ff04b6 0x1cc43fc8f1507d6 0x1ff401e825b100a 0x834320800b0ffe) (w 0x9ce06981f91026 0x1ffc148896f1cd5 0xf4406867d0016 0x96c402853d041a)) (q (w 0x45c40380d30ffa 0x7e44098273101e 0xc0e3fa87fe8573 0x19f412d88050016) (w 0xae408b8807101a 0xf4106800b0e62 0x34c3fe825b100a 0x7e44098273101e))))) (q (q (q (q (w 0xe3416d8d7683f3 0x34c39887fd0ffe 0x83612d88050016 0x184c3848c631b51) (w 0x39ac286804717ee 0x8345bc833d0686 0x1ff421987ff0ff2 0x201400580d30e62)) (q (w 0x3e2106c35b04b6 0x201400587ff1802 0x215207cc20d04b6 0x96c4028f150a7a) (w 0x34c07c820d8ffa 0x1cc418187fc81f3 0x257c12d88050016 0x200c01e880d0d06))) (q (q (w 0x36e2139c0d303f2 0x2a415cc0e50f0a 0x140216dce531642 0xc0e214811d004a) (w 0x140440886c90555 0xc0c07281d502d6 0x3e43fc880905b6 0x74c3fe84fb17f2)) (q (w 0x11f43ff820d1ca6 0x203c00580d30e62 0x75612d880504e6 0x39c07685010851) (w 0x1ffc3fc880903aa 0x3e400587310ffa 0x83412d880509f6 0xc5448541d581a6)))) (q (q (q (w 0x1c0c2058001004a 0x104c1b686ed0d9a 0x242a139c6131892 0x25a155c343073e) (w 0x74c13982ab004a 0x20243098c490a1a 0x1ff421987ff0ff2 0x96c402800b0e62)) (q (w 0x201c08b880f01f2 0x9ce069820d03aa 0xa439887f90269 0x83412d88051b52) (w 0x34c3fe800b0ffe 0x18346d28096826b 0x204401487f9026a 0x20141398da90c4e))) (q (q (w 0x1ff400587ff04b6 0x18346d2409781a6 0xdb4366840b02d6 0x20446dd80970556) (w 0x1fe440480290c4e 0x9cc6d480f90e62 0x45c407825b100a 0x1ffc10681d5100e)) (q (w 0x25e06987fd0016 0x1c1418a804d1245 0x194a09ace0308fe 0x242a148c6810522) (w 0x2fdc1f380a3026a 0x380c37687050e32 0x63c67b41359b76 0x19ec2e4866f0a6a)))))) (q (q (q (q (q (w 0xbf4134881309a6 0x1d846698812831f 0x63c68483c90632 0xa444088113026a) (w 0x109404b85130afe 0x1ffc3fc880904e6 0x2c39887fd0866 0xf4406825b100a)) (q (w 0x203c07c81f91006 0x8340ea8807022e 0x108430c409781a6 0x27fc28186430472) (w 0x9fc5b2878f158a 0x201400587310ffe 0x25c069820d04b6 0x20443408c7681f3))) (q (q (w 0x1cc43ff809701f2 0x203412d88050016 0x8340fc8803007a 0x191c215403d81a6) (w 0x159438e8200812f 0x13ba069c1170d06 0x10041b98201099e 0x2c06985a281f3)) (q (w 0x95c26e40d384b6 0x3e4069836f09de 0x96c1ae84010aca 0x203c34181171ed6) (w 0x200400587ff00c2 0x1c4440740d3807a 0x200400587ff00c2 0x15a44af40f9807a)))) (q (q (q (w 0x201c066825b100a 0x1ffc030880f022e 0x203401e88010016 0x200a069c0f901a6) (w 0x200406680d31212 0xf600587ff007a 0x2c3ff86950199 0x1882069c03d0f0e)) (q (w 0x1ffc30d88111a8e 0x3e601e87870016 0x168c2cd82850ca5 0x3fc49582a51f92) (w 0x2c3ff8f110236 0x34c4008455007a 0x63e01e82a4826b 0x204c0c78fc910f5))) (q (q (w 0x34c4008455026a 0x2bb407080a8826b 0x1ff4398820d0153 0x96c40287f9026a) (w 0xf43c3800b0ffe 0x1ffc16e8a1281c3 0x4d601e87870016 0x204a070c0e11006)) (q (w 0x19ec408874d0a52 0x1e1c00587ff0d02 0x2fc0c7c0e1007a 0x19cc3958810817f) (w 0x200c24480bf1026 0x2c3ff80e1031e 0x118a05fc03d0f0e 0x2fbc57385b1074a))))) (q (q (q (q (w 0x202427d820320d6 0x2034069825b100a 0x3e440780bf07ca 0x3fc4a0880681c3) (w 0x1ffc788811b01c2 0x1154196803d0016 0x34c40081351006 0x20443a6898681f3)) (q (w 0x203401e825b100a 0x32c050418f817e 0x134c0c780a18cea 0x200c22a80f91026) (w 0x2fc0698801026a 0x115426980a081f3 0x3fc788811a8143 0x384403831d088e))) (q (q (w 0x2844098455065a 0x2c3ff84951022 0x200c07c803d0f0e 0x34c40080bf026a) (w 0x16a475d866081c3 0x2d341e887a50542 0x28440980e10946 0x120424a84931022)) (q (w 0x1ffc3fc880901f2 0x200401e87870016 0x200c05f880d01a6 0x1cc405440d3826a) (w 0x20143fc80d30ffa 0x1e1c00587ff04b6 0x2e05f83e5007a 0x409a01ec4cd0ff5)))) (q (q (q (w 0x143c01385830d3a 0xa7c68340a98a22 0x2f6c61088690af6 0x2fe31a89c90b62) (w 0xea2069c24f0015 0x38618c85bd097a 0x248207ccda50af9 0x2a09ac5b11112)) (q (w 0x1584005417182e2 0x75622a8778831f 0x7e63ea81950d85 0x3ec20c3c1870015) (w 0x121c4fb420189a6 0x8365e288388407 0x6b627581ad0f41 0x22da127c07d0f85))) (q (q (w 0x14c212bc8a512f6 0x20ea12dc52d1d56 0x9ce41e883900c2 0x20ec129c2530015) (w 0xa4602686b8850b 0xa96086800300e5 0x1eca16dcd250015 0x2ae430342dd90a2)) (q (w 0xc562ad800a8607 0x2e4218cc5670015 0xdb414686331622 0x18d41eb80f70e16) (w 0x5ce0b9800a851b 0x225219ec59f0199 0x18a4468435b9826 0xea629f808286bb))))))) (q (q (q (q (q (q (w 0xe4e3358a390725 0x29ca12fc25f1701 0x188c45443c98756 0x38ba1f2c54907a3) (w 0x88c2ee43e7853e 0x1fa21f5c6010c16 0x10c15b886b03de 0x9f4090811b057a)) (q (w 0x152c46e43f981be 0x116c630440b8a82 0x1df4030876c8843 0x61400544238ede) (w 0xe663128398830b 0x16fc2de8fd300a5 0x14e31a865d120e 0x95a212c02f0f61))) (q (q (w 0x1a044b344638c4a 0x256c2d78f0a88fb 0x139425184a90ce2 0x11fe27483cb07aa) (w 0x3042240c6251fd1 0x9ec6c4895b1592 0xa6456e895a8927 0x13a415b83cb07aa)) (q (w 0x31a25ec2190426 0xa2a063c43700de 0x2f8c1d5821305a6 0x1164265827111da) (w 0xf6c2738e1b0492 0x152c03e80e70106 0x10de03e87a88517 0x137641c88431066)))) (q (q (q (w 0xdfa1b9c3730275 0xfaa271c4cd09a2 0xdbc34081b909a6 0x1eb42d587388373) (w 0xfae15f86f709a6 0x5f453482691259 0x1ce431a85ab16be 0x36ec1f58c5f0cf6)) (q (w 0x14340e981b90e6e 0xafc37b85671ca6 0x100422a84df059a 0xe541c0872f09f6) (w 0xbc39a875505f6 0x10cc39e840f1a46 0x17720bec00b0592 0x15942bc84ef09a6))) (q (q (w 0x5f43f686830c36 0x103c0dd82fb06de 0x115401782c90866 0x24420bec73d0802) (w 0x2a1401941b99326 0x2d7c3d6875b0542 0x1254248801f0ef2 0x138c60287390372)) (q (w 0x5f431182e50e6e 0xbc22a87550e6a 0xb2415f873d081e 0x18a417a40338866) (w 0xe6c315417d8066 0x1cdc0be82ef0e6a 0x5f639e818f0c46 0x1ce41648a9b2059))))) (q (q (q (q (w 0x3ce417c844f0c9a 0x6e639e803302fa 0xbe40dc86250fe1 0xce164803302fa) (w 0x107426f80690f45 0x1cdc1c082bf0dee 0x1d0417187330c4a 0x2762034c2c90066)) (q (w 0x58c1298873037e 0xcc16480690fe6 0x69c00540698e9e 0xcc818874082fb) (w 0x133c1bf41b98592 0xb2439e8665155a 0x1ce20dfc45b00d2 0x1a417b81bf0372))) (q (q (w 0x18743f640698c52 0x1d04034873500c2 0xd5a0dcc2c90066 0xcac27c822b0156) (w 0xdbc1ca82550c16 0xcb420084610aca 0x1a0c0dc82f905f6 0x1cd403087ed022e)) (q (w 0x1cf4019874100d2 0xce16481bb036e 0x186c39b89ef0c41 0x1a639a80330eae) (w 0x309c58c82b90495 0x2ae0e984fb1682 0x10ac2438b411631 0x2d140e980ab01ce)))) (q (q (q (w 0x348c27d8ad91ca6 0x85439e840f0eaa 0xb2416682bf0dee 0xbec1c0872f05f2) (w 0xcc3ab806910e6 0xb3419e40698e6a 0x1a439a80330eae 0x129c5a6869680d3)) (q (w 0x2ae2c88b190e7e 0x1a20dbc38d09d1 0x6e616487f10c4a 0x14dc7d48ff11a45) (w 0x2c640833e8377 0x14c45b682fd0eb6 0x58c01d82cd0e7a 0xc5401987570592))) (q (q (w 0x6ec39e840f0e66 0x30c49241bf8592 0x87c37286ed0457 0x92e5f78a9b057a) (w 0xb2415f86f7042a 0x162c72981d300d2 0x2db427d8bf9168a 0x1cbc3aa82cd0e66)) (q (w 0x111212ac0330eae 0xa341a287f3201a 0x2d0415e824b041e 0x95417184511536) (w 0x2d140e9857f0b16 0x6fc3aa84fb1ca6 0x85439e81b90376 0xb2416682bf0dee)))))) (q (q (q (q (q (w 0x1d0439780330eae 0x407c00541b980d2 0xb240dc87ed037f 0x2d6c07b8ba08373) (w 0x311207bc635095a 0x41c2578d031fa2 0x3fc12687d08497 0x2fe42e1425582c6)) (q (w 0x159c3aa873309f6 0x47c03281a70ab6 0x162c07b82550b96 0xa5c10781cd03de) (w 0x2a6c54f82bd16ca 0x85439e86250e6e 0xec16682bf0dee 0x1a439782c902c6))) (q (q (w 0x2c0dc80330eae 0x348c30f87ec8077 0x1f4207bc5370fce 0x21cc691800b1346) (w 0xec29b80f7037e 0x1d5c16480690372 0x1a6314803b8066 0x1cd4243867f0855)) (q (w 0xcc3ab82cd00d2 0xce01d86230e6e 0xaec14b824d0e9d 0x3fc03281a7041e) (w 0x1f7201dc11b0242 0xec034ce3f0c4a 0x58c0b0873d0ace 0x8a42bf83028077)))) (q (q (q (w 0x184c3ad850d080e 0xb4c6d48f090c1e 0x1a0480387351c7e 0x10cc0dd873d0c4a) (w 0xec60487390e66 0x79a07bc6230e5e 0x410405541b98a12 0x129c0a78d188157)) (q (w 0xccc27484e70a3a 0x6e4055850d0672 0x13ec5f78b411b62 0x8a40d3855b0eaa) (w 0x1d6c021806500de 0x1cf4784811b0242 0x6ec0b18161042a 0x3dc3ab81450866))) (q (q (w 0x302439c86f70e66 0x1cbc15f800b0076 0x1cdc03487370c46 0xec80f87ec8077) (w 0xee39b8bc30016 0x188c39786f705d9 0x1cdc099873501ce 0x1c2c71d891e80d3)) (q (w 0x2d045f784850157 0xeb43ab806915b6 0x39c15f86f70a76 0x1cd4311872f1056) (w 0x3f1439e861b10e6 0xddc1b8837d0266 0xb2c63787370076 0xddc1b8837d1de2))))) (q (q (q (q (w 0x1d5a07bc74f0076 0x1ce41658faf00d2 0xdf47e28ef101ee 0x1cdc01d837706e2) (w 0x2fbc05540698266 0x1a424284791682 0x1d543ab84fb0a76 0x3dc39c8b551f5e)) (q (w 0x186c397887301ce 0x1bdc39e8ef10c46 0xdf47e282cb057e 0xec1bb83710e6e) (w 0x1eb2034c1330e6a 0x1cd437b82bf00fa 0x1cba055c0690266 0x92207bc5490c46))) (q (q (w 0x1cba0a7c27d10ba 0x1cf434086230d3e 0x4cc39a80ab0eae 0x1a639b806901ee) (w 0xdf403481bf0ff5 0x34c01d837706e2 0x2ae06684a080d3 0x27207bc0cd0869)) (q (w 0x6c01d409d8802 0x4ce26981a28077 0x2f5a0b0c0f50d61 0x19ec1974163822e) (w 0x69e2b98dc28347 0x2dca0e6c02f18e9 0x64c0664215822e 0x9562b98b888327)))) (q (q (q (w 0xeca015c2c10055 0x151c4fd428d82a6 0xb060f986028573 0x396a164c53b18b9) (w 0x19cc0d242ed8c6a 0xaae2a482aa834b 0x179a070c30b01c1 0x152437a42ef8b0e)) (q (w 0xbde072856c85eb 0x2a17cc4fb184d 0x89c0054225844a 0xbee2aa800a844f) (w 0x2a181c5630015 0x8a4005432f8aba 0x6860d0800a8453 0x2a111c2230015))) (q (q (w 0x2040054197832e 0x1ee03d800a8103 0x2a03ac0750015 0x604005407980f2) (w 0x5d60ba800a8303 0x2a03fc07f0015 0x15d42d0400b833a 0x1a6034874e833b)) (q (w 0xd3a1a2c47b15a1 0x14c21bfc455013a 0x272c2254395830e 0x272c22643ad8596) (w 0x26c425182cb0767 0xd3c03284510e6a 0x1a427483c306a6 0xddc1be837f1a5a)))))))) (q (q (q (q (q (q (w 0x1ccc39e831906e2 0xeb21f5c0330596 0x1cd4228835500ca 0xdfc69683eb090e) (w 0x1cf401987330632 0xdf41b882cb00d2 0x39c0b5437186ee 0x75c60c89b50d9a)) (q (w 0x320c243836d0226 0x75e2a48dbb1666 0xcc03480e70aed 0xdc21bbc73d031e) (w 0x1cbc21985490376 0x1f9c165852a8377 0xb2e39c873d0b92 0xb4c0f380971a69))) (q (q (w 0x25c6bb437d81ce 0x25e073835f0a16 0x18d44d582351b3d 0x1ccc1b88c050e72) (w 0x143410182d30eae 0x6ec41580970a1e 0xddc39780e700d2 0x6fe0df88728407)) (q (w 0x8d659182038406 0xb2e39e83150595 0x25406a848b1a61 0xbe45a08a271e4a) (w 0x8ac165875509f6 0x6ec15e82b703de 0x9fc07986290e5e 0x1cd403486f7057e)))) (q (q (q (w 0x6ee11a88730406 0xbc11ac67b0271 0x3f9439c435f889e 0x6ec3ab873d06be) (w 0x1a413f82030e6a 0x6ec7f282ca8377 0x10c20ddc06904fe 0x6ec3a080331ed2)) (q (w 0x6ec7b387408067 0xbfc5f88c448407 0x128c21d80370c26 0x340c491875b196a) (w 0x1cf437b82bf020e 0x15240dd874100d2 0x1ccc314872f0f5a 0x37c00f80e308b6))) (q (q (w 0xcc22e88730406 0x15f4029818c803f 0x9fc4948d9f071a 0x3694314872e8067) (w 0x367c1c68f270066 0x19ec39c86351252 0x80c06f827f003e 0x1a439e86f7057e)) (q (w 0x6ec3a084df083a 0x6ec6188740803f 0x92a019c01f0eae 0x122c3d68307032a) (w 0x1a437b82bf0066 0x7c3ab81bb0e82 0x1842298756803f 0x7c39a81bb0e82))))) (q (q (q (q (w 0x2c447d5401f837e 0x1d3c00f80d28067 0xe84061809480a7 0x26ac265406989d2) (w 0x1a4c10b40c395ea 0x1392101c2f917de 0x26b43a9406980d2 0xc142e182c9082e)) (q (w 0x3640ec421799ae 0xc540be42bf8866 0x14c40ff42cb830e 0x5e44ab8b1c86bf) (w 0x13a409f81ac86e3 0x4fe1e18401118a 0xf043438f071765 0xb9428a86050c16))) (q (q (w 0x6b61ab835308aa 0xfdc0498157027d 0x3f40d684050802 0x18c40be817102e6) (w 0xcc2049c6290436 0x24d4049820f12a2 0x18a410d811100f2 0x24e1b8800d002a)) (q (w 0x231409fc1450f85 0x86c4b28455035b 0x1e400688eb10ea 0x34043e142e58642) (w 0x16bc02c8b75116a 0xc846fc88fd0a5e 0x446088850680b3 0x1e4088805900c5)))) (q (q (q (w 0x61c1908df911fa 0xc846fc88fd05ca 0x1661b88ca3030e 0x18a4049831f0435) (w 0x5f202cc18500b2 0x23f2031c22702e2 0xd7c6aa83250a0e 0x61402c8ab103fe)) (q (w 0x33047f0405986e2 0x5d432e80530c22 0xaec107817d02ca 0x18ac126829704da) (w 0x14b42d78d5511fa 0x1fc473b80630386 0x5d42fd817c80c7 0x23f40318b2f0f86))) (q (q (w 0x128c53d40639aaa 0x23144d988a30cc2 0x23ac43a81450242 0x19479887c30542) (w 0x16bc1dd832700c6 0x18ac6aa88fd0a5a 0x5e455881ff06be 0x34c4d9812080c7)) (q (w 0x185c703409380ca 0x10a41c482de8223 0x1a3437f84152026 0x4446b086c50d96) (w 0x48408d82f70086 0x39c196887502e3 0x18c31488a301a6 0x2e3c4ae417589fe)))))) (q (q (q (q (w 0x328c5518063116a 0x1fc59742e582ea 0xbcc2288b7506aa 0x18c3f882e5063a) (w 0xfb2172c1751946 0x21d40d6831f8802 0x209c2e488fd11d6 0xb9445180930436)) (q (w 0x18c0ba8aa31946 0x24e49f821a80c7 0x5d659080451ab9 0x5d469482711e49) (w 0x379c548892d03ee 0x73c01c86c4835b 0x18543b4823f1ac2 0x1a441178d608073))) (q (q (w 0xe45fa41cf8d8e 0x17640d681cf0d9e 0x21d4090806f00d6 0x249a01cc9b311d6) (w 0x130c73a41ad85ee 0x9f476e83f885cb 0x164031432181be 0xc82031c18700b3)) (q (w 0x1a62192c87511d6 0x70a193c7852026 0x38e2111c2270446 0x5544594331890e) (w 0x134401e4155911a 0xd7e3398688807b 0xfd21b8c4570819 0xf1c7c043778b66)))) (w 0x420434e870f0e02 0x1bfc06f00d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,1450149),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496821),(21,262470492258846274375459053589),(23,123709488275657),(24,631422266118165427859403776105),(25,314473646348532921974772826128),(26,3911173667720197144607),(27,51682885550111),(28,5111474265823807151170242191343669),(29,89619191332988),(30,9150598493086072537208),(31,170159794802603161202575332369863822295071),(39,2292184664666189849318529146650663),(41,9798992004),(42,8560329700476370624647),(43,42374010715946587046437488984683856004),(44,76170886749221838834835561),(45,468418346611146757),(47,109414159147143),(48,123703179010133),(49,76170886965403966797455465),(52,563003285909815356),(58,9731907719),(59,77077876451015018109108344),(60,13490004103),(61,9731907717),(62,3911146639524423548959),(63,13490004101),(64,13490069641),(65,6980034645),(66,5435965562736259444524163438542852),(68,1153061708313092311),(72,8892267504963593543837),(73,76170886965419914883809404),(74,37782510945688110338949180),(75,563009883583717429),(78,123709689569481),(79,2535581006945192283979031268155423),(80,9408979020254092648649),(81,44534247596041),(82,20106723626711015559700079660293570564),(83,144297005506052078873583234401654205333522),(84,153824911860975420998410559714690152341510),(85,8322211907),(86,72239811696543703319511174),(87,62871743399174749788635270),(94,262468980880201815603684622340),(95,314474553079791146386464628802),(97,170159130188587935166052737932396421726238),(99,172884214037722247280678532815382204817417),(101,1148557008301678808),(102,8322211925),(105,1499188),(108,139103723774005),(109,50583239565331),(110,1148550411231813822),(112,572025879065714767),(116,9408979015306290380975),(118,55531041890309),(119,468430992672219143),(121,4686036002956273795125),(123,8322375767),(124,122106193817089299616407615),(125,702644564997996597),(126,954845044417790005),(136,247613700187312731283102154756),(137,37782769240634789804351524),(138,900809544128471145),(139,2040039),(145,140754602934335),(147,4685981958661099618352),(149,14462715784781162397702),(151,122060488810643),(153,1148541615004549206),(154,4685981958661636341798),(156,77380661330765482903134408),(157,8043501078399339872396),(158,8191322699826899525640),(159,9297731038479125323842),(160,110016861820450416187842604),(161,1139537164662710374),(162,572015433302425631),(166,8302007728900203085969),(167,38386567941544214578569236),(170,74961296923356459604623391),(172,32040223829836485148057604),(173,161631296610310),(174,8523538463),(175,1148544913673740489),(176,8043753310768690602117),(177,9445881520549575508174),(181,1315079681447600132),(182,1315106069726666756),(183,8412679134459850465366),(184,3689731660297085034516),(185,15369281588),(186,36573806527532011868184583),(187,139103522553943),(188,9298239987019668201577),(189,57181517430831),(190,1044931881714614408),(191,53332018831433),(192,12282355879),(193,534854477731978015660810477628),(194,12282290311),(195,15503646887),(196,9445795932904865898549),(197,1044962119425319062),(198,4686036000755170132021),(199,16175145189),(200,69521425950597087592112275),(201,504453191883726920),(202,53331616145439),(203,1450151),(204,1148522920622260345),(205,1148557009375387855),(206,171520924371698959144977193805694269505554),(207,68727664648261),(208,1450121),(209,77077913344504263832076450),(210,631425893486037195491114459298),(211,33853944789819433645621292),(214,3837305613436785696773),(215,18611342099260499994968271632409772081),(216,131956026753228),(217,1806001728584532012),(218,8560320643241886785589),(219,59929893929037),(220,2150190464163683096357859592552452),(221,968354193227153461),(222,2150185507567564412954014323359748),(223,80273342496888),(224,68727664902197),(225,102266259734690),(230,626470506219336878835113705648),(231,118780651423218772132020228),(232,77078356138402034041987222),(234,8302034750497564631185),(235,20771641868175169650740369753394151490),(236,139103657705574),(237,72846340893926240267346056),(238,16644776003),(239,1008892084880842760),(240,62870636581019528467644549),(241,9408956492909435781240),(243,486445391383535689),(244,38552297649236088443385209427043041416),(248,1148541614534877319),(250,468430990793498671),(252,20771337609740637496645279236191780895),(253,16643981364),(254,1117010363385913439),(255,9298194951023394496617),(256,1148550411634614487),(257,2535600813381837659193619037437956),(259,76775645059170552631640265),(261,138546988941399),(262,1135023666544517213),(264,4644981316286167174668517970034741),(266,9408974511706595901630),(267,171522419773474154223785378106888681963524),(269,138552828133500),(272,4169432591650964299855),(273,132503634845858),(274,11879686289),(275,16174686381),(276,16174686353),(277,68725987041340),(280,222855202075917003446466691076),(281,68916151235377859568246837),(282,77077913367027761742012616),(291,9445881515601102069975),(292,25994598643619853163020308),(293,262472607989711064418839183391),(295,76166901905686810495361090),(296,8523359642333554999349),(297,2039991),(298,277331515718263861816842534956),(299,1144053407936053374),(300,16644489269),(301,77077581330131986209357958),(302,1080981019094589574),(303,69826370838587),(304,69826571919377),(305,8892375605649576943782),(306,8707800064226497896581),(307,139103656788052),(308,69827377619015),(309,2028451431934945550567630908325894),(313,963886880704634976),(316,3959857172),(320,1819524076030214197),(322,16711860310),(325,168800160858396482551150656328041656500277),(326,77380661375801479176364177),(328,25994524856627063637032964),(329,633902378470208070085325897885),(330,37783101282028116576337973),(337,262463237744553761984500391940),(338,5639163528150468646624258305368070),(339,38085074311363110877102110),(341,36573732668494825799581704),(343,139104327958615),(346,631415616657173125778357067908),(348,4612194980716322824252),(351,139095066730549),(352,572014334193311791),(356,906210194384832747672766627910),(357,8892371075659052908680),(359,68725651234869),(363,33853944789817235360546820),(365,130857387729079),(366,117656267702332),(367,11953940561512800755716),(368,11953940565911115702276),(370,1416266117774905645673293251934004970797629460),(371,8389001245),(372,1031448024021803156),(374,69827377463343),(375,802222928558244474498472001585),(376,972894631258914949),(377,69823399142073764716929186),(378,4612231009512804917256),(379,46732801024005),(380,66527366520839),(381,15638257893),(385,15638241481),(387,4612163453320042184735),(392,12027664488512367419398),(393,12027736546106405347334),(394,16175145191),(395,20771479608898944900327322833949736978),(396,16175145161),(399,72846340961486832418758792),(400,58278545891357),(402,138546787033117),(403,14942277077604128309252),(404,1080982120351064196),(405,1035945575865442438),(407,15638257865),(408,563009333559468085),(411,3837386682628326154249),(413,8276203600957061104902096953032733),(414,53332153114692),(418,68725987041311),(419,9408924972110761762992),(420,963886878959501365),(421,77078356115907128467931293),(422,7969952821472054550660),(424,9408852905719019249717),(429,1008922871139590228),(430,136353737015396),(431,77078356138414129341022365),(432,876630),(435,544994385696727110),(437,802216581217963555740656402436),(438,15053020595190753755202),(440,1121528813467656399),(441,7563885732482891530380),(442,9371959417022582866041),(443,4169450606599632183369),(444,1121520016971981000),(445,468427692728459272),(446,4612149944720049119285),(447,1260136400722547094424145385844327162080018441),(449,3911124121526823665684),(451,4686036001855420047430),(456,77380144830940816575168676),(457,9445881516151394861261),(458,127558852591799),(459,37783101295547712356818964),(460,9335065928871405625372),(461,1044961016020639797),(462,1787969188669849618),(467,68010121097625910757654649),(468,544997684231725141),(471,572019280922140745),(473,122060220710920),(475,7637744768020833730696),(478,77077913330977522031362210),(479,1769950940997263366),(484,33854018585813373099032620),(488,139102583029846),(491,68725986926609),(494,3837359656632313847816),(495,9445818456959243444425),(497,4464621033075992436809),(498,9335016338144791019593),(499,69827176570927),(500,170159960956102633712153737105174216163372),(502,70126220946838673564442760),(513,8523751471),(516,113262516625542),(517,1117019159009239113),(524,1013427027905683604),(525,13503584177088541343790),(527,131953610326076),(528,1013427027636887685),(529,9150598488138068394000),(530,1013428127147917342),(539,6715092277722796859458),(545,8486515701484524347494),(553,53332153114677),(556,314470926044037348120746016821),(559,572025879065509935),(561,139654957023358),(569,52232909922324),(574,1139543211977056444),(575,23294801069580369896888795490537144192329010495519),(576,16980295862),(582,62128917159965),(585,153825244086824919354070515222223807430687),(589,12839492374438441811996),(592,8322187331),(604,490925348289355796),(606,2292174757820812967930894290919455),(610,572025875709927444),(612,1010191112170186327141122588703),(613,2555846082063747991168796903096350),(618,4685981958661636489263),(621,468430991934496847),(622,116560447152201),(630,1008923978503094368),(633,69521536649081426923864264),(635,77380107905920325609824401),(638,213861857525859),(642,20605184110272963916698432820180697116),(643,138552827437180),(653,139103255052384),(657,84023517438316390830374918),(658,414377898989232148),(659,69827377684511),(665,8781695141207319584934),(678,123315045795675641727344706),(679,1148550411634647238),(680,139103523487844),(683,1153060609002537133),(687,9445818459157327061168),(693,563005484463366197),(696,171522419773481582771305854493759403147308),(699,8560320682276428357652),(701,8523726907),(702,1819524075560099884),(711,2150183033803548788914180938383432),(712,13429788193594314162220),(713,37480722248663321169739820),(714,9335137996365947764900),(715,7896165796796355649622),(722,139096744452180),(723,77380587431177754084917405),(724,507949),(726,1135044003818602549),(736,572008835024666671),(737,20937612818534210775861838628795260994),(738,139650191564853),(739,463926292795432998),(741,53332421566486),(746,508963389520125997),(747,262470492037476332792856092678),(748,5704736821),(749,3911029531088892821543),(754,69827377741871),(763,30225580730828577084637190),(766,9298239993615932465205),(767,172881721430971722680908198335741566500908),(784,2039860),(787,2072628),(789,1876020),(790,1744948),(791,309519165886895822622431567876),(793,1842040974185308206),(798,2515298597341651348065471051612188),(799,18777536198221792527885992874081648684),(802,563017579627978772),(804,68726724927524),(806,9408924968811623014608),(808,563012082338471996),(817,77078356133924276428005582),(818,9408924968812025651401),(819,2150175605558739445823429243478038),(838,1751936540138848260),(839,4169432590548365320228),(841,1787965337157812228),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,77380586976267456502898741),(850,3252489),(851,3318025),(853,468430992873848879),(854,3318029),(855,563012082606710804),(857,2039932),(858,1148536666665377993),(860,25994340227052891329839108),(861,139104864895060),(863,11053788212023427829520364771494414675446893920287),(864,3318043),(867,3219749),(868,3252517),(870,3350821),(872,3252519),(873,11510719343019883405950588950189903430764974407746),(874,3350823),(875,1769972931565568044),(876,1787960941393371154),(877,1783483730447679532),(878,123153825923132),(879,1819512527466643500),(880,1842030525603495980),(883,2271773491464582780496249394085892),(884,18611342099259593226771535723690819600),(885,14352044320389790793794),(886,14499618272979467206722),(887,32038969473756370651242500),(888,1787965338030366724),(892,2150183033198864486649485104529412),(893,4564084443848759710052496832069705),(894,3252549),(895,3318085),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(905,16711942240),(906,574474001738252496559116836999),(907,999917328065290387),(909,38387859393793699971702821),(910,77078319244940828349309135),(911,139102583947294),(912,53332622827593),(915,3318109),(925,53332153065545),(926,131951194325124),(930,2990429),(931,20605184110272661353157096541172285468),(939,1008886589873487968),(940,8302034751047588880529),(943,309519165997544756919897989124),(945,21103989431939094691250178431488901150),(946,1153061707843297487),(948,54429382639636),(955,69827377405983),(956,8302034751047320445073),(960,9408875425917187055816),(962,1824004582758588422),(964,7896161295394677637173),(979,614083549339026091572433305720),(995,9335137996365679403184),(997,633901773527669405504108732564),(998,4612194982366664106037),(999,1148557009375518910),(1001,33852395074151213481426960),(1003,138548934582325),(1004,563005485268770869),(1005,65289853472988666008936596),(1007,10810246937490305335305),(1009,633902378470253114878900584605),(1012,2150098844208105591415719610859524),(1013,498227553768943085896983434676336578854958),(1015,8301940153461960220805),(1021,1117012568181407864),(1029,2576121063724932449364843182899244),(1035,77078356133924276428005577),(1039,40135731363845),(1043,8892402627247341117606),(1044,1031443076219117701),(1045,55531981676597),(1048,14942186967674604535812),(1050,14352138904777051815980),(1058,1013431976379195590),(1064,8523317279),(1068,1004372543476129854),(1070,69822545387549),(1074,1153061707239080118),(1075,10133602312),(1076,4612235519711716900941),(1079,9335137992517187469517),(1083,7583809553),(1111,468426593351049284),(1119,468430992672546863),(1126,17614238560735380151424580822768017425),(1138,53332018634781),(1144,55528894382125),(1151,463922444504809545),(1152,463924093772251215),(1153,1080990366620917865),(1154,5704687638),(1155,69827377741886),(1159,68725651185684),(1161,53332152991775),(1162,46733271195701),(1163,1148536666665394383),(1164,68725987065933),(1165,314474553042897657137050665020),(1169,4899127313),(1170,68725987065947),(1172,69827377725500),(1174,495453140528439366),(1179,1751958533391613983),(1180,1148557008301646014),(1185,69827377872990),(1186,2576143349063638848935083852873732),(1187,7933005284632488460420),(1188,8389042221),(1189,69827377872958),(1190,8486529217774857560160),(1191,972894631259349140),(1193,1139543212245655740),(1194,16979525716),(1195,1044962120633344135),(1197,262470492037476332793191841836),(1200,1080989267109290089),(1201,572019281996005438),(1203,1153060609002676412),(1204,7969952819276588228755),(1205,38388006967725949421264902),(1206,1148522920622260386),(1208,2576145825548438615441329004773407),(1209,46733271146501),(1210,37783433377475084505653256),(1211,15301640244),(1212,67623522172948),(1213,16979255381),(1215,1966243),(1216,72846340961476933524832328),(1217,46732801359901),(1218,16711745608),(1220,69827377725493),(1221,7583793169),(1222,69825498636368),(1223,1008859098793811989),(1224,62128917299273),(1225,68725651447861),(1226,4685981958111545188425),(1228,8523218975),(1230,9371972920119112179817),(1231,262473514794756239832910438404),(1232,85767611654165),(1234,1080925488924762133),(1235,1139514621251829917),(1238,123616465476733269268643844),(1239,90713266470932),(1240,68725987065941),(1241,1134975281522974741),(1242,454914145604149268),(1243,1080989267109322861),(1244,68723033915421),(1245,62128917282889),(1246,314474553079809162984198832194),(1247,16711598164),(1248,8389042224),(1249,8389115957),(1250,454914145604149301),(1251,1416267480067650652312376283675285030976348191),(1254,62128917299217),(1255,563012081533165641),(1256,1237012),(1257,16979255326),(1258,2150158270771006149771421127090180),(1259,1148536116775346377),(1263,1026930678417760325),(1264,534854479835249140576971563142),(1268,139654620708924),(1271,68725986992181),(1273,544997683828957251),(1276,572013783363952671),(1280,1122324),(1287,69825297104947),(1290,1315106070867517444),(1292,9372026980913873797318),(1295,62128917225549),(1300,68725651185693),(1301,563000534983155732),(1302,68725986730013),(1306,1564732),(1309,16913473660),(1312,9408924968811623014601),(1313,563017031214342189),(1317,4058752127208035762198),(1318,68727060471825),(1319,100066027806741),(1321,562996686692261908),(1325,1013430327178879174),(1326,972895730301067411),(1327,9150553435095270719608),(1329,116554071703575),(1330,495453140528439334),(1331,9372026980913873535142),(1332,314470321470415540720478142508),(1335,563017031214735420),(1336,130857387212871),(1340,463922444504735766),(1343,8855473099851636269140),(1345,77380144830940816776732848),(1347,4058752127208035786790),(1351,1026930674324283422),(1352,544992186539229222),(1353,1080989268317249641),(1356,138550680191037),(1358,1026930678418055273),(1360,8412670170691841892436),(1362,8855464092651978825812),(1363,1080990369707925609),(1365,9445818456959444779215),(1366,1148550411231887567),(1375,454914145604149277),(1378,382843355748802580),(1380,123314603042287727034376258),(1381,4685972948162437439538),(1382,8275537589216073184804686313168962),(1383,4169459613798752854093),(1386,77380660763244850986926102),(1387,572018182081609791),(1388,53332421550148),(1390,53332421550111),(1391,5704507411),(1394,1080933736537448515),(1395,572019281996062790),(1397,1639378441399312433),(1398,46733808017437),(1399,62128917282893),(1401,14647043593584146268164),(1403,7932996253789706584092),(1405,9371914363979785339006),(1406,1116962534630105183),(1408,1135032458007085123),(1409,68725986992208),(1410,16912310332),(1411,572025879736918076),(1413,544996034964398118),(1416,69827176046639),(1419,1787969188669866002),(1423,1040453574143418569),(1426,999917329072070806),(1427,8302034751047790207121),(1428,1035953266741813278),(1429,309517049676330112222436392991),(1430,468430990793400358),(1434,8389361723),(1437,544994935452770340),(1440,468430992672825423),(1442,486445941273698372),(1444,20605184100368234123130393486312914948),(1445,17046528094),(1446,8523595835),(1447,3984965149811403816965),(1449,1071984270166909129),(1450,1148550411634532553),(1451,468430992873545735),(1454,1139547059529613432),(1455,8523849787),(1456,4501496501875354517541),(1457,37782953708079925550268453),(1458,4612172464368527114300),(1461,8389091359),(1466,1040449725718405270),(1467,9408924972660920205478),(1469,14610330271414000951327),(1470,3221610527),(1474,8043748802220925706402),(1475,68725986992205),(1478,3557064723),(1479,1148550411634417830),(1480,8523218991),(1481,2515281262251981731508037960089628),(1482,1085495069048758447),(1484,74961592143371465166717048),(1486,972895730502393991),(1487,631424382328659081766752018552),(1490,468429891483254789),(1491,999917878961684551),(1496,69825498677279),(1498,1153061708514517214),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1504,68726725271643),(1508,1148550411231879369),(1509,427888698072670239),(1511,279806489139381418888288976900),(1512,8389533741),(1513,8560262142083443769477),(1515,9445881515601102094542),(1517,572025879736934462),(1518,8191327264457543311495),(1519,15053034108739421585474),(1520,69826371133471),(1521,468427692862677060),(1524,5839069191),(1525,3154370577),(1527,57181517684783),(1528,4612154448320548937801),(1530,10847153946333888954374),(1531,807168341448901064183173947460),(1532,3837386691974577856580),(1533,807170154911494033511581073480),(1536,68726255427661),(1537,68725584339004),(1541,109958142754883),(1543,4026900497),(1544,53331683303455),(1546,1148538315999994054),(1549,122608969900183),(1551,53332622778385),(1552,572025879736934494),(1554,7268580177124371767356),(1556,4612194982366663966773),(1557,563012082607030325),(1559,53332488675359),(1561,8486475169636828758150),(1562,508963389319012425),(1568,53332153073695),(1569,307042983687519092713074475045),(1570,2150168177918503742550628840783876),(1573,77380144848956865694474416),(1575,53332488708183),(1576,68725987041367),(1577,563012082338472009),(1578,5704802357),(1579,69827377520690),(1580,68725986992195),(1581,3557007382),(1584,972894630990553221),(1586,9408924968812025192593),(1587,9335137992517186986129),(1588,14227628085),(1590,69825498636355),(1592,5839020054),(1595,77380586976267456502857781),(1596,8707908163812835532964),(1597,68723033915428),(1598,1153061707239088283),(1599,122060287959175),(1603,31435871780660139847598089),(1605,123709756727450),(1606,468422194901835797),(1607,140202833830042),(1609,122604070223934),(1610,72845344589573134576918664),(1612,1842008535035191302),(1613,77380661380308926557970608),(1614,69521425955105635424600198),(1616,100616455241791),(1617,9298194966416557285481),(1618,441403896880578610),(1625,563000534513369133),(1629,572025879535558743),(1631,1035937877672796265),(1633,1148550411634614491),(1634,14026547294),(1635,14966988897),(1637,9150490364358582894712),(1638,123314344747336099095494722),(1639,454892702778163205),(1640,1148557009174143198),(1643,56630687899667),(1644,4058752127208774099017),(1645,495452590638293065),(1646,9445818456959444754633),(1647,161631296610313),(1648,6308945939),(1650,463918595878494230),(1651,4169432590551519699012),(1654,1080990362527146014),(1656,563012082741321764),(1657,1080973868241920017),(1659,1148541614467629206),(1662,1040455223679312073),(1663,69826371084375),(1664,69826371051551),(1665,6107619359),(1669,5838725128),(1670,6510329933),(1674,8412417925680926089244),(1675,1035953270835585129),(1676,2515281262251981731506388558430236),(1677,1071983720276877513),(1683,21763099804354644795244548),(1684,3910970977696532979718),(1685,4169459613798484222000),(1686,1008926177124515936),(1687,77380587593335931865243849),(1689,999917878961954963),(1690,454910296508039221),(1691,116558701961237),(1692,2150173130585465956269840052797468),(1693,4686022496006420889679),(1695,5838725140),(1703,69824827506719),(1704,67625804152854),(1706,1148550411634647206),(1708,4169459613798215843917),(1710,46732801130504),(1711,309519165997544756919495245870),(1712,10773348928149528936452),(1713,52231030431764),(1714,1842020080779714564),(1715,62126568210477),(1717,1035941177416278183),(1718,2515281263158786803703400460992540),(1720,1035937873579024485),(1721,1450046),(1722,119989097659022580941733892),(1723,46733808074805),(1725,12839492374438441771036),(1727,68726724976693),(1728,10847153946334090280966),(1731,68723637919792),(1732,1842030525804879918),(1738,68726725238869),(1739,508967238012370989),(1741,279808000370424893023302664236),(1743,69827377856572),(1745,4058752127208505663561),(1746,68727664844845),(1747,279807395833728110513388732462),(1748,454910297112125460),(1750,68723436593188),(1752,3837377684776531107913),(1757,68725584339012),(1758,563005484866117705),(1759,572013783632502857),(1760,12818817077),(1762,123709488226505),(1764,1035953272043544681),(1765,2271810634803806764752605657825289),(1767,140754468831293),(1768,8389492795),(1771,468425493705203782),(1772,1157565307067269232),(1779,55528894341140),(1783,161085299392611),(1784,21441953300487),(1789,4169450606598088679495),(1792,13429788191944442880044),(1794,1783483730783207455),(1797,631425892858636198657391329308),(1798,46734143561745),(1801,10810242428942808555524),(1802,1157564204669861984),(1805,3557138452),(1808,8389484597),(1811,1117015860944035927),(1819,10847153946333888954391),(1820,68726725247029),(1821,1819512527668027438),(1827,14905541237437054664757),(1833,468430992873914404),(1840,1476534279),(1844,46732801196053),(1847,136347965653055),(1848,1116962534965837911),(1849,1116962534630088791),(1852,9150598490336890331256),(1855,508966138500743213),(1856,463924093772226582),(1860,1144050653183541335),(1866,136347495620631),(1867,1148557008704381135),(1868,1085493418036633764),(1869,9408956494009484279928),(1872,31435797993673398306627605),(1873,68726724927508),(1879,1116958684124717109),(1881,1008876143908749399),(1882,138546787311636),(1884,3837386691973973352455),(1891,77380144848956864352297136),(1892,74961813071883310419484692),(1893,100061397295157),(1894,1008906380478423093),(1895,262474421489161483201370275844),(1896,572019281995980887),(1897,4169459613798484017169),(1900,572019281996005407),(1904,495453140528324615),(1906,3874271165776117669908),(1908,9150666049822886010953),(1909,8855464099249048592480),(1910,8781695141206782714022),(1911,16979525732),(1915,77380587593332631518183569),(1917,122060489056413),(1918,77078356138405333248000157),(1921,1819516378978697269),(1924,4899110929),(1925,4169459613796068098093),(1931,1842034377115516977),(1933,1080990367828877417),(1934,125351037165588),(1937,122106193763037307189305397),(1938,262473816140686350512724017158),(1939,8214690355266556165292224770646037),(1940,1819524075560075308),(1943,32989308690452),(1945,16979230750),(1946,100616454447133),(1947,4169419074803425943564),(1950,70125999545369695016329352),(1953,123151745474580),(1956,69825095983126),(1959,12214853719),(1964,4161183773),(1968,1117002668415320073),(1969,3557007368),(1976,11953981098307493601284),(1977,53331481927709),(1978,468430992874152015),(1979,67707889638215354966122592),(1982,906210496284201217057668710449),(1983,572017632124198943),(1984,802216581217963559589350285382),(1986,1080973873946501225),(1987,1080973869852729374),(1992,54981420294173),(1994,1463717712080592900),(1995,468430990323638319),(1996,8560262142083443753095),(1997,56631157776391),(2003,8781695141207252517064),(2009,16912310325),(2010,9445881505702342918306),(2015,1080922741421121609),(2020,9445872500154771898583),(2023,7932987261437885997188),(2024,180229),(2028,1010196854899879905402200621122),(2035,118761551593494),(2039,139103254085719),(2043,1148541614467752086),(2044,51133398310982),(2046,2211045119104011747347490360803356),(2047,1148557009174143191),(2053,1182081070102560481626322915097160767322308652),(2056,2150170653798176453410861072367660),(2057,50583239294995),(2062,436899746759172127),(2064,1463724857429893124),(2066,544997683157966921),(2068,4612172462718655832137),(2074,68725986926665),(2077,4899266567),(2079,139652271947900),(2080,892973),(2081,68723033800733),(2082,2271892345193887405184151401414660),(2083,9187564039927511056591),(2086,29140346839060),(2088,77380144830927622167199917),(2098,9408961005855583166665),(2112,1787969188669833225),(2114,77077913371533560258347208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14605b80510165 0x25d21d6c00112d5 0x31e31a8387018e 0x12dc063870b1c8d) (w 0x1eac3dd85df1f0e 0x1ebc1d789d30f86 0x31141d6895a818f 0x7021d6c6351486)) (q (w 0x18d41d783ad0b0e 0xb41a143ad8bca 0x70407182430bc2 0x1b6c840869304fe) (w 0x3d240848b4d1486 0x250c2f28ce1075a 0x1eac3d78635018e 0x274c7c387c30f76))) (q (q (w 0x21f2063c15d0bbe 0xa40b6415d8c4a 0x8b46d6823f075b 0xebe36386d704ee) (w 0x271a1e0c2a10319 0x2f6c610886906c2 0x359a1f5c6350b62 0x2f4c02943f584f6)) (q (w 0x154c10383b500aa 0x47202ac31d1a36 0x10c2026c047009a 0x1e403f87570192) (w 0xad460a40c986aa 0x4b4067420798c2 0x39c3148894819f 0xad638988c2825b)))) (q (q (q (w 0xfde2c08dd107d1 0x7a21fcc20f02f9 0x3220f4c32f063a 0x275c60a844b1eee) (w 0xf043da44058632 0x9de13b8f2e881b 0xada207cb2d0479 0x10d667288ff028e)) (q (w 0x10ee0c382fb0a61 0x1fa222ec29f08bd 0x4202002c00501aa 0x22fc808445f99ae) (w 0x29a432e892d1286 0x2532230c63509f6 0x69432944a78c52 0x172426b8d2d0b36))) (q (q (w 0xc543b287e1176a 0x135c705866c834b 0x177c3f0835f1a5a 0x2192256c7970336) (w 0x20f2271c4d71df6 0x12b6462851b095a 0x2c2c49686ab0bb5 0x13ae18c8d2f0b5e)) (q (w 0x19b414b80a50565 0x22042758d2d09ae 0xb4c117822d1bce 0x3b4576898301d6) (w 0x216c45c84ad04fa 0x189444a819b117a 0x231428d81a51176 0xea075c8c50c46))))) (q (q (q (q (w 0x310a01dc011002e 0x13ec0f38e5317f2 0xace3148ca2834b 0x14a256c3191d8d) (w 0x4e0098019003a 0x6617e89d119ed 0x2214073801d925a 0x37247ff85af1106)) (q (w 0x13e62688aaa89d7 0x2b6006807b0159 0x140609780fd0f95 0x34d2281c5571f69) (w 0x8cc41f857f1b9e 0x182a119c8370c46 0x14260c78599044e 0x144e0c781730a2d))) (q (q (w 0x145626981f11939 0x2e941a084db042d 0x150c1828c8717e2 0xdf441f421789f6) (w 0x7a28bc8391082 0x14a600d8011002e 0x20da295c4cf0025 0x3c0a26ec83d09ba)) (q (w 0x14f637785358d32 0x150644a898f0235 0x2644145c4730515 0x31540bf807d0f7e) (w 0xbf46eb447381ce 0x12a42238d190a8f 0x26444dd81950946 0x214c44f87b10642)))) (q (q (q (w 0x2fbc151444790fa 0x22143d7888305ee 0x176423981211c36 0x315431180e7120a) (w 0xa8e78d8641088e 0x386c08282f70a79 0x263c56f811b0242 0x216c44a88c10f6a)) (q (w 0x111e31884670546 0x3c0c5ef8e7f1c09 0x35484086990d3a 0x26ec1ed819500d6) (w 0x1ec408f811b1322 0x241443e8853113e 0x842a084739e36 0xd8422380ff0652))) (q (q (w 0x1374318868b0866 0x21fc03e8892888f 0x39c145454190ae 0x21fc4498991143e) (w 0x3462145c8b110ae 0xc8418284a51bae 0x88443e89911376 0xa2c4bd82af0156)) (q (w 0x3efc443428b8c82 0xa2e0ec828b094b 0x1a2c78d84470a36 0x111e26e80d30c62) (w 0x6542a9c70b1e05 0x11ac33687c3052e 0x264427484a3090e 0x2522aac17f07b6)))))) (q (q (q (q (q (w 0x9fc6018487032a 0x15562aa88f50f7e 0x9fc24384bd0579 0x1554447888b0f5e) (w 0x155630a8d60897b 0x1f6443f82111151 0x20ea108c083090e 0x11ca2acc8390106)) (q (w 0xa8c07f83290042 0x11ce62a84bc8547 0x25245b5829d03f1 0x1ec481a84bd9386) (w 0x11cc43e88a310a6 0x381429a42a38546 0x386c840810505ee 0x263c56f811b0242))) (q (q (w 0x216c44a88811182 0x10cc1b082a30f6a 0x13743188467088e 0xa2e78d828a8547) (w 0x84642b82111125 0x335c1ed8c53014d 0x226418280a79322 0x844041887d10a6)) (q (w 0x129414585fd0436 0x3c6c15184ed1e36 0x21d4127888e8423 0xa8e78b836c8517) (w 0x84406944479656 0x2d044ad421189ba 0x277c56c81a488e7 0x177c4208623107e)))) (q (q (q (w 0x121c03441a58c82 0xfc3d7406984fe 0x1b243a1403f910a 0xb3428944ed82da) (w 0x1f43c145138afe 0x190401d81a506be 0xd7c3c841a58702 0x694320803b106e)) (q (w 0x31540cd87810026 0x1eca01dc08306c2 0x20c1b0803b0a82 0x18c4233821111ca) (w 0x1a4127403b8c4e 0x3154034888f18aa 0x20fa0d2c03b1f66 0x36f46dd8d950a26))) (q (q (w 0xd842ef88410da6 0xe845c38c590106 0x34c24384e909ca 0x2e1c272803f0caa) (w 0x121c04183610bbe 0x20c1b0828b18b2 0xee108803b034a 0xfe0ff86231b91)) (q (w 0x6966e48537036a 0xec0d280d3197d 0x6962368ca48077 0x36c42e18ff9189d) (w 0x188c39d817709f6 0x150c18285df0caa 0x1e4c1af8838849f 0x66c31380130642))))) (q (q (q (q (w 0x1e04429889b0fba 0x3fc5d383dc8517 0x307c49180710946 0x1bb47ba83ae87bb) (w 0x8ac0f7821f0dca 0x9fc4e189c11292 0x14d606988388a27 0x228c81a83dd0a26)) (q (w 0x226c10885df0516 0x150c318846710a6 0xa2e01d887d1132 0x368c04a84e11f01) (w 0x1c3c0ce86330dfa 0x40d462885c306da 0x93c39d88a302f6 0xa2c449830519ae))) (q (q (w 0x226c42988990a86 0x177c32a803b10fa 0xf1480e403b8422 0x231433980ea812b) (w 0x22e40c7839a81d7 0x93e2a180eb06fa 0x93c145c0d31079 0xec44a88bb1102)) (q (w 0x19d4119403b8422 0x26cc00c42119096 0x13d200cc6230072 0x19d43318fff076a) (w 0x3b40dc424f89a6 0x26cc46983090602 0x21dc46740398072 0x15fc0a981e70ee6)))) (q (q (q (w 0x24e41a5824f052e 0x3c6c4bf80190072 0x6e601d806106c2 0x1e620f3c3250f41) (w 0x16bc15b827d003a 0x24e47ff8623052e 0x3c6c0dc89a103ce 0xc843cd401d8076)) (q (w 0x7446f81b98286 0x315401d806106c2 0xed60a1879a803b 0xe62146c6750519) (w 0x3834211828d0642 0x7423288ad0436 0x315401d80610c62 0x1d2461a8140803b))) (q (q (w 0x5b436286cd0dd6 0x90c24881d30c2a 0x264c7518645047e 0x300c4b98c5501ce) (w 0x17c21bec37d04fe 0x1a5c1e382130b76 0x74c0b686c50dd6 0x39c2ec8ea30486)) (q (w 0x315446d82b9139e 0x25cc1be827f1806 0x3c6c00e8e2104fe 0x1dac0a9824e803b) (w 0x222c7ac88770f22 0x21fc4478939052e 0xc3428e42b980c2 0x18541358d9b061b))))))) (q (q (q (q (q (q (w 0x90c24881d30ebe 0x264c6bb8ea3047e 0x213c4b980e70bb2 0x9fc601888b0f9a) (w 0x7415c88851e36 0x28d449c401d8076 0xae6069884a84d7 0x34c423437d8c4e)) (q (w 0xf7606985588733 0x6c2211c01d06f9 0x14405a808d0132 0xff41f881b080a3) (w 0x1bc377405180a2 0xaf4090811b0432 0x2c5c36d4099856e 0xa7410c80b58dde))) (q (q (w 0xadc15e8b6b01ca 0x19045828adf0132 0xe6406988330f52 0x47c082878487e3) (w 0xff656f90810242 0xb0c00382c717e9 0x21021fec6d107fa 0xff436f446781a6)) (q (w 0x1b6a2a0c29d1c0a 0xaec10986df07fa 0x34c3d443fd8a82 0xa0c78d846707fa) (w 0xe64030836104ea 0x108c00e803b07e2 0xff6069827287e3 0xfc4211c0d3106d)))) (q (q (q (w 0x38c05a401d803a 0xa6414e894901aa 0x21f43d880998132 0x228c44f88531136) (w 0x1db205ac2b704d6 0x93c14b815310ee 0x9f445187931272 0x14d444f80b504fe)) (q (w 0x357a05ac03b003a 0x184c20b81c1186a 0x7d421a82990c1e 0x178c66c424f860a) (w 0x183c3098d870382 0x228c3d88435049e 0x11941468348849f 0x262c3b6824f0c62))) (q (q (w 0x226444988531e36 0x34a2127c87d113e 0x42c66d85c70b6a 0x188c56a81770f62) (w 0x9ec13888a30cea 0x226c78d824f04fe 0x21f44498305113e 0x2d401d85351132)) (q (w 0x3bc6ae401d803a 0x5b4362868d00d6 0x8fc1218615045e 0x31544b980e71a6a) (w 0x2d629481a3038a 0x24e43cd82971eb1 0x84405a88df0286 0x13aa05ac03b003a))))) (q (q (q (q (w 0xfc05a888f0c46 0x34d42a840b58076 0x2d443f821b0c46 0x155a05ac03b00c2) (w 0x6401c410b8cf6 0x8440d1810b11be 0xec030801d06c2 0xfc05a826f0a52)) (q (w 0x70c1368c8a8033 0x11f408585d10026 0xe649c8fff0336 0xec01c8019111d) (w 0x2d41378529003a 0x4cc7da82728033 0x86c0c4847d0b3a 0x137c05a826f0032))) (q (q (w 0xec030801d0cf6 0x63c2bb40198a52 0x39c6bb8517059a 0xe600c827f003a) (w 0x191401fc4ed0281 0x39c69a89930486 0x71405ac27f12e6 0x14a400e85df0346)) (q (w 0xe601c803b0032 0x25cc751809705ad 0x68c0e280e71aee 0x742ef8039106e) (w 0x6413f85290076 0x50625c8ea28073 0xe443f80e7016a 0x742ef801904fe)))) (q (q (q (w 0x150200cc03b00c2 0x641be40398532 0x1e2c54c8a52816b 0x48e09182b682ef) (w 0x19b2127c4d30cf6 0xab2136c4d30cf6 0x22464785d118fa 0x326a146c4d30cf6)) (q (w 0x5cc1c8801307de 0x402a0b9c67b031e 0x30046de84fb17de 0xa340b9883f13be) (w 0xe415d820f04da 0x20cc03083610f52 0x210412782750506 0xec05a8019003a))) (q (q (w 0x64211801901a6 0x4540d18cbe8073 0xec32a80390062 0x5c0294031803a) (w 0xff2008c01b0022 0xec00c803109be 0x9ac137810a802f 0x48a00cc7dd0346)) (q (w 0x228c00dc0d304fe 0x7433d88390032 0x6601d84d3002e 0x2b52018c1f71a51) (w 0x12fc0ce403994c6 0xdc6818a4b02f6 0x335c1828543020e 0x6444987b1006f)))))) (q (q (q (q (q (w 0x5c43e88531132 0x5e00e85df0caa 0x66c27187e30025 0x188c42540198ce6) (w 0x14dc41e8d17036a 0xee2d78d96803b 0xaf205ac3cb1821 0xa64249810b8546)) (q (w 0x2d43858f03053a 0x45656e8c55143e 0x1a646938beb0dbd 0x48470d810505ee) (w 0x26942ec890515be 0x267a091cc55022a 0x2fbc0bd85f1073e 0x3c0a0bdc2a70562))) (q (q (w 0x366c0bd88771062 0x404c11f842908f2 0x10c35c822f082a 0x48470d8a1f05ee) (w 0x39a43df85d9120a 0x31541b081230f72 0x68e10e8ed282f7 0x10cc196865502f5)) (q (w 0x21dc693417b802e 0x2b7c17b80430dde 0x1ed4090811b1c36 0x5ec460898f18aa) (w 0x10cc1b08017065a 0x349c5f586da82f7 0x93e56f81050de2 0x135c23b81310779)))) (q (q (q (w 0xd7c0cd801303a2 0xbdc12787a90f86 0x24140908e1b01fe 0xd8429480e70bb2) (w 0x1a662a80690866 0x1764098c2f7049d 0x46c3c181211c36 0x10cc1b080691342)) (q (w 0x3582034c8e518aa 0xcb403441d19c26 0x25c0e982d680d3 0x3a8c4b98d770486) (w 0x1a44c780eb04fe 0x5c196817b0bbe 0x121401681d080d3 0x33b204bc4270852))) (q (q (w 0x135c28140eb8246 0x66c1af8efd0026 0x315409841238ce6 0x4c60738e1b0bb2) (w 0x39c0bdc1210236 0x48c190878283a3 0x74429487c30f56 0x10cc1b080eb13de)) (q (w 0x7443da401d803a 0xcb41b08069003a 0xb7a00ec433002e 0x12440e9850b2042) (w 0x3a8c4b98243158a 0x1a6073827f1326 0x7600b83510039 0x46c012810500e5))))) (q (q (q (q (w 0x103a075c1210486 0x47c0b68cdf008e 0x38c34c86f1014a 0x1b2436880eb01aa) (w 0xa6470286df0d4a 0x8643d880eb83de 0xcb415b82bd1316 0x226444f853f002e)) (q (w 0x2fd2136c89b10a6 0x94188828d8ed2 0x381437786d10e0a 0x1b4414642ad820a) (w 0x1c1c36d80250622 0x21dc78182131a4e 0x40408282ad0576 0x9c413d81210236))) (q (q (w 0x4a2146c53f016a 0x1040a881490952 0x1b0434c8105023e 0x11c40a541519e06) (w 0x38042f9863f09c2 0x1cfc08f82f90082 0x24dc377847f0d26 0xa5c158829d1c0a)) (q (w 0x35407181510a7e 0x9ec13887b1051a 0x5c196864104da 0x2264190889f0866) (w 0x3aa0a5c89b10a6 0x25243d881519316 0x228c13f89c31382 0x214c44d832d0296)))) (q (q (q (w 0x5c44c889f0a7e 0x1bc20a5c01d112a 0x46c36d82a7004a 0x9b609082770486) (w 0x3ac3778e610d25 0xbe4118428d9c0a 0x2cd46d6803f16c6 0xa9c31c822d1ba2)) (q (w 0x9b406a80e3051a 0x27044a4822b03de 0x48c451827f1386 0x10cc29486551072) (w 0x214c19087930bbe 0x3a8a118c32d1136 0x1922136c277034e 0x38140d386c902da))) (q (q (w 0x36b2156c94916d6 0xab41538639007e 0x87c1eb826d01c6 0xadc0f783af0dca) (w 0x9b613f8949057a 0xc843c981231146 0x226c29486551072 0x14ec2ef889510a6)) (q (w 0x5c44a814b0462 0x357a0a5c01d1132 0x125c30a8d9b061a 0x9dc75187e90906) (w 0x1e4c69b8a291372 0x7bc10782190fde 0x6ec01082b7057a 0x214c44d8bdd1a66)))))))) (q (q (q (q (q (q (q (w 0x14fc4c5876d08aa 0x134c13588a31072 0x5c44c814b113e 0x2844514021803a) (w 0x7400b802104fe 0x52c22a8a410296 0x4543d9401d802e 0x22c40418021915a)) (q (w 0x3320a5c083114e 0x6ee46088b1036a 0x22ec0ec81b511bd 0x14dc55381bb0a7e) (w 0x1d4c3f542318296 0x2d0471d8d890e0e 0x3c92135c4fb17de 0x188c454826b17de))) (q (q (w 0x2414090821b0086 0x22ac45680e713de 0xcb432a8083114e 0x8c42ef8c55002e) (w 0x6d4311821a84d7 0xe2c4cf42ad9152 0xcf41988e211202 0xac606684110326)) (q (w 0x9fc06683d10435 0xcb415882ac85af 0xb5c4b983190bbe 0x146c03488c4855b) (w 0xab629d82ac8563 0x237c3ec81b51191 0x9ac15882ad03b2 0x5c19682310632)))) (q (q (q (w 0x7443d94231803a 0x5c03088ad065a 0x9ae034821a83a3 0x74600e81d10461) (w 0x310461783850069 0x224c44d88990f62 0xd600e81d1112a 0x8c615b8c0f1c09)) (q (w 0x1a4c34c8beb1c76 0x342c7e880d51a4e 0x1ec418781071a7e 0x19d4429889b0072) (w 0x3541464039865a 0x25244e08fd1056e 0xa3613f81071a7e 0x9dc11f8f97054d))) (q (q (w 0xcb414687b0855b 0xe445188531136 0x74400b88991126 0x87a01ac035003a) (w 0x24dc0f783cd0dc6 0x27045b582b7035e 0x310468689251292 0x214c44d87b106b6)) (q (w 0x188c451827f112a 0xe644b8893065a 0xe9c2af800b1d31 0x6647da80dd099e) (w 0x2e200867b0a12 0x227c44b80391072 0x226401a853f0a76 0x5c294801d03a2))))) (q (q (q (q (w 0xbe41888bf4803b 0x74313403589f6 0x20fa01cc01d0572 0x35c07282030c56) (w 0x2c0c4d883a10706 0xd84419883d041a 0xe406986410106 0xe600e8467003a)) (q (w 0x1afa06bc2d919cd 0x205c00b40dd95ba 0x5de527817681cb 0x147a0ccc779083d) (w 0xa0c6cd851d009e 0x13ec6ca8dd10332 0x20fc0bb89b71802 0x20c1b085df1082))) (q (q (w 0xae431580d31602 0x39400b845509a6 0x13e00e80390bbe 0x5c0278bc90731) (w 0x741ee8039003a 0x13e06989028073 0x26c41d080dd0f51 0x83429d8b871606)) (q (w 0xcb41b0883d1082 0x212c4198433002e 0x7401c862701a6 0x745e4804e81bb) (w 0x37606e80170072 0x13e01c801d009d 0x163a072c53b1151 0x10440c989b10742)))) (q (q (q (w 0x20f441d84871606 0xcb468b84ff1086 0x5de10d80d30bbe 0x25ec0ec862301c9) (w 0x7400b804f02ee 0x9ca027c0dd0072 0x14ec45888a90016 0x137c03084430a7e)) (q (w 0xe400880dd009e 0x7429a400b802e 0x334010400b8016 0xfe200bc1bb036a) (w 0x1cc5c68d2b02ca 0xd8408a81a3021a 0x7617b804300ca 0x1adc00e86230bf9))) (q (q (w 0x315417b81cf0d46 0x10cc090811b0086 0x14b42d784ff01ce 0x5e4005818705f6) (w 0x231200ec62313de 0xbec311801d0736 0x36a43db401d8016 0x1ae420a87af01ce)) (q (w 0x31542198361022a 0x48408d804305ee 0x6f2010c01d01ce 0x233c0bf82d317c6) (w 0xbdc02180211116 0x10cc1b081210236 0x8600e8a9301ce 0x35b439190810555)))))) (q (q (q (q (q (w 0x10ac20a8413093a 0x1f341698da901ae 0x220446088b91056 0x2a4c79a8c550042) (w 0xd840058187003a 0x7626e80e70866 0x215c456807d0f65 0x864f780cd04a2)) (q (w 0x220445390251181 0x76005801d0042 0xbec7c2839b0421 0x20fc3e682108043) (w 0x2c42380211526 0xe6c10d4021803a 0x386c035853c8073 0x39c56f81210236))) (q (q (w 0x21d406bc7c3009f 0x3762a5839b035a 0xbf406e839b11e9 0x3760c382fb0a62) (w 0x188c06e8069111d 0x18401083610016 0x2b42804069803a 0x54c04582250026)) (q (w 0x1e643b982930b4e 0x3a4154896d0d3e 0x19d449c8fff1d2e 0x35a045c4d30022) (w 0x35e62a88d301da 0x9fc4b9804f0f6d 0xd8404580d70ad6 0x3c2479a8c5500c2)))) (q (q (q (w 0x61c0348a9301ce 0x13e00e80210016 0x9fc6ec869f11e9 0x2a4c02788cf1a6a) (w 0x46a027c01d00d2 0x1ebc045c121049e 0x13c44180ed1bce 0x1a462a80e70bb2)) (q (w 0x13e00e806106c2 0x15c23280cb0071 0x96c2e98015001a 0x18c417d85310a5a) (w 0x31da01cc00b030e 0x1f34169821b0cea 0x22c42a580391152 0x184010804f10fe))) (q (q (w 0x18c412c401d803a 0xe677280968043 0xc7419783950041 0x5a027c00b003a) (w 0xcb4158800b065e 0x22c200bc04f003a 0x3bac4f780cd02de 0x5e02780170296)) (q (w 0x57c196862304d5 0x22c3d9404f8016 0x3b403088ad10ae 0x13c45485d91bce) (w 0x740af832d01ce 0x5e00b80610016 0x19cc04483930025 0x3b34425401d8336))))) (q (q (q (q (w 0x2c6aa8623030e 0x20dc21b883c809f 0x15e21983611066 0x15c034c1870a59) (w 0x2c00b83150b92 0xc5400e884a80af 0x172402b8827030e 0x61c766800b002e)) (q (w 0x5c02b85c9104e 0xfcc7d3401d8016 0x307c3b782290c12 0x21fc33986690946) (w 0x1724066821b114e 0x22e202bc00b062a 0x229c041804f0a92 0x5c02b89ef1102))) (q (q (w 0x61c5c7404f803a 0x2c066883b00af 0x2244f782b08113 0x7400b804f065a) (w 0x13e1fd8012803b 0xc54044c5c900d1 0x804030883b0197 0x5e0058017003a)) (q (w 0x189a00ec2d30529 0x35e00b82b9002e 0xfdc0618bc1013d 0x13a41e583d51362) (w 0x18ac4b089b7107e 0x211c41e820d17a2 0x34c32083611066 0x27e219801701ae)))) (q (q (q (w 0x20fc27483c503ad 0x20dc106862b13be 0x2d541b08833107a 0x27c31382b901a6) (w 0x27e21980170016 0x5c10d80d30901 0x30bc3d440c3813e 0x5c069883b090e)) (q (w 0x5c14580c3013e 0x30e00b862a813f 0x1b143ef82ab0dd5 0x44c1cb802902d6) (w 0x40a42488b650506 0x20dc4db883f1b2a 0xd84419884713be 0x57c0698a9300c2))) (q (q (w 0x2c04f80170186 0x5c069402981ae 0xa404f84df04e6 0x35540cb81728053) (w 0x19ec1c940c39986 0x189c061871d0026 0xa42e483151986 0x5e04f80170016)) (q (w 0xa600b86231145 0x2b3c6eb85af14e1 0x42042858b8c813f 0xeac39183410bda) (w 0x346424f88af074a 0x3cd44c8846b013e 0x226c00581871376 0xf6c552889710a6))))))) (q (q (q (q (q (q (w 0x5c44a889f10fa 0xa600b80291072 0x30e18e832f0729 0x5c41c800b0052) (w 0x12cc24582a28053 0x13a415e829908d6 0x35e1ed82b71322 0x1ec406b80c310f9)) (q (w 0x227c429889b0016 0xa413f8259002e 0xa600b88950c62 0x5c01480d91125) (w 0x16041d640c38016 0x1b846e88dad04ee 0x15344a482130d9a 0x86c06bc27f057a))) (q (q (w 0x226c01488930186 0x5c44f889510a6 0x18c412c800b0196 0xf4c1e3836c8053) (w 0x84c2f684690dc2 0x169c15d857f0362 0x7143c982710696 0x16bc5528f59056e)) (q (w 0x3a414b82a912da 0x24e47ff862310fa 0x3a5c44980a109a6 0x14640088675057e) (w 0xa4429889b0016 0xada061c017113e 0x1ec406ec27f0132 0x214c44d815f10fa)))) (q (q (q (w 0x228c005889f0052 0x31ea014c0170186 0x5f421e81650c2e 0x349c107832f008e) (w 0x35415e887d00ca 0x34fc06e8d0b1fa2 0x262c429889b020e 0x61c44f87b104fe)) (q (w 0x224c06188a30016 0x5c41c80170052 0x172403488388053 0x5c0058029062a) (w 0x2e00b883901a6 0x2bba00bc0ef0d71 0x48c3cc40298916 0xa640fc40c391a6))) (q (q (w 0xee01d867081cb 0x19c45a485af1ab1 0x11ac32082971ac6 0x151c38740e98946) (w 0x44e07f86f1089a 0xeca08ac6250015 0x372a0a5c2fd066a 0x1ec39e415f80e2)) (q (w 0x3743d4407580ea 0x3c6c252816b9066 0x2c08a884b0c5a 0x5be41e8837108e) (w 0x5ce5b58345088d 0xd8442587a9016a 0x18944198433108e 0x275c12381b10702))))) (q (q (q (q (w 0x1894345883d0016 0x5be0b7800b0c62 0x1bc34c8e3b0fd1 0x46c09081050202) (w 0x381478141779c36 0x420434c81798432 0x46c1c680d50be6 0x37408983251a32)) (q (w 0x27cc2198361016a 0x1ac4dd899108d6 0x44e1ed813d00de 0xddc180858106fd) (w 0x40d412484cb01aa 0x44c3dc87c304fe 0x26ec1ed846b027a 0x107432a89f31322))) (q (q (w 0x64e21983610016 0x270c4a481511655 0x2d41a2827f0052 0x221442787af111e) (w 0x34c21983610326 0x64c00d88f48327 0x5bc31881150d16 0xcdc0bb401b9e36)) (q (w 0x5cc44741938242 0x26441e5884f0f5e 0x5ce25184e71a1a 0x236c47a851301a5) (w 0x33cc08a817310da 0x6c2518d0d09ce 0x3c6c0b7843306c2 0x46c080853c8037)))) (q (q (q (w 0xec70241979c36 0x420434c8f03052e 0x1ac037819701aa 0x374069403b827a) (w 0xd8408a88c50f6a 0x230442d816f0866 0x65a00dc01b1102 0x484082819980de)) (q (w 0x1a2c5eb419b8236 0x2c4eb86310c4a 0x1e0c0758af68347 0x270c15e844b0f1a) (w 0x1f5c07f80a3145a 0x386c08d812103ce 0x139c21880d113c2 0x2e74196843306c2))) (q (q (w 0x2a9a051c2e308a2 0x128c4bf80a30c52 0x91c31681b10346 0x18944eb86310d16) (w 0x28e005816f0036 0x270415b821902a1 0x22ec46287b504fe 0x28c42d88c1094e)) (q (w 0x6c19686250c5a 0x6e219800b06c2 0x4f4013800502bd 0x212a002c3c517c6) (w 0x17422640a3822a 0x18b4005405d9ad6 0x3ecc0b5884a82df 0x145442283bb19a2)))))) (q (q (q (q (q (w 0x211c005801b089e 0x2c9c3bf416b906e 0x1dca0d1c1e71246 0x2c9c07a88290306) (w 0x1e0c3c68098835b 0x6b413f82b718b6 0x113c0d1827f1246 0x1e4204ccfb301fe)) (q (w 0x9fc62d898b035a 0x3fc2278099111e 0x1dec593879c8133 0x264445892318b6) (w 0x3fc78d816b0652 0xeec66883b11fee 0x2c2278515108a 0x266005862d0036))) (q (q (w 0x47c01480d513a9 0x207c08d8345016a 0x264017801a8053 0xc843c540998016) (w 0x44c3e1416b9066 0x107408a88c5111e 0x44e0058099163e 0x44e089811511e9)) (q (w 0x2644e182970429 0x3743da41ad8c82 0x6c63a384e8835f 0xea089c1ad0225) (w 0x223c3e181a30786 0x10cc1b0887511ea 0x18947fb80ff089e 0x3d40c1403b8016)))) (q (q (q (w 0x68e3c187b701eb 0x37444180f50f21 0x3d613f8b010346 0xa5c10780ad0ce1) (w 0xadc15e808702a6 0x222c3ce89230ef6 0x3cd401d827f01ea 0x10cc1b08187163e)) (q (w 0xca4312862901fe 0x84089844f1fee 0x2a4a01dc00b0132 0x26458f803b0c52) (w 0xee005862d0016 0x81c4a389691709 0x266008845118c2 0x2645168d150f35))) (q (q (w 0xacc2288629088a 0x18b2056c00b0c4a 0x2a010c00b0042 0x1d2c16440f58c52) (w 0x5dc0d883bf0296 0x13ec17c8bef1b62 0x195419280f50186 0x10cc1b085df083a)) (q (w 0xec312819510ea 0x1f0c44780110016 0x30e005862511be 0xd8432a84ff04d9) (w 0x307c28941138866 0x39400287b90996 0xec2ef86550866 0x252415e82b703de))))) (q (q (q (q (w 0x1681a827f0456 0x217c5488b6b1a51 0xb0c00387ab10c6 0x10cc1b0800481cb) (w 0x13ec1eb8472800b 0x1ebc44180eb16d6 0x44c0728005110a 0xadc0f789490456)) (q (w 0xec2ef827f057a 0x84061843306c2 0x6ac12a8d7e800b 0x1bbc0af811e8187) (w 0x5dc4a480e301aa 0x9fc4e082b703de 0x2314075c7b501cb 0x177c002888110b6))) (q (q (w 0xd84005803b0c4a 0x3f9c00540058866 0x34cc07f801f05d6 0x142288b2518fe) (w 0xec06580210016 0x35c413640058042 0x195415984a7015a 0x2c01d86250bbe)) (q (w 0x224002843306c2 0x8401d80050a6e 0x8d2002c02101a6 0x7e227802f0402) (w 0x16005803b000a 0x143a010c6251095 0x8e43a182bd15d6 0xbe430c8693046e)))) (q (q (q (w 0x11b431488d309f6 0x2e4c07180d508de 0x139c0ca84e50326 0x2c20e81ff11be) (w 0x128c3e18875065a 0x32c00284d3118a 0x128c4c888f5064a 0x454462843306c2)) (q (w 0xee00284d30146 0xee01d80d30145 0x2264c8886d0979 0x128c04481730f7d) (w 0x136426b80130702 0xd8401d8641065a 0x2302044c0050866 0x22442d87b501ba))) (q (q (w 0xd8401d800509a6 0xa743e940898866 0xadc15e8b6b1292 0x1ba2051c27f097a) (w 0x139c49281ef078a 0x9fc15b82bd1292 0x135c00983810f56 0x10cc1b0803b09b2)) (q (w 0x128c60f80890bbe 0x307c05140ad800a 0x2b42ef80130702 0x1426c84d70946) (w 0x22421983610076 0x28c42d80ea8147 0xd8401d800509a6 0x5bc04485df0866))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c564821e8077 0xadc14e89370dc2 0x2dac4a488cd057a 0x223a044c34504fe) (w 0x128c2738089022a 0x136426b80130702 0x221c42780050f5e 0x61c5bb40898076)) (q (w 0xd6418c801a8147 0x48407f806516ea 0xf0c21880d10236 0x114426984a309ce) (w 0x136426b801305c6 0x3ea056c00b000a 0x1c5403f834d13c2 0xc745ba8355069e))) (q (q (w 0x3ae00882e308a2 0x2a0a044c0ad0111 0x22431640ad831e 0xcbc07540898016) (w 0x136426b80130036 0x134c01d80891102 0x77a00dc00b000a 0x10140ed809900ca)) (q (w 0x22444084510632 0x135c00984d30076 0x6c005800509b2 0x1efa002c00b0c5a) (w 0x28545c6401b828a 0x2ee40de86c92102 0x22603582f70962 0xf1404cc3390179)))) (q (q (q (w 0x1f43e240bd89ce 0x1a4c05d8d6080fb 0x3ae0a287b08177 0x315400288ef00f9) (w 0x9241b0808880fb 0x5fc62a8433096a 0x2f2044c0e70242 0x1ac03e80891696)) (q (w 0x39c0bf812100de 0x3ac452407d800a 0x1f4429889b000a 0x213c0a287ae80fb) (w 0x1f40028891110e 0x2266508a0e80fb 0x2f65348f7f12b5 0x23ca075c2530f81))) (q (q (w 0x186c42440fb84a6 0xadc13d880a8227 0x2d42a9414b84f2 0x21c4219836101d6) (w 0x362415e416f84a6 0xf2c56481738546 0x12cc0b98ccc82ff 0xa6414e817f09ce)) (q (w 0x121423c816f01d6 0x94c438843306c2 0x267a075c11301f6 0x12c42e040fb805a) (w 0x5940c7859482df 0x2b1412188d1059a 0x1c820b9c0e71a6a 0x9ec71d895b176e))))) (q (q (q (q (w 0x239c7378279056e 0xaea0c7c0e710e2 0x177c57e814b1efa 0x23ec0c7829f01ce) (w 0x1c2c3a881130246 0x3ac30d88e710e2 0x5bc0088479090a 0x48c47d818f053e)) (q (w 0x3ac30d888d0226 0x52e0088479090a 0x3ea05ec1a90179 0x3ee56282431bce) (w 0x186c0918e6f11f5 0x63e008811301d6 0x33344ad8d8901f5 0x3ee13c848508f2))) (q (q (w 0x1f0427383a317c1 0x21c447380fb0962 0x39c196812311f6 0x44c075861b0296) (w 0x16bc41340fb8022 0x2f446e8be1030e 0x121423c87c1096a 0x48c47d887111ce)) (q (w 0x5bc00880e704f2 0x23ec0a5818f01f6 0x3ac30d81130246 0x3ae35d80bd8022) (w 0x3404d81e102ad 0x3ee12989be8137 0x20e205ec0eb017a 0x94c42340eb84a6)))) (q (q (q (w 0x52e42e87c08227 0x5be46e853906b9 0x2f43cf84890d75 0x82412640bd8c36) (w 0x1ec058809b040a 0x4ec0ab822907fe 0x242007c00f011e 0x14c06781c3198a)) (q (w 0x37041268181030a 0x137c217842d001e 0x136426b81e30946 0x3e47c80110882) (w 0xef40e2819512b5 0x239c13287fb1df6 0x93203dc01110e2 0x1ec52f81bf00ba))) (q (q (w 0x173c2fa85f90322 0xa7414c866d0ce2 0x223421689c3052e 0x1e7c424800f0f82) (w 0x11ec24388a1091e 0x3e05e88f90916 0x297c225805f1865 0x1763c084d902c2)) (q (w 0x2e640b085cf0ce1 0x270c3c0829700ba 0x22843cf8849001e 0x23e4243848f11f6) (w 0x253c3fd400f817a 0x2e7c35a82070f4e 0x212202ec01108a2 0x3c2e4831500d2)))))) (q (q (q (q (q (w 0x121c45088fb00ba 0x2f447c848f0f3e 0x17e81d8520801f 0x3c03dc7770f81) (w 0x60a007c0bd11f2 0x23e31488d11dd2 0x270c14c80b50215 0x23cc13f887111ce)) (q (w 0x122c23d800f0f82 0x3aa007c0bd11f2 0x28ec007861f090e 0x2132007c00f017a) (w 0x94c3d4409184a6 0x48c00c409b8eee 0xa640bf40198022 0x2c61e58553053a))) (q (q (w 0x1b7205ec1431175 0xf7c1bc40cf84fe 0x13e027810b8d06 0x134c277891702c5) (w 0x69424e413b8cf2 0x55e00787128287 0x171201fc2d5007d 0x4c12983fb0c9a)) (q (w 0x42e22b83710216 0x4ea0b0c7770f7d 0x26c048813b88ae 0x186c51d81570216) (w 0x13bc823804e8217 0x115c33c84d30276 0x4ee08586ba809f 0x4ec0abc07b11f1)))) (q (q (q (w 0x23c47941638216 0x23ec0f8801f04ba 0x4ec47c827f02c6 0x2284017844f111a) (w 0x23e085800f1186 0x14dc468869f1119 0x88c3e380ad095a 0x259c2cd83fb051e)) (q (w 0x1a047e484f90ff6 0x280464a40ad8022 0x319c0a98229007a 0x4ee0738e0d0efa) (w 0x58e0568455111a 0x13cc73c885909e1 0x38343be8153029a 0x62a0bfc88d0a32))) (q (q (w 0xbec5338a191836 0x12742098ec9030e 0xadc1c08f230e4e 0x230c25184d1007a) (w 0x195407388e7001e 0x223415088f30c82 0x1bea01ec10b1092 0x1d6427880130786)) (q (w 0x1df40a9814d02a6 0xf431188d11c1a 0x4dc446817f11ba 0x58c47987c10542) (w 0x42c00788c3011e 0x754130877c829b 0x5fe15088c31926 0x16c446e832f16a5))))) (q (q (q (q (w 0x1f040a6817f0b5e 0x230c047816311e6 0x6fa0a6c10b001e 0x54c1db8051010e) (w 0x2e41ce405180ea 0x2dc0468012810f 0x1d40a98e7900a2 0x18f46ac8d6c816f)) (q (w 0x35ec04380b708d2 0x84c0d986db0e4a 0x9e44cc820f0432 0x16c4706877d0f82) (w 0x21c447388dd0816 0x23cc32080e7026e 0x1154446808f02c6 0x42c00788c3029a))) (q (q (w 0x1c5c6b98050810f 0x3f2028c7fb0646 0x1d41b980af001a 0x2ca006c08d06de) (w 0x2bc12681a10812 0x2340068015021e 0x61c73c805106de 0x35ec5fb400d82a6)) (q (w 0x6cc36b87250e06 0x266431e82190426 0x188c4688ee905a6 0x21c4473843308d2) (w 0x4dc28c888d0c82 0x1f0447980e704f2 0x58c0a68455010e 0x42c047800f1186)))) (q (q (q (w 0x146706877c802b 0xf44248015001a 0x223404387c10542 0x230c0b1814d08aa) (w 0x23c20e8137001e 0x3608581570216 0x2f2463280511119 0x3ba434f401589a6)) (q (w 0x188c33a888d11a2 0x3447d80150142 0x42c00788c3011e 0x1a34082811a807b) (w 0xb54117816d0d8a 0x35dc11f82430b12 0x21c4446856b1d46 0x1df2028c27f01ce))) (q (q (w 0x23e402881d5149a 0x1f0400a88f3007a 0x23c00688fb09a6 0x36085800f1186) (w 0x1e7c13e84d313d1 0x3f2427c8012802b 0x1e7a01ec68110de 0x146085800d0296)) (q (w 0x1254450801f11f6 0x543cf803d11f2 0x42c00788c3001a 0x9f40b988f8802b) (w 0x1154450888d092a 0x343cf8015089e 0x56085800f1186 0x22844468d351ddd))))))) (q (q (q (q (q (q (w 0xf613e86250142 0x228431486af11a1 0x23ec01e88f9092a 0x37c00a88f300a2) (w 0x343cf800f1186 0x330c3c0400d8216 0x2ab420083fb0026 0xc242eb400f8c9a)) (q (w 0xb417040158602 0x14616a805a807b 0x228202dc00d1375 0x30ac46840758a4a) (w 0x189431488f9010f 0x2c2046c8f3001a 0x1f0450f84e915ba 0x34479808d1142))) (q (q (w 0x236461887111ce 0x13947b980950991 0x1bc3e081010d3a 0x3408d81210086) (w 0x1e7c06f887111ce 0x1f02047c88d1186 0x2c600680af9762 0x3448740b39186)) (q (w 0x1c3c0a38b16816f 0x40d404a83451386 0x2dc06a87c109ca 0x2cc47d812311f2) (w 0x230c43888e7001a 0x23c0088849111a 0x76c0f1408f811a 0x48407f8065164a)))) (q (q (q (w 0x11440a588fb0236 0x9f4006807501be 0x23ea04ac31901be 0x2543cf805d0162) (w 0x6405788fa80bb 0x17445089ef11f2 0x23c04a879f001a 0x70a00cc8c3011a)) (q (w 0x444d3405d8022 0x23e008896c811b 0x3f3a04ac0111709 0x447da40af8022) (w 0x2ce00882f28163 0x88a05bc01103d1 0x189403a40118022 0x1e7c13e80df001a))) (q (q (w 0x1d451588f880eb 0x1e7c13e80df001a 0x18944e288a080eb 0x188c468888d001a) (w 0x3f64c988a08173 0x23e407e8629010d 0x21e00688f30172 0x223431481731141)) (q (w 0x3449440b9810e 0x23ea082c79f04fa 0x7e00c8105003e 0x3405c88f901fa) (w 0x2e63cf827d010e 0x23e2082cabf1119 0x4144508955003e 0x343cf80b911a2))))) (q (q (q (q (w 0x4ec450401f810e 0x23ea05cc0190c4a 0x34227800f1252 0x23e407e827f0032) (w 0x34043801f0172 0x2540e6400f911a 0x11543408fc90f8e 0x1de443b877c803f)) (q (w 0x23742d88c93010f 0x640078455065e 0x1154043409580ea 0xc740c3852e810f) (w 0x324c2d785b111ba 0xa8412c8095010e 0x3c05088fb0f82 0x21e47980750032))) (q (q (w 0x34043890f11f1 0x3c01788a101ce 0x115405640878032 0x64007802f1142) (w 0x23e203ac08700ea 0x2f2447d80751312 0x64007800d010e 0x3c02d8112801f)) (q (w 0x644c2800e8033 0x22544c789b48033 0x1d630d800e80b7 0x28ec129809b1099) (w 0x21c02782b4810f 0x66007801900ea 0x13e16680811e79 0x34048861b0b59)))) (q (q (q (w 0x27bc07d4075801e 0x419438980878d66 0x66007801900ea 0x16e45c805b1101) (w 0x4e2043c087001d 0x16c33b811708ae 0x34043861d0c3e 0x36007801900ea)) (q (w 0x1d45e480870e25 0x360078019001a 0x3e1c683890a19 0xc2c57340199a32) (w 0x1c2c13e8f2880b7 0x334768800f0032 0x234402d84fb0baa 0x2d7446e816f0c52))) (q (q (w 0x239c43888f901b2 0x3e47d800d1166 0x3c0068e891165 0x34043e0400f91e6) (w 0x36446e88fb0b62 0x23cc47c800d1166 0x3e47d800f1312 0xc5a00cc00d03f9)) (q (w 0x346202dc11b01aa 0x3a5433340758b96 0x22cc473887108f6 0x26ec4798c53001a) (w 0x36447c88f3111a 0x2d92043c00d1166 0x10fa048c5810056 0x160404883cb1bf6)))))) (q (q (q (q (q (w 0x139c2f582bc8123 0x239c08d809104fe 0x18a44688c51065a 0x23e413f89ef1142) (w 0x3a54479800d1166 0x36447c848b03fa 0x2374043800d1166 0x18a446885810c9e)) (q (w 0x23e413f89ef1142 0x22cc47988dd01b2 0x32640904087801a 0x3a0403a4091a102) (w 0x6468684e518b6 0x3445988e710e2 0x344598e95083a 0x21c400c805a80eb))) (q (q (w 0x18bc00688b311ce 0x234403a8cf102d2 0x23cc47388710c52 0x228202dc00d1166) (w 0x22cc043805b08a6 0x10744aa405b801a 0x1a4c5bd89c080eb 0x46c5f480e301aa)) (q (w 0x22cc47388710f82 0x23e413f800d11e6 0x22cc74a888d00ea 0x3443574087801a) (w 0x21c314807711a2 0x16c461800f11e6 0x22ca007c07511f2 0x228202dc00d1a7e)))) (q (q (q (w 0x34459800f1d5e 0x12bc0aa88dc801f 0x230c00688b30f82 0x199c2458c2e80eb) (w 0x1f0408384af124a 0x21c403a80d911f2 0x3444688b311ce 0x3344aa40759186)) (q (w 0x1de00688b311f2 0x37c02dc05b0f81 0x3ff432540878f3e 0xfa04ac6351252) (w 0x2b1469a824303a6 0x1f0201fc27f1d46 0x26e00688b31a16 0x13d203bc07b00ed))) (q (q (w 0x21c0a98c951d36 0x8a403b88fb0cf6 0x26c0328f61080e 0x337203ac00f00ea) (w 0x22ca03bcb5d0d02 0x389a03dc00d1ce6 0x34459807780ee 0x21e2518075001e)) (q (w 0x7940be82450cd9 0x2c418c82271896 0x3d8c032809b8cf6 0x230c00780751092) (w 0x23ec04388f9145a 0x21e251879f00f6 0x128c459807711f1 0x1fec0978cca80ef))))) (q (q (q (q (w 0x89c38e905100fe 0x100418c809b0a12 0x128c424867b0162 0x1d404380770c82) (w 0x1ec47d800d001e 0x198200cc0191186 0x1a6436d857d0b7e 0x1de033806d0d26)) (q (w 0x9c403b8f9b1a4d 0x41c428811f04f6 0x21c406c88dd0f82 0x38c00c832d11ce) (w 0x23ec03a805b01aa 0x23e203bc00d1166 0x22cc47d80771ce2 0x39c4aa4077801a))) (q (q (w 0x2464767407b80b6 0x239c17e80a311ba 0x38c18c843f124a 0x16c00c807701aa) (w 0x2124083800f00ea 0x22cc03d88f90f82 0x3a6c3324019801a 0x1dc00c88c30832)) (q (w 0x16c06880e71142 0x3bb2007c00f00ea 0x3414240198ba6 0x1a4c19d400d801e) (w 0x123408481031aca 0x1d61ed898c80b7 0x1c2a03bc9130f85 0x1414272407b8c76)))) (q (q (q (w 0x1fc03c8052810f 0x26e30f800e80f3 0x3a050c789114d 0x3b2a04dc09b01d6) (w 0x34007809b04a6 0x3e0fb8520801b 0x26e1a78f990655 0xd02056c1c91e15)) (q (w 0x2fda058c06b009a 0x116425887070712 0x26ec03a89910502 0x1d600689f307b6) (w 0x129403a886d0035 0x238c00d4075865a 0x3403a854b10da 0x22dc312807c8037))) (q (q (w 0x3419688fd01b2 0x1d406e87c480eb 0x23dc47088ef10f2 0x1ac1a0401b8036) (w 0xe3422c40758612 0x16c44dd899107c6 0x2b940a287bf001a 0x342a1832d094a)) (q (w 0x1a4c0bc85f28173 0x6c406a838d0d32 0x1bc3e28195032e 0x129403e813d083a) (w 0x26ec1ed8879065a 0x3447b89910946 0xbba075c8fd08c6 0x326400a8dd10e02)))))))) (q (q (q (q (q (w 0x194412481ef054e 0x270c06b80dd1382 0x3ac13f894913de 0xc844dd899108d6) (w 0x23dc43c83db00ea 0x6c2a184a50172 0x1b6a00dc00d065a 0x84c07180d515e6)) (q (w 0x26640cd83f504e2 0x1ed405cc2a110a2 0x2304463885b117a 0x2f2c1f5401b8036) (w 0x34002848081d7 0x45400640fb9096 0x484037805a81fb 0x344f980df18b6))) (q (q (w 0xbf421d88d280b7 0x16c0d88dd7013e 0x27cc2a589bb0e76 0x22d40c3800d07b6) (w 0x107407d80fd11be 0x129400d80050016 0x27e006854b065a 0x27cc00280dd0f65)) (q (w 0x342a5832d094a 0x12944f9801b01ae 0x3404f854b065a 0x1cec12587be813f) (w 0x22c4471886d206a 0x3447a801b000a 0x1404f88b1057e 0x237a04fc00d0036)))) (q (q (q (w 0x18943d040fb83b2 0x16c6eb81b081fb 0x27cc2a183050442 0x16e00689bb07b6) (w 0x35434c80e91e05 0x1ecc0cd80b501c6 0x26444dd805b116a 0x6c002800b083a)) (q (w 0x1d44f9832d094a 0x3404f854307b6 0x16c31288f480b7 0x16e006801b0016) (w 0x4041b680910e1d 0x11ec81a8029016a 0x191c2fb40299376 0xddc6cb892d0c2a))) (q (q (w 0x132c18085b3186a 0x26444dd847b0052 0x1d419684a5206a 0x215c006854307b6) (w 0x27cc05340299162 0x1efc182800d0a86 0x16c01483051226 0x129400d80050caa)) (q (w 0x3404f8543065a 0x216c45e81ae8053 0x2304002851b118a 0x6e014801b001a) (w 0x189417880af1095 0x4c08d80d10862 0x211422584d101fe 0x1f0a014c44f14b6))))) (q (q (q (w 0x16e31288fd0172 0x1d61e383d30131 0x24645280b90f61 0x1b2c27e87270285) (w 0x36a41c4816d0d8a 0x2e3420a80db0852 0x14405886b9045e 0x146073800d0a96)) (q (w 0x144035806f00e9 0x46c090819b1c36 0x137c048832101ce 0x1282028c05b0036) (w 0xd84028805b98aa 0x37c144824880a3 0x1e0c27b875c80eb 0x262c22780dd00ea))) (q (q (w 0x17a46cf407584fe 0xaf403a88791816 0xcb4318868504fe 0x1d6320800d0a96) (w 0x1b841348bdf1285 0x24a437f82ef0bc6 0x7044e08b5f05da 0x18d4521827f1c8e)) (w 0x22dc42b841d0133 0x7580ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(5,17114497145),(6,983093),(7,4095645615356193062959),(8,16174760113),(9,14631420108),(10,2150190460838805028505208029093909),(11,2109625644049722230220305801035780),(12,9408884439712907468966),(13,131956428316725),(14,4612194980716322824245),(15,76473450466227646342176944),(16,14295679100),(20,1013428127954157692),(21,262470492258846274375459053589),(23,123709488275657),(24,4095654597812812046342),(25,314473646348532921974772826128),(26,6612793476107387791844601454248008),(27,311997464038493762913328185375),(28,2129893194443746015415063728660500),(29,140202161938505),(30,11953940565911115702309),(31,37783433372961039249219604),(38,4764893191),(39,8560302678878136180805),(40,628946080081451550517964120117),(41,9798992004),(42,628946084029577262529404018834),(43,1148550411634417847),(44,76170886749221838834835561),(45,8322048053),(46,12483674284),(47,3837386691974175178759),(48,123703179010133),(49,76170886965403966797455465),(52,130857454854327),(58,42207857201613352956108207677537591349),(59,1134975282328559686),(60,13490077833),(61,122408425262976959683067970),(62,7933054824775393484853),(63,13490004101),(64,13490069641),(65,6980034645),(66,5435965562736259444524163438542852),(67,2515281263461055152098503842873372),(68,6752256010987735072819),(69,2150145889556855564099166016798724),(70,139100905914525),(71,140200551833772),(72,628937617194854343398262325301),(73,76170886965419914883809404),(74,21104029996758301810114578388970078236),(75,2028481146425487663295327472230420),(76,314474553079791135389334913077),(77,574473699433001613256558190788),(78,123709689569481),(80,8265105231898758266933),(81,9408924972660920205495),(82,20106723626711015559700079660293570564),(84,153824911860975420998410559714690152341510),(85,8322211907),(86,508967238012215341),(89,8523364153085176357047),(90,62128917176351),(91,69823436044575708728975496),(92,38387564214346831760891935),(93,8052839599858236519689328462446596),(94,1139537160098857056),(95,314474553079791146386464628802),(97,2535578529251724983796537707946037),(99,7379269653164534194229),(100,4706073690474640866216682716323936),(101,140203907670199),(102,8322211925),(103,1008876143908749365),(105,1499188),(107,37783101304552712722464821),(108,139103723774005),(110,37783101304539517173538847),(112,572025879065714767),(114,37783064411051369754435615),(117,1416267480067610104824632093835059670622314527),(118,55531041890309),(119,468430992672219143),(121,4686036002956273795125),(122,17114636409),(123,8322375767),(124,122106193817089299616407615),(125,126458199507046),(126,117108458356764),(136,247613700187312731283102154756),(138,17114833017),(147,4685981958661099618352),(149,14462715784781162397702),(150,1031447466413039637),(151,122060488810643),(152,32039670490568516062863369),(153,1148541615004549206),(154,4685981958661636341798),(159,9297731038479125323842),(160,562982942327283732),(162,572015433302425631),(167,38386567941544214578569236),(168,11053866268715675926812448221697610077365575450655),(172,32040223829836485148057604),(173,161631296610310),(174,139101643374664),(175,277320634131324067962964557833),(176,1080933737946808373),(181,100066027978805),(182,1315106069726666756),(184,3689731660297085034516),(186,36573806527532011868184583),(187,32039227741689150276100116),(189,3911092589180727058452),(190,1044931881714614408),(193,534854477731978015660810477628),(194,12282290311),(195,15503646887),(196,9445795932904865898549),(198,4686036000755170132021),(203,279806487847924655354015694852),(204,2292174750566298675416854131974150),(206,171520924371698959144977193805694269505554),(207,68727664648261),(210,53882311630898),(211,33853944789819433645621292),(219,59929893929037),(220,76473044606267398814187573),(224,68727664902197),(237,72846340893926240267346056),(238,16644776003),(243,138548935098421),(250,468430990793498671),(253,16643981364),(255,9298194951023394496617),(261,138546988941399),(267,2555893131644070396427414712950850),(269,138552828133500),(276,16174686353),(277,68725987041340),(280,1783483730581774353),(281,77380587408657552226558005),(292,25994598643619853163020308),(295,17613995127249760781100368009816514564),(296,8523359642333554999349),(299,1144053407936053374),(303,69826370838587),(305,8892375605649576943782),(307,139103656788052),(310,38085775508340685484597301),(315,68723436593172),(316,3959857172),(320,1819524076030214197),(328,25994524856627063637032964),(338,5639163528150468646624258305368070),(339,38085074311363110877102110),(342,171523084265780065543467763241622018703380),(343,139104327958615),(345,9298194958170220077161),(348,16912449588),(351,139095066730549),(352,572014334193311791),(357,8892371075659052908680),(359,68725651234869),(365,130857387729079),(366,117656267702332),(368,11953940565911115702276),(370,1416266117774905645673293251934004970797629460),(371,8389001245),(372,1031448024021803156),(374,69827377463343),(378,4612231009512804917256),(379,46732801024005),(380,66527366520839),(381,15638257893),(385,15638241481),(387,4612163453320042184735),(392,12027664488512367419398),(393,12027736546106405347334),(394,16175145191),(396,16175145161),(399,72846340961486832418758792),(400,58278545891357),(402,138546787033117),(403,14942277077604128309252),(407,15638257865),(419,9408924972110761762992),(432,876630),(435,544994385696727110),(437,802216581217963555740656402436),(438,15053020595190753755202),(442,9371959417022582866041),(445,468427692728459272),(451,4686036001855420047430),(458,127558852591799),(461,1044961016020639797),(468,544997684231725141),(474,1139537164662259740),(479,1769950940997263366),(480,4686036000755170058271),(484,33854018585813373099032620),(488,139102583029846),(498,9335016338144791019593),(499,69827176570927),(500,170159960956102633712153737105174216163372),(502,70126220946838673564442760),(513,8523751471),(518,67704531934419990966976565),(524,1013427027905683604),(525,13503584177088541343790),(528,1013427027636887685),(530,1013428127147917342),(541,127008962560183),(556,314470926044037348120746016821),(558,69827377815599),(559,14647178713120658440201),(560,172884213733463819398723349341585698930732),(574,1139543211977056444),(576,16980295862),(589,12839492374438441811996),(592,8322187331),(610,572025875709927444),(618,4685981958661636489263),(621,468430991934496847),(643,138552827437180),(653,139103255052384),(657,84023517438316390830374918),(659,69827377684511),(661,1148541615004565708),(665,8781695141207319584934),(679,1148550411634647238),(682,10773348953438497701892),(696,171522419773481582771305854493759403147308),(701,8523726907),(702,1819524075560099884),(712,13429788193594314162220),(713,37480722248663321169739820),(715,7896165796796355649622),(722,139096744452180),(724,507949),(748,5704736821),(749,3911029531088892821543),(767,172881721430971722680908198335741566500908),(784,2039860),(787,2072628),(789,1876020),(790,1744948),(808,563012082338471996),(818,9408924968812025651401),(838,1751936540138848260),(839,4169432590548365320228),(841,1787965337157812228),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(847,77380586976267456502898741),(851,3318025),(854,3318029),(855,563012082606710804),(860,25994340227052891329839108),(864,3318043),(868,3252517),(872,3252519),(874,3350823),(875,1769972931565568044),(876,1787960941393371154),(877,1783483730447679532),(878,123153825923132),(879,1819512527466643500),(880,1842030525603495980),(883,2271773491464582780496249394085892),(887,32038969473756370651242500),(888,1787965338030366724),(892,2150183033198864486649485104529412),(895,3318085),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(909,38387859393793699971702821),(910,77078319244940828349309135),(911,139102583947294),(915,3318109),(930,2990429),(945,21103989431939094691250178431488901150),(948,54429382639636),(955,69827377405983),(999,1148557009375518910),(1005,65289853472988666008936596),(1012,2150098844208105591415719610859524),(1039,40135731363845),(1045,55531981676597),(1050,14352138904777051815980),(1064,8523317279),(1075,10133602312),(1083,7583809553),(1144,55528894382125),(1154,5704687638),(1155,69827377741886),(1159,68725651185684),(1162,46733271195701),(1165,314474553042897657137050665020),(1169,4899127313),(1172,69827377725500),(1179,1751958533391613983),(1186,2576143349063638848935083852873732),(1188,8389042221),(1189,69827377872958),(1193,1139543212245655740),(1195,1044962120633344135),(1197,262470492037476332793191841836),(1200,1080989267109290089),(1201,572019281996005438),(1208,2576145825548438615441329004773407),(1209,46733271146501),(1211,15301640244),(1212,67623522172948),(1216,72846340961476933524832328),(1221,7583793169),(1226,4685981958111545188425),(1228,8523218975),(1230,9371972920119112179817),(1238,123616465476733269268643844),(1239,90713266470932),(1243,1080989267109322861),(1246,314474553079809162984198832194),(1248,8389042224),(1249,8389115957),(1254,62128917299217),(1271,68725986992181),(1276,572013783363952671),(1280,1122324),(1287,69825297104947),(1313,563017031214342189),(1317,4058752127208035762198),(1318,68727060471825),(1326,972895730301067411),(1330,495453140528439334),(1331,9372026980913873535142),(1332,314470321470415540720478142508),(1335,563017031214735420),(1340,463922444504735766),(1343,8855473099851636269140),(1347,4058752127208035786790),(1351,1026930674324283422),(1352,544992186539229222),(1358,1026930678418055273),(1360,8412670170691841892436),(1366,1148550411231887567),(1378,382843355748802580),(1380,123314603042287727034376258),(1381,4685972948162437439538),(1382,8275537589216073184804686313168962),(1383,4169459613798752854093),(1387,572018182081609791),(1391,5704507411),(1394,1080933736537448515),(1405,9371914363979785339006),(1411,572025879736918076),(1413,544996034964398118),(1416,69827176046639),(1427,8302034751047790207121),(1428,1035953266741813278),(1437,544994935452770340),(1440,468430992672825423),(1442,486445941273698372),(1446,8523595835),(1447,3984965149811403816965),(1451,468430992873545735),(1455,8523849787),(1456,4501496501875354517541),(1457,37782953708079925550268453),(1458,4612172464368527114300),(1461,8389091359),(1466,1040449725718405270),(1470,3221610527),(1478,3557064723),(1480,8523218991),(1482,1085495069048758447),(1498,1153061708514517214),(1511,279806489139381418888288976900),(1517,572025879736934462),(1527,57181517684783),(1530,10847153946333888954374),(1533,807170154911494033511581073480),(1552,572025879736934494),(1554,7268580177124371767356),(1556,4612194982366663966773),(1578,5704802357),(1579,69827377520690),(1587,9335137992517186986129),(1588,14227628085),(1590,69825498636355),(1592,5839020054),(1596,8707908163812835532964),(1606,468422194901835797),(1612,1842008535035191302),(1625,563000534513369133),(1629,572025879535558743),(1635,14966988897),(1639,454892702778163205),(1643,56630687899667),(1644,4058752127208774099017),(1647,161631296610313),(1650,463918595878494230),(1662,1040455223679312073),(1663,69826371084375),(1665,6107619359),(1669,5838725128),(1677,1071983720276877513),(1683,21763099804354644795244548),(1684,3910970977696532979718),(1687,77380587593335931865243849),(1691,116558701961237),(1692,2150173130585465956269840052797468),(1693,4686022496006420889679),(1695,5838725140),(1703,69824827506719),(1704,67625804152854),(1711,309519165997544756919495245870),(1712,10773348928149528936452),(1714,1842020080779714564),(1722,119989097659022580941733892),(1725,12839492374438441771036),(1727,68726724976693),(1728,10847153946334090280966),(1731,68723637919792),(1743,69827377856572),(1746,68727664844845),(1747,279807395833728110513388732462),(1748,454910297112125460),(1750,68723436593188),(1759,572013783632502857),(1762,123709488226505),(1779,55528894341140),(1783,161085299392611),(1784,21441953300487),(1794,1783483730783207455),(1798,46734143561745),(1802,1157564204669861984),(1805,3557138452),(1808,8389484597),(1819,10847153946333888954391),(1820,68726725247029),(1821,1819512527668027438),(1827,14905541237437054664757),(1833,468430992873914404),(1872,31435797993673398306627605),(1873,68726724927508),(1881,1008876143908749399),(1882,138546787311636),(1884,3837386691973973352455),(1895,262474421489161483201370275844),(1900,572019281996005407),(1904,495453140528324615),(1906,3874271165776117669908),(1909,8855464099249048592480),(1915,77380587593332631518183569),(1917,122060489056413),(1921,1819516378978697269),(1924,4899110929),(1934,125351037165588),(1938,262473816140686350512724017158),(1939,8214690355266556165292224770646037),(1945,16979230750),(1946,100616454447133),(1947,4169419074803425943564),(1953,123151745474580),(1956,69825095983126),(1959,12214853719),(1976,11953981098307493601284),(1987,1080973869852729374),(1992,54981420294173),(1994,1463717712080592900),(1997,56631157776391),(2003,8781695141207252517064),(2024,180229),(2028,1010196854899879905402200621122),(2039,139103254085719),(2079,139652271947900),(2080,892973),(2081,68723033800733),(2082,2271892345193887405184151401414660),(2086,29140346839060),(2112,1787969188669833225),(2114,77077913371533560258347208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10540b68def0c31 0x1bc35c822f171a 0x7408d812100d6 0x26431a8a4301ce) (w 0x14403a8c6901ba 0xbec1cd409f8036 0x2384452801d11aa 0x6c0288075013e)) (q (w 0x299405d401d86c2 0x1b44840815b045e 0x1bc12f86db0d92 0x48408d824900d6) (w 0x1462d8800d0a96 0x258a03ac6250f85 0xf9c1e383d30ec6 0x27e2a584d5053e))) (q (q (w 0x39c12480ad00a1 0x137c04f80750122 0x1462d8800d0a96 0x484035806f0fd1) (w 0x413438d82428123 0x2e4028409f801a 0x342a58ae50036 0x5641214051803a)) (q (w 0x176c28f40a7922a 0x39c3d840af8a3a 0x27e056809e8163 0x39c056c6251149) (w 0x1f1403581988173 0x23f405c88790242 0x9fc124405180a2 0x2ec07380988177)))) (q (q (q (w 0x2640758bda8133 0x2b94006854b1842 0x37204cc00d0a96 0x137c04c87c510f2) (w 0x7600e801b00a2 0x72028c5b1013d 0x189445a401d86c2 0x27e00680050133)) (q (w 0x1442b88ad01b9 0x3400287b3001a 0x3400e800b013e 0x84c2f180ae803b) (w 0x27e30a82ad1b0e 0x7415f80c711f9 0xdd205dc32d001a 0x34a206dc433207e))) (q (q (w 0x183411f83e704be 0x1445438ee10c2a 0x2ec06d85b1132a 0x742a5801b01ee) (w 0x17841a14051801a 0x12641b48cff2102 0x1bfc39386db007a 0x152c0418e4705da)) (q (w 0x16240068e2104fe 0x235201ec5870b02 0xf41ba80bb8c52 0x90c2c0822f1f22) (w 0x9fc751890f047e 0x3413b843309be 0xf600e801b00a2 0x7400d80c701b5))))) (q (q (q (q (w 0xcfa028c32d001a 0x36e37c870f1aea 0x31e006832d018d 0x34e417f83c70681) (w 0x3a62a5808305ea 0x126407490810e45 0x29bc1688e390c6e 0x152c0418c290b02)) (q (w 0x2ec074c27f001a 0x137c06388ef06ea 0x35406f84330036 0x7401e8c8d00a2) (w 0xdaa01ec00d0a96 0x189475a40519f2a 0x3400e803d0016 0x31e07a800c8177))) (q (q (w 0x3cdc70281cb0be5 0x3c0c24d83d30b06 0x326434c872306da 0x2f3c0359081097e) (w 0x1f0c68181071a16 0x20c26f80c711a6 0x2ac07b86250a96 0x2c06f80d501c6)) (q (w 0x7405d801b001a 0x1abc78e40bb807a 0xf4005801d0c52 0x1eda063c0bb001a) (w 0x388431480dd01d2 0x31c06f80d5191a 0x2c2a5801b09be 0x2ec006801d007a)))) (q (q (q (w 0xf608c8050803b 0x299c0f581770f7d 0x238c17d8847030e 0x146006800510da) (w 0xe3424e87450b21 0x20ac209842b0a1a 0x189444f8da905a6 0x137c02888cf1bce)) (q (w 0x6c47a832111b6 0x14600e886d11c6 0x2ee0738625113d 0x386c0908adf02bd) (w 0x227c7c381eb1332 0x211c0c3862514ce 0x23d405d80510a6e 0x23dc46d886d065a))) (q (q (w 0x584006801d000a 0x3400e800511ee 0x31e07287be80a3 0xabc47a88e310da) (w 0x14600e80511162 0x3764cc82c102ed 0x23dc2a180bb0f7e 0x238c02888b1000a)) (q (w 0x3a600e800d10da 0x23d201fc0e7007d 0x238c43680e9018e 0x7d44a540c7803a) (w 0xe1c2628a6912b6 0xc142a180e11b7e 0x1182074c00d04ee 0x36c30b82cf1966)))))) (q (q (q (q (q (w 0x37c22f89ad1a72 0x3a4387836d01c6 0x150c0708dbf070e 0x36e0068cd7060a) (w 0x23d406d80370f7d 0x137c06382af00c2 0x74471886d0036 0xb9200dc00d00a2)) (q (w 0x22aa00ec60f0c76 0x14600688bb00fa 0x3444a807d1125 0x1dc403e876e818f) (w 0x5143d440db801a 0x20e2075c83d1066 0x212c70a86250466 0x177c19680eb09be))) (q (q (w 0x1f445b40eb8036 0x3d6006800b118e 0x3441d803b1099 0x20ec002884c8207) (w 0x3ae0758102820b 0x218c081c1450f71 0xa4419f410b9176 0x2244d7410f823e)) (q (w 0x46c03280ff0596 0xb2a044c1870242 0x21d409f41139402 0x46631288c5022f) (w 0x386c044801d0065 0x8a43da801d9332 0x3c240a785d901b6 0x144063807d01ce)))) (q (q (q (w 0x177c196811918d2 0x14600680eb0036 0x229c42b81450f65 0x37c0a7405180a2) (w 0x36e43188df076a 0x1dfc2518407164d 0x2262278f090112 0xb343bf8071067d)) (q (w 0x3443ed843102a6 0x83c01482fd0112 0x79c428899904de 0xcb422786250f86) (w 0x1eda014c01b01b6 0x1c634087b10d3e 0x19412081650595 0x83c01981210c22))) (q (q (w 0x21444cc827b04e2 0x188c2ef8f0900e2 0x133477d805c8067 0x194c009859d172a) (w 0x1ec4428826f08fa 0x1a0401980e71a6e 0x6c18a818704c6 0x8a400e87c28067)) (q (w 0x39c70685d90efe 0x31a401988a3064a 0x137c00d85df0052 0x76075805101b6) (w 0x1a7c014c6251125 0x22d431186811152 0x7600d8051003a 0x2640068005207d))))) (q (q (q (q (w 0x22aa019c32d01ea 0x2352028c8e1000a 0x189431188a50d3e 0x14406588fd0d02) (w 0x6c075801d0066 0x42a00ec361001a 0xcb40ff88630372 0x189402c4033801a)) (q (w 0x3429b8021030e 0x22600e80330043 0x26646286231171 0x26403e83d11169) (w 0x342a4832d0112 0x18c425407d803a 0x3bdc266801280c7 0x1e643b9822918ce))) (q (q (w 0x61c1318f351c1a 0x1a043118aa1153a 0x152429b832d07ca 0x1f40108063001a) (w 0x14dc00d800d0066 0x188c4ce4021803a 0x42141dc854e8067 0x1433988a9176a)) (q (w 0xec45a40338066 0x1524196803311fa 0x1445a4033801a 0xcc028403b91fa) (w 0xd840104033801a 0x7600d801d0066 0x8600e82bf0415 0x1da019c2db1095)))) (q (q (q (w 0x23f442580a305fa 0x1de21980fb062a 0x1dc462871d1f4d 0x8447e85c90066) (w 0x10cc15f80fb062a 0x7600d832d003a 0x2d8a010c81f1289 0xd8407940338e1a)) (q (w 0x1dc3bb87aa80ef 0x1dc42d840c80ef 0xf043d44077803a 0x219a03ec01d1066) (w 0x1b6c117824d2102 0xcfa044c4c5047e 0x369436d9081151e 0xb341ca87b705fa))) (q (q (w 0x34406a84310c52 0x63414b829b0112 0x113c18a81870f56 0xbb431a832d0f72) (w 0x226006827f10a2 0x1ec201fc635007d 0x9fc42883610112 0xcfa044c5df007e)) (q (w 0x42042a48f25009a 0x1b6c0d3822f0a16 0xbb4262823f0486 0x24a431a81c1071a) (w 0x1eca04cc00d04fe 0x1f413f88510112 0x1de03b801d0036 0x8608384c10041))))))) (q (q (q (q (q (q (w 0x1f62ba8cbb1179 0x866a782c50041 0x22671080f30f69 0x840448c6d10b5) (w 0x25242be40898bbe 0xa6c04c8f270147 0x24a41c68e21031a 0x1eac31a81c104fe)) (q (w 0x177c010808909be 0x8600e801b00ee 0x1de3d980050f89 0x2264538005118d) (w 0x177c456885701c9 0x21e447780e481b7 0x177c03b80db000a 0x8400e801b001a))) (q (q (w 0x8601087c481b7 0x842e480690f51 0x8600d87b9062a 0x252406a829d0dcd) (w 0x1ac5b582b7057a 0x342c69f881f1246 0x177c13f8021020e 0x7606d801d0036)) (q (w 0xb3c23d80330185 0x861168dad1afe 0x13ec5858acb0575 0x1b243728d61043e) (w 0x3436d86d71a52 0x1a61608b908067 0x9c411780c50065 0xd840a280910d72)))) (q (q (q (w 0x1ac70d811b1e12 0x150c034812100de 0x128c5a64033801a 0x215c29084491a52) (w 0xcc16182c703ba 0x386c07f806b00d2 0x150c318811b0242 0x1f0a019c00d06c2)) (q (w 0x150c06e40919e66 0x188c03840c3801a 0x6c3da80750f86 0x30c006801d0a86) (w 0x177c00e803306c2 0xb82019c05b0036 0xdec08780a50dfe 0xadc0af829b0afa))) (q (q (w 0x35407180e7057a 0xd840a2854300d2 0xbe41b5405b801a 0x1bfc34c90810612) (w 0x9c471d80718db6 0x38c073836100b6 0x342a1806901aa 0x147c19a8ad680b7)) (q (w 0xefc367815b17ea 0x30e006854300d6 0x18540618017023d 0x16a415e81c7047a) (w 0xd840a2805b04f6 0x150c03480d501c6 0x189443a4017801a 0xcb426f80c7002e))))) (q (q (q (q (w 0xc241b5401781ce 0x57c05286ff0d32 0xaf414f829b0afa 0x3402dc543056e) (w 0x29606a80e301ce 0x1c62a180710dbd 0x9c4006854300d2 0x39c1b080a50187)) (q (w 0x52052c0d501c6 0xcd432c838f08ea 0x2fd4092851f0666 0x1af408f849b19be) (w 0x1a4c35c87290d9e 0x342a18c99077e 0x35406f80e301ce 0x54184805e802b))) (q (q (w 0x8f430886150c2e 0xaf482081c70396 0x6ac2a183610b52 0x3413d88510352) (w 0x740198017014a 0x39c250801b0bbe 0x1b446c040158066 0x1b6c0d382c3000e)) (q (w 0x150c13b84c50132 0x24a46cf838d08ba 0x1c200bc00d04fe 0x38c01f845d16be) (w 0x2524006801701aa 0x177c00e8361002a 0x252469440178036 0xb1c62b8521045a)))) (q (q (q (w 0x117400b82c3000e 0x742a18361002a 0x1dc0064015801a 0x1b2c2aa851e802f) (w 0xaec34c81ed03e6 0x5dc377810117de 0x484035806f002e 0x386c00685430236)) (q (w 0x23ba00bc015003a 0x1da019c8ad000a 0xcc00b403f81ca 0x21e200bc00d002a) (w 0x2e202fc857000a 0xec014800d000a 0x5c01f80e7001a 0x177c00a803300be))) (q (q (w 0x231200ac00d0036 0x120442540179fde 0x20c0748090807f 0xc141b389f90a86) (w 0x30c02d4071801a 0xf4672405b801a 0x71c11e8b3b0c2e 0x16c13d9041057a)) (q (w 0x150c04180e319ae 0x1c4006830506ce 0x1ac1b5405b8bbe 0x1b14365868d0dfe) (w 0x3394025803080d7 0x185430b8cd90a42 0xd9c2a1816d0482 0x1482025c00d060a)))))) (q (q (q (q (q (w 0xa1c30a8cd90062 0xcfc01682430482 0xd9c2a1800100de 0xb60068277060a) (w 0x12c018c2870281 0x9dc10b802d00d6 0x335c2a18083060a 0xdc048402d801a)) (q (w 0x150c04185df005a 0x672016c05b001a 0x184c20b83ab001e 0x150c53c8ce51496) (w 0x3e0068cd7060a 0x42401e83bf0255 0x16c01680e3001e 0x150c04183050bbe))) (q (q (w 0x131420d400f801a 0x7dc36a8d290ea6 0x33642908e3704ee 0xb1c0558c71191a) (w 0xd9c0078363000e 0x6c2ef8015060a 0x3e006801d0a86 0x210441d8d1b107d)) (q (w 0x346c3b94015906e 0x6e3b5876f0eea 0x1e6a00ec2db0f6d 0x148a016c8df017a) (w 0x283c6d380a90976 0x2d3c0b480ed0c2a 0xde0018001199e 0x90201ec0430241)))) (q (q (q (w 0xf408d404b96c2 0x16e1978532807b 0x1bc40a48041023d 0x1ae30a8ea08083) (w 0x8744e683e1024d 0x48401e82a480df 0x18a453f40718236 0x16bc00a801d1192)) (q (w 0x20e31d8ac8803b 0x164c22c8acd0bd9 0x17b204cc57b0dc2 0x7404c83d5036e) (w 0x61c3d4401d8bbe 0x1ecc02d87ae8133 0x16e2d787b90132 0x116432d808309cd))) (q (q (w 0x16c2bd8acf0dc2 0x1bc03880e7003a 0x51414086a70d36 0x33f404e83ec803b) (w 0x22a444188b9065e 0x1c2a02dc01505b6 0x17cc24d83d908ea 0x195c30c804b1056)) (q (w 0x8bc06280c10cb2 0x1c4086821d10ee 0x16dc34d86a70642 0x1bc2037c03d0236) (w 0x16c03782a1006e 0xb408d812100ca 0x16bc34d82790642 0x20444140378b6e))))) (q (q (q (q (w 0x5402d801b05b6 0xc7404c852e802b 0x1f0c3d9815d065e 0x12c1e7807a8037) (w 0x17bc2f88d610b06 0x874036822f018a 0x1a6c3538071021a 0x12e01e81210236)) (q (w 0x1bc432e802512f1 0x46c090804b0542 0x1b6c39480370d92 0x7413c86e10dbe) (w 0x47c0248084806f 0x4a2024c21d00ce 0x25c4020c0410976 0xa84138823b0db6))) (q (q (w 0x12400d801510a2 0xa0435686c10d32 0x39c190801d005a 0x5601b80e301aa) (w 0x24415080410cc1 0x1b0434c85af0af6 0x16bc2bd86df0db6 0x39c07180d5002a)) (q (w 0x1c200ac321006e 0x1a6c35382a710ee 0x14454401b8dbe 0x1444311801d91aa) (w 0x65c01280270ed2 0x9e4090803d0036 0x3400a803b001a 0x39c08a80ac804b)))) (q (q (q (w 0x3400a803b004a 0x100c5be8076802b 0x3400780150426 0xd4c663844c802b) (w 0x1ae40628429059a 0xf403282f701fe 0x1ec407381210236 0x1f0c18e83150c4a)) (q (w 0x1efc08187b30f5e 0x28041f64025828a 0xcbc05d8cfd013a 0x222c47a88b11182) (w 0x39c0bd87ae804f 0xde447862510fa 0x115418f8a5d00f1 0xc7418a87a90f6a))) (q (q (w 0x7c1ca883c8083 0xc540208999041e 0x61c049401f863a 0x7c462884b005e) (w 0x7e0138315006e 0x11f469785cd0119 0x128c77d40378d02 0x173402e86610083)) (q (w 0x624304859d0b5e 0x266442882a1041e 0x260401b80130f66 0x229c0c384010d02) (w 0x21fc45a87951076 0xb40138315003e 0x540078321004a 0x22c400288f6803f)))))))) (q (q (q (q (q (q (q (w 0x9e1ca8104804b 0xc540028891063a 0x22da024c00d00a2 0x940068049022a) (w 0x3c006801f0076 0x214a00ac361002a 0x297462a8079016e 0x7744278857063a)) (q (w 0x34318883310c6 0x2e340628038803f 0x10c17b86b9045e 0xc84081802c8073) (w 0x20e2016c00f003e 0x482024c8970876 0xe607389050072 0x51403a804b8f62))) (q (q (w 0x16e007801f002a 0x39c2ec80ed0115 0x188c3d7887d1106 0x17600f888f0c4a) (w 0x20f47758a5d00a9 0xc74002802f08a2 0x1b1441a82ba80ab 0x1cc0888d61043a)) (q (w 0x484353804305ee 0x176407382810236 0x177c2a280550092 0x322024c00d063a) (w 0xbc228883d0166 0x15618e853716ea 0x1efc44f80bb02f5 0x371401b801280cb)))) (q (q (q (w 0x22543c9803799fa 0x22e401b879880cf 0x2e340628ee4806f 0x484021824f0d72) (w 0x3b42ec80e70236 0x19c311803700df 0x14dc007801f00ca 0xc84024806300aa)) (q (w 0x14dc016805b00ba 0x34007801f002a 0x14dc013402d86c2 0x224418e801f002a) (w 0xb4028800f000a 0x1bc4544027801a 0x7c31288930c46 0x7c00a800f115a))) (q (q (w 0x5601388b5001e 0x340c25780b5010d 0xc8406688f50f86 0x14a013c0f70156) (w 0x4c267812f12ae 0x34fc06884190032 0x9c00b84210f86 0x3f401f818700ae)) (q (w 0xcbc10588fd0642 0xafc07d82510436 0x5421980f70156 0x39c1334015801e) (w 0x1eba00bc8df1c36 0x14448827b10a2 0x660078015001a 0x9ec42880b11c35))))) (q (q (q (q (w 0x2bea013c0150c4a 0x2dd422880b700fe 0x22940738e1a805b 0x640138105005a) (w 0x5c00680050866 0xe544254019802a 0x64447832f063a 0x5e00a800f002e)) (q (w 0x6606c827b05b9 0x22c413d82190579 0x6445b808f0f9e 0x540e280d91076) (w 0x23c200cc01701f6 0x234c47a81670d1e 0x61c02c862900ae 0x86c10588fd007e))) (q (q (w 0x9441978019116a 0x3c00a801701f6 0x3dc1b04015801a 0x13ec5a08034802f) (w 0x1b41178d610033 0x1b243688071021a 0x1b6c353869b0e0e 0x46c090803d0dbe)) (q (w 0x9e00682791c36 0x51421980690162 0x5400b862518d2 0x31a40a2804b001e) (w 0x3c00b84330c4a 0x2e345f78096806b 0x1ae4013822f018a 0xbdc09880430072)))) (q (q (q (w 0x229407389050242 0x5c01a805f0c4a 0x540078433000a 0x51438f4027801a) (w 0x5c013862518d2 0xd607b88ac802f 0xde312800b04ad 0x5e0068027002e)) (q (w 0x39c02681751521 0x4d410f4027801a 0x43403682a11332 0x4001811b0242) (w 0x2fd42de83108007 0x34a40014039815e 0x1b9436f869b0002 0x61b082790dae))) (q (q (w 0x1340778df10a41 0x358430a822f0d32 0x1b7c34b86c50002 0x670d827906c2) (w 0x1b3c36f87070071 0x10cc00040038dae 0xf609688b88073 0x3b64261827b0bfd)) (q (w 0x9bc4a9889f14fe 0x225c3d882a110a2 0x146401c803d0c4a 0x2a4201cc43306c2) (w 0x2d5c026811d008a 0xd8413c8de70006 0xf627d800d0866 0x1bfc7298f710a1d)))))) (q (q (q (q (q (w 0xfe27d8e3b0476 0x38c01f88511e65 0x10cc1b08039007a 0xe60078015002e) (w 0x2fec26387050e59 0x183431d851d074a 0xa7c32e86611332 0xa01ec5bf0582)) (q (w 0x427d80271bce 0xe407380018bb2 0x5c2198361007a 0xa2001c015001e) (w 0xf400040298b4a 0xa4030800181ce 0x3400180350a36 0xe0078015002e))) (q (q (w 0x14ec3128623112d 0xa600a800d0006 0xa401ac0e702e1 0x34001853b001e) (w 0xbc4294003802a 0x213c62a885b10ae 0x5c00180298156 0xbc4524003801e)) (q (w 0xe60028891118e 0x106a01bc00d006e 0x6c39387531af6 0x1b7c37080af064e) (w 0x3b40138bef0262 0x48470d853b09f6 0xa419080350236 0x3413c80cd0066)))) (q (q (q (w 0x5c001803701ce 0x45a001c015001e 0x141a00bc00311d6 0x228c462888f005e) (w 0x6e0018017001e 0x21d4000853b0069 0x6c00680cd11d6 0xc0078015002e)) (q (w 0x1a4c1188d268003 0x234c17c8bef007e 0x34fc7e880d50c52 0x3c3e181071a16) (w 0xacc06688eb10ea 0xec28c88fd0016 0x3400a80030002 0x3cc636801e8003))) (q (q (w 0xe000800f1c42 0x5643f80051121 0x5e006800300ed 0x16002802d1149) (w 0x3a8c11580b50055 0x19442c0854516ca 0x15c31488b1003a 0x5c00280a1116e)) (q (w 0x5413f89ef020a 0x137c00780510066 0x16001800d0002 0x1efa00bc00b1149) (w 0x1ea406b801b80ae 0x1ebc3dc87c50f56 0xc0028e21060e 0x31e2001c001001e))))) (q (q (q (q (w 0x1eac07940058606 0x8200fce210eee 0x14ec27d85811682 0x5942bf8005003a) (w 0x36b46bf80d50916 0x5c02f8277059e 0x14fc0a84021801a 0x14ec00c4027801a)) (q (w 0x1c1c367802704da 0x8415386df0dae 0x7bc00f805f002a 0x270c71082bd1292) (w 0x4007827f13de 0x3ca00cc00d0006 0x7e26f8c6d00fa 0x139a010c48b1fb1))) (q (q (w 0x47a013c4ab09b6 0x26b46b286131d72 0x11ec0108ecf1932 0x9c06a80e30916) (w 0x8429d826c8043 0x860068e2101ae 0x8416282c70c31 0x8b413b82cf0c72)) (q (w 0x252418381ef054e 0x9fc4e18e21057a 0x3c0018019003e 0x10943d940038002) (w 0x67c2c58b448033 0x12fc6af81c0803f 0x1c023843f1aa2 0x84c49b86a100e6)))) (q (q (q (w 0x8c4e08949056e 0x2dac69f81071a06 0x9fc4c58e211a16 0x10e408483128043) (w 0xd9425b84171e92 0x39c4b980a68047 0x1c1c39380230932 0x391c5218f910b0e)) (q (w 0xbb44948b071b3e 0x9e710827f0c6a 0x1edc16685451851 0x116c00682e90862) (w 0x5940028f1c8053 0x3a8c121857f0b02 0x5c13f802901a2 0x843d7800d00c2))) (q (q (w 0x1601080270f6a 0x177c7108ae5017d 0x1eda013c00d0a7e 0x116c068818305d2) (w 0xc404f823e8053 0x388413f8ea304f2 0x1eba015c00d0a7e 0x5c01587b50052)) (q (w 0x1429f83a9004e 0x16010827f001a 0x1edc0c68f2701f1 0x149c31a8e210f56) (w 0x9fc4948d9f071a 0x149c3d880d105d2 0x149c3d7800d00c2 0x1ca401184988043))))))) (q (q (q (q (q (q (w 0x9e401886e10e12 0xbb471080610042 0x9fc4948d9f071a 0x5940894021801a) (w 0x5ac107886310da 0x37c17383212086 0x38847598021026e 0xd1c4364021800a)) (q (w 0x83c431884f10f2 0x2dac4e08949208a 0x3540718e2104fe 0x1ee400d87c48047) (w 0x8c00dc7af0f52 0x8c69f801a8047 0x230402b883c8037 0x6c45d8881118e))) (q (q (w 0x400180050042 0x1ac0d2401b801e 0x1edc594809509f6 0x34710827f0f56) (w 0xba421882cd0a32 0x149c3d880d108b6 0x18413f892901c2 0x241a010c0df001a)) (q (w 0x25479384b70146 0x388406f8021109e 0x24a46cf838d01c2 0x86006806104fe) (w 0xda425b8f9b0fd1 0x3b3c0038bf48047 0x1b3c29d802312b6 0x69c30a822f02d2)))) (q (q (q (w 0xc411f82430dae 0x38422e8e2104f2 0x9fc4948d9f071a 0x843da4007801a) (w 0x1e0028527000e 0x41c4a48c712089 0x38c710827f16d6 0x2ab4295402181aa)) (q (w 0x106422d87c50cca 0x843d780238f7e 0x34030801701a2 0x4c0208010804f) (w 0xbf418d817d0872 0x14c0ed8357030a 0x3c418c840100f2 0x1e0c22d84210f7e))) (q (q (w 0x463d780230f52 0xb0c1b1853b0ae1 0x59400883211f22 0xc411f82430c2e) (w 0x5c01382791a7e 0x34710827f00c2 0x4401087b48023 0xc002801b000e)) (q (w 0x447a1800f0002 0x3c002801b000e 0x1eba002c0010006 0x463bb80078032) (w 0x39c0028001001e 0x165c612801c8027 0x5c22d82e90862 0x3c00980150072))))) (q (q (q (q (w 0x413f8003001a 0x4e07380d1000a 0x1992003c00f000d 0x9445b84190266) (w 0x1ddc00a8039002e 0x3c0068013000e 0x34400280030002 0x33c044400781ce)) (q (w 0xc000800d000e 0xbb40534007800a 0x3a8c56282430a16 0x9fc4b9803106c2) (w 0x1c00780050022 0x9fc00186dd0002 0x13c3b740118002 0x16042a28a4d16ca))) (q (q (w 0x116c017827f001a 0x4c314801c8027 0xb8c0994013865e 0x1c7433280cb0136) (w 0xbc18c84010c52 0x1854057401788b6 0x5c00988b08033 0x190445b800d020a)) (q (w 0x178c00c4013805e 0x84c14c8ea3047e 0x14fc15e82b70062 0x5c458801300a2) (w 0xbc45b87b3020a 0x34019827f0c82 0x25cc37782b68027 0x1f1413f811b0062)))) (q (q (q (w 0x224009800b114a 0x44019805f002a 0x3c0018005000e 0xae4000c001001a) (w 0x1600080d28007 0x1882003c0010c55 0x40fd400d8002 0x460008626801f)) (q (w 0x1b62009c0010c59 0x44bb40158002 0x9d414183c88003 0x5e48d89071296) (w 0x26004801518ad 0x7a000c0070001 0x12ec00b895b0a76 0x252c4838b110756))) (q (q (w 0x36945af82a11332 0xa00ac0010c6a 0x143d440038022 0x2c4400486da802f) (w 0x36944cc8b6b002a 0xc00b80010c6a 0x3d3c006800f06c2 0x444254001800a)) (q (w 0x4c1f488388007 0x34ec2dc82750506 0x25844db89bd1b3e 0x42ef8361107e) (w 0xc00386351066 0x3d3c00680051092 0x2a000c84d000a 0x1442480010026)))))) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),Z2054,Z2906⟩,⟨⟨Z186,Z4105,Z186,Z186⟩,(R u32 Z1514 32),Z2336,Z3304⟩,⟨(R u12 Z513 12),Z1771,Z2544,Z3641⟩,⟨Z967,Z1905,Z2764,Z3917⟩⟩,⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1214,Z2124,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z365,Z4121,Z365,Z365⟩,(R u32 Z1563 32),Z2355,Z3351⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1801,(R (R Z2618 u59 59) u179 179),Z3743⟩,⟨(R u92 Z1032 92),(R u37 Z1960 37),Z2796,Z3959⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4058 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,Z3158⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2401,Z3447⟩,⟨(R Z722 u110 110),(R (R Z1843 u44 44) u164 164),Z2653,Z3811⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),Z2826,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1452 21),Z2266,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u12 Z472 12),Z4153,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1737,Z2437,Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),Z2686,(R Z3900 u20 20)⟩,⟨(R u85 Z1107 85),Z2031,Z2862,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4028 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),Z2058,Z2910⟩,⟨⟨Z286,Z4109,Z286,Z286⟩,Z1519,Z2342,(R Z3315 u96 96)⟩,⟨(R u12 Z521 12),Z1775,Z2557,Z3651⟩,⟨Z972,(R u37 Z1910 37),Z2768,Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1227,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4125,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1592,Z2386,Z3359⟩,⟨(R Z643 u5 5),Z1814,Z2639,Z3749⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2801,(R (R Z3965 u27 27) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4062 u27 27),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1375 92),(R (R Z2219 u105 105) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2406,Z3491⟩,⟨(R (R Z745 u16 16) u143 143),Z1851,Z2661,Z3817⟩,⟨(R u21 Z1078 21),Z2018,Z2837,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z148,Z4092,Z148,Z148⟩,(R u85 Z1475 85),Z2276,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z477,Z4157,Z477,Z477⟩,Z1752,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3551⟩,⟨Z903,(R u37 Z1882 37),Z2693,Z3905⟩,⟨Z1128,Z2042,Z2875,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1190 32),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z293,Z4113,Z293,Z293⟩,Z1545,Z2346,Z3319⟩,⟨Z558,Z1787,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z988,(R u101 Z1932 101),Z2777,Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1256 u27 27),(R (R Z2165 u105 105) u110 110),Z3052⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,(R u32 Z1608 32),Z2390,Z3385⟩,⟨Z654,Z1821,(R (R Z2644 u113 113) u123 123),Z3757⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),Z2811,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1424 92),Z2251,Z3199⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,Z1724,Z2413,Z3501⟩,⟨(R (R Z749 u16 16) u143 143),Z1866,Z2675,Z3824⟩,⟨(R u21 Z1082 21),Z2022,Z2841,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4097,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u32 Z1501 32),(R u37 Z2285 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,Z1756,(R Z2483 u110 110),Z3598⟩,⟨Z922,(R u101 Z1890 101),Z2700,Z3909⟩,⟨(R u21 Z1132 21),Z2046,(R (R Z2884 u64 64) u184 184),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1197 32),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u32 Z1556 32),Z2351,Z3325⟩,⟨(R u12 Z567 12),Z1797,Z2594,Z3690⟩,⟨(R u92 Z1023 92),(R u101 Z1941 101),Z2792,Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4054 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2395,Z3427⟩,⟨(R (R Z692 u16 16) u142 142),Z1831,Z2648,Z3774⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z2815,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2257,Z3231⟩,⟨⟨Z466,Z4149,Z466,Z466⟩,Z1729,Z2425,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,Z2679,Z3868⟩,⟨(R u85 Z1103 85),Z2027,Z2855,Z3994⟩⟩,⟨⟨⟨Z177,Z4101,Z177,Z177⟩,Z1510,Z2330,Z3296⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,Z1762,(R Z2487 u110 110),Z3632⟩,⟨Z930,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3913⟩,⟨(R u21 Z1144 21),Z2050,Z2893,(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4025 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),Z2055,Z2907⟩,⟨⟨(R Z270 u5 5),Z4106,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1515 32),Z2339,Z3307⟩,⟨(R u12 Z516 12),Z1772,Z2548,Z3644⟩,⟨Z969,(R u37 Z1906 37),Z2765,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1215,Z2135,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z372,Z4122,Z372,Z372⟩,Z1569,Z2382,Z3352⟩,⟨Z618,Z1808,(R (R Z2619 u59 59) u179 179),Z3745⟩,⟨(R u92 Z1033 92),(R u37 Z1961 37),Z2797,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4059 u27 27),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2214,Z3166⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2402,Z3449⟩,⟨(R Z723 u110 110),(R (R Z1844 u44 44) u164 164),Z2655,Z3813⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,Z2829,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,(R u21 Z1455 21),(R Z2272 u76 76),Z3245⟩,⟨⟨(R u12 Z473 12),Z4154,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1878 37),Z2689,Z3901⟩,⟨(R u85 Z1108 85),Z2033,Z2863,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4029 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),Z2059,Z2911⟩,⟨⟨Z287,Z4110,Z287,Z287⟩,Z1520,Z2343,(R Z3316 u96 96)⟩,⟨Z530,Z1782,Z2560,Z3661⟩,⟨Z980,(R u37 Z1911 37),Z2770,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1229 u96 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,Z1597,Z2387,Z3375⟩,⟨(R Z644 u5 5),Z1817,(R (R Z2641 u113 113) u123 123),Z3752⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z2802,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4063 u27 27),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1384,(R (R Z2220 u105 105) u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2408,Z3495⟩,⟨(R (R Z746 u16 16) u143 143),Z1852,Z2664,Z3820⟩,⟨(R u21 Z1079 21),Z2019,Z2838,Z3983⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4093,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z478,Z4158,Z478,Z478⟩,Z1753,Z2471,Z3557⟩,⟨(R Z904 u20 20),(R u37 Z1885 37),Z2694,Z3906⟩,⟨Z1129,Z2043,Z2878,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4033 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1191 32),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1546,Z2347,Z3321⟩,⟨(R (R Z559 u76 76) u79 79),Z1788,(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨Z1016,(R u101 Z1934 101),Z2778,Z3950⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4051 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1288,Z2170,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2391,Z3388⟩,⟨(R (R Z665 u69 69) u79 79),Z1822,(R Z2645 u123 123),Z3765⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z2812,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1429 92),Z2252,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u12 Z460 12),Z4146,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1726,Z2414,Z3505⟩,⟨Z818,Z1867,Z2676,Z3825⟩,⟨(R u21 Z1083 21),Z2023,Z2849,Z3989⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4098,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u32 Z1503 32),(R u37 Z2287 37),Z3292⟩,⟨⟨Z495,Z4162,Z495,Z495⟩,Z1758,(R Z2484 u110 110),Z3602⟩,⟨Z924,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨(R u21 Z1133 21),Z2047,(R (R Z2885 u64 64) u184 184),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,Z2086,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4118,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1557 32),Z2352,Z3326⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1798,Z2600,Z3703⟩,⟨(R u92 Z1024 92),(R Z1957 u110 110),Z2793,Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4055 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2398,Z3428⟩,⟨Z698,Z1834,Z2649,Z3794⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),Z2816,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2260,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z469,Z4150,Z469,Z469⟩,Z1732,(R Z2432 u79 79),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z2680,Z3872⟩,⟨(R u85 Z1104 85),Z2028,Z2856,Z3995⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,(R u32 Z1511 32),Z2332,Z3298⟩,⟨⟨(R Z506 u76 76),Z4166,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1763,(R u57 Z2490 57),Z3633⟩,⟨Z934,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨(R u85 Z1156 85),Z2051,Z2896,(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1167 85),Z2056,Z2908⟩,⟨⟨(R Z272 u5 5),Z4107,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1516 32),Z2340,(R Z3312 u96 96)⟩,⟨(R u12 Z517 12),Z1773,Z2551,Z3645⟩,⟨Z970,(R u37 Z1907 37),Z2766,Z3942⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4123,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1573,Z2383,Z3353⟩,⟨(R Z639 u5 5),Z1811,(R (R Z2620 u59 59) u179 179),Z3746⟩,⟨(R u92 Z1035 92),(R u37 Z1969 37),Z2798,(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4060 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1372 92),(R (R Z2217 u105 105) u123 123),Z3168⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2403,Z3488⟩,⟨Z741,Z1845,Z2658,Z3814⟩,⟨Z1076,Z2016,Z2830,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u21 Z1456 21),(R Z2273 u76 76),Z3246⟩,⟨⟨(R u12 Z474 12),Z4155,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1750,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3546⟩,⟨Z883,(R u37 Z1879 37),Z2690,(R Z3902 u27 27)⟩,⟨(R u85 Z1109 85),Z2034,Z2869,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4030 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2060,(R u57 Z2923 57)⟩,⟨⟨Z288,Z4111,Z288,Z288⟩,Z1525,Z2344,Z3317⟩,⟨(R Z538 u27 27),Z1784,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z982,(R u37 Z1913 37),Z2771,Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1242 57),(R u122 Z2157 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R (R Z1600 u79 79) u96 96),Z2388,Z3378⟩,⟨Z650,Z1818,(R (R Z2642 u113 113) u123 123),Z3753⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),Z2804,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4064 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1712,Z2409,Z3496⟩,⟨(R (R Z747 u16 16) u143 143),Z1857,(R Z2670 u20 20),Z3821⟩,⟨(R u21 Z1080 21),Z2020,Z2839,Z3984⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4095,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1487 85),(R u37 Z2281 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z479,Z4159,Z479,Z479⟩,Z1754,Z2478,Z3560⟩,⟨(R Z906 u20 20),(R u37 (R Z1888 u5 5) 37),Z2695,Z3907⟩,⟨(R u21 Z1130 21),Z2044,(R (R Z2880 u64 64) u184 184),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z305,Z4115,Z305,Z305⟩,(R Z1548 u96 96),Z2348,Z3322⟩,⟨(R (R Z560 u76 76) u79 79),Z1791,Z2586,Z3670⟩,⟨(R u92 Z1017 92),(R u101 Z1937 101),Z2790,Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4052 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1293,Z2181,(R u57 Z3106 57)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2392,Z3417⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,(R (R Z2646 u113 113) u123 123),Z3769⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2813,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1435 92),Z2254,Z3211⟩,⟨⟨(R u12 Z462 12),Z4147,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1727,Z2416,Z3506⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1868,Z2677,Z3854⟩,⟨(R u21 Z1084 21),Z2025,Z2850,Z3991⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,(R u32 Z1504 32),(R Z2299 u173 173),Z3293⟩,⟨⟨Z503,Z4163,Z503,Z503⟩,Z1760,(R Z2485 u110 110),Z3610⟩,⟨Z925,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z3911⟩,⟨(R u21 Z1140 21),Z2048,Z2887,(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1202 32),Z2117,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,(R u32 Z1561 32),Z2353,Z3327⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1799,(R (R Z2615 u59 59) u179 179),Z3706⟩,⟨(R u92 Z1026 92),Z1958,Z2794,Z3957⟩⟩,⟨⟨⟨Z87,(R Z4056 u27 27),Z87,Z87⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2399,Z3445⟩,⟨Z700,(R (R Z1839 u44 44) u164 164),Z2650,Z3795⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z2823,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1447,Z2261,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u12 Z470 12),Z4151,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1734,(R Z2434 u79 79),Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1874 37),Z2683,(R Z3897 u79 79)⟩,⟨(R u85 Z1105 85),Z2029,Z2858,Z3996⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,(R u32 Z1512 32),Z2333,Z3301⟩,⟨⟨(R Z509 u76 76),Z4167,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1765,Z2511,Z3635⟩,⟨Z936,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨(R u85 Z1157 85),Z2052,Z2897,(R Z4022 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4027 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1168 85),Z2057,Z2909⟩,⟨⟨Z284,Z4108,Z284,Z284⟩,Z1518,Z2341,(R Z3313 u96 96)⟩,⟨(R u12 Z519 12),Z1774,Z2553,Z3649⟩,⟨Z971,(R u37 Z1908 37),Z2767,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1221,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4124,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R Z1579 u27 27),Z2385,Z3357⟩,⟨(R Z642 u5 5),Z1813,Z2630,Z3747⟩,⟨Z1038,(R u37 Z1970 37),Z2799,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4061 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1373 92),(R Z2218 u105 105),Z3178⟩,⟨⟨(R Z429 u137 137),Z4140,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u37 (R u1 Z1678 1) 37),Z2404,Z3489⟩,⟨Z743,Z1847,Z2659,Z3816⟩,⟨(R u21 Z1077 21),Z2017,Z2832,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4091,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1458 21),(R Z2275 u76 76),Z3257⟩,⟨⟨(R u12 Z475 12),Z4156,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1751,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3547⟩,⟨Z901,(R u37 Z1880 37),Z2692,Z3904⟩,⟨(R u85 Z1112 85),Z2035,Z2872,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2061,(R u57 Z2924 57)⟩,⟨⟨Z291,Z4112,Z291,Z291⟩,Z1536,Z2345,Z3318⟩,⟨Z554,Z1785,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨Z983,(R Z1931 u166 166),Z2776,Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1245 57),(R u122 Z2159 122),(R u122 Z2998 122)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R (R Z1603 u79 79) u96 96),Z2389,Z3382⟩,⟨Z651,Z1819,(R Z2643 u113 113),Z3756⟩,⟨(R u21 Z1052 21),(R Z1983 u167 167),Z2806,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4079,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1422 92),Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4144,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1723,Z2411,Z3500⟩,⟨(R (R Z748 u16 16) u143 143),Z1865,Z2674,Z3823⟩,⟨(R u21 Z1081 21),Z2021,Z2840,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4096,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1500,(R u37 Z2284 37),(R Z3261 u125 125)⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,Z1755,(R Z2482 u110 110),Z3561⟩,⟨Z921,(R u101 Z1889 101),Z2699,Z3908⟩,⟨(R u21 Z1131 21),Z2045,(R (R Z2881 u64 64) u184 184),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1196 32),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R Z323 u5 5),Z4116,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1553,Z2349,Z3323⟩,⟨(R (R Z563 u76 76) u79 79),Z1796,(R Z2590 u113 113),Z3689⟩,⟨(R u92 Z1020 92),(R u101 Z1938 101),Z2791,Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4053 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1294,Z2188,(R u57 Z3111 57)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2394,Z3424⟩,⟨Z671,Z1828,Z2647,Z3773⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),Z2814,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2255,Z3226⟩,⟨⟨(R u12 Z463 12),Z4148,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1728,Z2420,Z3517⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1869,Z2678,Z3866⟩,⟨(R u21 Z1085 21),Z2026,Z2853,Z3992⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,Z1507,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3295⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,Z1761,Z2486,Z3613⟩,⟨Z927,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3912⟩,⟨(R u21 Z1142 21),Z2049,Z2888,(R (R Z4018 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1205 u20 20),Z2122,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z359,Z4120,Z359,Z359⟩,(R u32 Z1562 32),Z2354,Z3328⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1800,(R (R Z2616 u59 59) u179 179),Z3742⟩,⟨(R u92 Z1030 92),(R u37 Z1959 37),Z2795,Z3958⟩⟩,⟨⟨⟨Z88,(R Z4057 u27 27),Z88,Z88⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3129⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1659,Z2400,Z3446⟩,⟨(R Z719 u110 110),(R (R Z1842 u44 44) u164 164),Z2652,Z3810⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),Z2824,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1449 21),Z2263,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u12 Z471 12),Z4152,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1735,Z2435,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2685,Z3899⟩,⟨(R u85 Z1106 85),Z2030,Z2859,Z3998⟩⟩,⟨⟨⟨Z183,Z4104,Z183,Z183⟩,(R u32 Z1513 32),Z2335,Z3302⟩,⟨Z512,Z1770,Z2541,Z3639⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 (R Z1904 u69 69) 101),Z2753,Z3916⟩,⟨(R u85 Z1158 85),Z2053,Z2903,(R Z4023 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723839311925) (lf 15101321435) (lf 3326235)) (node (lf 12013756563) (lf 14295801989) (lf 131407143297191) (lf 3359063)) (node (lf 99517413499013) (lf 7449731143) (lf 2023635) (lf 3375485)) (node (lf 1450033) (lf 9076798002144061571222) (lf 9445872513899808129212) (lf 1450033))) (node (node (lf 2617434119) (lf 16980123837) (lf 53332690051105) (lf 3309867)) (node (lf 5838659591) (lf 14430036103) (lf 8389500973) (lf 3375457)) (node (lf 12416491657) (lf 6510223377) (lf 16443547861) (lf 117657408552976)) (node (lf 483379) (lf 6376104027) (lf 9445881521099734106302) (lf 483379))) (node (node (lf 1122439) (lf 140200686117051) (lf 194620404039779) (lf 3244349)) (node (lf 990895282853200012) (lf 647245) (lf 69826438291503) (lf 3408231)) (node (lf 3020201997) (lf 14698602707) (lf 1153058410315284664) (lf 126456722931776)) (node (lf 9002857885867424759956) (lf 68725718556749) (lf 1157564759124410560) (lf 9002857885867424759956))) (node (node (lf 11745222791) (lf 141300197695665) (lf 1099008066820260036) (lf 3211591)) (node (lf 1581217) (lf 14027432133) (lf 1657385142991847472) (lf 3359091)) (node (lf 7449485359) (lf 8117540287063797563540) (lf 17114816731) (lf 126458870415456)) (node (lf 136352328261812) (lf 14832804045) (lf 3514795) (lf 136352328261812)))) (node (node (node (lf 1204357) (lf 11658900736126696767532) (lf 140202833862863) (lf 3293473)) (node (lf 46732801122323) (lf 125908377182341) (lf 1108012517094375590) (lf 3490135)) (node (lf 1368103) (lf 14027448519) (lf 2056371) (lf 3473789)) (node (lf 4362477585) (lf 123709622509781) (lf 69827243663455) (lf 4362477585))) (node (node (lf 11208302727) (lf 16980091053) (lf 1585320401457348640) (lf 3391797)) (node (lf 117657878806662) (lf 1035945575865442438) (lf 139104127590605) (lf 3490145)) (node (lf 101166211170440) (lf 14027432081) (lf 16712130791) (lf 1736788)) (node (lf 12550824083) (lf 104576584825608357357961242) (lf 9408965512754617893054) (lf 12550824083))) (node (node (lf 1187977) (lf 17114325179) (lf 59930430972003) (lf 3375425)) (node (lf 12819112087) (lf 1695949) (lf 131407143362735) (lf 3211625)) (node (lf 11879686309) (lf 1744981) (lf 1153058410180837560) (lf 125358553464916)) (node (lf 4228276263) (lf 139103322218715) (lf 3162371) (lf 4228276263))) (node (node (lf 6493974569610265067656) (lf 9445602264933595545760) (lf 1099008066820014244) (lf 3162443)) (node (lf 15100813457) (lf 14832738501) (lf 1007667) (lf 3252619)) (node (lf 4228243471) (lf 9003002018649834291348) (lf 68727732019293) (lf 126459138850916)) (node (lf 12819341499) (lf 53332690034775) (lf 3522833) (lf 12819341499)))) (node (node (node (lf 4630683653) (lf 139101174472891) (lf 14967070935) (lf 3211559)) (node (lf 12147925139) (lf 47834057990151) (lf 8121032807) (lf 3277149)) (node (lf 1324114368627269638) (lf 16040714439) (lf 9224480056518695862450) (lf 3383707)) (node (lf 12953460909) (lf 136904298930391) (lf 1720444884832075838) (lf 12953460909))) (node (node (lf 13355835527) (lf 69823350956091) (lf 9445746397716005191888) (lf 3522869)) (node (lf 1532059) (lf 14564253833) (lf 138554371571884) (lf 3342691)) (node (lf 163831125229612) (lf 5839167571) (lf 16577781975) (lf 1884262)) (node (lf 33538661834773) (lf 9224371956933029675162) (lf 141304358969569) (lf 33538661834773))) (node (node (lf 13758505101) (lf 35738356260913) (lf 55531981545509) (lf 3506497)) (node (lf 999903581619568782) (lf 5436448837) (lf 139654017433774) (lf 3285391)) (node (lf 11611185293) (lf 51132995510293) (lf 8389615675) (lf 139652204838996)) (node (lf 170428463464486) (lf 16980353243) (lf 3252619) (lf 170428463464486))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 61029808365607) (lf 3293515)) (node (lf 55528894275589) (lf 14832738445) (lf 1666398938913718322) (lf 3449251)) (node (lf 16040468655) (lf 1540282755446358086) (lf 1711436586065690716) (lf 136354877866086)) (node (lf 12550824091) (lf 69825498701903) (lf 3178773) (lf 12550824091)))) (node (node (node (lf 13221601413) (lf 12953559221) (lf 17114587351) (lf 3162411)) (node (lf 14295670933) (lf 14430101703) (lf 8389501029) (lf 3244383)) (node (lf 126455515504774) (lf 8781650092566125265038) (lf 16712114357) (lf 3506559)) (node (lf 1466419) (lf 16711885013) (lf 141304358985967) (lf 1466419))) (node (node (lf 7305658333200028598407) (lf 8523341883) (lf 9445746397715736690848) (lf 3473719)) (node (lf 12684894357) (lf 114362498449544) (lf 7449927727) (lf 3457381)) (node (lf 3288703013) (lf 5839151123) (lf 3080313) (lf 116561118134336)) (node (lf 1387137825643986964) (lf 68725718605909) (lf 141304224751809) (lf 1387137825643986964))) (node (node (lf 9731956871) (lf 1441187619047702576) (lf 13134568226422340206628) (lf 3227973)) (node (lf 53330676293649) (lf 7315497029) (lf 7047094321) (lf 3408241)) (node (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 13946306041455445753914) (lf 136353804124246)) (node (lf 12953526453) (lf 139103322218701) (lf 3326211) (lf 12953526453))) (node (node (lf 82814444134824463330082835) (lf 1459221259950268420) (lf 13208364209916567371814) (lf 3424597)) (node (lf 15369347237) (lf 5436465223) (lf 2007251) (lf 3187075)) (node (lf 12819226767) (lf 122610110881991) (lf 1711436585126035516) (lf 139654620758136)) (node (lf 35738222026805) (lf 12913288357932669026382) (lf 3277079) (lf 35738222026805))))) (node (node (node (node (lf 155655) (lf 68723839311917) (lf 123710025162959) (lf 3178785)) (node (lf 14161240211) (lf 15369543813) (lf 1108016365720846534) (lf 3408215)) (node (lf 125906229502117) (lf 5302181903) (lf 2023603) (lf 3391869)) (node (lf 4362477615) (lf 9076770979996205891734) (lf 9335178535360133824700) (lf 4362477615))) (node (node (lf 4764917767) (lf 12685058221) (lf 53332689952801) (lf 3326251)) (node (lf 1252047976952643590) (lf 15503777927) (lf 68726792429645) (lf 3408225)) (node (lf 12416589961) (lf 15101206735) (lf 16443547829) (lf 123154966773776)) (node (lf 417811) (lf 8255152219) (lf 9445881521099733975230) (lf 417811))) (node (node (lf 9731907717) (lf 12953575599) (lf 15504023779) (lf 3277117)) (node (lf 990895282450497676) (lf 745549) (lf 13503584176538181550126) (lf 3424615)) (node (lf 7315234853) (lf 14430134419) (lf 9445854497302812229816) (lf 136352327729216)) (node (lf 9002839869819446395028) (lf 12839492374438441861196) (lf 1157564759124213952) (lf 9002839869819446395028))) (node (node (lf 13892706439) (lf 141300197695649) (lf 1099008066820260004) (lf 3227975)) (node (lf 1843361) (lf 14832771277) (lf 1657384043480219696) (lf 3391859)) (node (lf 4228243495) (lf 9003002018649834406036) (lf 17114816699) (lf 136354475212896)) (node (lf 4228358203) (lf 16980353237) (lf 3547567) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 11658900734477227950124) (lf 15101321423) (lf 3178789)) (node (lf 46732801122309) (lf 1026937276964839556) (lf 1108016365720617126) (lf 3539287)) (node (lf 3154436103) (lf 14966989007) (lf 1859795) (lf 3506557)) (node (lf 12953460911) (lf 14564384981) (lf 69827243532351) (lf 12953460911))) (node (node (lf 13355786375) (lf 9298023808194401697964) (lf 1585320401457250336) (lf 3424565)) (node (lf 155035032051730) (lf 14027382981) (lf 139104127590573) (lf 3514795)) (node (lf 101166882275464) (lf 15101206673) (lf 16712130775) (lf 1753174)) (node (lf 102266662445202) (lf 14967087323) (lf 141304359002361) (lf 102266662445202))) (node (node (lf 9731940485) (lf 17114325167) (lf 57731139264549) (lf 3408193)) (node (lf 855771900466610318) (lf 1794255) (lf 140203773255855) (lf 3228009)) (node (lf 12685025453) (lf 51132995625029) (lf 2056315) (lf 126458065109076)) (node (lf 4228276247) (lf 15101305051) (lf 3187075) (lf 4228276247))) (node (node (lf 7674566190327676371080) (lf 9445602264933595480224) (lf 1892455) (lf 3195211)) (node (lf 15101075617) (lf 15906480325) (lf 811091) (lf 3375481)) (node (lf 7449600047) (lf 1761367) (lf 68727732019261) (lf 136354743648356)) (node (lf 12685107355) (lf 69825498701915) (lf 3391763) (lf 12685107355)))) (node (node (node (lf 4630814725) (lf 12685107381) (lf 17114587355) (lf 3227943)) (node (lf 14295408787) (lf 56630687883271) (lf 8121032805) (lf 3293533)) (node (lf 11745419399) (lf 13893165199) (lf 16980582645) (lf 3408255)) (node (lf 11879686289) (lf 16711885015) (lf 1720444884831944766) (lf 11879686289))) (node (node (lf 11208417415) (lf 4362592303) (lf 8302034753247350751392) (lf 3359031)) (node (lf 1794203) (lf 14564237449) (lf 1957999) (lf 3375461)) (node (lf 1532079) (lf 6107603027) (lf 2039929) (lf 2031736)) (node (lf 33538661720085) (lf 1810525) (lf 141304358969537) (lf 33538661720085))) (node (node (lf 11610988677) (lf 35738356260897) (lf 57731139018789) (lf 3522881)) (node (lf 999903581619536014) (lf 6241787981) (lf 7449976913) (lf 3309935)) (node (lf 15906218149) (lf 1531274456545771588) (lf 8523833435) (lf 123159664394326)) (node (lf 170428463464470) (lf 123709890928845) (lf 3260675) (lf 170428463464470))) (node (node (lf 1204243) (lf 55531042086981) (lf 56631493189671) (lf 3342667)) (node (lf 1315079681447600132) (lf 15906480269) (lf 2023669) (lf 3473785)) (node (lf 12819226791) (lf 1540282755446358038) (lf 1711436586065690684) (lf 138553901154406)) (node (lf 16845856923) (lf 69825364451415) (lf 3227925) (lf 16845856923)))) (node (node (node (lf 13221666949) (lf 139101174472885) (lf 17114587343) (lf 3195179)) (node (lf 954862087049461892) (lf 15503843527) (lf 7315693645) (lf 3293535)) (node (lf 12416508069) (lf 1712209) (lf 16980549861) (lf 3539327)) (node (lf 434227) (lf 16711950553) (lf 141304358887647) (lf 434227))) (node (node (lf 145136138895364) (lf 8523341871) (lf 9445746396616225063072) (lf 3506487)) (node (lf 846764701211852940) (lf 118760544960648) (lf 8523735119) (lf 3506533)) (node (lf 4094042157) (lf 14430150867) (lf 25233924200) (lf 117660629778496)) (node (lf 1387141674136010772) (lf 53332555767885) (lf 141304224555201) (lf 1387141674136010772))) (node (node (lf 113809185431687) (lf 1441187619047702560) (lf 13134550210374361710628) (lf 3260741)) (node (lf 158333969637392) (lf 5167947789) (lf 1657385143260479568) (lf 3457393)) (node (lf 1433647) (lf 1531274456545656852) (lf 17114833147) (lf 138552827412566)) (node (lf 136902151184565) (lf 15101305037) (lf 3350935) (lf 136902151184565))) (node (node (lf 10134659219) (lf 14295867589) (lf 13208337187768711561254) (lf 3473749)) (node (lf 12148056197) (lf 6376005711) (lf 2007219) (lf 3219847)) (node (lf 16040583343) (lf 119311441649815) (lf 9445872513900345131228) (lf 139654889193596)) (node (lf 68723839311931) (lf 12913288357382577635406) (lf 3293463) (lf 68723839311931))))) (node (node (node (node (lf 141838207991812) (lf 68723570810925) (lf 140202833862871) (lf 3211553)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 1108016365720846502) (lf 3424599)) (node (lf 125906229436549) (lf 7449862223) (lf 2056419) (lf 3416479)) (node (lf 3288719377) (lf 9076798002144061472918) (lf 9445872510601273245884) (lf 3288719377))) (node (node (lf 4765048839) (lf 139100905971885) (lf 53332555735073) (lf 3457327)) (node (lf 14429642899) (lf 127008023109831) (lf 68726792429613) (lf 3440993)) (node (lf 101166882275492) (lf 14027448465) (lf 16443416757) (lf 1474612)) (node (lf 12550840499) (lf 6376087635) (lf 9445881521099197104318) (lf 12550840499))) (node (node (lf 9731907717) (lf 140200686117039) (lf 15436906723) (lf 3277119)) (node (lf 990895282853150860) (lf 745551) (lf 140203773452495) (lf 3457383)) (node (lf 4094009357) (lf 14698569875) (lf 1121531563521802424) (lf 138551351017536)) (node (lf 9002857884217955877012) (lf 12839492372788973043788) (lf 1157564758855778496) (lf 9002857884217955877012))) (node (node (lf 927837190414786694) (lf 7121298999747529801888) (lf 1062975421309026468) (lf 3293511)) (node (lf 15100813457) (lf 15906513101) (lf 1007715) (lf 3424627)) (node (lf 3154436111) (lf 9002984002601856041108) (lf 1144052860663316666) (lf 138553498501216)) (node (lf 8254890043) (lf 16980353229) (lf 3383707) (lf 8254890043)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 17114603743) (lf 3227941)) (node (lf 1243022085866012676) (lf 1630279) (lf 7047274597) (lf 3391835)) (node (lf 6912598055) (lf 16040730831) (lf 1859763) (lf 3539325)) (node (lf 11879702673) (lf 136903762043093) (lf 69826438225983) (lf 11879702673))) (node (node (lf 10134610055) (lf 1564735) (lf 1585320401323032608) (lf 3473717)) (node (lf 155037179789339) (lf 14564253893) (lf 139104127393965) (lf 3228003)) (node (lf 101166882259080) (lf 1008921229322190992) (lf 17114783975) (lf 1835104)) (node (lf 1482805) (lf 14967070875) (lf 141304359002337) (lf 1482805))) (node (node (lf 112709673787525) (lf 1144019871287689390) (lf 59930162520133) (lf 3440961)) (node (lf 999887088542466190) (lf 14631420108) (lf 139654017630414) (lf 3342697)) (node (lf 15906250925) (lf 51132995624981) (lf 8523849851) (lf 136353669906516)) (node (lf 3422871575) (lf 139103053766869) (lf 3195139) (lf 3422871575))) (node (node (lf 7674638256168252850316) (lf 9445602264933327044768) (lf 57731273252903) (lf 3244363)) (node (lf 1351717) (lf 13758931085) (lf 811059) (lf 3408249)) (node (lf 91277957943850287122137102) (lf 52232641470535) (lf 68727731888189) (lf 138553766936676)) (node (lf 12819325107) (lf 53332690001999) (lf 3490067) (lf 12819325107)))) (node (node (node (lf 10000343173) (lf 139100906021045) (lf 140202699579599) (lf 3309863)) (node (lf 12147925125) (lf 1468220762757849094) (lf 1621361843598311524) (lf 3342685)) (node (lf 15503581351) (lf 16040845519) (lf 16712114405) (lf 3441023)) (node (lf 106114751766673) (lf 15101272277) (lf 1720444884026638398) (lf 106114751766673))) (node (node (lf 13355901063) (lf 8523358271) (lf 9445746397716005191840) (lf 3408183)) (node (lf 14698111123) (lf 118761216065732) (lf 8523735143) (lf 3391845)) (node (lf 12483674284) (lf 5704933395) (lf 25233924200) (lf 2064508)) (node (lf 1387141674136125476) (lf 53332555817045) (lf 141304358772929) (lf 1387141674136125476))) (node (node (lf 13758734477) (lf 35738356162593) (lf 59930162274341) (lf 3547567)) (node (lf 999903581216882830) (lf 7315529805) (lf 7449976881) (lf 3342703)) (node (lf 15906349229) (lf 1531274456545771540) (lf 8523833403) (lf 125358687682646)) (node (lf 170427658059798) (lf 139103322218709) (lf 3293443) (lf 170427658059798))) (node (node (lf 1543675923) (lf 55531042021381) (lf 61029808136231) (lf 3375445)) (node (lf 1315106069726666756) (lf 8707854109071898083468) (lf 2056437) (lf 3506553)) (node (lf 11745419407) (lf 1540278906820018198) (lf 1711436586065559612) (lf 139653412798566)) (node (lf 9224227824150620029082) (lf 69825364418639) (lf 3293461) (lf 9224227824150620029082)))) (node (node (node (lf 13221798021) (lf 12953559213) (lf 1843297) (lf 3244331)) (node (lf 1237015) (lf 13893165191) (lf 7315693613) (lf 3318163)) (node (lf 12416508041) (lf 6510223439) (lf 16980549845) (lf 1179664)) (node (lf 3959857203) (lf 1117015867454570708) (lf 141304358887615) (lf 3959857203))) (node (node (lf 9731907719) (lf 11732696719620923932718) (lf 1859683) (lf 3522871)) (node (lf 990879889287708812) (lf 118761216065672) (lf 8523735087) (lf 3539301)) (node (lf 7315267629) (lf 14698586323) (lf 25233924200) (lf 123158187999296)) (node (lf 6936804533563976614036) (lf 68725987057749) (lf 141303956119745) (lf 6936804533563976614036))) (node (node (lf 11745239183) (lf 1441187619047604256) (lf 13134568226422339960868) (lf 3293509)) (node (lf 158336117121040) (lf 7315628109) (lf 1657385143260479536) (lf 3482023)) (node (lf 3288719399) (lf 121510330671253) (lf 16980599003) (lf 139652339056726)) (node (lf 16711622837) (lf 16980386013) (lf 3416479) (lf 16711622837))) (node (node (lf 10403094675) (lf 15369609413) (lf 13208364209916567142438) (lf 3490133)) (node (lf 15369412773) (lf 7449747535) (lf 2056439) (lf 3309947)) (node (lf 16040452239) (lf 9076798002144061571270) (lf 9445872513900345131196) (lf 16040452239)) (node (lf 68723570860085) (lf 123710025195735) (lf 3162395) (lf 68723570860085))))) (node (node (node (node (lf 1106053) (lf 11658630518499585720364) (lf 15101321431) (lf 3244321)) (node (lf 1220629) (lf 117111747289221) (lf 1071983720075411622) (lf 3473751)) (node (lf 1026919682631049348) (lf 7449731087) (lf 2056403) (lf 3441021)) (node (lf 4362477613) (lf 9076798001593970114710) (lf 2089087) (lf 4362477613))) (node (node (lf 10134560903) (lf 16980091061) (lf 1585320401457348688) (lf 3375413)) (node (lf 14429642887) (lf 127008023044231) (lf 13429788191944442740780) (lf 3473761)) (node (lf 96768164659336) (lf 15101206733) (lf 17114800375) (lf 1572928)) (node (lf 12148170899) (lf 8255168603) (lf 9445881518900173848766) (lf 12148170899))) (node (node (lf 1122437) (lf 17114341567) (lf 1876069) (lf 3350935)) (node (lf 14966595739) (lf 181425459019852) (lf 140203773452463) (lf 3539303)) (node (lf 7315365933) (lf 981902380739747986) (lf 1153058410315055288) (lf 139650862661696)) (node (lf 9002857885867424645268) (lf 123709890978005) (lf 1157563659344150720) (lf 9002857885867424645268))) (node (node (lf 82209907429028706310520840) (lf 9445602264933595545776) (lf 1099004218327990436) (lf 3342663)) (node (lf 15101075617) (lf 14027432077) (lf 1007699) (lf 3539315)) (node (lf 7449468967) (lf 9003002017000365523092) (lf 2072701) (lf 139653010145376)) (node (lf 4228341787) (lf 1826911) (lf 3178761) (lf 4228341787)))) (node (node (node (lf 2483200005) (lf 12953559227) (lf 140202699612375) (lf 3309861)) (node (lf 1243039678052057092) (lf 56630687948871) (lf 66527500755045) (lf 3244381)) (node (lf 6912532487) (lf 14027448463) (lf 1728691) (lf 3359103)) (node (lf 106114751783057) (lf 15101272279) (lf 1720444884832075870) (lf 106114751783057))) (node (node (lf 11208351879) (lf 4362592315) (lf 141302345441441) (lf 3506485)) (node (lf 1269907) (lf 13356277897) (lf 130307430383788) (lf 3309923)) (node (lf 385069) (lf 1728595) (lf 17114783959) (lf 1867876)) (node (lf 33538661834789) (lf 14698569883) (lf 141304359002305) (lf 33538661834789))) (node (node (lf 11611021453) (lf 1581121) (lf 59930162520101) (lf 3473729)) (node (lf 999903581619568790) (lf 1679437) (lf 131407076245678) (lf 3342701)) (node (lf 12684992677) (lf 46734814781461) (lf 8389615707) (lf 138552693194836)) (node (lf 4228177943) (lf 14832853205) (lf 3227907) (lf 4228177943))) (node (node (lf 7674638256168252850312) (lf 9445602263833815416992) (lf 61029808365639) (lf 3260747)) (node (lf 55528894341157) (lf 15906611405) (lf 679987) (lf 3424633)) (node (lf 11879702695) (lf 52232641372183) (lf 68726792364093) (lf 139653278580836)) (node (lf 12819325083) (lf 69825498701911) (lf 3522835) (lf 12819325083)))) (node (node (node (lf 13221568645) (lf 16980091067) (lf 14967038159) (lf 3326247)) (node (lf 14295408773) (lf 1468229558850871302) (lf 1941613) (lf 3211615)) (node (lf 15503515783) (lf 16040714383) (lf 16712114389) (lf 3473791)) (node (lf 12953460881) (lf 136904298930389) (lf 14093884496544365527102) (lf 12953460881))) (node (node (lf 13356032135) (lf 69823350956079) (lf 9445746397716005126304) (lf 3424567)) (node (lf 12684845205) (lf 972891882010476680) (lf 7449927759) (lf 3424613)) (node (lf 1417261) (lf 6107619411) (lf 25233924200) (lf 2080894)) (node (lf 1387141674136125460) (lf 68725987057755) (lf 141304224751841) (lf 1387141674136125460))) (node (node (lf 918828891648401540) (lf 35738221944865) (lf 13134568226422340206660) (lf 3178821)) (node (lf 1318945) (lf 6241755205) (lf 7449944113) (lf 3375473)) (node (lf 15906218125) (lf 1531270608053633044) (lf 8255135803) (lf 126458199326806)) (node (lf 170428463366166) (lf 15101305045) (lf 3318163) (lf 170428463366166))) (node (node (lf 3422724115) (lf 1459212463857246212) (lf 13208364209916567371846) (lf 3391829)) (node (lf 12148121765) (lf 1695823) (lf 2007267) (lf 3539321)) (node (lf 16040452263) (lf 1540282755446259734) (lf 14020088513050138345532) (lf 138555109113976)) (node (lf 1548349) (lf 12913153249393756520526) (lf 3326229) (lf 1548349)))) (node (node (node (lf 7231862348606289805445) (lf 139101174472877) (lf 53332690051153) (lf 3260715)) (node (lf 5838659603) (lf 15503909063) (lf 8389501005) (lf 3342687)) (node (lf 12416589989) (lf 6510223437) (lf 16980549813) (lf 116557896908816)) (node (lf 3557187603) (lf 1794139) (lf 9445881521099734106334) (lf 3557187603))) (node (node (lf 9731907719) (lf 12953575611) (lf 6913040483) (lf 3178813)) (node (lf 990895282853200020) (lf 118761216049288) (lf 69826438291535) (lf 3359079)) (node (lf 4094009381) (lf 14295916691) (lf 1153058410315284696) (lf 125357211287616)) (node (lf 9002857885867424759972) (lf 68725987057741) (lf 1157564759124410592) (lf 9002857885867424759972))) (node (node (lf 13892722831) (lf 1441187618913386528) (lf 130307497435301) (lf 3342661)) (node (lf 1319057) (lf 6241755149) (lf 1657385143260282928) (lf 3539313)) (node (lf 4228259887) (lf 9003002018649834406084) (lf 16980598971) (lf 125359358771296)) (node (lf 16711688377) (lf 139103053717709) (lf 3449251) (lf 16711688377))) (node (node (lf 12013723795) (lf 15369674949) (lf 127008828350631) (lf 3539285)) (node (lf 15369281669) (lf 6375989319) (lf 2023651) (lf 3342715)) (node (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 9445872513900345000124) (lf 8781505959783715618958)) (node (lf 35738221977645) (lf 140202833862875) (lf 3277083) (lf 35738221977645))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df614783ed06e1 0x1dfe04f80a10009 0x71a3c0c3e30b05 0x88c0dec1bd09f6) (w 0x6f2080c0950202 0x164a0e3c09501f6 0xcc41b947838a9a 0x53c0a880ba8f0b)) (q (w 0x15c427383528f0f 0x90412281348f13 0x91627385928483 0x15a3c5c7050d69) (w 0x13d42c0478d85da 0x10541be45818b0a 0x1c4434045858a5e 0x1e4638886328f1f))) (q (q (w 0x1a8c3c9c7050e05 0x11a23cbc5710f2b 0x3d2232c46509ee 0x17242e584698c16) (w 0x14342424799800a 0x12d42c8479b8a06 0x1404283859e8f3b 0x1e8627481d28f3f)) (q (w 0x178438a863b0b26 0x1e8e34286890bbe 0x102c3d2c4010599 0x1ea627783728f4f) (w 0x6c3d5c0930015 0xd823d6c35f06c6 0xd8a1b0c36909f2 0x14742bd83698a0e)))) (q (q (q (w 0x1ec60cd81d28f5f 0x14743d9c55b0af5 0x1ede19883548f6b 0x1c043dcc7110e1d) (w 0xdfc28083848f77 0x1ef6201829906ff 0x1b623dfc28106c9 0x1f0626d85710f26)) (q (w 0x1ece28985ab0f65 0x1f0e2dc85b70e79 0x1f0c3b285bd0e89 0x8fc12181348ecb) (w 0x1f0e21f84768487 0x1f1639983990e51 0x1ccc3e3c39b0e59 0x1c3c38886ea8f93))) (q (q (w 0x15fa3e6c5390f97 0x19d23e7c55b0b5e 0x13c23e8c6810e22 0x192a370c5e50dc2) (w 0x16ac3a247d38e0a 0x16e43a347d58b66 0x151a3eac7d50ef6 0x77c2a3c54909e6)) (q (w 0x1f5e37d866a8a93 0x1f3a3ecc55b0afd 0x1a823edc21b0a3e 0x1f7e38787dd8e22) (w 0x145c29f47e18856 0x1f962d5853e8fc7 0x13823f3c6f10c55 0x1aa421547e98922))))) (q (q (q (q (w 0x1d0a3f5c6510bc2 0x1f543bb87790b5e 0x1b1436e86868eef 0x1fb638286768fab) (w 0x1fbe2ef86ef0a71 0x1f7434047f18d4a 0x179434083708fe7 0x1fde3f983708feb)) (q (w 0x1aa23fcc29f0911 0x1ff632887fb8d56 0xe0a3ffc7d30c51 0x77c3994801853e) (w 0x15342c748038e4e 0x201e3858574900b 0x6e2404c6f10cf1 0x202e33e85e10c5e))) (q (q (w 0xdc4406c4e70b1d 0x20460ec8726901f 0x14e2409c27b06bd 0x205e2ee88158dda) (w 0xcc41ab88198cee 0x20762ad857c9037 0xe1240fc7eb04bd 0xe1629784190542)) (q (w 0x164a410c2a106fd 0x20962a68823846a 0x1f62413c7110c91 0x1fbc32647d98b5a) (w 0x972414c25d0fdf 0x20ae38785e50c92 0x1e44324482d8b22 0x20c628181c0905f)))) (q (q (q (w 0x18a2419c1910269 0x66c0dc8817902e 0x5a40b281d0906b 0x5a613d836082cb) (w 0x6e241bc2f30b05 0x125c2c148398336 0x1c4436b483b8766 0x175e2eb85fa907b)) (q (w 0xb1c310869d0ce1 0x69c0e045fb8262 0xc0c183880e907f 0xc1e150800a8607) (w 0x188a407c0f70379 0x1bb2311c1310bb6 0xdc2420c6290e0a 0x147c2bf4843848a))) (q (q (w 0x157c09a4845844e 0x212625a8594908f 0x212e1f1851d06c5 0x21361e783e10599) (w 0x213e15d82e10579 0x18ba428c7050c51 0xd5a429c67d0d56 0x19ea405c19b1016)) (q (w 0xd5c42ac6b90dba 0xa841c1485788b6 0xf84049836090b3 0x124c397485b84f6) (w 0x217e24c872e90bb 0x1652413c8270e1d 0x12343e0482b9056 0x1f062a68499096a)))))) (q (q (q (q (q (w 0x9fc0e2850f06cd 0x19f2430c52501fa 0xef439a48638d56 0x219e0ee854090cb) (w 0x1934434c6f10ddd 0x1bb2435c5370c9b 0x1c4435f486d8fda 0x1c462a985928d7f)) (q (w 0xd5a437c3d10599 0x1884098487189de 0x21ce29385428c43 0x1644387c83d0e1d) (w 0x21d608b812a907b 0xec243bc3dd1089 0x14d205ac345016a 0x12cc2ca487990da))) (q (q (w 0x21f6122837290f7 0x1c1a43fc82f04b5 0x21343d647e78fce 0x220637887068f5b) (w 0xf8413d809706c1 0xcf419f82cd0016 0x1eec2b947ad8f5a 0x7443c887009107)) (q (w 0x22162a682350aea 0x742443c23503a1 0x1cba43fc23510fe 0x125c24c888988c6) (w 0x1f4e3e987029117 0x119a446c2eb0961 0xe643d6488f84fe 0x1eb628b80370536)))) (q (q (q (w 0x178438a86891085 0x74431b863b0bbe 0x1a12421c23507de 0xdc438a88918de2) (w 0x13a427788231127 0x167a421c3ef1086 0x1bc431b48958ab6 0x164c0e886378e2a)) (q (w 0x226637485ce912f 0x217a44dc0050c3a 0x54c258489d88c2 0x4d244fc46108ce) (w 0x19b210ac215044a 0xb1c00288999132 0x228e24b85729143 0x15d23cbc797084d))) (q (q (w 0x1f7431948a58f2a 0x229e0cd81b48fbb 0xb1a454c6e90cd9 0xdd41f4877f1132) (w 0x9440e8489986e2 0x22b627284589157 0xdc2457c4990af1 0xf441d848b187de)) (q (w 0x12a423043d18166 0x22d625484629167 0x22de0d4855f0a21 0x74245cc4ed03a1) (w 0x8a409a48bb8336 0xf9443748bd842e 0x3340f7824c90df 0x176c2ec41ef81a6))))) (q (q (q (q (w 0x119c0a6888c849b 0x77407e8463025a 0xd4c27584568bb3 0x176e2ee86770d6a) (w 0x109a35ac0910015 0x1c02446c7190ff6 0x22bc1b888bf8f1e 0xdc41f688989183)) (q (w 0x19e41a9827304ea 0x1c1c2f285df0d02 0x1c9c10088af0e02 0x1c9428a872f077a) (w 0xcc428987350a32 0xdc445f85709133 0x16cc39b83ef0a9a 0x1cbc1de84991132))) (q (q (w 0xcc428985150e6a 0x15c4269858e9133 0x1a843808715084e 0x1a0434285e50bbe) (w 0xfbc2a683bd06e2 0x16cc2dc87370e6a 0x125c44e46858662 0x22be3558688913b)) (q (w 0x7441b888bf8c76 0x15c42bc84e904a6 0xd4c2148271113a 0xa3433a86a10e02) (w 0x1fd63fa83bd0662 0x1a1439388990662 0x227c39748c3851a 0x19b416382cf04e6)))) (q (q (q (w 0xdd43bf85cf0ba2 0xd4c1aa82710022 0x17942ef86810cf2 0x11fc14687010e0e) (w 0x1ca439a83bd0662 0x1cac1f483ed0f5a 0x1ad40de477f853e 0x4d40ee80f70202)) (q (w 0x16a439281730492 0x15e42a581f70402 0x46c2a241018ae2 0x404445889d055a) (w 0x170c1de88c30efe 0xdc084841d0e6a 0x14a4240889908fe 0xa7c39586850e4e))) (q (q (w 0xde14687ad0e52 0x2c080c091107d 0x20fe146884282e7 0xdc445c5ab0e6e) (w 0x1cac08486850e4e 0xa343d68729053e 0x226614f872a806f 0x22ea461c54d0ae1)) (q (w 0x42444548c5846a 0xa7c39586850e4e 0x222e14687ad0e52 0x42444587f50e69) (w 0xcc401b83e708fe 0xa7c39586850e4e 0x1fd614687ad0e52 0x1c9439782011181))))))) (q (q (q (q (q (q (w 0x144c28c85150e6a 0xcc434287270fea 0x1ca4146829f0e56 0xde01b83e70f5a) (w 0x1cdc14f883f0e55 0x1cd42dc85ab0e4e 0x1ca40848037077a 0x157428840378f5a)) (q (w 0x1fd625681348d0b 0x15fc2ae855f059a 0x45443788bd0b02 0x153444e8570907f) (w 0xab441f8735077a 0x11fc294853f0536 0x1a042f28701006e 0xcc414683ef06e2))) (q (q (w 0x13c241fc7ad0e52 0xd541a981b1089a 0xef42a685750ae2 0x144c28a87350e5e) (w 0x17943808675107e 0x1a0c2ee86e30d02 0xcc414683ef06e2 0x1c9a41fc7ad0e52)) (q (w 0x14642a081db1086 0x14a4146883f0e4a 0x15d241fc0370212 0x1e5421648438a9a) (w 0x1cdc41f88988f2b 0x13d420c859e907f 0x80438085749117 0x18cc40187250bca)))) (q (q (q (w 0x169c11681d103ba 0x222c29f854106f2 0x139c27783310e56 0x18ce1de81090a66) (w 0x1794340877f06e1 0x1cbc24c85790e02 0xa7c39582ad08ce 0x46c40187250402)) (q (w 0x11fc146853303ba 0x20fc31983bd0ace 0x14fc24087ad0e52 0x11fe01b85290a82) (w 0x1a242f0863b1175 0x1caa2f2c22d06e2 0x42414685e51116 0x1c943d687290c66))) (q (q (w 0x167c2d083e70a32 0x20fc294847f09ea 0x1c9223fc481006e 0xcc42f2863383ba) (w 0x16841bc83e70e56 0x156c29f85410b3e 0x1796084828d0a26 0x20fc2f2847f0e69)) (q (w 0x14a43d68729006e 0x1fdc21440378902 0x1796198837088ff 0x6dc340c7ff04b5) (w 0x1dfe3f984288d13 0x1eb628b838d0a7d 0x145c3fbc3990a7d 0x222e2b18134907f))))) (q (q (q (q (w 0x15ca44cc8bf03a9 0x13542b9489d8942 0x9b410e82429183 0x10aa463c0e104de) (w 0x146443348c98642 0x232e404870690cf 0x125c138857106b6 0xd52466c46308ce)) (q (w 0x1c1c33e857509ce 0x18ac31785df0bc2 0x17442e780048bc3 0x177c33c83548b9f) (w 0x15d40db870709de 0x145423045d18bc2 0xd543e888b08bbf 0x2c4067462b8662))) (q (q (w 0x19f616c85708cf3 0x4d231ec5e30c79 0x8b42c848cf822a 0x23460c084d504ca) (w 0x4c2469c5e30c61 0x17840db489b9136 0x187409845e189d2 0x15c446583548c3b)) (q (w 0xd54273857091ab 0x236633a870111af 0x13be27484ef11a9 0xb1a46dc4e508ad) (w 0x84c09a466d8cda 0x1f4c2bc42138446 0xd4c27385748fa7 0x19de2ee86770e06)))) (q (q (q (w 0x1a9c36dc6dd0db5 0x237621684e30d4f 0x104c46fc0b30761 0x178c36f48e18ac2) (w 0x6aa2f1c65309c6 0x2c40fa40818102 0x7d625584628357 0xd4a471c4e90b25)) (q (w 0x172400248e58776 0x2bc06745c98b96 0x239e3c786268b97 0xdd2474c1f704c9) (w 0x104c2d448eb9132 0x23be138835291db 0x1dfe1f7877f1161 0x22c2478c55b0b41))) (q (q (w 0x66c0ea48f38662 0x23de1cc854491eb 0x2fa144c28908cd 0x13a42ba48f9815e) (w 0x18a438188fb836e 0x192c12d45dd8bba 0x17f637c85fc8c53 0x23ea381c2490b51)) (q (w 0x10b2317c70b0c5e 0x1a040da47fd8ffa 0x23ee24c85708d03 0x7ce0f981f10a21) (w 0x23f625082050ae5 0x1f5e16387d70d2d 0x1c0a0f5c1eb0455 0x5d4032422b8ac6)))))) (q (q (q (q (q (w 0x1aac328825e82eb 0x23ea2b1c42d0d52 0x1f1c29f46518e16 0x10342cf46a989ea) (w 0x120429480370d52 0x1aa639b80370e5a 0x1cb2381c4070865 0xdc35487370b62)) (q (w 0x6e427684588d53 0x195437886310d6e 0x23da318c70d0e0e 0x20f426e47c78a2e) (w 0x11dc2728596907b 0x23de27584768b2f 0x15f42848149037d 0x17403748ff829a))) (q (q (w 0x240e25a858e9203 0x1c52482c70f09c1 0x110c24449078de2 0x13c06249098a52) (w 0x243644086b69217 0xdf2487c40306f9 0xd52488c34107fa 0x4d23e8c7850fa2)) (q (w 0x168a489c20f043a 0xe6c2a24915881a 0x246618884d0922f 0x11da48dc4eb08f5) (w 0xc9c21d491d89ca 0x15da490c3d9123f 0x9cc25183591196 0x1ade37886b68aef)))) (q (q (q (w 0x1b0a42ac85508ad 0x1b7436248cb920e 0xff41e584348d8b 0x248e24c8572920f) (w 0x151235cc6dd0d71 0x249e29489258a2a 0x15d4377c8810ddd 0x24a62a685351103)) (q (w 0x1baa48dc91b06e9 0x1f2c29a492b8f1e 0x14d449583728f97 0xf742bf492d8662) (w 0x24c63e58782925f 0xd52499c0b1017d 0x1222436c53510da 0x14340df49358056))) (q (q (w 0x14b4244493789ee 0x13dc28681c29273 0x93612680049277 0x122249ec40506fd) (w 0x1bbc29a493f8a62 0x250e195806e9283 0xaf24a2c43f08f1 0x1bb429a49478546)) (q (w 0x252e25a84dc9293 0xc62329c6550ca5 0x232c2ca431980be 0x1b0e37886c2929b) (w 0x4d24a7c3d506c5 0x120a108c21f0422 0xcc43e849518886 0x220e44187828fa3))))) (q (q (q (q (w 0x19624a9c39b0a8d 0x22a613c82c71152 0x168a4aac499093e 0x255e44581350492) (w 0x16962d284fd0b4d 0x5d200cc0190f19 0xe3c3de402f805e 0x169e29587ac82eb)) (q (w 0xe12040c1f10101 0x10443a41f1814e 0x1e3628d88b4870b 0x7d23d6c521111d) (w 0x148414441f58a36 0x1ef629489168513 0x15da112c22511fd 0xfd418145778782))) (q (q (w 0x176628c85d88607 0x122eac5d50009 0x174c00245cd8b9a 0x174e2f58078800b) (w 0x1e22f5c5ed00f1 0x186409840798bde 0x17be30d81308bdb 0x5b2098c61f0261)) (q (w 0x19a4163416d8c4a 0x186e33582c68c33 0xb1a30fc66f058d 0x19cc16346258ce2) (w 0xea634683a8858f 0x1102334c6ad0881 0x1abc220466b8d62 0x19be37184f08883)))) (q (q (q (w 0x13c2338c6e509e1 0x1bfc2ac44f18dce 0x156637e85588ce7 0xea22e9c7050ba5) (w 0x1c1433743a98e0a 0x5b636e816c8cdf 0x17aa338c6f10ce1 0x19542f445eb8d56)) (q (w 0x1e632a80788bd3 0x18622f6c6f90bd9 0x1bec2e646198df2 0x17be37d85ee8b9b) (w 0x17ca30dc6fb0c35 0x1ba430645f38dd2 0x184e37486128c1b 0x198a32ac6e90cb1))) (q (q (w 0x1ba436546598dd2 0x19a637486688cc7 0x1232dc6d10cb5 0x1b4409840058da2) (w 0x187e368861e8263 0x18222fac69d0be9 0x1a7432e46098d3a 0x199634e86648cbb)) (q (w 0x1a6a346c69d0d25 0x1a742ea46938d3a 0x189634e86248bab 0x185a300c6470c01) (w 0x191c2fb46178c8e 0x89628f82248bef 0x2a323c86b04bd 0xd8c1b0833f0502)))))))) (q (q (q (q (q (q (q (w 0x226a34dc51d07aa 0x74a34ec19f033a 0x1ab638d86ab8c7a 0x1abe25781550afd) (w 0xd8c1b082eb0a0e 0x1ac61ea87af0a3a 0xe140948149020d 0x21040db4107822e)) (q (w 0x70a0a4c19b0a6e 0x96a365c0fd034e 0x15ea326c5370c9a 0x1e8c3c246af8d5e) (w 0x1b7635c84588da3 0x15c2371c65704ed 0x1e2c3c9845909ca 0xcd419988a08dcb))) (q (q (w 0xbbc0a984ae8dcf 0x140c2be857f037e 0x21c40db46e989fa 0x211a378c8510fda) (w 0x1be62c0857f029a 0x168a2e8c5e10ba1 0x63c09a45e18ab6 0xfac388418f832a)) (q (w 0xc7418f82c6832b 0x1bf624d84da8df7 0x1bfe216883b09c5 0xf42382c1a50355) (w 0xf462ae84110682 0x2161a180a50109 0x1c4604880af034e 0xd4a3d7c1a303a5)))) (q (q (q (w 0x14bc2f0483b876a 0x21ae17784ae9083 0x82c321c1310c85 0x106412388408417) (w 0xa7415b48758b5e 0x22d6177857e911f 0x204a47fc2990b09 0x12d423b495987be)) (q (w 0x7424aec43f12b7 0x114038495f89d2 0x16bc2f049618096 0x164027806892c7) (w 0x259e18f842c92cb 0x136a4b4c30509b5 0x29c410496b896a 0x25b62a689229043))) (q (q (w 0x18fe2f6863f040d 0xef4372496f83ca 0x4c432246e58932 0x15c211ec1e3047a) (w 0x2162322c57912de 0x15442ba4859814e 0x25c629785a892df 0x25ce05280a70015)) (q (w 0x25d60af81610b21 0x25d24bbc5af1039 0x257e0af815d12be 0x25e619d838b0701) (w 0x75a4bdc1770429 0x15e24bec15f02ba 0x9cc2ed497f8276 0x7ec4b749818946))))) (q (q (q (q (w 0x261620c87469307 0x1bca4c3c02308f5 0x9cc37349898d72 0x11da4c5c35506b6) (w 0x261a4c6c2ff060a 0xb4413b49878042 0x263e20c877a84ef 0x115a49fc29f127d)) (q (w 0x14242bf4991887e 0xb7422b4993838a 0x264e28f8992932b 0x261a4cbc29f0905) (w 0x113c3704999887e 0x236c2b945698ad2 0x266e00e800a91b7 0xdfa4bfc13d12fd))) (q (q (w 0x16424cec28d07ce 0xb543c4499f8aaa 0x14142d4478985a2 0x268e19983529343) (w 0x115a4d2c55f0b05 0x141424249a7921a 0x167c28284829353 0x26b631e86c69357)) (q (w 0x26be1f883eb0c49 0xfae1f883eb0cd9 0x1d4241dc3331075 0xe341b149b18832) (w 0x1c6c2ca49b38676 0x26de2d5881c936b 0x26e61c3850b0911 0x176e1de84990bb5)))) (q (q (q (w 0x74a4ddc2990599 0x15c24dec6490f22 0x1f4c12f49bf8a9e 0xdf23e9c2030942) (w 0xaf24e0c299082e 0xa2c15d49c3864a 0x213c19649c5909e 0x5c15a432d857a)) (q (w 0xa2c15a49c7857a 0x272e0bd84ce9393 0x26da420c841112a 0x1fb447248b5916a) (w 0x27361a1800a91cb 0x1f7e21487df0b1d 0x10a24e7c30d09a1 0x263421547f18fe2))) (q (q (w 0x1aec4318352931b 0x8cc08681d08d77 0x274e08781d493a3 0xa5623b810f0529) (w 0x275617e82f908ed 0x103c1be498d931a 0x21a6434853493af 0x1aa424246a58d4a)) (q (w 0x149c2c384830d53 0x276e100857293b3 0x102c4eec3230871 0x3340bc806493bf) (w 0x19bc3894065819e 0x21ce2d8887282f3 0x20f624c854d1079 0x14424f0c33110d9)))))) (q (q (q (q (q (w 0xf541b049e3868e 0x279e36d84e093cb 0x24d24a4c78b1291 0x1e3c1b940298052) (w 0x269c2bc46a18d42 0x10a249ac2010932 0x16bc47846a18d42 0x27a619084e2934f)) (q (w 0x23760c4832111b9 0x15e2352c6a50859 0x24ec233490d921a 0x27b618d82b893d7) (w 0x195e2e4865704f1 0x15023cac7950af1 0xdc24249ef8a52 0x110c23140378906))) (q (q (w 0x177e22185de93e3 0x1f3a4f9c315099d 0xda4fac22107c6 0x163a4fbc5290886) (w 0x1f5423b49f98976 0xa7c15a47d586ee 0x1c3c26d49fb8726 0x1512387c4b51206)) (q (w 0x5c448949fd8726 0x38412382690b4a 0x149c2f049ff918e 0x280e2d985a29403) (w 0xd7a377c6ef0ae1 0x281e1ca8a0584fe 0xd5a465c8cb0b21 0x123422c4a0990aa)))) (q (q (q (w 0x25fc12f4a0b887e 0x1f342c84a0d8406 0xe941aa4a0f8a9a 0x24ac29c43a58742) (w 0x206640c83529257 0x14e4508c7910dd5 0x28560cd8a1383a6 0x285e28a84430a21)) (q (w 0xd8a50cc19b036d 0x145c50dc35f0036 0xfbc11a87a2943b 0x9644608590943f) (w 0x214e42981b69183 0x28862d2817d01a5 0x288e04b828106c1 0x262629b898908ad))) (q (q (w 0xcac1c780e50865 0x289e1958432944b 0x120a495c92b06e9 0x28a629684c50536) (w 0x265a515c0fd0379 0x9fc1b24a2d8a62 0x1b2e29186ca945f 0x1602518c5310705)) (q (w 0x14c44004a338442 0x3f40ec81bc9003 0x28de22f8366946b 0x1e0251cc29f0575) (w 0x271c4e447818a3a 0x156c10f857c9393 0x3d251dc4ab0a36 0x156c43b4a3d8c1a))))) (q (q (q (q (w 0x1aae355868a90ef 0x119251fc4430f59 0x14744a74a4184fe 0x290e46986bc929f) (w 0x2916295838d0701 0x24ba3f2c5270fc9 0x16ac500492f8b6e 0x291e294853e9403)) (q (w 0x29261b182e906c9 0x96a525c2a50b09 0xe024dec201137a 0x216201ac37d006a) (w 0x29361c6833b0a56 0x27f2527c2eb095d 0xe3401a4a5183ba 0x2942529c52b0676))) (q (q (w 0x10415d4a518a32 0x295e053838694ab 0x10d252cc5150a7d 0x14144ec4a5b81c6) (w 0x167c4e585a294bb 0x297e1f788249397 0x2562517c521145d 0xcec1c589598a3a)) (q (w 0x284e2748a1294c3 0xa8c22181171271 0x298e0cd866e9273 0x2996203838f1041) (w 0x283a533c3270865 0x86451a4a69896a 0x3ac10c80be94d7 0x15343e6882294db)))) (q (q (q (w 0x29be19f83628f9b 0x12c23f7c7ef04bd 0xcfc5174a7182ae 0x29d6221846694e7) (w 0xd5a53bc40b0865 0x8d412c485390a6 0x27d628e89f494f3 0x227253dc0510181)) (q (w 0x8d40e9489d8406 0x12c253fc19b14fb 0xf2c1d84a8182aa 0x14ac1c985429507) (w 0x26d631e89b48a87 0x1c23f0c7e10b29 0x76c2a04a8580a2 0x4240924a878a32))) (q (q (w 0x2a2e07684649513 0xd4a546c1170251 0x75243cc3bd10f2 0x125c2714a8f813a) (w 0x14741af4a918b06 0x16b43da4a9387aa 0xbac14547b587aa 0x1c1254ac2b5138e)) (q (w 0xa9c4e647058492 0x2736298837f0702 0x21fc4428421112d 0x134254bc2350a9a) (w 0x6940df4a9982e2 0x62c4194a9b81fa 0x24ae198892a9067 0xb1a54ec52d0905))))))) (q (q (q (q (q (q (w 0x17ea54fc2dd0742 0x1f8a550c2390476 0x12644c447e3872e 0xc6619283189313) (w 0x1f7e1de854d0fbd 0x269609a88bd1349 0x2a8e044808b0499 0xb3233bc3bd0ced)) (q (w 0x2a9e1918aa5864e 0x4d2554c7a903a5 0x15fc2bd815503d2 0x3c1268a9e83d3) (w 0x6d42ba81b70ae6 0x1a7634e81b6953f 0x275e297834113ad 0x20ca555c3511431))) (q (q (w 0x1414070826b0356 0x28f430e4aad8a1a 0x2abe0a18578947b 0x133e0be8317099d) (w 0x21441028aaf0369 0x941ba4aaf8f26 0x1bac31e878f03aa 0xa5a558c0a10dee)) (q (w 0xfbc43e4ab385f2 0x1c542c94ab5846a 0xe6c4394ab78ce2 0x2ae62a786e090e7) (w 0x15f2406c80d06e5 0xdca55dc3d9095e 0xe2c51748999132 0x7dc2c14a2f8676)))) (q (q (q (w 0x138c32383b3092e 0x62419080d9085a 0x265e2218996957b 0x27f23cdc1710f35) (w 0x253423c4abf8a56 0x16a42838386929b 0x2b0e1f389029583 0x2b162a683ef1205)) (q (w 0x2b1e2a683ef0b1d 0x1eda564c5b3150d 0x83454d47b7877a 0xd9a565c1d90a46) (w 0x1222566c52104fe 0x1182567c1170546 0xe6c29f4ad185ca 0x23be1d988ee95a7))) (q (q (w 0xbcc56ac157095d 0x1604062851b15af 0xeec4b34ad98afe 0x2b6e18d82b492cf) (w 0x14740fb83e30afd 0x2b7e206843495bb 0x240240bc8170369 0xc2c21d4901831a)) (q (w 0x2b8e2a9866e95c3 0x151a572c2710bbd 0x2ba60ef8ae78726 0x2bae10083bd0ba1) (w 0x1442576c51513f9 0x7cc04080b30aca 0x14461798a7083e7 0x26ca2b2c513136d))))) (q (q (q (q (w 0xcec52249b38a2e 0x28ee2d78a3a936f 0x2512522c5271591 0x123c4cc4a71891e) (w 0xde29480369593 0x281a4fec52913f9 0x149c5014a078a42 0x285e2948a169407)) (q (w 0x1a6a54dc5231535 0x12344ae469b872a 0x22d62ad88b492bb 0x1ba2083c007020d) (w 0x14bc42046e989e6 0x262624989889083 0x122a3e9c1870fa5 0x22d2243c48709fe))) (q (q (w 0x104083448b8b56 0x22d61e08980820f 0x27123c4c3c10f11 0x3024c0c2bb0036) (w 0xb1a060c2e905da 0x28da176c3b50776 0x15fc2c089930a0e 0x271604c822707c6)) (q (w 0x141c0a98a4f06cd 0x89c42289930b02 0x264e28e83e30132 0x28de2c08ad70189) (w 0x13cc26284090b3d 0x3c40dc459f89ea 0x2bc62d6889495df 0x290e0dc8a4308b5)))) (q (q (q (w 0x57c45cc8b908f1 0x1a5c1fc4af382c2 0x126c22b461b8c36 0x14bc1a0838688af) (w 0xb1c1dc83528d2f 0x2bde126865715eb 0x2be604f81a303a9 0x1fb41e0867d06a5)) (q (w 0x59c261467d8f26 0x17242f8808c95f7 0x2bfe263848695fb 0x248a580c4c70b51) (w 0x24345054b03915a 0x66c1008a96921b 0x2b865708434952f 0x1e12582c5ab1129))) (q (q (w 0x1fce1de84270fe6 0x2c1e04f80a115f9 0x2c260ae816709c1 0x24524fcc4e713f1) (w 0x220429c4915848e 0x2c2e10185749103 0x74c0e880210145 0x9c015837e961b)) (q (w 0x101c05289cc961f 0x24142ca40098012 0xb6424e85fa920b 0x2442588c45b08b2) (w 0x163a488c531053e 0x1642589c55307e6 0x199c14b4b159426 0xfcc1fa85fa962f)))))) (q (q (q (q (q (w 0x1c3432982589633 0x13dc28583669637 0x10ac1698428963b 0x1ccc1c6872a963f) (w 0x175430a81109643 0x2c9630f86909647 0x2c9e3aa8a3f0ead 0x2c862998b210e51)) (q (w 0x2532594caa3058d 0x253621f84b5091a 0x2c12595c5d50c1d 0xfd42ca4b2d8a4e) (w 0x2cc61f78594965f 0x1dd629385290ee9 0x8c33781b115f9 0x1e14008844d00ea))) (q (q (w 0xd4c2ba857106e2 0x1fb43c9889106aa 0x153456387130e2a 0x22820d8c3ef0662) (w 0x9cc03a802305f2 0xdc43c284270022 0x22443fd835506a6 0x1c4c38a87190fda)) (q (w 0x2112599c3ef0662 0x2044133484590de 0x12bc5658134966b 0x21142658b35029a) (w 0xbbc2ad85af049e 0x1f6c10d851f12ee 0x2cd620d82cc908b 0x16bc42285a50756)))) (q (q (q (w 0x147c4bb87db05de 0x312422c2470436 0x2a063c0c3018e 0x5540624977808e) (w 0x233c2434b3782ae 0x6dc00787989673 0x59c45d4799836a 0xee455085fb141e)) (q (w 0x283e10281fd0782 0x163c59dc2fb09b5 0x1b6c37587b90976 0xa9c2444b3d8de6) (w 0x2bf259fc531022e 0xfa43364b4180ea 0x196414b4b4387da 0x59c0884b458cda))) (q (q (w 0x2d262a6879c968f 0x2bb25a5c4b51079 0x12842fd4aed8a56 0x16cc29385a0969b) (w 0x27b614689ec969f 0xdca58bc24d162d 0x14b44d34b51813e 0x2d4e0088b06934f)) (q (w 0x1f40054b5586a6 0x238c0e8407d8036 0x1bdc375863d0f72 0x2d6600780f296af) (w 0x2d6e09f814708b1 0x2d760fc81ff0c45 0x2d2a3ffc7ff04b1 0x28448d4b4b891a))))) (q (q (q (q (w 0x183430e491b8526 0xee42b84b5f81e6 0x9de13b8b618a9e 0x2d8e2798503037d) (w 0x17ea5b2c6230da9 0x2d0c2134b678972 0x2dae2a6857296d3 0x6dc0e980750f31)) (q (w 0x2274491810f0336 0x18f42a68201118a 0x1c4c3c9871b11a6 0x1f1a44ec2351692) (w 0xcc41a94b6d8a4e 0x1374128879c96df 0x1e4c36b87171246 0x126436086bf0d8a))) (q (q (w 0x17ea5b8c54d096a 0x1ab25b9c49d0936 0x240a356c7a30f52 0x2c6c49147a39126) (w 0x101c1c484328f53 0x224e56485d48713 0x268a1c4c3d70711 0xfd43364ac98772)) (q (w 0xe3c3814b1b87e6 0x153c1d085708e07 0x15440fe857296eb 0x2de622a81b496ef) (w 0x240a5bdc13b0bf5 0x9c440d4b7d8a9a 0x187c34883c296ff 0x2b25c1c2d71703)))) (q (q (q (w 0x17bc30841e783ce 0x15c416984da970b 0x1b6c3768793093e 0x126426d4b878de6) (w 0x2e165c281109713 0x2e2e37d849f09b5 0x8c611b82310c41 0x12d43cec91d0f39)) (q (w 0x2e36198867c923b 0x28ce2dd83dd1465 0x240c5c7c4e508f1 0x2842e74b91896a) (w 0x2e56117861c9727 0x17e248dc10f1235 0x173a002cb0d000a 0xbec27045f98116))) (q (q (w 0x8c5a04b97860a 0x2e6e050824c9733 0xd4a5cec5ad0bc1 0x127c2714b9f8cae) (w 0xd4a3c4c7891743 0x2bd24cac273132a 0x201257ac65f04f2 0x2e8e1fa83710602)) (q (w 0xdc25d2c2c50785 0x9cc1a94ba79566 0xf7451b4ba9858e 0x163a5d5c0eb0b76) (w 0x15ca5d6c5830a96 0x8d42c84baf8aa2 0x2ece16b86569763 0x2eaa104c6430411))))))))) (q (q (q (q (q (q (q (q (w 0x2e3416346438442 0x2eae1f983f50a9a 0x12a42ae83230599 0x88428d857f086e) (w 0x3ac2dd83dd1466 0x7fc07781ba976b 0x1cd42d68876976f 0x21de392872d0e6e)) (q (w 0x2c4c14b846f0dc1 0x2ee63dc82c50746 0x1b825ddc87b090d 0x7ec5d741cd839a) (w 0x86c2dd826e975f 0x2efe0f286e0977b 0x1c9439a88450e6d 0xbe418084da908b))) (q (q (w 0xc042a982c69783 0x18725e1c5950b26 0x2f1649882050476 0x164a5e3c0590071) (w 0x9e25e4c55503c6 0xb5c1e186910cb6 0xf041dc866c8787 0x1a461608ba48cb7)) (q (w 0x155e30e85570dc1 0xd5a5d2c47509b5 0x19ca5d9c3551766 0x1f3a0f2c3a303ca) (w 0xe8e39a82110a36 0x19ce2da852d1229 0xd4c1b880111731 0x1bb437587ed0f1e)))) (q (q (q (w 0x24561988535125a 0x138a5cccbb50e5d 0x2f2e37d82c705b2 0x1cb20d7c1af0dc1) (w 0x27c2f54b999732 0x2f3628284608bd7 0x2f3e29684c715e1 0x1b823d7c09f0f5d)) (q (w 0x4457e4bd18342 0x2efe0d08bbe97a7 0x22a25e8c55117a1 0x39c3964bd58022) (w 0x2f661de89e097af 0x186a5edc2330c41 0x2cdc2574bdd9542 0x2f7e062858305e6))) (q (q (w 0x2f86113855b0a3e 0x3ca5f1c049056d 0x12643728579027e 0x1bb4336860d0f26) (w 0x21e429a827504e6 0xfb41f481ad0e6a 0x8344194be58662 0x91c2da826d04d2)) (q (w 0x1cdc3968bd717cf 0x2f965f288110e4e 0x66c1398ab11651 0x1c9443c8bd90a76) (w 0xfb4594c3310e6a 0xb325f4cbe507d2 0xbec1fc4beb8796 0x1a7c24c84db16ea))))) (q (q (q (q (w 0x1e4c36d83551546 0x1bcc55884b30fda 0x14ec0cd85a50dda 0x1cb439282470b6a) (w 0x2f941f383310e6a 0x2f96393873717d2 0x2a8c5f4c19b1561 0x186c17d896897db)) (q (w 0x22a24b4c49916ea 0x14d437a87fb12ce 0x25fc0b0864497df 0x22a44aa878909b6) (w 0x6b45f784230022 0x21e400883e907da 0x1bb43c987ed0662 0x58629a86f30db6))) (q (q (w 0x191607e852313d5 0x21c0b08a6b0ed9 0x5865f2833110da 0x3845f38a6b0ebd) (w 0x1dba3b6c08703b2 0x2f943b6808714d6 0x18820b0c9e102c2 0x181c0fe80db030a)) (q (w 0x173c2ea87991796 0x66c5f48aaf1546 0x1bcc46986db17de 0x22429a86f70dda) (w 0x1cd439288790116 0x1db61f683e90662 0x64423384f312ad 0x9ac556818b023e)))) (q (q (q (w 0x27fc557879903ee 0x1c940cd8be9048e 0x234c39680eb0b6a 0x1fb41a982710dee) (w 0x1cdc39785350dda 0x1c9404483310e6a 0x2f940b0876d07ce 0x9bc0c8824082c3)) (q (w 0x5844f0426f84d2 0x1db6557879882c3 0x2f2a3c4c18501b5 0x6d455187990272) (w 0x234c198819b17d2 0x14d437986db0dee 0x584393486d8112 0x181c3c4861c82c3))) (q (q (w 0x21e62b388448f13 0x1bb455187ed1751 0xcc443c853b17d2 0x5841f683e913c2) (w 0x21c321872c90f3 0x58443c89e1088e 0x90c419826490f3 0x190e043864292ff)) (q (w 0xc7c39881810fd1 0x1b6c29684b304d6 0x169411080e11686 0x91c2e786f312c6) (w 0x22c044853b17d2 0x16bc2b38331108a 0x2e640b089e107ce 0x1cdc43c816107ce)))))) (q (q (q (q (q (w 0x904419826c82c3 0x2b2c2af8aba84db 0x62c11288330df2 0x89628f821b177a) (w 0xaea3f4c2731685 0x58439348798092 0x11c62388bbe82c3 0x2b624b1c24b0269)) (q (w 0x13cc4184a6b8ab6 0x2ab61988bec9063 0x2844be4abb8e4a 0x8cc3d788290b9e) (w 0x2b66506862092fb 0xfb41688abb058d 0x66c3b64abb87d2 0x1c941008be90112))) (q (q (w 0xfa41f687351652 0xcc437b88d313c2 0x2b62594c5350dda 0xdd24bec97d1306) (w 0x12942bc4ad996a6 0x18845ea866f0ab2 0x8bc129811108e6 0x68c3d78af90466)) (q (w 0x17cc309808d0006 0xfa41f68b430c4a 0x7a0d1c0110f26 0x68c1ba44a58096) (w 0x8042bc4559960e 0x15e41298a128be7 0x15644be4a13971a 0xfb45a186250e6a)))) (q (q (q (w 0xd4c008879307d2 0x284a2acc3310fda 0x1fb41a982d90f26 0x13a40da4a138662) (w 0x2e66100857496a7 0x10b439a8b071425 0x194c0d6855905a2 0x1bac3c786f70c7a)) (q (w 0xd4c00886f50ff6 0xcc429a86ed0fda 0x584594816113c2 0x2f2c12b886c8ab3) (w 0x14d455686f30db6 0x1cd45cc872490db 0xbfc58383749653 0x17b411981d69733))) (q (q (w 0x23457e85f1004a 0x11cc311866a811b 0x2be43378233089a 0xdd404680770f5e) (w 0xe9c5ba8b0b160e 0x1a4c4be40778c36 0x2c1c1fc8a130d32 0xb0c16080110f26)) (q (w 0x23619887ed06a6 0x2abc0da84550f31 0x2fa40cd85f30402 0x1e4c37b88d30112) (w 0x1bb43f6835306aa 0xcc45cc42c38662 0x18f42ac82c300ee 0x44375878f0dee))))) (q (q (q (q (w 0xcc43f6835506a6 0x14d437687931306 0x17cc046407782c2 0x194c2ac807705b2) (w 0xd543c986f70c7a 0x14d437687ed06a6 0x96203bc33102c2 0x2360da87990272)) (q (w 0x1882161c4730221 0x1cd21d3c1f903fe 0x8045bc407780ee 0x2ca439284e90be6) (w 0x15665a98574889b 0x1a9234ccabd0e39 0x6b414681a315b6 0x10741ce8ad904e2))) (q (q (w 0x21dc0d6853306d6 0x1dc0d685670692 0x1bac3c786f70c7a 0x1fb41a9827306aa) (w 0xcc40b0853b0dda 0x74c12a84e292fb 0x7140d1819905b2 0x108c583822706ea)) (q (w 0x1dc28f81ad17de 0x18f44be872f01fa 0x1b6c375878f0dee 0xd5400880870de6) (w 0x14ec37687ed06a6 0x5841f483ed0662 0x25f625482cc8347 0x1dc2b381a310ed)))) (q (q (q (w 0x92c51041a3835a 0x2886255857c9427 0x27aa56cc24b0b49 0x9cc43649eb81fa) (w 0x10b43928aad058e 0x1fec1f683e91576 0x1fb41aa83530dea 0x21b6198853b0dda)) (q (w 0x1abc17280e3086d 0xf742d6855b0af6 0x38c45e8a369577 0x17840bd83dd0b5a) (w 0x111c55d84f315e2 0x1cb42d6808707ce 0x12cc56c88bc9577 0x38c21b831b09b6))) (q (q (w 0x15ec24b83dd0b5a 0x2aec397851b0fb2 0x156c37986db07ce 0x21b439683dd0b5a) (w 0x1bb43f683550e6e 0xcc40b081a30a76 0x144257407780ee 0x5860628583009e)) (q (w 0x68e192829b0571 0x21b6296824b1601 0x2cc09a80550599 0x21bc06280bf0162) (w 0x156c43684c5117a 0x193423881d080ab 0x136c0d0822f0986 0x60c0c384970c46))))))) (q (q (q (q (q (q (w 0x1c9c11386ff0b06 0x1cd42ad851f0fb6 0x107c1de83b30662 0x1bdc31e86eb0842) (w 0x1bcc36d86f50ff6 0x189436982ed0a6a 0x1dc1dd83a107da 0x142c47082cc88e3)) (q (w 0x3f4232846304fa 0x136c39784970a46 0xbec17b83b312d2 0x1b6c3768793060a) (w 0xe8430d853b0de6 0x1b4e39a80770782 0x1b4c2b3847110ed 0x126422e447188e2))) (q (q (w 0x1b4e07e8a7488bb 0x11c439246ff8a46 0x83c10e826c88e3 0x1a2107c5b504de) (w 0x22f4535421d80ba 0xef4396426d8b5a 0x79c2f547db80ee 0xd5c00985cf0f5e)) (q (w 0x2fa40cd8aad0372 0x234c31e86f50662 0x180437687ed0dee 0x14d45a182ed03cf) (w 0x1dc1d083ed0776 0x2c409a45eb88e2 0x31405f804f0c03 0x2a8c1ab4a6b917a)))) (q (q (q (w 0x186c1fc82d70d3e 0x79c34743f98742 0xe841fc86910d2a 0x1bb43f6833117d2) (w 0x1f6c2f5853b03cf 0x83a1fcc47100ee 0x2243cc420f81c6 0x15bc09e84990292)) (q (w 0xc6c25984db09c2 0x3ac12384370b4a 0x2fa41d987270b6a 0x1bdc469819b0662) (w 0x11c429d86f30db6 0x17ae1fc83e700ee 0x25a45cb81870f31 0xbfc1ba809f0402))) (q (q (w 0x186c2f586eb0f1e 0x1b6c03b83c10742 0x234c37687930de6 0x14ec5f4819b0dee) (w 0x11c41fc841d0662 0x15a62b488da8743 0x5060a0813900cd 0x79a161c2c30dc1)) (q (w 0xfe420e80770742 0x1de39b84710a76 0x5820f3cbb50c85 0x7040de850901fa) (w 0x1c9a0b0c51f044e 0x9c415a43a1908a 0xbe41768aa31036 0xdac1ce842b0636))))) (q (q (q (q (w 0xa3420e83490a66 0x21e21fcc33106e2 0x109a238c81b04e2 0x14cc1b5839d15b6) (w 0x9c4146841d0692 0x6aa2f5c33106a6 0x9ac2bf883309f6 0x1cd42ad85af0442)) (q (w 0x3842f583b3077a 0x1e3c3fd824706e2 0x1bb437586f50fda 0x13ee19887270a76) (w 0x17ae198891506a9 0xb3420d84cb0631 0xbcc05880b3026a 0x21c06280bf166e))) (q (q (w 0x156c1d9851f0b06 0x1c941de8735044e 0x2af438e847101be 0xef439a855b0a3e) (w 0xdac1ce87250bd6 0x1fb420e83490a66 0x1b6c37a87fb0dda 0x1e3c1b8828d0de6)) (q (w 0xcc427d853b0dd6 0x2f8c38e45eb80ee 0x109c13880d90636 0xe7419883530852) (w 0x10741a4853306d6 0x22f405f461b851a 0xb3420980b310da 0x1df43988049109e)))) (q (q (q (w 0x21c55682ed05ee 0x14cc1b5839d0662 0x1bac3c7841d0692 0x1cd42ad83b3051a) (w 0x36438e8471077a 0x17ac30d83f901ae 0x1e3c3fd8371051a 0x1bac37a80a10fda)) (q (w 0x13ec29d892d0dda 0xcc41b58349073a 0xfe620e80770a66 0x1b82238c91513c1) (w 0x13ee126845103ca 0x13ea2f5c32101b5 0xd5c0dc81b715de 0x44c030803889f7))) (q (q (w 0x3140c688bc8c37 0x190e194805100e2 0x2a347c3011711 0xea234fc091012a) (w 0xbe434743a98a9e 0x1a3e13a85cf0cb6 0xb9400580410571 0x2cdc05e84b1015e)) (q (w 0x84a3edc4650a22 0x2bc0e280cf0496 0x14342314845834e 0x84c06281c50a22) (w 0x3f429180410c36 0x148c07e88450016 0x34007845d0e5e 0x1c9404383511682)))))) (q (q (q (q (q (w 0x10340718567013a 0x2a9c15c48458766 0x142c34f88e10082 0x3f400684670fb6) (w 0x1a3c3978bb30a46 0x38c422835704e2 0x1c942b384710766 0x1e2c3f680a1013e)) (q (w 0x24b437986db0dda 0xdc414683f90e5a 0xcc429d86eb0f1e 0x11c61fc887700ee) (w 0x6d2347c3f90e59 0x18823edc1ff01de 0x9aa422c79903f2 0x284c48980b11066))) (q (q (w 0x2f5c123840d019e 0x1c9c49685b5013a 0xfe634783f900ee 0x11342f982d904f1) (w 0x159c0d6833106a6 0x1cbc28d87d8889b 0xecc0db84fb03ee 0x2f0227dc73506aa)) (q (w 0x196c2b480f50942 0x80422681b506a2 0x1bcc36d87930f16 0x173c37b88d30336) (w 0x17243058aa30cbe 0x1e3c1b880230116 0x1bb43f683310dd6 0xfe4496809f0a76)))) (q (q (q (w 0x9b2226c07708e2 0x1cd42d683dd1426 0x103404e8087089a 0x1dc496868f01c6) (w 0x6dc10084fa84db 0x8c0cd809f04da 0x234c3f6878f06e2 0x24b437b86ed0dd6)) (q (w 0x1dc19883f90a76 0x37203bc68f08e2 0x8cc45d40dd80ce 0x1cda136c4c315f6) (w 0x9d4450407780ee 0x113617b84d087f3 0x11c611981831051 0x13ee45e89330269))) (q (q (w 0xef448a456982b6 0x1ebc0b181108d1f 0xfbc347484f95f2 0x1c7406b88c88d1f) (w 0x44c01c803d04ca 0x4d4005824300c2 0x69c07b80fb1066 0x86c0e081bd034a)) (q (w 0x204434787350a3e 0x27404387250e4e 0x1bd43fd83ef125a 0x1bac3c788b1051a) (w 0x18619880770a6a 0x3dc02b8509106d 0x6f406281c102c2 0x1a7a0b0c1c70a3e))))) (q (q (q (q (w 0x864070816114aa 0x1c9439387351022 0xd545ec82710766 0x22c4146806106ae) (w 0x1bb437587ed0f1e 0xd2420e839d0a6a 0x1dc299833106d6 0x23ec1a8845c80c3)) (q (w 0x28d40de872f01da 0x1e2c2a68219010e 0x1dc29a86ed0f26 0x33a347c72702c3) (w 0x25fa016c0d1005a 0x6f407b88378162 0xb243bc21914da 0x1cc2016c8370486))) (q (q (w 0x6445508b49070a 0x244005802d026e 0x1cb410c81c710ee 0xfcc1f3806101c2) (w 0x1ee42a68b8d07ea 0x1a3c1aa83b30dd6 0x14d437687ed0662 0x2fa016c72700ee)) (q (w 0xb4392468f906e 0x118c0fb88a2805b 0x21e6408872490ef 0x65c02b402d805a) (w 0x1a3c05d826505e2 0x892178c8370486 0x38439687350b76 0x1c9c030802d044b)))) (q (q (q (w 0x8ec161402d8e4a 0xb0e0e981d50b16 0x582016c8790059 0x764030822503b2) (w 0x1b842378b4482c3 0x163c01183010396 0xee43c787b906e2 0x278449686eb0782)) (q (w 0xcc42a689310a6a 0x7640b0822500ee 0x1c94393802d00c2 0x2b2c419812c805b) (w 0x644121406181fa 0x1854332829682c3 0x59c01282258222 0xdd458a81d708ea))) (q (q (w 0x1bac3dc878f0662 0x1bdc31e823507ea 0x8920ebc0770a6a 0x2d5c180847502ce) (w 0x8c3dc82350b2a 0x1bac3c7833106e2 0x89603b892d0a6a 0x1a3e03b83ef0e59)) (q (w 0x12402e818d1285 0x117622e872e906f 0x148c0de893b10ed 0x15cc09e8a7890ef) (w 0x712451c54d0406 0x2c640cc815b0426 0x2d242208bd10dc2 0x1174223852301fa)))))))) (q (q (q (q (q (q (q (w 0x1e2c1988011001e 0x2eac12686eb0f72 0x28431e82350f5e 0x15345c6862503ae) (w 0x1e4c45183f507e6 0x14d437b86530dda 0x1cc222ec077005a 0x148c07e84670886)) (q (w 0x9c413a872f1692 0x2eac126845d06ae 0x1ee437687ed0662 0x18f411a87af0dd6) (w 0x28403b85350dee 0x1cc222ec02d03ae 0x3f4233844312d6 0x9cc16882d90e5e))) (q (q (w 0x9c4008824d058e 0x186c0f748a38a3e 0x2c031829d0082 0x2fc05980af059a) (w 0x38c11382cf001a 0xd4c1d98b81160e 0x93c2c383311146 0x1bcc36d86ed0fda)) (q (w 0xfd41f983ef07ce 0x18f411a87af0d1e 0x28404e85350dee 0x75c22e873500ee) (w 0x256c3984063805a 0x3f4233843d0886 0xb1c12682750e5e 0x27841ab827105ae)))) (q (q (q (w 0x117439a851f00c6 0x1ebc0eb836f0142 0x1bdc31e8331046a 0x1bac35f86ed0fda) (w 0xfd41f9802d0a6a 0x16240e6406380ee 0x110c398847708f6 0x148c07e8467087a)) (q (w 0x28412682750e5e 0x8d40eb87af06de 0xd5c13882d7058e 0xcc4031808713c2) (w 0x1bb43f686f70c7a 0xb429a86eb0d7e 0x18e03b83f507e6 0x1e2c3f6843f1329))) (q (q (w 0xb40318224839b 0x25d412c402d8e4a 0xfd41f98b8280c7 0x13720ebc07707de) (w 0x173c32d445d897a 0xd5c1a980890116 0x16265e08b1688f7 0x19943378473052d)) (q (w 0x7540e986150b16 0xa5e1fa836f0586 0x257c0b280dd1051 0x7fc42240dd846a) (w 0x4440e682c3811a 0x179c308803b01ba 0x175416982df0c0e 0x2e042e785c90b9a))))) (q (q (q (q (w 0x194c1ab847b0116 0x1ee437687ed0bd2 0x8d431e88c50dd6 0x66c29d86f711a6) (w 0x75c5078aaa85bf 0xfd41f988d305be 0x18f414b8375013e 0x66c5f486ed0dee)) (q (w 0x14ec375878f00ee 0x2a7a0ebc331005a 0xb7e0cd854d141e 0x6e416b80131141) (w 0x2d1c2ca458b86ae 0x8ec5e146659176 0x4fc12685cf0c3a 0x6e4414cbc90026))) (q (q (w 0x21161a882d71556 0xb7c39a81e70b15 0xdd40eb809f0e4e 0xf9c1f983f5052e) (w 0xcc45f4819b00ee 0x1fb437b88d30c7a 0x1bac3c786ed0f26 0x75e20e802d0a76)) (q (w 0xa5e402830108f5 0x2e040f382cf0f4d 0x2ee414b86910e6a 0xd5c55686670d2a) (w 0x1fb41988be90336 0x179420e87b90dda 0x27c42286eb0f1e 0x1794112892d0e4e)))) (q (q (q (w 0xcc45f4819b03ae 0x1bac3dc878f11a6 0xb403b853b0dee 0x20a214bc68f03af) (w 0xd5c0dc81b705ae 0x4ec03342df8336 0x5040da4145828a 0x10ac30e80db028a)) (q (w 0xbe4181823b0472 0x66c1dd82ed1786 0xec39686070bca 0x2ab42e785c90bce) (w 0x24b404f82df0116 0x75c14b85e5044a 0x17a4469833117d2 0x1ee43c786ed0fda))) (q (q (w 0x1bdc37a87fb0dd6 0x50601680770a76 0x66c11a80dd0585 0x1c9c0f3873481bb) (w 0xb6c16880dd0e5a 0x2eac163803b04e6 0xf9c1f783f307ea 0x1ee42f488d30ca6)) (q (w 0x1dc37b863d0dd6 0x181c2ea8aad06a6 0x22c2e485e70b9e 0x5041aa808917d2) (w 0x14ec37687ed0662 0x8e45e240dd805a 0xb320a2c9311252 0x100406381d785e6)))))) (q (q (q (q (q (w 0xf7451982210816 0x1cb4393873503ce 0x10fc57140c7810e 0xb445598279058e) (w 0x514063842705f2 0x199c06e85e5044a 0x22c55685cf0cbe 0x5041a983550112)) (q (w 0x1fb41988be90336 0x1fec375878f0dda 0xb403b853b0dea 0x4c2288656805b) (w 0x1de1ab81b905ae 0x254a063c9190909 0x9c415c40dd8b62 0x1194288801e8283))) (q (q (w 0x18fa0a2c28301fe 0x78c0b581e7828e 0x1e0c40285750ae2 0x342112c54d077a) (w 0x10f44664297899e 0x3e40fa42c389ca 0xc0e016873285f3 0x1e4c38c88250449)) (q (w 0xfbc3c28683115e 0x71c40782f0844b 0x222c382447b8432 0x131c4d4458b826a) (w 0x1a3e08a852d10da 0x10da348c2731701 0x1034357857b05ca 0x1e1221bc55b0b5a)))) (q (q (q (w 0x119234ac3ef143e 0xf44b247058962 0x7d60fa8134807b 0x7d23d3c2a31301) (w 0x5bc10a8a9b126e 0x20920fac129025a 0x131c4ec480f8f76 0x12cc12585a89053)) (q (w 0x162e109858a908b 0x1df4163891b0499 0x222e414821290db 0x159236fc6530dbd) (w 0x116a245c48b095e 0x12cc24245658d76 0x3f40fa46bb8b22 0x11e40e4859083eb))) (q (q (w 0x1acc35f87b90dc2 0x228621f84b51416 0x74a451c025162d 0x14a42a248c98c6a) (w 0x245609c84dc919b 0x24660c080ed1511 0x8d441e88a108f2 0x12d421f849916e2)) (q (w 0x1cdc39887270a9a 0x267a41ec72f0e6a 0x5e62aa81a102f2 0x20f2450c9ad1289) (w 0x1ef44a985bd0b6e 0xc0c28c833101ba 0x1b840e5878281bb 0x10f447d87010f72))))) (q (q (q (q (w 0xfbc1988731006e 0xef40d884b30a9a 0xc0c11281b1096a 0x1cb439a83bd0e5e) (w 0x10f444541cb81ba 0x15e438386b708b2 0x70c0e080ed03ee 0x89628c8499077a)) (q (w 0x52c1c289770259 0x20a409a80f7037a 0x89428681a5034e 0x1ef60208a8c844b) (w 0x1ae422c80ed0d3e 0x23541aa84e50cf6 0xef41988225010e 0x211426e42258932))) (q (q (w 0x1e140c383e70426 0x9d4306809f01e6 0x2654505866d17a6 0x1df448d854f06a6) (w 0x1b8440486b70db6 0x1c1c384878f0d7e 0x14240fb85790e02 0xcc40e181bd0332)) (q (w 0x21c21f8499077a 0x21160ad8134907b 0x80c0e085fb034a 0x23ec2bc854f03ee) (w 0x9cc3be8bd10e12 0x159434186b30d72 0x3b407b86e51416 0xef41988087107a)))) (q (q (q (w 0x149c24c8a450e4e 0x894398843f0a32 0x17fc05645658606 0x1df404f80790c3e) (w 0x1afc139827510da 0x153c2a8867f0f1e 0xd5446c84ef1412 0x1cc421f856511aa)) (q (w 0x72c39b8499044a 0xc0c1988735077a 0x1e639780dd0e5a 0x8544bd81710249) (w 0x72e49d81bd006e 0x273c164828b0571 0xa8c24381711532 0x8560208117070a))) (q (q (w 0x5ce11381c702e6 0x8962c385190692 0x116c2a983511665 0x2124389878b0cde) (w 0x6f40e080ed0332 0x14641988087044e 0x13be11a843f07de 0xed413a809f10d9)) (q (w 0x1b0c1aa83570f0a 0x1c543f681cd1122 0x8d427788490e26 0x1cc41f7872f0662) (w 0x1ba45434225844a 0x894393821b0b72 0x149c2d58866844b 0x1e4112873709df))))))) (q (q (q (q (q (q (w 0x1e606e83030e5a 0x6f40d280f70269 0x89610980dd8382 0x2a01ec1930079) (w 0x9f45404215842a 0x2d8c233856588c6 0x3f428c891709fe 0xd5404388768c3f)) (q (w 0x1e0c38987ed0f26 0xcc411a854d07de 0xacc2ec46e9877a 0x3f44f5893b107b) (w 0x1b4a43bc5190a8a 0x1b4e28c8443107a 0x12e625c810d08f1 0x176241ec49f1699))) (q (q (w 0x7dc49b869f0082 0x153c41e45d981fa 0x17643be85790aea 0x1c2c36987310972) (w 0x218c3c786bf17a2 0x21c16183550cea 0x1cdc293854510ee 0x1cd439683bd0dd2)) (q (w 0x187c07e85190662 0x70c28188768587 0x1ad22ecc0fd0a32 0x1c9c0308041008e) (w 0x1e418182c30bb2 0x17662db89528587 0x11c005869f0d95 0xb0c35ac1f50082)))) (q (q (q (w 0xf6c16642c380f2 0x21541a946d38796 0x218c27286508dd3 0x1264328c3530dd2) (w 0xb0e16187248dd3 0x13723bec1670b21 0x194217ec4e305fa 0x16a2251c4a304e6)) (q (w 0x77439946518996 0x14fa161c02d0586 0x296a42ac5270b62 0xb0c392487787ba) (w 0x1b1438c85968587 0x12fc1b88687115e 0x202a25fc28f07ea 0x8dc031459781e2))) (q (q (w 0x2edc078869d00c7 0x1c4c33f88d30376 0x8de1ab86f10c96 0x94044808b0b11) (w 0x7540db8375087e 0x234c3c786e10db6 0x1c3438087090c7a 0x66c24c83311246)) (q (w 0x11760c1845c8b13 0x2c642fd829106e1 0x6dc0ce845d0d3a 0x22740508b228523) (w 0x16262c4819b110e 0x224045873708ba 0x1b6c386863d0932 0xb0c10089230e12))))) (q (q (q (q (w 0x9d414887368e33 0x15dc1ab8bb70772 0x202436d871911aa 0x1c1c38488d30f1e) (w 0xcc4491870d0e02 0x1c6616184990402 0x16c438c854d0e6d 0x22404585888e33)) (q (w 0x1b6c22e870d0c7a 0x8042a689230e12 0xa422c4c4990586 0x18c45db83b901e2) (w 0x1b6c2c485d10aee 0x1c0438488d30f1e 0xcc42a689230e1a 0xa4624c82c30402))) (q (q (w 0xaa22bbc28d06e1 0x162615d82bf0612 0x19d2318c4b3090d 0x6be1ab8857035e) (w 0x1f561fa828f0fa9 0x1c6618187190e69 0x164412c84d513b5 0x234c3dc864b0e1a)) (q (w 0x13560db862710a2 0x16a238cc7190e5d 0x119242bc0d3099e 0x1db2445c0ff0506) (w 0x8cc51e491790a2 0x2abc0e981b51306 0x1a0c31e88d30f26 0x24a60cd82010d16)))) (q (q (q (w 0x24b632988d30119 0x1a2c34188d30ed9 0x110448d8aa28edb 0x1b144578625036e) (w 0x21445d5866f171a 0x18e431d83f507e6 0x8d40e986d10c6a 0x66c10083310a9a)) (q (w 0x13c2499c4470883 0x2844968aa30cd6 0x2240cd8235113a 0x250e2a682010662) (w 0x1c3438d864b1181 0x27c0db892d10a2 0x8040cd82350142 0x4c37848c18a9a))) (q (q (w 0x24cc4a188c092b7 0x1c6439b82c3088e 0x1c6639a83030b62 0x24ce27984ff08cd) (w 0x19dc0da84550be5 0xef410088510f26 0xbfc45149658336 0xcc41ba878503aa)) (q (w 0x1c6412785c69147 0x25ae0cd88a292d3 0x19bc0da844f0ae5 0x210a227c8510f26) (w 0x2372407c3ef101e 0x6242b148dd81b2 0x232c4a2456381b2 0x1c6638c872c9197)))))) (q (q (q (q (q (w 0x2a8c2e786fb16d1 0x153c436896b0142 0x234c0da84510dc2 0x1ba42f9870d0e02) (w 0x1b04044808b0932 0x174431a86830d46 0xb0c100819b12ca 0x1cbc19883bd0946)) (q (w 0x462374c7350e32 0x127c5d2411982de 0x1b6437d82c703aa 0xa4c48b8aa30c6a) (w 0xb0c044819b077a 0x19dc4aa85f292f7 0x2244b586350f26 0xef410085d10116))) (q (q (w 0x25563c283e907da 0x1e141f683e912f6 0x1744045892906ea 0x80437484470662) (w 0x2741618719077a 0x84496871a92d7 0x2a5c34a823514be 0x8042e880890336)) (q (w 0x4240ea497f877a 0x1e141f4897a932b 0x22c198892906ea 0xb0c1de82010ba2) (w 0x218c2a7880692f7 0x2845518af70df6 0xcc418f831d12f6 0x8042e8808b0112)))) (q (q (q (w 0x25ea403c2c3077a 0x24b24bdc7f307da 0x17cc271870d04aa 0x10b42138b43093e) (w 0x245c2e786a30db2 0x2240cd897b0142 0xef410085d10116 0x2a403c8070586)) (q (w 0x33c06980af00b2 0x25ee02480df028a 0x25ec38e83210ac5 0x1cc44fb859b0b3a) (w 0x174439b8087100e 0x1c641de896b12fe 0x111c4b482c30402 0x13822b1c7350dd2))) (q (q (w 0x1c04d46e98302 0x17ea003c07b0152 0xee42fd47198976 0x16f439349698782) (w 0x25ae39685630606 0x25ee0ea81630479 0x23524bfc5630e4d 0xcc42a68ac709a6)) (q (w 0x182431049a9877a 0x1a0c1908aaf01b6 0x1a843f9823b0472 0x2e7a304c6d10f0a) (w 0x1a8c24f84990fda 0x109a350c4270f2e 0x1fb43dc86a31352 0xef419883550cea))))) (q (q (w 0xef419886088fe7 0x2aca304c19b07de 0x36c3bf87df096a 0xfbc1de83310642) (w 0x173433386050d42 0x22c30480a11546 0x15341f787f30112 0xb0c19883bd0e6e)) (w 0x25fc2d9896b0ac6 0x2b1c7350606 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93694924139365104978280452),(3,963886880570663061),(4,1040455223477985427),(12,108313439240333),(20,1108012517093875847),(22,66527433515093),(23,113260906021007),(26,9076798002144061571207),(27,1121527164602957921),(30,95118494408839),(42,77078356129421226354671764),(48,1031430429889437832),(49,115464222261428487545389103),(50,67102983767830900373586054),(59,462835196298502862872817886938162387894278),(60,68915560935061701071118388),(62,108312298430598),(64,12081062043),(66,968371786755506323),(70,53175367061162214819954161126564052998),(90,1126021967399051411),(96,923346238124064922),(99,76775866384068989785850022),(110,9002857885867424727188),(128,1098981675520925843),(131,1040456870597656711),(140,126455716831366),(152,220455974060076),(160,114362497957957),(162,1135033010111971461),(164,544992733543440404),(176,12953575601),(178,170427658133519),(180,990910679573176468),(182,128452426897000134244352014),(185,628950013518115369786793197749),(186,123709488226454),(188,4685968444562810060859),(199,106115355779217),(202,1720444883154198590),(209,1040445326530584712),(213,1126004373065261234),(215,20272836556412256590050347215369969684),(216,314474552969088160097041571925),(222,846777897163456660),(227,103366442524805),(229,626472924033897953667140714593),(230,126034354081518715711144013),(235,130306759311501),(242,15053110685878018875453),(243,4021678471983831351342),(244,77380587633871626241040558),(245,9298023808193998979227),(247,76774980764684476340158606),(248,140202229817479),(249,628949711360505988119847665819),(250,1139536612155629704),(260,4575080794195117850668),(261,4575067281746565644332),(263,140202833617080),(264,139101174472878),(265,12685058222),(266,76775312968228282028933252),(270,6494042131851214160008),(274,1098979476296286356),(277,1148553160883421371),(280,1819524072808636460),(283,172883715171506303967441663159300023025670),(286,4648867771589669011500),(288,140200686117036),(289,12953575596),(290,1720444882952806462),(294,224851335888900),(310,906265805156997957200971833397),(311,9445881489759759958176),(315,940932357460450251106844975108),(324,1031448573777313925),(328,38388006927212796107726913),(330,7261909808262209505806627541467175),(331,8818579617206003564698),(353,57180443811892),(355,224306412503116),(367,34897143137208036825853094262830824814604923846662),(374,1837521980522930254),(376,58337607600934472645771396),(380,139103590695085),(382,1657384043480211504),(385,136346421878869),(387,118210855846020),(396,1071978770998018193),(406,8265114235804377546888),(432,990910679573102740),(436,9261364524272049627284),(447,999917878962077846),(450,127005942481031),(452,1013428127954239648),(464,69277554573364),(465,9408870922865771659388),(466,1531276106215890964),(467,1819489987679658030),(468,126035128804232467466305562),(481,37480390189264943884836868),(488,16980336855),(501,1783495277937418316),(508,250091091902885959773685170182),(539,77078356151937575425900704),(544,2576175536109344539565027334987798),(550,139654017171535),(551,1032479776197330569059077890098),(555,13134550210374361784388),(558,13577375654783513796655),(562,129757741613220),(564,1747451633954234372),(568,66524815941664),(573,869295895300276372),(575,29319919527919614859722784),(579,130857387475110),(581,77078356174464369856839852),(593,37782769240638638900527181),(594,7231862348606625349765),(604,1612345848116297775),(607,38387232159450403762200638),(615,16040902799),(618,2576175541548219343141963567611924),(631,140204713124021),(632,1945622115810689074),(637,9335043388884110278804),(648,16913375373),(673,1153058410180829368),(675,140754200232120),(676,140754200232129),(683,1022658159721837666451467911212),(684,114859316620739711664037924),(689,1157563649679351893),(690,76171329678278180971454628),(692,9335043387783793246255),(699,1540340480276619346),(704,1153060608667254972),(706,9408812373322977894598),(708,8486475169086804394118),(709,140199880671404),(715,30528513261094473681764357),(719,9445881518349948297423),(722,1153061708313116862),(723,140754200223957),(740,213856219611140),(741,999903581619536019),(742,216055242866692),(743,218254266122244),(744,4612100396326377136148),(745,126033542186047456325828627),(746,222652312633348),(747,3318039),(748,139104932864184),(749,126035128849273411945013316),(750,15385147558008749203476),(751,1121526065091354820),(752,9445881522749001416894),(753,1445714860993806384),(754,1540282755446382662),(756,3547409),(757,1297090024432992289),(758,213858904293420),(759,216057927548972),(761,14020088505352482988085),(762,3318037),(763,3350805),(764,14647097629632178044934),(765,3320765255823988736044),(766,3186971),(768,11678351515),(772,314474552489409757186860949526),(774,3252517),(777,3252519),(779,3350823),(780,213861052039244),(781,891808943554232455),(782,217707194990636),(783,9298280535366011650229),(784,222105241501740),(785,224854020571180),(786,222657145061452),(788,1873533183275270176),(789,38386973855493776128655380),(791,15790975927630359339028),(792,127006881923183),(793,16711622708),(795,3137847),(798,3547447),(799,2361457992901419450412),(801,76472675581343621977350280),(802,1031432079156879508),(803,4464580475937112850464),(806,4464580475937247166496),(808,77078245480477032680243375),(809,3547457),(810,3252549),(811,3689691126247949647876),(812,3252551),(813,1783494178157273166),(814,3318085),(817,3252585),(818,7748648080280028711807097214771206),(820,218259904036963),(821,224307217989731),(822,217709342736460),(823,1878068121400131634),(824,1896082519909613618),(825,1148555359436939457),(827,15385147560759206117436),(828,999903583431557270),(830,15385147574503101579341),(832,19647332235247982129479712),(834,76473634987712128990462130),(836,19647332235247982129446932),(838,3318109),(839,140203236507823),(840,307039658661913323962951647301),(841,3318111),(842,4685909891720541642774),(843,9408839397120100843670),(844,61151627840759842286352380471760658497),(845,1139534415078260870),(846,762589200042650530362150666244),(847,12147925126),(850,4464580493531446640672),(851,3023201),(852,75264709141078651300274302),(853,188570405322774),(854,14130777969297078075414),(855,77380587633871626778149068),(856,77380587534781988810170516),(858,139103590351029),(859,3449189),(860,3481957),(861,945860547475350496554762846270),(863,3383655),(865,3449191),(866,3481959),(869,1031425481885515923),(872,4685896380921659506710),(873,15101305038),(877,3481969),(878,15680218908594258329636),(879,3023169),(880,1860053722890649650),(881,1747442840008957956),(882,126035128849273411945013284),(883,3136320334185749331972),(884,1657421977034227792),(887,1697925787183579228),(888,15384967400829514850324),(892,77380587606836832189685934),(893,224306882363473),(894,13577299091390624038989),(895,127008962543797),(897,1013430876867526816),(898,9298190449627622637732),(903,38387896264764402701156432),(904,14429888659),(908,38387490355314591615270956),(946,1157562001754161216),(950,6957176009288884262003041953267718),(954,136905774579814),(955,1157494381789249600),(958,14093884496541143916583),(960,1139548160517644476),(961,1720444885033271358),(962,1540282755446382614),(963,779213455983067284),(964,14610109568643242491937),(965,3416421),(966,1139536614974398628),(967,3383639),(968,3383607),(969,3416445),(970,37782916796576829731733536),(971,37783433354953239219109968),(972,762601289559132622183368638470),(973,1040429932092973222),(974,945894393560854487196821405758),(975,1153061708313116883),(976,170432557203478),(977,38387896242240905932324934),(978,123710025089228),(979,69823878770936524139724935),(980,37783433323410447493726256),(981,117107988676740),(982,125909249728676),(983,170430141284371),(984,170428463489046),(985,1148557009912430812),(986,1148557009039925461),(987,12544348973408069525524),(988,3383679),(989,3137917),(990,127005942382727),(991,9002984002601855647877),(992,4686036001307275001936),(993,13208364209916567396422),(994,14563606612),(995,136905708183736),(996,14563606624),(997,25703686248),(998,572025880273731649),(999,9408979022452780179644),(1000,3468402264857574031380),(1001,563000535318634528),(1002,314470019275912684101796749334),(1003,192970331111500),(1004,9408979022453115945148),(1005,11363649248705133297709),(1006,2892087),(1008,38387453493361538668937248),(1009,1153058410315129045),(1010,1148557009912496344),(1011,3121461),(1012,119687382821052574121762885),(1013,1445708813008764960),(1014,3416405),(1015,544971293066657824),(1016,544988887534764064),(1017,38388006895683750425436180),(1018,1139541011611467950),(1019,1153058410315284693),(1020,1108012517094514854),(1021,3514721),(1022,1445708812874547232),(1023,1391648023146627120),(1024,1040450275608510614),(1025,12416122944),(1026,1720444885033402462),(1027,309516445693134741562381213761),(1028,3449173),(1029,3136315825087020564500),(1030,115465033918161135642271766),(1031,38388006895682650913644604),(1032,12416622656),(1033,9003002018649834406093),(1034,3407993),(1035,544968543817842724),(1036,544986138151632964),(1037,544983389372448788),(1038,9445881522748867313852),(1039,29319919473864323226796064),(1040,122060287959175),(1041,1720444884831944769),(1042,1720444885033271361),(1043,3137857),(1044,1148554809681133743),(1045,38387453479834795660148768),(1046,38387896273750158727315488),(1047,2629943),(1048,1112492474403037332),(1049,12953534641),(1050,66524010545172),(1051,123706803486865),(1052,169328347742228),(1053,1531277205727518788),(1054,4612176960270029504558),(1055,140754200477909),(1056,77380661434351023514378446),(1057,1711437685778513980),(1058,12483657775),(1059,139105066664108),(1060,1720444883556876350),(1061,1139529467276443796),(1062,14832804046),(1063,11438305440071300571142),(1064,3416373),(1065,25692699239116721896177684),(1066,1148554810553540824),(1067,631424986976103888759909777558),(1068,1108004270019068039),(1069,118761551667347),(1070,15301812329),(1071,15301845101),(1072,8449599694787602456724),(1073,3514709),(1074,138544975421525),(1075,140754200477877),(1076,28253823080),(1077,130307430523052),(1078,487341176037229328580757519467540281180164),(1079,16980353230),(1080,1531270607113969684),(1081,1148554810553540792),(1082,140204712845505),(1083,1153060607929073880),(1084,12415664180),(1085,1720506457818644542),(1086,115465033918152339079282710),(1087,4685765761686709780512),(1088,563017031751532604),(1089,38388007008281438160666684),(1090,38388006873149807557754918),(1091,1396185707835703334),(1092,1099008066618425444),(1093,15839568005),(1094,1724931989905834064),(1095,7969930302377627287687),(1096,3449175),(1097,1002839635146589524105638330372),(1098,9445881522749001547998),(1099,4686022485557972975654),(1100,3468379744108309430294),(1101,2140029502323630850052),(1102,572025879065534517),(1103,9298258017367942070468),(1104,11474370266987869544486),(1105,6937351638104046737235724407554052),(1106,1589839396126556220),(1107,169328817643556),(1108,3689754181594427990020),(1109,11437274093214161575974),(1110,13134635782615975370788),(1111,3514711),(1112,12618144956902162448454),(1113,9335151505515361181892),(1114,15385147564608570695757),(1115,76473634987712128386293907),(1116,108210298332288151586324518),(1117,170428463489062),(1118,16980091054),(1119,2810167),(1120,314474552600090210633263538196),(1121,1711437685778645084),(1122,1396185707835727910),(1123,140750441873584),(1124,228702579736598),(1125,314473646274736963223181312038),(1126,1121530463137759416),(1127,127006076666023),(1128,7748358370276404903086424935211057),(1129,3547445),(1130,37783433354950489835978772),(1131,114860497212369227316109332),(1132,15200680126069894455316),(1133,940942028867007175288410374204),(1134,3984965147614998175761),(1135,1126021967399051474),(1136,140202498285778),(1137,1720444882952634419),(1138,15385021453372368724036),(1139,2810165),(1140,7121298997547969544253),(1141,3210102802481169088534),(1142,9408965512754617868478),(1143,1531345382561980498),(1144,9445881522749001547966),(1145,12618144956902162473030),(1146,170427859386390),(1147,13208364209916567248966),(1148,990895282853150867),(1149,1711436586065633372),(1150,1711436586065240109),(1151,1148536666665402575),(1152,936844940499099784),(1153,1720444884832018526),(1154,38387453524886736060530736),(1155,9445746396066469306528),(1156,1121523316177813670),(1157,8117414164280642797713),(1158,37782916823603376103587876),(1159,74357239914028594649227462),(1160,1040455223679320279),(1161,12953559214),(1162,13577299093589848334373),(1163,8458074319959107873375138548432902),(1164,101158358409253),(1165,13209409045030117236743),(1166,115465624213968196416880702),(1167,9445746396616225038496),(1168,9445872500154570481824),(1169,1711436586065633340),(1170,1121531562515169464),(1171,1121523316177961144),(1172,849264649571397007387822047236),(1173,544983389372465174),(1174,8782530966036362604872121761021958),(1175,9335178538109449806012),(1176,4686036011203080994878),(1177,135805055565988),(1178,309516445619338755318233964597),(1179,1022420481855627428),(1180,140203236565127),(1181,1022418282630906004),(1182,9408852906269715513494),(1183,127008761372838),(1184,25569468520),(1185,2576175534899939095586286535368725),(1186,13208364209916567396390),(1187,1040450275138142343),(1188,23958855784),(1189,13577375654783514107952),(1190,4685936921015491215398),(1191,9335065929974743187604),(1192,1108016365720871110),(1193,140754200305848),(1194,6936893600289880090441929516818454),(1195,9445881518899099713708),(1196,1139529467276443853),(1197,126033652911562739270451205),(1198,1612358492500041798),(1199,1720545490481061935),(1200,936845490254913669),(1201,140200551858348),(1202,126035128835760413234176053),(1203,1585320400853245984),(1204,37782363340203724858834988),(1206,1711437685778587708),(1207,1711436584052031547),(1208,9408965508355497582782),(1209,14429642884),(1210,1720444884831576111),(1211,9799016582),(1212,1108007568553975958),(1213,767560907881720633006267662358),(1214,1139541013222342862),(1216,8412688191692588884104),(1217,1711436584052072507),(1218,1004420927289540672),(1219,13208337187768711176199),(1220,563016480653590596),(1221,841829755485587614731245502468),(1222,886471457437845056170932953120),(1223,1135029716073300092),(1224,13134568226422474448964),(1225,1153060608130326709),(1226,170435509895190),(1227,1108016365720871127),(1228,13208337187768912502791),(1229,108312969494662),(1230,972895727079120967),(1231,1720444884026376251),(1232,9408947493957323702462),(1233,1531274456948449348),(1234,9335151509363248971948),(1235,9408979019154983493822),(1237,77380661402830224773333190),(1239,1824027674583752780),(1240,1004420928631717972),(1241,1121517267924459668),(1242,1400689310483333182),(1243,1121518367436087446),(1244,74357461301979076122427542),(1245,119861197504711),(1246,37781330218939061262090262),(1247,1711436585126035547),(1248,1108004270019068111),(1249,972891332254245000),(1250,9445872510600803426485),(1251,118761216065669),(1252,8412688191693260423366),(1253,77380661420849021262217422),(1254,8523395679932774531204),(1255,139654017458350),(1256,1396172513696170031),(1257,1396172512689307655),(1258,13208337187768711651407),(1259,1148538315999994054),(1260,1148554810150936802),(1261,14020088513050138124341),(1262,9445746397715736682656),(1263,1153045214162182304),(1265,5071211541165059919798140304507026),(1266,9335065929974743072916),(1267,1914090321751965744),(1268,13577290084191100600337),(1270,107761266991175),(1271,1153058410180960440),(1272,1099008066954502308),(1273,131407076384942),(1274,140204712829121),(1275,1121527164602982497),(1276,1720444882952806479),(1277,1121523315238371524),(1278,1121530463137751224),(1279,1153061707239137464),(1280,1148557009912316094),(1281,9408965514402811355326),(1282,9003042553245705347282),(1283,1031448024491663570),(1285,1603340847884836900),(1286,114859759342597481028755488),(1288,3088695),(1290,66524614664214),(1291,9224493560170953719986),(1292,169328817643540),(1293,9003002018649834406021),(1294,9187469459386929922181),(1295,12655038445049581412374),(1296,77380587633871626844995757),(1297,120960776315013),(1298,1013431976714756241),(1299,8302034753247350358161),(1300,140203236540623),(1301,1031427681110368404),(1302,130857387704535),(1303,125908511531156),(1304,8523368657784919343254),(1307,77380587534779238151618708),(1308,1040450275608395912),(1309,1148557008569901229),(1310,3689610048812018343940),(1311,127008962683044),(1312,129757741752484),(1313,257522057164172478927826354196),(1314,140204444229813),(1315,1153058410180960472),(1316,9002984002601856114836),(1317,9408879927867479834831),(1318,136903627808903),(1319,130307430326444),(1320,136905708200117),(1321,1121518367436087431),(1323,9076798001593970114695),(1324,1153058410315161816),(1325,1153045214564942040),(1326,1148555910400819431),(1327,14093884498192760496193),(1328,139102651064525),(1329,1878068121400131637),(1330,15101255815),(1331,8302034753247350726816),(1332,572025880273805374),(1333,9335043388883304874129),(1335,9003002018649833898131),(1336,13208413752811003355174),(1337,1031443076219043987),(1338,1099005318040944804),(1339,8302025743848535875744),(1340,1441221704109490224),(1341,8117490733720645353617),(1342,1396185707835703318),(1343,1396185707835727894),(1345,9224385468831423414426),(1346,7674768869354546274440),(1349,129757741613093),(1351,170434436153382),(1352,7464553207370559846349260204933168),(1353,9335065929974743187652),(1354,8744783630414852522182),(1355,4686035998006323879974),(1358,1148548762367180998),(1360,4685878361574743728172),(1361,1842018980395655174),(1362,123709689569486),(1363,15101280465),(1364,12618969113984703643670),(1366,15091134557188392394773),(1367,15385147558008279416877),(1368,1697904893777821703),(1370,115465033918153988346748950),(1371,38387896219722907459764274),(1372,15237573608719688286258),(1374,61151627840759842286248788334012276753),(1375,136905573982392),(1376,631423777755100336306609701014),(1377,1720497661725851751),(1378,14093884498193163231319),(1379,14093884498193632993367),(1380,1531292598890307652),(1381,125907034923189),(1382,1031445275242807444),(1383,135255434215559),(1384,9003042556543770403012),(1385,1153058410315284705),(1386,130307430383757),(1387,15906668685),(1390,1153060609606721597),(1391,9445881507354093748384),(1392,9445746396616225054880),(1393,15385156568508619440178),(1394,1121526065091354693),(1395,140754200223928),(1396,140754200223937),(1397,4612122914324849532948),(1398,136904567349432),(1399,11363649242107861958661),(1400,9408979023553500029150),(1401,108210298305266000442286118),(1402,8276064955299217186180367087403012),(1403,56494725369673081613575009960063975428),(1404,170430141087763),(1407,1148544911861473446),(1409,940942028867007175288410308644),(1410,9408979025203304448222),(1412,1657381842846081063),(1414,11438233373679492153362),(1415,999917878961578119),(1416,7220795340957158942497085518626852),(1417,1720444884026613847),(1418,14093884495994609451030),(1419,3763487110841554223108),(1421,1783495277803135052),(1422,1022438075987951764),(1423,1585320401457225760),(1424,136903760986196),(1425,3763342978061292322820),(1426,191870819483724),(1427,7896165820435117408342),(1429,161079661477892),(1430,1148557009912447198),(1431,14093884489945752133694),(1432,14093884489946423287870),(1433,948300457214053257685785829461),(1434,140202699604172),(1435,1067474069577007252),(1436,1071983718196265132),(1437,13577299093589848744015),(1438,13909417055807135875151),(1439,127008761372807),(1441,1783478785128718412),(1442,3763541157889266212870),(1445,4686036001307274756144),(1447,9408965514403885097150),(1448,1540282755446358035),(1449,1387176309222187044),(1450,841827035218026043279677775893),(1451,1697926884815781926),(1452,1315079681447600149),(1453,13134550210374361653293),(1454,1842007985816510510),(1455,2140056525022651785220),(1456,1711436585126027349),(1457,1112492474403037348),(1458,201764276387884),(1459,33551491928951996283306028),(1461,1711437685778645052),(1462,140204444393656),(1463,1531274456680013892),(1464,108505778346414825594986561),(1465,4021845121114304888878),(1466,1711436585126060123),(1467,1711436585125765173),(1469,27203708975711765798461486),(1470,1720444885033345118),(1471,887275652884635668),(1474,3763397025106856566790),(1475,13909408048608015351885),(1477,1010270297844456321769271935053),(1478,15385147574503235821645),(1479,13208422760010325221414),(1480,115465624213968196417077286),(1481,1787976882365546500),(1482,1783461190794854444),(1483,1657381843852976176),(1485,1842020077893992452),(1486,9408979023552627589310),(1488,13577366645383625285680),(1489,115465033918169381509677135),(1491,846849518089057877544720277510),(1494,7748506940007999354957400151801950),(1495,1711436585125814331),(1496,1720444884832075841),(1497,841829452995864751357164568580),(1499,11363649248705133256724),(1501,115460939060763134205345854),(1503,1860040527677202491),(1504,1657384043480211527),(1505,123324527485173324740878398),(1507,7305658333200229924999),(1508,1720444882952626235),(1510,1130537662728151236),(1511,9408979015306290380975),(1512,1860055372158091323),(1515,12953329760),(1517,1819489987813916716),(1518,29017724957491957525372972),(1519,626473226745166383066574487700),(1520,77078356079875580388180116),(1524,1697904893777846279),(1525,123709890871500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716816,get4 s2716816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d2302c3ef0fe5 0xcc422081d3089e 0x8d40cd854d0402 0x113e12486788883) (w 0x1744045892912a9 0x109a33cc201077a 0xa444a146a1974e 0x1dfe16187370882)) (q (w 0x1dfc22082911181 0x2faa148c2c30e6e 0x277c21c8435064e 0xb43e4840d01c6) (w 0xa461488563083a 0xb4148880312a5 0xa4639a83030ac6 0x1c02220c40d14b5))) (q (q (w 0x22c2bc886d1572 0x126434186c10112 0x259421f84a30ba2 0x1cb439883bd0336) (w 0x1dfe16182010662 0x173c3338b430d41 0x22c4aa80a1049a 0x174434186a30112)) (q (w 0x1cb41de89650946 0x804198877f08d6 0x201c39844a38586 0x2d0a3bfc4a30e5a) (w 0x1b6435083e91716 0x173c48b86670d46 0x19e4050876d049a 0x22c39789f70966)))) (q (q (q (w 0xef40cd85d10112 0x128c3bf846b0e5a 0xb0c10083030662 0xa4639a87270522) (w 0xb40ef87c90a8d 0x128e18182910ac6 0x9ba0d8c3bd0361 0x1cdc414891301c2)) (q (w 0x13dc01b84b30362 0x9be0ef873113de 0x280a0d8c4b50361 0x62c1208b4f13e6) (w 0x150427a88c70322 0x11ac0d887370a4e 0x77c2b184a304de 0x2bd20d8c3030522))) (q (q (w 0xa3c55187ed171a 0x2df43d180a10e26 0x181404587310c12 0xfbc397851513de) (w 0x158c16183310a9a 0xc0c14881df049e 0x1cda137c4a30362 0x1cbc28a85410a4e)) (q (w 0xa440ef856304de 0x6c639a81b10606 0x226a137c1df12a5 0xa343184291821e) (w 0x18840778b108947 0x1b1431285550972 0xeec1da878b0cde 0x1f443ea86830d0e))))) (q (q (q (q (w 0x66c1f783310f0a 0x21b22b1c4b5087e 0x22443618aef0aa6 0x1c5446981cd0cde) (w 0xcc4424871b0e26 0x27c21f819b07de 0xc8427045638ac6 0x2ecc00983568c13)) (q (w 0x18c642887ed0372 0x19be06c818904b9 0xed405685fd0c15 0x174c0ff81f901ea) (w 0x6e41aa8001013e 0x21443f68631036e 0x1ba056c3310336 0x1b6c58445d380be))) (q (q (w 0x23143328b230e2e 0x17f62e68611046a 0x6dc0dc81ff01e9 0xd5c34883548cf3) (w 0x9cc1fc46878fda 0xd5400983c287f3 0x21443f681b906ae 0x66c19881d30c6a)) (q (w 0xb1c57187128787 0x1a4621f84bf1092 0x4d22cbc2750b2d 0x18723b6c193031a) (w 0xeec5e1477f830e 0x22bc38d835311e6 0x18d431d863d0fda 0x22fc45847d18662)))) (q (q (q (w 0x2ccc25f8bc30cca 0x1f561618331058e 0x19ba355c6ab0f09 0x155a3efc0d90fd6) (w 0x1f6c350843f021a 0x234c3c786a303a2 0x19fc33a87ed0c7a 0xc843ef45578336)) (q (w 0x165423a86648fbf 0x18443c787b911e6 0x3c431e85cd118a 0xd5c405867f0cea) (w 0x27c05082350662 0x155c1aa47eb8d2a 0x13a40d782368fe7 0x67e0cf83f909da))) (q (q (w 0xb1c30e849b08b9 0x234c577824d0b9e 0x214c33f81ff03f2 0x1a1c36c83f906ae) (w 0x8c455b419f833e 0x17541aa8bb700ee 0x232203bc35704ea 0xfd41f982350d0e)) (q (w 0x23aa0d7c19b0662 0x27a211bc10f0526 0x73438943f98312 0x73619888490d22) (w 0xd4437d87d10bf9 0x8d40458089076a 0x190a22ec2c31546 0x18dc2fe449b87ca)))))) (q (q (q (q (q (w 0xbb437d84bb165e 0x93411a82c3076a 0xd542ab87d48c87 0x1a461178bda8aaf) (w 0x14b4263824b11e1 0xfcc11a83c28db3 0xf7445e87d88787 0x201e0fb80c48fab)) (q (w 0x15ea405c18b0df1 0x146c254827d179a 0x21b609f820890a7 0xc0c0d885b70e59) (w 0x6be0d783c2917f 0x16ac45f83ef0e6d 0x1c9a1e1c3030362 0x1e14345863d14fe))) (q (q (w 0xf0c0d883030b72 0x18c438948c18586 0x66c19888490ac6 0x1ee43324563846a) (w 0xcc41a987d10cea 0x1f742134665846a 0xb341cf86fb0bfa 0x117433282710346)) (q (w 0x175430a8aa30e62 0x27c050808b0347 0x230406f80490936 0x8d41e187df0e3a) (w 0x6c416188bf010e 0x7e44e8862088bb 0x1c6c496863d03fe 0x11742fec849039a)))) (q (q (q (w 0xf0c0458aa30baa 0x230404f80a10336 0x155a22ec2350586 0x173c32186150cc2) (w 0x9cc2ea85cd049a 0x158c11a83310b2e 0x2304050809f08ba 0x155e16188bf0786)) (q (w 0x18c44fb871310f5 0x155c3f546658e5e 0x11742b187310cca 0x22fc1818331046a) (w 0x284161819b0786 0x16e439388c1013e 0x16ac39b81b10606 0x29d21e1c3030362))) (q (q (w 0x1cb222ec0ed04e2 0xf9c1f787c910ee 0x155e1e181b1005a 0x1c6c4968aa30399) (w 0x1aac42481f70142 0x66c11a892f0e62 0x1cb429f84fd0a52 0xc0c289802d0f92)) (q (w 0xb0c04483c30362 0x2840d141cd8aae 0x126c044808b0d2a 0x1f7c38e80df0092) (w 0x21c0e68557046a 0x17542fe81b10586 0x8d434a80a11546 0x22c2ab81cd0336))))) (q (q (q (q (w 0x21da0d1c2c30112 0x1fcc16341cd87ce 0x173c139866105da 0x165c3f585cd049a) (w 0x28411a83ef0662 0x291a2abc695013e 0x247439845fd8736 0x1b04389853f0a52)) (q (w 0xdbc3e4819f0c62 0xfcc0d780a1013e 0x159c016833107ea 0xf0c0d883030a26) (w 0x8d4161819b0346 0x6be5238730833f 0x18c403b85530d0d 0x1c6c38988d30fda))) (q (q (w 0x27c0d78849097e 0x67c35587c90142 0x144c2b3802d0662 0x68c1e181b10606) (w 0x1de11a82c30336 0xb143158b331785 0x155c321824d04e6 0x1cc433285970fd6)) (q (w 0x1a54050809f0ac6 0x66c11a807707de 0xc0c16183310346 0x67e3ea872c80ef) (w 0x1cdc29387c90a7d 0x2c12162c513005a 0x15fc437841b098a 0x156c39886d9117a)))) (q (q (q (w 0x1dc28987750e6e 0x12fe0d883030786 0x1cda2b1c0ed08cd 0x106c4ab462b80ee) (w 0x12406f80688c87 0x2374582871d099e 0x125c0a681570836 0x15f424583b310de)) (q (w 0x144c293855b0afe 0x20405789e280d3 0x136c353842a8917 0x35c06f871d0642) (w 0x125c179848b017a 0x12cc166886f0af6 0x23c41f384130836 0x1a445e824b1402))) (q (q (w 0x144c293855b088a 0x21bc255864285e7 0x156c45e857f0afa 0xb344378852888b) (w 0x92c50084130836 0x11162938513088a 0x92c065817d11e1 0x22f405c80b7000e)) (q (w 0x149c222806905e6 0xb1425f846b0c56 0x6c40d6836b0692 0xb0c03b83c30606) (w 0x3841218268800f 0x13fc17c80698442 0x12bc0c888c680ef 0x8842bf857d07ca))))))) (q (q (q (q (q (q (w 0x1c9c2a084fd00ee 0x144c1e185331006 0x231c0b0826880ef 0x2e611080b781c2) (w 0x150427e8a2100d1 0x1a611085130e5e 0x17820b0c0a1046d 0x6c62ad85a1062a)) (q (w 0x150211bcae506a5 0x1c9c28985b903be 0xb160d5813484d3 0x200a1e1c45306ad) (w 0x14a4398448b8a66 0x1de1348077091a 0x1dc24585b900d1 0x1de18180698e4e))) (q (q (w 0x416141810508cd 0xcb2134c0690e65 0x48c0cb8b1705ee 0x384318826b0116) (w 0x1e14146809f0442 0x10741f788b1073a 0x2ac4376836b0692 0x1bac3c7819b0662)) (q (w 0x110c17c82430a72 0x48e249872f0e62 0x62c53a88ef0df1 0x88428d826b023e) (w 0x1fb4121812317ae 0x1a419885390dda 0x124c397844305f2 0x2e403b82690e62)))) (q (q (q (w 0xeac4be881c80d3 0x6c426383a30422 0x28ec12085e1134e 0x14b4249872f0a36) (w 0x159c39880690e6e 0x199a034c26900ee 0xcc41aa86a11546 0x47e419812a8173)) (q (w 0x1d7a091c4c7134d 0x131c24243038926 0x20cc4678124865b 0x110c56580fd05f2) (w 0x1c94408885d073b 0x1cc403b806904d2 0xe760ec839c80d3 0x3145d680b303ad))) (q (q (w 0x21c17b8301017e 0xeec1da82df168a 0x1e1405c809f0766 0x1e3c3dc87fb1162) (w 0x1bd45f488d30fda 0x14e437b86ed0dd6 0x217428d833104c6 0x16bc39b83ef04d2)) (q (w 0x1dc03485bb0e5a 0x26c039863080d3 0x2ac437682f1010e 0xcc41a4819b0a72) (w 0x3fc53a40738e4a 0x38403940b98506 0xbe4249872500d2 0x217428d80b90886))))) (q (q (q (q (w 0x21741ce807704d2 0x1cc4110807704d2 0x1afc3dc8b9080d3 0x1de248802c80e7) (w 0x1222034c06904d2 0x90409141d7818e 0x9aa091c211043e 0x12443b442119016)) (q (w 0x206c22e8834843f 0x1a603487268483 0x14b409a88cf0659 0x9a613e88b284c7) (w 0x1043d3426b859a 0x1ee45e188b085bf 0x6e412686270f1e 0x27c0cd83310b2e))) (q (q (w 0xbc61f782350da2 0x128a180c82711c5 0x9244b1432d8212 0xe761ee87d88493) (w 0x1aa0abc1570175 0x12f438c43a3864a 0x12d44fb87308757 0x1b6445e445d8966)) (q (w 0x15fa251ca370917 0x60c1d3448b8916 0x150625b8b66897f 0xf94194805105e9) (w 0x207a1f2c4a904fa 0xc04344457b81b2 0x20c1d783468603 0x8d43ff81b68107)))) (q (q (q (w 0xe3c48843478336 0x165e2078696875f 0x7922d0c531132d 0x145452341e58ada) (w 0x190e29189c48c57 0x24ba1c4c0e30711 0x145456946678a26 0x41629181048ceb)) (q (w 0x2dc2343c4911295 0x14c44dc4697891a 0x1860ec80608d43 0x11ea30fc5d90c3d) (w 0x434579447b83b2 0x1be6001884e8d4f 0x126a0bcc23902f1 0x7740e5449b8092))) (q (q (w 0x1c663738af68397 0x40628f82270201 0xd9c22f8153149d 0x70428485830a1e) (w 0x2640de851f07c6 0x190c4c9445f844e 0x187e0ee861e8a13 0x11ea01ec0df0079)) (q (w 0x16ac222447b81c2 0x144c2db85fc888b 0x190e20d88948bfb 0x17862f08bcf03d1) (w 0x1ee41268bc30bc9 0x1924050809f0f1e 0x93611a82590da2 0x190a368cb2b01e5)))))) (q (q (q (q (q (w 0x22f42bf886f098a 0x1cdc2ad85ab0db2 0x1cba321c5130a52 0x1cc40038445091a) (w 0x190e03486430e6e 0x1fac22982c105e1 0x1a5405083ef0aae 0x22c4236873085e3)) (q (w 0x18d434186651176 0xcc400382f1015a 0x2841f7819b046a 0x2b60348695013e) (w 0x1fb431883c30371 0xbc6345868311a6 0x22ec31a848d0c61 0x27c17885e508da))) (q (q (w 0x66c0b080070d56 0x1cc40e6833100d2 0x8d439685b70bfa 0x2b43e480ad00d2) (w 0x852056c7250c86 0x1cc41138101038e 0xd2439782c3091a 0x1ad40ee84ef035a)) (q (w 0x1cda056c0ad03ba 0x24843d241c790aa 0xf74071887715c2 0x2b60568732839b) (w 0x160a161c44f04c5 0xc3c26842f18a0a 0xe430d82bd090e 0x2c5a01cc2a3022e)))) (q (q (q (w 0x1372187c4bb096a 0x131418c43c3828e 0x2d9426143198836 0x11b605980ce889f) (w 0x96a261c40913b9 0x1ff433743018602 0x19422abc0d90642 0xe8a2fec41b0496)) (q (w 0x190e02783a380be 0x194622184c513b1 0x21bc18cc29b0631 0x128e3ef871d0946) (w 0x128c1f380551659 0x156034872d010e 0x7a2251c7df0e39 0x280459684c510de))) (q (q (w 0x15406f84a307ce 0x1cb42ad85130db2 0x156056873100d2 0xdac235848d05e5) (w 0x1cbc03480870692 0x21bc24542f3815a 0x15411681b10e62 0x1cdc2ad852705e6)) (q (w 0x1cda02ac72d0a26 0x239202ac0550b56 0x964126864b04e6 0x93611a83ef0662) (w 0x8d426089b513a1 0x2c5c226848685e7 0x22ec4588109051a 0x1c6c38a863d1122))))) (q (q (q (q (w 0x161c0ad84bd0b2a 0x15543bf415b87de 0x4441d38897049a 0x173c2ea861502b6) (w 0x123434a87310142 0x68c044808b0336 0x1541f782350e4a 0x2b4397872d0662)) (q (w 0xe9c496405580d2 0x125442482f30e36 0x28455185d50d9a 0x2240cd82350d2a) (w 0xfbc39280ad0116 0x1a422280070e6e 0x144c3f2415b888e 0x1cb40ad80548347))) (q (q (w 0x16dc1cd81cc80ab 0x85202ac05502b7 0x72c07d810101fa 0x21c0ee83490e62) (w 0x40602a84ef015a 0x1d841138a2b02e5 0x2b404383490202 0x15427781dd0a26)) (q (w 0xa0c020800a8203 0x5ce32286cb03ea 0x5cc397848d00f1 0x21c0ee81ad0202) (w 0x7742ec8055015a 0x188a02ac73300aa 0x23203cc1870306 0x18d43c888510c92)))) (q (q (q (w 0x66c59183a7118a 0x98a056c5d5046a 0xcb42ca41018266 0x1e3c1f788b116ae) (w 0x10d20b9c6eb0f72 0x29da0e5c3c90802 0x8d40b941cd8646 0x85629c833103eb)) (q (w 0x298a126c0e30ad1 0x2fa4046432d83ca 0x234c32982350336 0x87a222c5390dee) (w 0x13dc2bf421f8926 0x2174016444d8a0a 0x20e2251c0550917 0x2382277c6f711a6))) (q (q (w 0x21bc166800b068a 0x28a405c893904d2 0x1a428d82150e6e 0x1cb4251844300aa) (w 0xd162488730842b 0x15410a8569805a 0x15428d8240842b 0x93405642418946)) (q (w 0xcc439b8be907ba 0x1a429c8215088e 0x128c22182f908d6 0x22c044808700aa) (w 0x4040cf40698482 0x85420e851b00d2 0x1c94251844305f2 0x2b604e8a7e80d3)))))))) (q (q (q (q (q (q (q (w 0x15401680690689 0x1545bf86fe80d3 0x15a080c4a300d2 0x13ec11380c5106e) (w 0x1e3417c821501c6 0xd4c1d980fd0886 0x21c29c86ed0fda 0x40437f82710662)) (q (w 0x146c05c805500d2 0x15602a85690946 0x2edc0dd80f10d39 0x1a62db87e280af) (w 0x40614d827b0599 0x67e049833f1095 0x1f3a10ac5b913dd 0xcdc2fd41238246))) (q (q (w 0xf341ef82cc8483 0x96c25f825c849b 0x4e4271425d8462 0x53409343df8286) (w 0x14c42244a382a6 0x2fc06283a70162 0x14e00680970baa 0x8c210ac1df0429)) (q (w 0x3fc1444231830e 0x8c412f42898886 0x10342f0423184b6 0x12fe2ad852d0b5a) (w 0x974118812f074d 0x7dc12b8a90825f 0x2c453d84ae8463 0x64c0c68135134a)))) (q (q (q (w 0x15a604988f884bb 0x97422180c71211 0x31e2948127031a 0x7fc0dd813904bd) (w 0x17660ef89ee8b9f 0x1fda2f0c60101a1 0x1ef400546018a52 0x29fc050809f00a6)) (q (w 0xe7407187370ad2 0xf8c0fb80ed0a3a 0x208a1cec0550e52 0x152c2ad873707de) (w 0x9b636a826c8c2b 0x12406f825d0259 0x28fc42e8abd0e3a 0x1bcc36d86f50ff6))) (q (q (w 0x1bac3dc872d0c2a 0x1c9c1f187330a72 0x154394851d03ee 0x18f44698a19073a) (w 0x20d429c80ed0dee 0xd1a12ec7270e66 0x9721a3c1ff030e 0x2c8a12ec72503c2)) (q (w 0x840b3872f15de 0x74c3d785910956 0x84411682431176 0x7dc2bf85810a96) (w 0x234c3dc8a1917ae 0x66c37b86eb0c7a 0x1c9402a87290a3a 0xe7649082cc8423))))) (q (q (q (q (w 0x10745eb89df0396 0x84429c41cb8b76 0x16ec1ea81230e6e 0x1ca428e846b083a) (w 0x84612e873300aa 0x233c256c4ad0599 0x12cc24184850536 0x152c2af855d0b1e)) (q (w 0x15fc2c0844d09fa 0x154394851d07c6 0x1bac3dc872d07de 0x1bdc4698a1903ee) (w 0x1c9439982110a72 0x48c0d8824c8b03 0x1cdc2968123848e 0x154394851d0b02))) (q (q (w 0x9140b941b184ba 0x5ce1f786eb0f72 0x2840ea802506ed 0x175430986f8804b) (w 0x5cc11d86210c3a 0x28fc3978aef004a 0x16bc39b83ef1792 0x1ee450c813f0362)) (q (w 0x1bac31e88d30f1e 0x20d429c80ed0dee 0x1ccc12e82110e5a 0x66c02a872908d6) (w 0x1a4394413f8e4a 0x22c2034c52900aa 0x2c8c1468aef11ce 0x2840848167090e)))) (q (q (q (w 0x11ac53f88c50f5e 0x5ce25982350336 0x2ad4050809f0ba9 0x18ec42888af15de) (w 0x188439781730c6a 0x155425e845d068e 0x66c41182450b2a 0x31a0b9c23507de)) (q (w 0x7dc076812f01ae 0x2bbc0db81b90baa 0xcfc1af40c78b0e 0x1cbc05c827f0016) (w 0xf8c024851d018e 0x4243e280490072 0x23143d7809d0142 0x194c31e88d314fe))) (q (q (w 0x1f7c38e81730e36 0x14cc0cd80550e52 0x8d439683ef0b0e 0x4fc03487250e4e) (w 0x154394851d042a 0x16ac3004069827e 0x154394851d018f 0x1a609f80690e6e)) (q (w 0x13f4282854b0d75 0x5ce14282cc827f 0xf8c2ae833d11bd 0xe5c31586b08363) (w 0x18dc43e42118b6e 0xfbc11a8a7f143e 0x9761ea84be849b 0x5fa142c0b50599)))))) (q (q (q (q (q (w 0x4540c6805d0496 0x37c5358347898e 0x1e0425184ae86ef 0xab413d8aff117a) (w 0x14741b3884b159a 0x212c15983e30ab6 0x11761f1851d06ce 0x2bc3c08ad50185)) (q (w 0x41c08a800b117a 0x2b3422e828104f6 0xf8c2ad851d06ce 0x11760d587f4820f) (w 0x128e16680e30399 0xd8c4f2833d04f6 0x14740348087072a 0x154394872d07aa))) (q (q (w 0x17242f8808e895f 0x12fc00781b4897f 0x18540128add0b03 0x1ee40cd82350f5e) (w 0x1bac31e88d30f1e 0x93c29c85c50dee 0x1ccc02a872900d2 0x12bc1f7841d0e4a)) (q (w 0xce45a846138e6e 0x13ec04e861a8673 0x49c2598151101a 0x20cc08b8041090e) (w 0x88405f80b1018a 0x3400582a301c2 0x3841108569097e 0x1ca4034808707c6)))) (q (q (q (w 0x1bac3dc878f00aa 0x1e3c01283390a72 0x14e437b86eb0c7a 0x1ccc30987270336) (w 0x1c9439b84af07de 0x54606f8a6a817f 0xe40cf800d0015 0x1d438e8049097e)) (q (w 0x9343ef809d0142 0x18042dc8727046a 0x14cc28e87250f8a 0x2fc108872d07de) (w 0x1a404380550e52 0x147412e40398e6e 0x2fe01c80550e52 0x2172108c3e306ed))) (q (q (w 0xcf455e8a2904d6 0x844083871d0a16 0x1bd43fd855b0a3a 0x78429c86f30db6) (w 0x1ca40348087049e 0x2fc396803900aa 0x16bc09140698e66 0x14b402a87290a3a)) (q (w 0x2fc0348726817f 0x31c01c40698072 0x154394851d00d2 0x2fe02c806a80d3) (w 0x31e170830d0599 0x14741e6833d06bd 0x18f43c78aa8820f 0x48e29d86f70dd6))))) (q (q (q (q (w 0x7861ca83230861 0x8461ca83270861 0x1a42126c339097d 0x97612f825b030e) (w 0x2e6a135cb250789 0xa3c3e143238672 0x73c4064377896e 0x13ee25a8b12895f)) (q (w 0x226a2c0c5810291 0x3c0af8139045e 0x5240da864704b6 0x14f437b88d30ca6) (w 0x27c5c9415f8336 0x8cc1178b848b5f 0x972309ca1503aa 0x1c9a30ac625074e))) (q (q (w 0x21845f0461b93ea 0x11cc45584dc8c57 0xcdc1b886e108de 0x1a3424b81e5078a) (w 0x7fc1d387810c46 0x2c7c0af81f703f2 0x1542b383390852 0x1bd43fd855b0b0e)) (q (w 0x1e3c48d86f30db6 0x1cc44e886eb0d7e 0x14f437b863d0336 0x57e30d81ad00d2) (w 0x37c02483250ba5 0x138c55e81810e3a 0x9ac16782dd059a 0x156c02a8567085a)))) (q (q (q (w 0x1bcc36d86f50ff6 0xc7c30a41e58a7a 0xfb41f481b103ca 0x1cc44e8815f07ce) (w 0x1bdc31e86530a3a 0x6b4034819b0a7a 0x66c2c0415f8c36 0xcdc2bb8bc683cb)) (q (w 0x1bec0058109013a 0x15a445d81230c46 0x7e40ff823100a6 0x1240f281f704a6) (w 0x156c28e80550672 0x35c37986db11a6 0x1e3c48d80d90e3a 0x1cc44e886eb0d7e))) (q (q (w 0x14f437b863d0336 0x6b4034815f07c6 0x132c0bf40538c36 0x8b4166818d00ba) (w 0x1ebc24d81510212 0x5240f2808715f2 0xf9c21181b10462 0x1c7448d83e300a6)) (q (w 0x57c06b80d90e62 0x147402a81ad00d2 0x1bdc469863d0ab6 0x1b6c37586bf0f1e) (w 0x14e30d853d0de6 0x26411380df0c55 0x1c9455e871d07c6 0x1bd43fd855b0a3a))))))) (q (q (q (q (q (q (w 0x186c29e86f30db6 0x204422f405380a6 0x12bc424405d8e4a 0xe43988073096a) (w 0x14c39b83ef035a 0x14f437587b90f1e 0x7d4398403980ba 0x9142ca837108ea)) (q (w 0x1cdc1f7823516ae 0x1bac3dc878f00a6 0x11da01cc0390a7a 0x28fa029c4eb06da) (w 0x1a4398405d81fa 0x49c2d7899480e7 0x17442e41238c3a 0xe601c834500d2))) (q (q (w 0x238202ec4930e7d 0xac15a415f867a 0xe4396402b857e 0x1c9c1ca81ca8073) (w 0xdbc58a417f8072 0x25741b788488363 0x25740d888488397 0x38c21b41b1896a)) (q (w 0x29fa0f2c3d50a3a 0x79439b82350396 0x84435741cb8e5e 0x1cdc2ad85ad081a) (w 0x7961ea851d046a 0x96409c80130da1 0x125c0fb8a0b1322 0xf5428e87b50fb2)))) (q (q (q (w 0x7d40d8873683eb 0x1cbc0e581e50f5e 0x1e3c35f87b91236 0x1bac329863d0f16) (w 0xe429e86f70dda 0x4e4343417f82fe 0x5fe10f817e8363 0x128a0e5c0e9144d)) (q (w 0x281c083850b04d2 0xf5428e839504fe 0x5fe398817f0072 0x5fa0f2cb5b0415) (w 0x140456741f580d2 0xbac2c1420b8a16 0x253c105869a8463 0x5fc0fa8099072a))) (q (q (w 0x1d425f40398072 0x7d60b8812682ff 0x82e2aa82390b25 0x3c42f781f90369) (w 0x1f6c0888b230c22 0x22ec3d781d30142 0x4460cd863d11a6 0x916202838f06f9)) (q (w 0x2202135c39110a9 0x13e41be42dd877a 0xdb624b89da866f 0xdbe2a6819b09a9) (w 0x232a1e2c0211645 0x2102211c23b021a 0xf2452d44378b5a 0x1ce401c873a88df))))) (q (q (q (q (w 0xe3c14c837c88eb 0x100c4ee449b8806 0x284445d44a3871e 0x12fe2978af0895f) (w 0xcda265c3fd08dd 0x14bc122433789e6 0x13562038876848b 0x2a722aac3cf02bd)) (q (w 0x1e622b4c4c5054a 0x18722bbc4a10932 0x2e722c0ca0d1306 0x49a2c9c52f080a) (w 0x174e07f8467002e 0xdf2308c52912a1 0x1ea230ac5030a1e 0x236a30dc2350a9a))) (q (q (w 0x18ae43487071292 0x129a31dc02d0e75 0x1bf2253c6230d9e 0xdb42324645863e) (w 0x6ec0db80ed09d2 0x80440b436d8402 0x1a2e10082588ccb 0x1a362a687cb0b21)) (q (w 0x12fa1fbc7d707ed 0xecc2bc44bf880a 0x1156138845506c2 0x121edc3db14cd) (w 0x160cd80890116 0x14bc18983171581 0x2242fc469b81a6 0x1aae19a83548bf3)))) (q (q (q (w 0xc4c06646b18112 0x247a032c37f00ca 0x8e44cf40cd87a6 0xa5614a84788627) (w 0x235a23cc3b7137d 0x14e437687ed0f26 0x1aee27286dc8d6b 0x18aa137c5bd04dd)) (q (w 0xd442bc462b8932 0x144440385728d97 0xee42ba46cf892e 0x1b561c981a28da3) (w 0x134236cc19b1379 0x1b76244848302ee 0x19ea32cc6590529 0x1aee1aa88d50d76))) (q (q (w 0x23f410280ef16a5 0x1da61cc835e8dfb 0xd23bfc4030069 0x16b4237403587fa) (w 0x1e96568889e8f03 0x1e9e5cb84bb1009 0x13dc28282e90461 0x11062d884408463)) (q (w 0x1ea61cd85b115bd 0x272205fc03f017d 0x1e4c2ac429b8536 0x14844f8455990a2) (w 0x1f0e1de877a8f6b 0x3760e0879b01b9 0x229a3cdc5290f8d 0x13a449147cb91a6)))))) (q (q (q (q (q (w 0x234c38481b50f9f 0x126450586bd0d72 0xc4418a837e8d7b 0x14c4152890e8623) (w 0x51c09e87ee862b 0x51e0cd8664827b 0x7ae05e81eb0189 0x29d2332c97b03a5)) (q (w 0x1e4c1b647d18a2a 0xdb637b86ed11a6 0x110c3ba86a90c21 0xb24186829a8c23) (w 0x20aa14dc4830dba 0xaa2241c7e109b2 0x1a5c4ae40318062 0x1aa611a894c89b3))) (q (q (w 0xc4618880c90871 0x14fa32cc6590c39 0x25cc4e647758b6e 0x18f436188b88fab) (w 0xa6414f89ca8faf 0x1014135833709ea 0x9ae295838f0b62 0x127434381391415)) (q (w 0x1f7624689908fb3 0x229421347df8932 0x145c30047e5877a 0x1fae2d98ae68c03) (w 0x164438d87d70e29 0xdc27b85448faf 0x1ab43c140378a52 0x20e04181f28d5b)))) (q (q (q (w 0x16a205dc0b10175 0x1e7c2c241f3852e 0x161619282cc852f 0xa5e1868309052d) (w 0x14ac1c6833b06f9 0x1afc3dc879c8613 0x261c4e94783896a 0x1e7e2738bb08f3b)) (q (w 0x1fce20884170599 0x11da3fac0df10ad 0xcbc275837d051a 0x110c0bb84888fef) (w 0x13342688531053e 0x13363d08bb082ef 0x2cfa21bc405086d 0xa9c51847a18886))) (q (q (w 0xcfc0498366854f 0xd7a19fc52104fe 0x13cc3f9827b07c2 0xe2c150838306fe) (w 0x2d7a1b3c0a70676 0x25c3d5437f96b6 0xd9e51783670f57 0x294c4db807b0015)) (q (w 0xa9e05382a68ffb 0x1fca3ffc3e10fe5 0xec23ffc7ff02d2 0x1b2405c35f00fa) (w 0x15844e5405980b2 0x1da628b876880db 0x168c0f4817b1129 0x1ff44d941e98ab6))))) (q (q (q (q (w 0x1ff619d838d143a 0x20363c5879311b5 0x1f42408c44305f1 0x4740908489055e) (w 0x2fa08ec5290886 0x13417a40bf8652 0xd04342404d850e 0x1ca402a872a850f)) (q (w 0x14840b98460855f 0xccc1dc83a882e7 0x79e0f181e685eb 0x852058c0b101a1) (w 0x11ac30842158a26 0xea61ff87808667 0x842134c51b04d1 0xd0401a421187a6))) (q (q (w 0xa5e20a8296806b 0x1cca308c41b0d35 0x14a414d41c7838e 0x273c0a0881a8537) (w 0x2c0208087041e 0x20c427b84888283 0x62c106814101ba 0x45c1c2811f090e)) (q (w 0x104030821f0546 0x3760ec802d0016 0x24606e809108f5 0x244023806110b9) (w 0xbfc5504061805a 0xb5c4958163047a 0x1ebc19c8b61040a 0x28641aa809f15f2)))) (q (q (q (w 0x1e4c318878f092e 0x119431e88d30fda 0x1bdc37686eb04e2 0x14e440d8ab101da) (w 0x1c94223819b106a 0xcc402a873510ba 0x93c0308087005a 0x37602a87348123)) (q (w 0x3b42b686cf08c9 0x1c9407588351432 0x9c41d980dd10ba 0xb402a835706aa) (w 0x1e4c3f688510122 0x1cda048c33100c2 0x298c2a5854d0ce6 0xd143928aad0cd6))) (q (q (w 0xb424884930662 0x15404887350a72 0xdb2030c81500c2 0xb6432b409196fe) (w 0x2460488538823f 0x17cc2ac84971515 0x8043c9827106a2 0x144459b81ea8283)) (q (w 0x6600c81ea841b 0xb0a048c0910e4d 0x38c04e8137081a 0x111445187990e6e) (w 0x1c9c1008be90336 0x110c04880890116 0x234c31e833108d6 0x14e4375878f0dee))))))))) (q (q (q (q (q (q (q (q (w 0xd14223806101ba 0x186016885d005a 0x38c04383b3166d 0x9f440d83530962) (w 0x3f437f846304e2 0xd1439284430a46 0x1bb43f6802d0662 0x122c03080550a72)) (q (w 0x24605982cc80c3 0x8145b58143114d 0x1bb43c986f711a6 0xb0e2958a50841f) (w 0x7ac062814f003d 0x23ea00fc2e305c2 0xa0c23340c58a9a 0x14c422187f8829f))) (q (q (w 0x2fe02880be85af 0x23321a8c09314dd 0xe43a5435583ba 0x16dc26a435780aa) (w 0x83c29c43858722 0xaec14f80a8881b 0xb7c04d801b002a 0x604092401b80f6)) (q (w 0x2dcc58884dd01da 0x2a61ed89ba80f7 0x281a092c0b31505 0x7ca16fc33d078e) (w 0x1ef20f9c5610166 0x8942c5869f01ee 0x111614e82bc844b 0x70c0fb80ed1219)))) (q (q (q (w 0x1b8a0e1c4990382 0x197413b447b8c32 0x9de16886210bf6 0x153446181e70ae9) (w 0xe1c24085a883cf 0x12062ad85c685a3 0xefc21382d50ae1 0x122e11985ec85ab)) (q (w 0xe961d2801104f1 0x195a288c3ef0f99 0xb2c03645598022 0x2a61c780a880db) (w 0x11da165c4af0a75 0x86c39244af85fe 0xd43bf82cc8437 0x1ebc1198b94806b))) (q (q (w 0x183c30685f5011e 0x9322b6c00f01ea 0x25c3df4025804a 0x17d62a68882849b) (w 0x492307ca650015 0xb5455041258802 0x1e4c2a6840d1262 0x14e437a87fb0dda)) (q (w 0x25e4281808485ab 0x2160528093015e 0x288c27989c11099 0x2084042800b049a) (w 0x5b2042c38b0676 0x594260810d0d4e 0x257c0b6424d8476 0x8ec0b284c1021a))))) (q (q (q (q (w 0x103c05a830682db 0xf5c21a40b58ac2 0x7540b18290881b 0x5a20b1c19b0f62) (w 0x2940ba416987a6 0xa464a08b6a82eb 0x1caa21ac4970d69 0x19ce394863180c2)) (q (w 0x2a0b4c39502d1 0xd5c3ab4015802a 0x118c0aa815686af 0xe4c51c41558f0e) (w 0x11b6209846c82af 0x276a342c7b9158d 0x1f9c4ed44e989d2 0x1a9e08a8afe8d37))) (q (q (w 0x4ba2ecc5b30bb1 0xd4400546cf935e 0x80c31143519446 0x13a627481b68407) (w 0x27ea371c3e31365 0xa7c14d46ff8636 0x151c2cd829b8726 0xa7c01b84f7066e)) (q (w 0xc3a01bc9fd0726 0x23cc56387850046 0x1e4c581430f87de 0x286a3bfc4990f16) (w 0x16f42a44781909a 0x1543db87348f0f 0x144c2db8a468f7b 0x1e1e1c887868f7f)))) (q (q (q (w 0xb321aac51906a9 0x102c26847cd878e 0x39607284331202 0xd7a219c1df1199) (w 0x1f9e28b833b071a 0x131420d8a5d0b51 0x80450c47f98a52 0x16cc48980b6902f)) (q (w 0x176427b882903be 0x15ee0c4857a8bb3 0x9540c181110ad9 0x1ca240dc63d030e) (w 0x1be4047481d8c02 0x137a2fbc6170bee 0x206c2fb86db04da 0x127c3ca85f30e12))) (q (q (w 0x6d4007863d077e 0x8040cd88d3036e 0x9b42fb82c684db 0x3c31e83ed07d2) (w 0x66c46981b7036a 0x18f42fb426d8402 0x234c0db81b5001e 0x48a2fbc2010336)) (q (w 0x8bc0c081870092 0x194c12d825f0466 0x6d400780ed0c7a 0x48e0cd88d3036e) (w 0x2c021801f0099 0x7ac05e803d015e 0x7e1f08051041a 0x8b400f87f90599)))))) (q (q (q (q (q (w 0x35c40d85550d16 0x9b42bd871d0246 0x6d4394856708d6 0x6dc04381ad0ca6) (w 0x1c9c100819b11a6 0xaf200fc7370bb2 0xe7c02482bf0202 0xc8437d87c50e3a)) (q (w 0x14cc2fb801f0636 0x1cdc2ec872708d6 0xf3c1d8401f8e52 0x3f419e8a170102) (w 0x118c0b9859b0b32 0x1cbc22183330ca2 0x145c39b84970932 0xaf201ec81d0e52))) (q (q (w 0x13615d8487018e 0xd441518041022e 0x57c39485170766 0x1c3401e85f30766) (w 0xe641aa8725003e 0x1ca42c385d90e4e 0x180421985c2803f 0x17d201ec5170732)) (q (w 0x28404f88d30aee 0x1ab438d819b0402 0x219c11a8a5f0e4a 0x107429485c30e4e) (w 0x27e39b83ef0ace 0x200c4668b6f0f89 0x1c9438982010fda 0x12cc13880fd0b1e)))) (q (q (q (w 0x110c4fb85df08c6 0x12642b7872f0a2a 0x15341f78533092e 0xd4c008830e817b) (w 0x1e3c3dc88090672 0x15c4063c7010e0e 0x1ca419883bd0c0a 0xfbc2b3841d007a)) (q (w 0x2f401ec7370a9a 0x7c04f40bd8e6e 0x27e3cd8728803f 0x2a080c15d0221) (w 0x25e371819f012e 0x2c84395833b054e 0x1f52034c72900d2 0x145c3c081238832))) (q (q (w 0x170c394833b1496 0x1ca43958b210b4e 0x7740ef8069083a 0x77c0348735003e) (w 0x12cc5d8401f83ba 0x1c0408487b9090a 0x1a62a68843110a 0x96c12c881b0369)) (q (w 0x5760cd865311a6 0x2094334849f1635 0x1c6c278896d0ae6 0x11ac197815d0e1a) (w 0x8d41b7854d0336 0xf5c1b1415d8402 0x8d41b7808702ba 0x1f320aec7250402))))) (q (q (q (q (w 0xcec18a89b31492 0xdbc043815d0e56 0x1cd439b8201046a 0xe5c3f185b70b62) (w 0x1c9428b801f0e5a 0x14cc40181dd0e52 0x175200fc09f0a52 0x1f6c34880a1001e)) (q (w 0x75457c81b5036e 0x66c31e88d31176 0x1c042698684813f 0xf405e85750fca) (w 0x176439b854d07de 0x85439a83bd0e56 0xef4063403d803e 0x2f61f786050662))) (q (q (w 0xf601e826f0e59 0x192c38980630221 0xcc40cd8a6309e2 0x18e11a854d0402) (w 0x112c224869b114d 0x18e100854d00c6 0x6bc2cf86d30881 0x11ac29985b10f92)) (q (w 0x1cdc0318006818f 0x1c9400f846b018e 0x1212031c72d0e56 0x6408d82ab01ca) (w 0x177c23186dd02aa 0x8340e68083023a 0x249c03483b301c6 0x14a439785150886)))) (q (q (q (w 0x66c2b3803d0692 0x1c9404387370402 0xdba00cc39b003e 0x80439b8019046a) (w 0x19d439740198e4a 0x14a403180190b62 0x1f241aa40198e5a 0xf439385330032)) (q (w 0x18e15787348033 0x6600f83490032 0x6e4002c0210009 0x18f44698a7f118a) (w 0xeaa041c19b046a 0x2d543db40c783fe 0x1c4c10087ed0d2a 0xef41988a5f101e))) (q (q (w 0x3643b6871c81cb 0xa34158847f0256 0x45434786a707ce 0xd540ee82250266) (w 0x1cdc19883bd0a32 0x1cd401e872701ca 0x6400f8349055e 0x114c1a941118e56)) (q (w 0x1c1c4698809036a 0x80424c85f30e1a 0x18f43c788a2823b 0x22620aac70d0e02) (w 0x127c3118b430216 0x5544c185f30942 0x1b3433185cd0142 0x22c08e84950d92))))))) (q (q (q (q (q (q (w 0x66c10085d10112 0x11ac29981110e4a 0xcc401e8727000e 0xabc39a83bd0e56) (w 0x1e00c801f0692 0x18dc53f40198586 0xe0c1f3809d0b2a 0x165201ec23506fa)) (q (w 0x20c38d410b8842 0xde435388bc8223 0x156c0d181e90afe 0x55628985290b56) (w 0x142c0aec4b30079 0x8a408a893f1672 0x57e14f88bd042e 0xb9406183ad0599))) (q (q (w 0x2a5456b801b0616 0x142c2c1880106fa 0xe4c0af829b0a0a 0x1c941a48529053e) (w 0x55439b85130032 0xecc00f83bd0e6a 0xb3200dc447000e 0x35c34040c387a2)) (q (w 0x2bc3c680cb01da 0xf4400582cd014a 0x5ec0be84c90ba6 0x7dc45e811502e2) (w 0x4fa065c7a10886 0x1e342c180ed0222 0x30c22182350952 0x32c1b584d1022a)))) (q (q (q (w 0x4ba065c19b046a 0x18f4324871b0216 0x242408488c50f22 0x32c17b82a50c4a) (w 0x6c39789f70966 0x144c0aa8737046a 0xef41dd83b50e6a 0x643928007003e)) (q (w 0x10f4444401b8766 0x1e4c531820d12da 0x231443f863501ae 0x66c12781090236) (w 0x8d41b780870a9a 0x2312065c7250402 0x60c31e8a7f078a 0x1cbc491861b0e1a))) (q (q (w 0x22c1a680cb05ae 0x11ac466836f0112 0xe443df83b3003e 0x15343928201000e) (w 0x1e4c4b640cb846a 0x24fc08488c50c6a 0x32c27b85150e5e 0xe443df87350402)) (q (w 0x1c9400d872d000e 0x110439b40cb8032 0x1cb41c880cb0217 0x6e1d980070036) (w 0x24d2065c26b000d 0xd3c12c8bb109ae 0x19c439786530f72 0x110c38687010e0e))))) (q (q (q (q (w 0x8d40348843087a 0x14a406587370a9a 0x80400f85d10336 0x1a600d80190e4a) (w 0x1c3431e800514fd 0x80411a8a971086 0x74c00281d08197 0x44631e80058336)) (q (w 0x6c10085d10e1a 0x1c1b580190e4a 0x177c42f411b803e 0x44433f835304e2) (w 0x17cc2ba849709ce 0x6c10085d10236 0x1c1b580190e4a 0x8dc397411b803e))) (q (q (w 0x15d424b849909ce 0x80433f870d0be6 0x1cbc28a89f0825f 0x136a09fc4970932) (w 0x1f44397811d0dfe 0x16a4259835304e2 0x1064294854b09ce 0x1c2436d87071012)) (q (w 0x6d4076813f0be6 0x8b40cd812f11a6 0x174406587370236 0x7c003836b0402) (w 0x1c9400d80690e5a 0x114091411d8032 0xfe41c981570e3a 0x48e003827108a6)))) (q (q (q (w 0xfec12a830509bd 0x268c37d8797085a 0x1a4431186930246 0x202411782330fb6) (w 0x1fec38486db0e0e 0x3b409f85f30e16 0x66c09788d3036a 0x174406587370236)) (q (w 0x7c003836b0402 0x1c9400d80690e5a 0x28f2034c11d0032 0xbac065c4b1026e) (w 0x145422187d108c6 0x6d407680690e5e 0x8cc117812f11a6 0x8042e8808b0236))) (q (q (w 0x1c9400f819b0ace 0x2802034c01b0032 0x144c207828703da 0x1ecc17485de8237) (w 0x98c08d82cd0952 0x110c00385290ca2 0x6a450b411b9022 0x1e7c1a9411d8abe)) (q (w 0x12cc041867f0e36 0xd0c08e88cf090a 0x177c07682711336 0xdac29484a90f1a) (w 0x6c00f80190e4a 0x204400387a10886 0x1a439a811b0e6e 0x1fc1f380d48247)))))) (q (q (q (q (q (w 0x1c6c14385950102 0x13242598083059a 0x4d4242817b02fa 0x2c1a1811d119e) (w 0x7c29480ed01fe 0x110c289872506d6 0x8d440880070f42 0xb5a03fc11b0e6e)) (q (w 0x20441a1811d119e 0x4d40fa84848103 0x27dc3964083919e 0x22f45d886670966) (w 0x1fb438d835309ce 0x42446286350c7a 0x20c099855f03ae 0x9c4040800b002e))) (q (q (w 0x1cdc091807f0fa2 0x110c3d088110236 0x1c9400f80070a52 0x1a439a801b0032) (w 0x1fe1c887be802f 0xa7c1c9815d090d 0x1b5439a40818a52 0x1a82041c00700d2)) (q (w 0x231406ac09d0212 0x21bc0a8411b94fe 0xaf40408325022a 0xe4c024850b1302) (w 0x155c38e829f0536 0x5c0418737046a 0x64392801f0692 0x1cd403f872d0036)))) (q (q (q (w 0xda00bc00700d2 0x200c00f8349124e 0x1c9c3c3872d0a66 0x1c1c98007002e) (w 0x8d4119844e800f 0xef405e80c4802f 0x203422a877e8033 0x251a00dc7930932)) (q (w 0x22b44ed401f8052 0xde2d581e88053 0x132034caa7138d 0x1f82013c0270066) (w 0xce1f5866d0976 0x13639c80550e75 0xfa41db854f0f2d 0x20625d883c80ff))) (q (q (w 0xca041c1f90d11 0x1c3401440338df6 0x6d431688d30d72 0x130c36940298402) (w 0x38c1cd85b10f52 0x12fc14b8310817b 0x25b208ec405086e 0x4be5be81238f76)) (q (w 0x2ddc5e080f104ed 0x282c211870f0fba 0x1e2c25a849912ba 0x1c5c36d87150d86) (w 0x1c4c3c9854d11fa 0x104154413396fa 0xb3413e82b5057e 0x101c2058401154e))))) (q (q (q (q (w 0x9bc003839b0e7e 0x4ce2468132827f 0x1d0439a83e7027e 0x2f41378747000e) (w 0x7dc0768b62827f 0x1cfc24c812f1416 0x14640ee861f0a8a 0x1c4c3c5813f0e4a)) (q (w 0x1c3a0874716fa 0x9bc39a83e7017a 0x24645a5413f8736 0x8d424c86a91416) (w 0x5465be87130f16 0x1cc40ee83e70e6e 0x1c392861f0e5e 0x48c4124155817a))) (q (q (w 0x203436581b68247 0x15020abc8510f26 0x57626e84e305a6 0x48e10081230e6d) (w 0x14cc3b78515038d 0x4fc0aa81230736 0x48e05e83e70e6a 0x48c0afc89d0e61)) (q (w 0x1cd4003813f02aa 0x5e403d412382b6 0x10fc0a8805307e6 0xddc21189450212) (w 0x1c4c3c58697091a 0x12d45d887170db6 0x1c940ee80538a9a 0xa34184872b113a)))) (q (q (q (w 0x1c398872f09b2 0x2274392407b8246 0x1c398807b0c3e 0x8440f082cc80f7) (w 0x1cd42db83d508de 0x1ee1cd812300f6 0x16dc29f852b055d 0x14c39541238a26)) (q (w 0x77430f82c30e5e 0x1c398889d0e4a 0xe6c03d81230e6a 0x24d2029c26f0e4e) (w 0x1cda03dc43f091a 0x55a029c0bd00a6 0x2f624c87930f9e 0x48e1ed81cd0599))) (q (q (w 0x4fe1a180a50701 0x1dd20a8c9c70015 0x8d434441558a26 0x228446241578336) (w 0xcc41de835282b7 0x5ce117848a82e3 0xd8a0bdc52f00d9 0x15741e6851d1016)) (q (w 0x1c6c363891c82fb 0x6a610c8724833f 0x1b20d7c1db0e49 0x1b6003852707fe) (w 0x6aa0e3c88d16f9 0x6ae10c81a5047e 0x75e13a80f11485 0x109a0edca050d5d)))))))) (q (q (q (q (q (q (q (w 0x1b9a0eec31d07da 0x2942e541e18f3a 0x7a607082470832 0x7ae24e891508b1) (w 0x1bac31e87b90999 0x1c920f6c2350dee 0x70c39240998132 0x7d610085d08387)) (q (w 0x83618f849f0f29 0x84647f85070bf9 0x2d4a0d3c1a70e49 0x4f412f89db0272) (w 0x88c392421583fe 0x3de07b8724842f 0x1c920dfc1bf0e49 0x71439241c18382))) (q (q (w 0x6f60de8724838b 0x1c9204dc1ad0135 0x14643924095812a 0x88e28f87248433) (w 0x1c92112c5250e49 0x76439242298a46 0x3ee07d872483b3 0x1c920d2c1a50e49)) (q (w 0x40c39240fd81fa 0x89e11387248207 0x1c92109c2130e49 0x24ec3924237926e) (w 0x98e3888724847f 0x1c92136c5090e49 0x2d8c392426f948a 0xa5e2c5872484ef)))) (q (q (q (w 0x1c9214dc45f0e49 0x6b40394105820a 0x6b634f872480e7 0x2bba0d5c1ab0e49) (w 0x1d2a13ac27510e2 0x53a152c74d000e 0x1ee43d342a78886 0xaa637986db0dd6)) (q (w 0x1bb4045895b0375 0x2dea155c6f711a6 0x13745ba81e312ea 0x1bb43c98291167a) (w 0x201434686f30db6 0x14dc5c386eb0f72 0x12042d242918a9a 0x18aa158c52d0b52))) (q (q (w 0x1d5a15ac72f10ba 0x472152c2a500aa 0x4762c985ad071e 0xb0e109890b052d) (w 0x5ea169c2630c1d 0x101421c8aa7075e 0x241c552843a82f7 0xba6251838f0da6)) (q (w 0x80a11fc23f08cd 0x3bc35e41fb83f6 0xefc1064203840a 0xcec1c588fe841b) (w 0x21443c984e8860b 0xc3e24c82908617 0x183a188c3270711 0xc56049838f1446))))) (q (q (q (q (w 0x2c14283fd0599 0x126c27a83610502 0xc541b184f3006a 0xd61c783110676) (w 0xf4c1e381750599 0x2c3c00a4175806a 0x183a00ac35d056e 0xcdc00a83650502)) (q (w 0xb3455389bb0806 0xf4c1e3833b071e 0x26ea00ac175006a 0x2e3a01ac3c907b2) (w 0x12d431c87d70d8a 0x11a20bac235118a 0x234c08888a702e6 0x50433b42818116))) (q (q (w 0x5061de81f50402 0x59e0b3816b0595 0x15e42a884991479 0x5ae3c98881155e) (w 0xb32142c325111d 0xa8c15c42b7867a 0xc5627f89a08623 0xecc58e43278836)) (q (w 0x24e0498a728667 0xdc2142c03f0509 0xa3c3c786bf11ee 0x71219ec3ed096e) (w 0x2a9c21841038206 0xde2938036869b 0x61c0da814309b9 0x16dc33a418783fe)))) (q (q (q (w 0x4440db43558a56 0xd8e2028a2486bb 0xd962b083410249 0x229a0a0c1411029) (w 0x198414a436f8272 0x267c2c885ef09ca 0x22ec01087b0852b 0x1bb455782808043)) (q (w 0x7d429c819b0dee 0x39406e43718402 0x139c56187f681cb 0x21c0e24379896a) (w 0x6ae2af81aa8707 0x9d21c4caa70e05 0xea41a642758116 0xe7e1c784050b5a))) (q (q (w 0x1cca1d4c4ef0a75 0xabc01c83ab80a6 0x128c1ce43ad8e56 0xeb45eb838f0996) (w 0x184a1cec5bb083a 0xe0cd800300ea 0x1d62be886b0afd 0x1e443dc877d1175)) (q (w 0x1b4c1b143ad8476 0x17ec37d82f70e5a 0x6240c1871d0c46 0xd8e2a084dd09b6) (w 0x10d21dbc54f0da1 0x1142528465010e 0xef435a40458506 0xf1e2598a2c878b)))))) (q (q (q (q (q (w 0xf263a880550eb9 0x206429c84e70ddd 0x91614f8244879b 0xf5638f80550e41) (w 0xf664768b350b51 0x1d9a0b8c17101b9 0x2f721f9c5bd0b66 0x2540e243fb87ea)) (q (w 0x18f408088ba87fb 0x78e0f1899e8203 0xcec530817d1375 0x3c0bf417d8542) (w 0xa8650a802102ff 0xb32200c0d90e59 0xe0a201c40f082a 0x1fb433b835b03ee))) (q (q (w 0x16c40364383877a 0xa961ab82a480db 0xdda1abc4010e39 0x37c05f4377891a) (w 0x3361ca80cc817f 0xda0bdc38f02f5 0x6406e40378a26 0x84629782108033)) (q (w 0x108a11fc229047d 0x22c0eb44018982 0xac600382b083af 0xc2a040c4bd0101) (w 0x104c0f9430b8402 0xb4629682d083e7 0x119a161c0df0585 0x1bda205c22901fa)))) (q (q (q (w 0x12415f440f8f96 0x92c26382b0882b 0xe1c15683808497 0xac60ef8542855b) (w 0x1cc21c0c5130b72 0x407a4423800e 0x175c2f680a30c16 0x6e41d381f903fe)) (q (w 0x140e9810f036e 0x234c31e819b03a2 0x28e1de85f28003 0x6de132842f04cd) (w 0x6e639a80390e51 0x54207ac00f01e9 0x110c0bb830d003e 0x7e14f85310b42))) (q (q (w 0x2d20a8c84d1445 0xc140a889d7079e 0xa8c08b8486816b 0xa8e319854484cf) (w 0x1b821e7c1df0a89 0xde635f87b906f2 0x1ee4424899d0f05 0xa8e10c82a2885b)) (q (w 0x46609681190251 0x1ebc4e881010119 0x8cc0cd802104b2 0x86469863d0ca6) (w 0x23600980111071 0x4061ba82ff06e5 0x24f2119c40f0a75 0xe7c01a838f0192))))) (q (q (q (q (w 0x103201ac17b0b26 0xffc16640c9872a 0x32606680c90812 0x3e4027819302b1) (w 0x5340a9812c819b 0x53631d873881f3 0xdc203cc079058d 0x7120a9c965077a)) (q (w 0x6b4005819901f6 0x98c04e80a703a6 0x12c021806a83a7 0x29c270800b0636) (w 0x16a442b84b3099e 0x35c297822d04aa 0x4e414040438832 0x234c4538a190c8e))) (q (q (w 0x12e01685390dee 0x1ae308846d0599 0x1bb401681530e69 0x224c0b140d78a7a) (w 0x14402d82cc8273 0xa5a02cc05900de 0x6a413281910316 0x16e12381d901c2)) (q (w 0x262a12cc1890c11 0x10fc3ce898d05da 0xd8a17fc19b0cf2 0x23413a883b094e) (w 0x2d7430e860d05fe 0x194c50c85cf03f2 0x1b6c37586bf0fda 0x1bb40a988d30de6)))) (q (q (q (w 0x18f40cd89d106d6 0x1bd43fd89670dee 0x2743fa42758a72 0x61c12c81630e3a) (w 0x8b411789710966 0xdac044808b000a 0x1064398819b0a5e 0xcd419686aa86c7)) (q (w 0xcb60008b0d087e 0xe9c5ae82530bae 0x156c1b18a1904ea 0x161c39880d713a2) (w 0x234c31e819b06d6 0x1b6c37687ed0dee 0x1c9c1a285390de6 0x16b401a40d78e5a))) (q (q (w 0x38c1b28388806b 0xaac0b582758766 0x1cd44e88201028e 0x1bb401a863d0e62) (w 0xd1429e86f70336 0xd6394872701ae 0x97421f879d0ba9 0x524044819b0096)) (q (w 0x1a4409c82808097 0x22437586bf0c7a 0x35e37b8111045e 0x9c41a984eb03c1) (w 0x109418f83d91266 0x12dc3aa84e307ca 0x61c3ed81430966 0x36412a83d501ae))))))) (q (w 0x1cd4116855b0096 0x8cc0a9811101da 0x18f4329819b0292 0x1bcc36d86eb0d7e) (w 0x1bb43f686f711a6 0x12e29c82ab005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8782538404255584795093903052546094),(1,767559398126407667122530590739),(2,11437368682001281228821),(3,2040039),(4,1040455223477985427),(10,15101255893),(11,33551454981413505637761068),(12,572012684523528277),(13,1032507282617245916112880443452),(15,9371986446866953461906),(16,15975272216738207801391),(18,846844682090599986999861616644),(19,8523377665533124206727),(20,309517654655852330344134361124),(21,118761216049287),(22,66527433515093),(23,113260906021007),(24,1035945575865442447),(25,1010278760398922045975186358304),(26,77077507471096997284356149),(27,1148557009912316124),(28,139102516093015),(30,4990007617582793537149608980389941),(33,500938018321158980727675018537841927381025),(34,567026109301463194553769754709),(37,347123575408414928131775244478049107279925),(38,1139528367697559616),(41,2040033),(42,16979255381),(43,762601591975086493424551100422),(44,65894131807253458274287751),(45,17114341428),(46,1026926276277772352),(48,123703179010133),(49,14363033724),(50,549710667369788644338594611334),(52,1013429777422925957),(53,9408807863674694008982),(54,140204444491995),(57,139095066730549),(58,77380587633871626777886892),(59,66527366406229),(60,3320765255824458596401),(61,37782732347150490340433973),(62,108312298430598),(63,4612172460519565484112),(64,4686036005705858367546),(65,19647332230744382502076436),(66,14899929301),(70,169329421623301),(72,13826097307),(73,125908578640019),(74,10000310324),(75,9335174016365934321798),(76,14295408692),(77,954845044417790005),(79,130869946607435403227471910),(81,114852565035850290759737397),(84,8302034752147771941024),(86,1396198906136109109),(88,999903583431557262),(90,1148538315999994069),(91,140750441906360),(92,134155922612357),(93,846779545021481100),(94,126035128849273411139502133),(95,13758505095),(96,923346238124064922),(97,139102651007180),(98,1711437685778587740),(99,314470320990737138361597116469),(100,1153061707440627872),(101,623993416181365799252918575108),(102,1062975418758701201),(106,8523395679381876957207),(110,8322211925),(114,572010484829167681),(122,1315106069726666773),(123,11611185204),(124,130304477339784),(125,11074052148),(126,15369281588),(128,1540278906820091926),(129,73752924452052736723288116),(130,125909249073204),(131,1139531116745236676),(133,1121520017039097982),(140,1035929080371937414),(141,767592648014341266779396382773),(142,1148557008637272279),(143,4021840605965778468868),(145,8302034753247485034656),(146,137454054760658),(151,4686036001307275018300),(152,220455974060076),(153,4686036001307275018293),(158,544995482657988640),(159,1108007568621101203),(160,69215615403944834570395701),(162,1135033010111971461),(163,563016478237302820),(164,544992733543440404),(166,7896161332229927927872),(167,1099004218327728261),(168,118761551675525),(170,1139547611433017560),(171,4685765761686911057940),(173,314470019275912685749587583014),(174,7464194160628172116295756655493164),(175,1035897741672718389),(176,463918595878305799),(177,767553956336851874659996680196),(178,170427658133519),(179,544996584786927663),(180,123709353992340),(181,69288544881098493348675106536404852740),(182,128462463042712374295805999),(184,1531277205459083332),(185,213859374194732),(186,4685941425712683982886),(187,1144045712361316558),(188,572017632392921147),(189,1153061707440644256),(190,9335052419175995318471),(191,378322711207911430),(199,106115355779217),(202,1720444883154198590),(207,15938558894019246080062),(209,140204713124056),(210,12550823988),(211,12013690932),(212,12953559092),(213,139101174456372),(214,10000318516),(215,136902151184436),(216,111225861422535541751390245),(219,68010084109550075327742128),(220,68177841807444),(222,846777896022474804),(223,9002857885867223318580),(224,9002857885867223187508),(225,4949363559028124375487693542096948),(226,9002857882567748780084),(227,38388006922706997926920272),(229,1013431976714764433),(230,1013430876934627488),(233,93700753999619015412531252),(235,31435797993682744155455493),(236,12953526324),(237,5192923331761572758882568539619532),(238,1585320401323089999),(241,1720444884026368059),(242,7220844859465535438902946792112174),(243,940872817863762158181337694254),(244,140202162528403),(245,111234309981779505667915821),(246,1697926885889548310),(247,76774980764684476340158606),(248,140202229817479),(249,9408947489558740058272),(250,4612100396326712680468),(253,1842040971433844782),(257,563006585048571949),(260,4575080794195117850668),(261,210015244501051),(262,563003284903133216),(263,1697926886896082989),(264,1148536666665377967),(265,12685000756),(266,7708108024104677745792057365340192),(267,12684992564),(268,16712114228),(269,139101174472756),(270,6494042131851214160008),(271,126459139006569),(273,16980549684),(274,16443416628),(275,16980090932),(276,16443547700),(277,1148553160883421371),(280,1139535514053419196),(281,544992733543440420),(283,1022420481855488052),(286,4648867771589669011500),(287,8449491592452016078900),(288,26297199087456976604872748),(289,12953575596),(290,1148544913673740498),(292,17114325164),(293,9408879932265995960495),(294,1052357243690982083009507115055),(300,13577299091390355480593),(305,14429610036),(307,15973802119),(308,139103590695117),(309,140204444491991),(310,140754468642868),(311,140204444229684),(314,140202833797213),(315,1112492474402897972),(322,972891332120027271),(323,76473634987712128990503090),(324,127008962683013),(328,4686036011203483762792),(330,520010942184143745065625499635463871643692),(331,140199410892852),(333,139102516609076),(336,93696215510536055867875349),(337,136905708208180),(338,1139537163924963430),(339,1099005318040682629),(340,13909417057456134676528),(342,9076798001593970106518),(343,16980295892),(344,1153058410180829377),(346,1026889442637938748),(347,117112150016204),(353,9408830365177337749556),(354,9224227824150016016556),(355,224306412503116),(357,544992733677658150),(360,5172633488774476053746941877870742),(361,123709487611956),(362,2576175541247426891920736757858357),(363,127008962699430),(366,4612235524108890841148),(367,125909182669013),(372,140752589611168),(374,1837521980522930254),(376,9335151509363719110844),(377,4685936917165254262831),(378,15385147559110341468186),(380,139103590695085),(382,1657384043480211504),(383,20490654861345377419157897214870080937263666796939269304909828),(384,314465182133603519358027694100),(385,1026943868463816800),(386,140202162692303),(387,118210855846020),(388,1121518367436087494),(389,15385147566805177770004),(391,4686036011203483730021),(392,1040445876286324871),(393,210015244632123),(394,1148548762098712766),(396,140203236384913),(401,15090976935049859096580),(403,1148548762098589886),(406,178146811242696973248154949014440538614007957303172851740872917012),(409,1022434226556010589),(411,1103503968993730758),(412,188022797295635),(414,15237479035876695269455),(415,125908847075475),(418,15436030057),(419,140203236122769),(422,9445746397716005208280),(424,1098999269854716038),(426,1139547610292166871),(427,123154966519841),(430,1072149164482472465244350750770),(432,990910679573102740),(434,140202833830103),(435,15369691349),(436,9261364524272049627284),(438,113949707990238809494560788),(439,1387141674136117293),(443,1612345298226176079),(444,68626385290013861669694386643634241586),(447,59152755433121044986934893002354892804),(448,139104932782273),(449,8458368973265167900270615006314548),(450,139104932864215),(452,1013430877068910752),(462,16980385985),(464,69277554573364),(465,932333093527847048),(466,841897153395224078634550132805),(467,1819489987679658030),(468,544992733073539092),(469,1843320),(470,1860056473280094255),(471,127008694296791),(475,1711436583985127484),(481,13577299091387939422253),(482,4612231013362437890068),(483,127008761372783),(484,1144053407936053374),(486,4612231013362102345796),(487,1121531563521802433),(488,16980336855),(492,9408965512754617745598),(493,1013431976446238880),(495,1657381842846064677),(498,139103590523025),(501,1783495277937418316),(505,1157562006384918624),(507,3542202753600629358668),(508,13577290084191100739601),(509,314465787703444086729705250860),(510,9002857882567748657204),(512,4686022491058282995759),(513,140202699579596),(517,125909249589300),(522,118761216049297),(529,2039910),(534,1022603762376758858507292041278),(546,972891882613964935),(550,1153060608063275196),(555,13134550210374361784388),(558,626473226486808366750536974510),(562,129757741613220),(568,66524815941664),(570,9335016377178527531072),(572,1711436585126076507),(573,3320792278522472734724),(577,314470019312779148450951839776),(579,130857387475110),(595,37480722248663321169739820),(598,1139541012484047021),(599,108202919607636519910367311),(604,1612345848116297775),(615,16040902799),(618,1153060607929024727),(637,1720444883556851799),(648,4686036011202611175489),(672,4095641104608263618604),(675,140754200232120),(676,140754200232129),(682,17114554581),(684,3689691126248151072774),(689,1099004218327990309),(690,76171329678278180971454628),(692,1148544913740849359),(694,767553050712537943098066771989),(704,980563370873363775201135149088),(706,119860794851473),(708,8486475169086804394118),(715,1148538315932745878),(720,130857387729111),(723,140754200223957),(727,218258896773124),(740,213856219611140),(746,222652312633348),(747,3318039),(749,126035128849273411945013316),(750,15385147558008749203476),(752,8191210148325296963726),(753,1445714860993806384),(754,1540282755446382662),(756,3547409),(757,1297090024432992289),(758,213858904293420),(761,14020088505352482988085),(764,1787975784867209222),(765,3320765255823988736044),(766,1148555360443424943),(770,4686035998007800537108),(774,3252517),(776,9408807865323961450646),(778,999917878962077875),(780,213861052039244),(782,217707194990636),(784,222105241501740),(785,224854020571180),(786,222657145061452),(788,1873533183275270176),(791,15790975927630359339028),(792,123709420413013),(793,16711622708),(795,3137847),(798,3547447),(799,2361457992901419450412),(801,932340241360101512),(802,13577299091390624178253),(806,4464580475937247166496),(809,3547457),(810,3252549),(811,3689691126247949647876),(812,59485184133954048623355364925325557804),(813,1783494178157273166),(814,3318085),(818,93696399887904250458898454),(821,224307217989731),(822,217709342736460),(823,1441205211435089937),(824,1896082519909613618),(825,123709421158521),(827,15385147560759206117436),(830,15385147574503101579341),(835,13577375661930608123952),(838,4686036011203483729982),(840,222105711403052),(844,61151627840759842286352380471760658497),(846,762589200042650530362150666244),(850,4464580493531446640672),(856,1531274456545533971),(859,3449189),(861,2535568626940742411793932958859284),(863,3383655),(865,3449191),(871,792320012116512374461794000928),(876,4611978786491584479254),(877,3481969),(878,9372054001961546662086),(879,3023169),(880,1860053722890649650),(882,126035128849273411945013284),(883,3136320334185749331972),(884,1657421977034227792),(888,15384967400829514850324),(893,224306882363473),(894,14020912673430744506413),(898,9298190449627622637732),(908,6896328780477671077391603794493444),(946,1157562001754161216),(948,1121517267790217412),(955,1157494381789249600),(962,1540282755446382614),(963,136904298913985),(964,14610109568643242491937),(965,3416421),(967,3383639),(968,3383607),(969,3416445),(972,762601289559132622183368638470),(974,108210298305266003730644999),(977,38387896242240905932324934),(978,9298258017367942111428),(981,14295408774),(982,125909249728676),(984,170428463489046),(986,1062976521022120100),(988,3383679),(990,1531277205459083284),(992,4686036001307275001936),(993,9372080965826292457557),(994,14563606612),(995,136905708183736),(996,14563606624),(1001,563000535318634528),(1004,111234310058350045316292653),(1005,11363649248705133297709),(1007,1603350193733673028),(1008,38387453493361538668937248),(1011,1121517267924459716),(1012,119687382821052574121762885),(1013,1148554808607121592),(1014,3416405),(1015,544971293066657824),(1016,544988887534764064),(1017,14967038156),(1021,3514721),(1022,1121518367771648213),(1023,1004421478589571220),(1025,12416122944),(1027,990879888884990013),(1033,9003002018649834406093),(1035,1387177409069359124),(1036,544986138151632964),(1040,122060287959175),(1045,38387453479834795660148768),(1046,38387896273750158727315488),(1047,2629943),(1052,169328347742228),(1053,1531277205727518788),(1054,4612176960270029504558),(1055,140754200477909),(1059,139105066664108),(1060,1720444883556876350),(1062,14832804046),(1064,3416373),(1067,631424986976103888759909777558),(1068,1108004270019068039),(1069,118761551667347),(1070,15301812329),(1073,3514709),(1074,138544975421525),(1078,4575080794195117850661),(1079,16980353230),(1081,1148554810553540792),(1082,140204712845505),(1084,12415664180),(1091,1396185707835703334),(1093,15839568005),(1096,3449175),(1102,572025879065534517),(1103,9298258017367942070468),(1107,169328817643556),(1108,3689754181594427990020),(1114,15385147564608570695757),(1115,76473634987712128386293907),(1118,16980091054),(1121,1711437685778645084),(1122,1396185707835727910),(1123,140750441873584),(1128,7748358370276404903086424935211057),(1129,3547445),(1130,37783433354950489835978772),(1132,15200680126069894455316),(1134,3984965147614998175761),(1136,140202498285778),(1140,7121298997547969544253),(1146,170427859386390),(1149,1711436586065633372),(1153,1720444884832018526),(1154,38387453524886736060530736),(1161,12953559214),(1169,1711436586065633340),(1170,1121531562515169464),(1177,135805055565988),(1182,9408852906269715513494),(1195,9445881518899099713708),(1196,1139529467276443853),(1198,1612358492500041798),(1200,936845490254913669),(1202,126035128835760413234176053),(1203,1585320400853245984),(1204,37782363340203724858834988),(1206,1711437685778587708),(1207,1711436584052031547),(1208,9408965508355497582782),(1211,9799016582),(1217,1711436584052072507),(1218,1004420927289540672),(1220,563016480653590596),(1222,886471457437845056170932953120),(1223,1135029716073300092),(1228,13208337187768912502791),(1237,77380661402830224773333190),(1239,1824027674583752780),(1240,1004420928631717972),(1245,119861197504711),(1249,972891332254245000),(1253,77380661420849021262217422),(1256,1396172513696170031),(1258,13208337187768711651407),(1267,1914090321751965744),(1270,107761266991175),(1276,1720444882952806479),(1279,1153061707239137464),(1285,1603340847884836900),(1300,140203236540623),(1302,130857387704535),(1312,129757741752484),(1318,136903627808903),(1323,9076798001593970114695),(1324,1153058410315161816),(1330,15101255815),(1332,572025880273805374),(1336,13208413752811003355174),(1337,1031443076219043987),(1340,1441221704109490224),(1342,1396185707835703318),(1346,7674768869354546274440),(1351,170434436153382),(1353,9335065929974743187652),(1361,1842018980395655174),(1363,15101280465),(1367,15385147558008279416877),(1368,1697904893777821703),(1374,61151627840759842286248788334012276753),(1375,136905573982392),(1378,14093884498193163231319),(1379,14093884498193632993367),(1380,1531292598890307652),(1396,140754200223937),(1397,4612122914324849532948),(1398,136904567349432),(1419,3763487110841554223108),(1422,1022438075987951764),(1427,7896165820435117408342),(1432,14093884489946423287870),(1437,13577299093589848744015),(1441,1783478785128718412),(1452,1315079681447600149),(1453,13134550210374361653293),(1454,1842007985816510510),(1456,1711436585126027349),(1462,140204444393656),(1467,1711436585125765173),(1470,1720444885033345118),(1474,3763397025106856566790),(1475,13909408048608015351885),(1483,1657381843852976176),(1488,13577366645383625285680),(1489,115465033918169381509677135),(1495,1711436585125814331),(1496,1720444884832075841),(1499,11363649248705133256724),(1501,115460939060763134205345854),(1503,1860040527677202491),(1505,123324527485173324740878398),(1507,7305658333200229924999),(1512,1860055372158091323),(1519,626473226745166383066574487700),(1524,1697904893777846279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x129c41d815d06b5 0x20e417f80f1011a 0x1afc37687ed11a6 0x183437986db0dd6) (w 0x18f40cd89d10c3a 0x1bd43fd89670dee 0x20ec2a040d78a72 0x43c011827908fa)) (q (w 0x22c2fc81631332 0x94400040238112 0x20e417f80d701e2 0x1fb446989670046) (w 0x1fec37586bf0dda 0x2d74100802d0dea 0x187430683a70cba 0x1bdc31e819b13a2))) (q (q (w 0x8e0fc81ff0a72 0x8c12980050659 0x27441d38b5d0bae 0x1bdc31e85870336) (w 0xb429c86ed0fda 0xb43a987570096 0xa940a087728047 0x8c10f84910ec2)) (q (w 0x8e01a8631006a 0x8c3a084910299 0x12ac0664023806a 0x8542108aae806b) (w 0x1e4c37b88d30ca6 0x8c394404b8dda 0x15b402580248047 0x66c375878f0c7a)))) (q (q (q (w 0x234c40b8147001e 0xb32012c5390dee 0xd41e882970bfa 0x156c297822707ca) (w 0xc941948090806b 0x25c4267806f01a2 0x19343f7822d0302 0xd4397404b81be)) (q (w 0x1bd43fd8abd0e3a 0x156c29a86f30db6 0x9c420540358446 0x2c05382ac80df) (w 0x143c0d3840b020a 0x3418340918a1a 0x1e7419786e7070e 0x8bc0d08bbf03a6))) (q (q (w 0x259c4c6804b03ca 0x1e2c37b863d0a5e 0x156c37a87fb0dda 0x1afc21f84b90446) (w 0x89c20c85350dd6 0x12b2025c04904c6 0x64c02781590746 0x74c42b824901ee)) (q (w 0x12406f804b0086 0x1b6c37b863d0a5e 0x88c2ad85350de6 0xf4413182270832) (w 0x1fec55e80350e3a 0x14d437986db0dea 0xd601182230ab6 0x168c4e586430491))))) (q (q (q (q (w 0xd439a404381be 0x2b2201ac7310e5a 0xbec32a85fb074a 0x1fc43e986a50b02) (w 0x1bdc329847112ce 0x260c37a87fb0fda 0x14d43768793077a 0xe0c282806e8097)) (q (w 0x3f411480910086 0xd5c39784190092 0x14d4376852f0096 0x4c25c837e8087) (w 0x1bb43c5843f1312 0x1cc429a86eb0d7e 0x10c37284990af2 0x1bb43c983bd1306))) (q (q (w 0x159c2e3872d0a6a 0xd60118533006a 0x115a021c04112ed 0xd4393404b84e6) (w 0x1be016872a806b 0xf2c0544035806a 0x1240e580e9057a 0x512048c38f0656)) (q (w 0x84c0e240cd808e 0x3ec19b86150422 0xb4c0d680a9059a 0x38c1ed8a6506ca) (w 0x15e2054c38f080a 0x196c1db866d093e 0xd401180a881a3 0x8e394834500de)))) (q (q (q (w 0x3b4119824711d1 0x133c1154035825a 0x6440c581350162 0x91c20c80e1006a) (w 0x2a01ac4910a5e 0x2a6020804703d2 0xbc0934035806a 0xdec18380d301fe)) (q (w 0xb3413e82b9057e 0x29c141800a8163 0x2c414c86110572 0x26c40340b18832) (w 0x119407680ff0466 0xb8417282e705c6 0xa0c27a84668137 0x2c2d4831501fe))) (q (q (w 0x1ac16680a7061a 0x1ae20c852f0136 0x65c4b080590015 0x62c13089568137) (w 0x1ac04d80b10322 0x106407081e903e6 0x124401a852f048e 0x1cc401180a90046)) (q (w 0x1b940d983c4806b 0x1cd439780bd0932 0x1612035c53d0dda 0x21d4035409b8652) (w 0x8c01a872d043e 0x5ea01ac34500de 0x16d4030872b01d6 0x8c02d8023006a)))))) (q (q (q (q (q (w 0x66454740238e52 0x146c16682870b2e 0x1bdc39a863d04d2 0xd639685390282) (w 0xd0445b80b90015 0x146c17c82cd026a 0x45408b844304d2 0x42401a40a785ae)) (q (w 0x14b422182d71452 0x167422e4035853e 0x13dc286844d0b06 0x156c2968489090e) (w 0x11742c140a9917a 0x27416884f90a1e 0x42416588f5045a 0x156c43782cd0152))) (q (q (w 0x106429c86f70c7a 0x1a62054c3d1117a 0x2a42b4831909ee 0x1fec36d84190496) (w 0x1ac37a86f30ab6 0xa7c396885d0a72 0xd60118727006a 0x92428788bd0589)) (q (w 0xb3447084130496 0x156c17c826910de 0x110c0a08a290e6a 0x47a054c72d0046) (w 0x28c5f480890116 0x37419887bd02e2 0x1bb43c987ed0eaa 0x2a403785390926)))) (q (q (q (w 0x19a037c0350e5a 0xec0b280db0f12 0x18844b3831f05b6 0x181c2f381fd0077) (w 0x17243cc85d50cae 0x2343de80890bf2 0x17a43f68aaf0ff6 0x1bb437a863d11a6)) (q (w 0x14e45f488190dee 0x1d141de83310336 0x534026873b0926 0xd601a806f0e7a) (w 0x1a41a180270015 0xebc14f8245127a 0x8c3958027871e 0xd601a804d80c2))) (q (q (w 0x19e01a88750e69 0x2c01780ff0089 0x28a407081e901a6 0x106416b81170886) (w 0x7540e8809d045a 0x66c1de82d70212 0xbe29c86f70c7a 0x159c017885d00d5)) (q (w 0x1cb4011803500ce 0x11606e872a805f 0x6440954067805e 0x2f442f3803a80d7) (w 0x181c2e485d50cae 0x23404484930cd6 0x5c43de8aa30bf2 0x1cac01683311562))))) (q (q (q (q (w 0x18f40cd83bd155e 0x1fb437b85e911a6 0x1bd43fd86eb0dda 0xbc033872d0a72) (w 0xd4127802308d6 0xbc0138630805f 0x28a4053402f8046 0xb0a01ac52d0886)) (q (w 0x131c4378117035a 0x14b45168a290912 0x9c41e6403b853e 0x8a42318467092e) (w 0x30a033c44301fa 0xff2037c3250652 0x8c422d828b01da 0x10f403782b904e2))) (q (q (w 0xa7c024803b0a1a 0x1e2c01180350446 0x1c7401782270dda 0x1bd43fd8abd0e5e) (w 0x1bcc36d82230ab6 0xbc01180350a72 0xd6011803510ba 0x37c027819300e1)) (q (w 0x161c01a83a08077 0x2a01ac72d005e 0xb5c11482a7022e 0xd601a8734809f) (w 0x18642f6818305f9 0x15e45ad80f30c16 0x1264228801316c2 0x217445a86e50bb6)))) (q (q (q (w 0x1e4c4c1878b0e5e 0x1bb437986db077a 0x8c037c0670a72 0x1902038c3bd005e) (w 0x2d6c5ac82070c1a 0x11442bc83c50aa2 0x1b942ed849911f6 0x1cfc02e878b0f26)) (q (w 0x1c429c80670dda 0xd40178023077a 0x13e131804e80e3 0x1c8a053c52d1355) (w 0x137418d81890076 0x10c05384b309b6 0x1d7c181849904c6 0x92c4ab80f7009e))) (q (q (w 0x1bcc36d829f0832 0x171c038873d0a72 0x14b429980350ace 0x11401ac02f0046) (w 0x1be1de806e809f 0x1bc0a6806700b9 0xbc011804f077a 0x16a011c72d006a)) (q (w 0x8e0268023005e 0x23c15081730be1 0x3c29c86f70c7a 0x8e0118728805f) (w 0x2e5c117813d002d 0x19bc1fc82590856 0x194c06c81890642 0x1b6c37a87fb0dee))))))) (q (q (q (q (q (q (w 0xba00bc5390de6 0x2fa45c240038006 0x248c04f8b7709ce 0x1bdc46984990dfa) (w 0x80429c86ed0f26 0xd62fc869c805f 0x1360fe855105b9 0x13e005830714ad)) (q (w 0x17611482170205 0x26ea037c1fd12dd 0x54405a830710b6 0xdf4038c3050716) (w 0x8c19d852f0716 0x51c0018816811f 0x1bdc469863d0e4e 0x23e20c808e8007))) (q (q (w 0x29e1d4886d0291 0x2a611d81670b29 0x20a058c1e30411 0x1b7c12c4083833a) (w 0xc7403c40b58cde 0x193a05cc7e11056 0x107c367807913ce 0x31c05c407987e2)) (q (w 0xda05cc0830602 0x68c39b40c38832 0x2e2063c7330726 0xeec1da808300f2) (w 0x2e600988a880f3 0x1e42fc8aa30065 0x1cc40ba84b5021e 0x8d400383bb076a)))) (q (q (q (w 0x95c469835c8067 0x12d442489050e36 0xcc21284210e62 0xdac003819b046a) (w 0x12019c0c70e66 0x1e611a825b105e 0x1bc40dd8bb70171 0x17ec5ae862910a2)) (q (w 0x20c1dd83b505da 0x20c5ae80788107 0x55a041c23505da 0xbc4134407980f2) (w 0x274205cc2cd0952 0x1b3c04186490f22 0x66c1dd848307e2 0x1c72041c4b5046a))) (q (q (w 0xdac04140c78092 0x68c39b80070e62 0x20e01987330726 0xbcc42480010e35) (w 0x66c11a8731091a 0x20c21080c30e6e 0xdac0198733000e 0x270c16640018766)) (q (w 0x293404b40339376 0x43998729071a 0x9ec20185c28003 0x1f9c041c52b107e) (w 0x93c20e83b30ffa 0x25c1de8728812f 0x439a80010e66 0x1b4202834c8003))))) (q (q (q (q (w 0xe4c52c406d8b62 0x1e44056842c812f 0x439640ad846a 0x53a06bc3850187) (w 0x57a06cc51501fe 0xe4408540db800e 0x1b61c8806c81d3 0x1cd406180db01d1)) (q (w 0x48a061c3b301ae 0x35e20380e307a2 0x30c1d980010ec6 0x30c0008763071e) (w 0x1d8c07182e881b7 0x30c06d85c10002 0x1de206dc587049e 0x30c3b180db04ea))) (q (q (w 0xef43a240018002 0x872061c7390e7a 0xe0439340db831a 0x25a07fc00101d3) (w 0x170c2d340978a56 0x40e2c380010186 0x14ac1c68517079d 0x40e07f81030217)) (q (w 0x1382088c8650e51 0x444396411f830a 0xda07fc0ff0206 0xecc1588747130a) (w 0x42b387770a26 0x30c4c287fc806f 0x1f0c3a840c38766 0x40c4d889fe8207)))) (q (q (q (w 0xef44c789fe8247 0x42c08185b30246 0x401b80c303be 0xfcc574403781fe) (w 0x407f80370e7a 0x1e1c39940378e66 0x1d9426a40c3806e 0x1ccc1c8841d0e6a)) (q (w 0x36207fc001006e 0x2c1a083b10a0a 0x29941c4813f0166 0x2ce1c8852b01c6) (w 0xde41fb86d71675 0x12d41b5819b0266 0x1264246843f0a9a 0xee41e080b30e7e))) (q (q (w 0x14ac20e87fd0e72 0x1d1c00387410722 0x3fc20383b300da 0xdc39980010186) (w 0xde25c86588003 0x1b60fe82050c39 0x35a061c1250599 0x1ea06bc38f07ba)) (q (w 0x2ec09a40d984e2 0x2da05dc0db117a 0x36e0ef82210b72 0x1c6c0cf83eb1785) (w 0x43c31e85f91546 0x3fe11a8175000a 0xafc18d87c10e5d 0x2c0238119003a)))))) (q (q (q (q (q (w 0x1cba00ec859027e 0x240c3898793018a 0x1cdc2a6801d07ce 0x3141bc8700803b) (w 0x11e2a6848d087e 0xf3c57684f90039 0xe4c295800703be 0x1cfa00ec7350846)) (q (w 0x1d1c2e1804714b2 0x14ac2118735003a 0x76074819b0726 0xf2c00589bb00d1) (w 0x29941ed80b3027e 0x11c071873f080e 0x1cd400387410336 0x1e1c1c9852b02aa))) (q (q (w 0x7600e87870e8e 0x5f2023c4230e65 0xcec4ac803d0fe6 0xf625a83930a56) (w 0xca034c7330e52 0x17ea059c04907ca 0x141ac84df05b2 0x1ee43f686db02da)) (q (w 0x139c2a983f10f22 0x20ac324864b0c9e 0x19bc0ff81f9105a 0x1c7403c81890642) (w 0x1a41e880b306ae 0x66c1c9800106d6 0x1a63998235096a 0x2ec0fb807d0181)))) (q (q (q (w 0x14402b82bf0076 0x37c07f80bf0652 0x1c7402580490066 0x43c08686270d66) (w 0x56c1e880ad016a 0x1ca4397848d087e 0x12d411a803d00d2 0x1cdc399839306d6)) (q (w 0x4399801d008e 0x227439a40338e5a 0x1c01ec7310e6e 0x4399801d0066) (w 0xcc0aa803c8067 0x14ac0038001003a 0xd7a00ec7330726 0x1c442683090106))) (q (q (w 0xf60ef87ea8067 0x11e399801d0e4e 0xe4c0d1826b0065 0x145c19d8305007a) (w 0xc1c20c813e8067 0x119400681210576 0xd6432e827104f2 0x127c25084e70c42)) (q (w 0x17cc0378575092e 0x18d4431870d13a2 0x205c2ee862f11a6 0x3622382010336) (w 0x10640f8813f0015 0x2bb40068087019a 0xe4c0d187350a56 0x1c39880330e52))))) (q (q (q (q (w 0xd3c5e8861c801b 0x1e744698817006a 0x1b04386870113a2 0x2f40eb85f30c6a) (w 0x10fc24c807b0406 0x804006872f091a 0x1c39887350e52 0xcc0cd83930346)) (q (w 0x1ccc00e8001008e 0xa3c1fa87a28003 0x7627a8368801b 0xce2da80eb0191) (w 0x244a01ac5e304bd 0xf646380b70316 0x1a8c38581dd01a1 0xef40b8867710c6))) (q (q (w 0x11cc2a78670808f 0xc8c04f8b170df6 0x109c38687070142 0x28c3c285e503ba) (w 0x259424c86830d46 0x22410083310336 0x3741de81f50116 0x1462da80c88097)) (q (w 0x13f4280895903b5 0x1cd202bc513107e 0x16e439a40698346 0xb32037c3990a92) (w 0x1c9a038c107050a 0x1ce2037c73300de 0x374037874f01b6 0x1be00087330e56)))) (q (q (q (w 0xafc3b4850b0f49 0x1e61cc851704fe 0x8d453e86371661 0x1cba03ec4b50336) (w 0x2f1c13f828d12ba 0x1c7408480bf00e2 0x18f4361866f110e 0x27438d87150ca6)) (q (w 0x12d411a807d1662 0xd44020819b0e6e 0x3741f187c500d2 0x1ccc39584230a2e) (w 0x1cd403780010e5a 0x1a4000806280d3 0x16dc1ee805680c7 0x1cd41578735072e))) (q (q (w 0x15e399800100c6 0x2132031c5b30079 0x1e415d8589053a 0x1c13f80930086) (w 0xc9422240698732 0x27fa037c0bf059a 0x200c39b87270b66 0x108436c40718e66)) (q (w 0x11ec2d7869100f6 0xfb41f48b430c4a 0x66c01480f10406 0x1052014c499091a) (w 0x1ec1ab832504e2 0xb3c1df820d059a 0xd2439b85550052 0x1c4397820107de)))))))) (q (q (q (q (q (q (q (w 0x1cb41f383ef0846 0x159c034872b0732 0xa6399800100ae 0x1f1c29381330e6d) (w 0x1a440184230e5e 0x439980570ace 0xecc06c40718052 0x12403783510b12)) (q (w 0x145c02b80070002 0xd2037c7330732 0xd5c38e83210312 0x123439b855500de) (w 0x1a4397812f0932 0x108c01482010ace 0x1ccc000872d00e2 0xa6399805300ae))) (q (q (w 0x1fb43c980c50e31 0x1e8c389831f0526 0x2b1c044808b038e 0x12d430283ef001a) (w 0x361de83310a9a 0x1cdc40180630e4d 0xa43948423001a 0x1ccc02b80010e56)) (q (w 0xa4394400d8e5a 0x1cb40068aeb0053 0x4dc382403580ae 0x234c453879901da) (w 0xb0416780d10e1a 0x2242b3872f04f2 0x197c2fc819b0116 0x12a031c2711546)))) (q (q (q (w 0x17e402380630fd2 0x15c100819b02c2 0x1ccc21180350662 0x4396872b0052) (w 0x6d2000c3ab001a 0x36276843d0ac6 0xf0a014c1430361 0xfc42c740358276)) (q (w 0xe7439a40478976 0xbac5d780ca8097 0x14843da8467092e 0x3c017872f0886) (w 0x205c0a3802101da 0x80446987310002 0x1d6a010c0730e6a 0x742017c77b011e))) (q (q (w 0x1d9a02bc23d170a 0x29e2031c753011e 0x522034c1ff06de 0x1be000823301ea) (w 0x47a038c2430bc1 0xd0c02140738642 0x2a9c203837d057a 0xa7c298838f075e)) (q (w 0xa2419f800a80f3 0xc5c20b807080f7 0x5dc07082f9022a 0x1c622182d70b42) (w 0x46c08483e71775 0x1bdc31e8235118a 0xc9a03ec6eb0f72 0xf1a041ca29098a))))) (q (q (q (q (w 0x8cc22c8035087a 0x1bcc36d86ed0f16 0x127407780010a72 0x165427284ae8127) (w 0x27e11a8bb1052a 0x2584005803f00b1 0x16604d818f007f 0x28e1c587ff0109)) (q (w 0x65c024809b1509 0x2d601187508167 0x20e04185550599 0x30a004c009003d) (w 0x5a40e6801d056e 0x7607183d7072a 0x7e3a080790e75 0x2de1fa89f91745))) (q (q (w 0x2e8201fc09b007d 0x217205dc2c70df6 0xe3c04783450012 0x2bc0528064817b) (w 0x194445800a80cb 0x125c24c872f0122 0x2b4393804b0522 0x2f453285370dd6)) (q (w 0x12d4203838f01c6 0x23c39b80790e62 0x204a025c0010e56 0x216442682cd09e6) (w 0x2143d584170822 0x1961c5833b0146 0x17fc4d780ab05e9 0x4c424f8621107a)))) (q (q (q (w 0x230c1d680470d62 0x15341de804d041e 0x1ee437687930fda 0x11e00085390dd6) (w 0xb9405280430571 0x142c1188583070e 0xb3436e850509ee 0xa7c29883d110de)) (q (w 0x163432289ae809b 0x109c2f58428810b 0x188c30182ed010a 0x8e411d85ed0c42) (w 0xb2c06a87b0810b 0x18f402682f7010a 0x1b6c37a87fb0dee 0x1cbc04982210de6))) (q (q (w 0x1f4393807110ba 0x11c39a8539053e 0x12c39680650e52 0x1cac000808f0e6e) (w 0x13dc0438bde809b 0x21bc36e80a70a0a 0xf9c20b820b0152 0x884038885d009a)) (q (w 0xa7c03e872701c2 0x14e437587b90a62 0x19439480470e6a 0x23c39b804b0e5a) (w 0x27a026c0010e56 0x73c0b1406980d2 0x12d400087d914e2 0x146c43780b880e3)))))) (q (q (q (q (q (w 0x17b4305806e80fb 0x6d2037c3130162 0x1c403780350052 0x29c0458089000a) (w 0x12d4126831300d2 0x11c0268731068a 0x1e2c35f87b90db6 0x1bcc329863d11a6)) (q (w 0x14e437b86ed0dd6 0x1ca404787370336 0x12c396872b00ca 0x1f6c00140058002) (w 0x14e437b88d30e4e 0xc2a001c19b0002 0x80424c801b010e 0xafc53980428037))) (q (q (w 0xb7c1b68aa7010e 0xe5400d872f04fe 0x1840dc836b0ce6 0x400285370dda) (w 0xf4c015807a8037 0xb7c290889f154e 0xe41ca844304fe 0x4002836b0ce6)) (q (w 0x7413387aa8053 0x14439b82910966 0x126400d872701d6 0x19cc014872f10ba) (w 0x403081b906d6 0x2e1c1fd4029800a 0x12d45be84fb041e 0x1840dc8a690a9a)))) (q (q (q (w 0x14dc37587b90e5a 0xcc393402b8002 0x1cdc1b586730036 0x1cc400083450056) (w 0x6e002872d0052 0xbbc03d80410621 0x1484230889f0f4a 0xa62b3844304fe)) (q (w 0x41f780b705a9 0x59c039871c8057 0x3842aa80570166 0x66c37986db0106) (w 0x11ac37687930042 0x1bdc31e8737048e 0x4002801b0a72 0x2fa40bf81008067))) (q (q (w 0x4427383bf08f6 0x229c4918579056a 0x1e3c37b88d30292 0x126423c885d0dd6) (w 0x429c86ed0f26 0x28401940118e5e 0x840cd863d0cca 0x1bdc23586ed0f26)) (q (w 0x4400080050a72 0x2ddc23c80030056 0x1cbc42e84990dfa 0x1bdc46983490052) (w 0x1ee43c786ed0f26 0x1400d85390dd6 0x1cda001c46b0002 0xc0118729008e))))) (q (q (q (q (w 0x1992001c0010036 0x234100806d0b5e 0x80c3ef80110972 0x234c31e8447087e) (w 0x1afc376878b0dee 0x1bac3dc8ac500ee 0x460cd80010a72 0xd1400880770049)) (q (w 0x6c00187310002 0xccc0b54021800a 0x3b400784b90f5a 0x524453800d010e) (w 0x1afc37b88d30dda 0x9fc0cd85390dd6 0xd14008872f0a42 0x1cc403b87290036))) (q (q (w 0x3600080050006 0x10f425c82410dc1 0x125c2b5849f08c2 0xb24018400f8d7e) (w 0x10c3d2889f0572 0x33c26780af062a 0x1cc2fd402581a6 0xc8403f40298a82)) (q (w 0xb3c059871d0052 0x274012841b059a 0xdac33280e10aaa 0x91c2b386f30db6) (w 0x1bdc31e80210e4e 0x3c3dc8ac50e6e 0x1484006820503fa 0x1cbc03b872904fe)))) (q (q (q (w 0xd1419e819b0022 0x14e437580030e62 0xe00080050036 0xc006c0dd0371) (w 0x22000c001000a 0x16fc01e4003871e 0x7b404e842c800b 0x2625a82350dd6)) (q (w 0x1714136400f8a7a 0x41278533083a 0xe5454940118b0e 0x11dc4f684da8037) (w 0x92402483d90966 0x443ae83f90e42 0x1bcc36d86eb0d7e 0x4601c84910a7a))) (q (q (w 0x11d410d81d9046d 0x10f400d87530022 0x12ac25485050a16 0x24cc59387ad092e) (w 0xd24223827f1482 0x1cd401c836701fa 0x18cc49240118002 0x44399401b8002)) (q (w 0x9fc49987c68023 0x44000863301fa 0x1ccc28887268023 0x9611b84628043) (w 0x17458e83e10961 0x143400885670132 0x9fc52087ad0002 0x7ba008c00101fa))))))) (q (q (q (q (q (q (w 0xfc20b805f031a 0x98c06f81d300fa 0x4114822707a2 0x8c39b8235049e) (w 0x1bdc31e80110e66 0x19c53487308053 0x1c7401487350222 0x8d437b86530cde)) (q (w 0x1ca401187370a72 0x4008872b0e66 0x1a344c180808053 0x12015c3bd1186) (w 0x160088023083a 0x2c09a81130251 0x69417c81050086 0x86c0df8237034e))) (q (q (w 0x407e8229000a 0xa4002c72710f2 0x32014c7330002 0x4401187370a22) (w 0x3e401240298052 0x3f409682290296 0xa439940258002 0x163998001000a)) (q (w 0xf2014c0010355 0xc62df800103b2 0x98c1e8802900b1 0x2bb2019c00101c2) (w 0x4439440358c66 0x1cac00080348073 0xd6002803901ba 0x170c04b80e50e55)))) (q (q (q (w 0xf6127841d0b0e 0x6040c480c70259 0xacc0d6823e808f 0x10600080fd0082) (w 0x94094816f052d 0x407e8041025a 0x18cc39b85270036 0x159c01e8001000a)) (q (w 0x960028039006a 0xa4c0b883390ab1 0x1e8c3f6867d1122 0xfbc30287130e2a) (w 0x374198854d158a 0x2bb4137872b0e6e 0x1c9c00081af088e 0x1401c80250846))) (q (q (w 0x9600081c0800b 0x26201ac0010379 0x40d340398002 0x10600080f2807b) (w 0x88a025c0010431 0x4112404d8002 0x15e000822880a3 0x86a02ec0010349)) (q (w 0x4113405f8002 0x1a6000826280cf 0x9da036c0010351 0x414b406f8002) (w 0x1ce000863e80e3 0x79a03bc0010385 0x414d407b8002 0x1fe00081ac80fb))))) (q (q (q (q (w 0xb4a040c0010129 0x431940838002 0x22600080fc810b 0x3ea045c00103b1) (w 0x407b408d8002 0x16e000805a8123 0x24ca000c0010545 0x24e27f806f0aca)) (q (w 0x25629583910035 0x1cb2012c06d0049 0xd140074097800a 0xe74393838f0e62) (w 0x161c0018735012e 0xd54399400f812e 0x3e04b8735001e 0x142c141813f009d))) (q (q (w 0x118c232840709fe 0xe3c02b8291092e 0x3c0448345012e 0x1cca007c731096a) (w 0xc04b800f012a 0x25a2001c0970b0e 0x1b403d88d10552 0x1bac3dc86ed0f26)) (q (w 0x1d32007c4a10a9a 0x1dc2027c7390f0e 0x19ca03dc7410f0e 0x26600180970022) (w 0x24cc03785b70ac9 0x21400d854709fe 0x4402b874d0736 0x24c00d409d8112)))) (q (q (q (w 0x6e0448057010a 0x1cac3e480550e66 0x26404e8003000a 0xe6c00d4003812e) (w 0x15605a874c8037 0xba031c0630ec5 0x204066402f81ae 0xbc2b380818106)) (q (w 0x474040402f8006 0xbc0018779004e 0x9e001800500c6 0x9c3ac80230eb9) (w 0x1d9a013c0030022 0x9c399802300c2 0x440018055000a 0x21cc1e4801a800b))) (q (q (w 0x140428097012a 0xe001801100ae 0x1639580650e51 0x64c0c6884700e9) (w 0x1a401f8003009a 0x1cd41e8806701be 0x65442e871d0056 0x161c2e282350cde)) (q (w 0x1bb43c986f70ca6 0x1429c86eb0f72 0x1c9c399872d0006 0x90c13240058e56) (w 0x1aa008c06d01c2 0x23401a401b8116 0xc2013c07f0016 0x92015c5870ace)))))) (q (q (q (q (q (w 0xc2012c0510072 0x6c008402f8b0e 0x138453881810212 0x16438e84b50642) (w 0x1a41e880290086 0xc397808b01c2 0x1b6c37586bf0e62 0x4aa008c5350de6)) (q (w 0x99c08b84b30dd2 0x10c38e8321004e 0x17c04580690066 0x14d437986db0022) (w 0xc002802f10ba 0x16399872b0e5a 0x46042804b157d 0x1cd2002c0050e56))) (q (q (w 0x1ca200dc08500fa 0x34399402981ca 0x12017c005001b 0x6c010c02f0042) (w 0xe6404285468037 0x6c2b385c30042 0x634095401b8b0e 0x1401487268043)) (q (w 0x22c03e401b8036 0x92014c01b0e6a 0xac01440258a06 0x943e340298036) (w 0x6e00d802903be 0xc39780190e51 0x1639680050036 0xc3974015802a)))) (q (q (q (w 0x6e01c801c8033 0x1cc200ec38f0e55 0x124c29b800900f2 0x74395872f0e66) (w 0x2004c003000a 0x2439583910a56 0xe743934001800a 0x260008735000a)) (q (w 0x760028001003d 0x7e2f6860b0081 0x1cfa012c4b514e1 0xc24884b5061e) (w 0x5400787488053 0xa44189823b01ce 0x1bac3dc8a69000a 0x22c25a84910a6e))) (q (q (w 0xc00080090052 0x1bc0e48378801f 0x7dc0c080ed036e 0x25b401286871416) (w 0x22c0078499087e 0x1e4c35f86db0052 0x1bb437586f30f16 0x29a4248822d0a6e)) (q (w 0x242a68001000a 0x1e4002400f803a 0x1b40348026803b 0x1453280258116) (w 0x1e1c39f400f801e 0x1d0a013c0030ed6 0xda014c0010022 0x92015c1eb0626))))) (q (q (q (q (w 0xe3c5be83e71042 0x5e40394025800a 0x1f7c0f5896d0696 0x1c5c3c587930db6) (w 0x10fc25a80250e26 0x1534013848d0802 0x560028015009e 0x1adc36d89d50055)) (q (w 0x1c1c38486bf0f72 0x5406287c10e02 0x9c246843f096a 0x1ea00ac0050002) (w 0x3c0148015003a 0x1cac00480050002 0x18400d87288003 0x63998001000a))) (q (q (w 0x600080530009 0x4395808f0e6d 0x2600680058e66 0x11ec00f831f07bd) (w 0x12e423c8baf0026 0x12641bb89891416 0x1e4c3c5802d087e 0x1b6c37586bf0dda)) (q (w 0x3624785370de6 0xf5c1b082711311 0x10fc006872d072a 0xb402a80390012) (w 0x40028019091e 0x439b40058e66 0xd1c01d80708003 0x1c72004c0490136)))) (q (q (q (w 0x6c396400d802e 0x4e0028730801f 0x8c2aa80090019 0x14009885d001e) (w 0x1ccc00080030046 0x45b68728800b 0x112004c005010a 0x82006c0050022)) (q (w 0x23409a800b0226 0x2e02e803d0122 0x4b4089814b0269 0x2c01a81190252) (w 0x12c003807700ba 0x7ec2bc400b810a 0x1c2c02384b90176 0x1afc19e854f0db6))) (q (q (w 0x235433d886301da 0x21c3de86bb11b2 0x237438e80490016 0x1cb439581110662) (w 0x123421f88730022 0x159c1a480070e62 0x4004800d0932 0x1cbc002804b010a)) (q (w 0x2001c7270006 0x300b6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1513,(R u79 Z2412 79),Z3449⟩,⟨(R u65 Z449 65),(R u100 Z1753 100),Z2639,Z3716⟩,⟨Z926,(R u37 Z1970 37),(R u121 Z2937 121),Z3873⟩,⟨Z1182,Z2219,Z3208,Z1182⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1542 78),Z2439,Z3524⟩,⟨(R u27 Z532 27),(R u100 Z1800 100),(R u56 Z2768 56),Z3758⟩,⟨(R u84 Z1029 84),(R u56 Z2031 56),(R u121 Z2980 121),Z3908⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),Z3259,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1583,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3601⟩,⟨(R u78 Z721 78),(R u37 Z1873 37),Z2824,Z3786⟩,⟨(R u21 Z1082 21),(R u121 Z2102 121),(R Z3100 u116 116),Z4072⟩,⟨Z1337,Z2346,(R Z3312 u120 120),Z1337⟩⟩,⟨⟨(R u79 Z343 79),Z1650,(R Z2588 u116 116),Z3644⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1932 101),(R (R u56 Z2884 56) u64 64),Z3833⟩,⟨(R u21 Z1133 21),Z2165,(R u121 Z3143 121),Z4134⟩,⟨(R (R Z1443 u76 76) u91 91),(R u78 Z2373 78),Z3337,(R (R Z1443 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1524 u14 14),Z2416,Z3473⟩,⟨Z469,Z1758,(R Z2644 u116 116),Z3722⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2941 121),Z3877⟩,⟨(R u56 Z1202 56),Z2250,Z3225,(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1546 78),(R (R Z2458 u44 44) u64 64),Z3564⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1817 u97 97),Z2796,Z3762⟩,⟨(R (R u84 Z1039 84) u116 116),(R u100 Z2050 100),(R u121 Z3027 121),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u121 Z1280 121),Z2299,Z3263,(R u121 Z1280 121)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u79 Z1595 79),Z2542,Z3614⟩,⟨(R u79 Z756 79),(R u101 Z1889 101),Z2851,Z3794⟩,⟨(R u85 Z1103 85),Z2117,(R Z3104 u116 116),Z4116⟩,⟨(R u27 Z1352 27),Z2358,Z3317,(R u27 Z1352 27)⟩⟩,⟨⟨Z400,Z1655,(R Z2593 u116 116),Z3661⟩,⟨(R u78 Z818 78),(R u101 Z1936 101),(R u57 Z2925 57),Z3854⟩,⟨(R u21 Z1143 21),Z2169,Z3166,Z4141⟩,⟨(R u85 Z1475 85),Z2383,Z3399,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1530,(R u79 Z2421 79),Z3500⟩,⟨(R u78 Z491 78),Z1783,(R u56 Z2652 56),Z3746⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1996 101),(R u121 Z2945 121),Z3881⟩,⟨(R u84 Z1219 84),Z2255,(R (R Z3233 u59 59) u64 64),(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1557,Z2482,Z3570⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1853 100),(R (R Z2803 u117 117) u120 120),Z3774⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2067 57),(R u121 Z3039 121),(R (R Z3933 u12 12) u76 76)⟩,⟨Z1294,Z2325,Z3296,Z1294⟩⟩,⟨⟨(R u78 Z288 78),Z1608,Z2551,Z3618⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),(R (R Z2856 u117 117) u120 120),Z3823⟩,⟨(R u85 Z1108 85),Z2135,(R u57 Z3112 57),Z4123⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u78 Z2365 78),Z3322,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z405,Z1712,Z2607,Z3668⟩,⟨Z903,(R u101 Z1940 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3861⟩,⟨(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),Z4151⟩,⟨(R u85 Z1490 85),Z2390,Z3412,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u78 Z1538 78),(R u79 Z2427 79),Z3517⟩,⟨(R u78 Z504 78),(R u100 Z1796 100),(R u56 Z2764 56),Z3753⟩,⟨(R (R Z988 u81 81) u91 91),Z2009,(R u121 Z2976 121),Z3885⟩,⟨Z1235,(R u100 Z2263 100),Z3239,Z1235⟩⟩,⟨⟨Z139,(R u27 Z1566 27),Z2486,Z3577⟩,⟨(R u78 Z709 78),(R (R u100 Z1867 100) u116 116),(R u56 Z2813 56),Z3780⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4068⟩,⟨(R (R Z1312 u28 28) u58 58),Z2335,Z3303,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1628 u28 28) u64 64),(R Z2563 u58 58),Z3635⟩,⟨Z797,(R u37 Z1911 37),(R u56 Z2878 56),Z3827⟩,⟨Z1128,(R Z2142 u58 58),(R Z3129 u53 53),Z4130⟩,⟨(R u84 Z1431 84),Z2369,Z3327,(R u84 Z1431 84)⟩⟩,⟨⟨Z429,(R (R Z1735 u33 33) u36 36),(R Z2616 u59 59),Z3710⟩,⟨(R u84 Z922 84),(R u37 Z1959 37),(R u121 Z2933 121),Z3866⟩,⟨(R u85 Z1169 85),Z2201,(R (R Z3184 u58 58) u64 64),Z4166⟩,⟨Z1501,(R Z2406 u15 15),Z3427,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1515,Z2413,Z3469⟩,⟨(R u65 Z450 65),(R u100 Z1754 100),(R Z2641 u116 116),Z3718⟩,⟨Z927,(R u37 Z1971 37),(R u121 Z2938 121),Z3874⟩,⟨(R u56 Z1191 56),Z2220,Z3209,(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1543 78),Z2444,Z3525⟩,⟨(R (R Z534 u12 12) u15 15),(R u100 Z1801 100),Z2770,Z3759⟩,⟨(R u84 Z1032 84),(R u100 Z2042 100),(R u121 Z2981 121),Z3909⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),Z3260,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u84 Z179 84),(R u79 Z1587 79),(R u121 Z2516 121),Z3602⟩,⟨(R u78 Z722 78),(R u37 Z1875 37),(R Z2832 u53 53),Z3787⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),Z3101,Z4076⟩,⟨Z1338,(R Z2353 u14 14),(R Z3314 u120 120),Z1338⟩⟩,⟨⟨(R u79 Z344 79),Z1651,(R Z2589 u116 116),Z3645⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1933 101),(R (R u56 Z2885 56) u64 64),Z3835⟩,⟨(R u21 Z1140 21),Z2166,(R u121 Z3144 121),Z4138⟩,⟨(R u21 Z1449 21),(R u78 Z2374 78),Z3339,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1525 u14 14),(R u79 Z2417 79),Z3488⟩,⟨Z479,(R Z1763 u97 97),(R Z2645 u116 116),Z3724⟩,⟨(R u27 Z953 27),(R u101 Z1986 101),(R u121 Z2942 121),Z3878⟩,⟨(R u84 Z1213 84),(R u100 Z2251 100),Z3227,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1548,(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1845 100),Z2797,Z3763⟩,⟨(R (R u84 Z1040 84) u116 116),(R u100 Z2055 100),(R u121 Z3028 121),(R (R Z3930 u12 12) u76 76)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u101 Z2304 101),Z3291,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u78 Z284 78),(R u79 Z1599 79),Z2545,Z3615⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),Z2852,Z3795⟩,⟨(R u85 Z1104 85),Z2122,Z3105,Z4117⟩,⟨(R u27 Z1353 27),(R u78 Z2359 78),Z3318,(R u27 Z1353 27)⟩⟩,⟨⟨Z401,Z1656,Z2594,Z3663⟩,⟨(R u78 Z819 78),(R u101 Z1937 101),(R u57 Z2926 57),Z3858⟩,⟨(R u21 Z1144 21),Z2170,Z3167,Z4145⟩,⟨(R u85 Z1481 85),Z2385,Z3403,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u78 Z1532 78),(R u79 Z2424 79),Z3501⟩,⟨(R u78 Z492 78),Z1785,(R u56 Z2658 56),Z3747⟩,⟨(R u84 Z968 84),(R u101 Z1997 101),(R u121 Z2973 121),Z3882⟩,⟨(R u84 Z1220 84),(R u100 Z2257 100),(R (R Z3234 u59 59) u64 64),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1558 27),Z2483,Z3572⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1859 100),Z2806,Z3775⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3052,(R (R Z3937 u12 12) u76 76)⟩,⟨Z1305,Z2329,Z3297,Z1305⟩⟩,⟨⟨(R u78 Z290 78),Z1609,Z2557,Z3619⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),(R u56 Z2862 56),Z3824⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57),Z4124⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2366,Z3323,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z406,Z1729,Z2610,Z3670⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1941 101),(R u121 Z2930 121),Z3862⟩,⟨(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),Z4152⟩,⟨(R u85 Z1493 85),Z2394,Z3415,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1539,(R u79 Z2428 79),Z3519⟩,⟨(R Z509 u76 76),(R u100 Z1797 100),(R u56 Z2765 56),Z3755⟩,⟨(R u84 Z1017 84),Z2011,(R u121 Z2977 121),Z3886⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u100 Z2266 100),Z3245,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u27 Z1571 27),Z2487,Z3578⟩,⟨(R u78 Z718 78),(R (R u100 Z1868 100) u116 116),(R u56 Z2814 56),Z3782⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4069⟩,⟨(R (R Z1314 u28 28) u58 58),Z2340,Z3306,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z333,(R (R Z1629 u28 28) u64 64),(R Z2565 u58 58),Z3637⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u37 Z1912 37),(R (R u56 Z2880 56) u64 64),Z3829⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121),Z4131⟩,⟨Z1433,(R u78 Z2370 78),Z3328,Z1433⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1749 100),(R Z2618 u59 59),Z3712⟩,⟨(R u84 Z923 84),(R u37 Z1960 37),(R u121 Z2934 121),Z3868⟩,⟨(R u85 Z1170 85),Z2205,Z3205,Z4167⟩,⟨Z1504,(R Z2408 u15 15),Z3428,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1518,Z2414,Z3470⟩,⟨Z455,Z1755,(R Z2642 u116 116),Z3719⟩,⟨Z929,(R u37 Z1972 37),(R u121 Z2939 121),Z3875⟩,⟨(R u56 Z1192 56),Z2221,Z3210,(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z104 1),Z1544,Z2450,Z3540⟩,⟨(R u79 Z551 79),Z1808,Z2771,Z3760⟩,⟨(R (R u84 Z1037 84) u116 116),(R u100 Z2044 100),(R u121 Z2982 121),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u121 Z1268 121),(R u37 Z2287 37),Z3261,(R u121 Z1268 121)⟩⟩,⟨⟨(R u100 Z180 100),Z1588,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3610⟩,⟨(R u78 Z723 78),(R u37 Z1879 37),Z2849,Z3789⟩,⟨(R u21 Z1084 21),(R u121 Z2109 121),(R Z3102 u116 116),Z4077⟩,⟨Z1339,(R Z2354 u14 14),(R Z3315 u120 120),Z1339⟩⟩,⟨⟨(R Z349 u69 69),Z1653,(R Z2590 u116 116),Z3649⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),(R u57 Z2923 57),Z3837⟩,⟨(R u21 Z1141 21),Z2167,(R Z3155 u117 117),Z4139⟩,⟨(R u21 Z1456 21),(R u78 Z2375 78),Z3341,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R u79 Z2418 79),Z3491⟩,⟨(R (R Z480 u12 12) u14 14),Z1765,(R u56 Z2648 56),Z3735⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z2943 121),Z3879⟩,⟨(R u84 Z1214 84),Z2252,Z3231,(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1553,(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1846 100),Z2799,Z3769⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z2061 u120 120),(R u121 Z3036 121),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1288,(R u101 Z2317 101),Z3293,Z1288⟩⟩,⟨⟨Z286,(R Z1601 u91 91),Z2547,Z3616⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2853 u117 117) u120 120),Z3800⟩,⟨(R u85 Z1106 85),Z2124,(R u57 Z3106 57),Z4121⟩,⟨(R u27 Z1355 27),Z2361,Z3319,(R u27 Z1355 27)⟩⟩,⟨⟨Z403,Z1657,Z2604,Z3665⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2927 57),Z3859⟩,⟨Z1154,Z2181,Z3168,Z4146⟩,⟨(R u85 Z1484 85),Z2387,Z3408,(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1533,Z2425,Z3505⟩,⟨(R u78 Z502 78),(R (R Z1787 u33 33) u36 36),(R (R Z2671 u20 20) u36 36),Z3749⟩,⟨(R u84 Z969 84),(R u101 Z1998 101),(R u121 Z2974 121),Z3883⟩,⟨Z1222,(R u100 Z2260 100),(R (R Z3236 u59 59) u64 64),Z1222⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1560 27),Z2484,Z3574⟩,⟨(R u78 Z651 78),(R (R u100 Z1865 100) u116 116),(R u56 Z2811 56),Z3776⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2074 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2330,Z3300,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u78 Z293 78),Z1614,Z2560,Z3620⟩,⟨(R u79 Z776 79),(R u37 Z1908 37),(R u56 Z2863 56),Z3825⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57),Z4125⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2367,Z3325,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1732,Z2613,Z3707⟩,⟨(R (R Z906 u17 17) u20 20),Z1957,(R u121 Z2931 121),Z3863⟩,⟨(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z4153⟩,⟨Z1496,Z2399,Z3418,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u78 Z1540 78),Z2435,Z3521⟩,⟨Z512,(R u100 Z1798 100),(R u56 Z2766 56),Z3756⟩,⟨(R u84 Z1023 84),(R u56 Z2019 56),(R u121 Z2978 121),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u57 Z1242 57),(R Z2272 u76 76),Z3246,(R u57 Z1242 57)⟩⟩,⟨⟨(R u84 Z173 84),(R Z1577 u15 15),Z2488,Z3579⟩,⟨(R u78 Z719 78),(R (R u100 Z1869 100) u116 116),(R u56 Z2815 56),Z3783⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4070⟩,⟨Z1335,Z2341,Z3309,Z1335⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1631 u28 28) u64 64),(R Z2567 u58 58),Z3639⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1913 37),(R (R u56 Z2881 56) u64 64),Z3830⟩,⟨(R u21 Z1130 21),Z2161,(R u121 Z3137 121),Z4132⟩,⟨(R u84 Z1435 84),(R u78 Z2371 78),Z3331,(R u84 Z1435 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u100 Z1750 100),(R Z2619 u59 59),Z3713⟩,⟨(R u84 Z924 84),(R u37 Z1961 37),(R u121 Z2935 121),Z3871⟩,⟨(R u85 Z1171 85),Z2217,Z3206,(R u85 Z1171 85)⟩,⟨Z1507,Z2409,Z3441,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1521 u14 14),(R u79 Z2415 79),Z3471⟩,⟨Z459,Z1756,(R Z2643 u116 116),Z3721⟩,⟨(R Z934 u81 81),(R u37 Z1974 37),(R u121 Z2940 121),Z3876⟩,⟨(R u56 Z1197 56),Z2222,Z3211,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1545 78),(R (R Z2456 u44 44) u64 64),Z3563⟩,⟨(R u79 Z556 79),Z1811,(R Z2778 u53 53),Z3761⟩,⟨(R (R u84 Z1038 84) u116 116),(R u100 Z2048 100),(R u121 Z3026 121),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u121 Z1271 121),(R u37 Z2290 37),Z3262,(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u79 Z1589 79),Z2541,Z3613⟩,⟨(R u79 Z754 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2850,Z3792⟩,⟨(R u21 Z1085 21),(R Z2112 u97 97),(R Z3103 u116 116),Z4078⟩,⟨Z1340,Z2356,(R Z3316 u120 120),Z1340⟩⟩,⟨⟨Z376,Z1654,(R Z2591 u116 116),Z3651⟩,⟨(R u79 Z813 79),(R u101 Z1935 101),(R u57 Z2924 57),Z3841⟩,⟨(R u21 Z1142 21),Z2168,Z3158,Z4140⟩,⟨(R u21 Z1461 21),Z2382,Z3351,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1529 78),Z2420,Z3495⟩,⟨(R (R Z481 u12 12) u14 14),Z1782,Z2649,Z3745⟩,⟨(R u27 Z956 27),(R u101 Z1988 101),(R u121 Z2944 121),Z3880⟩,⟨Z1216,(R u100 Z2254 100),(R (R Z3232 u59 59) u64 64),Z1216⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1554 27),Z2480,Z3569⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1848 100),(R (R Z2802 u117 117) u120 120),Z3773⟩,⟨(R u21 Z1044 21),Z2064,(R u121 Z3037 121),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1293,(R u101 Z2320 101),Z3294,Z1293⟩⟩,⟨⟨(R u78 Z287 78),Z1606,Z2548,Z3617⟩,⟨(R u79 Z773 79),Z1905,(R (R Z2855 u117 117) u120 120),Z3817⟩,⟨(R u85 Z1107 85),Z2126,(R u57 Z3111 57),Z4122⟩,⟨(R u27 Z1358 27),(R u78 Z2362 78),Z3321,(R u27 Z1358 27)⟩⟩,⟨⟨Z404,Z1658,Z2606,Z3666⟩,⟨Z901,(R u101 Z1939 101),(R u57 Z2928 57),Z3860⟩,⟨(R u85 Z1156 85),Z2188,Z3178,Z4147⟩,⟨(R u85 Z1487 85),Z2388,Z3410,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u78 Z1536 78),(R u79 Z2426 79),Z3506⟩,⟨(R u78 Z503 78),(R (R Z1788 u33 33) u36 36),Z2753,Z3752⟩,⟨(R u84 Z972 84),(R u101 Z2000 101),(R u121 Z2975 121),Z3884⟩,⟨(R u84 Z1225 84),Z2261,(R Z3237 u59 59),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1562,Z2485,Z3575⟩,⟨(R u78 Z703 78),(R u100 Z1866 100),(R u56 Z2812 56),Z3778⟩,⟨Z1076,(R u57 Z2076 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2332,Z3302,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z1620,(R Z2562 u58 58),Z3632⟩,⟨Z777,(R u37 Z1910 37),(R u56 Z2866 56),Z3826⟩,⟨(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57),Z4126⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u78 Z2368 78),Z3326,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1734 u33 33) u36 36),(R Z2615 u59 59),Z3708⟩,⟨(R u84 Z920 84),Z1958,(R u121 Z2932 121),Z3864⟩,⟨(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),(R Z3183 u58 58),Z4165⟩,⟨Z1500,(R Z2404 u15 15),Z3420,Z1500⟩⟩⟩,⟨⟨⟨Z87,Z1541,Z2437,Z3522⟩,⟨(R u27 Z528 27),(R u100 Z1799 100),(R u56 Z2767 56),Z3757⟩,⟨(R u84 Z1026 84),(R u56 Z2025 56),(R u121 Z2979 121),Z3907⟩,⟨(R u57 Z1245 57),Z2276,Z3258,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z174 100),(R u79 Z1582 79),(R u57 Z2490 57),Z3598⟩,⟨(R u78 Z720 78),(R (R u100 Z1870 100) u116 116),Z2823,Z3784⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R Z3099 u116 116),Z4071⟩,⟨Z1336,Z2343,(R Z3311 u120 120),Z1336⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1632 u28 28) u64 64),Z2586,Z3641⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1914 37),(R (R u56 Z2883 56) u64 64),Z3832⟩,⟨(R u21 Z1131 21),Z2164,(R u121 Z3138 121),Z4133⟩,⟨(R u84 Z1438 84),Z2372,Z3333,(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z446 65),(R u100 Z1752 100),Z2636,Z3715⟩,⟨(R u84 Z925 84),(R u37 Z1969 37),(R u121 Z2936 121),Z3872⟩,⟨Z1180,Z2218,Z3207,Z1180⟩,⟨Z1511,Z2411,Z3446,Z1511⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

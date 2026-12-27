import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 1053962173398220994) (lf 9298240007368015970476)) (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 8855446076609906966728) (lf 2056315)) (node (node (lf 10537312403) (lf 17046683683) (lf 10537312403) (lf 10537312403)) (lf 16711688345) (lf 16980353243) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 126457259802696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13758963909) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 14832738445) (lf 140203773452495)) (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 14832672917) (lf 1711436586065690716)) (node (node (lf 2080579607) (lf 12886376500) (lf 2080579607) (lf 2080579607)) (lf 33539064504349) (lf 69825498701903) (lf 3293455)) (node (node (lf 86440483642843358226989070) (lf 125359358771296) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 56630687948871) (lf 9076843046387410583718) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 11879653543) (lf 16040730831) (lf 1657386792661942320)) (node (node (lf 82209907429028706310520840) (lf 548894) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 417811) (lf 1108007568553951430) (lf 1720444884026638398)) (node (node (lf 117657878806662) (lf 13423345736) (lf 117657878806662) (lf 117657878806662)) (lf 139100905971869) (lf 1144036915530088654) (lf 3391773)) (node (node (lf 10625473221738958618640) (lf 15772467302) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8486466157489704943750) (lf 136904835899561) (lf 3260747))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 53331750395921) (lf 2023635)) (node (node (lf 10403111059) (lf 1573027) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 14967070931) (lf 16980582625)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 1581233) (lf 1859683) (lf 3424553)) (node (node (lf 1368227) (lf 16913465468) (lf 1368227) (lf 1368227)) (lf 1044949476249747652) (lf 68727060930661) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 8412526040113757855906) (lf 7315529805) (lf 62129856897103)) (node (node (lf 110511187370119) (lf 15771828248) (lf 110511187370119) (lf 110511187370119)) (lf 4228243495) (lf 5839151123) (lf 8523833435)) (node (node (lf 10268876933) (lf 13087604776) (lf 10268876933) (lf 10268876933)) (lf 136351522816152) (lf 15101304989) (lf 3326211)) (node (node (lf 121508719730843) (lf 16644636744) (lf 121508719730843) (lf 121508719730843)) (lf 125907571875973) (lf 61029808136231) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (lf 783718705347707014) (lf 5436465223) (lf 9372026984762366017710)) (node (node (lf 918828891648401540) (lf 125354795368476) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 120960373522580) (lf 1711436585126035516)) (node (node (lf 5838675991) (lf 117659824472116) (lf 5838675991) (lf 5838675991)) (lf 68723570810925) (lf 52232909938719) (lf 3490067)) (node (node (lf 86441664369572064459407374) (lf 131956428636256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 118211393167559) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 13893165199) (lf 16175194321)) (node (node (lf 7674566190327676371080) (lf 15033171998) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837768498751226002) (lf 1108007568553853078) (lf 17114718431)) (node (node (lf 18143619751945) (lf 15436611686) (lf 18143619751945) (lf 18143619751945)) (lf 8523341883) (lf 53332689952801) (lf 3490079)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 44535120437257) (lf 132506789159081) (lf 3293521))) (node (node (node (lf 13356032135) (lf 16644177936) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62128917192721) (lf 2056371)) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (lf 170428463464486) (lf 9224371956933029675162) (lf 16980385985)) (node (node (lf 10404369013426366930962) (lf 1597547) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 581699) (lf 8634112179769926238370) (lf 3162411)) (node (lf 29140078370853) (lf 1044949476249747592) (lf 68727060930605) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 14027432133) (lf 69826438291535)) (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 7449468943) (lf 1794259) (lf 16980599003)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 4094124083) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 121508719730829) (lf 125358687682646) (lf 121508719730829) (lf 121508719730829)) (lf 8412634141899923931268) (lf 1612349146650951718) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 6375989319) (lf 1974385)) (node (node (lf 25840603766799) (lf 16644276252) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607913) (lf 47834326425623) (lf 16980353213)) (node (node (lf 47830836371463) (lf 12080472116) (lf 47830836371463) (lf 47830836371463)) (lf 11658900734477227884572) (lf 105785658228184424664121374) (lf 3408153)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 118210990497927) (lf 132506789404873) (lf 3408201))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 16107044894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 6376087635) (lf 17114833089)) (node (node (lf 1261021641035644936) (lf 2031808) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8523341855) (lf 12986944728738600452128) (lf 3178789)) (node (node (lf 123708011454617) (lf 2031851) (lf 123708011454617) (lf 123708011454617)) (lf 1477224663142154248) (lf 909419) (lf 3424599))) (node (node (node (lf 40133852209159) (lf 10200793112) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 114912858284177) (lf 1126035161941164210)) (node (node (lf 15944596496389) (lf 15436374118) (lf 15944596496389) (lf 15944596496389)) (lf 1396149972701069334) (lf 68725718605853) (lf 16175079617)) (node (node (lf 102265051635858) (lf 2031811) (lf 102265051635858) (lf 102265051635858)) (lf 1630403) (lf 1603340847750594596) (lf 3309867)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 6912548903) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 14698569875) (lf 16846119099)) (node (node (lf 17044108140563) (lf 131952670539816) (lf 17044108140563) (lf 17044108140563)) (lf 12685107379) (lf 53332690034719) (lf 3178761)) (node (node (lf 8117414157133615939724) (lf 131955757547606) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 43435608825863) (lf 131407143297191) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 1333088032240467976) (lf 7449731087) (lf 62129722499121)) (node (node (lf 113811198713999) (lf 1335326) (lf 113811198713999) (lf 113811198713999)) (lf 434227) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 118207768879239) (lf 138550545711156) (lf 118207768879239) (lf 118207768879239)) (lf 106115557138589) (lf 140202699612375) (lf 3522841)) (node (node (lf 18143888220177) (lf 16644866148) (lf 18143888220177) (lf 18143888220177)) (lf 127007486173319) (lf 136905372803301) (lf 3539273))) (node (node (node (lf 10134560903) (lf 9663922192) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 62128917192783) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 11275624488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058227) (lf 14967087323) (lf 17114734817)) (node (node (lf 10268893321) (lf 13423370312) (lf 10268893321) (lf 10268893321)) (lf 140200686117039) (lf 15101321425) (lf 3227943)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 128107132035271) (lf 1958123) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 12886147096) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 114912724066449) (lf 17114783975)) (node (node (lf 10182728842672787832836) (lf 2031651) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16711590057) (lf 68725718491165) (lf 1135043461647171776)) (node (node (lf 51129505521685) (lf 17047249022) (lf 51129505521685) (lf 51129505521685)) (lf 55530505183301) (lf 130307497435301) (lf 3375413)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 139104127590605) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (lf 125905692565637) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 8855446076609906966672) (lf 8523849851)) (node (node (lf 12147925139) (lf 17046986878) (lf 12147925139) (lf 12147925139)) (lf 16711491737) (lf 14832853149) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 13422649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 125907840344261) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 15906480269) (lf 140203773452463)) (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688745) (lf 14765670596) (lf 1711436586065690684)) (node (node (lf 47830836387863) (lf 12080144436) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 53332689936415) (lf 3457297)) (node (node (lf 86441664234464075638292494) (lf 126458870415456) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 56630687883271) (lf 9076870068535266164902) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766217) (lf 14027448463) (lf 1657386792527724592)) (node (node (lf 82209907429036952849055752) (lf 1597470) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 14362869846) (lf 1253401) (lf 1253401)) (lf 9298023808194401632412) (lf 1843297) (lf 3490077)) (node (node (lf 10625756950164884652048) (lf 131956831289446) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1646665) (lf 128108474212521) (lf 3293515))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 62128917192777) (lf 2023603)) (node (node (lf 12013723795) (lf 1335363) (lf 12013723795) (lf 12013723795)) (lf 12148056213) (lf 16846151899) (lf 16980582593)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 1581217) (lf 6913040483) (lf 3457321)) (node (node (lf 1466531) (lf 17047683198) (lf 1466531) (lf 1466531)) (lf 936859236700815496) (lf 62129722662989) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 6241755205) (lf 62129856897071)) (node (node (lf 110512261111943) (lf 131951596797976) (lf 110512261111943) (lf 110512261111943)) (lf 3154436111) (lf 6107586579) (lf 8523833403)) (node (node (lf 12147957909) (lf 109962437656616) (lf 12147957909) (lf 12147957909)) (lf 136352328122520) (lf 16980353229) (lf 3350935)) (node (node (lf 121506840682645) (lf 138551887888456) (lf 121506840682645) (lf 121506840682645)) (lf 15369609413) (lf 1612349146651181126) (lf 3473719))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487970) (lf 6376005711) (lf 8855513644349823500462)) (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (lf 11216124826914795126800) (lf 14765555860) (lf 16980599021)) (node (node (lf 47830836371475) (lf 123157382692916) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810909) (lf 69825364451359) (lf 3178773)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 127007486189767) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 16040845519) (lf 16175177937)) (node (node (lf 7674638247921714299016) (lf 15301640222) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (node (lf 10330320810210796666888) (lf 1572971) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216705567) (lf 53332555735073) (lf 3522847)) (node (node (lf 106113677893777) (lf 16107044971) (lf 106113677893777) (lf 106113677893777)) (lf 1477224663142154308) (lf 136904835670185) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 101553901283135817486237712) (lf 1859795)) (node (node (lf 15944596496403) (lf 15033172003) (lf 15944596496403) (lf 15944596496403)) (lf 170428463464470) (lf 1810525) (lf 16712081633)) (node (node (lf 10404369013426501148690) (lf 16107044931) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 680003) (lf 1876069) (lf 3195179)) (node (lf 55528357437477) (lf 1044949476249731208) (lf 68726792429645) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 14832771277) (lf 69826438291503)) (node (node (lf 110512261111941) (lf 10469228572) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 1728659) (lf 16980598971)) (node (node (lf 12147925125) (lf 126455112319016) (lf 12147925125) (lf 12147925125)) (lf 8254890043) (lf 1826911) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 126458199326806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630279) (lf 128108608413863) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 7449731143) (lf 62129856946257)) (node (node (lf 9961593105863934074886) (lf 138548935098396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 1540282755446358086) (lf 139104127525053)) (node (node (lf 5838725143) (lf 15772057652) (lf 5838725143) (lf 5838725143)) (lf 106115557187741) (lf 123710025195735) (lf 3424537)) (node (node (lf 18144022437905) (lf 15301697636) (lf 18144022437905) (lf 18144022437905)) (lf 127007083520135) (lf 136904835915977) (lf 3424585))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 1712209) (lf 1007667)) (node (node (lf 1204243) (lf 2031646) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 6376087579) (lf 17114800369)) (node (node (lf 1261025489527685128) (lf 16913006716) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 69823216607263) (lf 1585320401457250336) (lf 3227941)) (node (node (lf 123708011454609) (lf 16912449643) (lf 123708011454609) (lf 123708011454609)) (lf 1477224663142137864) (lf 876643) (lf 3473751))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 11879686285) (lf 132506252353743) (lf 17114800375)) (node (node (lf 29139004497941) (lf 1335403) (lf 29139004497941) (lf 29139004497941)) (lf 12953493673) (lf 68725987057741) (lf 1144052860462170336)) (node (node (lf 119859250946194) (lf 16912449603) (lf 119859250946194) (lf 119859250946194)) (lf 1728707) (lf 1603336999258325028) (lf 3326251)) (node (lf 55528894341157) (lf 1695949) (lf 139104396091621) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 15906480325) (lf 140203907735783)) (node (node (lf 6198790635083801870468) (lf 98966515908636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 14832787653) (lf 9372081034554964132026)) (node (node (lf 1677910035) (lf 16644374568) (lf 1677910035) (lf 1677910035)) (lf 12685107355) (lf 53332690001999) (lf 3227913)) (node (node (lf 8117414157133615890572) (lf 16644751446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 56630687899719) (lf 9076870068535266394310) (lf 3309887))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 1657386792662171728)) (node (node (lf 113261375783055) (lf 11274616862) (lf 113261375783055) (lf 113261375783055)) (lf 3959857203) (lf 12617996332616565440534) (lf 1720444884832075870)) (node (node (lf 83573018345606) (lf 139650057355316) (lf 83573018345606) (lf 83573018345606)) (lf 139101174472885) (lf 140202699579599) (lf 3244315)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 127008023044231) (lf 132506789388489) (lf 3162443))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 53331750395977) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (lf 12148170917) (lf 14832853203) (lf 17114734785)) (node (node (lf 10268876937) (lf 14362001475) (lf 10268876937) (lf 10268876937)) (lf 12953575613) (lf 15101305041) (lf 3309863)) (node (node (lf 319523) (lf 16644964464) (lf 319523) (lf 319523)) (lf 128106595147913) (lf 1925347) (lf 3178845))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 132506252353737) (lf 17114783959)) (node (node (lf 10182836931262867980292) (lf 2031779) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711590041) (lf 12839366271999406604316) (lf 3162371)) (node (node (lf 51131384602653) (lf 117661166649416) (lf 51131384602653) (lf 51131384602653)) (lf 55530236715013) (lf 1062977070778040516) (lf 3391797)) (node (lf 125905692598437) (lf 1794255) (lf 139104127590573) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (lf 125906229436549) (lf 5436448837) (lf 1957999)) (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 1728595) (lf 8389615707)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 105565197238424) (lf 15101305037) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 15772221512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 15369576645) (lf 1892455) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 8707854109071898083468) (lf 131407143362735)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672361) (lf 14765670548) (lf 1711436586065559612)) (node (node (lf 1677910023) (lf 13087703092) (lf 1677910023) (lf 1677910023)) (lf 68723570860061) (lf 69825498701855) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 3293509))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 14966972615) (lf 16175194349)) (node (node (lf 97317584773257) (lf 13422362654) (lf 97317584773257) (lf 97317584773257)) (lf 12148170899) (lf 1108007568553951382) (lf 17114816751)) (node (node (lf 18143619768341) (lf 15033958496) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 53332690051153) (lf 3522845)) (node (node (lf 88521223381137) (lf 16644882534) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453701) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 53331750363153) (lf 2056419)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 14967070875) (lf 16980517089)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 1597507) (lf 106993846205060452603936802) (lf 3506473)) (node (node (lf 1859747) (lf 139654889193596) (lf 1859747) (lf 1859747)) (lf 8560226109437932765320) (lf 62129722662957) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 7315497029) (lf 69826572574799)) (node (node (lf 84122371432581) (lf 16644243480) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 12470404365078690807826) (lf 8255135803)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 14832738461) (lf 3416479)) (node (node (lf 121508719763613) (lf 139651399532616) (lf 121508719763613) (lf 121508719763613)) (lf 13758931077) (lf 1612349146651181094) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 1171471) (lf 10469859356) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 1761367) (lf 16980599005)) (node (node (lf 5838659603) (lf 125356405981236) (lf 5838659603) (lf 5838659603)) (lf 68723570745373) (lf 69825364418639) (lf 3277077)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 113812943986823) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 7674638256168252850316) (lf 15435874334) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 1794139) (lf 17114833145)) (node (node (lf 10330320810210796666888) (lf 1925312) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228243487) (lf 1585320401457348688) (lf 3211553)) (node (node (lf 123708011454621) (lf 16108052592) (lf 123708011454621) (lf 123708011454621)) (lf 12101424440460528091144) (lf 9150666052579048063144) (lf 3359063))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 123709085573321) (lf 1859763)) (node (node (lf 29138736029715) (lf 15033720928) (lf 29138736029715) (lf 29138736029715)) (lf 170427658059798) (lf 68725987057755) (lf 16712081601)) (node (node (lf 120407060603027) (lf 16107724912) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 59930162274341) (lf 3244331)) (node (lf 29139809902597) (lf 876621) (lf 68726792429613) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 14698602707) (lf 17114816731)) (node (node (lf 6641530511650192507012) (lf 11275165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8254873627) (lf 53332690034775) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 14362173526) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 47834058006599) (lf 131407143526567) (lf 3277117))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 5302181903) (lf 62129856946225)) (node (node (lf 9961593105864873598982) (lf 139648446742556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8855301943827497320616) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 5838659591) (lf 131953475846196) (lf 5838659591) (lf 5838659591)) (lf 103916399665309) (lf 123710025162959) (lf 3473689)) (node (node (lf 53328528793625) (lf 15772450916) (lf 53328528793625) (lf 53328528793625)) (lf 127008023109831) (lf 136904835915945) (lf 3457353))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 53331750412361) (lf 811091)) (node (node (lf 1543675923) (lf 16912449566) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 8255135771) (lf 17114800353)) (node (node (lf 1261025489527668744) (lf 17047224446) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11732696719070832476190) (lf 1585320401323032608) (lf 3309861)) (node (node (lf 864779649611399312) (lf 16913358972) (lf 864779649611399312) (lf 864779649611399312)) (lf 114912455614661) (lf 1007723) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 15906250925) (lf 123709085556937) (lf 16712130791)) (node (node (lf 29138736029701) (lf 1925283) (lf 29138736029701) (lf 29138736029701)) (lf 12953493657) (lf 53332555702301) (lf 1144052860462170304)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 1859779) (lf 13134568224772871192612) (lf 3178801)) (node (lf 55528894275589) (lf 1679555) (lf 132507057823949) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 6912598055) (lf 13758931085) (lf 132507192058063)) (node (node (lf 1155085) (lf 12886179868) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 14832787605) (lf 2072701)) (node (node (lf 47830433718291) (lf 138549740404776) (lf 47830433718291) (lf 47830433718291)) (lf 12550824091) (lf 69825498701911) (lf 3326221)) (node (node (lf 34636696870935) (lf 138552827412566) (lf 34636696870935) (lf 34636696870935)) (lf 47833655336967) (lf 9076870068535266394278) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 1333091880732491784) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 113261375774854) (lf 12080021534) (lf 113261375774854) (lf 113261375774854)) (lf 3557187603) (lf 122609976533143) (lf 1720444884832075838)) (node (node (lf 117657945956498) (lf 1572931) (lf 117657945956498) (lf 117657945956498)) (lf 106115557073053) (lf 1008928926708973774) (lf 3277083)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 7896134315035445444742) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 13355786375) (lf 12886081552) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 62127843418185) (lf 2056439)) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 16846135515) (lf 17114603713)) (node (node (lf 720660063086346376) (lf 14362894422) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953575585) (lf 15101304993) (lf 3375401)) (node (node (lf 811043) (lf 138554572243056) (lf 811043) (lf 811043)) (lf 128107132035269) (lf 2056427) (lf 3244381))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 123709085524113) (lf 16577781975)) (node (node (lf 86321931657363) (lf 16912449571) (lf 86321931657363) (lf 86321931657363)) (lf 12953395353) (lf 12839492372788972978204) (lf 3187075)) (node (node (lf 33537050976269) (lf 123158724870216) (lf 33537050976269) (lf 33537050976269)) (lf 11953832472922519257092) (lf 1062977070778040484) (lf 3424565)) (node (lf 125906229469349) (lf 1794243) (lf 130307497500845) (lf 3424613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 6241787981) (lf 69826572574823)) (node (node (lf 110510650499207) (lf 10201423896) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 6107619411) (lf 8389615675)) (node (node (lf 10537345173) (lf 12886278184) (lf 10537345173) (lf 10537345173)) (lf 136352328220840) (lf 16980386013) (lf 3293443)) (node (node (lf 88521223397525) (lf 131954818023496) (lf 88521223397525) (lf 88521223397525)) (lf 13490495621) (lf 61029808365607) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (lf 127005338427527) (lf 1695823) (lf 9372026984762366017742)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 14094467220) (lf 14020088513050138345532)) (node (node (lf 47830433718279) (lf 109963242962996) (lf 47830433718279) (lf 47830433718279)) (lf 33538661785629) (lf 69825364451415) (lf 3358995)) (node (node (lf 86441664369572614550765582) (lf 15772418144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3342661))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (lf 11342749833) (lf 16040714439) (lf 16175194345)) (node (node (lf 6493974569610265067656) (lf 14362001438) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 1108003719927611542) (lf 17114783983)) (node (node (lf 13745439023113) (lf 15302393956) (lf 13745439023113) (lf 13745439023113)) (lf 4228341791) (lf 53332690051105) (lf 3359007)) (node (node (lf 106113677893785) (lf 138553901154406) (lf 106113677893785) (lf 106113677893785)) (lf 40136939708425) (lf 136905372803241) (lf 3359055))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 62127843385361) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228177943) (lf 14698569883) (lf 16980517057)) (node (node (lf 10404369013426501156891) (lf 15436636262) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 565315) (lf 15504023779) (lf 3522857)) (node (lf 1351717) (lf 1044945627757707400) (lf 68727060930637) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 7315628109) (lf 69826572574767)) (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 1761491) (lf 17114833147)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (lf 4228358203) (lf 16980353181) (lf 3449251)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 15369543813) (lf 1612345298024710182) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 5436465167) (lf 9372022478413690945710)) (node (node (lf 17043571204103) (lf 131951865233436) (lf 17043571204103) (lf 17043571204103)) (lf 106114751733905) (lf 52232641470535) (lf 16980484317)) (node (node (lf 2080563207) (lf 126455917625396) (lf 2080563207) (lf 2080563207)) (lf 11658617006051033448476) (lf 69825364418591) (lf 3375385)) (node (node (lf 18144022470673) (lf 139653010145376) (lf 18144022470673) (lf 18144022470673)) (lf 127008023060679) (lf 136905372803303) (lf 3375433))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (lf 10994736881380318609442) (lf 16040714383) (lf 1007715)) (node (node (lf 7674638256168252850312) (lf 876574) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 6376104027) (lf 17114833137)) (node (node (lf 1261025489527685140) (lf 16107700336) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8523341871) (lf 1585320401457348640) (lf 3244321)) (node (node (lf 106113677861009) (lf 2031723) (lf 106113677861009) (lf 106113677861009)) (lf 1477220814650114056) (lf 893035) (lf 3408215))) (node (node (node (lf 22541666164743) (lf 85772107743256) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 132505178595529) (lf 1728691)) (node (node (lf 29139004465171) (lf 15302156388) (lf 29139004465171) (lf 29139004465171)) (lf 170428463366166) (lf 53332555816989) (lf 16711950529)) (node (node (lf 120409073885339) (lf 2031683) (lf 120409073885339) (lf 120409073885339)) (lf 1614019) (lf 1603340847750594628) (lf 3260715)) (node (lf 55528894308389) (lf 876635) (lf 110016382146554406048989228) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 2751782919) (lf 14027432077) (lf 110621361578709332567638062)) (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 14430134419) (lf 17114816699)) (node (node (lf 1237015) (lf 15771959336) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 15772336214) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630151028807) (lf 127008828350631) (lf 3211583))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 1333091880732508196) (lf 7449862223) (lf 62129856716849)) (node (node (lf 113809185431687) (lf 286750) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 118207768879251) (lf 16644472884) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021045) (lf 140202833862871) (lf 3490073)) (node (node (lf 53328528793617) (lf 131956697071716) (lf 53328528793617) (lf 53328528793617)) (lf 118211393151111) (lf 128108608430249) (lf 3490121))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 62127843434569) (lf 811059)) (node (node (lf 5570207763) (lf 17046683678) (lf 5570207763) (lf 5570207763)) (lf 1387141674136010772) (lf 104576584825608357357961242) (lf 17114800321)) (node (node (lf 10268893333) (lf 13422362691) (lf 10268893333) (lf 10268893333)) (lf 140200686117051) (lf 15101321437) (lf 3211559)) (node (node (lf 1008911880453062808) (lf 17046683755) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 110514274869385) (lf 1941739) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 132505178579145) (lf 16712130775)) (node (node (lf 29139004465157) (lf 16107462768) (lf 29139004465157) (lf 29139004465157)) (lf 16711688373) (lf 68725987057693) (lf 1144052859925168320)) (node (node (lf 51131384569883) (lf 17046683715) (lf 51131384569883) (lf 51131384569883)) (lf 1613893) (lf 1603340847750348836) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 132507057823917) (lf 3309923)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 6912532487) (lf 15906611405) (lf 132507192058031)) (node (node (lf 42333143932933) (lf 10469531676) (lf 42333143932933) (lf 42333143932933)) (lf 16040452239) (lf 14161584277) (lf 68726792364093)) (node (node (lf 17044108140551) (lf 139649252048936) (lf 17044108140551) (lf 17044108140551)) (lf 1548349) (lf 53332690001951) (lf 3211535)) (node (node (lf 52231030431771) (lf 139652339056726) (lf 52231030431771) (lf 52231030431771)) (lf 56629748359175) (lf 8781695141208057757862) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 11342766245) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 1572894) (lf 1187857) (lf 1187857)) (lf 483379) (lf 135804653068439) (lf 1720444884831944766)) (node (node (lf 117657945956486) (lf 1597632) (lf 117657945956486) (lf 117657945956486)) (lf 103915996946589) (lf 1144037465621479630) (lf 3293467)) (node (node (lf 53328528744465) (lf 15435915366) (lf 53328528744465) (lf 53328528744465)) (lf 8486430125394151096454) (lf 136904835899593) (lf 3244363))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 62128917192781) (lf 2023651)) (node (node (lf 12013707411) (lf 1572899) (lf 12013707411) (lf 12013707411)) (lf 12685058213) (lf 14832853147) (lf 16980582641)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 1581245) (lf 1013431976714698912) (lf 3408169)) (node (node (lf 1351843) (lf 139654083887216) (lf 1351843) (lf 1351843)) (lf 128107132035209) (lf 1941613) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 132505178546321) (lf 2040041)) (node (node (lf 10268876947) (lf 16912769148) (lf 10268876947) (lf 10268876947)) (lf 16711688361) (lf 15101305051) (lf 3195139)) (node (node (lf 51129237020685) (lf 125357748158536) (lf 51129237020685) (lf 51129237020685)) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 3473717)) (node (lf 125905424130181) (lf 1925339) (lf 8855504637150434525356) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6a4f3c39b0965 0x1fb24f4c085011a 0x27b639989eb9066 0x1a0c35f49ef8a9e) (w 0x98a4f9c35113e3 0x1afa1abc35706b2 0x24400d43598ca2 0x20f43fd49f58112)) (q (w 0x12e24fbc81b0ff7 0x27e639787170f9a 0x27f628f89fb82a6 0x12e2054c41d0151) (w 0x14ec26049ff8a3e 0x21243e64a018cf6 0x12e4502c7af1407 0x163c32b82ec940f))) (q (q (w 0x1c4438988090f1a 0x86425c87d30faa 0x21243c247118736 0xbac505c72f1413) (w 0x27ca506c2b9029e 0x20f441d4a0f8a4a 0x1a84509c7eb1423 0x13cc50bc54f142b)) (q (w 0x1cc0034a198bd6 0x84c1744a1b80de 0x1db40fb824f069e 0x1c0437e87030ea2) (w 0x1af250ec0070df6 0x2dc0654a1f8c0e 0x1cba510c4010156 0x289625a8a239406)))) (q (q (q (w 0x289e35f865305d5 0x1c3c389884d0f1a 0x12d2514c7d10faa 0x40400d4a2b8cb2) (w 0x28b625184a5007e 0xbaa517c6670949 0x28ce0998a318572 0xefa51ac67b0989)) (q (w 0x28de26184c50cfa 0x20e451cc849108d 0x28f612382e49477 0x130e26186610991) (w 0x129a264c5350752 0x29060898a3f870e 0x1a84521ca111035 0x3cc1684a458c76))) (q (q (w 0x27fe09189fe948f 0x29264a88303120d 0x1b8c525c6e11289 0x26b43778952949b) (w 0x162a527ca4d135b 0x20f43a04a518ac6 0xc0452447418fd6 0x1b5c366895294a7)) (q (w 0x2794371895494ab 0x20dc3de4a5794aa 0x405a83f10e3e 0xbf448d40038006) (w 0x1c7e52480b594a6 0x211c524c8490fd1 0x1c5c413865a94b3 0x296e419877c904f))))) (q (q (q (q (w 0x254252ec3b100d5 0x29864f18a5f8da2 0x1f4a531ca5713c2 0x1de2532c8091042) (w 0x170c2bd4a679412 0x29ae52487cc94d3 0x1fcc3f84a6d8966 0x5aa538c55114df)) (q (w 0x154218ac4d5062a 0x1dec16944d58fd6 0xebc2634a738e1a 0x21e417f888c94eb) (w 0x1aea53bc71f10ea 0x29ee2598a798ca2 0x128a53ec83d0fd5 0xec42614a7f8702))) (q (q (w 0x22fc0e388929503 0x2a1642488389507 0xba2543c3810955 0x177c35a4a898f0a) (w 0x19dc4cf4a8b89d6 0x212440c4a8d8ce6 0x1904548c803151f 0x1d0e38987429527)) (q (w 0x2a561938321049d 0x1f0a54bc7e90aa5 0x93c1f887710fce 0x2a6e06f801a9533) (w 0x29ea54ec1030035 0x6a21ac4350872 0x1c2c3b94a7b8762 0x123c2524773849e)))) (q (q (q (w 0x2a8632b8572953f 0x1002551c50f0949 0xfa2552c5030a1a 0x1dea553c3e70822) (w 0x25c400d4aa9907a 0x1fcc3c0497191f6 0x2ab608084aa9557 0x29ea557c3810a1a)) (q (w 0x21244014a7b86e2 0x1afa559c7f91563 0x1dc41274ab58d12 0x2a3e54788468ee3) (w 0x10642004ab78c82 0x5b42744ab989b2 0xd6425a4abb8932 0x4e409b801a957b))) (q (q (w 0x22e4461801a957f 0x2b0627b81849187 0xbdc114825b0591 0x2504561c1e105fe) (w 0x100426e867101c6 0x261425284a70832 0x1c5c3c282ec958b 0x1a6a564c779158f)) (q (w 0x8a4338825b09ba 0xbfc36b86e31586 0x6c01f84a31282 0x78451b8ac501b6) (w 0x20fa562c48f130a 0x1a941688a5b94b6 0x2b2e07984f70656 0x2502552caa51459)))))) (q (q (q (q (q (w 0x2b2c341898d0dae 0x20cc41f4acd8572 0x2b4652d86a4959f 0x44c54e4ad385ae) (w 0x129c5668927153b 0x100428584191316 0x123c55288a309b2 0x250256ac1e1130a)) (q (w 0x249c566898b0dc6 0x128c01f801b0206 0x2a944518ad5094a 0x26141de848f158a) (w 0x1a40f0867506e2 0xbfc4a149858b2e 0x2b3627b86a4958b 0x1b8c4cf899d0d06))) (q (q (w 0x1c3c41f89430dae 0x24340f782d70efa 0x1b8c4a14ad5958a 0x100256bc32b133a) (w 0x129c2558491083e 0x8fc13d8207007a 0x26441c2857b0afe 0x24a40798ad715aa)) (q (w 0xb9256ac99703c2 0x104c1a183eb0066 0x6c1c084ab0a16 0x19bc24884930802) (w 0x2b6626e867095af 0xe0400d8401058a 0x2b5c25384a5070e 0x94412d8ad7953a)))) (q (q (q (w 0x2b5417b82f90452 0x19d44cb81e102ea 0xe0408784aa95ab 0x124c200801b0a1a) (w 0x2a1a56dcaa50922 0x12442008a878a1a 0xfac20984aa95bb 0x124c20089f50702)) (q (w 0x193437b49f58922 0x13743658adf8c06 0xf5420084d90a02 0x129c2528381070a) (w 0x6a4fac37113ea 0x27d4570c10901fe 0x6f42a849f586e2 0xe3426e851095c7))) (q (q (w 0xe3625384a5154a 0x1292572c48f0989 0x2b8455cc4a71572 0x2b9e24784c515c3) (w 0x123c0ab838d157d 0x2244369888a871b 0xb243568670957f 0x2b9c0ab8137094a)) (q (w 0x8a412d825d091e 0x28de55c8a3695d3 0x177c2f0857d1105 0x1dec41e875e95d7) (w 0x19c435684a495db 0x7841d589f495df 0x27d62cc859300d2 0x220c578c3850afd))))) (q (q (q (q (w 0x19c2579c1e703de 0x44456e4af58d32 0x94412d8ad7154a 0x2b441674ad78452) (w 0x224256ec32b09ee 0xc1456e86d70d06 0x21dc15c822d15e6 0x1b8c43c4af394ee)) (q (w 0x2bcc57cc88f15ef 0x1474365889095e7 0xbdc17c8ad695f7 0x21bc5798ad783c2) (w 0x19d41b883ab15b6 0x165c2c9806903c2 0xfc54d4af39112 0x2bdc28884a3094a))) (q (q (w 0x5d40f085430ce2 0x12cc1a28afa9537 0x2bee3c287cd05d2 0x79c3418aeb157d) (w 0x20e416786a50d52 0x13dc57d87170ef2 0x121415c8af7111e 0x8441c983711536)) (q (w 0xcac57c4a9b80d2 0x12cc28f8870957f 0x1f343be82d10cb2 0x20e441f87170e1e) (w 0x13dc25286a501d2 0x1a0457b888f0a22 0xfec2228a9b0cce 0xe4c1b884ad077a)))) (q (q (q (w 0x2afc0ba80690a86 0xfc06d801a8efb 0x138c25184a5098a 0x28da54dc48f09ba) (w 0xc1456180e301be 0x8b454d8671146f 0xed42478a770802 0x7841b8877d10fe)) (q (w 0x22242cb859900d2 0x21dc2c9867515e6 0x28de2478a368efb 0x2afe36b825b0d35) (w 0x19c4182822915ee 0x29dc247822d146e 0x1df41f983f7077a 0x165c03481e106e2))) (q (q (w 0x1df633a8af31112 0x7841828abf0451 0x2b0e1168a76957f 0x6c0878173032d) (w 0x8da57dca2d0926 0x1aec575863503ce 0x20ec3b288510d42 0x1fac3f8883d0e26)) (q (w 0x147457d84eb0a9a 0xdc41fd83b510fe 0x123c55246358d06 0x1a40f08371077a) (w 0x222c23186348fe3 0xd7c12d8891111e 0x1b5c37186ed06c6 0x8440f083050452))))))) (q (q (q (q (q (q (w 0x164c43e859700d2 0x2bcc3be886f0fe2 0x18d653b822d1112 0x1f423bec4eb0945) (w 0x12cc42687d19066 0x2bae17b88789113 0x20cc3d946358c6a 0xf4457dc7ed15e7)) (q (w 0x20cc3c44afd8aa6 0xba4580c84d15ff 0x283c4384b038d7e 0x215603e8854960b) (w 0x1db4583c8310e01 0x9ec3004b09800e 0x1d82585c57b0afe 0x12a2586c81d1066))) (q (q (w 0x2c1c3df4b0f89d6 0x1a8a583c3f1000e 0x28542a64b118bbe 0x1c3441d86a4942b) (w 0x2c5650986a49627 0x29243c24b178aaa 0x2c6e1c78b0a9633 0x1efa58ec2b9059d)) (q (w 0x193c2b84b1f9062 0x2c8e28e84b29643 0xba2592c5f90af5 0x296435f4b278572) (w 0x1c2638587089653 0x1532073c2c501cd 0x1494385c85114de 0x1fcc3ea4b2b941e)))) (q (q (q (w 0x8da596c78d0fab 0x1a443384b2f83de 0x14941a88b029663 0x29f43bd4b038d06) (w 0xb4a53ec2d10aaa 0x284c2aa4b3383ce 0x29b6536854e966b 0x251a59bc4630aa9)) (q (w 0x1a842ef85e10af6 0x2cee58a854e9673 0x12e259eca6b0a9d 0x9041144b3f965a) (w 0x1a5c13142418526 0x2d0609484b88d2f 0xf443d787170f9a 0x2d0e1c9846300fe))) (q (q (w 0x12e45a2cb2d05d9 0x2d2609482b9168f 0x2d225a1c51d1685 0x6d445f4b4b8a3a) (w 0x27f609189fc969b 0x1eda5a7cb4d117e 0x2d4e3b28b518fe6 0x2d56231823b07a2)) (q (w 0x1ce25abcb491241 0x2d660aa87398e2a 0x1a5adc4690aa5 0x2a225aec7030e02) (w 0x27bc0aa4a898e2e 0x2d7e03c815293df 0x53a5b0c49515e9 0x10343504b63822e))))) (q (q (q (q (w 0x1d864f5876096cb 0x1e3a3b3c7150ecd 0x2d9e17489eb8e2a 0x2da62aa8afb0799) (w 0x24d2111c22304c5 0x24b449085e10dda 0x2db623183d096d7 0x1c543c14b6f80fe)) (q (w 0x2c26584824e8e2b 0x2da25b8cafb0aa9 0x217403f8463037e 0x2da64a08907129e) (w 0x93a5b9c4630795 0x195c1744b758eda 0x2de632886a096ef 0xfc25bdc64f0add))) (q (q (w 0xcd413147bf8f7e 0x208440f4335867e 0x190c40fc7ef067f 0x2dc45b64b7d8aaa) (w 0x2bec1e54b7f88c6 0x1b3436989dc9703 0x1dec41e87309707 0x1ee43b38238970b)) (q (w 0x241c4a7807f16da 0x20843da4b879282 0xb225c4c7350f6b 0x6d446240e581ca) (w 0x5544f685549717 0x1c0c3808a1a971b 0x2e3e2fd857c9437 0x28725c8c12105dd)))) (q (q (q (w 0x6ec44e4b9383da 0x2e5e5058152972b 0x1bee37e86fb000d 0x2e4a37ec3511721) (w 0x1d7c11b4b9383de 0x1d8e41087629733 0x6ec2a74b9b8e6a 0x2e7e5a284b6973b)) (q (w 0x1a5a5d0c1290572 0x2c0c46346978bba 0x27f60da89fc9747 0xbba120c1e10481) (w 0x2e141694ba5868a 0x2e4a5d4c155174f 0x46c0928349054a 0xbb4174823b0472))) (q (q (w 0x1c5c38987850eca 0x1fc5b687af0f6e 0xae417647138572 0x2e4e03681528f6f) (w 0x2eae292851d118d 0x2eb607484eb0949 0x98616482610801 0x129420c80e30a02)) (q (w 0x19c25d7c4a715de 0x1ab4285850104c2 0x36c00d803f0946 0xed424784c5175e) (w 0x1a40f0867506e2 0x2b5445242618b2e 0x144c1308baa95ab 0x118c5c0855284c3)))))) (q (q (q (q (q (w 0x2b541c98b569757 0xebc1d5894d15b6 0x1a410881e106e2 0x1b8c13085970b26) (w 0x1db454a82d095ab 0x1d400387010e06 0x55408d8125069e 0x1dec39982ed05d2)) (q (w 0x1c5c386870f0f0a 0x154c3f487eb0fda 0x250415c80f308c6 0x24f44a58921129e) (w 0x8445ca889d11be 0x1c0637182610dbe 0x143c516848f1285 0x1a40f083710e02))) (q (q (w 0xe4c5ab8ad50dc6 0x18d437182610422 0x2b5a130c69d14ae 0x1a7452b47018756) (w 0x19d41b887008e07 0x1c062cb859300d2 0x129420c85010801 0xdc41de848f094e)) (q (w 0x25045a1894e8e1f 0x1c0438783b51286 0x1a454e86df0dc6 0x984381837103c2) (w 0x974114470f8c6a 0x1a40f0822d0e1e 0x1c3c17c89068e1f 0x153a130c6e304c2)))) (q (q (q (w 0x1964176470f8fd2 0x3345b44733896e 0x13ac0c8818d06ee 0x1a6c36984a5094e) (w 0x98431a83930cce 0xdc41de843d07f6 0xe3c2bf476d80d2 0x2a5600d8adf145b)) (q (w 0x1db433886cb0926 0xbdc16c82df0686 0x165c2cc85930cea 0x98417c81e1153a) (w 0xa6c12d82510a86 0x10f41f982930532 0x1c041b883bd088a 0x1cca16cc06904ba))) (q (q (w 0xd0a16fc7850f9a 0xed42478aa505ee 0x1a40f0837105b2 0x97412d825104c2) (w 0x19c4162813a85b3 0x131420c840109ba 0x123c55c84a5094e 0x2a742cb8675076a)) (q (w 0x9741b881e100d2 0xb143658a948687 0x1bda399c66905b6 0x180c333864d0d96) (w 0x1db60208205094e 0x129c2bc864d170d 0x1db400d820b0926 0xe4c39982e503ce))))) (q (q (q (q (w 0x16642c982110cea 0x78454e86350b2e 0x9442a1826105f2 0xfcc16c82930532) (w 0xd0c1de8445087a 0x1a412e870106e2 0x1fc0a942d985ee 0xbe416c82288687)) (q (w 0x55216cc06903c2 0x7bc11c470181ea 0x2534552889c8e67 0x22b438988ae8edb) (w 0x2a9444c8895113e 0xbfc376822904ba 0x7841c983710eda 0x27723e6c0690422))) (q (q (w 0xbfc376891d0e26 0x274c47e897312a6 0xe4c15c87cd1596 0x2a6c55f47138422) (w 0x1f3617f8a370ce2 0x254a389c48f0e25 0x275451b889585fe 0x1c4c34086830ce2)) (q (w 0xebc1da848f130a 0x165c034867506e2 0x1c4e16c82610c6a 0xef244fcb4b1339) (w 0x1a40f0837115b6 0xae45a58ba2930b 0x18d41308713113e 0x33a389c3930422)))) (q (q (q (w 0x194c352489f80da 0x20ec54ac2d1146f 0x1fac41dc70d0ef6 0xa6e14d80bc954b) (w 0x1fc64c283af0fe1 0x261639b8aab05a1 0x3d403884f3160d 0x2aae0a781530aaa)) (q (w 0x251c0a48b330af9 0xddc2ef85e1079a 0x2aac2a38b390d42 0x1fc41d5894108c6) (w 0x1de43d787e91072 0x2b2c38b889d0e5e 0x1944244851b05be 0x2e845a481290a2a))) (q (q (w 0x165c2c982110726 0x24f446f82b90c6a 0x9844a9894d1296 0x13dc1958a7c9573) (w 0x1db42318b9501e6 0xed424789410fe2 0x253c55c8943075e 0x25544a9894d0da6)) (q (w 0x18d403481e106e2 0x29f615c871304c2 0xebc2aa84631319 0x2e84386899f0fd6) (w 0x2b2c16886510ef6 0xae41c980f30656 0xb7c52485548e1b 0x267c4c6812908c6)))))))) (q (q (q (q (q (q (q (w 0x22d43f883b50756 0x18d410883930e1a 0x1fa4555470d93b2 0x122416f87170e5e) (w 0x26345d0812908c6 0x109c1da83ab133e 0x13dc27688b50fe2 0x18d410883930e1a)) (q (w 0x27644bb890113ae 0xf340a482d28e1b 0x2c2c2be837703ce 0x1a842ef85e1137a) (w 0x1c5c3bc87af1072 0x118c328854705be 0x26345d08b490252 0xfcc1da83ab133e))) (q (q (w 0x1c340dd88b50fe2 0x1bb452b89d913be 0x1c4c15c8a7d0dae 0x165c2c982110726) (w 0x154a1e6c2610c6a 0x14742c9c4b914d6 0x1c4e5c481528e1b 0x12aa38bc1231189)) (q (w 0x6d445e477b871e 0x24ec49a84630e1a 0x24a409486d70dda 0xe4c1e689271242) (w 0xeac1da82d90c6a 0x3a45ac87f49493 0x1f344904a7d8a9e 0xef424783cd1266)))) (q (q (q (w 0x9842cb837103c2 0x19d40348a4905b2 0x24ec36b89208f9b 0x13dc3f4854f0a3a) (w 0xb7c44d88490376 0x24e449981290fe2 0xe4c10883cd1252 0x292416c82610c6a)) (q (w 0x2a52130c7cd075e 0x248216cc8430f02 0x98416fc2fb0602 0x31c20b8480879b) (w 0x21243ae4635819e 0x2ba23c2c7850f9b 0x19d40f083b50606 0x9842cb806906e2))) (q (q (w 0x22fa2cbc3cd0596 0x1c360d5870d0266 0x2ac3f8c4931545 0x3340ad808d13d2) (w 0xdc41c9870d019e 0x236224843d07e6 0x217403e82a716a9 0x25044a78463011a)) (q (w 0xe4c10886e31286 0xa4c1288371077a 0x1a40f0822d0452 0x165c1308a530dbe) (w 0xa644fa408d94ae 0x904114825104ba 0x78404683030602 0x9842a180690cea))))) (q (q (q (q (w 0x9061808952811b 0x1a82046c08d04c2 0xc0445f42938bc2 0x2b9a386c2610b2f) (w 0x2c0a4f4c371076a 0x23410889f58572 0xca4351470d8e1a 0xc044aa4a498bd2)) (q (w 0x1c363868261152b 0x2272555ca6b0a99 0x4cc5a34ab98656 0x250c15c88bf0a3e) (w 0x1c3436b83930422 0x2b841c686ca957f 0x8a412e829913d2 0x19d40f0848f0606))) (q (q (w 0x150c2cc806906e2 0xed4130808d0d3a 0x2361e6870d157e 0x98635d8a8f0c79) (w 0x15f21c6ca6705a1 0x16662bf83cd8836 0x22d2386c3770955 0x1bbc4aa49e98a12)) (q (w 0x2b5604689af157f 0xfaa56bcb0d0475 0x1b5c4a24adb8066 0x23456a86d515bf) (w 0x2b8624784a695ab 0x15c2573c8490ff1 0x2c1e1698ae98cae 0x1e7c41987830ffa)))) (q (q (q (w 0x12e23c1c845107e 0x162a599c39b0a5e 0x2d0e25b8b398caa 0x1aea0a6c0e90299) (w 0x59454c4b478c0e 0x2b9c4234b4b82c6 0x2ade55b86ba908f 0x1682573c8331099)) (q (w 0x2d5633a85a90ace 0x98a5abc0a50335 0x2b3c3fe4b598c46 0x2da629a84c0959f) (w 0x2e1e24a85330981 0x131a5d0c497098d 0x1e44304ba3891e 0xcf41314baf80fe))) (q (q (w 0x2a144014bb18666 0x158c2f0858d0d46 0x2ece223862c950b 0x2ed630886131531) (w 0x2a725dbc6550b1d 0x20cc40e4a9d86e2 0x2eee403863d1773 0xd241a785271531)) (q (w 0x1aec21584090bd2 0x2134320863d0d7a 0x201c42488331032 0x1a0c10c85911006) (w 0x20643204bbd8c0e 0x2eee5dd858c977f 0x2f062b186070bc2 0xbc25e1c52f13e5)))))) (q (q (q (q (q (w 0x21343c586c30ca6 0x201c40488331042 0x2f1e327858a978b 0x1e7c32b878f05e1) (w 0x2f0c5e288530b1a 0xbc61a881330a5e 0x1e423c7c8330ff9 0xc5e18b87891066)) (q (w 0x2ada3c4cae7100d 0x208440447918d06 0x1f363e688028ffb 0x58405780b11611) (w 0x6bc0d281a702c6 0x2c62f086a2815f 0x15da0d7c3930b49 0x20843ff48038792))) (q (q (w 0x202601a84aa8fff 0x16823d9cbb90f65 0x12da55bc2110726 0xddc2b94ae7976e) (w 0x2ee602e85a0976f 0xf4a5e2c10b094d 0x119c1e94bc986ee 0x1c2638480069797)) (q (w 0x130a5e6c5330985 0x9d42c04bcf8a6e 0x2f4e03e83d297a3 0x2f564ef82a710d9) (w 0x1632178c60705e1 0xecc1f44bd78ac6 0x2c004814097b3 0x2f6e303863c8283)))) (q (q (q (w 0x163a5eec0390335 0xfa25efc39b0ac6 0x4f25f0c47b0b62 0x1b0209ec13f0022) (w 0x20cc403413f8f12 0x2f8e28384a4900f 0x26e25f2c5670b35 0x28141e84be78ace)) (q (w 0x2fae13a857c97d3 0x2fb642e82a7129d 0x1af23a5c79f0e95 0xecc5f04bef8d06) (w 0xfc458f87a297c3 0xe413c820a963f 0x2a601d80a897e3 0x2fc214dc0610535))) (q (q (w 0x7841154bf183be 0xb260f182c88457 0x18ba2eec5dd0d35 0x1764313462f8bb2) (w 0xf061b883c08c4f 0x18a2315c5d90c55 0xdc41df46298bb2 0x15a61ba8568877f)) (q (w 0xe421dec3710779 0x784114439186de 0x18b62ec862c8453 0x18022ffc5d70bfd) (w 0x175c30146018bae 0x82e0ef820a8c07 0x832103c1df040d 0x77c107420d83be))))) (q (q (q (q (w 0x8260ef8208841f 0x2eca072c31d01c9 0x173c2f8431d8bb2 0x17be2e785ee8be3) (w 0x1232110c1db0441 0xd9c1bf448d86d6 0xe961b483a486ff 0x185a1d3c369074d)) (q (w 0xd9c1be46178ba2 0x18662e8861886fb 0x159230ac5d10c29 0x7640fb45658ba6) (w 0x7e60ec81f883ef 0x10d234dc1231665 0xff454d44358a5a 0x2cce2e88bb49537))) (q (q (w 0x28823b6c93f0ed9 0x76450e4a21802a 0x1c1e383800683b3 0x1a37fc6ff000d) (w 0x1c9c06c40078e0a 0x36639480d88e0b 0x93a393c769049d 0x1dbc12747298ed6)) (q (w 0x1da63dd83f0849f 0xfc23b5c7bd07e1 0x1f0c1f8476f8f82 0xfc63e283f08f77) (w 0x123221dc7c70875 0x1f6426b448d8f96 0x15963fb856489af 0x196a3dec8290cb5)))) (q (q (q (w 0x20bc32d47c19056 0x196e416865a8f87 0x1c123a3c8490e8d 0x212421d47059092) (w 0x135e41e84d68877 0x1c8a3dec83d0f79 0x20cc3e047239042 0x1c963f987248f83)) (q (w 0x1d2239bc7f30e6d 0x1fcc06c47498fe6 0x1d163cf874481b3 0x1da2393c8350e4d) (w 0x20dc37f4769906a 0x1ca641b87288dff 0x1c6a3b5c8370ed5 0x20c43a9471b9062))) (q (q (w 0x1d6641887588ea7 0x1eaa3cfc8310f45 0x204c00347a39062 0x93e409824e800f) (w 0x1c823b7c8130edd 0x1f9c39f47218fce 0x1e963f387a48e7f 0x1c1a3d5c7e70f91)) (q (w 0x1f9c3dd47078fce 0x1c763ce871c8f77 0x6a1fcc3f90035 0xdbc00d437386e6) (w 0x1e764b4801a86df 0x6a1b2c3650035 0xdd400d437186e2 0xfd61fa801a86eb))))))) (q (q (q (q (q (q (w 0x6a1fec3fd0035 0x258c00d47c59212 0x1f264ac801a8f8f 0x6a3e5c93f0035) (w 0x25e400d47d992ea 0x1fce4b6801a8fcf 0x6a3fbc95d0035 0x21ec00d481392ce)) (q (w 0x20a64b0801a9043 0x6a415c9250035 0x228400d482d90be 0x6600c84008037) (w 0x1002417c8e50801 0x54200400f801e 0x100647a882e802b 0x3922b4c1e50ad1))) (q (q (w 0x23cc3ce40e583c6 0xd9647183648f3b 0x15921bac1e506e9 0x23643e241dd83ba) (w 0x1f1647787c68acb 0x1f2a3e3c8e70f91 0x23fc3ec47c991c2 0x1f6648187e68f97)) (q (w 0x1fda3f3c8f70fe5 0x23c440947f391d2 0x204e43988208fef 0x20aa410c8ed1051) (w 0x216c416482991ba 0x6e44b801a9057 0x1db2416c65d1535 0x24510476d91c2)))) (q (q (q (w 0x20c60f78b06905f 0x15da419c5df0b01 0x2a84167483583de 0x2245f0483783de) (w 0xaf415d8b08907b 0xb5c16881ed1093 0x16ec1c283ea90b7 0x1fec41b485f88f6)) (q (w 0x644b848379552 0x21ee4e8800f002a 0x1c543c78ae9059d 0x17843518845107e) (w 0x27ac175489783de 0xd445e188a190a6 0x1a82472c1330572 0x28440d280b102ee))) (q (q (w 0x2f0c429884b0e96 0x1784341852f06a2 0x23d61bb84a691d3 0x242623d85c907d1) (w 0x12e4244839d16b9 0x181c4974925896a 0x584382493f926a 0x8f4586864292b3)) (q (w 0x2576153807908d2 0x25863bf87ff0ae1 0x225c16789638c9e 0x234a4b3c5e103de) (w 0x194c4b349698242 0x2dbc4c44897912e 0x1a824b3c393075e 0x1fec50885710c9e))))) (q (q (q (q (w 0x25d623183d292db 0x17fa4bccb7107a5 0x86c5844a1d84f6 0x46c5ae4a21842a) (w 0x181c10c858c9537 0x7ac3b84aa18ac6 0xd3c1738349046e 0x2dc628b8ab4960f)) (q (w 0x2ece22c845f07e1 0x190c29085e307e1 0x2c1c5b88bb30aa6 0x1bc08d87090e0e) (w 0x2c1e0aa814f00e6 0x1ad25dac6890d75 0x29c17285ff0cd2 0x2f860cd8bf1014a))) (q (q (w 0x2ed25f9c5e30c75 0x2ed631b8bb30a2e 0x2ecc35e868b0ee5 0x55231bcb710c6e) (w 0x8645eb4bf581e2 0x1554545864297ef 0x54c173823a9517 0x190435c855297f3)) (q (w 0x2fee39c88248d73 0x23c5fec08712e1 0x1d9c39c8bf897ff 0x1eec40685f097f3) (w 0x300609287088be3 0x300e039806f0e11 0x1c2415f811b05d5 0x7ac10b82130ee6)))) (q (q (q (w 0x301611e823b03e2 0x46c603c2c105d5 0x30246018c049813 0x302628b854e980b) (w 0x2a2605c53910f5 0x66c2548be104fe 0x2a628781110d6a 0x4440cd8bf105c9)) (q (w 0x19a40544be18a1e 0x1c39640a997c2 0x1cb62778c088cd3 0x2c1c07587091766) (w 0x22fa5f0c06f00e6 0x4442524c0986a2 0x1f22607c50f181b 0x3ac0a74c118226))) (q (q (w 0x286c5ba4c138236 0x8642c74a1b97f2 0x1b0260bc563182b 0xf8a60cc3510a4a) (w 0x2a44584c1b875a 0x301260ec1ab0376 0x2d7260fc9eb0ece 0x3c40a98c21824a)) (q (w 0x1cdc6098b0717c2 0x11643df8c050f1a 0x2ecc60f885308be 0x45c5134b078e5a) (w 0x2f8626084c70a26 0x2a844e2867d075e 0x214c583875d1412 0x262447c8c1f1016)))))) (q (q (q (q (q (w 0x273c3968bb308c6 0xd444694b0792de 0x2c1e2478b07180b 0x19f41d78c0517c1) (w 0x2ac451c8aa1138a 0x123c3fa87e913d6 0x2fe46098c0297c3 0x2ecc4128c1f0e72)) (q (w 0x26245f0872d160e 0x25bc4e788f908c6 0x259e4b384c0960f 0xfc42898c1f0f72) (w 0x23e439685530d72 0x178c247896f139e 0x19f430689b90c86 0x1ae63208607138a))) (q (q (w 0xfc250dc3491435 0x304c50d8b71183e 0x1fd43f487391472 0x178c307860d0d72) (w 0x23e432186410bca 0x1ae64dc896f139e 0x2714289867d12cd 0x2bcc5378aa10aa6)) (q (w 0x206440e88231562 0x30744dc8b070d72 0x1ae61168631091e 0x1ae42478c0f1161) (w 0xea450046b993c6 0x259e2858a7e903b 0x130406e811314f5 0x140429c84e9094a)))) (q (q (q (w 0x23ec40e896710f6 0x286e33d868f091e 0x25a639c896902a5 0x25a43fa88251515) (w 0x286c4c4807f08c6 0x123c60e86b90d1e 0x1292347c22d0c62 0x1a3c4cd46b98226)) (q (w 0x25a607587068d1f 0x286e3038a931541 0x2a2e2b186070b15 0x3c00a80190f91) (w 0x1a3c19d89509527 0x2c1e10b82ec8d1f 0x276400780150fb1 0x6d40dd889297c3))) (q (q (w 0x3c23880d097f3 0x31a601c0a3011e 0xd2c35f4c1f814a 0x2a6e0928a9a8697) (w 0x15541bb80e9161d 0x1fc23183d302aa 0x18dc1a48772961f 0x4841754637976a)) (q (w 0x54c0788c00976b 0xba411981551826 0x27ac39c82bf0692 0x18dc5d988530ee6) (w 0x234a600c2a50546 0x30042a98c138a4a 0x25bc4e788f90e5a 0x1bf411981529803))))) (q (q (q (q (w 0x27ac39c88d30242 0x72c0544c238fea 0x308c60040a98676 0x306421c8b4a9803) (w 0x1d2442681a7034a 0x14941a8878d15fe 0x1afc51c872e8873 0xbac11986530296)) (q (w 0x129407484390dfa 0xd4409084eb09ea 0x1d2c0d244398a4a 0x18dc5a58aff90a6) (w 0x14941a8845908be 0x27ac51c8a268c6f 0x3002513c7f50fd2 0x2a4458833b183a))) (q (q (w 0xa9c434899b091e 0x8b4318868f12a2 0x15ba054c69d14c6 0x1a0c058433b8bc2) (w 0xcbe3c9832e8d1f 0x2eca3c9c3130e4e 0x155434283130ee6 0x1e62600c6a90d42)) (q (w 0x1e661878355049e 0x1e4a60ec0e90949 0x1e4e35486a10baa 0x3004611c5d50d41) (w 0x30962478c0c9803 0x30362478c0d1139 0x1552613c1b51195 0x1a92600cc010c72)))) (q (q (q (w 0x30ae1928c298d0e 0x1e4a616c67b0d95 0x234a600cc010376 0x304c4f14c2f836a) (w 0x2c3c2a78989103a 0x1ce45798a6f10f6 0x20fc42185030a1a 0x22c43c98c25108a)) (q (w 0x26e42f088f90596 0x1e4e24782a50546 0x282587c0e9094d 0xc940c18181004e) (w 0x2d2c5d9871d0ee6 0x117c3a288d30a32 0x153c2aa884508b2 0x273c47c82cb1802))) (q (q (w 0xa8c15385e112de 0x3ac6104027854a 0x7c45ba815502a6 0x28444b68c2b046a) (w 0x9c3fa87eb0e72 0x25bc4e788f90f26 0x27844dc85e11336 0x30bc15282a30152)) (q (w 0x13dc61288b0804f 0x23d42b7418389d6 0x27144b885630206 0x123c52083af0762) (w 0x149433d89e28f27 0x123c28988d30982 0x1b40a548f59336 0xe0425383e301d2))))))))) (q (q (q (q (q (q (q (q (w 0x131c29c811710f6 0x278c33d881d0982 0x266c0c180269803 0x21ea013c0a913c2) (w 0x129440e85030a1a 0x118c5be4c21891e 0x30860888c209863 0x193c30582151775)) (q (w 0x1e4c47a85509777 0x206c41187fb14de 0x2ff247ac99b0c86 0xe0425383e30206) (w 0xebc260853910f6 0x21a43b98bbb138a 0x23e422984691766 0x19ec520896f139e))) (q (q (w 0xcb447a848f103a 0xc4c4f18c211162 0x1aa435086850d06 0x234a189c5e11336) (w 0x114c60088f5941e 0x1e3c19f87930c86 0x20fc42087391472 0x262418988451072)) (q (w 0x266c2478c2f1862 0x2a44f089b90bc2 0x266c4f08183004e 0xa1c35e40278152) (w 0x1c9c3ba40a9850a 0xebc26043138556 0x1c243d347938cfa 0xd9c0168bbb86fa)))) (q (q (q (w 0x300660788b497fb 0x15c2610c11715c9 0xa0c1774c318ba6 0xa141744c33850a) (w 0x308e2e78c22986b 0x163a07dc66901f5 0xa0c5eb405380a6 0x1440294669850e)) (q (w 0x14e1a282e880a3 0x1aea61bc5630add 0x166a61cc5d50ba2 0x123c2544c3b875e) (w 0x30fe03f83d0987b 0x14842a9842d0d75 0x30c62e78c309883 0x310e2f682670d45))) (q (q (w 0xf42622cb7b0d45 0x2c846214c4788aa 0xac11c4c498bda 0x6400a87c49897) (w 0x123c53a4c4d801e 0x314661288b4989f 0x1f2a629c737029d 0x1d8c11d4c558226)) (q (w 0x2e6c11e4c578e6a 0x48445f4c5982aa 0x123c08884a898b7 0x2a4e4a68a9298bb) (w 0x1af262fc8110c29 0x4841764c618d16 0x319640e8a9298c7 0x319e25384190a21))))) (q (q (q (q (w 0x123c281850d18c9 0x31a600c837098cb 0x17be3dd880d0bdd 0x54a406c7a30f7d) (w 0x543f94c6b93da 0x265e4cb8019001e 0xf4a636c1b5118d 0xf8a637c55315f6)) (q (w 0x16443d84770702 0x207426084c70a72 0x31c61d8848f0cf6 0xc2a265c48f0995) (w 0x31d60a18c73845a 0xf4a63bc7cd0475 0x278a63cc7350f6a 0x9c4ed8c7b8db6))) (q (q (w 0x31fe6098c7d98ea 0x8e2640c50b10f5 0x205430a4c838432 0x194c05986c30e42) (w 0xbac02782190426 0x282451c81a70dfa 0x4840a9872f0e8e 0x2e5c177404f86a2)) (q (w 0x1c86567856e8167 0x158c5fb84330b1d 0x28e447a47478432 0x60c2a787e9102b) (w 0x60e4ed86e713c2 0x1aea3c9c48f0f25 0x20142c748f58c0a 0x266c63f8182972f)))) (q (q (q (w 0x9e0138c7518fa 0x60e2d883af07d1 0x31d6237847710f5 0x1bf463ecb01141d) (w 0x9e617802698ff 0x129425384190721 0x321e0058103190b 0x131426080670276)) (q (w 0x9c0a18677091e 0x322e03f89409913 0x131426080670275 0x323e3418b3a991b) (w 0x13ac53e4c918a4a 0xe4253ec4a3094e 0x129c20c8c93801e 0x27ac4054c95894a))) (q (q (w 0x148428b87ba992f 0x148428b87be9933 0x2a26544875c9937 0x2f864ec801917c1) (w 0x1b0253ec48f14f9 0x1b4c4aa4c9d8c0a 0x115402788be993f 0x29f41bb8c6f08ca)) (q (w 0x9c64f89410a26 0x13e6448c8b0c62 0x158c10c8c770b1d 0x1e3439b814a98ef) (w 0x2e6e5cd81529943 0xddc6374ca38476 0x17843214a7d94fa 0x13e027894e994b)))))) (q (q (q (q (q (w 0x13c231851314f9 0x13e64589411912 0x154a53ec4470d95 0x322e0aa8c8993da) (w 0x13e01382f7009d 0x329e08881130035 0x9c654c2f71699 0xec4634404f809e)) (q (w 0x9ec3014c698752 0x634062864d05ca 0x180e4028c16818b 0x305e1728bf10325) (w 0xcd40c882ad0199 0xb1407080c5182e 0x113404387d9018b 0x130426383e90896))) (q (q (w 0x10642818be118d2 0x29040888c51094e 0x276448188b5091e 0x19dc116886d08fe) (w 0x1b4c36f867f009e 0x1eac3b840e1804e 0x17ac2f6842f08d6 0x308c3508551057e)) (q (w 0x284453782eb034e 0x212c42889eb0e96 0x27cc0ed821310a6 0x484292868318fe) (w 0x3143e542ad86a2 0x14fc225844d010e 0x31a426084c707d2 0x140c15688ff13aa)))) (q (q (q (w 0x129c54f838109d6 0x19dc11685430222 0x123c52086310786 0x31644e894708fe) (w 0x21ac61284eb0559 0xf0c062886510ae 0x1b7c36980e10c62 0x9c02788bf0cfe)) (q (w 0x6400a87e6818b 0x319460640e1939a 0x300437b442f913a 0x10be2478543085e) (w 0x1adc37b8c0f1139 0x3142a1848f085e 0x13dc15640c5809e 0x1b7c64f894712a6))) (q (q (w 0x1b242d142ad8c62 0x19c2217c3af0f26 0x100c1628019105a 0x2a642b4806706e2) (w 0x148c3c98ae50982 0x123c52085130a32 0x21c081837088d7 0xe041f583e1094e)) (q (w 0x114c5d984cd1526 0x23844a5893d1482 0x8bc3298c62899b 0x27ac508896d0d42) (w 0x13342a887f50fd6 0x123c152877308d6 0x23844a5893d11be 0xd1c4a385e1129a))))) (q (q (q (q (w 0x8645cb47ab869a 0xe4c4b6860290cb 0x1e4c26081eb1292 0x251c247851308d6) (w 0x23844a5893d11be 0x11ae1a68347129a 0x84410c842f1291 0x21ae40f85508c07)) (q (w 0x25b45cc49d98c86 0x2764266877303d6 0xd1c1a687ab08d6 0x17844a588df091e) (w 0x21c1f3446b928e 0x129c0818c110762 0x1a84327856f06ee 0xbbc3c387fb1422))) (q (q (w 0x13dc2f0860308d6 0x251c42e8953129e 0x19dc366881d0242 0xf0c24782ad0cfe) (w 0x10e431b855088d7 0xd4451382a3054a 0x17fa21cc1210a4a 0x168c35a862d04a2)) (q (w 0x286c549894909c6 0xfa4032845308e2 0xec404384c1098e 0x2a7c08182e10f92) (w 0x123c4b38a410cee 0xb864a7894712aa 0x2fc410582710199 0x21c3e482c505ca)))) (q (q (q (w 0xf841f4844d0942 0x2a4c63484530982 0x13ac28086b10aa2 0xd44513843905c2) (w 0x21744aa894f0a4a 0x24f44a588e1129a 0x1bdc4b3812111be 0x123c52082ad08d6)) (q (w 0x19fc1e18677045a 0x150c0ba81d7117e 0x9c02780c50286 0x75e2478a40818b) (w 0xfa2156c6850d41 0x11c41f442e1810e 0x11ae0818ca68873 0xdc40f18b310801))) (q (q (w 0xa7411444cd86ea 0x26a301c5a10b36 0x2a9c241463780b2 0xa9c63b47ab87d2) (w 0xebc4a3894f1292 0x276636980790726 0x276426386370f55 0x150c0a186d3103a)) (q (w 0x123c05f8677045a 0x11bc29f463783ae 0x276626083e909b2 0x2a7c4ec83a90ed9) (w 0x150c0a1846b0136 0x123c05f8677045a 0x2764606476d83ae 0x1db41d884c700b2))))))) (q (q (q (q (q (q (w 0x1db624786770a86 0x20b450dc5690ce1 0x276428883af07fe 0x40c2538a9f0702) (w 0x26c3e48017058a 0x75c24786770a86 0x138c50d482d82ea 0x14fc2d182dd07fe)) (q (w 0x27642378649153e 0x131c02c806507d2 0x1db441683b10982 0x8b42a181430dbe) (w 0x18dc24780bf0cee 0x10fc1f443ff8cfe 0x20b6260876d8f56 0x40c57785db0ad1))) (q (q (w 0xebc1d484cd058a 0x259c0eb809b105a 0x16441644cd891e 0x1bdc26683b1098e) (w 0x50c247863707fe 0x19fc33b822d0a86 0xd41f043ff817e 0xffc02744cd87d2)) (q (w 0x129a027c0c5004e 0x11e41f140c58206 0x15a626e85dc87ff 0x15c45eb822f0c79) (w 0x125c1b94637867e 0x153c52c86ba905b 0x9c17b804e93b3 0x286e34186ba809f)))) (q (q (q (w 0x13e0138ca9009d 0x250a52cc0a70335 0x484463404f809e 0x2cc63c2823895df) (w 0x9e01382f7009d 0x15ba027c4410c59 0x13025cbc3790bd6 0x1541d24b998726)) (q (w 0x2fc610f82ec874b 0x1dc45ba87071536 0x185e40786169803 0xda41b383cb12ad) (w 0x30462918552981b 0x166a60bc5390981 0x1672628c61b0b62 0x1adc2cd8ad595aa))) (q (q (w 0x3c1b84c658ce6 0x129c28284ff01b6 0xef263bc0670946 0x12f60338445097a) (w 0x285a64fc3850415 0x154a653c1bb09ee 0x1542654c1bf08ca 0x1a0c5224cab88c2)) (q (w 0x1a0c1304cad8c0e 0x4cc47442618c0e 0x10840c780aa91d3 0x3240678273006e) (w 0x9ce28384aa806f 0x2ee2657c05d077d 0x284c2a84bb980b6 0x32ce32884b49963))))) (q (q (q (q (w 0x29ae2a78a6b0969 0xdca65ac4690c85 0x11141df4cb78112 0x125c65cc4c7098a) (w 0xe5c2c54cbb8cee 0x181c3604cbd8c12 0x33063288a6a997f 0xe1c64f4cc39676)) (q (w 0x2cd659a86a8993f 0x33162fb82010af9 0x331e2cd808d0b39 0x15ea664c5670af9) (w 0x177c665c5a90ace 0x333e1cd84b8999b 0x331a594cb290a9d 0x334633a85a90ace))) (q (q (w 0x1c22669c60d0d75 0xfc4492811d024e 0x10d421d4cd58f7e 0x28e4501860d072a) (w 0x10ee532858a886b 0x163a19dc5630675 0xebc1f04cd794ca 0x2a3e547863a99b3)) (q (w 0x128a66dc607168e 0x123c2514cdd86ee 0x338629288ba99bf 0x2d0a671c3850945) (w 0xf425a1ca031562 0x5dc0d24ce58f5e 0x33a63c486bc99cf 0x29aa675c5630ae1)))) (q (q (q (w 0x13b428a8ced890e 0x2cdc50986a899df 0x157a678c4f30bce 0x14d42368cf386c6) (w 0x33de09484b699eb 0x129267cc5670ce1 0x53a67dc4a3007e 0x1b8c49e4cfd81e6)) (q (w 0x34063028cd099ff 0x29aa681c1b716b5 0x3416099851f0362 0x341e08783870955) (w 0x1884684c3ab0b35 0x11b42af4d0b8cf2 0x19f42634d0d8a6a 0x344613d82069a1f))) (q (q (w 0x129a53ac67d14e9 0xebc1f34d13870a 0x345e28786b49a2b 0x131a68cc7151001) (w 0x131268dc4c5088a 0x6ac0cd4d1d8cee 0x348615c8bb49a3f 0x129a691c50f153d)) (q (w 0x1292692c4a50832 0x1ffc2b94c6798ce 0xed45004d278efe 0x34ae29d8d1c9a53) (w 0x34b61d785b3154d 0x196a697c7b5079d 0xd44690465b8faa 0x34ce28284aa9a63)))))) (q (q (q (q (q (w 0x131269ac48f0981 0x5ca69bc4c100ce 0x106c2ff4d3989ca 0xede1db84c29a77) (w 0x34f633b848f1a6d 0x18b269fc7490f19 0x16842cd82270896 0x10fc24a80149a83)) (q (w 0xfa455384c70986 0x2a9e02d80650cee 0x2f3c26186eb1a81 0x19dc1dd85a100ca) (w 0x350e03284c6979f 0x27de2b789f70c75 0x33da6a2c5fd040d 0x1fc6a3c3cf140a))) (q (q (w 0x352e377893c9a93 0x25ca6a6c07b02a5 0xae4168497399fe 0x259e247896699ff) (w 0x23025adc1bf16b5 0x41c5514d4f941e 0x5726a9c48f1aa3 0x11bc1f54d5586c6)) (q (w 0x139c26f84a49aaf 0x35660da854e89cf 0xbaa6adc3b307cd 0x12aa69fc1a51a7e) (w 0x124c2524d5d870a 0xede09c83b69abf 0x344a6b0c27f0c01 0x159c2bf4d638926)))) (q (q (q (w 0x359e036815c9acb 0xf8a6b4c7bd0f0d 0x9f43004d6b8122 0x35be24a8d369adb) (w 0x30326a5cd4b12dd 0x255c23189e7140a 0x212c6a74c0d86d6 0x248c34182b90f7a)) (q (w 0xdac36b82f712ee 0x24f46a5895f06da 0x352e24b8a7492bf 0x19dc3018aa70b41) (w 0x25ca553c5b3075e 0x45c175495f92be 0x353e2b38aa692e7 0x291a6b8c107153d))) (q (q (w 0x257c4b74d738572 0x35d61c283e092bf 0x35de1d4846f0b76 0xf8a6bcc3ab07d1) (w 0x130c0448d7b887e 0x147c2a74d7d8272 0x36061df84c09aff 0x13126c1c38519bd)) (q (w 0x19ac2bd4d85892a 0x15fc688857a9b0f 0x358a6c4c66b1a23 0x141c2514d8b81fe) (w 0x363e1fb853e9b1b 0xf8a6c8c279040d 0x28ac1764d93811e 0x13141dd882c9b2b))))) (q (q (q (q (w 0x18b2416c67d0986 0x19e42cd4d97852e 0x313e33e8c4e9b33 0x366e30d86790b45) (w 0x36761a4834f1531 0x27626cfc041040d 0x40c0734da18d06 0x11d400a4da38926)) (q (w 0x28ac1754da588da 0x369e5018a090252 0x3864e6800f01c1 0x36a606f82dd0591) (w 0xb426d5c1ad19f9 0x125460b48499092 0xcac5664c178cf6 0xca43524acd8d06))) (q (q (w 0x29fe2828a7e9b5b 0x2c1c0fb4daf8cd6 0x2dd43838753026a 0x9b435447538ee2) (w 0xa7c227862a9b63 0xca46d882ce8c57 0xe9a6d8ca111552 0x147455e4db38852)) (q (w 0x1fc1cd89fc9b6b 0x2ede5db84a89b6f 0x55253cca790969 0xbdc46f4db980f2) (w 0x36f62478d129b77 0x30ea6dfc66b15e1 0x1dbc2464c3b8ace 0x4fe09f858c891b)))) (q (q (q (w 0x16326e0cb010d79 0x144c5a34dc39562 0x1a0c28e86ba9b8b 0x372627b85549b8f) (w 0x2bf26ddcdbb11f1 0x111c1de4dcb88ca 0x18ea6e7c59d1b9b 0xe142544dd18c0a)) (q (w 0x35fe0da8d7e9ba7 0x375611283b30b41 0x15ea6ebc41507d5 0x3a43864dd9882a) (w 0x376e38a880a8e1b 0x2c8a6eec40709f9 0x310662084290ca2 0x22da587c377161d))) (q (q (w 0x23f4475890113ea 0x76c37186ef0dae 0x76e46f8dbb11b6 0x352a45bcb0f0ae5) (w 0x1b411c48db826e 0x23ae2478be291bf 0x319a47ec41d0721 0x370c3bc49018212)) (q (w 0x76e0ed88f8961f 0x35820eec36d03b9 0x123c68e436d8846 0x2f8e33a8cc691f3) (w 0x33e2663c48f1a55 0x4465d4d1d8cea 0x17c62e785f09977 0x3122217c67d085d)))))))) (q (q (q (q (q (q (q (w 0x14b421a4c4984ca 0x167c32f85a2886b 0x168e2498c868b3f 0x21a221ac4570869) (w 0x25c2643c91b012e 0x2e82695c91b0116 0x3c44b44ba181b6 0x215443e496983b6)) (q (w 0x1445844855975e 0xb3c142830f01aa 0x2c9c176823705a6 0xae44f587670e2a) (w 0xb3a584c1db0432 0x1c54584823704ce 0x2c2610c82b90ece 0x19a41478a89046d))) (q (q (w 0x1c1a334cbf70432 0xbb4016805101aa 0x1fec50482d30ae6 0xae43af875d1552) (w 0x8640f7856312be 0x841694a8983b6 0x257c15c87151612 0xf1c206837c9613)) (q (w 0x20042b98571004a 0x1e9454482391612 0x158c10c858f0ee2 0x17440f782b90cd2) (w 0x1f0a334c1db17ee 0xdf2245c68d0916 0x1034346c7bf0f3e 0x1f0c2458bba8f87)))) (q (q (q (w 0xf1c20682690cd2 0x2c2440085730ae2 0x2fdc2e8874712be 0x163c11c804d046e) (w 0xf1e0ed85630432 0x3652245c1f505a5 0x33da3a3ca091406 0x47425b47c39446)) (q (w 0xb4a511c39b0912 0xc441744a899a4e 0x2ddc2c642e9861e 0x118c2f08b349613) (w 0x2eee1cd858a96ef 0x31325fbc12902a1 0x3545fe4c4d936a 0x349e0ed815502a6))) (q (q (w 0x1f626a5c11d0969 0x14c26b0c139026e 0x12da3f1c76b0fc6 0x178c2b74dbb8736) (w 0xbb26e1c65506f2 0x7e26efc12d0582 0x147c4cf41f984ca 0x147446b4de18a4a)) (q (w 0x167a6f0cde1118e 0x1b143384de38c46 0x13dc45846c78d8e 0x2c8659080b09bcb) (w 0x224e42c81bd1125 0x224c0d881b710ad 0x16942ec8b5890af 0xa3432048938cf2))))) (q (q (q (q (w 0x19446694b598506 0x20c63fd883099a7 0x379e02c805d0985 0x15c420685e51531) (w 0x2e1a6f4c1db0ae6 0x364a6f5c67d075e 0x149c35d4d93870e 0x14a425a4ded8d12)) (q (w 0x14b454c45298246 0x12a26f7c1db0a4e 0x101c2a74df18cd6 0x76c0574df38aa6) (w 0x2d2e0ed8b4a815f 0x2cca5dec1db1779 0x76c42d4b3383b6 0x28860ed8a2090b7))) (q (q (w 0x1a37dc1db0df5 0x76c37f400783b6 0x1c260ed87088dff 0x1c1a5aec1db16b9) (w 0x76c3b8470783b6 0x1dce0ed87728ee3 0x1c9a5bac1db16e9 0x76c394472783b6)) (q (w 0x93e0ed824e8e53 0x2a62492c1db1249 0x76c1894a9983b6 0x2ff60ed8bfc8627) (w 0x1e6207dc1db01f5 0x76c54d479983b6 0x30060ed8c009537 0x367266ac1db19a9)))) (q (q (q (w 0x76c4244d9d83b6 0x76e0ed87529093 0x25c23a9c4551531 0xf9a6fac0fd020a) (w 0x1d6c1104df7870e 0x1dbc3ef4df98e0e 0x14fa3efcddd0edf 0x16ac61d4ddd89b2)) (q (w 0x37ee38387709877 0x24326fec39f0b1d 0x19326ffc99103de 0x4fa700c27b04e2) (w 0x1c62701c5630c0e 0x381604187198df6 0x381e0fb87070ea9 0x2722704c4630c81))) (q (q (w 0x2082705c6730cea 0x269c00c800f002a 0x383638483f0934f 0x383e22a83950795) (w 0x2c9a708c2f71119 0x184c1a78dc19b82 0x7bc1694e13843a 0x66a70bc2b91c2b)) (q (w 0x88a70cc27f04fa 0x1f6c27d422383c2 0xac7034e1b8ed2 0x18ea015c2cf05a2) (w 0xeec2d0442b8856 0x1efa703c67d044a 0x157a70ec51b0a2a 0x12aa70fc41f082a)))))) (q (q (q (q (q (w 0x6ba710c3870212 0x4a417541af8422 0xc8c54c4e238572 0x389e2d3859c9c4b) (w 0x166a714c1ef0479 0x1764715c59d00d2 0x1e8c1d34e2d8bb6 0x86459343a78f7e)) (q (w 0x2e4610c8b909c5f 0x2cca50fc683143d 0x2cce35e89f10a56 0x19dc69e848f1b01) (w 0x38c62f48a989b03 0xb3c1a4826f0cd1 0x282455482b91c5e 0x1fec2b8875d1562))) (q (q (w 0x38ce2b181ef0ebe 0x8da71ac7371b55 0xe6c1e54e379c66 0x8f457682ce9c73) (w 0x1d1a71dc1ef0572 0x1fc5e44e3d8252 0x38fe2f0863c9793 0x15ea720cbe3134d)) (q (w 0x95c721c57d1b3e 0x1ef212bc5db0bae 0xe3c2c045d78912 0x391e09684b49c8b) (w 0xfe01f80dd06e1 0x57408280fd06e1 0x123c67d40dd838a 0x9bc2b84e498a0e)))) (q (q (q (w 0x7bc71b426f84d6 0x2541f44e378432 0x20638c80809c97 0x1c661d1813515cd) (w 0x572573c07f0479 0x350a657c4c7195e 0x1dcc40b4d4380d2 0x393e3058a989c9b)) (q (w 0x1f3659787cd17ad 0x19d42ce8e2d0451 0x33ac55986689c5b 0x17647164ab383de) (w 0x2aca12ec5db04ba 0x178444b83290646 0x270412b89b50bb3 0xbfc499891704ba))) (q (q (w 0x275437689cd05ee 0x129212bc94d0dc6 0xe4c5b7425d8cde 0x33ac117858c8bb7) (w 0x18da117c7fb100e 0x20fc4208ab10f1e 0x153231bc5631072 0x144248bc4630a3a)) (q (w 0x24ce25184a7020e 0x28a4450ca2b1141 0x22264448b46929b 0x213432a88071775) (w 0xe6c3038b471112 0x95e33f82569113 0x287a4dac1ef059d 0x2a6c5ba49c19602))))) (q (q (q (q (w 0x275628e8b40939b 0x1aea559c2bb059d 0xf4a5a0c5210c22 0x85c5ae4bbb80fe) (w 0x8646ca4e2d96ea 0x133c3504e518252 0x13b45d94e538d0a 0x1c2272ac54f0aa6)) (q (w 0x2d7272bc11d024e 0xc8c3514e5980e6 0x397654c8e5b8d0e 0x2dd272fc683168d) (w 0x2e72041c0830e36 0x1ca43ab471b89ee 0x95c4e84b9d8442 0x2746087877a84af))) (q (q (w 0x2d1c730c64f0b19 0xa3c3204e638c0e 0x1bec39580f89ccb 0x1c6610f871881f3) (w 0x1cae144828f0b19 0x1532733c45307c5 0x13ac2aa4e6988c6 0x83e10782489cd7)) (q (w 0x39b6037812702a1 0x8f2737c1350e11 0x1e5c1aa4e7180f2 0x39d634386a29ce7) (w 0x8ea73bc63b1395 0x1e520fcc23903f2 0xf82127c331049e 0x167a198c5b108f6)))) (q (q (q (w 0x85454c4795993a 0x384443b4c9d8742 0x312e0108c4a9c23 0x174e2ea85d3104d) (w 0x18ea6cdc5b11b35 0xd2a214c4290866 0x1a241f8434b8d16 0xae40f481d89cf3)) (q (w 0xc3c35f41d983de 0xa3431f4e7b8d16 0x366231fc2a30476 0x36662d3861b0ace) (w 0x39f615282a316e9 0x39fe2f985bb0b05 0x1a9a559c3231565 0x1a82740c687064a))) (q (q (w 0x12411c4e838ca6 0x160401c8d908093 0x7a419382d68073 0x159c30d8e269b23) (w 0x8642c84e278cf2 0x3a1e2d3857a9d0b 0x81a096c12d180d 0x159c74345fb8bf6)) (q (w 0xd5e12b8356980f 0x20ba131c25704c5 0x95c58d482f84ae 0xcd612b83349637) (w 0x2ec2585c2571615 0x95c0074bb184ae 0x5612b8014801f 0x325200cc2570031))))))) (q (q (q (q (q (q (w 0x95c6014c9584ae 0x324e12b8c929807 0x31a263bc25718ed 0x95c5534c6984ae) (w 0x353e12b8d4e954f 0x88a6d2c2571b49 0xafc413422384ae 0x1864151864284af)) (q (w 0x1a1c12b4e878c76 0xcbe393832e84af 0x367454c83470fc5 0x108c70c85fe8fc7) (w 0x643e545ff8d6a 0x17fe2ff819a9c33 0x3c00c80150fed 0x3a2e2db83e09d13))) (q (q (w 0x15f2746c687065d 0x17de2de81fb0bee 0x3592747c653059d 0x5470c4d658b5a) (w 0x3a3c3524e19801e 0x4d41ce84b69d23 0x3a562f085769d27 0x22fa6d5c1231b55)) (q (w 0x72444e4e97839a 0x384443c41c983a2 0x6400a801a9c23 0x10541f2401b801e) (w 0x135e34284d69d33 0x88274dc60b0c81 0x377c09682218512 0x9b613682ce825b)))) (q (q (q (w 0x16d46e7cdcf0b41 0x3a7e18e859c9d3b 0x10a532ca651b75 0x207c3204ea186da) (w 0x3a9628f88d29d47 0x398a753c7890b21 0x1f4c3ea87fd10a2 0x1aec680892e9d53)) (q (w 0x7ec5c74d01968e 0x3aae30f859c971f 0x53a66bccd719ed 0xe546724ead8252) (w 0x2dec1494ce5886a 0x15f420d860096f7 0x3ac65ae8e1c9d5f 0xbaa3e0c7c1107d))) (q (q (w 0x99431e4eb38f0e 0x11641d085929d6b 0x1b5c4e44eb78a36 0x6d45354eb99292) (w 0x182c10e858c9d77 0x38c62f38e309d7b 0x37a275dc51f1d75 0x10b431e4de98c9e)) (q (w 0x31e40a9442d8c86 0x3afe0388be898f3 0x3b062fa83830b05 0x3aaa761c2c304c5) (w 0xf02111c2630446 0x3b161f383eb087a 0x160a763c6050b3d 0x3b262e181ff0712))))) (q (q (q (q (w 0x2fae0fd8beb0491 0x3b22765c39d1c19 0x3a860ff83891d42 0x2f5a764cb85029d) (w 0xa243cc4bd799d2 0x388c766c2ed19d3 0x118c55589e69d9f 0x18ec1bb8ccc9557)) (q (w 0x279c327843a999b 0x155221dc8890736 0x33a2768c1bf08d2 0x1d6470e4ce98652) (w 0x3a7633a8e9c8eb3 0x38361d183a11c19 0x26aa763c3931d8d 0x254453186e90a3a))) (q (q (w 0x4cc4694ed38d3a 0x339e0bd8ce69dab 0x6a2135c26b049d 0xc7466841a982d2) (w 0x10ee303843a9daf 0x154a76cc72f029d 0x2f8a40fc63b103e 0x2ac41e348f591ea)) (q (w 0x7660f681d89db7 0xb4a5a2cb450969 0xef2135c2d104d6 0x1f45e54edd80c6) (w 0x2f4e2328bd29797 0x20043fc87671db5 0xae42b181ef0ae2 0x37366e686029db7)))) (q (q (q (w 0x36e25afc1bf16bd 0x364442d4db9837e 0x2e964f58ba490b7 0xb4a76fc61d0b3d) (w 0x2e140a84ee183b2 0x4d410b8b449dc7 0x183c3068de89dcb 0x37a61a586c10d7e)) (q (w 0x17ee2bd85fb0afd 0x3b9e1c482050afd 0x3592774c0650b41 0x398a1c4c38903fe) (w 0x16826b2cab11472 0x48c4694e9f9d3e 0x3c00a87c69dd7 0x2e1416b47c78032))) (q (q (w 0x3b7e1d58ede9ddb 0x3422592c3831649 0x241034d098c3a 0x390c138857c9ddf) (w 0x3b1e1088ec69de3 0x3322779c2110b3d 0x1a0447a4cc98b4e 0xa5415a4ef58cca)) (q (w 0x32fa14ac0d10192 0x54a77bce2f1602 0x134c0b34ef980de 0x10d43068bbe89a7) (w 0x2d4c4ba4bbf88ae 0x393e3048e4e96a7 0x30ea77dc1e9059d 0x5d45414c3b8cfa)))))) (q (q (q (q (q (w 0x3b062dd8ec09507 0x2ff276fc5b11dbd 0x16c46844efd8816 0x14a624385289a13) (w 0x3a82040c95f0101 0xda41d34ea18126 0x38c62e78e30874f 0x393a706c3691c19)) (q (w 0x140964e4f8ba2 0x339622b8ce4825b 0x32721e3c1ef078d 0x48c75d4c9d86d2) (w 0x2fde03f8bf69d77 0x4fc429865716cd 0x26f209fc607197e 0xf1a5b3c98d0b7e))) (q (q (w 0x28ca77fcab10ec6 0x2241f44f019602 0x11d4236800e9e07 0x325e64b858e9e0b) (w 0x1862783cac70e5d 0x7b41694e4d9c9a 0x335c32b8b9e9e13 0x1e1411b4cd78252)) (q (w 0x1884632478585da 0x3a12632c5670b52 0x1552785c39b0c0e 0x3c1ba4b199632) (w 0x2ea2786c0150032 0x53a5d4c07f03de 0x3b241694a25944a 0x2892787c2bd023a)))) (q (q (q (w 0x53a512c489023a 0x2aa441849f993f2 0x17ec01e82729063 0x159c2d5838515e2) (w 0x3a8e75185528bf7 0x1fc2788c3811525 0x6d446847f18202 0x3c564f6814e9e27)) (q (w 0x147c0918f178aa6 0x3c6e0da88ba9e33 0x3c765a68f19117d 0x3c7e4a7894108c6) (w 0x322e03f84631915 0xe3c516803d0955 0x254437489aa9e43 0x3c963848bb29e47))) (q (q (w 0x66a620cc410aa5 0x2bc2793c0a3021e 0x33a794c5670b56 0x36d44f14f2b887e) (w 0x32062808c809b6b 0x83a796c45d0c75 0x167a107cd9704a2 0x35fc45f4f2f877a)) (q (w 0x159c0ff8a2c9e63 0xc8419387709e67 0x121c6e187be9e6b 0x10d479bc4b5124a) (w 0xe4279cca030a3a 0x2d340a74f3b8822 0x3cfe15d82d09e7b 0x29e27a0c4891bf1))))) (q (q (q (q (w 0x3b1e4ea87471d8e 0x25427a1c10112e1 0xd3c7a04f458dc2 0x280c6d38747096a) (w 0x3b1a7a0c12912be 0x14740948a031472 0x3b1c3978f3c9d8f 0x3d142da894514c6)) (q (w 0x3cf6094869d12a2 0x3d164f588530d7d 0x3c8a7a3cdab11a5 0x37427a4c54305fe) (w 0x30bc0a74f4b9032 0x3d244d581291e9b 0x26e42458f409e9f 0x1d1c4ea85ad00aa))) (q (q (w 0x1cbc5548a031d8e 0x26ac28e8f4f0e62 0xae411681290b0a 0x3cf417f8a631e92) (w 0xbfc4904f3d8d3a 0x26e279ecf3d126e 0x2fdc4c485fb1c2a 0x1e1c3c68aa90e6e)) (q (w 0xc122fdc91b0572 0x30147114f499e7a 0x17ee36889e30bf6 0xd2425a84891dc1) (w 0xbb410b895f0a3a 0x388c5318ee18572 0x1cbc5548a091406 0x273c094869d0e62)))) (q (q (q (w 0x246c2fd89ab1e9a 0x17ee7a48f3d0252 0x17ec79ec6e31e91 0x3d264f68b368bf7) (w 0x17ee2fd8f3d126d 0x223279ec0550971 0x17ec43c4f4d8bf6 0x22722fdcf4d0dc6)) (q (w 0x641b74e979d2e 0xe3c1c58401002a 0x641b984a89e9b 0x100400a800f1926) (w 0xf441bc8eca9e9f 0xdac25943d387a6 0x10cc62f436986d2 0xdae25c8a79124a))) (q (q (w 0x27ee038839d13f5 0x1efc254845d1791 0x12d44928485090e 0x317e3d0837e9793) (w 0x27ea765c1271df1 0xa3c1ac49fb824e 0xdae1b58a79096a 0x76e0f781e903b5)) (q (w 0x1d1c7a0805513a9 0x3be628e81291406 0x28a44f588531b69 0x147409486b71c46) (w 0x254437489ab180a 0x1d1c79e8f409b6b 0x24da79eca030252 0x14743874db59b6a)))))))))) (q (q (q (q (q (q (w 0x1214551889c8e1f 0x147407980e9096a 0x10041b84f419406 0xe1c1c084930922) (w 0xfac25283ab0766 0xdca7a8c5b307d2 0x124c2d08bb903c2 0x12ac01a83d70cd6)) (q (w 0x19d42d98f51094a 0x3d4e17f89449ea3 0x1b847a986e30609 0x2d342a94f559b6a) (w 0x3be43f482ff08c6 0x253c28e8585045a 0x13a77cc2ff01ea 0xe042cd8a930c4a))) (q (q (w 0x12ac1ea866b0922 0x25042878f511546 0x3be47abc675113a 0x1adc07485b505fe) (w 0x39f411e4ef981e6 0x28a44f5834903b2 0xe745e48b5d0fae 0x1ebc03f8b6f19ca)) (q (w 0x3d04483850f0eba 0x3a44a5889d129e 0x257c07680f501e6 0x1b8c77c81290a3a) (w 0x280c51c836a83b3 0x3d5c2d9894086d7 0x3a47aa81d90dc6 0x17ec0798db50d6e)))) (q (q (q (w 0x24820eccdb50dbe 0x7660ec8db50dc6 0x76e4af82b903b5 0x17ee52f81d913c5) (w 0x7662fd81d90e05 0x14f22fdcc8902a5 0x12d2381c3f307ee 0x257c07c4a5f890e)) (q (w 0x2d74098892481f3 0x7bc79488828263 0x12247234bc983ce 0x391e0ec888c9b6b) (w 0x391e72381d915ed 0x3be61a78213164d 0x3d0620884410029 0xb5a583c135160d))) (q (q (w 0x1c1a7aac8370e1a 0x3cd679a80ef01ee 0x22427abc2b91369 0x361c6894f59952a) (w 0x361e2f983850b76 0x2ff27adc0f70915 0x128a7aec2d7057a 0x1d1a7afc5010922)) (q (w 0x3dc1e34f618432 0x2aa43b187fd1c2a 0x3d8e15c87870f16 0x3d960a78b8519fd) (w 0x53a7b3c377186d 0x4a40dd80f3130a 0x2fa425c49858572 0x3d860998f6097d3))))) (q (q (q (q (w 0x4cc7118e350f19 0x4cc59f8a329c6b 0x19545db4b3f86a2 0x4a45af4bb7890a) (w 0x21a403d89889ed3 0x3db624886709ed7 0x1d9c38a8c4b1c29 0x7bc76d8ceb1002)) (q (w 0x2c8a76dc2190572 0x280c5154b238cb2 0x3b2470a4f6f8e5e 0x369a7b8c0f30376) (w 0x2aa45048a031dc2 0xc4a770c7310e5e 0x3bb40aa4f738506 0x3b663a38ed89ddb))) (q (q (w 0x325a389c71307a1 0x2e7e5cf82ed0caa 0x4a428e8ee117ed 0x335c32c8b9e992f) (w 0x3b861bb883499af 0x2f7a7bacb071e69 0x4a47b24bdf8432 0x2cfe2978b3e9eef)) (q (w 0x86466bc12919ad 0x8641cd8cd69ef3 0x3df61b784a29ef7 0x189411383b90b49) (w 0x3e0606d81149eff 0x2fda1c6c38d1c45 0x50c1824ba7974e 0x3e1620083729f07)))) (q (q (q (w 0x22127c3c6591b75 0x15527c4c8ab0376 0x3e3622d8f8b89ea 0x2af27c7c52f1191) (w 0xd440998a291142 0x2af66d588c89143 0x36ae44e81b1117d 0x10ea756c1bb1d59)) (q (w 0x359221dc8890ca2 0xeb41f348898432 0x3e4629788a09acb 0x117c7c54f939192) (w 0x249409581309f17 0x4c63b784fc8257 0x5e60bd817905ad 0x7bc4da8f5d106d))) (q (q (w 0x1dc1bd897482f7 0x13f628785fe80ef 0x39ba2ffc0731cad 0x3ce43b7c3691b6a) (w 0x1dc27a84ef07e2 0x280c1b48917086a 0x2fd227aca391872 0x280c6204bf580e6)) (q (w 0x30e44eb4c419472 0x1aec14786149873 0x395e2d583ea8d77 0x12aa737c0730475) (w 0x2d743a74f5d820e 0x257c4508db50382 0x11e42388be08383 0x3e5633585808e9f)))))) (q (q (q (w 0x2eca7cbc51f1189 0x3e662a9854f09de 0x3cda7cdc6071bd9 0x170c1f54f37872a) (w 0x22727cec3850132 0x174473b4f9f8a1e 0x941bf4e778b9e 0x33f21e5c3d10796)) (q (w 0x3b43844cfd8252 0xe141f24fa181ea 0x170c5784fa38b86 0x3e9e72388849f4b) (w 0x23327d4c00f06e5 0x3e3c21d4fab9ef6 0x3ebe0848d889f5b 0x3ec61f5805d07c1))) (q (w 0x3a7d9c0ed1449 0x12e27dac46f08ee 0x352a7dbc1270746 0x1c3461b4d4b8912) (w 0x2d0c17385908e1b 0x5cf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262470492037476321796196261893),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(19,8412530502476195242009),(21,51177306242105847302383458256748167174),(27,66800826099900788803485832),(28,71335072983970160288530573),(31,7342691439533838475398),(36,10920657160113913782279),(39,1144046262788169902),(40,1612345298024325127),(41,170437120507942),(59,99136086627477144262221829),(64,21761550277852453192908804),(65,17613731421256547063769279142847102980),(70,1121523314164293729),(84,1720444884831576111),(87,389300641935207681905832873525591345864708),(88,14020088513050473963580),(89,2287567419519688425480),(90,12953264168),(98,115461875736723),(108,129660319644891343849947155),(110,492749102924242514252317917318),(112,1080983771162443888),(114,12081062043),(115,7748447747163028619411),(124,1033125766064871882756),(125,19949194611137382822494212),(149,983027757818548728225922801668),(150,11438305440071300743187),(152,307041169708493860410606764060),(158,14362542231),(159,4685981958111276548134),(160,14362534021),(166,10330847735215691055112),(188,11363613213309903577117),(189,8458527406315127535696094236581894),(193,8892371093253386739848),(212,389329884951174371177438964367626783047694),(215,9076870067985173766183),(224,56827072918583840068620925843093372932),(228,123705863905308),(235,118210990350469),(236,9335092931777203462169),(237,51509734987502575367690101888523583492),(238,222108194734179),(251,10773348923201055662084),(252,732948758531360015135107252228),(259,810742502202318980),(260,1026919682631073957),(261,1026915284316102788),(262,1026919682362613892),(263,2832521351001025697565294186248716243516326020),(272,10847144917140509089798),(273,4990069519723467428909853051265186),(276,95668787273862),(277,126455515512999),(279,8539926918379562255679575762018345),(288,138555176460412),(295,37480611392548597035008028),(299,1860055372158091323),(302,14765416596),(304,38388006967749042118574128),(305,102266259734690),(309,6247289199093131545702422945169428),(310,11363685274753373192237),(311,1603336999258267693),(313,139103322013844),(329,14020088513050473963612),(330,4868293345967529398097962876371080),(333,13825794191),(342,1711436585126035547),(356,102266662445202),(364,15790975927630359339028),(367,16711360564),(368,8560226109437932347527),(371,124834799239419828025999423),(372,170428396429350),(376,38388006967746292265304095),(393,33853833920188962826453008),(394,1270082716897075218),(395,93998483759847569669636122),(398,1144046262788087982),(407,32038784983802034472189980),(408,8892371098750475092164),(410,851279847053607069),(413,13134644792563942072388),(415,3481969),(417,10330505466592283009046),(421,1720444882952609823),(427,1148524020670759074),(428,1720444882952806462),(434,80273342496835),(436,188022797295683),(437,68623971425745345577507974570825662468),(438,138554573168781),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,1459208065542299652),(447,1459221259950268420),(452,1040457421494231173),(454,26296424243128442590273556),(456,1026932878649892996),(466,12027664488512367419431),(467,262474119257666047147497807878),(475,999917328669024391),(478,963883583378350214),(479,1035941177416278150),(480,1035945575865442438),(483,886454532439467931273647169540),(485,99143871148963304418385990),(486,8560320698774472663204),(489,3657466509065925752195006043365936717879115780),(504,15053020595190753755202),(506,923326993851793540),(508,932334193106534532),(510,986377388634980484),(511,7564070402610823307400),(512,119860593524899),(532,1657386792527716423),(533,13577312605488510918735),(534,1657386792527716400),(535,9408884439713444339878),(538,15237582624165011775561),(540,8560221605838304977032),(541,4685981958111276752969),(565,99515802632220),(581,11363649242107861958661),(582,262470492332655769768214151186),(606,122608969900183),(609,122060220711062),(612,1013428127551529110),(613,1108007568553853078),(614,1044949476249747589),(617,10404391531424638009371),(618,15348127970173423058976),(619,126035128804232467466305562),(627,14698111124),(634,37728981025421343575706170851158766995931016798237),(638,626473226597592412882832957588),(660,1540281106178498585),(690,756685010740740136),(692,1144052860663341242),(713,29319919505397767626555414),(715,16711360542),(716,1044961022799618212),(719,1071984270166769830),(721,125357748822163),(745,227056332455986),(747,15385134050510213890067),(748,4612194981816908029993),(749,99139259521501017833545753),(750,1144052860663316666),(759,2271899778577775274351287710793772),(760,307042076661112988414421516332),(763,1085493419445690537),(765,29319919473846178935914504),(767,123615875086324775648419849),(768,1135039063399170220),(769,74357498236005667501834374),(778,13503521126143398363182),(779,14462814868921438027822),(780,13503584176538181550126),(787,1144046262788341966),(788,1144046262788341934),(789,131957436235919),(790,1144046262788145326),(791,1144045712428351662),(794,4868332964281059952614886513688712),(795,115154353777909426801123369),(799,911213333594141958286417928200),(813,1544801748974714930),(820,108202661339683947062591529),(838,262470492037476336092465086468),(839,14020097521898996146236),(843,1148555905367113890),(845,103367843513964111937658905),(860,120960373399685),(861,7748786679091591283086777245089855),(867,1148549311787319474),(893,1751936540138848260),(894,1396185706023608345),(895,1769950938648330244),(896,10330415389651463372805),(897,123160269340877),(898,124824616366432827151122451),(899,1823994134176776196),(900,1842008532686258180),(901,1724931989905834064),(902,13135072631779763200021),(903,15200689127221835259936),(904,3800452665382795550742),(905,24181209932196912868540424),(906,3547445),(907,900767759061950487),(908,1612476689999912967),(909,12987070831177568067609),(910,3350797),(911,1253416),(912,1715930838434857028),(913,3481873),(914,3514641),(915,1751958533056086060),(916,1769972931565568044),(917,1612345298024652847),(918,12987079838376621506589),(921,10920927384338228887560),(923,3514649),(924,3547417),(927,3318043),(928,2892061),(929,3514653),(930,3547421),(931,1860038328989302806),(932,3514655),(933,3547423),(935,9371927889075674161278),(937,17614238560735380151456110419145769004),(940,89162190343223924555874370),(944,2892073),(945,3481897),(947,3547433),(948,14352044320389790793794),(949,14499618272979467206722),(950,594281344819665938696702656648),(951,15090976935049859096580),(952,1819512527466643500),(953,1842030525603495980),(957,125908846542981),(958,14094467165),(961,14056905428455328612372),(962,1844890602695607746582),(964,3137895),(967,3449189),(968,38388006967750141026107440),(969,127008492937417),(970,945856316234855744563084771390),(972,38085074311364760144543774),(974,80273342496875),(975,3252549),(977,3252551),(978,3318085),(981,594281344819589377503037358216),(985,3023177),(986,3481929),(987,170427859386390),(989,14942340130748496445506),(990,1878068121400131634),(991,14610298737421724516418),(992,1715938534814793778),(993,1265559329550417945),(994,1026900988382969956),(995,981897982156275784),(996,105562915258500),(997,1134987379439861884),(998,33249260523574189116170278),(1000,3449175),(1002,3514711),(1004,1143994578694602878),(1007,2515281262251981717995589676318748),(1009,17614218290707897049534109230584676396),(1011,1080944183911415920),(1016,16979828883),(1017,963850593599782998),(1019,1035908187637710950),(1021,3416421),(1022,3481959),(1023,3481957),(1025,107598382897330015296585737),(1027,3449191),(1028,120956212289669),(1030,12064648055249806393410),(1033,684627416702812184),(1034,1860122994069708897),(1038,1148536116574019785),(1039,34156213174251582665654304),(1040,1008886589873487968),(1043,1860053722890649650),(1044,810728206269186100),(1045,657604719426961424),(1046,8523395679379461947524),(1047,4422080338314117699579800034803847),(1048,15385071001762416369684),(1049,1031448572636463213),(1050,13134568224770857803817),(1051,15385039458423552778281),(1053,15385147558008749203476),(1054,8892371098750474723463),(1059,3137893),(1060,51177427936563469212387987540404125700),(1066,900803498021822473),(1067,85771571437601),(1069,51177427936563469212387985891740778502),(1071,1085493419378811016),(1074,1873554076412198953),(1077,13614134027244725207072),(1085,136354073264332),(1092,15237582624166085640233),(1097,631419243840446821342454792354),(1098,138555176591484),(1099,4612194980714644938793),(1103,7674638256168252850185),(1104,69825297309727),(1115,13135027591934862721045),(1121,80273342496798),(1133,1040449724912705683),(1135,1333140808999944228),(1138,572025877991694367),(1140,314474553079768619037713752093),(1141,139103322169492),(1146,7748497032860723172618638663098462),(1148,136904097587350),(1150,1026930679424852100),(1152,76170591758966837843533957),(1156,8892344063958369771656),(1163,106390158108042179981795401),(1170,983027757818548728225922727940),(1177,76170591758966841065111705),(1183,8855473082259450224692),(1190,14130777969297078075414),(1196,1022563257273840241868556894227),(1198,34156139337704901708029969),(1199,67),(1200,1391671665264181284),(1201,1391679912071176228),(1203,139102650998985),(1204,14942159953224739758086),(1206,15385147566807594008612),(1208,136349240836228),(1209,170434436251698),(1210,12101573072442572177416),(1212,29319845686892426971840520),(1218,3579060196456140087321),(1227,981902380337037398),(1235,1008926177124515936),(1238,138555176222816),(1242,11363649245956354228265),(1248,11474446839727078039614),(1254,262463237744553761984097738756),(1256,125908846616709),(1258,12618144956902162350105),(1260,38387896273767753061204000),(1267,12618036868861838114889),(1268,1144038015242321948),(1269,3547447),(1270,2892057),(1271,29319919527889374464344072),(1272,1720444885033271358),(1273,1720444885033271327),(1274,4686035998005518450719),(1275,34156213174253781957345348),(1276,28412966809682178847457300),(1277,3468379739159299039239),(1278,3579060201952221798408),(1279,12618009843414641926169),(1280,1148536116574019782),(1281,3383639),(1282,2810185),(1283,1481735960290443286),(1284,3383607),(1285,2547993),(1286,2287634973514098982932),(1287,1720444885033295903),(1288,3416445),(1289,3121505),(1290,37783433354953239219109968),(1291,37783433354953239219109920),(1292,37783433323428041827393568),(1293,1720444885033402462),(1294,1080994217999302821),(1295,14093884498193834369086),(1296,2150190453584585897409895756611588),(1297,12618036865012607426579),(1298,3468379716618840866835),(1299,1589840493758890006),(1300,1544804497485185046),(1301,1540282755446104086),(1302,1044961022799282309),(1303,16846127252),(1304,170428463489046),(1305,1396163717401845791),(1306,1148539965200285846),(1307,1711436584052031539),(1308,3383679),(1309,3137917),(1310,6936791021115222950025),(1311,115462211010693),(1312,115462211281029),(1313,3121521),(1314,37783433377478385121067088),(1315,11363464594523139842073),(1316,14020088513050473570349),(1317,139104932593760),(1318,16980582496),(1319,16711123040),(1320,1612349146651205702),(1321,16711360552),(1322,17114800252),(1323,16711139452),(1324,66498484090639526938181777),(1325,3121461),(1326,64987179143083960426365063),(1327,1540282755714834454),(1328,16980574334),(1329,1032316),(1330,13245226163519336554518),(1331,2548021),(1332,8707894651363880632489),(1333,29319919527919614859411478),(1334,29319919527919614859722784),(1335,3514721),(1336,15827743316089871400992),(1337,1878030185027371028),(1338,1040449725517078678),(1339,327704),(1340,115465033918161135642271766),(1341,7933005284632488460420),(1342,77078245480477032680317118),(1343,123709152665801),(1344,999917328266346631),(1345,88521223381022),(1346,309521886228302928163606331430),(1347,112713432014996),(1348,30528992813381748808515604),(1349,13208440776058035019846),(1350,136905774579798),(1351,1724940787072729168),(1352,3023207),(1353,119860593524928),(1354,139654688088190),(1355,1855536379099480096),(1356,262470492037476332793191841836),(1357,1787965337627713540),(1358,896315842521899142),(1359,14765711508),(1360,13208440776058035019817),(1361,139102315061396),(1362,13023964316573926596628),(1363,9187519004480523280552),(1364,3416373),(1365,279805582297442758076450619465),(1366,120959433678995),(1367,112713432014995),(1368,3383655),(1369,1387177408666705956),(1370,1720444882952871998),(1371,9076843046387409543207),(1372,864776898751209525),(1373,9224371956933029240979),(1374,84633071946762460648939545),(1375,139654688678014),(1376,703187724824897537175839735820),(1377,1384472),(1378,136903560339542),(1379,227052506890262),(1380,169877902245910),(1381,37783433305389451108917273),(1382,14020097521897922011165),(1383,3121509),(1384,1391681012522254396),(1385,37783433282875301464145940),(1386,616568497283720817802066059390),(1387,1661854653530554376),(1388,9076816019291618558130),(1389,8560226109437798293637),(1390,37783433305389451108974621),(1391,140204444483680),(1392,14430011540),(1393,106389051217826614903808017),(1394,135254830145686),(1395,10920801280799883427865),(1396,1603340847750209572),(1397,136901345607704),(1398,2531625),(1399,117653515739159),(1400,1044961022799585444),(1401,3449161),(1402,9076816018191502762162),(1403,139104932266008),(1404,136899399221272),(1405,2892105),(1406,29319919473868721944264712),(1407,115758115495227372037423126),(1408,3137847),(1409,4686035998005317124127),(1410,14093997089284835516440),(1411,1396163716596441095),(1412,13209264933140576059430),(1413,76171182117838041390874820),(1414,3023145),(1415,1391672764910026790),(1416,1711498158918287420),(1417,1878069772278267964),(1418,1589839396126556220),(1419,37783433305410893599178784),(1420,1400672816600842272),(1421,76171182117838041390874757),(1422,169328817643556),(1423,11990861078954968186946),(1424,940942028867029695485570416676),(1425,12618144956902162350131),(1426,9335097462319832735945),(1427,170428463489062),(1428,38387896215219308503482400),(1429,4686035998008136040479),(1430,2810167),(1431,10920927384338698674214),(1432,1400642026651025416),(1433,519972560685230346670207241320874834755615),(1434,37782916796576829731733536),(1435,12987016787981905764384),(1436,1612349146651058246),(1437,37783433305411993916112928),(1438,1544788004811014176),(1439,572004986129915935),(1440,14093884496543895789647),(1442,3468379744108309430294),(1443,14093884496544566927454),(1444,3468379737511440990233),(1445,2150128559605231334346751075393563),(1446,105559626096665),(1447,7083986621301776392200),(1448,3514697),(1449,10957874939872579977224),(1450,1121523316177813670),(1451,66497856833787026402869393),(1452,1657386790648406055),(1453,12987016787982039588881),(1454,1787965337157812228),(1455,10330613552982870114321),(1456,9076816018191838306482),(1457,1261090910939324436),(1458,14020088513049064480837),(1459,9372067513853228646472),(1460,9076811512392852299974),(1461,9187505468386833178676),(1462,12101573072442572193800),(1463,99136086609449551411879961),(1464,1720444883154198590),(1465,12101573072442572193860),(1466,1783483730447679532),(1467,309519165702428384634585186336),(1468,1711436585126035539),(1469,940942028867029695485570678852),(1470,34156139337732942207516704),(1471,34155733486834876428845064),(1472,1589814653826416708),(1473,140204443664496),(1474,2531609),(1475,1108009218089869510),(1476,2695449),(1477,900773256620154905),(1478,29319845686869884097691656),(1479,9335097462319832473769),(1480,11437445230549153341465),(1481,1261083214357930006),(1482,864776896871931929),(1483,13134644785966536564809),(1484,1108007568553951303),(1485,1337586683192983560),(1486,262474118076930293647676858374),(1487,3800421130838011592726),(1488,1108003719121903763),(1489,135254360244374),(1490,238057085517846),(1491,215423631687444209151871492116),(1492,250085952787434856848778534932),(1493,34155733495842075683880992),(1494,14093623317),(1495,900799093062967305),(1496,869298643609600157),(1497,123314603042287727034376258),(1498,1396149972701011993),(1499,13135072653769861390372),(1500,9076843046387410083975),(1501,12101424440460393652249),(1502,21104030014092485154287791127778426921),(1503,4685981949314176983088),(1504,38388006967746293204910118),(1505,1720444885033213983),(1506,115461875736729),(1507,1612356293946564678),(1508,69822882358438749249249304),(1509,12101573059248096878609),(1510,1013430327111630998),(1511,75264192600716641195188359),(1512,8449626707038779580580),(1513,12101501001654058950673),(1514,9372026932528314458153),(1515,38387896273771052065603622),(1516,8560329696077853819015),(1517,13577375657532561612848),(1518,66497856797758229383905413),(1519,13208332683068834390057),(1520,1144034165945630846),(1521,9187550532977523703905),(1522,9076870068535266418886),(1523,136354945851492),(1524,28412966854740718129430536),(1525,70126147164342885991891080),(1526,1080969473349263401),(1527,1720444885033402430),(1528,1396172512689307655),(1529,13577312605488041033805),(1530,10330361346456203501573),(1531,10330568534579856220180),(1532,85768416796697),(1533,3023129),(1534,2804229396311583113222),(1535,1117003218305556617),(1536,421967749342159459622477478531062644752388),(1537,539803519761609985081052635269),(1538,16644038719),(1539,1085497268072390852),(1540,12885942335),(1541,9408956492909435797708),(1542,60450460408816211336028227),(1543,139102315258013),(1544,12986944721041146249247),(1545,136347965464671),(1546,1612345298024710185),(1547,140202431144134),(1548,1720444884026662943),(1549,7674777890300112208007),(1550,14765670421),(1551,53199119357155448965939336),(1552,135254830145559),(1553,208915598762076),(1554,120960708944029),(1555,1026875697131692057),(1556,1711436584052031547),(1557,1711436584052023325),(1558,9408965508355497582782),(1559,136345951674393),(1560,195720251220004),(1561,170427591024662),(1562,1396143375564267558),(1563,1603340847884836932),(1564,210023767433310),(1565,1071983720276877513),(1566,120960709066900),(1567,12101424440460527869977),(1568,1022644862607760090003017424928),(1569,14020088513049668231213),(1570,114861087508179586625601596),(1571,12101501004952929615880),(1572,14021128846212858257453),(1573,1333088032240345093),(1574,1026940575633997924),(1575,127008023060630),(1576,77078097884011393944461510),(1577,1932061834005889044),(1578,9297974246605583335548),(1579,1265537886321950728),(1580,14508622630536774728974344),(1581,12885106711),(1582,990910128676315293),(1583,1747451636101980164),(1584,1720444884026376251),(1585,1396143374825938969),(1586,1148554809681158351),(1587,9298167939327006572692),(1588,65894390187793823386845316),(1589,1589788262325731336),(1590,963823652342865945),(1591,29319919473868721810046984),(1592,9408956502805040406663),(1593,136352327991337),(1594,1117025213370474697),(1595,68009825913684786888851607),(1596,24181209923189713613799432),(1597,136355616661630),(1598,1400689311489990687),(1599,4686035998004511760409),(1600,139104865722574),(1601,1333122117302255624),(1602,1026936177184374916),(1603,1117003217700716560),(1604,1265564827913945120),(1605,279803768797938268057018507284),(1606,9076798001593969737874),(1607,38388006895683750760775712),(1608,38388006895682649101434911),(1609,8412697195593711812805),(1610,8412697197792869286036),(1611,2576128492271751832375075084115988),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,17614360255194815450199064448174727207),(1615,905331838540906661),(1616,11474018942780788867080),(1617,14508622639543973983731720),(1618,13577366650332836921392),(1619,37783433354953239218593817),(1620,12986944728737324933137),(1621,106389051217826614702506001),(1622,38388006967749042118557776),(1623,40878426356972696075192227474720342164),(1624,14056855885013754445856),(1625,1540298698834763798),(1626,13577312604388260708369),(1627,63778253305456582278062212),(1628,74357424376962982666748038),(1629,9187514494832574906515),(1630,13208377720165357969481),(1631,14093884491596093440062),(1632,37178048044889095121666070),(1633,309514329740872988338164072470),(1634,8892375604550803300525),(1635,1148554808607236246),(1636,1085497268072390820),(1637,1121526065091354820),(1638,911199133069738041490151178309),(1639,12618036868861838041110),(1640,1121527164602982497),(1641,14093884491595489370191),(1642,465523892125557326400555437718122614956036),(1643,463918595072901145),(1644,8560329699926614810820),(1645,38387896287284599861264464),(1646,14765670469),(1647,14765711556),(1648,756674562896945192),(1649,125908847050953),(1650,4685981949314176983048),(1651,708130115659372115451963482134),(1652,311998672742772290377899892766),(1653,1603340847884836900),(1654,29319919527921814218211350),(1655,4612122917624860639254),(1656,37783101264009320020279328),(1657,1013431976714698945),(1658,8302025743298712903873),(1659,1540278906820018201),(1660,9224480049372071608498),(1661,14765670533),(1662,10330568523584135995417),(1663,169328817643540),(1664,63475687685751986537701670216299954228),(1665,12987016787982039638033),(1666,3579082729299630088221),(1667,120959769223301),(1668,9076883578784056991945),(1669,9408884439714182586569),(1670,8302025743298712903840),(1671,1040449725517054102),(1672,70126147164355531113824388),(1673,125908175888532),(1674,8560329699926145007752),(1675,1139548160517439645),(1676,2924853),(1677,1108003719927685270),(1678,9224493560170953719986),(1679,8117414155483744403489),(1680,1396149972902338585),(1681,139102650605716),(1682,14094540948),(1683,693269394247027544480156811270),(1684,1148544913002610895),(1685,9150490364358582894632),(1686,9187518998432538239112),(1687,1914069978505052168),(1688,1396185707030241305),(1689,123708817047700),(1690,135254830145734),(1691,1108007568553951367),(1692,122608030015634),(1693,1080994217999245484),(1694,136904097587335),(1695,28412044382406501225152534),(1696,5152341178370962201361577613508743),(1697,1108003719927357575),(1698,71637304344289428509073540),(1699,26297162171447533184950280),(1700,26297162171447533185081369),(1701,1540282755445891091),(1702,10330505461644010897425),(1703,9187519006129790722216),(1704,139102315061401),(1705,139102650605721),(1706,869278850789572744),(1707,8892375592454497796232),(1708,12986944728738600050713),(1709,8560329692229227577479),(1710,125908846977172),(1711,14765162643),(1712,9371914347487110922366),(1713,125907571474579),(1714,8560221605838170685575),(1715,720660063086346249),(1716,1400686560898859058),(1717,7674750867053080682629),(1718,1135039063399170237),(1719,1108007568822427783),(1720,120960708747417),(1721,1387141674135953433),(1722,1044961021591625926),(1723,1085493418707771593),(1724,8560329696078257004680),(1725,8228180212511533465736),(1726,64987400661665223802036359),(1727,12986944727638752878617),(1728,9187514498681872695496),(1729,125908847091913),(1730,1108007568822427798),(1731,1139543212245459092),(1732,70126147096801536703266948),(1733,125907571515539),(1734,139103322128580),(1735,1144037465621381325),(1736,11363433064927097757716),(1737,936859236700397701),(1738,12618969113984703447062),(1739,1144046262788145329),(1740,1148550411634647238),(1741,9408924972109151125670),(1742,314468809833471633322033012780),(1743,887308094182588581),(1744,38388006954232195318513696),(1745,99516138307731),(1746,1013429776953188487),(1747,1860038328989499417),(1748,12483715221),(1749,105563586043937),(1750,14020088513049064284205),(1751,124809670926537),(1752,15385147558008279416877),(1753,12027736547755672788998),(1754,188022797295635),(1755,31133418915280303409061913),(1756,10330613552982870097937),(1757,12618036865013211799574),(1758,125908511432852),(1759,1044961021792952484),(1760,4686022494354066022438),(1761,13134590742770001485897),(1762,14094316844858177626215),(1763,14093884498193632993367),(1764,12987070831176628568093),(1765,29319919442341872734969864),(1766,4990064567963310287404148496597126),(1767,609136625549358436973267959942),(1768,1657456062096048208),(1769,1031445275041407124),(1770,74357498236005667703169159),(1771,8744801638765309755528),(1772,8560320698774741164228),(1773,2941237),(1774,1144037465621504206),(1775,170430141087763),(1776,139652338819167),(1777,9408884439712303276198),(1778,1116978477884252253),(1779,122060220211335),(1780,4259926916113631044249863330461796784100638751),(1781,1040455223679312073),(1782,1720444884026613847),(1783,2576128491667288936085707345477676),(1784,124809335308436),(1785,1585320401457225760),(1786,1116979029519540358),(1787,1044945627757215877),(1788,252559716987521837668862312452),(1789,262463237744553761983627837444),(1790,13208332681418627137543),(1791,8412679160296561352741),(1792,8892402627796626940069),(1793,38387564200851427920691238),(1794,178283314408939000453610389508),(1795,8560329705974398263431),(1796,13577312605487772540976),(1797,136905774579814),(1798,262474421489161483201370275844),(1799,12101501009351378804804),(1800,10200973336),(1801,572024229797994543),(1802,11363649242107862130708),(1803,1387164214124421140),(1804,1135026966690889852),(1805,262472305979671133941301526556),(1806,119687567288493311217205314),(1807,1067476821644779680),(1808,120959769190533),(1809,1396163717401845785),(1810,20771337592410081520240228794185924652),(1811,1148550411634647206),(1812,10920927384338698674184),(1813,9076870068535266394247),(1814,2150098843603384418182525842767876),(1815,1396172513494868009),(1816,309519165997544756919495245870),(1817,10957937993567776972841),(1818,3210012721141497700377),(1819,4685936921012739637289),(1820,12101528030949210136644),(1821,3726512548007251353608),(1822,1860038328989302809),(1823,13577366650333441073200),(1824,5050909320894186727920939218616524),(1825,71335183677961894102401192),(1826,1062975421308764293),(1827,1139537711398584407),(1828,139103322169477),(1829,8560226109437932413073),(1830,311994441502579288907440308268),(1831,279808000370424893023302664236),(1832,103374595022298938863853593),(1833,1711436585126060123),(1834,8276094665860639745236720700375072),(1835,8523427200731180466312),(1836,119988322751631005075972102),(1837,1711436585125765173),(1838,517249969098023311461261407400700556984364),(1839,14093884498193834369118),(1840,1612356293946564646),(1841,115465624213973144219402278),(1842,13577312588992816218159),(1843,905332389907071057),(1844,12987016787982040137801),(1845,1585388571379499040),(1846,10330568516986596392967),(1847,10920688686960707051525),(1848,10920688686960572833809),(1849,14462814841979846115358),(1850,1711436585125773371),(1851,202326246514768),(1852,123315119627687931564097602),(1853,1720444882952626235),(1854,14610330271413866733609),(1855,9335137994714801275044),(1856,14020088505352482938909),(1857,1711436585126035507),(1858,1612349146650951721),(1859,7464832944337904382840132212473897),(1860,1035947774888738918),(1861,8523332621290513662121),(1862,309522188201282710365987504156),(1863,1387176309222187044),(1864,114859316620739711664037924),(1865,1540278906820042759),(1866,13134644792563807584292),(1867,1013415480079400988),(1868,71637415024765417651994760),(1869,13577312601638340788271),(1870,616563963369094323334083297414),(1871,628947897750361596845895303334),(1872,76171182104311845520310405),(1873,34156213124710336557350944),(1874,136345952182359),(1875,1724939137335214118),(1876,12655038453846748413990),(1877,74357830281905344559308966),(1878,10330613578271906013204),(1879,623994323909329235073576566948),(1880,2150175607069896720337864199553028),(1881,228702579736598),(1882,13577312605488510509093),(1883,34155954870289456265691158),(1884,136904633729126),(1885,3579082729299630088217),(1886,1612350795918622767),(1887,12654826762671814287367),(1888,1085493418036633764),(1889,815249950523097250),(1890,70126184003803232857030790),(1891,124830151204862002941583385),(1892,1391629878721429524),(1893,10330568516987066195975),(1894,6287858970060776531540951024517142),(1895,421971072473048145111569798481913846112278),(1896,12987016787981905371153),(1897,139104864690263),(1898,16643710999),(1899,628948804444721803116825395297),(1900,28412966665566990771601428),(1901,486445391383273513),(1902,963883583378350223),(1903,1085494517682479270),(1904,13134969048988199067689),(1905,1391626030229389320),(1906,3468379744108309454855),(1907,8560320698774204096645),(1908,74357498236005667501695111),(1909,136345280520215),(1910,18135842811238431282331656),(1911,810742502202318983),(1912,71335183677961894102442152),(1913,1071984270166769703),(1914,945862059296734858826667008094),(1915,38387564200847577482436649),(1916,1396185707030372393),(1917,11363464594523139973161),(1918,3431418694817707868166),(1919,1052373858783932616013489971204),(1920,1724926490199891999),(1921,8560226109437932413063),(1922,1013429776953188485),(1923,154484739457046),(1924,11363433067675876753413),(1925,108203546837467421943078953),(1926,124809201172684),(1927,26296092093637178211598355),(1928,981897981954924736),(1929,1080925489729904665),(1930,1589788262325731348),(1931,29319919473846178935914516),(1932,29319661219429147404869652),(1933,756658066396815385),(1934,7083986621302447480852),(1935,72542928739251694910775316),(1936,1044961022799741061),(1937,16980574304),(1938,2292174757820739162940198124306436),(1939,8117414157133615865989),(1940,127008962584740),(1941,67405252188283597323616392),(1942,13577312605488510771273),(1943,589329584920738304981307015302),(1944,12987372572352468148249),(1945,1044962122512277637),(1946,262463237855265752723526688774),(1947,3969998170393894388983600433295618092654837764),(1948,4605588466690855702943667074354803879377551364),(1949,1026935627428962436),(1950,1022576859608056048776135254020),(1951,1387141674538803220),(1952,1076480171736342663),(1953,1116979029250982020),(1954,1400689311288639550),(1955,10331293621817249603609),(1956,10367579129515149434912),(1957,1855614445700350032),(1958,125908712800453),(1959,68916889267324277317238932),(1960,9187519001181518635156),(1961,136904231428192),(1962,1032535088169139764695795048484),(1963,1387164214594281513),(1964,139654687866904),(1965,11363649242107862032389),(1966,120959433679001),(1967,16980336836),(1968,15237474527328594108447),(1969,11474338740137854574621),(1970,2213847997219260776468),(1971,1603389776487833701),(1972,10330613578272711319569),(1973,1117002668414541833),(1974,1126035161941237938),(1975,1265563178176503830),(1976,250093206342352544623625445398),(1977,33853833920188962692194320),(1978,421967749017640906870855814938819857457173),(1979,3210003713942310035476),(1980,463918595072925721),(1981,463918595274252313),(1982,8117513237424191357060),(1983,9076838540037728886919),(1984,6641530511650326749316),(1985,105565197238297),(1986,65894242622850078675615876),(1987,12618036865012607639574),(1988,8486204919017993150497),(1989,12987016787980898795549),(1990,12986944719391476154397),(1991,1008876141962584151),(1992,8523538463),(1993,123153825923159),(1994,1062975420302393508),(1995,900773258164101192),(1996,8276094662233603991441753449431069),(1997,14093884491596093415511),(1998,1031438677367398553),(1999,139103053545500),(2000,15089733919008555704326),(2001,8449545644995675234440),(2002,1031448572972048548),(2003,9334863232799689334808),(2004,65894242622850079749456006),(2005,8485894127208901099545),(2006,67704531880377345194516553),(2007,574473397016998188673163010197),(2008,1044949476249731207),(2009,3468379728164182761491),(2010,1085487370991116421),(2011,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a5a1cfad1351 0x91c1f542e79562 0x3eee0d681529f73 0x12e2738c2a71ce1) (w 0x16dc6ea4f379e6e 0xb926eac66b0cc2 0xb9250ec6b5143a 0x6b445f45798af2)) (q (w 0x39161028e449f7b 0x25427dfc3011281 0x253a373c6df0dce 0x3b4c21d4fc18876) (w 0x298c4c489c513b6 0x2502769c6e70d3a 0x3f0628e89491f82 0x298c7698a4d0dc6))) (q (q (w 0x26d2526c6e70d3a 0x2512769ce151e6a 0x147421d4fc38602 0x3f1e7bd897c9f8b) (w 0x25427e4cfc51115 0x22844694fcb8dd2 0x5e42a94fcd8a3a 0x5e628e8463122e)) (q (w 0x3f347e7c69d14c5 0x29bc27a4fcd9356 0x1dfc3c087b50ffe 0x3dd227ac51d0ef2) (w 0x38543fa89eb1df2 0xae427a8179136a 0x13d65db84b482f3 0x287255acab51bd1)))) (q (q (q (w 0x199c3378d170836 0x4441a08c0f0956 0x24f40bc4a1d8a1e 0x154a0bcc1ef1296) (w 0x1fac03b8bd30382 0xc7c41b87b10f9e 0xae45418ee509fa 0x50c231851d1142)) (q (w 0x199c2428377020e 0x143c0838d510956 0x253c4a38179113a 0x1a7452b82fb1242) (w 0x3f343718941120e 0x1fec0948f3880ef 0x31bc3f587e906f6 0x28745ca807f0aa6))) (q (q (w 0x118c03b8e4710f2 0x251c4a5894f0a3a 0x295c4838941127a 0x3f34526869d0dc6) (w 0x5e61808e4680ef 0x1b7c03b894505ee 0x1b8403bca4d1f9a 0x13f67c889e28383)) (q (w 0x7047e5483791a6 0xd2435f407780ee 0x6d453b48a18d16 0x2a0e2758d82949b) (w 0x2ede1d785b70b41 0x2f4e4e584631ced 0xdba5f2c61d17c9 0x1fec6184c6f899a))))) (q (q (q (q (w 0x37a62d9859a9aa3 0x39de27b832b1675 0x18bc7004ee58376 0x18be12883f308ee) (w 0x38b279cc5230aa1 0x76c1674e2d8426 0x3dd615c89eb0e2a 0x2c3a7e6c3851995)) (q (w 0x272416782191c9e 0xae42c18ccb03ce 0x12ac7d784a2961f 0x3f4650886a89f5f) (w 0x3d47168a9b05d9 0x2f5a7e9c2b901da 0x8a25ebc34f043a 0x3f562ce859b00d2))) (q (q (w 0x19c212fc25f02e1 0x21720f1c1e303ca 0x97a0d9c8bf0366 0xea4260425f802e) (w 0x1ccc141823c9faf 0x30da7ecc1ef00fe 0x258470a4fdb8ff6 0x3f5e29a8fd692c3)) (q (w 0x3a241b78c690661 0x5400c800f01c2 0xcc6004813a81c3 0x14fa7eec32d0f31) (w 0x138626184c709c2 0x3f7e1c285c30b05 0x35ca7f0c32b1309 0x840a74d738656)))) (q (q (q (w 0xe8c66b4fe382a6 0x113405d4fe5843e 0x159c2d4859a8177 0x8bc4264fe78cea) (w 0x397c30382611096 0x389a117c5e10ac6 0x128a7f4cd9900d2 0x3bea7f5cf4d0a0a)) (q (w 0x19bc2604efb8652 0x1c543dc46638cc6 0x3a4756846a9fdb 0x2fce22f8bf29fdf) (w 0x38c27f8c5a90afd 0x18ea7f9c6870d0a 0xca47124ff59c9e 0xe3615c838c9c4b))) (q (q (w 0x16827fbc0271219 0x31ba7fcc1e103ca 0x19f446d83e11a86 0x16e46884c6f875e) (w 0x3fee3d18b749a23 0x9640f08ed716a9 0x3400b87c89daf 0x118c2c94ffd8026)) (q (w 0x4c6e74fff8736 0x1aa26e7c1e503c2 0x15f2800c4ab09d6 0x4002801c1e503be) (w 0x2bc22b6c3770ada 0x40060f281df0b76 0xa4a802ca5b1599 0x144c260500789d6)))))) (q (q (q (q (q (w 0x21ca804c3930a9a 0x40367fe900b8602 0x25c25ccc5131731 0x4c00b800d201a) (w 0x7940ef8598a01b 0x25c22ccc57d0c02 0x403e0098017001a 0x1592808c51f1171)) (q (w 0xe5425c50139ef6 0x19d46e885a4a02b 0x374623181e503c2 0x1efc47885e312e2) (w 0xe4c1cd83951036 0x12e449287fb090e 0x3400b8f37096a 0x238e47988e30026))) (q (q (w 0x10f45b68449113d 0x37444158393077a 0x178432182a1054e 0x3a742b281c111fe) (w 0x784009800d002e 0x12b423183c303ca 0x1f4c19f87b50ad6 0xbfc46c41c191f6)) (q (w 0x7043fb8bdf0893 0x3400b85530356 0x1ff447084630026 0x280c47d87e90fa6) (w 0x1dc74e88fa8383 0x12b40f281e10026 0x1fec40d8dd09057 0x23fc2f0856f11f6)))) (q (q (q (w 0xe6c1bd88f11056 0x12e447186550726 0xf0c2b581c1096a 0x2d5463283bc8383) (w 0x20ae0f080131dae 0x40341cd8f790891 0x5c318882b0fee 0x23841e18013001a)) (q (w 0x7060e088ef095a 0x7940ef82530b31 0x5c0e0897084a7 0x225a0e0c013001a) (w 0x4a480545998656 0x5c4b888e10382 0x23720e0c013001a 0x20ae47d88e105ee))) (q (q (w 0x159410c8c631171 0x94c2d485c10fee 0x4c00680170c62 0x1b34481489f8572) (w 0xe4c5aa87f71112 0x4c006801716de 0x2bcc44f844903c2 0x1fd43f487ed13d6)) (q (w 0x20ac47084630a9a 0x27ac44f444991f6 0x128c1bb89750f72 0x17042b2848f00fe) (w 0x238431886e304a6 0x5c00681c10fe6 0x13ac47d882b0026 0x23ec470900b0892))))) (q (q (q (q (w 0x38547f68bba8893 0xddc07482ff0aca 0x5c3e284a3153e 0x227e2478013001a) (w 0x143c1c88115094d 0x284414988ff0a16 0x227c275854d0fd6 0x50c24781e30d02)) (q (w 0x19dc47084630786 0xb2c0e087f311f6 0x11243e2882b0572 0x402c009800d002e) (w 0x4ea0e0c8e111f6 0x5c80588f90286 0x5c3f989710026 0x144c4708013001a))) (q (q (w 0x7060e090110382 0x162a0f1c34918c1 0xab21d2c58d074a 0x16fc12942ad89da) (w 0x1fec574848a84a7 0x1f12224c1f51552 0x18c447f82530bc2 0x239c009800d002e)) (q (w 0x1dfa415d00f0382 0x227e15c87791dfe 0x19d45f1831d0c05 0x159476d88f10b66) (w 0x794009800d002e 0x20a436b82ff04b2 0x94c41587c505ee 0x3400b86310dc6)))) (q (q (q (w 0x403c0e088e70026 0x4c00680170f92 0x3d40768dfa8383 0x96628484aa84a7) (w 0x7060e086ef11d9 0xc72415c3511ded 0x16a45aa859d0daa 0x14d469a48b98cea)) (q (w 0x5c0e087c891b3 0x2eda0e0c013001a 0x142461248dd8cfa 0x340e0897091c7) (w 0x15ba0e0c013002e 0x6d446143c5878a 0xa7431648c382a6 0x398a473c5a10b36))) (q (q (w 0x1e2c4f587fd10a6 0x131c180813a91df 0xfe4549837306e2 0x19dc0e083f507fa) (w 0x16cc30148f392e2 0x2ede2df8b0a95d3 0x128a5efc3010f91 0x193c4b04c258a12)) (q (w 0x7bc3c182931d06 0x1a745db87c50bc2 0x3a41fa83750c62 0xdcc25184eb094e) (w 0x2a4a4b0c1c106de 0xff41fc83f50602 0x1f2c28781150382 0xdbc25384a312c2))))))) (q (q (q (q (q (q (w 0x25c40e082cb06e6 0xfd41fc83fd0f8e 0x7cc74749618382 0x3df2630ca490652) (w 0x120a6e8c1c106e6 0x25e1f083e7012e 0x25c6fdc5cb12e1 0x1f1c1b8836f0c62)) (q (w 0x7041fa83f907fa 0xf9a04bc9610aca 0x142408a80991bf6 0xdc41b784a7012e) (w 0x159416587c706e6 0xfd41fc8dd112c2 0x20a204bc1c107fa 0x12a24b0c09705f2))) (q (q (w 0x12a627584f708d6 0x16824b0c96112e1 0x84410c87f70b66 0x36a42534dd186ea) (w 0xb0c0e0837306de 0x20a41b986810ce2 0xff443d8673012e 0xdd40e083f507f2)) (q (w 0x95c25882ec9bf7 0x377c3838771057e 0x15c41d181eb03e2 0x2ac43c7860b0b1e) (w 0x20e441f863713d6 0x37ec2b18293108a 0x19cc6e88ae90fee 0x15941b883650f3a)))) (q (q (q (w 0x2edc3e285e112c2 0xdbc3e3869d10f6 0x23cc4cb863106ea 0x7041fe83f507f2) (w 0x163e33a8ae88963 0x20e45588aa10fee 0x12c43ec86830526 0x1f144b0856506e2)) (q (w 0x1f1c34e887b176e 0xdbc1fa83f907fa 0x1df431883750382 0x12c60e0837306de) (w 0x153c28e86cd0fb1 0x6ec75687390fea 0x11ac2758813134e 0x128c5e28d8d01d2))) (q (q (w 0x12c43e5887b094e 0x23cc4cb837306de 0x7041fa83f907fa 0x2c2a04bc0971052) (w 0x25647ee44b18b82 0xbb41758e2d0426 0x7ac0f886510d06 0xa4c3548e831d02)) (q (w 0x284450485e112da 0x16a4398872f0f8a 0x19d4301812917ee 0x3a423590130fee) (w 0x363425384eb0f96 0xd943ce83750946 0x204c17c856506e2 0x25c1b78373178a))))) (q (q (q (q (w 0xfd41fc88f3132e 0x3d220f8c1c107fa 0xd962358fef0376 0x1aa40f5863f1d19) (w 0x25b43b1833f0526 0x118c39887351422 0x14440ba88c30bc2 0x1f2c25483651e9e)) (q (w 0x4a42d487c500ee 0xdc43ce83750c06 0x159403f82cb0786 0xdcc5e2881305f2) (w 0x23cc4cb809706de 0xfd41fc81f1134e 0x7c633a81c107fa 0x204c0f88f7b0fed))) (q (q (w 0x265c1b9836f178a 0xff41fa83f911e6 0xbe42b280970382 0x17846658c4c83e3) (w 0x9c45e843658bbe 0x12a617f87c888d7 0x7c42538bdf0229 0x7041b78373184a)) (q (w 0xd943be8a148b83 0x16a403b87cb0d06 0x14743fb867511ce 0xdd431887d91f8a) (w 0xf0c1b9837106de 0x118c47989970952 0xfd41fc85c1134e 0xd9604b81c107fa)))) (q (q (q (w 0x20c4409873117ed 0x23cc4cb80e9020e 0x7041fe83f507f2 0x15940f88829012e) (w 0xcac00d84a70952 0xfe41b9836f112e 0x20a40e083fd07ea 0x1784254856503e2)) (q (w 0x24cc7bc88128037 0x2c2c2d487f70736 0x18c434e801b189a 0x17041b9836f06ea) (w 0x159404b88f3132e 0xff41fc83f50952 0x1b343e5401b8382 0x6e4b883650036))) (q (q (w 0x34da04bc5351a6d 0x194425b41f18a66 0x12a634a8f6c86cb 0x12de03f8d2f0e69) (w 0xf842e0cdd91615 0x81c01983e48c7f 0x2c2c2bd827b082a 0x1df624382568ce7)) (q (w 0x1bfa3cec109094d 0x28dc4da47c581da 0x3a423e3caa91422 0x1a923fbcaa91422) (w 0x1d646da48138c9e 0x387425a412d825a 0x3e607c8b5d0252 0x1d6607681ef1e1d)))))) (q (q (q (q (q (w 0x1552461cb9b0479 0x24ce22d88f389e6 0x2f924acc07f0bf5 0xbdc4aa4961876a) (w 0xfa251bc93b136b 0x3dec4c64ae980da 0x28dc4f14bd19392 0x2a347bd8e0a946f)) (q (w 0x3574020820c951b 0x362467140418956 0xf410685bf070a 0xe1458740418082) (w 0x193c34289bd16ce 0x177c2f385e10bd2 0x30ac35486a513be 0xb5c38a88450dda))) (q (q (w 0x247c4bb80f30656 0x72c6014b0f8786 0x8344ae827110da 0x2d9c2df85e10412) (w 0x277c1e1891f03ce 0x300c43642098dda 0x15ac2f0820d12ba 0xf9a106c91f03ce)) (q (w 0x1dfc1d6876311be 0x40410c82d30fb2 0x344c4e480e9007a 0xe14585866b0ace) (w 0xd8415c820d137a 0x1a7448f81e706c6 0x82437689df17c2 0xb2c4488abf135e)))) (q (q (q (w 0x2c3c45a85030a1a 0x295c275889103ce 0x8643db420992aa 0x2db23dbc129041b) (w 0x17844b648dfa012 0x2d541e989bc961f 0x3d41c983950a2a 0x2db42a6821101da)) (q (w 0x1ec43f582ed17ee 0x25dc4eb87870e62 0x272409482b900fe 0xbb25b6c4631ef6) (w 0x3b407a8e2d1662 0x1fdc6d882d30646 0x1bb44ef8b6d1552 0x3dec4e48e4713ca))) (q (q (w 0x79c4bb89d70252 0x22444c6807f0596 0x8e2598c2b9123e 0x129c716837716a6) (w 0xc8c07480ed01ea 0x2aa43fb8db105a6 0x237a3fbc2b900fe 0x118c3fb87b10fd6)) (q (w 0x2e323fbc48f00fe 0x143c45a80f30376 0x25dc4eb87f713ca 0x277c231807f09d6) (w 0x2554598899f0dda 0x13ac104898d151a 0x26bc448891f03ce 0xb4a104c9e3157e))))) (q (q (q (q (w 0xddc4ba87b90e2a 0x123c54f84a301d2 0x2e9a3fbc07f03ce 0x9e468f48df8572) (w 0xddc6cf8c7904ee 0x3a407984ab116a 0x1fdc4cf812911be 0x82416581e70572)) (q (w 0x2afc4d7846300fe 0x9de448891f13c6 0x25523fbc3851b11 0x9dc4ef89778dda) (w 0xb2c1048041131a 0x110c063420993c6 0x15ea13bc1cb01a2 0x344a221c5b90bea))) (q (q (w 0xe6c5cf45b98fee 0x2a5410447f78432 0xd94350420993c6 0x2a562b18a88951b) (w 0x2cc628d84550b25 0x87c5a9cf0702a5 0x194c058421f80e2 0x1ffc38a8841059e)) (q (w 0x2db62f08ceb1002 0x25525cfc0ed1bf1 0x28dc1048ba785fe 0x35ec261420993c6) (w 0x13642228f4c946f 0x19f4247882d098e 0x166c22584c097bf 0x112c2614c038cfa)))) (q (q (q (w 0x1fc6414c25888e 0x313677486029857 0x2e6e03f8b9b0e65 0x14342818277001d) (w 0x1434281800e9907 0x19f41da8b6899d7 0x3cc19582d696d3 0x66c26f81729a3f)) (q (w 0x31624980c482e7 0x1aa2697c3231c59 0xbaa6bdc32d0bd2 0x10141bf4d9f9d9a) (w 0x2a560f78a949ba3 0x3fc26ecc5331b09 0xe1c3ce4dfb8ace 0x398e32583ea8f3b))) (q (q (w 0x15fa740c5030949 0xe142df8d130cd6 0x96608382589d1b 0x1292747c5090abd) (w 0xb5a748c4930206 0x3f9a133c26704ca 0x2b562b38e0b15aa 0x382e01e80df06e1)) (q (w 0x240488e570781 0xfcc1fd85109caf 0x35d62df8d749d9b 0x14746474ed7925a) (w 0x330666089d8991f 0x31a663483a9001d 0x280c71e8ab70971 0x28448034ab78252)))))))) (q (q (q (q (q (q (q (w 0x34ce1c58d329dd3 0x2f2082c10502b9 0x28ec14940bd853e 0x287a77fc68313e6) (w 0x19dc69a4847908e 0x3d26310859e9e0f 0xbb27a7ca270aa1 0x12246b44f6d9d06)) (q (w 0x24e26b4c2c11bbe 0x1a245a349398dc6 0x1ea43d1876b1936 0x3aa44778d948d13) (w 0x24e449047a38432 0x24e629288bc8f53 0x2c227bec0090229 0x2942584c9eb100e))) (q (q (w 0x20fc558878f078a 0x24b21e2c5631072 0x284451c82931a02 0x245c528c7eb0fd2) (w 0x294248bc7a90d06 0x3b5a528c7a90d06 0x29442a684530526 0x24ba76bc7a90d06)) (q (w 0x2a2e1c983af1516 0x322258acb150a99 0x32260df8b5f08d2 0x38b27eec6d7126d) (w 0x10a41d34fed857e 0x3b5c5aa84f316d6 0x121c1c98b070422 0x12d44ea8a2b1b2a)))) (q (q (q (w 0x1e8c49783c31262 0x2dae094851d0f52 0x158427b826f065d 0x24b45f182930162) (w 0xd3c6e38d010c0a 0x1f5451488510692 0x14743d486831262 0xe9c0748e6c84df)) (q (w 0x13ac2798cd3094a 0xe4c4f58ed710a6 0x27545b58485090e 0x1fe440c826f096a) (w 0x24bc76388390e5e 0x1bb433f89350f46 0x24143d489310786 0x3f7449d851d05fe))) (q (q (w 0x24dc18088770252 0x9bc0168cd49453 0x13cc2768bbb17ee 0x20e439787af0ff2) (w 0x3b1c48b846319ca 0x248c376867f126a 0x24ec28e87a91262 0x24bc03f81291fba)) (q (w 0x241418088771ef6 0x28a4493893705fe 0x15bc2b08aa684df 0x24bc231878f124e) (w 0xa4c1178a15107e 0x1ea448286830bc2 0x86463f88bc8adf 0x248e3768936922f))))) (q (q (q (q (w 0x249c54585b307c1 0x24bc22984631562 0x8bc50a883906ee 0x24d42f082930ade) (w 0x24143d486831246 0x3f7449d893705fe 0x3b5a2b7c26f1252 0x24bc49f8e850726)) (q (w 0x284440389271a9e 0x1534425884d08c6 0x1bb449a8a511a02 0x1ea4341856f125a) (w 0x3f7449d82ff120a 0x15be49b826f1252 0x52c32b82310ae5 0x27ac39c87fb176a))) (q (q (w 0x6d450788531096 0x45c45e8c7f06a2 0xeec5aa84c7125a 0x20a46a18917125e) (w 0x33ec074810106ee 0x226c2478a9f0946 0x19dc3d484eb09ee 0x15cc49c856e8ae7)) (q (w 0xc0443b826f1252 0x24ec49b82ff120a 0x2c24426426f9fba 0xe922b7c6bd10a6) (w 0x2ac451c85738d12 0x1af64a689f08d13 0x27523d4c2a50c85 0x4a435e4829872a)))) (q (q (q (w 0x1bbc49548778a3a 0x19c2137c93704de 0x36c06f84c509c6 0x2f7c071867089c7) (w 0x138c25284a709ba 0x38e2b3867d091e 0x301a44dc67d12c1 0x24167a688bd8bea)) (q (w 0x38a48bcf150aa9 0x35bc1df49238016 0x113c05e43bf982e 0x1d40388b5c817b) (w 0x36647f483bc889f 0x24a671682ec924f 0x344c1c2866b176d 0x24b621e8f069257))) (q (q (w 0x24be1fd85331b01 0x2fc2498c46915c5 0x6d42a9405180a2 0x31a426149358a4a) (w 0x13041c9858a926f 0x168249cc4850caa 0xebc2b385ab053a 0x189e313862d0cfa)) (q (w 0x32da49dc08907c5 0xfcc6c7493f8122 0x226e2d3889a929b 0x381a35dc6bb0d7d) (w 0x3bfa4b0c5670b5a 0x35c2464a298a5e 0xeec68740d789a2 0x22c1d68fa2891b)))))) (q (q (q (q (q (w 0x29461c28aac89a3 0x2bf2404c1091011 0x131c26283930a26 0x2ab628c8a989517) (w 0xe42548ca910c75 0x36c1b84ae3929a 0x2c267838d3d11f2 0x5525b5c5251ab1)) (q (w 0x447be4bb58e6e 0x128c01f84e897bf 0x2fc60df8d4c807f 0x2a7a603c38f1879) (w 0x32de2478cfb1612 0x39da680c4551821 0x28446224d0f8d06 0x16b45c74c458ff6))) (q (q (w 0xf5c6fd4b8f8ace 0x16fc12182470b42 0x1f126a6c6750ace 0x147462047c581ea) (w 0xe601c84249883 0x29f21bec02506f9 0x2d72212c3bd088a 0x2b6208cc119023e)) (q (w 0x126457a411f8932 0x2bd608182e494fb 0x8042be827d05c9 0x15fc516836e84fb) (w 0x1f9e00d87e69ab3 0x23da6accd59040a 0x12a400a41c18382 0x2fb411d44a98c42)))) (q (q (q (w 0x3d342bd485590aa 0x107420b803891ef 0x2f7a20bc4210846 0x124425384a30a06) (w 0x23dc6a28dfa8843 0x108e2d485671e9a 0x351607f810907f1 0xf9a6b7ce57040d)) (q (w 0xdc41b787e70b62 0x2b562d48ad49b1f 0x153c2a984ed0ea5 0x88417647539be6) (w 0xa3c50d422185d6 0x141443d4d9593e2 0x40040e04d9989fe 0x16b62d68f329c0f))) (q (q (w 0x382a56ac58515a9 0x19d46f441df83be 0x2f962d38be49bd3 0x300a0f8c49503e1) (w 0x10fc4964c03876a 0xf1e15c83c6925b 0x38245cc5671171 0x78463740e18802)) (q (w 0x2cc61ca8b3083c3 0x3c62492c3691249 0x3b47874c6f836a 0x4ae1b4812a9c17) (w 0x1f7a72bc1291db1 0x346c65747df880e 0x87e092821e995f 0x3cda0bdcaa902f5))))) (q (q (q (q (w 0x30c455a436986d2 0x22f61c188bc956b 0x1f9a239c47308a1 0x149c35d4e6d801e) (w 0x1aee73c881707e2 0x133e34284cf0d49 0x1e3c32182650ae1 0x1954420833f107e)) (q (w 0x39e634182929cef 0x291a61acc35046d 0xc3c1754a478656 0x3f1c4d143118622) (w 0x2b846fd8e8d131e 0x3a36102838f0226 0x2c2c5f2c3b917c9 0x107c2488373002a))) (q (q (w 0x159c25584a7018a 0x110c5f280149daf 0x662221c6750ace 0x845444199814a) (w 0x2c7411c889f004a 0x158c15c82191c66 0x14dc69b402583de 0x4046af489f8cf6)) (q (w 0x10c414487e297cb 0x33dc71182ed096a 0x4a415c8a091406 0xe3c6f8857e9abf) (w 0x37441e741ff83fe 0x90c1f44dd187a2 0x906120888e9db3 0x41244ac8951239)))) (q (q (q (w 0x3dec4c540918122 0x181c2b74105938e 0x293a78cc2191e1f 0x3d41e34f338a86) (w 0x1d8c3c38aa91c2a 0xbb41e3c78b0ffa 0x3df62848d069e6f 0x3f1e24884ff19c5)) (q (w 0x1f327eec58914f1 0x1fd462047cd8432 0x180a620c72f0e72 0xa9c0404fef877a) (w 0x1e8a040c239046e 0x262a3d1c1290a3a 0x23527f8c9c71f8a 0x2e406650019f22))) (q (q (w 0x3ca41c286728173 0x3a642bd50078ace 0x38747cc4e998706 0x402607d8b5d0e12) (w 0x27ba805cc4f1145 0x17fc0aa49ef80fe 0x2ecc47945ff829e 0x395428d851507e2)) (q (w 0x365628e8d9491e7 0x3362170c3b305c1 0x1e9c1be4cd98b66 0x3b2c5fe8d270bfe) (w 0x182c10a858c8f4f 0x17841568bb297fb 0x311e1ca8c469a4f 0x39562478b091909))))))) (q (q (q (q (q (q (w 0x3761d8809501b9 0x36fa3b0c7611ce1 0x2bc2020c4a30082 0x36fe3358d890066) (w 0x195c32c8a651829 0x10546b74a658fee 0x332c585863f04f6 0x19445894d6f9bf6)) (q (w 0x9bc4904b138fd6 0x2486632892684df 0x249e28a848714d9 0x2c2a807c4e50d95) (w 0x154a808c57b083e 0x3f8c706445588aa 0x153420486a0a027 0x352c809440989e6))) (q (q (w 0x147c0da89ff0246 0x405e2498dd2a027 0x1ea280cc1230971 0x16ac803501b8bd2) (w 0x40762008c68a00f 0x30d256ec68315b9 0x30d610989eb0ece 0xf9a5b2c40b16c9)) (q (w 0x40c62a501f80d2 0x7c404b801498ab 0x408662580fa812f 0x33162b385a71989) (w 0xd0a811d0011339 0x147c4ac50259536 0x334c6ce5027836a 0x14ec605435986b2)))) (q (q (q (w 0x334e4828a929817 0x3fb2814c1390919 0x12445494fed8582 0x40ae0888a87094a) (w 0x129425584911e21 0x40b62c489d49e23 0x9ba817cf9111a1 0x1e4189503185ee)) (q (w 0x385455982528627 0x270c6a789b703de 0x272c10c82170426 0x246415c8efb12d6) (w 0x94c63f88d084a7 0x2342129d02f1332 0x94c3bc8a091a62 0x1b8c4ee86d713be))) (q (q (w 0x43c08087e684a7 0x40d60878a3ea067 0x222c37782531351 0xbfc4c390310602) (w 0x3cde10c8f3684a7 0x9a477c82e90625 0xf1c01282390b9e 0x7bc76d8e371c66)) (q (w 0x1a82134c2190572 0x1bb412943138f06 0x3bec52d8dac84a7 0x31f663e8d308f07) (w 0x3b245234dad918a 0x2ca271bc2b901e6 0x3b2628e8a6b0ca2 0x347a81bcf911189))))) (q (q (q (q (w 0xae479b5005a00a 0x14e455d8a7a9e6f 0x2c044f94abb8d2a 0x94c4ed50399a62) (w 0x1a7c77084aaa077 0x24ec3f3503d89d6 0x1f9a49dc8db075e 0x40fe048815d0112)) (q (w 0x410633d85391b09 0x3ac2821c3ad07c1 0x41046334eb181d6 0x175e15e85d6a08b) (w 0x1142823c50917c9 0x29fa228c3a90a6a 0xea446c5049891e 0xcf40b9819291b3))) (q (q (w 0x412e01883f882e7 0x413637686d70c59 0x16a42b38eaf1bf5 0x332a827c2071d5f) (w 0xe1477382e31dae 0x16a42b386751e52 0xeec626848c9daf 0x1f4459182cea0a3)) (q (w 0x371c429884d0e2a 0x118c66689749647 0x16a42b38be30c0a 0x29f653e8018999b) (w 0x2c6c1c7841f1995 0x2c6e2d485671e42 0xae16880ed0055 0x3332829c6011c85)))) (q (q (q (w 0x81a666c7b5067e 0x4156665827b1636 0x415e72386e1131d 0x177668e82550bb9) (w 0x136e34c84db1a39 0x25d234ccb3d0971 0xdec07a84490f62 0x1ce45b14b3d80ea)) (q (w 0x20c4074903c96c7 0x40f60f787fb12da 0x41666838be50035 0x5641f383870035) (w 0x313c1d788db0272 0x5643b6401b8b66 0xebc33584c1098e 0x31323b6c675154e))) (q (q (w 0x14d45b484c30cd6 0x145450b505b876a 0x176c783505d8d0a 0x285441f851315e6) (w 0x1a0c2f084631cf2 0xc941518a988bb7 0x2df41bc8395065a 0x25e45bf8b3520ba)) (q (w 0x1fc23184f70376 0x2a3c6e343258bc2 0x7bc5548f54951f 0x2df427587c696fb) (w 0x113c59887be8f8f 0x23ca5bec0ed028e 0x17fc4794f558e12 0x118c03f8978a0bf)))))) (q (q (q (q (q (w 0x25645cc8712a0c3 0x2a2e03f8a8b022e 0x9c1374b9988c6 0x23540da8342a0c7) (w 0x48c81350659316 0x419e3b18732a04f 0x1ffc18f88410d1d 0xddc01d8e950336)) (q (w 0x252c192889ca0d3 0x251c43c893d1282 0x1fec5088b20864b 0x19ac53a4b218bc2) (w 0xfa4324859ea0d7 0x2352836c08b044a 0x33ac67d506f93fa 0x1f240808c84a0e3))) (q (q (w 0x19240275073a0e2 0x163c14e805b07d2 0x3a2a14ec56716aa 0xb62745c3810826) (w 0x3a5453150758e6e 0xc143bf82530ffe 0x3fc15c81ef1c2a 0x1294137837701d2)) (q (w 0x41de2498e910946 0x14343a78d7917c1 0xcac43688b50a06 0x225c4d781ef12ba) (w 0x3d64531826f0bc2 0xf0c17b82530dde 0x82479489bd0b66 0x25546bccba7123e)))) (q (q (q (w 0x26f45d3891f20ee 0x41e61e182091e52 0x2bd283dc35f12a9 0x193c5444af5858a) (w 0x129c07a83770626 0x22d411c81011c5a 0xca4191832b0ebe 0x298c2f0889712da)) (q (w 0x7bc4aa82531eb2 0x41ec57a826f0572 0x41dc275907900da 0x275c4af80d30926) (w 0x82479489bd0786 0x1f6283bcba7123e 0x2a2283cc08f010e 0x12442b084a501d2))) (q (q (w 0x11c43a7837711ce 0x41641d982e107ce 0x21b445a90791af2 0xae40f7895d0656) (w 0x9bc2f089af112e 0x1bb43778f5914c6 0x16cc1e182f704a6 0x82479489bd0cea)) (q (w 0x257683b8ba7123e 0x388425581130609 0x41de03c8ca29af3 0x25744aa50798252) (w 0x297e28a8a5e92bb 0x383c3b988171d0d 0x20043d8881b186a 0x3a5481e83290646))))) (q (q (q (q (w 0x118c0f785e1112e 0x1ecc5dd4e0f8572 0x18147ac85df0c76 0x159c2d48ad50afa) (w 0x16144f28e0f137a 0x2634231820913ae 0x26bc165817912ba 0x277c81881798dde)) (q (w 0x247a3d9c95506ee 0x1bb43d9907b974e 0x346474a47b392aa 0x413268cc1ef1c2a) (w 0x2b547578c0304a2 0x123c10485670b52 0x1bbc57186e30dda 0x267c2478cb719f6))) (q (q (w 0x257448189550f66 0x2b8e15c8d188f67 0x41fe013907d84de 0x41fc44882f520f9) (w 0x1bbc531891f135e 0x41f64de837705fe 0x41fe27f8b691929 0x277c256907d12a9)) (q (w 0x1fec5088b7aa0fb 0xbd41374b7b8bc2 0x25541bb817905eb 0x2dec3988bf71122) (w 0x2e9c48f807713ca 0x26344de907d133e 0x1ecc275837712ba 0x26d4164417993be)))) (q (q (q (w 0x26d633a86030022 0xc742b48d1d174e 0x1abc300825104aa 0x159c2d48ad50afa) (w 0x106424d820902f2 0x2cda0bcc9770f66 0x3b3424080d10356 0x190c1508bd51906)) (q (w 0x178423187eb1036 0x298c48f89af16f6 0x255417f86e30dde 0x26f464280350076) (w 0x13ac1bb895d131a 0x1ecc20c84a10936 0x27a201ac97713be 0x224413786f701e6))) (q (q (w 0x26d418182f905fe 0x95418e85691a3a 0x15f4357860104a2 0xd42b385a915aa) (w 0x1ecc20c849b0412 0x1f6201ac97702f2 0x3fc0848d61091a 0x3c542a7403b891e)) (q (w 0x123408b88d7036a 0x144c27580e9091e 0x224466f8557135e 0x5e601a8ae10076) (w 0x27943fa8715148d 0x2f840dd850b0a9e 0x9bc68d88b50572 0x1f642d180db0202))))))))) (q (q (q (q (q (q (q (q (w 0x13642ab89af02f2 0x240c33a8e550a26 0x123c1048dfb12ba 0xec4488cdf09d6) (w 0x2a920bcc03515c2 0x6ec4f2854f0656 0x155c5f089af0a16 0x346c47c851309b2)) (q (w 0x41ea20cc4eb091e 0x37ec4de82b91ee2 0x22d420c81170412 0x5e4089826f021e) (w 0x2b84074803b1122 0xee33a803519be 0x2da427f850517c1 0x123c66f803b135e))) (q (q (w 0x3b4494403b806a 0xca419188df0f0e 0x225c0f78b3d207a 0x178417b826f0572) (w 0x1bb417f89df123e 0x257c094895514c6 0xd46fd89bd13ae 0x267c55f89af0412)) (q (w 0x3d644ae898d0076 0x1ed409683d2806b 0x1cd41bc8a091406 0x33bc0a98c790e5e) (w 0xee094895f1662 0x19d45f18ab71e95 0x5e680a8cd4825b 0x1d6c0a78a0b0441)))) (q (q (q (w 0xae44af87bb16fa 0x106603881291662 0x11c45378ed110b9 0x90c17683e90f1a) (w 0xeac310859f0422 0x13ac281850d1526 0x12940748f1c8903 0x22c1f48dd508a6)) (q (w 0x4a424090590766 0xcac83a8cfc8903 0x22745ca84f701e6 0x1d6c2408f1e8eb7) (w 0xbe413782b912a6 0x1b4c4a785b50d9a 0x33a416847b3806a 0x1e343c08e2305da))) (q (q (w 0x3e23ecc2b90252 0x13cc25284851d26 0x3cc4074895f09d6 0x5d44a587d514de) (w 0x3b436689530eb6 0x41ca07cc26f01ea 0x19ac2b384251e92 0x37e40228e9d0cca)) (q (w 0xbb41a282110512 0x3d407c878d1c46 0x12044a087b301da 0x254c13782b90eb6) (w 0x1b4c36682f9129e 0x8b44af86750b0a 0xd409484ad0b6a 0x10961ce871281f3))))) (q (q (q (q (w 0x3e2240c2f904dd 0xe7425c47b385fe 0x1a1458a4135826a 0x3d041f4490389da) (w 0xf9c4aec59f1253 0xecc045822512ef 0x292472e49b5a0b2 0x209c73b835893d3)) (q (w 0x15844f488391472 0x1814307860d17c6 0x285427684f3151e 0x1a0c15c895f08c6) (w 0x34721acc5e10a3a 0x39e2349c693058e 0x4e43f34a15959e 0x1bbc1808880954b))) (q (q (w 0x3f5418e829c956f 0x2afe2d485670cea 0x257c1758fed05dd 0x2c5655b887895ab) (w 0x41c0cd906911f9 0xc7c195889d04b2 0x9662b581ef112e 0x251247ecc090069)) (q (w 0x2adc47e8ba78daa 0x2f8655b894491fb 0x320e2d985a900ed 0x2f82552caa51059) (w 0x40f44254ce98daa 0x3c426b0c8970bc2 0x41c12c855f08da 0x35844f885130a12)))) (q (q (q (w 0x225c195889d0392 0x241c47e8ce9006a 0x2adc58a8be11586 0x724375894e8393) (w 0x37020e4cab717c2 0x22e47ea82110c0a 0xd458d904f04a2 0x159c2d486eb0daa)) (q (w 0x23f433a81c9128e 0x2f8456182cb0d3a 0x1b5401a41c9956e 0x2f840e4868304b3) (w 0x7265278b1505be 0x22fc0d883511e9d 0xd447ec1170a26 0xed46948d1b1e0e))) (q (q (w 0x13ac280850b1526 0x2ade24781c90cea 0x55c07f848d06dd 0x123c54f8cdf19f6) (w 0x158451c88f482af 0x385454487790c9e 0x128c252837701d2 0x3c0a47ac1ef0572)) (q (w 0x1f241d988e70882 0x19d4335849317c6 0x2a2447a82de9513 0x1dc641851d1c42) (w 0x3ff40e481571286 0x1b345618907128e 0x3b4a544ca6312a6 0x27ac38a8c35160e)))))) (q (q (q (q (q (w 0x2c560f782b912be 0x24c442e80950871 0xeac28e8b150fea 0x142c00d8a931286) (w 0x9bc287889d0a02 0x252c0e485b305f6 0x2b0c483894f128e 0x23f4260401b89d6)) (q (w 0x250c24783b51a36 0x140428580771526 0x118c2758ac30cea 0x253c0e4801b1282) (w 0x254c5318a891f3e 0x10e67c888be8037 0x254c6a988fd9286 0x2adc0ab4a8994c6))) (q (q (w 0x23f46a7894108c6 0x6c5318a89113a 0x3ff40e48ac312a6 0x1adc37b401b929e) (w 0x6c2a1869d1513 0xbec6b74ab78392 0x34ba58ac5670b66 0xb3c5f0c95f0652)) (q (w 0x31941c28b149907 0x12446858a92962b 0x312c3834ce98cd6 0x30d410887711bbe) (w 0xeac31088010b3e 0xddc5498e951a32 0x33a425284a70a06 0x1d7c0838b07150e)))) (q (q (q (w 0xc8c81e889d0f0e 0x7bc44b83290656 0xae458a89470bc2 0x257c2d982fb04de) (w 0x1a744a58ac3120e 0x2adc01a894f0036 0x383c16f4b159286 0x3194697c94719d3)) (q (w 0x250401a894b0b0a 0x33a26b0c3771286 0x250c4a0894b0b0a 0x9541644ce986ee) (w 0x3fbc17d904f0022 0x159c2d48b1b19f2 0x1a542488ce9128e 0xd434e86751526))) (q (q (w 0x6c55b8b151ac2 0x7245618907129e 0x33a41c58d2e99d3 0x252c56189070b0a) (w 0x2adc0e4894f0036 0xddc58a89411286 0xbec2fe8eee99d3 0x332c6fd8b0b1fde)) (q (w 0x19d42b385a918ca 0x39342138a928bfb 0x12ac15184910a1a 0x41c321863b094e) (w 0xc8c81e889d1036 0x161444b83290656 0x34be2f089071296 0x33a42fe894705be))))) (q (q (q (q (w 0x2b0c58a894108c6 0x7244a7801b0d3a 0x34ba2fecab7006a 0x2c560e48ac308c6) (w 0x16cc3b680951a29 0x33a60e485431586 0x332c585841f1f5d 0x2c544a385670b52)) (q (w 0x6c34e82df05f6 0x17f46748941156e 0x325258ac94f1586 0x123c44e85031a52) (w 0x225c074832b02ae 0x241c1e182b91a32 0x4dc4164c95928e 0x1b2458d8aa5954a))) (q (q (w 0x2b0c16f8c9519a2 0x253c00d869d1ffa 0x17f455b80350392 0x2a4a00dcb1506ee) (w 0x280460b8e4b08f2 0x2a9c1d7876d0cd6 0x17f400d89410b66 0x150c5618ab7006a)) (q (w 0x55c47e401b8392 0x7bc56e889d0a1a 0x251c4a980350572 0x334c36f86d305be) (w 0x3ff40e483f707e6 0x17f600d8ac3120e 0x6c36984390069 0x1924779476d9286)))) (q (q (q (w 0x56445f81831606 0x2a9c1d7866b098e 0x1b7c4a981c90cea 0x9bc15c86d3006a) (w 0x6c2d7876d05f6 0x2c0c45f41599586 0x41ca0c1c59f0422 0x41ca55bc3b50776)) (q (w 0x131c0c181390c3a 0x7bc56e889d156e 0x19d43358567128e 0xbec13782b9120e) (w 0x1b7c4a98ac30b5e 0x1db436980350392 0x55a0acc1590036 0xbac08b84c509b2))) (q (q (w 0x283c1a8885313d6 0x18745498495117e 0xd415c815917c6 0x1b7c369826f12a6) (w 0x16bc2fe876d05f6 0x72433a8ffd0036 0xd440d88b288037 0xc0400d41578a4a)) (q (w 0x56636b80348037 0x1b5c01a8f9110e1 0x108a0c1c01b10f2 0xb241fbc4a907ee) (w 0x6c575442384aa 0x1e3c7708ae0892b 0x39e4189883f01d2 0x17f60f785e10d06))))))) (q (q (q (q (q (q (w 0x6c3b6c6d710f1 0x2adc5828034956f 0x9bc44b903d1096 0x222c0e485e1092a) (w 0x1256561801b10ea 0x125624a801b15f1 0x413a55bc01b15ed 0x300c3164aeb84a2)) (q (w 0x177c7218251091e 0x1b5c01a8683148a 0x118c0c1887f10f2 0x18142d485671586) (w 0x13ac24a888319a2 0x2adc44781c91116 0x6c43c82f70036 0x3d34271836e95ef))) (q (q (w 0x2a7c79090511806 0x2b0c33a848f19be 0x220c57b85a90ace 0x60c43f8873092a) (w 0x6c43c86ed0036 0x17f427588f48307 0x1e4c24788830a26 0x16cc56188751a9e)) (q (w 0x7241298ab7111e 0xbdc13786d7006a 0x6c43c818310fa 0x15c42758a14892b) (w 0x2f8c335856111ea 0x40f44258dc70c0a 0x14742d985e1112e 0xe1482a8f2889c7)))) (q (q (q (w 0x125443f84e31106 0xd417b826f1792 0x18c455b888f0dae 0x21e40c1887d04a6) (w 0x724561801b10ea 0x60e16583048037 0x2c820e4c4911d01 0x28442f08c450ada)) (q (w 0x15b613a8ef0892b 0x17f63118ec30d8d 0x2f621e6c3cd1bf5 0x42c13748739772) (w 0x23d68358aa68217 0x346a55bc117144d 0xa747f34ac38276 0x3c14266429d8b66))) (q (q (w 0x25c00c813a95ef 0x23d46f5905b1b5e 0x50c33a8aa7091e 0x2bba553c5b30036) (w 0x1ce40a58aef8252 0x167c3028a1b10a6 0xfa4036805b0366 0x1f9c07483b305c2)) (q (w 0x155c2ac8e91094a 0x22722acca410a26 0x253c4a388bf11d2 0x11f40d98af99286) (w 0x18b42cf805b07d2 0xecc008817104b6 0x251c2f089f688fb 0xa9c71f4b05929e))))) (q (q (q (q (w 0x241c4a7894710ba 0x11f258ac735067e 0x199425284e90222 0xecc00a88e709fe) (w 0x156453f81c11dae 0x1b5401a82f9154e 0xbdc37586e11e66 0x6c13785b30cea)) (q (w 0x3a4427f801888fb 0x29fc375847d0fce 0x39e223ec26f1482 0x253c4a385e10e42) (w 0x163c748856109d6 0x3ccc17b82f90fce 0x1bac0e086e11dae 0xf841bb86d5006a))) (q (q (w 0x15661d585b308da 0x253c4a18a29128d 0x250a390c4eb117e 0x3a40d5814b0252) (w 0x2c5439084a50abe 0x16c2cf86050896 0xfa4036855905c2 0x290423e846d0756)) (q (w 0x3b5c79982f70036 0xd437581c10dc2 0xbe455385b30daa 0x44c1b9447d84de) (w 0x16cc33a88731ea2 0x3ea22acc4930cd6 0x28a623a846d1b4a 0x163c28283ab001d)))) (q (q (q (w 0x28a4439855906e6 0x11f433584910926 0xbe433a86eb0382 0x267223ec5b304de) (w 0x250a2acc9ad20de 0xfac0368945169e 0xe4c1d5800f0826 0xbe400d83730b1e)) (q (w 0x124433585b305ee 0x70424d8493091e 0xecc5dc83e6954f 0x11dc3248e40962b) (w 0x3c7c24b218b66 0x15646f08da09653 0x2e54302806d006a 0x25142d98be30036))) (q (q (w 0x2c841f58b290a1a 0xe4c1d586df0da6 0x126c58a858f154e 0x19ac248848f0926) (w 0x19d42d982f705f2 0x3143e4455989d6 0x6c0a1813c954f 0x6426f8da31643)) (q (w 0xecc55383810f92 0x290417b83ab075e 0xbdc4a24aa78ab2 0x2f260138906969f) (w 0xe1417b82f90036 0x3b1c52b4bd9818a 0x6c398872f16f6 0x13c5828a54992b)))))) (q (q (q (q (q (w 0x54c03683e908a6 0x4a42d9894f192a 0x13e30289470036 0x1c3a582c4ad1641) (w 0x1fac6bf470f9d8e 0x298c4a788bf16f6 0x94464f4b21928e 0x167c0c4822915ea)) (q (w 0xd4366862118ce 0x139c00c8b4d0e1e 0x2d3c5ec8b0501ce 0x4406281030702) (w 0x16cc17b82f90036 0x39e553855909d6 0x15543658ba50fe9 0x16c1f48453087e))) (q (q (w 0x1884332859f0422 0x114c58c41899a16 0x16c1a283e905de 0x139e2cf86cb0422) (w 0xadc2298b1905d9 0x8442ca86c710e6 0x16842b0804e8b2b 0x137427386230b2a)) (q (w 0x34941bb801509b2 0xd40c486d3094e 0x13ac00d81290e1e 0x120a273c6750b66) (w 0xf841f38413010e 0x120c25084e68907 0x1b343f38ed70312 0x4a438780350da6)))) (q (q (q (w 0x290427582f70036 0x19d45538ff90ab2 0x9bc23e80e70b66 0x24346a1842e8313) (w 0x1b343f38ed7004e 0x16cc17c801b0da6 0x3452217ca410cea 0x16426c859f1252)) (q (w 0x159447a87931a86 0x10bc14e8027121a 0x3fe452082f90036 0xb8214ec5b30cea) (w 0x143442e8a9308e2 0x6fc3e481110392 0x6c14e8189172a 0x156452085b305ee))) (q (q (w 0x9bc23e80e7154e 0x11f413782f7128a 0x337c02c895c81cf 0x19d424788f51a86) (w 0x1944bb41898b66 0xe1c6bc429d80b2 0x21742388f50885f 0x2e540df81112056)) (q (w 0x41e2273c2f70036 0x21744a18211054e 0x11c40c4894f0b3e 0x6c1fd846f0882) (w 0x298a0c4c9070b66 0x1ce476387f51b92 0x3ca40138ead0e5e 0x3c4444e80e905c6))))) (q (q (q (q (w 0x6c48381892056 0x139c2d982f705f2 0x3d042cd418988a6 0x1294255866b0922) (w 0x378c27b804e8ab3 0x3b1c01a8a630da6 0x22744a18f690e5e 0x23d42cf890710ba)) (q (w 0xddc02c805b0222 0xb841f48f510ac2 0x6246ba887307c2 0x16cc17b82f90036) (w 0x13e5a784e70cea 0x3a4402783750b1d 0x13e17c82f7085e 0x10bc02783b30f91))) (q (q (w 0xbdc23e80e71d22 0x9a027c26f05f2 0x167425686452006 0xdc404685af1b9e) (w 0x20842b283750fce 0x16e17c801b0cea 0x243c4be8d49131d 0x23433f8be2811b)) (q (w 0x12ac1de8377088e 0x44c242866b091e 0x6c1c9805b0d72 0x180a02dce9105f2) (w 0x19d435c866b0cfe 0x180a073c05b05f2 0x39c1ba87e70b5e 0x3a4417c867500b6)))) (q (q (q (w 0x253c192895280b7 0x50c073c9071286 0x62403b8ff68313 0xe44364894c8313) (w 0xc965e4894485c3 0x3b1c39783431281 0x1b4c0c4442f8252 0xbe47fb842f006a)) (q (w 0x241c00d82f7172a 0x215223ec2f905ee 0x54c36987350ec6 0x241c2178baf006a) (w 0x6ac10582710196 0x18419a819b05ca 0x16845dc8211044e 0x19bc3358391083a))) (q (q (w 0x44464284ab0ab2 0x2d3c7fb812908fa 0x4c17c801b0286 0x19d417b805b0012) (w 0xb842cf442f8cfe 0x123c7838d4319be 0x16c0048675085e 0x191437b42e18cfe)) (q (w 0x1b1c68e857d0d56 0xbdc25282dd05c6 0x3d34221442f8ace 0x127c2bc44438c3a) (w 0xb8c6fd44e78cde 0x139c35a45598956 0x12a413186f7066e 0x156424f838b04fa)))))))) (q (q (q (q (q (q (w 0x199c33784910886 0x3f9c5aa8227085e 0x19fc17b82e10ace 0xb8602d80130cea) (w 0x241a19bcf4d0ab1 0x6ac0658153175e 0xb940cd820b04e2 0x188c37b42718252)) (q (w 0x11f413883351d56 0x18c00986750b3a 0x1044335806900ba 0x127c17b8015083a) (w 0x1ce403b80090cde 0x2347fb8cf70fae 0xee4248833706ee 0xb841c9805b0776))) (q (q (w 0x19fc00d82f9090a 0xbdc0c48944811b 0xeec17c801b0b5e 0xb841dc8491066e) (w 0x234255811100b6 0x263c3e18bf684e3 0x9c423e890f12fa 0x23425580e90222)) (q (w 0x6c2428491066e 0xeec1dc839305f2 0x2fda046c05b05c2 0x243c4be898f096e) (w 0x16bc17b818884e3 0xbe400d827108fa 0x16c17083bb0726 0x44407484a306ee)))) (q (q (q (w 0x16720c4c08d094a 0x6242b385a9085e 0x16c1708069011a 0xb8c757405b8cea) (w 0x22e42488251094a 0x35641dc80691e9a 0x1bac0e08e910ace 0x2362d486e10ab2)) (q (w 0xb8c16e85dd1d5d 0xa9c4614189894a 0x241c4a7885d175e 0x9c641789430252) (w 0x5d44a18f911d2d 0xad475781e704e2 0x624337849f04fa 0x3dfc220855f0356))) (q (q (w 0x239c7f38d4107f6 0x1b5417b8035011a 0xe2c5e78bb90dc2 0x159c2d48d590ab2) (w 0xbe4748801b0cea 0x23602d86eb0382 0x241c4a08baf1a8d 0x16746cb80cb1286)) (q (w 0x239c1c9806300d2 0x6c33a867f1772 0xfcc208841d05ee 0x121433583770722) (w 0x4444718c850956 0x16c17c808d0dd6 0xeec2cf40698012 0x2a7c39c814c8197))))) (q (q (q (q (w 0x23a44f9894310a6 0x1b844d688bf0242 0x253c28980350a86 0x241c4a0807f113a) (w 0x251c44e8fbd0036 0x6ac57c414d8036 0x7040a68e550abe 0x1b844d6808d0dd6)) (q (w 0x16c2a182f905ee 0x13c0348009006a 0x367456a414d84de 0xda43478527065a) (w 0x1fec5088a091406 0x2fdc398872f19ca 0x1fc1bd83790252 0x25044a7889d1286))) (q (q (w 0x257c483894b128e 0x2fdc5c48bba8313 0x241c4a089430312 0x3cec66f84ab01d2) (w 0x24034814d08a6 0x1b844d6808d0dd6 0x150c17c801b05ee 0xd4137804f00b6)) (q (w 0x1ae424788fc80d3 0x3a4401a80690fce 0x13c02d82f70dd6 0x1b5402d406984de) (w 0x16e137804f00d2 0x26b436a87210069 0x41fa034c5070a86 0x34f4034408d891e)))) (q (q (q (w 0x1c82034c6eb0aae 0x1a43f38113011a 0x1b5401a86eb0b46 0x1a62a18507135a) (w 0x3f5468e825b0ad1 0x19d43f38dcd058a 0x9c2046c5a90ace 0x2ac14a81e70366)) (q (w 0x2ee400d82b51d5e 0x53633a85a90ace 0x27ac4298bc3117d 0xadc4a18aef05da) (w 0x22e4108814d04fa 0x3d345b4808d1efe 0x2c6c585849b0942 0xd403485670b52))) (q (q (w 0x19d436a855b0aba 0x13fc37582f90036 0x141c4d685090a0a 0x5473640698a86) (w 0x1a617b8068811b 0x39a0a6cff7131d 0x25140a18027095a 0xc92073c9070036)) (q (w 0xbdc03480e700ee 0x251203bc2f90036 0x33e2073c2f700d2 0x332c2be849b05b6) (w 0x159c33a86ad0d5e 0x107c47b41898b52 0xb6c2fe84a90922 0x253a0d9c5670402)))))) (q (q (q (q (w 0x37ec1bb894120c2 0x13ac33a8dcd0366 0x33442d485670382 0x33e20d9c01b172a) (w 0x34f424787e7058a 0x334436486c50366 0x3b3417c867501ce 0x2c6c03482f70dee)) (q (w 0xbdc48380770312 0xb6c26d407785f2 0x400c66488f704c6 0x159c2d7861f0c8a) (w 0x33444a240e7998a 0x2f220c4cecd01ce 0x6244a28b950e1e 0x16bc36f86d3006a))) (q (q (w 0xbdc03484eb00ee 0xbe400d804f00b6 0x144c783407784de 0x241c21c80268313) (w 0x1b4c01a82f90036 0x9e17b8069128a 0xb1424985691a39 0x38ac7ea882104b6)) (q (w 0x243c74689a70c3a 0x159c2d7801b0cea 0x334430e80e68367 0xbe436980270366) (w 0x31947a6402780d2 0x159c2d48b0b0dee 0x534590894481cf 0x6c1bb849b1a52)))) (q (q (q (w 0x39c27585a3011a 0xbdc37b86b705f2 0x143c281850d004e 0x3aec45f41b380d2) (w 0x129c0a68485128a 0xbe400d81b315c2 0x140c286802701ce 0x1a417b850f0222)) (q (w 0x9bc02d807709d6 0x640464027809e 0xed46268c24809f 0x16a42b383cc80b7) (w 0xa940f58ae680d3 0x1dc58687a880ef 0xe545038c4680ef 0x894065408d8a36))) (q (q (w 0x32e2da8be306ea 0x2ca2073c11104dd 0x13bc676414d802a 0x183471841b38a2a) (w 0x98c311803483d7 0x9c6302830d03c6 0x2d5411f8eef0451 0x9c16584470c4a)) (q (w 0x242d68fee847f 0x1a4467c427d8ace 0x17e44cb42958922 0xa56164829511ee) (w 0x122a15ac4930d25 0x3d403a8701170a 0x5bb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262470492037476321796196261893),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,16711999512),(18,4685936921013209440297),(19,16711999540),(21,51177306242105847302383458256748224518),(26,139654688727166),(27,66800826099900788803485832),(28,4787215711312213236697871265726632),(29,11419163619995190346291624106874146230159129247748),(31,5071152112789361013403091452731526),(32,616564265711256713582966374568),(36,10920657160113913782279),(39,131956026753228),(40,13209264929291949719559),(41,170437120507942),(45,609138741206458775317956386984),(52,1121523316177871012),(59,279807093602228168109632856089),(64,49183727934602858485059269188141498372),(65,17613731421256547063769279142847102980),(70,3579060206902842671112),(72,7416311779893550694533),(75,9076811512392852275335),(84,1720444884831576111),(87,389300641935207681905832873525591345864708),(88,14020088513050473963580),(89,2287567419519688425480),(90,12953264168),(92,62871780364736985262334092),(93,122607224619151),(94,16040190086),(98,13154820243),(101,616566079173750576227887906913),(107,262472003489930288054682533909),(108,129660319644891343849947155),(110,532374972757682964120619630737),(112,557138912068617926376648736870),(113,69823915677937120580886660),(114,12081062043),(115,10537312308),(124,616563962114513023651839402009),(125,19949194611137382822494212),(130,76170813038783645434060825),(133,10268876852),(140,14647012049144898576388),(143,9076816019291618295955),(149,119998505593084561550729220),(150,338959789750928673667267516956900908990489),(152,307041169708493860410606764060),(154,1540282755446284295),(158,14362542231),(159,4685981958111276548134),(160,14362534021),(166,981900731069595794),(171,4686022487209253527581),(172,136904701386878),(185,477901076598062978133166014604),(188,465523892125557326400481637227177852452868),(189,1032472520945181810018459394054),(193,105564391800885),(196,136903627685983),(204,66497856833787026402918545),(212,389329884951174371177438964367626783047694),(215,9076870067985173766183),(217,3579078225696647258134),(224,1966243),(228,14698127508),(235,118210990350469),(236,9335092931777203462169),(237,51509734987502575367690101888523583492),(238,222108194734179),(239,896314743211597958),(240,574474001627545014367587459225),(241,210015244632123),(245,2576175538829833561149505236582446),(248,1108009218089869447),(251,10773348923201055662084),(252,732948758531360015135107252228),(255,8560320695473521459333),(259,810742502202318980),(260,17047003262),(261,1026915284316102788),(262,1396172512890789910),(263,2832521351001025697565294186248716243516326020),(271,3800358069446904061959),(272,93702598165043754723098630),(273,4990069519723467428909853051265186),(276,95668787273862),(277,126455515512999),(279,38388006967746293205286953),(287,75264450855135321188040869),(288,138555176222744),(295,37480611392548597035008028),(297,136902150586440),(299,1860055372158091323),(300,136904701649022),(302,14765416596),(303,10940022939),(304,38388006967749042118574128),(305,102266259734690),(307,1387137825576951828),(308,38387527307363277749952537),(309,6247289199093131545702422945169428),(310,11363685274753373192237),(311,1474612),(312,115461603328233109619753019),(313,139103322013844),(315,62569032400989367489888392),(318,609136625549371947772553003141),(329,14020088513050473963612),(330,2821379144015471712278170369828766943362039894),(333,13825794191),(334,70126220915305778919956615),(342,1711436585126076507),(346,9335174024613210841235),(356,102266662445202),(364,15790975927630359339028),(366,30528070408622418444886021),(367,16711360564),(371,15237506057473788264511),(372,170428396429350),(376,38388006967746292265304095),(378,12953264180),(392,170428396429334),(393,309521886043794948979329105940),(394,1270082716897075218),(395,93998483759847569669636122),(398,1144046262788087982),(407,32038784983802034472189980),(408,83573018345605),(410,851279847053607069),(413,13134644792563942072388),(415,3481969),(417,10330505466592283009046),(421,1720444882952609823),(427,1148524020670759074),(428,2776758597637599765843566415735530374811951157),(434,1540298698364862486),(436,59157582676319694354885823030704128004),(437,68623971425745345577507974570825662468),(438,138554573168781),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,1459208065542299657),(447,1459221259950268420),(452,1040457421494231173),(454,3210012724991264759828),(456,1026932878649892996),(466,886463599641378489965073776712),(467,262474119257666047147497807878),(475,999917328669024391),(478,963883583378350214),(479,631423777459952433327421112520),(480,1035945575865442438),(482,115154243088435036375621705),(483,93997782959209305279373337),(485,99143871148963304418385990),(489,3657466509065925752195006043365936717879115780),(504,15053020595190753755202),(506,923326993851793540),(507,23295459122616046743833533921442569923996003917956),(508,932334193106534532),(510,986377388634980484),(511,7564070402610823307400),(512,119860593524899),(516,114860939934234693262360653),(523,8449626711986783191181),(524,1182078346846541850575458854279204500754604041),(528,986396082614501511),(529,190836401132470654925484309884457532794857266697265284),(530,215425748045417224110983938055),(532,1657386792527716423),(533,13577312605488510918735),(534,1657386792527716400),(538,15237582624165011775561),(540,12885942359),(541,4685981958111276752969),(548,15385071001762416197637),(551,14647043593583743614985),(552,71939388270291888180371598),(554,12986944728737727979552),(565,1031448572636569773),(569,72846562295392469364818062),(576,16711491636),(577,4868352776762629605346744353718407),(581,11363649242107861958661),(582,1040449725516660871),(586,15385251158945677746236),(596,631423777792034362898391646343),(600,623997044287571273169042440361),(606,122608969900183),(609,122060220711062),(612,1013428127551529110),(613,1108007568553853078),(614,1044949476249747589),(615,1711436584253612092),(616,8449545648294411444359),(617,10404391531424638009371),(618,15348127970173423058976),(619,126035128804232467466305562),(624,76775866352537745550262422),(625,2776757231523527097896277854362363536242712612),(627,8744788131264694026421),(634,7221384636383246640998920344600598),(638,139654620438559),(660,1540281106178498585),(694,70126147164346734819516584),(695,4686022494356817559590),(697,285879038751113741322322267948967764501564111989571650),(713,29319919505397767626555414),(715,16711360542),(716,4612194980714175078429),(719,1071984270166769830),(721,125357748822163),(726,127008962322565),(732,70126147051756743531069572),(736,76171182117838041390915780),(745,227056332455986),(747,15385134050510213914643),(748,4612194981816908029993),(749,338956963031816968053069971042721671225369),(759,2271899778577775274351287710793772),(760,307042076661112988414421516332),(763,1085493419445690537),(765,29319919473846178935914504),(767,1012719580152844817852717539348),(768,1135039063399170220),(769,74357498236005667501834374),(778,13503521126143398363182),(779,14462814868921438027822),(780,13503584176538181550126),(787,76775645059170552631640265),(788,1144046262788341934),(789,131957436235919),(790,1144046262788145326),(791,628946386297930151885490462885),(794,4868332964281059952614886513688712),(795,115154353777909426801123369),(799,623994323909329235073845215428),(813,1544801748974714930),(817,122060220711091),(820,108202661339683947062591529),(825,343044507402265591544174252189366915236005),(836,37726427264749947154098793598728608058268772270146),(838,262470492037476336092465086468),(839,14020097521898996146236),(843,1148555905367113890),(844,29319919527919614054105110),(845,103367843513964111937658905),(861,67798375979969928268801065987965812802),(862,4686035996358532907030),(867,1148549311787319474),(883,2072817),(893,1751936540138848260),(894,1396185706023608345),(895,1769950938648330244),(896,10330415389651463372805),(897,123160269340877),(898,124824616366432827151122451),(899,1823994134176776196),(900,1842008532686258180),(901,1724931989905834064),(902,13135072631779763200021),(903,574473998380409086857487581209),(904,3800452665382795550742),(905,24181209932196912868540424),(906,3547445),(907,900767759061950487),(908,1612476689999912967),(909,12987070831177568067609),(910,3350797),(911,1253416),(913,3481873),(914,3514641),(915,1751958533056086060),(916,1769972931565568044),(917,1612345298024652847),(918,12987079838376621506589),(921,10920927384338228887560),(923,3514649),(924,3547417),(927,3318043),(928,2892061),(929,3514653),(930,3547421),(931,1860038328989302806),(932,3514655),(933,3547423),(935,9371927889075674161278),(937,479138343962291102634094280808997119688736),(940,30528586917451534510006291),(941,58034195288656483340165145),(944,13023910245339240800273),(945,3481897),(947,3547433),(948,14352044320389790793794),(949,14499618272979467206722),(950,140204443893784),(951,15090976935049859096580),(952,1819512527466643500),(953,1842030525603495980),(957,125908846542981),(958,15237573608719688327227),(961,37783433282871452972195881),(962,1844890602695607746582),(964,3137895),(967,3449189),(968,38388006967750141026107440),(969,127008492937417),(970,945856316234855744563084771390),(972,38085074311364760144543774),(974,115462211051653),(975,3252549),(977,38387564200849228427501593),(978,3318085),(979,46524744610296222429038937919946170386),(981,594281344819589377503037358216),(985,75264155427950332706742297),(986,3481929),(987,11437445244293854076953),(989,14942340130748496445506),(990,1878068121400131634),(991,14610298737421724516418),(992,1715938534814793778),(994,14499438108649850052614),(995,15385147562956551528489),(996,105562915258500),(997,1134987379439861884),(998,4058747622506614882345),(1000,3449175),(1002,3514711),(1004,8681183309035657821821792917069844),(1007,307041169708493862060008423452),(1009,17614218290707897049534109230584676396),(1011,131951194325124),(1016,16979828883),(1017,963850593599782998),(1019,3800421132487279058966),(1021,3416421),(1022,3481959),(1023,3481957),(1025,107598382897330015296585737),(1027,3449191),(1028,120956547833989),(1030,12064648055249806393410),(1033,1711436584522055740),(1034,1860122994069708897),(1038,1148536116574019785),(1039,34156213174251582665654304),(1040,1008886589873487968),(1043,1860053722890649650),(1044,103367843486942514576433177),(1045,38387564200847576878358559),(1046,8523395679379461947524),(1047,4422080338314117699579800034803847),(1048,15385071001762416369684),(1049,1031448572636463213),(1050,13134568224770857803817),(1051,17047683159),(1053,15385147558008749203476),(1054,8892371098750474723463),(1059,13171547294508356788286),(1060,51177427936563469212387987540404125700),(1067,85771571437601),(1069,51177427936563469212387985891740778502),(1071,1085493419378811016),(1074,1873554076412198953),(1077,13614134027244725207072),(1081,74357498236005668173193351),(1083,4686035998007800348697),(1085,136354073264332),(1092,15237582624166085640233),(1097,631419243840446821342454792354),(1098,138555176222760),(1099,4612194980714644938793),(1101,1085494519158989007),(1103,1148541614467727495),(1104,210015244501051),(1115,13135027591934862721045),(1116,75264487748623469815120038),(1118,1085494519158907081),(1132,1108009217821368521),(1133,1040449724912705683),(1134,8523413693780588830886),(1135,26296830039966268799524884),(1137,123709488013469),(1138,572025877991694367),(1139,628947897750361596845895565510),(1140,314474553079768619037713752093),(1141,139103322169492),(1143,11474446833129337110566),(1145,8276094665860639745236720230613024),(1147,8707908163813708087502),(1148,136904097587350),(1152,76170591758966837843533957),(1153,4612122919274396909628),(1154,8892371100950639263949),(1156,8892344063958369771656),(1163,29319845686869884097708052),(1168,77078208564475836403204296),(1169,8523427206779433664659),(1170,119998505593084561550655492),(1171,3579082731498989207584),(1173,76171514195260163705348244),(1174,136903627776207),(1175,9187514500331408646344),(1176,106389641527148872808505361),(1177,12987070831176427577376),(1178,12987079838375883300889),(1179,67103426737414140121596054),(1180,108207937653510898394652755),(1181,594281042256102087718092349572),(1183,7785431311701242953865),(1190,139653010940109),(1196,240188780329932554224498057238),(1199,67),(1200,1040457422433755271),(1201,1391679912071176228),(1203,139102650998985),(1204,14942159953224739758086),(1206,15385147566807594008612),(1208,136349240836228),(1209,170434436251698),(1210,12101573072442572177416),(1212,29319845686892426971840520),(1218,3579060196456140087321),(1227,981902380337037398),(1238,138555176222816),(1242,574474001812048480051263676529),(1248,11474446839727078039614),(1254,262463237744553761984097738756),(1256,125908846616709),(1258,12618144956902162350105),(1260,38387896273767753061204000),(1267,12618036868861838114889),(1268,4237311749177297981555786200275051154778791982),(1269,3547447),(1270,2892057),(1271,240188780772654411993527296020),(1272,1720444885033271358),(1273,1720444885033271327),(1274,4686035998005518450719),(1275,34156213174253781957345348),(1276,28412966809682178847457300),(1277,3468379739159299039239),(1278,3579060201952221798408),(1279,12618009843414641926169),(1280,1148536116574019782),(1281,3383639),(1282,2810185),(1284,3383607),(1285,2547993),(1286,2287634973514098982932),(1287,1720444885033295903),(1288,3416445),(1289,3121505),(1290,13171547294508356771932),(1291,37783433354953239219109920),(1292,37783433323428041827393568),(1293,1720444885033402462),(1294,1139542662422372509),(1295,14093884498193834369086),(1296,2150190453584585897409895756611588),(1297,12618036865012607426579),(1298,3468379716618840866835),(1299,1589840493758890006),(1300,68010121084113462272213138),(1301,1540282755446104086),(1302,1044961022799282309),(1303,16846127252),(1304,170428463489046),(1305,1396163717401845791),(1306,1148539965200285846),(1307,64987400661665223802011784),(1308,3383679),(1309,3137917),(1310,6936791021115222950025),(1311,115462211010693),(1312,115462211281029),(1313,3121521),(1314,37783433377478385121067088),(1315,11363757328498918924313),(1316,14020088513050473570349),(1317,139104932593760),(1318,53328998572063),(1319,16711123040),(1320,1031445274437066899),(1321,16711360552),(1322,17114800252),(1323,16711139452),(1324,66498484090639526938181777),(1325,3121461),(1326,64987179143083960426365063),(1327,1540284404982276118),(1328,16980574334),(1329,1032316),(1330,3800421132488621236246),(1331,2548021),(1332,8707894651363880632489),(1333,29319919527919614859411478),(1334,29319919527919614859722784),(1335,3514721),(1336,15827743316089871400992),(1337,1878030185027371028),(1338,1040449725517078678),(1339,327704),(1340,115465033918161135642271766),(1341,7933005284632488460420),(1342,74357276762474696936931475),(1343,123709152665801),(1344,999917328266346631),(1345,125908511432797),(1346,309521886228302928163606331430),(1347,112713432014996),(1348,1135039062526656639),(1349,4990005140187388196255666880643097),(1350,940937797626638517488289628182),(1351,314474553079809162983594713168),(1352,1616854396015837264),(1353,119860593524928),(1354,31133566403653505653219348),(1355,1855536379099480096),(1356,262470492037476332793191841836),(1357,1787965337627713540),(1358,896315842521899142),(1359,14765711508),(1360,13208440776058035019817),(1361,139102315061396),(1362,72544072572557129944342660),(1364,3416373),(1365,279805582297442758076450619465),(1366,17614238573113873849913672600012554271),(1367,112713432014995),(1368,3383655),(1369,1387177408666705956),(1370,63477857651019558785384092990754291743),(1371,1589853690113278014),(1372,864776898751209525),(1373,5172559208745083154613084496306308),(1374,84633071946762460648939545),(1375,628948804444721803116959613096),(1376,703187724824897537175839735820),(1377,74356870952121120754647174),(1378,136903560339542),(1379,227052506890262),(1380,169877902245910),(1381,37783433305389451108917273),(1382,14020097521897922011165),(1383,3121509),(1384,1391681012522254396),(1385,37783433282875301464145940),(1387,1661854653530554376),(1388,9076816019291618558130),(1389,8560226109437798293637),(1390,38388006895661207953637405),(1391,140204444483680),(1392,14430011540),(1393,37783101282018769385103380),(1394,135254830145686),(1395,10920801280799883427865),(1396,1044949476249747465),(1397,5111783786803857670274693842927748),(1398,2531625),(1399,14361501719),(1400,1044961022799585444),(1401,3449161),(1402,103366241058963),(1403,8560302679977648242821),(1405,2892105),(1406,29319919473868721944264712),(1407,115758115495227372037423126),(1408,3137847),(1409,4686035998005317124127),(1411,1396163716596441095),(1412,9187478466033005797508),(1413,76171182117838041390874820),(1415,15385147569556373078052),(1416,1711498158918287420),(1417,1589839394113216572),(1418,74357498236005667703390343),(1419,37783433305410893599178784),(1421,9298280541413728624773),(1422,169328817643556),(1423,11990861078954968186946),(1425,2576175537922622588514282166984740),(1426,9335097462319832735945),(1427,170428463489062),(1429,4686035998008136040479),(1430,2810167),(1431,10920927384338698674214),(1432,3579060206902842753046),(1433,519972560685230346670207241320874834755615),(1434,37782916796576829731733536),(1435,12987016787981905764384),(1436,1612349146651058246),(1437,37783433305411993916112928),(1438,279807093602304729303834894341),(1439,572004986129915935),(1440,14093884496543895789647),(1441,72543813890236556329541705),(1442,3468379744108309430294),(1443,14093884496544566927454),(1444,3468379737511440990233),(1445,2150128559605231334346751075393563),(1446,105559626096665),(1448,3514697),(1449,1844845561750659186696),(1450,1121523316177813670),(1451,66497856833787026402869393),(1452,1657386790648406055),(1453,12987016787982039588881),(1454,1787965337157812228),(1455,10330613552982870114321),(1456,9076816018191838306482),(1457,1950141653927010324),(1458,1711436586065436741),(1459,9372067513853228646472),(1460,1040455223410835663),(1461,12987079838376688607257),(1462,37783101291044111051563044),(1463,99136086609449551411879961),(1464,1720444883154198590),(1465,12101573072442572193860),(1466,1783483730447679532),(1467,309519165702428384634585186336),(1468,1711436585126035539),(1469,15385147569556373078084),(1470,1182071540036068061029989426087454395779424265),(1471,34155733486834876428845064),(1472,1589814653826416708),(1473,140204443664496),(1475,1108009218089869510),(1476,2695449),(1477,900773256620154905),(1478,29319845686869884097691656),(1479,1139537714687090857),(1480,11437445230549153341465),(1481,1261083214357930006),(1482,864776896871931929),(1483,13134644785966536564809),(1484,4990005140187978568627219251593241),(1485,250085952787394322802864758806),(1486,262474118076930293647676858374),(1487,16948995716527066676862577939511820292),(1488,1108003719121903763),(1489,135254360244374),(1491,140204444221536),(1492,250085952787434856848778534932),(1493,34155733495842075683880992),(1494,14093623317),(1496,869298643609600157),(1497,123314603042287727034376258),(1498,1932061834005872648),(1499,623997044287571273169042481348),(1500,9076843046387410083975),(1501,12101424440460393652249),(1502,21104030014092485154287791127778426921),(1503,4685981949314176983088),(1504,38388006967746293204910118),(1506,115461875736729),(1507,1612356293946564678),(1509,12101573059248096878609),(1510,1013430327111630998),(1512,76775275948592059533041689),(1513,1657456611449118793),(1514,9372026932528314458153),(1515,4686022494356817879087),(1517,13577375657532561612848),(1518,66497856797758229383905413),(1519,810733705035423879),(1520,309517048606306346713332465668),(1521,9187550532977523703905),(1522,14765236371),(1523,136354945851492),(1524,28412966854740718129430536),(1525,70126147164342885991891080),(1526,1080969473349263401),(1527,1720444885033402430),(1528,10330613570575056158737),(1529,13577312605488041173069),(1530,10330361346456203501573),(1531,10330568534579856220180),(1532,85768416796697),(1533,3023129),(1534,13208377720165357707305),(1535,1117003218305556617),(1536,421967749342159459622477478531062644752388),(1537,8560329705974398599375),(1538,16644038719),(1539,1031445275376517253),(1540,12885942335),(1541,1148554259388358860),(1542,60450460408816211336028227),(1543,139102315258013),(1544,12986944721041146249247),(1545,136347965464671),(1546,1612345298024710185),(1547,140202431144134),(1548,1720444884026662943),(1549,7674777890300112208007),(1550,14765670421),(1551,53199119357155448965939336),(1552,135254830145559),(1553,208915598762076),(1555,1026875697131692057),(1556,1711436584052031547),(1557,10920936402532599889945),(1558,9408965508355497582782),(1559,136345951674393),(1560,195720251220004),(1561,170427591024662),(1562,1950086129596571684),(1563,1603340847884836932),(1564,210023767433310),(1565,1071983720276877513),(1566,120960709066900),(1567,12101424440460527869977),(1568,10367642179909597126688),(1569,14020088513049668231213),(1570,15385147566807593812028),(1572,14021128846212858257453),(1573,1333088032240345093),(1575,127008023060630),(1576,77078097884011393944461510),(1577,1932061834005889044),(1578,1135006621899997308),(1579,1265537886321950728),(1580,14508622630536774728974344),(1581,12885106711),(1582,990910128676315293),(1583,1747451636101980164),(1584,114859316620751259287593005),(1585,1396143374825938969),(1586,1148554809681158351),(1587,9298167939327006572692),(1588,8043748802220925706402),(1589,1589788262325731336),(1590,963823652342865945),(1591,3579060207449779937300),(1592,9408956502805040406663),(1593,136352327991337),(1594,1117025213370474697),(1595,68009825913684786888851607),(1596,24181209923189713613799432),(1597,136355616661630),(1598,4686035998005518393369),(1599,4686035998004511760409),(1600,139104865722574),(1601,51177813401379026006069153740953370628),(1602,1026936177184374916),(1603,1117003217700716560),(1604,34155733495824480477560849),(1605,279803768797938268057018507284),(1606,9076798001593969737874),(1607,38388006895682650913603616),(1608,38388006895682649101434911),(1609,8412697195593711812805),(1611,2576128492271751832375075084115988),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,17614360255194815450199064448174727207),(1616,11474018942780788867080),(1617,14508622639543973983731720),(1618,13577366650332836921392),(1619,37783433354953239218593817),(1620,12986944728737324933137),(1621,106389051217826614702506001),(1622,38388006967749042118557776),(1623,4990042279903893536822650238845076),(1624,14056855885013754445856),(1625,1540298698834763798),(1626,13577312604388260708369),(1627,1121518367771648162),(1628,74357424376962982666748038),(1629,9187514494832574906515),(1630,13208377720165357969481),(1631,14093884491596093440062),(1632,314470019017617731374681423894),(1633,309514329740872988338164072470),(1634,1085494519158710445),(1635,1148554808607236246),(1637,1121526065091354820),(1638,1052324297548271392827778867208),(1639,12618036868861838041110),(1640,1121527164602982497),(1642,465523892125557326400555437718122614956036),(1643,463918595072901145),(1644,9187518998432739565764),(1645,38387896287284599861264464),(1646,14765670469),(1647,14765711556),(1648,756674562896945192),(1649,125908847050953),(1650,4685981949314176983048),(1651,708130115659372115451963482134),(1653,121509860581509),(1655,4612122917624860639254),(1656,37783101264009320020279328),(1657,1013431976714698945),(1658,8302025743298712903873),(1660,9224480049372071608498),(1661,14765670533),(1662,10330568523584135995417),(1663,169328817643540),(1664,12986944720490987782175),(1665,12987016787982039638033),(1666,3579082729299630088221),(1667,120959769223301),(1668,9076883578784056991945),(1669,9408884439714182586569),(1670,8302025743298712903840),(1671,38388006895683748143300637),(1672,616566985794377865346520776836),(1673,125908175888532),(1674,8560329699926145007752),(1675,1139548160517439645),(1676,309519165702297758803371040788),(1677,1108003719927685270),(1679,11363757328497979400217),(1680,1396149972902338585),(1681,139102650605716),(1682,14094540948),(1683,8276163990502839726534314276036674),(1684,1148544913002610895),(1685,9150490364358582894632),(1686,9187518998432538239112),(1688,1396185707030241305),(1689,125909182554260),(1690,135254830145734),(1691,1108007568553951367),(1692,122608030015634),(1693,1080994217999245484),(1694,136904097587335),(1695,28412044382406501225152534),(1697,1108003719927357575),(1698,932334193576419462),(1701,1540282755445891091),(1702,9187519006128850935945),(1704,229255355867172),(1705,139102650605721),(1706,869278850789572744),(1707,8892375592454497796232),(1708,594281345004146879235148103814),(1709,8560329692229227577479),(1710,125908846977172),(1711,562164084371668669231604741025379803037721),(1713,125907571474579),(1714,8560221605838170685575),(1715,720660063086346249),(1716,549493036447744019),(1717,7674750867053080682629),(1718,1135039063399170237),(1720,120960708747417),(1721,1387177408263856153),(1722,1121522215256924358),(1723,1085493418707771593),(1725,14020088508101261893661),(1726,64987400661665223802036359),(1727,12986944727638752878617),(1728,9187514498681872695496),(1729,125908847091913),(1730,1108007568822427798),(1731,1139543212245459092),(1732,70126147096801536703266948),(1733,125907571515539),(1734,139103322128580),(1735,69822882403525879189782660),(1736,11363433064927097757716),(1737,936859236700397701),(1738,14093884498192760496175),(1740,136354543149262),(1741,9408924972109151125670),(1742,314468809833471633322033012780),(1743,767560909431238121950898536470),(1744,38388006954232195318513696),(1746,1013429776953188487),(1747,1860038328989499417),(1748,12483715221),(1749,105563586043937),(1750,60450977016729465528950809),(1752,15385147558008279416877),(1753,12027736547755672788998),(1754,188022797295635),(1755,31133418915280303409061913),(1756,10330613552982870097937),(1757,12618036865013211799574),(1758,125908511432852),(1759,574473397017020715468198314121),(1761,13134590742770001485897),(1762,14094316844858177626215),(1763,14093884498193632993367),(1765,29319919442341872734969864),(1766,4990064567963310287404148496597126),(1768,99143871148959455724503044),(1769,1031445275041407124),(1771,8744801638765309755528),(1772,1108009218089869462),(1773,2941237),(1774,1144037465621504206),(1775,170430141087763),(1776,139652338819167),(1778,1116978477884252253),(1779,122060220211335),(1780,9187550532427432140998),(1781,1040455223679312073),(1782,1720444884026613847),(1783,2576128491667288936085707345477676),(1784,124809335308436),(1785,1585320401457225760),(1786,1116979029519540358),(1787,1044945627757215877),(1788,252559716987521837668862312452),(1790,13208332681418627137543),(1791,8412679160296561352741),(1792,8892402627796626940069),(1793,38387564200851427920691238),(1794,178283314408939000453610389508),(1795,15369576611),(1796,13577312605487772540976),(1797,3209972179399069605907),(1798,262474421489161483201370275844),(1800,10200973336),(1801,572024229797994543),(1802,11363649242107862130708),(1803,1387164214124421140),(1804,1135026966690889852),(1805,262472305979671133941301526556),(1806,119687567288493311217205314),(1807,1067476821644779680),(1808,120959769190533),(1809,1396163717401845785),(1810,2535563670948496279326199803977774),(1811,1148550411634647206),(1812,10920927384338698674184),(1813,9076870068535266394247),(1814,262463237744544753136515039236),(1815,1396172513494868009),(1816,309519165997544756919495245870),(1817,10957937993567776972841),(1818,3210012721141497700377),(1819,4611924726801770946582),(1820,12101528030949210136644),(1821,3726512548007251353608),(1822,1860038328989302809),(1823,13577366650333441073200),(1825,71335183677961894102401192),(1826,1062975421308903557),(1827,1139537711398584407),(1828,139103322169477),(1830,311994441502579288907440308268),(1831,279808000370424893023302664236),(1832,103374595022298938863853593),(1833,1711436585126060123),(1834,75264044986225605880332420),(1835,3468379719917845553172),(1836,119988322751631005075972102),(1837,1711436585125765173),(1839,14093884498193834369118),(1840,1612356293946564646),(1841,8892398124196529995912),(1842,13577312588992816218159),(1843,905332389907071057),(1844,12987016787982040137801),(1845,1585388571379499040),(1847,10920688686960707051525),(1848,10920981420936351916049),(1849,14462814841979846115358),(1850,1711436585125773371),(1852,14020097521898996146268),(1853,1720444882952626235),(1854,14610330271413866733609),(1855,9335137994714801275044),(1857,1711436585126035507),(1858,1612349146650951721),(1859,7464832944337904382840132212473897),(1860,1035947774888738918),(1861,8523391170284894077097),(1863,1013431975908999325),(1864,14765432979),(1865,1540278906820042759),(1866,13134644792563807584292),(1868,70126147164360480325681288),(1869,13577312601638340788271),(1870,616563963369094323334083297414),(1871,628947897750361596845895303334),(1872,76171182104311845520310405),(1873,34156213124710336557350944),(1874,136345952182359),(1875,1724939137335214118),(1876,12655038453846748413990),(1877,74357830281905344559308966),(1878,10330613578271906013204),(1880,144295842390971137499199812168315419279364),(1881,228702579736598),(1882,13577312605488510509093),(1883,34155954870289456265691158),(1884,136904633729126),(1885,3579082729299630088217),(1886,1612350795918622767),(1887,12654826762671814287367),(1888,1085493418036633764),(1890,70126184003803232857030790),(1891,124830151204862002941583385),(1892,38386973855493774584840214),(1893,10330568516987066195975),(1894,1135030266232430748),(1895,421971072473048145111569798481913846112278),(1896,12987016787981905371153),(1897,51177428023221085351112044226535464966),(1898,16643710999),(1900,8560226109437932544167),(1901,486445391383273513),(1902,963883583378350223),(1903,1085494517682479270),(1905,1391626030229389320),(1906,37783433305411991298613273),(1907,8560320698774204096645),(1908,15385579921719079870565),(1909,136345280520215),(1910,18135842811238431282331656),(1914,945862059296734858826667008094),(1915,38387564200847577482436649),(1916,1396185707030372393),(1917,11363757328498919055401),(1918,3431418694817707868166),(1919,38388006967745193223880735),(1920,1724926490199891999),(1923,136904097587398),(1924,11363433067675876753413),(1925,108203546837467421943078953),(1926,124809201172684),(1927,4686022496006085001254),(1929,1080925489729904665),(1931,29319919473846178935914516),(1932,4686022496006085001257),(1933,756658066396815385),(1936,1044961022799741061),(1937,16980574304),(1938,2292174757820739162940198124306436),(1939,8117414157133615865989),(1940,127008962584740),(1941,67405252188283597323616392),(1942,13577312605488510771273),(1943,589329584920738304981307015302),(1945,16711950460),(1946,262463237855265752723526688774),(1947,3800484171886341857302),(1948,106389051208812818512216095),(1950,1022576859608056048776135254020),(1951,1387141674538803220),(1953,1116979029250982020),(1954,1400689311288639550),(1955,10331293621817249603609),(1958,125908712800453),(1961,136904231428192),(1962,479138344104290253687573984152316280881156),(1963,1387164214594281513),(1964,139654687866904),(1965,11363649242107862032389),(1966,120959433679001),(1967,16980336836),(1968,15237474527328594108447),(1969,11474338740137854574621),(1970,2213847997219260776468),(1971,1603389776487833701),(1972,10330613578272711319569),(1973,1117002668414541833),(1974,114859390407724804742627350),(1975,1265563178176503830),(1977,33853833920188962692194320),(1978,71946615422696261560994911438455848964),(1979,3210003713942310035476),(1980,463918595072925721),(1981,463918595274252313),(1982,123708548292741),(1984,6641530511650326749316),(1985,105565197238297),(1987,12618036865012607639574),(1988,8486204919017993150497),(1989,12987016787980898795549),(1990,12986944719391476154397),(1991,1008876141962584151),(1992,8523538463),(1993,123153825923159),(1994,1062975420302393508),(1995,900773258164101192),(1996,8276094662233603991441753449431069),(1997,14093884491596093415511),(1998,1031438677367398553),(2000,15089733919008555704326),(2001,8449545644995675234440),(2002,1031448572972048548),(2003,9334863232799689334808),(2005,8485894127208901099545),(2006,67704531880377345194516553),(2007,70126147137333933349601433),(2008,1044949476249731207),(2009,3468379728164182761491),(2010,1085487370991116421),(2011,12618036868861837647879),(2012,8560226109437798326437),(2013,10330316308810393894920),(2015,136902620684360),(2016,72544035579977143990100055),(2017,136904231297120),(2018,4685981958111478079561),(2019,125909182669001),(2020,594257162724064806676216750104),(2021,16980574433),(2022,1121526065091354825),(2023,2072702),(2024,1878069771338743868),(2025,65969227100266819955268136196873854997),(2027,9076811512392852299977),(2028,89464237222577361268318233),(2029,1878060425154437188),(2030,7748727257969004527485739950465046),(2031,1062975419631083684),(2032,4612122915423555657753),(2033,1261025489527685125),(2034,56630687506439),(2035,1121527164602982598),(2036,1148550411634647175),(2037,8449622215535994978509),(2039,4990047236500344315688311944708230),(2040,623991300413729154540505931863),(2041,37783470270965980770877486),(2042,61146779985817524438604509915531132972),(2044,1108013067185733795),(2045,1472735356159115308),(2047,279805582297442755326731616278),(2048,138546988941399),(2050,38388006895661207014055961),(2051,623994323872435733182329290920),(2052,32154296157679423409373186054131757113508085415940),(2053,8523364121745671389212),(2054,1335320),(2055,77078245480485829578571931),(2056,76171182117838041391014084),(2057,56830176156968597781785874137180528665),(2059,1031445274436993171),(2060,12617996332615759814681),(2061,13577366650331427348521),(2062,8043748803320638677191),(2063,8560194581489681236103),(2064,6003756666483628574841076931772422),(2065,138552827437180),(2066,983009018693486857191271112708),(2067,29319661219451688064376857),(2068,1040449725516685447),(2070,846789374361613980964590247961),(2071,131949919076439),(2072,16711688244),(2073,131951932645510),(2074,115462211084421),(2075,109959686316104),(2076,4686035996356250951705),(2077,131954348261448),(2078,126035128867287808038314025),(2079,594271973283083419918869364882),(2080,140202431144086),(2081,8560226112736668975239),(2082,631425590627289396237514752148),(2083,15100780691),(2084,123709488210121),(2085,7637681711578803675270),(2086,1121527712680779950),(2087,5111783786803857670274693641601156),(2088,609136625549358437523694878855),(2089,5111761501465225093726588064071848),(2091,76473745609623176404467808),(2092,990902429477290097),(2094,37782916796576830470152224),(2095,3925312291963820732886496538083328540830539796),(2097,8412152194057900466201),(2098,693322591705704804748196257814),(2099,15680187355355293204488),(2102,72846340961473637138112647),(2104,115462546628741),(2107,14508622639543973983731729),(2109,139654687866920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282470a814505d9 0x1ccc3af875d1552 0x38520a2c07f0572 0x16cc1c842e19dc6) (w 0xeec302894d0b3e 0x144c1b786c11a86 0x123c65b8cdf19f6 0xd436f81c10cea)) (q (w 0x34c41a889eb10a6 0x1b3401a8943117e 0x50c01382cb03b2 0x1fc42a1856b0036) (w 0x6a17bc6e30a1e 0x142c02742f997f2 0x289c49a430d8a02 0xc96090852506a2))) (q (q (w 0x339c02389311c09 0xb447ad814b034e 0x2aa439b874902c2 0x22fc3c3878d1a7e) (w 0x144c1168a31144e 0x313c3c98305022e 0xb2c0a1895f1282 0x253c36680350572)) (q (w 0x9c00d80f30dbe 0x3e641bb8b80866f 0xc341c9851319be 0x346c5d188f90e12) (w 0x283408b811b024a 0x19d419b846305ba 0x253c24782b912be 0x6c079894b0dbe)))) (q (q (q (w 0x250c44e8c09004e 0xbe437186cd006a 0x6c0a182cb03b2 0x232217bc2f7004e) (w 0x27ac69842f99a62 0xbdc527433790a6 0x38c7a642f78d3a 0x16b466f882106f7)) (q (w 0x300c182830d12c2 0x268424785670b52 0x6c0a186e120ae 0x1b7c0e080270596) (w 0x2a2c48843918dc6 0xed64db897f08c6 0x265a1dcc6e3128d 0x353411f8f5f1a2a))) (q (q (w 0x7647948385164a 0x6c0a180270596 0x8fe5c785a90ace 0xef412d80110529) (w 0xa562b388e70c5a 0x98c11282b50fe5 0x19d414a86251d3e 0x50c01382cb03b2)) (q (w 0x159c36f81c10036 0x8fc2d68b8f0b52 0x1f9c1bd8cde847f 0x123c6018961061a) (w 0x334418285ad047e 0x1b341dc85670b52 0x6c0a183910dc6 0x1b7c0e080270596))))) (q (q (q (q (w 0xe14258423f85ee 0x1b5c1828567047e 0x6c0a180270596 0xe0c6eb8cca852b) (w 0x1b5c1828d4d052a 0x9c165801b0286 0x2b6c10342958b66 0x390c1c18069082a)) (q (w 0xbfc55f825120a6 0x9c16582950dee 0x1a62b385b3047e 0x35342d98e631995) (w 0x9c16586ed060a 0x3f9a14ac01b0286 0x29f215ac3d50c92 0x5c11182c7858e))) (q (q (w 0xa5415a88730f92 0x342418283890bee 0x159c03486ed117a 0x9c16581430cea) (w 0x1c3a034c5b30036 0x88e4a28943172a 0x6c0e484a509d6 0xa5636980350dda)) (q (w 0x2e54094851d13f1 0x4044a282b59286 0xe4c1d7829501d2 0x1bb424c85b30036) (w 0xfa214ac6d3006a 0x37a42d082430c92 0x50c3768305052a 0x19d401382cb0036)))) (q (q (q (w 0x3e44a142958b66 0x305c17bc94501f3 0x239c30186b70dae 0x442d986750036) (w 0x1adc17b437b852a 0x50c18283898dee 0x8fc00d80270596 0x229c07481c88723)) (q (w 0x268444b832b1a32 0x9c15c89ad121e 0x4040e443b9847e 0x34c44ea88c6877b) (w 0x214c42689eb0fa2 0x36a43388de11dea 0xd4013801b0cea 0x267481c88c6879b))) (q (q (w 0x13ac42b8de10e1e 0x33c1de83cd094a 0xee45f1831d053e 0xd841b1903b006a) (w 0xf5c1c882ff0dae 0xdec1c983af07aa 0x6c0138377052a 0x16cc03483c3047e)) (q (w 0x6424c8675058e 0x129c6d4811e852b 0xa5424c86750946 0x47e33a8019058e) (w 0xcac45384912069 0x26b448789a1112e 0xa56034823f004e 0xb242488ad919f5)))))) (q (q (q (q (q (w 0xa545f1904d04b6 0x13c47383b306e2 0xbfc36b903b0382 0xf0c01382cb0dda) (w 0x96e08f85b30cea 0x8fc00d86490711 0xa545f18944852b 0x1f24049838707d6)) (q (w 0xc1408f83af0766 0x16cc01382cb04b6 0x363a14ac01b0286 0x168411282431bee) (w 0x96c18282951ff2 0xb2c00d8143023e 0x47e2d98675004e 0xbfc22088730c05))) (q (q (w 0x342c1d586f71bd2 0x8fc33a811f1a12 0x214c3ca411f8b66 0x36c1b789eb1a86) (w 0x337c67d8d3106a2 0x136401a88d5153e 0x8fc013801b182e 0x96e33a84c10a26)) (q (w 0x90c3c590671239 0xfa4698821100da 0x10fc01a88d50b3e 0x96c70c8d290896) (w 0x8fc00d80271376 0xebc2608a750b66 0x3ba4129425b8cea 0xbb418284a50f0e)))) (q (q (q (w 0x8441218ba11196 0xfa409d86832072 0x10fc14e80350b3e 0x50c1fd8d290896) (w 0x6c01382b90596 0x29d408b85b30786 0x19d41d784c10a26 0x94c68c88ba852b)) (q (w 0xddc46588bf05fe 0x2a7c66f903901d2 0x3c3460b84d9006a 0x1304289825b052a) (w 0x9c15c8675075e 0x19ac0f283c30036 0xa5617b801a84b7 0x1adc163c6d7060a))) (q (q (w 0x6c0a1806904b6 0xbde08f80270596 0xecc182906d0ded 0x216464488ba863b) (w 0x21c5778de12072 0x167c316829f00d6 0x7bc271406b8766 0x231c46588bb053f)) (q (w 0x1ac1088c7f06f7 0x1bb417f82530772 0x8fc17b8035063a 0x1a412d85b30786) (w 0x6c0a1842106ee 0x47c01382cb1e1a 0x96c00d8143027a 0xd2035c11f00d2))))) (q (q (q (q (w 0xb2c00d8143058e 0x140c111413d804e 0x250a111c01b09d6 0x9c00d89450eb6) (w 0x128c67d836f077a 0x22a2111c13d0446 0x2b2c44c88a5053e 0x1a0c00d80270572)) (q (w 0xb1e2cc88a6853f 0x9c14f89a1121e 0x88c12982ff027a 0x19ac12d8f0d00d6) (w 0x16cc034811f03ca 0x140c82c413d8786 0x1ac1118253027a 0x7942d983c31e1a))) (q (q (w 0x1a408f825b0cd6 0x1bdc35b829480d7 0x14bc81c413d860a 0xdea0f2c98f1192) (w 0x6c0f28de12072 0x1a408f825b004e 0x88e17f86d7006a 0xeac76f846f1db1)) (q (w 0x50c1298305129e 0xf0c01382cb0036 0x4f2035c06b0b66 0x50c318806904b6) (w 0x47c11f806b0036 0x1ac11180270596 0x1fe445b8e1480d7 0x247476381ef0ef2)))) (q (q (q (w 0x6c15c82ff14ae 0x9c11f89ad0b66 0x1ac4ce89bb12a6 0x47c335856104b6) (w 0xd2035c069047e 0x104c66c411f8d92 0x408c09ec38119be 0x88e035823f14ae)) (q (w 0x96e46e82431a59 0x37c15a86c70069 0x124c69280e90202 0x24c2d087c90726) (w 0x2c545f1801b0486 0x1ac17f825b0702 0x3e206fc6750b66 0xfac23b86f70d6e))) (q (q (w 0x6c12d838101be 0xbfc03585b3047e 0xe4c15a829481bf 0x128c0748e8b0a1a) (w 0x6c1c0813d1a4a 0x37c33582ff00d6 0x6a06fc2ff128a 0x37c01382cb1f06)) (q (w 0x41643358b1481f3 0x90e1c0850d0946 0x16cc0138675058e 0x1a44d0822300d6) (w 0x3e412980df121e 0xa7c01a40f98786 0x16cc33a86d70486 0x94c06f806b00d2))))))) (q (q (q (q (q (q (w 0x4f411180f90786 0x50c06f830500d6 0x1a600d80270596 0x3f1c2cf820f0c59) (w 0xecc112808b07f6 0x14247be9059136a 0x251c2ef8fcc80d7 0x1c5442280b10d46)) (q (w 0x1ac44e8a470656 0xc1437582b9129e 0x6c0a180270596 0x16cc36a80350d06) (w 0x13a035c0691e66 0x1bbc03540df88ea 0x1cc170406980d2 0x1014321406b81ea))) (q (q (w 0x320c17640f9906a 0x4f615c89eb0e2a 0x2b2a107c2531281 0x7c003873d062a) (w 0x604090811b024a 0x1d0c0aa814f1582 0xcac27b87810e6e 0x3cc15c895f148e)) (q (w 0x88e00d81bb004e 0x13fc2828f4d1925 0x34d45728cb718ee 0x1bac0e080690cea) (w 0x232a121c48f16d2 0x128c468838b0d1e 0x13c01a85051a62 0x2da412185330a6e)))) (q (q (q (w 0x1bac013801b091e 0xa56377894284b7 0x282438a884504b6 0x6c15c8a470ef2) (w 0x337a12dc0270656 0xbe401a429f86ee 0x291c3bc8a0915be 0x9c15c823f135a)) (q (w 0x8fc4d6825b0036 0x8fc111899c84b7 0x2a2c48e42b584b6 0x19d4231895305fe) (w 0x262c247801b0376 0xb1e11f822300d2 0x277417bc6ed12a5 0x96c15a8223058e))) (q (q (w 0x38c47b425b847e 0x226c4b087cb0c8a 0x23fc2b385ad19a2 0xb2c3768305047e) (w 0x6c0a185af004e 0x321408080ca856b 0x41c2065c48f00d2 0x19d400580091586)) (q (w 0xb1e247801b0286 0x28240658d31023d 0x53c5d4872f123a 0x123446a8117036a) (w 0x395407481010f96 0x9c15c89bb190a 0x8fc034898b11fe 0x47e163848f0036))))) (q (q (q (q (w 0x1bdc31682ff15d5 0x334415a8c0314aa 0xb1c08f85670b52 0x8fc01382cb091e) (w 0x47e11f88b30a86 0x2ea448386c90195 0x22fc81c81b5006a 0x321472a80e90a26)) (q (w 0x238401382b9128e 0x1a44a082c7091e 0x143454940cb8036 0x25843e480e317ca) (w 0x159c2d48c03060a 0x238424782c70196 0xb2c00d8143113a 0x62065c11f004e))) (q (q (w 0x38e0718be50a1a 0x1232065c25b0195 0x40417087e7022e 0xb1c03f8c8501d2) (w 0x22bc81d89b71232 0x1a400d80270572 0xad617f86ed091e 0x3c5a17cc07f05c1)) (q (w 0x118c17c88bb036a 0x242c4188eb2862b 0xae42468117062a 0x20c43d88b6e863b) (w 0x2e8445188990726 0x3a418e87e70202 0x19d472a8c850a26 0x123c01380690036)))) (q (q (q (w 0xc7608f85e10382 0x153431d84311c99 0x1fac40d8fd916de 0x25b4191875f0f62) (w 0x118c0f7889700ee 0x228c45688990bb6 0xc7467d82c709d6 0x6c01385850bc2)) (q (w 0xc7608f848f00d2 0xad418e8c270769 0x123c034801b0cea 0x413218ec2ff0dda) (w 0x334458d805b15d6 0xb2c33a85670b52 0xbfc376823f004e 0x232c18a88c480b7))) (q (q (w 0xdee0748ba3022e 0x2dbc2f088310f61 0x40480588a91132 0xe4c1dd8371097a) (w 0xa7c68c438981d2 0xc5400a890b0a1a 0xd41da8d290a72 0x3e043f39039036a)) (q (w 0x2e8c5d0837b022e 0x321428980e90712 0xb2c0a186751caa 0x1a400d80270572) (w 0x1bb40e082ff091e 0xa7e08f805b056a 0x1d7c0da8fd90f31 0x176c81e80771516)))))) (q (q (q (q (q (w 0x226423185e1112e 0x13ac45188ad1152 0xc7414f8cfb058e 0x123c17f805b056a) (w 0x1a400d80270cea 0x3b45f0405b823e 0x4840da82f91736 0x2aa47ab411f8572)) (q (w 0x3b4208fc731023e 0xd0a14fcdb913da 0x4840da806b023e 0x16c065411f8572) (w 0x38c410405b84b6 0xb1c17f90511806 0x1bbc47688a7091e 0x32e33a85670b52))) (q (q (w 0x28244648d3102b1 0x243c0748e150ef2 0x123c16382ff190a 0x9c15c88a71342) (w 0x1bbc06580690036 0xd481c88be8197 0x9c12185130a6e 0x32c11f89ad0036)) (q (w 0x1f9a065c0cb128a 0x16c06540e397ca 0x32e14a805b84b6 0x1fc1a18ccd0e69) (w 0x248417f8999121a 0x2bbc4638c7d006a 0x263c11f899d004e 0x1a44bd801b0196)))) (q (q (q (w 0x6a0acc05b1286 0x16c065898f18da 0x31f4463415982b2 0x9c36980350487) (w 0x32c4c7823f133a 0x9a12dc05b0036 0x8fc4ce80350486 0x16c00d80cb131e)) (q (w 0xa5652d8cfe8487 0x15456342b58d46 0x1c40a987130e5e 0x2b1448642c7824a) (w 0x26440138b9b062b 0x1a44bd801b02b2 0xa1c3b8431d80b6 0x318472d863b0c86))) (q (q (w 0x1e2c5548a11067e 0x1e621bdc5e10f0e 0x1c545088cff18c2 0x2bf43fa87eb028e) (w 0x186421b84330aa6 0x20440908463051e 0x178459e895f1536 0xbfc7ec890c851f)) (q (w 0x318472d89430ee2 0x206c3b387151422 0x2c9c147863b104a 0xc7408d870706f6) (w 0x2cf44ca895f0b0a 0x267412186b70bc2 0x5644c882c7047e 0x263c12d899908c6))))) (q (q (q (q (w 0x1a402d897b0196 0xa3e00d80270572 0x16c14782130629 0x2dd48128b9c862b) (w 0x28446308e5b062a 0x209440d87390e2a 0x2cf44ca895f0b0a 0xb1c11f899d0bc2)) (q (w 0x266423181591322 0x25ec065898f04b6 0x9c15c806900b6 0x39f218ac28f0036) (w 0x257c5d480771fa6 0x3b4133431d8572 0x257c18e8b9d1bf2 0x33fa133c2b9058e))) (q (q (w 0x99c1918f57173e 0xae416385e112be 0x312418e8b9c84cf 0x1c543ff88451cb6) (w 0xb1c2f082670efe 0x10dc72642678572 0x29bc72d8c490aa6 0x1e1c3c687fb1422)) (q (w 0x18ec3218b5904ce 0x26542c2828f062a 0x26742f08b3d08c6 0x26640ac8991047e) (w 0x32c4c7802704b6 0x1a402d897b0036 0x263c63682430d6e 0x16e02d801b0196)))) (q (q (q (w 0xea065c44f02a5 0x33bc15c82dd0832 0x2a3c3d9403b8252 0x16c00d85d1122a) (w 0x2cdc5bd87ea82b3 0xea121c4f306f2 0x16c013858502b2 0x6c12184630bc2)) (q (w 0x38b425785d28077 0x1d6438983230e5e 0x1dc5cd834312b2 0x118c01d807f112e) (w 0xb742f0812912be 0x6c01382b900b6 0x38b46a887308077 0x1d640a983290646))) (q (q (w 0x1fc0f788971736 0xae416e812912be 0x245417f894a80ef 0xdec1e48c448487) (w 0x1c1c3ab82210f0e 0x54c0a780710f8a 0xae416e85e112be 0x19443428d5e84b7)) (q (w 0x311463080b106f2 0x1cc43978aa91422 0x96a133c5e112be 0x4a4133814f01da) (w 0xa245ce425b80ee 0x53c3978a0905da 0xae400280ed141a 0x370c22b89e8800b)))))))) (q (q (q (q (q (q (q (w 0xe7474982c706ca 0xda41448e531bf2 0x28245018e2305da 0x1cc439787fb1422) (w 0xb742f0812912be 0x200a133c0770572 0x8843c3837b0ff6 0xb343e287070eae)) (q (w 0x99c0a9814f00e2 0x96c1948323000a 0xb7401d80770486 0x4a415c895f0b0a) (w 0x1784013801b00b6 0x1a417f89408077 0x16c81b87b280ef 0x96e00d806912fa))) (q (q (w 0x1e9a133c03b00ed 0x20d44b6873709e6 0xbb440087870f1a 0x1ac3ac8e2d027a) (w 0x7bc09482b912be 0x4f4377897c827b 0x225c4a083290646 0xec4c182671216)) (q (w 0x1a400d80270bc2 0x1bbc182403b80b6 0xb2c00d8143027b 0x111c1fb4267804e) (w 0xb241288b551d3e 0x8fc004904f04aa 0x373400880270596 0x16c25680690b52)))) (q (q (q (w 0x307a147c6750ace 0x1cdc5af88610396 0x84403082ed0f1a 0x413c2b68941051e) (w 0x228c6e680091772 0x99c4be822319a2 0xae41658675045a 0x4a4256823f004e)) (q (w 0x159c318801b00b6 0xec034897f0b52 0x18403b890a80c3 0x147454b406180d2) (w 0x6c2da87b31d8e 0x13cc5be407780b6 0x29bc0a9814f166e 0x844176878d0e6e))) (q (q (w 0x244448a8cd1051e 0x257c2318cef00ee 0x18c409480270572 0x6c02d80610076) (w 0x88e133890e80ef 0x33fc13883290e51 0x1cc43978aa91472 0x2fac3ab87c5029e)) (q (w 0x16740228bb90442 0xbb410882891d3a 0x257c33a85851c46 0x12b403480270572) (w 0x16d400d805b0252 0x22e44a242c78ace 0x29245ba828105fe 0x2fac1c9827106ca))))) (q (q (q (q (w 0x16d42b38b550b3a 0x1f543c38a110cea 0x2d7403689eb10a6 0x54c038814f01da) (w 0x1e3439b8fe312be 0x70403b8223058e 0x18409480270c62 0x2272138c01b00b6)) (q (w 0xb2617f84a50a12 0x16b416484930fcd 0x3a413882251ea6 0x2aa439b8a47029e) (w 0xae416387870f1a 0x16c31881c10252 0x9c03b82230036 0x89417f8946844b))) (q (q (w 0xec03b82230486 0x1c140cf84d280ef 0x7b40ed89250912 0x1dc47e9873f11be) (w 0x388c501895f16ea 0x4a450482ed0426 0x99c4d2419f8572 0x13ea138cbd3044b)) (q (w 0x1f740ee88f30efa 0x3b45ae87070e12 0x3d940f686a50bce 0xc8c55986871cb6) (w 0x3bec5838271033e 0x282419f87f5148e 0x1cd439c8aa91422 0x1fc0a987310e5e)))) (q (q (q (w 0xec0308077045a 0x4a415c895f0b0a 0x9c318801b00b6 0x25d41ca8e1a8077) (w 0x95c1bf8dd1090e 0x1c1c37d81dd0f42 0x7b435285e701da 0x2acc3438e5b19fe)) (q (w 0x3bec583819f0646 0x2aa45088a090f6a 0x257c398872f0e6a 0xdfa030c07f0572) (w 0xcfc5e58643081a 0x1de15384670f6a 0x396c35285e709f5 0xc8c0e180771082))) (q (q (w 0x179c52240778d0e 0x23430c87bf09e6 0x95c243807708c6 0x203c3ee81dd0f42) (w 0x2d7438386fb0e9a 0x2c1c1a483470f8a 0xae44af8a091c46 0x3d4076812900fe)) (q (w 0x1a1c126806117ee 0x25d43b48c5e80ef 0x196a0e1c08d09da 0x133c38384b503ba) (w 0x374427d839d090e 0x77635287a10fb6 0x85c61f86390475 0x70c0ee86fb073a)))))) (q (q (q (q (q (w 0x1ebc72d86a50bce 0x1a1c03b88390eba 0x1fc15c895f0646 0x2fdc07a80ed0252) (w 0xe746e8407780c2 0x8ec73e879f16ba 0x67c716875d0f5e 0x2b9a0e1c07f12be)) (q (w 0xa940f48efb15da 0x3cc7718a4683bb 0x3d407681c284af 0x774030807717ee) (w 0xae4094807f04ae 0x4b42a38a4480c3 0xec02d801b08c6 0x26cc2b385a9044a))) (q (q (w 0x1842e785d50ba2 0x16c00d8585045a 0x20a2030c03b004e 0x29242768a990fa2) (w 0x15342048349109a 0xd3c6e388390fd2 0x1a0c763851d10ee 0x22ea03bc46312be)) (q (w 0x334430280770f66 0x9c03082430b52 0x6c01d81b500b6 0x6c01d81b51196) (w 0x4b621c825880ef 0x88a0e1c05b128a 0x18403b81c305fe 0x5641ac87b280c3)))) (q (q (q (w 0x16c013801b08c6 0xbfc09640778bc2 0xea03bc0771ea6 0x243a096c01b1e36) (w 0xb2c0a1812d027a 0xad2096c0270036 0x1dc096413d8656 0x241a03bc06100b6)) (q (w 0x4b603b85b50dde 0x243a09ec0f30279 0x1dc2da812d1e36 0x308a03bc01b0076) (w 0x206c4208bd309f6 0xfbc61887fb0ffe 0x2d7471687dd07da 0x95c191821701da))) (q (q (w 0x5140ee806b05f2 0x1dc03f81ef112e 0x4a415c895f00c2 0x9c318801b00b6) (w 0x2e2c4be40618076 0x1a400d822d04ce 0x250201dc0610076 0x18403480778dde)) (q (w 0x18401d890b04b6 0x44211403b80d2 0x319413e8fef209e 0xbb4666878a80c3) (w 0x8b403f828f0422 0x18c409480270572 0x16c034898b0036 0x8fc01d89ad19a2))))) (q (q (q (q (w 0x51680087b2825b 0x6c02d812d123a 0x4b611f803b135a 0xec4d681450035) (w 0x15da0a2c05b047e 0x178c1bc87b10ff6 0x297c5ae87bf07a6 0x257c5048a03160e)) (q (w 0x41920acc08d08c6 0x7bc07681590e5e 0x247403f82f900d6 0x274c09689bb028a) (w 0xae401d89ad1316 0x4a4034823f004e 0x2e0c01dc01b00b6 0x41945058d3080d7))) (q (q (w 0x254c17f891d11aa 0x9c4d6806b006a 0x16c0948069047e 0x2cb4492406b8036) (w 0x4a44af8b751fa6 0x16d448c412d81ea 0x8820a2c03b0b5e 0x1d40388925165a)) (q (w 0x109c79741598252 0x371c35d82110c0a 0x1141ce88511692 0x2dd44928b5d0faa) (w 0x12b44af85850ee6 0x21dc1a783490252 0x147434188390812 0x3d40768ec70fd2)))) (q (q (q (w 0xca413686a28387 0x70c0ac815083bb 0x1cbc28e81290b0a 0x774394875716ea) (w 0x1a0c76388390ef2 0x21dc1a4834f0572 0x291c77d819e82b3 0x4b464b419f8572)) (q (w 0x20e43bc815903ba 0x3b1c4678349069e 0xae428e8c7d10ee 0x6c01381e50d06) (w 0xec02d84ad00d2 0x83c375806b006a 0x16c817803b00d2 0x13d2096c0350076))) (q (q (w 0x3a43fd87d50a12 0x26a43c3878d115e 0x14bc71a81ef05c2 0x1fc63e8d3106a2) (w 0x5144c388d1136e 0xd409685af0b52 0x4a403480270572 0x1ac01d801b00b6)) (q (w 0x2342096c6d5006b 0x4b44d4811f823e 0x16a40a289cb136e 0x1ac01d80270b5e) (w 0x272c08f412d8036 0xd435b87b31232 0x1ac02d801b004e 0x184668406b8076))))))) (q (q (q (q (q (q (w 0x19d403589b70ace 0x12b4034823f0596 0x1ecc013812d0076 0x16c01a86b70036) (w 0xd200dc0350da6 0x1b544d440278da6 0xd401d801b004e 0x6c36989868037)) (q (w 0x6e034803b006a 0x1c543c7870d05a1 0x21e2013c845107e 0x270201ac2ff0606) (w 0x367201dcd3106a2 0x124c514405b8bce 0xe147e38ce307d6 0x1a637089ac80c3))) (q (q (w 0x11dc1c18fb91d81 0x20e422f868880d7 0x181c2f08293148a 0x15ca08fc6830ac6) (w 0x47c27985451522 0x1a0c2b18e5f1682 0xfaa08fc6070bc2 0x212c22987fb1ece)) (q (w 0x17843418e5f19b6 0x3b1400485b8825b 0x6c253893f05f6 0x5166c583850b7e) (w 0x1a44280803f0949 0x70e19c826e82b3 0x22ea0f2c00b0661 0x2362110c26f18fa)))) (q (q (q (w 0x6b471b42238cee 0x8fe3858e5e844b 0x9662f085e70795 0x1bbc4878a4d1175) (w 0x1fec19d891084b7 0x242c4258a871256 0x24341bb8fc51b8e 0x181c34e8a9f0956)) (q (w 0x99e48c801b1226 0x13dc136cce113b1 0x244c303890f1132 0x9c648f86830036) (w 0x181c48784eb04d9 0x247c341801b1226 0x246437786d704b6 0x88443a426d8dda))) (q (q (w 0x9b413381070222 0x1b5c48f825b04e2 0x1bb448c86ef121e 0x88619b8c188223) (w 0x330212dcf4d19bd 0x99e28e81290376 0x2472136ca271261 0x44648d81110dc6)) (q (w 0x3992138c107150d 0x3b406c427d9866 0x1d407a815081b3 0x34845338d72851f) (w 0xb261d48d7c858f 0xb862f28eb50ae1 0x9ba17cc3851f5d 0x44448342fb91c6))))) (q (q (q (q (w 0xc562768926860b 0x47470e801f16b9 0x55438d8ac1024e 0x1cc43f58743029e) (w 0x13dc079883b05b2 0x117c2f38b34803f 0xfec29c83be863b 0xb16162826e8663)) (q (w 0xcde34284ed1675 0xce672f8a3b1599 0x313a1acc1330fed 0xb8c12443698272) (w 0xb96172826e86f3 0x9ba08ac2cb0229 0x40c137410d821a 0x44e089826e8207))) (q (q (w 0x9ba171c2e304dd 0x28f413742f385e6 0xb6e16d826e8713 0x9ba161c2c304dd) (w 0x80413741fd83fa 0x816102826e8403 0xc1a184c2cb0611 0xb2c10343078596)) (q (w 0xd061a0826e840f 0x39219ac33504dd 0x2f1413740e58596 0xed6607826e8723) (w 0x9ba1dccc5d04dd 0x290413743bb8b46 0xefe1658d88877b 0x9ba0ebc1d704dd)))) (q (q (q (w 0x3b9c13743c9953a 0x76616581d88797 0x9ba1e6c2cb1f4d 0xb2c68843d39c8a) (w 0xf5e1658e4687ab 0x9ba1f6c2cb1f01 0x3a4413743ef943a 0x1016165867287ef)) (q (w 0x9ba062c0c504dd 0xb2c20b440d9ab2 0xe616580388823 0x2f7a20bc2cb0841) (w 0xb2c80344198596 0x1061658040883b 0x9ba210c2cb1b7d 0x3154137442395ea))) (q (q (w 0x10de16585b8885f 0x9ba21cccc504dd 0xb2c17c444389ce 0x9be1bc826e8597) (w 0xe9217cc1e705c9 0x1c1a1bcc5630c0e 0x18e43b883d10732 0x1a9435486871fe6)) (q (w 0x8ec0d783d08733 0xe960f482d6835f 0x112e2f78fd91531 0x13a233ca471149) (w 0x12aa23ac5030a1a 0x267223eccff01d2 0x119e285850d08ce 0xae41768ef91399)))))) (q (q (q (q (q (w 0x282463188c68933 0x86481882b90ef2 0x6c4c982ff121a 0x127e37689988937) (w 0xddc1cc84eb08f9 0x8ec4ba82cd0546 0x28443b187b51856 0x256c4ca87870f16)) (q (w 0x264c15c8efb0432 0x3b407a807f0036 0xbb43c6873702a2 0x6c4c982190572) (w 0x1bbc4c7439980fe 0x1b8c4ce849b0732 0xbfc4869031093e 0x2edc2b0858c8733))) (q (q (w 0x1044cf84670c0e 0x25ec2df83850dae 0xbb43c587fd0732 0x1b8c10c90310572) (w 0x264c24f86310936 0x10617f890d0036 0x3d4784439995de 0x1f341cc899088cf)) (q (w 0x2a6c73e8b750c16 0x127c77d895b132a 0x2434233801b1326 0x1b8c4ce8ab305fe) (w 0x11f681882b90936 0x11f479b80411321 0x2434818801b1326 0xe646ff404185fe)))) (q (q (q (w 0x10681882ff0082 0x7a459383490931 0x1d8c615839983da 0x11f63bc877f1412) (w 0x25c224cc6831595 0x254224dc0871b26 0x12c636a849f8dba 0xb9206fc46d01bd)) (q (w 0x11b635381e7063e 0x16ac1f083b30819 0x344a25bc0c50ace 0x1741e4840d0cd6) (w 0x12f606283e107d6 0x10c253836d1f29 0x3144b882050226 0x132e33d84ca899f))) (q (q (w 0x134e1d78d6b1275 0x1ffc72788410559 0x1e941be8c3713ee 0xdf62b185e10ee2) (w 0x136e19481f316d9 0x30dc77e8ed11c09 0x2ac43c78a6f00a2 0x20fc42180ed13d6)) (q (w 0xad40fa88451072 0x17842ec8b6d0162 0x1a1c19182b90ac6 0x2c6279831c80a3) (w 0x3f9475b8b5d0f7e 0x51c6de899b19de 0x3a407a80ed0292 0xaa20fac96f139e))))) (q (q (q (q (w 0x16243dd86410eee 0x151c10c84b90742 0x3d9417681bf0a96 0x13b46c1899b0252) (w 0xcfc42286a509d6 0x1c542f38a091406 0x33fc15a87790efe 0xae44b789cf03ea)) (q (w 0xc8c34380511372 0x26244b7824b049a 0x102c693837c80a3 0x136c61b86a90ee6) (w 0x10c42a641f58bc2 0x3fcc22c86090b16 0x2a0c35286a90c9e 0x273c02881f51372))) (q (q (w 0x8740a8898912de 0x1cdc537884505da 0x1c545048ab10ffe 0x33fc3bc877f0f02) (w 0x11d401340518572 0x30044f18e75103a 0x20144258ebd023e 0x178426d84950f0e)) (q (w 0x123c6de89b90ac6 0x3d407680f31162 0x273c318805101d2 0x26244cd82b912de) (w 0xb143588388804f 0x246c2e483e91a56 0x7d61368c86823f 0xde45f981651019)))) (q (q (q (w 0x1d2c403833f034a 0x181c429884d109e 0xfa42db89c5197e 0x246c08f89db03ea) (w 0x26244b789cf20c6 0xd444dc81bb09d6 0x381208fc4270242 0x69c1938047015e)) (q (w 0x38547ad82d10296 0x58455487370e92 0x34c469f87870f1a 0xe1c08f82b901e6) (w 0x1444634843f094e 0x25346ee83510242 0x23ec4b789cf11a6 0x1adc26c8513091e))) (q (q (w 0x26e445881bb0a86 0x11e4cd89891b7a 0x246a057c2b90931 0x318c4ed82190b92) (w 0xf8c1d789c5004e 0x4840a5806d07d6 0x1e04504873711a6 0xae41958a470ef2)) (q (w 0x9e0dd899b1312 0x278c49888890fd1 0x16ec4e2867b13b6 0x418c4348c4f1746) (w 0xf84695849b00b2 0x75c4b883b107c6 0x104c4f080270206 0x144c4cd898912ce))))))))) (q (q (q (q (q (q (q (q (w 0x9e25080e909d6 0x27143978a091721 0x34ac02c8c4f0296 0x1b409088fb07f2) (w 0x40c6508d30823f 0x4840368031023e 0x234c21f83e306a2 0x302c43d8c6913c6)) (q (w 0x23ec07484a1004e 0x6ec26c899b1312 0x278c6928c0a804f 0x266c2478027008e) (w 0x104c43d40479162 0x32c4566411f89b2 0x341c7a141a589ee 0x123c08f84a283eb))) (q (q (w 0x2072125c3e70752 0x4243bd426d891e 0x341c08083f4856b 0x384318804e858b) (w 0x23c465b89c481c3 0x27121becdeb0a66 0xe1e247822316d2 0x29fc1c3837d01c1)) (q (w 0x34c446940e1891e 0x2b9406d813a86fb 0x5c01f8018870f 0xfb408a84c90986) (w 0x4124247865d19f6 0x379c484830a807f 0x25c41c4c6f10762 0xfdc0eb85130dd6)))) (q (q (q (w 0x1256423833a8863 0xd444a886e913c2 0x26e44ed89e311a6 0x7043f38cb7113e) (w 0x128c1fb83770862 0x3846c1848f03ae 0xfc1c344318a26 0x10c628984310832)) (q (w 0x4ec6ec901d098d 0x13a204bcfd7012e 0x132412f84010a66 0x25c32e813b06de) (w 0x13245e6801484bf 0x4b44f044018762 0x40ec1ee89b913c6 0x1ad437a8cf30786))) (q (q (w 0x5c412a831b1a76 0x20bc67a81d4825b 0x11443148251052e 0x13a402780df1a1a) (w 0x16402f8389025a 0x128c12f8401097e 0x197433b867b19f6 0x16146c1848f012e)) (q (w 0x4b6218904901c2 0x64299803f1b09 0x441fb80db0992 0x1002008c12d2092) (w 0x4034251836f0272 0x123c0a18e2101fe 0x3f2c4f0403fa092 0x278c469803b025b))))) (q (q (q (q (w 0x19dc33d888d13b6 0x38401f801105f6 0x13a4239801481c3 0x157c1f481870c8e) (w 0x16402f80e108f6 0x123c1d88401097e 0x197401f80112092 0x404683867712e2)) (q (w 0x40404b803f0022 0x4124247803f0022 0xb1a008c48f094a 0x278c46989e106a2) (w 0x1e3201fc88d1162 0xa445a5405f98a6 0x35c69f81a70d86 0xd4434185ed0bd6))) (q (q (w 0x1fec2368574812f 0x25c3de40d79422 0x1a0c59940978d06 0x214c02f8097057e) (w 0x12b43c689eb0e92 0x273c2648117084e 0x17b41a881ad0ac6 0x14ac26b405f8bd6)) (q (w 0xafc10e8b4b1532 0x17c17586fd0cb2 0x257c06b85ed0bd6 0xddc01f8663084e) (w 0x14d42478117094e 0x22344e784eb18d2 0x158c28488b1026e 0x1a0c06d8dbd1372)))) (q (q (q (w 0x234c1a8850713c2 0x88c13689e30992 0x4428284ff0032 0x2e4c484403f802e) (w 0x1e1c3988b911236 0x6b408b8c69007e 0x4dc44685091162 0x278c26488d306a2)) (q (w 0x13fc00c822304da 0x271400b80110a0a 0x13fc00c8b690446 0xfe24780110a0a) (w 0x278c4f08a150675 0xfc4e289b913b6 0x36c6de84a706ee 0x88c13684c916d2))) (q (q (w 0x141c275848f0032 0xfe008850509fe 0xde40f182e11ff5 0x2ac451c878f067e) (w 0x2f5c41c883f1082 0x1a0c30385631cf2 0x126c6a2809a80bf 0xf8c2e18de70062)) (q (w 0x26e41c28d130c7e 0x276c4f189e100be 0x123c1e184ad139e 0x17e13684270382) (w 0x12841f18de72095 0x35e81d894e812f 0x3f5c32f805f1389 0x31a4111853516d2)))))) (q (q (q (q (q (w 0x123c0e0804f01be 0x141427f850709d6 0xc2a02fc03f0022 0x4ec02c89090de2) (w 0x132402f86eb007e 0x28fc1fc40e18752 0x40341d4848f012e 0x14d40708143076e)) (q (w 0x17c23d803f0022 0x4402f86eb1b32 0xfe32b8c148023 0x380a02fc01b12a1) (w 0x5ca04bc52506a2 0x67459340e184aa 0x85c09782ec8277 0xae409d82ec82e3))) (q (q (w 0x17d42dd857a8277 0xc0443f41738706 0x160a020c9430082 0xfaa0c3c5c303fa) (w 0x266a0cec5bb1f6a 0x1ff473041d58082 0x864717878b0ade 0x95635986008447)) (q (w 0xc1a12fc1071a25 0x5060a082979aaa 0x80c2c0827f0085 0x27841538bbc8087) (w 0x273c4cd89c510d2 0xdc424781408407 0x16fc1f183ad1a8a 0x362c49f8f9d07d6)))) (q (q (q (w 0xb920a0ce07070a 0x50410283d304aa 0x35141b88d5d0086 0x19ac33783f3075a) (w 0x24fc1f585bb07c6 0x10e1c28d8b1c0e 0x16fc0a0c2f512a1 0x381c49f838507d6)) (q (w 0x127414b42559b16 0x123c1e080670b7e 0xe141f183eb0b56 0x10c12a8e07127e) (w 0x278a033cf9d1b16 0x1b7406482038406 0x1aa2064c95f03a2 0x3244d584f7052a))) (q (q (w 0x254445889e10656 0x177c2fc80d71236 0x357401c8f5d01d2 0x18c12a841100ce) (w 0xe4c021814d0782 0xf8c2df85bb0b56 0xe141e18f9d07d6 0x24fc24784910cd6)) (q (w 0x1442021cd8b1c0e 0x29c416c40678826 0x234c0d8851f0193 0x22c427b81d18656) (w 0xb2c2df89e11356 0x3a424781d508a6 0x10c51480671aba 0x9567038d8b0922))))) (q (q (q (q (w 0x7ec63a84150c01 0xe147d2830314d2 0x7ee02184910cd6 0x45c15c82190f09) (w 0xa9c4a881c7207e 0x38214ac91b13b6 0x278c36586f906ba 0x177c300827f195a)) (q (w 0x271414a81e70b02 0x10fc4ed8869083a 0x27842208471087a 0x514275814d18ea) (w 0x9540838f5d150e 0x19ac3338661070a 0x381c0218a2908a6 0x7ec2478d8b0922))) (q (q (w 0x7ee21e800e81c3 0x7b432b8bfd1091 0x95616b82d103d2 0x20ea13fc2a31d35) (w 0x53214ac32b09ee 0x29a41f38415087a 0x124433583850b86 0x10c6c58e07127e)) (q (w 0xefc59281fa852f 0x88a0fdc66b07ce 0xb1e30388d306a2 0xb2e4ed869d14c6) (w 0x181c28e886b0c81 0x246c16589c485c3 0x6f415382e08597 0x276c4e288691162)))) (q (q (q (w 0xb860ea891b1356 0x16fc2dd85ab0595 0x24fc1c280e103f6 0x362c2488e070086) (w 0x5140a04043852e 0x123c14b80430216 0x306c02740439c0e 0xe147e385051b4a)) (q (w 0x362c3f3808919c6 0x306a070c0430f3a 0x18c01b414588e2 0x16ac6ad403787c6) (w 0xc3426c806680c7 0xec416484c307c6 0x25420fdc0890272 0x278214bc2fd0606))) (q (q (w 0x7464d588b103a2 0x25244a2829510c9 0xc04483889d12a6 0x15840ea80e903a2) (w 0xf6421e830d1616 0x13ac68983910726 0x3840fd808900c6 0x97c3ce8d8b0fce)) (q (w 0x104c2298297070a 0x742164c04319c6 0xb2e22984eb061a 0x11c476682e114c1) (w 0xb241f385bf0596 0x344c074839108a6 0x754044806309d6 0x362c3f380e103f6))))))) (q (q (q (q (q (q (w 0x10c12f8ce30f3a 0xda14bc297070a 0x7442348869039e 0x26ac4ed830d12a2) (w 0xfac1f185bf075a 0x3840fd81d5052e 0xe446c587e70112 0x3a43ce825f070a)) (q (w 0x10c67184eb1a26 0xf840448370806f 0x2641ea40e187d6 0xdc44b8837507ce) (w 0xe141c88d8b1c0e 0xdc2dd80430f3a 0x251410c89f48133 0x241c45f89531292))) (q (q (w 0xc0c32585830412 0x11ec1c886ed0da6 0x104c00a850100c6 0x362c3ce80e108de) (w 0x2240218ce31c0e 0x18e1c280370b76 0x18c0ea80e903a1 0x541f385010762)) (q (w 0x97c1c880990112 0x104c22984eb1a26 0x384237847b19c6 0x362c021879d0b76) (w 0xde01b8e07070a 0x144478685f311ed 0x192c1238fde8087 0x124468980310136)))) (q (q (q (w 0x11ec23f846f0086 0xe141f383e10826 0x10a031c5bb006e 0x16ec1c289671ebe) (w 0x108468940899aee 0x2661c280930062 0x160a070c245040d 0xc401e83eb0c96)) (q (w 0x73e6de85bb070a 0x26ac45880af13c5 0x2c2451a888d13c2 0xdc70381cf07da) (w 0x2be24780111b7a 0x73e76081e72009 0x1b4c0e8c6db12a1 0x3b040e7820903f7))) (q (q (w 0x4404484d90a22 0x18bc0358206839f 0x1ae76085bb0da6 0x278445881cf1355) (w 0xfac019806b111a 0x136428880671d82 0x441d78089015e 0x18c2dd8037070a)) (q (w 0xfcc45e83c08067 0x3b34378895080d7 0xcc03180898782 0x82433c8cf8815f) (w 0x6ec6898c8f03be 0x10c4d5849109ba 0xcac05783ab1b32 0x1ac27585bb13c2))))) (q (q (q (q (w 0x22c401b888d00c6 0x1932035c0331336 0x111c7628e0101c2 0x32040ec8c75007a) (w 0x1ac7af8d870be6 0x223403185bb070a 0xf6019899b006e 0xf47948e7f0111)) (q (w 0xf60198063070a 0xf0437586df1d99 0x18c019803d0036 0x5cc42f85108067) (w 0x361c21b866b0116 0x2420c84171a26 0x16ec01b83850066 0x124c79081148013))) (q (q (w 0x2425184ab0cd6 0x262dd8037070a 0x5cc0458d570029 0x19ac24883bf06e6) (w 0x381c25189d117ca 0xce00485bb070a 0xefc1b9846f09a1 0xe147038493029a)) (q (w 0x11bc821403d8b76 0x91c04d4063802a 0xf9c1f08af108fe 0x344c080837106ea) (w 0x18c01b8e07007a 0x24019850d0a06 0x67201ec3850b76 0xcc281803d0132)))) (q (q (q (w 0x262dd83850012 0x53403183cb07f1 0x2a1c68981c90cd6 0x3142dd8e0701ce) (w 0x10a019c3850012 0xdcc1f084a308f6 0x381c1b883f507f2 0xe1400480c50b76)) (q (w 0x11dc7d840338066 0x19ac1de403d80c6 0xf401940438796 0x16ec0048043070a) (w 0xf617185828067 0x6ec2aa89ed1d59 0x754458888d1356 0x192c01e4063806e))) (q (q (w 0x10c1fe8fb11a26 0x240628e070b76 0x260198491070a 0xce1d88de707cd) (w 0xf624984910299 0x3cf2021c2271d55 0x4a471e89d51fba 0x1ae51c8a030a3a)) (q (w 0x266a044cebb11a5 0x35fc46940999d4a 0x2be7c888d28137 0x38604381450a81) (w 0xa9c0f388330c79 0xcfc07088691ce2 0x2d1c429884f0ece 0x1a0c4e2891b0c0e)))))) (q (q (q (q (q (w 0x19ac4f185ab0b86 0x25c425186dd1f62 0x3df428490470a26 0x6ac4ed83851d1e) (w 0x26ac7e380df0022 0x254479189e10012 0x234a070c037111a 0x3844588145835a)) (q (w 0x358a070c037111a 0x28e453c41018202 0x30bc070414d9406 0x1f9a070c037111a) (w 0x2404780870202 0x48c6358d7e82e7 0xdc4468dbd1336 0x14244d584eb01c2))) (q (q (w 0x43c14f8d2a833b 0x26ac080819d01d2 0x244ed84eb0a12 0x21a40368037111a) (w 0x73e2348c6e8357 0x16ac4f08e5f1389 0x3ec428986e913c6 0x73c4d58e8f0dba)) (q (w 0x25c40a5872f1472 0x276c1c280e9021e 0x21a403680e10012 0x360c4cd812314a2) (w 0xdc44681730356 0x5cc1c281ab0956 0x67425541ab91a6 0x73c4cd419d870a)))) (q (q (q (w 0x43c4b8803303bf 0x26ac080819d01d2 0x6ac06f843f07be 0x244ed838511a6) (w 0x21a40368037111a 0x3572019c3fb02e6 0x676004803308ea 0xe14592840515e1)) (q (w 0x2fec6dc41ab8012 0x89e15384690c86 0x1b74289826113c5 0x278411389ab1d1e) (w 0x271401c85df0bf2 0xe140d585ab07be 0x22c02e80e9111a 0x21a44ed82a712e2))) (q (q (w 0x29440878d2b02e6 0x39c004803308ea 0x13a02ec037033a 0xdc1c2805d082e) (w 0x674087897101ce 0x24019847514a2 0x1743358ce280bb 0xce004803308ea)) (q (w 0x266c091851f0bf5 0x38401b888d1b7a 0x276c23488d300da 0x26ac0e588690012) (w 0x1764a88033039a 0x3a40c58d8303bd 0x26ac469886900ba 0x254401981cd0396))))) (q (q (q (q (w 0xdc446800913b6 0x321c2338e0c8067 0x27f40e785291456 0x1b44e781230a3e) (w 0xc408a80d311a6 0x3e2c3978a031552 0x7644e287390fea 0x554398829513c2)) (q (w 0x22c4079806d01c2 0x223400489db0066 0x13ac80b405d806e 0x22c0498ed10fce) (w 0xdc4468111190e 0x190a069c00913b6 0xa9c277851b0be2 0x5ce2348ed116b6))) (q (q (w 0x358c0b98bff10d1 0x15ac02e80d31b22 0x1cd419f8aa912de 0xa5439c87f51f16) (w 0x1b407081550e62 0x276c01988b101e6 0x254401b888d0012 0x30c0bf8ed080bb)) (q (w 0x374c275809a81a7 0x5ce01b888d0926 0x21a423482a701a5 0x1c8c0b987e7011e) (w 0x40240228ecb0e6a 0x3844e7896f1f16 0x17400489db00da 0x22c407880eb01d2)))) (q (q (q (w 0x34e01b888d0066 0x1fd439c812902a5 0x223403680e101a6 0xa943b940d3806e) (w 0x328c1f88285057e 0x86475b80b305da 0x3144b840f18252 0xf2c4f186791772)) (q (w 0x27142b385ab1d8e 0xe1409481b301e2 0x282402e89cf12de 0x1ce43fa8f8b0e5e) (w 0x223403680d302aa 0x38401988b1006e 0x442069c00913b6 0x254406980f185e6))) (q (q (w 0x12644f0405d80ba 0x28d41d489e31902 0xf0c15c80270986 0x31406d899b091e) (w 0x22c401b888d070a 0x266c6de8d830066 0x11c6f3402780ba 0x360c01880270fce)) (q (w 0xf0c02e899b1b7a 0xcc01b888d0012 0x86462b814a804f 0x21a4153805d8252) (w 0x1f9c25b8087138a 0x3a401881151a56 0x22344ed83851c0e 0xcc03680e1006e)))))))) (q (q (q (w 0x266c0048fc701be 0xc601389ab0022 0x206c079832b1075 0x177c6b68bdb05ca) (w 0x37b402d40878b02 0x28e46bd86a1143e 0x39c43af875d1422 0x21a4153808703ce)) (q (w 0x271448d849b0c0e 0x2c2c2d585c307b6 0x19bc33584270d06 0x13c4f089e309d6) (w 0x9cc2588d5d1a26 0x276c1c280311a66 0x273c01b888d12de 0x3f1c06f80331162))) (q (q (w 0x26ac008899b0012 0x2ed416c4031804e 0x2234079806d01c2 0xcac25184eb006e) (w 0x22c42498d8d13c2 0xe1401880c50066 0x4022013c0271356 0x3ab45fa8f8b01d6)) (w 0x18c72f0fd2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,262470492037476321796196261893),(2,17614339893546772234066331958608314387),(3,1805979735667294212),(4,16175112393),(7,119860593524869),(8,15101255881),(10,119860593524871),(12,119860593524883),(13,2040039),(15,170158797699022537960076779590949470969881),(18,4685936921013209440297),(19,136354811420809),(21,51177306242105847302383458256748224518),(24,4594107336141395184645048967820546120031084550),(26,16711491608),(27,15369576601),(28,4787215711312213236697871265628213),(29,38388006967746289983545369),(30,14161658060),(31,1612345296145506345),(32,16711860310),(33,74357830281905344559308935),(35,614085665254155627380032995353),(36,10920657160113913782279),(39,131956026753228),(40,2765585068224828878098497921366062620939042836),(41,170437120507942),(46,255041944000437051068472524808),(47,1892544),(48,70126147159865127035224200),(49,5030604625951348979496896772571156),(51,9298167940976811319452),(52,136904298168416),(53,124826276785102179809828868),(59,136904298790984),(64,49183727934602858485059269188141498372),(65,17613731421256547063769279142847102980),(68,9150021960307166560281),(70,3579060206902842671112),(72,7416311779893550694533),(75,38387564200851428121821215),(76,136353803935839),(77,12987624773931600896025),(84,1720444884831576111),(87,16644038743),(88,4612194978516762591264),(89,2287567419519688425480),(90,12953264168),(92,62871780364736985262334092),(93,122607224619151),(94,16040190086),(100,2535541389237231488941044099448852),(101,983009018693486852242999001106),(107,16107044936),(108,1062177338641738441851440119827),(110,532374972757682964120619630737),(111,1080987620258488521),(112,136354811420705),(113,1080984867385163908),(114,12013756469),(115,10537312308),(120,12952436776),(124,7464808181607925262507409217552425),(125,19949194611137382822494212),(128,125907571548307),(129,10000425012),(130,76170813038783645434060825),(133,10268876852),(134,86321663090740),(137,10000310324),(140,14647012049144898576388),(143,1117015317967151310),(149,119998505593084561550729220),(150,16644841596),(152,307041169708493860410606764060),(154,1540282755446284295),(157,1396145024093380635),(158,4612235516959112011801),(159,4685981958111276548134),(160,16644251700),(162,136341656674329),(166,15237582622516214161430),(171,4686022487209253527581),(172,76472749431397802812129414),(184,1396143375027265543),(188,465523892125557326400481637227177852452868),(189,1032472520945181810018459394054),(193,105564391800885),(195,8707894637619649519668),(196,136903627685983),(204,66497856833787026402918545),(207,68627642574071256218776735125933989913),(210,314474552489441279634735104029),(212,389329884951174371177438964367626783047694),(215,446499651826177397732060062507843207897096),(224,1966243),(225,106115556941876),(228,14698127508),(232,17114792177),(234,1753174),(235,118210989957172),(236,9335092916379678318617),(237,51509734987502575367690101888523583492),(238,114859316620756203868667949),(240,574474001627545014367587459225),(241,210015244632123),(242,10201784453),(245,2576175538829833561149505236582446),(248,1108009218089869447),(250,9150575962989415014534),(251,10773348923201055662084),(252,732948758531360015135107252228),(253,2089201),(254,125905424130100),(255,8560320695473521459333),(256,125905692565556),(257,42208100647478979801674210419870810153),(258,125905155432500),(259,774711505958502453),(260,17047003262),(261,1026915284316102788),(262,1396172512890789910),(263,136902620348488),(271,3800358069446904061959),(272,4685968444011107835929),(273,4685968447310246879273),(274,4611924726252015132694),(276,95668787273862),(277,126455515512999),(279,38388006967746293205286953),(287,314474553079777631738687881296),(288,138555176222744),(289,16710983720),(293,614088385411302510548898840712),(295,37480611392548597035008028),(297,136902150586440),(298,487335527000796358573901588477979243216902),(299,37780887443024900887068680),(300,812186593374793230411010482246),(301,1031445275578392782),(302,14765416596),(305,102266259734690),(307,38387453493360439626801177),(308,38387527307363277749952537),(309,6247289199093131545702422945169428),(310,140202162643145),(311,70124191552762044386181172),(312,112713432015001),(315,62569032400989367489888392),(318,111232612894822326581190678),(319,13577312601638340780073),(327,10330505473188882989061),(329,14020088513050473963612),(330,15385147560757058314260),(333,13825794191),(334,70126220915305778919956615),(342,1711436585126076507),(346,125908846583941),(353,12550823988),(354,66498484149187421605634182),(355,9150157079841933271081),(364,15790975927630359339028),(365,12013838388),(366,30528070408622418444886021),(367,16711360564),(369,11074183220),(370,846774597487591476),(371,15237506057473788264511),(372,170428396429350),(376,38388006967746292265304095),(377,12953395252),(378,12953264180),(379,138555177181308),(380,846774596413063205),(381,123709487816756),(386,1376296),(387,136352328122421),(388,136350717378613),(390,139104328851662),(392,170428396429334),(393,309521886043794948979329105940),(394,4612122917624860950560),(395,93998483759847569669636122),(398,37783101264017566625923104),(402,572010484358963225),(407,32038784983802034472189980),(408,9408947489558740263112),(410,851275997957562420),(411,4612122919274396745760),(412,314474553079777631738687561757),(415,3481969),(416,139100905775156),(417,10330505466592283009046),(421,1720444882952609823),(427,1148524020670759074),(428,3800421132487279058975),(434,1540298698364862486),(436,1040449724912705671),(437,68623971425745345577507974570825662468),(438,138554573168781),(441,950348591616016516),(445,1000349550337257283003001471029),(446,1396252232449957913),(447,1459221259950268420),(451,9076798001590077399174),(454,3210012724991264759828),(460,6287861445940965746732197856190489),(466,11363464594522804396052),(467,262474119257666047147497807878),(474,139102315061300),(476,990910128676118580),(477,125357748543540),(480,1035945575865442438),(482,115154243088435036375621705),(483,93997782959209305279373337),(484,896305396288897076),(486,9334737104521325355032),(491,1139537709519003701),(502,5756068781163868618805),(503,1139542662422175796),(504,15053020595190753755202),(511,7564070402610823307400),(516,114860939934234693262360653),(518,594281345004146868788713799732),(524,702645114753835061),(526,623994323872435733182329192501),(529,103365100068916),(530,215425748045417224110983938055),(532,1657386792527716423),(533,13577312605488510918735),(534,1657386792527716400),(535,1134989028707237940),(538,15237582624165011775561),(540,1085494519158644788),(541,4685981958111276752969),(545,8744788131264694026292),(548,15385071001762416197637),(549,221503727867769223378922877402191958147041980997509145),(551,14647043593583743614985),(554,12986944728737727979552),(563,11363433067675876794373),(565,1031448572636569773),(570,131956228079773),(574,51344007465686460214930985460915552281),(576,16711491636),(577,4868352776762629605346744353718407),(581,11363649242107861958661),(582,1040449725516660871),(586,38388006967746293205073982),(591,17114792161),(596,631423777792034362898391646343),(603,594281042772610921781959868468),(606,594281345004065825439253545012),(609,122060220711062),(613,1148539965200187542),(614,1044949476249747589),(615,623996742056116353014510436404),(617,72544072541028086879649945),(618,15348127970173423058976),(621,4612194981816908029997),(624,76775866352537745550262422),(638,139654620438559),(660,1540281106178498585),(695,4686022494356817559590),(713,29319919505397767626555414),(715,16711360542),(716,4612194980714175078429),(719,1071984270166769830),(736,76171182117838041390915780),(747,15385134050510213914643),(748,4612194981816908029993),(767,1012719580152844817852717539348),(768,1135039063399170220),(778,13503521126143398363182),(779,14462814868921438027822),(787,76775645059170552631640265),(789,131957436235919),(794,4868332964281059952614886513688712),(795,115154353777909426801123369),(799,623994323909329235073845215428),(820,108202661339683947062591529),(838,262470492037476336092465086468),(843,1148555905367113890),(844,29319919527919614054105110),(845,103367843513964111937658905),(862,4686035996358532907030),(883,2072817),(893,1751936540138848260),(894,1396185706023608345),(895,1769950938648330244),(896,10330415389651463372805),(897,123160269340877),(899,1823994134176776196),(900,1842008532686258180),(904,3800452665382795550742),(905,24181209932196912868540424),(906,3547445),(907,900767759061950487),(908,1612476689999912967),(909,12987070831177568067609),(910,3350797),(911,1253416),(914,3514641),(915,1751958533056086060),(916,1769972931565568044),(917,1612345298024652847),(918,12987079838376621506589),(923,3514649),(924,3547417),(927,3318043),(928,2892061),(929,3514653),(930,3547421),(931,1860038328989302806),(932,3514655),(933,3547423),(935,9371927889075674161278),(937,479138343962291102634094280808997119688736),(944,13023910245339240800273),(945,3481897),(947,3547433),(948,14352044320389790793794),(949,14499618272979467206722),(950,140204443893784),(951,15090976935049859096580),(952,1819512527466643500),(953,1842030525603495980),(961,37783433282871452972195881),(964,3137895),(968,38388006967750141026107440),(969,127008492937417),(974,115462211051653),(977,38387564200849228427501593),(981,594281344819589377503037358216),(986,3481929),(987,11437445244293854076953),(989,14942340130748496445506),(991,14610298737421724516418),(992,1715938534814793778),(995,15385147562956551528489),(996,105562915258500),(1000,3449175),(1002,3514711),(1004,8681183309035657821821792917069844),(1007,307041169708493862060008423452),(1009,17614218290707897049534109230584676396),(1011,131951194325124),(1019,3800421132487279058966),(1021,3416421),(1022,3481959),(1027,3449191),(1028,120956547833989),(1033,1711436584522055740),(1034,1860122994069708897),(1038,1148536116574019785),(1039,34156213174251582665654304),(1043,1860053722890649650),(1045,38387564200847576878358559),(1046,8523395679379461947524),(1051,17047683159),(1053,15385147558008749203476),(1054,8892371098750474723463),(1069,51177427936563469212387985891740778502),(1081,74357498236005668173193351),(1083,4686035998007800348697),(1085,136354073264332),(1092,15237582624166085640233),(1097,631419243840446821342454792354),(1098,138555176222760),(1099,4612194980714644938793),(1101,1085494519158989007),(1104,210015244501051),(1133,1040449724912705683),(1138,572025877991694367),(1140,314474553079768619037713752093),(1141,139103322169492),(1143,11474446833129337110566),(1145,8276094665860639745236720230613024),(1148,136904097587350),(1152,76170591758966837843533957),(1153,4612122919274396909628),(1154,8892371100950639263949),(1163,29319845686869884097708052),(1169,8523427206779433664659),(1173,76171514195260163705348244),(1174,136903627776207),(1175,9187514500331408646344),(1176,106389641527148872808505361),(1177,12987070831176427577376),(1179,67103426737414140121596054),(1180,108207937653510898394652755),(1199,67),(1201,1391679912071176228),(1203,139102650998985),(1204,14942159953224739758086),(1206,15385147566807594008612),(1208,136349240836228),(1209,170434436251698),(1212,29319845686892426971840520),(1218,3579060196456140087321),(1238,138555176222816),(1256,125908846616709),(1258,12618144956902162350105),(1267,12618036868861838114889),(1269,3547447),(1270,2892057),(1271,240188780772654411993527296020),(1272,1720444885033271358),(1273,1720444885033271327),(1275,34156213174253781957345348),(1276,28412966809682178847457300),(1277,3468379739159299039239),(1278,3579060201952221798408),(1279,12618009843414641926169),(1280,1148536116574019782),(1281,3383639),(1282,2810185),(1284,3383607),(1286,2287634973514098982932),(1287,1720444885033295903),(1288,3416445),(1289,3121505),(1291,37783433354953239219109920),(1292,37783433323428041827393568),(1293,1720444885033402462),(1295,14093884498193834369086),(1296,2150190453584585897409895756611588),(1297,12618036865012607426579),(1298,3468379716618840866835),(1299,1589840493758890006),(1302,1044961022799282309),(1303,16846127252),(1304,170428463489046),(1305,1396163717401845791),(1306,1148539965200285846),(1307,64987400661665223802011784),(1308,3383679),(1313,3121521),(1315,11363757328498918924313),(1316,14020088513050473570349),(1317,139104932593760),(1319,16711123040),(1320,1031445274437066899),(1321,16711360552),(1322,17114800252),(1323,16711139452),(1324,66498484090639526938181777),(1325,3121461),(1326,64987179143083960426365063),(1327,1540284404982276118),(1328,16980574334),(1329,1032316),(1330,3800421132488621236246),(1333,29319919527919614859411478),(1334,29319919527919614859722784),(1335,3514721),(1336,15827743316089871400992),(1337,1878030185027371028),(1338,1040449725517078678),(1339,327704),(1340,115465033918161135642271766),(1341,7933005284632488460420),(1344,999917328266346631),(1346,309521886228302928163606331430),(1347,112713432014996),(1348,1135039062526656639),(1349,4990005140187388196255666880643097),(1350,940937797626638517488289628182),(1354,31133566403653505653219348),(1356,262470492037476332793191841836),(1357,1787965337627713540),(1359,14765711508),(1360,13208440776058035019817),(1361,139102315061396),(1362,72544072572557129944342660),(1364,3416373),(1365,279805582297442758076450619465),(1366,17614238573113873849913672600012554271),(1367,112713432014995),(1368,3383655),(1369,1387177408666705956),(1370,63477857651019558785384092990754291743),(1371,1589853690113278014),(1372,864776898751209525),(1373,5172559208745083154613084496306308),(1374,84633071946762460648939545),(1376,703187724824897537175839735820),(1380,169877902245910),(1381,37783433305389451108917273),(1382,14020097521897922011165),(1383,3121509),(1384,1391681012522254396),(1385,37783433282875301464145940),(1387,1661854653530554376),(1390,38388006895661207953637405),(1391,140204444483680),(1392,14430011540),(1393,37783101282018769385103380),(1394,135254830145686),(1396,1044949476249747465),(1400,1044961022799585444),(1401,3449161),(1403,8560302679977648242821),(1405,2892105),(1407,115758115495227372037423126),(1408,3137847),(1409,4686035998005317124127),(1411,1396163716596441095),(1412,9187478466033005797508),(1413,76171182117838041390874820),(1415,15385147569556373078052),(1416,1711498158918287420),(1417,1589839394113216572),(1419,37783433305410893599178784),(1422,169328817643556),(1423,11990861078954968186946),(1425,2576175537922622588514282166984740),(1429,4686035998008136040479),(1431,10920927384338698674214),(1432,3579060206902842753046),(1434,37782916796576829731733536),(1435,12987016787981905764384),(1436,1612349146651058246),(1439,572004986129915935),(1440,14093884496543895789647),(1441,72543813890236556329541705),(1442,3468379744108309430294),(1443,14093884496544566927454),(1444,3468379737511440990233),(1446,105559626096665),(1448,3514697),(1449,1844845561750659186696),(1451,66497856833787026402869393),(1452,1657386790648406055),(1454,1787965337157812228),(1456,9076816018191838306482),(1457,1950141653927010324),(1458,1711436586065436741),(1459,9372067513853228646472),(1460,1040455223410835663),(1461,12987079838376688607257),(1463,99136086609449551411879961),(1464,1720444883154198590),(1465,12101573072442572193860),(1466,1783483730447679532),(1467,309519165702428384634585186336),(1468,1711436585126035539),(1471,34155733486834876428845064),(1475,1108009218089869510),(1476,2695449),(1477,900773256620154905),(1478,29319845686869884097691656),(1482,864776896871931929),(1483,13134644785966536564809),(1484,4990005140187978568627219251593241),(1486,262474118076930293647676858374),(1489,135254360244374),(1491,140204444221536),(1493,34155733495842075683880992),(1494,14093623317),(1496,869298643609600157),(1497,123314603042287727034376258),(1501,12101424440460393652249),(1502,21104030014092485154287791127778426921),(1503,4685981949314176983088),(1504,38388006967746293204910118),(1507,1612356293946564678),(1512,76775275948592059533041689),(1513,1657456611449118793),(1514,9372026932528314458153),(1515,4686022494356817879087),(1518,66497856797758229383905413),(1522,14765236371),(1523,136354945851492),(1524,28412966854740718129430536),(1526,1080969473349263401),(1527,1720444885033402430),(1528,10330613570575056158737),(1530,10330361346456203501573),(1531,10330568534579856220180),(1533,3023129),(1534,13208377720165357707305),(1536,421967749342159459622477478531062644752388),(1538,16644038719),(1539,1031445275376517253),(1540,12885942335),(1541,1148554259388358860),(1542,60450460408816211336028227),(1544,12986944721041146249247),(1545,136347965464671),(1546,1612345298024710185),(1547,140202431144134),(1550,14765670421),(1552,135254830145559),(1553,208915598762076),(1556,1711436584052031547),(1557,10920936402532599889945),(1558,9408965508355497582782),(1559,136345951674393),(1562,1950086129596571684),(1564,210023767433310),(1565,1071983720276877513),(1566,120960709066900),(1568,10367642179909597126688),(1569,14020088513049668231213),(1570,15385147566807593812028),(1572,14021128846212858257453),(1573,1333088032240345093),(1575,127008023060630),(1576,77078097884011393944461510),(1580,14508622630536774728974344),(1581,12885106711),(1584,114859316620751259287593005),(1585,1396143374825938969),(1587,9298167939327006572692),(1588,8043748802220925706402),(1591,3579060207449779937300),(1592,9408956502805040406663),(1593,136352327991337),(1594,1117025213370474697),(1596,24181209923189713613799432),(1597,136355616661630),(1598,4686035998005518393369),(1599,4686035998004511760409),(1600,139104865722574),(1604,34155733495824480477560849),(1605,279803768797938268057018507284),(1606,9076798001593969737874),(1607,38388006895682650913603616),(1608,38388006895682649101434911),(1611,2576128492271751832375075084115988),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,17614360255194815450199064448174727207),(1617,14508622639543973983731720),(1618,13577366650332836921392),(1619,37783433354953239218593817),(1620,12986944728737324933137),(1621,106389051217826614702506001),(1622,38388006967749042118557776),(1623,4990042279903893536822650238845076),(1625,1540298698834763798),(1626,13577312604388260708369),(1627,1121518367771648162),(1628,74357424376962982666748038),(1629,9187514494832574906515),(1630,13208377720165357969481),(1633,309514329740872988338164072470),(1635,1148554808607236246),(1639,12618036868861838041110),(1642,465523892125557326400555437718122614956036),(1643,463918595072901145),(1646,14765670469),(1647,14765711556),(1649,125908847050953),(1650,4685981949314176983048),(1653,121509860581509),(1655,4612122917624860639254),(1656,37783101264009320020279328),(1660,9224480049372071608498),(1661,14765670533),(1662,10330568523584135995417),(1663,169328817643540),(1664,12986944720490987782175),(1665,12987016787982039638033),(1666,3579082729299630088221),(1667,120959769223301),(1671,38388006895683748143300637),(1673,125908175888532),(1675,1139548160517439645),(1677,1108003719927685270),(1679,11363757328497979400217),(1681,139102650605716),(1682,14094540948),(1684,1148544913002610895),(1685,9150490364358582894632),(1688,1396185707030241305),(1689,125909182554260),(1690,135254830145734),(1691,1108007568553951367),(1692,122608030015634),(1694,136904097587335),(1695,28412044382406501225152534),(1701,1540282755445891091),(1705,139102650605721),(1710,125908846977172),(1714,8560221605838170685575),(1715,720660063086346249),(1716,549493036447744019),(1718,1135039063399170237),(1720,120960708747417),(1722,1121522215256924358),(1725,14020088508101261893661),(1728,9187514498681872695496),(1729,125908847091913),(1736,11363433064927097757716),(1738,14093884498192760496175),(1740,136354543149262),(1741,9408924972109151125670),(1742,314468809833471633322033012780),(1743,767560909431238121950898536470),(1744,38388006954232195318513696),(1747,1860038328989499417),(1749,105563586043937),(1750,60450977016729465528950809),(1752,15385147558008279416877),(1753,12027736547755672788998),(1754,188022797295635),(1755,31133418915280303409061913),(1757,12618036865013211799574),(1758,125908511432852),(1762,14094316844858177626215),(1763,14093884498193632993367),(1765,29319919442341872734969864),(1769,1031445275041407124),(1773,2941237),(1775,170430141087763),(1776,139652338819167),(1778,1116978477884252253),(1781,1040455223679312073),(1782,1720444884026613847),(1783,2576128491667288936085707345477676),(1784,124809335308436),(1785,1585320401457225760),(1786,1116979029519540358),(1788,252559716987521837668862312452),(1790,13208332681418627137543),(1794,178283314408939000453610389508),(1795,15369576611),(1796,13577312605487772540976),(1797,3209972179399069605907),(1798,262474421489161483201370275844),(1800,10200973336),(1801,572024229797994543),(1802,11363649242107862130708),(1803,1387164214124421140),(1805,262472305979671133941301526556),(1806,119687567288493311217205314),(1807,1067476821644779680),(1809,1396163717401845785),(1810,2535563670948496279326199803977774),(1811,1148550411634647206),(1812,10920927384338698674184),(1813,9076870068535266394247),(1815,1396172513494868009),(1816,309519165997544756919495245870),(1817,10957937993567776972841),(1820,12101528030949210136644),(1821,3726512548007251353608),(1822,1860038328989302809),(1823,13577366650333441073200),(1828,139103322169477),(1830,311994441502579288907440308268),(1831,279808000370424893023302664236),(1832,103374595022298938863853593),(1833,1711436585126060123),(1835,3468379719917845553172),(1836,119988322751631005075972102),(1837,1711436585125765173),(1839,14093884498193834369118),(1840,1612356293946564646),(1843,905332389907071057),(1844,12987016787982040137801),(1845,1585388571379499040),(1847,10920688686960707051525),(1848,10920981420936351916049),(1849,14462814841979846115358),(1852,14020097521898996146268),(1853,1720444882952626235),(1854,14610330271413866733609),(1857,1711436585126035507),(1858,1612349146650951721),(1859,7464832944337904382840132212473897),(1860,1035947774888738918),(1866,13134644792563807584292),(1868,70126147164360480325681288),(1872,76171182104311845520310405),(1873,34156213124710336557350944),(1874,136345952182359),(1875,1724939137335214118),(1876,12655038453846748413990),(1880,144295842390971137499199812168315419279364),(1883,34155954870289456265691158),(1884,136904633729126),(1885,3579082729299630088217),(1887,12654826762671814287367),(1890,70126184003803232857030790),(1892,38386973855493774584840214),(1893,10330568516987066195975),(1894,1135030266232430748),(1895,421971072473048145111569798481913846112278),(1897,51177428023221085351112044226535464966),(1898,16643710999),(1901,486445391383273513),(1902,963883583378350223),(1903,1085494517682479270),(1906,37783433305411991298613273),(1909,136345280520215),(1910,18135842811238431282331656),(1915,38387564200847577482436649),(1916,1396185707030372393),(1917,11363757328498919055401),(1919,38388006967745193223880735),(1920,1724926490199891999),(1923,136904097587398),(1925,108203546837467421943078953),(1927,4686022496006085001254),(1929,1080925489729904665),(1931,29319919473846178935914516),(1932,4686022496006085001257),(1938,2292174757820739162940198124306436),(1939,8117414157133615865989),(1940,127008962584740),(1941,67405252188283597323616392),(1942,13577312605488510771273),(1945,16711950460),(1946,262463237855265752723526688774),(1947,3800484171886341857302),(1948,106389051208812818512216095),(1951,1387141674538803220),(1954,1400689311288639550),(1955,10331293621817249603609),(1958,125908712800453),(1962,479138344104290253687573984152316280881156),(1964,139654687866904),(1967,16980336836),(1968,15237474527328594108447),(1969,11474338740137854574621),(1970,2213847997219260776468),(1972,10330613578272711319569),(1973,1117002668414541833),(1974,114859390407724804742627350),(1975,1265563178176503830),(1977,33853833920188962692194320),(1978,71946615422696261560994911438455848964),(1979,3210003713942310035476),(1980,463918595072925721),(1981,463918595274252313),(1987,12618036865012607639574),(1988,8486204919017993150497),(1989,12987016787980898795549),(1990,12986944719391476154397),(1991,1008876141962584151),(1992,8523538463),(1993,123153825923159),(1995,900773258164101192),(1996,8276094662233603991441753449431069),(1997,14093884491596093415511),(2000,15089733919008555704326),(2001,8449545644995675234440),(2002,1031448572972048548),(2005,8485894127208901099545),(2006,67704531880377345194516553),(2008,1044949476249731207),(2009,3468379728164182761491),(2011,12618036868861837647879),(2013,10330316308810393894920),(2015,136902620684360),(2016,72544035579977143990100055),(2017,136904231297120),(2018,4685981958111478079561),(2019,125909182669001),(2020,594257162724064806676216750104),(2023,2072702),(2024,1878069771338743868),(2029,1878060425154437188),(2032,4612122915423555657753),(2033,1261025489527685125),(2034,56630687506439),(2036,1148550411634647175),(2037,8449622215535994978509),(2040,623991300413729154540505931863),(2042,61146779985817524438604509915531132972),(2047,279805582297442755326731616278),(2055,77078245480485829578571931),(2056,76171182117838041391014084),(2057,56830176156968597781785874137180528665),(2060,12617996332615759814681),(2061,13577366650331427348521),(2063,8560194581489681236103),(2064,6003756666483628574841076931772422),(2067,29319661219451688064376857),(2068,1040449725516685447),(2070,846789374361613980964590247961),(2072,16711688244),(2073,131951932645510),(2076,4686035996356250951705),(2078,126035128867287808038314025),(2079,594271973283083419918869364882),(2080,140202431144086),(2082,631425590627289396237514752148),(2092,990902429477290097),(2094,37782916796576830470152224),(2095,3925312291963820732886496538083328540830539796),(2097,8412152194057900466201),(2107,14508622639543973983731729),(2109,139654687866920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a4152807300b9 0x1e5c3cd87290dfe 0x195c15f872b06aa 0x2ac417782ed1bbe) (w 0xce10c80311412 0x278c1a88525027d 0x234c26082190cf6 0x75c08187e680b7)) (q (w 0xca02ec0091b7a 0x4042019cfe50f46 0x21e4e285670b56 0x141c6cc83ad099d) (w 0x247e380df07c6 0x80a062c027070a 0x25bc2af86dd03a6 0xfc17640d38022))) (q (q (w 0x1f5c3e989eb0ffa 0x25c201fc5130976 0x108c1378113203e 0x18046b6827505ca) (w 0x35944b840db883e 0x320417284230226 0x19b406d81038d66 0x170c0fe81871f4a)) (q (w 0x36e0138009070a 0x12f41d8845300c5 0x39c089897107ce 0x35b4172842301d2) (w 0x241c28e070206 0x107c06284eb004e 0x1fd439c8f6880c7 0x114c238855510d2)))) (q (q (q (w 0x36c48d84eb01c2 0x3144d58037111a 0xeac7bc89c48207 0x266c08183e50726) (w 0xb8c3008dbd1902 0x241c280630402 0x246c0138037111a 0x2bc2031c41f01b6)) (q (w 0x3de2081c66d05b6 0x1d8443441118726 0xf9422984710aaa 0x26ac2758c810222) (w 0x18ac063411593b6 0xd5c1b183610d96 0x47c05586f30df2 0x39c4434847108ea))) (q (q (w 0x104c2aa87f50ece 0x276c4d584eb08a6 0x2ac08883e48157 0x27146de899b022a) (w 0x79c102820105c6 0x160c32f86650ace 0x381c08180630af6 0xdc4468009070a)) (q (w 0x246c062802701c2 0x181c6d0406381b6 0x280c72840ab8a3a 0x153c3fa87e913d6) (w 0x31e4d58ea509d6 0xc43a3851f0065 0x25bc10c8fe50252 0xc6446891b139e))))) (q (q (q (q (w 0x36c48d80e1018d 0x31401b888d138a 0x16ac1718dbd1336 0x3a944d5403380c6) (w 0x9dc7b48868818f 0x18041b6873708d6 0x19b417685810f1a 0x11d428682e5056e)) (q (w 0x278c07381c30da2 0x86409487a31162 0x276c1c2830b0062 0x38401b888d0012) (w 0x246c06289ab004e 0x18c2d589c501b6 0x11c02d40338066 0x123c02e83b101ce))) (q (q (w 0x2714019899b1b7a 0x36c48d80630b56 0x276c1e180c51356 0xce01b888d0012) (w 0x27144a882f30061 0x39c17188b11e52 0x360c4cd803701c2 0x11e00489db0066)) (q (w 0x266c07080370061 0x276c4e280331b06 0x396473e40318012 0x377c11b8239057e) (w 0x4a410c81e705da 0xc2c0e182e51fca 0x1cbc39a8a090ec6 0x271444689cf12de)))) (q (q (q (w 0x3a945a2405b9236 0x53c7f180fb0582 0x12144b781290432 0xc4458805b1d96) (w 0x3846c1899b138a 0x276c48d8037111a 0x11c6e9866f0012 0x110401e40318066)) (q (w 0xecc71583e51d32 0xe1470385ab081a 0x16e24986610012 0x16c01881fd1f49) (w 0xe140238dd31be2 0xfa018c033004e 0x271406981290432 0x246c01e85f90616))) (q (q (w 0xe4c1e483ad0b02 0x121433582e30b86 0x357403083e3096e 0x26ac7e380df19c6) (w 0xcc6c1899b0062 0x244ed83851c0e 0xc60138037111a 0x73436e85411c3d)) (q (w 0xe41e0841912a2 0xd8c4a8403387e6 0xcc01e84450abe 0xdc6718d5d0cd6) (w 0x16ac1f180110062 0x3f1c06f83eb0b86 0xe1401380091356 0x86c10a885a8067)))))) (q (q (q (q (q (w 0x201442285910e2a 0x181c341883b0d4a 0x1b744f140398656 0x3cc4a88039007f) (w 0x142428388b113c2 0x271448d803309d6 0xf8c2d585c30726 0x26ac7e380df07d6)) (q (w 0x25bc00489db070a 0x9c4e78037111a 0x45c02840338062 0xe633d83c315ca) (w 0x1aa43528633178d 0x36440f680a0808f 0x11c42287151a3e 0x234c0b28bb30e3a))) (q (q (w 0x302c49885510806 0x60440280390a26 0x266c16c8743030a 0xa543f5873120be) (w 0x246c4b789cf01e6 0xf8c60b80668073 0xebc01c89c4808f 0x417c4cd80470726)) (q (w 0x150c4e7896f1236 0x1fac398817509d6 0xe64f080f3052a 0xec41f5824b070d) (w 0xdc1c28dbd0cf6 0x7a028c5c3004e 0x144023401f863a 0xe1401c801f1336)))) (q (q (q (w 0x22344b7800913b6 0x9c07089cf006e 0x278401985430062 0x330a00fc17509d6) (w 0x22344f081291d4a 0x266c0708033006e 0x7c458847504da 0x3e8200fc4eb0012)) (q (w 0x22201cc5ff1d96 0x25bc01c83f1090e 0x404a023c427139e 0x271446980518a52) (w 0x246c2e18b0b0ace 0xc44e78385008e 0x1fa450187f50e72 0xcc136899b0136))) (q (q (w 0x2401b888d01c2 0xa9c13b8868808f 0x1944044405b8542 0x284402385e70d42) (w 0x9b44cd809b0fd6 0xcac45884750a1a 0x276c01b888d003e 0xc44f080330012)) (q (w 0xeac20e401f89d6 0x14943c840478012 0xf8c02d845311a6 0x266c6de83a9031e) (w 0x11c4e286070156 0x3844ed83851236 0x27840198031004e 0x11d400f89e309d6))))) (q (q (q (q (w 0xea41f340478012 0x159c4e280ab1336 0x3844ed83851616 0x13ac4f08033004e) (w 0x2423a801f13c6 0x11c4a8405b8a1a 0x397a023c05b0b86 0x20e451c80871826)) (q (w 0x278c02388b1159a 0x244ed8385003e 0x7e4f080330062 0x3a9450b865114d9) (w 0x3c92023c39313c2 0x147c4fe859300de 0xe4479405b8246 0x382c02d88d280c3))) (q (q (w 0x7408781ff1236 0x13b44588a510fce 0xe4c1d9804709ee 0x15ec0f38e990bbe) (w 0x159c2d58f291616 0x3844e7896f070a 0x278400489db004e 0x7c6c1899b0062)) (q (w 0x11e01b888d0066 0x280c5588b390965 0x18e28d86090742 0x1cdc5378fe31ea9) (w 0x43c750891a80cf 0x41d1897100b6 0x27144e7896f008a 0x2784469812319de)))) (q (q (q (w 0x2234019800913b6 0x360c4cd8047006e 0x600f8a5101c2 0x27e42c980211e49) (w 0x8628f812313fa 0x13cc2f38b791d75 0x3f8c7b782d280b7 0x8402d8e0d01ea)) (q (w 0x22c400080671086 0x27144e7896f1a3e 0x234c0918cef0a3e 0x382c023800913b6) (w 0x278401b888d0066 0xc400f8d831336 0x3edc033408781c2 0x1de43c08a0300cf))) (q (q (w 0x244ed8e0b010e 0x278407089cf12de 0x48c02389c50062 0x234c28f8037111a) (w 0x7c6c1899b0066 0x19e3ea8066810f 0xe8c0008de50d31 0x11c4e289e101c2)) (q (w 0x147c01b888d0246 0x360c4cd803311a6 0x114c7d14001803e 0x3d40f68c6f1236) (w 0x40108b5d0726 0x19c421805b0f7e 0xc401389cf12de 0x48c75b8cef0a3e))))))) (q (q (q (q (q (q (w 0x276c4f080e111a6 0x7c6c1899b0012 0x271401b888d0066 0x3847d98087008e) (w 0x147c01b888d0062 0x360c4cd803311a6 0x284c02d4001803e 0x27e200fc51f1be6)) (q (w 0x114c78b402181ea 0x38401083931f46 0xc401980f5004e 0x22347758037111a) (w 0x39ec4f14021806e 0x254451c824f0da2 0x316439782a3054a 0x1cc0f68eed0e02))) (q (q (w 0x273c0ba80211236 0x276c07a869d01c2 0x223400080310012 0x1dcc7cc4021806e) (w 0xc8415187f5008f 0x3bb462c8739064e 0x246c03981ed17ea 0x223407a89cf12de)) (q (w 0x19445a38a6080b7 0x114c7d183930966 0x280c51c87f50aa6 0x9c070872f0e72) (w 0x271400489db0066 0x2234000803103b2 0x22c402d8f47006e 0xc4019888d0042)))) (q (q (q (w 0xdc00489db01c2 0x153c3a081808043 0xcc752802080b7 0xea41f68a368043) (w 0x36f46c18c810a1e 0xe1400e80211336 0x40188027006e 0x19045fd814a8043)) (q (w 0x181c03c82a7022e 0x271448d88690986 0x170c2298471087e 0x278c1f383e30b56) (w 0x3a4640826d0752 0x276c1c28dbd1b06 0x38401b888d0012 0x26a013c001004e))) (q (q (w 0x3cc0a787390fea 0x266c275850f1162 0xc40198001004e 0x19e01b888d01c2) (w 0x28e4501851d14f1 0x21446f6813080f3 0x29ac3f487d51be6 0x1474303814d096a)) (q (w 0x38467e40879d6e 0x266c01b888d0062 0x21a044c72f004e 0x11643ef84871dd6) (w 0x278c28e854f0aa6 0x1fa44a880890da2 0x1a7407089cf12de 0x271400489db0066))))) (q (q (q (q (w 0x2234000803103b2 0x21e013899b006e 0x22628e86070299 0x117c6e980e918dd) (w 0x352c25a8e0d090a 0x297c469851f13fe 0xcc01089cf00ce 0x7644e2800913b6)) (q (w 0x280c013899b0002 0xdc4468031010e 0x2234013899b1dd6 0x14941a54021806e) (w 0xce09189f8804f 0x3982033cb591cc1 0x24ba043c0a90506 0x371449c409b8036))) (q (q (w 0x3d92050c6070ca2 0x20dc4cd40a9863e 0x2624667899a8157 0x21ec00d8e88818b) (w 0x36e299887a81a7 0x2622070c3471465 0x2832081c1391502 0x4460da812106a2)) (q (w 0x2ab208acbad0d49 0x37f208fc7531a02 0xaf40f682551442 0xb4416b86570576) (w 0x46c09286fa8263 0x3d40398eec824b 0x4fe240830480e7 0xf8a0a6caff0d7d)))) (q (q (q (w 0x25c20b9c41b082a 0xbc20bfc1370272 0x55a0c3c8cb0432 0x1a0c46988b109ee) (w 0x62e01089b882af 0x4ee3a1813b0301 0x181c72f87891d09 0x67629281a4831f)) (q (w 0x69637786d7135d 0x4de00d81371975 0x2aa4508811519fd 0x6ae1c78ae0822b) (w 0xd601a88970609 0x1aa2069cfeb01a5 0x4ea0d9c32b09ee 0x4ee3bc87811412))) (q (q (w 0x31a20e7c1330e8d 0xec4247896702b2 0x137c209800e82b3 0x66c0c9827701a2) (w 0x64e051835f06c2 0x13a0e9cf451461 0xc120ebc5390a76 0x11ec06f41d985fe)) (q (w 0x77e00d8eb881bf 0x24120fec01b1b01 0x19ec19841ff87e6 0x80e004892a8403) (w 0x393210dc1c11549 0x184c5eb42278ba2 0x91e1b3868c848b 0x7aa043c287010d)))))) (q (q (q (q (q (w 0x19e425441eb8c1e 0x956276905c8497 0x76a00fc1b5003d 0x178c07c41db83da) (w 0x97e81e87c681f3 0xc12130c5c70609 0xac4182426f855e 0x9d62e5830484e7)) (q (w 0xc12141c5bd0609 0xacc18242858b6e 0x22e0458304852f 0xc12049c0930609) (w 0x8b411542498492 0x8a611682288457 0x81a105c22d0415 0x8b42e64207845a))) (q (q (w 0xabe1168308853f 0xc1a0c1c22d0305 0x46c002422d845a 0x15fc13d8206800b) (w 0xdc4a0411b8af6 0x3142158c94704f7 0xa6411442b38cf2 0x1f9c37687c88453)) (q (w 0x8e46248f728533 0xa644b84239847a 0xaee7bd813e847b 0x1541cd828f1bf1) (w 0x54401182d2857b 0x1b7c4a9402381ea 0x22141808948857f 0x5f406142c98036)))) (q (q (q (w 0x2c3c4f0417d837a 0x2d720dec4eb0a1e 0x326c10b80d50006 0x39ec174831116e2) (w 0x1794306824f061e 0x190c70480f91df2 0x30c0db8ca514c6 0x6f40cd809d0182)) (q (w 0x3854074817d1162 0x282451c8725104a 0x1d9c18f8aa90ff6 0x38ec3af875d0eca) (w 0x25bc4e782a71c52 0x7bc232807d0572 0x23ec49b89888007 0x3ce204ec3fb07e6))) (q (q (w 0xe6c80c40c188b2 0x36a061c9891336 0x3c11e40d58a6a 0x332007c019002a) (w 0x21f200ac0d100ae 0x178412f40198e2e 0x17e02f894880af 0x110443984cd0479)) (q (w 0x30ec2d585670c4e 0x341a066c3af0cfa 0x140c55d40d199d6 0x36e13680d1182e) (w 0xe0c12882070b01 0x2ea07cc29f0456 0x160423c820704a2 0x2ee0b9838307c6))))) (q (q (q (q (w 0x22e049808b0479 0x25120bec1d91289 0x2b7c4d541bda062 0x14341c584aa840f) (w 0x21144098c148457 0x93e3bc87151562 0x181432b80531859 0x28245588e85182a)) (q (w 0x1645d140538432 0x33ec1f640598762 0x28e4050882684a3 0xe4c0c440a19562) (w 0x97e01d88c88313 0x33214fc01b1346 0x19ac08d40cd91b6 0xb2e2478cb88237))) (q (q (w 0x3a9a16bc4531ae9 0x268a16dca1f0c0e 0x3f0c4d542e19686 0x38fc1468b2e85c7) (w 0x1ca4739428d8546 0x17846308e5b05d3 0xbce1918f3e85e3 0x89e80d82270c75)) (q (w 0x128a17eca23089d 0x46e2df83850236 0xbfe2f681f30ae1 0x28442b882cd0d4d) (w 0xb3632a86510ff6 0x73a181cf4d1879 0x3dec4e343058a3e 0x352c15e84b8860f)))) (q (q (q (w 0x121c2338cd4857b 0x13a184c9e70cb2 0x5406780a7016e 0x13cc34f8ff4802b) (w 0x1164608404f89da 0x68428c8168814f 0x6d444740b7834e 0x6ec7c540cf91aa)) (q (w 0x69e17188808343 0xd3409a8db51bf1 0x199c1c980528617 0x45c33d84c50986) (w 0x71452c4053841a 0x23e0478192838b 0x4360868bdd05c9 0x7e20c9c2c316c1))) (q (q (w 0x312c09281470ea2 0x389c7f48228824b 0x8a615c8efa828f 0x30a2161c2f51105) (w 0xb0c4a3430f8646 0x75c0ac8d348587 0x5660e0867b12ce 0x8f20e0c33f009d)) (q (w 0x3600b800d0026 0x31a2009c1cb0c69 0x34406d8a7b155e 0x301a00bc00d04da) (w 0x11d42524311821e 0xc760908fba8637 0x3492198c1070389 0x4c2085c48f0216)))))))) (q (q (q (q (q (q (q (w 0xbcc231901b009e 0x129416283ec809f 0xf8414e80930826 0x123c1d78c4f07ce) (w 0xa14049c00d0702 0xa0e14189b88263 0xe4c3fa8b631745 0xa762318bab0aa6)) (q (w 0x260430382211189 0x3fc814823c858b 0x2a1c43d40ff891e 0x31c440e80db03ea) (w 0x1bda0fac00d091e 0x21ea19dc38103ae 0x75a0ffc89b03fe 0xae454a434b8da6))) (q (q (w 0x12921aec9bd06ab 0x31f445f425184a2 0x25144a9887906c7 0x11f21b3c6df0dda) (w 0x2c045a0436d8432 0xbcc1698a990732 0x1a0c70982190572 0x88445f42298452)) (q (w 0x253c4a4836f8c0e 0x1b8c00d894510f2 0x6d4645437186ce 0x31f446843758a4a) (w 0xdb4114437993ba 0x33c46784f309da 0x33e4af8c8b06ea 0x2332114cdad1315)))) (q (q (q (w 0xde41148375019e 0x33e28984eb1b06 0x26da1b6cc7d1199 0x232a134c9c304d2) (w 0x181c15c8221152a 0x271c57189b086eb 0x6c067826906ea 0x3a466f8377196e)) (q (w 0x33e00684eb153e 0x201c19f804f10f9 0x21344278d830e2a 0x8bc72f888310a6) (w 0x2214443888f1116 0xdc400d80cf12be 0x3a465b851306ce 0x13e00684eb153e))) (q (q (w 0x26b4067c29f1351 0xd9c1b8804f1102 0xd9c1b88a8903b2 0xa7e19483a4809f) (w 0x53c34f8fdb0e61 0x3d344a381211eca 0x14e429d837701d2 0x337c54f8b4d117e)) (q (w 0x25544a98949196e 0xd9e006801b09d6 0xa721aec35d1391 0x235c4ef898d036a) (w 0x19dc6c1838b0696 0x337c1bb8cb70a26 0xa760068a9f01d2 0x1bb414e86d706b9))))) (q (q (q (q (w 0x337c54f837701d2 0x1cd21a5c01b09d6 0x3d940a783230382 0xd9c1a581d88383) (w 0x3d341aa88828697 0x14e429d837701d2 0x32dc66f8a9f03b2 0xd2c44288791122)) (q (w 0x13c00d84eb1f9e 0x81c4d7434b801a 0x234a027c04f0696 0xdf2088c0f30222) (w 0xc94469434b93d6 0x2aa4345826a864b 0x8843c381d30c1e 0xae4698812106a2))) (q (q (w 0x234c2928a9f01d2 0x5d434e89cf09d6 0x74e4d586e713b6 0xb42017c02f06fd) (w 0x1e1c69f8aa902ee 0xae4698812106a2 0x234c292826b81e6 0x74c45889ab0376)) (q (w 0x1a74531804f111a 0x278463e88d283a7 0x26ac44681d306ab 0x3dac6e5435d809e) (w 0x6621b3c98910d2 0x6520ccc33d0396 0x3c9c05183331a72 0x2e087800b0396)))) (q (q (q (w 0x3c9a051c44d1e55 0x3dac7d081cb0152 0x132c1c9871300e2 0xf0c446896f03ca) (w 0x148c1f887bf0232 0x744b789cf0a26 0x276c683898908c6 0x7644688d3036a)) (q (w 0x10a415480bf06cd 0x31243938a990eea 0xcfc72d8ca5050e 0x1fac3f787fb1422) (w 0x6d400e881f0aa6 0x25bc4e7895111a6 0x278c27684f3111a 0x118c4dc85e106ba))) (q (q (w 0xc44683898913b6 0x74c4f084f71162 0x76275804f1356 0xdfc01780f505a5) (w 0x1d43988c791552 0x7dc539402f851e 0x3d940a783290e62 0xdfc63c80711f42)) (q (w 0x25bc09082b9005e 0x26ac46981b513c2 0x1da43aa87a10ad6 0x273c29187bb07e2) (w 0x276c23188d312de 0x57c0d1402f9356 0x4c34a84e9015a 0xe2c2138c0b10f6)))))) (q (q (q (q (q (w 0x9bc7d08c3d07e2 0x21a4036807101d2 0x1d2c5f88153029e 0xbc2a987f50e72) (w 0x123c458896f139e 0xf0c4698121036a 0xbe4d589db08c6 0x329431d8287023d)) (q (w 0xcfc3fa8c611cb6 0x1cd439c8aa91422 0x1d62f084630e62 0x28440d18e5b02d1) (w 0x1fd43f580ad0e96 0x109c29180a70026 0x3e8400383f10e7a 0x1b403880ed04de))) (q (q (w 0x2fc40a9814f10d2 0x26e42f082dd00ea 0x25bc4e783c3005e 0x6d44f089db1162) (w 0x234c09082b91356 0xf8c22981c08027 0x271469580e909b6 0x4c45578a870702)) (q (w 0x9b406d89b910f6 0x4c4c48001002e 0x13b4279896f09d6 0x223409081b513b6) (w 0xd744f1801d11a6 0x74c4f084f71162 0x3402789511356 0xc8c1a68a988027)))) (q (q (q (w 0xfc47d08f65141a 0xca47b2401d8242 0x4841f8801d1f42 0x278c36d8012803b) (w 0xabc027895106ba 0xec4694013809e 0x944416802f938a 0x123c44684eb19f6)) (q (w 0x4c4a886e913c2 0x14d412d404f801a 0x6b413540718a66 0x2234027851311a6) (w 0xba027c9db1162 0x12948198d370cfa 0x13ac017c48f13b6 0x1d64a886e913c2))) (q (q (w 0x1d4289903911a5 0x13c4a886e913c2 0x1b7400989e3111a 0x26e2027c01312a2) (w 0x2a61958075912e 0x2b63b187b5035d 0x4c4a886f1009d 0x13a087c1d9009f)) (q (w 0x22fa098c0131e66 0x253c098803b8076 0x43c4aa88791292 0x4c02786d50036) (w 0x4c377804e821f 0x5a60068cb68263 0x144c038822f128d 0x252436a8955196e))))) (q (q (q (q (w 0x3ccc0cac00d0036 0x13c0878131129e 0x13c37584eb0026 0x254405a80138026) (w 0x2d6292882a809f 0x3fc4e288d314c6 0x13ac24784a519f6 0x26ac02789db0026)) (q (w 0x22c2087c9e10dce 0x26ac08784f71ae2 0x3a12087c01309d6 0xd2435189db03d6) (w 0x130c71786f10726 0x1c45048ab1108a 0x33fc4dc87790e2a 0x27144f18683004a))) (q (q (w 0x42407f817f0dba 0x13c4af84eb01d2 0x1ba44f084f10656 0x129408789510026) (w 0x35c2012c4eb091e 0x4c01288b109d6 0x13e0098a53004b 0x22fc37380b5129d)) (q (w 0x13dc4a986cd12aa 0x25140a182c9113a 0x13c00980250602 0x13e00984eb1ae2) (w 0x253c03484eb0329 0x1bac52983010a86 0x43e604822280d3 0x1a402741318c0e)))) (q (q (q (w 0x234a009c013004a 0x2a62012c6070442 0xcfc65e8e4f00ce 0x1a1434385e91562) (w 0x2cd43f487ef0c9e 0x118c59b8cf1162e 0x13e4b789cf1312 0x2714368802513c5)) (q (w 0x4444f1402593b6 0x223445889ab0da2 0x26242f0818a80cf 0x1fac4228b370366) (w 0x6ec67f883b0e2a 0x19c4f0832b01e6 0x26ac44680131162 0x944d5406793b6))) (q (q (w 0x2cdc1a587f4804b 0x1b444f189db0026 0x181411040699312 0x416446980650b3e) (w 0x1a46278285075e 0x143c4ed8025185e 0x22344d586d113c6 0x26ac1aa802580ce)) (q (w 0x8746314065911a 0x3d407689eb1802 0xc8c19489170fea 0x26240278463166e) (w 0x48415c896f139e 0x34ac733891680d3 0x2a1c1c08aaf01d2 0x5c06d80d110f6))))))) (q (q (q (q (q (q (w 0x234c0908069103a 0x3424789db0026 0x3461568ff480d3 0x19c4e28c2f00d1) (w 0x22344d5802513c2 0x2da034c06513c6 0x2dd41a682ef0516 0x54c187844f0e76)) (q (w 0x1ce43a58a111b62 0x1fd43f580ed13d6 0xae42318b37122e 0x24c60540b78242) (w 0x26243c9828501b6 0x273c00988d3016e 0x22340ba89db12de 0x1a461789e3001a))) (q (q (w 0x2784033888d00ca 0x1b9c012c9ab004a 0x19e5688cfe80cb 0x1a62868503001d) (w 0x24e191832916e9 0x9b406d850d001d 0x31ea05bc00d03ea 0x36e44688d318fa)) (q (w 0x1944f080251356 0x24cc225402592a2 0x1fd414f82f30d42 0x1ce45548a110ec6) (w 0x145c29087310e6a 0x1a0c03f89ef02aa 0x96157802480cb 0x464049835313e1)))) (q (q (q (w 0x1fa439c8a390686 0x14945b58c910fea 0x19a088c1b501ea 0x3cc00989e30d06) (w 0x1ba44f0832b111a 0x9445886dd004a 0xbe038802e8317 0x26e473c834b1089)) (q (w 0x94284888d005e 0x1ba44f0801313b6 0x9401f818b004a 0x341ab402f92a2) (w 0x65600682628317 0xcd20d1c00d0d2d 0x345d841af801a 0x74e00683728383))) (q (q (w 0xf220f2c00d1125 0x3449141eb801a 0x7de0068b0883eb 0x12f206ec00d01b9) (w 0x3453d4221801a 0x2544378802e801b 0xbe38f8025804a 0xad40fac1f50479)) (q (w 0x346c262830d0a7e 0x94633e848f091a 0x9440d88ab70aa1 0x14941a880b5138a) (w 0x118c012801311a6 0x276c4d586b71312 0x1c5461a8ed284a3 0x154451387f5025e))))) (q (q (q (q (w 0x234c0d8852506a2 0x25bc4e780130572 0x7bc4ed898908c6 0x298c4d582511372) (w 0x4be458869d005e 0xb2c100890102fd 0x4112128c67b091e 0x67207fc17f01fe)) (q (w 0x118c4f088d30362 0x67645889ab1312 0x34dc07485130191 0x4c100825118ce) (w 0x123c33d89e10656 0x26ac01288d30362 0x4240d540c99162 0x123c06480ff0213))) (q (q (w 0x118c45880a9004a 0x278c4c489ab13c2 0x276c097802f033a 0x2a846ed8e148153) (w 0x12404040c98572 0x8647b18e33041a 0x50c06480ef01ee 0x5fc53a89c503de)) (q (w 0x5643ce89b913c6 0xf0c4ed848f0042 0x22c4054802f004a 0x166401b89b88093) (w 0x276c01288b1005e 0x126054804913c2 0x278a040c53b0139 0x2764e286dd058e)))) (q (q (q (w 0x42469980d50435 0xcac0128cff01d2 0x1a944dc88450e2a 0x1b744f18683112e) (w 0x2784195802f013a 0x276c00989510dd2 0x1b9c024c8b10092 0x2b3440a8838813b)) (q (w 0x26ac458809d13c2 0x3a409d8cfe8153 0x804247801318ce 0x12436789e10656) (w 0x22c44d588d30362 0x278c4e2802f0432 0x4240fa40a98152 0x326247902903fe))) (q (q (w 0x26e40f78add18f5 0x12445880250192 0x2744f082b91356 0x1bc44a880a9005e) (w 0x38ba04ec04912a2 0x244dc8f63180a 0x278c04e80491162 0x19a2054c02f138a)) (q (w 0x5c40bd8347100a 0xcac2f585ed1c5e 0x234c4f08edb1ec6 0x22c400486cf1372) (w 0xae404e83c30092 0x1264e2802f0152 0xda4247879d12e1 0x9404e804911b6)))))) (q (q (q (q (q (w 0x19ac63a81e08093 0x2761598d9b182e 0x2a60128d530091 0x35601780b511a5) (w 0x278c4ed89ab138a 0x5fc0d589b881ff 0x123c4f08caf0bb2 0x19ec4e286d1020e)) (q (w 0xbc0128049038e 0x3fe07f89db12a2 0x2784097cb0311a5 0xae44e282191aa6) (w 0x31ec0178049004a 0x3fe4d580ff12a2 0x3564ed80d513c5 0x26aa09dcd5313c1))) (q (q (w 0x4ec01240d581aa 0x3e452e417b8092 0x5cc263866b0176 0x56c00681030f56) (w 0xbc33d80fd1bea 0x21ec02481c70122 0x271406a80812082 0x3601280ff0786)) (q (w 0x28d43b2851314e1 0x40fc03684970476 0xa9c234800d02ba 0x276c00980bf036e) (w 0x12410c88d3038e 0x3fc06a802f004a 0xffa006c9c51356 0x34434809501ba)))) (q (q (q (w 0x204820887b0706 0x35401283c30092 0x38c2006c9c501fe 0x30413f85510a32) (w 0x6dc1538469196a 0x20404788688103 0x284419f8a6f061e 0x37d43c3878b0f1a)) (q (w 0x45c09c817f041a 0x4c2ec89b9001a 0x234c0e389db12de 0x94024895102f6) (w 0x271407f89ab005e 0x278c097817a801b 0xbc10c82b91356 0x3fc02480b7138a))) (q (q (w 0x14246b8400d801a 0x94024800d0103 0x23e3118194801b 0x2464f18d290635) (w 0x45c0e48d1b10f5 0x27ac4dc82eb0456 0xd4429288531dfe 0x234c048848f141e)) (q (w 0x354c083848f13c2 0x12401280130572 0x276c4d5800d0cfa 0x1fbc30280ac8123) (w 0x45c6b38238812b 0x1fec50882eb1566 0x212c4f587670e2a 0x283c1a8846510a6))))) (q (q (q (q (w 0x278c15c81ef1656 0x41c06489b90db6 0x18c400689cf0026 0x27840128049038e) (w 0x24446989510152 0x2a64c489ab005e 0x2a401280810091 0x1fec4298ab48103)) (q (w 0x2a6175878713d6 0x7bc18989631c2d 0x7bc5678e94815b 0x33434189b90526) (w 0x1ba436e89e113c6 0xddc01789db0026 0x2446f580df09a6 0x2460408025001a))) (q (q (w 0xbe048822d005d 0x3b7c4f5897309c1 0x2c0c507821110a6 0x4ec1a883af0cfa) (w 0x234c02489e30572 0x94040800d005e 0xebc04e40499356 0x2bdc4b840918b62)) (q (w 0x2440248deb107a 0x236c1d7802f0b62 0x36012800d0102 0x9fc151821515ad) (w 0x854043823a804b 0x1260ec800c805f 0xe4c1868cdd16e5 0x45c5798ba31a36)))) (q (q (q (w 0x118c59b89170fda 0x19dc0098b4d091e 0x348c44e4081801a 0x12404080e901e6) (w 0x150c37b8049129e 0x12443c40818092 0x1b3400640818102 0x2d6404940818102)) (q (w 0xcfc5ae82ed0056 0x3d44f587151b62 0x1fd43f587ef01da 0x2d3459b821f122e) (w 0x252c4a982b918b6 0x15ac4a4895f08c6 0x3400981d90036 0x2e5c068402b8102))) (q (q (w 0xca43fd8a11067e 0x2ddc3f587ef0646 0x17842b18463166e 0x25244a98947169a) (w 0xac024801b127a 0xae040800d0026 0xac024c1d9129d 0x1532015ca77001a)) (q (w 0x1ed43fa8b6f0312 0x20623187350e72 0x19dc2478b4d1515 0x253a043c6e308c6) (w 0x1532043c0870dc6 0xe4c2898b6f15f6 0x118c33b8ba311f2 0x27ac10688cc8123))))))))) (q (q (q (q (q (q (q (q (w 0x129c1bb8bbb0f72 0x24408b815101d2 0x6c0408a8b036a 0x123c231807f0cee) (w 0x25ac78980648103 0x44446840659396 0x1964e5896b00ca 0x1cbc2898a0900a5)) (q (w 0x270c03f815513de 0xd0a029cf130036 0xe4c08b83cf1712 0xddc7a68a01198e) (w 0x3c4c02980e9094e 0x6c03289df0402 0x14e24789dd00fe 0x19600d826913bd))) (q (q (w 0x14c03286d7129d 0x21c2029c0870102 0x1b8c0c14065816a 0x6c03288848103) (w 0x14c44580659122 0x4c01580530eda 0x6c162402b801a 0xac43e800d130e)) (q (w 0x21e366898c80a7 0x14e015800d00a6 0x1b5c43e82291319 0x3401580531282) (w 0x340ec8a4a8057 0xec4aa40538056 0x764048c05f0077 0x39e41e28cac8127)))) (q (q (q (w 0x26b204ec6070bc2 0x76443c40938126 0x24e0248093016f 0x24c00681d9174d) (w 0x14e006802b00a6 0x3924283807103ed 0x26b406789ae8127 0x141400740bb8102)) (q (w 0x32038c53500e2 0x2444a740bf8dde 0x2044d680bb017e 0x246029800d0056) (w 0x1a9442289eb0419 0x21bc4d6832b0d06 0x23e42848507022e 0x2214440807102d2))) (q (q (w 0x2744d640718036 0x26c03888830dc2 0x221444588811122 0x14c01580130122) (w 0x25f2029c00d0036 0x34015805300ee 0x1b54015820700a7 0x32015c00d00a6)) (q (w 0x33fa029c02b14a6 0x43c4a44071849e 0xc0400d89490c0e 0xac029830112aa) (w 0xc044a74077801a 0x3401580770123 0x41c55c807080ef 0x2e8c692839301d2))))) (q (q (q (q (w 0xa6469e813903ae 0xc0433b848f0212 0x1b344a985d9128e 0xc0400d8949026e) (w 0xac00980770122 0x2512015c053001a 0x21e44aa894906de 0x20e2029c01b03b2)) (q (w 0x1a0c2b18e790142 0x220c63e88ca80e3 0x14a038c2b900e2 0x14e006802b0022) (w 0xac03bc3c301ad 0x304174405380a6 0x6cc6bd82891c62 0x1fac42282eb05da))) (q (q (w 0x1c5434286870f0e 0x22745238acb052a 0x360c5a680e908ea 0x252c4af82b91b7a) (w 0x296c0d9409b98b6 0xcec25140a1948e 0x227400b84751e0e 0x26c4a385e10142)) (q (w 0x76453b894512a6 0x1adc009826d091e 0xac02986cd0daa 0x7644a782b9001a) (w 0x1b8c4a44017801a 0x8342898c2080a7 0x235204dca091112 0x279400d89c7016a)))) (q (q (q (w 0x341e180d70102 0x3452780170056 0x2ee1b689c88103 0x179c1cc8c9911dd) (w 0x308c35082d30ee2 0x384c41c87790692 0x1a0c04d82230f06 0x8644af82b90c0e)) (q (w 0x40cc4968fb08137 0x28445a80bf88ea 0x36f41c285830bbe 0x2d9c4de8209053a) (w 0x6c05d85d90136 0x35c15c83c30cee 0x1c44de409b8786 0x6c6de80bb0bb2))) (q (q (w 0x4c04d80e90cee 0xac1e180d7001a 0x340328081002e 0x5c01583c301ae) (w 0x268c12f89ae80cb 0x60a038c01b0022 0x1c406b409b8dde 0x26c44040718786)) (q (w 0x34040806500e2 0x2fa032c02b002e 0x360c1c28dbd0b7e 0x464037814a80e3) (w 0x39f454c809f16ba 0x393a037c2a3054a 0x177c321863d08be 0x2060f381e90b06)))))) (q (q (q (q (q (w 0x194c10a8e310141 0x1bc0408ad3046e 0x6040b1816502c2 0x206c3a180c11582) (w 0xb64398875f0fd6 0x227455c88bf052a 0x36f41c2807101d2 0x252c49e85bf169a)) (q (w 0x1adc0ef8a550dae 0x2352037c3c301ae 0xae410c83c718c6 0x1c600d89c71376) (w 0x3072040c6d7128d 0x176445580ad08ea 0x1c404085e10b32 0x35c00d826d091e))) (q (q (w 0x1be03781590786 0x1db4037801115bd 0xac009801700ca 0x4c406b4013801a) (w 0x50c16489550786 0x9ea00bc30114a6 0x2952032c3010786 0x5c03289470bb2)) (q (w 0x50c1e180d70592 0xac0098a530602 0x1b7c44a4013801a 0x29dc1b18954802f) (w 0x34009801703b2 0x6c0ec8948802f 0x19637589448057 0x34009801703b2)))) (q (q (q (w 0x5e009800d0da6 0x60c00986ed0019 0x94c0c14017802e 0x86458182be80df) (w 0x22fc00d89490572 0x1c6180895514a6 0x1b4c038830100c9 0x360068013002e)) (q (w 0x1de42f484351b39 0x13e4523813d071a 0xae434180f309e2 0x3405540138656) (w 0x118c81388d2802f 0x102c20389f680cb 0x388c5808bee80e3 0x1c620780708103))) (q (q (w 0x37bc6ce860f0101 0x20619483230a5a 0x5c04dc6d113c1 0x113c212409f92a2) (w 0x3ddc1f880ed1f42 0x118c2a38b311c3a 0x273c4b780a18252 0x344cd898913b6)) (q (w 0x2b636e89aa8157 0x32c70e40ab8156 0x13cc05640bb8a8e 0xaf2055c0ab017f) (w 0x38f419f873704fa 0x1dfc3c08a091406 0x4a467f838d0ef2 0x4d45028b728183))))) (q (q (q (q (w 0x52404640c9873a 0x3247d083f11662 0x30407484ab06ee 0x273c4b784630252) (w 0x2234275898913b6 0x3d92064c00d1336 0x266c09480f3028a 0x3afc7d040cb801a)) (q (w 0x115c3f084b90182 0x32c70d84fb072a 0x266c09489cf12de 0x26244ed80c9001a) (w 0x1cdc3ec40c1911a 0x1f9c0228fa117ee 0x2341f88be513a2 0x1fc0948463204e))) (q (q (w 0xe5422b8be8808b 0x26e445880451c36 0x30403f889704ae 0x1adc4ed89cf12de) (w 0x13ac04f8989002e 0x266c44681290572 0x5c05580bf001a 0x116446809f12a2)) (q (w 0x23609482b91d9d 0x1cdc05d80390009 0x147c1f8808d0f1a 0x4a427985470a36) (w 0x2542002c3290646 0x273c4b78005015a 0x262400b86b71336 0x27c022800d111a)))) (q (q (q (w 0x1f540118178800b 0x1e1c3c68aa90e6e 0x27ec8138b9c8157 0x388c046834d036a) (w 0x118c27980ab05da 0xca419181290572 0x25bc0228005015a 0x1adc4ed899b139e)) (q (w 0x344c48951002e 0x262002c09f111a 0x13b40564045801a 0x5c04f8951000a) (w 0xc3c14482e8800b 0x28446d88da71c7a 0x330c3f587e9036a 0x26ac23180450a9a))) (q (q (w 0x5c35b89db139e 0xae4002809f1312 0x344cd888d0252 0x2664a880170dba) (w 0x1b7400680c71335 0xc2a055c951002e 0x38f4046828f033e 0x1ce438a8a031b4e)) (q (w 0x4a43fa87e913d6 0x2b205dc3290646 0x25bc05580bb1cd2 0x5c35b89db139e) (w 0x2234002898912a2 0x27c04c800d1336 0x13cc71280a0800b 0xd9204cc51b0a2a))))))) (q (q (q (q (q (q (w 0x4a403387d90faa 0x179c7e887b08143 0x3e840a483f107a2 0x273c4b7804f0142) (w 0x344cd8fe50736 0x2a32027c98908c6 0x1e1c3c68a110faa 0xc8c194808d1c62)) (q (w 0x146c28f8099009e 0x4a44e7896f0a2a 0x266c1cd8cd7043a 0x1adc0568989001a) (w 0x223404f8951002e 0x1f62027c00513b6 0x3ffc1e881b50292 0x236094839b08c6))) (q (q (w 0x1f4c3ea87b5015a 0x1adc4e7804f018a 0x4a404f8951002e 0x14446800d1336) (w 0x2d4a002c98913b6 0x1361d3804d00aa 0x1542a5837b05d9 0xae43dd83a7009a)) (q (w 0xbc2027c4f309da 0x38f46d380558512 0x206c40c87151422 0x10a40274099904a) (w 0x4a41e1896f0bc2 0x344cd86b70132 0x154711404f939e 0x1f3c4f587151422)))) (q (q (q (w 0x13c5a484b90fae 0x266c09486b7139e 0x116440f404f801a 0x4a415c804d0866) (w 0x116400e404d836a 0x2d244fe85930096 0x13cc02781b5009a 0xf0c4e7896f09da)) (q (w 0x1784006899b0252 0x33bc02686988097 0x12c46981b5003e 0x44dc85e1008a) (w 0x27841e189db139e 0x6006899b0252 0x26ac4a886dd002d 0x1400b888d0002))) (q (q (w 0x344cd89c507ae 0x1604d89508003 0x72025c3231c9d 0x13609481b51d6e) (w 0x234c0da801f19de 0x1409489cf12de 0x2b4006899b1fca 0x5c000895113b6)) (q (w 0x206c1464001911a 0x175c600404f8ebe 0x22840ee80230b0e 0x284434182b905da) (w 0x27b465440559436 0x310454c409997e2 0x53c6778a190652 0x147434181291eee))))) (q (q (q (q (w 0x26e43b8349069e 0x1c1c3c687d51f6d 0x1de40ee87711802 0x3d4076806b1072) (w 0xd3c28e86830572 0x922035c8770692 0x2c740f381f30506 0x1b4460089e10652)) (q (w 0x84410e806d01da 0x27f40a7828f13c6 0xae459f80e11692 0x6d409189cf12de) (w 0xe6c469851f111a 0x2544139800d1336 0x1ce438a8db70002 0x271406187d713d6))) (q (q (w 0x266c469851f111a 0x2782036c00d1312 0x344cd83d701b6 0x1b6036800112a2) (w 0x344cd800509f9 0x17ac07a8448800b 0xbfc1d0801d1802 0x1c642948d4b043a)) (q (w 0x2ac40e780e113fe 0x1cbc3fd8a091406 0xae428f81b50e62 0x118426a401d8ac6) (w 0x13cc2f58e05059a 0x2ac40288719096a 0x3f8c0a9851f1406 0x48c00e814f01da)))) (q (q (q (w 0x32ac70240a1836a 0x147c0288fb709e6 0x6d40918fe302a6 0xca40f98b1c80a3) (w 0x384711834d1802 0x1fa402887d713d6 0x3f8c07680a10ef2 0x26e4002801d029e)) (q (w 0x273c4b782b90012 0x22340da81230002 0x271403683c311a6 0x2542002c00d1336) (w 0xf5c4f0800101b6 0xabc006899b000a 0x93414881a8800b 0x4ac39d88110c2a))) (q (q (w 0xa3c2948d4b0d86 0x1cbc3a487d510a6 0xe546d3878d13d6 0x2cfc11283511a62) (w 0x7629786830246 0x144d586f10001 0x3e1c168400192a2 0x1cc43978aa91406)) (q (w 0x1c7c000400582a2 0x2b345098e6880a3 0x10fc00a406d89ee 0x124424981d3007a) (w 0x280c65986a4802b 0x39a43f587e91422 0x2924521901a807b 0x2efc11a8b228143)))))) (q (q (q (q (q (w 0x3674306839519ca 0xf448184f30142 0x118c28e86830d7a 0x340c04a8ea28157) (w 0x118c03e82a7036e 0x3841a3831680fb 0x284140815f1532 0xd7c34081a3032e)) (q (w 0x188413b86cb014a 0x25633c82b9084e 0x7140cb80e50495 0x169431180bd0382) (w 0x25431a829b1dba 0xd8408381c70cf2 0x65c18c81e4812b 0xa6c76e8cf90332))) (q (q (w 0x14f431a869509ca 0x19e42b380150146 0x2541b0800b0e06 0x344cd89cf12de) (w 0x225c4dc88d30ace 0x408381c713b6 0x62c1ad8b568017 0x202404280e2802b)) (q (w 0x1f443480150016 0x13dc45881c7020e 0xf448184eb09e6 0x278c33c88d30a3e) (w 0x1fdc4e285670156 0x25bc44b89b90572 0x344cd8001139e 0x276c4c484630a86)))) (q (q (q (w 0x2e028809f12a2 0x276c005802100e9 0x13f2005c051013e 0x344cd88d30db6) (w 0x2aaa005c9510016 0xf6231854d1626 0x344cd8ed50015 0xc5f3807c8017)) (q (w 0x27c19588b1038e 0x271433c89db0016 0x44a881330e22 0x344cd88d30a3e) (w 0xe00b80511312 0x2a6436582810345 0x1d633c84270c42 0x1a540b7808f0d95))) (q (q (w 0x273c4b7807510f6 0x73c40c40758cf2 0x2a6440782131d0e 0x139443d84270ed6) (w 0x65c0cd80a500ea 0x1a7c0838331002a 0x25bc27584ed09e6 0x71c35b831f139e)) (q (w 0x89a00ac9c50a3e 0x12e410983951c62 0x280c0e7833f14be 0x5473487e90fde) (w 0x4cc388800310d2 0x44b788d30a3e 0xc8c00b86b712a2 0x27c19588b10652))))) (q (q (q (q (w 0x118c006899b0016 0x1b6c4ed898900a2 0x2a2001c951002e 0x7bc15c813306a2) (w 0x276c4b789e300a2 0x26e446980451336 0x56001800d0042 0x5e4a889e10da2)) (q (w 0x21ec0cb8a2f201d 0x3a1c302842700d2 0x271433c86b70c76 0x36cc24384ba80eb) (w 0x1eb440b80751766 0x5c45198773068a 0x1e1c3e7881b009e 0x26e42f085d900ae))) (q (q (w 0x25bc010810704e2 0xc1e1831f139e 0xca4191804513b6 0x5c19588b1038e) (w 0x5400089510016 0x266c46981330572 0x1b9c000c051001a 0x3c04507400393c2)) (q (w 0x344cd88d306a2 0x436d89e30006 0x2394469400192a2 0x26ac4cd86e913c2) (w 0x2b2001c00d0002 0x8b400189e30002 0x13dc58b400180a2 0x3cd416940038656)))) (q (q (q (w 0x4a4164400b859e 0x22d47e288a2802b 0x22200bc8af1156 0x25ea010cfc50032) (w 0x26644cf88a500da 0x23342318c6e808b 0x13e079801b1386 0x3f141cd803311a1)) (q (w 0x3ffa019c0f3009e 0x268a028c8d70246 0x25f44d7806d9f5a 0xf44c640759352) (w 0x13dc68789c913be 0x3402280170656 0xa03ec0010036 0x2664452897b08c6))) (q (q (w 0x2674022851d0d06 0x3fc44ee4045933e 0x400d851d00fa 0x279203ec00d008a) (w 0x5c03e88911fc2 0x400d800d008a 0x3f1402783cc80fb 0x13e000800d0082)) (q (w 0x147402780331115 0xce000800d0082 0xcc0dd8fc91f11 0x6c0068041002e) (w 0x1cbc67e40338002 0x261c43e81bb0042 0x10400b80331302 0x86000801b001a)))))))) (q (q (q (q (q (w 0x26340dd8de100a1 0x8444889c913be 0x34020801b002e 0x3402080750002) (w 0x112010c0010036 0xce452887f0376 0x2242022c02100f9 0x3e24445887d1f8a)) (q (w 0xcc00b80450376 0x84000801b001a 0x8600d806c802f 0xcac079801300cd) (w 0x844c740138d06 0x5c4d4897d135e 0x255200bc001001a 0x340ea83011f82))) (q (q (w 0x5c17180010036 0x5c3668000802f 0xce00681d48043 0x1b5c43c8fe112a5) (w 0x294c5588bfc808b 0x1a1c28d87e91c62 0xc5401e85550c9e 0xcac27b8003166a)) (q (w 0xe6c231830112a6 0x402281430592 0x21c41808daa8007 0x5c00181bb0362) (w 0x4010803312be 0x5e048888a8007 0xcc00189dd1fc2 0x2272001c0010042)))) (q (q (q (w 0x6c4558f7b03b2 0xf6000800d114a 0x11643783011139 0xe0008003007a) (w 0xb540c28029000d 0x5ac38a87450e7a 0x1a1c08e81270246 0x330c02d87f50ca6)) (q (w 0x3e5c38d83371dca 0x255c43e80f30376 0x13dc195800d12f6 0x1c7df8000800f) (w 0x84001898b1146 0x268c7bd817c8007 0x69c4be898f0036 0xe0018001001a))) (q (q (w 0x1cbc504820d20f5 0x6c4e4812919fa 0x11a003c51d1eb2 0xa2451c87f51872) (w 0x395c506872f0e72 0x4a467e8321064e 0x1ca010c0f3130a 0x257c010402983da)) (q (w 0xf616480008043 0x13e44383011295 0xd3c1a48d91008d 0x222477b87790fd2) (w 0x3dc3b78f98808f 0x3aa402387e905da 0x13c7ac888911de 0x29dc10c82b912be))))) (q (q (w 0x40038001007a 0xcc00080070042 0x1e00183c301ae 0x2c1c6ef81db0015) (w 0x23bc3bc834f0692 0xae410c88891dee 0x13c7ac851d14ee 0x1c0dd82c901ae)) (q (w 0xcc4af80030786 0xc044a340078002 0x2954000400b9106 0x147419c4007800e) (w 0x867f082c91eb2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,1080987069294280757),(2,2089303612808067765794752537198600),(3,72543814020852490462208029),(4,16175112393),(5,136904499298328),(6,1761333),(7,14631420108),(8,15101255881),(9,21104030014092484563928928174393761817),(10,136896043474967),(11,136905304703000),(12,900803494196871191),(13,2040039),(14,2576175538527269965763982647353369),(15,37783101264014817846616089),(16,628948800201439168832314187805),(17,93097618525725993520513029),(18,4169428075403597389832),(19,1720444883153936415),(20,2213848002167532888069),(21,16710942760),(23,945894399795930544750801002504),(24,136354811420724),(25,704565),(26,75260244465991380770398232),(27,15369576601),(28,1012719580152844824450391343129),(29,76773873658265339802591257),(31,136354542919806),(32,16711860310),(33,74357830281905344559308935),(34,136899666870296),(36,136905304703016),(37,20771479621278345034845632212507205676),(38,11419241678048235381214010882237014346926055956486),(39,16710983704),(41,139104932905062),(42,20942753274434087012288508136563239574106859762314336046096406),(43,15385147569556372758569),(44,1108003719323132039),(46,1031442525657808948),(47,1572966),(48,3925312291963820732886496538083335138504343577),(49,15237519568273341603919),(50,74957570217164664700477465),(52,14832746653),(53,172884213733461341704739432225991085465621),(55,9187163157428200448041),(56,4169459612149284053069),(59,16107774064),(60,15237582622516415488022),(64,1416267480067650649834985084687460047216091161),(65,17613731421256547063769279142847102980),(67,1139547608345198664),(69,110510717607976),(70,39098826292337296491905665663398414575528774639641),(73,9335174023513431007381),(75,38387564200851428121821215),(76,3579091728798478155793),(77,172884213733456389944582290704890952097812),(78,38388006967746293205270601),(83,12987016787981033013279),(87,16644038743),(88,4612194978516762591264),(89,2287567419519688425480),(90,38387564200849226145800223),(91,136899398533144),(92,62871780364736985262334092),(105,8449622215535994978406),(107,16107044936),(108,1062177338641738441851440119827),(111,123709689569481),(115,10537312308),(120,12952436776),(125,19949194611137382822494212),(128,125907571548307),(130,76170813038783645434060825),(133,118211258556468),(134,66497856856305024539598900),(137,10000310324),(138,15385530382123178360885),(141,75264081870698852899004457),(143,3925101313739088668212658934113614508121653279),(146,6003840850637946191236890502553621),(150,16644841596),(155,1121514518138265747),(159,16710533160),(160,16644251700),(163,9408924972111030116393),(166,314473645684251962642765398038),(171,1116978478018699361),(190,136904230830120),(195,564539045921101151647138766889),(199,38388006967746292735328297),(201,9076816018191838306356),(202,12483674284),(208,12987016787980898770969),(210,136902150701152),(211,15033171992),(213,125908510998661),(215,103915527053364),(222,136904230830132),(225,106115556941876),(228,14698127508),(232,17114792177),(234,1753174),(235,1148549861341847756),(236,16711688232),(238,114859316620756203868667949),(239,16711139430),(241,210015244632123),(245,109411407282228),(248,1108009218089869447),(252,732948758531360015135107252228),(253,2089201),(254,1121518367436030152),(255,9150670555079096615127),(257,9298280535364602503316),(258,125905155432500),(261,1026915284114505769),(262,1396172512890789910),(263,136902620348488),(272,72544109497566629081940020),(274,4611924726252015132694),(279,38388006967746293205286953),(286,9798992004),(287,314474553079777631738687881296),(288,138555176222744),(289,16710983720),(290,572024229798387759),(291,32039854985043498058162180),(297,136902150586440),(298,4612172460519565484064),(300,812186593374793230411010482246),(302,14765416596),(303,554635525606818109447677059097),(304,136905372803112),(307,38387453493360439626801177),(314,136904835670056),(319,13577312601638340780073),(331,132503030603816),(334,616566683562895950533198880793),(342,1711436585126076507),(344,105563384741960),(349,9186942467302631047193),(351,136905372467324),(353,125351036878872),(356,16710942744),(363,1121522214787137617),(365,38388006967746291124650022),(367,16711360564),(368,72544035688027798838632521),(370,846774597487591476),(371,15237506057473788264511),(378,12953264180),(379,138555177181308),(380,846774596413063205),(381,123709487816756),(382,983027758150590121552694681609),(385,8449599697538193670292),(386,1860039978256744479),(387,76170812696489731849265177),(388,31243031957005462884253126987209399862195376168985),(391,1711436584052023349),(398,1261024940040331272),(402,1116962533086461977),(407,32038784983802034472189980),(411,4612122919274396745760),(415,3481969),(416,139100905775156),(417,10330505466592283009046),(428,3800421132487279058975),(434,1540298698364862486),(437,68623971425745345577507974570825662468),(438,69517920663841934796038169),(439,58033125323460311863697433),(454,3210012724991264759828),(467,262474119257666047147497807878),(474,139102315061300),(476,990910128676118580),(477,125357748543540),(503,1139542662422175796),(504,15053020595190753755202),(516,114860939934234693262360653),(533,13577312605488510918735),(534,1657386792527716400),(535,1134989028707237940),(540,1085494519158644788),(541,4685981958111276752969),(545,8744788131264694026292),(554,12986944728737727979552),(563,11363433067675876794373),(570,131956228079773),(577,4868352776762629605346744353718407),(581,11363649242107861958661),(586,38388006967746293205073982),(591,17114792161),(695,4686022494356817559590),(713,29319919505397767626555414),(715,16711360542),(716,4612194980714175078429),(736,76171182117838041390915780),(748,4612194981816908029993),(779,14462814868921438027822),(795,115154353777909426801123369),(799,623994323909329235073845215428),(845,103367843513964111937658905),(883,2072817),(894,1396185706023608345),(899,1823994134176776196),(900,1842008532686258180),(906,3547445),(909,12987070831177568067609),(916,1769972931565568044),(918,12987079838376621506589),(923,3514649),(924,3547417),(927,3318043),(931,1860038328989302806),(935,9371927889075674161278),(945,3481897),(947,3547433),(950,140204443893784),(952,1819512527466643500),(977,38387564200849228427501593),(986,3481929),(987,11437445244293854076953),(989,14942340130748496445506),(992,1715938534814793778),(1000,3449175),(1002,3514711),(1009,17614218290707897049534109230584676396),(1021,3416421),(1022,3481959),(1083,4686035998007800348697),(1099,4612194980714644938793),(1101,1085494519158989007),(1140,314474553079768619037713752093),(1141,139103322169492),(1163,29319845686869884097708052),(1174,136903627776207),(1177,12987070831176427577376),(1199,67),(1204,14942159953224739758086),(1206,15385147566807594008612),(1212,29319845686892426971840520),(1238,138555176222816),(1258,12618144956902162350105),(1269,3547447),(1271,240188780772654411993527296020),(1273,1720444885033271327),(1279,12618009843414641926169),(1281,3383639),(1284,3383607),(1288,3416445),(1292,37783433323428041827393568),(1295,14093884498193834369086),(1297,12618036865012607426579),(1298,3468379716618840866835),(1302,1044961022799282309),(1303,16846127252),(1308,3383679),(1316,14020088513050473570349),(1321,16711360552),(1322,17114800252),(1323,16711139452),(1327,1540284404982276118),(1329,1032316),(1330,3800421132488621236246),(1335,3514721),(1339,327704),(1346,309521886228302928163606331430),(1347,112713432014996),(1356,262470492037476332793191841836),(1357,1787965337627713540),(1360,13208440776058035019817),(1361,139102315061396),(1364,3416373),(1368,3383655),(1374,84633071946762460648939545),(1380,169877902245910),(1396,1044949476249747465),(1416,1711498158918287420),(1423,11990861078954968186946),(1435,12987016787981905764384),(1442,3468379744108309430294),(1448,3514697),(1454,1787965337157812228),(1458,1711436586065436741),(1460,1040455223410835663),(1463,99136086609449551411879961),(1466,1783483730447679532),(1471,34155733486834876428845064),(1475,1108009218089869510),(1477,900773256620154905),(1478,29319845686869884097691656),(1482,864776896871931929),(1484,4990005140187978568627219251593241),(1491,140204444221536),(1497,123314603042287727034376258),(1502,21104030014092485154287791127778426921),(1504,38388006967746293204910118),(1512,76775275948592059533041689),(1513,1657456611449118793),(1514,9372026932528314458153),(1526,1080969473349263401),(1530,10330361346456203501573),(1531,10330568534579856220180),(1538,16644038719),(1542,60450460408816211336028227),(1546,1612345298024710185),(1557,10920936402532599889945),(1569,14020088513049668231213),(1570,15385147566807593812028),(1587,9298167939327006572692),(1593,136352327991337),(1596,24181209923189713613799432),(1599,4686035998004511760409),(1604,34155733495824480477560849),(1606,9076798001593969737874),(1607,38388006895682650913603616),(1611,2576128492271751832375075084115988),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,17614360255194815450199064448174727207),(1617,14508622639543973983731720),(1618,13577366650332836921392),(1619,37783433354953239218593817),(1647,14765711556),(1655,4612122917624860639254),(1663,169328817643540),(1666,3579082729299630088221),(1667,120959769223301),(1673,125908175888532),(1675,1139548160517439645),(1694,136904097587335),(1701,1540282755445891091),(1716,549493036447744019),(1725,14020088508101261893661),(1738,14093884498192760496175),(1740,136354543149262),(1742,314468809833471633322033012780),(1743,767560909431238121950898536470),(1752,15385147558008279416877),(1754,188022797295635),(1755,31133418915280303409061913),(1757,12618036865013211799574),(1763,14093884498193632993367),(1765,29319919442341872734969864),(1783,2576128491667288936085707345477676),(1798,262474421489161483201370275844),(1800,10200973336),(1801,572024229797994543),(1805,262472305979671133941301526556),(1816,309519165997544756919495245870),(1820,12101528030949210136644),(1822,1860038328989302809),(1833,1711436585126060123),(1839,14093884498193834369118),(1844,12987016787982040137801),(1845,1585388571379499040),(1847,10920688686960707051525),(1852,14020097521898996146268),(1857,1711436585126035507),(1866,13134644792563807584292),(1880,144295842390971137499199812168315419279364),(1890,70126184003803232857030790),(1892,38386973855493774584840214),(1893,10330568516987066195975),(1894,1135030266232430748),(1919,38388006967745193223880735),(1925,108203546837467421943078953),(1927,4686022496006085001254),(1932,4686022496006085001257),(1942,13577312605488510771273),(1945,16711950460),(1947,3800484171886341857302),(1964,139654687866904),(1967,16980336836),(1968,15237474527328594108447),(1974,114859390407724804742627350),(1978,71946615422696261560994911438455848964),(1980,463918595072925721),(1981,463918595274252313),(1990,12986944719391476154397),(1991,1008876141962584151),(1992,8523538463),(1993,123153825923159),(1995,900773258164101192),(1997,14093884491596093415511),(2000,15089733919008555704326),(2005,8485894127208901099545),(2008,1044949476249731207),(2009,3468379728164182761491),(2015,136902620684360),(2019,125909182669001),(2032,4612122915423555657753),(2033,1261025489527685125),(2034,56630687506439),(2061,13577366650331427348521),(2064,6003756666483628574841076931772422),(2067,29319661219451688064376857),(2070,846789374361613980964590247961),(2072,16711688244),(2073,131951932645510),(2095,3925312291963820732886496538083328540830539796),(2097,8412152194057900466201),(2107,14508622639543973983731729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2a01ec0370ed9 0x3f8453b803d112e 0xf0c00080d70042 0xcc00380030656) (w 0x1e8c36b88b48007 0x22740ec801b1156 0x865378060800f 0x2003c007115d)) (q (w 0x22940008007008a 0x762001c003001a 0x268c3978a09041a 0x2af409489450036) (w 0xc0d3898f114e 0x3ccc001c001001a 0x182429840078002 0x4c25c87e5090e))) (q (q (w 0xbf46dd82e7044a 0x25244a5839b000a 0x280c1c681291282 0xcac0798cff0ef2) (w 0x257c2a1801b03b2 0x8345fb8980800b 0x1de43c08a090e6e 0xcc079812919fe)) (q (w 0x4e19580010036 0x1c00980050091 0x1600180330002 0x2009cf330001) (w 0x11e00180458dde 0x181c51c82e7143d 0x1a8c2968e3080a3 0x211472f8f9b03c6)))) (q (q (q (w 0xb443bc87151472 0x1a0c30382b91c26 0x3dc1a48f7480b7 0xb6c709880b01de) (w 0xcac3418f0b00b6 0x3d62033c2190736 0x29dc033806d8daa 0x7544a0804f12be)) (q (w 0x400282c9001a 0xc00980470006 0x160008005002e 0x257c19580f300b5) (w 0x21e401a82b08027 0xcac36a89550026 0x7644a1801b1292 0xf0c06b8001001a))) (q (q (w 0x6c37789488027 0x33fc0948ac8806b 0x3cc01a82b90432 0x1bbc43c40478656) (w 0xc042cc82b080b7 0xcc1e1804700b6 0xf0c06b80010026 0x160038003000a)) (q (w 0x1400180451139 0x6c02989c68007 0x25541b78a76800b 0x7644a289530d9a) (w 0x2332003c001000a 0x2352009c463204e 0x1400040459b6e 0x11e3718000800b))))) (q (q (q (q (w 0x29544d687a313c9 0x1040038005008e 0x902002c00d0002 0x1600080050dc6) (w 0x252445f80b514ad 0x400d8005128a 0x3dec0ec4005800e 0x35c003c94f002e)) (q (w 0x10400d80051386 0x3a002c00d0002 0x19ac2e0404788e2 0x14e1c283eb0946) (w 0x40cc48b84531f61 0x16e1c2820301d2 0x12033cd070235 0x3832002c0011e66))) (q (q (w 0x4a44ea802314be 0x8e28e8d4b0572 0x18ec12c8b65163d 0xe6c30386831c72) (w 0x20e421d852d0a4e 0x1a92039c8190f5e 0x1cc22e80811c36 0xe6c34180511072)) (q (w 0x14621d852d0a4e 0x1ce00d836d1345 0x29bc20482430045 0x1ce438a8a110fa2) (w 0x214c425884d10a2 0x181c341851d1b8e 0x4002807304be 0x76445f40238066)))) (q (q (q (w 0x1ce019851f0002 0x23203ac1d90001 0x1f543da833f17a6 0xe6c09484b90fa6) (w 0xac03980751282 0x400280330046 0x3b141d684748047 0x404045805307ce)) (q (w 0x14e13a801b070a 0x252c45f801f0099 0x1f04156404d9fca 0x17840268685090e) (w 0x7644a382b90ac6 0x34011895f00a6 0xc002802b0d3a 0x40be80330002))) (q (q (w 0x8c02480008047 0x6c00989808047 0x49c5ae40498002 0x1a84741836508ce) (w 0x151c1878b751c62 0x136460851500c2 0x303473484f30611 0x288c5e9901b009a)) (q (w 0x280c03188230fde 0x1ed439c87151422 0x1ee43d887af16a2 0x1fc8138b6f004a) (w 0x3e5c012c39b08c6 0xcdc7d98e0c809b 0x260c5c580290162 0xa602680251ef2)))))) (q (q (q (q (q (w 0x28943b18e6f1c19 0xe47d082a30e6a 0xe8c1f88a99193a 0x7c46240398742) (w 0xe400c8cee80a7 0x255c4c1814300a6 0x945c583290646 0x1247bc8029009a)) (q (w 0x660118033000a 0x9639887eb00c1 0x13ac286812900b5 0x26c434e80670b7e) (w 0x26fc4b2802500ae 0x6d446640258036 0x82012c01b004a 0x1e343db40218e6e))) (q (q (w 0x864af80250042 0x1cfc383816701b1 0x119c187827f0ee2 0x2aa45088db1067e) (w 0x12bc3c3878b0f1a 0x4a47bc8fe50f6e 0x14542a485470572 0x840da802502ea)) (q (w 0x400180050066 0x2924204804a8043 0x1fa43fe81150b1a 0x121432a84871072) (w 0x38f43c3878b0ca2 0x4a410c87b7168a 0x6401280210572 0xc00280230066)))) (q (q (q (w 0x1e8c4eb40218002 0x257c010894b0dae 0x8c0198019004a 0x660008003000a) (w 0x2512010cf8f0349 0x27ac3db40258032 0x6c4d18e5f10a6 0x263c01281a50042)) (q (w 0x4002800d0032 0x36dc46840198046 0x9600d89c30043 0x6c4e18021130d) (w 0x1dc00689990002 0x6601180191352 0x2da011c59710e1 0x3efc43e402994a6))) (q (q (w 0x12600c8a768073 0x2214025c2b906b1 0x75443e88710036 0x4024800d0032) (w 0x25040258596809b 0x754164804d0602 0x4024800d0032 0x1362ec800a8097)) (q (w 0xb2428e8f59007a 0x8fc1c982d680a7 0x19c7ac84eb031e 0xb242ec800b007a) (w 0x754024804b00a6 0x1400c800d034e 0x400b80010006 0x1b544aa40198032))))) (q (q (q (q (w 0x252c4a08051007b 0x1bbc4a189490093 0x140ba801b001a 0xc00c80010a86) (w 0x764024404b92be 0x150c00281750056 0x257c00180190002 0x3cb2015ca770066)) (q (w 0xd243f18e311032 0x149c2968ab1054a 0x384c7858bbd05b6 0x8643418607031e) (w 0x257c2a1806d0736 0x75401c82c9009e 0x14006802b0096 0x2522015c0190002))) (q (q (w 0x76436a801b0076 0xee00280010032 0xd42ec86ef128d 0xac01d8067000a) (w 0x400180190a12 0xa4033804c806b 0x142400080050592 0xd401580030032)) (q (w 0x6c00389c28007 0xc4cc8001130e 0xe0018077001a 0x1d1a002c6df05ed) (w 0x14745018079205a 0x40028002800f 0x6600e88cc800b 0x1de44f5885100a9)))) (q (q (q (w 0x1f5c3e787d50e5e 0x384c09489d5000e 0x372a00ec6830a3a 0xe6c28e807b037e) (w 0x2c42015c01b1292 0x181408f864d0652 0x21446e38d95004e 0x114c22d8a110fd2)) (q (w 0x164c3e78a030faa 0x22fc09181b50d36 0xe6c015885d052e 0x252c49e800304c2) (w 0x1a0c000801b1292 0x251401989550a3a 0x5442458082804f 0x1cbc3bc81bf03ba))) (q (q (w 0xd2404d83a31072 0x1ac00e8e13000e 0x251c15c812910ee 0x1a0c01389410012) (w 0x24f44a4894b12aa 0x6c36986ed128a 0x1401980030002 0x1600080030dd6)) (q (w 0xd0c07a836b0e5d 0x6c4df8015192e 0x1400186310002 0x3dec019851d12be) (w 0x3eaa00ac033000a 0x6c0198015036a 0x251a00ac0050002 0x25240948f370012))))))) (q (q (q (q (q (q (w 0x6c00a82531282 0xcc00186310002 0x1b944d14015800a 0x3dec00180010036) (w 0x6200ec0050066 0x7418380030c62 0x400d8033002a 0xcc0028f7b000a)) (q (w 0xc318800100de 0x200ac0050286 0xcc7bd801503be 0xc318806f000a) (w 0x160a180050002 0x7547ac8f910045 0x1b4c00680050002 0x1eea000c0010006))) (q (q (w 0x3e343968c9908aa 0x1623c80468007 0x504006c00105bd 0xd0468b40158002) (w 0x40c940198002 0x9e000813e803b 0xec42df805907cd 0x433b838500ba)) (q (w 0x481889e08057 0x9c4a8403392a6 0xee08981aa806b 0x11e00080f10069) (w 0x21e2024c09311d5 0x54639404b802a 0xac4a0404d808e 0x13c5cc894e809f)))) (q (q (q (w 0x123c1da8677172a 0x2512027c0010dbe 0x12c026804f0092 0xc92024c0470066) (w 0xc44c489db08c6 0x223437386e91356 0x40198049002a 0x4024903114c6)) (q (w 0x6422184aa8067 0x143c07383411546 0x1944ed40198002 0x12e00080f08093) (w 0x143c0738a2f0031 0x1b9c02440198002 0x254437489ab0096 0x278401889891336))) (q (q (w 0x40198015111a 0x13e000813f009b 0x10400d80090209 0x544478033009a) (w 0x3b342414051809e 0x128c1c980e7085e 0x17043358f79094e 0x262c1c285bf0442)) (q (w 0x10400a888f1e66 0x13400d89c70066 0x1440228001009e 0x5444780330082) (w 0x13400d89c7135a 0x40c443c4045809e 0x400a8e1080a3 0x1563d180d680a7))))) (q (q (q (q (w 0x140948c8910cd 0xe142df82211ebe 0x147402a89811386 0x41da02ac0010036) (w 0x86443181b9054e 0x3d7c45380050252 0xe142df82210032 0x1544d4897d1346)) (q (w 0x1600086e10036 0x8628e843b0041 0x6c01080131385 0x13c36f800505c2) (w 0xcc02080530036 0x16022804d0dc2 0x2401386cd17a1 0x41dc43640138036))) (q (q (w 0x22d43a781bb17aa 0x88400c8f5f0d9a 0x21c00083850b7e 0x9c00981290432) (w 0x1b8436689ae8027 0x8636689c88033 0x4e00d80190026 0x1400980010575)) (q (w 0xcc020804500a6 0x1140028021009a 0xbe2002c04d0036 0xbd44464013856e) (w 0x28b200cc00112a2 0xea010c001040a 0x12c4a840338002 0x654021823c8077)))) (q (q (q (w 0xc0c0cb801d02da 0x10e407381c300d2 0x226c2b385a70042 0x408200ec0010cfa) (w 0x4c61540218002 0x1cd4504876305da 0x54c00082190e5e 0x234c009c121036a)) (q (w 0xbec4d580e700fe 0x10600088b10386 0x278c09085250131 0x72c36d88d310d2) (w 0x254402089c5003a 0xbec4d589890076 0x401880191162 0x4e03f8012803b))) (q (q (w 0xddc3fa8e6b0771 0x6d40a98c790e72 0x118c46980010242 0xbec4d5801d13b6) (w 0xc44c4807f1162 0x7600080190076 0x29bc4998c9b0e35 0x2fd40928a9b0eca)) (q (w 0x6ec03f895f02aa 0xaaa020c0010432 0xc13284650eee 0xbc615823b0aaa) (w 0x2ac451c87630fea 0x257c39787350e72 0xe10c81bb00fe 0x1fc001804102a5)))))) (q (q (q (q (q (w 0x185a001c4f70376 0x30542c68729072e 0xbb4615865704ca 0xd1c5048ab10ec6) (w 0x328c3978735069a 0x234c090831d0166 0x273c002856b0006 0x6400e81bb00fe)) (q (w 0xec01889890432 0x1d540fc40038002 0xe7c01689690ece 0x2dfc5c689790fea) (w 0x8640018463166e 0x262403f895f0ad6 0x640dd80310076 0x400e800509ee))) (q (q (w 0x1a5429c86ca8007 0x19f40ff861b028e 0x140ba8156805b 0x234a017c99b003a) (w 0x2cdc3fa8739063a 0xbc4f1802d13b6 0x6ec27b8003138a 0xc44c4807f000a)) (q (w 0x266c00e80190076 0x3c3c4ed40038002 0x1a0c4a88c050de2 0x127c4f1401d8432) (w 0xec002801d005b 0x2e1a00ec0031356 0x34c25281f103d6 0x271433e8b691b32)))) (q (q (q (w 0x123c00189ab003a 0x31ca001c0011336 0xec05789e30db6 0x12400c81430006) (w 0x262401d80190006 0xa00ec0010062 0x26ac4a8803f015e 0x3ac482f4003803a)) (q (w 0x1c6c0d08bf51d96 0x75c69e401d8376 0x409b810b047a 0x1bb416f8878805f) (w 0xd4401140318002 0x86434186070ade 0xbc43c403b8592 0x3d62017c0012062))) (q (q (w 0xc400b802f0076 0x9c0158033000a 0xa00bc1d50006 0x22fa017c001027e) (w 0x25544a4821918fe 0x1bac36986ed128a 0xc00b801b000a 0x40c44a04031805e)) (q (w 0x40c445f40338002 0x15ba01fc0010077 0x86430388bf06a2 0x1a0c818805f129e) (w 0x1060008003000a 0x63415080b917d9 0x328c0d781c30322 0x4840da8013125a))))) (q (q (q (q (w 0x1fc073803f00d2 0x27ba009c0010432 0x3a401d8513036a 0x3b340fe84d918ce) (w 0x150c14e84eb0026 0xac019848f0d3a 0x402080050006 0xae00081bc8027)) (q (w 0x400190310079 0xee81889488067 0x104019802b0026 0xbc01880170036) (w 0xa009c0010006 0x250c00bc0012062 0x3f1c06f40138026 0xc1c285bf0442))) (q (q (w 0xe6c53240318002 0x3a427589168067 0x17043358d130946 0xe142df822108a6) (w 0x400180050d3a 0xfe0738d12807b 0x142014c0290005 0x40018039006e)) (q (w 0xcc0998022806f 0x4c1648029006e 0x3dec01d40298006 0x18c4004802f041e) (w 0x2601480030036 0x2e52019c0010026 0x18fc818866b007e 0x1a741c285bf007a)))) (q (q (q (w 0x160008003000a 0xe4c00280171281 0xa40948f7b1ef2 0xec01780330026) (w 0x1600080030036 0x2512004c0010011 0x3dec81889410062 0x4c01480090006)) (q (w 0xec0008005005e 0xe00080030036 0x16000801b0075 0xb92004c0012061) (w 0x407340138002 0xa600083ba802f 0x418a017c00101f5 0x419740318002))) (q (q (w 0xde00082fa8067 0x70a01cc00107dd 0x417a403b8002 0xfe00082c2807b) (w 0x22fa000c0010219 0x2712020c8d50dd2 0x12a021c9490012 0xf444689ab0062)) (q (w 0x9c022c00312a2 0x3401888788093 0x2402280490006 0x1140048945008a) (w 0xcb43088d9c808b 0x13dc64782671d92 0x2e5444e8cef1432 0x4a44af86830a3a)))))))) (q (q (q (q (q (q (w 0x12600189471296 0x253a025c0af0089 0x2ba2026c04b057e 0x84007815108de) (w 0x2a1c0e4872f0eba 0x35a41c98175002e 0x86402480071fca 0x1a0c2e281291ef2)) (q (w 0x6c4a48563127a 0xc0068879128e 0x1c7bd8940800f 0x253c4a4800d10f2) (w 0x6c01a8045009a 0x2402540078096 0x2a003c007001f 0x25c011400b8006))) (q (q (w 0x12a010c9490432 0x840054023804e 0x8c025801b000e 0x2c3d189488017) (w 0x6c00380450046 0x112003c00f0096 0x251a003c0071f26 0x2e00189b90012)) (q (w 0x276a007c011000d 0x1bc40034021801a 0x1bac003402392a2 0x244a740238046) (w 0x252a011c02313b6 0x82a01ec887007a 0x66c000801304f2 0x251a000c003002e)))) (q (q (q (w 0x4e00189bb0dd2 0x116013812d000d 0x202c4f586fd0081 0x10c43c8aa10432) (w 0x4b4004801b001a 0x1c0098023008a 0xddc60284948027 0x262404e84eb19be)) (q (w 0x8c003800b0022 0x5dc62240118012 0x27cc0a683771096 0xd440908cdf1dfe) (w 0x234c6cc8513035a 0xa45b48c8d1162 0x1a0c003848f006e 0x8c33e81430bc2))) (q (q (w 0x3e021800f0006 0x29dc01a80090022 0x1f8a008c0130016 0xcc40c84f90856) (w 0x394c5588e791886 0x18dc1a48a851782 0x8641178aa1048a 0x10c014c6071e32)) (q (w 0x150c4a589510036 0x2c2f0895f0d06 0xa2019c023000e 0x178434180070a86) (w 0x273c00780298046 0x4401980090032 0x754009895f0016 0x73412e80008017))))) (q (q (q (q (w 0x3e440054001802e 0x46013800f91a6 0x2c01181ad11d1 0xec2848000802f) (w 0x310c0388dee8003 0x18dc5e083491cf2 0x8bc78c8563048a 0xb242f086070432)) (q (w 0x257c005803f007a 0x8c00986830022 0x2522013c003001e 0x257c4a3894b0052) (w 0x3c00d80130022 0x61c4d840338006 0x2e001800b0046 0x257c45680291155))) (q (q (w 0x1c019800b0002 0x44009800f0036 0x233c01488cc8003 0x257c0058001002e) (w 0x9c00d80130022 0x3a0c6cf4001801e 0x278a003cd7b0d52 0x2e0008891001a)) (q (w 0x44f1825312a9 0x11c0018030801b 0x35c0fd800c801f 0x2f4400d89e2801b) (w 0x26bc1e1800b0062 0x3400180470002 0x11c7bd80048017 0x3dec4a4400583a2)))) (q (q (q (w 0x140074011808e 0x1401589aa800b 0x16005800d00a6 0x276a005c0211115) (w 0x26a40058031004a 0xc023800d000a 0x255400489e2800b 0x2e00286d90002)) (q (w 0x2c4ef86d513b5 0x26aa002c001000a 0x2e02380030062 0x3a52006c00114c5) (w 0x1fec19f842d048e 0x1f3c3e982330462 0xb042448db5168a 0x3b2c7f1814f005e))) (q (q (w 0x4a400285e102a6 0x29c1d34013808e 0x3d843fa89ff042e 0x1cbc39c8a03060a) (w 0x147c00f82550026 0x11c00285e1036a 0x273c4af88d30027 0x5e00180191372)) (q (w 0x147c6828651194d 0x8d4652401f89ee 0x1c244b6833f1766 0x7407587eb0fde) (w 0x54c7658fe3029e 0x17840dd825509ee 0x2824003401d808e 0x74398872f1422)))))) (q (q (q (w 0x4a400b84f7003e 0x26ac4e789b90bc2 0x64002895f0016 0x1e0018001001a) (w 0x6400580651355 0xb40238005000e 0x3c5d340078002 0x4029800712aa)) (q (w 0x22fa005c0070012 0x227401c89530026 0x18c44a3894b127a 0x36001800b000a) (w 0x1cbc5088a091ed9 0x178427b801d0e62 0x4a400686cd12a6 0x86400a88790022))) (q (w 0x252c4a3893d12aa 0x144a2801b1292 0xc023800b000e 0x1c4aa86d50002) (w 0x380090002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,(R u101 (R Z1904 u69 69) 101),Z2803⟩,⟨⟨Z163,Z3931,Z163,Z163⟩,Z1129,Z2058,Z3105⟩,⟨⟨(R u106 Z492 106),Z4015,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1439 92),(R u106 Z2361 106),Z3321⟩,⟨⟨Z694,Z4107,Z694,Z694⟩,(R u106 Z1749 106),(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,(R u101 Z1940 101),Z2849⟩,⟨⟨(R Z270 u5 5),Z3948,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R u106 Z2161 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u27 Z518 27),(R Z4035 u32 32),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1506,Z2390,Z3388⟩,⟨⟨Z745,Z4133,Z745,Z745⟩,Z1782,Z2644,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1020 92),(R u101 Z1987 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z376,(R Z3967 u79 79),Z376,Z376⟩,(R u57 (R u27 Z1251 27) 57),(R Z2217 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z4067 u32 32),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1545,(R Z2434 u79 79),Z3452⟩,⟨⟨(R Z798 u32 32),Z4149,(R Z798 u32 32),(R Z798 u32 32)⟩,Z1817,Z2688,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),Z2026,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),(R Z3988 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1326 92),(R u101 Z2313 101),(R u128 Z3302 128)⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,(R u128 (R u92 Z1650 92) 128),Z2488,Z3510⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1865 u108 108),Z2764,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,Z931,(R u37 Z1908 37),Z2812⟩,⟨⟨Z176,Z3935,Z176,Z176⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z500 106),Z4021,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u92 (R Z1444 u91 91) 92),(R u106 Z2368 106),Z3327⟩,⟨⟨Z707,(R Z4111 u60 60),Z707,Z707⟩,Z1754,Z2613,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z983 u91 91),(R u37 Z1959 37),Z2854⟩,⟨⟨(R Z296 u69 69),Z3953,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u32 32),(R (R u106 Z2168 106) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4040,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1518,Z2395,Z3408⟩,⟨⟨Z750,Z4137,Z750,Z750⟩,Z1796,Z2675,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u101 Z1997 101),(R u128 Z2893 128)⟩,⟨⟨Z401,(R Z3972 u79 79),Z401,Z401⟩,(R Z1282 u91 91),(R Z2221 u108 108),(R u128 Z3245 128)⟩,⟨⟨Z576,(R Z4072 u32 32),Z576,Z576⟩,(R u27 Z1566 27),Z2444,Z3465⟩,⟨⟨Z816,Z4153,Z816,Z816⟩,Z1831,Z2692,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3915 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2325,(R u128 Z3306 128)⟩,⟨⟨(R Z643 u5 5),Z4093,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3517⟩,⟨Z894,(R Z1869 u108 108),Z2768,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u101 Z1932 101),Z2823⟩,⟨⟨Z182,Z3939,Z182,Z182⟩,(R u21 Z1145 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z504 106),Z4026,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1452 21),Z2379,Z3335⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,Z1761,(R (R Z2619 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u37 Z1969 37),Z2859⟩,⟨⟨Z308,(R Z3958 u60 60),Z308,Z308⟩,Z1226,Z2185,(R u128 Z3200 128)⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,(R Z1524 u32 32),Z2406,Z3433⟩,⟨⟨Z781,Z4141,Z781,Z781⟩,Z1800,Z2679,Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z2009,(R u57 Z2924 57)⟩,⟨⟨Z405,(R Z3977 u79 79),Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),(R u128 Z3294 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4076 u32 32) u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u27 Z1572 27),(R Z2459 u64 64),Z3488⟩,⟨⟨Z822,(R Z4157 u60 60),Z822,Z822⟩,(R (R Z1843 u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3719⟩⟩,⟨⟨⟨Z150,(R Z3919 u79 79),Z150,Z150⟩,(R u85 Z1103 85),Z2044,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z470,Z4004,Z470,Z470⟩,(R (R u27 Z1367 27) u59 59),Z2339,(R u128 Z3310 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4098 u60 60),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3524⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z2778,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z945 27),(R u101 Z1936 101),Z2832⟩,⟨⟨Z187,Z3943,Z187,Z187⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨⟨Z513,Z4030,Z513,Z513⟩,(R u85 Z1478 85),Z2386,Z3351⟩,⟨⟨Z721,Z4129,Z721,Z721⟩,Z1772,Z2639,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1974 37),Z2875⟩,⟨⟨Z336,(R Z3962 u79 79),Z336,Z336⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,Z1538,Z2420,Z3439⟩,⟨⟨Z788,(R Z4145 u60 60),Z788,Z788⟩,Z1810,Z2684,Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3897 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),Z2019,(R u57 Z2928 57)⟩,⟨⟨Z429,Z3982,Z429,Z429⟩,(R u92 Z1315 92),(R u101 Z2304 101),(R u128 Z3298 128)⟩,⟨⟨(R u92 Z599 92),Z4080,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1588,(R u128 Z2469 128),Z3501⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1850,(R u101 (R u85 Z2742 85) 101),Z3735⟩⟩,⟨⟨⟨Z158,(R Z3925 u32 32),Z158,Z158⟩,(R u85 Z1108 85),Z2050,(R u121 Z3036 121)⟩,⟨⟨(R Z481 u42 42),(R Z4011 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u92 Z1435 92),Z2349,(R u128 Z3316 128)⟩,⟨⟨Z684,Z4102,Z684,Z684⟩,Z1724,Z2586,Z3563⟩,⟨Z908,(R u101 Z1894 101),Z2796,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,Z928,Z1905,Z2804⟩,⟨⟨Z164,Z3932,Z164,Z164⟩,(R u21 Z1130 21),Z2061,(R u57 Z3106 57)⟩,⟨⟨(R u106 Z495 106),Z4016,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1440 92),(R u106 Z2362 106),Z3322⟩,⟨⟨Z695,Z4108,Z695,Z695⟩,Z1750,(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1941 101),Z2850⟩,⟨⟨Z284,Z3949,Z284,Z284⟩,Z1189,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,Z1507,Z2391,Z3395⟩,⟨⟨Z746,Z4134,Z746,Z746⟩,Z1785,Z2645,Z3635⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,(R u92 Z1023 92),(R u101 Z1988 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z379,(R Z3968 u79 79),Z379,Z379⟩,(R u121 Z1268 121),(R Z2218 u108 108),(R Z3237 u59 59)⟩,⟨⟨Z565,(R Z4069 u32 32),Z565,Z565⟩,Z1550,Z2435,Z3456⟩,⟨⟨(R Z801 u32 32),Z4150,(R Z801 u32 32),(R Z801 u32 32)⟩,Z1818,Z2689,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2028,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z446 65),Z3991,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1328 92),(R u101 Z2316 101),(R u128 Z3303 128)⟩,⟨⟨Z621,Z4088,Z621,Z621⟩,(R u128 (R u92 Z1651 92) 128),(R u57 Z2490 57),Z3512⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4166 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1866 u108 108),Z2765,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u37 Z1910 37),Z2813⟩,⟨⟨Z177,Z3936,Z177,Z177⟩,(R u21 Z1141 21),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨⟨(R u106 Z501 106),Z4022,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u92 (R Z1445 u91 91) 92),(R u106 Z2372 106),Z3328⟩,⟨⟨Z710,Z4112,Z710,Z710⟩,(R u106 Z1755 106),(R (R Z2615 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z984 u91 91),(R u37 Z1960 37),Z2855⟩,⟨⟨(R Z298 u69 69),Z3954,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1206 u32 32),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u128 Z3186 128)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1519,Z2398,Z3412⟩,⟨⟨Z777,(R Z4138 u60 60),Z777,Z777⟩,Z1797,Z2676,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R u128 Z2899 128)⟩,⟨⟨Z402,(R Z3973 u79 79),Z402,Z402⟩,Z1288,Z2222,Z3263⟩,⟨⟨(R Z586 u28 28),(R Z4073 u32 32),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1569,Z2450,Z3467⟩,⟨⟨Z817,Z4154,Z817,Z817⟩,(R (R Z1839 u44 44) u52 52),Z2693,Z3703⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,(R u21 Z1081 21),Z2034,(R u121 Z2942 121)⟩,⟨⟨Z460,Z3999,Z460,Z460⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2329,(R u128 Z3307 128)⟩,⟨⟨(R Z644 u5 5),Z4095,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3519⟩,⟨Z896,(R Z1870 u108 108),Z2770,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z941 27),(R u101 Z1933 101),Z2824⟩,⟨⟨Z183,(R Z3940 u79 79),Z183,Z183⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3138 121)⟩,⟨⟨(R u106 Z505 106),Z4027,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1456 21),Z2382,Z3337⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,Z1765,Z2630,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u37 Z1970 37),Z2862⟩,⟨⟨(R Z323 u5 5),Z3959,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,(R (R Z2191 u44 44) u59 59),Z3204⟩,⟨⟨(R u27 Z531 27),Z4045,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1529,Z2409,Z3434⟩,⟨⟨Z782,Z4142,Z782,Z782⟩,Z1801,Z2681,Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z406,(R (R Z3978 u60 60) u79 79),Z406,Z406⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),(R u128 Z3295 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4077 u32 32),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1573,(R (R Z2460 u44 44) u64 64),Z3491⟩,⟨⟨Z823,Z4158,Z823,Z823⟩,(R (R Z1844 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3721⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R u85 Z1105 85),Z2045,(R u121 Z3026 121)⟩,⟨⟨Z471,Z4007,Z471,Z471⟩,(R u92 Z1431 92),Z2343,(R u128 Z3311 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4099,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3525⟩,⟨Z901,(R u101 Z1889 101),Z2790,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R u101 Z1937 101),Z2837⟩,⟨⟨Z188,Z3944,Z188,Z188⟩,(R u85 Z1167 85),(R u106 Z2148 106),Z3155⟩,⟨⟨(R u27 Z515 27),(R Z4031 u60 60),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1481 85),Z2387,Z3353⟩,⟨⟨Z723,(R Z4130 u60 60),Z723,Z723⟩,Z1773,Z2641,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1014 u28 28) u52 52),Z1983,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z3963 u79 79),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4049,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1539,Z2425,Z3445⟩,⟨⟨Z790,Z4146,Z790,Z790⟩,Z1811,Z2685,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z3983,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1316 92),(R u101 Z2307 101),(R u128 Z3299 128)⟩,⟨⟨(R u92 Z605 92),Z4083,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1633 92),(R u128 Z2475 128),Z3505⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4162 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1854,(R u101 (R u85 Z2745 85) 101),Z3742⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,(R u85 Z1109 85),Z2054,(R u121 Z3037 121)⟩,⟨⟨(R Z484 u42 42),(R Z4012 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u92 Z1436 92),(R Z2351 u42 42),Z3317⟩,⟨⟨Z687,Z4104,Z687,Z687⟩,Z1728,(R Z2588 u122 122),Z3564⟩,⟨Z922,(R u101 Z1895 101),Z2797,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,(R u37 Z1906 37),Z2806⟩,⟨⟨Z172,Z3933,Z172,Z172⟩,(R u21 Z1131 21),Z2064,(R u57 Z3111 57)⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,(R u92 (R Z1441 u91 91) 92),(R u106 Z2366 106),Z3323⟩,⟨⟨Z697,Z4109,Z697,Z697⟩,(R u106 Z1752 106),Z2594,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1957,Z2851⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,Z1195,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u27 Z520 27),Z4037,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1510,Z2392,Z3397⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,Z1787,Z2646,Z3639⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z1027,(R u101 Z1995 101),(R u128 Z2887 128)⟩,⟨⟨Z396,(R Z3969 u79 79),Z396,Z396⟩,(R u121 Z1271 121),(R Z2219 u108 108),(R u128 Z3239 128)⟩,⟨⟨Z566,(R Z4070 u32 32),Z566,Z566⟩,Z1553,Z2437,Z3458⟩,⟨⟨Z814,(R Z4151 u60 60),Z814,Z814⟩,Z1819,Z2690,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2029,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1339 u122 122),(R u101 Z2317 101),(R u128 Z3304 128)⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,Z1659,Z2511,Z3514⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4167,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1867,Z2766,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z933,(R u37 Z1911 37),Z2814⟩,⟨⟨Z178,(R Z3937 u60 60),Z178,Z178⟩,(R u21 Z1142 21),(R Z2086 u42 42),(R u57 Z3124 57)⟩,⟨⟨Z502,Z4024,Z502,Z502⟩,Z1447,(R u106 Z2373 106),Z3331⟩,⟨⟨Z713,Z4113,Z713,Z713⟩,(R u106 Z1756 106),(R (R Z2616 u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u37 Z1961 37),Z2856⟩,⟨⟨Z300,Z3955,Z300,Z300⟩,Z1218,Z2170,(R u128 Z3187 128)⟩,⟨⟨(R u27 Z528 27),Z4042,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1520,Z2399,Z3417⟩,⟨⟨Z778,Z4139,Z778,Z778⟩,Z1798,Z2677,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R u101 Z1999 101),Z2908⟩,⟨⟨Z403,(R Z3974 u79 79),Z403,Z403⟩,Z1305,Z2276,(R u128 Z3291 128)⟩,⟨⟨(R Z587 u44 44),(R Z4074 u32 32),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u27 Z1570 27),(R (R Z2456 u44 44) u64 64),Z3470⟩,⟨⟨Z819,Z4155,Z819,Z819⟩,(R Z1840 u44 44),Z2695,Z3716⟩⟩,⟨⟨⟨Z141,Z3917,Z141,Z141⟩,(R u21 Z1083 21),Z2042,(R u121 Z2943 121)⟩,⟨⟨Z462,Z4000,Z462,Z462⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2332,(R u128 Z3308 128)⟩,⟨⟨Z651,Z4096,Z651,Z651⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3521⟩,⟨Z897,(R u37 Z1876 37),Z2771,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,(R u101 Z1934 101),Z2829⟩,⟨⟨Z185,Z3941,Z185,Z185⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,(R u21 Z1467 21),Z2383,Z3339⟩,⟨⟨Z719,Z4127,Z719,Z719⟩,Z1770,Z2633,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u37 Z1971 37),Z2863⟩,⟨⟨(R Z326 u5 5),Z3960,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1230,(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u27 Z532 27),Z4046,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1532,Z2413,Z3436⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,Z1808,Z2682,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z2016,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z408 1),(R Z3979 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),(R u37 Z2296 37),(R u128 Z3296 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4078 u32 32),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1577 u32 32),(R (R Z2461 u44 44) u64 64),Z3495⟩,⟨⟨(R Z824 u79 79),Z4159,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1845,(R u37 (R u21 Z2720 21) 37),Z3722⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R u85 Z1106 85),Z2048,(R u121 Z3027 121)⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R u92 Z1432 92),Z2344,(R u128 Z3312 128)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u101 (R u65 Z1704 65) 101),(R Z2566 u58 58),Z3545⟩,⟨Z903,(R u101 Z1890 101),Z2791,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R u27 Z954 27),(R u101 Z1938 101),Z2838⟩,⟨⟨Z247,(R Z3946 u32 32),Z247,Z247⟩,(R u85 Z1168 85),(R u106 Z2150 106),Z3158⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,(R u85 Z1490 85),Z2388,Z3380⟩,⟨⟨Z736,Z4131,Z736,Z736⟩,Z1774,Z2642,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3964 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1245 57),Z2214,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z4065 u32 32),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1540,(R Z2430 u79 79),Z3446⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,Z1813,Z2686,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3903 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z2023,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1317 92),(R u101 Z2310 101),(R u128 Z3300 128)⟩,⟨⟨(R Z613 u108 108),Z4084,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u128 Z1642 128),(R u128 Z2477 128),Z3508⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4163,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1856,(R u101 (R u85 Z2746 85) 101),Z3745⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,(R u85 Z1111 85),Z2055,(R u121 Z3039 121)⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,(R u92 Z1437 92),(R Z2354 u42 42),Z3318⟩,⟨⟨Z688,Z4105,Z688,Z688⟩,(R Z1734 u42 42),(R Z2589 u122 122),Z3566⟩,⟨Z924,(R u101 Z1898 101),Z2798,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,(R u37 Z1907 37),Z2811⟩,⟨⟨Z174,Z3934,Z174,Z174⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z498 106),(R Z4019 u32 32),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u92 (R Z1442 u91 91) 92),(R u106 Z2367 106),Z3325⟩,⟨⟨Z698,Z4110,Z698,Z698⟩,(R u106 Z1753 106),Z2607,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,Z981,Z1958,Z2853⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,Z1201,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z521,Z4038,Z521,Z521⟩,Z1517,Z2394,Z3401⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,Z1788,Z2674,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 Z1029 92),(R u101 Z1996 101),(R u128 Z2890 128)⟩,⟨⟨Z400,(R Z3971 u79 79),Z400,Z400⟩,(R u121 Z1280 121),(R Z2220 u108 108),(R u128 Z3242 128)⟩,⟨⟨Z567,(R Z4071 u32 32),Z567,Z567⟩,(R u27 Z1565 27),Z2439,Z3460⟩,⟨⟨Z815,Z4152,Z815,Z815⟩,Z1822,Z2691,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2030,(R u121 Z2940 121)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u27 Z1358 27),(R u101 Z2320 101),(R u128 Z3305 128)⟩,⟨⟨(R Z642 u5 5),Z4090,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3515⟩,⟨Z883,(R Z1868 u108 108),Z2767,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,(R u37 Z1913 37),Z2815⟩,⟨⟨Z180,Z3938,Z180,Z180⟩,(R u21 Z1144 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3132 121)⟩,⟨⟨(R u106 Z503 106),Z4025,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1449 21),(R u106 Z2374 106),Z3333⟩,⟨⟨Z715,Z4124,Z715,Z715⟩,(R u106 Z1758 106),(R (R Z2618 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z990,(R u37 Z1962 37),Z2858⟩,⟨⟨Z305,Z3957,Z305,Z305⟩,Z1225,Z2181,(R u128 Z3198 128)⟩,⟨⟨(R u27 Z529 27),Z4043,(R u27 Z529 27),(R u27 Z529 27)⟩,(R Z1521 u32 32),Z2401,Z3432⟩,⟨⟨Z779,Z4140,Z779,Z779⟩,Z1799,Z2678,Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z404,(R Z3975 u79 79),Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R u128 Z3292 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4075 u32 32),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u27 Z1571 27),(R (R Z2458 u44 44) u64 64),Z3471⟩,⟨⟨Z820,(R Z4156 u60 60),Z820,Z820⟩,(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3718⟩⟩,⟨⟨⟨Z149,Z3918,Z149,Z149⟩,(R u21 Z1085 21),Z2043,(R u121 Z2944 121)⟩,⟨⟨Z465,Z4002,Z465,Z465⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2333,(R u128 Z3309 128)⟩,⟨⟨Z654,(R Z4097 u60 60),Z654,Z654⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3522⟩,⟨Z898,(R u37 Z1885 37),Z2776,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z944 27),(R u101 Z1935 101),Z2830⟩,⟨⟨Z186,Z3942,Z186,Z186⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,Z1470,Z2385,Z3341⟩,⟨⟨Z720,Z4128,Z720,Z720⟩,Z1771,Z2636,Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),Z2869⟩,⟨⟨Z333,(R Z3961 u79 79),Z333,Z333⟩,Z1235,(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨Z542,(R Z4047 u60 60),Z542,Z542⟩,Z1533,Z2414,Z3437⟩,⟨⟨Z786,Z4144,Z786,Z786⟩,Z1809,Z2683,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),Z2017,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),(R Z3980 u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1314 u28 28) u58 58),Z2299,(R u128 Z3297 128)⟩,⟨⟨(R u92 Z594 92),Z4079,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1583,(R u128 Z2464 128),Z3500⟩,⟨⟨(R Z826 u79 79),Z4160,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1848,(R u101 (R u85 Z2736 85) 101),Z3724⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R u85 Z1107 85),Z2049,(R u121 Z3028 121)⟩,⟨⟨Z476,Z4010,Z476,Z476⟩,(R u92 Z1433 92),Z2345,(R u128 Z3314 128)⟩,⟨⟨Z681,Z4101,Z681,Z681⟩,Z1712,(R (R Z2567 u52 52) u58 58),Z3550⟩,⟨Z906,(R u101 Z1891 101),Z2792,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z956 27),(R u101 Z1939 101),Z2839⟩,⟨⟨Z265,Z3947,Z265,Z265⟩,(R u85 Z1171 85),(R u106 Z2152 106),Z3178⟩,⟨⟨Z517,Z4033,Z517,Z517⟩,Z1500,Z2389,Z3384⟩,⟨⟨Z740,Z4132,Z740,Z740⟩,Z1775,Z2643,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1017 92),(R u101 Z1986 101),(R Z2882 u52 52)⟩,⟨⟨Z353,(R (R Z3966 u32 32) u79 79),Z353,Z353⟩,(R u57 (R u27 Z1248 27) 57),Z2215,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R Z4066 u32 32),(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1543,(R Z2432 u79 79),Z3447⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,Z1814,Z2687,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),Z2025,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),(R Z3987 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1325 92),(R u101 Z2311 101),(R u128 Z3301 128)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R u128 (R u92 Z1645 92) 128),(R Z2483 u108 108),Z3509⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4164,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1863,Z2753,Z3746⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,(R u85 Z1112 85),Z2056,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u106 Z489 106),Z4014,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u92 Z1438 92),(R u106 Z2356 106),Z3319⟩,⟨⟨Z689,Z4106,Z689,Z689⟩,(R Z1737 u42 42),(R Z2591 u122 122),Z3568⟩,⟨Z925,(R u101 Z1901 101),Z2802,Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

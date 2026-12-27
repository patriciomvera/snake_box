import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743048 : Store4 := (node (node (node (node (node (lf 57349) (lf 16845873339) (lf 1941613) (lf 3219847)) (node (lf 98966046916740) (lf 6912860231) (lf 811059) (lf 17046683676)) (node (lf 56627600613383) (lf 6510223377) (lf 3187075) (lf 14362894422)) (node (lf 4228243471) (lf 17114587351) (lf 3350935) (lf 4228243471))) (node (node (lf 2483200005) (lf 12685058221) (lf 139104396091565) (lf 229392)) (node (lf 13745439023113) (lf 180324605132808) (lf 8523849851) (lf 16107044899)) (node (lf 8486322024707362447522) (lf 14094467220) (lf 3358995) (lf 14362083414)) (node (lf 11879702697) (lf 1603340847750594596) (lf 3293515) (lf 11879702697))) (node (node (lf 13355786375) (lf 2089151) (lf 110620845065368920025317422) (lf 1335320)) (node (lf 1351843) (lf 7315529805) (lf 1711436586065559612) (lf 11275165736)) (node (lf 8560081976655523119240) (lf 6376087635) (lf 3326247) (lf 17046683744)) (node (lf 6863008549520194945170) (lf 131407277777095) (lf 3514795) (lf 6863008549520194945170))) (node (node (lf 1216014783430647814) (lf 680003) (lf 1657386792662171696) (lf 286748)) (node (lf 95119098552453) (lf 7449731087) (lf 1153061709118554334) (lf 16644472884)) (node (lf 7315267629) (lf 16980353229) (lf 3326257) (lf 2031723)) (node (lf 1396149973036711974) (lf 132506789388457) (lf 3211631) (lf 1396149973036711974)))) (node (node (node (lf 1204357) (lf 1548349) (lf 68727060930637) (lf 3441021)) (node (lf 30238247673863) (lf 56630687948871) (lf 2056403) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 3260675) (lf 15302418532)) (node (lf 12819243183) (lf 193520556818524) (lf 3342661) (lf 12819243183))) (node (node (lf 13221568645) (lf 1564735) (lf 130307497500845) (lf 12214255632)) (node (lf 153933305790472) (lf 1695949) (lf 8523833403) (lf 16912449571)) (node (lf 1384489) (lf 52232641470535) (lf 3473689) (lf 15772336214)) (node (lf 16174686377) (lf 128108474179749) (lf 3424599) (lf 16174686377))) (node (node (lf 1122313) (lf 12819292335) (lf 132507192058063) (lf 548888)) (node (lf 1351717) (lf 7315496973) (lf 1153060609606910140) (lf 138549740404776)) (node (lf 10994736881380318609442) (lf 16846135515) (lf 3457321) (lf 131956697071716)) (node (lf 1387141674136125460) (lf 1071984270166999238) (lf 3391845) (lf 1387141674136125460))) (node (node (lf 10134659219) (lf 1728707) (lf 141303419363565) (lf 12214255644)) (node (lf 125905424130181) (lf 16040730831) (lf 1148555359906676926) (lf 13087719478)) (node (lf 11879686309) (lf 69825498701915) (lf 3473717) (lf 17046683755)) (node (lf 105015642841255) (lf 1080992019110461608) (lf 3342703) (lf 105015642841255)))) (node (node (node (lf 1335431) (lf 33538661785629) (lf 68726792429613) (lf 3359103)) (node (lf 47832446984199) (lf 118211393151111) (lf 1728691) (lf 786467)) (node (lf 127005338443943) (lf 1728659) (lf 3416479) (lf 16107044931)) (node (lf 8781505959783715618958) (lf 1859683) (lf 3408201) (lf 8781505959783715618958))) (node (node (lf 1105927) (lf 12819325111) (lf 1957999) (lf 15301640208)) (node (lf 14698111123) (lf 1695939) (lf 17114816731) (lf 98967321215016)) (node (lf 1333091880732508196) (lf 1540278906820018198) (lf 3293467) (lf 139652339056726)) (node (lf 3557187603) (lf 1062975421309026468) (lf 3244381) (lf 3557187603))) (node (node (lf 1677795333) (lf 12819341489) (lf 132507191861423) (lf 15301640216)) (node (lf 55528894308389) (lf 14832738501) (lf 2089087) (lf 13087703092)) (node (lf 1925293) (lf 53332555816989) (lf 3195179) (lf 15435915366)) (node (lf 103366241173668) (lf 1071983720075411622) (lf 3539301) (lf 103366241173668))) (node (node (lf 15944596496403) (lf 6778560517) (lf 9445818464107210014896) (lf 786460)) (node (lf 6641602578041397330052) (lf 1712209) (lf 141304358969585) (lf 126456051843126)) (node (lf 15906349229) (lf 69825364451415) (lf 3408183) (lf 139654083887216)) (node (lf 104465886920854) (lf 893035) (lf 3457393) (lf 104465886920854)))) (node (node (node (lf 873787397950718084) (lf 11658617006051033448476) (lf 139104396091621) (lf 3473791)) (node (lf 12282159239) (lf 5436399685) (lf 2097401) (lf 15435874339)) (node (lf 100617059360903) (lf 14161584277) (lf 3383707) (lf 16912449603)) (node (lf 62125695672361) (lf 8634112179769926238370) (lf 3539273) (lf 62125695672361))) (node (node (lf 2617434119) (lf 1564855) (lf 69826572574799) (lf 16912449552)) (node (lf 1826959) (lf 1053962173398220994) (lf 2072701) (lf 117659019165736)) (node (lf 1333091880732491784) (lf 118211594469526) (lf 3309861) (lf 1925216)) (node (lf 12550840499) (lf 1612349146651181126) (lf 3408225) (lf 12550840499))) (node (node (lf 2751602697) (lf 140750240579760) (lf 8855513644349823500462) (lf 16107044888)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 1720444884831944766) (lf 126455917625396)) (node (lf 1532067) (lf 68725987057693) (lf 3506479) (lf 138553901154406)) (node (lf 103366241058964) (lf 136905372803303) (lf 3506535) (lf 103366241058964))) (node (node (lf 29138736029701) (lf 15369543813) (lf 1007715) (lf 1925148)) (node (lf 30239724216359) (lf 6510223437) (lf 17249050873) (lf 16644489270)) (node (lf 7449485359) (lf 14967070935) (lf 3522871) (lf 7449485359)) (node (lf 4094124083) (lf 1941739) (lf 3359091) (lf 4094124083))))) (node (node (node (node (lf 155655) (lf 16845889723) (lf 68727060930661) (lf 3375485)) (node (lf 1237015) (lf 6912925767) (lf 679987) (lf 11274616867)) (node (lf 56628540203047) (lf 7583965201) (lf 3195139) (lf 786499)) (node (lf 7449600047) (lf 17114587343) (lf 3547567) (lf 7449600047))) (node (node (lf 4630683653) (lf 16980091061) (lf 132507057627309) (lf 1335312)) (node (lf 1261021641035644936) (lf 180325276237832) (lf 8389615707) (lf 16107462768)) (node (lf 8486285992611741450374) (lf 120960373522580) (lf 3375385) (lf 125358687682646)) (node (lf 16174686383) (lf 1603336999258325028) (lf 3342667) (lf 16174686383))) (node (node (lf 11208417415) (lf 12819325111) (lf 110621361578709332567638062) (lf 11274616856)) (node (lf 1368227) (lf 6241755205) (lf 14020088513050138345532) (lf 15771959336)) (node (lf 1044928033423917192) (lf 6376087579) (lf 3375401) (lf 126459138850916)) (node (lf 1482805) (lf 131407277777063) (lf 3539297) (lf 1482805))) (node (node (lf 13892968591) (lf 811075) (lf 13577312605488510795824) (lf 1335324)) (node (lf 125905692598437) (lf 100949364644900102929432590) (lf 1153061709118554302) (lf 138550545711156)) (node (lf 4094009381) (lf 138553297944780) (lf 3375413) (lf 2031851)) (node (lf 1396149973036711958) (lf 136904835899561) (lf 3244399) (lf 1396149973036711958)))) (node (node (node (lf 1335429) (lf 33539064504349) (lf 68727060930605) (lf 3473789)) (node (lf 47830433718279) (lf 56630687883271) (lf 2056371) (lf 1335363)) (node (lf 88859811120685952352403462) (lf 5839151123) (lf 3293443) (lf 15435874371)) (node (lf 12819226791) (lf 1585320401457348688) (lf 3211591) (lf 12819226791))) (node (node (lf 11074183301) (lf 69823216705591) (lf 8855504637150434525356) (lf 1597456)) (node (lf 153933305774088) (lf 1679555) (lf 17114833147) (lf 16912769148)) (node (lf 26940786663461) (lf 52232641372183) (lf 3490073) (lf 131955757547606)) (node (lf 1466419) (lf 1062977070778040516) (lf 3473751) (lf 1466419))) (node (node (lf 22541666164743) (lf 140200551833775) (lf 132507192058031) (lf 1597464)) (node (lf 29140078370853) (lf 14027432133) (lf 1153060609606779068) (lf 139649252048936)) (node (lf 1433773) (lf 9224371956933029675162) (lf 3506473) (lf 16644866148)) (node (lf 1387137825643986964) (lf 1071984270166999206) (lf 3424613) (lf 1387137825643986964))) (node (node (lf 12013707411) (lf 1859779) (lf 132507192107185) (lf 548892)) (node (lf 125906229502117) (lf 14966972615) (lf 141304359002361) (lf 117659958689846)) (node (lf 15906250925) (lf 53332690001999) (lf 3506485) (lf 17047576702)) (node (lf 104465887019174) (lf 1117020816129425576) (lf 3375473) (lf 104465887019174)))) (node (node (node (lf 1597575) (lf 68723570810925) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 12282159251) (lf 127008023044231) (lf 137454121795762) (lf 1335392)) (node (lf 100616656707719) (lf 14698602707) (lf 3449251) (lf 16107724912)) (node (lf 1450033) (lf 6913040483) (lf 3424585) (lf 1450033))) (node (node (lf 1543577607) (lf 1564859) (lf 69826572574823) (lf 15435874320)) (node (lf 10478164998020038606868) (lf 1794255) (lf 17114816699) (lf 100066832859176)) (node (lf 10920688686960707141640) (lf 1540282755446259734) (lf 3490077) (lf 15301640288)) (node (lf 3959873587) (lf 1062977070777794724) (lf 3211615) (lf 3959873587))) (node (node (lf 2751537157) (lf 1564861) (lf 140203773452495) (lf 15435874328)) (node (lf 55528088969221) (lf 15906480325) (lf 69826438225983) (lf 117659824472116)) (node (lf 1433763) (lf 68725718605853) (lf 3244331) (lf 15772467302)) (node (lf 103366241173652) (lf 132506789404901) (lf 3359079) (lf 103366241173652))) (node (node (lf 29138736029715) (lf 11953940561512599404548) (lf 9445818464107209818288) (lf 15301640220)) (node (lf 8412490009117514285188) (lf 6510223439) (lf 17249067257) (lf 12214689846)) (node (lf 1433647) (lf 69825364418639) (lf 3424567) (lf 16913465468)) (node (lf 855784546461073558) (lf 909419) (lf 3482023) (lf 855784546461073558)))) (node (node (node (lf 872488965) (lf 12685107381) (lf 132507057823949) (lf 3506559)) (node (lf 14429642887) (lf 4765294601) (lf 2040040) (lf 15436374118)) (node (lf 127005875364007) (lf 14832672917) (lf 3244301) (lf 16913031292)) (node (lf 62125695639569) (lf 1876069) (lf 3162443) (lf 62125695639569))) (node (node (lf 4765048839) (lf 17114325175) (lf 69826572574767) (lf 17046683664)) (node (lf 303139) (lf 1679437) (lf 68726792364093) (lf 11275075624)) (node (lf 128104447402149) (lf 122060220711062) (lf 3211559) (lf 16107044960)) (node (lf 12148170899) (lf 1612349146651181094) (lf 3440993) (lf 12148170899))) (node (node (lf 2751668233) (lf 1597507) (lf 9372026984762365821102) (lf 2031640)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 1720444884026638398) (lf 12080472116)) (node (lf 1053944579064430754) (lf 68725718491165) (lf 3178801) (lf 139653412798566)) (node (lf 1499191) (lf 132506789404841) (lf 3539303) (lf 1499191))) (node (node (lf 29139004465157) (lf 1026932878448541828) (lf 1007699) (lf 16107044892)) (node (lf 56628003282983) (lf 7583965261) (lf 17249050865) (lf 138550679928886)) (node (lf 4228243495) (lf 17114587355) (lf 3178813) (lf 4228243495)) (node (lf 8254890043) (lf 1958123) (lf 3252619) (lf 8254890043))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824091) (lf 62129722662989) (lf 3391869)) (node (lf 30238247673875) (lf 5839052807) (lf 1666398938913718322) (lf 11275624488)) (node (lf 56628540137479) (lf 62128917192721) (lf 3227907) (lf 1597536)) (node (lf 91277957943850287122137102) (lf 1585320401457348688) (lf 3178821) (lf 91277957943850287122137102))) (node (node (lf 4630814725) (lf 16980091053) (lf 139104127590605) (lf 11274616848)) (node (lf 153933305790484) (lf 180325276221448) (lf 8389615675) (lf 2031651)) (node (lf 8486322021408760414342) (lf 14765555860) (lf 3408153) (lf 126458199326806)) (node (lf 11879686313) (lf 1603340847750348836) (lf 3359055) (lf 11879686313))) (node (node (lf 13355901063) (lf 140200551866551) (lf 110621361574202983892762670) (lf 12080021528)) (node (lf 1466531) (lf 7315497029) (lf 1711436585126035516) (lf 131952670539816)) (node (lf 1044931881915957384) (lf 8255135771) (lf 3408169) (lf 15301697636)) (node (lf 33538661720085) (lf 128108608413863) (lf 3309923) (lf 33538661720085))) (node (node (lf 10035389090457605750792) (lf 1614019) (lf 1657386792661942320) (lf 11274616860)) (node (lf 99517145063557) (lf 14027448519) (lf 1153061709118423230) (lf 139650057355316)) (node (lf 7315234853) (lf 1826911) (lf 3391797) (lf 16912449643)) (node (lf 1396146124410372118) (lf 136905372803241) (lf 3285391) (lf 1396146124410372118)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 62129722466349) (lf 3506557)) (node (lf 47832447000599) (lf 98531217821735768159698950) (lf 1859795) (lf 1597603)) (node (lf 100617059377319) (lf 1761491) (lf 3326211) (lf 15436636262)) (node (lf 16040452263) (lf 193520556818512) (lf 3227975) (lf 16040452263))) (node (node (lf 13221666949) (lf 69823216672815) (lf 9298240007368015970476) (lf 14362001424)) (node (lf 1270064576834273307) (lf 1794253) (lf 16980599003) (lf 17046683683)) (node (lf 26940786663433) (lf 1540282755446358086) (lf 3522841) (lf 16644751446)) (node (lf 3691421747) (lf 1062977070778040484) (lf 3490135) (lf 3691421747))) (node (node (lf 1677795335) (lf 17114325175) (lf 140203907735759) (lf 14362001432)) (node (lf 55528357437477) (lf 14832771277) (lf 1139548160517701820) (lf 100067638165556)) (node (lf 1417379) (lf 1810525) (lf 3522857) (lf 138553766936676)) (node (lf 1387141674136010772) (lf 1044962122311188646) (lf 3457381) (lf 1387141674136010772))) (node (node (lf 7748434236364146507923) (lf 1613893) (lf 132507192074417) (lf 1597468)) (node (lf 125905692565637) (lf 16040714439) (lf 141304359002353) (lf 12214599734)) (node (lf 12684992677) (lf 69825498701911) (lf 3522869) (lf 16644964464)) (node (lf 104465887019158) (lf 1117024664621465768) (lf 3408241) (lf 104465887019158)))) (node (node (node (lf 1335443) (lf 68723570810909) (lf 110016824881924623630434348) (lf 3408255)) (node (lf 14429642899) (lf 963883583311200390) (lf 17181909224) (lf 15301640227)) (node (lf 127005875314855) (lf 14430134419) (lf 3514795) (lf 2031683)) (node (lf 62125695688745) (lf 106993846205060452603936802) (lf 3457353) (lf 62125695688745))) (node (node (lf 4764803079) (lf 17114325179) (lf 62129856897103) (lf 16107044880)) (node (lf 10478164998020038557708) (lf 1925327) (lf 16846119099) (lf 11274838056)) (node (lf 1333088032240467976) (lf 122060220809414) (lf 3178789) (lf 15435874400)) (node (lf 3691405331) (lf 1892455) (lf 3318163) (lf 3691405331))) (node (node (lf 22541666230281) (lf 1548465) (lf 140203773452463) (lf 876568)) (node (lf 55528894341157) (lf 15906611405) (lf 1720444884832075870) (lf 12080382004)) (node (lf 1532079) (lf 68725987057741) (lf 3309867) (lf 131956831289446)) (node (lf 99517749035156) (lf 136904835916005) (lf 3424615) (lf 99517749035156))) (node (node (lf 15944596496389) (lf 15369609413) (lf 9445818464106941382832) (lf 15435874332)) (node (lf 8412526037914533249156) (lf 7583965263) (lf 17249067249) (lf 15772074038)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 3473719) (lf 17047683198)) (node (lf 1531963) (lf 876643) (lf 3506545) (lf 1531963)))) (node (node (node (lf 1409359877) (lf 16980091067) (lf 132507057823917) (lf 3539327)) (node (lf 14429905047) (lf 5436383241) (lf 17181909224) (lf 1335403)) (node (lf 127005875298439) (lf 14765670596) (lf 3293455) (lf 17046683715)) (node (lf 11215841098488869093392) (lf 59930162274341) (lf 3195211) (lf 11215841098488869093392))) (node (node (lf 10134560903) (lf 1564847) (lf 69826438291535) (lf 229400)) (node (lf 319523) (lf 5436448837) (lf 1711436586065690716) (lf 125355600674856)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3227943) (lf 2031712)) (node (lf 12550856883) (lf 1612345298024710182) (lf 3473761) (lf 12550856883))) (node (node (lf 9195012228) (lf 565315) (lf 1974385) (lf 16912449560)) (node (lf 88255274414894044026257412) (lf 7449731143) (lf 140204578824415) (lf 15772057652)) (node (lf 3288703013) (lf 12839366271999406604316) (lf 3211569) (lf 16107044971)) (node (lf 34638307680295) (lf 136904835915945) (lf 3309933) (lf 34638307680295))) (node (node (lf 12147925139) (lf 1630279) (lf 1007667) (lf 2031644)) (node (lf 30239321546759) (lf 62128917192781) (lf 17249018097) (lf 139650191573046)) (node (lf 3154436111) (lf 140202699579599) (lf 3211583) (lf 3154436111)) (node (lf 8254873627) (lf 1925347) (lf 3449251) (lf 8254873627))))) (node (node (node (node (lf 1106053) (lf 16845856923) (lf 62129722662957) (lf 3416479)) (node (lf 47830433718291) (lf 6912794631) (lf 2056419) (lf 12080930868)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3252619) (lf 15301640259)) (node (lf 11879702695) (lf 1585320401457348688) (lf 3227973) (lf 11879702695))) (node (node (lf 10000343173) (lf 139100905971885) (lf 139104127590573) (lf 12080021520)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 8523833435) (lf 2031779)) (node (lf 8486322024707295297670) (lf 1761367) (lf 3424537) (lf 14362173526)) (node (lf 16174686381) (lf 128108474425509) (lf 3359063) (lf 16174686381))) (node (node (lf 13356032135) (lf 17114325179) (lf 140203907735783) (lf 12214255640)) (node (lf 1859747) (lf 7315628109) (lf 1153060609606910172) (lf 16644374568)) (node (lf 1044931881915941000) (lf 14967087323) (lf 3424553) (lf 15772450916)) (node (lf 1387141674136125476) (lf 131407143297191) (lf 3375461) (lf 1387141674136125476))) (node (node (lf 82814444134824463330082835) (lf 1630403) (lf 1657386792527724592) (lf 12080021532)) (node (lf 125906229469349) (lf 14966989007) (lf 1153061708313116862) (lf 12214362166)) (node (lf 7315234829) (lf 53332690034775) (lf 3424565) (lf 16913358972)) (node (lf 1396149973036613654) (lf 1117024664621465828) (lf 3309935) (lf 1396149973036613654)))) (node (node (node (lf 1204359) (lf 68723570860061) (lf 68726792429645) (lf 3539325)) (node (lf 47832446984211) (lf 127008023109831) (lf 1859763) (lf 14362632278)) (node (lf 96218610196615) (lf 1794259) (lf 3350935) (lf 1597547)) (node (lf 16040583343) (lf 193520556802128) (lf 3375433) (lf 16040583343))) (node (node (lf 13221798021) (lf 1432179320012849198) (lf 9298226494919463764140) (lf 786448)) (node (lf 1270064576834265106) (lf 1925325) (lf 16980598971) (lf 17046986878)) (node (lf 26940786647049) (lf 1540282755446358038) (lf 3277083) (lf 138552827412566)) (node (lf 3959857203) (lf 1044961022799544484) (lf 3539287) (lf 3959857203))) (node (node (lf 22541666164741) (lf 17114325167) (lf 140203907735727) (lf 786456)) (node (lf 29139809902597) (lf 15906513101) (lf 1153060608667254972) (lf 12080144436)) (node (lf 1532077) (lf 68725987057755) (lf 3162411) (lf 139653278580836)) (node (lf 99517816152213) (lf 1071984270166769830) (lf 3506533) (lf 99517816152213))) (node (node (lf 1220629) (lf 6778626117) (lf 141303419347121) (lf 14362001436)) (node (lf 125906229436549) (lf 16040845519) (lf 17249067261) (lf 125356540198966)) (node (lf 15906218149) (lf 69825498701903) (lf 3359031) (lf 138554572243056)) (node (lf 100617260679318) (lf 1117024664621449384) (lf 3441009) (lf 100617260679318)))) (node (node (node (lf 1597587) (lf 68723570745373) (lf 110016824868412175078228012) (lf 3441023)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 17181909224) (lf 15302156388)) (node (lf 127004935774343) (lf 14832787605) (lf 3547567) (lf 2031811)) (node (lf 26941055115281) (lf 15504023779) (lf 3490121) (lf 26941055115281))) (node (node (lf 2617368583) (lf 12819292335) (lf 62129856897071) (lf 2031632)) (node (lf 1826967) (lf 1794243) (lf 9372081034554964132026) (lf 13087604776)) (node (lf 1333091880732508168) (lf 122060220809366) (lf 3227941) (lf 876640)) (node (lf 12282405043) (lf 61029808136231) (lf 3375457) (lf 12282405043))) (node (node (lf 1677860873) (lf 2105533) (lf 140203773255855) (lf 1925144)) (node (lf 55528894275589) (lf 1695823) (lf 1720444884832075838) (lf 125356405981236)) (node (lf 1925295) (lf 53332555702301) (lf 3326251) (lf 16644882534)) (node (lf 846776247694688404) (lf 128108608659625) (lf 3457383) (lf 846776247694688404))) (node (node (lf 29139004497941) (lf 125907840311429) (lf 9445818463007429755056) (lf 876572)) (node (lf 1368103) (lf 62128917192783) (lf 141304224751857) (lf 131953610063926)) (node (lf 4228259887) (lf 140202699612375) (lf 3506487) (lf 139654889193596)) (node (lf 4228358203) (lf 1007723) (lf 3539313) (lf 4228358203)))) (node (node (node (lf 4630585349) (lf 139100906021045) (lf 139104396091597) (lf 196624)) (node (lf 118209782145159) (lf 180325276237892) (lf 2056315) (lf 1925283)) (node (lf 6715398561535624495238) (lf 14765670548) (lf 3522833) (lf 17047249022)) (node (lf 11216124826914795126800) (lf 1603340847750594628) (lf 3244363) (lf 11216124826914795126800))) (node (node (lf 11208302727) (lf 17114325167) (lf 69826438291503) (lf 286744)) (node (lf 811043) (lf 6241787981) (lf 1711436586065690684) (lf 126455112319016)) (node (lf 1044931881915957412) (lf 6376104027) (lf 3309863) (lf 16912449632)) (node (lf 12282388627) (lf 1612349146650951718) (lf 3490145) (lf 12282388627))) (node (node (lf 9887797121270329483268) (lf 581699) (lf 1657386792662171728) (lf 17046683672)) (node (lf 99517413531813) (lf 5302181903) (lf 140204578824383) (lf 131953475846196)) (node (lf 4094042157) (lf 16980353243) (lf 3309873) (lf 16108052592)) (node (lf 34638307581975) (lf 136905372803301) (lf 3342701) (lf 34638307581975))) (node (node (lf 12147925125) (lf 5839118407) (lf 811091) (lf 16912449564)) (node (lf 56628540153895) (lf 7584096337) (lf 3162371) (lf 14362001475)) (node (lf 7449468967) (lf 14967038159) (lf 3309887) (lf 7449468967)) (node (lf 12819341499) (lf 2056427) (lf 3187075) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ea3bcc2830659 0xe24293c5270bfa 0x1df60db81ec8ef7 0x56a3bfc4a109b1) (w 0x136211ac235047e 0x181c2e4478188f6 0xcca3c1c5ed0b93 0x1e1629185190b4e)) (q (w 0x184c2d347878152 0x1e2e199858f0f13 0x148c3c6c6130add 0x6b405281e30f1f) (w 0x1e4e30386048f23 0x1e5e25e87958b72 0x103c1aa87998712 0x12c02780048f37))) (q (q (w 0x8b407c81e08f3b 0x14d42a980db0292 0x13fc28285010a0e 0x10cc26b479f800a) (w 0x1064016827a8f43 0x12b4263831d063e 0x1e2429147a3861e 0x15c05487a5865e)) (q (w 0x136423e81e28f4f 0x144c28a86170aee 0xcba3d4c5a90b5a 0x6b40f147ab8906) (w 0x1ebe25584c68f5b 0x17b23d8c6130c21 0x117c25e87b38f26 0x1ede03b81c88f6b)))) (q (q (q (w 0x1b8c37284eb0f5d 0x13e439f47b98dc2 0x8cc11e815a8f77 0x8f61c983b88467) (w 0x1ef625584ef0995 0x1efe27984f90eed 0x1ef23e0c6010b39 0x184c2db47c38446)) (q (w 0xe343e3c6110f8b 0x14642fc84848f93 0x159e2fe8566890b 0x17e61c0824109c9) (w 0x1efc3b984ef0ee9 0x175c2f985aa8f97 0x1f363c685628b57 0xe8a3e7c24d03e1))) (q (q (w 0x9340f647d188fe 0x1f163e285a68fa7 0x17042df47d5865a 0x2ba1c5c38b0b7f) (w 0x1352057c34503fa 0xd1619681fd88f6 0x180a3ebc4ab0991 0x6940ad47d98c26)) (q (w 0x6040be81e08fb7 0x1f7630985ea8303 0x13223efc419099d 0x145429947e18916) (w 0x14ce2db838c8a2b 0xa9c2aa85b50b41 0x44c0f747e38292 0x1f40dd81d28fcb))))) (q (q (q (q (w 0x1fa603e80188fcf 0xb8616f82e10689 0x155a1a2c2230995 0xc7a2abc1490a1e) (w 0x44c0f847eb861a 0x6fc0f647ed8472 0x1fc624083a28fdf 0x15923f9c16902b5)) (q (w 0x1c5c00c47f58c0e 0x17042b547178d4e 0x916122815a8fef 0x174a3fcc401099d) (w 0x1ff62e387fb8c26 0xd2a3ffc4a709b1 0x15540a4434b895a 0x1f763ee86108aab))) (q (q (w 0x169c3088781065d 0xd6405a45a78a32 0x14642b781e4816b 0x159e2b386088a33) (w 0xd6410a84c10392 0x17f4304461180ee 0x200e2b384c09003 0x13023f4c07f0fd1)) (q (w 0xc3419b480586b2 0x15943038544900f 0x202e169842c9013 0x71a25ac4b50925) (w 0x203610a83591006 0x1782407c4f90929 0x1f0622082a70f82 0x16a2408c34d0639)))) (q (q (q (w 0xcb430b85a98bfa 0x20562fe85929027 0x206615188178b76 0x12ac270481b871a) (w 0x185c2fe8572903b 0xa8a2b9c4d903c2 0x187a289c5130b26 0x17ec282459380b2)) (q (w 0x10b240fc0050aa6 0x20861d583af02de 0x151a411c22702b5 0x4c42a3c5ef0bfa) (w 0xd34191482588ce 0x87e10f8822904f 0xd54411c7970709 0x144430284c09053))) (q (q (w 0x20b63ca84c09057 0x9e4410482f871e 0x20ce0d681c69063 0xcb241ac1b703a9) (w 0x6b40f0483786da 0x20ee06883a29073 0x1b2286c50f0a19 0x11bc405450f8376)) (q (w 0xeb40a383af02d6 0x5b40ad446f81ce 0x1df40ea81d30486 0xe2c30d480b836e) (w 0x20fe3c48602907b 0x15dc2d6c5c10b59 0x210e06881309083 0xe3a422c1bd02b5)))))) (q (q (q (q (q (w 0x1f541c448478f2a 0x212617f838e8fab 0x11c417284230571 0xe22425c26708ea) (w 0x1f141c4482d905a 0x213e259815a909b 0xccc428c84103c9 0x165a429c08d035a)) (q (w 0x145c29648558b82 0xe3242bc0ab0a5b 0x14140024859860a 0x1494055485b8a0e) (w 0x62c0c3825890bb 0x1dee3bd80aa830f 0x11c423a82cf085d 0x217e02a80a8885f))) (q (q (w 0xa8225ac3130969 0x6dc0e8486180b6 0x153628b854c90c7 0x1b7a2bcc5170af1) (w 0x219636b840309fa 0x1af427e84030d89 0x21a617f82a290cf 0x145c2b6486b80b6)) (q (w 0x15b640f81488a2f 0x52240fc817071d 0x12040f045538aa6 0x21be23c839e90db) (w 0x56a2cfc59f054d 0x17cc2f8421b8436 0x119c438c5bd0be3 0x207c4344873871e)))) (q (q (q (w 0x205c14f487585fe 0x1594303852490ef 0x21e62e485908c0f 0x74a43dc5c90a89) (w 0x5b40e9487d8056 0x16562f9859490ff 0x15c31248818a52 0xe3a441c05b0c4b)) (q (w 0x1e72442c0ab0a4e 0xeb2443c5070a0a 0x13fc0024889884e 0x17cc2a444ff8a02) (w 0xcc22a4c5290a03 0xffc427488b90a2 0x223604480a8909f 0x141c282879d000a))) (q (q (w 0x141e25584e28a0b 0x2ac3cec6070395 0x224602880aa911f 0xe32449c1ad03c9) (w 0xe2243bc2ff10ee 0x9e41d748958b6e 0x226602d80a8912f 0x4d244dc0790155)) (q (w 0x11f4260489d81a2 0x14442b286050392 0x7222b2c5b90a23 0xe32302c52b0fee) (w 0x2a23fbc3330f8a 0x16c44e489f9102 0x1ae41b686ca9143 0x215e42b85c29147))))) (q (q (q (q (w 0x229e1c488a580de 0x150a454c3c50935 0x15be2b788ab8c26 0x124a456c4030979) (w 0x12fa102c207040a 0xe12103c40b0426 0x88410d48af8f8a 0x22c61ac88228437)) (q (w 0xeb23e6c7cd0391 0x4da459c3af05a6 0xc3419048b58a8e 0x22e624083a0916f) (w 0xb3c23848bb8396 0x1524055447588ea 0x22fe02d8136917b 0xee2460c3350da5))) (q (q (w 0x742461c33108fe 0x5ac264848b02d2 0x231e18182a2918b 0x185a464c43309a9) (w 0xe5c1e648cb8bfa 0x20042e548cd87aa 0x6dc43e88629003 0x233e18a833890fb)) (q (w 0x1c5a468c30d0671 0x17042ec48d3812e 0x12fc3ec85d291ab 0x1f661c984030776) (w 0x235e1df85ab0661 0x7422cbc8d50b2d 0x23560a781b901e6 0x236615188810145)))) (q (q (q (w 0x218c034802b0e2d 0x116a46dc1b703a6 0x10fc3f148dd85da 0x11fc1de48df887a) (w 0x1fa613387e891c3 0xee2471c3970795 0x17f42e548e588f2 0x239e2e085ce8b97)) (q (w 0x175a465c8cb0ba9 0x22ac2e945d78be6 0x22ae20184be8ba7 0xe92474c27d07a1) (w 0x17cc2e648eb853a 0x17ce1ea849a8b9b 0x7aa476c3d90939 0x8ec0f548ef8236))) (q (q (w 0x23ce20c84c891e3 0x1fca47ac2830e55 0x1041e641898312 0x12f43d984668fe7) (w 0x23de24384e28f67 0x123c0e848f987a2 0x23f613682a491f7 0x1247fc48f03a9)) (q (w 0x12843d9450d8a1a 0x240602c82a48f67 0x18ea481c11d03dd 0xefa31dc7710336) (w 0x111c09149058506 0x241e27181eb089e 0x752122c24b0489 0x6340f5490981de))))))) (q (q (q (q (q (q (w 0x12ac12584e31217 0x1df40c581ee8497 0xe4c1dd490d836e 0x21fe43f81d4921f) (w 0xef2488c22903d5 0x1332489c2830726 0x202a48ac401093e 0x66c32c480b921a)) (q (w 0x8ec3be49178c3e 0x246e42784e29233 0x247631c819b0edd 0x7aa473c8e70a55) (w 0x17f42ea491f8086 0x89410e815a8bab 0x248624584e28bfb 0x7c2491c3970791))) (q (q (w 0x5ac1d649258472 0x1394227884e924f 0x121c1d8492989ce 0x1392496c4c71257) (w 0x24be427815b048e 0x482092c0c30249 0x3140e041218186 0x12de1ff84b68383)) (q (w 0xa5a22cc3fb08b1 0x9ac1cc429784ce 0xa5613382948733 0x47a13dc26504f5) (w 0x30c093411f8186 0x48e0618122824f 0x10aa22dc3fb08b5 0xfe4216442b87f2)))) (q (q (q (w 0x3ce06080f287f3 0x3d2078c0c101e1 0x3040c440f58182 0xfee1fd88dc8313) (w 0x105220bc3f1082d 0xfc4209441587e2 0x41e05e81068827 0x422085c0bd0215)) (q (w 0x9741394109817a 0xa3612f828c84e7 0x110a06cc0bb01b1 0xfcc222442d87e6) (w 0x11061f984408887 0x36a1cac3f50729 0x2ec06e40db8176 0x111604c87ec81bb))) (q (q (w 0x212a3f6c2271189 0x56446a415182a2 0x1e8e15b87a29097 0x237a170c37305c1) (w 0x2ec3cf48c587e6 0x142e28580048f3f 0x12281c5030009 0x148403340058a12)) (q (w 0x14262a7814880cf 0x6120a4c5510291 0x166c15341858ab2 0x153e2ce82a68a43) (w 0xa9a2a8c5a1054d 0x169417142a78b46 0xe562e2839485c7 0xb8a033c61300cd))))) (q (q (q (q (w 0x170429542e38c26 0x147e2c1851e8a57 0x1482284c5ff0a11 0x180428145218bfe) (w 0x52630081488a07 0x14da2a7c6010a9d 0x17ec29e45378bf6 0x15662fd85868a7b)) (q (w 0x122c1c5fb0b19 0x16d428e40058bca 0x14c62da85308a3b 0x1542285c5b50a15) (w 0x16042a045518b6a 0x15862c085608a83 0x62158c2b10031 0x99400c426984d2))) (q (q (w 0x1606387801884cb 0x6212dc25b0031 0x9ac00c426784ce 0xaae155801884d7) (w 0x6215bc2b70031 0x1c2400c45878d6e 0x166e38d80188b1b 0x622cec71f0031)) (q (w 0x1c0400c45a18e26 0x169637480188b47 0x622dac70d0031 0x1c1400c45c18c96) (w 0x179636880188b8b 0x622fdc62b0031 0x5c15c40198cda 0x17fe34682b8802f)))) (q (q (q (w 0xae2006c00d0571 0x1a7c2ff40138026 0xe6606383988573 0x96a2c0c69d0b01) (w 0x31c135425b8d16 0xe5605f839484d7 0x16322c3c6850b0d 0x1aac2cd458d8d2e)) (q (w 0x1676357859c8b37 0x168a2d0c6a30b41 0x1a242d245a38d1e 0x16d634d85b48b4b) (w 0x17122e0c6410b81 0x1a1c2f245c58d26 0x17ee31185fa8bcb 0x1e8a00cc6630031))) (q (q (w 0xf8c23745ff855a 0x180606888ba88df 0x71a1d2c0d10749 0x1fd42e480d10fe2) (w 0x4c00b87168c27 0x71a311c763001a 0x182428b85cb1172 0x34420184bf0c1e)) (q (w 0x18742bc81e28c57 0x19b60b884ca8c97 0x6ec0ea442b8856 0xa1442d468d81ce) (w 0x1a3e19783330616 0x1a7e36f84330db1 0xb4c215c42b098d 0x17341d046b7863a)))))) (q (q (q (q (q (w 0x18ac0e384790ad2 0x18ac23e840301a2 0x1b4604183388c57 0x742374c27d10d5) (w 0x212c0dc87018056 0xe8423c84bc8e0b 0xa92384c5c90f26 0x207c152470d85fe)) (q (w 0x3ec080856c8e1f 0x1c4e25584e48adb 0x74c015816f01e5 0x133c265848b03a2) (w 0x6e438281d28e37 0x1c7e042885a8e0b 0xa9a3d1c3690ffd 0x133217bc2f705fa))) (q (q (w 0x1d405542fd8916 0x207e07f890e8fff 0x212e05481df026d 0x22ee218836509c1) (w 0x235623284d30719 0x1b618a809500d9 0x212e2a6852d1095 0x23762e185f711a9)) (q (w 0x105a46fc09f11b5 0x143220bc5510bba 0x12c28649318112 0x1f1c1c44933809e) (w 0x6cc04281e2926b 0x3f407c85570a1a 0x4e409b80d3019a 0x24e60da81e2926f)))) (q (q (q (w 0x24cc49b493b810a 0x8e40f649339276 0x6dc49ec09d126f 0xda41c4493f8df2) (w 0x8e412086fc9283 0x25161bb86229287 0x251e283871305de 0x25024a4c4af0995)) (q (w 0x1c4052494186a2 0x221c2a9494b810a 0x3fc1de48879096 0x253e12084e6929b) (w 0x24ce2bc854d1265 0x16644a8c6e90669 0x235415383651266 0x1d843528941071a))) (q (q (w 0x119c202830d0e2a 0x235623284390e96 0xa9a443c22b110d 0x252c44387a31266) (w 0x170c2db852d0f62 0x101421d843911aa 0x1a942338465080e 0x221e3a587150ec2)) (q (w 0x16fc1c6836512a1 0x221c2f785f5102a 0x1dd433e830d05fe 0x221e16a84ca8bdf) (w 0x235625587d7128e 0x132c16a835f0c45 0x2352499c4ab0fae 0x134425c87cb0482))))) (q (q (q (q (w 0x1fc18f45ef8bde 0xdfc1bc8622928f 0x1cb42f7893e92a7 0x2556038850a8bdf) (w 0x255e1c984330771 0x13522f7c2230bdd 0x245621c845f122a 0x7924acc47d03c1)) (q (w 0x4c2ce495b81fa 0x1c4a4aec76b001a 0xe8434a495f89de 0x1c7a4b0c0bb017e) (w 0x1bc413471f8112 0xa94055838f04da 0x24c2413c05b05fe 0x2ac4a580a900ea))) (q (q (w 0xcf41b089529263 0x9b403780830646 0x16c15280ab0152 0x66c31b494b861a) (w 0x100c1cf45ef8bde 0x98c383871912c7 0x1284455496584ba 0x8662bd821892cf)) (q (w 0x12f41fb81fb0a12 0x129426041fb898a 0x16fc413457b841e 0x1824306852d102a) (w 0x1a940e181fb0c1e 0x6640ca874b0806 0x22437c41fb861a 0x1c4041885b1232)))) (q (q (q (w 0x154c05580a90eea 0x15ec09780d30942 0x14b43c98709097a 0x7ec42485c30b72) (w 0x1cb438a87610d4a 0x17bc3b9874b0806 0x19f2097c199032a 0x1dcc09781fb86b2)) (q (w 0xbfc439412f8bde 0x25404d8716904f 0x234e04f88d292d3 0x1dcc3a58403104d) (w 0x1dcc0fd812f0bde 0x5e426b412f8bde 0x13bc3eb45ef82ee 0x25ae03780aa904f))) (q (q (w 0x17ba4b6c09d0671 0x25660bb817512b2 0x25be0cf85090ab5 0x74a20ac1610829) (w 0x9343894971836e 0x25d604e880692e7 0x24a24bbc3f50741 0x13d411d82590442)) (q (w 0x27c04b859a92f3 0x5dc0ba81e692f7 0x79e069813482ef 0x2ee05e80bb0269) (w 0x167a4bec22312e1 0x88c431497f85e6 0x10542ab85de9303 0xfcc26a441587e2)))))))) (q (q (q (q (q (q (q (w 0x111c27345df87ee 0x261618683229307 0x25da4c3c05b0545 0x21bc25f497787e2) (w 0x262e17982a29313 0x22324c6c02f04c9 0x8409a488d8096 0x5c009858c8043)) (q (w 0x1fc2cd498f801a 0x264e2a481389323 0x8a426c49958156 0x2636060898c932f) (w 0x135a2f1c5e30881 0xb441b149998952 0x10843eb499b8642 0x1774209499d844e))) (q (q (w 0x149c05444138aa2 0x112c08d83ca8bbb 0x2686276899c933f 0x8ec4bc81a71251) (w 0x4c2d1497989ea 0x268e3948017001a 0x9624d2c23704b1 0x205c15249a78472)) (q (w 0x79c42d49a9871a 0xcf20f3c1df0aa6 0x20641c749ab861a 0x26b607b81349033) (w 0x9b4296896b1309 0x25ae1c689a90b86 0x14b42cf893b0a09 0x170c138826f0af2)))) (q (q (q (w 0x141602d838f0e1e 0x95408d83eb08e9 0x188c26e88db0436 0x27c1bb837d120e) (w 0x8ec48c897911e2 0x13d43b186a7036e 0xbc42df838e88eb 0x108c40f84770bb2)) (q (w 0x12c4311875707d6 0x24a4218844d088e 0x4a412084e709ca 0xd943b684f50d4e) (w 0x1be40fd81930e96 0x4a43b6877508ea 0x13d411a892887d7 0x207c2e981368847))) (q (q (w 0x10c4223875701fe 0x16c3a583eb129e 0x4a423a86f909ea 0x1db43ba872d06ca) (w 0x26743b943eb825e 0x1a9c1b2842307d6 0x1db43ba84f50ec6 0x165415243eb825e)) (q (w 0x11e426144238a52 0x5840ae815f0742 0x1762261c7930b92 0x18dc40f83010716) (w 0x139c21884470eae 0x1d2c0fd83810482 0x1db423a86f909ea 0x8d448d438b8252))))) (q (q (q (q (w 0x11d627a81a70346 0x88c4ce823511a9 0x13d41f5838b0ee6 0x1cb43b186a70eea) (w 0x155a1c5c12f0eda 0x8ac11682a70986 0xe3c282826f0b72 0x67a1f5c05b0e1e)) (q (w 0x15e426187b112b2 0x23562cc85910b1e 0x9f446dc2710541 0x214044833d10b6) (w 0x5dc0cf49078106 0x149429184c30f1a 0x21ec09a41778152 0xa341c980ff0746))) (q (q (w 0x216c06982710542 0x23540bb80850112 0x167c15385830ac2 0x16c1f5830105f2) (w 0x141442585c282ef 0x18da1f5c05b071e 0x5dc1f585618602 0xdbc1b4893f03f6)) (q (w 0x1cb438a87610d4a 0x5de1c5874b025e 0x7640f780c91359 0x2ac054806f0106) (w 0x170c104852d0a9a 0x6dc0fd8389105a 0x60c11581e687d7 0x13543bf80850822)))) (q (q (q (w 0x1ec444680a9097a 0x16dc296854d0f26 0x7ec1c485c30b72 0x12840bb83eb0df2) (w 0x1d2c38a87610d4a 0x1f8a0bbc38b00b6 0x241c0cb81e50366 0x1e342808595026e)) (q (w 0xa9c49885230a52 0x19f431b83570b3e 0x18c228819101ee 0x56c31181730346) (w 0x122425784ad0466 0x133c265841f0842 0x1d8435286a7069a 0x13ec02d87150ec6))) (q (q (w 0x160c446828c80c7 0x167c29687fb103e 0x9bc2e185b709a6 0x2064387838f0a0a) (w 0x1a941b4836f00b6 0x24fc03187150ec2 0xd941c5836f06d2 0x1db40bb87730446)) (q (w 0x65e3a5872d025e 0x65a0f3c3610c45 0x237c0f741978ac2 0x14a4280813501ee) (w 0x260403780c90156 0xe2e11181b712fa 0x254c03183510cf9 0x12b420f862305ae)))))) (q (q (q (q (q (w 0x13ec1a684cb099e 0x3fc09a40638e5a 0xa8c13e894a87d7 0x170c2dd852d102a) (w 0x18c2b0805b070e 0x88c0cb838b0df2 0x1d2c02d81770ee6 0x18e097876d0e5a)) (q (w 0x188a097c43109a9 0xf6424d41778892 0xc84168827a832f 0x2403e838b863e) (w 0x141625784c88013 0x2aa40fc9350efd 0x1084264484b91ce 0x23560ad821f10f7))) (q (q (w 0x1654190826d0541 0x2a4133852900fe 0xcd4041809b04fa 0x237e1868009066e) (w 0x229a473c4a11059 0x229e18e8321069a 0xc84168800d04f5 0x15e42ed4907863e)) (q (w 0x24a612789289237 0x24c61b783690aa1 0x24d61b783690b3d 0x24ee3b5801712b9) (w 0x1b42453c30d114d 0x218405486d184fa 0x257627884949297 0x237a4d6c4eb0fad)))) (q (q (q (w 0x14a42ca886b0d46 0xcdc13e80830152 0x2a246fc30d066a 0x26be09b85498a92) (w 0x26c6453826d1351 0x26ce0d381a302b5 0x26d606280c103a1 0x12624cec99d0469)) (q (w 0x26e603189b789fa 0xa3246fc05b11bd 0x26e446f458b8b16 0x26ee293838c91bf) (w 0xa4c19c49bd8156 0xd6433d49bf8136 0x14b440a894a9383 0x27041c485c30b76))) (q (q (w 0x229c17f826d0ede 0xd94186805b1362 0x26e446f849909f2 0x1fc00c48a780c6) (w 0x252e25184bc91bf 0x47a46fc07d11bd 0x26c61e683c9031a 0x74a1ccc3fd0731)) (q (w 0x63c22c47018e02 0x270e1a484b69383 0x13524e2c31504d1 0x16724e3c3890f8e) (w 0x128426a49c98136 0x273622784e29397 0x273e20f83610f5d 0x2746227824f09c5))))) (q (q (q (q (w 0x125218dc31b03ad 0x15bc09a49d389ee 0x27561ac866e8adf 0x275e30685bf1091) (w 0x13cc39884a1097a 0x1c8c4dc872b0806 0x126403188a713aa 0x13e424c49b980c6)) (q (w 0x26e44edc72f13b3 0xe7a031c8a700c6 0x9ea453c26f081e 0x178421649b985a6) (w 0x97c12e829e93bb 0xf2445483ca93bf 0x278e176829693c3 0xd643cc43c18782))) (q (q (w 0x279e27e849c93cb 0x7c24f4c3010719 0x27b607b89eb8106 0x27be21984a10f69) (w 0x11d24f8c419098d 0xfc3f949f3888e 0x27d627984988fe7 0xcba4fbc2831035)) (q (w 0x209a3e2c3890f8a 0x113c2fe825908d6 0x13bc283446b8a0e 0xcdc175829693f3) (w 0xc5618a89fb8672 0x27f621a82810771 0x27fe2328871071d 0x2806416847b0f89)))) (q (q (q (w 0x3ca423c8470989 0x1332501c1d510fe 0x23843bc4a05884e 0x107407583ac91c3) (w 0x13c41ef8496883b 0xf541cb83aa940f 0x242a505c4011413 0x247c3be490b831e)) (q (w 0x10c091491f836e 0xf541cb89e0941b 0x28461ea8496941f 0x1a3c043808b0a19) (w 0xb8a509c59f054e 0x1e2421c827f05c2 0x16ac1dc42e18f62 0x258a50ac33305c7))) (q (q (w 0x16ac1de49638726 0x1f763ee845e942f 0xc7250cc4331192 0x242c4274a1b861a) (w 0x287612284e709ca 0x230a50fc4f309c9 0x622461c7890ff6 0xa8a0c4c8630462)) (q (w 0x232c26b4a218b1e 0x289604f88d09447 0x1f12513c3930741 0xd3c1b387c58612) (w 0x28ae04683309453 0xb618e802d063d 0x283a516c0770149 0x113c2734a2f8862))))))) (q (q (q (q (q (q (w 0x28ce22384e09463 0x2536131825f1299 0x28d6226838309cd 0x109c25582250991) (w 0xcdc1758338946f 0x28ee27587129473 0xb4618f82d10641 0xe8a4cdc99b063d)) (q (w 0x1ad251ec5690b9a 0xee235ac70b129a 0xc3419a494d9196 0xcd40228336947f) (w 0x26c148833a9483 0x29161868a409487 0xeb2523c09b0679 0x10c19c4a498832))) (q (q (w 0x293602d881a9497 0x293e1cf878308bd 0x2592528c42901e1 0x97412f829f10f2) (w 0x295602b80a894a7 0x138627089c109c9 0x7224e0c4f90e31 0xa4419e4a57835a)) (q (w 0x29062448a408523 0x131a282c4190a09 0xb2c167831d0912 0x296e0b883f894b3) (w 0x296252ec3dd0935 0xf5435a4a59859a 0x17243fd896507c6 0x126c4ef85910b1e)))) (q (q (q (w 0x1c0c17f84b90dce 0x136a35ac4991382 0x26dc38846e78f92 0xf944f346b58d6a) (w 0x11dc17484709383 0x1ad635a871493bf 0xcda52fc2970669 0x13ac24c43138626)) (q (w 0x298e1ef849a94c3 0x42a4e9c3d913a5 0x20c4924a658a7a 0x29a63d581e494cf) (w 0xcec19b82931389 0x1f6e0d087da938b 0x29ae115822d0fc5 0x41a536c02f01e1))) (q (q (w 0x41e1dc83bd02fe 0x3400980170b81 0x1f42874a6f8cae 0x914283450f8622) (w 0x2343d581e294e3 0x56a539c7890f1a 0x132c263817103fe 0xac013813c83ff)) (q (w 0x128410a880494eb 0x29de21483b0900b 0x14dc048895b01b5 0x36e2aa85530a16) (w 0x84c0e381650989 0xcca53cc7930fea 0x16ae14189130b56 0x7aa53dc5d30775))))) (q (q (q (q (w 0x200425e4a7d8472 0x1a5634a840312c2 0x238a3f2c09f0fc9 0x10041d048018236) (w 0x7f60fe832e91c7 0x7524b0c0550155 0xf8c24e4a7f8922 0x2a062238506893b)) (q (w 0x1a92541c4990d49 0x139a541ca8309f2 0x126a542c43106ca 0x29ec05d4a8787c6) (w 0x1a0c34c805b0866 0x2fc05e83e307aa 0x1aa41ac86608177 0x2ec31f40bd9506))) (q (q (w 0x1ab425080bd0d2a 0x126c54186a913ea 0x1a4424c84fd0d42 0x12841b684d48177) (w 0x2fe1ac838e817b 0x10ba05dc0bb0d49 0xa5231fc4f5088e 0x1a0e1e5866185da)) (q (w 0x1fe2348c43108bd 0x122419146958412 0x1a8622785fc8d33 0x2322352c23b13f1) (w 0xd3401646a99196 0x98e13183948d5b 0x2a021cac4ef146d 0xd7c2ff47f989da)))) (q (q (q (w 0xc5600783148bff 0x267220bc3f1082d 0xdcc170499d89ea 0x11ae277846a85c3) (w 0xb82004c3110011 0x1a446742e185ea 0x20ee1c9883a919f 0x255605d807512a9)) (q (w 0x72a2c9c05b0b25 0x1e245344a3781ae 0x21c1984a698f1a 0x72a53dc2830616) (w 0x7e40f04a3d947a 0x21b41dd41f983ee 0xbc1d4827a90db 0xbfc20188469503))) (q (q (w 0xee614183b89507 0x2340534a898726 0x263e3a3898e9517 0x133a546c4ab0925) (w 0x16e2547c421044e 0x2a4620188490e12 0xdd62a785b306e9 0xe7a2d9c2830661)) (q (w 0x2a4e23f826f080a 0x6d604781b503c9 0x16aa06ec15d01b9 0xdec3114a958106) (w 0x13ac40e4a978706 0x5d40bf84649533 0x2a762e486009537 0x117c2328161082d)))))) (q (q (q (q (q (w 0x2a863e488c8953f 0x1a3603e868d0011 0xe8416284070fc5 0x1352551c0bb0746) (w 0xe22552c4a706e2 0x2312553c38d057e 0x2ec2b648c58176 0x13fe05d84fe8adb)) (q (w 0x140a002c0bb0009 0x2ec28645038176 0x216e05d885a8a1b 0x1552285c0bb0a15) (w 0x2ec2ab45558176 0x154e05d85528aaf 0x522284c0bb0a11 0x2ec34741498176))) (q (q (w 0x1f8e05d87e28d1f 0x10524b7c0bb12dd 0x2ec38f44158176 0x284e05d8a128e3f) (w 0x36a535c0bb14d5 0x14fc08440bb8176 0xbfc23240db8a16 0x3400985c49553)) (q (w 0xa9a555c739002e 0x3440e54aad8a1a 0x1a8635089f8955f 0x2ac61b583670b3d) (w 0x7c40f6810d1089 0x23a607b88e8908b 0x2ace0d6808d03c5 0xf2a55ac20d0fc5)))) (q (q (q (w 0x34409c4ab787a6 0x291e1498a469573 0x1e8255dc0ff1071 0xc3452f47a18942) (w 0x102c3f14a5f948a 0x2afe27984e2957b 0x28360f58a0d03d9 0xa7a560c09d03e1)) (q (w 0x20240e34ac38506 0x2b160468a689013 0x23f2563c08d0665 0x29b41d548fd80b6) (w 0x9f44344a6d875a 0x2b2e13c83b09593 0xb2566c08f065d 0x60c3f14acf861a))) (q (q (w 0x1ec43c0877895a3 0x6c42b64ad38f12 0xa0c4704ad5835e 0x36429b855291c3) (w 0x14de02d813881b3 0x28924f5c22913d5 0x4860918121008e 0x2382512c0471495)) (q (w 0x17a2525c7890ff6 0x11c14b4ad78aae 0x2b6e21b87e295b3 0x16dc23c87fb0771) (w 0x10cc17f838d1542 0x142c29f4add86da 0x732083c10715bf 0xd6433c4ae18192))))) (q (q (q (q (w 0xbfc201836d1046 0x16444a846798942 0x100c411870906ca 0x9ec18e495185fe) (w 0x25441a6802d04f7 0x18c36e80d1061a 0x128432b86790e52 0x1d7c24c84f30ed6)) (q (w 0xabc1ee83d90d86 0xe6c4ec87670936 0x28641b28a5e855f 0x12843a982b505fe) (w 0x286232bc7290806 0x100c250836d05fe 0x13cc3b584fd0ebe 0x13f43b5875f0cae))) (q (q (w 0xabc3a9849909e6 0xabe39c89d90ece 0x17543bc847f0771 0xdb405e86170b52) (w 0xefc36881e48b53 0x8e4560465781fe 0x15e42ea86570dea 0x6ac464861d0c2e)) (q (w 0x48452f849306ca 0xad40ab83ff061a 0x12841f186c307fa 0x1d7c21985a90e52) (w 0x13cc3b5873907be 0x1d1c1ea87530932 0x126c4ec8767055e 0xbfc1b683848243)))) (q (q (q (w 0xe7c43c829e82af 0x101c20287e2855f 0xff64618522856b 0xffe3d487ab0c95) (w 0xee2325c8131191 0x192c30b847f0baa 0x192e14184331192 0x212233cc0d1038d)) (q (w 0x1c7c2a946c390ae 0x1bd61b68ac68dbb 0x1352394c1af038d 0xcb239cc36f087a) (w 0x1d1e141830906e2 0xe3a3a9c56d0779 0x1d7e17c82a50586 0xa923b3c0f703d5))) (q (q (w 0x3f442d476b80b6 0xcfc25e48138aa6 0xd3c17b48578946 0x14324a8c389071a) (w 0x216a560c0870116 0x83425f4ac7809e 0x2b963f18ae3894a 0x2322573c43b0aa5)) (q (w 0x58422f4ae98942 0xd641c44aeb88ca 0x2bbe163845e95db 0x14ea578c26f053d) (w 0x1d8a579c1090292 0x11e41dd41218242 0x2bd621988c90ec7 0x216a57bc0ff1495))))))))) (q (q (q (q (q (q (q (q (w 0x60c1dd4af98122 0xbfc1c24afb82f6 0x2bfe020833c95fb 0x2c06025808b014d) (w 0xcc2581c0910a19 0x2c16560850d0516 0x4d409c81750215 0x2c2601d8134960f)) (q (w 0x1d72585c24112bd 0x37409b4b0d88be 0x29942a940dd826a 0x2c3e08e83cc94cb) (w 0x265e24f899703d9 0x8c411b80c302b5 0x8c609081ed03de 0x1212010c01d0041))) (q (q (w 0xa9a588c3f707ea 0x136416e84a7894e 0x112c1e84b1389b6 0x6b4065879e962b) (w 0x7dc26c479f81a2 0x111c4914b178952 0x6542a94b1987a6 0x8343944b1b8332)) (q (w 0xa9c2a0810a8e53 0x24b22a0c27f0506 0x10643ef820915c2 0x2b8601a8b08925b) (w 0xcc401c80330269 0x8ec4af403395c2 0x31406181ea8073 0x32c10881cc92bf)))) (q (q (q (w 0x2c2622384e295c3 0x2ade1cb8447156d 0xefa58ec23b09c9 0xf4c1d54b1f81fe) (w 0x24e604789389643 0x2c82591c42701e1 0x48411a4b21872e 0x56e090815a846b)) (q (w 0x20c2119c1210465 0x48440548318242 0x11be090846e9017 0x2082217c121085d) (w 0x48410d48218242 0x91609082448437 0x87a2fec1210bf9 0x484497421f8242))) (q (q (w 0x36090800c925f 0x5a009c1210025 0x48423a40178242 0x235609088d488eb) (w 0x11aa483c121120d 0x4844d9446b8242 0x2676090899c9367 0x28724f9c12113e5)) (q (w 0x4840c44a1d8242 0x7fe09081fe8313 0x1f6a538c12114e1 0x48431f47db8242) (w 0x211609088448c7f 0x1212090c1210d41 0x2c2c37246a18366 0x7760ee84849617))))) (q (q (q (q (w 0x1792242c4a50d41 0x2640f846a1801a 0x8662848218964b 0x16d21baca6b06e9) (w 0x2c9e00680170026 0x1a8600b80130d41 0x9343e9848b09c9 0xb16162845e9653)) (q (w 0x71a518c24f1461 0x2cae260847d88fa 0x752596c2850661 0x2cb2597c0c50182) (w 0x20c3e94b2d8122 0x2cce07388629663 0x90e124824302b5 0x3400b80130031))) (q (q (w 0x5b60b684ce8033 0x422124c43708c9 0x6d449c8b3582f6 0x2cde24781ea836b) (w 0x71a59cc43b09ad 0xafc14f416582ca 0x26404987169677 0x1a0e34183cc967b)) (q (w 0xfec1e54b3f87ba 0x2d0e46583be9683 0x1b625a2c3dd092d 0x28be46484d5145e) (w 0x28aa5a3c44b0795 0x2340524a17942e 0x12b420f86229693 0x11442394b4b899e)))) (q (q (q (w 0x2d3e01f8716969b 0x2d46170827f1441 0x22b2472c43311c9 0xb4c1fc486f90de) (w 0x5742304b53875a 0x2d56279875a88c3 0x10de21b81030775 0x287a55ec4091579)) (q (w 0x108c0544a1f8482 0x2d5e2ca82a28847 0xf3a494c929125d 0x249c0a04b598862) (w 0xa1455640e381c6 0x211612188448283 0x243a493c6070149 0x2642cd4a239446))) (q (q (w 0x22bc3bc4b5b8126 0x9b450548af85fe 0x11e41714a0b88be 0xb8e32582830ef2) (w 0x2ac25aec305071d 0x9f45ac4b5f8a7a 0x1f2c1b6873c96b3 0xba43114b618972)) (q (w 0x1154127850685d3 0x2d96229881c96c7 0xd941b689730ee9 0x2d9e1fd8a0e92e7) (w 0x292171c43305c5 0x21c41c64b698a46 0x4bc4f04b6b88be 0x1e7e067879e825f)))))) (q (q (q (q (q (w 0x2402428c851065d 0xf7c3a14b6d8602 0xf7c37b4b6f87b2 0xe5411a4b718dde) (w 0x11d25bac4e516e7 0x164434446d88da 0x138c177871288eb 0x19844d84b778956)) (q (w 0x216429389608cc3 0x4e429e8b1a90b3 0x264c053453d960e 0x7ac0c38a0c92c3) (w 0x73434a8600830f 0x1a560c684588c03 0x8d24c9c79f0395 0x181c0534b798842))) (q (q (w 0x964210823296f7 0x2de43eb4b7d8992 0xd1c3114b798ff2 0x17f43eb87bd05aa) (w 0x1c4c4fc8b7708aa 0x24407e88508e27 0xeac59183ae90a3 0x2dfe02183cc9647)) (q (w 0x2bd24fcc45513f1 0xf325c0c7fb0f62 0x8d44fc4b419682 0x3d24fcc5fd044a) (w 0x8e44af4b838056 0x2e1e30381cc970b 0x56a5c4c5051365 0x91c0ad4b8b8842)))) (q (q (q (w 0x29b40b483ac971b 0x2d6607b8b5882d3 0x1d4e0d881af0ea5 0x4be243849f025d) (w 0x194a5c7c4590a0d 0x2e462188433141e 0x29b6263848714d9 0x1b5a5c9c04b0151)) (q (w 0x2c9a5cac431141e 0x2ddc5c74b2786f6 0x109c0b68888971f 0x2b61a180ac82db) (w 0x2b6a1a1c26d1645 0x32c0e34427886a 0x10560b08414838f 0x202a0c4c2510311))) (q (q (w 0xfc455e4251965e 0xad61f882b4886b 0x265a213c3f3084d 0xc0da480b8916) (w 0x222617a8b50836b 0x2c4a2a0c2850a81 0x25dc551499784be 0x150612f85409547)) (q (w 0x2a2a4cbc5df132d 0x9345064a8b80b6 0x92e0db84eb0496 0x132c26784af1715) (w 0x246e48d83bc895f 0x110a3ebc8870fad 0x33c0e5444395ae 0x285c240888a910f))))) (q (q (q (q (w 0x114c4f04a17811a 0x15d255ec39707aa 0x2642ce4ad78be2 0x87c4a4815a95b7) (w 0x252624384ca843f 0x223e02d80d1111d 0x2c4e35d87330daa 0x3443fa85c90c01)) (q (w 0x132c30a812e8c03 0x1e9405246158c02 0x21c49381ca8f4b 0x21c3d24b2f8362) (w 0x1e1405247a58616 0x2a763fa8a9c8f0b 0x18042e1834d1091 0x2ac2928b518a5a))) (q (q (w 0x9c456f4b8b80b6 0x29c3868b07010e 0x14942a285911602 0x5d420a4adf80b6) (w 0x72c44e875f035e 0x2a7428085950b86 0x1494294852d0fea 0x34402d80ab132a)) (q (w 0x2c0625c8749082b 0x1d3a5cbc23b16ed 0xe341b2836d0072 0xbfc055852d0b86) (w 0x2e2e27c8b8b00b6 0x16c56f8b510155 0x2e2c35a86ef01a2 0x2c2a56fcb0109f2)))) (q (q (q (w 0x26f4580c36506da 0x2b7c36f805b05fe 0x2b7e1da880f07b2 0x2c2e25c87bb0929) (w 0x1e2428080330a79 0x120c0d785230a52 0x34402d8b130156 0x2172019c7330e6e)) (q (w 0x1cea300c05b0c02 0x2c2c1ec86d50066 0x292019c3b515be 0xe44514adf8a4e) (w 0x18944de4b0b86ca 0x1aec17f83271616 0x189635989d30d8a 0x189401983d5101d))) (q (q (w 0x20c405865e8067 0x8243d588270992 0x1ec40e681cb0802 0x16dc28b8a9d0f12) (w 0x3441c685c30b72 0xdb401c865e8c4b 0x147429f480b86ca 0x5f416f810b00c2)) (q (w 0x19423a8133006e 0xbfc30f8593122e 0x27e43de40378cb2 0x1944405862480c3) (w 0x196432782ff07aa 0x191c27c89d3092e 0xce01986450c86 0x5da032c4b90829))))))) (q (q (q (q (q (q (w 0x5a423885ff04ea 0xe5c1e984190756 0x42c032874a8217 0x1b1c32d86e10eda) (w 0x16c17f89bc80cb 0x25cc32d86c70217 0xac192406580ca 0x5a613c88970267)) (q (w 0x2d843b688590c6d 0x1b1c32d806509f6 0xcc39e80330df2 0x12ac33687ae8067) (w 0x31406181ee80cb 0x97c130883682ef 0xb7e16e8ad082fb 0x29ba20ac11b02b5))) (q (q (w 0xec223ac35f06c2 0x79a28ec42504ea 0xbec22f41e786be 0xf3e14a83ce8c4b) (w 0x2d12336cb570a51 0x263409e480b89f2 0x1f6c53a83210052 0x24c59e8491037a)) (q (w 0x111411c892503d6 0x1f6e40586a7022a 0xcc3ed880b0df1 0xd7c1b080188067) (w 0xa9c20286248fb7 0x8442aa4625954a 0x9c43f842118416 0x167a3f8c0d7146e)))) (q (q (q (w 0xcbc34783091526 0x1e241b682e1104f 0x21660d781c8906f 0x10c41148b3707a1) (w 0xccc0fe878104fa 0x24963c487b1065e 0x7f253ac30b01b5 0x2b4637a8a6916b2)) (q (w 0x29d2585c24116ed 0x29cc534832f045a 0x2340ed86b50f12 0x1e243d88ad094eb) (w 0x29d2568c36d011a 0xf5c01d874b146e 0x1e245688a690dea 0x2d2429285230fea))) (q (q (w 0x2341da873d06da 0x2aca589c1ad0252 0x2ddc11480a50f1e 0x1f2c3ba806103ce) (w 0x12e440586a71626 0x1b82589c033011a 0x264a589cb131016 0xdb4115832f0616)) (q (w 0x79407e81db0d6a 0x1c4c3ba4993835a 0x2acc11489930f96 0x148c3fa878d0f12) (w 0x1d8404684b90a4a 0x1b1c39e8a8b0d4e 0x29d2389c0331626 0xf5401d86bd0fe2))))) (q (q (q (q (w 0x1e245688a690dea 0x149429187f50b92 0x2341da836d1692 0x2942938848966f) (w 0x27e41a68b790d8a 0x1aec59b86cb00c2 0x2cde27c808d0d0a 0xa5415080070685)) (q (w 0x23341e5827d05da 0xd0e399839707aa 0x2d461b685df1325 0x274c4668ac90ee1) (w 0x1a3c2a94ac98e9e 0x7dc06580cf0e8a 0x9f40e481cb119a 0x2b2451d83650666))) (q (q (w 0x3dc0bd834316a2 0x2abc55981e50452 0x1e343c487b10b2a 0x149429185290fea) (w 0xc9c59b8a8b00b6 0x2c4c04681db0d6a 0xd0e3898033035a 0x1b7c3868271106d)) (q (w 0x76c35a8ad107b2 0x1b7a389c6db011a 0x1c4c37287f90216 0x3dc13e88cd0dae) (w 0x29cc53483330452 0x1e242ca86d51602 0x149429185290b92 0x1b843588a8b00b6)))) (q (q (q (w 0xcc0468b130686 0x1845bb84748687 0xec19947138482 0x2c061a1865a9593) (w 0x9c4196850d132d 0x158c51e878904de 0x1e7c50781cb0ca2 0x11e425488510862)) (q (w 0x13643c084db1272 0x6b432a81db0d6a 0x2844328485186da 0x9c451e4939955e) (w 0xdb4197883708fe 0x15a42e685630f12 0x2c6c029885a932f 0x23c0ef8843113a))) (q (q (w 0x76c35a89970122 0x8ac2b48501035a 0xe444f0499781a2 0x17f4200844b0742) (w 0x34427c8615098e 0xd341c4444b87b2 0x19641ec812f0896 0x173432a8641132e)) (q (w 0x24e42b585bf0ad2 0xdb427c880b0c86 0x2bbc54f412f835a 0x2a9417f82e102ae) (w 0x283c4e984310cb2 0x76c35a84b90ca2 0x16fc2b485f10ac6 0x202c32189390ad6)))))) (q (q (q (q (q (w 0x6b4580864f09f2 0x112e01983430c8a 0x112c3c6812f10a1 0x193c0d689390ac6) (w 0x1914019880b0c86 0x4be1a18b0109f2 0xd34200816d14d9 0x196417f815708be)) (q (w 0xf5450789d30862 0x16fc5578651072e 0x186430d85170be2 0x13e4321812f0c3a) (w 0x193c32281ad1016 0xce1a180331602 0x93c229847503fd 0x19041b28a3b1532))) (q (q (w 0x16e2097c4eb0956 0x2af41c28651153a 0x1964537840105fe 0xd341af83610992) (w 0x1844fc8b790c86 0x12ac275812f1016 0x2c0432780330cbe 0xce1a186450c82)) (q (w 0x992097c0770cf9 0x9d415c8013002e 0x9bc0a0416d84f2 0xcb20a0c2a50546) (w 0x178a127c25f04c2 0xccc0fe868f05ba 0x134142878684bf 0x9d60688b0684c3)))) (q (q (q (w 0x167c19182fb11f9 0xcbc34783070612 0x4be09780328573 0x98216ec08b1725) (w 0x60c3c042618116 0xcb612f81fd065e 0x2ea1a1c12f0dc1 0x29d205dc0d10196)) (q (w 0x1e240468a691592 0x11d61b688948897 0x19922f1c80b0685 0x64c46e852d1132) (w 0x249408d85fd04b2 0x1e0411484f9170a 0x1ec41b68789065e 0x97c33882ff0cd2))) (q (q (w 0xcbc0fe87810306 0x5f43d8836d076a 0x19ca12fc6710f12 0x125c1ea866504ea) (w 0x170c2a684f9076a 0x19ec17f836d071a 0x22c05085030a76 0x1e43c4817d04be)) (q (w 0x5f603b867100e6 0xdb412fc2ff0719 0x19c40be867b0b6e 0xcc1a189d300ee) (w 0x1dc338417d8bc6 0x4e22f1c03304eb 0x15e4115879f1636 0xae442d85af0f52))))) (q (q (q (q (w 0x150c2c7886b050a 0xdb40ed86b5011a 0x22622d7c05b1112 0x16bc3c482b91102) (w 0xdb40ed86b5011a 0x199402d88890cee 0x20dc1ea86728573 0x16e42db85c915a2)) (q (w 0x19dc15c834d02ae 0x1bc0ed86b5011a 0x202c039807900ee 0x1e243d8832c8573) (w 0x1dc15c867a865b 0x5f401983430bc6 0x7f20bec34313a6 0x1b3c36d8837172a))) (q (q (w 0xae63d8878906da 0x189c07b819b117d 0x2974358823903e2 0x15342e482b90106) (w 0xe342e185b90b6e 0x199c03a836d05fe 0x172415c45af8daa 0xbfc1c685b90b6e)) (q (w 0x234333807506da 0xae636a85af0d9a 0x16be19685230151 0xd0c15c89d30dbd) (w 0x2ea0bec17d0066 0x2ee0ed86b5035a 0xcc15cc0770d01 0x26ec05445e382fa)))) (q (q (q (w 0x114c1c18a988c2b 0x198c3ed80608c33 0xcc2f1861900ee 0xd84350412f825e) (w 0x7fc1bd83830bc7 0x13b43fc8a3313a2 0x2daa350c4ab0d0e 0x141c3c0c3650862)) (q (w 0x1940ff8401125e 0x12ac34384b90f72 0x178a032c2ff0dca 0x2d8c36f806506be) (w 0x1b9427586190d42 0x5f409783430daa 0x11942068ae680cb 0x167c58d82fb08ce))) (q (q (w 0xd0e1858acc82fb 0x2a9c1c6894112fd 0x178e032865a881b 0x153428f8815006d) (w 0x19442e185bb01a2 0x13e424b83d5071a 0xdb41da8a5d0c86 0x76c32c864f05fe)) (q (w 0x1942f1865f0c8a 0x136c115817c806f 0x5f63288b91154a 0x189433c843b0421) (w 0x16f428b85f102fa 0x142c42d838d0b86 0xdb432a86490a1a 0x1ee03d81ad05fe)))))))) (q (q (q (q (q (q (q (w 0x1ec04880fd14d1 0x1ec417083430c7a 0x193c32c836d0f12 0xdb440586430a66) (w 0x196432782ff0cbe 0x191401980370c8e 0x20e2019c5e300ca 0xca01bc22d01f2)) (q (w 0x1c4a019c5e313a6 0x194019864109de 0x196048895a8067 0x24ca03dc2090c25) (w 0x1a9c4fc80919616 0x5f64fc8b7881fb 0x136e052860714ad 0xa5228fc0770cd1))) (q (q (w 0x30c06383d105d6 0x6a412c42eb8022 0x181630280a48bc7 0x184e0d6808d00ee) (w 0x9c413f83510281 0xc045b682a3070e 0xbac519461980b2 0x5f6255817d088e)) (q (w 0x87a175c2f915e1 0x88c5478949162a 0x1896046885e843f 0xec2350c0df03a1) (w 0x122c350431b8636 0x6a42f18b7d0466 0x2e2407946a18446 0x15c31b47138fda)))) (q (q (q (w 0x79c5a583448f3f 0x1c0438943458446 0x1a844c081b7134e 0xd3410f46a18446) (w 0x29a42e180f7070e 0x164c05485230a5a 0x87e04682f105ca 0x16542e1830b0c31)) (q (w 0x18dc294852d0f4e 0x10643a5805b0152 0x18663b0871508e6 0x48611282350241) (w 0x26b2389c30f0925 0x48609082350842 0x70211ac2830f0d 0x702123c247049a))) (q (q (w 0x1ae249832300d6 0x90451d80b70f9d 0x7b407b8a94849b 0x1e243d547a783d6) (w 0x249c55747a98a46 0x29ca3e7c0770f73 0x1fd43c687891326 0x2aa3edc5250a46)) (q (w 0x2e14344466d8cda 0x244c2e9889c8d13 0x1fb65c380aa8ba7 0xa8a3fcca6916d1) (w 0x11fc48d480b913e 0x2a2a428c88b03ca 0x1f6e046836d0fb6 0x220650b848310a1))))) (q (q (q (q (w 0x2d321d2c26d0749 0x222e10e85fd1366 0x28c244ac0ff1225 0x9c41d1489f8706) (w 0x17f425743a381a6 0x23761208a34895f 0x220247ec08d09b5 0x246e07f8881811a)) (q (w 0x249607f82831101 0x29ec4fe83091559 0x1a404049278b66 0x1f363e68ab2925f) (w 0x16ca3cec79d1515 0x227c5c649398906 0x8a4542489f946a 0xe0e1c18b269293))) (q (q (w 0x256e17c8357071d 0xb8a38dc2230e35 0x2e02171c64b08f6 0x26d4343464b81fe) (w 0x26060278ac092ff 0x264e12783431605 0x11023ffc04f0ffd 0xfb24cbc4d50306)) (q (w 0x3241d883b3072e 0x119c09c826d0802 0xece0cd80591202 0x2a32480c2110391) (w 0xbe415349ad836e 0x209e13f8826936b 0x1d42047c08f15f1 0x2c324e8c3f31512)))) (q (q (q (w 0x27724fcc3f107e6 0x2a24489854f02fe 0x7c139417f93a2 0x28b200fc2a3053e) (w 0x1cc28649d1811a 0x10c41dc49dd80f2 0x285e0498ada8773 0xb2e16782cb0755)) (q (w 0x7ca167c28310c1 0x14446d48618132 0xa0c53d810691b7 0x230c0ef83be820f) (w 0x209c1994a2d8ff6 0x2554448850a904f 0x218608e88609123 0xb8a519c0ef1595))) (q (q (w 0x1f2c3ab876d16c2 0x28d627c84fb0972 0x41a090c12108d5 0x16dc235c7890ff6) (w 0x206c1c6804d00a2 0x14242ad4a3b8506 0x12c14587868a13 0x126432d455b8116)) (q (w 0x25cc2b0881a947b 0x1b1c02d891b0df2 0x126451e82830e7a 0x12643ab4973946a) (w 0xcc4b9ca3512e6 0x1d40c98994946b 0x87c2d7861901a6 0x196c37c805b011a)))))) (q (q (q (q (q (w 0x1dd4224836d0d42 0xed4193817d068a 0x1b1c3a586a70e2a 0x25cc51a867d08ba) (w 0x25f456886f881a7 0x26f41c6806f0b6e 0x1db417f865b00b6 0x5f6019836d0d8e)) (q (w 0xfbc0be80fd0ee9 0x34e39e897301a6 0x1df207ec4b90f95 0x2343d186f90452) (w 0x1ec441b8a130106 0x16e42db85c90f12 0x22241c6826f04e2 0xdb432d805b1352))) (q (q (w 0x1d2c3b0871501fa 0x1cf43b682ff0d8e 0x13ec06989730066 0x126427c80d381a6) (w 0x8ac26c40d381a6 0x5440ad40fd8952 0x12c4259899f0792 0x111c4f984e3090e)) (q (w 0x27e20a8c23b09ea 0x25720bec75d05fe 0x27d43b4419387b2 0xd1603f8908843f) (w 0x7c210fc21f0ec1 0x112449143ef95b2 0x12ce2e489768953 0x25d22d7c30d12d9)))) (q (q (q (w 0x25342ef461986ca 0x1e641ac86768d43 0x1a821f8c3f707e2 0x5f21fac3f507e6) (w 0x1d7417f838d10e2 0x1d941fa875113a6 0x16bc13e861907e2 0x1ff44bb43f18ec2)) (q (w 0xfd61f980d1047a 0x1c9c10f83f10e6d 0x854416421f8de6 0x3e440943f186b2) (w 0x17e164805e87ef 0x1272164c3591505 0x1c7c0f2446f88de 0x6b4039807907ee))) (q (q (w 0x8b40818a228b5f 0x1c9e04180a68d43 0x31606280c70925 0x8962108225099d) (w 0x16c44e81750271 0xbb423947a381a2 0xf4406184148ffb 0x16c2ee4415872e)) (q (w 0x204e10a86128bbb 0x20de04f809704c9 0x76054801d0149 0x416082828b1101) (w 0x11e58c8047156d 0x225a0e3c213038d 0x1f8a145c0ef11fe 0x119c09882bf02c6))))) (q (q (q (q (w 0x1f8c1ad82188263 0xcd2098c1310332 0xeca0b1c26704d2 0xf541d742198606) (w 0x7a41e184e28607 0x6f44d941e98916 0x21c6213845e8767 0x1e2446188bb0665)) (q (w 0x16cc1a0817e9177 0x17243c487fb114e 0x202c292852305b2 0xe4c1da87870152) (w 0x84c55a417f8506 0xd060d687cc85b3 0x23323e6c0630d71 0x23fe0a980c316ce))) (q (q (w 0x2e3a470c36511c1 0x2384273492389d6 0x1e243fd83bf0862 0xbfc3fb48e18506) (w 0x44341496d8506 0x2cea341c0c70186 0x3041d649738586 0x13b44794975818e)) (q (w 0xb6c3f148f38956 0x274e18689fa9353 0x9f41c283650669 0x288e17f80be93e7) (w 0x10cc3d089eb1185 0x88c4bf49eb8f62 0x3044594a358d0e 0x22ce1d683f9018e)))) (q (q (q (w 0x31c061869107a1 0x1a6c202869185fe 0xa0c13f85ed0b3e 0x1a3c2e4830904fa) (w 0x1a2c413832f0666 0x16dc12f44058d3a 0x2cfc353425f8f12 0x31c061801101a6)) (q (w 0x17b4348468b864e 0x1aac201839f0b92 0xa0c138869b0d16 0xccc202847f04fa) (w 0x97e1cd825f065e 0x23fc4668abd0529 0x16d2202c0c30022 0x5422e840512da))) (q (q (w 0x1a5c19380110016 0x534459425f84be 0x1c5a0a6c0c70182 0x44005801504be) (w 0x97c046864084bf 0x14240ce425f8d12 0x1c3402d8640880b 0xec41f1826d0b0e)) (q (w 0x10042018697029a 0x16ec3c98815098a 0x8241ac83850b72 0x28d4331897f0d56) (w 0x44005801508ba 0x1a9c17f80c70182 0x22fc0cd85fa8183 0xf8c2da858701fe))))))) (q (q (q (q (q (q (w 0x5422e814d07aa 0x248a063c0110016 0x192c55d86af0452 0x21ac13e88cd0b6a) (w 0x44005801508ba 0x1a120a9c1530186 0x31c27c8153093a 0x16ec2bc854d102a)) (q (w 0xbfc1c285c30b6e 0x31e35380c10d12 0x168c1a680810fd5 0x4400a800b04be) (w 0x190406380c10386 0xab41a4827a8183 0x3144fa80c7896e 0x1a9c06089d9061a))) (q (q (w 0x2c00a825f0b46 0x312060c1590022 0xdb42d1830d018e 0x4400580150d5e) (w 0x1c5c06089f502b2 0x31e008800b002a 0x253a0a9c17908bd 0x4427983350782)) (q (w 0x542d18717061a 0x3041b280110016 0x97e22e80c7029a 0x16d42c389250c81) (w 0x97c35383d507c6 0x1a24008800b002a 0x53622e80c7029a 0x297c06282b3096d)))) (q (q (q (w 0x1c5a062c30d02b2 0xdb42d180c511fe 0x1174063814d0d5e 0xd94008800b002a) (w 0x8ac4cc40c18182 0x3044ec8716818b 0x306008800b002a 0x28da063c34f1295)) (q (w 0x35c3fa85c91172 0x306060869281af 0x1f8a0a6c299073d 0x63422d415993fa) (w 0x2b1a12fc3cd0792 0x6c40d78b1b0096 0x3445578843026a 0x6dc10d81d28097))) (q (q (w 0xcd405b833884f7 0xa66060826904ce 0x15e42eb861d15e9 0x35423e43498aea) (w 0xc8a1e0c2070426 0x11f61a6835911be 0x1314064820910c5 0x12763c984030e12)) (q (w 0x12de3c487fb124d 0x41425b85b7071d 0xabc138826f011a 0xa0c201839305fe) (w 0xf8c2c68aab08fa 0x29742da825b0936 0xac414c89a30b82 0x9a42c082b70556))))) (q (q (q (q (w 0x4162cd80c104ca 0x12ac275836509c1 0x2aac56e859d12da 0x16d422e808d020a) (w 0xa644d185c114ba 0x30415b82ab0562 0x1274237898e820b 0x212440c85b90092)) (q (w 0x2a342cd847d05fe 0xa0c1358add0b3a 0x9941348a5d0b6a 0xaac15882991346) (w 0x16940db80c1056e 0xaac1588aab020a 0xc72024c0c1056e 0xf54069810586c6))) (q (q (w 0x124133826b1362 0xa644d1826504d2 0x30415b82ab0562 0x2124452832284b7) (w 0x11be25c847d06c6 0x34c4d683d504bd 0x1274237859a893b 0x99c135845d04b6)) (q (w 0x1704024858700b6 0xa644d1826504d2 0xadc15582b11556 0x11f4424425b8182) (w 0x165412585bd0b36 0x246c151859d0b4a 0x96c2da828315ba 0x170402d8aab05fe)))) (q (q (q (w 0xa644d1826904ca 0x30415b82ab0562 0x263a024c0490b0e 0x92e20084031412) (w 0x96e07883f90761 0xaac13482650209 0x1672082c0c1056e 0x29742da8add14c2)) (q (w 0xac414c89a3020a 0x2aac06082b70556 0x30415582b1056e 0x92c4088822820b) (w 0xf54069859b0942 0x2b741b685b504be 0x994135845d0b3a 0x268c082826904ce))) (q (q (w 0xac455582ff0532 0x92e06082b70556 0xac431582150031 0x179406082b70556) (w 0x6608285870092 0x8ec0f584f31241 0xa0c2e0891b0b4a 0x52c2da84590246)) (q (w 0x263c410825b07aa 0x9ac22e84b90032 0x92c14c89a304ca 0xaac02481050b0e) (w 0x6606082b70562 0x5540c6824d0381 0xf5412389230a0e 0x12ac2758b230926)))))) (q (q (q (q (q (w 0x92c00c859b01a6 0x9ac22e8049020a 0xa644d1826904ca 0x30415b82ab0562) (w 0x11ec19840198e2e 0x4160db89088093 0x48e28783110409 0x1212102c4b10e25)) (q (w 0xd6434042478612 0x246402188f08497 0x1cc2814043836e 0xb445408320849b) (w 0x2caa12fc1d904b7 0xd0a134c7f50f26 0x2cba0dac1b516be 0x41a14cc07301a2))) (q (q (w 0x2154515810791b6 0x171c2e787890ff6 0x1efa155c2830726 0x1cc415583a10806) (w 0xe4c38e8307061a 0x1674018838b0932 0x4a41f287710d1a 0x126c52e875b0e9e)) (q (w 0xd4c1ad87e28557 0x1cc41418106856f 0x4a438e86fd0fca 0x12da083c0310726) (w 0x12446d88ad12e6 0x1e241c98283011a 0x83c10b82b685a3 0x124c24f84bf115a)))) (q (q (q (w 0x27f41688731061a 0x21543058107086e 0x173c2e687890ff6 0x1efc20183a10b8e) (w 0x1da424d83e50ee2 0x1d6c1c980c90e3a 0x167424c803114ba 0xaac03e81cf0d02)) (q (w 0x3940648a5d0732 0x11aa083c0e70e9e 0x21120e7c051009a 0x1b92155c6af142e) (w 0x41e3ba865f020e 0xade3ba82570931 0xe3a168c5490271 0xcc617c830786aa))) (q (q (w 0x12a21a1c05b0c29 0x24943ad43b1851e 0x11be4db877088d7 0x34c3bb824b1521) (w 0x24943ad85f30e9e 0x11be365877508de 0x1bc52283650215 0xf7c12f859d0ee2)) (q (w 0x18c24d830d01de 0x247a23ec7e70e62 0x1bf443e859d1286 0x197c064847d08de) (w 0x41c15b87e70d96 0x41e3a087750dca 0xade01783a901e9 0x21a21d4c0ff1125))))) (q (q (q (q (w 0x26dc3b882ff13e6 0x16c1a685910b72 0x270c249446f861a 0x3c40d583a7029e) (w 0x1bc01581cb01ea 0x3244ec849b04b6 0x11bc3fa87750386 0x1d0432f86cb061a)) (q (w 0x250c50643a78eea 0x3d407883d50296 0x854340446f83b6 0x32424c87cb04d2) (w 0x1d3a23ec775069a 0x1d6c2a085f304de 0xe14141817506ce 0x21a409a81390e1a))) (q (q (w 0x1da44db877105fe 0x15142c885b903b6 0x3241d3873108fa 0x197c365805b069a) (w 0x1d3a09ac7750e82 0x9fc1b388cd0282 0x3dc039807904fa 0x7945458869070a)) (q (w 0x15c429285910b72 0x6b402d871d0ed2 0xbfc492875b011a 0xfdc2b781e48273) (w 0x72c106807300f2 0x4e43fa826914f2 0x1ddc24c84fd0ee2 0x234492875b0066)))) (q (q (q (w 0x70c064871d0ed2 0x6b4365865f00b6 0x96c1ef8b828273 0x22121d3c4fd092a) (w 0x16c1a6868100ee 0xc341d3877105fe 0x4d437e81390e62 0x197c36581c3069a)) (q (w 0x72a09ac7750e82 0x9b438685990a2e 0xc343f5831d00de 0x1e7209cc05b0192) (w 0x1cc415c83a7835a 0x4d406481ad0272 0x4e632f86cb0e82 0xc74015849108dd))) (q (q (w 0x70c24d82b7064a 0x4d43ba81390dfa 0x4ce01781328273 0x3d409c8a630ee1) (w 0x1dd40e181350266 0x4d620d83aa81eb 0xde4189413987be 0x3fc1418850856f)) (q (w 0xdac17987f68627 0x16fc125884888df 0xc82125c8330ad6 0x4ec24d447d8922) (w 0x854125413b83d6 0xbc015847c8497 0x24da015c2ab0276 0x38450b859d037e)))))))))) (q (q (q (q (q (w 0x1bf44a184450056 0x1d0406486810496 0x1f2c24c84fd0ee2 0xae3ba80f50932) (w 0x41a070c0951391 0x6f40ad402b8056 0xbbc19d40f58462 0x16c1f5410785da)) (q (w 0x92e5bf89b08277 0xaae02d85491139 0xcee03b82150399 0xfae10b840b0989) (w 0xc0a15ec2bd04e5 0xde40b64303872e 0xc4403e831e888b 0x11f63dd8498863f))) (q (q (w 0xd8e15482b306c5 0x2dda242c36d11cd 0x16fc2e7449596e6 0x12a64ec86e2893b) (w 0x271404d809502c5 0x20c13e880a82c7 0x12de1868807066a 0xd941a186d11035)) (q (w 0x1c04044b7896e 0x15e42ea886c89d7 0x172c0a6823c8a0f 0xe4c30186090ff6) (w 0x22b451786d6829b 0x16e42db87930f62 0x142625484a102ae 0xefe4358597077d)))) (q (q (q (w 0x26ea287c9f50dc1 0x2782182c85f060a 0xecc12c454191ee 0x15261ac86668767) (w 0x141c30b456f8952 0x27ba283c4d70c3a 0xda41b7843505fe 0x141c116822b0d9e)) (q (w 0x160636f84a90942 0xeec240830d0cad 0x272c1a486170baa 0x1b7c07f84a90b02) (w 0x1b4a2c0c4a90a92 0x1b8425485810b52 0x1b844db850f0dca 0x16044db869e8b03))) (q (q (w 0x143c37286e1076a 0xc3440888ac8b03 0xdb42b886d30f26 0x1f8c0d9857303c2) (w 0xe8413680cd14d6 0x179c2208403073e 0x128436d86cf0aa2 0x6ce36b84a9114e)) (q (w 0x22b445581f90261 0x15e42a685ed0c16 0x6cc2e885c90b9a 0x100c25086db0d9e) (w 0x4c621c84a90dae 0x6ce06681991049 0x1284269882914d5 0x22b41a68ace83f3))))) (q (w 0x15c4369879302c6 0x15cc0f0836506da 0x1b3c098848103f2 0x1b6425086870db6) (w 0xbfc0d9843b0872 0x4c625486d70806 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,15302303891),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(14,153933305790469),(15,12102523333613684621382),(16,1333088032240345093),(21,17047003262),(22,14765670533),(25,139103724535895),(27,11437553313092724973609),(28,140204712902839),(33,140200014946439),(35,1148550411634647175),(36,1540298698364862486),(37,419277059774614987902954369941925930410004),(47,9887945740058032709636),(48,1148557008704340130),(49,8412530502476195242009),(50,11437373169107428777991),(51,124824616366432827151122451),(53,619038332069011620116506788020),(54,968371786755506323),(61,15385435793333240111145),(71,14647106643980540108804),(72,1153061709319962812),(86,1270067325613342747),(87,155039394127890),(90,85838345315539249942134796),(93,421967749017621098016838501415330152333316),(94,14093884498193632993367),(95,1585335794821365789),(96,1335409),(98,1720444884026351671),(99,1711436585126076507),(105,139103523110999),(107,15385071001762416197637),(108,262460819671553603842240454660),(109,252559716987521837668862312452),(110,732948758531360015135107252228),(112,1144032512986611838),(113,70126147164342885991891080),(120,810742502202318980),(121,1026915284316102788),(122,824254400864469142),(126,1720444882952609847),(130,1031424932129702021),(131,131406069620886),(132,10847144907794660253702),(133,4169401061502011777044),(143,819750800968704134),(144,1148557009912471714),(145,1017916332270862483),(146,1035927981128999046),(147,1035927981531652230),(151,9335092931772841107481),(152,22747161760939217125278898246689887899179326709798),(153,14765301893),(154,8892375604550803497156),(156,9187564042126802657476),(157,10920936392636995239961),(160,446468079719961639672241948649216935002116),(164,1769972931565568044),(166,14056914439506230026321),(168,9408924972660920082594),(169,13577312604387119865903),(171,12987079847173117673559),(172,487303126926414804873430394193598350737452),(173,102266259734690),(177,1040453574143000708),(178,11363685274753373192237),(180,1044961022799741061),(182,125908712800453),(187,12282257558),(190,202326246514785),(191,20937876512142583823452365226950967304),(192,1396146124410445839),(194,129359121261711106125381646),(195,77379738813397469150724264),(196,105015642857649),(201,140204444623079),(203,16712081639),(218,465557787682868470582723969438175038078995),(224,837769598330101906),(227,11363757328498919055401),(231,8376890211578125284721349147959305),(238,124826092322162295106363431),(243,139104865722574),(244,77380661344279578105241767),(253,136347831246941),(254,115465033918161135642271766),(255,77380587633858430155210914),(258,140202900938930),(259,14020088513050473570349),(264,14905446626656480772125),(268,61151141169391593414703981282243977233),(269,103915996954786),(271,7181353014),(274,1153060609002799277),(280,100617260728470),(281,12819202210),(282,3800452665379574169608),(286,1612349146651205702),(289,105015642783906),(290,1148522920622260386),(291,124826203002631686776643639),(292,13577312601638340788271),(293,70126220951332925597876375),(294,118779396986059571631013892),(295,188022797295683),(296,100617461874836),(301,128107198849172),(303,1049454174516191380),(304,51682885181447),(305,222108194734179),(306,887298196832829572),(307,896305396087570564),(308,15385147558008749203492),(309,124804368744580),(313,1459221259950268420),(314,52780115107861),(317,824258249289384084),(325,1044961019779252357),(326,12027736550504854511622),(328,8191322758109539254407),(330,117661570228358),(331,126457663250566),(332,3726634145196720463891),(339,15053020595190753755202),(341,3726481016212118773782),(343,3984951637365066612804),(344,932334193106534532),(346,279807395833728110513388732462),(347,14698602646),(348,1143983578141630485),(350,1459221260285812740),(354,13577312605486631723077),(356,4612194980717128024093),(357,1044961022799651021),(359,12101528030948404568089),(360,1771072098453726347272),(364,2535563670948496279326199803977774),(366,1261055727171215367),(367,2251609936497299083896645445173292),(368,1860056472676393039),(369,572019281996005463),(372,1117024113858846924),(373,1477236209624916038),(379,123314603042287727034376258),(382,1139540462862303411),(385,1121523316177797284),(386,34155733495824480477560849),(387,1585335794821365837),(393,3800421122591674408982),(394,126458266828947),(397,584376917884796147473245946020),(399,14765432979),(406,8376949636931804880066890956980228),(408,193522435891277),(413,11363757328497979400217),(416,26296424243129542303227924),(417,3579091732647842619414),(418,125906229543045),(420,11474446833129337110566),(421,9335052421375286984858),(433,16913244367),(442,17614218290707897049534109230584750124),(449,1148544363783618662),(453,125358419640452),(458,140204712960173),(460,15436906723),(465,1603336999258103813),(466,13134969048988199067689),(467,26296165957179615255666708),(468,11437445226701668032534),(472,8892375605650516533455),(473,77380144641767090760868002),(476,1612420065151172695),(479,279807698139001511263187812377),(480,114859316620751259287593005),(487,71939646596769812619509894),(501,14020088508101261893661),(503,8486430124843791212694),(504,4612235510914549719069),(506,3948067158065498464297),(507,2150098843603716459575852614696964),(508,1135039063399170220),(509,1144046262788087982),(510,10367565622014466637846),(511,115759333124481663594061846),(514,32038674262801896899411984),(518,980554901272097694702830632989),(521,2271899778577775274351287710793772),(522,71939609694265668510605484),(523,307042076661112988414421516332),(526,8892375604550803300525),(529,360325355262885896),(531,279808000370424893023302664236),(533,77380587633869427754893516),(534,13503584177088541343790),(535,633901471333153050184327233708),(538,309519165997544756919495245870),(539,13208377720165357772847),(545,311994441502579288907440308268),(546,1031446924644434117),(549,8376949633909195151582347344945156),(556,1080995317645164718),(557,1144046262788145326),(560,13577312605488510509093),(565,76775275615304244483399705),(566,1148550411768438946),(567,436896997912920086),(570,1855552871975321687),(574,16711123040),(578,4686035998008136097852),(586,9445881522747860443298),(590,2924897),(595,123315119627687931564097602),(596,136901278269492),(599,9445872508950931685538),(601,229255355867172),(602,1017933926738911410),(603,64987510873690423223853064),(609,15385147562958698979373),(621,2213857015963387609108),(624,77380661420845722727334094),(629,98966046916743),(639,1751936540138848260),(640,3481897),(641,1769950938648330244),(642,9445872508951535780027),(643,38387896273771049448300582),(644,5050765688110972846287810986696756),(645,1823994134176776196),(646,1842008532686258180),(647,17114234932),(648,15385147558008749203476),(649,231452566929416),(650,3514653),(651,3547445),(652,1860016886029533206),(654,1139536614974398628),(655,819684822552354837),(656,14352044320389790793794),(659,2892057),(661,3514649),(662,3547417),(664,3318043),(665,226505905651792),(667,1333091880732491801),(670,49183728018801218013165088064927760390),(672,77380661416341023722627262),(675,3023145),(676,810716658913746996),(678,3547433),(679,14499618272979467206722),(680,14942340130748496445506),(681,1783483730447679532),(682,1819512527466643500),(683,1842030525603495980),(684,3252549),(685,3800452665380647936007),(688,16643792977),(690,13023964316573926596628),(691,3121461),(694,2150190453584585897409895756611588),(695,1121495269772075060),(701,1711436584052023325),(704,6641291790627063103529),(705,3252551),(707,756685010740740136),(709,14462706768234515324934),(713,335881),(714,3481929),(718,1143994578694602878),(719,14610298737421724516418),(720,1080944183911415920),(723,15237582613719651172374),(724,4686036005155699957847),(725,3800484194429417340950),(726,3514711),(727,540419908405385789073630399235132445892629),(729,1540287703248683030),(735,3514721),(738,80273342496864),(740,3416421),(742,3481957),(745,31133566489221897969254408),(747,3481959),(750,194066553970710),(751,210015244607582),(753,1153054008510218409),(754,810728206269186100),(759,1720444884831576111),(760,3481969),(761,16711999717),(764,140754603163863),(766,139100905914530),(767,140754468872411),(768,633901772789227611178028703764),(770,2213848007114865426452),(771,2531609),(776,37783433305389451108917273),(777,3210003715043230982169),(780,14429904991),(785,136354073264332),(786,10330568524684251570193),(789,4612194980714644938793),(797,1144046255203557417),(799,631425591254555267487008948396),(816,591805464999363113123472277638),(822,360326454774497288),(828,11363649245956354228265),(833,127558852722851),(839,119998505593084561080893444),(842,1080995317645164711),(844,138003474841748),(847,8855473082259450224692),(848,38387896273771052065546287),(850,140204713033911),(852,13245334269153927553118),(854,14093951069),(858,1491011),(859,633901773896658357116427010258),(865,4169401060401426366472),(878,2150098843603716468584700197396484),(883,4685968444013859700798),(884,12101960390808229453849),(890,103367843486942513972305945),(896,103366241173637),(898,1026924081684324520),(900,15385147566807594008612),(902,1477242806694608904),(903,436899746759081992),(907,136349240836228),(909,9445872501804106162344),(911,14647012062339038109700),(915,1261090910469521416),(916,1387177408666705956),(924,14093884496543895789647),(931,1540300898462031959),(937,487301963791058876397327453678848872620036),(943,1585447395251560456),(945,1612356293946564646),(947,104465887019047),(949,1477224662806372377),(956,1540287703718486098),(957,3579091739243838603272),(958,104465887043734),(959,1720444885033271358),(960,8818548032079724814416),(961,3023205),(962,3468379737509561810964),(963,3468379737509561810952),(964,3383639),(965,1481735960290443286),(966,3383607),(967,2547993),(968,2287643992258225815572),(969,3416445),(970,3121505),(971,1589839396126687324),(972,4612235516962065334364),(973,4612235513113774637133),(975,16643203081),(976,14093884498193834369086),(977,10920927384338631565337),(978,423386195406520339),(979,57430728741723228793978967),(980,1265563178176503830),(981,1540282755446104086),(982,1396149973036736534),(983,1153061709319864540),(984,3383679),(985,38388006967749041380261936),(986,37783433377478385121067088),(987,11363464594523139842073),(988,30527332525343722908598292),(990,140204712886460),(992,2271904730338006202848682145497134),(993,140204712886453),(994,3579091739248268337174),(995,3137889),(996,210562987049040),(997,17248010364),(998,68916667739741308687400985),(999,30527332525343723177058326),(1000,1603336998251692068),(1001,140200014921878),(1002,3579091739247999860806),(1003,9445881522749269713084),(1004,309521886228302928163606331430),(1005,2576128492271751751310281791447060),(1006,1724940787072729168),(1007,9445872508951536042172),(1008,1153060608666992819),(1009,262470492037476332793191841836),(1011,12617949331),(1012,896315842521899142),(1013,14765711508),(1014,2213847999418284015624),(1015,104465886789779),(1016,13135468944695324999685),(1017,1044962122310688903),(1018,3416373),(1020,28412966742131482971783188),(1021,3383655),(1022,77380144848943670346965168),(1023,1261030437598470149),(1024,8781695141208258961583),(1025,1391681012522254396),(1026,14020097521897922011165),(1027,14899929238),(1028,1337602078235050020),(1029,360326454774513672),(1030,37783433305389451108974621),(1031,16980582632),(1033,4612077861835095908377),(1034,3449161),(1035,2892105),(1036,436899746759098376),(1037,436900846270726152),(1038,1153061709319880926),(1039,4686035998008270356542),(1041,37783433354953239219109968),(1043,59157582676319694354885823030234365956),(1045,1878069772278267964),(1046,4612235510914550038588),(1047,4612235510914415722556),(1048,76171182117838041390874757),(1050,100617461989524),(1051,7932987261437885997188),(1052,1396149973036736550),(1053,13134545706772720951337),(1054,1724931989905834064),(1055,3121495),(1056,2810167),(1059,4612172460519632535612),(1060,193521630584924),(1061,196264503443464),(1062,188572754493532),(1063,1148555905367113890),(1065,28412966809694825110355993),(1066,3514697),(1067,1711436585126060123),(1068,1387141674538803220),(1069,1787965337157812228),(1070,228700096462856),(1072,1040435979809603719),(1073,103366375415972),(1074,77682671415708311308050484),(1075,77682671415701714238283816),(1077,12101573072442370629657),(1079,940942028867029695485570678852),(1080,61146779985817524438604509915531132972),(1081,4169450602750603296816),(1082,508960090381402120),(1083,508960090515619908),(1084,2924873),(1085,9445872513900143411373),(1086,103366375415941),(1087,99517749108884),(1088,3800421130838347137049),(1089,11274493961),(1090,3579082725447514095624),(1091,11363433067675876753413),(1092,572019280922140680),(1093,633901773564598933446817456290),(1094,1261038134985170951),(1095,3726481021160122425364),(1096,122414069709916001290829830),(1098,13208332683068834242601),(1099,1044961022799282309),(1100,153934379556886),(1101,1261037034399662085),(1102,10920927384338228887560),(1103,9445881516149313994914),(1104,10920927384338228887577),(1105,9371909852130196578344),(1107,1603350193599430733),(1108,136904701436071),(1109,14020088513050473963580),(1110,14020088513050473963612),(1111,34155954870293305429254226),(1112,37783433354953239219011613),(1114,1661854653530554376),(1115,14430011540),(1117,1022615853111144877463259627542),(1118,163279154610184),(1120,8191300233512520171572),(1121,15237506057473788264470),(1122,314470321470415540720478142508),(1123,1477242804882251784),(1124,14093884496544566927454),(1125,3137895),(1126,1121523316177813670),(1127,118210788761747),(1128,14430027926),(1129,1117010917370028164),(1130,633901773896662832675353378978),(1131,33249260460539738727956502),(1132,2951794317512816099336),(1134,140754603090127),(1136,124831036756698567075880998),(1137,1603411766250586148),(1138,13208440781556264263750),(1140,1071983720074371111),(1141,13134568224771730079753),(1142,140754200436967),(1143,1040435979809603759),(1144,140200014921894),(1145,1148557009375502524),(1146,1080981565830127687),(1148,77380661366797577248817318),(1149,124807187701924),(1150,3210003715043230949396),(1152,1000348642941646050462498267156),(1153,1040432131183132807),(1154,1612349146651090982),(1155,1026940575902449812),(1157,131403921899695),(1158,100617462079638),(1159,1612349146651205670),(1160,100617260679231),(1161,1612345298226176038),(1162,63478101351928034480901814416608723023),(1163,131944684003352),(1164,140200014946454),(1166,1135039055814598697),(1167,104465887043719),(1170,463918594066292761),(1172,9445881516150320627874),(1173,1130533264211607716),(1174,6247616059698279057990599152410644),(1175,98966181159044),(1176,122408425186410819356295234),(1177,9445881522749135503548),(1178,119688342092277903713206338),(1179,12282380438),(1180,1540287703248429078),(1181,1144034165945630846),(1182,14429905074),(1183,136353871732790),(1184,1585336894333083677),(1185,12818825270),(1186,9408956492909435797708),(1187,120960373399685),(1188,1153061699789250623),(1190,1724939137335443526),(1192,1010265462141191375150966882370),(1193,136354408882380),(1194,14942159953224739758086),(1195,13208440776058035019846),(1196,14094708658021262041135),(1197,193520556679197),(1198,140204444623080),(1199,12752183459),(1200,14508622630532926236950536),(1201,13134644792563942072388),(1202,1603420021110743107),(1203,14020097521898996146236),(1204,136353871487108),(1205,66498852615657145986392072),(1206,4169428084752600719382),(1207,33853833920188962826453008),(1208,103366375415956),(1210,129757943210147),(1211,195720251220004),(1212,9408924967160140701858),(1213,9298127387684947132540),(1214,139100503318676),(1216,123615875086324775648419849),(1217,9445881516150925017278),(1218,120960709066900),(1219,1477224662940590105),(1220,114861087508179586625601596),(1221,1477234009393643528),(1222,108312969494662),(1224,9297974246605583335548),(1225,123625283051928447866822660),(1226,1771072098453726330888),(1227,7748786679091591283086777245089855),(1229,138553096552596),(1230,9408979020801566482594),(1231,8892375605650314944687),(1232,1148557009375109293),(1234,1153024870982221999),(1235,140750106321072),(1236,2150170653798176453410861072367660),(1237,122060220711062),(1239,1771072099553237975048),(1240,70126220951332925597876358),(1241,132503634845858),(1242,123314344747334449559617602),(1243,2040049),(1244,130307430326404),(1246,3579091732646768836616),(1247,127008023134343),(1248,16712081577),(1251,4686022494356415168604),(1253,1720444885033402462),(1254,9445881521099398168751),(1255,1153061709319905485),(1256,10330568524685056909337),(1257,126458266828934),(1258,963839046244343894),(1259,209464549187676),(1260,2072825),(1261,136903559970902),(1262,15089733919008555704326),(1263,9445818463007429746864),(1264,1121527164670107874),(1265,131407076188294),(1266,4612235516962065334301),(1267,16712081640),(1268,193520556818449),(1269,8377088302537625884284743578214470),(1270,104465885880343),(1271,38388006967749042118557776),(1272,9445872513900143747292),(1274,2089209),(1275,3800466180030908203016),(1276,202326246514768),(1277,1035946125889290374),(1279,4169459609949858037808),(1280,37782510954696409709248534),(1281,8412530547011919970436),(1282,9335178527112722612397),(1283,140204444623077),(1284,1121526065091354820),(1285,911199133069738041490151178309),(1286,8486358058452854882472),(1287,136905171460325),(1288,140754200355045),(1289,56826646987983072070380302455355416580),(1290,33249260510085932839911446),(1292,38387896287284599861264464),(1293,14765711556),(1294,77380661294713593589498018),(1295,140204511797470),(1296,226504764604424),(1297,1585335795895246877),(1298,118211594215559),(1299,1603340847884836900),(1300,563003285842878486),(1301,12617964804669589348377),(1302,124825649622825273462874167),(1304,1153061708514443439),(1305,1062975421308903557),(1306,16979877940),(1307,11363649242107861958661),(1308,118211594543254),(1309,17115798362060730315556572930930704409),(1311,14899929286),(1312,138003609215111),(1313,122060220784775),(1314,14899929223),(1315,1040453574143393927),(1316,9335137996365948010660),(1317,1860043277261791270),(1318,3579091732649788907545),(1319,34156213174253781957345348),(1320,71637304344289428509073540),(1321,1135032458006888515),(1322,153933305790481),(1323,1387141674270367764),(1324,140754468610253),(1325,1135039063399170237),(1326,16711999657),(1327,126458737123534),(1329,16712081637),(1330,262474118076966323544475885574),(1331,12282282007),(1333,2576128490155799620174094440783916),(1336,77380661434355418943291554),(1339,8449626711987856973988),(1341,1540287703248216083),(1342,12282380454),(1343,116010624778388),(1345,4612194980717128286268),(1346,1153061705090981983),(1347,16711983273),(1348,1612349146651205719),(1349,10330568524684251570196),(1353,1603343596529541197),(1355,140204377366732),(1356,1148557009912447198),(1357,1657386790648406055),(1358,15385071001762416369684),(1359,61147003104704680988997221355635703874),(1360,38387896287281850679541840),(1361,59152937974807478921969944492704645156),(1364,1657386792662081584),(1367,11363649242107862130708),(1368,119687567288493311217205314),(1369,11437373172956055117849),(1371,1148550411634647206),(1372,10920927384338698674184),(1373,11437445230550093045801),(1375,1148555360645005502),(1377,1477237308465479748),(1378,15237433991081509568537),(1384,1022608598670229528097451335705),(1385,15237582618667923464254),(1386,2150190453584401461496005454520324),(1387,3023159),(1388,126457663250599),(1390,572019281996030039),(1391,194065480204308),(1392,11363433064927097757716),(1393,1711436585125765173),(1394,517249969098023311461261407400700556984364),(1396,14093884498193834369118),(1397,1657386792661942317),(1398,1585335794821480477),(1401,262474118076930293647676858374),(1403,15237474527328594223145),(1405,1612345298024652847),(1406,1585329197751713884),(1407,8191322758105713942663),(1410,8296352310013454361379438493581316),(1411,732949363068065805943653335046),(1412,9445881521099398504638),(1415,8560329705973257527431),(1416,227056332455986),(1419,1720444882952626235),(1420,1148550411634647238),(1422,1153061709118423223),(1423,13208364209364596613161),(1424,1085497268072390852),(1426,104465886920839),(1428,1153061707239055510),(1430,1540278906819895303),(1431,3209972179398599802899),(1432,140200014921751),(1433,1031427681043259561),(1434,10847144917140509089798),(1436,14093884496544566591535),(1438,136351724003460),(1439,75264155684703894810968198),(1440,76775645027646455489609894),(1441,1724939137335214118),(1442,140754200354985),(1443,8892375605650314879142),(1444,1261055728110739476),(1447,1116984526607818884),(1449,623994323909329235073576566948),(1450,1157562008867946598),(1453,1135007721545826428),(1454,1585329197751697425),(1458,9445881522747994783951),(1461,4169459615997507649616),(1463,1121528814003601508),(1464,9187527987483609169974),(1466,77380661434362019100475554),(1467,1153061709319626942),(1469,1391626030229389320),(1476,77380587593330981109899426),(1479,77380661434356521609183406),(1483,1153061709319626935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743048,get4 s2743048 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743048 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c41a783691045 0x12a436b84030942 0x1b7c28786e505fe 0x160436c85f3032e) (w 0x4b428941318dc2 0x128425e87b30c12 0x100c28786e50a92 0x4c425485f30dae)) (q (w 0x1b640cb86df05fe 0x4b613e86e10b02 0x6ce1b2836d1181 0x9b41cf88790ed5) (w 0x208c1a6831d0c8a 0xf4424683910366 0x4c417f80f7025a 0x10c40cb86df0806))) (q (q (w 0x1b5c28786e50942 0x12a42c086d90be6 0x23b436f412d8dc2 0x1b5c254840310ca) (w 0xbfc3da41318be6 0x4c40cb86df0ade 0x12842c086d9025a 0x1b84254850f0dca)) (q (w 0x1a7c5a18ae8825b 0xce413e83c50db2 0x7c424880f70936 0x186404e8239126e) (w 0x1b3428786e50952 0x4c622e86e1025a 0x12a436c869f0b51 0x1ab428441b388ba)))) (q (q (q (w 0x6fc0d9811d0bca 0x1b8449b81f10922 0x1b9409886d306da 0x4b436682390a1e) (w 0x20c1828626825b 0x1b9409886d306da 0x4b609686450a1e 0x1b8409689b70dbd)) (q (w 0xb404a82b0825b 0xc34522833714be 0x1ed43698365069a 0x1a7c17f85a91432) (w 0x1b5c2018a5d0db2 0x143c37284a10d0e 0x4b435886e10952 0x1ac43708a8708ba))) (q (q (w 0x270436f4131825a 0x1b8409686b10262 0x4c61ff877e825b 0x4c20d9c19908cd) (w 0x1b520dfc36d011a 0x17f45c4412d825a 0x106c59041f98346 0x2b7c1c742b182da)) (q (w 0xffe04e833c873f 0x106e028804d10b5 0x110658c80470529 0x2dd20fcc4fb03f1) (w 0x13bc24a448d89de 0xec61e983b0892b 0x273a254c99709b1 0xd4146450989da))))) (q (q (q (q (w 0x12ba01ac29f054a 0x1a4133428d89f6 0xa7e51f8a45100e 0x8ba257c30d137d) (w 0x13644e58183162e 0x13662a8857f0942 0x1032275c00f09d5 0x2c4036450f926a)) (q (w 0xa6014898480db 0x260a270c4b109c1 0x63c40e451389ea 0x7fe25584e503fe) (w 0xc34016829f0fd5 0x15be27681fe8a93 0xfc2148c09b0521 0x1e4c4c445738942))) (q (q (w 0x1e412645798b92 0x193403b866e849b 0x1f8a2c0c6d30aff 0x63c0f9458d841e) (w 0x166608d88010b2f 0x124c100807d12e1 0x8060db83970622 0x5c4188c07d03ad)) (q (w 0x46c0ad80eb075a 0x80400a81b7072e 0x6dc03481ee8b37 0x5c40eb45a38b36) (w 0xa520b8c0eb075a 0x5c40ad8599012e 0xf341e582ed0b46 0x3c00a82010b36)))) (q (q (q (w 0x4a100c1b7072e 0x124c187816d026a 0xa5402281f30406 0x10740ad81b7078e) (w 0x11243418397133e 0x4740778716826b 0xebc44b82648407 0x11a424b820284cb)) (q (w 0x4d41e6811d04ca 0xeac34183970402 0xf3408e8265131a 0x1a0c1008397026a) (w 0x99c0778264826b 0xe5c1e583c9023a 0x1682101c6830402 0x99407782958032))) (q (q (w 0x5c418c83ae861f 0x137c122849301d6 0x1142cc81f307f6 0xe5c187811d079a) (w 0x80c3418201036e 0x11a424b8716808b 0x80c09a804482e3 0xeac0b883c8808b)) (q (w 0xc3c077898d04ce 0x4d61cb820104ca 0xf2c23484970d4d 0x30c06086a312ea) (w 0x2c3a061c397026a 0xe5c02280c30526 0x30606086a2808b 0x2c1a061c1b714f9)))))) (q (q (q (q (q (w 0x16141398001004a 0x62a785210a76 0x30e02283c50185 0x56c20a811b0b2d) (w 0x1141e980c1036e 0x6dc091887f0186 0x46e049839700fa 0x218a091c0eb14ed)) (q (w 0x4d6121821b01d6 0xf441e980c1031e 0x1140618397023a 0x4a061c1b710c2) (w 0x4120b8c453040a 0xf4c061829500fe 0xeaa022c11b008a 0x294418140c382da))) (q (q (w 0xf541cb816d0186 0x46e03b80aa820b 0x63e3ff82dd10b5 0x78e0f18b3503c9) (w 0x7ce3bf81831395 0x2372100c4ef172d 0x59c02f420389ea 0x59e03f828a80bf)) (q (w 0x4d2102c4f31651 0x13ec4454135846e 0xa2e13f846e84cb 0x2cba149c24f0d1d) (w 0x2343fc431980e6 0x73e02d81ce878b 0x1362127c24f104d 0x4a410c43c78bbe)))) (q (q (q (w 0xf2600682948433 0x17a415383710951 0xcfc26043cd894e 0x90c0f5433f8946) (w 0xfee25088ac87a3 0xdd220ac2150f6d 0x28ac559832f05b6 0xdd6046878d0f12)) (q (w 0xaf615182bd0541 0x24da224c0570c71 0xedc0fe446f8106 0x13c42238540876f) (w 0x12c41bd84e48927 0x12a656e8758894f 0x2aa26cc05b0ef5 0xc1a26fc0a51302))) (q (q (w 0xdac1b382a705ee 0x90428942f792a2 0x150613f898a860f 0xe2a2a7c90b1419) (w 0x20aa14fc30d053e 0x206a2cbc5b908f6 0x1f522ccc2f304fe 0x16da2cdc3670612)) (q (w 0xbcc1c641cf839e 0xe1416084bc8b43 0x80c22042c186aa 0x49e01f81268883) (w 0x168e3f18a6b1671 0x1012159c2b309c1 0x58622f846502c2 0x88c0fc87051365))))) (q (q (q (q (w 0x128440644058352 0x138610d812c88cb 0x2642111c2230259 0xdb43d345a580fa) (w 0x28722dac73f036e 0x1aac3bb87cb016e 0x2d6c1a2874d0b6a 0x8dc477890d0eb2)) (q (w 0x1d322dac1b70296 0x4d43ac836d0b56 0x10c48f811d0eee 0x3dc2da827b0b4a) (w 0x1cfc0db846f0d56 0x16d637d81b714fa 0x16940ea802f116d 0x1cbc0db809f12f6))) (q (q (w 0x94451285a48b83 0x1cbc18685c103de 0x94637d81b70b6a 0x10761cb83d30839) (w 0x163c2f58a0b0549 0x1f2c3b78ad105fe 0x28441ea8a630862 0xa963b9873f141e)) (q (w 0x16d61b682ff0685 0x23427e87cb0ede 0x94436487730e7e 0xc1431c45c18cba) (w 0x172e32e808d06da 0x17c4231843111f1 0x14a41ce80f704fa 0xb444d784231016)))) (q (q (q (w 0x90431c891d0c4a 0x24943ac805b011a 0x172c3bb82ff0cba 0x1d342e088ed0ede) (w 0x16c4928759054a 0x1dcc39f865d0d92 0x20c1a142a584a2 0x9f451f833906ca)) (q (w 0xbfc21980ff077e 0x1ddc1ea876f0eb2 0xc344fa849b14c6 0x1cfc152872f00c6) (w 0x1b2432e82510ee6 0xa961be894484a3 0x8d21cec8e51191 0x8d631a875500ae))) (q (q (w 0x34444e82091011 0x69c5b7805b04b2 0x6f40ad84590d7e 0x3dc0c683c30356) (w 0x1df40f881ed025a 0xbbc11d895f016e 0x18820c6c4f3092e 0x2ac15180770602)) (q (w 0x292c291858f1106 0x6dc096828301ee 0x69e11d83b50a9e 0x8d41e1ca630c61) (w 0x22ec1c9852314aa 0x69c0f88083142a 0x8ec0c683b50506 0x13cc26e843106ca))))))) (q (q (q (q (q (q (w 0x1fc04c8294831b 0x69e1bb82b28133 0x8d620a86070235 0xd3425d83a50649) (w 0x27c04b82948567 0x61e1d98186812f 0xc9601f803d03e1 0x4b21d2c9790259)) (q (w 0x15f411743b391aa 0x13cc22d422f8292 0x2d4c181445989fa 0x116e07883d5072e) (w 0x10c417f8a0b0e19 0x118e1ea839713c2 0x20c413c82d51411 0x5a61ea839702d2))) (q (q (w 0xb562ca85f108c5 0x2d12199c84d0665 0x1644386446389e6 0x144138807901ae) (w 0x2a7403782b281af 0xace06885c90e12 0x227429e803b10d5 0x34402d85450b22)) (q (w 0xd9c3cc42b38566 0xd6433444bb8946 0xdb4250882309bb 0x1bec20189f50dfa) (w 0x153e17f86ef01a6 0xd9440a86e9147d 0xbfc1fd88230c12 0x13742bec4a10806)))) (q (q (q (w 0x1acc37789f50dfa 0x1bb4323854f0dd6 0x13762f98a5d0dee 0x126426e84f90df5) (w 0x83c0ca87e289bb 0x21cc137827f042e 0x1c3c43a88470976 0x100c02d82ff06b2)) (q (w 0xdb450f86fc8977 0x1f7405e454f86ca 0x8de11b88ee8b83 0x1fc14a80991205) (w 0x30411b827b00fa 0x3dc1554099836e 0xfc433d45cb91e2 0x1dc41b684a10b9f))) (q (q (w 0x4b439d846f0b96 0x1b143a484dd0132 0x17cc52e80d30ede 0x63455f45cb8cb2) (w 0x19ea0c6c239143e 0x3440c6877108ca 0x1dbc3a486590d8a 0x172c24581ab01a6)) (q (w 0x137404c812d0e76 0x173a0c6c5f314ba 0x128404e880706ca 0x27d44ec87710ede) (w 0x137404c812d0e76 0x50204cc18d0e56 0xa2c2cf418d8a82 0x119603980a10836))))) (q (q (q (q (w 0x172e147837f0679 0xbfc25bc05b096d 0x124445483388b9f 0x27449e823903e2) (w 0x7c40f484968ba3 0x7a6279823b03da 0x4b22e8c5d109b9 0x8dc10d45d580c6)) (q (w 0x299210dc1b710fa 0xaac16881750076 0x34417f805b1016 0x170c3af80008bcb) (w 0x14b41b385010b2a 0x108c1a1828b0a52 0x1c1c1da805b1132 0x1c8c04c82ff0e8a))) (q (q (w 0x19ca000c5f30ba2 0xdb42f3c4a107e2 0x404181e90e9e 0x1374391812f0e9a) (w 0x62f981c30ba2 0x21544bb80c70319 0x15142a585c90f26 0x22c285853f160e)) (q (w 0xaca0c6c05b010e 0x294c1da818d043e 0x35c17f85f30972 0x18ac10680d10806) (w 0x84c2f240d78132 0x25da0c6c62b041a 0x35c0c689f90f06 0x26417f80d1076a)))) (q (q (q (w 0x63603b867e81af 0x72c02581ab0ecd 0x149429487f50a02 0x1d9411c818d014e) (w 0x3440e1812f14a6 0x14f20c6c05b05fe 0x12c43581af0076 0x1fd428085950396)) (q (w 0x34405385250a52 0x87c37f858100b6 0x35c26e83b5031a 0x2640e185d10002) (w 0x4bc33f404b8be6 0x4be0e180770b02 0x3dc2b485011139 0x8e40d581f1155e))) (q (q (w 0x4bc041805b08de 0x406b84dd0096 0x85431e40018ba2 0x1934069865d0c56) (w 0x35e11c8b248097 0x29742e880010095 0x432880990be6 0x34c35c40018be6)) (q (w 0xe343ca89668097 0x27d417f88a30d96 0x4bc10a8664825f 0x2642e8804b0d92) (w 0x29742f980010d7a 0x12e08e80d68003 0x280c00cc07d0032 0x4b40db80c10436)))))) (q (q (q (q (q (w 0x137452e85f30002 0x86c00c40018132 0x3040db823704f6 0x18ac10a86708033) (w 0x137400c812d0d76 0x4399809914ba 0x65c000847d0be6 0x6627e8b448003)) (q (w 0x108a04cc1bb0621 0x197c17f805b011a 0x9b43b887410002 0x4be52e86ca823b) (w 0x197a08ec197023a 0x38419c827d149a 0x1d0417f8a5d0d96 0xb41b281970ee2))) (q (q (w 0x474398830d0a92 0xdfc51f40e18d5e 0x1e4c437411d851e 0x119a0c6c4030b92) (w 0x100c17f85ed0c76 0x1f2c3658741031a 0xd34136874f14ba 0x17cc0cb877101c2)) (q (w 0x145c20a40e18932 0xd841c487770b86 0x28e434081ad1276 0x16740048069025a) (w 0xd941a38741095e 0xc0c3578001053e 0x286c1a6830d0056 0x1a607088b70cbe)))) (q (q (q (w 0x1ddc1c482150ac9 0xd1c49d874106c2 0xc3451c880706ca 0x1f3c09741af869a) (w 0xac181874f035a 0x1a0400081af0106 0x197c034807f025a 0x38450d88b700de)) (q (w 0x1b2c25d868080d3 0x1f2c27e8a5d0ee2 0x1d3c3b481db0d6a 0x126401580e10606) (w 0x1a439887410002 0x6d40a040698cbe 0x9bc3c687890b2a 0x2a421185230a52))) (q (q (w 0x76c35a828b1452 0x1e3c0f140e1811a 0x1544232853f014a 0xa2c0d681db0d6a) (w 0x202a097c04d011a 0x118c0344141850a 0x6d61c08162835f 0x162a0f4c20715c9)) (q (w 0xd6431e421b8a06 0x5c41568104843f 0x1a448b87b2820b 0x100c17f821f13ea) (w 0x193c52e86430cb2 0x87e4ec865c82e3 0x87a14fc4f90e35 0x52c22d417182e2))))) (q (q (q (q (w 0x5c42f98650855b 0x5a40da4171832e 0xace5688474836b 0xc9c234897500c5) (w 0xf6447686830796 0x9ac14a82671152 0x29740b885c50b0e 0x1fc0998a7e84cf)) (q (w 0xc7c1338133928e 0xa541ec89b084cf 0x76c133813304d6 0x4ce18f8a5d0002) (w 0x1b1433282ff1161 0x1f044e3426790ce 0xd64514879b0516 0x16d43ae87490cf6))) (q (q (w 0x4c4116836d0942 0x234098c36d04ce 0x94403484a10f9a 0x1ad41da829f13ea) (w 0x29740b8800103b6 0x280a133c3d507b2 0x168a135c38b0922 0xd4c1ad820f042e)) (q (w 0x1e4c3d884bd1156 0x128405385250a46 0x100c4fa80691112 0x16c069808d0e7e) (w 0x1c84399873b0ce2 0x1ad413387370d76 0xf640b8800103b6 0x1c1ea826b00de)))) (q (q (q (w 0x12642578a5d0266 0x34e096849b0266 0x1c82099c0130791 0x95c0e942678f9a) (w 0x4c20e9c491062e 0x12840ed86b5076a 0x4c60008171011a 0x183c2968a550c5d)) (q (w 0x4c439d873307f6 0x9440b88001011a 0x12642f989d914ba 0x4c64fa8069032e) (w 0x171403f825704bd 0x74c0988267137e 0x5c424d84990012 0x262f9834d14ba))) (q (q (w 0x1af436289d707f5 0x1a4098800900c6 0x27644fa82510be6 0xd3452e8171032e) (w 0x18e1b28a3e8013 0x26096800901a5 0x1b9a069c0170265 0x4c649a859f0872)) (q (w 0x41e147824b020d 0x4ce229837d1039 0x3360cc80cd0a6d 0x6ca0e9c3010c69) (w 0x1502066c0cd0a8e 0x6ce1b5827f0f16 0x1f12084c0890211 0x1a2125c36706a2)))))))) (q (q (q (q (q (q (q (w 0x7d4062815b08aa 0x28da128c4310002 0x1e4028889b0c0e 0x97e5bd8aae84af) (w 0x99e1af836101a5 0x12dc35e406180c2 0x97a135c74905fe 0x184212fc079009e)) (q (w 0x6c002852f015e 0x2d405980850112 0x14ac28a80ab014a 0x105410a83590ad6) (w 0x40d681db0d6a 0x160b8800900ee 0x2624136834d1435 0x173410a8403098a))) (q (q (w 0x105428b860f0ad2 0x240d689d90e7e 0x1cca00dc1710002 0x64c39d801b036a) (w 0x30a057c69313b2 0x5a4200816306f2 0x1ccc25f839707aa 0x183c10a845d0036)) (q (w 0x47425086930a2e 0x1cfc20a80af00d2 0x2400081ad13b2 0x65c39d401b82e2) (w 0x6e390801b015f 0x6c4ec80050e5d 0x297425b86c88167 0x14186817105fe)))) (q (q (q (w 0x65c3b740c393b2 0x2cc00280c3023b 0x19fa00dc9d90036 0x65c33d40b393b2) (w 0x2a742c8886a8187 0xa54467866504fa 0x5c41c5806f137e 0x2cc201830d0012)) (q (w 0x117c16d844282c7 0x17b43d1886b070a 0x8342a285910b72 0x34431580cd0e12) (w 0x19dc332857d05fe 0x100c0b1802d069a 0xc340b88009076a 0x5c4061826b0166))) (q (q (w 0x2ce52e8197061a 0x5a408382ad08b1 0xe5c1ea8a0f1422 0x240e1800103b6) (w 0x2cc52e819713b2 0x2ce00d86710036 0x6e059801b0cdd 0x295a059c2410925)) (q (w 0x1462061c4bf0ace 0x2a440585230076 0x155201dc089009a 0x2b8c22f846702f2) (w 0x1fd43c985f10782 0x41e20185710aea 0x6b412b812f01c1 0x6ba070c08d1452))))) (q (q (q (q (w 0x6c1f986c10b82 0x21240c685b8825f 0x3820b1c35504de 0x2400083b5025e) (w 0x58c17f84030036 0xca458840e182e2 0x202c106852307ee 0xaac44c83430532)) (q (w 0x38402d862b019a 0x2340ed86b505fe 0x6b400d82570806 0x3360b880090002) (w 0x8341fb84b30a49 0xaac14c80a90426 0x1ad402d80d10c56 0x6b412b808d03b6))) (q (q (w 0x41c14e857881c3 0x142c29d81e30ae2 0x2a4052804d049a 0x95c20181db0d6a) (w 0x128c1ba412f835a 0xf04455826f08f6 0x148c3fa87930af2 0x100c0ed86b50a4a)) (q (w 0x294039812e82c7 0x4be070808d02c6 0x1e340f2817b15e5 0x1cc3c880a50a46) (w 0x7a2001c1ad0006 0xec0248a9305ea 0x215c06d8285165a 0x2acc0f2824f02f6)))) (q (q (q (w 0x17243c9878d0f12 0x76c35a85250a46 0x6b412b8403011a 0x1724475403b81c2) (w 0x14ec0f18571020e 0x1340e2824d0a16 0xc01d80a9014a 0x1cdc0978213041a)) (q (w 0xed412b80cd01c2 0x2340d681db0d6a 0x2400081710036 0xbb408240038806) (w 0x7040a588cd1682 0x2764003845b029e 0x198400780090386 0xe5c00d832707aa))) (q (q (w 0x14ca007c00103b6 0xf740d78ad106da 0xee00d81710002 0x294424835508c9) (w 0x15dc29585bf0152 0x283c00780f703ca 0x28a401d86bd0d82 0x6b40ed86b505fe)) (q (w 0x1174000808d0012 0x1260b8801b0006 0x295c12882130291 0x149429187f50f62) (w 0x38c29d824d014a 0xf2c01887f303c6 0x79407b817b167e 0x76c35a83b51566)))))) (q (q (q (q (q (w 0x2341938009035a 0xf7400081710036 0x105433840cd872e 0x3342b887f501b7) (w 0x11740608001035a 0x2402486bb02e2 0xc02487370e66 0xc2c05680668093)) (q (w 0xe9c06780bb0526 0x154c2aa85af0a62 0x3e43c481db0d6a 0x6b4046878d03ca) (w 0x2b60be873680cf 0x98c17b824706b9 0x216c285850d0b62 0x33c260840900e6))) (q (q (w 0x1ca42528ae309b6 0x1940568067041a 0x17c42e18415038e 0x14b43fa87930f1a) (w 0x2a429285230a52 0xed4001804900b6 0x2340d681db0d6a 0x117400081710036)) (q (w 0x2dec20a40038012 0x854061404980ee 0xb542ba406580ee 0x16c00780f703ca) (w 0x23400481ad0252 0x6c0b8845d0002 0x2764001873f141e 0x3c01d86c8801f)))) (q (q (q (w 0x2764001873f05fe 0x1b243e7867e801f 0xc007874d14ba 0x2344ec8009035a) (w 0xe00081710036 0x3e00189d90239 0x154c2d788410525 0x1e404681db0d6a)) (q (w 0xec0cb875c8077 0x6c00480031516 0x158c0e381710002 0x400481ad0a46) (w 0x97c196403b801e 0x2b441ec83d50e92 0x76c35a83b50076 0xdb4001808d035a))) (q (q (w 0x6c0df822d0456 0x40b8800f0012 0xf641ee86c48077 0xc33d40678006) (w 0x78a002c00f000a 0x14402682931082 0xb5c1e740ad811a 0x2f41e680f70862)) (q (w 0xc4142861b10a6 0x154c149885b0b5a 0x76c35a83b50aae 0x8b4115808d064e) (w 0x128430182c1037e 0x1cc56885b706da 0x59425f40bb80f2 0x2b405340bd8426))))) (q (q (q (q (w 0xdb404683b50176 0x52429d85530a46 0x2b443018563017a 0x8ac11681ad0942) (w 0x1400c86c1037e 0x4004803b00ce 0x3c001801b02e2 0x6400180ae8033)) (q (w 0x12433d401980d2 0x6b41ec806700b6 0xc000808d0012 0x60b8801b001e) (w 0x400c80b30009 0x29aa000c003015e 0x276436440038812 0x260b6831c800b))) (q (q (w 0x742007c83d15d1 0x297a00cc0eb0442 0xd94451854906c6 0x1a143328359138e) (w 0x1afc21986bb0972 0x27d436584a10002 0x1600289b70d8a 0x1b1a00dc7010259)) (q (w 0x29ac1e34005800a 0x11841d0403b8efe 0xe044944049880e 0x1a61a7859a80cf) (w 0x892056c1bb0259 0x37c09640af89f6 0x2ee0e8812c8167 0x4b205ec1d50259)))) (q (q (q (w 0x75c09640c38442 0x37e0ec812c819b 0x4b2040c1c30101 0x1fc096407d80fa) (w 0x386072812c80ff 0x4b2071c1b70259 0x39c09640e58372 0x3ae075812c81cf)) (q (w 0x3c2077c0ef0259 0x89c09640f18386 0x416431812c81f3 0x4b2083c8350259) (w 0x21fc096411d9232 0x52647d812c825f 0x4b20b1c93f0259 0x25f409641658efa))) (q (q (w 0x5c64d0812c82d3 0x4b20bdc7c30259 0x2674096417d923e 0x6260c4812c8327) (w 0x4b20cbc7e90259 0x70c03541af9666 0x6d618d812c80d7 0x4b20dbca330259)) (q (w 0x70c019416782ce 0x6e60e1892e8067 0x4b20ddc27b0259 0x10c09641bf8fce) (w 0x116022812c8087 0x4b209ac1350259 0x48c09641c1861e 0x70e0e184ea8247))))))) (q (q (q (q (q (q (w 0x4b20e2c3450259 0x169409640998132 0x746202812c838f 0x4b20eac41d0259) (w 0x23a415140198032 0x32c0e6412d826e 0x104c3d187e283af 0x78e02b811a83b3)) (q (w 0x6b40f280370db9 0x7a603c888683cb 0x32c41c822b03c9 0x140409d81e5819e) (w 0x8862b185690f1a 0x642112c4a10c21 0x188a0c8c23f04aa 0x1e92113c347059a))) (q (q (w 0x9406c424780e2 0x1e4c384818d0af6 0x439640d98806 0x175c3b1418d8e4a) (w 0x3fc55d85750a0e 0x61e2f1818684a3 0x95633482150df5 0x1442124c1950491)) (q (w 0x112a12bc21506b2 0x23456286f5076e 0x97e3d8878906da 0x7f2131c4f51399) (w 0x8420fec7890f62 0xb744ee426b832a 0x5d43b1427b89be 0x2bec0ac427f8bde)))) (q (q (q (w 0x17e28d805e82b3 0x1e12069c42501a5 0x1aa44ab4285811a 0x115c2298b8e851f) (w 0x12122ca71048a 0x22427f41af835e 0x13c3f64089810a 0x22f409d404f80f2)) (q (w 0x1c7c287429380b6 0x2ac052895b00a2 0x1214cc52b0b7e 0x39c0024147828e) (w 0x74e17f81d281cf 0x2c7a14eca870009 0xa7e2198ae91196 0x131a156cadd0edd))) (q (q (w 0x9f446842cd8d6e 0xb7612b85b885ab 0x12176c4fb0bfd 0xd6441741438286) (w 0x81c0ac87a085ef 0x1e4c3fd87b115c6 0xd541a785ed0bd6 0x100c1c989ef08be)) (q (w 0x56621982ff0942 0x81e204835513dd 0x1dc43a789630eb5 0x12ac3eb43038eee) (w 0xa564db8294861f 0x290a188c00116a9 0xb9c113431786fe 0xc560008314844f))))) (q (q (q (q (w 0x74218dc00114bd 0xaa415841d1946a 0x8fe11f82628553 0xf42131c4ab0919) (w 0x5dc07a42b181c6 0x5de21f86a081eb 0x1f020e0c0c10381 0xdac2cc431d87e6)) (q (w 0x5e60bc827e863f 0x1213fc3e50009 0x2cc00241a5834a 0x6860d080048167) (w 0x120d4c1a90009 0xf84002434587c6 0xd761eb8004869f 0x121bac3db0009))) (q (q (w 0x43400240e181c2 0x43e0878004821b 0x12088c1110009 0x4540024117822e) (w 0x3a60748004822b 0x12089c1130009 0x4f4002413f827e 0x160a28004827b)) (q (w 0x47a092c1290249 0x4a4079411f8252 0x3c609480f081e7 0xfa20a2c12907d9) (w 0x177c01d41298252 0x86622e82188077 0x26aa0b2c13502c9 0x39c1d7437d8702)))) (q (q (q (w 0xebc0b780f08713 0x8ec0c343a18756 0x47e0c5811e830f 0x279a0c5c34f0711) (w 0x4540f843a784fe 0xa5614a8716875f 0x1f7a1dac0010ca5 0x17641ce43b789f6)) (q (w 0x3414a439d8c36 0x231a006c0170026 0x7a009c6370f3e 0x14342cf858905ea) (w 0x5e028804d0836 0x27e089809f03e1 0xc344688a3907dd 0x25604a829485eb))) (q (q (w 0x225a1e0c9f50e79 0x3a61ae839701d2 0xd9419c827d053d 0xa7e1868a450136) (w 0x126a1e3c279116d 0x44db83c98252 0x18e13e80628797 0xf601e804111a1)) (q (w 0x25721e6c20d10b1 0x2dec0e643cf84fe 0x272c57d89a8839b 0xe4c46284d7047a) (w 0xb943fe423d8942 0x138408682b085cb 0x2cc0a343d18186 0xf56087803f02b6)))))) (q (q (q (q (q (w 0xecc087803d0279 0x1fc24580e5052a 0x88c04c80df0176 0xb9c19e403d8352) (w 0xece041860485cf 0x4461ba8111168d 0x1eba1ebc2230991 0x98c133837701a6)) (q (w 0x99c16640d3892a 0x34c18684ab0402 0xb4c10e806a8403 0x5ec21587af0996) (w 0x4cc030406b8956 0xbe01780f080c3 0x10a407682771255 0x1d6449286fa81db))) (q (q (w 0x4ce1ea813e81e3 0x5400580110529 0xc240f48a128017 0x51a008c7790906) (w 0x41200ac16b02de 0xf9a07cc0f90166 0x1609e800501ce 0x122452089e30669)) (q (w 0x24120b5c4e509ce 0xe040b541e981ee 0x1024262416b8482 0xc3c006421d8b3e) (w 0x3042778495034e 0x69e07284b48183 0x224050853501b9 0x11c08f40218042)))) (q (q (q (w 0x15040084047956e 0xd7c006401180b6 0x2b6402080048113 0x13bc0304005852e) (w 0x106c15040418016 0x1974541865080c3 0x2bfa050c64f0cb2 0xe64035411f8136)) (q (w 0xd84277804101a6 0x106005830d0a12 0x1ae00584ef0401 0xa52100c16d1309) (w 0x10204bc0970fde 0x8e404f404180d6 0x27e08685fc80d7 0x2aa2131c183045d))) (q (q (w 0x3213bc43b032a 0x11c424384510596 0x1424152429788ee 0x25aa150c00b0ade) (w 0xa9631b879f0602 0x6e60dc81c313a5 0x125a0e1c35d0759 0xaa431142cb868a)) (q (w 0xdfc22242a98762 0x292401783aa859b 0x286a017c9f1090e 0x6e219ac549059a) (w 0x418687eb005a 0xf7c20c802e805b 0x106414b402f89ee 0x3fc11041b993e2))))) (q (q (q (q (w 0xb61a6802c8443 0x194214bc3490751 0x84c0eb415982b2 0x20ec02d884a83af) (w 0xcd60058334868b 0x7c4245869509c5 0xf043a041ed83da 0xb9417382648693)) (q (w 0x12b413c816d106e 0x10640fc89f1125a 0x2c186834d076e 0x9f41b283fe84cb) (w 0x9943b6886b0216 0x149429487f50b2a 0x996186805b0156 0x994173c6010e95))) (q (q (w 0x1cf41a6867d00ee 0xcf2132c02d0cb6 0x5b4166896905ca 0x27c449684ad04f2) (w 0x2c186841903f2 0x78409587ec86bf 0x105c535821108ce 0x21ac08582db1262)) (q (w 0xdc1af876d05fe 0x1e342ca85f115c2 0x149429185290fea 0x1d841cd805b0156) (w 0x1dc0d684b90e2a 0xd5c1a8807705ce 0xd3413286f90cfa 0x4ae016865b0e7a)))) (q (q (q (w 0x15642ca827d003d 0xd9449a852907fe 0x16c17f810b0156 0xc3438a87610736) (w 0x1fb4498826a83c3 0x1dc02d810b132a 0x7843a580d10423 0x19f403b87150ec2)) (q (w 0x9cc01a41e18cb6 0x15642c180ff0b2a 0x24d406781e50a52 0x844055857706de) (w 0x16c17f82990216 0x1dc38a87610736 0x1c543b08210806b 0x1be401a874b01a2))) (q (q (w 0x1db433e835703c2 0x1cf4193812b09f6 0x269201ac02d0cb6 0x12b40dc412b8342) (w 0xa340d489f1069e 0x9ca0dcc00b09f6 0x4243d641e1804a 0x14fc21984d31072)) (q (w 0x4261b78931153e 0xdbc084843b153d 0x8b421c81608213 0x29438f81310b3e) (w 0x170c02880570a5a 0x4241c689bd01fa 0x15dc2fa861b05fe 0x12e438a87610532))))))))) (q (q (q (q (q (q (q (q (w 0x1cf43b6839b00ee 0x56c2fe8a048213 0x7c424581bd021a 0x2c11c809d127a) (w 0x4c408486f88263 0x1cf433e835106ae 0x612084c34d0372 0x10ec4ac81811536)) (q (w 0x17d42bb87e314d6 0xdbc48a41318c36 0x354104820b0262 0x186c2b581cb0392) (w 0x1d8417f82990bea 0x1db43a580770e2a 0x9c01440d5835a 0x17f407a82fd002a))) (q (q (w 0x25c08a810d07ce 0x27449e806b03e2 0x2c06a86f90472 0x19f41a88357069a) (w 0x1cf432d80350212 0x1fd44804015805a 0x46c16b85250aa2 0x12b420f879f0c46)) (q (w 0x1c543b084cb099e 0x2c146817300ee 0xa60f18636804f 0x8240e4856b0a56) (w 0xd340d68077004e 0x9e27d835106ae 0x7ac0f881ab0765 0x90c095810d0412)))) (q (q (q (w 0x1dc39e80270df2 0x13ec32d80350cfa 0xd3400a828d015e 0x10aa00ac00b005a) (w 0x12ac15080d30082 0xd3400a87750f96 0x5600584b9005a 0x9e17987c90e71)) (q (w 0xd620d871f0151 0x54020c1fb0ee5 0x4b200ac02d0e7a 0x1522016c5010b2a) (w 0x9f443b40978016 0x14442dc884881ab 0x21c207ac21500ee 0x14b401440c7818e))) (q (q (w 0x15841c740298b86 0xa600a867d0052 0xd3c20c89df03cd 0x42627d81a90372) (w 0x2c0f8809f04b1 0x196c014873c813f 0x4564018a568053 0xf3425e833103b1)) (q (w 0x1e4c28085c303ae 0x1494294852d0fea 0x1364055836906de 0x56a08dc4a100b6) (w 0x2c119412b8016 0x4c6005884e825b 0x17f20adc00b09c1 0x2c1d241618016))))) (q (q (q (q (w 0x606005819282e7 0x90a0c2c00b032d 0x2c09041938016 0x54600581508243) (w 0x11b20cbc00b0375 0x2c09a41b98016 0x6ee005856e826b 0x7fa0dec00b03f1)) (q (w 0x2c15841cb8016 0x19e005806683af 0x9120b2c00b02c9 0x2c44f41d98016) (w 0x61e005818683cb 0x4ca069c00b01a5 0x2c01e41338016 0x7e600583d0807b))) (q (q (w 0x2aa2005c00b07a9 0x7fe21980ff116a 0x28e415b82670011 0x2b5c13b4009861a) (w 0x66c0ff4037806e 0x10c4016420b80b2 0x1552016c9ff0b7a 0x85417b40c5818a)) (q (w 0x65407d88b48423 0x5e409b41958492 0x13cc165423381f6 0x128410886748487) (w 0x1d543ad875905fe 0x2041c542458002 0x20c18a89d3000e 0xc3414e8001073e)))) (q (q (q (w 0x27417a408185fe 0x89433d42498472 0x2744e94225835a 0x411286f700d6) (w 0x2764040876f0ee2 0x2bac0bc819c8103 0x140c219855d13fe 0x1ec42f889650606)) (q (w 0x13402b85c90ff6 0x1c3c2dc85b70b7a 0x1e403982ff071e 0x204037832104da) (w 0x2764186829d048a 0x20403b867b0002 0x1972026c029002a 0x194c32c865f02b2))) (q (q (w 0xa7402686490caa 0x136014800113b2 0x13602689f50051 0x1e4c2f888a7018d) (w 0x16f410682130b92 0xbfc4248a830b72 0xe12040c4030726 0x16542e1886b00c6)) (q (w 0x18e17f85290a5a 0xe12063c129101d 0x9f41b2886b102e 0x1c9c17f88d1100e) (w 0x12da031c05b00c6 0x46a094c2ff061a 0x19ea08dc75d0e22 0x5aa08dc11b00ee)))))) (q (q (q (q (q (w 0x1dc40acc00109e6 0x2764094876f0236 0x2604e80088237 0x274c4988083052d) (w 0x944115829f0aaa 0x195432480ff006e 0x432982070866 0x4124403785fe)) (q (w 0x102c01b8647013b 0x4329865f13de 0x276432e865905fe 0x5402681590236) (w 0x276401440378052 0xfec0a689ee809b 0x1ccc08dc4330806 0xa7400087350e82))) (q (q (w 0x1344fa873b0e7e 0x560148015006e 0x1c0c0d6822101b5 0x13600087350e6e) (w 0x1d04026809d0dd9 0xa401b89d90e7e 0xf0401b864f002a 0x27643bb4015806e)) (q (w 0x1360008734806f 0x9f41b2894d15d1 0x2762198339066e 0x36e09f8127028d) (w 0x49e33a8077111d 0x5600a89b70051 0x14a456a85011141 0x2ac447827102be)))) (q (q (q (w 0x3441a287ed132a 0xcc020402980b6 0x1dd43b68add0eae 0x29aa020c0150e5a) (w 0xd042b1840b05c2 0xd4c1ad841500ca 0x8540d684a100ee 0x1fec0f489ea80cb)) (q (w 0x182094c2830866 0x105419d81b103c2 0x1861ad859f0ab2 0x1cf20a6c79f0145) (w 0x2b7439e40418082 0x5439680330eae 0xb0c15f8a4e82b3 0xa241b9828e82d7))) (q (q (w 0xb1c0b541798942 0x1db40ac877282d7 0xb1456141598eea 0x17643fd88550bd6) (w 0x55c39e419d85f6 0x1284260860d0b7e 0x1db4020877502b2 0x19f2020c0150e5a)) (q (w 0x1060208159042a 0x1ec43bf81f3045d 0x1e04352415786e2 0x82430986f90072) (w 0xd343d787bd0802 0xbfc00a867d0e5a 0x1e7c40c40398e7a 0x1cf414182ff0072))))) (q (q (q (q (w 0x1dcc3e580330eae 0x104268876d0e5a 0x50201cc65b002a 0xa9c03989dd0836) (w 0xbfc1458ab111fa 0x7ec39e4041811a 0x3d433e41418072 0x50401c873d0eda)) (q (w 0xb6402040398cb6 0x1061b5836706aa 0x3b609880ed0741 0x16ca07ac3970385) (w 0x4c6184833f107e 0x50600a87850e59 0x1dd410185090c45 0xbb403b814106da))) (q (q (w 0x54396873d0cfa 0x19f20a0c0390cb6 0x566250836d07e2 0x1d5c14181410ee6) (w 0x1dd439e80150e5a 0x130446186028363 0x139c2728431093e 0x85427a833306ca)) (q (w 0x54396828306b2 0x1cf433e80390482 0xa0c0a087730362 0x50600a872d0eae) (w 0x6c652a852713d1 0x196c37c88130cf9 0x5439680330ee6 0x1dcc0ac87748387)))) (q (q (q (w 0x50400a872d0066 0x1ee43d480a682b3 0x122402d890700de 0x138c3a5837506ca) (w 0x111c0a88513094e 0x56427a84410406 0xe439681c30472 0x1cf40a0865b002a)) (q (w 0x6a427d809e8283 0x6ac3cf8234813f 0xd6424287751662 0x27c3b9867d042a) (w 0x1be411c80830072 0x1cb432d8141011a 0x1584336409f802a 0x1cb4141867d00ee))) (q (q (w 0x27c32d805b002a 0xc04336409f8eae 0x170c160801082a3 0x1fd43c987890b2a) (w 0x149429185290a5a 0x1dd4220874a82b3 0xd643f6848501a2 0x1dcc01c8077042a)) (q (w 0x16c00a872d0066 0x27c1d7867d0cb6 0x23437c82390106 0x54396865b0282) (w 0x32c3fd87528067 0x1fb42918481019e 0x1dc02d81e3046a 0xcc39e4039842a))))))) (q (q (q (q (q (q (w 0x63c02f80b48067 0x14ac28a8055144e 0x15ac3f6804f0b9a 0x1dc19d82150ad2) (w 0xba202ac0d10632 0x17fc238847714b2 0x1e2449c81c880bf 0x29c29285230fea)) (q (w 0x1e243d58678813f 0x29e29285230fea 0x2bf205acb771265 0x32e1ac88050f2a) (w 0x2d720a0c1a50255 0xbfc02c819b005a 0xdb41838774805b 0x165c457418f86ca))) (q (q (w 0x28820cdc2ff070a 0xc0402c828315ee 0x33c13485908387 0x2ac42ac808f003e) (w 0xc044fb401f8656 0xfe202cc0590393 0x6960a383ad034a 0x41da808d0de1)) (q (w 0x19d456e868083c3 0x32c33741e38cf6 0x1dc2065c72b0e62 0xd642b9875b0336) (w 0x5406581e3042a 0x8420f4c0330002 0x1284395866f05fe 0x276401941f386da)))) (q (q (q (w 0x1cbc0f980ca83f7 0x12a43b740cb8e62 0xcc000836d03d2 0xa720f4c0150196) (w 0x20443a874f00b6 0x1dc43bb828306b2 0x7a432f875b0e3a 0x400a80cb03c6)) (q (w 0x2341fe40cb8066 0x11e40e741e993a2 0x7ec06541f390ea 0x1dc03281148197) (w 0x182032c4a1042a 0x158c2c784c112ce 0x19437681290c06 0x854250837106e6))) (q (q (w 0x19c439f82e30506 0x1cd438187370e42 0x32c327873b0e82 0xcc000801503f6) (w 0xbfc16e80be80c3 0x1cac2bf872f00cb 0x204c3ac40cb802a 0x25243c841158ca6)) (q (w 0x1dc04681e9050a 0x66c204801e8253 0x2841218313108e 0x197410a83591506) (w 0x6b427981290caa 0x408a828305fe 0x32c35a80610066 0x204c32c401f83f6))))) (q (q (q (q (w 0x7ec065801f0ede 0x2fc0f98210803f 0x2861ac828305fe 0x1bdc37886fb0c8e) (w 0x435a80cb003e 0x19200fc1fb0066 0x4329875900ee 0x20c22488d880cb)) (q (w 0xe4c51d8365040a 0xa0c0ed87190e9a 0x294c05041298486 0xbfc0ed82430252) (w 0x16c33640a180ee 0x285404181ec8253 0x2c7455f843105de 0x2820f4c7a70916))) (q (q (w 0xbfc14180770252 0x17c454d83ba8143 0xdac21a84270ff6 0x102c20485b70b7a) (w 0xe3c0cd8479094a 0xd641088069108e 0x284324865d042a 0x19617f80650506)) (q (w 0xd6440c81cf017d 0x90c3a4839303a6 0x28600087550e22 0x1dc02d825710b9) (w 0x23d40ed80a08253 0x4a432c80010eaa 0x1dbc32c8033002a 0x7c019806100ca)))) (q (q (q (w 0x19ca00fc1fb0196 0x25b402080810486 0x249404686770cd6 0x19d414188810206) (w 0x1bc46c40418002 0x1884041869900ae 0x9b41b28205163a 0xe4c1a682af1476)) (q (w 0x90c33980810806 0x19d414182ff0cd6 0x10433484f30002 0xd94041820480af) (w 0x15c02d881b1016 0x433a828305fe 0x5433780410cd2 0x18f433f867b0066))) (q (q (w 0x7e0fd8061003e 0x28c185819d002d 0x163c46b87d9120a 0x23c446180f70a46) (w 0x122c24f84310262 0x81458e84e70106 0xa0c03b84f30476 0x1cdc3818365042a)) (q (w 0x1bb439d80010e6a 0x19c40fd873f1026 0x18400a864f0e42 0x7a200bc01f0066) (w 0x13cc14180010726 0xe431740418476 0x1c0c02087330486 0x439a82830e6e)))))) (q (q (q (q (q (w 0x1cfc00b88130dda 0x193c390867103f6 0x7c0198061002a 0x7e067804e802f) (w 0x10cc3d88a2d0f41 0x1064fa87408073 0x13e1aa82f91031 0x27dc034827b1369)) (q (w 0x163c4c3405780b6 0x1964fa865e80c3 0x20601983a7002d 0x19ba013c36f004d) (w 0xcc00a89db0252 0x28604080150e42 0x2a640e5844d0111 0xcb429140cb8a12))) (q (q (w 0x7843ed889900f2 0xcc00087510de2 0x1ad4040801708ba 0xba067c0a106da) (w 0xa41a686ef015e 0xcc35a801709b2 0x28404089250de6 0x3c406789250a3e)) (q (w 0xdb404080330002 0x56402b402f8142 0x249414180270de6 0x20401784a1019e) (w 0xbe050836d0d6a 0x1bb202bc04d0065 0x15e02b80af924a 0xcc000802f0e69)))) (q (q (q (w 0xbc0508081015e 0x14241c180ca805f 0x45433a40af8002 0x1d6c3788311015e) (w 0xbc00b80330002 0x142407840af8142 0x121c07640cb8002 0xd942a7816d1462)) (q (w 0x5fc3c38b710dde 0xa0c02d86b508ba 0x13f4253800d0196 0x249437e82031286) (w 0x5c0508081005e 0x95400f40cf8066 0x1bcc35a8ab110b6 0x1bbc02a866881db))) (q (q (w 0x129c00680cb0d6a 0x1bf4101894309fa 0x284040802f124a 0x4202ac033002e) (w 0x176428b88550b5a 0xee455f40118bb6 0x4e2081c4870722 0x15408ac00d02da)) (q (w 0x22c07680110206 0x1bcc35a80cf010e 0x3406584b90576 0x80c4a184fd094e) (w 0x20401789250dfa 0x2bc01980170142 0x4604080a100ae 0x57c3d88b1714c9))))) (q (q (q (q (w 0xb440ba8523014e 0x34402d82ab1132 0x49a017c36d04c2 0x20404189370356) (w 0x5c0088a630e86 0x28202ac0330002 0x1d440ed8081005e 0x5c0088a630e86)) (q (w 0x1cd402a80330002 0x21ea017c0330002 0x7c4245819304a6 0x18c42e980f703de) (w 0x298c3c380590106 0x204141805b0022 0x5c01984f70142 0x15e01780a106da))) (q (q (w 0x1e1a02cc5e70e99 0x3dc141836d14ce 0x298c02c805b0ba6 0xdb400880170066) (w 0xbc02b80a10102 0x1ccc13a802880af 0x20453187370e06 0xbc02cc0170066)) (q (w 0x298c3a2402f80ae 0x73403b867480af 0x61c3a1820901a2 0x1d6c1888a6300aa) (w 0xcc00880170002 0x156040805b005e 0x162429083091609 0x165453d82bd0b0a)))) (q (q (q (w 0x14a417c82f30f12 0x7c055866d0a46 0xa0c02d80770052 0x174c4f6809e803f) (w 0x16c00b81510786 0x2044a180330506 0xbc00881db0142 0x1d3c090874c80ef)) (q (w 0x10b446185628117 0x6ac2f081b30cf2 0x7c40f5824d0106 0x174c07b80fb0202) (w 0x298c4a180770116 0xbc00881db08ba 0x20402a828300b6 0x1de01980170142))) (q (q (w 0xcc0148a630115 0xa6040802f002e 0x82401481870571 0xbc00084fd00ee) (w 0x15401980170022 0x1de53186728053 0x250c0f8808302fd 0x174c07b81db08ba)) (q (w 0x16c017801f00ee 0x15401980170022 0x7e01480a10102 0x22e00b80770065) (w 0x1fd42e487f10ad9 0x2ae44b08545010e 0x3442e980fb12de 0x5c22e81510116)))))))) (q (q (q (q (q (q (w 0x20402a828300b6 0x15b42e940878142 0x21c03c807300ee 0x7c10a820d0426) (w 0xcc00b805b0052 0x7e050808100aa 0xa0c00f83f500ad 0x28400b803300aa)) (q (w 0x1ec383401f8102 0x13f45318591030e 0x974385871d059e 0x20405080170002) (w 0x4601780330022 0x4400f80590099 0x72430f40118066 0x19341b683b50b26))) (q (q (w 0x197c0198011002a 0x5a00fc0810022 0xa600f8033079e 0x14c08a85d30ca1) (w 0x2ac450f808f090e 0x54326864906ca 0x441da80ff0caa 0x904253800d0576)) (q (w 0x5c101803309e2 0xbc0e1861e805f 0xcc1da81ad0626 0xbe00880150c9a) (w 0x16f45448a85070d 0xa8c2c785950ff6 0x164c30f83590602 0x194432e82830c7a)))) (q (q (q (w 0x191c11c8a630242 0x13c400a864d005e 0x4401983b5002e 0x443278029003e) (w 0x76c35a82988023 0x10e41b784d4802b 0x144012870c802f 0x961b28a46803f)) (q (w 0x502014c37f0521 0x291c14a402f8342 0x13620d840c8067 0x250449885a10aa1) (w 0xd84044405192b6 0x15623f8aa280a7 0x5b40958011034d 0x7541d881110316))) (q (q (w 0x2d6a02bc011072e 0x4407187d3038a 0x6fc3f9829480b3 0xe241698a5b034a) (w 0xe5c1ae80f501d2 0xf2039c01101ce 0x1fcc0a1403d89f6 0xca03bc35d022e)) (q (w 0xce1868279059a 0xa5403cc31700a5 0x1ee008807d00fe 0x47a01ec0110079) (w 0x43c5b5813d06ca 0xbf409584010342 0x2ec072848b140a 0x20600880e70446))))) (q (q (q (q (w 0xc3453185cf0edd 0x1dcc14e873f0cba 0x22603f83c6810f 0x1dd4219807b0101) (w 0xbfc18687570182 0x1fc38b803d0eda 0x88c04c829d01be 0x1c5c03b801101ce)) (q (w 0x2640a480df00fe 0xa7407380870446 0xf614e873d0022 0x11cc11389690679) (w 0x6d4075812b08a2 0x14c24382e5036e 0xedc28283d70fc2 0xc3420c84fb037a))) (q (q (w 0x31203bc0110446 0xa4c2a189550f62 0x254c19e407b8276 0x123c0e0851d0136) (w 0x2a7a040c011061a 0x541b483570bea 0x334037810b0d86 0x1ec06480990102)) (q (w 0xefc13e8281050e 0xe6c0ff80ff0332 0x51438a87610446 0x16c17f81950866) (w 0x1dc3b687570cfa 0x21c01e865b0e7a 0x1dc00486f90022 0xb431b4009810e)))) (q (q (q (w 0x2640198323069a 0xe5c39e8223061a 0x79c100402d8022 0xd2c058803280f7) (w 0x79c03d898506f2 0xb407789690b96 0x1c5a016c011061a 0x1f403f810b004a)) (q (w 0x1db4186802d00de 0x24008873d00ee 0x26043803d0cb6 0x243e580d30ee9) (w 0x21c4ec808700ee 0xe341b687748013 0x14b41a685c302f6 0xbfc0468b49073e))) (q (q (w 0x37c3b686f900de 0x88c0738109035e 0x96a012c0110e7a 0xdb40da84d900de) (w 0xd343ba84870912 0x23cc1eb87e100be 0x106427d81bd076e 0xb6008873d0446)) (q (w 0x1d5c04680450df1 0xbfc1b68add0686 0x24943ab40338022 0x2a5c0ec8b650df2) (w 0x1dd41878933072a 0xb43b680330f96 0x1cb4111873d004a 0x44004865b0ee6)))))) (q (q (q (q (q (w 0x3c2016c29d004b 0x197400489db00b2 0xb601680250002 0xb43bb8a630559) (w 0x276c000873f0eb2 0x92004c009004a 0x132004c00913b2 0x2343c487870b6e)) (q (w 0xa0c3ae86f70dea 0xdb412386b505c6 0x14b400e825e804b 0xbfc1c685c30b6e) (w 0x943788755011a 0x76268836d03c6 0x225a012c0ad00d9 0x1432016c01101de))) (q (q (w 0x2f2019c2a700ea 0x22201ec0ad00fa 0x2c02e404d8022 0x4fc0b3814702aa) (w 0xd3c0ed81a901b6 0x1db4008805701ce 0x117c1b480028017 0x10cc55087390f42)) (q (w 0xe0ed86b50942 0x20c1be827d0025 0x4c3cf80a88027 0x17c41f580030eea) (w 0x14b43c987b1102a 0x16e42db85bb0b7a 0x1d5c1ac80bf0b86 0x117417f80730cfa)))) (q (q (q (w 0x2425c873d0016 0xe39687610cb6 0x4fa005c0110079 0x6a40b38147169e) (w 0x44073800b069e 0x82420d821c8027 0x14b43c980df0152 0x170c2dc806f00e2)) (q (w 0x2124514828b073e 0xd64009876d05fe 0x1ad4004873d0cfa 0x2343b080e703b6) (w 0xe008865b0006 0x16fc198893515d9 0x1ffc010871f0a96 0x16c0ed86b50156))) (q (q (w 0x67a009c01101fe 0x1440ae83010abe 0x8cc09d8137071e 0x1fec3d885010b86) (w 0x1ad429185290a5a 0x8607f805b03b6 0x16c01080130151 0x121c091401386b2)) (q (w 0x19c253800d02da 0x13d412082030bf2 0x1db400987750022 0x19f43b080090736) (w 0x372010c0030cb6 0x8c4aa854d0a72 0x221438785c3050e 0x8417f884910ea))))) (q (q (w 0x76c35a839b01fe 0xd6432d800300b6 0x86008867d0012 0x11c258837709d1) (w 0xa52011c2a9088e 0x291c19e8185004a 0xaa4016837912d2 0x441cb830d07a6)) (w 0x4b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,136354810224680),(2,614090803521155618943298601000),(4,1876092),(5,1343635),(6,14631420108),(7,314474553079777631738687881296),(8,53),(9,172884213855163228780753651431872225583129),(10,1062190941012775663368541511700),(11,14093884496544566878287),(12,125906028175412),(13,103366039478324),(14,594280738806797226444230819865),(15,12101573072440155906053),(16,9150616503079018438711),(17,631424382328731148157822877737),(18,1117025214243053783),(19,572024229798355023),(20,118211594543239),(21,17047003262),(23,12483698728),(25,17614096554156082120506435504072441862),(26,119996218070701036592578564),(27,139654687867004),(28,1022576860456691853358942175287),(29,63473212974262819592171896764212158508),(32,16711139424),(33,140200014569524),(34,127008962437172),(36,111234309995293603084910637),(37,15503646855),(38,15369691269),(39,563003284903215112),(41,16980353230),(42,59152937974805060812076298202421510180),(48,1855527031639711769),(49,64983932205346720640606228),(50,16711139352),(51,1153061708514386092),(52,563003285842878534),(53,118209782013992),(60,139103053734023),(62,10000425012),(63,10000310324),(72,1153061709319962812),(74,118207634522244),(75,14899970263),(78,532377691032838534230897909858),(89,95118829191208),(90,9445881522749135372476),(93,103366039732276),(94,97867541938228),(95,1585335794821365789),(97,12684992564),(99,9335174029561080610857),(106,896278454764027972),(107,12282282119),(108,567611759503734255397161606097245829398557),(109,70126183859674299409661992),(111,103365100077108),(112,90718635196456),(113,12282388532),(115,125905154768936),(121,1026915284114505769),(124,1139511322648936488),(126,1720444882952609847),(130,103366375276596),(131,100616321007668),(134,100617059360808),(137,100616522227752),(141,4686036006804967432284),(142,140200014692404),(146,1035927981061619753),(150,1564844),(151,97868145918004),(153,70124560519167615516966952),(154,125906900672564),(158,792724804889280552),(159,1044931881714614312),(163,1044931881580167208),(166,1261144236783484948),(169,13577312604387119865903),(171,8376949640860961354256226032468012),(173,12685000756),(176,16980091054),(177,136353870692404),(178,125906363531316),(179,127558717841460),(180,139100503048244),(181,4169459612149284053069),(184,1148557009375043636),(185,1148550411030290484),(187,4686022490508392587311),(188,38388006967746293205229647),(190,104465886666804),(191,20937876512142583823452365226950967304),(192,1148557009375191092),(196,105015642824756),(198,14362132566),(199,9150670555070237237335),(200,9408911438218779738254),(201,12819292332),(203,100616992096308),(208,11879702568),(212,16174686248),(215,1031427681042202664),(216,436900842579345425),(220,140203907686577),(221,1148557009375445212),(223,12617670708),(226,125906027847732),(227,1134989028707237940),(232,139104395599924),(235,100616858026036),(238,124826092322162295106363431),(241,9372026979805368606748),(242,1153061708514320556),(252,103916130172968),(254,15237582622516214161430),(261,38387564200849226280017937),(268,911223011752837792163388792849),(269,252565762797351157964002607108),(271,16711122968),(273,16980090932),(280,100617260728470),(283,127005875388591),(286,4259929638372809800673419578667973449609592876),(287,140204511731887),(289,140204444524584),(291,423386195674996755),(293,436899197472710678),(295,7221384604042931439805398318759940),(305,4095654600562530762796),(319,136905372803112),(325,53332153065494),(330,9798992004),(334,16711983144),(335,532355022825161518746236805161),(338,9150575970681969426457),(339,15053020595190753755202),(345,574473998380409086857487769625),(346,279807395833728110513388732462),(356,4612194980717128024093),(362,14429634631),(367,2251609936497299083896645445173292),(373,1477236209624916038),(379,4612235510913610252317),(386,34155733495824480477560849),(397,136904097587406),(398,277332120254960645426268094510),(399,53332153065480),(402,104465886683271),(408,193522435891277),(409,3579091739247999762454),(410,15369732311),(420,1032288),(423,132506789388328),(433,16913244367),(442,132506789404712),(446,140202162569366),(462,15790984946377372188742),(465,1603336999258103813),(467,16712081448),(474,16710942744),(482,3468379729264097042452),(484,1121528264047493161),(485,16711974953),(501,14020088508101261893661),(509,14020097521898996146268),(535,633901471333153050184327233708),(539,13208377720165357772847),(544,1148550411634647254),(565,76775275615304244483399705),(567,12282380311),(574,16711123040),(578,4686035998008136097852),(590,2924897),(595,140754602909886),(605,20771479608898340437385978775421034521),(609,15385147562958698979373),(620,3579091739244912386068),(640,3481897),(644,140204713058509),(647,980554901272097694701622673437),(662,3547417),(682,1819512527466643500),(683,1842030525603495980),(685,3800452665380647936007),(688,16643792977),(710,20771337592410081520240228793716146205),(714,3481929),(723,15237582613719651172374),(724,4686036005155699957847),(725,3800484194429417340950),(726,3514711),(735,3514721),(740,3416421),(743,7933045769745771864089),(746,8412152194057900466201),(750,194066553970710),(760,3481969),(799,631425591254555267487008948396),(858,1491011),(865,4169401060401426366472),(907,136349240836228),(911,14647012062339038109700),(931,1540300898462031959),(959,1720444885033271358),(963,3468379737509561810952),(964,3383639),(969,3416445),(971,1589839396126687324),(972,4612235516962065334364),(973,4612235513113774637133),(975,16643203081),(976,14093884498193834369086),(979,57430728741723228793978967),(984,3383679),(995,3137889),(997,17248010364),(1000,1603336998251692068),(1008,1153060608666992819),(1013,14765711508),(1021,3383655),(1034,3449161),(1039,4686035998008270356542),(1046,4612235510914550038588),(1060,193521630584924),(1077,12101573072442370629657),(1081,4169450602750603296816),(1082,508960090381402120),(1094,1261038134985170951),(1096,122414069709916001290829830),(1098,13208332683068834242601),(1107,1603350193599430733),(1128,14430027926),(1129,1117010917370028164),(1136,124831036756698567075880998),(1137,1603411766250586148),(1140,1071983720074371111),(1157,131403921899695),(1159,1612349146651205670),(1160,100617260679231),(1161,1612345298226176038),(1170,463918594066292761),(1178,119688342092277903713206338),(1194,14942159953224739758086),(1195,13208440776058035019846),(1197,193520556679197),(1203,14020097521898996146236),(1218,120960709066900),(1219,1477224662940590105),(1225,123625283051928447866822660),(1229,138553096552596),(1235,140750106321072),(1243,2040049),(1244,130307430326404),(1251,4686022494356415168604),(1258,963839046244343894),(1260,2072825),(1261,136903559970902),(1266,4612235516962065334301),(1267,16712081640),(1268,193520556818449),(1274,2089209),(1275,3800466180030908203016),(1277,1035946125889290374),(1280,37782510954696409709248534),(1283,140204444623077),(1293,14765711556),(1297,1585335795895246877),(1299,1603340847884836900),(1304,1153061708514443439),(1315,1040453574143393927),(1319,34156213174253781957345348),(1329,16712081637),(1342,12282380454),(1385,15237582618667923464254),(1390,572019281996030039),(1398,1585335794821480477),(1403,15237474527328594223145),(1406,1585329197751713884),(1412,9445881521099398504638),(1438,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743048 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1ec444680170435 0x16dc03880750a5a 0x212443a86c30b86 0x1ad425080250eda) (w 0x196c001805b03b6 0x1d5c33e800906b2 0xdf200bc72d0042 0x9f429680a90106)) (q (w 0x1db442488750b86 0x1d5c00b87750046 0x76c00483590042 0x19f432d800300b6) (w 0x1dd200bc73d0e5a 0xd6415940218882 0x1d5c33e83d30e7a 0x196c00b8003124a))) (q (q (w 0x1d5c19380210012 0xc32d8017124a 0x17c410c86368043 0x2a429485010b2a) (w 0xc010876d00b6 0xe32d8017011a 0x4fc0b3803f0529 0x2c1a781a9028e)) (q (w 0x4f200bc01101ce 0x4d40ad83250342 0x4408981af01ce 0x39c00581c50e2e) (w 0x4400186f901c6 0x8c40e288d28017 0x1be4071872d0032 0x136200cc0110006)))) (q (q (q (w 0x13c2ad82470066 0xd641b6802700d2 0x86250828300b6 0x1c543b080090e7a) (w 0x1d5c00c865b0016 0xc37c867d008a 0x2cf408e400b8022 0x38c0e2800b0eea)) (q (w 0xe00880030df2 0x20b43d882170075 0x1a40278aed0b6e 0xa0c250836d004e) (w 0x2544fd400b86b2 0xc340008019853e 0x19644fa865f076a 0x134004864714c6))) (q (q (w 0x8e3268003053a 0xa012c29d0005 0x4c33d402794c6 0xc341cd80190eba) (w 0x24001804d0002 0x4c00c873a8027 0xc000804d061a 0x173c39a40138012)) (q (w 0x418680130eaa 0x18c3b840138006 0xd1c4cd806f13ea 0xcd41a683630636) (w 0x24001830d0972 0x8c00980410026 0x4e0018025004e 0x4c37b85cf0dd9))))) (q (q (q (q (w 0x940138023061a 0x1c84105862c8027 0x1c9439589f50e62 0x4c37580030002) (w 0x192009c027004a 0xed4013865915ba 0x249400cc0030026 0x288a011c0250026)) (q (w 0x8c3aa86750bba 0x640468027004a 0x4c00180010012 0x4c492864e8033) (w 0x6439a8019004a 0x19a200cc0030002 0x5c50386fd0042 0x1bc437986b50012))) (q (q (w 0x191c00980030002 0x16f451140178032 0x90c43586690b2a 0x1bdc1418add0dfa) (w 0x1bc40098009002e 0xc00c86470002 0xa52001c0190dda 0x4d40b2809302fa)) (q (w 0x4400180e3038a 0x2607b89108007 0x2f2009c0110175 0x4406140178022) (w 0x8600880de8033 0x1fa011c01100f9 0x4407140258022 0xb60088222804f)))) (q (q (q (w 0x41a019c0110209 0x440ad403b8022 0xfe008811c807b 0x58a020c011025d) (w 0x440b440458022 0x1360088170808f 0x1752027c01102e5 0x4400d40518022)) (q (w 0x15e00881808037 0x65a02cc0110311 0x440df405d8022 0x10e008804280bf) (w 0x71a031c01103ad 0x440e840658022 0x1b600880d880d3 0x2ca039c01101c1))) (q (q (w 0x4407c40778022 0x1f6008813280f7 0x1203fc01103f1 0x249439640058022) (w 0x82406480328023 0x1d401a850e8103 0x1c42df801512b6 0x6c14a4015802a)) (q (w 0x9414a401b80be 0x1f1c07e40238046 0x13ec12c4035871a 0x82038c02d0352) (w 0x1fc00d402180e6 0x52035c02700d6 0x1dc06d40158a5a 0xa54012802080e7)))))) (q (q (q (q (q (w 0x1f84009402180be 0x1c409680770842 0x532009c02d09f6 0x15544488955010a) (w 0x170c11684110a5a 0x2bb43bf80fd0f32 0x1d2c25087610e2a 0x9600183590cb6)) (q (w 0x17e453849d0661 0x1d610b820f0aad 0x130430780150c19 0x5dc02f82a700ea) (w 0xdbc52387570726 0x1c54012836506d2 0x196c3a584a10ec2 0x96001803106b2))) (q (q (w 0xc620787970661 0x2bb42db87b10049 0x291c11e8756804b 0x1c54012836506d2) (w 0x12841ac80310ec2 0x1fec3d880030e96 0xbdc2db8217041e 0x12840108561017e)) (q (w 0x158417b4025861a 0x19f425080250412 0x1be2012c7730e7a 0x1cf4028802500d6) (w 0x96001865b0e5a 0xc601080790549 0x1c7c4ab829b0145 0x1bc49a852d0ff6)))) (q (q (q (w 0x9bc13885f70bd6 0x26e4527845f130a 0xbfc24f84cd0802 0x17e00184330726) (w 0xbc01480050679 0x291c04d82b503ea 0x17dc00a85f4800b 0x17c0bb800508be)) (q (w 0xdbc52387570866 0x1e4018836506d2 0xc34010800705fe 0xb43a587610e2a) (w 0xc022876d0cb6 0x94396873d0026 0x1cf432d80510cfa 0xd8c18d40058006))) (q (q (w 0x77c0524013812e 0x26c468827d077a 0x1bc011852d0ff6 0x207c4cd85c30b6e) (w 0x4c1b2837915da 0x1ac37b867b06b2 0x1cec32c876f061a 0xe9c3aa87490726)) (q (w 0x234200ac0030002 0x8c136809b01aa 0x4c1b287eb1436 0x26c16a839c804b) (w 0x2bf44cd80650b7e 0x941a68347001e 0xbfc0098365061a 0x128420189e4801f))))) (q (q (q (q (w 0x3c3a187590cea 0x54000801306ca 0x8a007c003000a 0xc343f5809d0136) (w 0x1cfc1c9811b069a 0x5400787330e6a 0x276400180050002 0xe9c395400f800a)) (q (w 0x46a009c00f000a 0x1c8c390801313aa 0x1400789db031a 0xf2c002400f8006) (w 0x1d2a002c003001e 0x584010400f8006 0x3ca009c10d0226 0x264c15340158082))) (q (q (w 0x16b417583a30e8e 0x17642c785c70b56 0xdb444a8af701fe 0x269a012c2830726) (w 0x1dcc01684fb00d2 0x6c431b40298df2 0xa432d808d06da 0xb7a014c0050eda)) (q (w 0x271c19981f7042e 0x92c500879b103e 0x19f4250836d06b2 0x196c04687610e96) (w 0xa400281db0d6a 0x85c131402f8006 0x12144e3881f03ee 0xbc3b0867d06b2)))) (q (q (q (w 0x141b680290942 0x16dc4f4861e8053 0x1a412c822915a6 0x13f41da836d005a) (w 0x10bc0a58072805f 0x10f401281a904fe 0xbc32e85a90862 0x1954324800103b6)) (q (w 0xc27e8651076a 0x9c11c87a6804b 0x196432880250c8e 0x96001836d076a) (w 0x76c00083a70039 0x6c4319401d804a 0x41b6801d124a 0xa40028025011a))) (q (q (w 0x4c03d8062803b 0xe9c3b786f7005f 0x26dc063876e8063 0xa400180010062) (w 0x1dc0c94031803a 0x9c03f87a70066 0xe9c3a486f70eaa 0x106001800106da)) (q (w 0x1c1c3a1800b0ce5 0x19a2022c00300b6 0x435a86f10016 0x5bc239405f80b6) (w 0x94c0c982f10066 0x1e9c4fb843100b2 0x13f4013836d0b52 0x85c107815680b3))))))) (q (q (q (q (q (q (w 0x12142db8183063a 0xd64576881f138e 0x16438587510cea 0xdb402f879b063e) (w 0x104022805b0942 0x19ea022c001004a 0x11438887550016 0x94000804100b6)) (q (w 0x14014801d0062 0x456e87428017 0x9c43e8401d8006 0x2054127832f003e) (w 0x16dc2dd85c90f12 0x23417f838d0b72 0x35a012c76106da 0x8401286f90026))) (q (q (w 0x196c0078773005a 0x152009c00b000a 0x93c197822d003e 0x17243c485a7102a) (w 0xd42dc85b70b76 0x92c17f828b071a 0x2b743a187510cea 0xdb40ed86b5011a)) (q (w 0x7e001821f0002 0x2b743ac802f0de1 0x140098001003e 0xc1431b40138016) (w 0x4c005836d011a 0x1d5a00fc0050cb6 0xb400d804b15ba 0x7c37c80270ee6)))) (q (q (q (w 0xf2200fc00b000a 0x7c001800108ba 0x19f2009c00b0026 0xdb4007840313ca) (w 0x4c250800b000a 0x100c4f281e2801f 0x11741b684d1003a 0x4c00780010942)) (q (w 0x1cf2005c00b000a 0x1cf2007c00b08fa 0x24941d340138016 0x1cd4002873b0c9e) (w 0x76009800b0002 0x1fec48980f714f9 0x9c002800b0e66 0x9c237401f8006))) (q (q (w 0x3244718472804b 0x17401d81a31216 0xbc401280a300de 0x148c2c785c7130e) (w 0x9c1d3805b003e 0xe4c141801d0dda 0x4c00084fd0e6a 0x1ccc002864f0e76)) (q (w 0x772009c0030016 0x7f448787a10652 0x12843fd87b10072 0x1cd42198393001e) (w 0x4c399873d0002 0x14005864f011a 0xd4c2c6401d8006 0x259c024816b0ce2))))) (q (q (q (q (w 0x180c2e385eb07f6 0x1cdc3818177003a 0x3c00281790942 0x439a84330726) (w 0x4c00587330e7a 0x243d040058006 0x3c3fd87b1121e 0x1ccc00087350866)) (q (w 0x1437680270026 0x26001800b0e7a 0x171c4b38081144d 0x1437680090c06) (w 0x100c39e80010e6a 0x2c399800f0026 0x5400b40058006 0x1fc01040098006))) (q (q (w 0x341bd81ba8017 0x13b402681e500a6 0x143ba400d8a12 0x1dcc0168090801f) (w 0x4e002800f0f96 0x904033801904b1 0x5600781a909ea 0x5fa00ec05700e1)) (q (w 0x143a5808d0f3e 0x1f4010401f8006 0x18fc0a7801900ee 0x1dcc00f875706ea) (w 0x6a400a872d003a 0x3c32d86f90eda 0x1b200ac0030d6a 0x16f426185f102a6)))) (q (q (q (w 0x288c1ac88730b72 0x1d2c33e80130806 0xc00a82ff0ec2 0x1e4c1f5806c8027) (w 0x4e009873c802b 0x3c00980430015 0x2a007c3a70017 0x10da009c005006e)) (q (w 0x16e42db80150ff6 0x1dc400983591446 0xe4c3b486fd001e 0x1a04000875b0e9e) (w 0x3e00180050016 0xac007807f0065 0x3e0028741000a 0x2e00789f50015))) (q (q (w 0x3e005800300a1 0x4e01f80b7009d 0x14423580010ee9 0xc3a086fd0cbe) (w 0x35a00ac00b000a 0x5c01e80230232 0xac00a80270066 0x27d432d4015800a)) (q (w 0x23a41e24017802a 0x12244cd806f0f0e 0x63c58484a7090e 0x1d5c27a8241088e) (w 0xc9c37c8011011a 0x36005800d001e 0xa0c470830100c1 0x1bc1e286f10c52)))))) (q (q (q (w 0x3dc09280070012 0x122c1b280b90322 0xf4227823f1462 0x279c12081b904b2) (w 0x3c006800109e2 0x5c1a4800b00b6 0x540098005002a 0x2c4928050800f)) (q (w 0x43b640098006 0x1cec00b80090eaa 0x5fc0284009800e 0xf43b782370eaa) (w 0x20c011801b008e 0x196402d803f0086 0x1d2400486f7004e 0x1c3b8873b0e22))) (q (q (w 0x1e001800b000a 0x2c00180510e79 0x2c00083c88013 0xb405a40018006) (w 0x143ba87cb0ee6 0x3425d867c801b 0x1cf43b0874b0482 0x196c35a80090eea)) (q (w 0x14001800b000e 0x3410482c88013 0x10c11d801b0cfa 0x9c3ba873d0e96) (w 0x1400180070012 0x3845d0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h28 h36 h44 h52 h58 h59 h64 h79 h80 h92 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743048 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1482 85),Z2753,Z3868⟩,⟨(R (R Z506 u76 76) u78 78),(R u36 Z1771 36),(R u57 Z2927 57),(R Z3960 u78 78)⟩,⟨Z946,(R u36 Z2029 36),Z3318,Z4084⟩,⟨(R u21 Z1143 21),(R u79 Z2427 79),Z3613,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1537 96),Z2794,(R (R Z3896 u72 72) u78 78)⟩,⟨Z567,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z3106 57),Z4009⟩,⟨Z984,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3401,(R Z4124 u112 112)⟩,⟨(R u96 Z1213 96),(R (R Z2563 u52 52) u58 58),Z3668,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u79 Z1589 79) 96),Z2829,(R Z3921 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R (R Z3181 u58 58) u64 64),Z4028⟩,⟨Z1038,(R u37 Z2287 37),Z3506,(R Z4140 u112 112)⟩,⟨Z1282,Z2626,Z3763,Z1282⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u37 (R u1 Z1677 1) 37),(R (R Z2881 u52 52) u64 64),(R Z3941 u78 78)⟩,⟨Z921,(R u37 Z1974 37),(R Z3258 u123 123),(R Z4047 u60 60)⟩,⟨(R u21 Z1080 21),(R u106 Z2372 106),Z3551,(R Z4156 u60 60)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2686,Z3820,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1500,Z2767,Z3876⟩,⟨Z520,Z1782,(R u121 Z2940 121),Z3986⟩,⟨Z959,(R u57 Z2076 57),Z3323,Z4088⟩,⟨(R u85 Z1157 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3641,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,Z2798,(R Z3902 u72 72)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1889 101),(R u57 Z3118 57),Z4013⟩,⟨Z989,Z2181,Z3436,Z4128⟩,⟨(R u96 Z1226 96),Z2583,Z3719,(R u96 Z1226 96)⟩⟩,⟨⟨Z141,(R u79 Z1596 79),Z2838,(R Z3926 u76 76)⟩,⟨Z883,(R u37 Z1915 37),(R Z3206 u122 122),Z4032⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2310 101),Z3512,Z4144⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2641 u123 123),Z3776,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1703 65) 101),Z2887,(R Z3945 u78 78)⟩,⟨Z925,(R u101 Z1987 101),(R Z3263 u123 123),Z4052⟩,⟨(R u85 Z1103 85),Z2385,Z3568,Z4160⟩,⟨Z1378,(R Z2696 u100 100),Z3825,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1517,Z2771,Z3880⟩,⟨Z532,Z1809,(R u121 Z2944 121),(R Z3999 u112 112)⟩,⟨Z969,(R u121 (R u106 Z2100 106) 121),Z3331,Z4095⟩,⟨Z1180,Z2488,Z3653,Z1180⟩⟩,⟨⟨Z88,(R u96 Z1580 96),Z2806,(R Z3910 u72 72)⟩,⟨(R u79 Z657 79),(R u101 Z1894 101),(R u121 Z3143 121),Z4017⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3447,Z4132⟩,⟨(R u57 Z1245 57),(R Z2592 u122 122),Z3745,(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1634 96),Z2842,(R Z3932 u76 76)⟩,⟨Z898,(R u101 Z1936 101),Z3211,Z4037⟩,⟨(R u85 Z1064 85),Z2333,Z3519,Z4148⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2646 u123 123),Z3783,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z460,(R u36 Z1728 36),Z2907,(R (R Z3952 u78 78) u112 112)⟩,⟨Z930,Z2011,Z3295,Z4058⟩,⟨(R u85 Z1111 85),Z2394,Z3574,Z4164⟩,⟨(R (R Z1392 u92 92) u123 123),(R u37 (R u21 Z2710 21) 37),Z3829,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1521 u32 32),Z2790,Z3884⟩,⟨(R u79 Z555 79),(R u36 Z1819 36),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4003⟩,⟨Z979,(R u106 Z2152 106),Z3341,Z4099⟩,⟨Z1195,Z2537,Z3660,Z1195⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u79 Z1585 79) 96),Z2814,(R Z3916 u72 72)⟩,⟨(R u80 (R u79 Z759 79) 80),(R u101 (R Z1904 u69 69) 101),Z3158,Z4024⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2220 u108 108) u123 123),Z3495,(R Z4136 u112 112)⟩,⟨(R u121 Z1268 121),(R (R Z2615 u52 52) u59 59),Z3759,(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R Z1654 u92 92) 96),Z2855,(R Z3936 u76 76)⟩,⟨Z904,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),Z4043⟩,⟨(R u85 Z1069 85),Z2345,Z3542,Z4152⟩,⟨(R (R Z1340 u92 92) u122 122),Z2678,Z3791,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z473,(R u106 Z1758 106),(R u57 Z2923 57),(R Z3956 u78 78)⟩,⟨Z941,(R u36 Z2022 36),(R u96 Z3303 96),(R Z4062 u60 60)⟩,⟨(R u21 Z1133 21),(R u79 Z2421 79),Z3579,(R u21 Z1133 21)⟩,⟨(R u21 Z1452 21),(R u101 (R u85 Z2736 85) 101),Z3833,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1488 85),Z2764,Z3873⟩,⟨Z512,(R u36 Z1773 36),(R u57 Z2928 57),Z3981⟩,⟨Z954,(R u36 Z2030 36),Z3319,(R Z4085 u112 112)⟩,⟨(R u21 Z1144 21),(R u79 Z2428 79),Z3620,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1539 96),Z2795,(R Z3899 u72 72)⟩,⟨(R (R Z587 u16 16) u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z3111 57),Z4010⟩,⟨Z985,(R (R u106 Z2168 106) u122 122),Z3432,Z4125⟩,⟨(R u96 Z1217 96),(R (R Z2565 u52 52) u58 58),Z3670,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u79 Z1591 79),Z2830,(R Z3922 u76 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R Z3183 u58 58),Z4029⟩,⟨(R Z1039 u92 92),(R u37 Z2291 37),Z3508,Z4141⟩,⟨Z1288,Z2627,Z3764,Z1288⟩⟩,⟨⟨(R u79 Z346 79),(R u37 (R u1 Z1678 1) 37),(R Z2882 u52 52),(R Z3942 u78 78)⟩,⟨Z922,Z1983,(R Z3259 u123 123),Z4048⟩,⟨(R u21 Z1081 21),(R (R Z2379 u78 78) u112 112),Z3563,(R Z4157 u60 60)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2688,Z3821,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1506,Z2768,Z3877⟩,⟨Z521,Z1785,(R u121 Z2941 121),Z3991⟩,⟨Z962,(R u57 Z2080 57),Z3325,Z4089⟩,⟨(R u85 Z1166 85),(R (R Z2459 u16 16) u64 64),Z3644,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1566,Z2802,(R Z3905 u72 72)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1890 101),(R u121 Z3132 121),Z4014⟩,⟨Z990,Z2188,Z3437,Z4129⟩,⟨Z1235,(R Z2588 u122 122),Z3721,Z1235⟩⟩,⟨⟨Z149,Z1597,Z2839,(R Z3927 u76 76)⟩,⟨Z894,(R u101 Z1932 101),(R Z3207 u122 122),Z4033⟩,⟨(R u85 Z1060 85),Z2325,Z3514,(R Z4145 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2642 u123 123),Z3778,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2889,(R Z3947 u78 78)⟩,⟨Z927,(R u101 Z1995 101),Z3291,Z4055⟩,⟨(R u85 Z1106 85),Z2387,Z3569,Z4161⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z2697 u100 100),Z3826,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1518,Z2776,Z3881⟩,⟨(R u79 Z550 79),Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4000 u112 112)⟩,⟨Z970,(R u121 Z2102 121),Z3333,Z4096⟩,⟨Z1182,(R u57 Z2490 57),Z3654,Z1182⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u79 Z1582 79) 96),Z2811,(R Z3911 u72 72)⟩,⟨(R Z694 u16 16),(R u101 Z1895 101),(R u121 Z3144 121),Z4018⟩,⟨(R Z1012 u52 52),(R (R Z2195 u44 44) u59 59),Z3456,(R Z4133 u112 112)⟩,⟨(R u57 Z1248 57),(R Z2593 u122 122),Z3752,(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 (R u80 Z1635 80) 96),Z2849,(R Z3933 u76 76)⟩,⟨Z899,(R u101 Z1937 101),Z3231,Z4040⟩,⟨(R u85 Z1065 85),Z2339,Z3521,Z4149⟩,⟨(R (R Z1337 u92 92) u122 122),Z2674,Z3784,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z462,(R Z1737 u42 42),Z2909,(R Z3953 u78 78)⟩,⟨Z932,(R u36 Z2016 36),(R u96 Z3297 96),Z4059⟩,⟨Z1129,Z2399,Z3575,(R Z4165 u60 60)⟩,⟨(R Z1393 u123 123),(R u37 (R u21 Z2716 21) 37),Z3830,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1527 96),Z2791,Z3885⟩,⟨(R u79 Z556 79),(R u36 Z1822 36),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4004⟩,⟨Z980,(R u106 Z2161 106),Z3375,Z4100⟩,⟨Z1201,Z2541,Z3661,Z1201⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1586 96),Z2815,(R Z3917 u72 72)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z3178,(R Z4025 u112 112)⟩,⟨Z1019,(R (R Z2221 u108 108) u123 123),Z3500,(R Z4137 u112 112)⟩,⟨(R u121 Z1271 121),(R (R Z2616 u52 52) u59 59),Z3760,(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 Z161 36),Z1659,Z2856,(R (R Z3937 u60 60) u76 76)⟩,⟨Z906,(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2349,Z3545,Z4153⟩,⟨Z1341,Z2680,Z3792,Z1341⟩⟩,⟨⟨Z476,(R Z1761 u100 100),(R u57 Z2924 57),(R Z3957 u78 78)⟩,⟨Z943,(R u36 Z2023 36),(R u96 Z3305 96),Z4063⟩,⟨(R u21 Z1140 21),(R u79 Z2424 79),Z3598,(R u21 Z1140 21)⟩,⟨(R u21 Z1456 21),(R u101 (R u85 Z2742 85) 101),Z3854,(R u21 Z1456 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1490 85),Z2765,Z3874⟩,⟨Z515,(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩,⟨Z956,Z2031,Z3321,(R Z4086 u112 112)⟩,⟨Z1154,(R (R Z2456 u44 44) u64 64),Z3632,Z1154⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1541 96),Z2796,(R Z3900 u72 72)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3112 57),(R Z4011 u60 60)⟩,⟨Z986,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3433,Z4126⟩,⟨(R u96 Z1219 96),(R (R Z2567 u52 52) u58 58),Z3680,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1592,Z2832,(R Z3923 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z4030⟩,⟨(R Z1040 u92 92),(R u37 Z2296 37),Z3509,Z4142⟩,⟨Z1305,Z2630,Z3773,Z1305⟩⟩,⟨⟨(R Z378 u16 16),(R u101 (R u65 Z1692 65) 101),(R (R Z2884 u52 52) u64 64),(R Z3943 u78 78)⟩,⟨Z923,(R u101 Z1985 101),(R Z3260 u123 123),Z4049⟩,⟨(R u21 Z1083 21),Z2382,Z3564,Z4158⟩,⟨(R (R Z1365 u28 28) u59 59),Z2691,Z3823,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,Z2769,Z3878⟩,⟨Z522,Z1791,(R u121 Z2942 121),Z3992⟩,⟨Z967,(R u121 (R u106 Z2093 106) 121),Z3327,Z4090⟩,⟨(R u85 Z1168 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3645,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1571,Z2803,(R Z3908 u72 72)⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1891 101),(R u121 Z3137 121),Z4015⟩,⟨Z995,(R (R Z2191 u44 44) u59 59),Z3439,(R Z4130 u60 60)⟩,⟨(R u57 Z1239 57),(R Z2589 u122 122),Z3722,(R u57 Z1239 57)⟩⟩,⟨⟨(R u36 Z150 36),(R u79 Z1598 79),Z2840,(R Z3930 u76 76)⟩,⟨Z896,(R u101 Z1933 101),(R Z3209 u122 122),Z4034⟩,⟨(R u85 Z1061 85),Z2329,Z3515,Z4146⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2644 u123 123),Z3780,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z455,Z1712,Z2892,(R Z3948 u78 78)⟩,⟨Z928,(R u101 Z1996 101),Z3292,(R Z4056 u112 112)⟩,⟨(R u85 Z1107 85),Z2388,Z3570,(R Z4162 u60 60)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z2698 u100 100),Z3827,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1519,Z2777,Z3882⟩,⟨(R u79 Z551 79),(R Z1813 u100 100),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4001⟩,⟨Z971,(R u121 Z2106 121),Z3337,(R Z4097 u60 60)⟩,⟨Z1189,Z2511,Z3656,Z1189⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1583 96),Z2812,(R Z3914 u72 72)⟩,⟨(R Z697 u16 16),(R u101 Z1896 101),(R u121 Z3150 121),Z4020⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2217 u108 108) u123 123),Z3488,(R Z4134 u112 112)⟩,⟨(R u57 Z1251 57),Z2594,Z3756,(R u57 Z1251 57)⟩⟩,⟨⟨Z158,(R u96 (R u80 Z1646 80) 96),Z2850,(R Z3934 u76 76)⟩,⟨Z901,(R u101 Z1939 101),(R (R Z3232 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u85 Z1066 85),Z2343,Z3524,Z4150⟩,⟨(R (R Z1338 u92 92) u122 122),Z2675,Z3787,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z470,(R u106 Z1755 106),Z2910,(R Z3954 u78 78)⟩,⟨Z933,(R u36 Z2017 36),(R u96 Z3299 96),Z4060⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),Z3577,(R Z4166 u60 60)⟩,⟨Z1447,(R u37 (R u21 Z2719 21) 37),Z3831,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1530 96),Z2792,Z3886⟩,⟨(R u79 Z557 79),(R u36 Z1831 36),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4007⟩,⟨Z982,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3388,Z4101⟩,⟨(R Z1203 u32 32),Z2560,Z3663,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u79 Z1587 79) 96),Z2823,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z4026⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),Z3501,(R (R Z4138 u60 60) u112 112)⟩,⟨(R u121 Z1274 121),(R (R Z2618 u52 52) u59 59),Z3761,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u37 (R u1 Z1666 1) 37),Z2859,(R Z3938 u76 76)⟩,⟨Z908,(R u37 Z1970 37),Z3251,Z4045⟩,⟨(R u21 Z1077 21),(R Z2351 u42 42),Z3546,Z4154⟩,⟨Z1352,Z2682,Z3816,Z1352⟩⟩,⟨⟨(R u106 Z495 106),Z1765,(R u57 Z2925 57),(R (R Z3958 u60 60) u78 78)⟩,⟨Z944,Z2025,(R u96 Z3308 96),Z4064⟩,⟨(R u21 Z1141 21),Z2425,Z3608,(R u21 Z1141 21)⟩,⟨(R u21 Z1467 21),(R u101 (R u85 Z2745 85) 101),Z3861,(R u21 Z1467 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1493 85),Z2766,Z3875⟩,⟨Z516,(R u36 Z1775 36),(R u121 Z2939 121),Z3984⟩,⟨Z957,Z2064,Z3322,Z4087⟩,⟨(R u85 Z1156 85),(R (R Z2457 u16 16) u44 44),Z3635,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1544,Z2797,(R Z3901 u72 72)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),(R Z4012 u60 60)⟩,⟨Z988,Z2170,Z3434,Z4127⟩,⟨(R u96 Z1223 96),Z2571,Z3716,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1595 79),Z2837,(R Z3924 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R Z3205 u122 122),(R Z4031 u60 60)⟩,⟨(R Z1041 u92 92),(R u101 Z2304 101),Z3510,Z4143⟩,⟨(R (R Z1310 u28 28) u58 58),Z2639,Z3775,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z429,(R u101 (R u65 Z1698 65) 101),(R (R Z2885 u52 52) u64 64),(R Z3944 u78 78)⟩,⟨Z924,(R u101 Z1986 101),(R Z3262 u123 123),Z4051⟩,⟨(R u21 Z1086 21),Z2383,Z3566,Z4159⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2694 u100 100),Z3824,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1510,Z2770,Z3879⟩,⟨Z528,Z1808,(R u121 Z2943 121),Z3998⟩,⟨Z968,(R u121 (R u106 Z2096 106) 121),Z3328,Z4093⟩,⟨(R u85 Z1170 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3652,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1574 u15 15) u32 32),Z2804,(R (R Z3909 u72 72) u112 112)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1892 101),(R u121 Z3138 121),Z4016⟩,⟨Z1001,(R (R Z2193 u44 44) u59 59),Z3446,Z4131⟩,⟨(R u57 Z1242 57),(R Z2591 u122 122),Z3724,(R u57 Z1242 57)⟩⟩,⟨⟨Z155,(R u79 Z1599 79),Z2841,(R (R Z3931 u76 76) u112 112)⟩,⟨Z897,(R u101 Z1934 101),(R Z3210 u122 122),Z4036⟩,⟨(R u85 Z1062 85),Z2332,Z3517,Z4147⟩,⟨Z1322,(R Z2645 u123 123),Z3782,Z1322⟩⟩,⟨⟨Z459,(R u36 Z1724 36),Z2900,(R Z3951 u78 78)⟩,⟨Z929,(R u101 Z1998 101),(R u96 Z3294 96),Z4057⟩,⟨(R u85 Z1109 85),Z2390,Z3572,Z4163⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z2699 u100 100),Z3828,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1520,Z2778,Z3883⟩,⟨Z554,(R Z1814 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4002⟩,⟨Z972,(R u106 Z2150 106),Z3339,(R Z4098 u60 60)⟩,⟨Z1194,(R u121 Z2516 121),Z3658,Z1194⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1584 96),Z2813,(R (R Z3915 u60 60) u72 72)⟩,⟨(R u80 (R u79 Z757 79) 80),(R u101 Z1898 101),Z3155,Z4021⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2219 u108 108) u123 123),Z3491,(R Z4135 u112 112)⟩,⟨(R u121 Z1265 121),Z2613,Z3758,(R u121 Z1265 121)⟩⟩,⟨⟨(R u36 Z159 36),(R u96 (R u80 Z1648 80) 96),Z2852,(R Z3935 u76 76)⟩,⟨Z903,Z1958,(R (R Z3233 u59 59) u64 64),Z4042⟩,⟨(R u85 Z1068 85),Z2344,Z3525,(R Z4151 u60 60)⟩,⟨(R Z1339 u122 122),Z2677,Z3789,(R Z1339 u122 122)⟩⟩,⟨⟨Z471,Z1757,Z2911,(R Z3955 u78 78)⟩,⟨Z936,Z2019,Z3301,Z4061⟩,⟨(R u21 Z1131 21),Z2420,Z3578,Z4167⟩,⟨(R u21 Z1449 21),(R u37 (R u21 Z2720 21) 37),Z3832,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1533,Z2793,(R (R Z3895 u72 72) u76 76)⟩,⟨Z558,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3105,Z4008⟩,⟨Z983,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3399,Z4102⟩,⟨(R Z1206 u32 32),(R (R Z2562 u52 52) u58 58),Z3665,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1588 96),Z2824,(R Z3920 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R (R Z3180 u58 58) u64 64),Z4027⟩,⟨(R Z1037 u92 92),(R u37 Z2278 37),Z3505,(R Z4139 u112 112)⟩,⟨(R u121 Z1277 121),(R (R Z2619 u52 52) u59 59),Z3762,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1672 1) 37),(R (R Z2880 u52 52) u64 64),(R Z3939 u76 76)⟩,⟨Z920,(R u37 Z1971 37),Z3252,Z4046⟩,⟨(R u21 Z1078 21),(R u106 Z2361 106),Z3550,Z4155⟩,⟨Z1358,Z2684,Z3817,Z1358⟩⟩,⟨⟨(R u106 Z505 106),(R u36 Z1770 36),(R u57 Z2926 57),(R Z3959 u78 78)⟩,⟨Z945,(R u36 Z2028 36),Z3317,Z4083⟩,⟨(R u21 Z1142 21),(R u79 Z2426 79),Z3611,(R u21 Z1142 21)⟩,⟨(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z3866,(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

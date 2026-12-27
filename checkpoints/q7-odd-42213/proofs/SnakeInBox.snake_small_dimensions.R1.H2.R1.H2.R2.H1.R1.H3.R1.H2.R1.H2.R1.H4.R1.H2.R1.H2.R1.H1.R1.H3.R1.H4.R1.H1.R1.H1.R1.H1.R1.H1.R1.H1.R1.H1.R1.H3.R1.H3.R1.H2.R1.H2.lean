import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819243183) (lf 15101206733) (lf 17114783927)) (node (lf 44533509529617) (lf 16711606453) (lf 6376087635) (lf 3195149)) (node (lf 2147688456) (lf 35738356244535) (lf 59930162520133) (lf 3309923)) (node (lf 125906229436549) (lf 127007486173319) (lf 69826438291535) (lf 105565196386356))) (node (node (lf 11074183301) (lf 11879702673) (lf 14430134419) (lf 17114833147)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 68725987057741) (lf 3326245)) (node (lf 1286173) (lf 140200686117047) (lf 61029808365607) (lf 3309947)) (node (lf 127005338427527) (lf 1695949) (lf 16040960177) (lf 139650191573046))) (node (node (lf 11208351879) (lf 12550856883) (lf 1098997070629994644) (lf 139105000128700)) (node (lf 117110136283269) (lf 35738221977629) (lf 12913153249393756520526) (lf 3178813)) (node (lf 53328528777241) (lf 12953575585) (lf 66527500755045) (lf 105563317338136)) (node (lf 1433773) (lf 1062963875027648652) (lf 67076786634802) (lf 123159664394326))) (node (node (lf 79174032212100) (lf 1499191) (lf 9076798001593970114710) (lf 1148555360443547838)) (node (lf 100615582834835) (lf 139100906021021) (lf 53332622934048) (lf 3244363)) (node (lf 123708011454621) (lf 125908377182341) (lf 68726792429645) (lf 125354795368476)) (node (lf 11611185293) (lf 14966972615) (lf 16980582645) (lf 138553901154406)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 1728595) (lf 2039929)) (node (lf 6493974569610265067656) (lf 12953493657) (lf 14698569883) (lf 3293463)) (node (lf 14563942553) (lf 69823350956079) (lf 486445941139456068) (lf 3244397)) (node (lf 125356406513796) (lf 5436399685) (lf 1648386740299874350) (lf 125356405981236))) (node (node (lf 1105927) (lf 12953460881) (lf 51132995625029) (lf 17114816699)) (node (lf 86321931657363) (lf 16845889723) (lf 68725718556701) (lf 3326247)) (node (lf 103914654638235) (lf 864796144299327662) (lf 468430992672604198) (lf 98965710602256)) (node (lf 3288653861) (lf 1679437) (lf 130857723298000) (lf 125357211287616))) (node (node (lf 1122313) (lf 33538661834789) (lf 51682885648454) (lf 2089087)) (node (lf 1237015) (lf 68723839311901) (lf 140202833862875) (lf 3162431)) (node (lf 35736342700049) (lf 5704884293) (lf 8121032807) (lf 125354526933016)) (node (lf 1417261) (lf 7449747535) (lf 2007251) (lf 138552827412566))) (node (node (lf 9887797121271134814221) (lf 34088551858214) (lf 136904298930391) (lf 3162371)) (node (lf 118209782161559) (lf 106115557073053) (lf 123709958062288) (lf 3211601)) (node (lf 864779649611399312) (lf 125358554259588) (lf 16980484325) (lf 1474612)) (node (lf 8707709976289488437388) (lf 14966972559) (lf 16980549861) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 6107619411) (lf 2056315)) (node (lf 7674638256168252850312) (lf 105565331554456) (lf 68725987057755) (lf 3326235)) (node (lf 1270064574820999186) (lf 96114251527134608856891438) (lf 130307766132933) (lf 3244399)) (node (lf 6912598055) (lf 57179973926980) (lf 17114718415) (lf 105565330604086))) (node (node (lf 2617434119) (lf 3959857203) (lf 6174711876) (lf 68727731888189)) (node (lf 86321931657349) (lf 1548349) (lf 1826911) (lf 3260715)) (node (lf 720662262378037388) (lf 35738356260913) (lf 131407143297191) (lf 125353990062096)) (node (lf 57177826181156) (lf 6241755205) (lf 130857454665904) (lf 139650862661696))) (node (node (lf 1677795333) (lf 4026966052) (lf 119311441748167) (lf 69827176546366)) (node (lf 47830433718279) (lf 68723570745373) (lf 140202699612375) (lf 3326271)) (node (lf 10625612834976674545680) (lf 5704818693) (lf 860261) (lf 139648178307096)) (node (lf 4094009381) (lf 7449862223) (lf 2023635) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 12282388647) (lf 123709622493337) (lf 3227907)) (node (lf 963853893275631750) (lf 139100905971885) (lf 1013431976446263456) (lf 3277149)) (node (lf 3557072901) (lf 6912925767) (lf 16980484269) (lf 1753174)) (node (lf 7449485359) (lf 53331750412305) (lf 16443547829) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 4362477585) (lf 14430150867) (lf 8523833435)) (node (lf 5570224147) (lf 136352328220824) (lf 68725718605853) (lf 3326241)) (node (lf 120409073868947) (lf 11732696719070832541742) (lf 9003056068993060733092) (lf 3252619)) (node (lf 56628540203047) (lf 647245) (lf 140203773452463) (lf 125356540198966))) (node (node (lf 10134560903) (lf 11289668611578937106450) (lf 972894631594852500) (lf 68727664771132)) (node (lf 117110136316053) (lf 33539064504349) (lf 69825498701911) (lf 3211569)) (node (lf 846764701413179532) (lf 35738289143856) (lf 9076843046387410583718) (lf 85772107743256)) (node (lf 385069) (lf 15906513101) (lf 1007667) (lf 126458065109076))) (node (node (lf 139273) (lf 12685058197) (lf 8191327264458147414166) (lf 140204578824415)) (node (lf 10256632912558071889926) (lf 106115557187741) (lf 53332690051105) (lf 3211591)) (node (lf 106113677893785) (lf 11953940565911115702276) (lf 16712016103) (lf 105563585773596)) (node (lf 12685025453) (lf 14027448519) (lf 2056371) (lf 136354743648356))) (node (node (lf 918828892453707908) (lf 105015642742935) (lf 1117015867454570648) (lf 3318163)) (node (lf 17593863946248) (lf 9298023808194401697964) (lf 194620404039779) (lf 3293535)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 130307497500845) (lf 2031736)) (node (lf 4228243471) (lf 12396644407632502292496) (lf 16712130775) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 11879702671) (lf 123709085556881) (lf 16577781975)) (node (lf 2951695233922430500872) (lf 12953510041) (lf 8255168603) (lf 3211543)) (node (lf 10805780631) (lf 69823350956091) (lf 59930162520101) (lf 3342691)) (node (lf 98967590576260) (lf 127008023044231) (lf 69826438291503) (lf 116560312827956))) (node (node (lf 13221666949) (lf 106114751766673) (lf 14698569875) (lf 16980599003)) (node (lf 12013756563) (lf 12819341499) (lf 53332555702301) (lf 3211559)) (node (lf 33537319477275) (lf 140200686117039) (lf 61029808136231) (lf 83572547584016)) (node (lf 127005875298439) (lf 1794253) (lf 16040927409) (lf 116561118134336))) (node (node (lf 11208417415) (lf 12282388627) (lf 1761367) (lf 139105000063164)) (node (lf 6641530511650192507012) (lf 68723839311925) (lf 12913288357932669026382) (lf 3244349)) (node (lf 35736342732817) (lf 12953559201) (lf 7047274597) (lf 116558433779736)) (node (lf 1532077) (lf 1695823) (lf 2023669) (lf 125358687682646))) (node (node (lf 83572078723204) (lf 34638307680279) (lf 123709622509781) (lf 1148555359906676926)) (node (lf 118207768879251) (lf 106115557138605) (lf 53332622835744) (lf 3260747)) (node (lf 123705863905425) (lf 125358554316997) (lf 68726792429613) (lf 126454307012636)) (node (lf 15906218149) (lf 16040714439) (lf 16712114405) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 5839167571) (lf 16712130777)) (node (lf 7674566190327676371080) (lf 16711688373) (lf 16846119067) (lf 3326231)) (node (lf 14563877001) (lf 69823216705591) (lf 486445941139456036) (lf 3309933)) (node (lf 1368103) (lf 4765294601) (lf 17114718439) (lf 126455917625396))) (node (node (lf 1543577607) (lf 864788446912544912) (lf 50583239802948) (lf 16846119099)) (node (lf 117108257235091) (lf 12550824091) (lf 68725718491165) (lf 3162411)) (node (lf 103914654638229) (lf 1144019871287689398) (lf 495453140528185382) (lf 100065222246416)) (node (lf 2617548809) (lf 5436448837) (lf 130857723297968) (lf 126456722931776))) (node (node (lf 1677795335) (lf 32988906012708) (lf 51682885648406) (lf 69827243532351)) (node (lf 30238247673875) (lf 33538661785629) (lf 123710025162959) (lf 3211583)) (node (lf 53328528744465) (lf 6778626117) (lf 860263) (lf 126454038577176)) (node (lf 3288703013) (lf 6375989319) (lf 2007219) (lf 139652339056726))) (node (node (lf 9887797121271134789636) (lf 34088551858198) (lf 123709622509721) (lf 3187075)) (node (lf 118209782145171) (lf 139101174472877) (lf 1013431976446263456) (lf 3293521)) (node (lf 1351717) (lf 1630279) (lf 15906676941) (lf 1490998)) (node (lf 1433647) (lf 8781650092566125265038) (lf 16980549845) (lf 1433647)))) (node (node (node (lf 4630814725) (lf 4362477615) (lf 5839151123) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 136352328237236) (lf 53332555816989) (lf 3178785)) (node (lf 1270064576834273307) (lf 11732696719620923932726) (lf 130307497435301) (lf 3285391)) (node (lf 3691307015) (lf 57179302821896) (lf 17114718383) (lf 116560447045686))) (node (node (lf 4764917767) (lf 3557187603) (lf 119311307530437) (lf 68726792364093)) (node (lf 99516339658901) (lf 35738222026805) (lf 53332690034775) (lf 3309867)) (node (lf 846764701413228692) (lf 35738356260897) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 57177155076104) (lf 7315497029) (lf 129757943038128) (lf 117661971955796))) (node (node (lf 1677795333) (lf 12685058227) (lf 122610110881991) (lf 69827176415294)) (node (lf 47832447000599) (lf 95507501207548606221221916) (lf 140202699579599) (lf 3350935)) (node (lf 10625756950164750401552) (lf 6778560517) (lf 991337) (lf 1277980)) (node (lf 7315234853) (lf 6375989263) (lf 2023603) (lf 138553498501216))) (node (node (lf 112711552966797) (lf 12819292327) (lf 136903762026649) (lf 3252619)) (node (lf 963870385950048390) (lf 139100905971869) (lf 123709555343520) (lf 3293533)) (node (lf 6778429477) (lf 5839052807) (lf 15906480301) (lf 1835104)) (node (lf 4228243495) (lf 6510223437) (lf 16443416757) (lf 4228243495)))) (node (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 14698586323) (lf 8523833403)) (node (lf 369322658980085779) (lf 4228358203) (lf 53332555767885) (lf 3178789)) (node (lf 102265051635858) (lf 106115691405495) (lf 9003074083391570215076) (lf 3187075)) (node (lf 56628540137479) (lf 745549) (lf 131407143362735) (lf 126456051843126))) (node (node (lf 11208302727) (lf 12282405043) (lf 1098997070630109332) (lf 68726725247036)) (node (lf 99516339626117) (lf 68723570860085) (lf 69825498701903) (lf 3244337)) (node (lf 1318945) (lf 35738289143840) (lf 9076870068535266164902) (lf 1245208)) (node (lf 483373) (lf 15906480325) (lf 811091) (lf 136353669906516))) (node (node (lf 204809) (lf 12148056213) (lf 9076798002144061571222) (lf 140203773386943)) (node (lf 10256777027746147745798) (lf 139101174472891) (lf 53332689952801) (lf 3342663)) (node (lf 123705863938201) (lf 125908377247941) (lf 16712016101) (lf 116558702215196)) (node (lf 11879686285) (lf 14966989007) (lf 1859795) (lf 138553766936676))) (node (node (lf 113811198713999) (lf 9076653868811560468630) (lf 1117015867454554264) (lf 3326211)) (node (lf 2147688470) (lf 9298023808194401697948) (lf 15504023779) (lf 3318163)) (node (lf 99517413499013) (lf 12027736550504854511622) (lf 139104127393965) (lf 2064508)) (node (lf 7449600047) (lf 15101206735) (lf 16712130743) (lf 7449600047))))) (node (node (node (node (lf 141838207991812) (lf 16040468655) (lf 14027432081) (lf 16577781943)) (node (lf 2951695242168969052168) (lf 16711688375) (lf 4501428942933745877018) (lf 3227927)) (node (lf 14563877015) (lf 35738356211759) (lf 55531981545509) (lf 3178861)) (node (lf 125356406571173) (lf 117661570228358) (lf 69826438094895) (lf 117659824472116))) (node (node (lf 13221798021) (lf 12953460909) (lf 981902380739747986) (lf 16980598971)) (node (lf 14161240211) (lf 12685107355) (lf 68725987057693) (lf 3227943)) (node (lf 51131384569883) (lf 140200551866551) (lf 495453140528414790) (lf 85771570872336)) (node (lf 100067236438150) (lf 1794255) (lf 15906709713) (lf 117660629778496))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 52232641470487) (lf 1139548161054703804)) (node (lf 7822230220957885309074) (lf 35738221912093) (lf 12913288357382577635406) (lf 3277117)) (node (lf 53328528777233) (lf 869299194305052832) (lf 7047274597) (lf 117657945423896)) (node (lf 1532079) (lf 5436465223) (lf 2056437) (lf 126458199326806))) (node (node (lf 83572548509830) (lf 30239992635415) (lf 136903762043093) (lf 1148553160883421374)) (node (lf 100615582834823) (lf 106115557138589) (lf 53332488618016) (lf 3293515)) (node (lf 123708011454617) (lf 116561924366468) (lf 1639370194458083372) (lf 138548935098396)) (node (lf 12684992653) (lf 13893165199) (lf 16712114389) (lf 139654620758136)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 6107603027) (lf 16712016089)) (node (lf 7674638247921714299016) (lf 16711590041) (lf 1126021967331868826) (lf 3162395)) (node (lf 7969714099905612644488) (lf 69823216672815) (lf 468429893160960036) (lf 3342701)) (node (lf 3691372583) (lf 5436399625) (lf 16040911055) (lf 136351522422836))) (node (node (lf 2617319431) (lf 1466419) (lf 6174711890) (lf 1144052860663316666)) (node (lf 117108525670547) (lf 16845856923) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 103914654638221) (lf 1144019871287656622) (lf 128108608413863) (lf 105562780467216)) (node (lf 3288653833) (lf 6241787981) (lf 1071986469257216176) (lf 136352327729216))) (node (node (lf 1677795335) (lf 4026966066) (lf 47834259308566) (lf 69826438225983)) (node (lf 47830433718291) (lf 68723570810925) (lf 140202833862871) (lf 3277119)) (node (lf 53330676293657) (lf 5167947781) (lf 8121032805) (lf 136349643374616)) (node (lf 4094042157) (lf 7449731143) (lf 2056439) (lf 125359358771296))) (node (node (lf 86321394720901) (lf 30239925518358) (lf 136903762043033) (lf 3195139)) (node (lf 118209782145159) (lf 139101174472861) (lf 123709958062240) (lf 3162451)) (node (lf 3557138469) (lf 5839118407) (lf 15906676909) (lf 1572928)) (node (lf 3288719399) (lf 1712209) (lf 16980549813) (lf 3288719399)))) (node (node (node (lf 306264566675865605) (lf 3288719377) (lf 6107586579) (lf 8389615707)) (node (lf 1812127763) (lf 136351657132184) (lf 68725718605909) (lf 3211553)) (node (lf 120407060603027) (lf 11732696719620923932718) (lf 9003074085041039229124) (lf 3309935)) (node (lf 6912663591) (lf 57179973926920) (lf 16040714415) (lf 117659958689846))) (node (node (lf 4765048839) (lf 3959873587) (lf 119311307415701) (lf 68727664902236)) (node (lf 117108525703317) (lf 35738222026781) (lf 69825498701915) (lf 3326251)) (node (lf 846764701413228684) (lf 35738356162593) (lf 9076870068535266394278) (lf 138548129792016)) (node (lf 57177826181128) (lf 7315628109) (lf 1007715) (lf 123159530176596))) (node (node (lf 1677860873) (lf 12148170917) (lf 119311441649815) (lf 69826371108926)) (node (lf 47832446984211) (lf 95509714830349899919622172) (lf 1144037465621479630) (lf 3293509)) (node (lf 10625756967207516209168) (lf 55531042086981) (lf 15638257893) (lf 98966515908636)) (node (lf 7315365933) (lf 7449731087) (lf 2056419) (lf 139653010145376))) (node (node (lf 918828891648401540) (lf 12819292311) (lf 136904298930329) (lf 3260675)) (node (lf 1253401) (lf 139100905906333) (lf 1859683) (lf 3342685)) (node (lf 6778298373) (lf 6912794631) (lf 139104127590605) (lf 1867876)) (node (lf 3154436111) (lf 53331750395921) (lf 17114800375) (lf 3154436111)))) (node (node (node (lf 11074117765) (lf 106114751783057) (lf 14295916691) (lf 8255135803)) (node (lf 10134659219) (lf 4094124083) (lf 68725987057749) (lf 3195173)) (node (lf 119859250954395) (lf 140200686117051) (lf 1892455) (lf 3219847)) (node (lf 10847144912193109417990) (lf 745551) (lf 1144045712428351662) (lf 136351656640566))) (node (node (lf 13355786375) (lf 12550840499) (lf 9002984002601856041108) (lf 139105000128748)) (node (lf 117108525670533) (lf 68723570860061) (lf 69825364451415) (lf 3326257)) (node (lf 18143888220177) (lf 35738289045536) (lf 9076870067985174806694) (lf 98966247473176)) (node (lf 483375) (lf 13758931085) (lf 811059) (lf 138552693194836))) (node (node (lf 84122371432583) (lf 103915996881045) (lf 9076770979996205891734) (lf 1148555360443678942)) (node (lf 10256777044238889312262) (lf 103916399665309) (lf 53332555735073) (lf 3162443)) (node (lf 106113677893777) (lf 117111747289221) (lf 136355080093924) (lf 117658213859356)) (node (lf 15906250925) (lf 16040730831) (lf 1728691) (lf 139653278580836))) (node (node (lf 95667176464518) (lf 12953510069) (lf 6376104027) (lf 3350935)) (node (lf 1677901832) (lf 9298023808193998979228) (lf 15436906723) (lf 3162467)) (node (lf 125906229502117) (lf 127008023109831) (lf 1135037413527748780) (lf 2080894)) (node (lf 4058562945784431820814) (lf 123709085573265) (lf 17114783975) (lf 4058562945784431820814))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 15101206673) (lf 16577650871)) (node (lf 114910844559501) (lf 16711606425) (lf 14967070875) (lf 3277079)) (node (lf 10805780629) (lf 69823350956087) (lf 59930162274341) (lf 3195245)) (node (lf 125355869642884) (lf 126457663250566) (lf 1648378493358686254) (lf 123157382692916))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 1744981) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 68725718556749) (lf 3260711)) (node (lf 51131384602653) (lf 140200551833775) (lf 495453140528414758) (lf 1179664)) (node (lf 126455515504774) (lf 14631420108) (lf 15906709681) (lf 123158187999296))) (node (node (lf 13356032135) (lf 1482805) (lf 52232641372183) (lf 139104597409980)) (node (lf 7822230220957885309060) (lf 68723839311917) (lf 123710025195735) (lf 3326269)) (node (lf 53330676293661) (lf 1613893) (lf 8121032807) (lf 123155503644696)) (node (lf 12483674284) (lf 6376005711) (lf 2007267) (lf 136353804124246))) (node (node (lf 83572548509828) (lf 34638307581975) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 118207768879239) (lf 139101174472885) (lf 123709622460577) (lf 3342667)) (node (lf 123708011454609) (lf 125358017388676) (lf 1639378441399271468) (lf 139648446742556)) (node (lf 15906349229) (lf 16040845519) (lf 16712114357) (lf 139654889193596)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 5704933395) (lf 1121531563521933528)) (node (lf 7674638256168252850316) (lf 16711688345) (lf 53332555817045) (lf 3293467)) (node (lf 1269787) (lf 11732417495893935570990) (lf 486445941139210276) (lf 3211631)) (node (lf 3154436103) (lf 5436383241) (lf 16040911023) (lf 139650057355316))) (node (node (lf 4764803079) (lf 3691421747) (lf 5704925252) (lf 2072701)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 6936696433977169445004) (lf 1581121) (lf 127008828350631) (lf 117657408552976)) (node (lf 3288637449) (lf 7315529805) (lf 130857723101360) (lf 138551351017536))) (node (node (lf 73735) (lf 3557179428) (lf 51682885550102) (lf 69827176546398)) (node (lf 30238247673863) (lf 68723570810909) (lf 140202833862863) (lf 3309887)) (node (lf 53330676293649) (lf 6778691653) (lf 8121032805) (lf 138548666662936)) (node (lf 7315267629) (lf 5302181903) (lf 2023651) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 34088551759894) (lf 136904298930389) (lf 3219847)) (node (lf 819738705199775878) (lf 103915996946589) (lf 123709957996704) (lf 3178845)) (node (lf 6778363941) (lf 6912860231) (lf 16980484301) (lf 1736788)) (node (lf 4228259887) (lf 6510223439) (lf 16443547861) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 4362477613) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 3422740499) (lf 136352328237208) (lf 51133398294557) (lf 3293473)) (node (lf 120409073885339) (lf 11732696719620923899950) (lf 9003074085041039229092) (lf 3342703)) (node (lf 6912532487) (lf 57179973910536) (lf 140203773452495) (lf 123157516910646))) (node (node (lf 9597689991) (lf 3691405331) (lf 1098997070630109380) (lf 68727664902204)) (node (lf 117108257235077) (lf 68723839311931) (lf 53332690001999) (lf 3178801)) (node (lf 846763051944411276) (lf 35738221944865) (lf 8781695141208057757862) (lf 139647641436176)) (node (lf 57177826164744) (lf 14027432133) (lf 1007699) (lf 125358553464916))) (node (node (lf 1677860873) (lf 12685058213) (lf 9076798002144061571270) (lf 572024230268092478)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 1843297) (lf 3342661)) (node (lf 88521223381137) (lf 55531042021381) (lf 136904835916005) (lf 100066027552796)) (node (lf 11879686309) (lf 4058707078566841466894) (lf 2056403) (lf 126459138850916))) (node (node (lf 918828892453732493) (lf 12282290327) (lf 1008925627905638552) (lf 3293443)) (node (lf 18143619768329) (lf 7084401006900703232156) (lf 6913040483) (lf 3211615)) (node (lf 55528894275589) (lf 56630687948871) (lf 139104127590573) (lf 1884262)) (node (lf 7449468967) (lf 6510223377) (lf 16712130791) (lf 7449468967)))) (node (node (node (lf 13221601413) (lf 12953460911) (lf 14698602707) (lf 13946306041455445753914)) (node (lf 10403111059) (lf 8254890043) (lf 53332555767837) (lf 3309861)) (node (lf 119859250946194) (lf 106115691372719) (lf 61029808365639) (lf 3277179)) (node (lf 127005875364007) (lf 181425459019852) (lf 16040960209) (lf 138550679928886))) (node (node (lf 10134610055) (lf 12148170899) (lf 1098995421161226388) (lf 1139548161054703804)) (node (lf 117110136348821) (lf 35738221977645) (lf 69825364418639) (lf 3309875)) (node (lf 35736342732825) (lf 35738154827808) (lf 1908841) (lf 100065759117336)) (node (lf 163831125229612) (lf 15906480269) (lf 679987) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 1148555360443678910)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 53332622934096) (lf 3195211)) (node (lf 123705863938193) (lf 125907840311429) (lf 1941613) (lf 123155772080156)) (node (lf 12684992677) (lf 14027448463) (lf 9224480056518695862450) (lf 136354877866086))) (node (node (lf 113261375774854) (lf 12282405017) (lf 8255152219) (lf 3178765)) (node (lf 17593863946248) (lf 1564735) (lf 1876069) (lf 3228003)) (node (lf 125905692565637) (lf 118211393151111) (lf 1957999) (lf 100067638165556)) (node (lf 11879702695) (lf 14027448465) (lf 17114783959) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x194a3f4c3710891 0x102c22547eb8c26 0x18d42db842a8fdb 0xc7419181c68fdf) (w 0x1fc62db8652863b 0x190a03ac3bd00e9 0x932321c6470b8a 0xdc42274647845e)) (q (w 0x197c105827a8fe7 0xb8417a81c7064e 0x63413447f58c86 0x19cc35781bf061a) (w 0x3ea3fbc0050ce2 0x175c32e47f981a6 0x8c1b347fb8ba2 0x18f421b843b0ad2))) (q (q (w 0x1ff620d85eb0c46 0x4c409c82a5023d 0x20062dc826a8fff 0x10e2401c5bf0895) (w 0x10ea21cc4410b92 0x11062f5863d0bae 0x18f2402c22f04d5 0x20262f588078c42)) (q (w 0x117a405c40b0859 0x93222cc4590ba2 0x1c4c353445f8582 0x201e2f088068d4f) (w 0x20363de85690f6d 0x1492407c5cd0c79 0x1884320481189ee 0x205605c843a9027)))) (q (q (q (w 0x1ec43d485691011 0x1b7a40bc7a30f5e 0x5943b948198e3a 0x20762f688129037) (w 0x1794307481f85ce 0x208e0b2876c9043 0x193a412c5bb0a19 0x20a622488278b6e)) (q (w 0x2052415c6210c7d 0xc1c32948158be6 0x20be0ac8752905b 0x1da2418c68301b1) (w 0x1a0c06d40b38166 0x20d603981349067 0x190a41bc22f049d 0x19e434448398ad2))) (q (q (w 0x17842f587ba8cf3 0x1acc37d86e48d13 0x71a41dc1bf073e 0x2bc006483d8b26) (w 0xf3c1ea8828907f 0x17b41738640879f 0x20a6158864087ab 0x1ad60df867d0d69)) (q (w 0x1432420c4190875 0x17b432048438b7a 0x18940e3484585e6 0x1a1638c8684908f) (w 0x1a2a424c5eb0875 0x212e06c868b8cfa 0x190a426c5c90c81 0xc940e3484f8ade))))) (q (q (q (q (w 0x214e24e874e90a3 0x21563c381650f01 0x190a42bc15b0ee5 0x102c21748598abe) (w 0x21760ad810c90b7 0x123242fc6190ca5 0x16fc21748618c46 0x1ace35981be90c7)) (q (w 0x1fd42e5c5cb0c79 0x108c08a848c8feb 0x39c071800c90cb 0x394070800c90cf) (w 0x1294167863881cb 0x20fe060883e90d3 0x32435c17304a1 0xcfa436c0b70156))) (q (q (w 0x1c9a437c2110276 0x184c31c48718432 0x1d0c146878290e7 0x1cf4140873e90eb) (w 0xa1c146877e90ef 0xa1c3c9487790ee 0xc1c19e48798e86 0x21f6183826890f7)) (q (w 0x177a43fc2c310e5 0x16fc12648818c56 0x221604e800c9107 0x221e1cf88190e1d) (w 0x16e441648898b0e 0x223625c887d1117 0x16c2447c6210cb9 0x224e0d2889183fe)))) (q (q (q (w 0x19c244ac0590e45 0xbc40e348978e32 0x226e0b981b09133 0x1b8244cc2df1131) (w 0x225e1cf8005112e 0x14336866f1061 0x20c6117824a8cdf 0x112244ec5b50a15)) (q (w 0x15d428b489f8972 0x228e11782689143 0x71a452c0710115 0x1432170c2e105ea) (w 0x19f433d48a782e6 0x8fe11f80a68cf7 0x10ac33ec5bb0a11 0x22ae12085de9153))) (q (q (w 0x194a456c5870ca1 0x1122457c2ff0c22 0xc1c45148b18816 0x22d631185de9167) (w 0x16aa45bc49f0859 0xfb42d848b98abe 0x22f62b783a69177 0xd3c3d448bf8c46)) (q (w 0x230e2b585149183 0x16ac1ec8573074d 0x81c0d248c58b62 0x16c40ee85a8918f) (w 0x114c2e2860e9193 0x183a465c6650cbe 0x71a466c5e508ca 0x7fc0d248cf918a)))))) (q (q (q (q (q (w 0x81c13981a491a3 0x71a465c0471196 0x19740ff88d38c52 0xf641f085b11192) (w 0x11c2fb88cb070a 0xcfa465c5310a5a 0x235e0a688d58586 0xa1414087a50f0a)) (q (w 0x22442d88211034a 0x34c227489187b2 0xf642d848d98972 0x7fc46ec38511b7) (w 0x11c14288df834a 0x237e02388de91c3 0x238e2d88211067d 0x1da446b82110b61))) (q (q (w 0xa043b6838507b2 0x14c4470804711be 0x23343b748d78a5a 0x1cec29685f711ae) (w 0x23862a881b291af 0x18d2472c34f0855 0x157c31a48e78c26 0x18d2475c51711d3)) (q (w 0x16dc21648b99172 0x23be161864691db 0x6fa478c2c30c71 0x19c433986af8d5e) (w 0x19c400248f3800a 0x178c47546718ce6 0x19ce0b581730fba 0x145247ac5bf0859)))) (q (q (q (w 0x19cc12748f78bc6 0x14bc29688ed11ea 0x19ce46b88cb093a 0x14b402388910709) (w 0x1cec24e880b0a62 0xd3c218489191ae 0x22e60ff88b891f3 0x15b41d3862b038d)) (q (w 0x23ee2d885ab0772 0xab4010801d026d 0x23ec0eb81c70306 0xa1413887590bbe) (w 0x114445c85e3034a 0x17dc2f1860f11d6 0x14bc298852d008e 0x23e43d448eb86fa))) (q (q (w 0x22e414281a491f7 0x14b402388eb11f6 0xb0c15882470a62 0x12743098639059e) (w 0x19ce44888d70ce6 0xd12448c8f5049d 0x29a45cc20703fe 0x3431688eb8916)) (q (w 0x95412d81810bbe 0x6943b488f5838a 0x40247ec5e30c5e 0xee42be48ff829a) (w 0x7fc2bec5ab0b62 0xe4a480c1a50382 0xa0448049038aa2 0x16c48149018f12))))) (q (q (q (q (w 0x2404482c34f1207 0x70c31649018c5e 0xd942ef81830746 0x23f401282710502) (w 0x18d42af85170a2a 0x1fba316c62f0c26 0x145c28c855f068e 0xa040d288f511fb)) (q (w 0x109c317862d0f1e 0xa043b4462d893a 0x114422a862c91eb 0x135c2fb860f08ee) (w 0x19cc48084270a5e 0x14c439d88cb11ae 0x178c1b580470a5a 0x14b4023836b1202))) (q (q (w 0x19cc39d88d70a62 0x19ce1a783928c5b 0xd9246bc2b10c71 0x107c4404901876e) (w 0x24260128182920f 0x1e62485c6b50e2d 0xecc31a490d869e 0x244602d81b4921f)) (q (w 0x18d2489c3bb06c9 0x16e412649158c22 0x23c647882c3122f 0x18d248cc5bd04d1) (w 0x142248dc42d0b6e 0x16c1c9491d8b6a 0x1b86370839e923f 0x248617782dd038d)))) (q (q (q (w 0x10ac491c5b70c71 0x249e24f8430924b 0x93a494c5690a2d 0x28c122492b90c6) (w 0x24b62bb8516848b 0x190a497c22d10f9 0x71c2bd88c503b2 0x177c3118625074e)) (q (w 0x17dc2f082710af7 0xdf429785310a5a 0x11443074931833e 0x183a49ac5e11267) (w 0x24d449849378bc2 0x1232498c52d0bee 0x6940e2828b048a 0x1d62122c623008e))) (q (q (w 0x190249ac14d0282 0x177c122829104a6 0x16ac2b783a70c46 0xdf429885f708a6) (w 0x11c0d281ff0bc2 0x916296852f1262 0x183a129c5b90ca5 0x178429685f7048a)) (q (w 0x14b42fb85e11266 0x114e24d842a848b 0x19a633586690009 0x91631682450ef5) (w 0x1132335c49f09c1 0x1274405493181a6 0x24e6064844e9267 0x1dea49dc0cf01fd))))))) (q (q (q (q (q (q (w 0x188432f462d8c5a 0x24fe24f8756927b 0x183a4a0c2850ed5 0x91431685e108ee) (w 0x14b426b85f7084e 0x1e8c23288de848b 0xe9c49788b491bf 0x1efc3c985ab0ade)) (q (w 0x236c1c288cd08a2 0x14bc29880470316 0x17dc2f0860f048a 0x110c46e492f8a5a) (w 0x24f449788de9287 0x14c410381ff033e 0x14b42fb860f048a 0xc0c48548df8bc2))) (q (q (w 0x193c32981fb0b0e 0x14b40238942925f 0x14c08049438a62 0x1dd42a8889a928b) (w 0x62c2d485690ed2 0x110c1c283d90422 0x237c0d28281008e 0x250c298852d008e)) (q (w 0xdf4228857a9287 0x14c429684d708ee 0x11c0d282710a5e 0x9c4232877084e3) (w 0x17dc30788df1286 0x9b2138c5e10a5a 0x119446e4451845e 0x2382297c5e10c1e)))) (q (q (q (w 0x16ac406857b82e6 0x2344297878300b6 0x17dc138828b050a 0x14c429680470316) (w 0x91631782450e76 0x3fa138c3610a31 0x1bc047452f80b6 0x23862dc863891bf)) (q (w 0x1c6c3464943849a 0x251e113808e8d1b 0x1d824a4c05b0201 0x4dc3a9494b90d6) (w 0x15ee02d857a929b 0x253e20e82430bbd 0x18b24a8c4b909c1 0x1c142b34245848a))) (q (q (w 0x254e2f0877a8c5b 0x183a4aac2870489 0x91429685f708da 0x14c4296889292af) (w 0x255c1c283d912aa 0x932449c953008e 0x11b43b84953859e 0x2566416876c92af)) (q (w 0x7ec4adc90b0b0d 0x106422d495d8792 0xab415585de92bf 0xe7c40c86f692c3) (w 0xbe2262c4c51033 0x86419f4963854a 0x259e167875892cb 0xbee17d81c305f9))))) (q (q (q (q (w 0x208217ec0470349 0x178c2be496988e6 0x11b446e457d8c1e 0x7fc023862f0afa) (w 0x9144aa82fd0382 0x224c2fb852d0a62 0xbf609d84ee848b 0x10f2296c8cb0ef9)) (q (w 0x4fc19f457d8832 0x93c2de850a9127 0x2376254880a9197 0x14e24aac4a90859) (w 0x25ae2fb855709f6 0x25b618d831f038d 0x25be004800701e1 0x115a4b8c599038d))) (q (q (w 0x131c22b49738996 0x3ac0064975883e 0xc84266866092ef 0xba40e349798c0e) (w 0x160c41d42d985b2 0x16ec294497b8b02 0x25fe27d853492fb 0x13c24c0c55b0f31)) (q (w 0x132c278498387f6 0x1004279498587f6 0x262626384ec930f 0x14a24c5c97d0899) (w 0x118c4af498d86d6 0x9e402181a4931f 0x15a431f4279840e 0x264e1b8844c9323)))) (q (q (q (w 0x14f44cac5d50cbd 0x162c32e49978bfa 0xee61dc84f29333 0x14e233dc67b0009) (w 0x266e27d85550c06 0x14aa4cec059072d 0xc9c428499f86e2 0x268627b852690a3)) (q (w 0x268e004800701e5 0x14a24d2c01d0271 0x26a61b889a789ee 0x197a4d5c6110c89) (w 0x18442ef49ad91a6 0xbac16d81c6935f 0x26ce27d85329363 0x1d5a4dac6130ca1))) (q (q (w 0x234a4dbc79f0592 0x26e633286610b26 0x26ee3f082c90ec5 0x18f44dec5d50a35) (w 0x198c2e68664937f 0x19960f081868cc7 0x7c03a401d803a 0x23362fc88cc80eb)) (q (w 0x24b2450c5e91141 0x17bc138492d8bd2 0x26a62a189a884e3 0xf3a4dfc5e9137d) (w 0x18843fa43cf897e 0x19de33b80048feb 0x12336c66d0009 0x1aac0df40058cea)))))) (q (q (q (q (q (w 0x1aae35681be8ceb 0x8e20dfc6b1037d 0x1b741cf42398d7e 0x1ac636f839e8d5b) (w 0xe7a35fc6e3073d 0x1b9c1cf46dd8dca 0x105e3768416873f 0x13e236fc6ff09f1)) (q (w 0x1c0427c46e38e06 0x13e637e84f88dcb 0x187a373c71f0c3d 0x1c6c364461f8e42) (w 0x19d638d86748d93 0x105a356c71b0d59 0x1c6c27c44178e36 0x1a0638e868089f3))) (q (q (w 0x1c1a34ec71d0d39 0x1c7433646ed8e3a 0x1aae38e86aa8cdb 0x1a92358c71d0d61) (w 0x1c6436f46a58e32 0x1638980048dbf 0x1afa0dfc713037d 0x1bec34746bf8e26)) (q (w 0x1a5e37d86968d1f 0x1baa36ac6fb0da9 0x1bec37946eb8df6 0x1be637d86f88de7) (w 0x1b7233bc6fb0ced 0x1b4c36846dd8df6 0x1a8636986a08da3 0x1aa2348c6d30d21)))) (q (q (q (w 0x1b4c36346a98da6 0x1a6636986988d8f 0x1ff235ec6d30d79 0x18043fa46d38746) (w 0x1bf60b988ca8df7 0x1bfe3fd8591074d 0x92a380c1730a1d 0xe9a381c1731086)) (q (w 0x15bc37f8707899e 0x17ac21d84410836 0xb0416187648dff 0x8cc11888f28e27) (w 0x94412681710e33 0x1c7630285388e37 0x16a62b584010b51 0x1902383c4c90e0d))) (q (q (w 0xb0419f471f83ce 0x73c1d9883a8e43 0x1e2a3fac50b0a1a 0x83c19447fd86e2) (w 0x232e310888f0cc2 0x113c20983730ce1 0xd3c3ee49c18896 0x27162a687989387)) (q (w 0x133c4e3c3fb09d1 0x272e2a687889393 0x2224e6c347087d 0x18d24e7c201041a) (w 0x225a4e8c50b0b6a 0x9324e9c40f081a 0x774423486390c6 0x23ca0eec6430c82))))) (q (q (q (q (w 0x1982423c191032e 0x32c33849d58c42 0x217e25a885e93af 0x4424ecc26701f9) (w 0x175c22e4095812a 0x3f40d6826e8223 0x27760ca89a093b7 0x1a1a4efc0cb112d)) (q (w 0x10c206fc0df000a 0x103421646878766 0x144025867a93c3 0x8d4065826a93c7) (w 0x64c0c686b50cf6 0x6dc0da817502de 0x279e11b826a93cb 0x278c4f249e98196))) (q (q (w 0x123c21549e393d2 0x27ae13e876a93cb 0x123c4f6c4b509c1 0x27c62ff89d493df) (w 0xc4e18981bd062d 0xc5e3b583210ef9 0x9aa4f9c4d1074d 0x189432049f58b7e)) (q (w 0x27e60df86c493ef 0x124c4f642d785ae 0x1e61de807893db 0xeec12f802506cd) (w 0x1904321843f0bb2 0x27ee20c85ed017e 0x9a24fec1950a51 0xd3c1cb49ff8b72)))) (q (q (q (w 0x9b2501c05b1403 0x5043a94a058326 0x28264f5876c940f 0x9b44ebc0cf13ad) (w 0x282c13180fc9417 0xb4a131c1b302ea 0xa7c505c6750d82 0x18e414d8a0a941b)) (q (w 0x9a2476c9db11da 0x6bc0d486af04c6 0x16e42da86170a16 0x276e0df86cc84c7) (w 0x283e14d8315862a 0x283631d8a0d0c69 0x28461de801f06cd 0x17cc05f8139087e))) (q (q (w 0x18e430a84c49427 0x185c31c4a1590e6 0x199a50cc2bd142f 0x3b44bb4a1b8bfe) (w 0x7bc0f8865092ef 0x7bc0f88654943b 0x1c144f086ac943f 0x13841d783c70ace)) (q (w 0x15c441549e189ca 0x19442bf85ae9443 0x289635886e89447 0xa5a513c0550201) (w 0x6ca514c25f0476 0x28ae02580ff0062 0x86c2b386ed0d71 0x28be0e783af145b)))))))) (q (q (q (q (q (q (q (w 0x28bc518c34f1151 0x136c0a5814d143e 0x20ac4e184309467 0x280c5198a310abe) (w 0x5343b682e70bda 0x1ab43164a338ef6 0x28c40e789e08c5b 0x27ec3b749e19466)) (q (w 0x284a4fdca0705ce 0x1e8c49a841905e6 0x28c60a6813b13f6 0x2872519c1cf0c59) (w 0x27fe0f781ed13fe 0x28d610d86750d6d 0x27864f08a310ef5 0x159a518c30b04d1))) (q (q (w 0x6bc0804a37839e 0x28c611a8a309473 0x9b251dc67b0dad 0x19b251ec0ff035a) (w 0x27844a44a3f86a6 0x29062de852893c3 0x158410d86bd073d 0x12ec31a8a1d039a)) (q (w 0x290e3098873096a 0x9ba522c14d1411 0x23b4523c1ef03da 0x1ae40f6821a91db) (w 0xd5c283866d0366 0x3dc06580cf0862 0x291448d81cf11da 0x52c0a68141048e)))) (q (q (q (w 0x33c00a867091db 0x1a4280850301ee 0xa7434085c104d6 0x28d44f486b90d76) (w 0x14060e78a0f0436 0x33c00281750365 0x27a413786c501ee 0x6f40f781ed05a6)) (q (w 0x285430a84810a02 0x140e0e78561098a 0x6a435dc1ef04d1 0x27440e685b904c6) (w 0x105a131c63b0c6a 0x18e42808a0f13d2 0x86c51a86b70c2e 0x1b0a20bc561039e))) (q (q (w 0x18e40ba82d30ce2 0x3dc06785b90366 0x7b44f4826f04d2 0x105c35bc1bd03de) (w 0x98c0e78503073a 0x52c4768a43148a 0x98e1238141029a 0x158c20bc1cd0c75)) (q (w 0x15841aa88a88a07 0x23b615b8a168d87 0x15841d5891d0c69 0x27841318948923b) (w 0x287c14d8a3484c7 0x1ada4e8c8730fd6 0x28fc28646b78a06 0x105413481a90326))))) (q (q (q (q (w 0x14043588a0f0b76 0x185c11a83ef0c72 0x86c5068a350d72 0x5340a085030d6e) (w 0x2744522891d0296 0x138426f814d0296 0x91c4f0850304c6 0x1056019852884c7)) (q (w 0x1406331858b0fc1 0x1d92281c4f70a15 0x105235bc2e705ca 0x28bc28544158062) (w 0x28f452381af0b7a 0xbfc134491d81fe 0x27862c585b093a3 0x6ca50ac4f70a11))) (q (q (w 0x1e8251fc19d00b6 0x290e3cf8791103e 0x29261d883b50a1d 0x161c0dd830f0ca1) (w 0x1af438a8a1d0436 0xe7c36e85b50d9a 0x28cc281850b0d7e 0x11f426c8a391492)) (q (w 0x292e26c8a270976 0x28b2526c27d0ed9 0x1aa451f4a2d839e 0x193c1e485870e2e) (w 0x28ac281850b0b6a 0x138c50f8a2f1472 0x33c065866c947f 0x86c07f86b9149f)))) (q (q (q (w 0x29460e581af02ea 0x16f44a289df1479 0x28ac5248a330a16 0x136423e84bb1472) (w 0x293c0d780fc93bf 0x72c0ba821b0d72 0x9b40d680fc947b 0x3dc13381b294a7)) (q (w 0x16f42da865314a6 0x28f45248a2d0a16 0x161a516c9ff0296 0x19c432787110792) (w 0x28ac06585b5128a 0x294448e85030a16 0x2822388c9ff145e 0x247613184d9145a))) (q (q (w 0x28fa4efc9df1495 0x1902388c4e30e22 0x1c42515c25f0bb2 0x247413189df144e) (w 0x24761da8a328e23 0x22b24efc14d1471 0x20ec35883030e1e 0x292428585030b6a)) (q (w 0x11f425d891d13be 0x1c4410b821304c6 0x28b635a870c915b 0xc0c42f4a2f946e) (w 0x24ba48eca2f123a 0x247428585030b6a 0x16d4517850a923b 0xf2432a864f0606)))))) (q (q (q (q (q (w 0x138c4ef83ad123a 0x84c0a68263115a 0x194a388c711042e 0x9b2456c3030c36) (w 0x86c11a86b9149e 0x17b4515491d946a 0x28ae2c5866293bf 0xb9c519c8130ef9)) (q (w 0x1c443b6877b0bda 0x28de17987528e23 0x252251cc419087d 0x1c463888a3d829a) (w 0xe5251fc261052d 0xf243274a4b80b6 0x18da527c4bb09c6 0xcea528c563039a))) (q (q (w 0x141c1cb4a558606 0x16e436282d30c6e 0x27a413480cf000a 0x24740de81ef148e) (w 0x91c0a584dd148a 0x6a40d781cb094a 0x23fc0d7810102ea 0x9400642d3835e)) (q (w 0x143e319850e8d8b 0x294247fca451291 0x5244ec563113a 0x1a04336806906a6) (w 0x6cc0f6821b0d72 0x5607b80cb019e 0x291c51a823514a5 0x25240a5889d002a)))) (q (q (q (w 0x12941698a3d11fe 0x5613187110942 0x24ea034c19f04f5 0x543ba40f78096) (w 0x98e0288676802b 0x199a169c1cf082d 0x1440db44178b16 0x6ac136468182ea)) (q (w 0x1c4610f81c68d73 0x1dbc20c80bf087d 0x16c5038397068e 0x17cc3b7489d89ba) (w 0x1db244ec949113a 0xbfc32948ff829a 0x1adc3be8345123b 0x184431287111277))) (q (q (w 0x1adc32188450ae2 0x184449d4a078276 0x281c39282290c82 0x50435b877b1026) (w 0x1dec2f6813b0296 0x136444e849d11fe 0x32422c489d9292 0x9ec02384609277)) (q (w 0xeac1d788a8940f 0x187450786389153 0x1b6c35886ab13c6 0xe5c1f7837b0db2) (w 0x283428385610726 0x5040ca818d0326 0x6dc0b781b5029a 0x187612389eb00b6))))) (q (q (q (q (w 0x148c2c3829b1215 0xfbc327865303f6 0x141c1c9839709b6 0x187443986130c6a) (w 0x16c0db816f036a 0x1d9420c8a128c3b 0x50435b89fb0f7a 0x252447f861d0276)) (q (w 0x225a30ec015113a 0x103c45483ef006a 0x10ac5018393081a 0x5d41a7805b036a) (w 0x194a35bc05b036e 0x141c21846db8976 0x5435b861c9217 0x186c3284015913a))) (q (q (w 0x17b41788a208c3b 0x227611081c68d6f 0x278e064818b04f5 0x1fba00ac0150ee9) (w 0x15924fdc3ab075e 0x754506c6dd0e16 0x29162a787749443 0x52523c3af1075)) (q (w 0xadc52a4015948a 0x84c10b86b294a3 0x163c0cf853494a7 0x1de400a877094ab) (w 0x295e18c833a802b 0x116a52cc6cd0631 0x25dc22d4a5b88f6 0x214433049778c0e)))) (q (q (q (w 0x1aca52ec6210d6e 0xc0c1848a5f858a 0x298e456883a94c3 0x1912532c40d0855) (w 0x19dc5294a678c4a 0x222e445826a94d3 0x26b2535c31d1371 0x26b6112821f063a)) (q (w 0x6ca536c3530725 0xf342944a6f832a 0x65427b854513ba 0x29ce204842a94e3) (w 0x116253ac57f0c9d 0xe9a53bc0c906d6 0x2bc21d4a798b1a 0x29f618387ea94f7))) (q (q (w 0x116c22b804501dd 0x2a06140876a94ff 0x6d2541c3470725 0x12d436e4a85831e) (w 0x12d43704a878976 0xfbc2714a898976 0x279620689e49517 0x1392546c23504d1)) (q (w 0x21f2547c49b07e6 0x188c1d34a918b72 0x1064232843a9527 0x2a5e179884e952b) (w 0x139254cc3e30ccd 0x129427043f587ea 0x1c4611287109537 0x32454ec36b08c1))))))) (q (q (q (q (q (q (w 0x2a8624e879e953f 0x544a4828b11fd 0x222e183888a802b 0x14e4299820b0349) (w 0x2a96309864e9547 0x197a553c0710271 0x15bc4044aa98b26 0x742ee825e9557)) (q (w 0x2ab62fa860e803b 0x138a2d1c5a31359 0x2abe1f783910796 0x115a46bc61111ad) (w 0xeec1b34ab186d6 0x15841aa87ee9567 0x2ad60cd826c8fdf 0x1acc357867713ae))) (q (q (w 0xf241e28524956f 0x2aee26884569573 0x16d4333857f0a4d 0x14d255ec6390c22) (w 0x1924299852d8a5a 0xb0c31b4abf8bea 0x2b0e1f183869583 0x1592562c09f023d)) (q (w 0x2b2633a8ac78e0a 0x52c565c3f709c5 0x2b3e183833a959b 0xcae19581c50659) (w 0x24f2196c5e50879 0x12c4224443d8c02 0x2b4e2b4863c95a3 0x2b5e3118ad58bd2)))) (q (q (q (w 0x2b662fe858b1359 0x142256dc401074d 0x3a422d4add8abe 0x2b862b8864295bf) (w 0x2b8e22d83e1070d 0x145a572c97d0fd1 0x14d2573c56d02fa 0x145a122c533048a)) (q (w 0x13ec47b4ae989f6 0x106422e4aeb8aae 0x2bbe0d1896a95db 0x17dc2ab84fb0489) (w 0x334068867a95e3 0x1b841cf89c115e7 0xf3e1e783d69383 0x21021ebc34f0a19))) (q (q (w 0x7fc0d34af588c6 0x2be60768aec95ef 0x2bee16382d3067d 0x2bf623e84810859) (w 0x2bfe2f184fb0bbd 0x2c0621b80230875 0x5040804b038bca 0x2c1e0b284ec960b)) (q (w 0x2052584c14d01f5 0x101c277481588e2 0x105e2fe84169617 0xe9a4ccc5fd1331) (w 0x133c3314b0d87f6 0x2642588c591161f 0x180c22e49918bd2 0x2c5617686429627))))) (q (q (q (q (w 0x43258bc513087d 0x5e0588139002e 0x117258cc3fd09e1 0x116a58dc45b07c2) (w 0x135258ec5f908ca 0x183a58fc45d07c2 0x134c58e4b218bee 0x2c962c886629647)) (q (w 0x1982593c2190679 0x183a156c2ad054e 0x2c82594c5f70ab2 0x156c3074b218aae) (w 0x115c022845a9657 0xdfe1bf8458965b 0x17e420c84651659 0x17842fc860e965f))) (q (q (w 0x17e4234860e9663 0x2cce2c58abe8c1f 0x18fc59ac2570a2d 0x15a42b78366966f) (w 0x22360ca888c9673 0x10ea59dc4b914f9 0x213259ec5eb016a 0x175c320484d8bae)) (q (w 0x17342eb8b2c967f 0xee61dc86429683 0x254a5a1c13f0675 0x13342744b45845e) (w 0x2d2620e843a968f 0x16ba5a5c56914cd 0x39c1bf42018402 0x21825a6c4cb06ff)))) (q (q (q (w 0x1240864861898e 0xc1c19c4b4f8192 0x1324313848c96a3 0xf6c1ee8662891b) (w 0x2d562eb863c96a7 0x2cb25abc30704d5 0x2d454a4b59883e 0x1c40494b5b8bca)) (q (w 0x20e25afc40516bb 0xbcc4c84b6185e6 0x51c19d4b638c42 0x2d9e1c3845696cb) (w 0x210605c84671081 0x2b4a5b4c41f08b5 0x10da569c5e90c42 0xe8c26a4b6b8bd6))) (q (q (w 0x257e303895e96db 0x6725b7c3b70b59 0x15b428b4b718d4a 0x2dd6161833a96e7) (w 0x4c25bbc80304d9 0x17f42994b7980e2 0x14dc301838496f7 0x11f41cf4b7d8a6a)) (q (w 0x18144554b7f876a 0xc2c186883a9157 0x208623788209703 0x145c47b81df1211) (w 0x15a441c863d0baa 0x2e1617987589707 0x1cea5c3c14f0e4d 0xb845334b89829a)))))) (q (q (q (q (q (w 0x12744924a67838e 0x218620f88609717 0x71a21ec8510879 0x190431e81e70546) (w 0x1c6638c824c971b 0x2aee2ff841f1575 0x18e25c7c61310d1 0x15e428d4b91859a)) (q (w 0x281606b8a049727 0x18ea5cac6b30cee 0xb341258b9783a6 0x7040e282f89733) (w 0x9b401a844c85f3 0x102c4c94b9b81ae 0x25fe0cf897e973b 0x24b2413c8270895))) (q (q (w 0x17f449e4b9f82fa 0xe425d1c58b1743 0x175c2304ba58766 0x193a5d4c667174f) (w 0x18da5d5c6130972 0x15ac1b24bad8aca 0x14dc1ec8b7c975f 0x2ec609e810096fb)) (q (w 0xe125d9c38909bd 0x5741a24bb587c6 0x21661588858976f 0x26c25dcc5d7087d) (w 0x2cfc21d4bbb8b26 0x13ca59fc5eb08e2 0x18144bf4bbd87b6 0x2efe1f684e292ff)))) (q (q (q (w 0x250a599c5591665 0x941b24bc1893a 0x2f162c5843c9787 0x10042d94bc78ae2) (w 0x101c2784bc98ade 0x118c21d4bcb82c6 0x213a5e6c4190bd6 0x18443304bcf85da)) (q (w 0x28462f78a1097a3 0x2f4e21d81390872 0x2a525eac5ef0875 0x106458e4a958bca) (w 0x21062f98840963b 0x26824d3c541134d 0x17dc12249a18a82 0x2c8e20c8b22848b))) (q (q (w 0x2bfa5a5c5e91695 0x181c57c4aff8bee 0x2de60af8b7895f3 0x29ea5ebc5410a05) (w 0x129c3f74a7b8be6 0x280e2a88a028fdf 0x2b6a52ec60114b9 0x178c5c14bd987f6)) (q (w 0x2f6e0a48b269707 0x196032800700cd 0x19e0628009018d 0x31629b85cf0a75) (w 0x29ea063c54513b9 0x129c3614537883a 0x1b0e1d688a88a77 0x27ea454c55b1705))))) (q (q (q (q (w 0x153c3eb49dd894e 0x5cc41b49fb8a92 0x123c24d839e94f7 0x229e27b88a69707) (w 0x190c4ef85d7162d 0x2fc1798b178c82 0x10fc012818697bb 0x277c32185d703c6)) (q (w 0x17ac05f82f3108a 0x225602d889483c7 0x153438188590e01 0x277e1868ac88e03) (w 0x6ca5efc177049d 0x9b25f0c1970096 0x188c4224be3832a 0x2f961dd8642908b))) (q (q (w 0x3f245dc57f1175 0x2fa60698be780b6 0xdc420980cd0899 0xa6c14e826897d7) (w 0x246648c8526853b 0x14925f6c1f103de 0x2fc627b8bef86e2 0x11241c884091399)) (q (w 0x2fce06980fc939b 0xbc62b882f10c85 0x2fd6266846b1795 0x130a5fbc0cd0895) (w 0x11825fcc6b10dee 0x9b25fdc5ff083e 0x10aa5fec0d5046e 0xe525ffc4a7121e)))) (q (q (q (w 0x22c61b688b1078e 0x5e2600c1cb02f1 0x34c5bb4c038d36 0x1dc425c877c980b) (w 0x1c9c0a28752980f 0x17f44b8853c9813 0x2ef65de84ec92e3 0x302e2ff84cd08c1)) (q (w 0x2daa606c40109dd 0xb1c31c4c0f88c6 0x9a401880da9823 0xf422c4c1384d6) (w 0x20043284c158072 0x12f425f883a982f 0x306e2a683909833 0xe9a60ec2310499))) (q (q (w 0x10fa60fc40307fa 0x1382610c5c70bb6 0x1f1a611c4e3075a 0x1d12612c74d08ce) (w 0x3096612846508e6 0x309e3d9846d0e85 0x14a2614c6bf0de1 0x30946134c2b86ea)) (q (w 0x17dc3f14c278c12 0xc045294c2d8bea 0x2a6a617c33b067e 0x16f42934c31828e) (w 0x5cc1274c3384da 0xa1453d873e986b 0x24f261bc74d0e82 0x17642e5493d9776))))))))) (q (q (q (q (q (q (q (q (w 0x59423584f28b97 0x39c60a810c9777 0x257e074895e982b 0x30e635686ef0959) (w 0xbda61dc34f085d 0x296261ec1c1038a 0x12cc3704a59837e 0x7c42c34c3f896e)) (q (w 0x250e25489429883 0x225a621c8510ccd 0x5cc4484c458692 0x31262aa8534988f) (w 0x14ca625c173036d 0x9a2626c535008e 0x6544514c4f8a42 0x314e0ca81b498a3))) (q (q (w 0x13ca62ac64d04dd 0x17f432f4c5782ce 0x316e1b580c498b3 0x14f413d836b1271) (w 0x8c1b249398c0a 0x9b42df893098bb 0x145c484851498bf 0x318620985c09213)) (q (w 0x112a631c6df0b81 0x34c4454c6581aa 0x19bc226488b8972 0x31a61e3889698cf) (w 0x24c2635c25304d1 0xe12498c0d313ea 0x10646074c6d88d2 0x17ac20c8b00981f)))) (q (q (q (w 0x31c6223826e98df 0x31ce0e881d50a15 0x31d615982bf0d69 0x31de2a281951135) (w 0x31e61188233108d 0x2d9a63dc49d11e1 0x290443e4c7d965a 0xb1c41d4c7f832a)) (q (w 0x320e1a788a69903 0x8dc419c66d1065 0xbfc064827a990b 0x2b961b88ae4990f) (w 0x262e1bc80d71315 0x322630a84950c69 0x29060ca8a4104d1 0x9ba645c4b118d5))) (q (q (w 0x16c0db4c8d832a 0x31fc6388c6a991f 0x18da638c195060e 0x5ac1284c918c26) (w 0x32560b9824a9927 0x60a64bc4090859 0x8c412540218042 0x28c65188a349933)) (q (w 0x326e25d85810c9d 0xd3c64ec49514c9 0x104425e8448993f 0x85c0db4ca186e2) (w 0x28941fc4ca382de 0x5d41ab850c944b 0x65c1bc89a6994b 0x269e4eb80fa86f3))))) (q (q (q (q (w 0x402653c2bb1839 0x16c1cb426384c6 0x32ae0f981b49953 0x32b635781930ce1) (w 0x32be30a847d0c69 0x32c630b82bb0c6d 0x1aca659c2ff0675 0x2ffa65ac3090606)) (q (w 0x6c21c4cb78816 0x32ee1e6839e9973 0x9ba65ec603131d 0x8643904cbf8316) (w 0x33062da85268e43 0x2b92661c0590729 0x12841fa4cc5832a 0x331e259839e87eb))) (q (q (w 0x228a664c0d70ce1 0x262a665c3390352 0x7ec293498b8336 0x65c6154ccd83e6) (w 0x20961a788249857 0x22da593c14f164d 0x3f2667c45f0b7e 0xcfa668c04b01a2)) (q (w 0x4c0db4a6194c2 0xe7c25e88ac99a7 0x335e23f85c099ab 0x2a92614cc29095d) (w 0x12fc2248cd9879a 0x33761ce84ae99b7 0x18e266fc40b1875 0x338e24a8ce18c2a)))) (q (q (q (w 0x2e12672c5630c6d 0x287c6554b8585ce 0x6dc0f6819c9957 0x2c2c3d34ce78366) (w 0x2bcc5c14ce98e5a 0x10b426c84b701f6 0x12c07e4ceb8816 0x33be579867b19db)) (q (w 0x12ba678c0350365 0x6ec11c4cf38dde 0x11fc67385c102f2 0xdb44e086a30d3e) (w 0x19b433b86e300b6 0x34406680d315e6 0x1f7211cc3b10892 0x17b43a9881316c2))) (q (q (w 0x1d5c5b187a099eb 0x28dc67a4cf78f32 0xdc41a88238946f 0x2eb630b8bac99eb) (w 0x1254356883b0e0a 0x33ee30b863699f3 0x91c2168cf5085d 0x33d63f6840b0892)) (q (w 0x5e40da81b90339 0x33d267ecce71802 0xdc411c4cf599be 0xf1c1cf42398892) (w 0x33fe2238af31496 0x1bbc51b84bf0d59 0x340626c862f095e 0x33ce3568cf919e5)))))) (q (q (q (q (q (w 0x1a3433a80950541 0x16d431b85650e0a 0xf44292877b0b7a 0xcdc10b833519e6) (w 0x13642238d010eda 0x4f4674468d83da 0x6cc258868d027e 0x4ec0088013036e)) (q (w 0xec467f894509b2 0x10b466f842f15fa 0x1dea346ccf50816 0x1aac67d813f146e) (w 0x1db419b82170aca 0x1a8c37686b1097e 0x2514069868d19ce 0x4c0db81b303da))) (q (q (w 0x10b41d88cff0022 0x337c67a8afd19a2 0x34c4f5840b085e 0xadc5d6468d97ce) (w 0x33a61838650975b 0x2b5417986210ecd 0x187c2e04cf59072 0x1a8c34f8cfc8c3f)) (q (w 0xe7a680c66d0cee 0x30040da4d03897a 0x440804c018366 0x10bc2168ceb09b2) (w 0x15a44df4ceb8816 0x24440f983389a0b 0x924359876d14a6 0x12bc23f85c10462)))) (q (q (q (w 0x1b940908cef0dea 0xdc4673816d0cee 0x3341c5866d0d46 0x34c1d8844901a2) (w 0x1fb4217842d0472 0x12544e042498816 0x112466f836d0492 0x102c216842f0762)) (q (w 0x294c530833c8493 0x5cc160825094c3 0x341e24b89c099df 0x1d4c205844906da) (w 0x10b421783b10492 0x27e416a42498816 0x1da2684c1cd13f3 0x6dc3b6833704a2))) (q (q (w 0x9240088013128a 0x926346840b085e 0x5cc12881d50acd 0x1c343b48d0b8dfa) (w 0x10bc1d887ed15e6 0x20a686c40b085a 0x1acc10a81b503ea 0x55423f85c10462)) (q (w 0x5b468384af00d6 0xe241b686e519ce 0x8e41c5810106e2 0x19dc19780d31a1a) (w 0x1a8c34a8af30dea 0x334334867f0cda 0xec43f680d10892 0x1ae205842d085e))))) (q (q (q (q (w 0x1ac24a836d1381 0x1124216842f0762 0x49c684406b8816 0x1da412782510462) (w 0xf3441d4083865e 0xddc41d41f5954a 0x9ec30286010fc6 0xb340fa8317052a)) (q (w 0x93c128822d0462 0x7b404184950ed2 0x4c0d981b70316 0x2514216842f0762) (w 0x34c124806b00a2 0x102c3f684490192 0x1ae30480f50d1a 0xec457e8cff17cd))) (q (q (w 0x1ac205842d085e 0x184c65b839e8107 0x1da211cc4bd097e 0x149467342498d1a) (w 0x20ec35583d10d46 0xe260d981b703da 0x9442de8231039a 0x111c0db8249049e)) (q (w 0x2fcc07e83b10026 0x144216842f15fa 0x102c03580830002 0x2bcc1b6839e80a3) (w 0x7340f689f880d7 0x9440d981b70462 0x5340358013049e 0x126c24e838b0202)))) (q (q (q (w 0x22dc216842f091e 0x102c3f684490ed2 0x146346805119d6 0x194c32a847f1975) (w 0x7d2035c677196a 0x20e55287eb03f6 0x1cea0fac2c719c9 0x9fc3d0424980a2)) (q (w 0x19fe1448768888f 0x1a9467e468d8e76 0x1bd635686e10d36 0x32de2e082651801) (w 0x1b8c34d86a919f9 0x11fc37a44f989f2 0x340404b84f90b82 0x1a7c23f8cb68d37))) (q (q (w 0x19ec33b839f0dc6 0xe2c1b8869b01aa 0xcc1d8840b06da 0x1a6e33c80d888ff) (w 0x11243f6835108fd 0xadc679447f8816 0x33ea37ac4951076 0x2eb43554cb7856e)) (q (w 0x339c3518bad8dda 0x7b410b86f506ee 0x4400981b70366 0xdb444b46f58762) (w 0x11fc217489786a2 0x11fe66f840b085a 0x32ee14482830efd 0x20ea035c67b00d5))))))) (q (q (q (q (q (q (w 0x1aba672c3770322 0xa7c2e04b7196e2 0x334e0088cd299d7 0x1cf43a7881f0ea1) (w 0x1cea679c67f103f 0x68c29c4cfb8512 0x1a6e34d8a5299ff 0x339a680c1630e4d)) (q (w 0xcc3374d078d46 0x195a686c4491a13 0x195e1ce86190b0e 0x34363f6840b1a19) (w 0x343e0b682bf04a1 0x9440db833104a5 0x1ac0088013049e 0x1ae2178d0f0762))) (q (q (w 0x34460b681cd04a1 0xf34689c619073d 0x6da68ac6550ca6 0x20e43d44d17839e) (w 0xcc435a8d149a33 0xf346144d1b8426 0x30a632986550c32 0xe2c1b8819d0369)) (q (w 0x30a418486af0d4a 0x30a6456845f1a36 0x5cc0b682b11a32 0x3434119824f049a) (w 0x18bc3f684490066 0x102c216842f0762 0x6f418586569a33 0x1c5c1b887f7112e)))) (q (q (q (w 0x35441b867b02da 0x1fb42248033045e 0x102c216842f0762 0x20e268ccd190caf) (w 0x1ac12887a90562 0x3464001817106ae 0x1124019842d085e 0x14423f87ed0816)) (q (w 0x20dc0b886569a33 0x346e14187988caf 0x5cc68ec2b11072 0x3434119824f049a) (w 0xd5c68e82509a3f 0x102c2178d1f02e2 0xdc46734d1d8cae 0xd3c3804d1f8716))) (q (q (w 0x8bc0b687f68e03 0x14468e82488fef 0x1eba124c47f1a32 0x1fb422480331852) (w 0x102c216842f0762 0xaec0414c29849a 0x9346148d19892a 0x5c40b68d0d0466)) (q (w 0x10b421783b10892 0xb340414c298816 0x8c403587af092a 0x30a412782510466) (w 0xec43f684490066 0x20e205842d085e 0x8cc1268d190ef5 0x10b421783b10892))))) (q (q (q (q (w 0x125c16a4c298816 0x339c2918ce5154a 0x1abc33a86a50d82 0x6dc11881ed1a22) (w 0x4412782510366 0x1fb4224803302e2 0x102c216842f0762 0x93c0b68c289a33)) (q (w 0xcbc68c8d0d0466 0x92423f86570106 0x1a94673408380a2 0x9260d986af19ca) (w 0x30a630d829b0ca5 0x6d465a81f70ca9 0x1b1c1c58a1f05aa 0x123c5c186dd1076))) (q (q (w 0xdb4614849d0936 0x5b46868233049a 0x10bc45b844902e2 0x3432672c40b085a) (w 0x93c119806b1a32 0x1124019842d19ca 0x11fc32b87ed0816 0x2432035c08300a2)) (q (w 0x1bea041c7a115a6 0x1f743b087d7178e 0x20e1a380831a0a 0x15542c584fb16f5) (w 0xcc0b8866e8caf 0x4434d81b68df7 0x1bec12782311a12 0xa0c3d7469b8066)))) (q (q (q (w 0x1254041879f0e9e 0x5cc1b88897092e 0x347a041c3b102d6 0xcc217866d0d46) (w 0x1a8e3f6840b0892 0x1b0424b849505a9 0x34440f686750492 0x1a8c00881b3036e)) (q (w 0x20c12782510462 0x10bc1d880c90d36 0x102c2248033085a 0xdb435640838fda) (w 0x1a6e1d884af0dde 0xdc4351c6dd0dc9 0x18c42e086c186da 0x28ca37dc3b10d36))) (q (q (w 0x12543bd87750bd2 0x28ce158840b0df6 0xdb436086dd0c3d 0x255424b82b90c3f) (w 0x93c12681731466 0x10bc1d880830466 0x11fc2058449085a 0x9ea041c06b00a2)) (q (w 0xbb43c84a338c02 0xaec64c4bc78eae 0x33761cc8cdc9933 0x1db465dccbb0e75) (w 0x225c3728cd699cb 0x10b421781730762 0xdc4205822f106e 0x34160b8883699af)))))) (q (q (q (q (q (w 0x3426682867719ad 0x3422686c3b30c75 0x1da2684c0d701aa 0x16e431a4d1987aa) (w 0x347e33f876c9a3b 0x11fa690c68d0ed9 0x20c3f684491a12 0x2ecc21540838816)) (q (w 0x187c675824c9767 0x102c36088970466 0x123c24d842f0c3f 0x11240198bb30816) (w 0x2eca684c40b0fda 0x102c2248d09093a 0x1ea468d87489767 0x1ac5d980829a13))) (q (q (w 0x2ece24e842c80d7 0x342a035c06b08fd 0xd5c119867b0e1a 0x93c24d849d1a17) (w 0xcc0b9842d085e 0x20c20587ed0892 0x1dd2035c47f00d6 0x8c4529408395a6)) (q (w 0x187e1b9861e88ff 0x26fa68dc0830ef5 0x15a441c82b11926 0x346c3f387dd1927) (w 0x348e205842f068e 0x1c2c25b86f319b9 0x29242b3862d0582 0x1bf457e8d0f04a2)))) (q (q (q (w 0x34960b9840b085a 0x6ca678c02f19e1 0x33c422680310056 0x1ac6928d2299e3) (w 0x117c23f83389a47 0x32d437884af0582 0x343c1d886dd0d7e 0x12f425f842d085e)) (q (w 0x102c691806b0972 0x1dec6498d0888bf 0x20e223fc42f068e 0x102c23f46bf85da) (w 0x93c5248d0a88ff 0x33c40b9842d085e 0x102c22f847f02e6 0x211c293445f80a2))) (q (q (w 0x5b4165825088ff 0x2dfc119867a8de3 0x10bc37e824f06ae 0x319a524c173085a) (w 0x29241ab82330796 0x5cc205842f049e 0x113406a866886af 0xec4257869b0dde)) (q (w 0x1a6e06a809a895f 0x17041e8852b0dc9 0x1b9c66b839f031a 0x19dc33d87f7172a) (w 0xae4092869b000a 0x93457e8b9b1a0a 0x10b421783b1045e 0x1641b816d0816))))) (q (q (q (q (w 0x19c430f80d50899 0x1425784b9187e 0x10b42178afd0762 0x102c1178b9b1a0a) (w 0x3144326852a800b 0x162c62c4125832a 0x117c002806a895f 0x2b1a002c45f14f6)) (q (w 0x9440b88d0f0cd2 0x2a1222fc24d0466 0x1b7441d804f14a6 0x1c1410986748c3f) (w 0xac0188565036a 0x117c30f83cb089a 0x9342dc82310c6e 0x319a22fc2c31a1e))) (q (q (w 0x187e2058233112e 0x644261897b0a55 0x1ac441d86df0dee 0x6ac1ca469b8dc2) (w 0x7f2370c6e30a56 0xc4c1ca81af0356 0x12fc37086d10d6a 0x1a6c1e383d307a2)) (q (w 0xaec31886fb0b82 0x187c127824d02da 0x129c22f849d12aa 0x102c2178afd085a) (w 0x6d410a83f883fb 0x13c374818f072a 0xf4e358883b06e6 0x113422fc02b0729)))) (q (q (q (w 0x1b9e1e5861f878e 0x33c40b6823107a6 0x1bec30f83d28dd3 0x5b4374824d0576) (w 0x12744aa81fd19e2 0x10bc57e842d094e 0x9241c441fd8816 0x16f411882cd03da)) (q (w 0x93c12881b3036e 0x7f400081710022 0x10b42178afd094e 0xecc2b241fd8816) (w 0x31221c4c63b0493 0xf4e2fe84fb0b16 0x187e30083210cc1 0x1ba6253821319f1))) (q (q (w 0x1ba419c8cb50985 0x127436e86b10dee 0x295a261c4a708fa 0x6fc34b86cd02a6) (w 0x1b7c38446e98d66 0x1bbe2e086370aca 0x14035805103f9 0x5cc678835683fb)) (q (w 0x1ac028840b03fa 0xf4433d86e083fb 0x113434d80d5078e 0xaec31886fb0b82) (w 0x93424e84a702da 0x10b4217883715fa 0x8bc5cd8d0512aa 0x65429543578816)))))))) (q (q (q (q (q (q (q (w 0x141ab806a8dc3 0x160fe8a7b03fa 0x11344c9838b19f9 0x1a7a0fec67b012e) (w 0xc422643578daa 0x1a7c1b9804f1802 0x600086e70dba 0x1da43b5827f0e75)) (q (w 0x17021b9c00500a2 0x155428a464b8c96 0x1f8c27d85690dcf 0x1b842f680830fba) (w 0x20e5fc83cb07a2 0x192c37bc0d513cd 0xd4433d464b846e 0x192e20586e50c96))) (q (q (w 0x19ec00980110365 0x65432546fb97fa 0x1b741cf864b8df6 0x20c25f840b0002) (w 0xec41a38afd0ed2 0x1dec205842d085e 0x6541e987e08107 0xbc60048978316)) (q (w 0x19b406b8193089a 0x274433140d78d3a 0x1b84294857f0b7a 0x20c1b9469d832a) (w 0x1b9a041c06b000a 0x8d42e046e789f6 0x2926317808293cf 0x10b424f8a370ed1)))) (q (q (q (w 0x292425c80050816 0x146904a3780d6 0xf4c3e74a4980a2 0x279e30b89e694af) (w 0x1da2504ca090ed1 0x432549eb93d6 0x1420582390dba 0x129c03584bf097a)) (q (w 0x3645d686828c97 0x18c463186ae81b3 0x1a5c5294a85856e 0x1bbc19d861702a6) (w 0x2b1e1328267150a 0x7cc5bfc1530679 0x1a640bc81b100b2 0x2a1437182130d42))) (q (q (w 0x18c42e082c709f2 0x1640d68b7e89f3 0x1a5c3668319072a 0x14ac0c886b3037e) (w 0x1134337809709f2 0x2fe41e583c707a2 0x6fe16382b70002 0x13e610982190dd1)) (q (w 0x1a5c318c05902a5 0x6c40da81790d3e 0x1a7c0f98b708d3f 0x185c27c8339067e) (w 0x54c19f44f98dde 0x1a641ca8059035a 0x16d431b85650e1a 0x6b627c85250a56))))) (q (q (q (q (w 0x1b3c34b8cc302a5 0x85c19c833f0632 0x25c0d681bb0372 0xf1c1e8844d0cde) (w 0x6fc0008bf90796 0x1ac57e8051000a 0x10b425388dd1266 0x3620d6ca490816)) (q (w 0x6dc2268213042e 0xc00980110dea 0x10bc00088dd1266 0x292457e842d094e) (w 0x102c028806b000a 0xadc163869a8007 0xcfc31881b681b3 0x130c31b821703a6))) (q (q (w 0x7f42e086c101b2 0x8e435086a90d32 0xc0d684bf0c26 0x10bc02880050002) (w 0x2374499806b15fa 0x2924205842d094e 0x36618286b28007 0x294c617833d058e)) (q (w 0x1b9402c89e702a6 0x35c33b88b10d2a 0x1b84002800111ba 0xf2c22680d507a2) (w 0x2bf4217864b17f2 0x14421684a71266 0xc2058a4900d6 0x85c10c8ac681af)))) (q (q (q (w 0x440db81b30426 0x113437080d70026 0x192c5fc83cb07a2 0x23744998afd085e) (w 0xc205842d094e 0xe028806b1492 0x1463f388970fb5 0x14421780010df5)) (q (w 0x12cc405849b1706 0xdcc04184b70972 0x1ac2058a370006 0x7cc4da4001800a) (w 0x9fc3b4400383ee 0x10bc1a78000800b 0x21444dc40018816 0x8f446540518c02))) (q (q (w 0x20f4333406b8ba6 0x18ea041c5d9047a 0x1b401340d78ac6 0x6b6161863a82a7) (w 0x1aca0dcc5b90495 0x18e20dfc2b3057e 0x215c3a941b98372 0x1d4c0ab872683fb)) (q (w 0xc660b0876c8473 0xdce0b2815b0eb1 0x1dea226c81f0e81 0x13e640584c3893a) (w 0x2142318c1df0c85 0x1854242464b9192 0x56c0b187248d37 0x1aa624f87668d3f)))))) (q (q (q (q (q (w 0x1cea360c3511889 0x7ec2c346cf81a6 0x194462083388dc7 0x1ba61fd84ee8dcb) (w 0xe42377ca1d0671 0x43bc43ad875a 0x1bee0ea8a0a8deb 0x12e43f6472583f6)) (q (w 0x207e2c785348fdb 0x16ba41ec40709e5 0xebc1c848578b2a 0x22c62bb81c6912f) (w 0x1fb2465c13f01f5 0x8c48947ed81a6 0x1faa499c5190a2e 0xbb43c04a378972))) (q (q (w 0x57c58547558eaa 0x1bbe18486ee9493 0x2012542c57f0189 0x4c4314ac7860e) (w 0x129c24a883a96e3 0x1416282842e96ff 0x9b45cdc1f3141d 0x2fe62008364975b)) (q (w 0x2cca617c4a90e71 0xdac5424c3f8b8e 0x31161f68390950b 0x190c624c571038d) (w 0x36618080d898c7 0x942633c81f038d 0x7444fc4cc3801e 0x1fde0b887f699af)))) (q (q (q (w 0xe5a092c1250891 0xa3c39d4cf187e6 0x71c2cd83a699f3 0xf841ec84ee99fb) (w 0x342e67c876c9a13 0x1e424cec3f71339 0x5cc2854d21850e 0xf9c4ea4d2389ee)) (q (w 0x2a8a692c6210cbe 0x52c5134aa3976a 0x34a661d87989a4f 0x91c454840b17d2) (w 0x12f43604d2b850a 0xac41284d2d897e 0x34c645c881e9a5f 0x34ac699c28b0ed1))) (q (q (w 0x29ec3ee4d2b9a16 0x34de378871a9a6b 0xe9a69cc2e70ed1 0x34c2284d259a4a) (w 0x34ae695876c9a77 0xbd469ec5930879 0x216437e4d3f85c2 0x34ac3bc4d4184a2)) (q (w 0x16ac3118a789a57 0x153c3e64d439322 0x24a62f489289a8b 0xbac18e85991741) (w 0x17a43ec4ba19362 0x34ee0ca8d3a9a8f 0x26a4c0d30ed5 0x34ae6958d4b8aa6))))) (q (q (q (q (w 0x350a6a6cb4b0e21 0x14540ef81d717ca 0x15a427d85171212 0x1ea43d585e91a87) (w 0x353e29f854f0a92 0x318a6a8c58f038d 0x19042ea862514aa 0x16ae0ff85aa98c7)) (q (w 0x140a691c5451a45 0xc1c62845038a8a 0x16ae10585aa9aa7 0x16ca6aac2870e75) (w 0x77c28b4d5783ae 0x17342e789911212 0x173e2ad85690bd2 0x145a6acc13f0ebd))) (q (q (w 0x145a6abc9091aae 0x2a120ebc90903ae 0x30ec3ba4a858316 0x29540e34d5b8816) (w 0x357e2ea86251abb 0x2f0a6b0c1fd09e5 0x175447b851717ca 0x156c2b485e11322)) (q (w 0x13d627a85289787 0x358e3bc88a91ab5 0x138a574c55515d1 0x189445843f187e2) (w 0x35963fb824a9163 0x20ea025c04b01fd 0x56c2794d678462 0x22c43214d6988ea)))) (q (q (q (w 0xbda458c2e10c82 0x18c449642a38546 0x77c28d46318aee 0x35ae2cc897e925b) (w 0x47a6b6c16d0495 0x12242124d6f890e 0x22ac15780a5814a 0x13c0da44898482)) (q (w 0x17602e800c9157 0x2fea03cc01f00f1 0x119c4af4bfb89a2 0x31be2318c6e92bf) (w 0x229a590c5e31641 0x17c45ee48a78a8a 0x29563028a5497bb 0x314a517c1cf145d))) (q (q (w 0x18046214c538a92 0x320e2a88c829887 0x1aa458c5e91161 0x174c041406b8476) (w 0x6660cc8bec8107 0x2fc20f1cbdd03c5 0xb3c4a14bdd8a86 0x2fc6146873a97db)) (q (w 0x2ba259bc569166d 0x35c62b48bc304ae 0x34a62f084271a52 0x402486c90d0725) (w 0x2d843ab8d73827e 0x1e6c1b8854b121a 0x34ac20582811a52 0x21da486cbe900b6))))))) (q (q (q (q (q (q (w 0x1d2243bc90d048e 0x109c1468cdf1ae2 0x152c27a4b618bc2 0x1d2c28b819506e2) (w 0x15a45e1828d04ae 0x109c5b08d5b0ab6 0x358c43b890d0bc2 0x190c3128c4889eb)) (q (w 0xb8617088778c82 0x289a486cad30f31 0x176413d4b618292 0x13d43bc4c498b9a) (w 0x34a60b8824e89eb 0x34ae0a3814d0e71 0x4326adc147159d 0x165c55f4d6380be))) (q (q (w 0x4c255fc4fb0aae 0x352c27a4d71890e 0x2f1635b8bc49aeb 0x193c32a8333122d) (w 0x31ac5428654922f 0x207a635c4b9113e 0x77c4844d778b9a 0x227a0efc4fb15d2)) (q (w 0x53442d81010716 0x27dc0e3485b8816 0x19024fbc5ed1132 0x9322e3c5d50b8e) (w 0x34bc6314d798566 0x1de26bdc1730c0a 0x18143b787731042 0x35026beca3d1aea)))) (q (q (q (w 0x15643bc4d4182e6 0x15646bd4d7d9afa 0x35f43a6873d0e92 0xcbc1488d750d12) (w 0x35f6119824e9af7 0x6726bfc0cd01f5 0x15546a1402d805a 0x35ec6ba8689033b)) (q (w 0x1e4c14287a29a87 0x2b420e88489af7 0xb842e38d309b03 0x1db41428757178e) (w 0x17dc4a4813b0282 0x350c2ac8d750d12 0x1e5c14287a6978f 0x15642fb8d7b1042))) (q (q (w 0x2f1e6a18d75178e 0x2f1c39f82850e81 0x7725e3c7791a86 0x1dba10ec345043a) (w 0x1c7c4044d319aea 0x204a38fc5eb0c42 0x1dbc3be8ba10bd6 0xb8410f83449743)) (q (w 0x22bc3204d4385da 0x17ac25c82ed043a 0x1dbc5d087270ea6 0x52c09d8d7511fe) (w 0x9ea10ec9490282 0x1c7c42848af845a 0x154c37e471f9746 0x20e42af87490dfb))))) (q (q (q (q (w 0x67c4574ba18c86 0xbac4d8824d12da 0x1cea457c6050562 0x182414c421d843a) (w 0x5c46734d7b978e 0x7740cf8c4899cf 0x1dca0eec3450c82 0x22bc0ee421d843a)) (q (w 0x15dc37e877483bb 0x26c40e386430abe 0x3240ee831f0636 0x7763b48be70bd6) (w 0xc6e08080550e4d 0x8740ee813b02ce 0xa546bd8bc71a62 0x1d220eecbc70c12))) (q (q (w 0x17ac1288173033a 0x77439e8d750e86 0x8741588ba0843b 0x7765e381dd0e7a) (w 0x4fc4658c870675 0x1bf6517850a843b 0x297a457c381074d 0x186424248cb856a)) (q (w 0x1aca242c4bd0822 0x210a165c2b90596 0x5de0bb8bdf06a6 0xd9a421c2330135) (w 0x50c3914a2f876e 0x316c4984a5f9616 0x32fc0698c170afe 0x2a144134ba181a6)))) (q (q (q (w 0x20da542c8d916ee 0x1da4069822f0d72 0xcfa0eec1dd17e6 0x1ae615f82510396) (w 0x2a1625c80d31509 0x31aa0eec1dd0e75 0x1d625e3c4b90fe2 0x29d449c4bdf8632)) (q (w 0x24742ea85d90c22 0xd6c1d3491d8c22 0x2fce0cf82e094eb 0x12a60bc66d1a0d) (w 0x2fcc48e404b81a2 0x5b45ca491d8c82 0x238e15888e2972b 0x2fce2f0846f1651))) (q (q (w 0xcfc19d830314a5 0x2e561178b9498b7 0xbda635cd3f109d 0x6c0454c87854a) (w 0x112a65fc367003e 0x4ec52f4d078822 0x31962098c6494bf 0x228a6bdc5bf0495)) (q (w 0x1ffa6c1c30d031a 0x1b4c56d4d85803e 0x11c46c3c4f3177a 0x7f616081fc9b13) (w 0x4ec0fe8871067d 0x7746c4816303fb 0x1ea46a78d4090e3 0x21c414185eb033a)))))) (q (q (q (q (q (w 0xb04567487183ba 0x1dac41187530efa 0x36240ad813b10e2 0x1da43b9877903ba) (w 0x21c61b38b6a9047 0x17ac41184731651 0x17a4574482383ba 0x178423a8b289a9f)) (q (w 0x36361178c949b17 0x363e147828d0f01 0x1dd26c8c22f17c5 0xac44c88d9394f6) (w 0x204a6cac6210c8e 0xc5c3b58601127a 0x36566ca86490bd6 0x15540ef4d978eda))) (q (q (w 0x11226ccc56903bf 0xffc2d74d9b8b76 0x34e44094d9d8e6e 0xc7449e4d9f8bd6) (w 0x31443bb493d85d6 0x15c40ec85ae9b43 0x36962ba83a69b47 0x18f45818ab3086d)) (q (w 0x50407f4da78bd6 0x17443058da69b53 0x2b5c53a460b8b9a 0x15a45788aeb0b1a) (w 0x9b42df899295af 0x14ba6d3c0d3032a 0x34c0f18dab926a 0x2a065408bf10516)))) (q (q (q (w 0x36226d6c28b0ed9 0xd0c6c34daf82ca 0x2f7445d8a4a9b0f 0x1e242ae878b0ffa) (w 0x10da3c6c78d1396 0x153c6a048bb8bae 0x36ce3bc87751b63 0x1ba46dac3e70b5d)) (q (w 0x8421f4db787f6 0x16544d840218a36 0xb6c38883fb0b5e 0x26c438888568a37) (w 0x13244cc485785b6 0x1cdc0b18d889b73 0xe4c02d80590ea2 0x1f8c1b88c93068e))) (q (q (w 0x6742a98ad30f1e 0x6544d447378bd6 0x36f609d80fa9b77 0x33ec6dfcbe90ed5) (w 0x1bfc3be4cfb84fa 0x98414b80b908e2 0x11c437f84469b83 0x34f44fb44478172)) (q (w 0x111c3a8873f0dff 0x3d414b444785e2 0x34f417886fe9a7b 0x6a43fa46ff8efa) (w 0x5d41a9850c9a7b 0x370e09f894882eb 0x18bc67a88170ea2 0xb9c56984ff1aea))))) (q (q (q (q (w 0x2b542eb88151072 0x21de4d88876902f 0x11026e2cbdd0e95 0x191a6e3c6d3117a) (w 0x2aac1d34dc98562 0x11c405c8dc69b97 0x17ac58088709b9b 0x205459e8c8690e3)) (q (w 0x17ac409841b091a 0x5945de4c8788e2 0x20541514dcf88e2 0x56c1ee8b530ff6) (w 0x133c2388bbd09d2 0x6841c0853c8547 0x27406143dd8b36 0x22a42ea8b348b37))) (q (q (w 0x156c2b48ad51072 0x2d4e6a08780966b 0x37463a58daf0f55 0x19042b785d710e1) (w 0x361e2f58d870c86 0x2acc6e9c5d716d5 0x96406086430c82 0x6c1f4808c84b3)) (q (w 0x2acc03c84e902d2 0x10e41fd8bbd0b4e 0x96200dcdc70882 0xbc400d40798bd6) (w 0x2362e688208037 0x374a12cc55b15aa 0x17ac32186410a22 0x36945aa8b6a8a23)))) (q (q (q (w 0x2322d3c5eb14ea 0x11bc2f586410a22 0xd2c639862c811b 0x5cc4538c9517ae) (w 0x3fa288c4f70a9a 0xbc44fb4b5581a6 0x154c4be812493ef 0x20aa092c19506e2)) (q (w 0x5cc285855f1a5e 0x36546cf450b89ee 0x154c285497d8eda 0x3252285c5eb0eea) (w 0x1dd431085eb1052 0x17ac4144b6b845e 0x1e62414c86b0c42 0x2dac41487d70e3e))) (q (q (w 0xac440e450b8a16 0xbfc3a981470676 0x1ddc3b48ba303c6 0x20a63ba8dbb0e3f) (w 0x1adc5ee857f0879 0x1dcc414876b0ed2 0x1dcc38f897d0a16 0x349221ec97d0a16)) (q (w 0x1adc23c88510da6 0x1e643c4860104fe 0x1dcc4be8829087a 0x18242218aab0a16) (w 0x10442c08510887b 0x18bc3f48bdd0b7e 0x11e62218c070efa 0x1ddc0ee82830ed5)))))))))) (q (q (q (q (q (w 0x11e623c876d048e 0x11e4285cd451a81 0x11e63ba843d14f6 0x1d4a288c5411a81) (w 0xac42f5876b123a 0x33bc25c877710d6 0x10f453d85110efa 0x11e63ba850b08f2)) (q (w 0x1cec02d80d31b51 0x1db40f187530512 0x11e450484790ed2 0x128c27242898ee6) (w 0x84c19e44a387e6 0x27b436e8a608a17 0x308c27183ef0ea6 0x1d4a288c4b903c6))) (q (q (w 0x22b4288871f828e 0x1da40f1877d0972 0x1dcc21e84790512 0x10f6465833e8513) (w 0x1df41238d9f0ed9 0x31c538858888f3 0x6a44d045118e1e 0x24760f187689053)) (q (w 0x10f24becd7f04c5 0x12c4be443d94a6 0x1fd221ec8ad087a 0xcec181864d1052) (w 0x142a3fac4f7067e 0x365c3be48298612 0x359223cc4790ed2 0x8bc5028c650616)))) (q (q (q (w 0xffc60484e292fb 0x298658a885707da 0x1eac57289e30fe5 0x29d44be8a610f22) (w 0x17ac1238c931b32 0x188c2e685690b96 0x194c17f88390562 0x11e425c8ad50c22)) (q (w 0x16bc3fe8c448b97 0x36640108711068e 0x15a42f582e705d6 0x18942eb85d51072) (w 0xffc53a47fd95aa 0x2e4110843f0b5e 0x24d40a287410e5a 0x8841fb872c828b))) (q (q (w 0x51427183ed0b5e 0x1e040f189f7170a 0x193c2bf85cb0ffa 0x20e42eb86110c46) (w 0x12e42b485eb15aa 0xb9c484414588f2 0x2b5441c85d505d6 0x154c0a244798ad2)) (q (w 0x6ac6bd41458512 0xe4c6038ae50fd2 0x172e22187e306e2 0xcfc1f682110b5d) (w 0xffc39347fd89c6 0x22c41108726926b 0x24d46d185af05ee 0x193c2bf87fd029e))))) (q (q (q (q (w 0x29d42a985cb0972 0x91c6cc8c93068e 0x15a4569832f0bd6 0x2b5431186250c22) (w 0x10fa110c8390562 0x9762f589bf04ba 0xcfc10882191b39 0x51c12e8a750b2a)) (q (w 0x15a43c789f719ea 0x2b5431185d715a6 0x16ba17bc8390562 0x8843b445cb977e) (w 0x15fc38f87fc8f1f 0x1e3c0f184b90c9e 0x1844158822105ee 0x5142b48ad51072))) (q (q (w 0x1d520a2c7730512 0x22ec3204221970a 0x65461942898bd6 0x1d562f58b1685ef) (w 0x4e23c7c0b9087d 0xcfa00eca13003a 0x193a162c2c5042e 0x16dc3f886e38dc6)) (q (w 0x7960f281c68ffb 0x124e259849309c1 0x3322458c4d70289 0x441ac48bb81aa) (w 0x1da249ac3950722 0x106c1d3497d94ba 0x284e661810093c7 0x36bc42a8d410f51)))) (q (q (w 0x350439e4a5d9b12 0x1db252eca5d0e92 0x33ec3a04a619b5e 0x51452e8a6114e3) (w 0x36cc3c64a619162 0x18242f58877043e 0x1ea23c6c9fb14c2 0x1e364fd878d16a6)) (w 0x139c2d885951525 0x87c5e485d710e2 0x1527 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,12282175540),(10,1026920227353051161),(11,65288930955623952536486021),(13,344404473714313488639846140841278424940692),(14,604183655802143359660486533268),(16,4949492320208892343573901175324844),(22,10847144912193109417993),(37,47830903496711),(40,140202632208556),(46,689131017068421252),(50,10201727113),(51,954862087519273109),(52,74357461157846294518423702),(53,9408979010356273127603),(58,108313439240333),(60,9335079440773625061525),(65,9408839381174900383916),(70,9335174023513430991036),(74,1270064574820999191),(82,117661972979867),(89,86321931657268),(98,1071984270166769830),(99,60480052568119),(107,563005484933021741),(108,1819489987813892140),(111,3173083187703512612868),(114,100615582834820),(123,30238717452295),(136,9261373529272213880982),(146,4686017986907825692725),(162,1139533865322225751),(169,59243416400319521383055493),(186,57181383442437),(187,57181383073797),(204,468430989786751023),(206,1139544861647347892),(214,563009333223759925),(220,563000534983155748),(223,1819489987679658030),(235,73753182904656193364852913),(238,1139537711398584407),(239,9003074084491283112116),(241,139102516584605),(242,103916332499085),(250,563017030409134125),(254,5940540721648743489589),(256,1071986467646464175),(270,609121814252442988052010475545),(272,1139514613868953628),(284,88520953921552),(287,7748447747163028619411),(290,9187550532977523703905),(292,1639370194458026028),(297,69825297104947),(300,1139547610292166869),(302,626468994951327850161744879797),(305,1823975442948964358),(312,8560320698775009263749),(316,12819161239),(324,1139529467276329148),(334,33539064520742),(337,631417429972142589178566508697),(342,1148553159809392795),(354,35737148063773),(357,1819487788119474205),(361,68725651152941),(363,37478951172067865758367772),(364,106115557081245),(368,139104596902045),(376,16980025517),(379,495453140528062486),(380,1135012671898681519),(381,1135012671898681500),(382,123709957996577),(393,1432213955031851062),(394,4648867771589467684908),(395,106115690905654),(396,123705863938112),(397,9663938585),(398,140200686117036),(405,139650863194294),(406,9187451443338951557268),(427,2662693),(441,1013398437112578076),(444,544992186539368455),(447,8191327264457945718919),(452,110016861721360227189096492),(463,224306412503116),(470,468425493705179204),(476,9335065929974206136480),(487,38387453479846891496267846),(489,140203236565158),(490,139104999710901),(491,468429893161099300),(494,9076838540037728886919),(504,436900846203306001),(506,563003284902903825),(522,468430992672219143),(523,1148555359436914878),(540,118761551593620),(542,314465182945273761702139371545),(544,1139540462594072724),(547,76472860084824699486781464),(550,5608377720134768689176),(552,30240126844950),(553,436895898602676292),(556,999917878962077846),(559,468418346409451527),(572,1139544861714456769),(575,272378244514564304672789774340),(578,572007736318550042),(580,41543324348218522390642658449754120375),(582,1148541614736162970),(585,436899197472735261),(593,53331481591837),(599,140204511649982),(609,138544975421525),(610,4649007398023202455628),(634,139096274690133),(636,138544975372373),(640,9408974506756511072358),(641,59380540940324),(642,454917993894920229),(645,35738289037344),(647,37782769240639187515318308),(648,14462814863972964425774),(653,9335115474518043795645),(662,616568497283720817802066059390),(663,2147688470),(667,118761551470739),(669,563007134804648013),(701,55528894283801),(702,9002984003701568995476),(717,6641530511650326749316),(721,1148553160547639473),(723,9335083945472965648590),(724,1071984270032773325),(725,129757942767783),(739,16980402364),(741,8781713125361339580448),(743,1139547611500159156),(773,1139547611500150997),(775,1121530463204942039),(782,69826370846779),(783,1148555358832697527),(790,4575283472122610548780),(792,1139538264443338925),(801,16980476092),(803,4026982453),(805,9408911461860494532791),(811,140203236565190),(817,140203706269886),(818,125355399684228),(820,213856219611140),(821,436900846605959197),(822,216055242866692),(823,1992356458997280194564),(824,218254266122244),(825,468429892288561160),(826,213858904293420),(827,222652312633348),(828,3318039),(829,224851335888900),(830,486445941139333188),(831,12953264180),(832,468429889805164549),(834,3252503),(835,59929558425677),(836,139104663568468),(837,3350807),(838,12952436760),(839,3318043),(840,3350811),(843,3318049),(844,3350817),(845,4612109407376003186714),(846,9408839333890665005111),(847,1013398437112283152),(848,3350821),(849,3763586205431351590988),(850,3252519),(851,3285287),(852,9371648620262064889941),(853,216057927548972),(854,213861052039244),(855,217707194990636),(856,216060075294796),(857,222105241501740),(858,224854020571180),(859,140204712566957),(860,35737685041184),(861,247725470584791078),(862,3350833),(863,139103590424733),(864,3320796782121629925382),(865,468429892288651341),(866,108312969494662),(867,3350845),(868,3187007),(871,83568722632727),(872,3350847),(873,139102919524565),(874,3318085),(877,572024229395554366),(878,222657145061452),(879,218259904036963),(880,495453140528185399),(881,110621398517228527652814911),(882,906210496653136089734894305340),(883,1099008066954502340),(884,123709957988512),(885,3318097),(886,3219821),(887,572024227247915055),(888,3557138461),(889,3318109),(890,136346421878869),(891,47832917008403),(892,3318111),(893,32945590042491546430193692),(894,2515276312909971341079932716826660),(895,9335169499569885003801),(896,1139477232956907573),(897,468429891147628597),(899,140202833862860),(904,12953534641),(905,1134992872366907445),(908,2213848004917117108228),(909,270245117787734022),(910,8560329705973257527462),(911,85768417058849),(912,292763114984939537),(914,274855634311405921422960656412),(923,626466879183569555473640136791),(938,9335083942722307268756),(966,626467181525704923572855300160),(967,9002970490152766840985),(1012,56631157776466),(1013,69827377741886),(1014,4685909891720541560857),(1015,68726255427661),(1016,69825297276990),(1017,56631157776406),(1018,1416262034054337587189520098054239031302406176),(1019,38385534842804145651597318),(1020,47832447057945),(1021,140203706269907),(1022,13503588675189469765710),(1023,8043501078399339872396),(1024,67624126308374),(1025,51682885394454),(1026,34088551882774),(1027,140204713124076),(1028,140204713017557),(1029,6174728277),(1030,1067469668241670228),(1031,139104798802156),(1032,495453140528439366),(1033,140204713083068),(1034,1013427028241064089),(1035,76473007712838080569262167),(1036,192970331111500),(1037,106113677860960),(1038,140204712624309),(1039,9076843046387410395302),(1040,1121531562716569813),(1041,76776124638478873618284631),(1042,468429892288667684),(1043,572017632124526614),(1044,69823350824992),(1045,1148557009576886460),(1046,572024229194113079),(1047,106113677860892),(1048,32989040255012),(1049,3172948079714691497988),(1050,7564011842069356322970),(1051,3691421732),(1052,16980418748),(1053,3320765255823988736044),(1054,123709554950289),(1055,117110136283270),(1056,118211795656857),(1057,369324308247527443),(1058,139102919237789),(1059,3800290512154428325892),(1060,1139529467276443796),(1061,15089679859869974413318),(1062,16980271292),(1063,16980222140),(1064,140200551833772),(1065,9297843613625530097688),(1066,6641553030194527731764),(1067,9335115465172194959549),(1068,16979435581),(1069,4685909891720541642777),(1070,68010047053911997807755400),(1071,69825498669118),(1072,1139534415481462938),(1073,46733808074805),(1074,1126021967331434643),(1075,118207768879236),(1076,563017030140600349),(1077,6778486837),(1078,117108257235078),(1079,97317584117820),(1080,9335079440773625299148),(1081,69827377725500),(1082,1121512861085368344),(1083,139104597057710),(1084,1121512861085384728),(1085,571992890495336480),(1086,571992890495352870),(1087,572025878327337013),(1088,74357940935341590908985522),(1089,5570527285),(1090,83023128215684),(1091,201766424133708),(1092,4095636601008770613294),(1093,4685909891719199383577),(1094,4685936918815998222391),(1095,1148557009711120606),(1096,50583239565348),(1097,292766964349378585),(1098,10201726985),(1099,490949539155984452),(1100,139100905971886),(1101,468429890140897318),(1102,102266461061265),(1103,572010484829143110),(1104,9335097462319832735908),(1105,34088551882790),(1106,62871706505693199774892168),(1107,56631627382837),(1108,139104932896948),(1109,57177826181127),(1110,69825297129531),(1111,1040451374381850759),(1112,1139527811834060887),(1113,571992890495377446),(1114,76473634987712128990462130),(1115,53332018872349),(1116,869298093920936096),(1117,1787976884513071108),(1118,139104127500494),(1119,139105067180238),(1120,1026926273861558336),(1121,9003056068993060806852),(1122,8781695134059420057773),(1123,105015575634054),(1124,130857454665901),(1125,1819489987679600669),(1126,136904768676053),(1127,71939646538214769784389806),(1128,100067437764742),(1129,140204578291884),(1130,562985691106377760),(1131,138001393885276),(1132,4685909891719534927897),(1133,1071984268556165296),(1134,68725315903517),(1135,62870636653085369849487502),(1136,68725651243059),(1137,8781695128561189920800),(1138,55531511914578),(1139,69827377856604),(1140,130300517498972),(1141,75868175800576053846638739),(1142,68725651284027),(1143,68723839262773),(1144,68725651284021),(1145,2140029502323630850052),(1146,16711606324),(1147,9187541525778134745284),(1148,6778749013),(1149,1026926274331451456),(1150,604184865318429912086008791125),(1151,105559626096665),(1152,116562259910788),(1153,55530035380249),(1154,55531042029593),(1155,74357940935341591244529842),(1156,73753182904656193364852908),(1157,490947890895298597),(1158,1148557005415022646),(1159,563017029805252677),(1160,57177826181145),(1161,130306356584580),(1162,137997098778716),(1163,4685968442362645880865),(1164,4058752127206357917734),(1165,68726725247061),(1166,139102516387892),(1167,57179302821913),(1168,103915996954781),(1169,68725651431484),(1170,563000536661000252),(1171,53332018757661),(1172,1139538264443338916),(1173,46733808017444),(1174,73753182891143743202107565),(1175,38387896237737305700835372),(1176,391851654649405465),(1177,73753035317191154599231637),(1178,97926828761958442332684358),(1179,1139547611433074904),(1180,4827785482278566801817606686490711),(1181,999917878962077719),(1182,1148557009710751933),(1183,6715317457704702353462),(1184,16711688246),(1185,562996686692458525),(1186,2147688453),(1187,7674624745369370738828),(1188,262169),(1189,1026906480974405660),(1190,846761402274250780),(1191,75566940623001156706558099),(1192,572010485164728352),(1193,68723033915421),(1194,68725181661213),(1195,136903761535062),(1196,864760955631550519),(1197,4095636594410358423596),(1198,4095636596059961507884),(1199,999917329071923353),(1200,9076897086833086128283),(1201,9298023808193998979227),(1202,35738154696721),(1203,7084252354570109820981),(1204,1121531562716471449),(1205,1121523316177813670),(1206,106115691372716),(1207,117657945956485),(1208,77077544414117043620905126),(1209,74357239914028594649227462),(1210,9076811514592278274246),(1211,8191327264458147291268),(1212,9408965501208202059959),(1213,38387490413869084560539692),(1214,1148557008100057140),(1215,8781695141208258961583),(1216,1121524412534521910),(1217,1013431976446255264),(1218,1013428677844263072),(1219,123709555318944),(1220,1013430327178879136),(1221,468430991934283783),(1222,896273507364388902),(1223,9076811516241478590614),(1224,139105000005820),(1225,56630687973398),(1226,1148553160883462334),(1227,9408911461310067622054),(1228,140204511650014),(1229,1040457422433992870),(1230,57181114761233),(1231,495453140528324646),(1232,544996034964398118),(1233,117659959222405),(1234,6936718953624775065733),(1235,1787959290783539204),(1236,56631627538470),(1237,1139544861982556283),(1238,1148553160883183793),(1239,9076897086833086054523),(1240,139101174472878),(1241,9076870068535266418886),(1242,69827377872958),(1243,9297978754048064987190),(1244,1148553159809417388),(1245,9298194926832661831741),(1246,9261364533069014925476),(1247,1139540463466348708),(1248,28413077566733106960080900),(1249,1144039658134085701),(1250,1026920778719633462),(1251,123709958062287),(1252,140202833805519),(1253,1026919679208005684),(1254,604179119931864725016485167174),(1255,7047444454062500708488),(1256,105007051849766),(1257,3136320334185749331972),(1258,1148557009710989502),(1259,1787959290313760772),(1260,283757015711555592),(1261,175375997321260),(1262,68725181653069),(1263,314469716896762211421487816748),(1264,1148545463832150192),(1265,117112150016204),(1266,53332421550148),(1267,563003834994483255),(1268,34088551653395),(1269,12952453172),(1270,572010485097168925),(1271,572010485097603104),(1272,1148557008100319422),(1273,1148540514956067020),(1274,45633893752854),(1275,16980025518),(1276,37479061866046405432672284),(1277,126459139006569),(1278,468430992672604215),(1279,69822679752751),(1280,468429892288643080),(1281,55531042111513),(1282,47832447205383),(1283,4990022472863264925714901640593543),(1284,4295409716),(1285,19345063877848428137775132),(1286,4021840617514677665836),(1287,4648867771589669011500),(1288,134704470204557),(1289,270245116848054277),(1290,486445941273698372),(1291,68725651243067),(1292,68725651234845),(1293,9408965508355497582782),(1294,69827176046639),(1295,69825296998447),(1296,4021840617514677665853),(1297,8707800048278948495422),(1298,3542180230654153293840),(1299,2147688465),(1300,614092011044941609280845578388),(1301,140203236507838),(1302,200664764760108),(1303,125358352932996),(1304,314456114820962973672685223952),(1305,9408695262138332397718),(1306,2361444477154332344336),(1307,572025878663061566),(1308,1098996520874180756),(1309,178671847522308),(1310,6510092313),(1311,136352327991351),(1312,468430990793490487),(1313,6715430063640385421366),(1314,15301812329),(1315,32946549363266367393218604),(1316,123709957578897),(1317,57179973926937),(1318,12282404928),(1319,572024229395554336),(1320,572025876515348512),(1321,222105711362097),(1322,1044962122311065775),(1323,9408870925062982385760),(1324,4648863265240792809516),(1325,5030646715912979893412611723821206),(1326,5132014198391723227667413896527896),(1327,68010268392274497821188120),(1328,626466576508978421097539567640),(1329,314465183056012789434441646124),(1330,50583642480708),(1331,9335151509360161947805),(1332,2398337965299872088068),(1333,1148553159809441964),(1334,468429891281420293),(1335,468430989786644488),(1336,815235101276766232),(1337,116004651442244),(1338,1031444175731146949),(1339,999917878961037335),(1340,131407143452876),(1341,6778445877),(1342,572025878461554743),(1343,609133602681357536392912240786),(1344,9335174014714384228439),(1345,108308875231240),(1346,70126220505421030774726681),(1347,1824027674583752780),(1348,1783495277937418316),(1349,53332622827552),(1350,34088820334630),(1351,53332018831392),(1352,572024777003687974),(1353,5132071145749704144529784724381857),(1354,136903627808916),(1355,139101979713693),(1356,77078245480477032680317118),(1357,563003286043754525),(1358,9076798001593969721415),(1359,9076798001593969074199),(1360,9297978721614351212598),(1361,609138741206458775317889073286),(1362,69827377872990),(1363,7564011834922329342097),(1364,1148555360443285679),(1365,140204712829133),(1366,1148554810553598168),(1367,468427692862636064),(1368,9076798002144061571143),(1369,130307430326404),(1370,463901001544548359),(1371,2089231806845254059076751080964100),(1372,468430992672694351),(1373,1148538315999994054),(1374,42374132388109497791028127430919815206),(1375,1148554809681158351),(1376,563017030878896181),(1377,131407076188294),(1378,119859250946199),(1379,571992890495377430),(1380,4021840609816753848364),(1381,53332622442513),(1382,53332622385169),(1383,571992890830938144),(1384,122601385640006),(1385,17114833125),(1386,16980590821),(1387,9335174024613211054177),(1388,140203236270257),(1389,123709689569486),(1390,1067410293070250052),(1391,74357129233564152391721113),(1392,16980082861),(1393,609136020532996765652402487430),(1395,9003056068993060610221),(1396,1099008066954502308),(1397,1121526065091354820),(1398,9076770979996407218326),(1399,9187519006128649724039),(1400,1121527164602982497),(1401,1842020078028251140),(1402,1099002018566676628),(1403,126455716831366),(1404,7969961830873688367239),(1405,563000535318634528),(1406,6376087637),(1407,9224493560170953719986),(1408,1098997070630109317),(1409,1121515068766961797),(1410,53328260309000),(1411,1013431976446140569),(1412,53330676228118),(1413,123709957603473),(1414,123709689569484),(1415,1148548761964372158),(1416,140202833731774),(1417,8523368657784919343254),(1418,139104060186781),(1420,8302034751047723122833),(1421,9076770979996205965462),(1422,1121518367436087446),(1423,5152341173534926822957440892027030),(1424,136904701681880),(1425,9408960992110882447510),(1426,140202632405182),(1427,53330676531217),(1428,136905574113496),(1429,1121531563521908952),(1430,9076798002144061571207),(1431,1121518367436087431),(1432,1139547610493419735),(1433,140204444541154),(1434,139104933019877),(1435,76473782561668017872978101),(1436,139104127328388),(1437,4686035998007800373303),(1438,9335025395928627650713),(1439,9335065928323797557396),(1440,1130525566757953671),(1441,292768064666312729),(1442,68723168157725),(1443,1148541614534877392),(1444,1098997070629601427),(1445,139103590383803),(1446,8302007728900203028615),(1447,7969714099905477402633),(1448,571992890830938160),(1450,391843406298685448),(1451,571992890495352854),(1452,9076798003793396162695),(1453,1121514519010713753),(1454,62871706577752443885592712),(1455,7563957791726800871560),(1456,4362280977),(1457,1148557008569802909),(1458,436884902144081949),(1459,609136020754362200886062203014),(1460,9076798003793396162710),(1462,1144037465621381325),(1463,8781713156154913759408),(1464,382838957232398341),(1465,9003056068993060544676),(1466,562985691710398496),(1467,423386197419933718),(1468,8301958157414907936913),(1469,9408911461862038323398),(1470,71939646596776409890603142),(1471,37782363340203724858834988),(1472,38386715538020300621275180),(1473,1837521980522930254),(1475,79171347292193),(1476,83569393803297),(1477,563003285440069692),(1478,1139548161054335150),(1479,572025878662783005),(1480,563017029805056045),(1481,73752924623204367514050724),(1482,215419098289421144135032782852),(1483,563000534983090213),(1484,563000534513369133),(1485,4648867771589668995111),(1486,56630687997974),(1487,9335097462319832539309),(1488,70126220505415531538866201),(1489,140204712976574),(1490,490949539357368390),(1491,9261373532570748764310),(1492,631423777755100336306609701014),(1493,572025879535558743),(1494,311980235037594166445973274646),(1495,1067479019996881028),(1496,15944596463624),(1497,68725986992210),(1498,131406002446470),(1499,7121298999746992775313),(1500,1130537661184376980),(1501,1013428127618572441),(1502,123709555335328),(1504,563003285440004149),(1505,1139547610292060348),(1506,1148557008704037045),(1507,70126220505421030774784055),(1508,1139538264174731440),(1509,1013431976445812881),(1510,1139534415213011092),(1511,139101979811997),(1512,1148553159809417339),(1513,65289853518024662282641556),(1514,1031443076219551892),(1516,15101280465),(1517,35738288857105),(1518,60480052568151),(1519,1013415480079679516),(1520,468430988511485959),(1521,56628540227606),(1522,139101979844796),(1523,204822),(1524,5838921753),(1525,56630687506451),(1526,68725181423645),(1527,495453140528414807),(1528,16711589912),(1529,1139547610426384597),(1530,1148541614467260561),(1531,423386199231766547),(1532,1013426478418272388),(1533,1148538315932745878),(1534,47832447107091),(1535,563017029335531597),(1536,88255422205023813929861124),(1537,14315123789751604518916),(1538,423386197419933721),(1539,139652338819167),(1541,9408852905719624155286),(1542,123709957972128),(1543,1139534415213011140),(1544,563017029805154349),(1545,84023517582450822507331602),(1546,67103352950413652806238343),(1547,257522357772169769666331328516),(1548,38386900045993434027507756),(1549,544991085618315332),(1550,4027015221),(1551,123709689569425),(1552,124808865546388),(1554,977398225181523992),(1555,1121515609998917656),(1556,69825297096763),(1557,57181517660167),(1558,136905774579814),(1559,5756068766866458976280),(1560,563003286044024861),(1562,6778429490),(1563,5608350685892620754968),(1564,29017651170518961356374044),(1565,6778691666),(1566,864795044384989340),(1567,140204444655847),(1568,1648378493358686257),(1569,9408965508355497320620),(1571,55531511914549),(1572,1130507972356915350),(1573,468429890140897288),(1574,9076870068535266394247),(1575,4095641109555126394930),(1576,56629010030645),(1577,544992183452041224),(1578,4685972946511357853718),(1579,1013428677374386321),(1580,1148555359906750654),(1581,1819524072808611872),(1582,116561924366485),(1583,3210048751038498021398),(1584,549493036447842323),(1585,76473634987715428330471607),(1586,51682885427219),(1587,74357498236005666696560806),(1588,28715308994614063085436932),(1589,1148557006959206557),(1590,9187491977934352736390),(1591,1139534415213011077),(1592,4685941425714160476215),(1593,468429893160902701),(1594,1842007985816510510),(1595,463926290647785520),(1596,3800267998004917886980),(1597,563003285440045109),(1598,74357424408491479600349390),(1599,4685941425713019625527),(1600,309512213530320782689804173358),(1601,56631627522101),(1602,25993934493259411985842180),(1603,631425892895655804092420554905),(1604,68726725238869),(1605,1004372540053184550),(1606,56629010030614),(1607,57177826164761),(1608,69827377856572),(1609,139103590449205),(1610,55529364168754),(1611,14160724053),(1612,68723436593188),(1613,572024229798355023),(1614,68725584339012),(1615,68726255476821),(1616,69825901322327),(1617,468429890946179080),(1618,468429893161099269),(1619,8389091381),(1620,57179973910553),(1621,4685941420764747390984),(1622,17531453733450005816164356),(1623,68726725271643),(1624,68726724976693),(1625,105007723020320),(1626,1819524072808636460),(1627,68726725025851),(1628,972894627433619589),(1629,106106496385048),(1630,8523409194030192042134),(1631,68916446482411162749247630),(1632,554003234286264358),(1634,468430992404308023),(1635,15052980065543490486348),(1637,2398355985748178935845),(1638,468430992672546863),(1639,436895897461628957),(1640,5838675975),(1641,57179235549189),(1642,123315119465542951681663035),(1643,37479061866046405432614940),(1644,572025878461669447),(1645,572025877991931983),(1646,12839492374438441771036),(1647,6778708053),(1648,68725651497020),(1649,68725584339004),(1650,35187996393496),(1651,727940178934492596553448996869),(1652,572024230267854903),(1653,441397847553171506),(1654,1677901831),(1656,468427692728418312),(1657,869264005636980760),(1659,76471273520688934074892316),(1660,16711688216),(1661,12953493591),(1662,8818584118607547416748),(1663,74357498236005667501957255),(1664,123705863905296),(1665,15053115173532311601228),(1666,3691421701),(1667,51683154124822),(1668,123708951290016),(1669,16710631448),(1670,563000536124137532),(1671,4362510381),(1672,3557171245),(1673,1837538475210555468),(1674,15053115172981817532478),(1675,490949537008222216),(1676,139104999710772),(1677,17113776228),(1678,68726725247027),(1679,10268180532),(1680,1121501870599700534),(1681,59380540940341),(1683,6509764625),(1684,3557179397),(1685,702645111263600673),(1686,38386900045998382567800838),(1688,16980279383),(1689,16711688244),(1690,1144039658133839925),(1691,270245117787611142),(1692,139101174472756),(1693,463918594066391065),(1694,2109620692289712716710386317246503),(1695,1148557005885464733),(1696,139095201062965),(1697,9335151485721735594141),(1699,1139547061609234532),(1700,100061396803607),(1701,8120885333),(1702,1139536612759666865),(1703,1139540463600836772),(1704,131407143190700),(1705,572013781887410229),(1706,16711606296),(1707,73753182904656193365082292),(1708,8264843959344669401113),(1709,4685909879624235933725),(1710,74357498236005666696650924),(1711,76473819464163364680687788),(1712,8302007725048287985692),(1713,65287897906426778783719557),(1715,27203708975707367282163756),(1716,1121520016233308313),(1717,9408884439714383716527),(1718,32988906012717),(1719,122608030015634),(1720,8228234233164321685644),(1721,35736074264584),(1722,16979255381),(1723,9261310487124505911462),(1724,35738087759922),(1726,3557064723),(1727,47830903496723),(1728,1139529467276009619),(1729,69822679785519),(1730,65893725906824593560191109),(1731,9335079445721628975297),(1732,1139534415078359193),(1733,1139547610426384537),(1734,55529364185141),(1735,136899465838644),(1736,56628540252182),(1737,15301271605),(1741,54432134520902),(1744,126447998394421),(1745,1139541561568633005),(1747,56630687752217),(1749,864776896871866390),(1750,16711589952),(1752,139096341913653),(1754,1062972121566273712),(1755,1062973221010538656),(1756,1148555359436939483),(1757,56631627538487),(1758,10804731926),(1759,12214525977),(1760,626472621581212731562980786231),(1761,4362313753),(1762,8486186881529672294424),(1764,12684025909),(1765,1148557007831867598),(1766,9335065928325005746329),(1767,1013427028039835801),(1768,76473044606326222686257176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd141078b0d0b61 0x87c3118bc91526 0x1eaa549c2e707aa 0x27dc54987911b4e) (w 0x27ec0a28a610f1a 0x1f3453d87869527 0x22c40fe47878f2e 0x1e220fecd8902c6)) (q (w 0x1dfe3bf878b1b76 0x1e623c4cd410e91 0x1e246a087d71a76 0x22c43c3877f03fa) (w 0x4ec47141fd93f6 0x36241fd8595167e 0x182414b8dcd0172 0x27dc0fe8145065e))) (q (q (w 0x1dd20feca9303fa 0x1dfe3b485959a82 0x37023c3ccfb0f21 0x1dac1978609159e) (w 0x4ec05c8b3f0562 0x18242ae81fc8f13 0x4960928dd083fb 0x22c407a8d8910aa)) (q (w 0x1e2e0a281fd0e6e 0x1e2c39b81250e79 0x1dda092c14503fa 0x496092873d9b4e) (w 0x146e28d8a750041 0x4943c8878b85d6 0x175c31185d50c86 0x7f42f585690c7a)))) (q (q (q (w 0x369c3a04125828a 0xb9c40a87910f56 0x18f42eb8643024a 0x5140fe85eb0ad2) (w 0x215609d833a824b 0x36dc471cadb09dd 0x2d4441682110962 0xac4183833b0276)) (q (w 0x18f431186110c86 0x1cdc3b585eb0ad2 0x1cde092814503fa 0xcec108813b1b6d) (w 0x247a4fdc30716a2 0x1e6c39f8a9386e2 0x9741a38a7513f6 0x49439b8817102a))) (q (q (w 0xac42eb86230aa6 0x15a40a286430c7a 0x19ba092c5eb03fa 0x7f63f487f30826) (w 0x41e2b481070881 0x3d42388d8914ba 0x175c311851a8883 0x20e456a82eb0baa)) (q (w 0x17ac52e87410ad2 0x17ac3c5451b9162 0x175c2ea88390ad2 0x324a337cad50c46) (w 0x1e041b8805b1506 0x110428d878d0cde 0x29342a981451162 0x19bc3c64441824a))))) (q (q (q (q (w 0x9f40a284410f56 0x110609284410f56 0x146e3948d410e61 0xa242b780b706cd) (w 0xcfc1588643167e 0x4ec238851b0432 0x36240838d8902c6 0x154c3bf410788e2)) (q (w 0x146e1a38a928513 0x1dda010c92d0041 0x175c39d80210a36 0x15a441c8ad50baa) (w 0x5142f581070512 0x1fd2083c4410aa6 0xa2625884bd14be 0x297c19e82b51a79))) (q (q (w 0x12c425e864d0512 0x7ac2c0817503fa 0x13dc1bc8dc51352 0x1d24223873913ee) (w 0x78c22082610e96 0x514092810704fe 0x19ec66a41758aa6 0x328c1a98ab9108e)) (q (w 0xeac27b83791352 0xd640688a3a83fb 0x1d8409f894501fe 0x2a4c52583ab03fa) (w 0x35d41b8805b17d6 0xa266e1876283fb 0x18240ba86ff03fa 0x41c0f18441065e)))) (q (q (q (w 0x146c14441758aa6 0x2b542eb825d0e76 0x9fc0ba85691072 0x154c220810703c6) (w 0xd1c4df4107824a 0x5d609f843c824b 0x29b20fec9f51325 0x104c5fb425d80a6)) (q (w 0xa8c64383a68513 0x15dc2ba85eb1026 0x16d45f742a39012 0x11061188d78887b) (w 0xce228dc3071741 0x3d4530466f8612 0x9fc3c48d888e53 0x9fe39481450efe))) (q (q (w 0x1dfc13f8be914e1 0x1ca452687868e53 0x182451f47298efe 0x1cde394832f04fe) (w 0x51430486ff088d 0x1bfe3048296888f 0x9fc39d4781865e 0x16c443784ee8f0f)) (q (w 0x1c1c283fb07c2 0x18f461082b11566 0x357c52a8c63018a 0x163c30285eb0886) (w 0x5d43a940c5833e 0x14ba0bac1eb0962 0xcec17f827b0192 0x5d427747898276)))))) (q (q (q (q (q (w 0x19042d282b10f12 0x5d60cf86050c7a 0x10fc1b58347123d 0x5d42ea85d70a7a) (w 0x163c0cf8787018a 0x181417885eb13ee 0x111c3c0823b020e 0x78c3948737065e)) (q (w 0x3163bf814504fe 0x1d4a0bac3dd074d 0x8ec30282b1043a 0x22bc006421d833e) (w 0x171c311856f0a7a 0x67c10e86410c86 0x1cec30289f70b1e 0x2bc06087290f02))) (q (q (w 0x41c2f581e3018a 0x27da062c27f0efe 0xac442a421d838a 0x3162a980c484ff) (w 0x31408385eb0339 0x1d54173876c833b 0x32178c0c5033a 0x15d42bb81c702ea)) (q (w 0x190c2e686250c46 0x1db427d82e707aa 0x67417880af0182 0x208a060c107018a) (w 0x41c45881dd0546 0x16ac6bb4175818a 0x13ec56a85550ad2 0x5d406281071132)))) (q (q (q (w 0x20e40a280c1065e 0x3163bc80c1818a 0x1652083c5451a81 0x15446a041458a96) (w 0x5163b481450fae 0x5d60a28bf10189 0x36b40ba8a3d0ee5 0x20820bac145018a)) (q (w 0xa2c03c860b0036 0x78c062846f051a 0x2d5200dc175028a 0x1d7c3cb805b027e) (w 0x2a040ee82810e8e 0x15644b481dd03c6 0x1e600d80c50bee 0x36b42ac896903b9))) (q (q (w 0x6c06280790bee 0x1e45f9801a80f3 0x194a00dc0c10ef2 0x14ca03cc61b0616) (w 0x189c3148a55119e 0x162c56c8c590baa 0x156455641458642 0x15441eb4175987e)) (q (w 0x127431c419d82e6 0xa8e04c80de83c7 0x115a173c5490a49 0x190a178c41908c6) (w 0x16344d943d78686 0x111e441842c87bb 0x32b2292c00f0361 0xf1c6cd4577831a))))) (q (q (q (q (w 0x53c27145959572 0xa94094811a8b57 0x150c50a460b813e 0x1f143e18543869e) (w 0x2ca456a85a51662 0x188c2f0863d0abe 0x2cc436987b28c53 0x178431e86290b4a)) (q (w 0x2c1c346298c46 0xa94305811b08b2 0x19042e18c7c8e53 0x2b1c3b447298e52) (w 0x23041c847378ed6 0x11444e547378e6e 0x1cdc3be4755938a 0x167c5be818b0eaa))) (q (q (w 0x171c321821d0b4a 0x182c074836b0236 0x115c59680c9013e 0x1ca4301899916d2) (w 0x2c1c1f6841f10c2 0x13a42768ad502b6 0x35d43b88623074a 0x1cbc5138744843b)) (q (w 0xe1c52a81c68e6f 0x2da422b8b2d01de 0x190c2e185710b4a 0x45c09485c70c82) (w 0x13b41d2841f10c2 0x4a6311886509d2 0x5a40948d750e6d 0x101c10e84ed0276)))) (q (q (q (w 0xdac1c8416989d2 0xd3c394860308ae 0x1d2420f88610a9a 0x13a41f683a50e8a) (w 0x5843118ad51aea 0x1cde10e84ed02d2 0x16942cf82770a69 0x182c07785c70c86)) (q (w 0x180c5b48b2d013e 0xe9420f88610e52 0x58427480ef8c46 0x153450045a589da) (w 0x169439787c300ae 0x2b5420381690e6e 0x35d427483ed0c46 0x3bc2764057843a))) (q (q (w 0x1f1a077c12909d2 0x35d427480ef0c52 0xa343c240ef80ae 0x18f43e2855f1a46) (w 0x1f1c3e185e11652 0x40c5b4412995aa 0x107c43087290c06 0x15c077815b0252)) (q (w 0x13b431183a51aea 0x15c369876e80af 0x3be060876e80af 0x2ec2094c1430e41) (w 0x524393416980aa 0x9ea2d2c76d043b 0x3b4503460b808e 0xd8c0c28027001a))))))) (q (q (q (q (q (q (w 0xaac03b86410bd2 0x46c0e182a7054a 0x107c30386230746 0x25b403481c6804f) (w 0x46e1758ae080ef 0x28c230838700ee 0x9c005809f0232 0x584033802780ca)) (q (w 0x21841ea83a502ce 0x11ac20f86230c0e 0x196263805708c6 0x107c30383a5004d) (w 0x2c2c31183d500ce 0x15c231846b10c2 0x25b41a24027898e 0x2c5408b87110ae2))) (q (q (w 0x194430802705da 0x1f1c27a8688804f 0x19e6ba80ee80cb 0x1dc203bc4c90c3d) (w 0xa143bc4027804e 0x9e01380670147 0x45e3b780c10145 0x1f1a08cc4631b0d)) (q (w 0x4643c287c31b62 0x36c43db4119850a 0xa1408c87830f76 0x169a08cc11704fa) (w 0x118c63789770996 0x4ec08041858832 0x9c0c28770854b 0x45e08b81190ede)))) (q (q (q (w 0x46628b81e11211 0x6d20c2cd750ee1 0xaae0c781e1943a 0x154c13e8d410ed1) (w 0x19f2051c7750146 0xac4321842f0abe 0xe9a175c34f10c6 0x215c41c4363909e)) (q (w 0xe8e05183fb0ad2 0x944431816b0249 0x15d4092c6430562 0x15a409243d5874e) (w 0x9c1d183d4824b 0x9f43b481170146 0x28e13e8768804f 0x180c22b85db0a79))) (q (q (w 0x9f62ff888e822f 0x2eea1d1c3d9074d 0x13b42638bbd15b6 0xe9a1eac46b02ca) (w 0x132c58c44f58996 0x170e2e1880e8b4f 0x44202bc4c700ad 0xb4450741118b9a)) (q (w 0xdf45bd46298592 0xb1c19f467d8b2e 0xadc60c4689842e 0x13344ea4711858e) (w 0x155c29947218bfe 0xf4a394c5f709f6 0x35b2397c657008e 0x12441cf4737859a))))) (q (q (q (q (w 0xac00889d28eab 0x3ec0808431085a 0x24944768c808eff 0x17cc05f8af48f03) (w 0x1e546ba87928f07 0x1e1e00087a48f0b 0x3c23c4c5570a31 0x5244b2478b813a)) (q (w 0x1e36161824a8293 0x6760ce85bb1875 0x5bc28181cf0361 0x140e2b48d4e82df) (w 0x1f5e208847d0891 0x30e21d6c3b10759 0x206426047f3876a 0x2026266827c8feb))) (q (q (w 0x1fd2407c6211321 0xf2c41d48138b02 0x20662078c12902f 0x2ac2411c40f0859) (w 0xe1c23048558962 0x2196491842c90af 0x263a437c30b0c39 0x157c47348af899a)) (q (w 0x233e68483849163 0x10fa196c4650659 0x112221fc5f3107e 0x10e2484c411195e) (w 0x17cc3c7491f88e2 0x24962638b2c8f1f 0x3252496c40718ad 0x53c4b2496991c2)))) (q (q (q (w 0x25de24e87e692cb 0x1392412c8250855 0xf724c7c3f30942 0x369c3d0499386fa) (w 0x26fe2ad88209367 0x22604983df0111 0xcb21efc55b1185 0x16c537432d8832)) (q (w 0x180c1be8972938b 0x261c4c483a692e7 0x13824eac9851397 0xaec2bb49f5998e) (w 0x27ee2a98c8e93ef 0x258e09889630271 0xd62500cbad04d5 0x50c19f4a078756))) (q (q (w 0x131c5b441438592 0x178c27d87889477 0x247e05a891e8f13 0x1ca2526c5e11a8d) (w 0x14b627d8c2d0a5a 0x277624e89dd09c9 0x2c121adc35b0871 0x1c0614a5d80b6)) (q (w 0x2c045598b148187 0x297e2328419086e 0x912530c38315f1 0x25824cac5f5132a) (w 0x8d42bb40a5814a 0xc2c1868a0a94db 0x29c62f18b2a94df 0x1ca429a8047119d)))))) (q (q (q (q (q (w 0x1ca62fb855709f6 0x14cc29a804711a1 0x87c4d88d4c808f 0x264e301899291a3) (w 0xe1a540c56b0dcd 0x19c2541cabb16b2 0xd9a026c053009a 0x181c56f40538bde)) (q (w 0x195c39783849563 0x29be1838a6e9573 0x2aee21c80530875 0x18b42b385851459) (w 0x1436284850d03a6 0x33a22b3c4151569 0xe845b6462d9002 0x28b61148bb69003))) (q (q (w 0x2ad62c884d304f9 0x264a229c34908a5 0x1b8c32949938aaa 0x193c1e683908dc7) (w 0xdea563c4bb07de 0xdee1c88397005e 0x2b3e25d83ef09bd 0xa6c31a87251549)) (q (w 0x1c9630987eb10e6 0x2c4a56fc5ff14d5 0x2dc65c4ae58706 0x217605a885c95eb) (w 0xd9a57cc60308b5 0x221458e4b019002 0x2c0614885965e 0x7360e6833c8187)))) (q (q (q (w 0xf02585c0090ffd 0x83c4474b0d8ad6 0x2c4e3108661171a 0x119458188851529) (w 0x57c27548858832 0x2c5e2f58b1289d7 0x2c6600f83bd06c9 0x20da2cac3c50b29)) (q (w 0x3f258ec101001e 0xf8454c4b2b912a 0x108c4404a99870a 0x8fe13b823e8847) (w 0x67c4bf820f04f5 0x2ed438e420f8c0a 0x2206210800b09f6 0x95c28c89130a2d))) (q (q (w 0x242f884fb0912 0x1076210841d0bae 0x107413988810a69 0xe1220ec4fb0c0a) (w 0x14d413d83e301d6 0x177c154800b0e3a 0x181427d823b083a 0x96c49943e38be2)) (q (w 0xf8c11f80af0e3b 0x13ec302841d12c2 0x2b9c0e340af8be2 0x2bc2f884fb033e) (w 0x71c12d8b72847f 0x17c411d809d041e 0x97a107c4fb015e 0x17c40be851703ce))))) (q (q (q (q (w 0x8fc1078c6703cf 0x8ec27d8605015e 0x83e6a5876e815f 0x1dc43b78d4b0ef1) (w 0x5f449981e6847f 0x79e2f8823b09f6 0x2b9a11fc281047d 0x230c1d3425b8be2)) (q (w 0xaa42ef841b14ea 0x14c41c2804504f6 0x96c0e385f10476 0x181411f84fb14aa) (w 0x60400642a98b1a 0xe14138800c870b 0x14e420ec1a307c7 0x8fc27d80af0552))) (q (q (w 0x107429a42a98c0a 0x181411f80af09f6 0x2bc1f1423f8552 0x154c1c942a989f6) (w 0xe0c67f43e380b6 0xd7c53c43838c0a 0xe1428c441d801a 0x79c0e38907083a)) (q (w 0x181429c8533033e 0xaa405785f10476 0xe1627d823f0706 0xd7c1d389071ab9) (w 0x79c00681810a32 0x2bc2f8823b0c0a 0xdf427d83830552 0x22d2057c23f070a)))) (q (q (q (w 0x155405741e7883e 0x17c40be8b92815f 0x1d0c6ba8744847f 0xe1638682488553) (w 0x107620684950d35 0x7c41e8847d1111 0xed419c86530ca2 0xb0c43986131582)) (q (w 0x50e10c81428a63 0xcec31d81ef148d 0x181657d88ed067e 0x169a34dc29b0df5) (w 0x12c33846fb82ce 0xed44434881928a 0x184c43986370dca 0xf44309863908fa))) (q (q (w 0x14b2372c9b50fd6 0x1334524452d8aae 0x1e0e3c18768910f 0x225a457c5ff115d) (w 0xeb433b88e7069a 0xd362c1897b0d66 0xb1c19c81cf0c6d 0x8d462789e6912f)) (q (w 0x7f425e834d088a 0x262c1b887eb0dee 0x1fa4208834c83fb 0x7f4185864d18ca) (w 0xe420fec3711316 0x1b741e4856506a6 0x239c1d78ba4869b 0x117c3384445875a)))))))) (q (q (q (q (q (q (q (w 0x104c41d834d0792 0x2a9422784490822 0x1ad43578c190e1a 0x7ec552434d8d66) (w 0x192224c7eb0827 0x178459440658bc2 0x117e28e852c889f 0xf7203bc62700ed)) (q (w 0x107c49243dd8aaa 0xf7e2f183de8a5b 0x2cd2326c47110b9 0x153433946f78bc6) (w 0x51630081448ce7 0x5ba42ec54b1525 0x152c4e2416f8a8a 0x20961a78824916b))) (q (q (w 0x2cda461c5e514bd 0x3d459549138bd2 0x8e0118d84924b 0x72010c5ef0041) (w 0x80c03f401d817e 0x258a101c0930116 0x35d43bd407580ea 0x25fe2af86e69267)) (q (w 0x36e24c5c0470b59 0x15243bb49c58c4e 0x234c0ff853493cf 0xfaa0ffc5fd0baa) (w 0x1a8c2e043eb87f6 0x1c5c68186e28d47 0x74c4184a479a26 0x1f7252fc2cd1922)))) (q (q (q (w 0x11f431c4a79914e 0x35d43db46158c2a 0x1340804a938f86 0x3ac42b404d9512) (w 0x1e9242bc6070016 0x2a263d687a31a96 0x257235dc6bb0361 0x1fac55284df12f6)) (q (w 0x15a44de899092bb 0xe041ee4ae78bd2 0x17dc27d83df074e 0x17fc2668b2c8703) (w 0x2b60568b4887bf 0x180c0c089011315 0x15543738ae909f6 0x156c30749018be2))) (q (q (w 0x35d406087b89317 0x2cd626589c69657 0x2a9259bc3cb19b1 0x14aa1e4c3c9078e) (w 0xe4a295c1f303f6 0x2ca21c9c395140e 0x15446254b3f8bca 0x2afe55f8ab89693)) (q (w 0x20524cac58b1329 0x103c36048158836 0x2d46218842d081a 0x1f6a5a9c3cd0729) (w 0x150450a4b558aaa 0x12542538a24942b 0x2e043458c1296b3 0x16fc206840f073e))))) (q (q (q (q (w 0x158c6398c9096d3 0x21cc09187248ac7 0x12e4248848509c2 0x112625c84488247) (w 0x10e2242c38f0369 0x89c44e472586ba 0x262e2f1898a913b 0x2ab62f1855b1559)) (q (w 0x32221c2c6b50709 0x2dae386839f0aca 0x184c473869b0c71 0x2ba62f78ae896db) (w 0x251a5b9c5531495 0x2b44333494780de 0xe9a333c5d70812 0x16a62c589c50b52))) (q (q (w 0xe7a568c0b11ac5 0x18142724b7b8b2a 0x137c1d786348c0b 0x1c404743af8942) (w 0x9b454f852896fb 0x2a7e2df84090b76 0x20625c2c3050ce9 0x15ac2d648198b7e)) (q (w 0x2c5e2ff8b16971b 0x152463f8a7704dd 0x33b253bc307032a 0x10e25c9cb51019e) (w 0x31546024ba1876e 0x18ac1574ba581a6 0x1aee0c686ba975b 0x2c1a4c1c4cf1305)))) (q (q (q (w 0x2e8c3e24bb58992 0xec61d8890e9777 0xc1c0ca8a910ca1 0x2a46060877a921f) (w 0x96a55bc0cb156d 0x26225dfc4fb0aaa 0x88c1a24bc988c6 0xc2c150422385c6)) (q (w 0x1ef2150c61b046a 0x101c0484bd7893e 0x20c6665883097d7 0x29b2572c0e715c9) (w 0x148c46c4a6d846e 0x15602a8a3497df 0x10c25f9c347114d 0x325456442498492))) (q (q (w 0xa7402a4bf78e6e 0x36340d981cf1b06 0x5cc2a28d2318ee 0x34d43d04055832a) (w 0x15162d081d6839f 0xe9a22fc58b08bd 0x1fdc41b45a18c4e 0x364418580cb019e)) (q (w 0x275a3fbc1951146 0xaec50b4b1d963a 0x30160b084ec942f 0x441d580cf18d1) (w 0x1394080840f081a 0x22dc493866b01f6 0x2382008c141093e 0x33e4a982cf094a)))))) (q (q (q (q (q (w 0x10b2335c23318c1 0x133402848e196fe 0x1ce45f68742924f 0x83c3b84c098e9e) (w 0x1f2c6a587be841f 0x304e25488b08f97 0x28324eac46313a9 0x10b421883b1081a)) (q (w 0x18e444881d502e6 0x28e2610c6131236 0x1b2c1874a398bde 0x32440e982509847) (w 0xebc4ae4c2d859a 0x21cc16882bd0246 0x1d6a091c4a50c26 0x1dc215ec49d094a))) (q (q (w 0x5cc3ba42d19a62 0x2b844b6495d9122 0x1f1218fc31f1362 0x3043b8496d9656) (w 0x308e3558c229363 0x11c2d84c338fd6 0x2fe60128bf8808f 0x16ca023c4e7008d)) (q (w 0x75c0128365076e 0x316a0ebc5e311ee 0x253261cc829037e 0x27404f8c071862) (w 0x23ac4a7494d81d6 0xd941d384350866 0x9436283b7129a 0x145c2d981df0232)))) (q (q (q (w 0x15142c68b330bee 0x155c27d8245015e 0x108c1d341198bc6 0xe9c483847683bf) (w 0x71c0ef800d06c2 0x17dc08c856d0ad6 0x163452a84d70bc6 0x3d42ab84fb048a)) (q (w 0x114659827a8233 0x17dc08c81a315de 0x2bc3b4814d0586 0x1df43098ac08233) (w 0x464575855f0347 0x2bc3b484fb1666 0xe0c5d587708233 0x23dc28b86c50efa))) (q (q (w 0x90c12081c70ada 0x2954599857f0232 0x178c2ab84fb048a 0xa1c5d587508233) (w 0x2ccc2ab82450afe 0x46439d41df89f6 0x4640ef89570ef6 0x1dac37b8b210ef6)) (q (w 0x4663b582850eda 0xe9a0efc46900ad 0x16e4560424386be 0xe0e2378772848b) (w 0x68e3b681a30ed1 0x68a1dbc62b0911 0xa140578aeb0abe 0x1bdc3bd84fb1666))))) (q (q (q (q (w 0x145c5fc8d568347 0x139c2cf87288847 0x9cc1db443388d2 0xbec1f38539074e) (w 0x258c2778729119e 0x155c27d85e30bee 0x1dba17dc007015e 0xede3b482b110c6)) (q (w 0x16c410888d50ed9 0x155c31582430b1a 0x25aa121c0af0ed2 0x109413983a518da) (w 0xedc1218aff055e 0xd1c37b82fb0276 0x241208c5d1632 0x10cc2b58365000e))) (q (q (w 0x108c2b681c7014a 0x11a42ab8a55015e 0x1dcc2fb85e309f6 0xe0c14286f70ef6) (w 0x1dac2f18b290346 0x100c27941198232 0x90616386b48347 0x1e8a121c2450499)) (q (w 0x1d82122c7a9033a 0x21541ca4273833a 0x1f6a157c05b09c6 0x543b442fb833a) (w 0x5260a48726876f 0x3162211c19d0ed1 0x1096599858b0baa 0x1dd2211c28b0845)))) (q (q (q (w 0x20843b7819d0232 0x1dcc14087690bee 0xb0c43541198ab2 0x10ce0ce87748503) (w 0x4643b544358ede 0x122649081388233 0x139e3ed819d0f79 0x1dc229cca3d0e75)) (q (w 0xb0c4b4454583ba 0xd32315c49d0b3f 0x1daa1a6c92f06da 0x1b7461c46c59aaa) (w 0x218e51e876c90ab 0x1b143b582850232 0x13e66ba84f88233 0x233e6ba88ef0ef5))) (q (q (w 0x1760868ad100b9 0x2ca246ac4b31a0d 0x119421b48eb88ca 0x1df221bc5e50832) (w 0x29b4137417582ea 0xc1c3b648ef84d6 0x2c3a47bc1190efa 0x6c3b745978b2e)) (q (w 0xbfc212494d9aea 0x20c2212ccf911ee 0x362c3bd88f78586 0x1cec3b98119084a) (w 0x1da42f38b28929f 0x1dcc23a894f12af 0xdcc276494f8e76 0x25ae53d811886e7))))))) (q (q (q (q (q (q (w 0x11d44b58b210f51 0x33e439d8773129e 0x253e4a7873b1b1e 0x1db24b5c2cd13ed) (w 0x106c21d49f7851e 0x29b618388f694ab 0x1df247bc8f70ed1 0x12743b74aef932a)) (q (w 0x2c3e146876895ff 0x342c2128bf111ed 0x6c3db44258232 0x1094489874e91ef) (w 0x984148855709f6 0x244e685832f0232 0x244c311862519f9 0xa445cf894f15e2))) (q (q (w 0x342c197811904c2 0x13ec2ab84250e9e 0x2bac12b8be49227 0xa4448985751142) (w 0x342c197811904c2 0x155c27d84250e9e 0x11cc54945758e92 0x35d447b48a188da)) (q (w 0x15d4450844e91ef 0x22a2450c4250fb6 0x15d4212877b051a 0x29ec3b444259142) (w 0x1cec08c8425051a 0x10960698770851b 0xe022bac30717b5 0x1e921c0c58d14ea)))) (q (q (q (w 0x68a450c61319d2 0x13432a41a382be 0x534183852f0196 0x22a61e887f4809b) (w 0x4ca026c04d0ed9 0x464674812117be 0x33a408c49138c26 0x1e8c46e8758929f)) (q (w 0x29448988a1129e 0x4642bf858f038e 0x1df43098bbf0bee 0x3d423b871d1666) (w 0x13ec2ab8957051a 0x1ca2052c7690bce 0x46413085f7008e 0x1e22023c55709f6))) (q (q (w 0x1c12b8517175e 0x1dec0238aa3014a 0x46413085f70dee 0x155c27d87690bce) (w 0x255c14680f508ee 0x1e8c6ba87a4808f 0x255c2348772814b 0x23ca023c0470e3b)) (q (w 0x20a44f480f7128a 0x1dc2394c30714a2 0x1c74023877519be 0xa2c4ab83830ede) (w 0x2a143be40478ed2 0xa3408c860d132a 0x2bba145c04712ae 0x25845d643838ab2))))) (q (q (q (q (w 0x24840e3841b047a 0x2bc4551858f0702 0x119400a84fb177e 0xa3408c82610bee) (w 0x11c4ab87690bce 0xea402643818ab2 0x264c08c8d33074e 0x179c11e89070afe)) (q (w 0x3d4145838108ee 0x71c26b8957051a 0x2bc42c78769177e 0x542fb84fb008e) (w 0xa2c14680470ed2 0x1fe2026c0470706 0x192422f801511fe 0x34cc14680470ed2))) (q (q (w 0x984195428b8232 0x34cc026828b0232 0x11c6998dab009b 0xa2e08c828d01a6) (w 0x2b5c3be88a10f91 0x54578857f157e 0x3d408c84770516 0x135c4ab8769051a)) (q (w 0x33a2145cd33008e 0x2c143b2432b8c26 0x1df2195c05b0656 0x13408c832b08be) (w 0x11c578857f051a 0xa2c22180150dee 0x560238769051a 0x16c00a8b050eb1)))) (q (q (q (w 0x11c1468d33009a 0x11e4a289a6802b 0xa3407a82470a89 0x11943b7404d802a) (w 0x1dd2026c04d0517 0x54026819d0dee 0xcae0ce87cc809b 0x1dec026c04d089d)) (q (w 0x1344a9877a8703 0xe0e08c8015045e 0x23aa20dc49d11f1 0x6743b7444f8bca) (w 0x11de20d877488bf 0x15161c0844f0ede 0x5412381d70a2d 0x75e2ab84fb0bc6))) (q (q (w 0x75a28bc44f0edd 0x2ccc24e877d1162 0x13ec22783810a2e 0x1bec49241d78a8a) (w 0xe9c265837d1276 0xa340b08989130e 0xcac139838188d2 0x11a45904517802a)) (q (w 0x1ed228bc5170ee6 0x1d6a227c517089e 0x113c2348381167e 0x4ec27643818a2e) (w 0x13b2227c30716ea 0x2562227c44f17be 0x464309844f0962 0x1343bd8469002a)))))) (q (q (q (q (q (w 0x1dcc23481750702 0x2fa43b8838303ae 0x1dea00ac119051a 0xc045c2404d90fe) (w 0x5d62fc89748233 0x15720ebc2e50ed1 0xdf446285af0ada 0x1844474428d87b2)) (q (w 0x2d72172c65d0b5e 0x1da21c0c15d0452 0x17145dc4383887e 0xf2425d84de887f) (w 0x16ec282824e889f 0x288447345058b7a 0x184c24e844503c6 0x18b228bc4bb096a))) (q (q (w 0x2fc3b44545860e 0x156620084e88aaf 0x8062c982010cbd 0x2a0a2f1c4b71515) (w 0x9322f3c3a509a2 0xcfc0f786b91ace 0x124427045f78676 0x2fe05f84888c5b)) (q (w 0x1c92244c5c51379 0x1dba32fc471016e 0x4fc35c46f78002 0xbbe17787688df7) (w 0x1da20bdc17b0ed1 0x2e43b442e385c6 0x97e12f87688173 0x1da205dc0bb0ed1)))) (q (q (q (w 0x17cc3b445ed8bda 0x17c62f887688be7 0x1da211dc23b0ed1 0x8f43b4425584aa) (w 0xb7616e8768847b 0x1da216fc2df0ed1 0x6043b4417d82fa 0xa6612382988303)) (q (w 0xa4214ac2470529 0x91c1494291848e 0x60e12381828527 0x1da20c4c2470311) (w 0xbcc3b4425784ae 0x1c76490876885e7 0x1da2392c8990ed1 0x1adc3b447899486))) (q (q (w 0x1f2640e87688d6f 0x1da240eca290ed1 0x14dc3b4487f952e 0x20fe41f87688a6f) (w 0xbe244ccb630ed1 0x21043b442f9848e 0x211642287689083 0x1da2450c2471879)) (q (w 0x1ac3b448c599ee 0x20e041876880d7 0x1da22e7c2470b9d 0x91c0ee48dd978a) (w 0x86123802083bb 0x166a00ec01d0ed1 0x91c4b1459b848e 0x1e3e3c7876891d3))))) (q (q (q (q (w 0x1da2057c0af0ed1 0x91c03a423f847e 0x96e12d876880eb 0x1da2061c2470185) (w 0x24043b44247902a 0x88e1118768902b 0x1da2475cbbf0ed1 0x232c5a140bf817e)) (q (w 0x4fc183887b13fe 0x1eec00a87b88ed3 0x240623585e691e7 0x426274810909dd) (w 0x184c32888a90fd5 0xf2459b83949153 0x24864eb80fc9227 0x1fd2492cb7104a1))) (q (q (w 0x2c40a9493b95fa 0x253e0b6825082a7 0x1f12432c4a910c9 0x97a4a9c8f31aea) (w 0x90216ec23d05ba 0x13245244241856e 0x12c6bf867092af 0x20a44a283030d5e)) (q (w 0x25660a38b65058a 0x1c1433b825d0ac9 0x25ec33a86b3195e 0x148c0cd8235088a) (w 0x26d42c1826f04d6 0x66e2a387eb13d2 0x26d43f584991025 0x12ac439425d90e6)))) (q (q (q (w 0x1fca12ec2c904ba 0x12664398c910c2a 0x173e2e7855b126d 0x1e8c6a988070f7d) (w 0x36ec2af87b307aa 0x11d42e787b71a46 0x11d63dd8b0f0f76 0x26d22e7c2cf0371)) (q (w 0x134432e48139702 0x20e24b0c5ff0c4e 0x2ce460749639a72 0xe9a4bac64318de) (w 0x14f422a837d0ab2 0x266433182790baa 0x9e6266858b138a 0x103c13685671065))) (q (q (w 0x5b468b426d8b7e 0x15662668b0688ab 0x143e1a7850f1049 0x10b421883b316d1) (w 0x159e1da85648767 0x26260fb81fb1145 0x9bc019823701b5 0x6542a48a4110fa)) (q (w 0xc1c357895b0d0a 0x32c40b98566846f 0x1e522b3c1bb1932 0x182a212cd49084a) (w 0x68440f460b808a 0x209a0d0c1c7001a 0x12e409146858972 0x112c069830e8247))))))))) (q (q (q (q (q (q (q (q (w 0x222452384110da2 0xbbc0bd825e861f 0x112e1fb85aa82f7 0x217a2d5c4b50c59) (w 0x283433a8a870826 0x159456787050e16 0x17d458944138c66 0xa6c0ea84128da3)) (q (w 0x78c24e88e7075e 0x3382209c6130fd6 0x4e240fc83b16fe 0x16a2413c06d0176) (w 0xf1c5b545a98aaa 0x269e0578814932b 0x1da24dec46b1561 0xe1a3b4c13f04c6))) (q (q (w 0x17e423481750a5a 0x7360e6833a82eb 0x3302296c24911cd 0x5d24ebca1d03da) (w 0x26d20bac015074a 0x3ac2304a218b06 0x2012514c6070842 0x2e62402c8a30062)) (q (w 0xd1c4bf4a438b72 0x445c0881892ff 0x206620686b10d06 0x1dfa465c9ff1195) (w 0x19123bfc4310756 0x191630885b515ba 0xf161cb83c50ce5 0x2c4a339c2f30c85)))) (q (q (q (w 0x2a0e26685ff0bda 0x22aa542c4a911f1 0x61407748ab8aa6 0xb6c08e40ef8ee2) (w 0x10946de40a7814e 0x4765de84cb04c2 0x271a0c2c59b08b1 0x11bc3bc411d823a)) (q (w 0x47423189b1023a 0x2ef41a1808c823b 0x612046c46f1b0e 0x3014274843b07b2) (w 0x132c637841908c6 0x2343a680c10e8a 0x2362f58dcf023a 0x1cec04683d505a1))) (q (q (w 0x61604682d0823b 0x3d4130898b0529 0x4763ba8185023a 0x1de40c2c0150eed) (w 0x23422f811c85b7 0x195424184c0811b 0x183c3ec411d8ca2 0x154c29f8551149a)) (q (w 0x120c2f484788907 0x19423c44838a7e 0x23dc3e140658a7e 0x154c24180650aa2) (w 0x11d46d382a880cb 0x8223acd7511e6 0x17542eb862314ea 0x6c2b4883915aa))))) (q (q (q (q (w 0x6e046877108ea 0x13ca010c08d074d 0x2f64010856f07ae 0x6c3bc846903be) (w 0xd3c28285088037 0x190c41c855f0eea 0x1dbc03286470562 0x1964c383a68043)) (q (w 0x25d41a184631395 0x6c01080c10ee2 0x8633f801b811a 0x21c423780c50ee1) (w 0x190c4ba856f1072 0x6c68c85d71a72 0x1ec0e3408d8ede 0x190c45f8d1880f7))) (q (q (w 0x1cea00dc01b1a72 0x1ba409d81670636 0xb44010801b0996 0x1da200dc08d084e) (w 0x1dc2010c0f713d2 0xdc434e408d929a 0x115c08284608687 0x251433b8c38820b)) (q (w 0x160425f83ce87af 0xf6c6da43cf8792 0x904386852c88eb 0xadc60e44798c66) (w 0x141624e891a8907 0x1d92284caa10f25 0x1e4a296c2bd17ae 0x11ac1b94551927e)))) (q (q (q (w 0x183e20f89ae86e7 0x2da2319cbe107ad 0x2bfc3bd444f889e 0x12fc1e489cc8dd3) (w 0x1f66143876a8ed3 0x229a438c2ff18a1 0x22fe3f187dd1386 0x23de16784a50c75)) (q (w 0x162c55c8ad911b5 0x317a46dc5550cae 0x14cc29a836b0316 0xa6c30e453381a6) (w 0xc0c10b86b48c3b 0x20a463a833b067e 0x7a611281e89237 0x256a49fc31d0689))) (q (q (w 0x26be674894d87a2 0x1c62129c5b904a6 0xac19d86fb03de 0xb0408080fb067e) (w 0x1bee25388a88203 0x1dec6a58873092a 0x100c5be49b18efa 0x101c45283a69387)) (q (w 0x122c62148a59622 0x1ffc38381c1040a 0x21c20180bf0262 0x2922043c5570016) (w 0x21c04580710e0e 0x1bc09c408797d6 0x1439d408b85de 0x81637a876e8263)))))) (q (q (q (q (q (w 0x100e098813f0ea5 0x132426789c3074d 0xc9c104820b0cc6 0x1dba0d3c1a715ee) (w 0x13343b88d4b017e 0x214403783270276 0x1fec60540bf843a 0x1de405f8a488417)) (q (w 0x4ec0d38a3311ea 0x4c411d8403043a 0x4d46b78a48834f 0x214419282ef00de) (w 0x2fec45243278016 0x15243b780010ee2 0xec0208779010e 0xc9c13d88f50c16))) (q (q (w 0x8ec10e8777034e 0x100c09886010276 0x106098814d0ee6 0xe9c26783fd09dd) (w 0x27c0508b79091a 0x2864b7800d0f16 0xe447a80870409 0xfe3b880a1007e)) (q (w 0xfc2a488f50ef1 0x1dcc10e88870eee 0x4c407a814d0082 0x4c409f87530276) (w 0x2b1441a8706807f 0x2144192865d05de 0x11429e89970baa 0x271400280f10086)))) (q (q (q (w 0xfc300813b0b16 0x2de42d2873a8083 0x198c26484cf074e 0x9d4099871d0b32) (w 0x10404e80e1013e 0x10601f813b065e 0x1d4c043c13f0e75 0x1060208402813b)) (q (w 0x209c38e85990cc5 0x87405d808b10a2 0x3b404e873b001a 0x10407484cd01d6) (w 0x1dca020c03f0276 0x14020809f9712 0x34ac6ac87468083 0x302c14683a68143))) (q (q (w 0x249c3fd8c0d044e 0x27142c58015099a 0x2fc034871c81c3 0x1dbc2f984ef003a) (w 0x101c07087711a96 0x180411d821d0ef2 0xfc02080af002a 0x27c04e873b0276)) (q (w 0x1065c38772803b 0x285200ec0050039 0x1262034c5610762 0x1fac2c185810e22) (w 0x19c205fc6130ca2 0x306435786810512 0x2fc18483350606 0x4fc1bc81f500d2))))) (q (q (q (q (w 0x1bea05fc5490c26 0x3272070c8e71912 0xdb43b440eb868e 0x2914057877681e3) (w 0x327c45441a78a92 0x280a102c7ef1a96 0xccc181881f0792 0x184c0fa82050612)) (q (w 0x160c23c42058fde 0x26d444b80e11362 0x352c3be86130c5e 0x2b240e989fa81c3) (w 0x21cc64884a7044f 0xc2419983350606 0x1dd4057877701c2 0x743be8b89040a))) (q (q (w 0x4c400288f50ef2 0x291c1ce84ac81c3 0x7d465a86b50de6 0x32441da8227017e) (w 0xccc19a830310e6 0x207205fc6130612 0xac419b89fb02d6 0x2fc3f584bf0932)) (q (w 0x17cc2ab87830ee2 0x2e2419780e10ede 0x1df4043809d013e 0x23d43bc801d0262) (w 0x132c1b1401d800a 0x19c3b88a49098e 0x87400e877b05e6 0x27c04e87790262)))) (q (q (q (w 0x252400ec00511ea 0x2fe26888bc810f 0x2ad442889f11056 0x14f2070c5ed0d6e) (w 0x16341be846104ee 0x1e12098c6070996 0x2d42102c7950182 0x2d845ac4227900a)) (q (w 0x17d4410423b8862 0x16ac53142778ab6 0x25b44a94289949e 0xbbe0ab8ad0851b) (w 0xe02192c5ff0bcd 0x17c0a94327880a 0x54e2f086d080bf 0x2aa21b6c46b0ab1))) (q (q (w 0x108442b43798646 0xe762ff89008703 0x275a201c54b1989 0xb0c121442183e2) (w 0x2600480228487 0x1bba011c5d10ccd 0x55c02e44798c26 0xf162a683c48917)) (q (w 0x2e521bbc377079d 0x151c0fe43cf82e2 0x16d4229850c83fb 0x20b43f888ad0caa) (w 0x8da229c307069e 0x11546484499846a 0xfdc1ca4455859a 0x143654386e2895b))))))) (q (q (q (q (q (q (w 0x9bc11a81f704a5 0x1854302425384d6 0xc3a135c4e5078e 0x23641d78079079a) (w 0x2cec51b84491756 0x94a187c6130972 0x184c1838ce903ea 0x15660388b0c84a7)) (q (w 0x4022b0c5f304bd 0x40609f82c11426 0x162c2ea81a50a79 0x2ec0bd45999332) (w 0x19da0bdc5d90b8a 0xbb432045ab9046 0xa3c3d542ed8c46 0x6b22f3c0150e96))) (q (q (w 0x11a427641ad893a 0x18162348b348beb 0xde0498037011d 0x1d0a00cc01900c5) (w 0xa32049c74f0182 0x77622181dd0182 0x305a146c0270e7d 0x3f41198c790062)) (q (w 0x16c0b98c3502ee 0xcc07e41778af6 0xb044a1402f805e 0x16f44e88a1a8c2b) (w 0x65437089fd0afe 0x19765718aec8c83 0x14a333c3610af9 0x200421d843915ea)))) (q (q (q (w 0x14e02984388d03 0x170e20c85c31659 0x23442e1847509a9 0x322c53b44758ad2) (w 0x3b458f8b2e8b87 0x1b4636984190bf2 0x2a546c080bd0019 0x197620c865c817b)) (q (w 0xe601c803d15d9 0x226a377c3070dc9 0xaec1e746f58a9e 0x310a1e7c8370c8e) (w 0x36454646fb91a6 0x295a388c21714a6 0x2b2238ec18b032a 0xc245104769876a))) (q (q (w 0x2a9466688168613 0x13dc4bd86511022 0x17fc49e47858c26 0x18842b7863c8f17) (w 0x164c4b047ff8bda 0x2ad43ff8725074e 0x5cc24f88908e4b 0x1d6240bc7751023)) (q (w 0x1e8c3ff8c6b1022 0xac464a481d9556 0x20743c8822f109e 0xe9a40ec7ff0f52) (w 0xac4321481f92c2 0x127c3ee8569088e 0x34e431f48119022 0x65448c463f8bda))))) (q (q (q (q (w 0x16410c8c52904f 0x45c104807c9057 0xfac2358bcb06fe 0x16ba03ec4cb06fa) (w 0x45e2ce8da30456 0x1e4a104c5bb0829 0x8ae3d1801b004e 0x3f4216820916a1)) (q (w 0x60a104c54700b6 0x15a44d34025804a 0x2d1c4e48ada8307 0x2d9a1bfc46b073a) (w 0xe762ff84cd07be 0x162c4f088c903fd 0x59e0b3822287d7 0x15e40bf835f0911))) (q (q (w 0x88e0b08c0c82ff 0x133458885a10cc1 0x2d143b1435f8bfe 0x32410545798fc2) (w 0x209c137836b0afe 0x82e26681950d3a 0x5944c38bb5074d 0x10c60545a188e2)) (q (w 0x1fec2fe85990a7a 0x13344cc85d50b16 0x20b62b985ae8b33 0xdf41d388358802) (w 0x182c60545998b32 0x5fc076c00d01da 0x249c2b985b30aba 0x25e41c085d70bb2)))) (q (q (q (w 0xe9c2008601099a 0x1de03b83211622 0x16fc2088d291381 0x289c395417f8fd2) (w 0x1e1c3d144118e7e 0x2d0456184568c03 0x17fc33086630bae 0x12741a384308c17)) (q (w 0x1d3c08087648f0f 0xc464ed831090af 0x21820afc15f0e4d 0x164c1d381c7054e) (w 0x202455a884f15c2 0xac43bd82a78e42 0x221e6a5877090c3 0x1dea452ca830f3d))) (q (q (w 0x26dc43248bd92fa 0xab419448658eae 0x107c4b0848d0b26 0x2c4a156c5ff099a) (w 0x289a20fc5ff099a 0x1d64524872d0b4a 0xa343a7448d97da 0x18e418e8bd0851b)) (q (w 0xa9a396c2b105c6 0x15fc50d48c98f16 0x24062eb845691b3 0x190c268857100a1) (w 0x31ac69f8ab5074e 0x3ee58e80fa80a3 0x24666538ac90485 0x79a493c0010ee1)))))) (q (q (q (q (q (w 0x2194452406b80d6 0x248c5d941e78f22 0x51c2494865893a 0x1ce45f6874e8927) (w 0x3ee07d86ae9247 0x1ebc55a881d103d 0x19f456d481d8b16 0x13344cc85d507d6)) (q (w 0x17c447e467d938a 0x2ad43ff881e91fb 0x162c4a1c77b103f 0x25b6168877a92a7) (w 0x1e5a4b7c4f90ee1 0x14ce27d80af0a66 0x19820cbc1971155 0xbfc064836b174e))) (q (q (w 0x17fc6288d910d3a 0x175c1b5864092f3 0x3242ff845b08b2 0x25f60ab8aa68c83) (w 0xaec4cbc61703c5 0x19c450b86ae934f 0xbfc46c49b19046 0xbde0ca826f05ee)) (q (w 0x97a46cc01d0ed5 0x80a05dc0bb134a 0x8f4483420380c6 0x152432082f6847b) (w 0xbdc1b5890085ef 0xbde2a485ff0d3a 0xd3c50183c50475 0x2dfc104423b80b6)))) (q (q (q (w 0x290413483cd046a 0x85c4a48335104e 0x15240ca89110426 0x149629281b48413) (w 0x24aa133c2671176 0x1dea320c17119a6 0x1443a948bb9776 0x1dc43bd89018ed6)) (q (w 0x1dcc0a3833e920f 0x24ae49989070582 0x51c19f82b10f91 0x24cc3b989070ef6) (w 0x1422647c99256 0x2b4c3bd444d8c92 0x11344d2c3b71257 0x1c94070444d9266))) (q (q (w 0x1dc43c4844d0fa6 0x2402070c6491266 0x1dcc3bd8ad3102e 0x11363b880e181c2) (w 0x31ec3c4c9330f92 0xb1c06b47c98ee6 0x6d41c789e481af 0x29641e381f3098a)) (q (w 0x139457d89dd09c2 0x1924476876b003a 0x1e243e48443093a 0x69c49344c58aa6) (w 0x1dcc3e484c50ed6 0x5b46668310834f 0x131631c81b90b6a 0x2b6425788d70689))))) (q (q (q (q (w 0x1f4e2dd8bb28f93 0x13141668311199a 0x1cfa262c49d134e 0xb239fc7910cfe) (w 0x5cc44d81b703e6 0x14141668248805b 0x1274262802d1782 0x1b3435386cb0dda)) (q (w 0x1e2432481a70626 0x1dcc0d38a090aa6 0x138c1e886e0805b 0x10bc5c1838f0716) (w 0x1c6420788230666 0x6c40b686b51066 0x314c6c881950056 0x69e68283050602))) (q (q (w 0x1ddc207cba30ef5 0x110c01682ff034e 0x53468780fa885f 0xb41828301085e) (w 0x2ad43ff89f281f7 0x13163bd842f93e2 0x3ee17f855301f6 0x6b45c587370709)) (q (w 0x6b6161822f0c56 0x2e5a1c2c1191805 0x6c40078385058e 0x2e2a315cc53032a) (w 0x13921c4c49d0712 0x1a9e4ee84e1132a 0x1ad438283890666 0x127418283010232)))) (q (q (q (w 0x1ddc1e987748233 0x18ec0e981b10316 0x12743158119058e 0xc0418280fb035a) (w 0x2bf441d41d3805a 0xccc27084e5078e 0x1274182830110ca 0x12740e980d70a76)) (q (w 0x219206bc02d01f6 0x4662a78119058e 0x35e01680fb01ae 0x36440d3816d156d) (w 0x3c1828301045e 0x314c2a481950362 0x1aac288838481f7 0x1d720d3c3050602))) (q (q (w 0xcfc3e181471132 0x3ec0d381d102de 0x314c0ca81b1001e 0x24cc45d877b0a92) (w 0x35c01682ff0c92 0x46406b892681f7 0x346a06bc02d01f6 0x131401680fb94f6)) (q (w 0x46617f89330ee2 0x3414015805b1065 0x154c0da416f9046 0x1cdc2bb845102de) (w 0x341411789a71046 0x924282416f893a 0x1a8438681a7893a 0x21945cd81b102f2)))))))) (q (q (q (q (q (q (q (w 0x74e669843082f3 0x185c28386bb0629 0x18e45c5863b0b72 0x242c2824249893a) (w 0x9245cd81b1093a 0x12740e9816f02f2 0x1640a884e482df 0x7542824179871e)) (q (w 0x5be2a9816f10ca 0x69e33a8705034d 0xb4324844302dd 0xb64b7811901ae) (w 0x18e431b84a71591 0xb6016877281af 0xb417f87210ef5 0xcfa08ccd4b0ee2))) (q (q (w 0x29243a9416f85fa 0x7cc0da8109112a 0x5bc16482b714b2 0xe9c20081190c92) (w 0x13342ff86610c4e 0x221c01682ff1622 0x1ebc11280768213 0x1ce208cc6090f3e)) (q (w 0xc4a0b7c7410446 0x18dc2b287050d92 0x2c640f442498752 0x1e643c8848905fb) (w 0x88c60443138ae6 0x16c1c2c7411976 0x6d40b58313137a 0xa6c18881f30362)))) (q (q (q (w 0x175c32482490562 0x198431383a70c22 0x198c2c581191622 0x1c842ff84cd1372) (w 0x4246a5877105fe 0x5ec1b44249805a 0x76c12287590782 0x12a42ae85b3044a)) (q (w 0x1eaa0edc5730802 0x1bd44d0879b0146 0x18e414d831103e6 0x182412484ff03b6) (w 0xe9c308857f0c92 0x46458886610c4e 0x13344dc86630b16 0x1dc417f87210bfe))) (q (q (w 0x42601681091a96 0x13a40f9c46b052d 0xcbc13084010c12 0x13343308627074e) (w 0xbfc3b88b110bfe 0x4ec023816e8493 0x13a4277870908d6 0x18e431b84a90aca)) (q (w 0x182a023c4010752 0x1334331858b08d6 0x8fc0be82fc82df 0xa5411fc5730aba) (w 0x5bc51f82250b66 0x98430480470562 0x198c2c586110baa 0x189c1d385730802))))) (q (q (q (q (w 0x17fc4dc8b110cc2 0x11e6a58771099a 0xd140b3813b0635 0x894158874b0af2) (w 0x1eac31c836d0446 0x182427f80c703b6 0x15fc30889b90e42 0x189c1d386630b16)) (q (w 0x1dc426685ff0cc2 0x31e0238b111a96 0x9243b887210ef6 0xbfc0168d4b0212) (w 0x17fc26689b88213 0x4240e4877102df 0xbfc0168d4b0aa6 0xcf40a38906805b))) (q (q (w 0xb0c46c41098ee6 0xcf419c810903b7 0x190a084c001005a 0xe9c2b7876d127a) (w 0x1dec4f88ab509a2 0xe2c29442498bfe 0x6d421684310b76 0x208c32089a7108e)) (q (w 0x4243b6429b893a 0x28ac14d877685fb 0x92417e877313d6 0x211c242429b8212) (w 0x1ddc32089a70862 0x12c424e84df1046 0x12c4270813b0f92 0xbf43b989eb093a)))) (q (q (q (w 0x42608482490536 0x1dec5d18da1085d 0x2eca14dc02d0493 0x11da17ec195153e) (w 0x184431a855f102a 0xbf43bb858b082e 0xb0c13085ff093a 0x42401683390536)) (q (w 0xdac0648ba88623 0x209c520826f0afe 0x1f32189c5ff032a 0xc6e0d8850f0e3a) (w 0x5ac12f80b3052d 0x105c2e285d90636 0xc443af83130f9e 0xac419782610c12))) (q (q (w 0xce414d82c90586 0x141212fc109005a 0x107420d83ef141a 0x2cc038812f021e) (w 0x4ec24e871f09be 0x10419c82c30562 0x1061d4833d013e 0x134c26883a70ee6)) (q (w 0xb414d825f0962 0xc4c280410f8212 0x208c2bb412f93e2 0x97e24e88a3134e) (w 0xedc1d3823f04b5 0x1d2c2c885d50c4e 0x1cb433f86630cc2 0x17fc30487ab15be)))))) (q (q (q (q (q (w 0x74c12f8a2b047f 0x41898773093a 0xb4084810f0492 0x341412f877284b7) (w 0x314c1c68a408537 0x1ddc3e4876c8623 0x138426f813b0622 0x1dcc258802d093a)) (q (w 0x424087824904b6 0x14438f4109805a 0xcf43b9877b0ed6 0xc843d7410f805a) (w 0xc5c3b6425b8f3e 0x42408783118c92 0xcf40ed8338821f 0xc4e02786c083b7))) (q (q (w 0xb408781db0621 0x209c3bb410f8212 0x188413e89990afe 0x76c268836283b7) (w 0x1cbc46341db956a 0x1ddc23b831b87a6 0x1dec13085ff05fa 0xb419c82b103b6)) (q (w 0x134402083a686c7 0x1dec1b184b109a6 0xce4158810903b6 0x1063b9810f005a) (w 0x36842c5888f0ef5 0x15fc41343638bfe 0x33cc3bd87ab04fa 0xd8c4a989a50c92)))) (q (q (q (w 0x46c17d43638002 0x1ddc18d881d063a 0x196c4a1826118a2 0x1fec52d42fb86c6) (w 0xc6c47d85ff0cfe 0x182417e87770b16 0xbec24e82610bfe 0x20b217ec0c9005a)) (q (w 0xe9c18e89ad07da 0x134432d876d09be 0x23bc17e84b109a6 0xbec24e829b03a6) (w 0x43c08485ff005a 0x43b887730082 0x1dc40ed876a8083 0xb1c15f801d0ef6))) (q (q (w 0xb419e83390562 0x1132084c0410002 0xb340dc410f8002 0x28240b6810f093a) (w 0x6e602081090ee6 0x9220edc31d0ed9 0x926000877105f6 0x18d214dc22f0e6d)) (q (w 0x8fa0eac63903aa 0x1dda11fc771082e 0x9a40ca81db095e 0x12740ea85b90c22) (w 0x1040e4802d0492 0x1063b981b90212 0x10401688610671 0xce2084c0010ee2))))) (q (q (q (q (w 0x7cc4c241b98586 0x30341af82ad074e 0x182419e813b003a 0x4240dc84cd065e) (w 0x13b2084c02d0082 0x42449341b9899a 0x198c2c581188213 0x46626689f102de)) (q (w 0xa9c56982450e49 0x96c08c41db9192 0x13341b9411983b6 0x96e266848c83e7) (w 0x89411180770ead 0x2fb40f9838504b6 0x5bc08c81db0c12 0x1334331858b06be))) (q (q (w 0x3d4002873e80ef 0x5ec1c080ec83b7 0x198c2c5816f1622 0x133433085d90bae) (w 0x16ec23f40ed8bfe 0x255450c81d31046 0x1eac07687590952 0x5bc0e481190f22)) (q (w 0x198c2c580770afe 0x4240008771099a 0x4ec20840ed8082 0x8941718167068a) (w 0x1dc0ed80ed0146 0x4084877102de 0x12343a040ed8082 0xc8414a4167899a)))) (q (q (q (w 0x46430481f302ce 0x1db20b3c11917da 0x192418b817b8212 0x72406340ed81da) (w 0x1dc4266816f025e 0x40c0dc412f8002 0x1fec2ff846b08b6 0x1662081c4cd0b16)) (q (w 0x5ec18e8ad90646 0x4bc3bb858b138a 0x1dc407682610416 0xb400080410212) (w 0x23743ca402d8aa6 0x1db2020c9330ef6 0x2ffc56440ed828a 0x19fc3a441099a3a))) (q (q (w 0x333c0008906825f 0x30aa0b7c773028b 0x120c06b87190b6a 0xb0c49282170426) (w 0x23c4253891882f7 0x5bc10b821309fe 0x6e6262816f805a 0x203c46282b116c9)) (q (w 0x74e27f86490f3e 0x74c42886b70ef5 0x5bc3b981b905fe 0xe2419b86a682df) (w 0x23b433a86b50e0a 0x85c3b981b9893a 0x5bc01684ff0426 0xb416981a682df))))))) (q (q (q (q (q (w 0x149a0d3c49d142e 0x74e0f881ed0fa6 0x1ccc3b18bb70f55 0x8545e082b103a6) (w 0x2fb40168211034e 0x13fc50481a78622 0x5be3b9816f01c2 0x74e3cd8c830f31)) (q (w 0x1463ed80510ec1 0x16f411883550df9 0x76e0b98c950e06 0x207c1d3865b00d5) (w 0x2ad421785ed0ffe 0x1dcc0a2806b8ef6 0xcbc0b784fd0bfe 0x84c20d81b883db))) (q (q (w 0x7b43b981b9842e 0x311c0d341ed805a 0xedc67241a7893a 0x1dcc00081a703e7) (w 0x1dc40b781ed01c2 0x203a070c5530002 0x32c584416f8e4a 0x364c03540cb8cee)) (q (w 0xcbc2ff892b09fa 0x382035c0e1124e 0x92417f84c501f6 0x4035877101c2) (w 0x6b418a406b8ee6 0x34144d3825f03de 0xb207dc49d05a6 0x8d408441a78372)))) (q (q (q (w 0x265a084c5b90b7e 0x4241348315141e 0x127416981950332 0x329413688e48213) (w 0x42427f84f7076e 0x3ec0d38777032a 0x40168649093a 0x279c070806b0ee6)) (q (w 0x1e7c0a280ae80d7 0x1cc2057c06b15a6 0x15bc2d784050e02 0x84455a8961074e) (w 0x8643bd858b005a 0x250c01680af00d6 0x1f0a070c06b0b16 0x3843bd80410e02))) (q (q (w 0x1dcc000806b015e 0xcdc2e54041821e 0x12c41d388310ade 0x207c13e896105fe) (w 0x162c1088ab51746 0x104035802d0ef6 0x103a057c0010ee2 0x1ac057824905fe)) (q (w 0xe9a020c7730082 0x2be2e286271502 0x137c1d383ed1719 0x2dba070c4b109a2) (w 0x234c05783a70ada 0x1dac6b584170c4e 0x12742aa899301c2 0xb4108806b0b16))))) (q (q (q (q (w 0x2bc076831a815f 0xb402081b90ee2 0x2be03585550002 0x2bc020849d12b9) (w 0xb40dc80af03e6 0x8fa057c0410002 0x2054070855f122a 0x8442aa89930636)) (q (w 0x1274035858b0a3a 0x3ec0dc877104c2 0xb402080af0c92 0x4bc3d4406b8002) (w 0x9a40f78a3481c3 0x26740d485bf053a 0xd3c41288e51716 0x1ac1db80e1093a))) (q (q (w 0x2bc07d82d30372 0x40168649093a 0xf12020c7730082 0x209464f8781035e) (w 0x1ae3f78213069e 0x102057c9210d5d 0x24343cf40418aa6 0xdfc524885681c3)) (q (w 0x8642668ad30e6a 0x22f43ba8041005a 0x38602084cd01c2 0x162c33e880916a9) (w 0x352c3b8804101c2 0x13fc0e988a481c3 0xa9c64187e081db 0x22f410981db0562)))) (q (q (q (w 0x1334070802d01da 0x20243bd40e18082 0x1dc402080e10b16 0x4643b840e19a96) (w 0x382076c0411a96 0x17b2070c0ed0aa6 0x10420f8ad31b26 0x352c3b8877b01c2)) (q (w 0x162c4e2859881c3 0x29243b140ed8382 0xb410c817b0e66 0x3845f68041099a) (w 0x1cac52481e681f7 0x1cea084c4cd0c5e 0x42401f80051292 0x384197821901f6))) (q (q (w 0x1ce201fc041005a 0x8ec25487231492 0xb410c84d700d6 0x424002804101c2) (w 0xcbc070806b8502 0x104266802d0432 0x1ac3ba403f807e 0xb410c832f01c2)) (q (w 0x10433e8555099a 0x1cca01fc553007e 0x13345fa846b05ee 0xdbc5bf8abc80d7) (w 0x1a7417f83010662 0x84c3a581950416 0x3ee26685ff042e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,12282175540),(4,981893031400808581),(8,436895896790343705),(10,2040039),(11,65288930955623952536486021),(12,83572884054150),(13,139103321989175),(14,100609676443681),(16,38385793128747474153087001),(17,9408911450314413629510),(18,108313439412277),(19,139103321989303),(22,1148534461332889648),(23,4764934151),(27,7674638256168252833927),(28,9076770979996406718599),(31,77076954055213952155525174),(32,1148541064509857877),(35,347125403097079974464046518964948597923884),(37,47830903496711),(38,1134976931260276789),(40,77077433684104754963972124),(41,9039877490748872097924),(42,38387195256942410892484633),(43,1139534415481471191),(46,534838459797035636284502196369),(47,7231862353554964619397),(50,1013429777422991520),(51,16979533911),(52,4612235524109293625421),(53,631418941572174972586041991184),(58,5111655026530485128788836026023989),(59,42373706440183312046115062028939214901),(60,69825297080375),(61,932347388990988431),(62,8781690634309157380249),(65,9408839381174766108724),(67,100609676443673),(68,7637744768020833730696),(69,6383294111765480218676),(70,16980410582),(73,5608368711287790272536),(74,1270064574820999191),(78,85772108046369),(79,123155503390753),(80,1008892088639037473),(81,12953509940),(82,1139528367697559616),(83,42041257451984714689062426465314963603),(86,1098997070629675155),(87,17531453733450004876558340),(89,86321931657268),(92,117108257234996),(93,73751411773992799587835956),(94,76473745542069733964357766),(95,9408979018604690989262),(96,139102516093015),(97,702645114753835061),(98,139104865656919),(99,42373706432749020320318170336841883692),(101,122407318197095717618630660),(103,68725986730013),(107,309521885748574968614087933996),(108,1819489987813892140),(111,3173083187703512612868),(112,1148534461534511189),(114,100615582834820),(117,108310284689493),(118,77077544409622789573968045),(119,16980295801),(120,604179119931968324851485827151),(123,30238717452295),(125,2843658109979120189819289130886395316954079256),(128,35737684910105),(129,1148544913673740441),(130,9076798001593970114713),(131,139095133954101),(136,1130522268155822230),(139,42208120900178022289413845500621602960),(141,16980123821),(142,105785695184723516353790014),(145,38388006895679900590964765),(146,139103589539893),(148,35737684910097),(152,69823805024494279309516983),(161,68723839049745),(164,79169199767577),(169,140204713124062),(175,123705863938064),(179,42373706440183312083008550176358318133),(180,1946361873),(183,1148557008570081332),(186,136904298946775),(187,3837377660584322236441),(188,713082782474016386222479573001),(190,125905692565556),(191,31133308234818612279812121),(192,125905155432500),(193,76473339781261803480842292),(194,2039910),(196,125355399610421),(203,66527366086663),(205,2576175541247389840785158816604182),(206,6778691637),(208,609136625549358421578225959044),(209,1013428677172764817),(223,1819489987679658030),(230,35738289020960),(231,1144039661892517941),(234,68727664771117),(235,106115556941876),(238,9334737114967692730421),(239,1139547610023682263),(240,4686022491054524383240),(241,563017030140862524),(242,103916332499085),(244,8707732500884695056524),(250,563017030409134125),(254,314474553374961569013124489260),(255,77078282337941882249027756),(256,9408965512754483560623),(257,515045321926071078214939230340),(258,1139528365683712054),(260,37783396438940494646927385),(261,77077323003596880587767863),(263,14363033721),(270,79169199546393),(272,1139514613868953628),(275,3394583758415998672949),(277,1139534415010627648),(283,172883549220833401560516293576421726847000),(284,88520953921552),(286,74357940935341591244529716),(288,1842040971433844782),(289,68726725025845),(290,1026937276158443573),(291,1013430326977044532),(297,38388006918205595376345110),(298,12013838388),(299,12684927028),(300,1139547610292166869),(302,314474552710811219017844899869),(305,1823975442948964358),(307,119989724911367083065212951),(309,37782510959200007860224032),(312,8560320698775009263749),(313,1026906482652127260),(315,1148554809546907861),(316,9408947490108898730135),(319,103914653884478),(320,68726255263797),(324,21104030036372685446239567487525290016),(325,136903762042964),(326,8301904111468586385432),(328,105565331324981),(329,136352328237109),(330,136351656902709),(332,136352327991349),(333,68723168157741),(334,33539064520742),(336,571990141984759834),(337,3173213809135472132100),(338,10804731912),(340,1139528367697231896),(341,4686022491054524137479),(343,4990007617582793113794749319610393),(350,954848891298914397),(354,35737148063773),(357,1819487788119474205),(360,16980295892),(363,37478951172067865758367772),(364,106115557081245),(365,983142),(366,9002853371271070253108),(367,139100906020916),(368,139104596902045),(369,106115557072948),(370,631423777755100332456842076252),(371,544996034964373574),(373,1139467887108071477),(374,1139544860841746589),(375,7969700589106730508421),(376,9076811516241478590662),(377,139100905775156),(379,77077212327697062061465655),(380,1135012671898640437),(388,572025879065534511),(391,38388006918203397829484569),(393,3320796782121629925385),(395,106115690905654),(396,123705863938112),(397,1148544913941979318),(399,139101174489271),(402,1148544363515281623),(403,923344037020311688),(405,1026943866785931317),(406,1121514519011033236),(417,9408839333890665144375),(422,11602063208964857975671800951727438177526618636332),(427,2662693),(429,1031443076219510932),(431,1148541614467678398),(443,572025879065714767),(444,1148555360443310255),(445,98531291680774055686422596),(448,8486502191234995904659),(449,959382182505267252),(457,97926828761958441661038596),(462,77077507516135194125549774),(463,224306412503116),(465,119860794851527),(470,57180846399558),(471,563017030140936269),(472,68727664648261),(473,2576135918400793430707230954848280),(475,1026874047126208537),(476,9335065929974206136480),(482,4464566976134622248968),(484,69827377635407),(487,4612077861835096047634),(489,140203236565158),(490,123709488111769),(491,38385793088202432653180934),(494,1108012517295775942),(495,9408852906269715611783),(497,66525151658009),(501,1148555909259911376),(504,436900846203306001),(506,563003284902903825),(513,56631157776439),(521,4686035999657739141205),(522,468430992672219143),(523,1148555359436914878),(527,1148557009576796375),(528,572014334193311791),(529,136902150496341),(530,117659958190103),(537,15301517365),(538,15302557749),(539,136903627808964),(540,118761551593620),(542,554003234286264407),(543,138003005079700),(544,4362559541),(546,572025879132741702),(547,50583239622709),(548,572025878663061551),(549,53332622712849),(551,172884213550892417266390405701732030316568),(552,30240126844950),(553,21104009709398449416876611255142981687),(554,4686036001853809205256),(556,999917878962077846),(559,14227906613),(570,42208120882845048719669029824731029639),(572,572025876515356719),(581,65287787225962336526418065),(585,436899197473005597),(588,172883549220833401560516280063423821479960),(593,53331481591837),(598,468427692258238472),(599,140204511649982),(609,138544975421525),(627,1135032464651026485),(629,8302034751047790207121),(634,1013432526336352460),(636,6510272597),(641,139103724937380),(644,9298113876332685008950),(645,35738289037344),(646,1002842053219675251196144762956),(651,314474552747722727613100892230),(653,70126220505415531740192793),(658,57177826181125),(661,468430990793498671),(662,1135023664799686749),(663,2147688470),(664,4686036000755103023157),(665,40878588658345834333469803795362250777),(667,118761551192116),(668,10201342017),(669,563007134804648013),(673,59380540940373),(674,572017630178107414),(680,7822239228153448603702),(683,117108525670452),(684,8449545647194564173969),(688,7859159749997756579892),(689,4686036001857030864941),(691,1639378990081204277),(698,571992890495148049),(701,55528894283801),(702,9002984003701568995476),(714,468430991934496847),(715,1148544913673674942),(717,5756068781163868618805),(719,563005484933062709),(720,9408852904619844051097),(721,1148553160547639473),(722,105562780213273),(723,8302007728900203085969),(724,1148544913942257870),(725,1824008432324231172),(737,4381532826993512873827626817871910),(739,16980402364),(743,563000534513254429),(753,53332153065504),(755,136896043286552),(758,16980549684),(760,16443547700),(761,16443416628),(762,1121520017173307552),(763,27203708975713964955967520),(768,7896161332229927927872),(770,136904298913999),(773,9408875427566454497470),(775,74357940935341591244456059),(778,562996687028002845),(782,69826370838587),(783,1148555358832697527),(788,4649142491166938611741),(790,563003286044237856),(792,1139538264443338925),(793,2576123542324171673455337029181458),(799,1139548160517480500),(801,16980476092),(802,76473560948477622452265028),(803,4026982453),(805,9408911461860494532791),(806,8301994186211859808392),(811,140203236565190),(814,74357424381469331945603206),(815,1013427027905290373),(817,140203706269886),(818,125355399684228),(819,73752924578173869939130501),(820,213856219611140),(821,549493036447866899),(822,216055242866692),(823,571992890830880815),(824,218254266122244),(825,139104059891764),(828,3318039),(829,224851335888900),(830,1148545463832289495),(831,12953264180),(832,5152286703870708534383355270168713),(834,572017632325853206),(835,59929558425677),(836,68723839180832),(837,3350807),(838,12952436760),(839,3318043),(840,3350811),(843,3318049),(844,3350817),(845,32945590051500394952376348),(847,1013398437112283152),(849,302088200883787143912926838834),(850,3252519),(852,9371648620262064889941),(853,216057927548972),(854,213861052039244),(855,217707194990636),(856,216060075294796),(857,222105241501740),(858,224854020571180),(860,35737685041184),(861,468404601172123684),(862,3350833),(863,139103590424733),(864,3320796782121629925382),(865,468429892288651341),(866,16710549528),(867,3350845),(871,83568722632727),(872,5152358512251300075353120095789191),(873,139102919524565),(874,3318085),(877,572024229395554366),(878,222657145061452),(879,218259904036963),(881,13503588686185123004494),(882,4686036000755103023164),(883,1099008066954502340),(884,138552692973661),(885,3318097),(887,4686036000755103006775),(888,3557138461),(889,3318109),(891,116556353568855),(892,3318111),(893,9408911456361258533036),(895,105565331325049),(896,1139477232956907573),(899,140202833862860),(904,1819489987276972070),(905,1134992872366907445),(908,2213848004917117108228),(909,270245117787734022),(911,85768417058849),(916,38388006751547118986723353),(919,140203236565127),(926,126449676115993),(938,15053106167432971141196),(948,4021840619162602684460),(959,3394583760066339667993),(961,1013428127953821748),(962,2576175536109455283082613892792364),(963,108310284738645),(965,1148557007630377149),(966,562985691106394148),(967,959382182505422900),(997,1144031967324389497),(1003,51133398310982),(1004,16711360566),(1012,56631157776466),(1013,69827377741886),(1014,4685909891720541560857),(1015,68726255427661),(1016,69825297276990),(1017,32946770778245046251143196),(1018,3542202753600629358668),(1019,572013781216305177),(1020,47832447057945),(1021,140203706269907),(1022,13503588675189469765710),(1024,139653010940109),(1025,51682885394454),(1026,34088551882759),(1027,140204713124076),(1029,6174728277),(1030,1067469668241670228),(1032,76776124165537134694277149),(1033,314474552969038610054706028588),(1034,589330793846625478553500041268),(1036,21103462039768473187642116909790756893),(1037,106113677860960),(1040,1121531562716569813),(1041,6174711827),(1042,468429892758446116),(1044,69823350824992),(1045,544992184123187217),(1047,106113677860892),(1050,1071980420131061933),(1051,3691421732),(1052,16980418748),(1053,3320765255823988736044),(1054,123709554950289),(1055,117107988676660),(1056,118211795427380),(1057,369324308247527443),(1058,139102919041076),(1060,1139529467276443796),(1061,15089679859869974413318),(1062,16980271292),(1063,16980222140),(1065,9297843613625530097688),(1066,38386715538020300755476512),(1068,16979435581),(1069,4685909891720541642777),(1070,56630687858713),(1071,69825498669118),(1073,12885696537),(1075,118207768879236),(1076,563017030140600349),(1077,6778486837),(1078,117108257235078),(1079,69826370822199),(1080,105010273116213),(1081,69827377725500),(1082,1121512861085368344),(1083,139104597057710),(1084,1121512861085384728),(1085,571992890495336480),(1086,571992890495352870),(1087,139101979516980),(1088,1787976882969583634),(1089,5570527285),(1090,136904097587413),(1091,14362288213),(1092,4095636601008770613294),(1093,4685909891719199383577),(1094,4685936918815998222391),(1096,50583239565348),(1097,292766964349378585),(1098,10201726985),(1099,563017027993190445),(1102,12483698833),(1103,572010484829143110),(1104,864795044049289269),(1105,34088551882790),(1107,56631627382837),(1108,38388006891177951707627582),(1109,66523675017223),(1110,69825297129531),(1111,1148541614467752086),(1112,130300651741276),(1113,571992890495377446),(1114,56628540112921),(1115,53332018872349),(1116,869298093920936096),(1119,9371981942711529414709),(1120,1026926273861558336),(1121,76473745596112929493098653),(1125,122106193546839783446552605),(1126,136904768676053),(1127,391859901187940405),(1128,139103590424753),(1129,140204578291884),(1130,53332421566486),(1133,1148544913942167745),(1135,62870636653085369849487502),(1136,37782068178787746623897644),(1137,1013431976580464800),(1138,55531511914578),(1139,69827377856604),(1140,623979814585573784367605579829),(1141,127008962355252),(1142,68725651284027),(1144,68725651284021),(1145,116556286443604),(1146,16711606324),(1147,563009333559205917),(1148,6778749013),(1150,574473397570256365454703108148),(1151,105559626096665),(1153,55530035380249),(1154,55531042029593),(1156,563009333156831302),(1159,572017632728326199),(1160,57177826181145),(1161,572025879132758024),(1163,4685968442362645880865),(1164,37782621554081212985098284),(1165,1842042070945407008),(1166,139102516387892),(1167,1013427027301343385),(1169,9297861658260072210456),(1170,46733271146501),(1172,1139538264443338916),(1174,123709555220625),(1175,38387896237737305700835372),(1176,391851654649405465),(1177,8322211925),(1178,97926828761958442332684358),(1179,1139547611433074904),(1180,4827785482278566801817606686490711),(1181,3542202751401538994252),(1183,9408708775685859410080),(1184,16711688246),(1186,2147688453),(1187,7674624745370176069774),(1188,262169),(1189,1026906480974405660),(1190,4095636603756207259692),(1191,4026966061),(1192,572010485164728352),(1195,1148541614735728785),(1196,38386973832963681685839897),(1197,4095636594410358423596),(1199,999917329071923353),(1201,139103590424628),(1202,53330676514833),(1203,7084252354570109820981),(1204,563005484933021749),(1205,37781182613461273455771652),(1206,14363033724),(1208,77077544414117043620905126),(1209,8523409190731657134287),(1210,1139534415213011132),(1211,9372080965826292457557),(1212,77077212323132438330400821),(1213,38387490413869084560539692),(1214,7564011833272793464977),(1215,1099005318040232005),(1216,1121524412534521910),(1217,1148541614534811808),(1218,1013428677844263072),(1219,123709555318944),(1220,61026586763311),(1221,136904567431383),(1222,896273507364388902),(1223,68725986926624),(1224,139105000005820),(1225,127008962699471),(1228,140204511650014),(1229,1040457422433992870),(1231,495453140528324646),(1233,117659959222405),(1236,56631627538470),(1237,1139544861982556283),(1239,2576168107864461350941290377101356),(1240,309512818251381413798393987076),(1241,9371765713852779126809),(1242,69827377872958),(1245,9298194926832661831741),(1246,8302034750498168823961),(1247,1121531562515243221),(1250,140203236532443),(1251,123709958062287),(1252,140202833805519),(1255,7047444454062500708488),(1257,3136320334185749331972),(1258,123709488275616),(1260,283757015711555592),(1263,314469716896762211421487816748),(1265,117112150016204),(1266,53332421550148),(1270,572010485097168925),(1271,572010485097603104),(1274,123314012683421475182051360),(1275,16711360576),(1276,37479061866046405432672284),(1277,66523675000857),(1278,468430992672604215),(1279,69822679752751),(1280,38083524775852071021019158),(1281,55531042111513),(1282,47832447205383),(1283,11953940565911451246596),(1284,4295409716),(1285,19345063877848428137775132),(1286,4021840617514677665836),(1288,134704470204557),(1291,68725651234869),(1292,68725651234845),(1294,69827176046639),(1295,69825296998447),(1297,8707800048278948495422),(1298,3542180230654153293840),(1300,999917328065290387),(1301,140203236507838),(1302,869299194304897169),(1303,125358352932996),(1304,314456114820962973672685223952),(1306,2361444477154332344336),(1307,572025878663061566),(1308,1031442526463623316),(1309,9076811514592278274198),(1310,6510092313),(1312,468430990793490487),(1313,563017579560869933),(1314,15301812329),(1317,57179973926937),(1319,572024229395554336),(1320,572025876515348512),(1321,222105711362097),(1322,1098998720098902164),(1326,6509797401),(1327,572025875844210733),(1328,8523368657785120546951),(1329,314465183056012789434441646124),(1330,50583642480708),(1331,9335151509360161947805),(1332,2398337965299872088068),(1333,1148553159809441964),(1334,572025876515315765),(1335,38385719337267581029810204),(1336,136905708314840),(1337,116004651442244),(1338,1031444175731146949),(1339,549710667369640007405794762807),(1340,9371972879435638014005),(1341,6778445877),(1342,572025878461554743),(1343,609133602681357536392912240786),(1344,1099005318041018564),(1346,68726255427613),(1347,1824027674583752780),(1348,1117010369560707136),(1349,53332622827552),(1351,53332018831392),(1352,117106310848599),(1354,136903627808916),(1356,77078245480472634096861318),(1357,563003286043754525),(1358,9076798001593969721415),(1359,609133602643964089856338354214),(1362,69827377872990),(1365,140204712829133),(1366,140204444524760),(1367,468427692862636064),(1369,130307430326404),(1370,140204712845519),(1372,1148544913942167758),(1373,7969952822025568551044),(1376,563017030878896181),(1379,4686022491057880162372),(1380,4021840609816753848364),(1381,53332622442513),(1382,53332622385169),(1383,69825498677327),(1385,17114833125),(1386,16980590821),(1389,123709689569486),(1391,1148539965200146604),(1394,8523368657784918974599),(1395,1139536612960993444),(1396,1062976521022120100),(1398,9076770979996407218326),(1401,1842020078028251140),(1402,972894627769163909),(1404,8523395679932775022742),(1406,6376087637),(1408,9371972933319761895556),(1409,1121515068766961797),(1412,53330676228118),(1413,8043501078399339823237),(1415,16711360564),(1416,140202833731774),(1418,139104060186781),(1419,1148557008100319445),(1421,9076770979996205965462),(1425,9408960992110882447510),(1426,140202632405182),(1427,53330676531217),(1429,1139537157682937943),(1432,1139547610493419735),(1435,69827377619015),(1437,4686035998007800373303),(1438,9335025395928627650713),(1442,68723168157725),(1443,1148541614534877392),(1444,55528894365704),(1445,139103590383803),(1446,8302007728900203028615),(1447,7969714099905477402633),(1448,50583239770118),(1449,499956738612125704),(1451,571992890495352854),(1453,1121514519010713753),(1455,7563957791726800871560),(1456,4362280977),(1458,436884902144081949),(1462,314474552304838721562902642716),(1465,66525822763033),(1467,423386197419933718),(1469,123314270987379752888311884),(1473,1837521980522930254),(1479,572025878662783005),(1480,563017029805056045),(1481,414377900197208089),(1486,56630687997974),(1488,972894631527817364),(1490,4685972942113311342617),(1493,572025879535558743),(1496,15944596463624),(1505,1139547610292060348),(1507,70126220505421030774784055),(1508,1013430327111753888),(1509,1013431976445812881),(1510,1139534415213011092),(1511,139101979811997),(1513,65289853518024662282641556),(1514,1031443076219551892),(1516,15101280465),(1518,60480052568151),(1521,56628540227606),(1523,204822),(1524,5838921753),(1526,68725181423645),(1527,314470321470447071964445335577),(1529,108308808376373),(1531,309517955854104914440680259630),(1534,47832447107091),(1536,88255422205023813929861124),(1542,123709957972128),(1543,1139534415213011140),(1544,563017029805154349),(1545,1067422939064475677),(1546,67103352950413652806238343),(1548,38386900045993434027507756),(1549,544991085618315332),(1550,4027015221),(1551,123709689569425),(1552,4686035995258887192629),(1553,2361467000100808409132),(1554,977398225181523992),(1555,1121515609998917656),(1556,69825297096763),(1558,69827377405997),(1559,5756068766866458976280),(1560,563003286044024861),(1561,314474552378625695109095997484),(1562,6778429490),(1563,5608350685892620754968),(1568,1648378493358686257),(1572,1130507972356915350),(1574,9076870068535266394247),(1576,56629010030645),(1577,544992183452041224),(1586,51682885427219),(1592,4685941425714160476215),(1596,3800267998004917886980),(1597,563003285440045109),(1599,4685941425713019625527),(1601,56631627522101),(1602,25993934493259411985842180),(1604,68726725238869),(1606,56629010030614),(1607,57177826164761),(1608,69827377856572),(1610,55529364168754),(1611,14160724053),(1612,68723436593188),(1613,572024229798355023),(1615,68726255476821),(1616,69825901322327),(1619,8389091381),(1620,57179973910553),(1621,4685941420764747390984),(1623,68726725271643),(1624,68726724976693),(1626,1819524072808636460),(1627,68726725025851),(1630,8523409194030192042134),(1631,68916446482411162749247630),(1639,436895897461628957),(1640,5838675975),(1641,57179235549189),(1643,37479061866046405432614940),(1645,572025877991931983),(1646,12839492374438441771036),(1649,68725584339004),(1651,727940178934492596553448996869),(1652,572024230267854903),(1653,441397847553171506),(1656,468427692728418312),(1664,123705863905296),(1666,3691421701),(1669,16710631448),(1670,563000536124137532),(1671,4362510381),(1672,3557171245),(1674,15053115172981817532478),(1679,10268180532),(1680,1121501870599700534),(1681,59380540940341),(1683,6509764625),(1684,3557179397),(1686,38386900045998382567800838),(1689,16711688244),(1691,270245117787611142),(1692,139101174472756),(1697,9335151485721735594141),(1700,100061396803607),(1701,8120885333),(1704,131407143190700),(1705,572013781887410229),(1709,4685909879624235933725),(1712,8302007725048287985692),(1716,1121520016233308313),(1719,122608030015634),(1720,8228234233164321685644),(1721,35736074264584),(1722,16979255381),(1726,3557064723),(1727,47830903496723),(1729,69822679785519),(1734,55529364185141),(1736,56628540252182),(1737,15301271605),(1747,56630687752217),(1757,56631627538487),(1759,12214525977),(1761,4362313753),(1764,12684025909),(1765,1148557007831867598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38407d82090eed 0xb410c803f00d6 0x1a7c14b406b8082 0x100417284a909de) (w 0x81c29e837d074e 0x3b433185d511a6 0x1ac2c589c51332 0xcbc07082110c12)) (q (w 0x13342ff802d0432 0x154c01f82610082 0x59c03b403f910e 0xfc6a587711412) (w 0xbdc3bb406b8082 0x1046a58771099a 0x82c17f835e80ef 0x133418c8777181a))) (q (q (w 0x352c01f877100d6 0x239402340fb8082 0x2a7c25481c905fe 0x1ce456f81950416) (w 0x17fc07087410e96 0x1ac03b846b099a 0x1046a5803f0ee2 0x72c063404781f6)) (q (w 0xb410588b505fe 0x352c01f877101c2 0x1ac02387770082 0xc840768ade808f) (w 0x1ae266858b0cc6 0x9e439d8a9d07c5 0x162c3fd85ff137a 0x84403588c1099a)))) (q (q (q (w 0x1dc433e8555005a 0x1de01f80411a96 0x14f43a0836b07c5 0x3b446982070206) (w 0x175403588c100ee 0x19f44cc86630aaa 0x17fc01682110b16 0x352c01f8771099a)) (q (w 0x154c023402d8082 0xfc2016c76f005a 0x99c46a86dd096e 0xadc18280d90d5e) (w 0x8644b28b2707ea 0x24d201fc14f0d12 0x129413540418daa 0xb2023c2c91862))) (q (q (w 0x1cea035c77b162e 0x11a03bc02d12be 0xd7421f4047828e 0x3660678752818f) (w 0x1dda070c5ef0ccd 0x3b62a9876b12f2 0x28ac18d8d930ed5 0x218c39d40ed81da)) (q (w 0x3ee01680ed12be 0xba403982a50269 0x16c0e18753023e 0xe9c1c0873b019e) (w 0x28ac33186270b22 0x3ec53583210c3e 0xb44af85ff00d6 0xb2035c77301da))))) (q (q (q (q (w 0x1ce39d806b1082 0x52c3a9806f0e4d 0x15b40f489490282 0x218c53582e302fa) (w 0x17fc2218073076e 0x21c3b6406b80d6 0x1ac3b940738146 0x4ec1f684f080d7)) (q (w 0x33e02d80ff16e6 0x3b42f9883f0875 0x1ac231841907be 0x118c0678077005a) (w 0xbc41b588af0192 0x1ae035802d0bfe 0xe9c3bd8aab0059 0x1de03584d309a2))) (q (q (w 0xcfa067ca751471 0x159c3b682c314a6 0xea435686dd0e0a 0xfbc26984d1074e) (w 0x12c4270849109c6 0xb62076c07700d6 0x2f4c1dd85c50402 0x2d40ac84390876)) (q (w 0x17fc233875301f7 0x13441d3802d0832 0x138c1f68a9b09a6 0xde207fc06b0962) (w 0x1fc0318019018e 0x574038808f006e 0x1ce43918229064e 0xfb41fb80ed01fe)))) (q (q (q (w 0x17fc01684e31536 0x134c26883a70962 0x1dd2031c07700d6 0x1c7c43580b5019e) (w 0x1d02047c76d0586 0x3ea047c08f013e 0x119c06c80b51742 0xe9c01684190bfe)) (q (w 0x1cec03584d309a2 0x133403b8063011e 0xb403584d309a2 0x18c420873a80c7) (w 0x645854063805a 0xc9c03880370406 0x1c9c3a984050452 0xe9c09d814111fe))) (q (q (w 0x18c566894901ea 0x1ac26884d30962 0x6603584cd0ee6 0x1dd2031c2c312cd) (w 0x1aa43df406b90d6 0x1de00c877c80e3 0xcf2047c307044d 0x1b745318cb5143e)) (q (w 0x27bc27183ef0d72 0x335c32340c7951e 0x2e3c3a940d9906e 0x262432a40ed8ef6) (w 0x30a460e40fb861a 0x1e407d80d881ff 0x206203cc4d9093a 0x18744fc40fb8692)))))) (q (q (q (q (q (w 0x3245f3873a8207 0xf2c0fc883a8213 0xacc15f839515fa 0xfdc2258a8f010a) (w 0x8644b28b2700b2 0x246c5c14085829e 0x25ea087c4bb09b2 0x245c24d848f1a1e)) (q (w 0x46608780c7115a 0x12d41f984db10a9 0xe441898394823f 0x4143608a72825f) (w 0x47c097836b06ea 0x2b3c41184b1096a 0x4d60cb8b50820b 0x4d20a2c6dd14a6))) (q (q (w 0xfcc0a2885f066a 0x41406388ad09be 0x2092082c119159e 0x214393413582e6) (w 0x1b0406e809a810b 0x20ec0fb85b91156 0x245c37187fd06f6 0x294c36c81131a1e)) (q (w 0x1ac4348868b0e2a 0x126c2478b830dba 0x43c06384dd115a 0x37408988428137) (w 0x13c33c868f0ce2 0x1acc35783510852 0xf342c28391072a 0x137404d8d0f122e)))) (q (q (q (w 0x123c08780c7115a 0x6cc0b5805e8137 0xe2c0148035001a 0x102421583470d82) (w 0x4bc1b584611452 0x181c25884b5023e 0x5b4531403581d2 0x22ac027818f036e)) (q (w 0x22b436e8a5316a2 0xe3c0b681b680bf 0x217c4f2892f066a 0x137c1f9805f0c32) (w 0x208c5678035018e 0x110c08280850136 0x3d430380770242 0x5b416a40358ed6))) (q (q (w 0xdbc2da82e680bf 0x1c62042cc9b0b02 0x30a410d8925032e 0x1db206ec1bb037a) (w 0xd43b581058506 0x93402f824e806b 0x1d2435f874080bf 0x8cc36041138e9e)) (q (w 0x292c654805f06ea 0x349c26e84d901ba 0x1b1c35e81131292 0x48408c80851706) (w 0x26a06ec48f093a 0x32ac68a409b947a 0x17c12686c719ae 0xd4406f82331afa))))) (q (q (q (q (w 0x292c65480ff005e 0x2f9c4a484dd09b2 0x37404d811300b6 0x48424e849b033a) (w 0x42464b845a805f 0x335a02fc6070962 0x2d4401885b703c2 0x224407f842d088e)) (q (w 0x104c39d805b17ce 0x2b3c09a853900be 0x1dac01a847b005e 0x110c26b860900ee) (w 0x4943b0402f8242 0xbc296849f033a 0x2fb440887e68063 0x333c3a940358ece))) (q (q (w 0xac4573405f805e 0x111c3cf834702d6 0x1e645f684311122 0xa0c3ac409b8eae) (w 0x13c155883a81bb 0x2d442db83490572 0x1bc445b8431088e 0x308a027c4b501ba)) (q (w 0x1fc415c864f03f6 0x1bc445b84470b6e 0x2b3c02782830eb2 0x1d82027c1350136) (w 0x2b9c3a4409b95ce 0x248a04dc09b14ba 0xac404d876514ba 0x111c610834702d6)))) (q (q (q (w 0x17c02784311122 0xd40188135159e 0x2d4a017c019005e 0x6ac063888909ba) (w 0x43c41b81190caa 0x1dc6c183071166 0xc624d848f005e 0x314440289d30d45)) (q (w 0x1e430d830b149e 0x1274682822f01b2 0x13e6c1849b091e 0x1c046e488390fb9) (w 0x674027405f8fce 0x1274018805f009f 0xc6090802f0032 0x17e03b8acf011d))) (q (q (w 0x3645a881930539 0xcc22840798c8e 0x104c28b89b112d6 0x1e2047c87314be) (w 0x48403b8d83159e 0x4d44118d05011e 0xc402f80771b06 0x140c3b04031805e)) (q (w 0x3144229816b0ec6 0x123c183810f106e 0xaf424f804f093e 0xbc00c80710a5a) (w 0x3ec218404f8062 0x1d4c56786f1116e 0x64221804f006a 0xbe3b78031005e))))))) (q (q (q (q (q (q (w 0x283436a8359158d 0x326464a870b02e2 0x8c465882bb0ace 0x124425086130376) (w 0xd60f8895a8063 0x2ad440380bf02a5 0x166c061865c809f 0x1cec05a875280bf)) (q (w 0x1de451e876f152a 0x1efa03cc49d094a 0x1f72047c7bd009e 0x156c14888a700a2) (w 0x2a544668347016a 0x146090808f086e 0x175449480250a29 0x2fcc21b402595aa))) (q (q (w 0xb6c08387bd0137 0x2f205fc0790ef2 0x1dbc05ec4650da2 0x192426b877b0522) (w 0x1e43bc82db00a2 0x156c5984051865e 0x2d6c3de87b70187 0x1e405f805108da)) (q (w 0x2c0c02f40518ef2 0x17e20c8465152a 0x71a05fc5f9002a 0x22842ea86250c62) (w 0x1edc5e1855b15aa 0x17c3de40c7817e 0x17e2fc8015018e 0x156c4c08d530fb9)))) (q (q (q (w 0x11b40278b31050e 0x3662ad88cc818f 0x17c06387bd0fb6 0x370c3ad40c7865e) (w 0x363206ec0bf0e86 0x26c3ad88790582 0x14406380dd01ea 0x14616d877900f2)) (q (w 0x17842ad85690049 0x9451e8748804b 0x1dec2f082e10382 0x354c3b540c7833a) (w 0xa1c2ad88bf01bb 0x11b400a804f1662 0x1ce2063c77b018e 0x154207dc49f147a))) (q (q (w 0x1c407d82871aa6 0x109c063852d009e 0x1e43bc82db00a2 0x2754095897480a3) (w 0x1f343db8071979a 0x1e404d876e80f3 0x178417081c1004a 0x1e602880150eee)) (q (w 0x21ac3b9898b0ee9 0x5d456d40c78586 0x3fe3028d6901f7 0x1e4063c0c70ef5) (w 0x94195407980a2 0x32407c873a8213 0xda400383870222 0x225409d812d0782))))) (q (q (q (q (w 0x68c31e8d6909e6 0xe9c2b7884f0802 0x262c234860503be 0x542f084270ee6) (w 0x1e603c805101f3 0x1cea087c0510ee5 0xe9c0d182c30292 0x1dec234860502ea)) (q (w 0x43c07f810f00f2 0xf0431281e480f3 0x213c1a3863d1142 0xe9c453856f0802) (w 0x77c2f0860500be 0x2fc3b7405f865e 0x156c2ea8630821f 0x6742b887cd0c7a))) (q (q (w 0x1dec088c5e10212 0x20d2089c75f0952 0x18940e3859d113a 0x213c31e88a1022e) (w 0x18141d3856f0802 0x77c02785e1002a 0x44c197877b022f 0xb0c4c5894a8233)) (q (w 0x271c07d411f8952 0x3ee23484cd09d2 0x43c089811f0231 0x1f32087c07900a2) (w 0x543e788a701b2 0x44e3da8437068e 0x1f6208cc32f022d 0x13cc09d833b060e)))) (q (q (q (w 0x18140ba83a70802 0x44c08c871308da 0xd1c53a8a788233 0x221421b84cb098e) (w 0x5408c87bf0fc6 0xcaa089c11301f6 0x1dec2368b310ab6 0x358208cc75f0952)) (q (w 0xe9c3bd84010952 0xcbc3028175022e 0x43c089811908da 0x1463bc805100f2) (w 0x10041d389c50649 0xa4203ccb471392 0x2032087c7a3017a 0x230c2af88f31a46))) (q (q (w 0x144317810f162a 0x1d6a087cb310ab6 0x1924219810f017e 0x1d0a087cb310ab6) (w 0x422089c7b514ba 0x91408d8113093e 0x156c0878121017e 0xaba084c0511662)) (q (w 0x30d43a4873107ee 0x29c4580410f8bf2 0x17e420c84371606 0x1eba089c76f0c92) (w 0xcaa08cc7a7093a 0x29c4273811f893a 0x17e40848113084e 0xf9c30685b08227)))))) (q (q (q (q (q (w 0x2f3c17683a707b6 0x4962f08877043e 0x1eda095c49f04e5 0x49409588f3020e) (w 0x41e08d8465004a 0x1db408381110f69 0x41e089846500a2 0xa2a088c1190f45)) (q (w 0x44c08387730986 0x44e3748772820f 0x1edc02a82850a11 0x29c447987b50e86) (w 0x42402881110bf2 0x139c08f8107110a 0x22142fc810914e2 0xa143c94109820e))) (q (q (w 0x309c47987b700aa 0x46c012843280ab 0x1db408d802500aa 0x41c44280510886) (w 0x41c44281130212 0x348c42c8d8c80ab 0x4264298742820f 0x23a089c2cd129d)) (q (w 0x943ee819d0136 0x13c3d887e30236 0x23e028862f002a 0x24fc116813b021d) (w 0x196416c85df03d2 0x73c2d185af0b26 0xd9c51783bd064e 0x624466853f1566)))) (q (q (q (w 0x10dc00a8a7109fa 0x3414285f90072 0x221405f80ad1606 0x43e20c84650bca) (w 0x1ba208dc9770f7d 0x144047876d021e 0x1563bc877300aa 0x1e72047c01306b1)) (q (w 0x1d0a087c01b004e 0x108c4c0411f985e 0x6c01389370456 0xa92092c4690bf2) (w 0x1dec08f892d112a 0x58405f8051024a 0x5d41d3840109e6 0x1de402a84690c0a))) (q (q (w 0x29d202ac0510eda 0x2c6c04d87a90da6 0x2c0c055800d01ce 0x1ebc20c8437152a) (w 0x1d6424f84a50f46 0x3d42f3846d0bf2 0x1de414780510f4e 0x41c3d4409b80aa)) (q (w 0x2cc4143855b0f22 0x11b404d8b5b0222 0x3d43bc85e7051e 0x348204dc05100aa) (w 0x1ea43bd80631b1a 0x3fc147898b022e 0x14402a87790136 0x10341a48a0c80a3))))) (q (q (q (q (w 0x15621684310c6a 0x38204dc4d31649 0x163403e40ab816e 0x2de2358b4c80fb) (w 0x3860c884210369 0x15ea07fc2c1088d 0xac42234107832a 0x1fdc3be41179786)) (q (w 0x1de44a0873b030a 0x27540b080be824b 0x1f340ce87b4817f 0x496092876c8257) (w 0x1dd2096cab51b95 0x543bb876b020e 0x41c61b8748820f 0x17e42328a71050a))) (q (q (w 0x1e2c5e141078ef2 0x1c9c4388a2c825f 0xb3c3a989490296 0x1dac3b784470562) (w 0xa1409787770ef6 0x41c39d8435002a 0x41e3bc812500a2 0x1dca097c98b0ee5)) (q (w 0xd0430540bf817e 0x5423484cd0bea 0x4d405f812a826b 0x4943bc8107025e) (w 0x26c13a8b22817f 0x2fe05f876c8137 0x2cc4083c8f10ef5 0x1ed2092c55b08ca)))) (q (q (q (w 0x28f4083898b022e 0x2fa08bc73b024a 0x2f43af4125947a 0x1c402f40bd8ef2) (w 0x1ddc6b980bd00bf 0xa443178427002a 0x16c0268779065e 0x18bc02f404d80a2)) (q (w 0x13405f405f884e 0x31c3bc404d824a 0x1343f187d500be 0x49405f8779002a) (w 0x3fc07c8760809b 0x41c08b845f0f6e 0x1443bc8125009a 0x2522026c73b017e))) (q (q (w 0xa4404d839d013e 0xcbc00a841908ca 0x4bc07d812a80bf 0x13405f805f024a) (w 0x1f82026c73b0ef2 0x3743bb405f94da 0x27dc00a82870efa 0x26e64187a880e3)) (q (w 0x1eac05a8bf30659 0x2f614787a9002a 0x8bc05e80630495 0x1ea43c887af02e6) (w 0x1e3205ec287051e 0x8bc3bd877502e6 0xa1c09680bd0ed6 0x11b40388325155a)))))))) (q (q (q (q (q (q (q (w 0x26c3d140bd802a 0x26e14780150f56 0x13c3ba859f0ef5 0x1c455680bd0136) (w 0x1443bc804d08da 0x21cc3f98636809b 0x2224552404f8c26 0x1c61818a6880a3)) (q (w 0x13b427984c9183d 0x237c01b807e8137 0x23a417c81d900de 0x1c1c5e540378272) (w 0x1fe0b18471130e 0x17bc07280ad0915 0xe941f48cbf0012 0x11c4275815b0742))) (q (q (w 0x1dc2004c0b5123e 0x27dc36740bd809a 0x2dda05fc22f17c6 0x31e25c868517de) (w 0x2f43bb8da70ed5 0x18ca06ec779002a 0xa1406e40f99afa 0xbd401240ff8ef2)) (q (w 0x962b487790c86 0xcea07fc0ff0ed9 0xb04449894500e2 0x94410875e80e3) (w 0x1de406e85fb0ab6 0x33406880710eea 0x2f407f8a3d0a5e 0x940b980f8804b)))) (q (q (q (w 0x9607f82db0a96 0x1dcc237883d0439 0x28f43bc80250276 0x3441eb402581fe) (w 0x13a038c52f019a 0x1c6a027c4bd097e 0x220c3f440d188f2 0x1c409f804f0586)) (q (w 0x109c012877b0586 0x2f416d80ff147a 0xe7c2c08baa804b 0x18b44a284a115e6) (w 0x12e40a68b0912a2 0x334469687e8809f 0x21745ce80cd0816 0x96012876e80e3))) (q (q (w 0x2f4012807105b5 0x1c651e80fe804b 0x1efc3ee89bf0fa9 0x1dcc13b877481f3) (w 0x3742fd802501f2 0x3e63b7877900e2 0x864393815f0135 0x1dcc3a9846f1692)) (q (w 0x1df43bc805b01fe 0x9407c8d730ede 0x1c6038805b01fe 0x192a012c0250ef9) (w 0xe9a04dcb110b22 0x101c4ab809b0ab2 0x1dd45b0855b0e4e 0xd1c01287730ea6))))) (q (q (q (q (w 0x31ec30a82db10ba 0x1de40388933033a 0x9607f80dd017a 0x1c6026888d0ee1) (w 0x2f63bc80251a15 0x1cec14380710ed5 0x6143be8779004a 0x1cea038c0bd0ef2)) (q (w 0x2fc2f340dd804a 0x9402687710ef2 0x11cc5568774817f 0x1c6038877901ba) (w 0xa1c0388dbb0ed5 0x1de4026877101ba 0x1f8a038c76f05b6 0x17e3bc801500be))) (q (q (w 0x23206ec7d901b9 0x1dcc3bc877b04b2 0x354c3be408d809a 0x37431780bf00be) (w 0x17e0388779011a 0x1dc416d8dbb0ee9 0x17c55680dd009a 0x1de4038877308de)) (q (w 0x233c05e405f8ede 0x1b14026877100be 0x2bb2012c0250ef2 0x3f41f180c906d6) (w 0x16c2318c0f068e 0x329c057404d8c06 0x19c202fc22f1a52 0x26d2038c6a519ce)))) (q (q (q (w 0x23661187eb129a 0x159406680710e11 0x90c07e8177076a 0x154c66888f11a1e) (w 0x1c65f4805b004a 0x25ec41d852b1369 0xddc6508445185a 0x9465383710a8e)) (q (w 0xa3400d874e815f 0x2fe03b8024817b 0x1dc3b840cd8ee2 0x1e5400c87a081bb) (w 0x1dbc175877481f3 0x1f8c00c87c481ff 0x45e0ee877a820f 0xf8c0c5836b1335))) (q (q (w 0x1b9c0b583470366 0x154c2f485690a06 0x182414a412580b6 0xc7c6a1412d804a) (w 0x1db42f58753025f 0x28f452e89490276 0x4d60128553005e 0x942a986f102ed)) (q (w 0x1d7c0978298828b 0x1f3409d85eb028a 0x98409a89490256 0x943048125025a) (w 0x3fa095c7710eee 0x13409280250aa6 0x1ddc0958771004a 0x3fe01281170ef6)))))) (q (q (q (q (q (w 0x17642bd818b1271 0x204a08bc4b10baa 0x293c3718587096a 0x6d2092c613131e) (w 0xe3098a1d0006 0x115402f8ca70119 0x942a980ff0006 0xcd44a4405f80b6)) (q (w 0xed41818ac91692 0xb0c560853110e6 0x16c22a800300be 0x9407f86130aa6) (w 0x1ec400c87a48007 0x23600180cc80bf 0x3363e080190fa9 0x28ac3ba8117095d))) (q (q (w 0x1dac3b688db062e 0x2fa43bb877d0b16 0x1c404684430006 0x10ea001c0ff011a) (w 0x106423184391422 0x108468889f880e3 0x34a464782510462 0x53452e854702e2)) (q (w 0x33aa046c0251292 0x3fe08189f90a3e 0x35f404c824d02da 0x3f404680df0466) (w 0x151c02d80e10fee 0x944a4814d14ba 0x148c4da408d86ea 0x44c51a8c23036a)))) (q (q (q (w 0x3843fb808d194e 0x534693854700b6 0x932046c0251292 0x105451a85bd1852) (w 0x2660128547032e 0x26438d8c2913f1 0x5b46888c8e8133 0x2646538c3281bf)) (q (w 0x5340468b7309b6 0x3f44a48a5d1a4e 0x16c07087f701be 0x1302046c0250a8e) (w 0x148c08e40998c32 0x28d461186f9036a 0x2340b482b90596 0x37c1ba871b06de))) (q (q (w 0x151c3fb805b01c2 0xa8c07f4117804a 0x45c4fc82311a52 0x37c1ba871b01fa) (w 0x151c3fb805b01c2 0x26432840ff804a 0x1be44888523122e 0x3fc0df8333066e)) (q (w 0x25241ba836f0e36 0x151c02d80e101be 0x105204cc08d004a 0x3fe38d824d0b7a) (w 0x65c66985ab011d 0x49c51a86d513f6 0x25240b482b90596 0x16c07e80df01fe))))) (q (q (q (q (w 0xf8c5b983ab0a8e 0x2040da408f804a 0x170434c852102aa 0x1fd450384810dae) (w 0xa7c6148d291276 0x40c4fc85810462 0x2340bb8949011e 0x37c3fb80e101fe)) (q (w 0xeac2a3805b01fa 0x9404c83e316e6 0xfe466e8822811f 0x65c66986710726) (w 0x1abc36a86eb0de6 0x2d8422081bf066e 0xf8c1d5808f0202 0x5dc4a4809916e6))) (q (q (w 0x1fdc07080ff011a 0x151c02d80fd01be 0x2b24657408f804a 0x1be42c084c10736) (w 0x1acc61186530ca2 0x23c16182bb0c26 0x3840bb808d01fe 0x37c02d80fd0fee)) (q (w 0x9406e80250a8e 0x13bc3b9408d8006 0xfb44a4813b09b6 0x21741d5817f0962) (w 0xdc42a38b730b2a 0xe001808d004a 0x27b45438a8b0db9 0xc39d408d8946)))) (q (q (q (w 0x2cdc1a5850c8007 0xfdc30984ad072e 0x2360a3808c811f 0x2b2460c854d0699) (w 0x7f440940998c26 0x32841b8844506ee 0xe4206fc0250a8e 0x3f61f984a11a1a)) (q (w 0x4940a88059011d 0x1aac35986950e1e 0x5cc64c8b8f1b06 0x285a047c0250aa6) (w 0xc601285530062 0xfec2cb809b0635 0x2dea04dcab90aaa 0x456489351212))) (q (q (w 0x1ad436b8371004a 0xe54167817881ff 0xfcc25080fd0722 0x154c359869701fe) (w 0x102080c371004a 0x159c506870b0b2a 0x285c65883ad0fae 0xdc401285530002)) (q (w 0x84c29583388083 0x18e42c4843c8207 0x1ad41cc83ad0e2e 0x942a9804101fe) (w 0x31e2020c0af06e2 0x229c4d48c9506a6 0x9c3ac40418082 0xb43df40278ebe))))))) (q (q (q (q (q (q (w 0x3fe2508754815f 0x290c5c8411793ea 0x496016877c823b 0x2462068c2c301a1) (w 0x24cc04941138226 0x49e1f589988127 0x306a095c16513a9 0x49a096cb370792)) (q (w 0xa093c3fb099e 0x49c2d44105820a 0x119c20c8af8824f 0x19e033877a825f) (w 0x4d620c80b517a9 0x51601286090525 0x52641482c11a6d 0x29520a7c467005d))) (q (q (w 0x1d4a029c0b500a6 0x1354029871f0292 0x9400c80031002 0x2c6c32e8029000e) (w 0x257c30380e90832 0x259439340078006 0xbbc09b82b100a7 0x7c2f580ed0006)) (q (w 0x121c55d84390876 0x2984436880109aa 0x257c0128019000e 0xc07484191636) (w 0xbc3b681450c0e 0x19ba003c773004a 0x1c05f40ed8426 0x1e0128003029e)))) (q (q (q (w 0xed4454830301ad 0xa046718c9110e6 0x1dca06bc0ed0c26 0x3b438d4007800e) (w 0xdc03040ed9a1e 0x2c6c0388af5145e 0x4d448f88490072 0x56c235810d0832)) (q (w 0x25f41d340378006 0xc0ad846b0b4e 0xefc2e48a668073 0xe9c22e81c3038a) (w 0x2dc60a803d1ade 0x4cc01c80610016 0x1dea005c0170272 0x28ec158800b0586))) (q (q (w 0x11ac074810d0c0e 0x35a005c00302b6 0x135c3b7877b08aa 0xdc00580490886) (w 0x11ac074810d0c0e 0x1c0a2800302b6 0x62c6248ad4802f 0x2d240da82ff0eea)) (q (w 0x1c9a01bc2190672 0x5c01b8039907a 0x3a408680490016 0x1c0ad846b028a) (w 0x1dea005c0bf0006 0x181c51d83a70772 0x34407682b1028a 0xa40ad846b1a1e))))) (q (q (q (q (w 0x340738007016e 0xc00580a90162 0x2e012844301ba 0x1d4c0948d010071) (w 0x2c001800708d6 0x1e01285530eda 0x29c4c8400b8506 0x197400685cd0ba6)) (q (w 0x32423a80ab10da 0x9400c8d911b26 0xc20c8b3d07aa 0x5e3bb80070da6) (w 0x5a014c02f0049 0xf543b9802908ce 0x5e00380030ef6 0x1241a38cf11591))) (q (q (w 0x3fc086857d11ce 0x364c35a80c90bde 0x2140188d9114f6 0x20bc3a98777016a) (w 0xa6c0038003171e 0xbe21380251b06 0xc017812b0ee5 0x1dca00bc017000e)) (q (w 0x1c001802907aa 0xbc2338016805f 0x9422180dd0006 0x1a0408640178ed6) (w 0x1064572886d025e 0x17ac3bd402f88ce 0x1064572886d0876 0xc60018467002e)))) (q (q (q (w 0x219c055808f0ee9 0x3d45c7882f005e 0x1c19780250032 0x135c00184670a3a) (w 0xa6c00b844301ba 0x192017c0250062 0x2c6c40d87731476 0x119c00b8603000e)) (q (w 0xc601784190006 0x25cc32f8bc9074d 0x38c3b9800d02ca 0x106457280070062) (w 0xbc0018467002e 0xf5400340178052 0x1dac00180170ee6 0x942a980030016))) (q (q (w 0x2e5488770800f 0x1db200bc007004a 0x212c07f40299676 0x200c44f8cdb0066) (w 0xc0c5fb85bf0466 0x12e44398c91075e 0x3d42248613146e 0x1dc2017c2c30006)) (q (w 0x31941e74031800e 0xf3a019cd830972 0xa6c1178a0101aa 0x45a019c0330c8e) (w 0x1640a8898f0bc6 0x19a40f78693036a 0x2ff445181710cf6 0x3d4019818d0d76)))))) (q (q (q (q (q (w 0x2d141178a050006 0xf3a019c32f0062 0x329c35786df0cd6 0xa6c06f86131b06) (w 0x168201bc03114f6 0x11c40b2877d1306 0xdc01987730006 0xce3b58017028a)) (q (w 0x9401986f70061 0x261fe80088067 0x1dcc00b82c300a5 0x40c07e8112806f) (w 0xe601882c306e2 0xf841f289470df5 0xf4c32b83ff033e 0x1df43bb858b1572))) (q (q (w 0xe40018157000e 0x1dcc00b802f09fe 0xdc018803304c2 0x1d4c00b82c300d6) (w 0x1041ee8732800f 0xbfc19c82190426 0xf401d81c904f6 0x17442ee864d00ea)) (q (w 0x10ec072800d0012 0x2b452a836114ea 0xcc05a815b123e 0x9401880c1065e) (w 0x1c23880170586 0x1dd43a985ef0006 0xca003c0170502 0x1e0038009820a)))) (q (q (q (w 0x51c25185e30bed 0x1dcc00384930582 0x644294400d8062 0x2ba43d583710202) (w 0x157c50b811d01ea 0x5ac43485b511ee 0x12944b487a90b9e 0x48403180030ee6)) (q (w 0xc406087af000e 0xca006c00d004a 0x36001800d0506 0x21cc23c84ab0225) (w 0xb3c435877d059e 0x1c9a00bc007002e 0x5c03f80070252 0xe0048003001a))) (q (q (w 0x1e5ee8ca112f5 0xc400080030edd 0x154c0124003804a 0x12c453b40038006) (w 0xc1c0ca85c28013 0x5e0018840801b 0x1de4012c003161d 0x85c292866c805f)) (q (w 0x25c06d82370d06 0x21f41378375046a 0x16040ca8c7f0b06 0xc61838553121e) (w 0x2e01780170015 0x82019c0030479 0x1cea010c307027e 0x21c14b40378016))))) (q (q (q (q (w 0x2c01b8609065e 0xc4b140398006 0xec01c876c8077 0x30a01cc7790ef6) (w 0xee3bd803908ca 0xf600182df1695 0x1cac1f6889d0b65 0x1066d38acb09c6)) (q (w 0x12e402087f90f35 0x1f3c6d387968083 0x1db4050803d0082 0x156c48e88f51a66) (w 0xc12c80150ad2 0xec3b880370016 0x1f8a005c77b0072 0x5456988f51366))) (q (q (w 0x1dec01b800b0006 0x2e01d80390ee2 0x1dc201bc0030d19 0x2cec0054039802e) (w 0x124407888888077 0x100c18683af16da 0x154c0918a37154a 0x17c425c803b0f5a)) (q (w 0xc05c800b0c26 0x8b40b585608077 0x256c0c6887d0362 0x225c15882b7006a) (w 0x184c4da8c710dca 0x154c01ac003060e 0xd6c12383a70786 0xc00584710172)))) (q (q (q (w 0x1db43bc803b0ee6 0xe601b873b0072 0x1c5c358824101f9 0x290418285890e1e) (w 0xdc44cf84b70966 0xee2a981950806 0x18dc31a824101fd 0x7fc0f585ad0abe)) (q (w 0xf6454c81a50c22 0xc6c2fe858b0786 0x2ae432b83d30e5e 0x1df4001855511d6) (w 0x110c130803b0eee 0x1a6a020c00b01ba 0x128407e86350c52 0x16d42c4870f0d62))) (q (q (w 0x12cc52089fd0a56 0x100c1b8899f096e 0x1260018553032a 0xac41c185130ac1) (w 0x7fc2d6855f0c6e 0x2a6401180830c22 0x162c1b583e107b2 0x195c397831b0bfa)) (q (w 0x1eac47585551572 0x98402087b10092 0x374221867f0172 0x8e01c80030016) (w 0x11c44158d0109e5 0x26c3bb404187f6 0xe9c22180410efa 0x91c05c847106b6))))))))) (q (q (q (q (q (q (q (q (w 0xd0c3d540418006 0x1043d884cf0136 0xd6c1d384430cfe 0x154c12380b908e2) (w 0x37401187730006 0x26c3ef40238072 0xc0c082708073 0x1cec01187788083)) (q (w 0x34c063830e8047 0x1df409387768093 0x29444d78a7c80a7 0x18da02cc6131052) (w 0x16e411a86390ed2 0x84c19a833704d2 0x65445a8c530396 0x1e0c3b1406180b6))) (q (q (w 0x1843e287cf00c7 0x186001813f029a 0xcdc4ad818d1221 0x33a44898897056e) (w 0x37430983070dde 0x18428e855300b6 0x8c4a4800b09fe 0x17f42c5853280c3)) (q (w 0x14c00185550faa 0x53439e85550a36 0x8c0308da70ff2 0x3840e58a3080a7) (w 0x154c0ca88b518a6 0x52c3bb806180b6 0xd5c1ac40659292 0x32a400983b11802)))) (q (q (q (w 0x22d462980610102 0x184c02d8553032a 0x18c3e240138006 0x252403287730026) (w 0xc27f84270016 0x27543e7400b81ba 0x275406640638f8a 0x4f403180610ee2)) (q (w 0x252409d800b0282 0xcc08a81a08017 0x155c0eb80cf0266 0x155402088eb0be2) (w 0xc301899309f6 0x1dc409d876d0ea6 0x1dc44ea87728083 0x252409d80410282))) (q (q (w 0x4c4a4400b8016 0x14c00580228027 0x2e3bc802317d2 0x1cec002c0030009) (w 0x2c020c76b0047 0x2e005876a80a7 0x14c005800300e5 0x21cc3b48c908017)) (q (w 0x18e00180a280a7 0x36400540658eda 0x2c3c39d406b8ee2 0x5439e40718006) (w 0x1ac005807100e7 0x1c60698c8c80d7 0x2c47a806b0ed5 0xc47a400b8006))))) (q (q (q (q (w 0xc1c00487ea80d7 0x1efc01887b88013 0x304464d823680eb 0x23b4309890f0612) (w 0x1dec03a849d01ba 0xb1c1d9407f8016 0x41c37788e7159e 0x1dec03a849d00fe)) (q (w 0x136445840758016 0x225c2bf8059102a 0x184c1838a7d19d2 0x166001851d0016) (w 0xe9c12a860f0c69 0x1b9c54085190abe 0x1643df811b0f0e 0x13ec30189930aaa))) (q (q (w 0x2c3bd85f100ea 0xb1c02a40598006 0x3e44398acf0c26 0x13fc02c87930a12) (w 0x1663bc877b0016 0x1dda03ac9ab19d1 0x95c03a407f8062 0x1fc0c185030afe)) (q (w 0xc00585690be2 0x1643bc876b01ba 0x1d6016877880b3 0x1663b880590016) (w 0xc02f867f0ea1 0x1fe0018d1e80bf 0x15656781d500a9 0x135c27f87a30222)))) (q (q (q (w 0x206005877b0c26 0x19fc3a1810900a9 0x13fc3bd86130102 0x1d0202ac0030016) (w 0x17c02a807f12c6 0x164001800b005a 0x1d3433f87ac80ab 0xc02c805500bf)) (q (w 0x31c45e38b2a80ab 0x154c5958555060e 0x16659d877b111a 0x1e4c10285091015) (w 0x166221800b00b2 0xb402c84f90f7d 0x1663bc80550016 0x10ac473897f0f55))) (q (q (w 0x1ec430085f10a92 0x464499840b005a 0x19fc05284d70f46 0x206001800b0886) (w 0x10ac473897f0e95 0x127420585f10a92 0xb43a880010126 0x204001800b0e86)) (q (w 0x16402f805900aa 0x2c3b740558006 0xb444587be80b3 0x202c3f6811a80bf) (w 0x17e016805f1aea 0x17c3c9885b0f41 0x293c620405f805a 0x1c4414f886f032a)))))) (q (q (q (q (q (w 0xc1c43d833b14a6 0x32c06e8715029a 0x17c0a680f7128a 0x17e3b580550016) (w 0x127c26182211071 0x206001805f00b2 0x217c36d86871419 0x78c0ea88e714de)) (q (w 0x13fc008877b0c26 0xc040805500b2 0x17e02f876c8023 0x20e2728a4f0efd) (w 0x12c420283a308ad 0x194c51182d10e4e 0x4ec0a5834505fe 0x18442eb85cd1a72))) (q (q (w 0x20c001863f0c46 0x234431f847b0c22 0x204008856900be 0x15402c80f509ae) (w 0x492008c0030016 0x1de43b580110016 0x15600188fc8023 0x4202fc00310e9)) (q (w 0x20639d8003161e 0x1db4041c0031a65 0x460408a3d0022 0x71c2c7818301dd) (w 0x23ac005877b007a 0xc2ab40818006 0x23e00185ec810b 0x17c2049c0030be5)))) (q (q (q (w 0xc12a40978006 0x28600181808137 0x34e2051c00304ad 0xc17940a58006) (w 0x2a6001887e814f 0xb5a055c0030a6d 0xc1db40ad8006 0x2d600188448163)) (q (w 0x88205bc0031239 0xc50540bf8006 0x32e00187828187 0x1e3a066c00314dd) (w 0xc40a40cf8006 0x3560018b6c81a3 0x91a06bc00311d5 0xc05940d98006))) (q (q (w 0x2e600180b88167 0xb7206dc00303ad 0xc33f40df8006 0x21e001808681c7) (w 0x19ca045c0030115 0xc00e40e58006 0x39e0018560803b 0x2ea074c00302dd)) (q (w 0xc43e840038006 0x11ac00687788177 0x24cc3b880250176 0x38c3b6801100b2) (w 0x1d04018874c8177 0x1d1c15480bd1316 0x1dec008800b0176 0x1f9205dc0591266))))) (q (q (q (q (w 0x1dc401280e901ba 0x107c3a840bd9266 0x25c05e87470552 0x1643bd80110016) (w 0x443b940bb8176 0x11ac0068076817b 0x1de012877900fe 0x126202ec0b300b9)) (q (w 0x160c2c0887d112e 0x2a243098307121e 0x18240168d4b0f96 0x2c071802f032a) (w 0x16405d80bd00ee 0x225410881b4805b 0x58406d8a2d068a 0xb6016873a80ef))) (q (q (w 0x71a05dc54b18e1 0x1dda074c03303d6 0x354406840818102 0x1f7a076c00b01ae) (w 0xf44c580ed0102 0x1dec49985690ee2 0xadc163894c807b 0x20637287eb136a)) (q (w 0x2cc0da8b4f04dd 0x26ec109818d02b6 0x18bc2a986e50102 0x7ac0d240b3860e) (w 0x15fc29a8c4d0102 0x13ec2aa8603136a 0xf423583070166 0x37402c802d017a)))) (q (q (q (w 0x38c3b680591a96 0xbc02c8d4b0ee2 0x129c074883a8167 0x239c6448cb7074e) (w 0x29f42af856b07a2 0x26d42bf80d1112e 0x13ec0058097060e 0x180c4c9861301ae)) (q (w 0x313445c81a481c7 0xcc47140e98a6a 0x163c55281c70962 0x58406d80e90afe) (w 0x277c4da40db8c06 0x3441b2857f0752 0x7542af80a10dce 0x47c50c88e700aa))) (q (q (w 0x38c3a080db0e72 0x1d443a286131326 0x15543a681271a96 0x1d2c00a84fb01ae) (w 0x25c27f803d0166 0x2f401680590016 0xc2c0668052805b 0x16fc11a88e0807b)) (q (w 0x744061405384d2 0x32440d981eb053a 0x14d42af818b034a 0x13ec00580d1189a) (w 0x22a202ac6030aaa 0x2862538495060e 0x2ce30c847d0ca5 0xa5a010c0210ec9))))))) (q (q (q (q (q (q (w 0x2f407a832f1316 0x85c39440c3805a 0x2442066c307067a 0x36e3098639066e) (w 0xb419780f50dfd 0x35d46d388f281c7 0x3a6005877b0ee2 0x332076cda70f65)) (q (w 0x442a580a101b6 0x2c01680ed032a 0x1ddc183802d00e2 0x38c0748779002a) (w 0xe2038c02d0186 0xe63e387e51b4e 0xe400a873d0ee1 0xb406180e300e2))) (q (q (w 0x6c3b64039817a 0xe405e801b8ef6 0x4e27f801280e3 0x3840e5803d00a5) (w 0x22d45d8891318a6 0x6542a4806100b6 0xb401c84ff0026 0x304c02a401380e2)) (q (w 0x1fd201ec00b01a2 0xe9c1d48a8101d6 0x163c55281c70066 0x244c019c03d0afe) (w 0x264c301805b0aa6 0x25c3d584fb01ae 0x24ea01ec4430022 0x1560c98b51094e)))) (q (q (q (w 0x6cc4ff81cb00a5 0x244c3f58055036a 0x276403b405380b6 0x16c2a980f50ec6) (w 0x12a45c9405585fe 0x16c489805300aa 0x25c01940538aa6 0x35c27d84430022)) (q (w 0x16c48986031326 0x4c02c803d00a6 0x2f401c844300e2 0x3742a98011005a) (w 0x2f44c587790886 0x2e005820e8023 0xb40088da70ee1 0x2e008800b05b6))) (q (q (w 0x129c24a87f500a1 0x2e005876a8023 0xa84348809516ad 0x20ec1cf8235056e) (w 0xb605787ba8027 0x21c39d80050015 0x18c00540338016 0x1cea005c0330eda)) (q (w 0x5e3b78771002e 0x5c019c00b0161 0x232c19e40178ee6 0xc1c0a3808d16ca) (w 0xf605880228073 0xac40538d5b0ea5 0x2b4444886e80a3 0x7345478aaf1052))))) (q (q (q (q (w 0x194a029c3070676 0x23e404784d90c8a 0xc1c3bd805100a6 0x1460058775069e) (w 0x12740fa844f11c9 0xe4028853b0c26 0x1dac183885f0062 0x5e00b800b0eea)) (q (w 0x5e00b800b1489 0xc664f87ef1151 0x1dca00bc0170ee5 0x1db43bc80170066) (w 0xce0058774802f 0x1dcc005803d002d 0x5c0588036802f 0xe6058873a802f))) (q (q (w 0x5e3b9800b002d 0xe201ec0630ed5 0x1dcc00b800b004a 0x1a014c029002f) (w 0x1fac1818563075e 0x184c25c854109ee 0xe6043879e800f 0x12e43b5801d09c1)) (q (w 0x1dea028c76f093a 0xb12029c017018a 0x142c3574055829a 0x1540a68959056a) (w 0x24cc029876e80b3 0x1a241444061802e 0x12e430983af0892 0x1c0fa809880e3)))) (q (q (q (w 0x7419987991922 0x1fac45683af00e2 0x5c25c8b3b0892 0x1e3bc800b0c26) (w 0x1e42014c02900c1 0x1c3a08029000a 0x1c400b400780c2 0x184003876d029a)) (q (w 0x1d2c44686c4800f 0x1c00a8017004a 0x5343fc80168053 0x220465a805880c3) (w 0x12c6bf805504c6 0x2dc035814d0eae 0x5c01480610072 0x1b12014c76d000e))) (q (q (w 0x1c00b84b914fa 0x13c3cd40398052 0x5c01c806b1676 0xa60148007002a) (w 0x1ac3c880d3018d 0x943a080150f56 0x1e00380170052 0x142014c44312d9)) (q (w 0x5c00380291676 0x12401b80078eda 0x1c01e8053002e 0x24cc03387ba8053) (w 0xf2014c029002e 0x5c01480370092 0x1dcc0038083000e 0x213c13f84f2800f)))))) (q (q (q (q (q (w 0x1ddc03e83a70802 0x11ac006846b00ae 0x1dec39d8307000e 0x143b540178ee2) (w 0x5e00b8040800b 0x21f4007802b1909 0x84c0c681b50362 0xc1c004808104a6)) (q (w 0x14019854f002e 0x1cec3b8800708d6 0x2a430283a6800b 0xbc39d400982ea) (w 0x1603f8005001f 0x5e20c80ab14fd 0x82002c0050e75 0x32c0068777009a))) (q (q (w 0x2992006c00708c6 0xf143618a250166 0x15d402d8a03069e 0x135c2a7800d0ede) (w 0xc1c0198005000e 0x135c3f7893a801b 0x26d43f583d1000e 0x2632010c3070066)) (q (w 0x3242e0845904ca 0x1a4009819b0902 0x135c27b825d0612 0x26d43f583d10962) (w 0xcc1838613112e 0x14010876f08c6 0x32465e4013800e 0x4c37282531376)))) (q (q (q (w 0x12c4010876f0196 0xc1c01980070fd6 0xcc006854d0c5e 0x34043876a801b) (w 0x1c00d800d800a 0x22a418587848027 0x184c034800709ae 0x252200dc4f70ac6)) (q (w 0x1c3b789d50276 0x2a1406a4021800a 0xc34096801b0022 0x135c018834f193e) (w 0x4c0108033000e 0x46019854f001a 0xe9c2a181310f55 0x213c42685c70abe))) (q (q (w 0x9c05f80e5016a 0x125c512401389ae 0x4c00dc16911f2 0x16c50183c50d86) (w 0x135c3d787911182 0x4e00580070066 0x58417684f509dd 0x1d5c052884f011e)) (q (w 0x1b0c00d80630f3e 0x16c50183c507da 0x1c26b8013069e 0x840198011001a) (w 0x343b64013800a 0x1d5c2918076801b 0x18c17f8aa50dc6 0x1ac438780310fea))))) (q (q (q (q (w 0x280c09689030036 0x14ec006834f193e 0x135c01080130c26 0xcc00280f5000e) (w 0x1dc4019854f0022 0x4604e8948801b 0x1dec00880090ef1 0x43a004c00701ea)) (q (w 0x14004876d0106 0x1dc4003800d0ef6 0x3600687788013 0x20c00280cd0ed9) (w 0x26140d183a68023 0x14008813b0b4a 0x5d423480830012 0x22003c007001a))) (q (q (w 0x1db2004c00d0022 0x3d40038009013a 0x160068083000a 0x14006806b0ed5) (w 0x1fc39d40058ee2 0x94c2918930800f 0x1dac2a28307174a 0x19c0028d490066)) (q (w 0x12004c0050eda 0x12fc01a400d80ce 0x14019854f14fa 0xcbc14b80b90ed6) (w 0x352c3b7800d0046 0x25143384011800a 0x1402586af1afe 0x7d400e882914a2)))) (q (q (q (w 0xcbc00480330c26 0x1c004c00d0022 0xc33280e6801b 0x466df80048007) (w 0xc09c401380ca 0xe00580850126 0x1de400480130019 0x1405d87768013)) (q (w 0x243628009002a 0x146858008800b 0x36039876a800b 0x22002c0110009) (w 0x374002c00500d6 0x46002877c8013 0x1dc2000c00101b9 0x17c01640138032))) (q (q (w 0x176c4b8401b800a 0x10ec021804501be 0x268c079808b030e 0x2e404980ab00ba) (w 0x35c420b401d8016 0x33c3138367003e 0x2c05c83a713c6 0x244037807a803f)) (q (w 0x2d7c00f83ff0112 0x278c067401f913a 0x1b4048836707fe 0x7c19489cf041a) (w 0x37c44e810b16be 0x7e00580b90126 0x7c04d80a30005 0xfc11c8727003a)))))))) (q (q (q (q (w 0xec39d87530eee 0x11c2a98019065e 0x1dcc00980c10ef6 0x3c008876b000a) (w 0x27c29740038046 0x4e00c80f5084a 0x1dac005873d0161 0x1dcc00ec779002a)) (q (w 0x21c00180110026 0x4e00380038006 0x6600c8dbf0ee1 0x72006c00d0ef1) (w 0x4400987730032 0xe3b7800300ca 0x243b88c2500f1 0x1d4c0a18d008027))) (q (q (w 0x11c45ec84f302b6 0x3043bd873b01b2 0x4400d800f0026 0x22003c0070006) (w 0x17fc00b40099b7e 0x3d43b88463099a 0x1c3b78009001a 0x1a001c0030022)) (q (w 0xa003c003010e 0x109c001c00700ca 0x1f742a78000800f 0x1f940058003000a) (w 0x60038075000a 0x9439d80b10ee5 0x3ec000800b0886 0x163b880010022)))) (q (w 0x1e39d80250001 0x1c01983711209 0x543bb8003000a 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h58 h59 h64 h79 h92 h110 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1157 85),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨Z373,(R u92 Z1424 92),(R u37 Z2287 37),Z3373⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1554,Z2547,Z3773⟩,⟨Z929,Z1810,Z2823,Z4035⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1218 120),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),Z2343,Z3496⟩,⟨Z671,Z1586,Z2607,Z3871⟩,⟨Z981,(R u101 Z1889 101),(R u120 Z2889 120),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1274 121),(R Z2169 u110 110),(R (R Z3207 u110 110) u128 128)⟩,⟨Z505,Z1512,(R Z2404 u15 15),Z3598⟩,⟨Z790,(R u92 Z1638 92),Z2649,Z3925⟩,⟨(R u85 Z1060 85),(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4124⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1341,Z2222,(R Z3260 u128 128)⟩,⟨Z541,Z1536,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z819,Z1758,Z2770,Z3953⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2973 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2064,Z3052⟩,⟨Z400,(R u92 Z1432 92),(R u101 Z2320 101),Z3428⟩,⟨(R u92 Z610 92),Z1562,(R (R Z2562 u58 58) u178 178),Z3813⟩,⟨(R (R Z933 u81 81) u84 84),(R u36 Z1819 36),(R (R Z2830 u53 53) u56 56),Z4042⟩⟩,⟨⟨Z88,(R u120 Z1228 120),Z2122,(R u121 Z3144 121)⟩,⟨Z486,(R u85 Z1488 85),Z2348,Z3506⟩,⟨Z700,(R Z1600 u79 79),(R (R Z2618 u59 59) u179 179),Z3901⟩,⟨(R u20 Z990 20),Z1905,(R (R u120 Z2906 120) u128 128),Z4071⟩⟩,⟨⟨Z141,Z1293,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨Z512,Z1516,Z2411,Z3606⟩,⟨Z794,(R u36 Z1723 36),(R u20 Z2656 20),Z3932⟩,⟨Z1076,(R u37 Z1961 37),(R u121 Z2933 121),Z4131⟩⟩,⟨⟨(R Z271 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2255,Z3317⟩,⟨Z548,Z1540,(R (R Z2482 u110 110) u128 128),Z3690⟩,⟨(R Z824 u79 79),(R (R Z1762 u97 97) u100 100),(R u120 Z2790 120),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1128,(R u101 Z1999 101),(R u121 Z2977 121),Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R u57 Z2076 57),Z3105⟩,⟨Z404,(R u92 (R Z1441 u84 84) 92),Z2332,Z3449⟩,⟨(R (R Z640 u5 5) u15 15),Z1575,Z2579,Z3821⟩,⟨(R u20 Z943 20),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2840 120),Z4050⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3168⟩,⟨Z496,Z1500,Z2382,Z3522⟩,⟨(R Z719 u110 110),Z1608,Z2639,Z3910⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128),Z4078⟩⟩,⟨⟨(R u20 Z155 20),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2198,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1520,Z2420,Z3612⟩,⟨(R Z798 u15 15),(R u36 Z1727 36),(R u36 (R u20 Z2663 20) 36),Z3939⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z2937 121),Z4138⟩⟩,⟨⟨Z288,(R u92 Z1369 92),Z2262,Z3321⟩,⟨(R Z560 u79 79),Z1544,(R Z2486 u128 128),Z3746⟩,⟨(R u20 Z897 20),(R u36 Z1773 36),(R u120 Z2794 120),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u21 Z1133 21),Z2020,(R u121 Z2981 121),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u20 Z1199 20),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),(R u92 (R Z1446 u84 84) 92),Z2339,Z3475⟩,⟨Z663,(R Z1579 u15 15),Z2591,Z3854⟩,⟨Z954,(R u37 Z1873 37),Z2850,Z4057⟩⟩,⟨⟨(R u65 Z116 65),(R Z1256 u17 17),(R Z2165 u110 110),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z501,Z1506,Z2388,Z3546⟩,⟨(R Z723 u110 110),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2644,Z3918⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),(R u57 Z2925 57),Z4117⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u92 Z1326 92),Z2218,Z3251⟩,⟨(R Z533 u15 15),Z1529,Z2439,Z3644⟩,⟨Z815,(R Z1737 u33 33),(R u120 Z2678 120),Z3946⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2941 121),Z4145⟩⟩,⟨⟨(R Z298 u69 69),Z1384,(R Z2274 u100 100),Z3326⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1548,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3755⟩,⟨(R Z908 u17 17),Z1785,Z2798,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u21 Z1143 21),(R Z2035 u56 56),(R u121 Z3028 121),(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1158 85),Z2052,(R u121 Z3039 121)⟩,⟨(R Z376 u136 136),(R u92 Z1426 92),(R u37 Z2290 37),Z3424⟩,⟨(R u92 Z597 92),Z1557,Z2548,Z3774⟩,⟨(R (R Z930 u81 81) u84 84),Z1811,Z2824,Z4039⟩⟩,⟨⟨(R u65 Z70 65),Z1222,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2344,Z3500⟩,⟨Z674,Z1588,Z2613,Z3895⟩,⟨Z982,(R u101 Z1891 101),(R u120 Z2892 120),Z4068⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1277 121),Z2170,(R (R Z3208 u110 110) u128 128)⟩,⟨Z506,Z1513,(R Z2406 u15 15),Z3601⟩,⟨Z791,(R u92 Z1644 92),(R u36 Z2650 36),Z3929⟩,⟨(R u85 Z1062 85),Z1958,(R u121 Z2930 121),Z4125⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1353,Z2250,(R Z3261 u128 128)⟩,⟨Z542,Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨Z821,(R (R Z1759 u97 97) u100 100),Z2771,Z3954⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2974 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u57 Z2067 57),(R u92 Z3088 92)⟩,⟨Z401,(R u92 Z1433 92),(R u101 Z2322 101),Z3430⟩,⟨(R u92 Z611 92),Z1566,(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨Z936,(R u36 Z1822 36),(R u120 Z2837 120),Z4043⟩⟩,⟨⟨(R u1 Z90 1),(R Z1229 u84 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z489,(R u85 Z1490 85),Z2349,Z3517⟩,⟨Z709,(R Z1602 u79 79),(R (R Z2619 u59 59) u179 179),Z3902⟩,⟨(R u20 Z992 20),(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128),Z4072⟩⟩,⟨⟨(R u20 Z149 20),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227⟩,⟨Z515,Z1517,Z2413,Z3608⟩,⟨Z795,(R u36 Z1724 36),(R u36 (R u20 Z2657 20) 36),Z3933⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u121 Z2934 121),Z4132⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2256,Z3318⟩,⟨Z554,Z1541,(R Z2483 u110 110),Z3694⟩,⟨Z883,Z1765,(R u120 Z2791 120),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1129,Z2009,(R u121 Z2978 121),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u20 Z1187 20),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨Z405,(R u92 (R Z1442 u84 84) 92),Z2333,Z3469⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1576 u15 15),Z2586,Z3823⟩,⟨(R u20 Z944 20),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2841 120),Z4054⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),Z2145,Z3178⟩,⟨Z497,Z1501,Z2383,Z3524⟩,⟨(R Z720 u110 110),Z1609,Z2641,Z3911⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128),Z4114⟩⟩,⟨⟨(R u36 Z156 36),(R u92 Z1315 92),Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1521,Z2425,Z3613⟩,⟨(R Z799 u15 15),(R u36 Z1728 36),(R u36 (R u20 Z2667 20) 36),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),(R u37 Z1973 37),(R u121 Z2938 121),Z4139⟩⟩,⟨⟨Z293,(R u92 Z1372 92),Z2265,Z3322⟩,⟨(R Z564 u79 79),Z1545,(R (R Z2487 u110 110) u128 128),Z3747⟩,⟨(R u20 Z898 20),(R u36 Z1774 36),(R u120 Z2795 120),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),(R u36 Z2022 36),(R u121 Z2982 121),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1206 u56 56),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R (R Z429 u10 10) u137 137),(R u21 Z1449 21),Z2340,Z3488⟩,⟨(R (R Z665 u69 69) u79 79),Z1580,Z2592,Z3866⟩,⟨Z956,(R u37 Z1875 37),Z2851,Z4058⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1265 121),(R Z2166 u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z502,Z1507,Z2390,Z3547⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2645,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u101 Z1937 101),(R u57 Z2926 57),Z4121⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u92 Z1328 92),Z2219,Z3257⟩,⟨(R Z534 u15 15),Z1530,Z2444,Z3651⟩,⟨Z816,Z1755,(R u120 Z2684 120),Z3950⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),(R u121 Z2942 121),Z4146⟩⟩,⟨⟨Z336,Z1393,(R Z2275 u100 100),Z3327⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1549,(R u121 Z2516 121),Z3756⟩,⟨Z926,(R Z1791 u33 33),Z2799,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1144 21),(R u120 Z2045 120),(R u121 Z3029 121),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1159 85),(R u120 Z2053 120),(R u121 Z3040 121)⟩,⟨(R Z378 u136 136),(R u92 Z1427 92),(R Z2299 u173 173),Z3425⟩,⟨(R u92 Z601 92),Z1558,Z2551,Z3810⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z1813 u97 97) u100 100),Z2826,Z4040⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1223 120),(R Z2112 u97 97),(R u121 Z3138 121)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2345,Z3501⟩,⟨Z681,Z1592,(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨(R (R Z983 u81 81) u84 84),(R u101 Z1895 101),(R u120 Z2897 120),Z4069⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),Z2183,(R Z3209 u110 110)⟩,⟨Z508,Z1514,(R Z2408 u15 15),Z3602⟩,⟨Z792,(R Z1656 u128 128),(R u20 Z2651 20),Z3930⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),(R u121 Z2931 121),Z4126⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z1355,Z2252,(R Z3262 u128 128)⟩,⟨Z546,Z1538,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z822,(R (R Z1760 u97 97) u100 100),(R (R Z2776 u53 53) u56 56),Z3959⟩,⟨(R u85 Z1110 85),(R u101 Z1997 101),(R u121 Z2975 121),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),(R u57 Z2070 57),(R u92 Z3098 92)⟩,⟨Z402,(R u92 Z1436 92),(R Z2325 u110 110),Z3441⟩,⟨Z613,Z1571,(R (R Z2565 u58 58) u178 178),Z3817⟩,⟨(R u20 Z941 20),(R u36 Z1825 36),(R u120 Z2838 120),Z4047⟩⟩,⟨⟨(R u1 Z91 1),Z1235,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3155 u117 117)⟩,⟨Z492,(R u85 Z1493 85),Z2351,Z3519⟩,⟨Z711,(R Z1604 u79 79),Z2630,Z3903⟩,⟨(R u20 Z995 20),(R u37 Z1907 37),(R u120 Z2908 120),Z4076⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨Z516,Z1518,Z2414,Z3610⟩,⟨Z796,(R u36 Z1725 36),(R u36 Z2661 36),Z3937⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2935 121),Z4133⟩⟩,⟨⟨Z284,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2259,Z3319⟩,⟨Z558,Z1542,(R (R Z2484 u110 110) u128 128),Z3697⟩,⟨(R u20 Z894 20),(R u36 Z1770 36),(R u120 Z2792 120),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u21 Z1130 21),Z2011,(R u121 Z2979 121),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u20 Z1188 20),(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨(R u1 Z417 1),(R u92 (R Z1444 u84 84) 92),Z2335,Z3470⟩,⟨Z651,(R Z1577 u15 15),Z2588,Z3824⟩,⟨(R u20 Z945 20),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2842 120),Z4055⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),Z2158,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z498,Z1503,Z2385,Z3525⟩,⟨(R Z721 u110 110),Z1614,Z2642,Z3916⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2923 57),Z4115⟩⟩,⟨⟨(R u20 Z158 20),(R u92 Z1316 92),Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1524,(R Z2432 u79 79),Z3639⟩,⟨(R Z801 u15 15),Z1729,(R u120 Z2674 120),Z3944⟩,⟨(R u21 Z1085 21),(R u37 Z1974 37),(R u121 Z2939 121),Z4140⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1373 92),Z2268,Z3323⟩,⟨Z565,Z1546,Z2488,Z3749⟩,⟨(R u20 Z899 20),(R u36 Z1775 36),Z2796,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1141 21),Z2026,(R u121 Z3026 121),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1216,(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),Z2341,Z3489⟩,⟨(R (R Z668 u69 69) u79 79),Z1583,Z2594,Z3868⟩,⟨(R Z962 u17 17),(R u37 Z1879 37),(R Z2858 u117 117),Z4062⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2167,(R (R Z3205 u110 110) u128 128)⟩,⟨Z503,Z1510,Z2394,Z3551⟩,⟨Z788,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2646,Z3923⟩,⟨(R u21 Z1050 21),(R u101 Z1938 101),(R u57 Z2927 57),Z4122⟩⟩,⟨⟨Z172,Z1331,Z2220,(R Z3258 u128 128)⟩,⟨(R Z537 u15 15),Z1532,Z2450,Z3661⟩,⟨Z817,Z1756,(R (R Z2697 u84 84) u100 100),Z3951⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u92 Z1421 92),(R u37 Z2278 37),Z3328⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1552,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3765⟩,⟨Z927,Z1808,(R Z2804 u117 117),(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z1154 u151 151),Z2046,(R u121 Z3036 121),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨Z395,(R u92 Z1430 92),(R u101 Z2317 101),Z3427⟩,⟨(R u92 Z603 92),Z1560,Z2560,Z3811⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z1814 u97 97) u100 100),(R (R Z2829 u53 53) u56 56),Z4041⟩⟩,⟨⟨Z87,(R u120 Z1224 120),Z2117,(R u121 Z3143 121)⟩,⟨Z455,(R u85 Z1487 85),Z2346,Z3503⟩,⟨Z687,Z1597,(R (R Z2616 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2898 120),Z4070⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2188,(R (R Z3210 u110 110) u128 128)⟩,⟨Z511,Z1515,Z2409,Z3604⟩,⟨Z793,Z1712,(R u36 Z2655 36),Z3931⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),(R u121 Z2932 121),Z4130⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z1358,Z2253,Z3263⟩,⟨Z547,Z1539,Z2479,Z3670⟩,⟨Z823,(R (R Z1761 u97 97) u100 100),(R (R Z2777 u53 53) u56 56),Z3960⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z2976 121),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R u57 Z2074 57),(R Z3099 u128 128)⟩,⟨Z403,(R u92 Z1439 92),Z2330,Z3447⟩,⟨Z618,(R Z1574 u15 15),(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨(R u20 Z942 20),(R u36 Z1831 36),(R u120 Z2839 120),Z4049⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3158⟩,⟨Z495,Z1496,Z2353,Z3521⟩,⟨Z718,Z1606,Z2636,Z3908⟩,⟨(R u20 Z1001 20),(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128),Z4077⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1519,Z2416,Z3611⟩,⟨Z797,(R u36 Z1726 36),(R u20 Z2662 20),Z3938⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z2936 121),Z4134⟩⟩,⟨⟨Z287,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2261,Z3320⟩,⟨(R Z559 u79 79),Z1543,(R (R Z2485 u110 110) u128 128),Z3742⟩,⟨(R u20 Z896 20),(R u36 Z1771 36),(R u120 Z2793 120),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u21 Z1131 21),(R u36 Z2016 36),(R u121 Z2980 121),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u20 Z1193 20),(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨(R u1 Z420 1),(R u92 (R Z1445 u84 84) 92),Z2336,Z3473⟩,⟨Z654,(R Z1578 u15 15),Z2589,Z3825⟩,⟨(R u20 Z946 20),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2849,Z4056⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),(R Z2164 u110 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z500,Z1504,Z2387,Z3545⟩,⟨(R Z722 u110 110),Z1620,Z2643,Z3917⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 Z1932 101),(R u57 Z2924 57),Z4116⟩⟩,⟨⟨(R u36 Z159 36),(R u92 Z1325 92),Z2217,(R (R Z3237 u59 59) u191 191)⟩,⟨Z532,Z1525,Z2435,Z3641⟩,⟨Z814,Z1732,Z2675,Z3945⟩,⟨(R u85 Z1103 85),(R Z1983 u167 167),(R u121 Z2940 121),Z4141⟩⟩,⟨⟨(R Z297 u69 69),(R u92 Z1375 92),(R Z2271 u100 100),Z3325⟩,⟨Z570,Z1547,(R u57 Z2490 57),Z3752⟩,⟨Z903,Z1782,Z2797,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1142 21),(R u36 Z2029 36),(R u121 Z3027 121),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1217 120),(R u121 Z2102 121),(R Z3129 u53 53)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2342,Z3495⟩,⟨(R (R Z670 u69 69) u79 79),Z1584,Z2606,Z3870⟩,⟨Z980,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2888 120),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1271 121),(R Z2168 u110 110),(R Z3206 u128 128)⟩,⟨Z504,Z1511,Z2399,Z3560⟩,⟨Z789,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2647,Z3924⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),(R u57 Z2928 57),Z4123⟩⟩,⟨⟨Z178,Z1339,Z2221,(R Z3259 u128 128)⟩,⟨(R Z538 u15 15),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z818,Z1757,Z2753,Z3952⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2945 121),Z4151⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u92 Z1423 92),(R u37 Z2284 37),Z3372⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,Z2541,Z3769⟩,⟨Z928,Z1809,Z2806,Z4034⟩,⟨(R u85 Z1156 85),(R u120 Z2047 120),(R u121 Z3037 121),(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

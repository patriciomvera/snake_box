import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2756146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 1630279) (lf 15906709681)) (node (node (lf 684626317392527492) (lf 100066832859176) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 13893165199) (lf 1139548161054703836)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 103915996881045) (lf 1810525) (lf 3522857)) (node (lf 17044242358287) (lf 35738356211759) (lf 1071984270166769830) (lf 3539287))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 5436383241) (lf 2056419)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 14698569875) (lf 3252619)) (node (node (lf 100615985488007) (lf 138555109113976) (lf 100615985488007) (lf 100615985488007)) (lf 105015642742935) (lf 52232909938719) (lf 3522869)) (node (lf 35736342749209) (lf 105015911309471) (lf 16712016103) (lf 3506533))) (node (node (node (lf 2617434119) (lf 14362001436) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 1794255) (lf 16443416757)) (node (node (lf 1234013787435221011) (lf 12885450816) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 11879702673) (lf 188022797295686) (lf 3490067)) (node (lf 119307817394327) (lf 12819325083) (lf 15504023779) (lf 3440961)) (node (lf 864779649745617040) (lf 106115691421857) (lf 1941613) (lf 3506547))) (node (node (node (lf 1677795335) (lf 126454441230366) (lf 1677795335) (lf 1677795335)) (lf 1417261) (lf 13758931085) (lf 16980598971)) (node (node (lf 810731505810817156) (lf 15435874371) (lf 810731505810817156) (lf 810731505810817156)) (lf 3959873587) (lf 16711885013) (lf 3326241)) (node (lf 120407194820755) (lf 68723570810909) (lf 9003056068993060733092) (lf 3260747)) (node (lf 99517413531813) (lf 1859779) (lf 1957999) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 5839052807) (lf 1071986469257216176)) (node (node (lf 15944059559941) (lf 116559507521576) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 5436448785) (lf 1139544861982818492)) (node (node (lf 87421443301523) (lf 138552827412566) (lf 87421443301523) (lf 87421443301523)) (lf 1098977826827436180) (lf 68725718556749) (lf 3260715)) (node (lf 88521357615255) (lf 11732417495893935570974) (lf 7047274597) (lf 3293533))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1477237857080344584) (lf 1859763)) (node (node (lf 927837190414786694) (lf 136351522422836) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 22817767509) (lf 3350935)) (node (lf 6715326495144419672198) (lf 104465886920854) (lf 14832836769) (lf 3506487)) (node (lf 35736342732817) (lf 12819292335) (lf 15638241449) (lf 3457383))) (node (node (node (lf 9597689991) (lf 16643981340) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 1679437) (lf 136905574121688)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 119311441649815) (lf 3408153)) (node (lf 7969714099905612644488) (lf 9224227824150620029082) (lf 57731139018789) (lf 3547567)) (node (lf 811043) (lf 106115624304816) (lf 13429788191944845393964) (lf 3408249))) (node (node (node (lf 1677795333) (lf 12080021539) (lf 1677795333) (lf 1677795333)) (lf 4094009381) (lf 8707854109071898083468) (lf 2072701)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 1117012018962530456) (lf 3326245)) (node (lf 119859250946194) (lf 139100906021045) (lf 13208364209916567371846) (lf 3211601)) (node (lf 125906229469349) (lf 6778691653) (lf 16040911023) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 118211393151111) (lf 1007715)) (node (node (lf 112711552868493) (lf 11275165736) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1712333) (lf 1949886)) (node (node (lf 100615985504407) (lf 136354743648356) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 14832853205) (lf 3178801)) (node (lf 855771900802187414) (lf 106115691405471) (lf 7047274537) (lf 3514795))) (node (node (node (lf 13221601413) (lf 286748) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 630851) (lf 16712114405)) (node (node (lf 82209907429028706310520840) (lf 13087719478) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416605737) (lf 9003002018649834406084) (lf 3547567)) (node (lf 1261025489527685128) (lf 8254890043) (lf 120960776274080) (lf 3178813)) (node (lf 10805829785) (lf 1581121) (lf 893035) (lf 3309933))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 7315628109) (lf 16712007896)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460905) (lf 118761685827734) (lf 3244315)) (node (lf 972865490711117960) (lf 33539064504349) (lf 13134550210374361710628) (lf 3408201)) (node (lf 29139809902597) (lf 106115489988768) (lf 16980484301) (lf 3506553))) (node (node (node (lf 2751602697) (lf 14227767331) (lf 2751602697) (lf 2751602697)) (lf 7315234829) (lf 7449747535) (lf 68727732019261)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 837769598330101906) (lf 6241869851) (lf 3260711)) (node (lf 51131384602653) (lf 139100905971885) (lf 13208364209366475784230) (lf 3424597)) (node (lf 125905692565637) (lf 55531042021381) (lf 16040911055) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 1035941177349128326) (lf 2056437)) (node (node (lf 112161729912964) (lf 105565196386356) (lf 112161729912964) (lf 112161729912964)) (lf 16040468655) (lf 14698586323) (lf 3162371)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 16980353237) (lf 3391797)) (node (lf 1318945) (lf 12953575607) (lf 8121032745) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 12885426204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 1695949) (lf 16980549845)) (node (node (lf 7674638256168252850312) (lf 126456051843126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 9003002017000365523092) (lf 3457297)) (node (lf 1261025489527685128) (lf 12819341499) (lf 120960776274080) (lf 3326271)) (node (lf 106113677861009) (lf 35738221944865) (lf 1941739) (lf 3342703))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 15906513101) (lf 8255135803)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 119311441764505) (lf 3391773)) (node (lf 50029859676187) (lf 68723839311925) (lf 128108474179749) (lf 3539273)) (node (lf 55528894275589) (lf 811075) (lf 139104127590573) (lf 3277179))) (node (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 6375989263) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 15772319828) (lf 47832447000599) (lf 47832447000599)) (lf 169328817643570) (lf 14832853147) (lf 3408169)) (node (lf 1302559) (lf 1135011022429913260) (lf 131407143297191) (lf 3359063)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 16040927441) (lf 100065222246416))))) (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (lf 30239321546759) (lf 5839118407) (lf 15906513073)) (node (node (lf 756683911430455428) (lf 105564391079976) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 16040714383) (lf 1139548161054703804)) (node (node (lf 47832447049751) (lf 14362173526) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 68725718605909) (lf 3162411)) (node (lf 52228882915351) (lf 35738356211743) (lf 1071983720075411622) (lf 3178845))) (node (node (node (lf 9592613182895642705925) (lf 125354526933016) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 819750800968704134) (lf 1477237857751449668) (lf 2056403)) (node (node (lf 113811198713999) (lf 125356405981236) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 8043744303020015894674) (lf 3260675)) (node (lf 118208171532423) (lf 104465887019174) (lf 52232641437727) (lf 3359031)) (node (lf 35736342749201) (lf 12819325111) (lf 15638257833) (lf 3539301))) (node (node (node (lf 4764917767) (lf 15301640220) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 1925327) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 188022797295638) (lf 3211543)) (node (lf 119307280507017) (lf 16845889723) (lf 1053968771944571074) (lf 3473729)) (node (lf 303139) (lf 106115691323553) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 2751537159) (lf 136350046027806) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 15906611405) (lf 2056411)) (node (node (lf 954846693886673028) (lf 15436636262) (lf 954846693886673028) (lf 954846693886673028)) (lf 3691405331) (lf 14564368537) (lf 3178789)) (node (lf 102265185853586) (lf 95509714830349899919622172) (lf 9003074083391570215076) (lf 3293515)) (node (lf 95119098552453) (lf 1613893) (lf 1648378493627121710) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 56630687948871) (lf 130857723101360)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 1513254010252525584) (lf 2048238)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 9002857884217955877012) (lf 51132995575837) (lf 3309867)) (node (lf 105014166282391) (lf 11732417495893935505438) (lf 57731273498665) (lf 3342685))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 1477237857751449608) (lf 1728691)) (node (node (lf 927837191354310790) (lf 138550545711156) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622121) (lf 22817710148) (lf 3391749)) (node (lf 7895918115861830975622) (lf 855784546461073558) (lf 14832771233) (lf 3522871)) (node (lf 35736342700049) (lf 12819292319) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 10134560903) (lf 16912449564) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 5436448837) (lf 16712106216)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 118761685926086) (lf 3473689)) (node (lf 972865490711134356) (lf 1548349) (lf 59930162274341) (lf 3227973)) (node (lf 1351717) (lf 106115624304800) (lf 16980484325) (lf 3424633))) (node (node (node (lf 2751537157) (lf 12214255651) (lf 2751537157) (lf 2751537157)) (lf 3020201997) (lf 1695823) (lf 8389615725)) (node (node (lf 30238247673875) (lf 16644595832) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 1794139) (lf 3162407)) (node (lf 981886983952621714) (lf 106115557138605) (lf 13208364209916567371814) (lf 3293521)) (node (lf 125905424130181) (lf 5704818693) (lf 1958095) (lf 3244417)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 127007486173319) (lf 1007667)) (node (node (lf 94567664820356) (lf 136350717116456) (lf 94567664820356) (lf 94567664820356)) (lf 91277957943850287122137102) (lf 14027432081) (lf 16779165886)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 16980353243) (lf 3277107)) (node (lf 855771900802187406) (lf 12953575611) (lf 8121032805) (lf 3162467))) (node (node (node (lf 11074183301) (lf 11274616860) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 647235) (lf 16712114389)) (node (node (lf 82209907429036952849072136) (lf 116560447045686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941055115281) (lf 8117540287063797563540) (lf 3358983)) (node (lf 1261025489527685128) (lf 4228341787) (lf 14765719712) (lf 3277117)) (node (lf 106113677910161) (lf 35738356260897) (lf 909419) (lf 3342701))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 876603) (lf 7315496973) (lf 2056315)) (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 118211594469526) (lf 3277083)) (node (lf 1269787) (lf 68723570860085) (lf 13134568226422339960868) (lf 3424585)) (node (lf 55528894308389) (lf 1597507) (lf 16980484269) (lf 3539321))) (node (node (node (lf 2751668233) (lf 14362001443) (lf 2751668233) (lf 2751668233)) (lf 11879686309) (lf 6375989319) (lf 68727731888189)) (node (node (lf 47830836387863) (lf 125358553464916) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 6376087579) (lf 3309863)) (node (lf 10478020867438799962124) (lf 864795044787683500) (lf 131407277777095) (lf 3473749)) (node (lf 125906229436549) (lf 97926681115943859833552900) (lf 16040911023) (lf 9663963152)))) (node (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 1035945575395639430) (lf 2007267)) (node (node (lf 43433863667727) (lf 12080144436) (lf 43433863667727) (lf 43433863667727)) (lf 12819226791) (lf 14295916691) (lf 3187075)) (node (node (lf 100615985488019) (lf 16643981419) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036613654) (lf 16980353229) (lf 3424565)) (node (lf 18144022470681) (lf 106115691307167) (lf 15638257893) (lf 3391845))) (node (node (node (lf 1105927) (lf 548892) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 1679555) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 12214689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 9003002018649834291348) (lf 3522833)) (node (lf 153933775577096) (lf 12685107379) (lf 1859683) (lf 3350935)) (node (lf 10805780625) (lf 4362575921) (lf 1958123) (lf 3482023))) (node (node (node (lf 1122313) (lf 116558836432926) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 14027432077) (lf 13946297033705294348346)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 16711885015) (lf 3440925)) (node (lf 10404369013426501156891) (lf 68723839311901) (lf 9003074085041039229124) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 130307497500845) (lf 3309947))) (node (node (node (lf 92918464454789) (lf 16643981347) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 14027448519) (lf 14020088513050138345532)) (node (node (lf 30238650327059) (lf 136353669906516) (lf 30238650327059) (lf 30238650327059)) (lf 169328347856932) (lf 14698569883) (lf 3424553)) (node (lf 18144022454295) (lf 1135012671898681516) (lf 1071984270166999238) (lf 3408215)) (node (lf 1368103) (lf 125908377182341) (lf 16040927409) (lf 105562780467216))))) (node (node (node (node (node (lf 548869) (lf 126453501706256) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 6912860231) (lf 130857723298000)) (node (node (lf 756688309476966532) (lf 11274838056) (lf 756688309476966532) (lf 756688309476966532)) (lf 8707709976289488437388) (lf 1071971074416623758) (lf 1139548161054572732)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 1098981675319574692) (lf 51133398294557) (lf 3195179)) (node (lf 52231030431771) (lf 34638576148511) (lf 1908841) (lf 3244381))) (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487942) (lf 1477224662940811272) (lf 2056371)) (node (node (lf 113810124955783) (lf 126455917625396) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 1744981) (lf 3293443)) (node (lf 118209782210711) (lf 104465887019158) (lf 1576312102422429726) (lf 3408183)) (node (lf 18143888220177) (lf 12819325087) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 4765048839) (lf 15435874332) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 1794243) (lf 2039929)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 188022327394326) (lf 3277079)) (node (lf 119307817394325) (lf 12550824091) (lf 1876069) (lf 3506497)) (node (lf 319523) (lf 106115557105825) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 1140924421) (lf 138549069316126) (lf 1140924421) (lf 1140924421)) (lf 4094042157) (lf 14832738445) (lf 2056379)) (node (node (lf 954862087049461892) (lf 1925187) (lf 954862087049461892) (lf 954862087049461892)) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3227941)) (node (lf 119857371898002) (lf 106115557187765) (lf 9003074085041038983332) (lf 3342667)) (node (lf 125905692598437) (lf 5704884293) (lf 1958119) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 10200776728) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 56630687883271) (lf 130857454665904)) (node (node (lf 95117487743109) (lf 125355600674856) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 1712335) (lf 16779165886)) (node (node (lf 118207768879251) (lf 15301697636) (lf 118207768879251) (lf 118207768879251)) (lf 1098981675319459988) (lf 68725718556701) (lf 3326251)) (node (lf 105014032031895) (lf 11732417495893667069982) (lf 8121032807) (lf 3211615))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (lf 57727112241189) (lf 1477237857751433224) (lf 1126034062429536434)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 186923151433796) (lf 3416479)) (node (lf 7896026205551422750854) (lf 4228358203) (lf 14564335777) (lf 3359035)) (node (lf 10625612834976808796176) (lf 12819226783) (lf 16712016041) (lf 3539303))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 6241755205) (lf 16712106200)) (node (node (lf 12013756563) (lf 12885778496) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 118761685926038) (lf 3490073)) (node (lf 972861642219094152) (lf 35738222026805) (lf 13134568226422340206660) (lf 3342661)) (node (lf 29140078370853) (lf 869299194305052832) (lf 15906676941) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 12885426211) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 5436465223) (lf 8389615709)) (node (node (lf 47830433718291) (lf 16912449603) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 6376104027) (lf 3211559)) (node (lf 51129505521691) (lf 139101174472885) (lf 13208337187768711561254) (lf 3375445)) (node (lf 99517413499013) (lf 6778560517) (lf 1958063) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 127008023044231) (lf 811059)) (node (node (lf 112159850864772) (lf 138549740404776) (lf 112159850864772) (lf 112159850864772)) (lf 11879702695) (lf 1712273) (lf 8389599297)) (node (node (lf 100615582834823) (lf 15435915366) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036711974) (lf 139103053766869) (lf 3309875)) (node (lf 855771900802154638) (lf 106115691372719) (lf 66527500738601) (lf 3309923))) (node (node (node (lf 13221666949) (lf 12080021532) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 745551) (lf 16712114357)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 9003002018649834406036) (lf 3383707)) (node (lf 153933775577110) (lf 3959840795) (lf 14765654176) (lf 3326269)) (node (lf 10805829777) (lf 4362592317) (lf 876643) (lf 3211631))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 14027432133) (lf 8389615707)) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 14564384981) (lf 3293467)) (node (lf 17044376608787) (lf 35738221977645) (lf 130307497681093) (lf 3457353)) (node (lf 55528088969221) (lf 565315) (lf 15906480301) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 15301640227) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 7449731143) (lf 8389501021)) (node (node (lf 30238247673863) (lf 126458065109076) (lf 30238247673863) (lf 30238247673863)) (lf 33538661834789) (lf 14832853203) (lf 3326247)) (node (lf 10478164998020239958042) (lf 1135012671898730676) (lf 131407277777063) (lf 3490133)) (node (lf 810742502202318980) (lf 125908377247941) (lf 16040960233) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 4765294601) (lf 2007251)) (node (node (lf 87420906365063) (lf 13087703092) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 14698602707) (lf 3195139)) (node (node (lf 118208171532435) (lf 16644923512) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3473717)) (node (lf 35736342749213) (lf 12953575599) (lf 136904835916005) (lf 3424613))) (node (node (node (lf 1543577607) (lf 1597468) (lf 1543577607) (lf 1543577607)) (lf 128104447402121) (lf 1794253) (lf 16443547861)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 1761367) (lf 3358995)) (node (lf 88520954929301) (lf 12685107355) (lf 6913040483) (lf 3375425)) (node (lf 12953329817) (lf 4362477601) (lf 1925347) (lf 3359091))) (node (node (node (lf 1140924423) (lf 117658348077086) (lf 1140924423) (lf 1140924423)) (lf 1532079) (lf 14832738501) (lf 2072827)) (node (node (lf 117110136316053) (lf 15301640259) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 14564384921) (lf 3490077)) (node (lf 10404369013426501148690) (lf 33538661785629) (lf 9003074085041039229092) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 139104127393965) (lf 3342715))) (node (node (node (lf 92919001325701) (lf 16912449571) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 16040730831) (lf 139105067049149)) (node (node (lf 47830836371475) (lf 138552693194836) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136125476) (lf 16846119067) (lf 3457321)) (node (lf 34636831121435) (lf 1564735) (lf 1071984270166999206) (lf 3473751)) (node (lf 30239724216359) (lf 954875284410613892) (lf 16040730801) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 6912925767) (lf 130857723297968)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 1712209) (lf 1139548160517701820)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1098981675319574676) (lf 68725718605853) (lf 3244331)) (node (lf 52231030431767) (lf 34638307647519) (lf 66527500755045) (lf 3277149))) (node (node (node (lf 10000343173) (lf 10201423896) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 12101532530699875680264) (lf 1859795)) (node (node (lf 783713206245908614) (lf 12080472116) (lf 783713206245908614) (lf 783713206245908614)) (lf 8781505959783715618958) (lf 186923151433796) (lf 3326211)) (node (lf 118209782145159) (lf 100617260679318) (lf 14832836817) (lf 3473719)) (node (lf 35736342732825) (lf 105015642808479) (lf 16712016101) (lf 3408231))) (node (node (node (lf 79187223900077411688054791) (lf 876572) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 25233924200)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 1540282755446259734) (lf 3375385)) (node (lf 720660063086346376) (lf 16845856923) (lf 55531981545509) (lf 3522881)) (node (lf 417827) (lf 869299194305052832) (lf 13429720636300764741676) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 11274616867) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 15906480269) (lf 16846119099)) (node (node (lf 1237015) (lf 1597547) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 16711884953) (lf 3309861)) (node (lf 119859250970779) (lf 139101174472891) (lf 1892455) (lf 3178833)) (node (lf 99517145063557) (lf 6778626117) (lf 16040911055) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (lf 88859811120682653817520134) (lf 127008023109831) (lf 129757943038128)) (node (node (lf 112709673787525) (lf 126455112319016) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 14027448465) (lf 2048190)) (node (node (lf 87421443301511) (lf 15772450916) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 12839492372788972978204) (lf 3522863)) (node (lf 7010483411371519295630) (lf 106115691405495) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 11074117765) (lf 10603446300) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 647245) (lf 16980582645)) (node (node (lf 44533509398541) (lf 12214362166) (lf 44533509398541) (lf 44533509398541)) (lf 35737416622097) (lf 186923151433796) (lf 3514795)) (node (lf 1253401) (lf 4094124083) (lf 14765719760) (lf 3391803)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 1117020816129425576) (lf 3178861))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 7315497029) (lf 136905574121688)) (node (node (lf 14161240211) (lf 15772155968) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 972895731106496662) (lf 3522841)) (node (lf 972865490711134344) (lf 35738222026781) (lf 13134568226422340206628) (lf 3375433)) (node (lf 55528357437477) (lf 106115624206496) (lf 15906676909) (lf 3473785))) (node (node (node (lf 1677860873) (lf 1597475) (lf 1677860873) (lf 1677860873)) (lf 7315365933) (lf 6376005711) (lf 8389615677)) (node (node (lf 17044108140551) (lf 16913031292) (lf 17044108140551) (lf 17044108140551)) (lf 12282388627) (lf 8255152219) (lf 3227943)) (node (lf 51131384569883) (lf 139101174472877) (lf 13208364209916567142438) (lf 3391829)) (node (lf 125906229502117) (lf 55531042086981) (lf 16040714415) (lf 9663905808)))) (node (node (node (node (lf 106662426886276) (lf 100065759117336) (lf 106662426886276) (lf 106662426886276)) (lf 127005338443943) (lf 963883583311200390) (lf 203417839222834)) (node (node (lf 112161729937549) (lf 100067638165556) (lf 112161729937549) (lf 112161729937549)) (lf 12819243183) (lf 14430150867) (lf 25770819704)) (node (node (lf 118207768879239) (lf 136354877866086) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711958) (lf 14832804045) (lf 3375413)) (node (lf 855771350710796430) (lf 106115691372703) (lf 7047258153) (lf 3342691))) (node (node (node (lf 13221798021) (lf 12214255644) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 125356540198966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215908654132681342992) (lf 9002984002601856041108) (lf 3244301)) (node (lf 153933305790472) (lf 94905178124558541550665754) (lf 14497218720) (lf 3277119)) (node (lf 12953329823) (lf 4362592289) (lf 1007723) (lf 3285391))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 14832771277) (lf 8389615675)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3326235)) (node (lf 32437673631771) (lf 35738221977629) (lf 130307766132933) (lf 3490121)) (node (lf 55528894341157) (lf 581699) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 15435874339) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 7449862223) (lf 8389369917)) (node (node (lf 47830433718279) (lf 14227955796) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136125476) (lf 16846135515) (lf 3375401)) (node (lf 10478164998020239958028) (lf 1135012671898730668) (lf 128108608413863) (lf 3539285)) (node (lf 1026915284316102788) (lf 117111747289221) (lf 16040960177) (lf 98965710602256)))) (node (node (node (node (lf 4630618117) (lf 116558433779736) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 7047012361) (lf 2007219)) (node (node (lf 96217938927759) (lf 116560312827956) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 14430134419) (lf 3227907)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841239) (lf 1135028616763703500) (lf 3506485)) (node (lf 18144022437905) (lf 12953575583) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 4764803079) (lf 14227767324) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 1695939) (lf 16443547829)) (node (node (lf 3422740499) (lf 138550679928886) (lf 3422740499) (lf 3422740499)) (lf 12953460911) (lf 52232641372183) (lf 3391763)) (node (lf 88520954929289) (lf 16845873339) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 12953329809) (lf 11806208975238779502624) (lf 2056427) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 125354929586206) (lf 22541666164743) (lf 22541666164743)) (lf 128655344124076) (lf 15906480325) (lf 16980599003)) (node (node (lf 117110136283269) (lf 15302418532) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 136903762043033) (lf 3522845)) (node (lf 102815008776339) (lf 68723570810925) (lf 8707908163813707907236) (lf 3244363)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 9298226494919463764140) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 16040714439) (lf 139104127525053)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 169328817643556) (lf 1126020867820241050) (lf 3506473)) (node (lf 52231030448159) (lf 35738356244535) (lf 1044962122311188646) (lf 3490135)) (node (lf 25841275035655) (lf 1026932878448541828) (lf 15906709713) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x130232dc5b70cb5 0x187c1864923880e 0xb9c19243038606 0xe4c1ce825e924b) (w 0x1e6e3f1879a924f 0x1a1e34486190d0d 0x1de2344c2db05f1 0x24ae3a789298fd2)) (q (w 0x1b1c496c7e90e45 0xb6c09a8317125f 0x1f863f187e09263 0x157e2af861b0ac9) (w 0x15f22b2c2a50151 0x3e409a49338c52 0x24de311868a926b 0x12d42e5803507fd))) (q (q (w 0x18e432f86810962 0x3140b149398932 0x24f649486c69277 0x1874259493f8986) (w 0x188c25a44b38976 0xc5a25dc6390d02 0x250e081894185b6 0x18e44a2c65d0d01)) (q (w 0x252608984cc928f 0x5a24a5c1030989 0x1bc24a6c2ef05da 0x172c45146f18f6e) (w 0x172c479494f9156 0x18ec490495191fa 0x6dc43249538c6a 0x6c40a7495591a6)))) (q (q (q (w 0xe441cd825e92af 0x256629e85688723 0x1a1236cc7e30db1 0x37425a495b8cba) (w 0x1de43f4876c92bb 0x218c0db88d092bf 0x258e3f1873e92c3 0x22224b2c7d70eb9)) (q (w 0xdb44ad496789c6 0x25ae31d895a92d3 0x257c255496d86da 0x1ad43de861692df) (w 0x25c631786488f7b 0x25ce32e83710d09 0x1c6a4bac3ad04bd 0x125c266471b8f9a))) (q (q (w 0x25e6450889f12ef 0x1df24bdc39f0d1d 0x1c5a4bec7a90f76 0x260618a897f925a) (w 0x15aa4c1c3ab0649 0x1f8c3b749858b0a 0x26262e5855a930f 0x258e1df89630e31)) (q (w 0x19324c5c9831159 0x1f343b8498d8c5e 0x1a0a4c8c6db131f 0x19044ae49938cba) (w 0x1b0e361810692bb 0xbfa4cac92d0e79 0x1c6e1df87410e36 0x20fa4cbc1e104bd))))) (q (q (q (q (w 0x97a4ccc83501ba 0xb441e8499b8586 0x1c8e3918314933b 0x22aa4cfc2db05f5) (w 0x23ea4d0c6350c5e 0x1a1a4d1c8a901ba 0x1abc36e49a58b96 0x18bc31c88fa8d5f)) (q (w 0x23f406e88aa8dbb 0x18ec31c889e934f 0x1c2c3c787629353 0x97a4d5c255086e) (w 0x22a24d6c5bb0bda 0xc9a4d7c63b0c5e 0xbac18349b18432 0xb441e449b381ae))) (q (q (w 0x26de2f68606936b 0x26e631d836d0d09 0x26ee0d7839f079d 0x1c3612a86a90e19) (w 0x1f224c0c981133d 0x12d24dec7190fc6 0xb6c4c049bf892e 0x27061cf81949303)) (q (w 0x12d24e1c6150aa1 0x9cc12f49c58c72 0x27263f18718938f 0x1a1a475c8eb002d) (w 0x1e4438f49cb8ba2 0x12ac17d89cd8eea 0x1e7c3dd8772939f 0x274e2a884ab13a3)))) (q (q (q (w 0x97a4eac2130651 0x1e443ba49d78746 0x276e0de889893b3 0x231a4eec1bd1189) (w 0x1f343e549df837a 0x27864c387c88f97 0x146429949e38956 0x1e924f3c1b113cb)) (q (w 0x27ae3cc89e98fd2 0x13fa4f6c62b064d 0x3140c749ef8cbe 0x27c628d852e831f) (w 0x9524f9c5cb0c0d 0x14644ad470b8e16 0x6c429b49f58c72 0x27e627c853293ef))) (q (q (w 0xf3a4fdc61f0d01 0xb1c30749fd85a2 0x6dc4e049ff8ba6 0x280630c868e9383) (w 0xf1a42cc859002d 0x1be2501c29b052a 0x1d02502c7190fc6 0x18b2503c6fb0f9a)) (q (w 0x25943da46678cce 0x1f343a94965886e 0x282632e868a8ea7 0x1a7a505c0710fd9) (w 0x243838a0d8f8a 0x28461b8825e941f 0x284237dc7cd0df5 0x28343af4a1186d2)))))) (q (q (q (q (q (w 0xc22506c4370012 0xb9c1844997932e 0x2856319864a9427 0x285e3b787e30ea1) (w 0x154250cc2db0629 0x1aa43534a1b83a6 0x1aa617580d08d4f 0x2876356876f094d)) (q (w 0xe8450fc27904bd 0xb9c4928309060e 0x288e176862c9443 0x1ca4512c7910efd) (w 0x28a6176825e944f 0x1542515c65f0c59 0x192a516c1d30b2e 0xfa44644a2f8c5e))) (q (q (w 0x28ce31886489463 0xf3251ac5cd0ab5 0x17542234a378696 0xf74306860708f6) (w 0x183413b86049473 0x28f630c868a9477 0x135c3244a3f8c96 0x28ec2ef4a418c66)) (q (w 0x199412f4a438c0a 0x291e5138318948b 0x1d5a524c47b0c19 0x10ac37f87578f22) (w 0x1ac436746ff846a 0x129a525c13b0d9f 0x18d43254a4d87d2 0x263e4c787e4949f)))) (q (q (q (w 0x1a7e350869f0011 0x156a350c6b50e45 0x18c432546b58c62 0xa6c14a83c88e47) (w 0x294e243860494a3 0x199a52ac5970851 0x1cc52a4a57893a 0x29661f488a294ab)) (q (w 0xc1252dc3e9116d 0x1ac43804a5d85ce 0x1caa52fc2350e03 0x85c12f472b8d62) (w 0x1ac6358872094c3 0x952390ca0f04a9 0x185418a47078e0e 0x298e0398428941f))) (q (q (w 0x10da532c1990275 0xd9412f475f8ebe 0x189419f899694cf 0x172c2ae49978b7e) (w 0x1c643f186c894d3 0x29ae3cd87508e33 0xc1a536c79b0df1 0x9e41834a6f8066)) (q (w 0x1d563dd875494e3 0x3341784a738d96 0x285e50b84aa85e3 0x29d6039806f0fe9) (w 0x4e253bc5d90ab9 0x261c364492f925e 0x2253dc4ab14f3 0x244a34cc69b0d32))))) (q (q (q (q (w 0x1a6e31889a103a6 0x1ab6356876f0951 0x1bf253ec9290e2d 0x29fe36586fd8f76) (w 0x24d4540c93d0989 0x291c2624a8381f2 0x2a1607c82db148f 0x2912543c6b105f5)) (q (w 0x29e409a4a458b7e 0x12a2545c4a91513 0x71c17d4a8d94f2 0x1b44014a8f8386) (w 0x2a4e0d983c69523 0x1a3254ac3830635 0x3cc4294a978cba 0x2a6e38c82fa9533))) (q (q (w 0x158254ec2db0631 0x165c1194a9f87f6 0x1b643644aa183a6 0x29cc09c4aa382ea) (w 0x126c177862c94e7 0x2a9e1d28692954b 0x2aa6456821b1105 0x1bda555c7e90e9d)) (q (w 0xd143164aad8fd2 0x19945534aaf868e 0x2ac614e80a8954f 0xc7618e8a270989) (w 0x299a327c6350c9d 0x9e41bb4a6786d6 0xdd412c837a9567 0xdee273865086eb)))) (q (q (q (w 0x28fa4bfc97f05f1 0x12da51fc5790aee 0x1fa43cc4ab5892e 0xbec30a854e956f) (w 0x183422c86069573 0x2af614e80aa9577 0x299a55fc0730469 0x2b061e783cb057a)) (q (w 0x1932561c50d0951 0x169c3254ac589c2 0xf2c2ec8926958f 0x2b2632e836d0d06) (w 0xc12565c4db0c99 0x1a0c3128acd84e6 0xafc1e74acf84ee 0x55c0ac89aa95a3))) (q (q (w 0x2b5653c813295a7 0x2b5e16585f50509 0x192a56cc6331589 0x2b542554adb8b42) (w 0x18d45654ad58336 0xb9c5378a5c95bb 0x2b7e24e84ca94df 0xc0a570c11f11d5)) (q (w 0x1a3a571c3d104e6 0x257c2544ae58732 0x1b3c0994ae78986 0x2bae165825e95d3) (w 0x4ca576c2cb07a1 0x28c42554aef951a 0x262e4c5885495e3 0x262a579c97d0989))))))) (q (q (q (q (q (q (w 0xc124c5c0e701e6 0x2bd612c82e903ee 0xc9a57bc7e30f4d 0x23aa57cc05700b2) (w 0xc1c52e80c30066 0x29ac2144afb85ce 0x2bfe2d0865095fb 0x15f2495c92b0851)) (q (w 0xa6c1124b018a82 0x2c1627c81689607 0x2c0a583c04d029d 0x133c193832515f2) (w 0x257c26244cf8232 0xc22581c4070952 0x2c2606c81510052 0x18543c887ab0ad9))) (q (q (w 0x1434256477f8efe 0x2c3615f8a669617 0xc76262877f0639 0x19ea3bfc36b15d9) (w 0x2bb6256898f931e 0x15323cec7cd0f39 0x5640ba4b0f93a2 0x2c462e0868282b3)) (q (w 0xf2c1e882cb0721 0x1ea63dd87a89627 0x12aa57bcaf70edd 0x123429b4b1594b2) (w 0x2ab655687a4962f 0xc9414a81150449 0x10042c14b198646 0x2c762f0868a9637)))) (q (q (q (w 0xe6434685750645 0x2c2e3b98b0a8aeb 0xc9a58fc9cd0959 0x1e7a590c1fb01ce) (w 0x9c0a54b238f76 0xce45594b25829e 0x2bfa559c309060e 0xa541e74b2789ce)) (q (w 0xdac53383911653 0xf4416483909657 0x27c1534b2d8796 0x299c5958391057a) (w 0xc1a595cb2d06d6 0x2c442a94b2f8c4a 0xc3418381cb0c4a 0xe3c1ca8aea9623))) (q (q (w 0x15fa575c3cb07a2 0xbf2598c1fb0802 0x28b43c886150e3e 0x1eec253879f0eea) (w 0x74c1f48b0b0a1a 0x1e7e49487c68eeb 0xc8a585c38f04bd 0x13544bb4b338732)) (q (w 0x2cde1f18550966b 0x2ce601380290605 0xa6c19080550445 0x2cf62e586829677) (w 0x1de259fc4dd029d 0xfa42628551156e 0x271a3bcc53d080e 0x2b0c42449c7852e))))) (q (q (q (q (w 0x2d06027857e956f 0xc1c18682e9138d 0x37425b430d87a2 0x2d1601585609687) (w 0xc12568c92715a1 0x160a5a3c61b0c52 0x1a2a5a4c5410bca 0x18a41844b4b8bca)) (q (w 0x125c5a14b4d8c36 0x116429c4b4f8c82 0x1a9e353800888b3 0xc9a5a8c2770ac5) (w 0xe545334b538442 0x15ba5aac3d1079e 0x27c0ca4b57880e 0x17b42f2822496b3))) (q (q (w 0x5d25adc68d0646 0x1dec36d84c10306 0x1dbc3b887e30f9a 0x1dbe1d489d68db7) (w 0xc223b8c25d06ed 0x1a323e6c63f03e6 0xa7c19149d78bc2 0x19741d4868d16bb)) (q (w 0x249414d832696bf 0x198412f8b6185ce 0x2d9629e856a96c7 0x4b2538ca710611) (w 0x10a25b3c00d0016 0xcfc3164b69942e 0x1d1e3a4874696d7 0x24925b6c2950651)))) (q (q (q (w 0x14f42b64b6f8ede 0x24925b9c40716e3 0x2d7c5084b758732 0x29143464b7785ce) (w 0x2dee31a864c96f3 0xf3a5bec0c70c59 0x10a25bfc1b70722 0x38a3d2c7a51556)) (q (w 0x12d2555c0110016 0xa645224b818a32 0xdbc1b3825e9707 0x95c12e8378970b) (w 0x2e26312868c970f 0xf3a5c5c5410af5 0x2e125b6c39516da 0xac25b4b8d857e))) (q (q (w 0x2e461cb8328971f 0x21925c9c5010a65 0x17b45224b958d2a 0x21125cbc6910d1e) (w 0x1a3a5ccc91906b6 0x194c18b8b9b86fa 0x4444c14b9d8c26 0x25d45cb4b9f85ce)) (q (w 0x2baa4bac5e5154e 0x158a575cb55161a 0x2d563408b0d8c42 0x291412f83a50d1d) (w 0x18942dc86829743 0xdb41e58307061a 0x2e8e1f48912861b 0x2af22b2c4830ac9)))))) (q (q (q (q (q (w 0x1445584abd80a2 0x10661ee84189563 0x105a2a1c3e10a85 0xf7c251441787ba) (w 0xff61ed83fc8947 0x106a1ffc3db07fd 0x16e42ef441b87ba 0x2e9631a8a5c8bbf)) (q (w 0x284a34dc62f0d35 0xd141784a138c6a 0x2d3e26c8b4e85e3 0x171a2e4c5b10b91) (w 0x71410745c78b62 0x8360e2820c841f 0xb92108c1c50421 0xf541f942e5838e))) (q (q (w 0x76e0e181da87e7 0x14fa2f1c5b30bc5 0x70c0ee453f8b6a 0x77e0e181de83bb) (w 0x29da4b9c63b12e5 0x18f454f4a778c6e 0x2d0e3208b42953f 0x2a525b9c58916e5)) (q (w 0x18dc5aa4ba78206 0x2b3e1b88ace96ab 0x265a12dc25b1471 0x3e44c549978c32) (w 0x28e60d98b2c9317 0x2caa49cc4451271 0x2d845104b2b8366 0x2b2631b8ac89443)))) (q (q (q (w 0x22588c63b1621 0x1a7400446a58d4a 0x2635180088d3b 0x11a011c6ab0045) (w 0x1af406040478d66 0x1aae35f80c08d47 0x952060c6c10181 0x1c1412a46b38e06)) (q (w 0x95638482548d7b 0xb92149c70f0525 0x1c5417246bf8e26 0x1b06396833685cb) (w 0x10da19bc72f066d 0x1d7421b47038eb6 0x1c263b084368e0b 0x10da387c763086d))) (q (q (w 0x1e5c29f44378eca 0x1c563ca853e8e27 0x185a29fc7930a7d 0x1f0c30b472d8f7e) (w 0x185e3e086168e5f 0x196a3adc7d90cb5 0x1f6c32d475d8fba 0x11e3f480468cb7)) (q (w 0x1b02351c7e90d45 0x1f8c01146c18fd2 0x1aae3f186aa8047 0x1cb219bc7e3066d) (w 0x1eec35c472d8fc6 0x1b363c886cc8d73 0x1b7a060c7910181 0x1d2435d46df8e92))))) (q (q (q (q (w 0xa4e3a482928d77 0x1aca375c7d50dd5 0x1f5438146b38faa 0x14fe3ea853e8e07) (w 0x1af234ec7d70d39 0x1f5c38246bd8fae 0x1b963e286e48e0b 0x1d2a377c7c50ddd)) (q (w 0x1edc00447498f8a 0x9563db82548013 0x1b52384c7b70e11 0x1e3c3b546d58f1e) (w 0x1d863c787888e97 0x1c3a352c78f0d49 0x1cec39c470f8f1e 0x1ba639d86e88e73))) (q (q (w 0x1bd236bc73b0dad 0x1cec39a46f58e76 0x1b8639d86e08e6b 0x5a21fc43f002d) (w 0xf6c00b43df87be 0x1cee437801687b7 0x5a3b1c8e7002d 0xf7400b43d387a6)) (q (w 0xf861f0801687bb 0x5a21dc43b002d 0x221c00b4445888a 0x1dae46f80168ecb) (w 0x5a3c4c8d7002d 0x23bc00b478f9186 0x1e4e46d80168f23 0x5a3cac8b1002d)))) (q (q (q (w 0x207400b479791c6 0x1eee44e80168f6f 0x5a3dfc7ff002d 0x542234017907a) (w 0x3e0078446802b 0x29ba009c013088d 0x72438944478c6a 0x1c560e487148e27)) (q (w 0x2b3a29fc1c90a7d 0x10f449c47c18c76 0x1dd61b087748f87 0xbea3bcc5890ef1) (w 0x74c55c47c58c2a 0x4c00783de8fab 0x1f5e24d89370bd6 0x1f6608a810b0f1d))) (q (q (w 0xe0c4a18995077d 0x1f760e985528fb7 0x1f8e0e989c305ed 0x12642dc85d10fad) (w 0x18e428c84b50976 0xd5c1ac884a8faf 0xb7c16e87208fd3 0xbfc17c81d10fff)) (q (w 0x27243cd87e2903b 0x4c00a88ea8fc7 0x23aa41ec91d001e 0xc5a437c1150216) (w 0x15fa443c3830206 0x1cac18b489d8436 0x198416383729163 0x172c34386810c1e)))))))) (q (q (q (q (q (q (q (w 0xdda461c5a90c6e 0xc242ae82e90b9e 0x7a431f8b4d0606 0x1b6c58148d78b52) (w 0x143420383611586 0x173424886048db7 0x237e140868491b7 0x19945388377060d)) (q (w 0x26f417c48e38c4a 0x7a4175830891cf 0x24e63b7832491df 0x26aa4cac9e30c8d) (w 0x15442d88267089e 0x101c45249bd8a9e 0x168c2f286069387 0x1a3c15183ae93c7))) (q (q (w 0x1c3a537c65d1412 0xc2255cc5230a42 0x2cb61738acf83ce 0x164c45b4ba98c76) (w 0x2eb62c988f29757 0x14ba471c61911c5 0x164c4514baf891a 0x2ece2c989129763)) (q (w 0x2ed616f81550d45 0x91c19183a3138d 0x17942d189330492 0xd5c3ed4bb78436) (w 0xb6c4bf89428fb7 0x85c5224bb98706 0x278c346857d0b9e 0x2eee2d485410bca)))) (q (q (q (w 0x2ef62f2821b0af9 0x1a445c1c2751705 0x2efe1e783cb0d1e 0xe741e74bc1873e) (w 0x2c2a5c6cb85171a 0xf441e582bd0592 0x2f0e1ca83ce9617 0xc125c6cb8d0795)) (q (w 0x2bd41748bc58066 0x1f0414b825f15eb 0x2f1e18683d10796 0x4ec5e4ca79095d) (w 0x2f364c384aa9797 0x2f3e31984d70c99 0x81e10082070e41 0x2f1a390c65d0d1d))) (q (q (w 0x7da5e3c36d0c76 0xc14183803304fa 0x2f4634386850c4a 0xc1a5e9c1fb0461) (w 0x97a57ac2e915ea 0x2d92164c2c9057a 0x70c1184bd5840a 0xb244044bd7838a)) (q (w 0xb8c18b491d923a 0xc925edc0eb17b3 0x17044c94bdd872e 0xf541ec88dd0a9a) (w 0xe24128838c97bf 0xe641cf885284a3 0xe360788a8a8713 0x1c825f0c6610d09))))) (q (q (q (q (w 0xdc1ff4be3873e 0x8142b64be588be 0x35c06f83d297cf 0x4c00a878e97d3) (w 0x80c18c4beb801e 0x2fbe28084a897db 0xc5a5f8c39f0799 0x95439b4bf381e2)) (q (w 0x23aa1c5c32d0716 0x2b8208ec11d0246 0xf542534737824e 0x2fd62e9899295c3) (w 0x1c825fbc5d3124d 0x1ebc2e44bf98756 0x1c425fdc5b10e06 0x1d9a15bc2b70d66))) (q (q (w 0x99c2e447118e06 0x2ff617383068ecf 0x29525ffc5e51411 0x2e5a600c3d707aa) (w 0x300e1cc83c906d6 0xc52602c6150ad9 0x70c1194c078512 0x6cc5f84c09838a)) (q (w 0x3036021856c9817 0x2d92607cbf910a9 0x4ea608c28b050e 0x2c8c3e74c1380ce) (w 0x14f4323854f182b 0x18ec1b68bfc982f 0x306e1cc83c89833 0x191a606c0411819)))) (q (q (q (w 0x1f443234c1d8f92 0x1b3c3e94c1f8d9a 0x2a5a610c6470272 0xdf418a4c238bca) (w 0x16e62dc8bf6984b 0x1532613c5e50c19 0x1cc1194c298a7a 0x2fde5fb8a969857)) (q (w 0x30b631d836d14b9 0x191a617c2e7064d 0x154a618c6fd0f9e 0xc8a619c44d08a2) (w 0x1c343d94c3585ce 0x233261bc5b10ece 0x153261cc91f12da 0x17943484c3b88a2))) (q (q (w 0x30fe32088fc987b 0x3032620c3890649 0xd3c0b94c438a7a 0x3116039842a869f) (w 0x4ea623c03707b5 0x4c3b54c4980e6 0x30fa625c00f002a 0x1d5c3e84c3f8c76)) (q (w 0x313e2f28580989b 0xcaa628c2bf04bd 0x233c5f54c53824a 0x2fae60f813a919f) (w 0x153262acc310469 0x282262bc5b10b6a 0x1ea43e74c598bd6 0xdc45fa4c5b8c8e)))))) (q (q (q (q (q (w 0xac43854bf58c76 0x87c2be42ab8556 0xb2c5cb4c5d8bd2 0x1e4a601c3991806) (w 0x241400a800f0026 0x317e4938b96920b 0x19745fa876f0d1d 0x318e556823498c3)) (q (w 0xb2c15f892716f1 0x31961f6842896f3 0xc12633c2050465 0x24bc18d4c698c4a) (w 0x31ae32f883c925f 0x15b2549c2d51525 0x14f42c58bd508ea 0xe344314475840a))) (q (q (w 0x31be092898298db 0x12d425b845d07fd 0x31ce00680d718e3 0x2e8263ac6610d05) (w 0x2fd43908a090546 0x31be1738c6e98ef 0x318263cc65d0c59 0x7da63dca090b76)) (q (w 0x31f631a8a5d088e 0x97c50885d30d05 0x132c02b812898ff 0xf8c2144c81899a) (w 0x321600783fe9907 0x15ea643c6210af9 0x1eb2644c68b0c42 0xeb45cb4c8b8e56)))) (q (q (q (w 0x1a8635086f6991b 0x8d4503ca07077d 0x30245368550991f 0x24ba536c1c30392) (w 0x15b2648c38301e2 0x162c29e820518c6 0x324e366813098c7 0x2cac56082a314cd)) (q (w 0x314251cc1b31472 0x16fc3454b2b8596 0x2fd449345bb8b76 0x249c2f986908b7f) (w 0x32561b58a6718a3 0x39c64bc40109a5 0x326e06f80169933 0xf4264ec79b0a99))) (q (q (w 0x35c1ee4c9f85aa 0x326e06b8c9a9943 0x12da2a1c5bd0a85 0x2f1418345bd81ae) (w 0x328e073831a978b 0x1eb2652c49f07bd 0x17ac5214ca78d9e 0x174428e89469953)) (q (w 0x17b41d6868c9957 0x31f65bb8c7c995b 0x31f4341827d1749 0x2e9631a865d16ee) (w 0x153263ec0f110b9 0x2352657c3e70b86 0xaec12f4cb195c2 0x32ce3048aa7058e))))) (q (q (q (q (w 0x32ca65ac45f07fd 0x11b42b44cb38bca 0x168c659447188e2 0x32de20084229967) (w 0x108a3dac7b50bc5 0x76a65cc3d707aa 0x168c5de4cbb84da 0x2a560788a94977b)) (q (w 0x15f265ec5e10ad5 0x106251fc57b147e 0x15ce2b98cbf88fe 0x1932660c0c902d5) (w 0x1b140834cc389be 0x9404c4cc58012 0x2b8a012c0b70172 0xc3204cc92706d6))) (q (q (w 0x139c4c6430d8c76 0x331e2e5868095c7 0x332e32f8cc98c6e 0x53c07280110105) (w 0x2e32666cb250296 0x17fc3404b8d8732 0x3346273864c999f 0x12b2308c61115d9)) (q (w 0x2bb62a687a113b2 0x11ec20b46118c22 0xf3c2e7892699a7 0x17945bc4cd58c0e) (w 0x33661f4842899af 0x2d0266dc4dd1291 0x17343074b41809a 0x33562f28cd499bb)))) (q (q (q (w 0x139c66fc6310c99 0xc9c026814c99c3 0x339608c84cc99c7 0x2e141e485f71325) (w 0x1a1a2fbca970bda 0x15e41124ce78ba6 0x5422bcc059053e 0x127c2664ce980f2)) (q (w 0x33b62e5899299d7 0x33be3bf89270795 0x223a678c1030985 0x2c742b44cf38b1a) (w 0x17942bd4cf5880e 0x33e65a6856099ef 0x7de1848a7103ed 0x157267dc641060d))) (q (q (w 0x157267ec5cf03de 0xa8c5ae4cff8a82 0x34060fd8b7296bb 0x2cca681c5bf0bed) (w 0x2e2610f85f31712 0x2b1a682c0550449 0x9b45fd4d078c62 0x3b407b86a69a13)) (q (w 0x15a2685c4370986 0x12c2686c4c712fa 0x2d745224d0f87c6 0x34463b786910d1e) (w 0x2252689c3e913a5 0x24a42624d1592da 0x18945668a449a2f 0x34661c789c6959b))))))) (q (q (q (q (q (q (w 0x297268dc2950449 0x14643434d199a32 0x2c3e58784aa9a3b 0xc5268fc4ed0951) (w 0x1312690c1c5038e 0x1bc3fe4d2381f2 0x121c24a84251a4b 0x4e2212c3d507ae)) (q (w 0xd044e34d259a4a 0x1f1a693c3d10796 0xd425a4d29925a 0x2f2409a4d2b8962) (w 0x34b60de85329793 0x58c697c3410d1d 0x15cc3454d3189fa 0x13f426d84cb0ca2))) (q (q (w 0x1b3c09a4d3389f6 0xc1c1758c469a6b 0xf542554c478606 0x348c3bd89871a6f) (w 0x16143254d3987ae 0x34f669c88d49a77 0x138469fc4ab11a9 0x261c09a81990a66)) (q (w 0x348c3c0877b0d9e 0x3e427c83d507ae 0x3141e94d4191b2 0x3504273881a9a87) (w 0x19346a2c8af1a66 0x5845dc88569a8f 0x35260d8853282c3 0xd640b084f91a62)))) (q (q (q (w 0x18d4317889b11da 0x351469688c11a8e 0x13e44578d411036 0x348a0b0cd3311b2) (w 0x139c6964d3187ae 0x35064e682f89a67 0x6526a2c5ed0d21 0x350a6a3c691054a)) (q (w 0x12542b24d4381b6 0x215c4e0839f0d22 0x24a4262894b01ce 0x1db4255456587ae) (w 0x236446a85350aca 0xf5429984dd09c6 0x159645784f9037a 0xe326a5c4e312b9))) (q (q (w 0xe7c42b8d4d8336 0x23b26a7c50d0d1e 0x13f441d8d4f1372 0x32541814d4f89f2) (w 0x221446e88e103d2 0x191c2cc85930b1a 0x236469189290f8e 0x2fa432084b509aa)) (q (w 0x23941eb8d4f11aa 0x1cb25f4c4f909f6 0x1e043bd872b173a 0xf641eb80f91a46) (w 0x3240944b9d85b6 0x135429984cd036e 0x191a6a7c4f909f6 0x354e4948d518f8e))))) (q (q (q (q (w 0x226c6a78b9d11b1 0x22bc2b2881b17d2 0x1a225cec16111d2 0x1db435887bd0cde) (w 0x2e7446a84ab0eee 0x226c16d83d907aa 0x22bc2b2881b17d2 0x23725cec16111d2)) (q (w 0x1a146a7c6370b26 0x1f2434486470696 0x12ac3bb89870d62 0xd40704d5587aa) (w 0x13ec25a84b1018a 0x348c46c4d5789f2 0x1c5c4948d5709aa 0x18e4342834b05f2))) (q (q (w 0x2e744768d5511aa 0xb6c27c84fd07ae 0x159440d8be91136 0x15960b088e9115e) (w 0x23745cec5930a99 0xf641ea85c10b96 0x97c2f6868a97d3 0x1a14340833d0502)) (q (w 0x355e27c84fd11ca 0x125429a4d5991da 0x357626e84cc9ab7 0xf546afc5931329) (w 0x18e431b88d511ba 0x58447488ed1ab2 0x13744a588d89ab3 0xf5c4a54d6187ae)))) (q (q (q (w 0x230434a8d589ac7 0x5860b088e90aca 0x19744728d4518fd 0x35660f483028acb) (w 0x5926b2c69511d9 0x336c26e84cd0192 0x35a60d881649acf 0x13746b3849f0a66)) (q (w 0x226c4b588ec9acf 0xe0c39589430d2a 0x35ac3c084c49ad7 0x59c42b833d0206) (w 0x359c46c83d70362 0x35ae2cc88849acf 0xf5c02d807d0852 0x12340074d6d87aa))) (q (q (w 0x359c47285350922 0x35be0b088af1182 0x14d4248848d0029 0x359c6b783d311ca) (w 0x359e45781611182 0x22144708be91965 0x1a542cc858d11da 0x1f246b0864710ae)) (q (w 0x1dcc4c389291646 0x149c46a8ae10eda 0x32ce28088e509c6 0x278c2ae82390af9) (w 0x238431b85410bca 0x16642c688dd110a 0x2fa432385850b26 0x1dcc4c38b230f92)))))) (q (q (q (q (q (w 0x17ac348423995c2 0x59c00a83411ac3 0x8e446a4d6f82ca 0x140434a88ed0a32) (w 0x35be28d8d6e9ae3 0x35ce6b1895f15c1 0x35d600a800f07a5 0x35c46b34d77891a)) (q (w 0x2c7c17c4d679182 0xcf41a083ca9af3 0x6f40628d7b82d2 0x2cf631b8b3c9afb) (w 0x6f46bd4d7f91ba 0x349e69383029af7 0x147a6c0c1bd0295 0x360e46a85010472))) (q (q (w 0x20ec6c2c36105f1 0x1ac46c1851b11da 0xf5425382db0eee 0x23ba6c1c8d50a02) (w 0x20c46e8d878c7e 0x215c2148a390b26 0x23643b98d730eaa 0x52c02d84dd15c2)) (q (w 0x3246c1889b028e 0x6f46be8d7b001a 0x14041ea88e507ae 0xcf40b44a3991aa) (w 0x191c60a855095c3 0x35ce4428c158b2a 0x36026bdc4e30295 0x28e26bec0c909c6)))) (q (q (q (w 0x22bc0b08d6709c6 0x5443aa8d6c9b07 0x4b426281af0efa 0x12f41e983d701ce) (w 0x6be0d78164825b 0x6bc6bd8d830259 0x22bc51c8d431afa 0x592096c1611ace)) (q (w 0x236426c8b250226 0x35f41e981af025a 0x5846b38a391a86 0x1664214412d915e) (w 0x7d20d7c3d507ae 0x6e429a4a3984fa 0x10a424380710ffa 0xf541eb85990846))) (q (q (w 0x34fa6a1c7d10eae 0x1f244c38d3f87aa 0x35ee16889ba9adb 0x136446c8d6310ae) (w 0x24a46a188851ada 0x17c42c14d438f8e 0xf641eb8be69adb 0x360e26e85329afb)) (q (w 0x36260de84e30a65 0x14d46bbc4911aed 0x359c0b081bd11ca 0xae45bf412d825a) (w 0xcf41b58a6702ce 0x348a693c8e51a4e 0xdb41814d679aa6 0xf4c0f38d729b17))))) (q (q (q (q (w 0x72c1ec83d51ae7 0x363406683069b1b 0x33b41b6863b11ba 0x362e31d836d1b16) (w 0x15045578c5104bd 0x1f1c4f48d7d11c2 0x22bc4728d6b0c8e 0x16643234aaf910a)) (q (w 0xf4c0678aae98a3 0x18fc0f981ef03d2 0x6dc19e8166955f 0x30526b5cd27060e) (w 0x2f2260ac3d907aa 0x215c41d80f10a1a 0x23546938199036e 0x30544428d6b0c82))) (q (q (w 0x35cc46e83d5019a 0xf540e58aaf11ba 0x584096881b07b2 0x3366c588ed115e) (w 0x168c0fd8b7111c1 0x16c168824b0482 0x1d5c6008429110a 0x191c3e387d113d2)) (q (w 0x23741ea83d70b26 0xba41758168955f 0x334557863f0612 0x3360b0812d1036) (w 0xd145e2863f155d 0xf4c570803302d2 0x206c0b080cd018a 0x6dc1e54033825a)))) (q (q (q (w 0x23642c98d66819b 0x2f7a1a2c3d709aa 0x1ac43cd82f90696 0x2b8632387d30f92) (w 0x335c4f185e517ed 0x161c2ca88e1110a 0x237416d88e515c2 0x19ac5ce4ae18c72)) (q (w 0x1c5c38e87bd1646 0x2b84476836105f2 0xb6c1ec83d51076 0x2374019889b115e) (w 0x2b846af88d495c3 0x1a0a570c3d511ba 0x2e7631b865d06de 0x33c5efc41909a5))) (q (q (w 0x17ac2f2816b1982 0x2fde347868b073e 0x3360b3839f0199 0x334600c34b05f1) (w 0x2fdc32987bd0e2e 0xf644728c5f04b2 0xcc44d88af05b6 0x17645ce40cd82c2)) (q (w 0x2fde2c688e0973b 0x8b444282d11776 0x33b2116c66f05ee 0x23b431b86890696) (w 0xc5c323837d045a 0x1cac358872d0f8e 0x3e43c0877b1252 0x33446c8a851a46))))))))) (q (q (q (q (q (q (q (q (w 0x4b440d83d907ae 0xcc44d88af05b6 0x3594460403395c2 0xcf44ad40cd8066) (w 0x1592116c1671ade 0x8b40af8c7f075a 0x57e31d88e50cba 0x57a116c8b10f01)) (q (w 0x27120afc0cd02c2 0x236428088d509aa 0x276469181750956 0x1c5c38f89290d5e) (w 0x20ec0d3835705f2 0x3140a983d507ae 0x2e022b2c2db019e 0x159444d48b18c72))) (q (q (w 0x22bc096881b02be 0xce06680331182 0x18e41a28cc711b9 0xd040b4412d8a32) (w 0xd04390415f8e42 0x3340b0815e868b 0xf5450d40338066 0x197465640cd87b2)) (q (w 0x271624785368acb 0x2a1617d86b10f45 0x1312570c93d0269 0x2b842624b8187ae) (w 0x32b616d8bf2982b 0x35e2660c72b1285 0x117425b4cc787aa 0x18cc3264ced896a)))) (q (q (q (w 0x23a46afc4e51a4f 0x35be6be88849ad7 0x35ba6b9c5911af9 0xd1c6974d6f8b5a) (w 0x34be2c28648868f 0x59a6bbc8e51aed 0x139c6bb89f7068e 0x362e3aa84289af3)) (q (w 0xcc47481611af1 0x1eac3ab8a5482c3 0x35e616d872c94ab 0x12ca6c6c7570851) (w 0x6340944d8f8a2e 0x63626680c90d1e 0x23646c8c96f1a61 0x187431988d5031a))) (q (q (w 0x22bc1ea86490c32 0xcc47481611036 0x23646c888d4831b 0x36461ea84db09c2) (w 0x2a1606681d31509 0x2a146c9c5ad1109 0x6342c285a711ba 0x22bc44d82db1b22)) (q (w 0xcc47481611036 0x1eac5128d22831b 0x23826c8c3d7150b 0x23646c885a11ade) (w 0x634527858515ba 0xcc47481611036 0x6d429b4033915e 0x1ff454a849510ae))))) (q (q (q (q (w 0x318c3d682b50e56 0x16141eb8d7d040a 0x1684470416191ba 0x136c03985a702c2) (w 0x1a3c1cf816a82c3 0x5ae1a38623093a 0x5ac26681231901 0x4445781611182)) (q (w 0x58626d812f0066 0x63626580570999 0x53a0b0c1611b25 0x134424e804f1ad2) (w 0x137c08b8011031a 0x58601981611036 0x48c6b7c41109a1 0x4428d81650026))) (q (q (w 0x365626d898c9b23 0x19426cbc3590d11 0x136c3244d9989b6 0x5860b08d989b37) (w 0x32c26cec54119ed 0x179451f4d9f8a02 0x1684325861b1b43 0x36962d6864a9b47)) (q (w 0x138469e4da78c6a 0xffa69ec4e71036 0x255a6d4c5cb0ba2 0x215c073888500ee) (w 0x252c5c08d731036 0x1db449489e91a62 0x34f41eb84a51962 0x35a408781949a63)))) (q (q (q (w 0x1bc09c4d698022 0x6640da8d249b57 0x1e043678b171a4b 0x206c07c83d71a46) (w 0x5a405283411ad2 0x235428b801302ca 0x239428084f91a62 0x14ca698cd3d0022)) (q (w 0x348c3c086cf1a4a 0x206a692c3d701f2 0x58a692cd251a92 0x10942974d49868e) (w 0x34946a44dad8eaa 0x238469e80111a62 0xcc0b08da311b2 0x13f40b44161915e))) (q (q (w 0x261c6cf44fd8cc2 0xcf46ab81689a4b 0x18e428c84fd0d0a 0x2372698c0330022) (w 0x121c65c85931992 0x35a26a4c1bd0a6a 0x5a40098341014a 0x215c6a484f90a36)) (q (w 0x1dcc49487551ac6 0xf5447284ab0eda 0x34e440d801109fa 0x355c31b88dc9a93) (w 0x123424880130b26 0x191c42b81b10a6a 0x261c49487c91ac6 0x23046b884ab0eda)))))) (q (q (q (q (q (w 0x235469c881b1a92 0xcc1ea88e51a62 0x34c6457816111d2 0x48c1a080a50329) (w 0x146c0b281690026 0x4427c8d910a52 0x57e008815e814b 0x57e0af84fb0319)) (q (w 0x23546aa8c771135 0xd140b1815f09aa 0x4447284fd014a 0x57e311818c814b) (w 0x23a469880a511b1 0x296457803302c2 0xd060b088e91aca 0x16643238c4d035d))) (q (q (w 0x16c03b8885068b 0x45c5c088d889fb 0x367c6a14b8181ce 0x24a45c0814f09c6) (w 0x191c3e487c7130e 0x2eea626c1bd0b32 0xb4446e88e1073e 0x1f2432385930b1a)) (q (w 0x215c1ea84ab130e 0x12ac3b689291ac6 0x13f4626888507aa 0x138c46a84dd11b2) (w 0x34c616d8d84989b 0x235406e889b1076 0x1dec35889870956 0x53c0a88b810f02)))) (q (q (q (w 0x6f41ea84fd189a 0x2e0628b853289fb 0x14dc2fec5fd0799 0x5a41cf8691067a) (w 0x313600881b713f2 0x1bc09c8dad0d95 0x13e44fc81bf0ffa 0x215c41d81650336)) (q (w 0x44626885701e2 0xd0446084fd1036 0x23a401980a511da 0x191a0b2c8af02c2) (w 0x96462f49f997ee 0x27e25fbc8e502c6 0xe7c34887c70bca 0x135446c8d231252))) (q (q (w 0x14c26949f987ae 0x13a409189c102d6 0x13f45fb881b13f2 0x59400888ed11d2) (w 0x58405283411182 0x4b2019c8af0066 0x29634a88ed0cba 0x191c2808d4f0d01)) (q (w 0x1f2432e823917d2 0x1dcc4c388ed1646 0x29446a84ab0d2a 0x309a052c8af07aa) (w 0x163444288e105a2 0x109432385850b32 0x24a43aa87c70247 0x135446c8d230efa))))) (q (q (q (q (w 0x1f24091412d87ae 0x34fc3b989870eaa 0x29446088af025a 0x1f246928d42814b) (w 0x4b61b6899c8247 0x238416888e519a9 0x16642c688dd110a 0x191c0de85850b26)) (q (w 0x14d2091c4e30246 0x32e442b84870362 0x1f4449487571296 0x23641eb86470f8e) (w 0x48c4608cb309ba 0x58645780a51036 0x59631b85cb1289 0x164c46e8cb31aca))) (q (q (w 0x206c09188c102c2 0xff2052c8af014a 0x172c46b80d901ba 0x7a42ae856108be) (w 0x2302091c1bd0c7e 0x5ae0de81618d2a 0x1ff411cc0710689 0x48e09188850376)) (q (w 0x4d21a0c0730689 0x66407883d514f6 0x6dc0b04345915e 0xd161a2885702c3) (w 0x92c121804d0101 0x1a5446082d1037e 0x23b41a288d5153e 0x22140f4855d0b96)))) (q (q (q (w 0x18fc091881b0682 0xd060098d768247 0x48e05281230a65 0x23541a2c58d1329) (w 0x189c05283d512ba 0x1096091854111c2 0x150447083d50689 0x3c469a43458246)) (q (w 0x58432388570fa6 0x15542c6868111da 0x6641a288d50962 0x2384212881b0a66) (w 0x48c31086270a82 0x48e31f80a5115e 0x206c3fe81bb0a71 0x32e40398071090e))) (q (q (w 0x1eac3ab8161835e 0x16a447088851ae6 0x22bc09185850b36 0x316c6be4123814a) (w 0xd162ca8646835f 0x1724037816b1035 0x1ba43a587b30916 0x109621884330dce)) (q (w 0x14e4212816103b5 0x32e4214826d090e 0x1e6c3ab85510a9a 0x164c32387c90fa2) (w 0x141eb812311ba 0xbcc05283d907aa 0x32c428c8d64800b 0x140432387c9130e))))))) (q (q (q (q (q (q (w 0x48c55788c08247 0x72c476816b1036 0x1e6c65885510a32 0xf5432387c9130e) (w 0x164c2a2850107b2 0x28444c94161800a 0x172c30786050532 0x48c2c2863f11ca)) (q (w 0x14295816111ba 0x1b3c6d541239aca 0x317a136c1990fa6 0x1096472860f0b9e) (w 0xf0c56682e90691 0x239415f83c51656 0x191c2c2863f084a 0x215c3fe80f104da))) (q (q (w 0x6f40db81bf1036 0x58446e81231182 0x1445780330a56 0x5860098d748247) (w 0x16a447081af1109 0xf3a0d7c5850b36 0x299c15d82430536 0x8e444281e9133a)) (q (w 0x239429b84950ffa 0x22bc0d78123014a 0x8e62e58c74835f 0x9b624688e50681) (w 0x9b21a0c5131ac9 0x29429b442588ae 0x23041a084250246 0x14da0d7c005035e)))) (q (q (q (w 0xd061a08431884a 0x1dfc219c927079d 0x10c227ec8e505a2 0x1f244c38cb10a22) (w 0x230427e8885068a 0x48c0d788dd0682 0x160028501014a 0x182a091c8e502c1)) (q (w 0x45c6b74161852e 0xd064f08646835f 0x191c32e85931afd 0xf5425589870f92) (w 0x3504255443191aa 0xd2c295c3d509fb 0x226c45782db0862 0x1ef2218c8d5000a))) (q (q (w 0x12ac295876d0cde 0xf641ea843111da 0x1444d88af05b6 0x198c27f443191aa) (w 0xcc2aac4990a57 0x124429746e98862 0x1ba45d781230e97 0x25fc65646e9814a)) (q (w 0x6dc1be881b10ae 0x17ac29b869102d6 0x48c34a83611182 0x144428b842511da) (w 0xb6c05286e90a32 0x10c4002889b115e 0x11f434840059076 0x20ec1b08cc6814b))))) (q (q (q (q (w 0x140428d88ed02d7 0x12c43118680884b 0x1ba60de85368863 0x226a3fec5ad0ca1) (w 0x109446a483b96f6 0x22bc16d852f0a2e 0x109600288e91076 0x290a0b5c50102d5)) (q (w 0x192431786310bca 0x20ea42bc8e50b42 0x35cc3d3879b145a 0x169c2d688dd110a) (w 0xf5442b88e10ca2 0x1447488af07b2 0x12740c64425884a 0x1432688e89077))) (q (q (w 0x235416d816a90af 0x18d431984ff1136 0x9b442b86190c3a 0x144748033115e) (w 0x144c1364033884a 0x9b432f8cce82d7 0x18bc212864902d6 0x14474803311da)) (q (w 0x2362019c4250922 0xcc45784db1a7a 0x2cf2002c00511d2 0x29e409b40338cba) (w 0x9b62f58a9682d7 0x16ba212c5ef0c0d 0x106426548578452 0x37426c89be910b)))) (q (q (q (w 0x251624e84cc915f 0x91a4aec65d15c9 0xbb458c49bf8436 0xf3c66b8b2b05a2) (w 0x270600288e50732 0x157a4f0c11519c5 0x18dc4c449f98b9e 0x27060de89c09313)) (q (w 0x144c34585eb0245 0x19742e586810a36 0x230434a88ed0c6e 0xa3c2f141239382) (w 0x290e312868e945b 0x23a253dc3ab1306 0x364a091c1231a0e 0x3362c288dd019a))) (q (q (w 0x3343d089d91a6d 0x235431a889b0246 0x139c3288cd10c66 0x146431c84b0819b) (w 0x2b361ea8994955f 0xc9a5f4c519128d 0x19041844bf78436 0xd40a64c4d81ba)) (q (w 0x1a546b54c758056 0xbe24e0c9c11182 0x1dbc5cb4cb185b2 0x197428c86810ba6) (w 0x23b431c800511ca 0x168451748e59382 0xb9c31f83089383 0x32e615a83be9967)))))) (q (q (q (q (q (w 0x18fc0f480d30611 0x164c56688d4998f 0x48c46e80cd11d2 0x173c2ae40cd91ca) (w 0x23961d5832a8247 0x32a2667c1e91965 0x1e22654c439091a 0x23e4009800f002a)) (q (w 0x34c06c878891f3 0x133420a8ca499ab 0xba41824ca589a2 0xae44cd4ce383d2) (w 0x85c15d82489337 0x101c11584289a4b 0x13b421b4d3596e6 0x198450f445188a2))) (q (q (w 0x34e601b81f4943f 0x15a42b6828f0419 0x34fe2a0889c9a7b 0x2f025f8c1b717e1) (w 0x543db4d43836e 0x3526414800f0026 0x27be289849d13dd 0x130a6a7c76f152d)) (q (w 0x97a6aac92901f2 0x1a1434082810672 0x358e0cd81349aaf 0x33123ffc7ff05f1) (w 0xbfc16d82df0042 0x13742684cc585f2 0x167c69f4d658232 0x4145f681dc9a7f)))) (q (q (q (w 0x1c2c38386a50dca 0xc6402284c497db 0x1f4c3e3872b1252 0xbac39d4d69820a) (w 0x1ca451284c29ad7 0x196a6b7c9430206 0x23bc39d4d718e1e 0x4d26b9c07700fa)) (q (w 0x25f42634d75983e 0x1f326bbc40716e6 0xd0c5be4d7d81b2 0x86c12f873b0a86) (w 0xb9c43c81e10432 0x9d41204b7d8c6a 0x1cc1f48a6c9aff 0x16942ce886710ea))) (q (q (w 0x2bcc2b64d918b0a 0x364443b840715e7 0x2b642c2887310e2 0x7240e28a4f1596) (w 0x30226c8c0e70c6a 0x29fe039813b14fe 0x219c3258d938b0a 0x21b441881a71b4e)) (q (w 0x2d8431a887914ce 0x69c4184d9f9b22 0x8ec6c988669b5b 0x2df60f48b7c8477) (w 0xc9c6d6823b0c95 0x18d41738d9f060a 0x66453f423b9b22 0x346452783d10b0a))))) (q (q (q (q (w 0x2df4433823b10da 0x367c2238307060a 0x36444928b61064e 0x8ee31a82e710f2) (w 0x2044223c63519a1 0x101c2b6423b8476 0x30aa53fc1c9038a 0x2b3a5bec1c3038a)) (q (w 0x1542567c64101be 0x7240e18c2b87d2 0x364634a887a9a33 0x364e06980d90e75) (w 0x32610c80c90255 0x153a580c21f1601 0x6ec05c4d9f8b82 0xd042544dad892a))) (q (q (w 0x1a54630887c9b5f 0x8ee11d887b10f2 0x8ee11d8c0310d9 0x264a630c04f09a1) (w 0x330c43d4db18ba2 0x36d62cc88669b67 0x21dc0f485cb19fd 0x18ec2c9858d10ea)) (q (w 0xda45374db78b0a 0x36ee6db8db49b73 0x34846dec37d0e41 0x37064968d509b7f) (w 0x8ec4358dbb1b7e 0x1c9c3d4856a9b77 0x18ec6dd8db29b7f 0x370e31583089b67)))) (q (q (q (w 0x39c08189571099 0x191c694831892af 0x371e0e381c51b8b 0x255c380805b1811) (w 0x219c3238dc70fa6 0x8ec4358db310e6 0x52a6e4c98d10f6 0x213403b81b11b26)) (q (w 0x21ac073810312ae 0x371c43549578476 0x255c4c6887b0476 0x255e6d988731b92) (w 0x255c4c68db710f5 0x263443d89571b6a 0x4c00a873a92af 0x194c5cd4db3801e))) (q (q (w 0x1f24395872d1a42 0x36b25cdc6470fa6 0x51c3f98d93013a 0x2f5c02d80710552) (w 0x213438081b11812 0x191c07381030fa6 0x8ec43585991b8e 0x7240e38b9a813b)) (q (w 0x21ac04e88671b6e 0x21cc273887b0476 0x21ca04ec95709ba 0x34ea4abc31901f2) (w 0x2e6e6dd887b0c76 0x36ec43d863b0c95 0x36d607c83189a77 0x1bdc4968acb12ad)))))))) (q (q (q (q (q (q (q (w 0x71c0e280730466 0x18ec11d886b0386 0x36ec43d809d1022 0x101c54249579736) (w 0x21d443b887316e6 0x219c2d585a51596 0x36ec43d8d3b12ae 0x21ac0e2809d1022)) (q (w 0x371a04ec63b0476 0x784121495781f2 0x2e6e31a8cc2950b 0xff269dc5e10d21) (w 0x6f41e74db788be 0x7240e3872c9b77 0x21c46af88109b93 0x1e6c18c8d1901f2))) (q (q (w 0x29fc3d687a70e56 0x169c43a85a110ee 0x8ec43581c7038a 0x372e56e88730b0a) (w 0x36d60e381c51b69 0x21da6e5cdcb149d 0x37362f085e50ae2 0x17843118c970ae1)) (q (w 0x32f665e8690992f 0x7143488c970d1d 0x372c6c84c978392 0x1fca6e7c09d10fa) (w 0x16c03881470372 0x1c0418c8c0901ce 0x21b40e381c50e56 0x6e611d886b1b9e)))) (q (q (q (w 0x21e464a81bd19dd 0x35ca64acdcf10da 0x338c12f4d739b26 0x85c2e78d9394ce) (w 0x15040f482430aba 0x21d443382d10c7e 0x21e42c285930b32 0x373c4368dcb10f6)) (q (w 0x90c10b8d929ba3 0x21b443c82d10b9e 0x18fc0f4855d1b9e 0x2df4433859f0a82) (w 0x204432387d30e02 0x372c43d8dd1192a 0xc1459c8d6a9b27 0x92c10e821714ce))) (q (q (w 0x373c43688790486 0x373c1e4886c9ad7 0x13c04f80809ba7 0x17a46928581054e) (w 0x79c6e98a67042e 0x190416885a31ad6 0x364c43a8d1910e2 0x34845be837d10ce)) (q (w 0x1cac380879b109a 0x371c3e987c901e2 0x21b443c8dd10c8e 0x21ec64a88111b9e) (w 0xa9e11d886b1b96 0x21aa5bec0e709a5 0x372c43d823b12ae 0x18fc1b28ce292af))))) (q (q (q (q (w 0x35ae0d2813a992b 0x35ce31f80771ae5 0x4ec39d8199031d 0x1cea0c7c05b004e) (w 0x18fc4778b4d168a 0x16a4121824b009a 0x21b443c8c951336 0x63a477c1e91b9e)) (q (w 0x3c43e9884d0d9e 0x8ec4358dc70c8e 0x21ec013873b0186 0xa74477858d1b96) (w 0x35cc11388110536 0x16a41258243009a 0x21e40f48c951336 0x21b46e5887b0476))) (q (q (w 0x63e15388771b9e 0x1b41e381b30fe5 0x1c045eb8c090552 0x191c07887d3109a) (w 0x21ac6e7886d1b8e 0xa9c43b858f0476 0x2d621e3cdcb10f6 0x302403687f30366)) (q (w 0x1f4c533884d0e02 0x191c1e380e701e2 0x373c43688791b8e 0x21dc2c7823b10d6) (w 0x219c6e5887b054e 0x163c0dc43c7831e 0x372c43d82a710ee 0x143420e84ae8373)))) (q (q (q (w 0x6e406e88711062 0x261c4f48c090ada 0x1f4c3e487c70e02 0x21f40e481c50c8e) (w 0x63c433858f013a 0x372c43d82a710ee 0xdf46e08d20813b 0x21ac04e8811078e)) (q (w 0x63c433858f0476 0x372c43d82a710ee 0xdf40738c96813b 0x1cac4f48d210632) (w 0x71c0e287d30f8e 0x21d42c3895710e6 0x372c43d82a710ee 0x191c04e823b10d6))) (q (q (w 0x21dc04e88750b0e 0x2766e5887b054e 0x33bc3bf8ad114cd 0x204443c81bd031f) (w 0x2766e7886d013a 0x27f20dcc9650bc5 0x11fc20b423b8732 0x1dc0a342a78afa)) (q (w 0x19bc17b43c7822a 0x27443481c3038e 0x105a2f1c9c91b92 0x15f4246866f843a) (w 0x179466b860d0af6 0x21d42a0869510da 0x16642c9887710ce 0x161425e88790b1a)))))) (q (q (q (q (q (w 0x1cee2f187c90c8e 0x1e9c53f8adb10ed 0x1cec43d86330bc6 0x285443845e390e2) (w 0x178c2c2873b10f6 0x2dcc4f58d188bc7 0x169c2d0887510ee 0xc8a39dc585038a)) (q (w 0x19b425447f385da 0x1c5c38f87bd13b2 0x7240e385e3151e 0x21d22f1c09d10d2) (w 0x23be329887d1992 0x71c3238a870fa5 0x255e04e88690386 0x12a4280859311dd))) (q (q (w 0x71c3de85e312ae 0x21d2477c87b0392 0x19744abcb3d0b26 0x1f1c17b86470696) (w 0x70c0e388ef0e2e 0x27443485e310fa 0xd2c4ab48ef90f6 0x70c0e382f70c8e)) (q (w 0x1f24329809d10d2 0x1db44c386b10f7a 0x71c43d88ef0eee 0x21ee2f1887d0392) (w 0x21ea477c9d11499 0x21ec317864b0e76 0x21a239dc5e310fa 0x12e243dc09d151e)))) (q (q (q (w 0x272460e49578c46 0x21f427189e692cb 0x213439d88710bc6 0x71c0e283190206) (w 0x27462f68b84909b 0x267a426c84d1021 0x70c42687251392 0x1c82426c09d10d2)) (q (w 0x256c4a382810ede 0x279e28c863910f2 0x1cec43885e310fa 0x21aa426c84d10d6) (w 0x1c5c4968db513ce 0x14644ad834b05ee 0x21c431c81c3038e 0x21a42f1887d0e76))) (q (q (w 0x12a22f1c84d013a 0x16846d0473b939a 0x279e2cb8d18909b 0x3662438cbcf10e1) (w 0x178c43989eb8b5a 0x165c0398a6c94ff 0x137c43a881107d2 0x21cc32586510c62)) (q (w 0x29b653f88670bc6 0x133e30e861f099d 0x279c3d186b110f5 0x219c53685a710ea) (w 0x178c439887114fe 0x21c643c8db290cf 0x39c08c831910d5 0x178c43981c7038a))))) (q (q (q (q (w 0x1a2c4f48dcc90eb 0x21ec26887170802 0x21cc0e481c50cba 0x272443d49e78bc6) (w 0x13744f388750e4a 0xff22f1c5e310e6 0x12443074873806e 0x107c2b548758ba2)) (q (w 0x4ec2f288770ae2 0x21ac572886d034e 0x1a2c1be85e11302 0x27a40e481c50e42) (w 0xbec38f86cd0e2e 0x71c2f188111062 0x19740e1809d10d2 0x15c624a8536883f))) (q (q (w 0x107c43e45e38376 0x107c4338d90883f 0x1a2c2f284189023 0x21aa433cadf1076) (w 0x7141be83991302 0x21ae04e88690386 0x1c5c30789e91309 0x21c417b84910baa)) (q (w 0x17942f5836110ee 0x317c34888310bc2 0x7240e181c7038a 0x2cac331809d10d2) (w 0x107c435868f0cca 0x276408886d10f2 0x1c52066c0cd1035 0xf6438941c387b2)))) (q (q (q (w 0x71e1ec853e838b 0x33520e4c62f1325 0x190445743d981ba 0x14fe2c38b70883f) (w 0x310a389c58716c9 0xb5460547158b0e 0x8e631b82389023 0x114240dc5a31a49)) (q (w 0x18fc67144518b62 0x1f0e28a87c29063 0x238a3edc19d0fb5 0x161c60b48698cba) (w 0x21b63208c7290d7 0x2f42221c4431951 0x18ec63f48718c76 0x21e61758cc690ef))) (q (q (w 0x21b243dc58b17a9 0xea45c4486d8936 0x22be31d8d0290fb 0x238e2c785951215) (w 0x286a4c0c1e11859 0x166467949858a7a 0x282e0398a0a93cf 0x286e3d3861919e9)) (q (w 0x29b630c85f10d15 0x2a1a473c8e70c8d 0x1a841184a7f85b6 0x8142c58c110522) (w 0x272417d46a190f6 0x1be60e982db0df2 0x113c3b386550e5d 0x1e8c2a8854f137a))))))) (q (q (q (q (q (q (w 0x1ebc37c823114fe 0x11d418780050d66 0x1a8429e82050b16 0x21ec2d981d305b6) (w 0x19643974655813a 0x2fec32b872e8cb3 0x99c32a8659089e 0x29fc3d185510a9e)) (q (w 0x8c423a830f000a 0x113e29e82050b16 0xbfa32ac1d905f5 0x14041a584a9139a) (w 0x28ba32cc6810d06 0x150c31646a18b5a 0x1cbe57b8b728df3 0x15423b3cae31031))) (q (q (w 0x27a43aa8b231a6a 0x14f4526876d0ee6 0x2a1e22f8686937b 0x348a547c4870855) (w 0x1cc2038137127a 0x3b42624ad181f2 0x13a42994af7880e 0x24fe49f8134968b)) (q (w 0x2c0a5acc0d90fb1 0x283c2b54b6581f2 0xa261458289141f 0x33b401b855907fd) (w 0x156620385688517 0x3e409b4b718a7a 0x2f464878c4a9713 0x2e5a5eac5130a36)))) (q (q (q (w 0x28242f682811aae 0x31645ea895b0d02 0x178a487c65d121e 0x2e7c4324bd589ba) (w 0x2f5e455882d117e 0x3026008800b01c9 0x1304076840b1419 0x1492506c09d0986)) (q (w 0x1312605c7050f1a 0x322c18c4c17880e 0x37c6504c1d96e6 0x310e24e84d2985b) (w 0x10aa625c503094d 0x31ce20184c108de 0x33a263fc26303bd 0x34c0a54c9781b2))) (q (q (w 0x354c2614ca1821a 0x331e0738d769953 0x335627181bd02a1 0x12e2671c2d10481) (w 0x187c5fb4ce987fe 0x3c00a87be99df 0x2aba403c8070026 0x361c4364cf389aa)) (q (w 0x12c6304cf581ae 0x3cc29084c298c3 0x346616e82f89a07 0x3486249848f001d) (w 0x12e2692c5d90d01 0x4e269ac61b0c4e 0x2b4a6a9c0f30342 0x27440e4ad3813a))))) (q (q (q (q (w 0x81e04e8206903b 0x2234cc09d0d31 0x27434e4009813a 0x1a9e04e86a68d3b) (w 0x1a9234fc09d0d3d 0x27438546a5813a 0x1c3604e870c8e17 0x1aca383c09d0e0d)) (q (w 0x27435e46b3813a 0x95604e82548d7b 0xaaa4d5c09d1355 0x27415b42ab813a) (w 0x30de04e8c36856f 0x342a1c5c09d0715 0x2746624d0b813a 0x1ffe04e87fe998b))) (q (q (w 0x241a04ec09d17d9 0x20825f6c82b09b2 0x135e5f684d709ca 0x139603b82190491) (w 0x24cc03e886f064d 0xc9a4dfc21b137e 0x167c2be4bed9266 0x222a6b9c5410436)) (q (w 0x97a6bbc8ff03a6 0x189433083270426 0x77435286e69b0f 0x364e3188da49b23) (w 0x83638386ef0419 0x1cb425484ef1ae1 0x14f46894d71930e 0x24fe07c893e9b43)))) (q (q (q (w 0x317a6d9c6a7086d 0x15aa414cbf51052 0x1cac4f483190c2a 0x203a5fac7d30f8e) (w 0xe641cf88171286 0x47c2664db586fa 0x11745434dc7893e 0x27464e88a96950f)) (q (w 0xa612480290485 0x16024fdc62513f5 0x2bf42a64dc994c2 0x33c27d816895fb) (w 0x45c6308148819f 0x25de08c897689f7 0x3186652841909a1 0xdca361c69d0d85))) (q (q (w 0x15fa6e5c25704ba 0x28a26e6c21d082a 0x28a619483250426 0xbe222cc46308b1) (w 0x7ec58d4dcf86ae 0xb6c07c83169ba3 0x375635687c89ba7 0x250a6ebc04f082d)) (q (w 0x166c2be4dd99b82 0x37760e982369bb7 0xc726efcdc10629 0x81462a4de18206) (w 0xb6c1028dde98ab 0x30c0a84ddf8b1e 0x14045814de3829e 0x379e1028a189bcb)))))) (q (q (q (q (q (w 0x37a610280f10635 0x4da6f5c19f0271 0x81411a4ded8d9e 0xc8c68283249bdf) (w 0x2dcc4be89229a0b 0x37ce06d8cd49be3 0x37d638f86cd1ac5 0x26aa6fbc0db02a1)) (q (w 0x101c2114df989da 0x37f60df85389bf7 0xb6c11b8a0505ed 0x34e42ad4dff83a6) (w 0x3540a54e018aba 0x2c1e02a8b069c07 0x1f1c702c9291a45 0x33ce24b8cf29c0f))) (q (q (w 0x146431c84971a55 0x27b64f684cc9c13 0x91a705c1110651 0x81a706c07d03ce) (w 0x2612707c2dd05be 0xeac3474e1187d2 0x301660283149c27 0x130270ac72b13d2)) (q (w 0x8da3cfc6470f3e 0x16420c4e1780e6 0x386e2c889bc9c33 0x1bca70ec929182d) (w 0xbfa70fcd3d0d4a 0x29ac2114e218396 0x74c17b4a6b8a9a 0x14e02984189c47)))) (q (q (q (w 0x12aa712c3e91795 0x32ec2a64e2787d2 0xb7417b4cbb8aa2 0x38ae1f48bcc9c53) (w 0x15b23d7c6b30f5d 0x1a941554e2d840e 0x73c15882369c5f 0x1c46388848a9c63)) (q (w 0x38ce38382030d3d 0x38d607680f70d4d 0x1a9a71bc057082d 0xccc0ad4e39808a) (w 0x38ee1cb83ce8667 0x182a71ec61f0649 0x1c42154e3f892a 0x9042d182269c83))) (q (q (w 0xa442b54e438496 0x72c1204291851a 0x16a40fc4e4583f6 0x392614389aa9c8f) (w 0x4da53fc1d314fd 0x35d202fc05f01ee 0x1312725c1a101e6 0x393671a86a7081a)) (q (w 0xfbe1f78c3b094d 0x30ee41b88e5105d 0x16dc12986bf0f79 0x1afe27787bc84a7) (w 0x143a727c1b51ab5 0x143a728c7090f0e 0x130471a8d1f0f16 0xf543e38929098a))))) (q (q (q (q (w 0x261c25484ab089a 0x10d42874e538f92 0x395671587c8886b 0xeac3484e578c8e) (w 0x219472dc5e51cb3 0x16d41294e5d917e 0x20dc5ba883884a7 0x303e60788ac9cbf)) (q (w 0x21c24b4c63b12d2 0xe5c4924e6186da 0x8dc14382109cc7 0x1545994e658466) (w 0x1e0c23987029ccf 0x113468f850f1ca6 0x1f244c384a90956 0x39a62918c0e9ca7))) (q (q (w 0x8ca4b4c52312d1 0x10242624045808a 0x315e1f48c569cd7 0xb92731ce63109d) (w 0x1ef4127c1df049e 0x1bb437384ef1cca 0x71403984031a16 0x3e471a869d0d4a)) (q (w 0x13041eb80f701da 0x15fa685c44d1252 0xfac6854e6d83f6 0x1c041798407119a) (w 0x24a42608ca90fa6 0x261c25484ab0f8e 0x8da737c6470f92 0x740108c13077a)))) (q (q (q (w 0x241298d0a9ce3 0xf5c07b80ed01f2 0x2392685c9290982 0x39c46854e7385ce) (w 0x12a42558e6f080e 0x1f4c38086cf05e6 0x24a426087c9130e 0x39be65486470f8e)) (q (w 0x77c11a824d0421 0x39ba0efce6518fe 0xdb41e842119cae 0x8dc0cc82a9049b) (w 0x39be00e80211826 0x191c3e389291245 0x39c47378d0a9ce3 0x1f4c38086cf05e6))) (q (q (w 0x12a425587c71952 0x39be32387c9130e 0x24a426084071a15 0x397e1d88e5e9a17) (w 0x2e4645f8b9110c9 0x7ec5c88ac31cbd 0x342c00e80210466 0xbcc25484ab1cde)) (q (w 0x1f244c387d30e02 0x32a407980f901ce 0x395c10886470f8e 0x311423784368423) (w 0xf5471a800904a6 0x94e25f80ed01f2 0xef44568e7310a9 0x304c07980f901ce)))))))))) (q (q (q (q (q (w 0x8411b823303f6 0x1134129801d0e02 0x1f4c367805f0952 0x1f443ab82111a3e) (w 0x261c25582f30f8e 0x2e42685c6470f92 0x342c72f8ac3049a 0x8dc0cc81fb0552)) (q (w 0x740108c130466 0x39c07c80f304a6 0x1d5c38087c705e6 0x17c1088d1f0fa2) (w 0x12ac22687d30d9e 0x191c3e489870952 0x94e03981368423 0x191c3e986cf0422))) (q (q (w 0x196e32d87bc8423 0x354a5c8c509086d 0x1b9c0ef4d0b80e6 0x397e34e86a50dda) (w 0x14c2737c96d117d 0xf2a298c4870332 0x31fc11a4e718732 0x107409b4c7f8466)) (q (w 0x2fe444a4e73898a 0x3e444088331586 0x1b3c725884f1ce6 0x12ac3e389290fa6) (w 0x84432387c9130e 0x39ce73984aa9ceb 0x3e40798e631101 0x39d44418e7301ce)))) (q (q (q (w 0x1f244c387d30d9e 0x84432387c71252 0x398e4c188508423 0x2d5233cc67905fd) (w 0x2fe44554e758b96 0xbfa73bc89710a2 0x39ee0e98e7986ae 0x1cce1b182550e65)) (q (w 0x172273ec0150f75 0x2d12137c2ff04de 0x140420e813b0332 0x129432284a90956) (w 0x1f4c367812f097a 0x24a426087c9130e 0x129a73fc6470f8e 0xfac2554e8194b2))) (q (q (w 0x13a4298813a9d07 0x12f425f8073188a 0x24a42528e73025e 0x1f443ab84a90a02) (w 0x1f4c36787c9130e 0x39fc32286470f8e 0x3c0098e7c8a63 0x1bb42b48e649cfb)) (q (w 0xa1c4d586bd08ee 0xbfa35ec233046e 0x239a0ebc35503ae 0x260c44a82d906b2) (w 0x39c07c888117f2 0x220c725884f1ce6 0x1f1c49487d30d9e 0x1f244c3853110fe))))) (q (q (q (w 0x2d12108c2110c8e 0x3cc4278e7f836e 0x12f425282111ce6 0x1f1c49487d30d9e) (w 0x261c29884a90a02 0x191409786470f92 0x205c5fc880e8423 0x3a1e07f80fd1d0b)) (q (w 0x234c456897316dd 0x16ec5b74e898b76 0x1b8c37781de9d17 0x31fa746c7030ebe) (w 0x77a747c7bd0622 0x71c0e286e30dea 0x1ef42778e8c838f 0x71e72f80bf038e))) (q (w 0x71437384ef1d1d 0x3fc35386a5086e 0x100c20e8407038e 0x71e021844d019a) (w 0x397e45581651145 0x1c0465483eb038d 0x1f1c49484c10fa6 0x1c78c8e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,80273342496796),(17,15384890822040441913349),(18,62871669684270893737582734),(20,1044931881915957381),(25,16980418748),(34,89464347894028006462652423),(35,124824173590529663033212935),(41,126457663250575),(47,1261055727171215367),(76,8633945526239661129876),(78,28317776298909169624835092882556359134184931999748),(82,14027448510),(96,1932071729677647891),(100,529893651406141811864989008023),(102,548888),(103,14161494171),(142,9150553421901131186296),(145,9003056068993060544676),(150,1139516820744904864),(172,85837127803408787548921885),(175,138003206561927),(176,1071986467646464175),(178,16980418780),(181,187468410437640),(198,118761685926023),(199,128655813943456),(215,972895730904801415),(220,33551602609416438540681262),(225,222108194734179),(226,224307217989731),(227,1349339381516669596896529062194507989383454744),(228,139104932954300),(235,1387164214929825837),(237,10773132750418941878276),(238,10773348923201055662084),(239,3300910509964962717898521519793856967237222404),(251,73752887527039391577047172),(259,2150190453584585897409895756611588),(262,262460819745340580137078677510),(263,10847144912192706764806),(264,6198651001501764984857),(278,1544768760739938326),(284,139103590383803),(285,106115154387104),(294,1139516820744962208),(295,8194816467083355486296141260275716),(296,1432179870104207390),(297,153934379556886),(298,1806001728584532012),(301,8781695134059420057773),(310,16980238526),(311,110023613337786942260420644),(324,886458763716739078921877053478),(325,604185167070210948325298184340),(328,13208337187768711503919),(329,130870278536229392593764366),(339,70126220951341722831732870),(341,14905446628855839596585),(347,32038895664264827462058000),(356,1053948428160475281),(370,14905230450026009223186),(376,100067639189659),(385,103366241058964),(390,1139516820744831124),(398,257522661221262928768196198422),(409,10404369016175280226331),(411,126035017979635242799349786),(416,22885113960),(418,206716307021865),(419,1532059),(423,85836131535098225793122316),(442,138551351550132),(445,16712007833),(452,106115690315806),(453,32038895686789422668677150),(454,3394583745769601490969),(456,1053948428495978655),(483,6752269527285920596103),(489,80273342496835),(492,815235655193903188),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(503,107606942200102012205047885),(505,11953940565911115702276),(510,116561924366468),(511,125358017388676),(523,117661570228358),(524,126457663250566),(525,126458200121478),(527,990910129817165977),(530,1062977069301235887),(536,76473561164703738397106372),(537,1053948427489345696),(538,12839492372788234780700),(539,15053020595190753755202),(541,112709740839044),(543,113809252466820),(545,138554036224207),(546,120406322233476),(547,16711590041),(551,7261835529744121302002566739337252),(552,15053034108739421585474),(556,130306625085600),(568,13208337187768711651407),(570,13208332683068297371689),(593,981902380739747986),(601,990910679573102740),(605,9335115471769868869780),(615,74055192926565672638808217),(619,977398225181523992),(626,8560113505701406646407),(637,7969961801733610045575),(638,382843355748802610),(661,120960977617050),(664,4464580488033418420249),(671,13208413748962578186278),(673,15436906723),(682,120960977641626),(684,13208364209916567371863),(687,1062977070777794724),(690,16979976351),(696,14496825489),(697,131407277514886),(698,9224421502574499651762),(700,131404995559591),(732,139104127295679),(733,235),(734,73752444949314404689027219),(735,1139539361538760885),(739,1639370194458083372),(740,1639378441399271468),(751,1135037413527748780),(753,14496768145),(763,1139544861848379582),(766,8818485025670910410912),(776,309517654655852345189688967228),(779,235303676428338),(807,136904768684213),(810,1387164214124494853),(812,76473782561670207231139876),(813,124836496402922255510093874),(819,9003029041896664555698),(823,8523359645637123842215),(828,11363757359288130379812),(835,139104060407996),(836,169328817659957),(844,1751936540138848260),(845,1121531005711491109),(846,1769950938648330244),(847,1787965337157812228),(848,16980582569),(849,1860014135639719955),(850,1823994134176776196),(851,1842008532686258180),(852,7748447747163028619411),(853,1878028534149201939),(854,27985150037),(855,3514653),(856,3547445),(857,1751958533056086060),(858,9187541525778134745284),(860,3481873),(861,3547409),(862,147287522707013276751996913413756431298425727676533876182610935814),(863,1860040528415645746),(864,124826092160020613624643610),(865,163424406791147737239764647940),(870,3514649),(871,3547417),(874,3318043),(875,3350811),(876,3416349),(877,309516142871316449359024087069),(878,139104663568468),(879,3547421),(880,3350817),(882,3252517),(884,118761216024729),(885,3186983),(887,3252519),(888,3285287),(890,3350823),(892,9224471041622993944754),(893,3449129),(894,3481897),(895,31435023104310517017395208),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,1783483730447679532),(900,14794766178158820032578),(901,1819512527466643500),(902,1842030525603495980),(903,14942340130748496445506),(904,32039854998555396720312336),(905,13208413752811003355174),(906,13208413748962577801223),(908,2531609),(909,19647332235247981995261984),(912,2072766),(913,16712007909),(917,3547447),(918,229256362475570),(919,1535784104560877606),(921,307041168638452088749129302044),(922,3350845),(923,9150553435095270719608),(924,3350847),(925,20737392725),(931,3547457),(932,3252549),(933,14765719757),(937,3449161),(938,3481929),(939,3514697),(941,1801508028924248122),(942,1837536825943212090),(943,14610298737421724516418),(944,3318109),(945,80273342496875),(946,756685010740740136),(947,1139547607807819800),(949,1026900988382969956),(951,128655679742124),(952,1135012671898640556),(954,4612140928722553610269),(956,3800484190580992409622),(959,106115020202144),(964,954843394345042004),(967,864771401797632064),(968,1134987379439861884),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(973,3416421),(974,3449189),(975,544992735825420358),(978,1616849445528829960),(980,3481959),(983,1643872141999194156),(986,215511728767022),(987,684627416702812184),(989,810728206269186100),(990,227057339220018),(991,657604719426961424),(992,139100369068205),(993,139102919524565),(994,169331434889252),(997,3449209),(998,1031423832416747653),(1002,107605761626497342771732521),(1003,139102718173332),(1004,7084373967159050666048),(1005,26296534901074886576562205),(1006,107598382910851808959569961),(1008,3416445),(1009,126034354072493372836585513),(1012,138542827675701),(1017,104466155495590),(1022,16711876777),(1023,6247244621162532862840330510188548),(1027,981897982155816976),(1032,106115489849489),(1037,127005338443912),(1038,6247244621162532862840330510475270),(1044,1139516820744765464),(1048,1031427681311695017),(1053,120411020517511),(1054,1117012568181407864),(1062,16711999714),(1067,1117020816129425449),(1068,711649014467035166),(1075,1126020317863141582),(1076,138001595670676),(1077,544994935452770340),(1078,1026939476591943827),(1079,9150409303414520447096),(1080,9335079442970970595496),(1081,116561924366501),(1082,139103791849648),(1083,9335178529859219923118),(1084,1031423831812808851),(1085,13208364209366676987945),(1086,127006546518191),(1090,8486475169637500305542),(1091,11437373174605322534943),(1102,8560329705973257527465),(1111,139103925969077),(1112,1139529467276443796),(1121,76473007690317334391980201),(1127,981897982156210240),(1131,9298190443029546213524),(1133,130857454837965),(1135,9335178535360200933549),(1137,1035953266741813289),(1138,824256599485046934),(1139,544992733543440434),(1141,1116972980930379896),(1143,196269604307029),(1148,981901280825409620),(1154,981902380337037398),(1159,139104597344356),(1166,9150454357554480742416),(1169,188023401332823),(1170,104465887043734),(1171,128655814025388),(1172,3383639),(1173,1544791851490902024),(1174,3383607),(1175,18740379517029239962648584),(1176,2287643992258695602198),(1177,1071984270166614182),(1178,1261055728110796825),(1179,1949907),(1180,1053942930065424534),(1181,102265185853589),(1182,2810137),(1183,423386197419884569),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,120411020517526),(1187,139104060408021),(1188,972895731106177177),(1189,1540278906014588959),(1190,119859049816219),(1191,1067452076055625780),(1192,1067469668241670228),(1193,134702322122872),(1194,1134995625105424414),(1195,9261364524271848161428),(1196,13208364209916567396422),(1197,139104597278908),(1198,16980123831),(1199,2810197),(1200,1116981226327506974),(1201,11400380605617169367072),(1202,20737630312),(1203,977373488384475176),(1204,626464157476630468185081511990),(1205,139102986404021),(1206,139102986444981),(1207,23019036740),(1208,139104932921560),(1209,139102986346669),(1210,128658364006559),(1211,972895731307700377),(1212,7969804170244597121076),(1213,16778797215),(1214,2941271),(1215,170978085085234),(1216,9334921796642577686697),(1217,100617260621974),(1218,107598235332395619655786537),(1219,3416405),(1220,1139538264443338948),(1221,7084351412871190749207),(1222,16980582616),(1223,12581242475300793319484),(1224,2793757),(1225,139104597409980),(1226,66527433498692),(1227,9261116804849248575636),(1228,689132662241525788),(1229,1053948428160475305),(1230,106115489931424),(1231,169328482099236),(1232,136905640345652),(1233,9150274193224595308596),(1234,139103590645948),(1235,9297848145814540156980),(1236,139104663273524),(1237,262470492037476332793191841836),(1238,16040542380),(1239,139104663568436),(1240,824256599686299783),(1241,1098995419684708499),(1242,106115624304809),(1243,129757942775983),(1244,1139548159443738805),(1245,106114684543129),(1246,257522661737870855769774653481),(1247,5030626911290534863811967796322424),(1248,16980582631),(1249,1035926876180766772),(1250,118761148645521),(1251,1053947328648847525),(1252,3416373),(1253,139102986543292),(1254,2793781),(1255,382843355279015972),(1256,1139539361538752701),(1257,3837377684775725727780),(1258,855784546259771542),(1259,16778772591),(1260,3514709),(1261,810736453880905780),(1262,954851641956925504),(1263,963858841211682880),(1264,7969817696441138839687),(1265,129757875667113),(1266,139102718173344),(1267,126455112474729),(1268,3383655),(1269,16711868585),(1270,972895729294295190),(1271,139102919516314),(1272,139102718132429),(1273,1139541563179573424),(1274,16980287676),(1275,118761215746201),(1276,1044961020786090148),(1277,139104060407987),(1278,106115624149152),(1279,1139538263033618601),(1280,2007230),(1281,869298093920936096),(1282,2531625),(1283,10957658747848140128288),(1284,2072814),(1285,83572547723273),(1286,465523892308108917260761160676294680166404),(1287,886458763938104537795170590758),(1288,1139539361270243502),(1289,1121496924677243028),(1290,16712007893),(1291,22079512644),(1292,1396149973036736550),(1293,15348794508416570376279),(1294,229254349103172),(1295,9335183033459048562853),(1296,73753108896977124009885844),(1297,9224471039422762541239),(1298,3514711),(1299,2810167),(1300,8633932011042128601238),(1301,9335151503865624019122),(1302,201218077605927),(1303,16980582632),(1304,1026926273861558336),(1305,136904768790744),(1306,9003056068993060806852),(1307,869299193499615293),(1308,1067452079008948356),(1309,130857454665901),(1310,2007278),(1311,1121527164670107874),(1312,136904768676053),(1313,1556659),(1314,16845750444),(1315,3210048751039303434262),(1316,1071984268556165296),(1317,238046415101960),(1318,186923755470933),(1319,16712007861),(1320,106115489980583),(1321,130857723297873),(1322,13245217146973293191193),(1323,9003029041897000100018),(1324,1026919676791791668),(1325,1026920776303419446),(1326,1098981675453816996),(1327,15975348768584749072392),(1328,8634116660276118233255),(1329,12101532525202183102489),(1330,153942432620552),(1331,1053948428361834670),(1332,9335151507164830122148),(1333,32644834507279763107266628),(1334,16443564239),(1335,1139516271324741790),(1336,1098977826827509908),(1337,1481701871268839432),(1338,92368640614409),(1339,9335097462319832473764),(1340,2793753),(1341,12282224790),(1342,2810165),(1343,1950114167680049193),(1344,154487222747158),(1345,391851654179455001),(1346,8560104498502420471974),(1347,139101979844796),(1348,187468880224278),(1349,414377897109954582),(1350,18858344533),(1351,1477295583722520584),(1352,7895855029175781105673),(1353,869299194304913553),(1354,11437274089914821238809),(1355,16980492478),(1356,6715326459403781218327),(1357,154484940881956),(1358,1396146124611698710),(1359,8560320698775009263749),(1360,10920927384338228887560),(1361,10367484533577982648346),(1362,9224471039422963835027),(1363,15973441695),(1364,8523260544995784310824),(1365,116558434312327),(1366,2941225),(1367,1139529467276443844),(1368,113260906021007),(1369,76171329511625752231428244),(1370,9002984003701568995476),(1371,1531360221137403989),(1372,122407650373614628820762655),(1373,130857454641328),(1374,113260906135695),(1375,10920940892388331929625),(1376,8633945525689905315985),(1377,186925366026269),(1378,16712106197),(1379,16712106213),(1380,9335106469516872687776),(1381,16712106199),(1382,66527433498691),(1383,959366238378991749),(1384,463918594066292761),(1385,2150128559605231334346751075393563),(1386,25692182563632427506515976),(1387,72241914774010535626440844),(1388,2040021),(1389,16712106215),(1390,16711868597),(1391,120411020517574),(1392,188568391852054),(1393,16980582553),(1394,16778797239),(1395,423388948346871830),(1396,1950076232515371016),(1397,1053948427959181472),(1398,32644834507279763912695876),(1399,3394583733124747935752),(1400,1531349230517133376),(1401,31435871780660139646042134),(1402,9003038032051945513128),(1403,1540287703248216083),(1404,109413689344135),(1405,614092010897345138692159750264),(1406,32644834507279762436161544),(1407,16711999704),(1408,8781695141208258961583),(1409,463921344993206294),(1410,121508518387858),(1411,972869339471618183),(1412,73752444805181622010978437),(1413,8633945524590527905937),(1414,9261364533069014925476),(1415,3984965149814424248388),(1416,881489779466072385641662685252),(1417,1053948428294553759),(1418,1531349229711826996),(1419,14497210528),(1420,69520245214845787398537369),(1421,1071983720075149383),(1422,2048111),(1423,169880721203268),(1424,100617259638807),(1425,3481957),(1426,972865490711134341),(1427,16711999641),(1428,869299193432563872),(1429,128655813984433),(1430,9002835366219214913669),(1431,1130537659506532500),(1432,1044962122310148135),(1433,106115154460838),(1434,14430150806),(1435,13134969046789176180772),(1436,103366240837765),(1437,105014636109975),(1438,139105000005820),(1439,968361891083763848),(1440,1044962122310688903),(1441,7969952822025031950489),(1442,9150575970139931672728),(1443,124807187701924),(1444,127008962560166),(1445,2048231),(1446,124806717800596),(1447,968391031027835033),(1448,73752924623199418436657316),(1449,1040432131183132807),(1450,9335115476717939490980),(1451,13208364209916567281702),(1452,58035191665068833410031680),(1453,9224227821401236897926),(1454,131403921899695),(1455,139100503294127),(1456,100617462079638),(1457,76473819410093227761827990),(1458,3800443658184346230809),(1459,963870386419851397),(1460,468421095188889608),(1461,9003029036947452944562),(1462,869295345141809302),(1463,1053942930266751126),(1464,13208364209916567396439),(1465,1612345298226176038),(1466,106115154485398),(1467,1139539361270259893),(1468,130857588760753),(1469,16711876789),(1470,118211594469399),(1471,1053948427489345695),(1472,118761551667360),(1473,138004749852849),(1474,1139539361538744494),(1475,138551150149807),(1476,1261055728110739464),(1477,1071984270167023814),(1478,1139539361538695328),(1479,73752444949314401467441285),(1480,1010196854899861889354893475906),(1481,14496825437),(1482,1134993975636664350),(1483,1556652),(1484,1135033556780195901),(1485,136903627546777),(1486,139103590424749),(1487,100617461948569),(1488,128654538801311),(1489,1135032458745126981),(1490,76473745623141672069537960),(1491,11437373174605322436639),(1492,9334876759545986842757),(1493,1026920778719633462),(1494,1026937271394050132),(1495,14765719759),(1496,1026919679208005684),(1497,1135032458745421929),(1498,15237249312708716838931),(1499,1053969318680010888),(1500,3210026235790281318431),(1501,1040457420756091049),(1502,127008761110697),(1503,12953567392),(1504,12953321631),(1505,869295345209041056),(1506,1098981675319574661),(1507,76473192193778621430956192),(1508,3394583752916427022358),(1509,3394583752916427022344),(1510,27985092676),(1511,16711868629),(1512,1026940575633997924),(1513,10921224649951651635236),(1514,14429659281),(1515,9297717489193711812632),(1516,1396149973036482579),(1517,1396149973036507155),(1518,869295345343127702),(1519,8486470663288824971398),(1520,1139544860908814523),(1521,16980123807),(1522,130307430326437),(1523,108202698242201285109932073),(1524,16980476117),(1525,544992731664162824),(1526,8781695141205171814550),(1527,22818824277),(1528,106115489988767),(1529,11437260579116744433689),(1530,113945317250806005604073494),(1531,1040432131183288470),(1532,16980041887),(1533,37480722203628425615786028),(1534,1098981675453816980),(1535,2072807),(1536,169337474687026),(1537,12953510069),(1538,886458763716739087169086742566),(1539,11437229051170506792998),(1540,116560313360519),(1541,32040039506528530462162974),(1542,13208337187768711176199),(1543,1139516263136411678),(1544,13208337187768912715823),(1545,1261030437799796741),(1546,391851652635893782),(1547,188023401275414),(1548,1139516820879220884),(1549,106115490046128),(1550,31133566489222998084861974),(1551,18858582120),(1552,4464580457792821968904),(1553,16980435134),(1554,1396220891536703526),(1555,127558852673712),(1556,13134568226422474448964),(1557,13134550210374361849892),(1558,959376134184804486),(1559,100617462005910),(1560,19932323944),(1561,13134550210374026240036),(1562,104465887043750),(1563,37480722140567033904218156),(1564,990891432146198592),(1565,6567788570245740085276),(1566,1892542),(1567,134702322122836),(1568,7121267469050297368606),(1569,120410953269398),(1570,12101532530699875459097),(1571,9002898420463094104198),(1572,153934379614233),(1573,1531292598890307652),(1574,959366238378950809),(1575,127558852591782),(1576,25233924137),(1577,7932955736241568268447),(1578,36573843430010865532084232),(1579,1603340298196131925),(1580,2072783),(1581,24093073512),(1582,1044962122311065775),(1583,15705055404),(1584,7969961827022176043140),(1585,31133566412661804285370376),(1586,12101532542244747280389),(1587,89464348038150891455676424),(1588,1130537659506532516),(1589,9335183041156771053688),(1590,614066016483056349791312412697),(1591,118209782390943),(1592,73752887684684622807072900),(1593,12619050184275554590728),(1594,972885831676248197),(1595,139103925870751),(1596,1139544861311647922),(1597,16980041909),(1598,7895918079571503816727),(1599,6004316231099598000573751083728900),(1600,65289927304997658451706002),(1601,1477288986652753928),(1602,8634103167071704154309),(1603,1130534363924848806),(1604,130857454854342),(1605,2941239),(1606,11745460383),(1607,2109531549725444853037173026586632),(1608,19647073881740212246355976),(1609,1932061834005889032),(1610,1031430430090764457),(1611,7969808679346279424133),(1612,118211593429015),(1613,959366236432547868),(1614,15385071003414905503812),(1615,106115489857681),(1616,7969961813278951940243),(1617,1396198901773951014),(1618,1040450275608019076),(1619,2941209),(1620,544992735825420310),(1621,16980287693),(1622,11437260579116945760281),(1623,13134644787616005505101),(1624,169336803655733),(1625,1031424932129833108),(1626,130307430326404),(1627,1477290086164463684),(1628,96716463925156081215733777),(1629,7221260807318735326679160785797124),(1630,13208724497886757011494),(1631,131407076188294),(1632,15975272215088604815391),(1633,136905573982361),(1634,6247153013599625744691190539935750),(1635,5571380636553549897766),(1636,139105000005852),(1637,139103590645979),(1638,534854176681308413346717024400),(1639,1031424932129874068),(1640,16712106137),(1641,117661771554950),(1642,959372833770864776),(1643,128658364178609),(1644,12101532542245754421256),(1645,118211594150041),(1646,1044961021591658672),(1647,16711983320),(1648,16711983257),(1649,869287647956467848),(1650,972895731106373785),(1651,139102986404013),(1652,604183656060510382628975837316),(1653,118761685434515),(1654,9002984002601856114836),(1655,1103508914581086358),(1656,1540282755446136863),(1657,139102651064516),(1658,972894629648474259),(1659,127558852821190),(1660,73753035317174659844440212),(1661,959370086871089300),(1662,9003056068993060610221),(1663,9003074085041173471396),(1664,1612380482732597335),(1665,1540281106178498585),(1666,8486358058452854882472),(1667,2040037),(1668,37480722203628425615786021),(1669,10330568530181809758233),(1670,272378244514564324466885181462),(1671,9003002018649834405957),(1672,128655142830252),(1673,468429893161099300),(1674,8117436686677362835496),(1675,227054990180374),(1676,169328817692725),(1677,1035925232349929606),(1678,139104060350652),(1679,186923352809557),(1680,1053962173599064197),(1681,1540278906014588953),(1682,9335178535359664062637),(1683,16711876821),(1684,3088695),(1685,9003002018649834406021),(1686,120960776151193),(1687,136905573990505),(1688,1387177408398270493),(1689,136903963189401),(1690,1022438075987951764),(1691,22817710147),(1692,887308094182588581),(1693,1556591),(1694,7261830578286269596025549368918022),(1695,1040457421293019305),(1696,187470759501874),(1697,1581215),(1698,1556655),(1699,855780147206545558),(1700,981897982155882520),(1701,990909030104211609),(1702,3394583745769534365721),(1703,1139541563313414316),(1704,27649843304),(1705,10330568530181138620424),(1706,1860038328989442073),(1707,76473782561669116780339374),(1708,1031427680908943508),(1709,14765260945),(1710,118211594100886),(1711,16711852185),(1712,1695934),(1713,1261024940040331286),(1714,118210789040281),(1715,4464580488032411901977),(1716,1697904891965882375),(1717,1261023840260202504),(1718,1040455772629680294),(1719,3468379733113528819743),(1720,69288524561552502829622504257097252914),(1721,1071983720276615337),(1722,544992731664162838),(1723,8412679160296561352741),(1724,1878068121399910453),(1725,106114214781081),(1726,1031423832416788613),(1727,6973648475517619568776),(1728,972883632652992660),(1729,120960708771993),(1730,1387177408264028189),(1731,76473819410093227157823638),(1732,120960574824601),(1733,1914087020935282696),(1734,1932101419444764680),(1735,972894631259308180),(1736,247607956756593339174915981316),(1737,16711983273),(1738,16980582615),(1739,1387177409069375541),(1740,16712007895),(1741,136905574121687),(1742,127558852845766),(1743,13135149190774271000612),(1744,468430992874053668),(1745,2040039),(1746,16712106153),(1747,16711590057),(1748,139104127328388),(1749,1261025489527685137),(1750,792717656788680840),(1751,66527433556053),(1752,139104597156028),(1753,262470492037476332790507159556),(1754,93698872323617310477033496),(1755,130306356584580),(1756,9334917296341552373918),(1757,106115624206489),(1758,2072639),(1759,11474370266987869519910),(1760,20871848040),(1761,1098994319703179412),(1762,4464580470438883541014),(1763,118761685704851),(1764,589330189420618157237992784041),(1765,105565801316527),(1766,8560329705974398263431),(1767,1387144422915194909),(1768,1071983720074371111),(1769,11437373172956055117849),(1770,25300795477),(1771,117661570228361),(1772,36573843357957120254713887),(1773,1071983720276967590),(1774,89464348029142593159110664),(1775,4464575970687882534953),(1776,257522661221262928768196198431),(1777,972865490711109768),(1778,995352148336877590),(1779,11437445230550093045801),(1780,93695551328666361425813529),(1781,10330316306611169271816),(1782,238045945315336),(1783,89464348038150891925479432),(1784,463926293265309734),(1785,959372833770766469),(1786,1391629329234075670),(1787,7969952794534355206277),(1788,2150170654704944627616125928456236),(1789,12101532543345400348740),(1790,990910679237533841),(1791,257522055762161382530610438152),(1792,604186074354943536044875022504),(1793,7969952794534355320979),(1794,1860034479557894169),(1795,1697904892972556313),(1796,1139529467410686085),(1797,855784545655709849),(1798,8560104494653659881605),(1799,2150190453584401461496005454520324),(1800,107598235332395620796637225),(1801,16778715295),(1802,1072180899449401205105204060198),(1803,10920940892388331913241),(1804,126457663250599),(1805,31133566511758590756814889),(1806,227056064061462),(1807,487301631484059930168359232224634370834436),(1808,169335864131637),(1809,11363649245956354228265),(1810,3726656680786439381000),(1811,22817841237),(1812,1387141674538803236),(1813,27985223765),(1814,3991977687542609296293890848450006720660520964),(1815,2150098845719447346883892655210500),(1816,89464348029149190027550728),(1817,17613609726801645310645872814238875652),(1818,15089828501747556081668),(1819,117661570228375),(1820,15089756444154457636868),(1821,869295345208918175),(1822,134702926586006),(1823,130857722839185),(1824,12101532530699875459089),(1825,55012618830098828113281158),(1826,792726452276879397),(1827,8596993480850920480900),(1828,2150158270771006118241827769647143),(1829,4464580488032076161049),(1830,1012738319093439244299231444996),(1831,14765252753),(1832,307041169708493860410606764060),(1833,62642384582627016844557253975935754244),(1834,25300869205),(1835,66527433629781),(1836,15973408927),(1837,15503646879),(1838,1135034108012314654),(1839,990890882390327348),(1840,9335079442971306139816),(1841,6752319076777224208414),(1842,6004321182859828938078344638955526),(1843,869295345343062151),(1844,76471642068239398426116150),(1845,188022327001095),(1846,1044962122311188519),(1847,8117436687227991064630),(1848,106115490046112),(1849,103375702624076647056482326),(1850,1139536614571671716),(1851,810716106271916062),(1852,1387144422915080221),(1853,11363649248705133223965),(1854,8634058124478226268212),(1855,74961518347386322477637784),(1856,12544812889799756783668),(1857,22817710085),(1858,1139494272232570904),(1859,9334737096270760042515),(1860,66498004443762913324826678),(1861,100617462055062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756146,get4 s2756146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a361f584031b65 0x261c25481c70955 0x84472b86470f92 0x59434a891e838f) (w 0x261c25485011d1f 0x271a748c6470f92 0x93418283cb0cc2 0x2b0c48f836d1372)) (q (w 0x3a4446681bd108e 0x24343de863f05b2 0x16dc2da8827114e 0x14041088e57038e) (w 0x1f1c3e489870952 0x26aa0e3c5bb0c8e 0x1ef2205c40b0402 0x20a44164e918662))) (q (q (w 0xe641924829902a 0x2d8e2dd8b629d27 0x5a74ac2210afd 0xe5412f4e97822a) (w 0x3a662dd8325071e 0x1ef274dcc2f117d 0x1c1a2dbc5b70b6a 0x6f41264e9d855a)) (q (w 0x7341aa82fe9d3f 0x73413282fe9d43 0x74c13787d49d47 0x16ec5c688b684df) (w 0x10742038e649d4b 0x3aa62ec85629d4f 0x3992755c50506c5 0x8cc383840b0dde)))) (q (q (q (w 0x1bbe0b28a5a8817 0x39d61f18e751085 0x2464756c59b1b39 0x14142818e751226) (w 0x72c0e984071d1a 0x3a9c200844d0a02 0x1c04066869d0dda 0x261c25484ab0fa6)) (q (w 0x24a426080430f92 0x1a7665486470f8e 0x1bb645b8bf910bd 0x4c0544e75934a) (w 0x65424684950922 0x17b40d885bb0a6a 0xeac34786910cc6 0x39d445f882d10ca))) (q (q (w 0xbe40e9834b0cee 0x39c16f80fd05f6 0x1cc47554e758a02 0xa1c1dd86b30816) (w 0x8dc16e86771d46 0x7417d82ff0466 0x1134066869d03a2 0x24a42608e750086)) (q (w 0x261c25484ab0f8e 0x1f4c38086b10f92 0x23321ddcca90c8e 0xb644868e931d1e) (w 0x16c445d85b70faa 0x32a407387c70776 0x14043cd87d30d62 0x191c3e489870952))))) (q (q (q (q (w 0x1e0c20187028777 0x70a34ec44d0a1e 0x1cc620184070e1e 0x113434e86730f7a) (w 0x1cc4387865a9ceb 0xeec0e3465b8806 0x16ec6a743bb8422 0x1dbe2dd876e9a9f)) (q (w 0x3a3e45b8e931191 0x38a2159c2b31d39 0x10bc21a4e2986a6 0x3a340e186be885f) (w 0x12a425581d3089a 0x101c16d85b7133e 0x1f1c3e48987086b 0x191c3e986b10d4a))) (q (q (w 0x13bc198875c8d7f 0x84406686be8663 0x267a35fc10501fe 0x1ac435f8e9383a2) (w 0x217a35fc6470fa6 0x3a762dd890b12ea 0xf42751cbf1101d 0x30e44534ea7837a)) (q (w 0x130435f81c69873 0x191c65487c71252 0x3a4417c41c78776 0x1cc474682df0cb6) (w 0x196e75288c88777 0xb7c35387b304dd 0x16ec219426f87e2 0x74473c850e8867)))) (q (q (q (w 0x10dc38486a70f0e 0x1bb429180fd0202 0x1afe2808165121a 0x14d440584871c81) (w 0x61c65c47319ab6 0x6c45ca87e91016 0x20b439881990376 0x140406684bf0d7e)) (q (w 0xefc16e82aa830f 0xdf41ab8dcf033a 0x1c243c387210a1e 0x59448686ed0e1e) (w 0x10241dd46bf8a02 0x11cc35f891f0777 0x1d1c0668187098a 0x1f1c49487d30d62))) (q (q (w 0x113468f87d10eae 0x1f244c384ab0952 0x59437641878c8e 0xd2c7108b548d7f) (w 0x3a323d9c5cb134a 0x71a5cac3e50812 0x10ba0c3c211030e 0x2fec1ab87b10ec2)) (q (w 0x3a8417f8c330b92 0x74c25487d51a3e 0x1d860d8882e8b93 0x218201fc03f0089) (w 0xf4119404597fe 0x261c3cd85c88f63 0x191c3e986b10f92 0x172610880cd038e)))))) (q (q (q (q (q (w 0xfc26280410f61 0x61e2e48186807f 0x208c32d81bd1191 0xeec39845c98f66) (w 0x247c469882d037a 0x11341f180cd0b92 0x12a42558d1f0a02 0xbec619826e8777)) (q (w 0xfc0e984a90956 0x61c1dd892903a6 0x1f1c38087d10eae 0x1f244c3879b038e) (w 0x33432387d30d62 0x257446441878422 0xbd43de426f916e 0xeee031842a85eb))) (q (q (w 0x17260e6835d05fd 0x114432dc2df0d4d 0x12ac3ea82fb07e2 0x1312228c1d30952) (w 0x11cc3d8c5230d86 0xbec22883f105be 0x11460e980cd0956 0x1e0c26280ff0d31)) (q (w 0x1f56226850f0d3a 0x70a5fdc0ff0181 0x7f43de84770ade 0x2743ad8435086e) (w 0x2fec00486a50d4e 0x1cac3e8835102de 0x1f1c2db8e9313d2 0xb6c17c8d1f1ad2)))) (q (q (q (w 0x261c25484ab089a 0x1ac44cf81cd0f92 0x347c3ea86470fa6 0x1f244c384a90956) (w 0x1f4c3588e931252 0xb6c6b487c70b6e 0x3340c381c70c8e 0x74c4cf40098422)) (q (w 0x1ac40c38009086b 0x10da004c6470fa6 0x1a9c4238e8d0f62 0x14920c3c0cd05be) (w 0x1c14353878d01fa 0x8ac215475b886e 0x1f1c4f481c50ade 0xa4a0e2c7d10eae))) (q (q (w 0x944215822f0456 0x148c0e287390e1a 0x1d6c237847908ee 0x19cc73a87bd098a) (w 0xbec17c81cd06a6 0x1f443ab81870b6e 0x12a428486951586 0x24a44c384ab1a3e)) (q (w 0x1f4c35887c90f8e 0x122a0c3c0cd0c8e 0x7fc2158235055a 0x26ac20480630ed2) (w 0xf421541ff8e0a 0x11cc115c46f098a 0xb7442381ff045f 0x94601f81cd019a))))) (q (q (q (q (w 0xd4c73a822b03fd 0x73412885b705f2 0x1f443ab8187007e 0x347c25485091586) (w 0x1f1c49489870956 0x1f4c38086b10f92 0x1af20c3c0cd0c8e 0xd7c14388470816)) (q (w 0x8cc11b861505ba 0x74400e82fb05fe 0x347c28481870002 0x1c0406684a90956) (w 0x1f1c4f487d30d62 0x191c3e489871586 0x15042f28dda830f 0x71c108818683ff))) (q (q (w 0xfc22841878012 0x71c108818703a6 0x261c3e986b10e02 0x1f1c49487c90f36) (w 0x1a9c0e241878c8e 0x1d6c07f846f08ee 0x19cc73a87bd098a 0x267c68f82f90a12)) (q (w 0x2b0c49484a90956 0x1ac474987c9130e 0x35a43e385b70fa6 0x15ba0e2c64705b6) (w 0x11bc211422b840a 0x3340e2425188e6 0x61c00481c70422 0x1f4c3588187086a)))) (q (q (q (w 0x10740ef40098c8e 0x1a9c05f84c5182e 0x20643ec8326830f 0x39bc44b41c5915a) (w 0xef40e2c1c51666 0x1e1c280850f02e6 0x7ec06682370e12 0xb9419a832f0466)) (q (w 0xc010801d003e 0x1b9c37981870032 0xb64066870f086e 0x1f4c36f87011252) (w 0x12a4255844d1a3e 0xe32387c9130e 0x8400e86f11cc9 0x2fc08386c30d8a))) (q (q (w 0x11dc29184c50ad2 0x1854066800308e6 0x1f4c38089e91252 0x191c3e489870956) (w 0x2fe373824e8007 0x1c3c239846f0775 0x1c000803f017e 0x12ac68f844d0006)) (q (w 0x1c044c387570952 0x191c3e987c90fa2 0x71c1088929019a 0x31ec45d40038012) (w 0x244538007923e 0xfc0018d50807f 0x55407e80c08007 0xaac569834e807f))))))) (q (q (q (q (q (q (w 0x8cc11b82010562 0x8400e801f1cca 0x14940ce803f0d4e 0x10dc72886f30f1a) (w 0x2fe226870f0e0a 0x2fc29186bf17ad 0x287a05fc501019a 0x1a1c3408b551b96)) (q (w 0x16ec451894f0c6e 0x2410880be8183 0x1f4c36f87010fa2 0x347c00187c70b6e) (w 0x261c25484ab038e 0x131205fc6470f92 0x10240318c7f0082 0x4117870f0dce))) (q (q (w 0x225c4ae8898820f 0xb9c4dc88ac830f 0x22fa0c3c625030e 0x7140c388ab05ce) (w 0x8400e823303f6 0x149401f86a70032 0x10dc728878d019a 0x41c05f85010e0a)) (q (w 0x12ac68f84a9089a 0x1f443ab87c9130e 0x1f1c49480030b6e 0x2432387d30e02) (w 0x61e10880cd038e 0x148c73b896917ad 0x113408380bf030e 0x12a42558d1f0a02)))) (q (q (q (w 0x261c49485b70eae 0x1f243e387d10e02 0x84406686470fa6 0xe0018009038e) (w 0x1e4205fc5011cbd 0x2dbc0858187822a 0x18fc17387cd14e2 0x22ac4168913117e)) (q (w 0x316473e41c58b76 0x16ec72f85130a36 0x148c0838db283bf 0x18842ad41078a42) (w 0x13141718e8c845f 0x12a2127c103110e 0x191c3e48987017e 0x41c171803e817f))) (q (q (w 0x7fc48641078eae 0x80c102824f122a 0x1f4c3958ba703f6 0x113468f87c71252) (w 0x1f244c384a90956 0xfac08342038c8e 0x148c1018c391ca2 0x1f1c49487d30e02)) (q (w 0x11342808d1f0fa2 0x1f244c384a90956 0x17cc50441078c8e 0x3a72127ca110407) (w 0x1a1434082811992 0x156a156c63b0cba 0x8ac15642b18b36 0x2432156c47308ee))))) (q (q (q (q (w 0xab61568c0b02ca 0xab2172c0ff17b1 0x232a156c7c713d2 0x18ec4b6895b049e) (w 0xab405f424f8b76 0x12ac22685011a3e 0x191c3e489870952 0x1cc205fc0cd020e)) (q (w 0x1f443ab8c0b08e6 0x20b443281b1123e 0x14042268107017e 0x33425484ab1a3e) (w 0x2fe32387c9130e 0x41e45181ff1149 0x16ec0de80990795 0xe05f8002855b))) (q (q (w 0x2fe10881c70012 0x249a158c5410561 0x16ec12f43358b76 0xd3e2dd839084bf) (w 0x299a1c8c5bb1441 0x16ec56443bb8b76 0x10262dd8b12877b 0x2baa205c5bb12e9)) (q (w 0x16ec4e3441d8b76 0x11462dd8b7e886b 0x2842245c5bb1709 0x16ec5d045258b76) (w 0x1afe2dd8b768d7b 0x24e2361c5bb1581 0x16ec5db46c58b76 0x3e2dd800e8de3)))) (q (q (q (w 0x2c2a379c5bb178d 0x16ec16447098b76 0x4e2dd80128593 0x31da00ac5bb0029) (w 0x16ec5bc470d8b76 0x1cc62dd88768e1f 0x321239cc5bb18bd 0x16ec04c475b8b76)) (q (w 0x1da62dd88ae8133 0x2caa2fbc5bb0bed 0x16ec5d247878b76 0x63e2dd818e8f1b) (w 0x335a2dfc5bb0b7d 0x16ec5c647b18b76 0x211e2dd8d108fab 0x266a43bc5bb1aad))) (q (q (w 0x16ec69048af8b76 0x24e62dd8a28924f 0x29824b4c5bb1b91 0x16ec4e849758b76) (w 0x16ee2dd8d869337 0x71c00486690005 0x1ef24e3c2290a62 0x4243c849d185c2)) (q (w 0xf3c14c83ba9423 0x274214cc1bd055a 0x6dc40742ad8cae 0xa6434849d1837a) (w 0x2c6214cc1bd0132 0x287e57283cf0c4a 0x2b0a510c103182d 0x234c41c83418682)))))) (q (q (q (q (q (w 0x6f40c749c7938e 0x2b0c298880d138e 0x271e32387c9130e 0x20d2514c00f0f75) (w 0x1f244c38ac3138e 0xc11480090c8e 0x8a42988009038e 0x20dc5cf882e8007)) (q (w 0x71e1c0870a8013 0x8a405f86950005 0x1f244c38a4c8007 0xe72b8002817f) (w 0x14c64d583851815 0x1e524d5cb4b1195 0xc1a4e3c00f002a 0x1a3a530c2e70d7e))) (q (q (w 0x299e32e89730ede 0x2b0640a882d102e 0x2b2607389731d15 0x1fe2575c50b1815) (w 0x543c84b0b9ab6 0x2c662f88a089627 0x3c00a80130f2d 0x2dbe1d686bc9657)) (q (w 0x203c5bbc9730e42 0xc108881296f3 0x2dfe1dd83ca8423 0x22ba5c2c2d11c75) (w 0xe7c1e783cb06ca 0x206440789d1171b 0xdac30c8a5c9743 0xb9c4238ae503c2)))) (q (q (q (w 0x15c60df8570974b 0x2ede09789d1031d 0x21425e3c2db1ad1 0x2dc44654bd79af6) (w 0x1a2a5ecc5e10bca 0x97c0f08303132e 0x2f6434883ad074a 0x220c526876d13d2)) (q (w 0xdac19a4bd98006 0x30e61e783d11867 0xb0c1dd83350795 0x6f461ccc390572) (w 0x257e4af8c1698bf 0x7a42d4863f19f1 0x31fe10983ba98ef 0x28a2642c5cf0669))) (q (q (w 0x48a514c0150026 0x89a091c5a903ca 0x92c12189e300ee 0x16a419a81e50b9e) (w 0xe741cc82d11146 0x16a40f289f89973 0xb4465c83ce99af 0x29ea67ccc5f13b6)) (q (w 0x1dbc5cb4d118222 0x26741b388ae9a43 0x16fc4da4d579376 0x543b245bf86da) (w 0x22bc1e74765801e 0x26741b78367066a 0x35a26bdc1bd1ad3 0xe3c4574d8793b6))))) (q (q (q (q (w 0x2f0a6d9c3d10796 0x36cc1b3848b115e 0x37261d68d449787 0x18ec5304ddb8a4a) (w 0x38861748a6e94c3 0xda4292856514dd 0xba44d686929c83 0x62406449ad8c4a)) (q (w 0x97c17683490646 0x303469e40c99272 0xb9471c84c48313 0x10dc1c18103174e) (w 0x16c63943499816 0x4c5894c0d828e 0xd6c4194b13801e 0x2564516853e98e7))) (q (q (w 0x1fbe0d587ee8a7f 0x16a4516c5cb0abd 0x148c29083489a7b 0x399629e85509c73) (w 0x3882588ce411621 0x356418485250aca 0x351a720c1e90c76 0xc4194d47875a)) (q (w 0x20dc691880c9cf3 0x191c3e389291cfb 0x142768c0b08e6 0x39ca748cdaf0a12) (w 0x1f1c36789871252 0x191c749c7d30f92 0x20dc4068e9d8206 0x1bc4054e919d22)))) (q (q (q (w 0x3a46748884a9d4b 0x35d4239819b1815 0x22fc4168d6701f2 0x13b4748850d0a16) (w 0x214a748c0051b5e 0x36bc2808e9116ee 0x1f242268bcc9d57 0x11cc757c6471ca2)) (q (w 0x36bc276880d1ace 0x359c5bc4eb18cd2 0x3ac42858c0b08e6 0x36bc27685011d56) (w 0x22b25bcce91000a 0x3a444b688171c96 0x2652755cdaf0a02 0x13b47574eb1889a))) (q (q (w 0x3abe2918daf0cd2 0x59441183f10955 0x1cac4c389291c72 0x191c3e987c90f8e) (w 0x3abc2858e9d1032 0x3a444b68b791d56 0x2de60028daf0a02 0x20dc2868b77117d)) (q (w 0x3a466d7850110a6 0x36bc2768eb11815 0x30e441c4e9d800a 0x1d863b080031066) (w 0x14d412586030abd 0x1d82755c1e90b52 0x2ddc42747618d2a 0xfac2114eaf912a)))))))) (q (q (q (q (q (q (q (w 0x131408280ff0d32 0x1f1c3e889290eae 0x1d8421787830c8e 0x36bc74e847308de) (w 0x1d867488b79000a 0x36e631d8db912b5 0x3a460de81b110ca 0x33e268acd151105)) (q (w 0x1d54469842307d2 0x25644644cf98efa 0x33e44b6824f1c82 0xc68a877d0f52) (w 0xa6614c88d299f3 0x1a1442a8d470a49 0xa6432e863b12da 0xa6667c84c501ce))) (q (q (w 0x351a67ccc3911a5 0x21543c78525021e 0x197431d896d0d0a 0xa6406980d919f2) (w 0x303214cc0031a2a 0x303623984c501ce 0x1e4403b8eab1745 0x36406980031d5e)) (q (w 0x1d5c60684ab07c6 0x261c3e389290fa2 0x29ba606c6470f92 0x1a141b485251a8e) (w 0x39c606865d0c76 0x191c3e38929098a 0x11dc74882990762 0x142c605847308de)))) (q (q (q (w 0x13b428087610a1a 0xa665bc80051b5e 0x20e23b0c50d1cf1 0x14340de8c0d8d2a) (w 0x33e461c8c0c99f3 0x2de46d7850d0ec2 0x22fc7378db88ec3 0xa640bc8daf0a02)) (q (w 0xfc44464cf98ec2 0x142c71c84ab02ca 0x1cac4c389291066 0x191c3e987c90f8e) (w 0x140400188951a2a 0x36e44694d159b5e 0x12aa71cc1bd1b73 0xb942628e6f972a))) (q (q (w 0x1f1c39589871252 0xe0c32387d30f92 0x13b42808e391d23 0x1408181791b5e) (w 0x3a4461c8db89c73 0x33e40818d151c72 0x2de414c81790ec2 0x36bc2768501000a)) (q (w 0x78416382408533 0x39e45d28c0c8ec3 0x2de66d7850d0532 0x784606cd7f0605) (w 0xc9c191813f0ede 0x1f46064cf985ce 0x4544d84c0d83c2 0xc53388949a2b))))) (q (q (q (q (w 0x36e6533884a9aff 0x21946ba80e71305 0x2e9471cc8d31c96 0x38e2748c2e70332) (w 0x3a4461c88d3034e 0xc3c5608db914ce 0x1a3a560cd7f05ce 0x2f343d34db98642)) (q (w 0x24645d18e3996e6 0x333c67c81fb0436 0x33e6097830f038a 0x36409e89b10f21) (w 0x35fc1738cf901a6 0x14045bc8ac114ce 0x1e4267cc2991b5e 0xc8c085876f181a))) (q (q (w 0x3632606c2e7064e 0x101c0a387ab00b6 0x86c48c8db916e6 0x21a41f48c0d03f6) (w 0x4bc18781c5078e 0x36468a8790878f 0x33e461c83c701a6 0x2de46bf8ac114ce)) (q (w 0x36bc280829905ce 0x1b3c0cc89348533 0x2d1440a86470fa6 0x140432284bd094a) (w 0x22621e3c2991b5e 0x143441a4ac18d2a 0x303614c8daf16f3 0xd2267ccd871131)))) (q (q (q (w 0xd2628584ed1d06 0x9441f183e90181 0xec444d88350692 0x1f244c387d30e56) (w 0x1f1c49487d10eae 0xc43f8cf90c8e 0x36bc2808c0d1156 0x286a060c299078e)) (q (w 0x14f458a8349930e 0x19745a588a51146 0xea443b88ab0c6e 0x3034455865d0d1e) (w 0x140414c80c1112e 0xb1c12f40c19b5e 0xccc5fd42998576 0x12ac010869f05ca))) (q (q (w 0x1f445e382db05f6 0x261c3e986b10e56 0x358a172c6d70f92 0xd346b8433381e6) (w 0x14f434f82df05f2 0xf1e4c384ab07e2 0x302c1f8c44d0955 0xb943c246d789da)) (q (w 0x13b436b842f0f16 0x22b2172c7c9130e 0x2b923c2c8531cfe 0x20e44c1889b8c4a) (w 0x13140738785105e 0x12f425287c71252 0x302c23985010c8a 0x191c6d784ed0a12)))))) (q (q (q (q (q (w 0xd8a3c2cacd0d2a 0x6b416e80b104ca 0xbec17f87350dc2 0x8400f878b0276) (w 0x11bc23c842f003a 0x1aec4c386d70956 0x1f4c3e486cf0d62 0x3046d786471ca6)) (q (w 0x2c6742882c803f 0x1bac359820f0525 0x15a41dc83b306aa 0x11e423b878305ba) (w 0xbec3e282ff08e6 0x4728850f0276 0x394c226801d0042 0x27a469b84ab003e))) (q (q (w 0x1f1c36786b1130e 0x2c432387d30f92 0x36bc27680030f0a 0x3cc74940018182) (w 0x6000880d0c8e 0x2b9400fc1b710a5 0x6b64aa865d181e 0x2fe448c420f968a)) (q (w 0x1a440e085e51172 0x2b41df837d168a 0x9ac3ff808b055e 0x1adc368815d02e6) (w 0x185401085690d3e 0x373c0d38d1905fe 0x3b410783b106ae 0x11cc23b84c501ee)))) (q (q (q (w 0x27a469b84ab1816 0x1ac436f89871252 0x1f4c3e487c70e8e 0x12f425280b10c8e) (w 0x30427685010c8a 0x36bc000850b0a1a 0x20b44ae88188163 0x66c6ba415d902e)) (q (w 0x10344ac417381e6 0x2d2c4118825078e 0x1f1c0b286b113d2 0x178432387d30f92) (w 0x5743af865d1412 0x148c0b980cd105a 0x4286850b0162 0x3046d784ed0a02))) (q (q (w 0x2c60de88388003 0xf8c6908cd71461 0x1d546fd88ca82bb 0x12ac33187731696) (w 0x1244246815d119e 0x20dc4198535090e 0x29120aec0b10006 0xf3c5c382658586)) (q (w 0x9ae1cc8db315ca 0x30417986691072 0x2c400188371066 0x257441c42938002) (w 0xa4e41b82931096 0x196a080c1011cd5 0x40425582f907d6 0xabe0668523086e))))) (q (q (q (q (w 0xd8e0888cb11305 0x210c5b88b4b1089 0x17841d488770c6e 0x212c32e8a090e42) (w 0x1f1c4f488370d2a 0x36bc28082930c8e 0x2ed400c869e8527 0x232c67780e70fb2)) (q (w 0x24a44f4810116e2 0x18dc1378af10eda 0x1d7c2f083a910ee 0x1974734868b0d1e) (w 0x234c0d68883115a 0x33427685010006 0x142c28680c1025e 0x40de8daf0526))) (q (q (w 0xc157884e8203 0x1f4c3588357025e 0x1f1c49487c9130e 0x15a402241ad8c8e) (w 0x2194605847308ee 0xabc0d8812f019a 0x24a44f48dcf0c2a 0x1f243e386b1130e)) (q (w 0x4041ab86470fa6 0x304000812f09da 0x36bc149850b0a1a 0x22045fc884e808b) (w 0x35a445f4101912a 0x2574441426f915a 0x234a1dcc8951102 0x28c44ca426b84d6)))) (q (q (q (w 0xea443b8637078f 0x9ac32e895d0e42 0x140400183b904de 0xa4c28680c105e6) (w 0x6b2022c0451b5e 0xc44a888117f2 0x9ae37788be835b 0x15a40738bf710c1)) (q (w 0x302c2398477098a 0x6b41358363055e 0x27a46e782d90c2a 0x1f1c35889871252) (w 0x265432387d30f92 0x1434285804506ae 0x409780cd0526 0x3046d784ed0a02))) (q (q (w 0xb6c33b82f88003 0x36bc32387d30d62 0x3942022c0c10002 0x114172852307e2) (w 0xc3c0028daf09da 0x432387c9130e 0x151c0ee40458182 0x1a643ae86e30f7a)) (q (w 0x5bc1ae8bfb0d4e 0xbe4255802106a2 0x261c022850d133e 0x1f243e387d10d62) (w 0x2f1c16d80050fa6 0x304000830f0c8e 0x66d784ed0006 0x11631f81e914b9))))))) (q (q (q (q (q (q (w 0x3061d383a104bd 0x20620b7c2a9077d 0x2dd44c541ad9052 0xae416180c884d7) (w 0x32a2064c3990792 0x39c5ba429381f2 0x21fc44088831952 0x298444c42af8006)) (q (w 0x1a2a15cc8d3115a 0x8ec13742e588fe 0xd8e3b7893886a3 0x1a9c2a383310f79) (w 0x12ac17d82f90caa 0x5400980168663 0x465443a1801e 0x39c173826a8773))) (q (q (w 0x7e079801e84d7 0x205c45688971872 0x2dd4135881887e3 0x290c731426b81ce) (w 0x205444c80f30732 0xee407383f104d6 0x9941e443b98422 0x84c61c83bb0192)) (q (w 0x99617383991666 0x1dec4c38ac31019 0x20540d68ba119e2 0x410883b90526) (w 0x22b462f88968773 0x14f41a484a687e3 0x333c5388e8f1462 0x2fdc46589250ede)))) (q (q (q (w 0x1e3a217cb7505ce 0x86421780d301b2 0x2b9c073832716ea 0x10be15783f105ce) (w 0xfc44ed823b1131 0x2d647444477855e 0x317c41c850d0572 0x11dc217850107e2)) (q (w 0x351c5bf42af855e 0x39c081884f073e 0x220c43f8ca9037a 0x2f6446442b98006) (w 0x1f403b878f10f2 0x1af21f8c1b1028e 0x101c465821d0ec2 0x1db403b89290982))) (q (q (w 0x34c06c84a90f1e 0x21540d88d4707e2 0x2b9c0738103176e 0x10be2f98a9687e3) (w 0x28c223bc50d1071 0x14f412744799c82 0x18ec34085c10a9a 0x2322276c5010cba)) (q (w 0x234c23c84ed1c82 0x1dec3cd8c5f08ee 0xaec12044778986 0x14941808479842a) (w 0x234c32e863b0d0a 0x20e43c7850d00ee 0xc3c23b80d301b2 0x41f88c5f0a02))))) (q (q (q (q (w 0x18ec292868488ef 0x143446984ed8cba 0x21540d88d471072 0x317c23b80e70206) (w 0xabc15c83f10a02 0x3a021f8c0010772 0x1dec65c89870a8a 0x2f5c1688cf1079e)) (q (w 0x361c45588350a1a 0xae41f889db1132 0xabe00083b9055e 0xae643280f31059) (w 0x741018a0d1171 0x1a14255813b0a4a 0x18ec2858505034e 0x205c45f865d106e))) (q (q (w 0x130402183d70a02 0x260c4b982b88407 0x24a410182e706c6 0x1f1c07386cf130e) (w 0x191c65487d30f92 0x46d785010d2a 0x39da101c211055e 0x205465480f30d2a)) (q (w 0x80e15780010406 0x205434a870d1059 0xabc6548103101e 0x80e00082030526) (w 0x296a15cc2e71361 0x2e8a1dcc3e318ee 0xee61dc8ccf14c2 0x19742038b4b1171)))) (q (q (q (w 0x2b2465443f1917e 0x11de0018881112a 0x1e420c3c187117d 0x2894260450f8432) (w 0x37c448c46558f56 0x71474d81fb0436 0x2c420e2c12f117e 0x33243bd88b70f36)) (q (w 0x19741dc83f10982 0xec40e2847714c2 0x32a4073850108ee 0x415786951b5e) (w 0x143c74d41c58406 0x1dc23c43b9917e 0x1afc18085250f2a 0x3641dc863b12b6))) (q (q (w 0x32a407381c501a6 0x1a546d7850108ee 0x71600082af0406 0x212c22685051d19) (w 0xee609780cd0956 0x33243868e2710bd 0x13041dc85010cba 0x3fc08289871252)) (q (w 0x32a43e487c70206 0x80c34a81c50c8e 0x7166d78001055e 0x2dca1dcc5051cdd) (w 0x7ec45289c30caa 0x397c4fd89e3064e 0x225c1b185d3058e 0x39c455800310fe)))))) (q (q (q (q (q (w 0x36bc28081c51952 0xabe00082af0d2a 0x24a426083b91069 0x191c3e487c7130e) (w 0x71465482af01fe 0x80c09780cd1b5e 0x151c73a41c58002 0x130433985030f7a)) (q (w 0xbe456184a90956 0x151c3de4203933e 0xabe47382fb0ce6 0x3cc0738c411315) (w 0x239c1578e7487e3 0xfc441b42af87ae 0x140c40682af05b2 0x1f1c3e986b11586))) (q (q (w 0x1f244c384ab0952 0x7140008ca90c8e 0x2034079820e855f 0x7c137420f897a) (w 0xee200fc817115a 0xf5e25483d701da 0x19746b4836f0191 0xd8c1eb8819105a)) (q (w 0x83c07384bd003e 0x261c2548501055e 0x191425286470f92 0x1e7c10880011952) (w 0xee4254401f8002 0x261c49484c1101a 0x32a43e487c701fe 0xc3c1498647000a)))) (q (q (q (w 0x7e000801f041f 0x2032149c76f0e41 0x34dc4168e870772 0x1f1c49484c10d2a) (w 0x261c25480011952 0xabe00f86470f92 0x130469b83b9106d 0x261c25487c71252)) (q (w 0x32a407686470f92 0x2e8c69f891881db 0x12ac200840707af 0x218469f86ec88ef) (w 0x11dc5fc840707d2 0x130434a84010422 0x261c25587c71252 0x32a407986470f92))) (q (q (w 0x400f82af01da 0x57200fc001041e 0x39c57385010476 0xc41b88330162) (w 0xe6416183ce81db 0x3b41b1883902bb 0xc05888371066 0x2c600f80010682)) (q (w 0x1ac44c389290405 0x191c3e987c90f8e 0x71400080b105b6 0x2c600f812f019a) (w 0x220444a81bd0fa9 0x176404b40ed9106 0x7ac34080390bae 0x12ac1f18af10c6e))))) (q (q (q (q (w 0x2b9c3bd8501130e 0x4fc3ec813d0986 0x19740dd81bd01ce 0x140431b8d248073) (w 0x233a04bc4a915e2 0x144c28d82038be2 0xca431488770b06 0x232c5548bf719de)) (q (w 0x24a42608401080e 0x95c107c0970eda 0x234c32e803906c6 0xc07681bd115a) (w 0x197404b82928073 0x1dec4c3835111a6 0xc076826f0986 0x234c32e820e812f))) (q (q (w 0x39c1b1825702ba 0x3b401c826f012e 0xcc46c840398006 0x12a4255802104d2) (w 0x1ac44c3899f05f2 0x1f4c3e487c701fe 0xb6c3238bc71952 0x400180b10072)) (q (w 0x7c09780cd038a 0x179416386068073 0xb7c5ca40978b46 0x1d92058cdcf0a0a) (w 0xee473c40ed8026 0x334001810101fa 0x261c2548695025e 0x1f1c49484c10f92)))) (q (q (q (w 0xe40008ca90c8e 0x4c4e3415d803e 0x8461eb88be841f 0x3314376834b1349) (w 0x242a137c501019a 0x2d7c5fb88770c6e 0xb6441b865d064a 0x3f435281c30f7a)) (q (w 0x3944277821104de 0x101c20183e907d6 0x1004073812f019a 0x12a422685010086) (w 0x3340ae80b10956 0x1a543e986b1025e 0x32a43e389290982 0x12ac254801f0002))) (q (q (w 0xe432387c9130e 0xd546c840b1838a 0xbe419880fd8042 0x2c416d80ff133e) (w 0x10c34a84a90956 0x1ac44c389290982 0x32a43e987c90f8e 0x4bc06680390c8e)) (q (w 0x400181c5003e 0x7e1c7825e8003 0x2fdc31485a31139 0x36cc5b6848a8073) (w 0x2c61738bf68087 0x18ec1b68b2f1371 0x149406089d482bb 0xe5400f41c386e2))))))))) (q (q (q (q (q (q (q (q (w 0x9047238248803f 0x8460608e0a838b 0x9be10e859f048d 0x1e6c4c3853d07dd) (w 0xb0e2468534855f 0xcc6203892b0981 0x16a42e58637045d 0x25545c2422f9992)) (q (w 0x9a40ee434190ca 0x86c2b58914872b 0xee62da85b303f6 0x2e944668695000d) (w 0x229c00188911176 0x3e46ba40078002 0x30e40cc81bd104e 0xc4488695119a))) (q (q (w 0x1e0038001114e 0x2d2c4f485591229 0x16cc32383d78f8e 0x1c48f865d0b6a) (w 0x39c47240078002 0x191c2db87c687df 0x19741eb444d85b6 0x16cc34a8647123e)) (q (w 0xee21ebc0010b6a 0x22ec4668b3318b6 0x23345728625089a 0x22ec001889107ae) (w 0x60008007089a 0x2b0c2868361131d 0x4440d8814a8007 0x48408d88ea800f)))) (q (q (q (w 0x305c4be8b728773 0x1694153857e87af 0x11363a88428854f 0x1dba23bc3a910ed) (w 0x11e6191824104ea 0x3a2a1a4c3491499 0x368c45244ef90de 0x7840f384ee8a1f)) (q (w 0x21bc4d888ea8ad7 0x2e322cfc0d901a6 0x375c12445b592c2 0x11fc12f82c70b6f) (w 0x1694499889d0546 0xc9c17686290652 0x228c3978b148cab 0x167e173859e8cb7))) (q (q (w 0x29da35dc5a50c95 0x17a42be46d183ca 0x1b860b584aa8daf 0x1bae24784931079) (w 0x12ac376ca791269 0x1cbe51d8a448ddf 0x1cd60d38a891585 0x1bb656181a70dd9)) (q (w 0xf5a3aec8491056 0x206c48b87791c8a 0x334c30643d78576 0x1de448b85e912d2) (w 0x34c18481cb047e 0x1f403b88eb05d6 0x14941b482bb07ae 0x17bc3054761897a))))) (q (q (q (q (w 0x1d96292867f0576 0x20ac42481a71515 0x1e0e4af8a4c8ef3 0x39ca3c2c04d11d5) (w 0x261c366878b944a 0x245a3cfc7250e52 0x24a413784c5080e 0x2adc475876d00ee)) (q (w 0x19a40f488d701b2 0x16a42ae426f90f2 0x29dc12f47bd8b96 0xa542928831168e) (w 0xc0a3e2c2470496 0x139c3fe47d99bb6 0x1f403b87909037 0xdb43ec8a6e914f))) (q (q (w 0x1f123ecc30306d2 0x178452947c583d2 0x24e62038b710846 0x1bba4afcded0f01) (w 0xd46db4969834e 0xf4201ac5610aba 0x25f60db845104f2 0x9cc153800b03f1)) (q (w 0x270c4958c1683f3 0x7e4124492b914a 0x1fda0fcc61b048e 0xa8c43b498f892a) (w 0x271e3908a091363 0x7224eacc8d0d79 0x143442449fb8ba6 0x24842cf8a60941b)))) (q (q (q (w 0xd22521c001141a 0x2ef448b83498a7a 0x333c5a683091222 0xb9c000859f0ad6) (w 0x445e882b1486 0x4506456b9b4e 0x3cc4c188628b3f 0x2c0c48b4a0d81ce)) (q (w 0x2bbc02d86f11487 0x23445068849034e 0x4bc25e859f04ca 0x1b1a132c2e70002) (w 0x4cc48b859f9c3a 0x904121805b0b46 0x245c29d86d694a7 0xf5c6d089d3047e))) (q (q (w 0x72c0f4891107d2 0x149414c821314a6 0x2d8a11fc00106d2 0x2f1434280e30186) (w 0x218a1ebc2e717fa 0x8fc07380f30386 0x21240d383d70002 0x254c09784a512e6)) (q (w 0xf5a0e1c0011242 0x234211fc36d1302 0x4bc252823f0386 0x70e000892112a6) (w 0x1a0c591853d1b3d 0x2c45b18773122e 0x78407180c30952 0x29745e289110396)))))) (q (q (q (q (q (w 0xb9c252804517fa 0x2c424687648163 0x1404289851b107a 0x9944a989210386) (w 0x369c0978001117a 0x70e4f489588163 0x3272058c0b10ad5 0x14f41a48a1b0cea)) (q (w 0x19bc2be423f87d2 0x17942d18a6d0af6 0x425e823f122e 0x2d2c48b42658c36) (w 0x18fc13289108693 0xc445b942658002 0x276433589e90c2e 0x29343c18aed0eda))) (q (q (w 0xfa429e88490a1a 0x16a42d18911122e 0x2bb2188c0b10002 0xfa429e89390b82) (w 0x1dcc3aa876d13d2 0x21a45a543d7949a 0x313c2438cb68ad7 0x23ac2e0821d0c0a)) (q (w 0x15ac06c80d30c22 0x1d541eb89170bca 0x14341ad8a4d0ee6 0x448883e91092) (w 0xa64125421d8762 0x218c03b868f074a 0x40c06c862107c2 0x21e413788d7006a)))) (q (q (q (w 0x1294188821d03d2 0x2c413286690762 0x4058875d0002 0x23442da8862843b) (w 0x9be037880884cb 0x66c5778c39037e 0x143462f882b01f2 0x87446882651092)) (q (w 0x1d8210ec0010162 0x1dc1f0426586e2 0x16a43e287bd00fa 0xd22188c1e910f2) (w 0x9944b585010f06 0x99632e83111222 0x994081870d10c5 0x996000892112a6))) (q (q (w 0x41f489691091 0x188428d8cc88ad7 0x34f43de802b07fa 0x24440f485a90f8a) (w 0x1294132882b0ad6 0x996000892112a6 0x23422b5cb6718e9 0x87449082650b7e)) (q (w 0x1d72058c0010162 0x2d1c01a421d8002 0x369c05842659ab2 0x16d66c9890a8163) (w 0x368c6d2823f1149 0x44548d931146 0x1fda11fc0b11156 0x1a84454461780de))))) (q (q (q (q (w 0x25d436b466b8002 0x1884330866f84be 0x2c4335823e8ebb 0x144c28d8a288163) (w 0x19ae4b78c16847f 0x72c6d0476187d2 0x2dcc02d81fb048e 0x2f343a887a70852)) (q (w 0x23aa3b2c3e9080e 0xb1c17784e50052 0x86c088821117ee 0x11fc14c85b68423) (w 0x2fdc01c82ed1266 0x43c50840398436 0x16de10d865489cb 0x12ac4e982f50ed9))) (q (q (w 0x19560ce86da85eb 0x24a436689d91ce5 0xa9a3e2c7170e3e 0x2dcc48b42a78436) (w 0xf724b4c1fb0436 0x27346e7496b95f2 0x260614a822692df 0x35ba508c1fb0631)) (q (w 0xf8c5e64a538706 0x29de3958dd294c3 0x12aa519c5ab1465 0xa341c545478a8e) (w 0x171a544cdd30632 0x29144eb45c78f5e 0x84c19082c70ade 0x7ac123824b03f6)))) (q (q (q (w 0x1ea43b089110b52 0x245c2038c170efa 0x1f407380010de2 0x4415800110de) (w 0x245c32a88488f5f 0x25a232ac0010de2 0x1e9600083e90f4a 0x335c307849107f9)) (q (w 0x101c3d289110b9e 0x2fdc1938917047a 0x1f403b88eb05de 0x1294163865500b6) (w 0x4688886306c6 0x446889210162 0x8f6000882b0f5e 0x195616d896f1585))) (q (q (w 0x21223d2c48d1079 0x234411e88bd0caa 0x8f600080b11242 0x21221d3c3a70655) (w 0x189450647358e6a 0x3cc43183ab0d1e 0x4bc10e88bd0e6a 0x234411e89210002)) (q (w 0x25c521421d8002 0x212414081030a1a 0x8ec19a8863117a 0x6f41e883cf1376) (w 0x248416880011056 0x245a11ec21d0002 0x1a4428085e516ca 0x38ec1cf88bd168a))))))) (q (q (q (q (q (q (w 0x4bc25e84a5036e 0x66c498473585a2 0x8ec424837d117a 0x1ebe07982d1079e) (w 0x2024286806f15dd 0x1ebc0cc81bf1092 0x439a886301e6 0x1ebe1a586888e6b)) (q (w 0x449087350161 0x330210ec23d043a 0x2b9c545877702fe 0x280211ec0f30952) (w 0x367239acda50756 0x1954406496f8802 0x206c0588735102e 0x87440d8819043a))) (q (q (w 0x22e404b840a93af 0x185458785c11272 0x38ac27e87510f4e 0x22e2500c8b714b6) (w 0x25be60b84c512de 0x12a40d585011615 0x1dec3678987026a 0x1562506c96f0f02)) (q (w 0x17845e6853b0f4e 0x181c1f1855d1172 0x335c0f285cf012e 0x39c6a386bd058e) (w 0x28043188a01141a 0x1a2204bc7350b5a 0x25c500c0f90f8a 0x2c41ac80b1043a)))) (q (q (q (w 0xd7c3cf8a88812f 0x22b416d80f91402 0x5e439a89d7012e 0x209204bc21d0162) (w 0x18c46d188230eca 0x87440d85ad1b4a 0x275e0d081348ecb 0x38ac3b086c910c2)) (q (w 0x6845708c16941b 0x16d6506885f0b6a 0x283671587a716e5 0x217c4308a4383f6) (w 0x16d407380f3064e 0x23243b088ca8b6b 0x368c2da898b1513 0x8746d2861f0c62))) (q (q (w 0x296a4c5c765012e 0x1b1c5e6892912de 0x3cc0d081350d92 0xd644b7ca0110a6) (w 0x232c29d884c9553 0x2324518876105ea 0x1a41f5833085eb 0x1b8c55c88cb03ba)) (q (w 0x7ec359870b03fe 0x267c6e98319070e 0xbd42a287c50f3e 0x28041a9835f0ce6) (w 0x142407c82db0452 0x22b442a80b1047a 0x1d944c580051552 0x8742d680b1012e))))) (q (q (q (q (w 0x1bc5258776812f 0x280441b87f91586 0x3e454542f586b2 0xbd441c88ad0a1a) (w 0xbd60cc8735036a 0x187c3188da30b69 0xd644b7821d1b4a 0xcc610e85ad0162)) (q (w 0x36943188da31511 0xbd4198885501e6 0x87405880970eca 0x24e42e08b0e812f) (w 0x140435642f58a7a 0x374c6ad87250663 0x16d60d583b31016 0xe041f284031bf1))) (q (q (w 0x1bbc541893f1516 0xd541a685b51262 0xd3607c88ed1402 0x212c36489c91b9d) (w 0x3e41a68199026a 0x20b439a88bf05b6 0x18c45d1434d9036 0xb6c44343819b4a)) (q (w 0x261c1c084aa87cb 0x3cc0d081350d92 0x234c416834d10ca 0x874058881b012e) (w 0xd362d28650812f 0xe064a58a27110d 0x86c1538b4103f1 0x7e62d286bb0c36)))) (q (q (q (w 0x24a418c8b311a45 0x7e66c981f88807 0x1bbc3bb83b314ed 0xece1f48a010956) (w 0x16d60d083831261 0x183a339c3a30869 0x206c41246ef8b9e 0x14342d683d68e6b)) (q (w 0x368c39a43d7901a 0x53c02d8b688e6b 0x20323e2c4e7037a 0x1f141eb49398a1a) (w 0x1d84073840707d2 0xf5e10e80970e6a 0x39b239acda31171 0x1aec20083190c36))) (q (q (w 0x211473e82db01f2 0x1ddc395812f106e 0x2b9235dc76d1252 0x252e6d287c58c32) (w 0x1cd434483610d75 0x12ac3bb86b11296 0x16b417a85ad07d2 0x1dcc3aa876d13d2)) (q (w 0xe2a17ac3e90956 0xc64146817f06be 0x374c49a86890986 0x1b3c39582db01f2) (w 0x1db449487770d62 0x87417a809682ff 0x192a17ac0b107ae 0x6641e843d78f8a)))))) (q (q (q (q (q (w 0x305c44d83f08d77 0x24a445b81f91216 0x210c561876d02fe 0x364c1d882f3097a) (w 0xbd410e80970162 0xb6c27e417f8eca 0x2e8c4ce83510696 0xbd61d88d93037a)) (q (w 0x24641a080f3182d 0x7e61d884bd03f2 0xc6414682690715 0x374c344899f1ac6) (w 0x7e445f82db01f2 0x1cac36786b11252 0x212c25587770eda 0x20b41d882f31746))) (q (q (w 0x87404b8d9305ea 0x245a04bc0b102fe 0x28405c417f8422 0xbec1aa81dc8173) (w 0x1a7426241dd85f2 0x28946e784ab0952 0x1c9439489c9130e 0x130a0fcc2db062e)) (q (w 0x3f417d4211845a 0x1f437840fd85f2 0x245c2d1803910de 0x12ac3b68929182e) (w 0xbf210ec4bd07d2 0x20aa116c9d30c2a 0xc5a10ec001043a 0x12ac3bb872b1b7a)))) (q (q (q (w 0x13f217ac2db07d2 0x146c41e434187d2 0xd5c1a043518a26 0xbd445e43419092) (w 0x404b80b1043a 0xbd66bd88d0843b 0x8b625589cd0459 0x21221aac4870845)) (q (w 0xd021f8c4fd06ae 0x291a1a0c8bd05b6 0x20f2105c20b081a 0x1a76289851b18b2) (w 0xca4193861f10ee 0x12ac3b689e912d2 0xd8c12b865d07d2 0x404b821d01ce))) (q (q (w 0xd0600080b10682 0x10c43181031179 0xd0446881bd1aae 0x20ac04b821d01ce) (w 0xdfc0e340438002 0x17cc1d68a96838f 0x176423c8992843b 0x1c843b7831f0642)) (q (w 0x22f4437807d03d6 0x11cc575431f8c6e 0x27642628d1f0952 0x373c38b871f1252) (w 0x23a40bc83419092 0x7e22f9c31f05b6 0x218a0fcc5210706 0x19a418f81f90be6))))) (q (q (q (q (w 0x8ba18fc91111d2 0x17c448b45f38a02 0x144c28d8b03107a 0x1c8412b88770a02) (w 0x18dc32e83631412 0x10c4888001117a 0xd02378c0970002 0xc7c37882db03f2)) (q (w 0x20ac47486690162 0xc7e00080970086 0xb0c664849118d5 0x30424181948683) (w 0x172c24689ff0c0a 0x12a2060c83d0b52 0x60c28081751322 0x218c43b8357033a))) (q (q (w 0x344439082571092 0x22f4073865d06c6 0x1bc600089110c6e 0x1c7c4ec85f30951) (w 0xfac35286e703ba 0x41407f83f107c6 0x8a418f86f105b6 0x244441588e90162)) (q (w 0x77600080970086 0x18dc66486210f79 0x21bc0f58ae70a02 0xc7e000882b117a) (w 0x1764340850115cd 0x18dc18f865d06c6 0x245a18fc001117a 0x24a450485f11246)))) (q (q (q (w 0x146c254883d0eda 0x176434085010a26 0xc7c073865d06c6 0xc7e0008637117a) (w 0x1e043588dcf1091 0xa621f8c2db0986 0xd04664860f0cc2 0x373a1a0c5a90b96)) (q (w 0x17ce28088490e76 0x40c43181b10682 0x77418f82db07e2 0x10c488882b0162) (w 0x25c17a8001012e 0x264a021c0011056 0x2fe404b41dd8bb2 0xc7e71586c885eb))) (q (q (w 0xbd443180f31ac6 0xfc602180011092 0x22f2378c6d704bd 0x22f21f8c00107e2) (w 0x1a3a17ac00105ea 0x256c6e5873590ee 0x1de4280865d0ecb 0xbcc17a886301e6)) (q (w 0x2c402183b1025e 0x41f889110c6e 0x1c6449a42f5812e 0x212416d81a71b9e) (w 0x10c00082f507e3 0x257404b42f58162 0x1de600082f511a2 0x2d121aec35d0d11)))))))) (q (q (q (q (q (q (w 0x6dc09784bd094a 0x24d61be8a368f8b 0x20246e98689059e 0x1ddc0d2872b0d62) (w 0x140454584a91092 0xb3e07c81b70f8a 0xe1c4e4835d0e15 0x24c43648ab9070a)) (q (w 0x21240cd8d630a16 0x23a41678863047a 0x9a4399423d81f2 0xa340b8832d04d3) (w 0x1ac418c8689133e 0x2b9c10887810e56 0x3e411e893f0986 0x19a43bc88bd05b6))) (q (q (w 0x23440588043012e 0x322021c00105ea 0x14da064cbc30cba 0x14043d9417189ce) (w 0xb3e07989d68423 0x25e04b86a10085 0x1eba1aec5e11411 0x14043c086850d62)) (q (w 0xff21c3cae70986 0x27a4227450b8016 0x82e082820a8e67 0x1de60e983e9139d) (w 0x18bc5718adb1049 0x1f163108b3c8f67 0x22da49fc1d31b41 0x242a4a5c8b90b3a)))) (q (q (q (w 0x1cca4b4c5a10b4e 0x153c3d187990e02 0x1cce16d853d03a6 0x1c824b7cb9d0669) (w 0x26465ce898b866a 0x204c3d9893f1046 0x17ec38747b38d42 0x140447787dc927f)) (q (w 0xfa44c9895b0b82 0xfa40e9822c91df 0x1d9c57187b2845b 0x1bcc29488708ecf) (w 0x1f041a747b386da 0x6b2126c24d0796 0x6b63b3866915c6 0xc9a3b3c34f0799))) (q (q (w 0x18544e947c18186 0x1e7c6e947798ef2 0xfa43bc479f81f2 0x257c60b477983a6) (w 0x274e28980ec92bf 0x3e4039816b1629 0x19320b5c545112e 0x18bc2a2816b0f66)) (q (w 0xc8c5288d0482d7 0x20762e4881c93af 0x1e7a4ffc3990bed 0x28960d6879f9b7a) (w 0x289e4ae8779116d 0x214c03980f312bd 0x252e4bd895d1296 0x289c2a2865d0c96))))) (q (q (q (q (w 0x28960d6862f144a 0x1da4187816b1145 0x28940d686a11a0e 0x27fc3d9889682d7) (w 0x252a3b4c62f0c9a 0x192c3b485450cba 0x6b4350862f02d6 0xb645af416b944a)) (q (w 0x122c34482f91102 0x12a4280895b0696 0x1b244c389c90c5e 0x3cc419819b026a) (w 0x1da632e897b109e 0x193429483bd0f65 0x5ac3b4887f12da 0x5ae0d686a10c5e))) (q (q (w 0x12a43bb86cf04a5 0x28244d88501077b 0x6b4441862f0e42 0x1da60b5865d0d42) (w 0x1da407c80f3181d 0x1af20b5c16b035a 0x1c841d6852503ba 0x7762c28a2e835b)) (q (w 0x1524255416b82d6 0x1dec3588987133e 0x152607c84c30f02 0x213a3b4c719026d) (w 0xdbc543494b836e 0x157401b8d3907fa 0x18dc2e5859b0ab6 0x1de445440378a82)))) (q (q (q (w 0x20ac2a281bd0de6 0x5ac00080431126 0x26464c889109363 0x26c60b580011362) (w 0x179461185b90c0d 0x28962c289ff8f62 0x289e0b589171362 0x7cc517ca8707f9)) (q (w 0x29de2f086069497 0x26c42c289ff1049 0x2aa62f4848a9513 0x922534c63714d1) (w 0x1e1c4db4ab9915e 0x172c59e83670916 0x238e32e858511c6 0x28944718d7b111d))) (q (q (w 0x238e51389b11512 0x26c6451859510fd 0x15742ad836d1495 0x18dc2a085cb006e) (w 0xde2c289e7111a 0x172c0f58a2f0ab5 0x26de31b85410f7a 0x42c289ff1229)) (q (w 0x238e471816b1236 0x1c9c37e87a9089d 0x286a513c2db03a6 0x14f470888ef0f36) (w 0x25bc48848ef8b22 0x23be0de88ef0796 0x6f4477899d1125 0x23be0b5882b11c6)))))) (q (q (q (q (w 0xfa443885011379 0x21c62c882290a8a 0x21c44cec0331221 0x1624188891090e3) (w 0x22a443888930162 0x20ac47188ef135e 0x281417c487182d6 0x81416d8071046a)) (q (w 0xf3c45e82a9123a 0x8b4488896f0faa 0x8b645481bd0b22 0xf3c48882a313e5) (w 0x10c45785850b12 0x122c0de822d1126 0x21c41a5836706da 0x5ac415891b11c6))) (q (q (w 0x8b42c68000845b 0xe5c431422d91c6 0xdbc19a842e90e3 0x74c488442f8916) (w 0x23be31b891091c7 0x8f407c83870a92 0xf3211ec91b0086 0xe5434443878332)) (q (w 0x15263718395933e 0x1de248ec71905fd 0x2aa430347798b2e 0x253c16889af936e) (w 0x16143348bb1114a 0x22e42e589ae929f 0x1b824d7c2d1116e 0x1b8607c807307d2)))) (q (q (q (w 0x99211cc2390f0d 0x1de44c8426583d2 0x8f445e49b79152 0x3241cc899a847b) (w 0x22a44db8893047a 0x8f632e812f097a 0x2bea4c8c6e11321 0x18ec60c8b751556)) (q (w 0x16fc44949b786da 0x8f44db88bd1322 0x8b4097816b094a 0x16343cf894e847b) (w 0x42c98599006e 0x1e7e11684a5047a 0x1e7c2c280c9135d 0x1634116812f097a))) (q (w 0x42cc8593006e 0x26ba064c4a5047a 0x3241a58a0112ba 0x16342c2822d129e) (w 0x42cc8593006e 0xdc2df84a5047a 0x8f400085990b26 0x37894a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,4612235516961259692061),(2,1491011),(3,972878135497531540),(4,815235648817709084),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496796),(15,106115691372716),(17,15384890822040441913349),(18,62871669684270893737582734),(20,1044931881915957381),(25,16980418748),(26,73753035317191154599231637),(27,1139516814435983424),(28,8560329699375181013142),(31,15827698255900247826451),(33,9150346227178059522133),(34,1031427681043259561),(35,124824173590529663033212935),(41,126457663250575),(47,1261055727171215367),(75,761166618121920597),(76,869299743590973588),(78,28317776298909169624835092882556359134184931999748),(82,14027448510),(88,761165517469425716),(92,62871780364728738858016904),(95,207264720584789),(96,344406966037070660172325143496968916615288),(102,548888),(103,14161494171),(118,981897982156013608),(126,51177306249535301369560533716351205382),(128,756672910743371806),(131,810739199237718068),(142,9150553421901131186296),(145,1099004218327802025),(150,1139516820744904864),(172,85837127803408787548921885),(174,1139531664957284500),(175,138003206561927),(176,1071986467646464175),(178,16980418780),(181,1139547600761561152),(183,11806713380046446755872),(184,136903157612697),(185,4464580488029794443289),(191,614088383935355791578263126118),(195,76167972019532010070442038),(196,7261830578286269596025549368918039),(198,118761685926023),(199,12953493664),(214,1139544861512736927),(215,972895730904801415),(220,33551602609416438540681262),(225,15237506058024618074182),(226,54408155911284314405404804),(227,14905446628856175190060),(228,139104932954300),(235,1387164214929825837),(237,10773132750418941878276),(238,16980582505),(239,1139509670093553716),(251,73752887527039391577047172),(252,168797668190773967619003056965342596423702),(255,15504023718),(257,8818584118607547465792),(259,2150190453584585897409895756611588),(261,463918594066366471),(262,262460819745340580137078677510),(263,981897982156128310),(264,11364333886018044010549),(270,139103724495007),(277,108202919607636518030991401),(279,1139536614571671721),(284,1139536612759666865),(285,106115154387104),(287,1139532215585505332),(294,9334921799391356649631),(295,1139531664151330880),(296,1477237858758156356),(297,153934379556886),(298,1806001728584532012),(301,8781695134059420057773),(303,12483674284),(306,73753035317183456407363753),(308,307041168638452088749129244700),(309,6752323566078972657687),(310,16980238526),(311,1116971880478351369),(324,886458763716739078921877053478),(325,604185167070210948325298184340),(328,13208337187768711503919),(329,16980041900),(332,12483698857),(339,75264155684703895750516870),(341,14905446628855839596585),(342,1860055372157902903),(343,15385052988466640101453),(344,1099008066954502340),(345,14610298719827592028177),(347,32038895664264827462058000),(348,824258248953741447),(353,14765645984),(356,106115355779217),(359,1261055728781877273),(370,16778911943),(376,100067639189659),(378,74959636293042663605313601),(385,103366241058964),(390,1139516820744831124),(392,9335151505512340988057),(398,257522661221262928768196198422),(399,18858418261),(408,27986206805),(409,1261055726500159513),(410,12953575596),(411,126035017979635242799349786),(416,76473708707131127527374968),(418,206716307021865),(419,1532059),(420,137455597453414),(422,136904701575337),(423,106115691282591),(424,1139547059999326328),(426,1477295583722520644),(430,2072687),(433,100616858050710),(442,138551351550132),(445,16712007833),(448,3210048756537197215775),(451,869299194305052705),(452,106115690315806),(453,32038895686789422668677150),(454,3394583745769601490969),(456,9002835366218543841428),(458,93098061459255695694430212),(464,119860593524764),(467,6752310067929776644246),(473,30528587061579918269128729),(476,9150409306713055330424),(477,106115557138606),(478,414377897713934358),(483,8412580055267444170816),(489,80273342496835),(491,136904768495799),(492,815235655193903188),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(498,11437373174605322559519),(503,824256599485046807),(504,74957828426533604524728345),(505,11953940565911115702276),(510,116561924366468),(511,125358017388676),(513,68627683403847415989309820247128350742),(516,106115489857695),(517,15503556767),(523,117661570228358),(524,126457663250566),(525,126458200121478),(526,106115154485408),(527,990910129817165977),(530,1062977069301235887),(535,139103724642493),(536,76473561164703738397106372),(537,106114684649632),(538,105015844151461),(539,15053020595190753755202),(541,112709740839044),(543,113809252466820),(545,138554036224207),(546,120406322233476),(547,16711590041),(550,1873554624288948232),(551,7261835529744121302002566739337252),(552,106114684649631),(556,130306625085600),(568,13208337187768711651407),(570,13208332683068297371689),(571,9335178535359059845303),(572,57128497286855859746668680),(581,139101174472878),(593,981902380739747986),(601,990910679573102740),(605,9335115471769868869780),(615,74055192926565672638808217),(619,977398225181523992),(626,9297875169613139968124),(630,139102986346670),(631,74960153139684087350460536),(637,7969961801733610045575),(638,382843355748802610),(645,116561924366471),(647,136901278089268),(658,139100905971886),(661,120960977617050),(664,17614197995915266153719024705901805612),(671,906280312082334367367880622150),(673,15436906723),(675,1531279405287645221),(676,117277168147358637894205444),(682,120960977641626),(684,13208364209916567371863),(687,1062977070777794724),(690,16979976351),(693,65289890352962715876794501),(696,14497095825),(697,131407277514886),(698,9224421502574499651762),(700,131404995559591),(719,154488296628246),(730,2398324456700885803030),(731,9187518997881305768086),(732,139104127295679),(733,9335183005420361162902),(734,73752444949314404689027219),(739,32947139744644019507281964),(740,1387137825308483613),(751,1135037413527748780),(753,14496768145),(761,74961554817466277344747570),(763,139104597057726),(766,8818485025670910410912),(776,309517654655852345189688967228),(779,810727101253754889),(807,136904768684213),(810,4612068860133533720605),(812,76473782561670207231139876),(813,68915413009818994476482598),(819,9003029041896664555698),(821,463918596079779862),(823,8560329705972452130985),(825,105015642824869),(828,11363757359288130379812),(835,139104060407996),(836,169328817659957),(844,1751936540138848260),(845,1121531005711491109),(846,139104865722488),(847,1787965337157812228),(848,16980582569),(849,1860014135639719955),(850,1823994134176776196),(851,1842008532686258180),(852,7748447747163028619411),(853,1878028534149201939),(854,27985150037),(855,3514653),(856,3547445),(857,1751958533056086060),(858,9187541525778134745284),(860,3481873),(861,106115489988641),(862,11678351519),(863,139100905988277),(864,124826092160020613624643610),(865,869299193835159697),(866,100617260728470),(870,3514649),(871,3547417),(872,9335097462319832473769),(874,3318043),(875,1044962122311000230),(876,3416349),(877,309516142871316449359024087069),(878,139104663568468),(879,3547421),(880,3726634162789846163481),(882,3252517),(884,118761216024729),(885,1117012568382251128),(886,37782141979267693317169177),(887,1044961021591421101),(888,8560329705972452130982),(889,9335079428127093751968),(890,3350823),(892,9224471041622993944754),(893,3449129),(894,3481897),(895,31435023104310517017395208),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,1783483730447679532),(900,869298094457749649),(901,1819512527466643500),(902,16980025503),(903,15973490865),(904,32039854998555396720312336),(905,13208413752811003355174),(906,13208413748962577801223),(908,2531609),(909,19647332235247981995261984),(912,2072766),(913,16712007909),(917,3547447),(918,229256362475570),(919,1130534363924660398),(920,1139548157161939118),(921,32644834516288609951588393),(922,1139548161054572718),(923,9150553435095270719608),(924,1581228),(925,20737392725),(931,3547457),(932,3252549),(933,14765719757),(937,3449161),(938,3481929),(939,3514697),(941,1026940575633998021),(942,9335183032362355490985),(943,14610298737421724516418),(944,463926292795531286),(945,80273342496875),(946,9335178535359059853492),(947,7121289985950399856799),(948,169876224393224),(949,1026900988382969956),(951,12819292332),(952,1135012671898640556),(954,4612140928722553610269),(956,55531041890345),(959,106115020202144),(961,3800484193329906098198),(962,9150337241971252297848),(963,12953534641),(964,954843394345042004),(965,129669839200694831606341654),(966,9335174022960856342696),(967,864771401797632064),(968,1134987379439861884),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(973,3416421),(974,3449189),(978,1117012568382734456),(980,3481959),(983,169337474703413),(984,15503728817),(985,9335079441322038698152),(986,215511728767022),(987,684627416702812184),(989,810728206269186100),(990,9335151505515360886948),(991,657604719426961424),(992,824256599484965011),(993,139102919524565),(994,139103590703292),(997,3449209),(998,1031423832416747653),(1002,139101174423712),(1003,139102718173332),(1004,1139510773430911124),(1005,26296534901074886576562205),(1006,107598382910851808959569961),(1008,3416445),(1009,126034354072493372836585513),(1012,138542827675701),(1015,648554082684076057),(1017,104466155495590),(1022,16711876777),(1023,6247244621162532862840330510188548),(1027,981897982155816976),(1032,106115489849489),(1037,16711491737),(1038,6247244621162532862840330309050374),(1044,869278299288141848),(1048,1031427681311695017),(1053,120411020517511),(1054,1117012568181407864),(1059,12282380460),(1062,16711999714),(1067,1117020816129425449),(1068,711649014467035166),(1075,1126020317863141582),(1076,138001595670676),(1077,544994935452770340),(1078,1026939476591943827),(1079,9150409303414520447096),(1080,9150454360303662465054),(1081,116561924366501),(1082,139103791849648),(1083,9335178535359059845294),(1084,1031423831812808851),(1085,13208364209366676987945),(1086,127006546518191),(1090,8486475169637500305542),(1091,11437373174605322534943),(1101,12953510067),(1102,8560329705973257527465),(1107,9297920205609078169724),(1111,106115355779241),(1112,1139529467276443796),(1121,76473007690317334391980201),(1127,981897982156210240),(1131,9298190443029546213524),(1133,130857454837965),(1135,9335178535360200933549),(1137,9150611947249232846885),(1138,824256599485046934),(1139,544992733543440434),(1141,1116972980930379896),(1143,1139547061609234532),(1148,981901280825409620),(1154,981902380337037398),(1159,139104597344356),(1166,154485410668580),(1169,188023401332823),(1170,104465887043734),(1171,119860794368133),(1172,3383639),(1173,569506823570472202652512075784),(1174,3383607),(1175,18740379517029239962648584),(1176,2287643992258695602198),(1177,1071984270166614182),(1178,869291495843684413),(1179,1949907),(1180,684615869078872088),(1181,102265185853589),(1182,2810137),(1183,15637946545),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,120411020517526),(1187,139104060408021),(1188,972895731106177177),(1189,869287097864093726),(1190,119859049816219),(1192,1067469668241670228),(1193,134702322122872),(1194,1134995625105424414),(1195,9261364524271848161428),(1196,13208364209916567396422),(1197,139104597278908),(1198,16980123831),(1199,463918592052871176),(1200,1116981226327506974),(1201,11400380605617169367072),(1202,20737630312),(1203,977373488384475176),(1204,136904834859108),(1205,896316943107244164),(1206,139102986444981),(1207,139103590424767),(1208,139104932921560),(1209,139102986346669),(1210,1040433780048076967),(1211,972895731307700377),(1212,7969804170244597121076),(1213,16778797215),(1214,106114684592287),(1215,170978085085234),(1216,1035927981732978822),(1217,100617260621974),(1218,107598235332395619655786537),(1219,3416405),(1220,1139538264443338948),(1221,16980123820),(1222,16980582616),(1223,114911045124112),(1225,139104597409980),(1226,66527433498692),(1227,9261116804849248575636),(1228,689132662241525788),(1229,139101174481085),(1230,1139547057784029284),(1231,169328482099236),(1232,136905640345652),(1233,9150274193224595308596),(1234,139103590645948),(1235,9297848145814540156980),(1236,139104663273524),(1237,137451839209536),(1238,104465752809644),(1240,8412526037911579992116),(1241,1098995419684708499),(1242,106115624304809),(1244,1139548159443738805),(1245,106114684543129),(1247,5030626911290534863811967796322424),(1248,16980582631),(1249,1035926876180766772),(1250,118761148645521),(1251,139105000128732),(1252,3416373),(1253,139102986543292),(1254,2793781),(1255,382843355279015972),(1256,106113676853272),(1257,9335047910078071242792),(1258,1409183),(1259,69520355926840925008314536),(1260,3514709),(1261,810736453880905780),(1262,954851641956925504),(1263,963858841211682880),(1264,7969817696441138839687),(1265,129757875667113),(1266,139102718173344),(1267,126455112474729),(1268,3383655),(1269,16711868585),(1270,972895729294295190),(1271,139102919516314),(1272,139102718132429),(1274,16980287676),(1275,118761215746201),(1276,1044961020786090148),(1277,139104932561069),(1278,106115624149152),(1279,139103792062657),(1281,869298093920936096),(1282,2531625),(1283,10957658747848140128288),(1284,2072814),(1285,83572547723273),(1286,463926292795531302),(1287,886458763938104537795170590758),(1288,1396207697397170198),(1289,1121496924677243028),(1290,16712007893),(1291,22079512644),(1292,1396149973036736550),(1294,229254349103172),(1295,69520355926838175222464665),(1296,1540287703248461855),(1297,9224471039422762541239),(1298,139103724642409),(1299,11474338740137988890665),(1300,981897982156111924),(1301,9335151503865624019122),(1302,1139538264443093156),(1304,1026926273861558336),(1305,136904567357609),(1306,9003056068993060806852),(1307,869299193499615293),(1308,1067452079008948356),(1309,130857454665901),(1310,2007278),(1311,1121527164670107874),(1312,136904768676053),(1313,752157769398411349),(1314,16845750444),(1315,3210048751039303434262),(1316,1071984268556165296),(1318,186923755470933),(1319,16712007861),(1320,106115489980583),(1321,3468379734762796261407),(1322,13245217146973293191193),(1323,9003029041897000100018),(1324,1026919676791791668),(1325,1026920776303419446),(1326,1098981675453816996),(1327,15975348768584749072392),(1328,27986010197),(1329,12101532525202183102489),(1330,153942432620552),(1331,139102986363061),(1332,1139538264443338916),(1333,32644834507279763107266628),(1334,16443564239),(1335,1139516271324741790),(1336,1098977826827509908),(1337,1481701871268839432),(1338,92368640614409),(1339,129757942775919),(1340,2793753),(1341,12282224790),(1342,2810165),(1343,1950114167680049193),(1344,154487222747158),(1345,391851654179455001),(1346,8560104498502420471974),(1347,139101979844796),(1349,414377897109954582),(1350,18858344533),(1351,1477295583722520584),(1352,7895855029175781105673),(1353,869299194304913553),(1354,11437274089914821238809),(1355,16980492478),(1356,6715326459403781218327),(1357,154484940881956),(1358,1396146124611698710),(1359,8560320698775009263749),(1360,10920927384338228887560),(1361,10367484533577982648346),(1362,9224471039422963835027),(1363,15973441695),(1364,1139542112867983549),(1365,116558434312327),(1366,2941225),(1367,1139529467276443844),(1368,113260906021007),(1369,76171329511625752231428244),(1370,9002984003701568995476),(1371,1531360221137403989),(1372,8560158547195238596744),(1373,130857454641328),(1374,113260906135695),(1375,10920940892388331929625),(1376,864790092891234356),(1377,186925366026269),(1378,16712106197),(1379,16712106213),(1381,16712106199),(1383,959366238378991749),(1384,463918594066292761),(1385,2150128559605231334346751075393563),(1386,25692182563632427506515976),(1387,72241914774010535626440844),(1388,2040021),(1389,16712106215),(1390,16711868597),(1391,120411020517574),(1393,16980582553),(1394,16778797239),(1396,1950076232515371016),(1399,3394583733124747935752),(1400,1531349230517133376),(1401,31435871780660139646042134),(1402,9003038032051945513128),(1403,1540287703248216083),(1405,614092010897345138692159750264),(1406,32644834507279762436161544),(1407,16711999704),(1408,8781695141208258961583),(1409,463921344993206294),(1410,121508518387858),(1411,972869339471618183),(1412,73752444805181622010978437),(1414,9261364533069014925476),(1417,1135026966690889852),(1418,1531349229711826996),(1419,14497210528),(1420,16980435151),(1421,1071983720075149383),(1422,2048111),(1423,169880721203268),(1424,100617259638807),(1425,3481957),(1426,972865490711134341),(1427,16711999641),(1428,869299193432563872),(1429,1035947774888738918),(1430,9002835366219214913669),(1433,106115154460838),(1434,14430150806),(1435,13134969046789176180772),(1436,103366240837765),(1437,105014636109975),(1438,139105000005820),(1439,968361891083763848),(1441,7969952822025031950489),(1444,127008962560166),(1445,2048231),(1446,124806717800596),(1447,968391031027835033),(1448,73752924623199418436657316),(1449,1040432131183132807),(1450,9335115476717939490980),(1451,13208364209916567281702),(1453,9224227821401236897926),(1454,131403921899695),(1455,139100503294127),(1456,100617462079638),(1457,9335183005420965167254),(1458,3800443658184346230809),(1459,963870386419851397),(1460,468421095188889608),(1461,9003029036947452944562),(1463,12819202207),(1464,13208364209916567396439),(1465,1612345298226176038),(1466,106115154485398),(1467,139102986346655),(1468,810716658645246004),(1469,16711876789),(1470,118211594469399),(1472,118761551667360),(1473,138004749852849),(1475,138551150149807),(1476,1261055728110739464),(1477,1071984270167023814),(1479,73752444949314401467441285),(1480,1010196854899861889354893475906),(1481,14496825437),(1483,1556652),(1484,1135033556780195901),(1485,136903627546777),(1487,100617461948569),(1489,1135032458745126981),(1491,11437373174605322436639),(1492,9334876759545986842757),(1493,1026920778719633462),(1494,1026937271394050132),(1495,14765719759),(1496,1026919679208005684),(1497,1135032458745421929),(1500,3210026235790281318431),(1501,1040457420756091049),(1503,12953567392),(1504,12953321631),(1506,1098981675319574661),(1508,3394583752916427022358),(1509,3394583752916427022344),(1510,27985092676),(1511,16711868629),(1512,1026940575633997924),(1513,10921224649951651635236),(1514,14429659281),(1517,1396149973036507155),(1518,869295345343127702),(1519,8486470663288824971398),(1520,1139544860908814523),(1521,16980123807),(1522,130307430326437),(1523,108202698242201285109932073),(1524,16980476117),(1525,544992731664162824),(1526,8781695141205171814550),(1527,22818824277),(1528,106115489988767),(1529,11437260579116744433689),(1530,113945317250806005604073494),(1532,16980041887),(1534,1098981675453816980),(1535,2072807),(1536,169337474687026),(1537,12953510069),(1538,886458763716739087169086742566),(1539,11437229051170506792998),(1540,116560313360519),(1544,13208337187768912715823),(1545,1261030437799796741),(1546,391851652635893782),(1547,188023401275414),(1549,106115490046128),(1550,31133566489222998084861974),(1551,18858582120),(1552,4464580457792821968904),(1553,16980435134),(1554,1396220891536703526),(1555,127558852673712),(1556,13134568226422474448964),(1557,13134550210374361849892),(1558,959376134184804486),(1559,100617462005910),(1560,19932323944),(1561,106115691421877),(1562,104465887043750),(1563,37480722140567033904218156),(1564,106115020169376),(1565,6567788570245740085276),(1566,1892542),(1567,134702322122836),(1569,120410953269398),(1570,12101532530699875459097),(1571,9002898420463094104198),(1572,153934379614233),(1573,1531292598890307652),(1574,959366238378950809),(1575,127558852591782),(1576,25233924137),(1577,7932955736241568268447),(1578,36573843430010865532084232),(1579,1603340298196131925),(1580,2072783),(1582,1044962122311065775),(1584,7969961827022176043140),(1585,31133566412661804285370376),(1586,12101532542244747280389),(1587,89464348038150891455676424),(1588,1130537659506532516),(1590,614066016483056349791312412697),(1591,118209782390943),(1592,73752887684684622807072900),(1593,756673461237555240),(1596,1139544861311647922),(1597,16980041909),(1598,7895918079571503816727),(1599,7121294493398921978023),(1600,65289927304997658451706002),(1601,1477288986652753928),(1602,130307497402559),(1603,1130534363924848806),(1604,130857454854342),(1605,2941239),(1607,2109531549725444853037173026586632),(1608,19647073881740212246355976),(1609,1932061834005889032),(1610,1031430430090764457),(1611,7969808679346279424133),(1612,118211593429015),(1613,959366236432547868),(1615,106115489857681),(1616,7969961813278951940243),(1617,1396198901773951014),(1618,1040450275608019076),(1619,2941209),(1621,16980287693),(1622,11437260579116945760281),(1623,13134644787616005505101),(1625,1031424932129833108),(1626,130307430326404),(1629,7221260807318735326679160785797124),(1630,13208724497886757011494),(1631,131407076188294),(1633,136905573982361),(1635,5571380636553549897766),(1636,139105000005852),(1637,139103590645979),(1638,534854176681308413346717024400),(1640,16712106137),(1642,959372833770864776),(1643,125907236135081),(1644,12101532542245754421256),(1645,118211594150041),(1646,1044961021591658672),(1647,16711983320),(1648,16711983257),(1649,869287647956467848),(1650,972895731106373785),(1651,139102986404013),(1652,604183656060510382628975837316),(1653,118761685434515),(1654,9002984002601856114836),(1657,139102651064516),(1658,972894629648474259),(1659,127558852821190),(1661,959370086871089300),(1662,9003056068993060610221),(1663,9003074085041173471396),(1664,1612380482732597335),(1665,1540281106178498585),(1666,8486358058452854882472),(1667,2040037),(1668,37480722203628425615786021),(1669,10330568530181809758233),(1670,272378244514564324466885181462),(1671,9003002018649834405957),(1672,12282224793),(1673,468429893161099300),(1675,227054990180374),(1677,1035925232349929606),(1678,139104060350652),(1680,1499308),(1681,1540278906014588953),(1683,16711876821),(1684,3088695),(1685,9003002018649834406021),(1686,120960776151193),(1687,136905573990505),(1688,1387177408398270493),(1689,136903963189401),(1690,1022438075987951764),(1693,1556591),(1695,1040457421293019305),(1696,187470759501874),(1697,1581215),(1698,1556655),(1700,981897982155882520),(1701,990909030104211609),(1702,3394583745769534365721),(1703,139104194322604),(1704,27649843304),(1705,10330568530181138620424),(1706,1860038328989442073),(1709,14765260945),(1710,118211594100886),(1711,16711852185),(1712,1695934),(1713,1261024940040331286),(1714,118210789040281),(1715,4464580488032411901977),(1716,139101174309024),(1717,1261023840260202504),(1718,1040455772629680294),(1721,1071983720276615337),(1722,544992731664162838),(1723,8412679160296561352741),(1724,1878068121399910453),(1725,139101174309017),(1726,1031423832416788613),(1728,972883632652992660),(1729,120960708771993),(1730,1387177408264028189),(1732,120960574824601),(1733,1914087020935282696),(1734,1932101419444764680),(1735,972894631259308180),(1737,16711983273),(1738,16980582615),(1739,1387177409069375541),(1740,16712007895),(1741,136905574121687),(1742,127558852845766),(1745,2040039),(1746,16712106153),(1747,16711590057),(1748,139104127328388),(1749,1261025489527685137),(1750,792717656788680840),(1751,66527433556053),(1752,139104597156028),(1754,93698872323617310477033496),(1757,106115624206489),(1758,2072639),(1759,11474370266987869519910),(1760,20871848040),(1761,1098994319703179412),(1762,4464580470438883541014),(1763,118761685704851),(1764,1433759),(1765,105565801316527),(1766,8560329705974398263431),(1767,1387144422915194909),(1768,1071983720074371111),(1769,11437373172956055117849),(1770,25300795477),(1772,36573843357957120254713887),(1773,139100905971871),(1774,89464348029142593159110664),(1775,4464575970687882534953),(1776,257522661221262928768196198431),(1777,972865490711109768),(1778,995352148336877590),(1779,11437445230550093045801),(1780,93695551328666361425813529),(1781,10330316306611169271816),(1783,89464348038150891925479432),(1785,959372833770766469),(1786,1391629329234075670),(1787,7969952794534355206277),(1790,990910679237533841),(1791,257522055762161382530610438152),(1792,604186074354943536044875022504),(1793,7969952794534355320979),(1794,1860034479557894169),(1795,1697904892972556313),(1796,1139529467410686085),(1798,8560104494653659881605),(1799,2150190453584401461496005454520324),(1801,16778715295),(1802,1072180899449401205105204060198),(1803,10920940892388331913241),(1804,126457663250599),(1805,31133566511758590756814889),(1807,487301631484059930168359232224634370834436),(1808,9334917292493194551454),(1809,11363649245956354228265),(1810,3726656680786439381000),(1811,22817841237),(1812,1387177408666705956),(1813,27985223765),(1814,3991977687542609296293890848450006720660520964),(1815,2150098845719447346883892655210500),(1816,89464348029149190027550728),(1817,17613609726801645310645872814238875652),(1818,15089828501747556081668),(1819,117661570228375),(1820,3800484190580992671782),(1822,134702926586006),(1823,130857722839185),(1825,55012618830098828113281158),(1828,2150158270771006118241827769647143),(1829,4464580488032076161049),(1830,1012738319093439244299231444996),(1831,14765252753),(1834,25300869205),(1835,66527433629781),(1836,15973408927),(1837,15503646879),(1838,1135034108012314654),(1840,9335079442971306139816),(1842,13134550211474074664996),(1843,869295345343062151),(1848,106115490046112),(1851,810716106271916062),(1853,11363649248705133223965),(1861,100617462055062),(1866,8560329705973257527431),(1867,6752197464743610449948),(1868,869295345343234198),(1869,9297974255951700525110),(1871,1139516820744962201),(1872,1387144422915153961),(1873,7121289985949056614424),(1874,1134986279256268809),(1875,106115489988761),(1876,76473561133181838197891236),(1878,15504023750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cf4303865f0405 0x156c13c8273150e 0x172c2a0855d1c02 0x163c46488cb0c6e) (w 0x3262c282290b2a 0xff422a845d1185 0x15043de855b03d6 0x232446585cb0c6e)) (q (w 0x220c2c285930b1a 0x5ac46880010192 0x26aa064c037094a 0x2344000865d0b0e) (w 0x232a101c03702d6 0x7a42ae85410b1a 0x23242e585991106 0x234400085850406))) (q (q (w 0x32431d816b006e 0x188436885ba806f 0x174c13a86068193 0x80e2f7860482d7) (w 0x182a116c5f51a9d 0x1a740b2416f82de 0x8b62e9822c847b 0x16ee16f82dd1c59)) (q (w 0x8b40e445bf8c2a 0x17042008a6a845b 0x181c62785f5890e 0x97c14b829b0c1a) (w 0x308c29d816b0672 0x5ae2d0884d0bca 0x97a34ecae31049 0x18bc487479f98ba)))) (q (q (q (w 0x5ac4ad47bd8ef2 0x3164079823f1256 0x1cc31786691cee 0x29641878ae3102a) (w 0x196a0b5c8a30b2e 0x225c56d88a5040a 0x2b1c31787bd02d6 0xb3c080416b8c5e)) (q (w 0x19a401b87770d9e 0x204c1f484ab061e 0x121c0b8410195c6 0x1d4442784230362) (w 0x16242038e2b0702 0xecc4098adb111e 0xfa4080888105b6 0x40643f862f006e))) (q (q (w 0x5ac0808d071119 0x5ae3bc899c8203 0x38b21c0c59b19fd 0xe0448b8591080e) (w 0x72c0e681d113d2 0xb7c16e86590eda 0x17cc33e84a90c2a 0xdc474891b0a02)) (q (w 0x1de448885cb0c6e 0x1ac10343b382d6 0xb7c16e856d16d2 0x13f420387a70c2a) (w 0xf8c48b8585179a 0x9e45aa83810aba 0x1884330837304c2 0x246c1d883b31992))))) (q (q (q (q (w 0x172c31b803711d2 0x5ac1a587791222 0x40608088931152 0xe9a0b5c33906e5) (w 0x9e42b142dd843e 0xece16d8dce874f 0xbda279c4f302b5 0x18dc3b244fd839a)) (q (w 0x18c11a46598cba 0x19f61738ace8cb7 0x35f23b2c4d912ed 0x135470447bd85ce) (w 0x230e2c58984909b 0x37ba133c267186d 0x77c455490f8b1e 0x24ae1738e2083bf))) (q (q (w 0x9922dac0f10b69 0x82414442658c7e 0x1cce2c587328513 0x113a01cc5a30071) (w 0x16245b8444f83a6 0xc4631b8310929f 0x2e224bbc3e91c35 0x17640e4498580e6)) (q (w 0x34143c686bf0ede 0x270408082e716be 0xe961d287308393 0x21dc45b850112ed) (w 0x214c2b2868f035a 0x18bc039895f01e6 0x334440b41ad8cba 0x6b631788b9035a)))) (q (q (q (w 0xa8c43b850115dd 0x21145048721034e 0x18bc03980f915a2 0x159601b81ad0cba) (w 0x197442f83ad0749 0xdf418e81031a0e 0x28342c884070e42 0x378218ec69d040a)) (q (w 0x159418e469d8706 0x69c41941ad835a 0x204a18ec0371506 0x2204203831d19a2) (w 0x27040e481ad111e 0x1e9a0d6c1010c5e 0x1a840d641c9943a 0xc761fe855e835b))) (q (q (w 0x15960d5806f0275 0x1e364f486fd089d 0xfc24c8c6250655 0x24421f8c037035a) (w 0x261c2808e270cb2 0xb3c0d086c91516 0xec45fc886301e6 0x20ac1f888bd006e)) (q (w 0x5fa1f8c1ad1152 0x3020bfc5850b12 0x32466485130a36 0x4440d8817f1222) (w 0x40417a858507e2 0x3060d6891b006e 0xbd432e85890691 0x6b448d80370202)))))) (q (q (q (q (q (w 0x3241a089108193 0x22f416d81b10be6 0x4041f888a90182 0x38da060c1ad006e) (w 0x35cc69f803908fe 0xa433989be8193 0x86c2f28c2310de 0x24442c489170072)) (q (w 0xa645e8585047a 0xa408181f914a5 0xfc406082f510c6 0x19a425e88a90202) (w 0xdc0d688e91236 0x1ddc70a876c8053 0x8741d28c228073 0x376c59e40c18cba))) (q (q (w 0x283434e891110c6 0x245c2038591040a 0x22f432e80371696 0x4060d6802918f6) (w 0x5fe48b85891221 0x218c41580c10622 0x31ec45e810301f2 0x24446f281648183)) (q (w 0x3045a589170b12 0x246c080889305ea 0x19740148037035a 0xde0d381348053) (w 0x30615a85e31011 0x40631d836915e9 0x13ba0d6c29b03fd 0x7e617387bd14e2)))) (q (q (q (w 0x15042ce85f1147d 0x8f60de86f2843b 0x1df439587a91809 0x164c44642f58f02) (w 0x96c33743118b32 0x164c00043418532 0x163448543a58052 0x45ff83a507e3)) (q (w 0x316459543a58052 0x16340b285130a36 0x2ffc1d280290002 0xe962c688a48053) (w 0x18ec2928be104bd 0xfc62c983f089df 0x1ffa2cec01510b1 0x75e0eb82ff03b2))) (q (q (w 0x256a2f9c4011905 0x237c4a34659885e 0x652337c6390cba 0x146c47c46738142) (w 0x15c44e469d8a26 0x20f2153c5a5054e 0x97a2d2c5150a3a 0x21dc61146f3852e)) (q (w 0x15040f58a9e8efb 0x1ea622a83fe8f03 0x8da3ffc06f0fe1 0x74c70b489d856a) (w 0x4c00a83da91bf 0x12e24a3c3fb07ea 0x3c3ad801507be 0x73404e475b8026))))) (q (q (q (q (w 0x6ac6d5409d83a6 0x1416d809c933b 0x3e454c409d861e 0x145428e8a289357) (w 0x1f8e1a587e28a3b 0x2aba4d7c4e313c9 0x281417f49b787fe 0x4d438c8688937b)) (q (w 0xdbc19a899a937f 0x163c1028dc49337 0x16e41e449c185b6 0xf042fb45b99326) (w 0x18e41688d690b72 0x17de07c89c08b73 0x1cd632e86390e69 0xc124e0cbf50c8d))) (q (q (w 0x27ec19a49e583c2 0x32d425c49f39336 0x174c13a860a93f7 0x40c07c880e9403) (w 0x95c12c83ae940b 0xf7c07084b8941b 0x251c00a800f0026 0x331a2ebc6390bae)) (q (w 0x286e191832503f6 0x1ac46f383b51c45 0x2a821dac2db0e56 0x4ea50ecb73155a) (w 0x28be1ab891d923a 0x251a51fca730855 0x292e664822f0cbe 0x12ca2bfca110afd)))) (q (q (q (w 0x322c43d445f88be 0x14644cd895a9423 0x172c5f4499b8c72 0x29ae0de89ae94a7) (w 0xdca539cdc11431 0x12642958a87867a 0x1cd2545ca291513 0x256c4cd85191b96)) (q (w 0x2dca4cdc5190c72 0x14647304a99840a 0x138c3eb4aa19336 0x35c4fd4aaf81ba) (w 0x12642958163001a 0x2ddc62c8d4913f7 0x2abc0808cab17d2 0x2abe4cd85190c72))) (q (q (w 0x2ddc62c89fb01d9 0x146431c8cab17d2 0x12e45f287d893f7 0x18e462c875b0932) (w 0x1f665f48cab0a32 0x2f440d385951ae9 0x58c2aa88cf0742 0x32ac28c8b7718b2)) (q (w 0x40608087d901ae 0x26aa2aac51914cd 0x27ec2aa810116ee 0x146431c895b06d2) (w 0x406550899b155e 0x35c24c81630a55 0x155462c87d9107a 0x13bc12e8cab0e1a))))))) (q (q (q (q (q (q (w 0x15423ecc51912e6 0x165c4fdc1d507da 0x266c08087d894cf 0x2c845b9410194a6) (w 0x101c49489e9098e 0x1f661cf8d60898f 0x26fa2dcc5b90201 0x109412f499b81f2)) (q (w 0x188433086d10532 0x1a42212c5a90b96 0x17be2f786d1873a 0x18e425d85d10eb5) (w 0x19743be44bb8f86 0x27243e4864707e2 0x27d41a58dcb0d12 0x2a2a3bec5190c72))) (q (q (w 0x18e4655895b0cde 0x83a3bec77d0a32 0x4f4655866f06c6 0x138c4d787c30976) (w 0x19bc14943638a32 0x1df41b18519102e 0x18e4544895a8527 0x3821b1c5190cde)) (q (w 0x18e4007875b002a 0x4bc28c8cab06c6 0x35c67442938526 0x12642958163001a) (w 0x216472587b686c7 0x4c00a80dd0b26 0x233c5e8800f0eb6 0x18e46558b7706c6)))) (q (q (q (w 0x14644b984ef04ba 0x34ac4db42938526 0xa4a25dc5190c72 0xd8c543429398b2) (w 0x14ac39a833d1b92 0x256c337883d0932 0xa4c28c86391956 0xa4e62c85b90202)) (q (w 0xa4c66484251495 0x31a2080c1010a32 0xa4e1b689b903d2 0x3821b1c37d1a75) (w 0x25fc6e944258186 0xed43d68a988b73 0x1cd654d8984876b 0x1d6e0d381d3145d))) (q (q (w 0x18e44a385d70861 0x2b6408044318a32 0x175e4f987208203 0x253a3becb4b11e9) (w 0x1f1c4f4877d06ba 0x404014865d0c8e 0x40447988fb0b26 0x1a744e3435d8052)) (q (w 0x1df6317865d18b2 0xd761ae80290202 0x122a4adcd0711f5 0x5944c9869d0bde) (w 0xa41ae85cb0c6e 0x1cc40b549738202 0x182c5008339052e 0x1a7424685eb0d22))))) (q (q (q (q (w 0x254432e81651326 0xa4080866912e6 0x4061ae86370a8a 0x1dba0b5c95d1165) (w 0x1c444e435d9476 0x2dc13f80248e63 0xdbc1b68e00913b 0x172c66489a50c42)) (q (w 0xb06160825e92a3 0x38d2050c0a10325 0x6641e7406780ce 0x16cc4a7891492e7) (w 0x1c1414787b48b67 0x16ce2d9894f16e6 0x10ac211801d07e5 0x100425f857e803b))) (q (q (w 0x15fe2038e06897f 0x1c1655c838f0fe5 0x220a3dac40714c5 0x38d43a647f39296) (w 0x69c609813907e6 0x25fe090832a9297 0x31924c9c9c31c0d 0x2bdc70f49af80d2)) (q (w 0xc4c2b749b7880e 0x4e2189c9e91a2e 0x105a4f9c0f30336 0x28062bd857d00b2) (w 0x30d24bfc22112fd 0x27a44db4a4b8436 0x19401149b79252 0x8e0ec83ed0112)))) (q (q (q (w 0x31742bd825b04bd 0x1a3431086630cca 0x7661cc85e50f62 0x294e0e985971a25) (w 0x2432531c0df0f99 0x6342b94a879a0e 0x186430e868b0996 0x136c3268a898ca2)) (q (w 0x293c35f822c9517 0x3c00a8762845b 0x135426546bf8026 0x18bc6614a9b892e) (w 0x179e2f38b8a9543 0x1afa557c61d0995 0x38ca35fc5130a36 0x114c0454ab983fa))) (q (q (w 0x114e23784c08117 0x15f42bd80590445 0x11441b28786958f 0x1e2a204c77f0812) (w 0x2b0a3c5c6cd13b2 0xa6c5944ac99a82 0x1a042ff8970959b 0x3c46ba49718c5e)) (q (w 0x2b9e0c6841895c3 0x2bae32f844110cd 0x2bac47f85931cad 0xa4289865f1992) (w 0x219c4b8890695db 0x197c220802915da 0x23c2433c5130a5e 0x219c3e189718202)))))) (q (q (q (q (q (w 0x326421547c395d6 0x1f4436787570272 0x332447948678fa6 0x33245d64aeb8b0e) (w 0x12e46648cb495db 0x58c00680c50973 0x18e4342833d0d02 0x3141cd868e818b)) (q (w 0xcf4140825f06e6 0x1264342868109fe 0x144c32f88f10c72 0x376c34240c58202) (w 0x12e21b9c65f0a26 0xdcc0b1800d01ae 0x404478849909fe 0x30fc342868106d2))) (q (q (w 0x144c32f8669018a 0xefc60881d6818b 0x1ac44f4813b007a 0x1f1c6ba87470d9e) (w 0x21dc32389a90fa6 0x23cc50488f50546 0x36f466487211696 0xf657688d511ee)) (q (w 0xd2c1ab89a90d09 0x2b8442d403d807a 0x2314572897b1166 0x200201ecaed007a) (w 0x6640d28535092a 0x135440f883f007a 0x1f0c289865f018a 0x138c26e8970807b)))) (q (q (q (w 0x2faa01ec7c3007a 0x16419540c5834a 0xdce0368bea86d3 0x1a1a1cdc36f19cd) (w 0xa4450436f86de 0x1bc40044b9913e 0x21de1f48c288d0b 0x2faa576c47f0c15)) (q (w 0x1b46f54af994ea 0x241c2ca88fe9617 0xa447c4b0f9116 0x20c0a84b11920a) (w 0x189c2c140e581ca 0x2c5c0074b298996 0x333408b810d01ca 0x144c28d84dd037a))) (q (q (w 0x11ec009841881cb 0x2cc66e0831a965f 0x28a25a0c1bd1b05 0x3942994b458922) (w 0x132a072c4dd037a 0x545a3c3dd07be 0x123c493801316ab 0x249e289851b09ba)) (q (w 0x3925acc4dd0dd1 0x2d645a084a5124e 0x1a744e280e4924f 0x249c26e81bd0a32) (w 0xdb411c40e59682 0x35ec0728e9f047a 0x8f6005812881cb 0x249e2f8840f0af5))))) (q (q (q (q (w 0x7fa5a0c2cd0175 0x12c25afcead00b2 0x13f25b4c9470a2e 0x168c3ae44fd86be) (w 0x187c3158cec8ebb 0x7cc5a68a9e96db 0x2dde19e837696e3 0x15d25bfc62b0995)) (q (w 0x9d412f8a450676 0xe6443e83cf0796 0x1c450382368677 0x2345a04237856a) (w 0x200424a81bb00f2 0x2d6c1be876f046e 0x161430c861f03a6 0x1ff4328864d1112))) (q (q (w 0xd5c08581150f12 0x20fc0ce8447113e 0x341c479811110b6 0xbb43c3411189ce) (w 0x8ec68283cf0aeb 0x21f61cc8e71170e 0x368c223866913ba 0x1f524eec111118a)) (q (w 0x277447e898d0282 0x2782088c111118a 0xc9c14d82251812 0x206c326861f064a) (w 0x368c088814189ce 0x2c744a74111888e 0xd64711871713d2 0x3694444889b118a)))) (q (q (q (w 0x23f416c86250c3e 0x27ec707489b8efa 0x1c5c3cc8e311c46 0x1e662c4853d0dee) (w 0x384c42d8d63107d 0x207c2038d170d8e 0x345c3cc49dd8222 0x36944448073143a)) (q (w 0x23541ac89dd0c32 0x101c088881f11ee 0x1e66479877d11fa 0x6fc3d6868515d1) (w 0x7ec43e8b730332 0x226c3cc88c51666 0x44440f88f305e6 0x4e23bec77d0ace))) (q (q (w 0x372468247998b3e 0x1e640d0885b0756 0x22240398c03118a 0x227c17386351b4a) (w 0x159c088881f0efa 0x21f631283248efb 0x39c0798a7b10b5 0x1df6088881f0efa)) (q (w 0x1df444dcda311e9 0x16e616d85b88efb 0x1ad24eec59f006d 0x169c31885611472) (w 0x281e26e853693f7 0x191a51cc6950f1d 0x17ac5ef4a7b8b1e 0x2ba634786910c46)))))))) (q (q (q (q (q (q (q (w 0x1c7258ec47b0831 0x1e3616d87170f1a 0x14da53eca7d1a45 0x132c0948b1d036e) (w 0x115c2994b41899a 0x2e262888532970b 0x11fc5c5c3990d21 0x13425a0c4191682)) (q (w 0x31e25c6c4dd0226 0x12c25cac2e70c76 0x21f457244b189aa 0xf2a5cec39910fb) (w 0x2e0e34883cf1706 0x15ea139c27316a1 0x188433186650682 0xd065a585e50b46))) (q (q (w 0x37f25a8c1011241 0x399c5ba4ba1892a 0x45415c4ba585ce 0x42c08a87928573) (w 0x2ede06e8cfa976b 0x14f41488c11077d 0x1f1c4f487d30e8e 0x29f653e86888523)) (q (w 0x26da564c3611591 0x4ca4dbc06900c2 0x103c2f34bbd8d8e 0x2f0e2d38a408bcf) (w 0x28ba145c28b096d 0x81454e4a2f834e 0x1cd616d8734953b 0x291a51ac5a71469)))) (q (q (q (w 0x97a5e3c205080e 0x37d25ebce9905da 0x2cba5ecc99f01e2 0x14cc29b85110a2e) (w 0x25964b2899e97c3 0x319a5f2c47f09a1 0x103c2654be980e6 0x2fde0398bea97eb)) (q (w 0xbfa2dec6410b79 0x126c2de4bfb86c2 0x2bd657a87868b7b 0xb6c1028a270631) (w 0xfce22583f2944f 0x12ac25483e30421 0x193e26f864e8423 0x388a602c2d10485))) (q (q (w 0xa3c6c2db0f1a 0x23ba001cac90c26 0xfd46c7462f8c5e 0x30262888a2891df) (w 0x228c605c9771149 0xa9615280aa981b 0x25dc2b98aaf1141 0x2b6430c889f0d16)) (q (w 0x338445184e719a2 0x206c43f837b0016 0x15ce2808b27114a 0x28a4607c6630d15) (w 0x2ebc29784910bf2 0x139c1bd85731833 0x16862d08c0a8ae7 0x302e2738c190ca1))))) (q (q (q (q (w 0x63460cc10d0f75 0x139c661861d099a 0x357c44f45738ae6 0x14042b988a112ee) (w 0x228c59388a51816 0x15ce40d887f19c2 0x328a605c1011155 0x100437b84d1125a)) (q (w 0x306608b8c18986b 0x302e5e78c0b1141 0x12e2151c2a304bd 0x12e64558c0b1b2a) (w 0x31c2605c00b01c1 0x29542b64c37884a 0x2d1252ac53d0b22 0x63465f4b45891a))) (q (q (w 0xe7c6f488509883 0x169c3244c4f86fa 0x317626d8cde98b7 0x20d444f850d0b41) (w 0x169c43f88a315b2 0xa8a2d0c4b90b5a 0xce4307860d0502 0x317e0928b348547)) (q (w 0x14cc58b8b811811 0x1c44874c0989aa 0x20541b987f698cb 0xdce0cc81bd037e) (w 0x14da633c2e11571 0x15d41e440a5814a 0x31a654588a88aeb 0x143a4bcc0e712f1)))) (q (q (q (w 0x364c05888a30b12 0x341c6d18c0c8a1f 0x12e4286850f10fe 0x228444f88351152) (w 0x143e45484e118d2 0x228445485a10ca1 0x29da287c50f18d2 0x29e44c245a18b82)) (q (w 0x2a344c24a779586 0x22942c281d8981b 0x31a628780010b1e 0x2d7c2f286d10445) (w 0x163c4528c69020e 0x143c00085951362 0x276c50341078452 0x31943fb46d18762))) (q (q (w 0xaa43d882d5114a 0x124436849b18a1e 0x21da503c1071142 0x22942d7887b0b42) (w 0x181a2d0c5450452 0xc6a632c5e50b36 0xdf43318b2f16fa 0x1a4434589370c16)) (q (w 0x39c2008c4296fb 0x17ac4e0856f1452 0x22941028b7d0bc2 0x2df62cc85cf18ca) (w 0x2d2c36886631689 0x1ce45be88a30b42 0x1e6c4f489b1140e 0x1f243e3872b0e02)))))) (q (q (q (q (q (w 0x225c2cc86470fa6 0x41c450850f0c8a 0xe6408c887c8b43 0x41e08388a10b42) (w 0x183c22e83a70b5d 0xdcc2488535079a 0x198c2f58a290baa 0x2b9434886190c42)) (q (w 0x8a42c783991a42 0xe9e28788a50c8a 0x225c6278373079d 0x1f4c395858f074e) (w 0x2294083881514f6 0xb2c39c43738a1e 0x66c41a437386e6 0x225c42880f11842))) (q (q (w 0x1cc3488399073e 0x20541b985e50b32 0x8e2083c50f020e 0x302211cc2bf0916) (w 0x2da451442bf93b6 0x30c25a43738c7a 0x1eec1b98511128a 0x18f443f8dcd0f02)) (q (w 0x2ec42cc854117ea 0x161424b84d5074a 0x251c2e682b086e7 0x2b7c41d8418874f) (w 0x117659784d08833 0xa92245c12509a5 0x18434f42a58906 0x18f41ff448380d2)))) (q (q (q (w 0x168625984b508aa 0x1b4624b84d90995 0x1e067568b5f082d 0x22aa3ddc3a51762) (w 0xd0443f487d8d2a 0x281e1d285991363 0x2d2a5bec5111689 0x2c7227bcb4509ee)) (q (w 0x2d1456f84f5031a 0x132a27ac4f70a4e 0x2df444f44f7926e 0x281c27a88a10002) (w 0x11ec27b44f58a1e 0x25bc136447d88fa 0x6cc04f889c8a4f 0x2b84428489d857a))) (q (q (w 0x21dc1578d08940f 0x179a157c79b1856 0x13d429945e78b36 0x47c1934b7d8a6e) (w 0xb5471f4bb185de 0x2e3e06d8b8e9887 0x22a2627c2b518c5 0x1a5415f45738ae6)) (q (w 0x316428e42bf8ae6 0xafc45586391a56 0x133460c84d9092e 0x182215fc49709b2) (w 0x145c514451d8b52 0x18260088c0a8ae7 0x10b6216806f131d 0x28fa4c7c1991811))))) (q (q (q (q (w 0x121c200881500de 0x39c29781bf0fee 0x13542668a9b16fa 0x143c1b982bf092e) (w 0x19744e342bf931e 0x15ca4e3c639131f 0x28fe15f85738a22 0x1ac44f4871503ad)) (q (w 0x1f4c3e382911aea 0x6641a58647103e 0x14bc29a868709ba 0x23cc4d484910ba2) (w 0x594575898f11f2 0x23c462c869d007a 0x1a5447e81010cba 0xff20ebc8d511ee))) (q (q (w 0xa62018c03108c2 0xa46306868b0cca 0x1bca229c46d08a5 0x16ca230c33904ea) (w 0x23c234446d8ace 0x3bc34f408f87ee 0x128433340e981d2 0xb9c19c83068943)) (q (w 0x16cc06589248b67 0x2492063c63f018e 0xcfc1a18bfd0186 0xb9c2a080c70c5a) (w 0x33f412f40c78c7e 0x31c31f8541043e 0x32c17387c08197 0x1574140830a843f)))) (q (q (q (w 0x1bc41a1c63f03de 0x150406380cb043e 0x128c5b540c785ce 0x173c220830b04be) (w 0x7cc2ae8417006a 0x8841ee863f0016 0x15042be857b1602 0x32e2f280c705ce)) (q (w 0x15040f780350685 0x33f210fc63f05ce 0x2a7c1ed43438c7e 0xf740f984a38ac2) (w 0x15042be857b0442 0x179406580c70c7e 0x15761ee8cf68197 0x150406384a303e6))) (q (q (w 0x105474a44a38c7e 0x3c52b879e882b 0xf740f9856107f2 0x31c31f82e7043e) (w 0x103c2a084150946 0x28aa063c0cb1b3a 0xfe42b140cb893a 0x14d210fc63f03e6)) (q (w 0x1056243842114ca 0x20ba063c59b018d 0x4545a944218342 0xb9c53886c48947) (w 0x207c01488208b67 0x2224014888a8ccf 0x18fc0f78ea88d3b 0x1bc64a3855a8d3f))))))) (q (q (q (q (q (q (w 0x227c45480011141 0x1bc631e86f08de7 0x1c5647d8029120d 0x88611084131ad9) (w 0x104e06a80db087d 0x1e7e288851701d9 0x271221ac2ed0869 0xdb412647c1837e)) (q (w 0x17741b7424d836e 0x7a401a88d686df 0x17762d185410c7e 0x20f24d4c3411105) (w 0x22a4e2c5110a2e 0x4645da408b84e2 0x26ce32089b284e3 0x19ca4f2c36b13c9))) (q (q (w 0x37c5b84673836a 0x29963318ae49457 0xa4a51ac6311469 0x164c66c42938c76) (w 0x1ed62c887b4953f 0x113a151c4610545 0x18fc0fc444f85b6 0x2bae2c88be883f3)) (q (w 0x3f24dbc073136d 0x2d0420d40fd87aa 0x252e1ea894a9603 0x2a125a0c58d1231) (w 0x292c1c7801f115e 0x163445c438f8436 0x19de33b84a89497 0x7a464a89751809)))) (q (q (q (w 0x3ab24bac5410686 0x4c0078a8587ba 0x198c5a54b53802a 0x2dc60f48c0496d7) (w 0x165648985951129 0x15f25dac7b1184d 0xa563108a45052a 0x12445a9859317a1)) (q (w 0x17945b58a3b091a 0xac125457d8b0a 0x794307849107fa 0xfc416385cf19ae) (w 0x15f62c2857d13ce 0x2d4e25280011a42 0x1a4418881ad1489 0x6b62f283411696))) (q (q (w 0x4a5f4c48d0909 0xa442468491181e 0x15f40d689e70b0a 0x2caa148c4a50002) (w 0xb4c0534bfd8b1a 0x1234242860d0542 0xa846078bfc8543 0x2dbc148841b11b6)) (q (w 0x279c2c284bd0d22 0x12942be81ad07e2 0x163442242918002 0x1a545dc88648543) (w 0x234a20dc0290fd2 0x4150841b1592 0xe9220dc2db0052 0xfc44f3841b1062))))) (q (q (q (q (w 0xcd40d68b531496 0x17b412f833916de 0x4252857d0522 0x4252857d172e) (w 0xa462cc8894835b 0x1dc220dc9750bb9 0x12345e8448584ae 0xa447945dd8922)) (q (w 0x47c5ef477191fe 0x7c19148318022 0x23140d688c696a7 0x301c1184b6f91a2) (w 0xcbc19683169773 0x172c5868b3c865b 0x2c9c0a0432f8c6e 0x11cc14685308283))) (q (q (w 0x348c6e983190986 0x3e416d892d1252 0x14c65c2853688e7 0x2212593c1011201) (w 0x2e16311843902be 0x24225efc1011095 0x13745fec8fd035a 0x26843264c0589c6)) (q (w 0x30262488b12980f 0x23f2605cc930e3d 0x27ac4844c19979e 0x23f43188ba30cd6) (w 0x2b9c5574c658c66 0x31a640d882c95cf 0xd32632cc651129 0x12fc691434d89b6)))) (q (q (q (w 0x1db439589291aaa 0x22fc71382db0eee 0x186c1a68909054e 0x23f431889131342) (w 0x246463485ad0c66 0x2252153c89518ca 0x162404b434d93d6 0x1ca4201876c897f)) (q (w 0xdec416878b1c4e 0x16b431889130c36 0x268416d863311fa 0x24642db88bf1212) (w 0x2254153834d18ca 0x16dc25f8918854f 0x206c41680f9117e 0xa9c07389eb1212))) (q (q (w 0x18c4319891311fa 0x2252153c895123e 0x3772153c2a71b4a 0x74c4e7434d8b2e) (w 0xa9c2738c0705b6 0x1b84416440387d2 0x1e02201c2a70806 0xa9c5688919043a)) (q (w 0x8762018913097a 0x87441684e718b5 0x87620189130c62 0xdf437e8bd30645) (w 0x1f6c38d871d117e 0x234c15a87e91cf6 0x6ec0de884b1016 0x18544e744038332)))))) (q (q (q (q (q (w 0x17e40b844bf94a6 0x193430c868b0ca2 0x100c43245b789ce 0x244c2c285b70362) (w 0x3384328861f0d36 0x139c60382a70c9a 0x16de54584039212 0x242457f8ad11231)) (q (w 0x16dc41682a71516 0x2a2c484461b89c2 0x87630d88fd043a 0x1d543da8adb1231) (w 0x244c5d18e270ee6 0x24242db882d054e 0x268427088fd09b6 0x89455583908c37))) (q (q (w 0x3cc5b0832710ca 0x31c173882d01ce 0x186c063891912be 0x22fc11484b91342) (w 0x20b41538073043a 0x138426d89090b6e 0x305c49e8252843b 0x12e650b87b48723)) (q (w 0x244c5d181d3097d 0x138447e821d1a0e 0x1de4603421d854e 0xa9e489821d054e) (w 0x8741538d2711f9 0x242210ec21d19be 0x269c3c881ad022e 0xa9e6028de302a2)))) (q (q (q (w 0x153c14383e704cd 0x72c48983bf0aa2 0x2edc62688d70696 0xb6430a82e111fa) (w 0x242418b831b0002 0x1e440c381170706 0x1f4c39587470762 0x99e07387c90f36)) (q (w 0x31342de81cb166d 0x221c000861511fa 0x43445f89131212 0x99c08582eb10f2) (w 0x6640d8813d10ca 0x1e6c3e9872b054e 0x99e60288ab0f92 0x229c67a8ca117f9))) (q (q (w 0x1a32143cc05027e 0x11841bb833f0bf6 0xc0c706824104ea 0xa9e1d880d903ce) (w 0xefc15485a30495 0xc6c113892d0e7a 0xc0c0fd834b090a 0x36400581e7054e)) (q (w 0xa9e46988bf0706 0xb643e685950c8d 0x1d0449687cb062e 0xc0c1a583bf0e7a) (w 0x2ab411843e78706 0x24642f0820510f6 0x16544348b4b0d16 0xf9c0e581f31226))))) (q (q (q (q (w 0x22fc1538895056a 0x39c0d689090232 0x21940dd880b0332 0x5440de88d30362) (w 0x5420f9cc0501b2 0x2482153cc050362 0x1e421f3c21d035a 0x2eea25fc0d901a6)) (q (w 0x154616889e3190a 0x61a2cac6630d1d 0x36920c3cb2d0216 0x22fa2dbc3e7187e) (w 0x99c3234187830e 0x234c46b82871766 0x2d9c2db892105e6 0xf9c61f8187061e))) (q (q (w 0xa1c66a4267897a 0x121414c8e428b7b 0x79c567830305d2 0x99c272810f00fa) (w 0x23f40c3830f0b7a 0x16dc49083e7187e 0x26cc5388b76830f 0x99e24d82eb0d52)) (q (w 0x99c4538c050299 0x61c2db8921187e 0x3602133c3e711fa 0x24840c38267180a) (w 0x119405b41878b6e 0x2e3c3158b0884cf 0x1e42232c4e50533 0x1e4203ac07900ea)))) (q (q (q (w 0x352a03cc117021a 0x7da272c4990a22 0x12cc48483f7030e 0x145c5b688ef083e) (w 0x7de271864101ba 0x177a16bc29705ad 0xb5c305860d0aae 0x1a4449b8a0d096e)) (q (w 0x123427185eb0bc6 0x2c4c32080dd061e 0xb5e0bc84e503ee 0xb9c08a8ab316b5) (w 0x190416b88bf0b66 0x52a16bc0dd10d2 0x3740d882a708ca 0x87449084e30c82))) (q (q (w 0x6f404c80a4854f 0x2c4c27180dd05ae 0xa9c43284e503ee 0x265c17284ca8133) (w 0x61c48481bd090a 0x52c1438150814b 0x125c0d78c47014a 0x2640c38909169e)) (q (w 0x139449081f71626 0x190406e821d09c6 0x364069896a8133 0x106c5a040a585ce) (w 0x61e04c85851766 0x5320fbc61d1b85 0x23f4453879103e6 0x43426642878132))))))))) (q (q (q (q (q (q (q (q (w 0x23f41f38909050e 0x242426e81f70132 0x7de04c88fd07ce 0x1e43c8849f1ab9) (w 0xf9c48481f703ce 0x5320fbc09911fa 0x7dc08b807709ba 0x26447e83e71212)) (q (w 0xa1e2d6864e83ef 0xf9c48481f71242 0x24220fbc09911fa 0x26447e83e7050e) (w 0x14bc19887c8850f 0x104458984910c8e 0x242403c84d1128a 0x364069879107ce))) (q (q (w 0x24840c381f7028a 0x2cfc04c88fd050e 0x3640698079114e 0x23f41f3890903ee) (w 0x2cfc48441458132 0x61e04c88fd07ce 0x7de26e810d19d5 0x14dc58b8b6b1811)) (q (w 0xe0c18d82051232 0x242426e889511a6 0x1f4c395818f07ce 0x46443288bf0c8e) (w 0x51414880e70226 0x26447e83e71212 0x188c5f2868a850f 0x242426e8287099a)))) (q (q (q (w 0xa9e04c88fd07ce 0x20c54f821f1225 0x52427d805b00ea 0x133431381f7028a) (w 0x2c4c22c84d10802 0x13741438945054e 0x26447e83e71212 0x12fc027818680eb)) (q (w 0x13443e8875700ea 0xf9c48484dd050e 0x2462027c09911fa 0x188c0278a7b1696) (w 0x242426e8287099a 0x225404c88fd07ce 0x2e6c490404f828a 0xf9c484804f00eb))) (q (q (w 0x2422027c09911fa 0x26447e83e700ea 0x1e409f81f280eb 0x26447e83e71212) (w 0x3152041c075009e 0x364652891900e2 0x1a3c2bc8ab31d36 0xad4311862b126e)) (q (w 0x20c40584cd09a2 0xa4402788950376 0x242403a814511a6 0x187404c88fd07ce) (w 0x242426e8083099a 0x6f404c88fd07ce 0x63c463404f809e 0xaba03ac199034e))))) (q (q (q (q (w 0x2f2c364850d0a0a 0x295420280750276 0x14f41f488d900e6 0x27647134083840a) (w 0x20c42040998f42 0x20e0e988a10b22 0x210428680751795 0x20c45a822d1212)) (q (w 0x16bc0e988a107d2 0x8a403985450ace 0x20e18f813a80eb 0x102442e4145834e) (w 0x399403a864a8293 0x1de445086350b2e 0xfa4252812f09d2 0x18d456d89010132))) (q (q (w 0x4bc27487791142 0x1cc0a24075894a 0x4ec0d38840828b 0x12ba0c3c6cf00e6) (w 0x1f240cc89871726 0x2634483834517d6 0x1d403983e90b2e 0x1ddc71340759212)) (q (w 0x14344204187830e 0x1d603a83e9095e 0x107445a80f10291 0x1b3c09d81370332) (w 0x61c46380750eee 0x1d63bc88a100e6 0x4ea09bc21b0e09 0x177a033c13500ce)))) (q (q (q (w 0x21420a4c28308ce 0xfdc2594187833e 0x7ce5ae8d048377 0xb0210fc3e30f69) (w 0x2a3409d422d859a 0xa1e322850e8507 0x2b9a148c5f90a5d 0x18f41c042a78c3a)) (q (w 0xb062cc8c44855f 0x76216bc9910d25 0x2ffc45543318b36 0xe6444c83458d2a) (w 0xfde14388a9187a 0x77c4e38e57113d 0x22ac62c83a5047e 0xa1c45483f70d2a))) (q (q (w 0x107e01882848837 0x2df222cc5cf0a39 0x2a6c450446589c6 0xb5a233c4011386) (w 0x15a42b685e103f6 0x22a41fb83a485af 0x28fc44f44bf850e 0x227c6b0857289d3)) (q (w 0xe6411d887f020e 0x132a27dc41b1132 0x1bcc6e3815f1602 0x2b942f586230ae6) (w 0x13ec0de85290d22 0x226425f839907ee 0x1c4a27dc2870836 0x7ec4518a590392)))))) (q (q (q (q (q (w 0x18945228b330246 0x2b942f086190c42 0x229444f850d0d22 0x2e1c41a839907ee) (w 0x22a445582d11836 0x106c44c895d050e 0x1d3c64184688247 0x17ac0378d171452)) (q (w 0x1a44233828104fe 0x12fc1cc83f71a42 0x6fc3fb8a65168a 0x228407982d11836) (w 0x205427d8123057e 0x22640db8851037a 0x3cc61041238836 0x1b444f82bf1142))) (q (q (w 0x1fdc091887f020e 0x6dc0df881510a2 0x226425f8199037a 0x13ec14388a90836) (w 0x29945a284fb0a6a 0x309a091c41b1132 0x2df215fc2d10b46 0x227c0d688a109ba)) (q (w 0xfde14388a908ca 0x106e1438ac11151 0x8fc4e38e27113d 0x261c2f588ab03be) (w 0x13411344658f92 0x794121824b097f 0x119227dc2c70b52 0x1a540ef441b8836)))) (q (q (q (w 0xa1c45486470b0e 0x77e45288990836 0x22640ef8a0910f9 0x10b20efc2871152) (w 0x21dc2e0860b090e 0x77a20dc8a314b2 0xa1c4548899068a 0x48c4c9889683bf)) (q (w 0x110c58a84e8868b 0x61a216c66903be 0x198c037886712f6 0x12545a287f7093a) (w 0x10b20c3c1df090e 0x77c39c82cb0dde 0x29645bc84a6885b 0x228c4ac8467113e))) (q (q (w 0x229414388a9074a 0x25e40cc8d74874b 0x12f41b984d516fa 0xdce25282871152) (w 0x1834428858502e5 0x17ac3ec88350e1e 0x22a40ef84f50ae6 0x185c6104465850e)) (q (w 0x18340cc81bf0b0a 0x12342f585350e1e 0x119e14388a903be 0x30841a280731361) (w 0x191c1b988a101f2 0xa1c4548123112e 0x182c2ea843289d3 0x2dac2f28b451452))))) (q (q (q (q (w 0x13a40cc83450f62 0x22a423284670c8e 0xdcc45080f9050e 0xd16091889703be) (w 0xd1414387bb1151 0x228407c846508ce 0xd161b98123112e 0x22ac21685a90749)) (q (w 0x13d42f085eb047e 0x1f1c4f487c9130e 0x6b445083410c8e 0x41c43f82871152) (w 0x8fe1a281df113e 0x1d5c11f84590835 0x191c3e487d10f36 0xd0445282d10e72))) (q (q (w 0x41c43f82871152 0x13d40ef8345113e 0x8fe2be8738820f 0xdce14388a903be) (w 0x14d40cc81b7140d 0xdcc3238107030e 0xd1444f81ad1142 0x225c14388a903be)) (q (w 0x276c1fb41078246 0x41c40a81df0762 0x1bc0cf8c20820f 0x14e24080528247) (w 0xdb431d823915e9 0x1c045dc418785a2 0x24120efc1fd0e56 0x2412143c5170fb2)))) (q (q (q (w 0xd166c48517162e 0x170447f83e90fb9 0x1a1c4b7810706e7 0x23c42898721049e) (w 0x93e480842f13ea 0x1a1c083863706e5 0x2c4428d896d0cb2 0x191c3e4879b049e)) (q (w 0x27d44788b191116 0x16142d18901085e 0x93e1d8890113fe 0x24146558e2b11e1) (w 0x38ac01e437391fe 0x191c3e482c306e6 0x24121b9c58d11fe 0xdcc289851b18b2))) (q (q (w 0xe96230860a86e7 0x24142f5848d0d22 0x172c59e85130a36 0x1a1a1fbc65d1992) (w 0x124428d85d1074a 0x2dac2f28b19120a 0xfdc1b989011846 0xe960c7810686e7)) (q (w 0x210220dc4910a69 0x1f4c358842d9a62 0x41c22cc647085f 0x231c53288b51872) (w 0x161c1b989090d2a 0x241447f8b6b1202 0x6e2232c41b0586 0x32bc43d84751822))))))) (q (q (q (q (q (q (w 0x1c043cd89e9046a 0x1c43e987c90f8e 0x11944458a7b040a 0x22d4401853d0b0e) (w 0x2dac5328d5b1202 0x106c161890509d6 0x1a5446388d91206 0x6e647f83731212)) (q (w 0x164c2888e5711e1 0x106e2468457120a 0x41c45a858708b1 0xafc61c823b1202) (w 0x36ba15fc9090836 0x2f6445a44598a02 0x1a4427183991042 0x210442e85eb0a6e))) (q (q (w 0x145c2888287120a 0x106c6bb845911e2 0x23fc0dc82bf161e 0xdcc4848695118e) (w 0x1a5446383a50c8a 0x29ea0dcc3731212 0xa1e0c78107085e 0xa1c15fcc3d1201)) (q (w 0x15042cd8ac6850f 0x377c480441b8bca 0xa1c1be839d0836 0x63c083830f0452) (w 0xe7427d8334850f 0xa1c445855113fa 0x67c42e4287861e 0x1994036897b17d6)))) (q (q (q (w 0x10be16a87871006 0x1f244c38ac31081 0xcc4445890114f6 0xa1e14388b50476) (w 0x7340e88e0f1979 0x240c47382ff0c2a 0x10bc51b858f11b2 0x1f4c3e386b113d2)) (q (w 0x287c53d858f1042 0x107419881071202 0x10b445a442f9116 0xb54548890e885b) (w 0x144469644658552 0x23c4271834508cf 0x1a5446381b9050e 0x41a143c3731212))) (q (q (w 0x10b41e683458776 0x1f4c38086b108ca 0x222c2178a7b116a 0xeee61e89011042) (w 0xd2c216c58d11cd 0x41c1e688b505b6 0xeec61c82d10476 0x1a4461e89010bda)) (q (w 0x37a46948a7a8477 0x22d4445841b1202 0x10be09188028777 0x240430784950b1a) (w 0x3c41dd85510b52 0x22d442e87870b9e 0xe641cf8393066a 0x208411d837d073a))))) (q (q (q (q (w 0x1a5446381b9050e 0x332a0dcc3731212 0x1634127423b8a26 0x3c40df842e849f) (w 0x6f441081b710ba 0x93c4ae88b50372 0xa1e286838c849f 0xc144f281ef161d)) (q (w 0x2fcc08382d90c82 0x1b1c4e4892d1a62 0x19146ba81350d92 0xf0414388f101e2) (w 0xdf41cc88b5066a 0x208442081b710ba 0x93c48483b113be 0x2faa143c1b90332))) (q (q (w 0x20840cc858d00de 0x6fc40183b113be 0x6e614382bf0372 0xb6c1ab896305f1) (w 0x144c28d8904850f 0x23fa15fcc59131e 0x24042c683f71cae 0x231c34a890917fe)) (q (w 0xafc31c88f10372 0x6e446386951212 0xdb61b68106857f 0x24821b9c07511e1) (w 0x166c1a1438d843a 0x8144e043bb8a82 0xfde26a8b888783 0x97a217c61d0b65)))) (q (q (q (w 0x145c0dd4465867e 0x11d643481068377 0x19040a1813f0531 0x50e1718c66827f) (w 0xa6648483e711f9 0xb8e6c287191ad5 0x89a240cd071045 0x368c48044e98536)) (q (w 0x13ee080882c89eb 0xc5c196828d04d1 0x31fc5b842698632 0xcb616f872c851b) (w 0x177a282c57513ad 0x6b441f450f88c6 0x6b447c451d9082 0x10740834551920a))) (q (q (w 0x1340258328883b 0x24040d688f48aaf 0x15d660181068ae7 0x2a6a2bcc1b70a69) (w 0x145c297458f9602 0xcee19d81d88b6f 0x1122dec399079d 0x13c416428d851a)) (q (w 0x26d43d88d1a8bf7 0x93a30bcb330792 0x128400a424f8202 0x186e1fc800e8943) (w 0x13da313c073145d 0x210227bc5f1081e 0x23c2327c83f0052 0x196634e88ff0ef2)))))) (q (q (q (q (q (w 0x1a6e28681a71795 0x41a354c7791085 0x1df447846ef949e 0xd8458f82fe8de7) (w 0x11ca382c50d03a6 0x1b1c0e685090a06 0x141298735181a 0x3e401483e7061e)) (q (w 0x177e14085de88e7 0x1c3e17580d70615 0x41a38cc6b11b09 0x285440f471b96f6) (w 0x50c18d472d86f6 0x1df61878005062e 0x1a423d0c491119d 0x30cc36145f18be2))) (q (q (w 0xfa444446c3993e 0x27c1d681928f77 0xeb607c8c7c8327 0x22523e5c00f07bd) (w 0x21023eec88318e6 0xc2a3fbc8c706b6 0x1a2c49b86250516 0xdce1b988fe8517)) (q (w 0x1df240ac1a1125d 0x4c3e5477d925a 0x4e2250c4a10f97 0x29f444546858d0a) (w 0x1aee1a586ba906b 0x130c351818509e5 0x1b5439a81d1013a 0x7f46e989290e16)))) (q (q (q (w 0xb6c07c892d0632 0x6163b48d84813b 0x7f61b0819b137d 0xb6c6c284fd0139) (w 0x16e41db89be813b 0xa41f380f906b2 0x2abc17282a68633 0x147c29743b78c32)) (q (w 0x1fba261c4410872 0x2b0c1f344f3834e 0x39c0a044fd8052 0x2b2416d8b031102) (w 0x2dec41981070a1a 0x12946d1888f09ce 0x34ba0a0c029043a 0xeac70982d70c32))) (q (q (w 0x39c07989e9109e 0x2b24581876d0c2a 0xa410e850d1586 0x20cc6d1888f080e) (w 0x41c38c88328d47 0x156416c82e70f5a 0x14f45c585e103e6 0x22546d18399111e)) (q (w 0x1acc2a446d58bae 0x8243dd83eb0e3e 0xd7c523866b0f16 0x1a7441a83e706a6) (w 0x3e416d88911112 0x41a2a4c88b080e 0x2b642a4469d8d86 0x2a0a361cda3111e))))) (q (q (q (q (w 0x1b0c083818f0332 0x368c447888b080e 0x22342c486d4831f 0x223c0c788811a0e) (w 0x11b20c7c88b1b46 0x504444446d995e 0x222c0c788131abe 0x2c5c076418f9516)) (q (w 0x1fcc361cb891702 0x1b9c1ca46d58762 0x7644f343958d4a 0x2f1408341d98b0a) (w 0x186431184b68dcf 0x1cd607981228e33 0x223c29a8407151d 0xe7c3ec8c3d0f3e))) (q (q (w 0x1d5c39a884f0fe6 0x222c1d886470fa2 0x1fd40c7889309aa 0x12944b3881314ea) (w 0x106c14d8c3c8fdf 0x279c18881d903fe 0x213c4f9883283b3 0x18644ab441b873e)) (q (w 0x3584346879f106b 0x214013802b0836 0x2ec05b805b0092 0x2ed4621859b0292) (w 0x4044b388130bca 0x1fbc16a81bf092a 0x76432387d30d9e 0x224c25284d51116)))) (q (q (q (w 0x1e7c29a441b831e 0x381c44083991ac2 0x6fc20d888f080e 0x76432387ef092a) (w 0x13544b3888b1026 0x106e252818f1126 0x22044f380f10245 0x1fd436a8a6516d6)) (q (w 0x1b0c0de88130ae2 0x1fbe0c788930836 0x1b5444581d90e69 0x6f440985710fea) (w 0x63c449841b0d86 0x279c2f2825a83b3 0x39c16581230b0a 0x2cd424b84cb0e72))) (q (q (w 0x6f440987ef03b2 0x1b542b887f50d86 0x48e0c788930836 0x15f4037819f17d5) (w 0x48c0c788930e72 0x6fc22c8d5a833f 0x1ce42be819f0fea 0x48c0c788931112)) (q (w 0x213c3f98bc0833f 0x2b7a0cfc3b1033e 0x3b45b5883b163a 0x6f45ac8b170922) (w 0x222c0cf881309ba 0x224c0918889035a 0x151c17d4123831e 0x261c3e986b10c2a)))))))) (q (q (q (q (q (q (q (w 0x504445419f8f92 0x193456c83b71112 0x22020a0c4e71b46 0x18d408386a30a92) (w 0x368c44788890c9a 0xb3a0ecc8131116 0x213c17dcd170d8e 0x3e43cc8a75036a)) (q (w 0x664203818f1106 0xa4220dcda3111e 0xeac6b086910f3e 0x3cc4ee88328523) (w 0x106c4408291109e 0x204c0ec8a150d86 0x220c4458da3111e 0x2ea0a0c141031e))) (q (q (w 0x21c1668495036a 0x372435e87f500b6 0x213c2b2813b02ee 0x1ddc07986cf0dbe) (w 0x69c2868ac31606 0x222440988330fba 0x22540a084e109ce 0x368c447888b0202)) (q (w 0x506545818f1106 0x27c20c7c1570d81 0x316407681d98922 0x224c34a88950f86) (w 0x48c44140ed8282 0x2f32076c0ed0247 0x22240b2888d0f76 0xa4428d89d28523)))) (q (q (q (w 0x17944f386470f92 0x3b426a8a0918b2 0x48a076c1411126 0x3b444541238d2a) (w 0x224c09188950202 0x58434640ed8282 0x249408341238bda 0x58622084188283)) (q (w 0x2c32148c2eb020d 0x18f41d342eb8c32 0x138c06d81ba874f 0x106e1d585948377) (w 0x41a2a3c47d16b1 0x78408341ed83da 0xc16182810683c3 0x41a184c309020d))) (q (q (w 0xd940834307860e 0xdae1b5810686cb 0x41a06ec0dd020d 0xc0c083430b8616) (w 0x38617980e08607 0x41a069c0d3020d 0x36408340d781ae 0x37e06f810681b3)) (q (w 0x41a2a4c635020d 0xbcc32145718c76 0x18ee32081068c6b 0x41a31fc63f020d) (w 0xb9c08341e783ce 0xde6179837885cf 0x41a174c2e9020d 0x7bc08341e983d2))))) (q (q (q (q (w 0x7d617981f483df 0x41a1bac2f306e9 0xdc408343018602 0x19064a9810686e3) (w 0x41a321ca5d020d 0xbcc178468d9426 0x1a8e3bf810685e3 0x41a360cb75020d)) (q (w 0x2e7c08346c39672 0x1cd65a181068dab 0x41a3bfcb4f020d 0x2acc083479f94e2) (w 0x149629281068f77 0x41a3eecafb020d 0x2d8408347ef9d16 0x1f363e681068fe7))) (q (q (w 0x2e1a3facb4d020d 0x2ea4083481385e6 0xc3618681069067 0x41a427cc7b020d) (w 0x21b4083470d8e1a 0x21a664d810690a3 0x41a436cc6f020d 0x2e6c08348799372)) (q (w 0xf661ec810690fb 0x41a43fcc4d020d 0x328408348819966 0x223664b81069107) (w 0x41a447cc2d020d 0x1ef4083467d8cfa 0x22465b181068f7b 0x41a44acc2f020d)))) (q (q (q (w 0x26b408348979256 0x9ae13581069133 0x41a0e2c2f30389 0x4b40834045808a) (w 0x260048106825b 0x41a0aec15d020d 0x99408347b38f66 0x7e60fc810684cb)) (q (w 0x41a2aac555020d 0xa4c083489f976e 0x13be27781068527 0x10c2450c9e5020d) (w 0x13b4083443185e6 0x228e515810689db 0x27ea204c409020d 0x111c08348a585e6))) (q (q (w 0x10961798424888f 0x41a15cc2b9020d 0x26cc08348a795ba 0x22ae1798c369153) (w 0x41a46bcba5020d 0x31c08348d9972a 0x9361268106818f 0x41a481c975020d)) (q (w 0x369c08345b38b66 0xe3e1c78106920b 0x18221a1c343020d 0x298c08342f385e6) (w 0x1a7e34f81068c13 0x41a272c4e5020d 0x294083404f809e 0xa361468106814b)))))) (q (q (q (q (q (w 0x41a2fdc5fb020d 0x1c3c083442f885e 0x4fe09f81068e1f 0x41a0c3c187020d) (w 0xa2c08343bb8776 0xa2e15f8906820f 0x58244dc89b11f5 0x1bc6b5491f89ba)) (q (w 0x183c22a855e924b 0x341c47f44558b9a 0x143438f89d9149a 0x23c448482db1b0a) (w 0x4c007859c9257 0x216c014885c8b3b 0x226c0148900927b 0x1994174862c92a7))) (q (q (w 0x1b8c0aa86988c5b 0x258e27c816692af 0x234244ec89d0689 0x196c3524967859e) (w 0x18545f3465b9572 0x1f1c39589e9062a 0x7f4459496b8fa6 0x1bcc41f885b1356)) (q (w 0x1cb426d897b11e2 0x369430c85d711fa 0x16b44828d930ffa 0x1e324b6c8fb0e5b) (w 0x263447e883f06c2 0x368c47a887d09be 0x3c451388a690fb 0x207a4b7cda311ea)))) (q (q (q (w 0x23ca43ec96f10fa 0x222443e896f9a0e 0x36a4679472d8e5a 0xf9a43ecd1d109a) (w 0x8b40e043e78052 0x1754248860b0a6e 0x160c264840f119e 0x1a4459d82590c42)) (q (w 0x2dac1a08d211696 0x233a1a0c1250bca 0x10ba264c5170a22 0x25aa29bcce50232) (w 0x34ec1154889840a 0x1f1c44489e906fa 0x147628e88489113 0xf224b5c331122d))) (q (q (w 0x2e0c5724975868a 0x21224bcc1bd0732 0x4dc02d897b95aa 0x224c48b80430b0a) (w 0x246c1f487790cd6 0x4de4bc882b01e6 0x212448b819b0db5 0x20ac1f384bd0192)) (q (w 0x32609b891112f2 0x324449839112d5 0x24444bc882b01e6 0xe3c0bf40c9826e) (w 0x246c0218585051a 0x3cc1f4897a8087 0x324021889300e6 0x245a09bc9791056))))) (q (q (q (q (w 0x4dc48880c712be 0x324021889300e6 0x22f44bc882b01e6 0x1f544094043835a) (w 0x7c5eb83291406 0x39c413a85bc8193 0x241c0de81190192 0xc5a021c043117a)) (q (w 0x34b2064c17b02fa 0x23c209bcb5908ae 0x24242238d5f0eea 0x206c445884115c6) (w 0x5ec67088fe82f7 0x5f615f817b920e 0x22d20bfc9b50a09 0x18cc420892b15ca))) (q (q (w 0x175c4828da50c32 0xc5e56c8372851b 0x241c683828d1116 0x231c0be8821057e) (w 0xe3e0dc8906851b 0x22d2204c1b70811 0xafa282c9ab075a 0x12643e545bd8202)) (q (w 0x15c1b444998936 0x173c0f7855e80af 0x175e06b830886d3 0x7ec10281ff122d) (w 0x80e10185248fab 0x2542445c101120d 0x27c133422f845e 0x6cc1a2889d057a)))) (q (q (q (w 0x6ce100881c813f 0x3392133c65d08ed 0x19e46ea42bd89ba 0x14d223bc7d30d62) (w 0x10622fec3450bfa 0x2e14597441989b6 0x19e631184cb0a5e 0x10666d184410831)) (q (w 0x10650c80411281 0x1282220c6ed07cd 0x150c3168a570a36 0x225c2f28a6f131e) (w 0x2824427870d0ae2 0x66c5fb44a198b2 0x20765f78e4e8ddb 0x9a2427c51b1395))) (q (q (w 0x239c3e9819b0e56 0x3c4323896515c2 0xa40dc426985b6 0x8f2449c02902f6) (w 0x394127423d801a 0xfc411d8b2a849f 0x31641688875144a 0x1664076858d0b0a)) (q (w 0x245c3ae80ec8477 0xdbc2c485970d02 0x10c441e8911196a 0x213426a8a410f86) (w 0x161428c863919e6 0x368c595436f81ca 0x197c1a44639907a 0x8ec2c486390832))))))) (q (q (q (q (q (w 0x1614168887518b2 0x18bc6cd89108693 0x165c1a480ec8c5f 0xd2611d85850c5e) (w 0x197c43a861b07f9 0xd443408239045e 0xd2431b8c5d0b96 0x316411d836f0b0a)) (q (w 0x8bc0ee888a845f 0x40414641dd8476 0xe6c4c5422f8762 0x8ee62c83510473) (w 0x16ba117c22f1b2a 0xf1443a860b1552 0x174434384910a72 0x1ebc34343498a36))) (q (q (w 0x1f4c358851b0ba2 0xdbe11781dd0c8e 0x153201ec03d11f1 0x1e6c42f83e9033e) (w 0x315c48643fd8f92 0x26942e083fd04d2 0x1e6c1d886690d0e 0x1ac4344834b0f92)) (q (w 0x8bc0ee86470fa6 0x1afc134859c87fb 0xec433483fd0a26 0x9a611781dd18b2) (w 0xf8c1f4832f0ed5 0x12bc00780150026 0x1d9a197c5010a26 0xe6c34385350c06)))) (q (q (q (w 0x72c13481b7065e 0x3164344899f0696 0x1f244c387d30d62 0x9a611781dd0c8e) (w 0x197c6648e271045 0x31641348d490a26 0x77432387c9130e 0x31641b7803d045e)) (q (w 0xf6117824f045e 0x22c45c0801501c1 0x213424b84d507ee 0xa7c0e241dd94d6) (w 0x32d412f80810c16 0xbcc25d83490f52 0x10c45d08367078a 0x21f40ee88b10f86))) (q (q (w 0x33cc426849709aa 0x4041cd8a6b0372 0x8bc322803d0a32 0x3744b8403d98b2) (w 0x3940de8893061a 0x9945d641b9807a 0x7162cc80ed0b0a 0x77640f825301d9)) (q (w 0x4b40cc81bf0d09 0x6e460f881f03ba 0x25c445388fb038a 0x216a0e2c03d06da) (w 0x207c0e280f1049a 0xe3a0e2c03d0372 0x269425d84e10202 0xdb468e887d0ba2))))) (q (q (w 0xf428c88790c46 0x2fd433c41c5838a 0x20c41541dd8c46 0x3c5aa422f9222) (w 0x188c0ee85d1031a 0xf41b688790d0e 0x4a463041dd8f86 0x93e009800f002a)) (q (w 0xa442b8836d060d 0x99406184cc84cb 0xc1a061c03d093e 0x38c21f841116fe) (w 0xf42b8836d0186 0x146c12781c5094a 0xc3c0dc87c303ba 0x187)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,563009332753899549),(2,1491011),(3,972878135497531540),(4,689080433291542556),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496796),(14,812186592599971418776158175302),(15,106115691372716),(17,15385039450175134900229),(18,62871669684270893737582734),(20,16979255381),(24,14228693133),(25,16980418748),(26,73753035317191154599231637),(27,1261043631738003478),(28,103064763508823717417771046),(30,139101173375029),(31,15827698255900247826451),(32,1396149973036736519),(33,614076595801589187450920935455),(34,1031427681043161140),(35,124824173590529663033212935),(39,138548733771828),(41,15436669071),(43,896320791733747847),(47,1261055727171215367),(51,123622995624126564679286809),(58,7895661374394757095449),(60,9298127371192272715900),(65,454910293756289032),(69,1207024624592855044),(71,71334740884036637108084869),(75,761166618121920597),(76,23958691925),(78,68627642574071256218709179482255990809),(79,66800826248541567678816308),(80,7637807818416556556433),(82,896316941429547060),(88,761165517469425716),(92,62871780364728738858016904),(95,207264720584789),(96,74961370498663569405911081),(97,76472528052445171187482679),(98,4464580456143554486280),(99,127008962437172),(100,11437229051169432920091),(101,9335151503865624060082),(102,548888),(103,14161494171),(105,84122639949876),(107,117107988783156),(108,84122639835188),(110,117108257234996),(111,117107988668468),(112,684629066775560245),(114,139102650900633),(116,14647012049144898576388),(118,1376296),(126,6247229766788940270430939452162054),(128,2072663),(131,604186678854688277565436756020),(136,1121512867729973332),(142,9150553421901131186296),(145,137454792868015),(150,1139516819939524660),(155,972895730770911385),(159,7859002109165579575348),(160,104465886789684),(161,262463237633895815541051154436),(162,3726625144594535522329),(164,138554371768461),(172,85837127803408787548921885),(174,1139531664957014068),(175,138003206561927),(176,126458535805143),(178,16980418780),(181,1139527266909978678),(183,792353564936710433623025090592),(184,136903157612697),(185,4464580488029794443289),(189,117658012811350),(190,14362550358),(191,1035934029919518903),(194,37780887443024900887068680),(195,139101174374452),(196,7261830578286269596025549368918039),(198,118761685926023),(199,1022575346974888866813080494109),(201,788217906391629969),(207,1697912591500353589),(214,8120885333),(215,972895730904801415),(217,51177428028172845766521490408034508806),(220,139101174177847),(221,117111746928773),(225,15237506058024618074182),(226,139101173612599),(227,14905446628856175190060),(228,197368511897668),(235,954829648368926785),(236,16980312269),(237,10773132750418941878276),(238,9335043411976740413495),(239,130870057143776410199203876),(240,95119098552372),(243,92919806599220),(244,125905424130100),(246,95118829854772),(247,125905692565556),(249,8818579599613347905704),(250,774711505958502453),(251,14429659283),(252,74961850249135622187843636),(254,37780961243513094387474454),(255,15504023718),(257,76473265998777562860855348),(259,2150190453584585897409895756611588),(261,463918594066366471),(262,262460819745340580137078677510),(263,981897982156128310),(264,12545173217911314751541),(270,16913473660),(271,12101951378110745485337),(272,1040455772629557383),(277,108202919607636518030991401),(278,12483698833),(279,74961813216017740149817352),(283,257511175503594338563137994769),(284,16980345025),(285,139104865493112),(286,819742003801809029),(287,116561185546345),(294,139101174226996),(295,539807147055712795212198953112),(296,1477237858758156356),(297,153934379556886),(298,1806001728584532012),(301,8781695134059420057773),(303,12483674284),(307,1139544860908839095),(309,6752192925954107408407),(310,16980238526),(311,1116971880478351369),(312,824242854582845526),(313,9003042556542897758381),(321,414377897109954568),(323,19647332212729983858376733),(324,108210298305266000844955695),(325,16644751446),(326,14362001472),(328,12013690932),(329,9335083946570933411892),(330,9261337509272361509036),(332,138552828133500),(336,126451958226972),(337,127557309030589),(338,131402243891334),(339,1103508367040241870),(341,14905446628855839596585),(342,1860055372157902903),(343,1062976521022120100),(344,1099008066954502340),(345,14610298719827592028177),(347,32038895664264827462058000),(348,824251650810110004),(350,118211594346649),(351,14362288214),(352,12101609091893540757529),(353,14765645984),(356,106115355779217),(359,1261055728781877273),(363,886422498856947899816890613830),(366,8523220018653901873302),(369,37780887443024900887027720),(370,16778911943),(371,12282388532),(372,12550823988),(373,1130533264211607716),(376,100067571884085),(377,83572884037685),(378,103669226418631032005124134),(381,3210048756535586398230),(384,103914923008052),(385,103365100077108),(386,1098981675118133300),(387,1098981675118002228),(388,1098976176620339252),(389,9002857882567748780084),(392,125355600846953),(393,1022571721747150195295640870967),(395,9187505487075913048089),(396,3210116310531607797785),(398,71335183677954199131553924),(399,18858418261),(406,1878068121399894035),(408,127008962519223),(409,1261055726500159513),(410,12953575596),(411,126035017979635242799349786),(413,127006546518176),(416,69823399047488273917337664),(417,1044961022799355956),(418,106115557081140),(419,1532059),(422,10920927384338698674184),(423,106115691282591),(424,1139547059999326328),(426,1477295583722520644),(430,1071984268623208631),(433,909375),(434,106115557187636),(436,1044961020786090036),(437,106115557072948),(438,139101174472756),(440,139100905906228),(441,8412679184485817065497),(442,138551351550005),(444,1135011022429847605),(445,16712007833),(448,1099008066954502308),(451,869299194305052705),(452,106115690315806),(453,32038895686789422668677150),(454,16912449656),(456,463918593126637590),(458,6247229765881876970832994345467908),(464,119860593524764),(466,12953321524),(467,8523427206229543993549),(470,963857185367072791),(473,1387144423049437213),(474,31133566489228495978668073),(475,134705611210967),(476,9150409306713055330424),(477,127008962355252),(478,414377897713934358),(480,36574064795469738422902806),(483,8412580055267444170816),(489,80273342496835),(491,136904768495799),(492,689132665597231156),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(498,11437373174605322559519),(499,8322211925),(503,824256599485046807),(504,126459139006569),(505,11953940565911451246596),(507,120410953392288),(511,125358017388676),(513,1135044009657573500),(516,12953313332),(517,15503556767),(521,959380530352267398),(522,1261128847379177497),(523,117661570228358),(524,16711901399),(525,14698340511),(526,106115154313268),(527,71334445664062866655125668),(528,711604477467263001),(530,684630166488514613),(534,544992183787626546),(535,950360136756658228),(537,106114684649632),(538,860288146155643045),(539,15053020595190753755202),(541,112709740839044),(543,113809252466820),(544,3210116310531607601177),(545,138554036224207),(546,120406322233476),(547,16711360564),(550,1873554624288948232),(551,108209781791927237838544937),(552,106114684649631),(553,188022327484495),(554,1044961021390094500),(556,121504155893845),(558,69521278381153045949546646),(559,8744747601617900642452),(560,12819341489),(562,138001394286764),(563,986407079945707673),(566,487343502612155031554093358128897905508418),(568,13208337187768711651407),(569,32039744336092707045056537),(570,138001595400244),(571,13909408041459511631908),(572,57128497286855859746668680),(574,118761685917903),(576,136899399024664),(577,1787965337627672585),(578,138551351550127),(581,968389381894627487),(588,117112150016204),(592,1139536064480280628),(593,1040432131183157383),(600,9003002018100078592196),(601,990910679573102740),(604,3800421139085556785177),(605,9335079440773625299148),(607,1035927981531652233),(609,1135025867581948111),(611,124828343185238805283848279),(612,995412629463236672),(615,74055192926565672638808217),(619,977398225181523992),(626,120410818682932),(628,1035932929870848134),(630,139102986289204),(631,1139531663682142260),(633,79169199546393),(634,136903559790678),(635,127008090284239),(637,83571205922840),(638,186922815889437),(642,963870386418819095),(645,116561924366471),(647,1135037413527888044),(654,136353804877852),(658,139100905914420),(659,139103590539457),(661,120960977617050),(664,14497194144),(667,7969961814377993764916),(671,906280312082334367367880622150),(673,15436906723),(675,972895730905129113),(676,16712114228),(680,8043744303019680432249),(682,139102516600884),(683,104465886683271),(684,13208364209916567371863),(686,8560329705969767465092),(687,1062977070777794724),(690,153935990169617),(693,65289890352962715876794501),(696,16980549684),(697,1035945576267456614),(698,12953509940),(700,120960239280287),(702,116559843369065),(703,1697913690206429209),(711,4665489063924477544910377448521862),(714,1794238),(718,981897982155931678),(719,154488296628246),(720,66498890031626630512935044),(722,9335169515514951745656),(729,1098978924459884596),(730,292764215905869849),(731,118761551691981),(732,3210012724991399206937),(733,3991977687542609296293890848427492571015880708),(734,16980295801),(735,487301963811353665401371977905545115148292),(739,32947139744644019507281964),(740,1387137825308483613),(747,9002970472558433034292),(750,125358957011044),(751,1135037413527748797),(753,14496768145),(755,127008962699471),(759,13893116079),(760,15503843518),(761,1477290092405784584),(762,71636566447463096424087620),(763,36573806464465124410597401),(765,138546787024920),(766,72241435158665718756802612),(772,1031441424602669108),(776,309517654655852345189688967228),(779,7121298999747462709382),(787,2398315442904896872473),(790,1099002567986733108),(794,9298276040562678857781),(796,981897982155620454),(797,16443416628),(799,16443547700),(800,134698496884788),(801,1098981675453677620),(807,139102583947292),(810,4612068860133533720605),(812,76472970769809786620526645),(813,4516303814639266055476255314858679973261230084),(819,1139528367697231896),(821,463918596079779862),(823,139102986608813),(825,932349587141869713),(827,186925366026301),(830,959367337286344756),(835,139104060407996),(836,169328817659957),(838,1121496923536261172),(844,1751936540138848260),(845,37782068115730203068801032),(846,106113610686516),(847,9335083949869669654580),(848,16980582569),(849,106114483224628),(850,1823994134176776196),(851,1842008532686258180),(852,1026867447841759260),(853,1878028534149201939),(854,27985150037),(855,3514653),(856,3547445),(857,1751958533056086060),(858,9187541525778134745284),(860,3481873),(861,106114683740193),(862,11678351519),(864,106115154231348),(865,103363288014900),(866,100617260728470),(870,3514649),(871,3547417),(872,118211795796121),(874,100615985504308),(875,1044962122311000230),(876,3416349),(877,309516142871316449359024087069),(878,139104663568468),(879,3547421),(880,3726634162789846163481),(882,3252517),(883,1098981675117879348),(884,118761216024729),(885,1117012568382251128),(886,4464580462741027004441),(887,16712007732),(888,71335183677961896652873934),(889,9187505487084369928276),(890,3350823),(892,9224471041622993944754),(893,3449129),(894,3481897),(895,31435023104310517017395208),(896,3547433),(897,14352044320389790793794),(898,37782658488103406317936669),(899,1783483730447679532),(900,869298094457749649),(901,1819512527466643500),(902,16979845172),(903,9002970478055991173172),(904,32039854998555396720312336),(905,13208413752811003355174),(906,1139547059529613432),(908,1130522268021588116),(909,16711876660),(912,2072766),(913,16712007909),(917,3547447),(918,75263565325831590744875039),(919,1130534363924660398),(920,10920940901734180749329),(921,3984960646211910934569),(922,7969952822025031721012),(923,9150553435095270719608),(924,1581228),(925,20737392725),(931,3547457),(932,3252549),(933,14765719757),(937,3449161),(938,3481929),(939,3514697),(941,30527775260712291088408584),(943,14610298737421724516418),(944,463926292795531286),(945,80273342496875),(946,118211795673241),(948,169876224393224),(949,1026900988382969956),(951,12819292332),(952,1139536064413335652),(954,4612140928722553610269),(956,55531041890345),(958,1022570511271587882051303555076),(959,968391031027605556),(960,127008962691278),(961,3800484193329906098198),(962,9150337241971252297848),(963,12953534641),(964,954843394345042004),(965,1932092074602209302),(966,3800484175735572308009),(967,864771401797632064),(968,1134987379439861884),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(972,3800421109945612812296),(973,3416421),(974,3449189),(975,1098976177224319028),(976,981899631557869632),(978,1117012568382734456),(980,125358352932996),(984,15503728817),(985,9335079441322038591540),(986,12101528030948404568089),(987,684627416702812184),(989,76171329511625752029855796),(990,1031424930250530868),(991,657604719426961424),(992,118761148915857),(993,16980336856),(994,139103590703292),(997,981900731069595794),(998,1031422181135917108),(1002,9150616450848994435111),(1003,139102718173332),(1004,13893116063),(1005,26296534901074886576562205),(1006,614092010897345122198344368180),(1008,3416445),(1009,126037490032514844821200937),(1012,138542827675701),(1015,100616857894964),(1017,100617059221556),(1018,124805576818740),(1019,963875881762865213),(1022,16711876777),(1023,711647907975208969),(1027,981897982155816976),(1032,106115489849489),(1033,138551150108725),(1034,160950945486616464427092983816),(1037,16711491737),(1038,186927648219221),(1044,869278299288141848),(1048,8486470663288825241747),(1049,9334876752947507666996),(1050,1130524467044843668),(1053,120411020517511),(1054,1117012568181407864),(1059,12282380460),(1063,16980222140),(1064,1026939476591665204),(1067,1117020816129425449),(1068,711649014467035166),(1075,933471777132081942893951131656),(1076,959348643239198748),(1077,544994935452770340),(1078,118209782210612),(1079,9150409303414520447096),(1080,9150454360303662465054),(1081,116561924366501),(1082,139103791849648),(1083,13134568226422474448981),(1084,1139548159443738676),(1085,13208364209366676987945),(1087,959364588171894836),(1088,1031424930988851252),(1089,7969961801733610037300),(1090,8486475169637500305542),(1091,11437373174605322534943),(1092,13909313462567795351593),(1093,139104865665144),(1094,7969714099905276977204),(1095,959376132037197876),(1096,9335183005420361007156),(1098,100616455241780),(1099,1139516270854783028),(1100,104465618534452),(1101,116556286443604),(1103,959370086669557812),(1104,9002880400566489784372),(1105,1044961021926613044),(1106,75264081897717704300724277),(1107,16711868468),(1108,117110606028852),(1109,4949472509238775234853353783590965),(1111,106115355779241),(1121,13134545706772720951337),(1127,981897982156210240),(1131,106115154108468),(1132,1139534964633034804),(1133,130857454837965),(1135,89464348029142593159110681),(1137,9150611947249232846885),(1138,824256599485046934),(1139,544992733543440434),(1141,1116972980930379896),(1143,1031443076219510932),(1153,8560329707622189310004),(1159,89464975227449398050234376),(1166,2213847999418753818632),(1167,126458535796889),(1169,188023401332823),(1170,153933574250513),(1171,1044962122311327951),(1172,3383639),(1174,3383607),(1175,18740379517029239962648584),(1176,2287643992258695602198),(1177,1071984270166614182),(1178,869291495843684413),(1179,1949907),(1180,684615869078872088),(1181,102265185853589),(1182,1139528367697281054),(1183,15637946545),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,120411020517526),(1187,1031444175731146949),(1188,972895731106177177),(1189,381132868066176022943822644798071767244808),(1190,119859049816219),(1191,1612349146651205719),(1193,9335088446873300566118),(1194,1134995625105424414),(1195,88556251396616849887117316),(1196,13208364209916567396422),(1197,125908309442644),(1198,16980123831),(1200,1116981226327506974),(1201,121508518412443),(1203,84633957822841707158560793),(1204,136904834859108),(1206,954869235217006676),(1207,136903425556564),(1209,106115624206369),(1210,869299193499729972),(1211,3800484193329906098217),(1214,106114684592287),(1215,8523251546600273862791),(1216,1035927981732978822),(1217,100617260621974),(1218,1261055728110870553),(1219,3416405),(1220,1139538264443338948),(1223,16980541660),(1224,1130507972356915350),(1226,66527433498692),(1228,689132662241525788),(1229,3210003715043231006745),(1230,1261043631469543441),(1233,9150274193224595308596),(1234,139103590645948),(1236,127006478434344),(1237,819741999438700567),(1239,12101532542244747419653),(1242,106115624304809),(1243,8376892688969767052951997208797193),(1245,106114684543129),(1246,163281503690788),(1247,2213857015963857395734),(1250,1117014217918627960),(1251,16980345045),(1252,3416373),(1254,2793781),(1256,106113676853272),(1258,1409183),(1260,3514709),(1262,3800421128087823130646),(1264,7969817696441138839687),(1268,3383655),(1270,972895729294295190),(1271,139102919516314),(1273,10330568511489306730504),(1275,118761215746201),(1276,1044961020786090148),(1278,106115624149152),(1280,8781695141208057888974),(1282,711652309847171095),(1284,2072814),(1285,83572547723273),(1286,864796144030818462),(1287,886458763938104537795170590758),(1288,11474370266437979136041),(1290,16712007893),(1293,57430728741723228793978967),(1294,31133566489221897969254408),(1296,1540287703248461855),(1297,9224471039422762541239),(1302,1139538264443093156),(1303,2398315440155648008200),(1304,1026926273861558336),(1305,136904567357609),(1306,1121522216464916676),(1308,7084207323526202368121),(1309,130857454665901),(1310,2007278),(1313,752157769398411349),(1314,16845750444),(1315,3210048751039303434262),(1316,1071984268556165296),(1317,1035927977974374454),(1318,186923755470933),(1320,106115489980583),(1322,31133566412668950641164313),(1323,9003029041897000100018),(1325,1026920776303419446),(1327,15975348768584749072392),(1328,27986010197),(1330,14698422455),(1331,1603336999258103813),(1332,1139538264443338916),(1334,16443564239),(1337,4464580474287509905446),(1339,37782141979262194819506201),(1340,2793753),(1341,206716307038249),(1342,3210048753788418170905),(1343,1950114167680049193),(1344,154487222747158),(1345,391851654179455001),(1346,1040457417802956932),(1347,16710983780),(1348,136905641099479),(1349,2040023),(1350,18858344533),(1353,869299194304913553),(1354,11437274089914821238809),(1355,16980492478),(1356,13208332683068834242601),(1357,14430150854),(1358,11437445226701668032534),(1359,12101609103439419719688),(1360,139104932782233),(1361,10367484533577982648346),(1362,9224471039422963835027),(1363,15973441695),(1365,116558434312327),(1368,113260906021007),(1370,9002984003701568995476),(1371,1531360221137403989),(1373,130857454641328),(1374,113260906135695),(1375,10920940892388331929625),(1377,186925366026269),(1378,16712106197),(1380,562996686222671901),(1381,16712106199),(1382,106114617499808),(1384,463918594066292761),(1385,2150128559605231334346751075393563),(1386,25692182563632427506515976),(1387,72241914774010535626440844),(1388,2040021),(1391,120411020517574),(1392,4464580470437675524121),(1394,16778797239),(1396,1035946124547113094),(1397,10920936392636995239961),(1398,1062963875161890992),(1399,3394583733124747935752),(1400,1531349230517133376),(1401,31435871780660139646042134),(1403,1540287703248216083),(1404,6198754593640183758873),(1406,32644834507279762436161544),(1409,463921344993206294),(1410,121508518387858),(1411,972869339471618183),(1413,10330361345906179227665),(1416,9335034403677772824780),(1417,1135026966690889852),(1419,14497210528),(1421,1071983720075149383),(1422,126457864577158),(1424,100617259638807),(1425,3481957),(1426,972865490711134341),(1427,139103657705574),(1428,8781690629361354981542),(1429,1035947774888738918),(1432,4464580474287509782550),(1433,106115154460838),(1434,14430150806),(1439,968361891083763848),(1440,1135033558257049705),(1443,972895726811005060),(1444,127008962560166),(1445,2048231),(1448,136347764326487),(1449,869295345343234214),(1451,13208364209916567281702),(1452,118211460210841),(1455,15504023687),(1458,3800443658184346230809),(1460,604183958218191822439983988941),(1461,1892571),(1463,1117010369560707136),(1465,1612345298226176038),(1471,118761685827763),(1472,118761551667360),(1476,120411020501152),(1478,118210788843673),(1480,1010196854899861889354893475906),(1483,1556652),(1484,1135033556780195901),(1486,12953510038),(1489,1135032458745126981),(1491,11437373174605322436639),(1493,1026920778719633462),(1495,14765719759),(1496,118209782268051),(1497,1135032458745421929),(1502,1855500640340590600),(1503,12953567392),(1505,136904567349461),(1507,3800421122591674408982),(1508,3394583752916427022358),(1509,3394583752916427022344),(1510,27985092676),(1511,16711868629),(1512,1026940575633997924),(1514,14429659281),(1515,869295345074798742),(1517,1396149973036507155),(1518,869295345343127702),(1519,8322211868),(1520,1035946675846832288),(1521,16980123807),(1522,1076479072627450006),(1523,108202698242201285109932073),(1524,130855776862350),(1525,544992731664162824),(1526,8781695141205171814550),(1528,106115489988767),(1529,11437260579116744433689),(1530,1040450275608510671),(1531,544992732268199961),(1532,16980041887),(1533,1387177408263913501),(1536,169337474687026),(1540,1135026966892232828),(1541,1391629878721429512),(1543,1949915),(1545,1261030437799796741),(1546,391851652635893782),(1547,188023401275414),(1548,1135044009724444756),(1550,31133566489222998084861974),(1551,18858582120),(1552,4464580457792821968904),(1553,16980435134),(1554,1396220891536703526),(1555,127558852673712),(1556,13134568226422474448964),(1557,13134550210374361849892),(1560,19932323944),(1562,89770712068139015456874534),(1565,6567788570245740085276),(1566,1892542),(1568,8818579613909146812615),(1569,130857722978449),(1570,12101532530699875459097),(1572,153934379614233),(1573,1531292598890307652),(1575,255046176052570540550318596104),(1576,25233924137),(1577,7932955736241568268447),(1580,2072783),(1582,16711983319),(1583,118211795673247),(1585,31133566412661804285370376),(1590,614066016483056349791312412697),(1592,73752887684684622807072900),(1600,65289927304997658451706002),(1603,1130534363924848806),(1604,130857454854342),(1605,2941239),(1607,2109531549725444853037173026586632),(1608,19647073881740212246355976),(1612,118211593429015),(1618,1040450275608019076),(1619,2941209),(1621,16980287693),(1622,11437260579116945760281),(1629,7221260807318735326679160785797124),(1631,131407076188294),(1633,136905573982361),(1636,139105000005852),(1645,118211594150041),(1646,1044961021591658672),(1647,16711983320),(1648,16711983257),(1649,869287647956467848),(1654,9002984002601856114836),(1657,139102651064516),(1664,1612380482732597335),(1665,1540281106178498585),(1667,2040037),(1669,10330568530181809758233),(1670,272378244514564324466885181462),(1671,9003002018649834405957),(1672,12282224793),(1675,227054990180374),(1680,1499308),(1688,1387177408398270493),(1689,136903963189401),(1690,1022438075987951764),(1693,1556591),(1697,1581215),(1698,1556655),(1700,981897982155882520),(1702,3394583745769534365721),(1704,27649843304),(1705,10330568530181138620424),(1709,14765260945),(1711,16711852185),(1712,1695934),(1714,118210789040281),(1715,4464580488032411901977),(1722,544992731664162838),(1724,1878068121399910453),(1730,1387177408264028189),(1732,120960574824601),(1733,1914087020935282696),(1734,1932101419444764680),(1737,16711983273),(1739,1387177409069375541),(1740,16712007895),(1741,136905574121687),(1745,2040039),(1750,792717656788680840),(1751,66527433556053),(1752,139104597156028),(1754,93698872323617310477033496),(1757,106115624206489),(1759,11474370266987869519910),(1760,20871848040),(1764,1433759),(1767,1387144422915194909),(1768,1071983720074371111),(1769,11437373172956055117849),(1770,25300795477),(1772,36573843357957120254713887),(1777,972865490711109768),(1779,11437445230550093045801),(1780,93695551328666361425813529),(1781,10330316306611169271816),(1785,959372833770766469),(1787,7969952794534355206277),(1791,257522055762161382530610438152),(1793,7969952794534355320979),(1794,1860034479557894169),(1799,2150190453584401461496005454520324),(1801,16778715295),(1803,10920940892388331913241),(1804,126457663250599),(1809,11363649245956354228265),(1810,3726656680786439381000),(1811,22817841237),(1812,1387177408666705956),(1813,27985223765),(1815,2150098845719447346883892655210500),(1816,89464348029149190027550728),(1820,3800484190580992671782),(1822,134702926586006),(1828,2150158270771006118241827769647143),(1830,1012738319093439244299231444996),(1831,14765252753),(1834,25300869205),(1835,66527433629781),(1836,15973408927),(1837,15503646879),(1838,1135034108012314654),(1867,6752197464743610449948),(1872,1387144422915153961),(1873,7121289985949056614424),(1874,1134986279256268809),(1875,106115489988761),(1878,15504023750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756146 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c36184e919c5 0x182c2e585af136a 0x2f9420781870c1a 0x30c005823d09a2) (w 0xdb4187824f091a 0x1f0c01e88a70372 0x2e5f181dd0a36 0x208c1f480990aa5)) (q (w 0x2fac57087fe8187 0xfa456a40c38186 0x218c137891101e2 0x1614061882b1092) (w 0x2040e58a510492 0x1b9c18288af09de 0x189433085c11142 0x21e434382931556))) (q (q (w 0x6fc0db852902ba 0x15c41b6812d0332 0x71401e88a7094a 0x2122061c00b0372) (w 0x20ac039822f034a 0x2692071c0ed114e 0xd420aec03d06da 0x2024071815d0a4e)) (q (w 0x6e40e280c3114e 0x28c12f40e3807a 0x1a7a012c439004a 0xb2401281ef083e) (w 0xdb434186210cc2 0x353443140258ae2 0x942ec83cb069e 0x123c29a85011092)))) (q (q (q (w 0x20ac0e284a506da 0x229c07181bf0372 0xd444d24025807a 0xf4453836d004a) (w 0x30c005803d0f66 0x30c18884588017 0x1c2a012c1c50016 0x28e18780050cb6)) (q (w 0x201a012c5270049 0x6942ce8987103a 0x191c5f586ed0f92 0x35241d080730b32) (w 0x6e428d8513004a 0x71400580c301da 0x17447138bd0804b 0x1a1c43c865f134a))) (q (q (w 0x261c01e802506da 0x16640e286470f92 0x38e00580c301da 0x6640df8af91051) (w 0x19a42cc80e30586 0x2c06180ed0372 0xca005c03d004a 0x2b52012c03d06da)) (q (w 0x4b40df880300de 0x1dc41b983e901da 0x24f4282864f004a 0xa40058667049a) (w 0xf40dc81c5094a 0x404145400b861e 0x2b6448340258d42 0x2b444a9403d8202))))) (q (q (q (q (w 0x1c5433383731b46 0x9601280ed007a 0x9401ec10102f5 0x101c11540258b7a) (w 0x38e1c289428187 0x1d7c38887490039 0x11602280ec803b 0x1a62096c58910ed)) (q (w 0x22d2075c0eb01ea 0x196207ac8b3035a 0x1a843778a151a0e 0x5742d3831682bb) (w 0x5ec41086a101da 0x1a84076415d8c8a 0x6e60ae828a830f 0x1daa0e2c24b01d9))) (q (q (w 0x164c3cb80ed1206 0x7762c2858d0b32 0x3b2117c1bd0749 0x7a4076424d85a2) (w 0x34c148830883d3 0x9966458be6849f 0x23aa134c88d1011 0xc1a086c10d022e)) (q (w 0x3b208bc6190c4a 0x297c3bb42939466 0x3b2161c4fd00e2 0x16b4076407780ee) (w 0x338448587750593 0xb466d1822f06f6 0x2112183c93f06f5 0x3b2168cda305a2)))) (q (q (q (w 0x210a186c2db178e 0xd52186c30d1b26 0x33840b8858514b6 0x2e7434481bd06f6) (w 0x1dcc07386b10eaa 0x14345618b030eee 0xb44203822f06c2 0x40c3c1830c82e3)) (q (w 0x34cc280822f105e 0xc360de8bbf073e 0xc32188c81b01d9 0x20da168c2d102e2) (w 0xb4418383cf0732 0x1bfa0b8c171037a 0x2a2466142d1840a 0x5c40bd830789be))) (q (q (w 0x29fc3d141718c8a 0x133c48988c3117e 0x337c5d18cc301da 0x137c55089190ffa) (w 0x8bc0b883e702f6 0x25220b8c6451b46 0x2a8460c430d89be 0xcbe201831782e2)) (q (w 0xf21a4c56b07fd 0xf61978645062e 0xc5e322817112d9 0x1c040ef82b70145) (w 0x3fc035807106a6 0x307450e878d0f5a 0x8142c482db1532 0x28e39985c503a6)))))) (q (q (q (q (q (w 0x330c42d861d0619 0x22cc322817b0e5a 0x3b20efc1710222 0x8bc1d883170146) (w 0x191444d88f7007a 0x5c40ef81111166 0x18e201ec17112de 0x1e3442140a396d2)) (q (w 0x26f41a64171906e 0x357c01e41df83a6 0xade2e7860a807b 0x3b2123c24701d9) (w 0x1ec4524430d93fa 0x166c75685e50f02 0x249c3108b4a862f 0xd360938328865f))) (q (q (w 0xa121a7c1190fdd 0x13742a343558596 0x684709885c86cf 0x1494109847886db) (w 0x15c441986e7004e 0x21821b7c1e705ce 0x20aa1bdc8250daa 0x25c0f943858d2a)) (q (w 0x152432586910b0a 0x209c17381ad1056 0x18ec56240978756 0x208404b881f070a) (w 0x5045fc85fb024a 0x67440640978756 0x2cfa04bc097101e 0x2c442081f38232)))) (q (q (q (w 0x7cc42e4385907e 0xe140ce885b0162 0x784125887f0b0a 0x1fc0cc82e7058a) (w 0x216c28687828163 0x1ef433e85fb10be 0xdec42e885906de 0x39c1a782b9033a)) (q (w 0x1b5405887ef0216 0x1a3428e41f3812e 0x2af46d6424b83ce 0x1fe03f843f05a6) (w 0x1fc06c867d0495 0x1fbc191810b03e6 0xb9c058876f069e 0x1fe04b82b90daa))) (q (q (w 0x51c34681190a39 0x3640f3867d00fa 0x68c42c40b18332 0x18ec28e41f38f7e) (w 0x52c26e85b30a92 0x2c40f9810b01a6 0x2c615c86d50332 0x2c40d4819d0fe1)) (q (w 0x1fe04b86d500fe 0x217442d81ad10c5 0x2c1c6b284e309ce 0x1fcc44a822500b2) (w 0x443140b18daa 0x138c273858b10b6 0x21643de888d10be 0x46408a810b10ba))))) (q (q (q (q (w 0x6741bd87f10162 0x25c36a81990352 0x20ba058c07f01da 0x9a447541f38daa) (w 0x9a60858e968497 0x9a4446813f1001 0x1e4a09fc99902a2 0x4fc0d68803111a)) (q (w 0x45408c871b0496 0x139c28e413f8216 0x68c09f84e30497 0x4640cc80b103e6) (w 0x359412541f3812e 0x164583814701ba 0x1fcc44a8225009a 0x25c03f80b103e6))) (q (q (w 0xeac0a040598332 0x1640d381a1105e 0x25e49b84d280ff 0x14441d081690141) (w 0x7b4346851d0a2e 0x2c140c940a184b2 0x2c0c41f40b184ba 0x2c435e80a110d2)) (q (w 0x21041d588450a02 0x48408d8e4f002e 0x39c279882f024a 0x1640d081a700fe) (w 0x1fe72d80598332 0x2860d3819d101d 0x28605084211019 0x68c28e84e3027d)))) (q (q (q (w 0x1646d18199033a 0x2232058c07f0142 0x6b43f8885b09c6 0x218c42e88590352) (w 0x2605081990012 0x284251810b0162 0x1646d182e7061e 0x46405040b180fe)) (q (w 0x28203fc07f0162 0x22050c0591cb6 0x18ec26e851d033a 0x10bc2d9814b01a2) (w 0x128c36a8da3061e 0x16403f80a105ce 0x67442c40098332 0x2c606c80d3002e))) (q (q (w 0x2c40048b6b02cd 0x1b5425187ef04b2 0xb9c02c807f0142 0x20240d688008013) (w 0x1fe0d480599006 0x28643181a11055 0x2c642481a71055 0x292a08dcdc11959)) (q (w 0x20da090cbab062e 0x14446c4412582e6 0x5062d48988827f 0x51e4ae800b0f29) (w 0x33ca0b3c1010f21 0x59c3c9879107b6 0x3b40a0876a82cf 0xf6c1f085990b26))))))) (q (q (q (q (q (q (w 0x68e08984d28327 0x1edc6ba81a7002d 0x134c5a380e709ba 0x111458883df07ba) (w 0x64c0b3843f0876 0x64e3c881470f1e 0x61a0a0c1411149 0x20f40a0876b0ef2)) (q (w 0x1e241ed83e10326 0x10ec3c8844502ce 0x543e54141887e 0x64e080815c830f) (w 0xe9a0f6c63b0e1d 0x137409b41f38872 0x92e1738b52826f 0x171a12ec49f1061))) (q (q (w 0x1b6c1f342698b62 0xb1655b89a28573 0xf9a1a7c5870a7d 0x19fc101436f94ee) (w 0x28e31e80a28407 0x18643cf8465022d 0xb1c07641178c4a 0x78e0f180ec858f)) (q (w 0x3b20f0c1e101d9 0x16a4076437b8b56 0xe3e2d180ec870b 0x3b2169c2d301d9) (w 0x1f407642bb8576 0x1ee03d80ec80fb 0x3b20f3c1e701d9 0x85407642138426)))) (q (q (q (w 0x85e10b80ec842b 0x3b210dc21b01d9 0x7ac07641e583ca 0x86610c80ec83d7) (w 0x3b2121c24301d9 0x92407642418482 0x3b612280ec8493 0x892111c2290445)) (q (w 0x8a40fa42258452 0x216114808483eb 0x1282083c63b020d 0x111458881410016) (w 0x59c3c8843b087e 0x8a646c879482cf 0x5041ef83e102ce 0x51c3c841678f22))) (q (q (w 0x3ec1708e2e828f 0x3ee1c1831b062a 0x18c07d870d10b1 0x814118823300d6) (w 0x158c0e583d30ec6 0x191c3e987010e56 0x1e5c1c281470f1e 0x16142d388eb0562)) (q (w 0xf841ed85cb0ab6 0x59c0a087910ae2 0xf7c0a083e10452 0x94c3db40638f22) (w 0x1f4c36780e704e2 0xf7426988eb0c8e 0xe142d384bd07be 0x4a426940fb8b0a))))) (q (q (q (q (w 0x3ec26e83df07ba 0x1a5403140fb968e 0x158c2e789d48283 0x51e3db8aeb0396) (w 0x169c0b3c14111d5 0x18c69880168453 0x8bc0a342458f2a 0x8a43c782450c7e)) (q (w 0xe141ed83e10f2a 0x1f4c358870101f6 0x16142cd87970c8e 0xf7424585a711d6) (w 0x29ca07dc0fb07be 0x18fc6cb86890716 0x72c13182890ac2 0x1d8c1028aeb121e))) (q (q (w 0x1cac03983db07c2 0x27a43e986b10e02 0x51e03186470f8e 0x1edc0a3848b0f29) (w 0x216407d83df07ba 0x21641ef83dd0346 0x15820a3ca850f2e 0x5a0d1c63f03d2)) (q (w 0x1e5416d88e706c2 0xf840a381a30916 0xf7c1ee806307b6 0x1e5a0a3c85901f6) (w 0xf742c682299d5a 0x1c8c4754147828e 0x51e07d8147048b 0x134c26584dd0251)))) (q (q (q (w 0x1a5447542639a42 0x3ec31f80631b36 0x2bac125879484e3 0x8cc0fd8b490f2e) (w 0x15840e5834307ba 0x3ec1ed83e10c7e 0x1e3c11787b700e6 0x29ec475427184e2)) (q (w 0x1f3c75686ef0f2e 0x3ec1ee82710dfa 0xa2613e81f484e3 0xac631886b50ac2) (w 0x5e41ef83dd04c5 0x140c2028e4885c3 0x385c1198dd50a12 0x72c3c48c451c52))) (q (q (w 0x183c2af86f1090e 0x1d8c13082cb0b9e 0x1cc21f844507a6 0x1d5c3e986b10e02) (w 0xac44758a7b0fa2 0xb8403183e107b6 0xb8607d8271028e 0x1edc18ac4dd168d)) (q (w 0xa242ad42e185c2 0xb8451c42898ac2 0x9c415888eb00c6 0x8a41f083db01f6) (w 0x7944fc422987ba 0xf7c1ee83db04c6 0x51e0a3817901f6 0x51e0a385990451)))))) (q (q (q (q (q (w 0x28e207dc0fb0489 0x51c07d4229845e 0x2dc40880aa81f7 0x5242ef85ed037e) (w 0x1a54307860d0f1e 0x10fc21d80630cd2 0x18f42b040ab892a 0x19c41964147870a)) (q (w 0x2dcc707820705ee 0x1e542e287650f26 0x299c227886b1c52 0x18c3b183d303a6) (w 0x5fa103c53d0f36 0xce41bc417f8732 0x9340de83d1079e 0x51c0f286950f1e))) (q (q (w 0x18c33483e107b6 0x18c1268a38828f 0x37641cc8794848b 0xe7c42c426386fa) (w 0x2a6c3c9426384c6 0x1e3c0de83cf04c6 0xf742c982450282 0x2d1a0a3c1470ed6)) (q (w 0x18a122c79309b2 0x7442df42639472 0xbfc17c85c904e3 0x1ac44f4801706c2) (w 0x1e5c3e987c7080e 0x18f4144859b0c8e 0xf841ed876307a6 0x9140a3859900c6)))) (q (q (q (w 0x1e5419d8796848b 0x1c043588a7f040e 0x166432387d30f92 0x6f4122876b028e) (w 0x88a103c9e904c6 0x81c6a842458536 0x227a0a3c1470b32 0x51c114420785ce)) (q (w 0xe140d1414780c6 0x10fc18a85508347 0x51e0a3843b088a 0x8a60a3831111d5) (w 0x98e0a384e711d5 0x98c0a3865111d5 0x23ac131871a85c3 0x1c1400b4263828e))) (q (q (w 0x18c6af878907d2 0x169c3b5822904c6 0x51e0a388eb05c2 0x1daa114c5a70561) (w 0x1daa131c77901f6 0x3ec32382b18b26 0xbde1f0855c85c3 0xc5623b854b1329)) (q (w 0x1e6c18a83e90a99 0xac417087c9033e 0x3ee07d876b00c6 0x23ac13182c91b31) (w 0x2f3c3c440fb81f6 0x86c194419f81f6 0xac61c782f684c7 0x1c620b3c19f02cd))))) (q (q (q (q (w 0xf6c2668b4b084a 0x1e2426a8497028e 0x125c2c7419f81f6 0x59c3c7819f09aa) (w 0x3ee0a380fb0f12 0x1e5c3ca82db0859 0xd844758b4b15ca 0x38400b871915b2)) (q (w 0x3860a383db00c6 0xb243b581d30c4d 0x23ac31986490b4e 0x1edc03180170d2a) (w 0x386070878f028e 0x1e540e983970619 0x1e520b3c68905fe 0x1edc1be83971ba6))) (q (q (w 0x67e07d8793028e 0xf3415488df0499 0x1edc2c981670696 0x67c3588701028e) (w 0x18042b141678e56 0x934165828903ea 0x158c2ff85788513 0xd2c17f81cb0ac2)) (q (w 0x1dac31e8289079a 0x1cac358819f02ce 0x1e3c0db83e107b6 0x38427088eb0282) (w 0xe7c61e8796833f 0x67c3e986470b1a 0x138447581410f1e 0xc5c3b5419f81c2)))) (q (q (q (w 0x191c2c685930f2e 0xccc00b428981f6 0x216414487d30d9e 0x1e4c0a0878f033e) (w 0x38427088eb01f6 0xbaa0cfc1470f6e 0x2b9433d876b0b82 0x1e5430981cb02ce)) (q (w 0x34c46c28bfb10b2 0x1b3c35887e10666 0x1e3c14487d30f92 0x14a400b83610d2a) (w 0x1384475819f0a02 0x51c3db83db01c2 0x38607d879300c6 0x39c0798bdd10b1))) (q (q (w 0x192c3b5861f0ec2 0x1e4c0a387b71a0e 0x1e5c070878901f6 0x1aec53e41679b46) (w 0x101c0b387951506 0x1edc07d8793049a 0x368c3cb82c9028e 0x1e5c2038a7c82cf)) (q (w 0xd6407d87931b46 0x67e03181470f6e 0x101c3b689b70899 0x389c29e83e91c56) (w 0x67c683876b0b12 0x368c3cb81670f1e 0x1e4c070878907a6 0x59e0a387b701f6)))))))) (q (q (q (q (q (q (q (w 0x1e2407d81ad0f25 0x1de43b540fb81c2 0x3ec47581670452 0xf841ed80e10f12) (w 0x1d845908a5481c3 0xb9c683876b07d2 0x1edc0708ad10f2a 0x368c3cb8407028e)) (q (w 0x3ec16486ee81f7 0xb2432540fb81c2 0x67e164865082cf 0x3ee07d8ad90f11) (w 0x23aa114c5750f1d 0x2b2c3c940fb81f6 0x23ac07d80e10a92 0x1a540ee878e81f7))) (q (q (w 0x3840a387b71842 0x2ba20eec0fb00c6 0x39c144c6910bca 0x3ea0eec37d03ba) (w 0xe7c14441418282 0x3c442c81410f1e 0x51c3db892f01ce 0x16345f5414183ba)) (q (w 0x77607d81470f6e 0x1e5c2f283dd0b05 0x5040fd83e103ba 0x18c34a82288283) (w 0x1e540eec0fb01c2 0x10ca0a0c1410453 0x9343df81bf0d46 0x1a543c7807300de)))) (q (q (q (w 0x51c3db80630282 0x5a0a0c0fb01c2 0x5e0a387b70336 0x50400b840910b1) (w 0x18c07d8a3901c2 0x1e4c0d680fa802f 0xac43cb4141802e 0xa2607d85990b0e)) (q (w 0x1ee2170c4071c09 0x101c4f4834f1c9a 0x11c417bc92915ee 0x26bc17089b70856) (w 0x1d5c4f483d3080e 0xac43cb853d0fa2 0x1edc14486470f8e 0x3ec00b8793028e))) (q (q (w 0x17940a4860a8563 0x19a404288570176 0x6fc24a8645028e 0x3ec03186950f1e) (w 0xf7c31687870156 0xf840a087890c76 0xac434a878f01c2 0x21607d80630ed6)) (q (w 0xe7c5f8836b172d 0x2143df8b0b10b2 0xf841ef862d0f0e 0x3840a087890c76) (w 0xa2432387d30d9e 0x8a407c876b0562 0x51c3db80170f26 0x3ec03186950f1e))))) (q (q (q (q (w 0x2b44542879680c7 0x18c0d181dd0f2a 0x1edc07080170f26 0x18e1ed83e1028e) (w 0x21610d838f01d9 0x2ae16381e501d9 0x3b61f185631745 0x15ec2c18223071d)) (q (w 0x5065a585e50c42 0x24520a4c1591091 0x232a0acc91b1b46 0x7766d18825007a) (w 0x97a111c2c70389 0x1842114c2c70576 0x2cca144c50d07d2 0x3c07d42b18436))) (q (q (w 0x2c5c20c80150026 0x3ee26d86450a62 0x157a170c4db175d 0x12c218ac5cd07ea) (w 0x934307432d892e 0x2d0434a88cb0667 0x12440f985cd164e 0xfd431e832d087a)) (q (w 0x16642c685850a2e 0x7ce21e81f28677 0x159440482d30c1d 0xbfc38f86cd0717) (w 0x124441588d106b2 0x1a0449083330737 0x72c0f486f10c42 0x164424883150b9a)))) (q (q (q (w 0x161419d81f3122e 0x145c31e843d0872 0x183a199c4e109c6 0x345a19dc24d070a) (w 0xcea1d0c40701e6 0x24a19dc4910b9a 0xb404943a7805e 0x18f41d385631a6a)) (q (w 0x24946538568805b 0x21242b185e10a76 0xb4165827b0c16 0xccc404849108d2) (w 0x245c271882b080e 0xfd431e832d120e 0xb62e684e10a2e 0xbcc19588130449))) (q (q (w 0xb5420e8425079a 0x18f42b186291a6a 0x24e0df895d09c6 0x7c04981f50839) (w 0x124c04784690122 0x22f42e6802d037e 0xcb4483833b15a2 0x20ac28b83f50c7a)) (q (w 0xb6270891709c6 0x10ac28384530039 0x24a43aa835b02ee 0x1b1c36589210db2) (w 0xc0409d884f0d92 0x101c474891b0892 0x11bc00e409380e6 0x5dc491842b0a0e)))))) (q (q (q (q (q (w 0x1b2c36c89290eaa 0x101c09d86c90d8e 0xbce340892106b6 0x11240fa8093106a) (w 0x246c1998545094a 0x1cc01688d111d2 0x241c48b84e31056 0x145c1fa863d065a)) (q (w 0xbac179409389c2 0x24405888490126 0x11240478469010e 0x246c1998545094a) (w 0xcb4483891711d2 0x234428b83f50c7a 0x138c4158073005a 0x173424980ad09c2))) (q (q (w 0x7041758e12810f 0x11a429a8d2104f6 0x22f404384910b9a 0x245c271882b15a2) (w 0xfd431e832d120e 0x21e270802d0a2e 0x7a4340839b1241 0x1bc42af86210396)) (q (w 0x10f421c85cd070a 0x145c1fa863d09c6 0xb6043802d09c2 0x12605d8049016d) (w 0x7d2016c1f30059 0x158c234827b005e 0x37ca017c4910b9a 0x454031408780fa)))) (q (q (q (w 0x380a047cde3029e 0x1dc03140938216 0xd3208ac08f015b 0x42403141f38432) (w 0x8941914109821e 0x81c4f087bb090a 0x18ec06e822f05ce 0x18546128692821f)) (q (w 0x27a41158be70bc2 0x2ad20fac205125a 0xfec3bf420787f6 0x23e6fb808e8457) (w 0x9ee06c81e70605 0x91a179c07d02a1 0x192a180c1c51302 0xae2196c63106f6))) (q (q (w 0x10d412442b9833a 0x97a199c329064e 0x1dbc17683290426 0x7a444042ed8d8a) (w 0x86c1c78248869b 0xcce19982468493 0xdee19184610485 0x17a1cdc76905fd)) (q (w 0x17e07b840d1502 0x185a1d3c47b15d9 0xf161cc82e711ae 0xdac1a282130495) (w 0x149422b81228497 0x19742e88db10d02 0x375453d41238ae2 0xf4e0f083348797))))) (q (q (q (q (w 0x7120f9c39903e5 0x854026825f03c2 0x17ac23e860c842b 0xf762bf864687b7) (w 0xf4e1e483d30605 0x1e626c80790999 0x1754142845b0c15 0xe3c10b86d6850b)) (q (w 0x1cac1028a0e87bf 0xf863e389e90fa6 0x3c0098015002d 0x2f3200bc51b0a26) (w 0x2f6c07e43fd94b6 0x10044ac88230956 0x250402080e709a6 0x261c4f483fd05b6))) (q (q (w 0x1f243e3872b0d62 0x242a020c6470fa6 0x40415f80411cae 0x75c47a404187e2) (w 0x2f442ee846881fb 0x27bc4ca83e307d2 0x174c343816304fe 0x34845fc83a304ba)) (q (w 0x1784390837d0082 0x13b430e816507e2 0xa9c26e8a090bda 0x5c32e8b4b131e) (w 0x10608082bf18b2 0x29ec3e483e107f9 0x20940a2884483af 0x75e1f881d71216)))) (q (q (q (w 0xa8c3bc89ef0bb9 0x9742e9868702c6 0x75c6908bf90746 0x137407e804110ae) (w 0x5944c784ed054e 0x2d2c2f085ed002e 0x19745048c5906fa 0x40415f86450e42)) (q (w 0x29a443a88728083 0xcfc31082290ab6 0x18dc2e589a51992 0x29429b41d7870a) (w 0x181c2fa860c814b 0xf7c15d85810a76 0x85e1c782170bd2 0x2e34594829d014d))) (q (q (w 0x2fa426e85e3035e 0x2c0b541af881e 0xfc41e3416b918a 0x8e432e8b4b02ca) (w 0x40415f8c59002e 0x8a2020c04102d6 0x8e6302860b10ae 0x132a153c7c514d1)) (q (w 0x32ac25d42bb874e 0x146424b8baf128e 0xf1e26a87c319e6 0x10608082bf0082) (w 0x247c2978baf1811 0xb1c30743fd89ba 0x21921ffc3850b9e 0x34844ea88bf15c2))))))) (q (q (q (q (q (q (w 0x1a5429a819907fe 0x6ac43344038082 0x2c4c405849d00de 0x10262438491092a) (w 0x14d40cc8bf70805 0x100c72b89128807 0x1022201c0410d2a 0x20b43238403091a)) (q (w 0x1a5407e8b4107fa 0x2ebc3d043fd8082 0x100e26e891f0a5e 0x275445680f110a9) (w 0x4d45fb83ff1a42 0x1f4c36785350332 0x19d425344098c8e 0x1f244c3879b1852))) (q (q (w 0x102451888c90c8e 0x20642c6804111a6 0x1bc06288388813 0x206420484950ff6) (w 0x2314465858d0806 0x2d046d740c587fa 0x1404020869501fa 0x16346d740fd818a)) (q (w 0x123426143fd9196 0x10260c688848807 0x2314062850107f9 0x1a545b740c581fa) (w 0x10432280c50532 0xfec28783a6818b 0x28341d78ab5052e 0x1d9403c813d01fb)))) (q (q (q (w 0x1a2c332818b092e 0x35d4416407988fe 0x39c1db8b4100f2 0x2c5c59a8d610332) (w 0x125c2048a9b175e 0x1e602080c509aa 0x1d9409e80fd00c5 0x2ebc24b818d03ee)) (q (w 0x2c5c59a8d610316 0x11fc345866509aa 0x35d440c40fd9536 0x1a54465858d01fa) (w 0x2c5c073819900f2 0x135459a8409076e 0x1e60628041092e 0x124421184991a1d))) (q (q (w 0x3f65d7852f090e 0x22fc15482b71a41 0xdf44328dd9077e 0x35842f581a913ee) (w 0x1fa45898bdf091a 0x202c07e85110a2e 0x246420384e30bc6 0x1f443ab87d30e8e)) (q (w 0x1a5402782bf0c8e 0x31431e804100f2 0x28840c484c4809f 0x215c3dc88650dea) (w 0x1234221834f13ee 0x144428b8b1308d6 0x138c3228a3d01fa 0x1d5c4948407018a))))) (q (q (q (q (w 0x253c2f0853d0fa2 0x1f1c4f4804f1226 0x1e415f8b410c8e 0x13e02086951232) (w 0x1a2412c8d211159 0x12d43ac893b0d62 0x198c24c84ff01fa 0x2ebc2978491119e)) (q (w 0x343d484b281fb 0x18f41a381631276 0x198c27f836101fa 0x1244467849909ca) (w 0x14cc29788390362 0x10446984e3175e 0x1f441f18d8c801b 0x1884628807104e6))) (q (q (w 0x348434583ff056e 0x3f651e8dd9115a 0xe140f482a30605 0x222408788ac82c7) (w 0x3f406e816314f6 0x163403c82bf080e 0xdf42f187fb1196 0x138c02089f710aa)) (q (w 0x148423640fd818a 0x1f944f484c70f3a 0x194c2e0867b0fbe 0xe8c34582390c4a) (w 0x19141b08dd9115a 0xdf42c6812f019a 0x43e46588c90a7a 0x3741a482e70f75)))) (q (q (q (w 0x215407e810f0e6a 0x20e44fb8937147a 0x11ac2468d610bd6 0x3428084c90a2e) (w 0x10446980c509c6 0x163403c82bf080e 0xfca006c04f1196 0x1ed40338c130e9a)) (q (w 0x14d41ff81990582 0x10aa027c545080e 0x19e24384951d4a 0x1ed4225894b17bd) (w 0x19c1ff80730582 0x1b3c3ab88bf1a42 0x191c3e987d10afe 0xafc20380c5094a))) (q (q (w 0x10434a891900f2 0xf7415f40678a8a 0x10434a891900f2 0xbac6b0894681fb) (w 0x43e20d83ab1c26 0x354c2f08e5910c9 0x1b3c4f489b7129e 0x191c29e87d30f8e)) (q (w 0x1e415f80671226 0x3f445f891911da 0x2d0427d86950082 0xafc00680410d2a) (w 0x1bc3fd406780f2 0x13c24384950856 0x1b3c3ab88ad1a42 0x191c3e987d10afe)))))) (q (q (q (q (q (w 0x206446080c5094a 0x1e415f8407001a 0x13e03388cb0b1a 0x3f62c683dd1159) (w 0x20e41d5817310a9 0x31402784c91ac2 0x232c40c80fd0b1a 0x19c03c82bf001a)) (q (w 0x10ac22982f6809f 0x24a44db8757135e 0x163420387c70fa2 0x232432380c58a7a) (w 0xc3c2c688c1009e 0x19c465881901fa 0x3603c82bf001a 0x166c2f388db1625))) (q (q (w 0x15ec12d8a44809f 0x17941c782170452 0x23f2033c6650c42 0x51442540798ef2) (w 0x1e42fd80410d2a 0x2d2c5d18bb300ce 0xa642f2804f1226 0x1a540068b6b11fa)) (q (w 0xa6c39740678082 0x7fc027841708f6 0x2dac2cd8b5f1d5a 0x13e2f286911696) (w 0x308407c80f31cb9 0xafc500838f00e6 0x138c26a8199105a 0x145c248852f0a6a)))) (q (q (q (w 0x19c2f28b6b1626 0x3434a8b4b0c42 0x135427b40798082 0x18543f48e2281fb) (w 0x8b430585c10a9e 0x17940e987311016 0x12344898b4b0cca 0x1e6c3e986b10e02)) (q (w 0x110c1c786470f92 0x1040068079009e 0x261445f41458d2a 0x1cc6a988651cb6) (w 0x1f4c36781450bf6 0xe3c07e82bf0c8e 0x13c03380790886 0x2ecc020800d0d2a))) (q (q (w 0x1a540068041009e 0x19e2cd88da809f 0x20640cc859917ed 0x26a4297853509ba) (w 0x34248804f16de 0x2c6c54f40798c8a 0x1dcc11a875503f6 0x1fec03884af1862)) (q (w 0x118c30582a9045a 0x28c446480790a02 0x2dac467849100ce 0x26a42cc85e5118a) (w 0x13c5a586650c42 0xd040a04079801a 0x2fa4269829b00a2 0x1e420781af0b06))))) (q (q (q (q (w 0x2d2c49b86910c42 0x3432285e516de 0x396c42a4079809e 0x308407c80f3115a) (w 0x66440c82bf00e6 0x14bc29a84e309aa 0x2dac26488cf0922 0x344d4859900f2)) (q (w 0x28ec14a4145809e 0x41a0b1c5e5184e 0xebc53f848501ba 0x19942f28691115a) (w 0x26a42cc86470fa6 0x2d2c0b1859b1192 0x12344fb804f001a 0x1e42718041028a))) (q (q (w 0x12dc2f98be88313 0x8841d48413014e 0x178c3fd80710312 0x1a4449b84e313ee) (w 0x2d2c31085e5147a 0x191c3e88757091a 0x1e40a289a90b32 0x22b2053c04f001a)) (q (w 0x27cc42a8e5b130a 0x20e4053881900e6 0xafc32387d30d9e 0x26a42cc814501fa) (w 0x3603c804f001a 0x2552027c0270101 0xd2c1e6819915c2 0x20b445f82db11ce)))) (q (q (q (w 0x1e600683b10082 0x29e1e08c991111 0x21920a2c6770d11 0x46e41688bf0236) (w 0x3b647e80ed1329 0xbaa0c4c1bf0d39 0x6be2ed81f107f2 0x223c2f781170d15)) (q (w 0x2a6c204818d08fe 0x1a4208bc49709aa 0x125c26a8a9b1882 0x346dd807883e3) (w 0x4dc48f845c80f3 0x46c07384dd16b2 0x1e41be839f1282 0x22fc32387d30e56))) (q (q (w 0x93402082991682 0x4c0704079801a 0x1f2208dc00f002a 0x208c323853d1af2) (w 0x22da0fbc825102e 0x210a10bc8b31cae 0x1ac4698883f1c56 0x85c32387d30f92)) (q (w 0x1a3c331811b0676 0x8fc6b08079001a 0x247c08d4239801a 0x34c4406423f86ce) (w 0x205c32387d30d62 0x8e419a857d00f2 0x1f2214ac00d047e 0x173c323855f14c2))))))))) (q (q (q (q (q (q (q (q (w 0x22cc10b838503ca 0x2fcc0a2885a842f 0x1f2439586b1130e 0x85c16d86470fa6) (w 0xe7c1be8079052a 0x3411c83350afa 0x191c33680be828b 0x2fe40f81f71046)) (q (w 0x2fcc42d8e5510bd 0xb6c32387d30e56 0x4dc19d80bf042e 0xe7c1be8079028a) (w 0x3411c83350afa 0x6b46ec885a80f3 0x8fa05fc2bf01ea 0x1e405f4137826e))) (q (q (w 0xdf419a839f0afa 0xf2a03cc00d0472 0x22cc45c88370a1a 0x29a0a2c041117e) (w 0x1a442f0868f0c46 0x24646988844814f 0x379c1be80a683ef 0x1f4c39586b103ee)) (q (w 0x166402081450c8e 0x101c444414580f2 0x15cc07a82178c8e 0x1e42cc8145057e) (w 0x5166a2897480f3 0x89c12086c30101 0xdac0c483031556 0x8bc19a839d03c2)))) (q (q (q (w 0x51403c800d049a 0x8e60068079049a 0x17ac30682b710ad 0x39c04b423f891a) (w 0xf8418d84010bc2 0x1f4c39582051112 0x66c1c483cc812f 0x2fdc165836b0332)) (q (w 0x8bc40b88370e72 0x3411c859900f2 0xd141c38bf6852b 0x29c33288250f0e) (w 0x8bc3238d450d1e 0x2112053c599001a 0x25c43088250dda 0x191c053837d073e))) (q (q (w 0x8bc11c8599052a 0x359a04bc00d00f2 0x6b440f84070b1a 0x25c15f857301ea) (w 0x1e60068079045e 0x8f415b88ab022d 0x2c742f583670786 0x10245f08335073e)) (q (w 0x2a6c0f883b7031a 0x3424b84d5166a 0x2c5c08d409780f2 0x8bc0de8b81027e) (w 0x361461d40a789c6 0x7ec07380f30c2a 0x17845ab8d170ab2 0x1444295869105e2))))) (q (q (q (q (w 0x22dc19d811b0932 0x205c45c80c5080e 0x1ac46b08005117e 0x191c3e389e90fa6) (w 0x3403c80a7057e 0x3a8a07ac0970082 0x101c18989431802 0x34126857f05b6)) (q (w 0x1f4c358872b0f8e 0x1040fb86910bc2 0x191c07a87d30d62 0x1e40538097057e) (w 0x356c40240f5801a 0x6144df806f0332 0xd842c6882501f2 0xb6c08d85110542))) (q (q (w 0x2d041f88a4b0676 0x25c15f8d6101ea 0x1040068079014e 0x374c092838881eb) (w 0x191c3e9872b1b6a 0x341be8097057e 0x20140378dea824b 0x1b342c6882510c2)) (q (w 0xffc4a084950e52 0x49409083f1140a 0x3d41be8335073e 0xafc0068079014e) (w 0x9340a240f5812e 0x2ef2090c00d01ea 0x4fe203806f1a2e 0x205c45c87f91356)))) (q (q (q (w 0x85610a8242828b 0x25604a8ad70d15 0x1a9c1f680650851 0x1484291803f086e) (w 0x345c68687ab0e9e 0x208c203853d129e 0x2094407880d0fda 0x16145028d75104e)) (q (w 0x25422482850bc2 0xec0a28215070a 0x37c03182d90c4a 0xf4c0f683050332) (w 0xdac0f086a30312 0x48419a8393073e 0x93405380f50c76 0xafc03c8005001a))) (q (q (w 0x119c08d403f812e 0x19627181bd1702 0x13ac00e8925106d 0x345a04ac8bb000a) (w 0x46c28b85791356 0x112c2438453012a 0x1cc20387b50856 0x1440b88b9018a)) (q (w 0x24a43e986cf094a 0x191c3e887570f8e 0xafc006807900ca 0x25604b803f0b32) (w 0x7da061c0c31049 0x1a442f080c30bee 0x27a43e986b10082 0x358403286470f8e)))))) (q (q (q (q (q (w 0x272061c599001a 0x30c04a409d81c6 0x25c15f80791ac2 0x8fc0324095807e) (w 0x25419a81250596 0x166403c800d0c8a 0x144420a4095807e 0x2c2c681801c8187)) (q (w 0x145c2bc88531356 0x121c22980c3041e 0x1d5c3da82c10896 0x1f4406286cf1252) (w 0x29ec20387d30f8e 0x1445d88171172 0xfc2cc8079094a 0xafc0068095045e))) (q (q (w 0x85c412401d812e 0x34ec1e040c38b32 0x6642fe40e381f2 0x14446108d450d22) (w 0x16640718b2b00e6 0x8bc06180f91ac2 0x66c42240f5801a 0x38c43080731842)) (q (w 0x3d428b84910af2 0x358400e80c301f2 0x8bc01f859900f2 0x25c15f800d012a) (w 0x38e1028b3080f3 0x211207ac5110a69 0x38c430807313e6 0x740618a05183e)))) (q (q (q (w 0xcd41cf82cb047e 0x254117807906fa 0x25c15f803f0b32 0x18a00ec00d0c8a) (w 0x3e00a8013001e 0x309c55d8013891a 0x17945b5838f049a 0xfe61e801c802b)) (q (w 0x5042c1805509a5 0x2d2c31085e5126e 0x12442ea860a80f3 0x103c04bc00f012b) (w 0x15f416580bf00f2 0xdf419a839f073a 0x17945b5800d007e 0x18941824079803a))) (q (q (w 0x2fe3058b4b04fa 0xb2c2f2848d14da 0xcd4165809706d6 0x2dac0068079007e) (w 0x1ba201fc01d0bca 0x26ac610407989c6 0x6fc3958a0b1b6a 0x191c1e887d30332)) (q (w 0xafc2c285df00f2 0x3f4613860b056e 0x2dac020811b091a 0xb2c1cf80150bca) (w 0x7401f8c3d066a 0xdac05f403f801a 0x3c01f848d14da 0x30f419a82cb012a))))) (q (q (q (q (w 0x3400e8b6b0bca 0x1f1c0738d16803b 0xb2c628840717ae 0xafc2b98813049a) (w 0x6f45ac817f079e 0x358400784910082 0x3400e8a650732 0x1c4c28681c8807f)) (q (w 0x207c4128823101a 0x7ec23483e31aea 0xc8c07380ed0a52 0x9e413f85e10812) (w 0x188c3128ae90baa 0x2b940f98d210d22 0x150c1f8803f0922 0x3584007833b0c6a))) (q (q (w 0x3400e8a650732 0x1060cc80410c8a 0x6b442d8173103d 0x6dc02082bf0a3a) (w 0xcec1e483cf07e2 0xe646b0800f0c8a 0xfc006801d14ca 0x49c02b84d28083)) (q (w 0x183c42b81af01c2 0x188c3128d210baa 0x3c2488ae504ba 0x15e53283991ac2) (w 0x39c0fd899115c9 0x182c2f08d170ade 0x3144f488f30b9a 0x101c46a881f0f8e)))) (q (q (q (w 0xafc2b981ad18a2 0x1914020859900ae 0x35840078491061e 0x3400e8a650732) (w 0xb2c690403f807e 0x3400e803f0083 0x182c2e68856807f 0xd143c385ed1576)) (q (w 0x1e61e283650496 0x10dc214805d0d4d 0x1484291874f0046 0x2d5c50d8d170f4e) (w 0x1fb44e88823080e 0x3344138825101a 0xf8c09580bd1aea 0x11a4073805503f6))) (q (q (w 0x175413f83251666 0x1a4439c86250bc2 0x12442bc844915ca 0xafc5328d61001e) (w 0x340df81990732 0x3c28b80650676 0x3453283991ac2 0xcec1e483cf07e2)) (q (w 0x124403c803f03e2 0x19145328d61001e 0x8e006801d0732 0x186428b83f5005d) (w 0x215c307402f8c42 0x2b9439c802f0baa 0x3584007849100f2 0xfc0118a650732))))))) (q (q (q (q (q (q (w 0x3584007849100f2 0x741cc864514ca 0x3400e8041001a 0x3400e8399187a) (w 0x765c0800e801b 0x14c45c48b17001d 0xbe26a81b70047 0x6f404980870229)) (q (w 0xfdc00e403f89c6 0xaba00ec4d5162e 0x1f407040418b9e 0x9f40e2405580ee) (w 0xbbc02a405d84ee 0x21e0f0864280cb 0x24e08580d30b65 0x25e10c81271129))) (q (q (w 0x21e2b88371010d 0x188c0af8cbf0995 0x275205ec68f0d22 0x3a05fc38506d2) (w 0x316400b40c383b2 0x165400740c5931e 0x34ec18940d39ac2 0x173c18e40e186fa)) (q (w 0x3b64c3821081c7 0x359208ac1e10445 0x118412040a5814a 0x4644f6411b8642) (w 0x8a4124411989ba 0xc8c08583a300aa 0xe3c10d893317da 0x124400741218bca)))) (q (q (q (w 0x2d2c3108163124e 0xcbc007412596d6 0x3a095c5e5181e 0x50662c8123181e) (w 0xd412f82e90611 0xeec0f4863f07be 0xac20a2c38f0a82 0x2aec095415f85ce)) (q (w 0x4ae12685e5071e 0x102c644822904b5 0x2dac1c785e5154e 0x188c20081f482e7) (w 0x2a7407384cd09a2 0x6de14e8224835f 0x188c3318bf5001d 0x7d61748a568393))) (q (q (w 0x6da052c4dd0149 0x8bc40b41b780a2 0x2d7c12241f7915a 0x1f0c06141ff83fe) (w 0x8bc41140c398b2 0x5042f68524841f 0x83c46440338066 0x2dac033800e8283)) (q (w 0xb2c02b40678bca 0x3c24880791a42 0x15e53283991ac2 0x31644e38515001d) (w 0x440b440799956 0x8f44554011832e 0x143c1408a0d1d4e 0x8a41ed83a7070a))))) (q (q (q (q (w 0x2ebc0c5868b0cca 0x10241db81f10bd6 0x135459a8079092e 0x49203cc01d1536) (w 0x1ec05a4169871e 0xffc0e088ab011a 0xeac1cc87650452 0x2cd403c83a30ede)) (q (w 0x14c0f883b7003a 0x5a454d818d163a 0x81a03cc4d5092e 0x36c0a3407b8c7a) (w 0x136406e8cec811b 0x337205ac63b092e 0xe1451640db870a 0xbfc48883e30396))) (q (q (w 0x51e4e48e2b179a 0x173c0f2841f0abd 0x1d2c0074197858e 0x136c0f8c2e10832) (w 0x136c28081f0840f 0x12440e48b4a83e3 0x7265d7852f0812 0x1b2448889c901d9)) (q (w 0x143462487791242 0x20ac05884d511f6 0x3a076c1f11092 0x7660ec87c3175e) (w 0x143447d84970391 0x212407681d91242 0x23ea076c50103e2 0x248428681c980f2)))) (q (q (q (w 0x14040f8884903b2 0x1fac34b41d981da 0x1a4727886301d2 0xdc2b2813b1012) (w 0x143449081470d92 0x3b40ec84d511f6 0x20ac058835711d2 0xde28081f11092)) (q (w 0x12440078b6b02c1 0x1374076c52f175e 0x3b201bc501006e 0x212428688fb09aa) (w 0x234411d89210a02 0x24e440f4037806e 0x1404103803683b3 0x36e06d8910806f))) (q (q (w 0x3a40c082b30165 0x55c03680890262 0x2714375853880db 0x6fc26a87c107ee) (w 0xd8460586888113 0x122c2bb8c528167 0x18ac0db832a81d3 0xef2029c0530916)) (q (w 0x4c641588bd01e2 0x23ea0c0c0f10165 0xdc6c280790e76 0xb6c468823b1242) (w 0xa9462141b79092 0x9fc1408049016e 0x1c241e78397003e 0x293200fc495037e)))))) (q (q (q (q (q (w 0x2444024c13314f2 0x2ba447d833b01ce 0x7cc1cc807901a6 0x202413781a502d2) (w 0x6dc45e8849003e 0x2344126882b006e 0x6640c08848816f 0x20ac017801d10c6)) (q (w 0x606468823b1242 0x23ec0988d4310c5 0x234401b88bd0302 0x4c641580b700e6) (w 0x5d40bb80af00d9 0x1c7c35c86cd0d5e 0x74c0ef8bfb0e3a 0x15a036c36100e6))) (q (q (w 0x212403689110662 0x22443181991012 0x246c01b802f003a 0x8ec490882b11d2) (w 0xbe09880b711a2 0x3c074827908a9 0x2534067805304be 0x654409833d09f2)) (q (w 0x204429a86730322 0x218c24a82d5072e 0x39c0cc819b1012 0x1b241298c49124a) (w 0x234411d80370d5a 0x23ec3bc89110262 0x212405b882b005e 0x1b24246838a805f)))) (q (q (q (w 0x23ec0eb814706a2 0x20ac01785cb078e 0x16d44314053870a 0x65c69089d5117a) (w 0xe14029837500f2 0x21241ab83b11056 0x16246144053805e 0x21435b89170116)) (q (w 0x22f416f81cb0906 0x373c17f817705a6 0x9bc034806f0766 0x1ac436f8b2300b6) (w 0xfa43bb87731796 0xd5c41588e9149a 0x2c402989110392 0x14e01780371092))) (q (q (w 0x23ec02bca8d1891 0x704166823e80db 0x3f445e83ab0ede 0x145c4e280b301a6) (w 0x2cd4076801d01ce 0x1b426a83c71242 0xec401b88490162 0x20ac0298073005e)) (q (w 0x14e06a8054805f 0x90c0e28077044d 0x234409b802e80db 0x2260218862810b) (w 0x4ac3ba80671221 0x2c5c00e88fb010a 0x137407281bd1242 0x216424802f11a2))))) (q (q (q (q (w 0x22e01784dd0185 0x12b415483e901b5 0xdf40d48491050e 0x3b405e88090a3e) (w 0x27640458bd5123e 0x1e447d83b30e3e 0x13740428849006e 0x24b40d74037805e)) (q (w 0xdc2c883b30e2e 0x214424802f09ba 0x1d940174037922e 0x4642018e1880f3) (w 0x22f404580791aca 0xde01784dd006e 0x37fc45e407982d2 0xaf403882b51222))) (q (q (w 0x24dc40485850b36 0xdc2f28bd5024a 0xbc042835700f2 0x22447d402f9092) (w 0x1e60d38282806f 0x712042c1111165 0x23d2044c243097e 0x22da045c90b0ef2)) (q (w 0xba057c8b30ef2 0x694099402f9516 0x20f2059c80904de 0x23ba051c0a3005a) (w 0x2d44483402d805a 0x167c4b340b7805e 0xbc48380f30762 0x33e11d88d08187)))) (q (q (q (w 0x241c059c59f0165 0x271472740db805e 0x212441580db01cb 0x36e46889170fb2) (w 0xb6c03981851091 0x248400a882b117a 0x396c01789070202 0x24d206dc8d101b6)) (q (w 0x11cc6e98689049a 0x1e2c394871f12c2 0x20ac468891b117a 0x245a074c02f120e) (w 0x258418683911cb6 0x36c47d80e9072e 0xbc0bc88d1120e 0xc5c48840db9056))) (q (q (w 0x16ea088c1d301d3 0x18540e881cd13d2 0x2494171891d0d8e 0xd842c88073034a) (w 0x202433980e48233 0x246c47488490232 0x101c11d89211056 0x3960178907122e)) (q (w 0x14040d28aa31249 0x64429a880902a6 0x466415848d0ce6 0x25fc16e80a90329) (w 0x20ac40482e305b2 0xd8408c89c51c9e 0xc3403980e51092 0x5e44b0823b1242)))))))) (q (q (q (q (q (w 0x3e445e839701ce 0xbc483882b01b6 0x6cc2b640a991a2 0x1ddc30a87a70d62) (w 0x143427e8ac90d5a 0x2124072c3e706c2 0x101c4b0830d0b22 0x5e448d88e9122e)) (q (w 0x3e445e839701ee 0x2344483882b01b6 0x3de01780a911f6 0x3dc131877901d1) (w 0x22f41cb80a911f6 0x241c06d80e701f2 0x2a6468882b005e 0x212204ec92d0139))) (q (q (w 0x2a443180f303fa 0x234411d89211056 0x212206dc02f120e 0x36c45e801f0166) (w 0x2a443180f3122e 0x7e415802f120e 0x234400a88d1049a 0x7e00f88d08167)) (q (w 0x20241d086c71615 0x234448b801f05aa 0x241c054886301e6 0x7e059882b005e) (w 0x3cc1b081110735 0xbc48380a910c6 0x1cc468823b1242 0x212400f882b0166)))) (q (q (q (w 0x2a6017888a803f 0x17841ff894f1221 0x245c06986910922 0x27a40b98d210756) (w 0x241c4cd88bd0d8e 0xd64415802f0162 0x34a059c01f016e 0x2ec69083ab0122)) (q (w 0x16c0da849505a6 0x2cc492813b1012 0x241c424899b117a 0xd64415802f0162) (w 0x321a048c01f016e 0x17945a5838f0436 0x24443180c3122e 0x241c058899b117a))) (q (q (w 0x2dc1ac882b005e 0x87c1754091803e 0x384c3aa85cf122e 0x22f43658d211cb6) (w 0x266c09d89110396 0x2124058875b145e 0x2dc1ac802f120e 0x20ac0488073003e)) (q (w 0x245c02088fa8167 0x277427e89110396 0x3cc039875b145e 0x27445e8d21130e) (w 0x342c36386c91392 0x20ac431891b0122 0xbc483801f0166 0x198c41e401f816e))))) (q (q (q (w 0x7e00f88488083 0x1aac0b684f102b5 0x95438586d30d4a 0xc9c03283328123) (w 0x232032c38f0436 0x288c12f408d81aa 0x17b40b2866f0a86 0x9b454b85a50932)) (q (w 0x276655865d1846 0x2741338c590b49 0x244204ec4a50dba 0xe1428681030f06) (w 0x245c03688fb10c6 0x9e400a80a71376 0x241c424881306f2 0x8ec49088bd005e))) (q (q (w 0x9347538dbb0672 0x1e92036c8d1003e 0x138c4fb8b811712 0x2de00f80b38362) (w 0x1c9449089c91b2d 0x2dc43183e50202 0x22f4036802f120e 0x89c285855e80db)) (w 0xe1405581e50b9e 0x365c4e68e268157 0xb787ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,563009332753899549),(2,1491011),(3,972878135497531540),(4,100609676443681),(5,16980123703),(6,121),(7,14631420108),(8,65893467769502251583914119),(9,14631444684),(10,15503728680),(11,139103053734094),(14,14430150816),(15,136349643374645),(17,14497259680),(18,139103523487799),(20,16979255381),(22,1031441426414731384),(23,14429388853),(24,14228693133),(25,16980418612),(26,73753035317191154599231637),(27,614082339675143057009929535541),(28,103064763508823717417771046),(30,16711688345),(31,959372835784171560),(32,1130539859737935992),(33,614076595801589187450920935455),(34,1031427681042202664),(35,124824173590529663033212935),(36,30528771529002511409266696),(39,684629066641383558),(41,7859002108066067292200),(42,689131016530862120),(43,414377897713991705),(44,1117010369560313872),(46,1067480666646577192),(47,463918593126637575),(49,9798992004),(50,8523220004908327936040),(51,15504023758),(54,9150544427344179142696),(58,7895661374394757095449),(59,84121834545192),(60,3394583751266958254088),(61,8449581681490282053765),(62,84121834528808),(63,74961296977412846721966109),(65,454910293756289032),(66,1121512865716142134),(67,1139511322648936488),(68,70126183859674299409661992),(69,8486529211176512299049),(70,117108257235078),(71,7969952807179208827016),(72,38091568489028187230767936230059197234241937129476),(73,1098978924661202996),(74,130855642464429),(75,968374534258720808),(76,23958691925),(78,1139547059462267000),(79,66800826248541567678816308),(80,9150296712871999447073),(81,614087478532461352190758289510),(82,118209782161460),(83,14295769241),(84,139104864895029),(85,4665521249458472432581992655159336),(86,689131016531509288),(87,8412670160791740522537),(88,1116976278525190177),(89,1117009816247804024),(90,968391031631585332),(91,3726634162790517366837),(92,62871780364728738858016904),(94,126458334470334),(95,1031432077478101032),(96,74961370498663569405911081),(98,16980541655),(99,127008962437172),(100,11437229051169432920091),(101,9335151503865624060082),(102,548888),(103,139104864895040),(105,1671358),(107,117107988783156),(108,84122639835188),(110,117108257234996),(111,117107988668468),(112,124825428261896388948254775),(113,70126147101309533907353732),(114,144297005627726728850032801125157212233734),(117,14351864157159685283844),(118,14765719767),(122,120410819133600),(125,16711868576),(126,127008023158991),(128,2072663),(131,71939683422703414664134708),(132,87421443301508),(134,9150553418602596302968),(135,8707894644215846830239),(138,1044930230432989224),(139,1035946126090969140),(141,57733181580107307199561768),(142,9150553421901131186296),(144,1040432129504616488),(145,16980222004),(150,1603340847884836949),(159,3800421109945612812305),(160,1026875694917255192),(161,262463237633895815541051154436),(162,1040457422231470120),(164,703224900142545062039350673439),(172,8053940326),(174,139104932773974),(175,1040437629076013096),(176,126458535805143),(177,138004280434896),(179,16712106024),(181,139102448681024),(183,792353564936710433623025090592),(184,68915486796780443760140316),(189,117658012811350),(190,14362550358),(191,126456790745271),(195,119860929085644),(196,12953198644),(198,118761685926023),(199,1022575346974888866813080494109),(201,16980582614),(203,8560320691076750221352),(207,16711876648),(209,1031448572635545640),(214,8120885333),(220,16980295766),(221,117111746928773),(225,15237506058024618074182),(226,1044931881580167208),(227,14905446628856175190060),(236,954846692275626008),(237,10773132750418941878276),(238,136896043286552),(239,3726512548007251353608),(240,95118829191208),(241,95118829854760),(243,90718635196456),(244,125905154768936),(245,125905155432488),(246,959370085729984564),(247,125905692565556),(250,9003029041897000099892),(251,819690320177823768),(252,74961850249135622187843636),(255,1040457420823248937),(257,76473118375285377283366964),(261,463918594066366471),(262,262460819745340580137078677510),(265,100617059360808),(268,100616522227752),(269,127005875298344),(270,16913473660),(272,1040455772629557383),(274,1035923583015108649),(276,12483698728),(277,8449577176787116400692),(278,12483698833),(279,12953264180),(283,257511175503594338563137994769),(287,9150621002285498867753),(288,792724804889280552),(289,1044931881714614312),(291,1044926384022028328),(293,869298644212678696),(294,12953460776),(295,1098968479300739124),(296,1477237858758156356),(302,1035946125621125267),(303,12483674284),(306,93997819861729392307134505),(308,4021840609816753848364),(309,6752192925954107408407),(311,1116971880478351369),(312,487301963811353665401371977905545115148325),(313,9003042556542897758381),(317,846760851511083048),(324,37782916828106975261196317),(325,16644751446),(326,14362001472),(328,12013690932),(329,136904567357480),(332,138552828133500),(337,127557309030589),(339,1139538264443027620),(341,14905446628855839596585),(342,1860055372157902903),(348,31133049971387232722083869),(349,8707836098522014933168),(353,257517825444098403218844000273),(354,102767844941436704781172788),(355,11879686184),(356,16712015912),(359,1261055728781877273),(360,257522660963008507887502041096),(361,11879456808),(363,886422498856947899816890613830),(370,16778911943),(371,12282388532),(372,12550823988),(373,1130533264211607716),(374,100616857894952),(377,7969714099905478303784),(378,103669226418631032005124134),(381,3210048756535586398230),(384,70126183859667699789512744),(385,103365100077108),(386,1098981675118133300),(387,16711868569),(388,1098976176620339252),(389,9002857882567748780084),(390,106115624075304),(392,16711360552),(394,1044961021927202980),(396,3210116310531607797785),(399,18858418261),(406,16711983144),(409,8560113500202573299752),(411,126035017979635242799349786),(417,1044961022799355956),(418,106115557081140),(422,1031424929914322984),(426,8707732500884695056524),(430,1071984268623208631),(433,909375),(436,1044961020786090036),(437,106115557072948),(438,75565759756583886278369305),(439,3210116305033109938201),(441,8412679184485817065497),(442,138551351550005),(445,70124671231164953828556840),(448,1099008066954502308),(450,15638241320),(454,16912449656),(455,15638257704),(456,463918593126637590),(458,6247229765881876970832994345467908),(464,1860043276791570457),(466,12953321524),(467,129756265242800),(470,963857185367072791),(474,31133566489228495978668073),(475,134705611210967),(476,9150409306713055330424),(477,127008962355252),(491,136904768495799),(492,689132665597231156),(495,127008761045032),(499,8322211925),(503,824256599485046807),(511,125908041441320),(513,138552962351311),(516,1035946675981140174),(525,14698340511),(544,3210116310531607601177),(545,138554036224207),(547,16711360564),(552,106114684649631),(554,1044961021390094500),(559,8744747601617900642452),(560,12819341489),(570,138001595400244),(576,136899399024664),(588,117112150016204),(604,3800421139085556785177),(619,977398225181523992),(626,120410818682932),(634,136903559790678),(638,186922815889437),(642,963870386418819095),(647,1135037413527888044),(654,136353804877852),(658,139100905914420),(661,120960977617050),(673,15436906723),(676,16712114228),(682,139102516600884),(683,104465886683271),(684,13208364209916567371863),(690,153935990169617),(696,16980549684),(698,12953509940),(720,66498890031626630512935044),(730,292764215905869849),(731,118761551691981),(732,3210012724991399206937),(747,9002970472558433034292),(751,1135037413527748797),(753,14496768145),(755,127008962699471),(760,15503843518),(765,138546787024920),(772,1031441424602669108),(790,1099002567986733108),(796,981897982155620454),(797,16443416628),(799,16443547700),(800,134698496884788),(801,1098981675453677620),(810,4612068860133533720605),(821,463918596079779862),(844,1751936540138848260),(845,37782068115730203068801032),(850,1823994134176776196),(851,1842008532686258180),(852,1026867447841759260),(853,1878028534149201939),(854,27985150037),(856,3547445),(857,1751958533056086060),(862,11678351519),(864,106115154231348),(870,3514649),(871,3547417),(872,118211795796121),(879,3547421),(880,3726634162789846163481),(882,3252517),(883,1098981675117879348),(887,16712007732),(889,9187505487084369928276),(892,9224471041622993944754),(893,3449129),(894,3481897),(897,14352044320389790793794),(899,1783483730447679532),(902,16979845172),(906,1139547059529613432),(909,16711876660),(917,3547447),(923,9150553435095270719608),(924,1581228),(925,20737392725),(931,3547457),(937,3449161),(938,3481929),(939,3514697),(944,463926292795531286),(951,12819292332),(954,4612140928722553610269),(956,55531041890345),(958,1022570511271587882051303555076),(960,127008962691278),(962,9150337241971252297848),(965,1932092074602209302),(972,3800421109945612812296),(973,3416421),(975,1098976177224319028),(986,12101528030948404568089),(989,76171329511625752029855796),(990,1031424930250530868),(998,1031422181135917108),(1002,9150616450848994435111),(1003,139102718173332),(1005,26296534901074886576562205),(1006,614092010897345122198344368180),(1008,3416445),(1009,126037490032514844821200937),(1015,100616857894964),(1018,124805576818740),(1019,963875881762865213),(1034,160950945486616464427092983816),(1053,120411020517511),(1054,1117012568181407864),(1059,12282380460),(1064,1026939476591665204),(1067,1117020816129425449),(1078,118209782210612),(1079,9150409303414520447096),(1080,9150454360303662465054),(1085,13208364209366676987945),(1089,7969961801733610037300),(1091,11437373174605322534943),(1093,139104865665144),(1095,959376132037197876),(1096,9335183005420361007156),(1098,100616455241780),(1099,1139516270854783028),(1100,104465618534452),(1101,116556286443604),(1103,959370086669557812),(1105,1044961021926613044),(1108,117110606028852),(1131,106115154108468),(1137,9150611947249232846885),(1138,824256599485046934),(1141,1116972980930379896),(1167,126458535796889),(1169,188023401332823),(1172,3383639),(1174,3383607),(1176,2287643992258695602198),(1179,1949907),(1180,684615869078872088),(1181,102265185853589),(1186,120411020517526),(1187,1031444175731146949),(1195,88556251396616849887117316),(1197,125908309442644),(1200,1116981226327506974),(1201,121508518412443),(1204,136904834859108),(1209,106115624206369),(1211,3800484193329906098217),(1214,106114684592287),(1217,100617260621974),(1229,3210003715043231006745),(1230,1261043631469543441),(1237,819741999438700567),(1243,8376892688969767052951997208797193),(1250,1117014217918627960),(1258,1409183),(1260,3514709),(1262,3800421128087823130646),(1268,3383655),(1273,10330568511489306730504),(1275,118761215746201),(1282,711652309847171095),(1285,83572547723273),(1286,864796144030818462),(1288,11474370266437979136041),(1290,16712007893),(1304,1026926273861558336),(1306,1121522216464916676),(1309,130857454665901),(1310,2007278),(1313,752157769398411349),(1315,3210048751039303434262),(1318,186923755470933),(1331,1603336999258103813),(1332,1139538264443338916),(1342,3210048753788418170905),(1344,154487222747158),(1345,391851654179455001),(1347,16710983780),(1349,2040023),(1353,869299194304913553),(1354,11437274089914821238809),(1356,13208332683068834242601),(1357,14430150854),(1362,9224471039422963835027),(1368,113260906021007),(1375,10920940892388331929625),(1380,562996686222671901),(1382,106114617499808),(1384,463918594066292761),(1385,2150128559605231334346751075393563),(1388,2040021),(1391,120411020517574),(1394,16778797239),(1397,10920936392636995239961),(1399,3394583733124747935752),(1400,1531349230517133376),(1401,31435871780660139646042134),(1406,32644834507279762436161544),(1409,463921344993206294),(1419,14497210528),(1422,126457864577158),(1425,3481957),(1426,972865490711134341),(1433,106115154460838),(1434,14430150806),(1445,2048231),(1458,3800443658184346230809),(1461,1892571),(1463,1117010369560707136),(1465,1612345298226176038),(1471,118761685827763),(1472,118761551667360),(1480,1010196854899861889354893475906),(1484,1135033556780195901),(1486,12953510038),(1491,11437373174605322436639),(1495,14765719759),(1496,118209782268051),(1505,136904567349461),(1507,3800421122591674408982),(1508,3394583752916427022358),(1514,14429659281),(1523,108202698242201285109932073),(1528,106115489988767),(1530,1040450275608510671),(1546,391851652635893782),(1547,188023401275414),(1557,13134550210374361849892),(1562,89770712068139015456874534),(1566,1892542),(1572,153934379614233),(1573,1531292598890307652),(1575,255046176052570540550318596104),(1580,2072783),(1582,16711983319),(1583,118211795673247),(1585,31133566412661804285370376),(1590,614066016483056349791312412697),(1592,73752887684684622807072900),(1600,65289927304997658451706002),(1607,2109531549725444853037173026586632),(1608,19647073881740212246355976),(1618,1040450275608019076),(1629,7221260807318735326679160785797124),(1636,139105000005852),(1645,118211594150041),(1647,16711983320),(1648,16711983257),(1664,1612380482732597335),(1667,2040037),(1669,10330568530181809758233),(1672,12282224793),(1675,227054990180374),(1680,1499308),(1697,1581215),(1705,10330568530181138620424),(1709,14765260945),(1712,1695934),(1733,1914087020935282696),(1739,1387177409069375541),(1741,136905574121687),(1745,2040039),(1750,792717656788680840),(1759,11474370266987869519910),(1764,1433759),(1768,1071983720074371111),(1780,93695551328666361425813529),(1799,2150190453584401461496005454520324),(1801,16778715295),(1810,3726656680786439381000),(1813,27985223765),(1816,89464348029149190027550728),(1820,3800484190580992671782),(1822,134702926586006),(1831,14765252753),(1837,15503646879),(1872,1387144422915153961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756146 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23ec1f38ac91091 0xbc483806d0177 0x23a036c8bd05b6 0x138c0d8800700a6) (w 0xc340218870800f 0x7c0de803f11f6 0x63a01fc06d061e 0x15b4147820d0cae)) (q (w 0xbf438b89e90ab2 0x90448881cb0a7a 0xb1c16c8585070a 0xbb4193833304c2) (w 0x864203832906fa 0x19404689170076 0xbc483891b029a 0xd5c0038863061e))) (q (q (w 0x7c03684e31092 0x1a3a01dc03f11a2 0x9041908d610082 0x6ec69082c703c6) (w 0x2a4490803b10de 0x14ba01dc01f00da 0xbb412c89630b42 0x126c08582ef01a2)) (q (w 0xec02a807d01aa 0x7c03684e3000e 0x218c15c8848800f 0xee03289171a22) (w 0xfc468801f00da 0xbc483800711f6 0x7141638d208083 0x1d84488838503d6)))) (q (q (q (w 0x39c4378121122e 0x23ec00f806d0082 0x1060178907000e 0xea021c45501c5) (w 0x23ec02080550216 0x241c01f88d1000e 0x1e00f806d005e 0x1f6a01dc40705a1)) (q (w 0x1c01789070182 0x2344059886309c6 0x22f4424801f014e 0xee2c8803a807f) (w 0x22f416d803f0175 0xda01fc02f120e 0xc3c00f80a71a22 0x7ec1f74037807e))) (q (q (w 0xb0c58182d910c6 0x1434020cac90572 0x241c271805391f6 0x212401f801f005e) (w 0x234400382b50b22 0x24ec25a4055806e 0x96441e84990a56 0x18f42978d210922)) (q (w 0x7c05981df1222 0x1c44248357007e 0xdc4688007056a 0x1540298065975e) (w 0xbc48381011242 0xad42c88849007e 0x14e01b88d1000e 0xcda02ac5190e29))))) (q (q (q (q (w 0x804707826915a6 0x19ec21382350912 0xf8c3f087530df6 0x1cfc3a081d303a2) (w 0x1884329885704e6 0x98411f83bf046e 0xdf43458a3d1476 0x12346b085eb1a42)) (q (w 0x2cc4e2886308d6 0xfc00f891b11d2 0x1644483840706ae 0x6a400382b500e2) (w 0x1404424803711a2 0x245c02980551242 0x10447d406d805e 0x140402a892100da))) (q (q (w 0xbc48382b500a6 0xdc4688849007e 0x10600389170b22 0x178a029c09d0e29) (w 0xeac16b405589c6 0x185443187a701ce 0x2b2415c86ad1606 0x202402a88fb0a1a)) (q (w 0x245c20385910082 0x2344003801f120e 0x14c4908849006e 0x192020c02f007e) (w 0x8da032c01f09c6 0x58c2c2859b11c6 0x12346b08b4b06fa 0x218c0ce8357000e)))) (q (q (q (w 0x234401f80411cb6 0x19201bc849006e 0x24443ba88fb138a 0x2124003803700ce) (w 0xbc01f80531242 0x166c30240378082 0x1dd400189110b82 0x202424a805511f6)) (q (w 0x248402085e5006e 0x7c017884900a6 0x2482001c03f000e 0xf44644007819e) (w 0xf4462401f9046 0x5ec4104037903e 0xfe0ae8908807b 0x207a020c64d0005))) (q (q (w 0x338442f4053810a 0xbc1464065901e 0x18cc270804080db 0x106017800311e2) (w 0x25f422882570111 0x393c280873a810b 0x217436685651006 0x1b46cb85b50e3e)) (q (w 0xc0178041007e 0xbb402e860e811b 0x200c073849505a6 0x1b2402d806f026a) (w 0x23fc1b68e2b0106 0x22d40b38d070c32 0x10403682c9011a 0xdca02ec003005e)))))) (q (q (q (q (q (w 0x104252805d1a0e 0x5aa020c02f0006 0x176001821d15b2 0x16e44cd837d12e5) (w 0x1be68386f280db 0x22cc41f836100d9 0x67c12684e100de 0x20e0018041005e)) (q (w 0x1740418a151189 0x22e202ec0030592 0xd84286806d1606 0xdf4498408387ce) (w 0xd2c1e883c90332 0x26ac041883700da 0x9341eb8da3010a 0x1b602080030592))) (q (q (w 0xd4c1af82090121 0x2a0c523877b07d6 0x2d9460b866b14fa 0x82c07c83e7080e) (w 0x368c46588c105b6 0x10445688cd0006 0x32435583948107 0x1dec394871f07d6)) (q (w 0x1e2c3b0866b1506 0x82c07c8407182e 0x104456808305b6 0xc6d188cb1182) (w 0x362a041c05d00da 0x1db43b98407136e 0x28c4578853d0b12 0x20c187832d1192)))) (q (q (q (w 0x368c03688c11196 0x176020805d0006 0x1b6664862114d1 0x20e00182c91429) (w 0x20c47a89dd107d 0x3e40018da300ba 0x20c459408d8082 0x18cc3794083811a)) (q (w 0xbc041864b065a 0x22da041c0030592 0x1db40cb89b70b12 0x13f41ba80790c2a) (w 0x12941d8850d1592 0x20dc00283e70052 0x30542828dc90d7a 0x22e4164802f080e))) (q (q (w 0x1740418da30632 0x20da014c0030082 0x10418c8029034e 0xb3a014c08300ba) (w 0x236430890b063e 0x3cc1938a4310bd 0x101c60a808f81ce 0x20c6d18e13011a)) (q (w 0x1864196805d0082 0xa4164864b0c3e 0x1d8442f40918006 0x368c709808d011e) (w 0x186430f80910342 0x20c014864b065a 0x17400182c90082 0x17627080228053))))) (q (q (q (q (w 0x368c6838ad90115 0x2ba041c0290006 0x20c5688d0715b2 0x23601480410006) (w 0xc6d18d070115 0x341c421408b8052 0x5fc3f188dc811f 0x1ed42c88d070ea2)) (q (w 0x368c1ea88e11182 0xc04680290082 0x27656c80028123 0x2340178ad900dd) (w 0x394047406f8006 0x2a1c2c8840700be 0xc04887790116 0x1bc02084a50052))) (q (q (w 0x1e6286807880bf 0x3c51a86211c25 0x1aa420d83ab1ac2 0x22e04680290006) (w 0x2366b085eb06b9 0x3cc1f1808b105d 0x1e404183910972 0x104039806f07ce)) (q (w 0x1202014c05f0052 0xa401e8003076a 0x337c4794041805e 0x23d40298037076a) (w 0x139c017803d1b46 0xc014881f0622 0x341c0014037813a 0xc3c0428a0480a7)))) (q (q (q (w 0xe6471e864a80bf 0x1d84073805f102e 0x206412680531046 0x20941648037007a) (w 0xc6d1802f0622 0xcb4001406f8052 0x208c05b806e80f3 0xbc188803d00f2)) (q (w 0x1be01b80290006 0x187c19381fb1c71 0x39c03788170c96 0x1e441183e90ec2) (w 0x368c18882c9104a 0xbc014803d006e 0x1de400f406f8006 0x1bc01b800300a6))) (q (q (w 0x104412401f8052 0x10601480031b46 0xc6d18cdf1215 0x7c670804080a7) (w 0x14c0b8806f0006 0xf9c32a830f06b2 0x7c02084e7007a 0xa4001803700de)) (q (w 0xdc0378779005e 0xdc49c83e68083 0x14e014802f007a 0xbe417f8ea104e1) (w 0x1ab43bb87a70d62 0x7c1ac80cd0952 0x101c413803707ce 0x20942c8802f007a))))))) (q (q (q (q (q (q (w 0x1bc01480031b46 0x1de44b4405380a6 0x139c01b806f0ca2 0x210a03cc00300a6) (w 0x22dc68880650572 0x7c01b803d19be 0xc02984e70082 0x1de403c802f0052)) (q (w 0xc8a001c03700de 0xe7c348401f8426 0xe00680028053 0xa9a017c1b91211) (w 0x12440094037870a 0x3c2ef82ba8027 0x17c404681fe8083 0x14e3c0859b091a))) (q (q (w 0x2d2a032c24d0c19 0x19c246806f82c6 0x138c0d8802280cf 0x2e0407a800e8047) (w 0xc0194079962e 0x21600181f48107 0xf7c0d1894704be 0x18fc2a083bb0bce)) (q (w 0x2f0c490408b8006 0x37c03d408d801a 0x236041808c80f7 0xc0f4838500d9) (w 0x2484046888a80db 0x2082046cd07001a 0x34415408f82fa 0xe141a183768123)))) (q (q (q (w 0xc0c18482e90006 0x19a431f80dd0fea 0x234204ec1e9011a 0x8bc04e40a7801a) (w 0x374418d409d8006 0x43426640a99a2e 0xf426b84970456 0x14c48b40af8006)) (q (w 0x8142c88c8e816f 0x245c1ad8071056a 0x14c42488090332 0xb441e85e3162e) (w 0x2341c184e309ca 0x12f411788d101ba 0xad401d402d8006 0x2cc431403b80e2))) (q (q (w 0x27400680af005a 0xa442eb402d8122 0x1ee001807a811b 0x23ac58e82a303d9) (w 0x22c069818d1536 0x125c0f48385062a 0x3448384d500f6 0xc046408b8006)) (q (w 0x7143c28242811b 0x2341c2824d1146 0x2344001863f03d2 0x356c0cc8134813b) (w 0x125430685eb138a 0x1b1c4ce880905a6 0x22c07c84071a2e 0x22e0068385005a))))) (q (q (q (q (w 0xe140458067122d 0x22e006809d001a 0x1bf457581cb0119 0x35841be831b0e4e) (w 0x39c08e8129040a 0x159c59a818d0812 0xb4097830f0c7e 0x135403d84970116)) (q (w 0x276001800d120e 0x12d441d888f15bd 0x245c5fa89c50146 0x241c24b84d5013a) (w 0x276001800d0c7e 0x2b4448b84bd00a5 0x34045802d013a 0x14e0018188805b))) (q (q (w 0x90c12384610aad 0x2761c2808b8432 0x1ec08f812700c5 0x7e203dc4d5166a) (w 0x3401688bd01ba 0x28e006882b0006 0x234304809d11d5 0xb9c31f81e9008a)) (q (w 0xc006802d117a 0x22f403d8906815f 0x342a03dc00d005a 0x2ce20380f31502) (w 0x173c059810f10c5 0x28c0578d2103de 0x22f4063891700f6 0x2ce001800d005a)))) (q (q (q (w 0x218c4f983a10d8d 0x212430486c10772 0x1cc03d80b311a2 0x31c48b82e7015e) (w 0x28c006802d117a 0x1854579402d8006 0x1ee2038205178e 0x1ac11980210851)) (q (w 0x1bba010c74f0dee 0xb6001802d0b4e 0x1ae031807d0601 0xc410822f118d) (w 0xc01989208147 0x2be00186ee8067 0x207a01fc3e7007d 0x23ea059c02d19c2))) (q (q (w 0xb405980bb801a 0x30600183048167 0xdaa061c0030611 0xc18540c98006) (w 0x33e0018302819b 0x362068c00301ad 0xc06f40d58006 0x36600181da81af)) (q (w 0x15c206dc0030a91 0xc31d40df8006 0x396001863e81c7 0xba2074c00305cd) (w 0xc0f740f58006 0x42e001864081ef 0xd12087c0030c85 0xc3cf41118006)))))) (q (q (q (q (q (w 0x47600187ba8233 0xb12090c0030a49 0xc3ee41258006 0x4a600187cc824f) (w 0x1c32095c00308e9 0xc42841318006 0x4d600185748267 0x1b9a09bc0030749)) (q (w 0xc436413b8006 0x5360018882828f 0x22420a9c0030f79 0xc44a415b8006) (w 0x58e001889682bb 0x9aa0b2c0031131 0xc2aa41698006 0x5b6001871a82d7))) (q (q (w 0x227a0b8c003088d 0xc45441738006 0x5ee00188d682ef 0xd0a0bec0031975) (w 0xc06341818006 0x61600185fa818f 0x13920c4c0030775 0xc1ec418f8006)) (q (w 0x41e0018106832b 0x27a06ec00301b9 0xc316409f8006 0x67e0018202832f) (w 0x7a20d1c00306d1 0xc11741a78006 0x6ce00181e6835f 0x1fba004c0030011)))) (q (q (q (w 0xc0f041b78006 0x6ee001824e8373 0x112091c0030245 0xc1a640458006) (w 0x6fe001827a837b 0x21a049c0030125 0xc08a40878006 0x2fe00180be822b)) (q (w 0x92a04bc003012d 0xc0af41c98006 0x506001814082bf 0x7da08bc003022d) (w 0xc0a241cd8006 0x2d600180b4828b 0x242001c0030149 0x20c0c240a598ba))) (q (q (w 0xce419f868e8107 0x71411480f50182 0x3940dd806b00ee 0x1ae1c281a70ace) (w 0xe140728d9b0121 0xcb4415407780d6 0x1ac03b8821035a 0xd6c647406b8166)) (q (w 0xdf415a81a900e2 0x2f5405e88091092 0x137400688d10b22 0x6bc1028567060e) (w 0x121c01d805880ef 0x40c43189f70bc6 0xb466f859100f6 0x81401c84fc8077))))) (q (q (q (q (w 0x33207ac591080e 0x97c0b281cb067a 0x71c15582610462 0x1db401081250d4a) (w 0xdfc07081910dee 0x6c46e480f506fa 0x41408180ff10c6 0x1644203807b01ce)) (q (w 0xec273891b0a3a 0x3401e820501ca 0x1ac03b802d000a 0x2dba01dc0b30106) (w 0x6bc03b803b19c2 0xee0358083005a 0x9445c84077814a 0x130462584a70d4e))) (q (q (w 0xbd401c87570042 0x2f9c1be87ab13d2 0xf8c310853b0d1e 0x372435e81a30302) (w 0x41420385a7040a 0x28142c8807b01fe 0x6b4415859100f6 0xec41380771042)) (q (w 0x20c059800500d6 0x245c2cd80668043 0xe60068ce10042 0xe44128da30121) (w 0x12340cf40218042 0x69c0368037002e 0x344904017870a 0x2aa00bcc5d002e)))) (q (q (q (w 0xb1c02184550056 0xb44ea80bf1b92 0x14346368385034e 0x3447d88490162) (w 0x84097802d0ace 0x18e200bc01718ba 0xe0412f85cd010a 0x15040c485e707be)) (q (w 0xae0d380e5122e 0x5e62e8017001a 0x3174019c00d0065 0xe62868056806f) (w 0x3447d88490162 0xb462e8017006e 0x1c5200bc021025e 0xde01682990326))) (q (q (w 0x147201dcad111e1 0xcb447d89070882 0x2b4405b4057805a 0x205442e4067920e) (w 0xf8c34d406b875a 0x372435e88410346 0x1aa036c02d11e2 0x814036885d0706)) (q (w 0x169c6d1890100e6 0x1b61b7884480d7 0x368c0358ad11136 0x3401b805700ce) (w 0x5e010802d002e 0x194044829f0485 0x9c0944037849a 0x2c74040852d16fe)))))))) (q (q (q (q (q (q (q (w 0xdc0268acd092a 0x159c12181c50112 0x34468802b049a 0x8409781a7070a) (w 0x393a013cc5d002e 0xae24a8a93013e 0xdf42f08dbf1bd1 0x164429d868f0d16)) (q (w 0xc4431856305d6 0x3241aa891717e2 0x3dc0c482cb0b9e 0x3446887d50e72) (w 0xb40728c5d004e 0x2bba013c0170042 0x218c02d850d0336 0x350c02f81c50a3a))) (q (q (w 0xcb4126890711f6 0xa6409781a7070a 0x241a005c02d0016 0x368c5b7403195a2) (w 0x51400540379196 0x2b441964057805a 0x17e146802d16de 0x159c02f8ad10015)) (q (w 0x5c1468021001a 0x341c033400b804e 0x34005803700ae 0x840168017004e) (w 0x5e26d82928017 0x2c0068d071179 0x8654588fa8017 0x9e14c803f0e29)))) (q (q (q (w 0x65201bc4f5120d 0x69c016881f013a 0x15e00581bd008a 0xe14090821306f5) (w 0x1140d380e91242 0x17e006832d0016 0x3940a981bb00c5 0x244032c00b034e)) (q (w 0x5c005809700cf 0x16140458066802f 0x1140d386450002 0x192000c08f0016) (w 0x1140d3882b013a 0x5c0008d070016 0x2bc47d400180ae 0x5e0168385001a))) (q (q (w 0xffc08a8495009d 0x6f404b83851a42 0x6000812f0016 0x18840c18e1310c5) (w 0x5d401a8b031246 0x1ddc3b686df1252 0xe1428e850d09fa 0xb40728907122e)) (q (w 0x1141a581a7018e 0x17c0058009037a 0xcb400b800d0002 0x44410982428003) (w 0x1141c280a7049a 0x341c000800b034e 0xb4006895a8003 0x2401c8848802f))))) (q (q (q (q (w 0xc41580170066 0x341c000800b001a 0xce01680ba802f 0x1642c282b50585) (w 0x13413a8dad0086 0x18c424810f00a2 0x6dc04981fb01ee 0x20ac0a9886f02ba)) (q (w 0xb40728033035a 0x40058017011e 0x341c00b828a805b 0x1ddc3678c48802f) (w 0xcc006884909fa 0x2c0048001005a 0x207a000cd07002e 0x24200bc8c5035e))) (q (q (w 0x2a016c0a7035e 0x341c00080a7026a 0x34406b80628003 0x35c0d980c28017) (w 0x6cc067403381c6 0xd60bb806301ae 0x39c20082650635 0xe610284cd0996)) (q (w 0x2442021c62b18e1 0x1f40844045801a 0x2b2026c14b02a2 0x318a027c14f164a) (w 0x4cc6404051986a 0x1be202bc001092e 0x47c5d8815b0436 0x21c09d8063093e)))) (q (q (q (w 0x406f80e9012e 0xad40288abe80b3 0x81403981b51002 0x23ec44d84db01f6) (w 0x17e718814280a3 0x212447d850d1c49 0x19e0868ca480cb 0x212447d850d0091)) (q (w 0x138c06e804c8093 0x38ac3d3404d8362 0x19d457e406b9532 0x23440d7882a80ef) (w 0x43406a82f280fb 0x362027c14d009e 0xd2040c6b30dc6 0x402240358392))) (q (q (w 0x5cc0df8042808b 0x58c06540438002 0x37c62c8123001e 0x24842b385430762) (w 0x24840988001120e 0x344908101001a 0x4ac172800e8107 0x21606e80b50da2)) (q (w 0x13443b684010385 0x4742f0813d095a 0x2f4204862b126e 0xfa428683b70806) (w 0x247c2c480850176 0x241c26e8849009e 0x159c1d8800d1056 0x13e02280830cd2)))))) (q (q (q (q (q (w 0x8a42218041020d 0x2c54d847f0872 0x426a8497031a 0x13540cb840902c2) (w 0x159c2a180e3092e 0x3448380830cd2 0x3ac37140418002 0x14340348bc902fa)) (q (w 0x212405880650132 0x162402080bb07d2 0x13c097800d117a 0x114041853d000a) (w 0xa04287845e8083 0x14ba027c0010bbe 0x5bc00985eb138a 0x67468b873d0026))) (q (q (w 0x218c02781030706 0x138c0c7804d0086 0x22f433480e301ba 0x21241ad84071056) (w 0x10e0418041001a 0x82400d85c50101 0x2dcc2148c2b025a 0x27a415687551646)) (q (w 0x1434253876d0ee6 0x212402180bb07d2 0x20c29e8589080e 0x22f448d8041008a) (w 0x3e417d401b801a 0x22f4020801b080e 0x6ac09f4043801a 0x13e09780b0809b)))) (q (q (q (w 0x6d44e2805b0171 0x12541698e4f0f32 0x218c0268809009e 0x3e43b080bb0086) (w 0x10400688bd0036 0x4ac552401b808a 0xea400f404180c6 0x2c020401f81d2)) (q (w 0x46c087404181c6 0xc8c025876f0372 0xcc0208219064e 0x162020c0e901c6) (w 0xc41540438242 0x972026c00d0036 0x170426982c7074e 0x6dc24f85890512))) (q (q (w 0xd6c488873700c6 0x10c49080971092 0x10405d801f0516 0x159c2a1801b001a) (w 0x11a027c0010762 0x26c20280ef00c2 0x1b9438387030d32 0x5f40aa81570dc6)) (q (w 0x1b7c591814902ea 0x1ddc3b687730b86 0x16241f48a4d0512 0x5740db81fb04c2) (w 0x14f4474891b0012 0x1340a388631222 0x2484424850d06b6 0x2ec00f828b0086))))) (q (q (q (q (w 0x150c00d800d0082 0x13c00c83b10ace 0x255c0be40478002 0x18436f8b2302ea) (w 0x293402487770ee6 0x11c073858907d2 0xd6c286804f0032 0x10c490804d1092)) (q (w 0x24145814710c6 0x2ec00f853d11d2 0x159c2a1801b0082 0x400689110762) (w 0x5744f48d008033 0x1d8452680e70eda 0xf9c48888490a1a 0x3402080bb0032))) (q (q (w 0xec42b385430036 0x4c03740198002 0x6448b838f16d6 0x12c08d4019801a) (w 0x38c04680c100c6 0x36c0b3401b81d2 0x217a00cc019003f 0x2c0c07380f31306)) (q (w 0x242c42188ff0a1a 0x241a021c00101d2 0x3c413781170f32 0x540cc8961122e) (w 0x234445e813700a6 0x2ec00c800d00fa 0x1dbc0dc801a802b 0xcc10d8323064e)))) (q (q (q (w 0x5ec01a401b81d2 0x5400d85430082 0x12200ac0010176 0x4dc4b080f104de) (w 0x69400388bd1222 0x212403e80531012 0x1294006801911a2 0x5fa00ac001002a)) (q (w 0x234400a815f0392 0x5600f8019001a 0x215a00cc13511a1 0x3c07e844302da) (w 0x31407685170a22 0x38c006803d09ae 0x207a00dc001002a 0x1df200fc0bb02e2))) (q (q (w 0x8dc39e81cf03aa 0xe0c424835b077e 0x6642cb82b50206 0x22f4490880910c6) (w 0x4c03c891b1222 0x5c402a80230fae 0x5406e818f09c6 0x282c62740238002)) (q (w 0x203c02e81b50fda 0x101c3d6872b174e 0x368c41282051532 0x8c41188171056) (w 0x5400f801b001a 0x464690401b8002 0x24407180e901ba 0x6e00d801f15b2))))))) (q (q (q (q (q (q (w 0x1a44310837d0151 0xb200fc5e51696 0x5e00d801715b2 0x15c28b818b01a5) (w 0x2cd426a80ed003a 0x1cc0d08c908037 0xefa011c015040a 0x27a43a1887b06c6)) (q (w 0xad455f86f70dfa 0x1fdc0cc81b51006 0x814011885d00ba 0xdc47f802f0b12) (w 0x6c1d88907116a 0x8e0008015025e 0x7e363892d003d 0x245c050802d8272))) (q (q (w 0x2b4407c8073025e 0x161402f402f802a 0x1bf4443861514ce 0x1b1c365879b125a) (w 0x6846488d530d92 0x138432488611216 0x38c039802f1b46 0x400a8ad102b2)) (q (w 0x245c058802c805f 0x16da016c0f9025e 0xdf434880d30bf2 0x1b3415a8745077e) (w 0x6640da8139100a 0x1384324805d1732 0x94017802d1b46 0x38c03980f915a2)))) (q (q (q (w 0x22f2012c001002a 0x6c011802515b2 0x16002812f001a 0x24dc54a85e11421) (w 0xdf4028803910b6 0x14f410284db017a 0x22cc01d8da30b12 0x2ec006889b11e6)) (q (w 0x400a8017000a 0xb3407e823e800b 0x3b400e81c1138a 0x2b6469084d518be) (w 0x44112401d802a 0xeac20d88e51562 0x218c727825704b2 0x39c07989c51a42))) (q (q (w 0x245c42b87990886 0x2b640b580e900e6 0x332008c001002a 0x9f414082210016) (w 0xaa404a860b001e 0x1884424835b077e 0x38c00480e91696 0x17940b5838d15b2)) (q (w 0xdf43b78b6b0026 0x354c3668745187a 0x241c0088e5b10c6 0x4bc56c800d003a) (w 0x241d8801700e6 0x1bca005c015000a 0x2c007c0bb1516 0x245a002c001000a))))) (q (q (q (q (w 0x5456c88bd0062 0x212400f89f28017 0x234401480f910c6 0x2c6d185e5117a) (w 0x4bc00d828d001a 0xea005c01500e6 0x3444d88b30042 0x5400280170016)) (q (w 0x2b6400680188017 0x4002800b001e 0x312005c4a5000b 0x3e00689210216) (w 0x35450683770199 0x1a4451e86250cca 0x245c2f28b4b00ce 0x72c37d8235040a))) (q (q (w 0xe0c1df82370e82 0x19a4488859702f2 0xad403884dd117a 0xd6c5ea88090352) (w 0x3c00688d11092 0x61a008c001002a 0x336c4fb89450922 0x100c00888630226)) (q (w 0x3c334800d09ba 0x1a6c42440118016 0x2344008882b00e6 0x3c006891107d2) (w 0x460008015000a 0xc415807300c9 0x234400780110012 0x4005800d1222)))) (q (q (q (w 0x1fc1df4003802a 0x170430582a9045a 0x194c332837d0cf6 0x1d1c3f380130d22) (w 0x27645b585e51696 0x25dc25389170eee 0xfa4013835b0a1a 0x2c145800d1222)) (q (w 0x14740008015000a 0x2c006800311a2 0x23fa004ca8b0007 0x24322803d00ea) (w 0x400280150006 0x5c45688822801f 0x3c0018da31216 0xa008c0150002))) (q (q (w 0x1ac002401382e2 0x3c0088017802a 0x209437080108033 0xc6d1801902e2) (w 0x460028015001e 0x22dc0b880431045 0xc004803f1b46 0x6600280010022)) (q (w 0x2401f81d912ed 0x3c00c80130006 0x4e0058015000a 0x101c1f4807300ed) (w 0xc004803f12ee 0x4c00c853d0b16 0x3e0028015001e 0xfa4039869b1089)))))) (q (q (q (q (w 0x3c4858171104a 0xc004803f1b46 0x3e0008015000a 0x4445681690ec1) (w 0x232446588c702e2 0xc6d18009001e 0xec4001c001000a 0x3e0d780028013)) (q (w 0x77454580170145 0x3c00481410122 0xe7c01540018002 0x6940cd880910c6) (w 0x1cc003884900ca 0xc022800d0002 0x1e00480150016 0x1614146807b00d9))) (q (q (w 0x2a2c6a180af0a0a 0xc3c00080071b46 0x240018015000a 0x89412b88468003) (w 0x368c074817b1666 0x3c00a8091039a 0x1600480010006 0x211c30c80c9024d)) (q (w 0x5ec5ce80e915ca 0x4001800d117a 0x1a005cda3000f 0x14143cc40079516) (w 0x4dc0cc81351172 0x1414680731a86 0xc0058001000e 0x9002a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h28 h36 h41 h44 h58 h59 h64 h78 h81 h92 h111 h112 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3907,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z1765,(R u120 Z2898 120)⟩,⟨⟨(R Z189 u100 100),Z4018,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R Z3205 u128 128)⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,Z1331,Z2329,Z3515⟩,⟨Z735,Z1558,(R Z2645 u123 123),Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u36 Z1831 36),(R u121 Z2939 121)⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,(R u85 Z1169 85),(R u121 Z2109 121),Z3322⟩,⟨⟨Z555,Z4165,Z555,Z555⟩,Z1384,Z2395,Z3570⟩,⟨Z783,Z1591,(R u120 Z2678 120),Z3782⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3951 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u101 Z1895 101),(R u121 Z2982 121)⟩,⟨⟨(R (R Z429 u10 10) u41 41),Z4065,(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,(R u120 Z1218 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3408⟩,⟨Z598,(R u85 Z1487 85),(R u121 Z2516 121),Z3616⟩,⟨(R Z824 u78 78),Z1635,Z2753,Z3840⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3974,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1076,(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨(R Z506 u78 78),Z4089,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u57 Z1248 57),(R u112 Z2261 112),Z3475⟩,⟨Z657,Z1519,Z2591,Z3666⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2806,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u36 Z1774 36),(R u120 Z2908 120)⟩,⟨⟨Z258,Z4023,Z258,Z258⟩,(R u21 Z1131 21),(R u36 Z2024 36),(R Z3210 u128 128)⟩,⟨⟨Z539,Z4131,Z539,Z539⟩,(R Z1338 u92 92),Z2346,Z3522⟩,⟨Z751,(R Z1576 u63 63),(R u36 Z2650 36),Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4047,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3328⟩,⟨Z559,(R (R Z1392 u92 92) u123 123),(R u112 Z2474 112),Z3578⟩,⟨Z791,(R u127 Z1597 127),(R u120 Z2686 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u92 92),Z1905,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4071,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z2205,Z3433⟩,⟨Z613,Z1496,Z2557,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1654 u92 92) u128 128),(R Z2777 u56 56),Z3859⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3983,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1081 21),Z1957,Z3158⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,(R u121 Z1268 121),(R Z2273 u100 100),Z3496⟩,⟨(R (R Z669 u69 69) u78 78),Z1533,(R Z2615 u59 59),Z3690⟩,⟨Z924,(R u36 Z1726 36),(R u120 Z2839 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,Z1809,(R u57 Z2923 57)⟩,⟨⟨Z289,Z4028,Z289,Z289⟩,(R u21 Z1144 21),(R u120 (R u112 Z2051 112) 120),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z544,Z4145,Z544,Z544⟩,Z1355,(R u112 Z2356 112),Z3545⟩,⟨(R Z773 u111 111),Z1582,(R u36 Z2657 36),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3941 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u28 28),(R u37 Z1874 37),(R u121 Z2974 121)⟩,⟨⟨Z376,Z4052,Z376,Z376⟩,Z1193,Z2164,Z3339⟩,⟨(R (R Z586 u10 10) u28 28),(R u21 Z1456 21),(R u112 (R Z2483 u111 111) 112),Z3598⟩,⟨(R u112 Z810 112),Z1606,(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R u37 Z1913 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,(R u120 Z1226 120),(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨(R Z617 u92 92),Z1506,(R Z2565 u58 58),Z3653⟩,⟨Z897,(R (R Z1658 u92 92) u128 128),(R u120 Z2793 120),Z3863⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3995,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1086 21),(R u37 Z1961 37),Z3167⟩,⟨⟨Z518,Z4114,Z518,Z518⟩,(R Z1282 u81 81),(R u37 Z2285 37),Z3503⟩,⟨Z687,Z1544,(R Z2620 u59 59),Z3710⟩,⟨Z928,Z1732,(R u127 Z2849 127),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z970,(R Z1814 u100 100),(R u121 Z2931 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4035,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1159 85),(R u121 Z2096 121),Z3317⟩,⟨⟨Z548,Z4152,Z548,Z548⟩,(R (R Z1365 u28 28) u59 59),(R u112 Z2367 112),Z3564⟩,⟨Z777,(R u127 Z1586 127),(R u36 Z2667 36),Z3775⟩⟩,⟨⟨⟨Z87,(R Z3946 u78 78),Z87,Z87⟩,Z1016,(R u101 Z1889 101),(R u121 Z2978 121)⟩,⟨⟨Z404,Z4058,Z404,Z404⟩,Z1213,Z2168,Z3395⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1475 85),(R (R u112 Z2487 112) u128 128),Z3612⟩,⟨Z820,Z1620,(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3968,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u57 Z3124 57)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1235,Z2253,Z3452⟩,⟨Z622,Z1513,Z2583,Z3660⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z2797,Z3870⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z3178⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u101 Z2311 101),Z3509⟩,⟨Z724,(R Z1551 u78 78),Z2639,Z3716⟩,⟨(R Z934 u81 81),Z1757,(R u120 Z2891 120),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,(R u36 Z1770 36),(R u120 Z2901 120)⟩,⟨⟨(R Z190 u100 100),Z4019,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R Z3206 u128 128)⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R Z1335 u92 92),Z2335,Z3517⟩,⟨Z737,Z1559,(R Z2646 u123 123),Z3742⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3932,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z983 u81 81),(R (R u36 Z1839 36) u44 44),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,(R u85 Z1170 85),Z2112,Z3323⟩,⟨Z556,(R (R Z1389 u92 92) u123 123),Z2400,Z3572⟩,⟨Z785,(R u127 Z1592 127),(R u120 Z2680 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3953 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2998⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3424⟩,⟨Z600,(R u85 Z1488 85),(R Z2537 u81 81),Z3617⟩,⟨(R u21 (R u1 Z836 1) 21),Z1640,Z2770,Z3841⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3978,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z507 u78 78),Z4090,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u57 Z1251 57),(R u112 Z2262 112),Z3488⟩,⟨(R (R Z665 u69 69) u78 78),Z1524,Z2592,Z3668⟩,⟨Z921,Z1712,(R (R Z2830 u56 56) u63 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1782,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R (R Z2035 u48 48) u56 56),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1339,Z2347,Z3524⟩,⟨Z756,(R Z1577 u63 63),Z2651,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3937,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R (R u36 Z1843 36) u44 44),(R u121 Z2944 121)⟩,⟨⟨(R Z352 u69 69),Z4048,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1187,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3330⟩,⟨Z560,(R Z1393 u123 123),(R u112 Z2476 112),Z3579⟩,⟨Z794,(R u127 Z1598 127),Z2688,Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3959 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1223 120),(R (R Z2217 u111 111) u123 123),Z3436⟩,⟨(R Z614 u92 92),Z1500,Z2560,Z3635⟩,⟨Z883,(R (R Z1655 u92 92) u128 128),(R u120 Z2790 120),Z3860⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3985,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1082 21),Z1958,(R u64 Z3160 64)⟩,⟨⟨Z515,Z4098,Z515,Z515⟩,(R u121 Z1271 121),Z2276,Z3498⟩,⟨(R Z670 u69 69),Z1537,(R Z2616 u59 59),Z3694⟩,⟨Z925,(R u36 Z1727 36),(R u127 (R u120 Z2840 120) 127),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,Z1810,(R u57 Z2925 57)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4031,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1154,(R u112 Z2052 112),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,Z1358,(R u112 Z2358 112),Z3559⟩,⟨(R Z774 u111 111),(R u127 Z1583 127),(R u36 Z2661 36),Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1013 u28 28),(R u37 Z1878 37),(R u121 Z2975 121)⟩,⟨⟨Z378,Z4054,Z378,Z378⟩,Z1194,Z2165,Z3340⟩,⟨(R (R Z587 u10 10) u44 44),(R u21 Z1461 21),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3602⟩,⟨Z811,Z1609,(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1057 21),(R u37 Z1915 37),Z3105⟩,⟨⟨Z488,Z4077,Z488,Z488⟩,(R u120 Z1227 120),(R (R Z2222 u111 111) u123 123),Z3446⟩,⟨Z618,Z1507,(R Z2567 u58 58),Z3654⟩,⟨Z898,Z1659,(R u120 Z2794 120),Z3864⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3997,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z3168⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,Z1288,(R u37 Z2291 37),Z3505⟩,⟨(R Z692 u10 10),(R Z1547 u78 78),Z2626,Z3712⟩,⟨Z929,Z1737,(R u127 Z2850 127),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R Z1815 u100 100),(R u121 Z2932 121)⟩,⟨⟨Z320,Z4036,Z320,Z320⟩,(R u85 Z1166 85),(R u121 Z2100 121),Z3318⟩,⟨⟨Z550,Z4156,Z550,Z550⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2369 112),Z3566⟩,⟨Z778,Z1587,(R u120 Z2674 120),Z3776⟩⟩,⟨⟨⟨Z88,(R Z3947 u78 78),Z88,Z88⟩,Z1019,(R u101 Z1890 101),(R u121 Z2979 121)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R u120 Z1215 120),Z2169,Z3399⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R u85 Z1478 85),Z2488,Z3613⟩,⟨(R u112 Z821 112),(R u64 Z1621 64),(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R Z3129 u63 63)⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,(R u57 Z1239 57),(R u112 Z2255 112),Z3454⟩,⟨(R Z642 u5 5),Z1516,Z2588,Z3661⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2798,Z3871⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R Z3183 u58 58)⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u101 Z2320 101),Z3510⟩,⟨Z725,(R Z1552 u78 78),(R Z2641 u123 123),Z3718⟩,⟨Z936,Z1758,(R u120 Z2892 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3911,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,(R u36 Z1771 36),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z191 u100 100),Z4020,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1128,(R Z2009 u111 111),(R Z3207 u128 128)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R Z1336 u92 92),Z2336,Z3519⟩,⟨Z740,Z1565,Z2647,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3933,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u81 81),(R (R u36 Z1840 36) u44 44),(R u121 Z2941 121)⟩,⟨⟨Z344,Z4043,Z344,Z344⟩,(R u85 Z1171 85),Z2117,Z3325⟩,⟨Z557,(R (R Z1390 u92 92) u123 123),(R (R Z2406 u48 48) u63 63),Z3574⟩,⟨Z788,(R u127 Z1595 127),Z2682,Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3954 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u101 Z1898 101),Z3052⟩,⟨⟨(R u65 Z437 65),Z4068,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨Z604,(R u85 Z1490 85),Z2541,Z3618⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,Z2771,Z3854⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3979,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z510 u78 78),Z4092,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1256,Z2265,Z3491⟩,⟨(R (R Z666 u69 69) u78 78),Z1527,Z2593,Z3670⟩,⟨Z922,(R u36 Z1723 36),(R u127 (R u120 Z2837 120) 127),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3918 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,Z1785,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z285,Z4026,Z285,Z285⟩,(R u21 Z1140 21),(R u120 (R u112 Z2045 112) 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,(R Z1340 u92 92),Z2348,Z3525⟩,⟨Z762,(R Z1578 u63 63),(R u36 Z2655 36),Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,Z993,(R (R u36 Z1844 36) u44 44),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,Z1188,(R (R (R Z2142 u10 10) u41 41) u58 58),Z3331⟩,⟨Z564,(R u21 Z1449 21),(R u112 Z2479 112),Z3589⟩,⟨(R Z801 u48 48),(R u127 Z1599 127),(R u120 Z2691 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3961,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4073,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1224 120),(R (R Z2219 u111 111) u123 123),Z3437⟩,⟨(R Z615 u92 92),Z1501,(R Z2562 u58 58),Z3641⟩,⟨Z894,(R Z1656 u128 128),(R u120 Z2791 120),Z3861⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u64 Z3161 64)⟩,⟨⟨Z516,Z4099,Z516,Z516⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3500⟩,⟨Z675,Z1539,(R Z2618 u59 59),Z3707⟩,⟨Z926,(R u36 Z1728 36),(R u127 (R u120 Z2841 120) 127),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,Z1811,(R u57 Z2927 57)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4032,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u85 Z1156 85),(R u120 (R u112 Z2057 112) 120),(R u64 Z3277 64)⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R (R Z1363 u28 28) u59 59),Z2361,Z3560⟩,⟨(R Z775 u111 111),Z1584,Z2662,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3944 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u28 28),(R u37 Z1879 37),(R u121 Z2976 121)⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,Z1199,Z2166,Z3341⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u21 Z1464 21),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3604⟩,⟨(R u112 Z812 112),(R u64 Z1610 64),(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3966,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨⟨Z489,Z4081,Z489,Z489⟩,(R u120 Z1228 120),(R u112 Z2250 112),Z3447⟩,⟨Z619,Z1511,Z2573,Z3656⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),Z3866⟩⟩,⟨⟨⟨Z172,Z4001,Z172,Z172⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u64 Z3172 64)⟩,⟨⟨Z520,Z4117,Z520,Z520⟩,Z1293,(R u101 Z2307 101),Z3506⟩,⟨(R Z694 u10 10),(R Z1549 u78 78),Z2627,Z3713⟩,⟨(R Z930 u81 81),Z1755,(R u120 Z2886 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u36 Z1822 36),(R u121 Z2933 121)⟩,⟨⟨Z331,Z4037,Z331,Z331⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3319⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,(R Z1367 u59 59),Z2372,Z3568⟩,⟨Z780,(R u127 Z1588 127),Z2675,Z3778⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3948 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1025,(R u101 Z1891 101),(R u121 Z2980 121)⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,Z1216,Z2170,Z3401⟩,⟨Z592,(R u85 Z1481 85),(R u57 Z2490 57),Z3614⟩,⟨(R u112 Z822 112),(R u64 Z1626 64),(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3971,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z501,Z4087,Z501,Z501⟩,(R u57 Z1242 57),(R u112 Z2256 112),Z3456⟩,⟨(R Z644 u5 5),Z1517,Z2589,Z3663⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2799,Z3872⟩⟩,⟨⟨⟨Z181,Z4013,Z181,Z181⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z3194⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,(R (R Z1313 u10 10) u58 58),(R u101 Z2322 101),Z3512⟩,⟨Z727,Z1553,(R Z2642 u123 123),Z3721⟩,⟨Z941,(R Z1760 u100 100),(R u120 Z2895 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u36 Z1773 36),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R u21 Z1130 21),Z2011,(R Z3208 u128 128)⟩,⟨⟨Z533,Z4130,Z533,Z533⟩,(R Z1337 u92 92),Z2339,Z3521⟩,⟨Z743,Z1570,Z2649,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R u36 Z1841 36),(R u121 Z2942 121)⟩,⟨⟨(R Z347 u69 69),Z4044,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1180,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3327⟩,⟨Z558,(R (R Z1391 u92 92) u123 123),(R u112 Z2472 112),Z3577⟩,⟨Z789,Z1596,(R u120 Z2684 120),Z3786⟩⟩,⟨⟨⟨Z113,(R Z3955 u78 78),Z113,Z113⟩,(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z441 65),Z4069,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1221 120),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨(R Z612 u92 92),(R u85 Z1493 85),Z2551,Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u92 92),(R Z2776 u56 56),Z3858⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R u121 Z1265 121),(R u112 Z2268 112),Z3495⟩,⟨(R (R Z668 u69 69) u78 78),Z1530,Z2594,Z3689⟩,⟨Z923,(R u36 Z1724 36),(R u120 Z2838 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z960,Z1808,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z286,Z4027,Z286,Z286⟩,(R u21 Z1142 21),(R u112 Z2046 112),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z543,Z4143,Z543,Z543⟩,Z1341,(R Z2353 u48 48),Z3543⟩,⟨Z771,Z1580,Z2656,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3940 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R u37 Z1873 37),(R u121 Z2973 121)⟩,⟨⟨Z369,Z4051,Z369,Z369⟩,Z1190,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3337⟩,⟨Z565,(R u21 Z1452 21),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3591⟩,⟨Z809,Z1600,(R Z2697 u100 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R Z2220 u123 123),Z3439⟩,⟨(R Z616 u92 92),Z1503,(R Z2563 u58 58),Z3652⟩,⟨Z896,(R (R Z1657 u92 92) u128 128),(R u120 Z2792 120),Z3862⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3990,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u64 Z3162 64)⟩,⟨⟨Z517,Z4100,Z517,Z517⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3501⟩,⟨Z681,Z1541,(R Z2619 u59 59),Z3708⟩,⟨Z927,Z1729,(R u120 Z2842 120),(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3924,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z969,(R Z1813 u100 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4034,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,(R (R Z1364 u28 28) u59 59),(R u112 Z2366 112),Z3563⟩,⟨(R Z776 u111 111),Z1585,(R u36 Z2663 36),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3945 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2977 121)⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,(R Z1206 u56 56),Z2167,Z3375⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1470,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3610⟩,⟨(R u112 Z813 112),(R u64 Z1616 64),(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3967,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u57 Z3112 57)⟩,⟨⟨Z495,Z4082,Z495,Z495⟩,Z1229,Z2252,Z3449⟩,⟨Z621,Z1512,Z2579,Z3658⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2796,Z3868⟩⟩,⟨⟨⟨Z175,Z4003,Z175,Z175⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u64 Z3174 64)⟩,⟨⟨Z521,Z4118,Z521,Z521⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3508⟩,⟨(R Z697 u10 10),(R Z1550 u78 78),Z2630,Z3715⟩,⟨(R Z932 u81 81),Z1756,(R u120 Z2889 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3929,(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,(R u36 Z1828 36),(R u121 Z2934 121)⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z3321⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1379,(R Z2380 u78 78),Z3569⟩,⟨Z782,(R u127 Z1589 127),Z2677,Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3950 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u101 Z1894 101),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1217 120),Z2188,Z3403⟩,⟨Z596,(R u85 Z1482 85),Z2511,Z3615⟩,⟨(R u112 Z823 112),(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z3835⟩⟩,⟨⟨⟨Z149,Z3973,Z149,Z149⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z505,Z4088,Z505,Z505⟩,(R u57 Z1245 57),Z2259,Z3458⟩,⟨Z656,Z1518,Z2590,Z3665⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),Z2804,Z3873⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z3204⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2325 u111 111),Z3514⟩,⟨Z734,Z1554,(R Z2644 u123 123),Z3722⟩,⟨Z942,(R Z1761 u100 100),(R u120 Z2897 120),Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

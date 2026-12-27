import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172035) (lf 57349) (lf 57349)) (lf 11215908654132681342992) (lf 6376054855) (lf 3383707)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 15504023779) (lf 3342661)) (node (lf 2214846493) (lf 7822338331541218279556) (lf 68726792429645) (lf 3449251)) (node (lf 26940786663461) (lf 7315628109) (lf 2040055) (lf 14227767331))) (node (node (node (lf 9592613182895642705925) (lf 15772221512) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 92484965266054652776169490) (lf 136903762026697) (lf 3326241)) (node (lf 810733704834072708) (lf 35738356211759) (lf 9003074085041038983332) (lf 3375445)) (node (lf 123705863954589) (lf 127007486189767) (lf 16040911023) (lf 98965710602256)) (node (lf 385059) (lf 16040714439) (lf 8255135803) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 16711590057) (lf 53332555767885) (lf 3178801)) (node (lf 10404369013426501148690) (lf 11806208975238779502624) (lf 57731273498697) (lf 3342687)) (node (lf 29139809902597) (lf 12101532526851584983048) (lf 129757943038128) (lf 105563585773596)) (node (lf 7315234853) (lf 14027432137) (lf 139105000128700) (lf 138550545711156))) (node (node (node (lf 9887797121271134814221) (lf 16643981419) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 35738222026805) (lf 53332690051105) (lf 3473719)) (node (lf 10478164998020239958028) (lf 46734412161093) (lf 15638241449) (lf 3178861)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 2056419) (lf 10603749406)) (node (lf 7449600047) (lf 14698602707) (lf 211114286383168) (lf 109964048269376)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 11879702673) (lf 135254427492562) (lf 3522833)) (node (lf 417811) (lf 106115557073053) (lf 59930162274341) (lf 3457353)) (node (lf 53330676293663) (lf 1630279) (lf 15906676941) (lf 3187075)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 2023639) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 1482805) (lf 1117012018962530504) (lf 3211559)) (node (lf 253959) (lf 106115691307167) (lf 108202919607636519910162470) (lf 3490133)) (node (lf 106113677893777) (lf 118211393151111) (lf 16040911055) (lf 109960827043856)) (node (lf 10994736881380318609442) (lf 1712209) (lf 2056411) (lf 138549740404776))) (node (node (node (lf 4899020805) (lf 15033262176) (lf 4899020805) (lf 4899020805)) (lf 16644473000) (lf 68725718556749) (lf 3309873)) (node (lf 120407060603027) (lf 12953460897) (lf 57731273269289) (lf 3342691)) (node (lf 55528894275589) (lf 119311039013061) (lf 811091) (lf 116558702215196)) (node (lf 11611185293) (lf 123709085524113) (lf 16779231470) (lf 13422362678))) (node (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 35738221977629) (lf 6510321697) (lf 3277119)) (node (lf 103914654638229) (lf 55530236715013) (lf 16712016041) (lf 3342701)) (node (lf 56628003282983) (lf 1794255) (lf 1859763) (lf 123155906297886)) (node (lf 12819226791) (lf 1531274456545771588) (lf 3195139) (lf 125357211287616)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 123709622509781) (lf 3408153)) (node (lf 14161240211) (lf 139100905971885) (lf 13134568226422339960868) (lf 3195211)) (node (lf 53328528777233) (lf 47833655336967) (lf 15906480301) (lf 3539325)) (node (lf 97318121824421) (lf 6376005711) (lf 16712130777) (lf 98967321215016))) (node (node (node (lf 73735) (lf 15772319828) (lf 73735) (lf 73735)) (lf 169328817643556) (lf 8255152219) (lf 3424553)) (node (lf 712711) (lf 12819226783) (lf 128108608413863) (lf 3178845)) (node (lf 864779649745649808) (lf 8486430125394151096454) (lf 16040927441) (lf 126453501706256)) (node (lf 1532079) (lf 53331750363153) (lf 8389615725) (lf 13087703092))) (node (node (node (lf 4899282953) (lf 126459138850916) (lf 4899282953) (lf 4899282953)) (lf 12819341499) (lf 53332690034775) (lf 3375413)) (node (lf 837756402579759250) (lf 581699) (lf 66527500509225) (lf 3506533)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 2023669) (lf 126454307012636)) (node (lf 1433647) (lf 5839167571) (lf 16510730430) (lf 15301640246))) (node (node (lf 113809185431687) (lf 68723570810909) (lf 15101264080) (lf 3473729)) (node (lf 6375596059) (lf 97926090784102505085681668) (lf 909419) (lf 3342703)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 16712114389) (lf 136350046027806)) (node (lf 16040452239) (lf 186923151433796) (lf 3293443) (lf 136352327729216)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 3959857203) (lf 136904298930391) (lf 3244315)) (node (lf 99516339626117) (lf 9298023808194401697948) (lf 9003074085041039229092) (lf 3342667)) (node (lf 6510092321) (lf 98530627489893313900199942) (lf 1957999) (lf 3244417)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 1121531563521933528) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 4228309031) (lf 137453652033690) (lf 3244331)) (node (lf 270345) (lf 4362592305) (lf 9076843046387410583718) (lf 3211615)) (node (lf 811043) (lf 44535120453701) (lf 130857723298000) (lf 10469269532)) (node (lf 4094042157) (lf 14027448521) (lf 68726792364093) (lf 123157382692916))) (node (node (node (lf 110510650499205) (lf 15435915366) (lf 110510650499205) (lf 110510650499205)) (lf 12550824091) (lf 12913153249393756454942) (lf 3506485)) (node (lf 981886983952621714) (lf 1630403) (lf 15638257833) (lf 3424615)) (node (lf 125905424130181) (lf 745549) (lf 2056439) (lf 92369580261406)) (node (lf 4228243495) (lf 6107586579) (lf 8120967233) (lf 16643981366))) (node (node (lf 26939175837705) (lf 106115557187741) (lf 123709555343520) (lf 3178821)) (node (lf 104464343359642) (lf 117111478853765) (lf 1958123) (lf 3539315)) (node (lf 127004935774343) (lf 5436448781) (lf 16980549813) (lf 442403)) (node (lf 35737416622097) (lf 9002984002601856041108) (lf 3482023) (lf 14227767363))))) (node (node (node (node (node (lf 548869) (lf 15033983072) (lf 548869) (lf 548869)) (lf 97318524493969) (lf 1540282755446358086) (lf 3178765)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1053968771944571074) (lf 3342663)) (node (lf 2214846481) (lf 8412634141899923931268) (lf 13429720636300764741676) (lf 3473785)) (node (lf 22542605918217) (lf 14027432133) (lf 16712130791) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 136904298930377) (lf 3178789)) (node (lf 253971) (lf 11732417495893935505438) (lf 1892455) (lf 3391829)) (node (lf 106113677910161) (lf 127008023060679) (lf 1958095) (lf 9664118800)) (node (lf 483375) (lf 13893165199) (lf 2072827) (lf 125355600674856))) (node (node (node (lf 2751537159) (lf 138552827412566) (lf 2751537159) (lf 2751537159)) (lf 16711688361) (lf 68725987057749) (lf 3211569)) (node (lf 87421711769747) (lf 12953575613) (lf 57731273498665) (lf 3408225)) (node (lf 55528894308389) (lf 12101532530700077023240) (lf 1007715) (lf 10469531676)) (node (lf 12685025453) (lf 15101206733) (lf 139105000063164) (lf 12885426230))) (node (node (node (lf 86321394720901) (lf 16644923512) (lf 86321394720901) (lf 86321394720901)) (lf 33539064504349) (lf 6510338129) (lf 3522871)) (node (lf 103914654638235) (lf 55530505183301) (lf 136904835899593) (lf 3195245)) (node (lf 810742502202318980) (lf 1695949) (lf 2056403) (lf 109961766567966)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 1729450434685042752) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 97318390276241) (lf 1108004270019068102) (lf 3162391)) (node (lf 679955) (lf 139101174472877) (lf 13134568226422340206660) (lf 3490121)) (node (lf 2214830097) (lf 47834058006599) (lf 15906676909) (lf 3219847)) (node (lf 10920940888539839889416) (lf 1062963875027648652) (lf 16577781975) (lf 1925155))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 1387141674136125476) (lf 1117015867454554312) (lf 3309863)) (node (lf 450591) (lf 12953575599) (lf 13208337187768711561254) (lf 3539285)) (node (lf 123705863938193) (lf 127007486173319) (lf 16040911023) (lf 116557896908816)) (node (lf 1433773) (lf 53331750412361) (lf 2056379) (lf 12080037940))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 16644571304) (lf 51132995575837) (lf 3326257)) (node (lf 120409073885339) (lf 869299194305052832) (lf 66527500738633) (lf 3375461)) (node (lf 88253503491431971867082756) (lf 8560262142083443769540) (lf 811059) (lf 117658213859356)) (node (lf 15906218149) (lf 14027399313) (lf 137455464202430) (lf 14227767350))) (node (node (lf 918828892453707908) (lf 68723839311925) (lf 6510223393) (lf 3350935)) (node (lf 103914654638221) (lf 55531042086981) (lf 15638012073) (lf 3162479)) (node (lf 56628540153895) (lf 1925327) (lf 9224480056518695862450) (lf 125354929586206)) (node (lf 16040452263) (lf 186923151433810) (lf 3227907) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 12953460905) (lf 119311441764553) (lf 3473689)) (node (lf 945853788618653843) (lf 139100905971869) (lf 130307497681093) (lf 3244363)) (node (lf 53330676293661) (lf 56629748359175) (lf 139104127590573) (lf 3383707)) (node (lf 11879653543) (lf 7449747535) (lf 16712114409) (lf 11274731560))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 12685058213) (lf 6376087635) (lf 3457321)) (node (lf 712759) (lf 864796144299262110) (lf 131407143297191) (lf 3277149)) (node (lf 303139) (lf 8486466154191170060422) (lf 16040730801) (lf 136349106503696)) (node (lf 128655344124076) (lf 12396576851988690042896) (lf 8389615677) (lf 109963242962996))) (node (node (node (lf 92918464454791) (lf 15772450916) (lf 92918464454791) (lf 92918464454791)) (lf 12685107355) (lf 53332690034719) (lf 3391797)) (node (lf 981871590655615122) (lf 680003) (lf 15638257893) (lf 3539301)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 2056437) (lf 136349911810076)) (node (lf 3288719399) (lf 6107603027) (lf 8389599329) (lf 15435874358))) (node (node (lf 96217938927759) (lf 95509714830349899919622172) (lf 15101264032) (lf 3506497)) (node (lf 88521357615247) (lf 97926681079912863791333380) (lf 876643) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 5436448837) (lf 16712114357) (lf 138549069316126)) (node (lf 8781505959783715618958) (lf 1098997070630109380) (lf 3326211) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 136903762043081) (lf 3440925)) (node (lf 117108525670533) (lf 9298023808193998979228) (lf 8707908163813707907236) (lf 3178833)) (node (lf 87046201075363972919820304) (lf 98531217785703672605851654) (lf 1648378493627121710) (lf 85771570872336)) (node (lf 368675) (lf 6375989263) (lf 2056315) (lf 109962437656616))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 1396149973036711974) (lf 53332555817045) (lf 3309867)) (node (lf 18790744072) (lf 35738221944865) (lf 9076870068535266164902) (lf 3244383)) (node (lf 1351717) (lf 40136939708425) (lf 130857723297968) (lf 92369446043676)) (node (lf 3288702989) (lf 15101206735) (lf 14020088513050138345532) (lf 125356405981236))) (node (node (node (lf 110512261111941) (lf 15772467302) (lf 110512261111941) (lf 110512261111941)) (lf 16845856923) (lf 12913148743045081579550) (lf 3522869)) (node (lf 1286173) (lf 1728707) (lf 128108608430249) (lf 3457383)) (node (lf 99517413499013) (lf 647235) (lf 2023651) (lf 98966650126366)) (node (lf 3154436111) (lf 14430150867) (lf 211114555015264) (lf 16912449590))) (node (node (lf 82209907429028706310520840) (lf 139101174472891) (lf 1859683) (lf 3195205)) (node (lf 104464343359630) (lf 125908377247941) (lf 1925347) (lf 3252619)) (node (lf 95668787273862) (lf 6241755205) (lf 16443547861) (lf 12885426211)) (node (lf 35737416605737) (lf 1098995421161226388) (lf 3514795) (lf 14228676692))))) (node (node (node (node (node (lf 286727) (lf 15301640259) (lf 286727) (lf 286727)) (lf 11879702697) (lf 1108004270019068102) (lf 3195149)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 1876069) (lf 3375433)) (node (lf 4362346527) (lf 8412670170696942895236) (lf 13429788191944845393964) (lf 3506553)) (node (lf 26940786663433) (lf 15906513101) (lf 16712130775) (lf 15033172003))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 1008925627905638600) (lf 3309861)) (node (lf 450579) (lf 106115691405471) (lf 13208364209916567371846) (lf 3424597)) (node (lf 123705863954577) (lf 118210990497927) (lf 1958063) (lf 105562780467216)) (node (lf 876591) (lf 16040714383) (lf 16980599003) (lf 126455112319016))) (node (node (node (lf 4899020807) (lf 125359358771296) (lf 4899020807) (lf 4899020807)) (lf 12886376616) (lf 53332555767837) (lf 3244337)) (node (lf 102815008792731) (lf 12953575585) (lf 66527500755017) (lf 3490145)) (node (lf 55528088969221) (lf 12101532530700077006856) (lf 1007699) (lf 13087506460)) (node (lf 15906250925) (lf 14027432081) (lf 1139548161054703804) (lf 548918))) (node (node (node (lf 95118293082253) (lf 16912449643) (lf 95118293082253) (lf 95118293082253)) (lf 68723570860085) (lf 6510338081) (lf 3244349)) (node (lf 103914386186389) (lf 55531042054213) (lf 128108474212521) (lf 3244397)) (node (lf 1026915284316102788) (lf 1794253) (lf 2056371) (lf 116558836432926)) (node (lf 11879702695) (lf 14698569875) (lf 3162371) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 1925187) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 135254427492550) (lf 3277079)) (node (lf 10403094675) (lf 139101174472861) (lf 13134568226422340206628) (lf 3539273)) (node (lf 4362346525) (lf 56630151028807) (lf 16980484301) (lf 3416479)) (node (lf 10920940892388331929608) (lf 1695823) (lf 2039929) (lf 16643981347))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 169328817643570) (lf 1794139) (lf 3375401)) (node (lf 712735) (lf 12953575583) (lf 13208364209916567142438) (lf 3359063)) (node (lf 123708011454621) (lf 127008023044231) (lf 16040960209) (lf 117657408552976)) (node (lf 1532077) (lf 53331750395977) (lf 16846119099) (lf 105565196386356))) (node (node (node (lf 4899086345) (lf 136354475212896) (lf 4899086345) (lf 4899086345)) (lf 4094124083) (lf 68725718556701) (lf 3277107)) (node (lf 102815008776339) (lf 1597507) (lf 66527500738601) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 679987) (lf 123155772080156)) (node (lf 15906349229) (lf 15101206673) (lf 16779231422) (lf 14362001462))) (node (node (lf 87420906365063) (lf 68723839311901) (lf 12986944728738600452128) (lf 3408193)) (node (lf 846764701413179532) (lf 55530505150469) (lf 9150634525732254580904) (lf 3211631)) (node (lf 56627600613383) (lf 1794243) (lf 16980582645) (lf 126454441230366)) (node (lf 12819226767) (lf 186922681647172) (lf 3252619) (lf 12885778496)))) (node (node (node (node (lf 106662426886276) (lf 16913031292) (lf 106662426886276) (lf 106662426886276)) (lf 12953460881) (lf 136903762043093) (lf 3490073)) (node (lf 99516339626131) (lf 139100905906333) (lf 130307497435301) (lf 3260747)) (node (lf 4362346513) (lf 56630687948871) (lf 130307497500845) (lf 3178881)) (node (lf 11879653541) (lf 6375989319) (lf 16712114393) (lf 105564391079976))) (node (node (node (lf 319495) (lf 138552693194836) (lf 319495) (lf 319495)) (lf 12685058197) (lf 14698569883) (lf 3522857)) (node (lf 5838921759) (lf 1581121) (lf 9076870068535266394310) (lf 3342685)) (node (lf 319523) (lf 8486466157489704943750) (lf 15906709713) (lf 138548129792016)) (node (lf 1417261) (lf 12396644407632502292496) (lf 8389501021) (lf 116560312827956))) (node (node (node (lf 110510650499207) (lf 136354743648356) (lf 110510650499207) (lf 110510650499207)) (lf 16845873339) (lf 53332690001999) (lf 3424565)) (node (lf 981886983952629915) (lf 811075) (lf 16712016103) (lf 3359079)) (node (lf 125905692598437) (lf 647245) (lf 2007267) (lf 138548935098396)) (node (lf 4228259887) (lf 5704933395) (lf 8389599297) (lf 876598))) (node (node (lf 113810124972175) (lf 95509714816837451367415836) (lf 15101198496) (lf 3522881)) (node (lf 105014166282395) (lf 125907840344261) (lf 1007723) (lf 3359091)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 16980549861) (lf 11274616867)) (node (lf 1450033) (lf 972894631594852500) (lf 3350935) (lf 13422362691)))) (node (node (node (node (lf 4630618117) (lf 125357748158536) (lf 4630618117) (lf 4630618117)) (lf 3959873587) (lf 123709622493385) (lf 3490077)) (node (lf 117110136348821) (lf 1564735) (lf 9003056068993060733092) (lf 3211601)) (node (lf 88521357631633) (lf 98531217821735768159698950) (lf 1958119) (lf 86871082516496)) (node (lf 483373) (lf 14027448519) (lf 8389615707) (lf 116559507521576))) (node (node (node (lf 13355835527) (lf 14362173526) (lf 13355835527) (lf 13355835527)) (lf 12953493673) (lf 68725718605909) (lf 3440943)) (node (lf 1269787) (lf 4362575905) (lf 1908841) (lf 3277151)) (node (lf 29140078370853) (lf 12101532530700077023300) (lf 130857723101360) (lf 98966515908636)) (node (lf 7315267629) (lf 14027448465) (lf 139105000128748) (lf 126455917625396))) (node (node (node (lf 110512261177481) (lf 136354877866086) (lf 110512261177481) (lf 110512261177481)) (lf 9224227824150620029082) (lf 1843297) (lf 3359031)) (node (lf 10478020867438799962124) (lf 1859779) (lf 16712016101) (lf 3506535)) (node (lf 125906229502117) (lf 745551) (lf 2023635) (lf 10603642910)) (node (lf 7449468967) (lf 14698586323) (lf 211114555015232) (lf 12885450816))) (node (node (lf 6493974569610265067656) (lf 103916399665309) (lf 6913040483) (lf 3227973)) (node (lf 104464276209806) (lf 125907840311429) (lf 2056427) (lf 3375481)) (node (lf 126455515504774) (lf 7315497029) (lf 16443547829) (lf 1597475)) (node (lf 35737416572945) (lf 1098997070629994644) (lf 3522821) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460911) (lf 118761685926086) (lf 3244301)) (node (lf 221203) (lf 139101174472885) (lf 55531981545509) (lf 3408201)) (node (lf 6509830175) (lf 8412670172895966150788) (lf 16980484325) (lf 3539321)) (node (lf 26940786647049) (lf 15906480325) (lf 2023655) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 102266662445202) (lf 1117015867454570708) (lf 3162407)) (node (lf 712723) (lf 12953575611) (lf 13208364209916567371814) (lf 3473749)) (node (lf 123708011454623) (lf 127008023109831) (lf 16040714415) (lf 9664225296)) (node (lf 876603) (lf 1071971074416623758) (lf 16980598971) (lf 136350717116456))) (node (node (node (lf 2751537157) (lf 126458870415456) (lf 2751537157) (lf 2751537157)) (lf 16644571316) (lf 68725987057693) (lf 3260721)) (node (lf 120407194837147) (lf 12953559201) (lf 66527500754985) (lf 3514795)) (node (lf 55528894341157) (lf 114912455614661) (lf 1007667) (lf 109961632350236)) (node (lf 12684992677) (lf 15101206729) (lf 139104597409980) (lf 1597494))) (node (node (node (lf 112710479126669) (lf 16913358972) (lf 112710479126669) (lf 112710479126669)) (lf 35738221977645) (lf 6510321745) (lf 3326269)) (node (lf 103914386186381) (lf 46734143692805) (lf 16712016073) (lf 3309933)) (node (lf 1368103) (lf 1925325) (lf 1859795) (lf 117658348077086)) (node (lf 12819243183) (lf 1744981) (lf 3187075) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 12953460909) (lf 135254360342726) (lf 3375385)) (node (lf 12013756563) (lf 103915996946589) (lf 13134550210374361710628) (lf 3162443)) (node (lf 6509830173) (lf 56630687899719) (lf 16980484269) (lf 3441021)) (node (lf 10920940892388331913224) (lf 5436465223) (lf 25233924200) (lf 16912449571))) (node (node (node (lf 1105927) (lf 14227955796) (lf 1105927) (lf 1105927)) (lf 169328347856932) (lf 6376104027) (lf 3408169)) (node (lf 450567) (lf 12819325087) (lf 13208364209366475784230) (lf 3490135)) (node (lf 123708011454609) (lf 7896134315035445444742) (lf 16040960177) (lf 123154966773776)) (node (lf 1925293) (lf 44535388905489) (lf 2072701) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 138553498501216) (lf 40134926016521) (lf 40134926016521)) (lf 4228341811) (lf 105181121531399715726917660) (lf 3309875)) (node (lf 120409073901723) (lf 565315) (lf 57731139051561) (lf 3457381)) (node (lf 88255274414894044026257412) (lf 8560262138234951729288) (lf 1666398938913718322) (lf 125354795368476)) (node (lf 8707709976289488437388) (lf 1728595) (lf 16779165886) (lf 15033172022))) (node (node (lf 96216999387271) (lf 33538661785629) (lf 123709622460577) (lf 3440961)) (node (lf 4228112411) (lf 55531042021381) (lf 893035) (lf 3285391)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 16712114405) (lf 10604077086)) (node (lf 16040583343) (lf 1531274456545771588) (lf 3260675) (lf 15772155968)))) (node (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (lf 3691421747) (lf 123709622509769) (lf 3522841)) (node (lf 117110136283283) (lf 7084401006900703232156) (lf 9003074085041039229124) (lf 3293515)) (node (lf 6509830161) (lf 56630687883271) (lf 9298226494919463764140) (lf 3211649)) (node (lf 15637749925) (lf 7449731143) (lf 16712016089) (lf 11274838056))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (lf 9002857884217955877012) (lf 16846119067) (lf 3162411)) (node (lf 10256777044239291924486) (lf 35738356260897) (lf 9076870068535266394278) (lf 3162463)) (node (lf 417827) (lf 1646665) (lf 15906513073) (lf 86871887822876)) (node (lf 3288703013) (lf 123709085573321) (lf 8389369917) (lf 117659824472116))) (node (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 12819325083) (lf 53332689936415) (lf 3473717)) (node (lf 981886983818403986) (lf 1614019) (lf 15638257865) (lf 3408231)) (node (lf 125906229469349) (lf 630851) (lf 2007251) (lf 10603487262)) (node (lf 7449485359) (lf 6107619411) (lf 8389402689) (lf 1925174))) (node (node (lf 927837190414786694) (lf 106115557187765) (lf 123709555343520) (lf 3547567)) (node (lf 87971601793166) (lf 125908377215173) (lf 1941739) (lf 3506547)) (node (lf 127005338443943) (lf 7315529805) (lf 16980549845) (lf 12080021539)) (node (lf 35737416622121) (lf 1098997070630109332) (lf 3416479) (lf 13423370312)))) (node (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 3959840787) (lf 136904298930389) (lf 3522845)) (node (lf 117110136283269) (lf 35738356244535) (lf 9003074083391570215076) (lf 3293521)) (node (lf 106113677910173) (lf 118211393167559) (lf 16040911055) (lf 92368640737296)) (node (lf 876589) (lf 16040730831) (lf 8389615675) (lf 117659019165736))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 16711688373) (lf 51133398294557) (lf 3522863)) (node (lf 32437673631771) (lf 4362477601) (lf 66527500755045) (lf 3318163)) (node (lf 55528357437477) (lf 12101424440460528091144) (lf 130857454665904) (lf 10469425180)) (node (lf 3020201997) (lf 123709085556937) (lf 1139548161054703804) (lf 136351522422836))) (node (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548349) (lf 6510338141) (lf 3408183)) (node (lf 10478164998020239958042) (lf 1613893) (lf 15638241481) (lf 3539303)) (node (lf 125905692565637) (lf 745539) (lf 2023603) (lf 105563719991326)) (node (lf 4228243471) (lf 14295916691) (lf 211114554818624) (lf 13087801408))) (node (node (lf 7674638247921714299016) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 1318945) (lf 125908377182341) (lf 1941613) (lf 3408249)) (node (lf 1384489) (lf 5167947789) (lf 16443416757) (lf 13422362659)) (node (lf 11215841098488869093392) (lf 1761367) (lf 3547567) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ca435c30f0805 0x1b32153c2a70556 0x154c2e1486d8e1a 0x85c11645c38b8e) (w 0x21be2c484048b8f 0x1972356c7130d59 0x155425048718e26 0x7c403b449b8936)) (q (w 0x1ac038807e83e3 0x158c2e4406b86de 0xac18140718aba 0x16f41f983f70a0e) (w 0x1fe1ee85770b4a 0xfd61fe855707e9 0x15dc2de856307ed 0x12862d185bc87fb))) (q (q (w 0xf441f548738aee 0x21de2c4840890eb 0x101e203855d0819 0xbe41fc4879863e) (w 0x9a411643f9813e 0x21f62b684a090f7 0x1dca43fc5590b79 0x220642787f3024e)) (q (w 0xa9615282a90365 0x1702154c47d0949 0x1c0430d48838b46 0x1c34336461b8caa) (w 0x221638586908cab 0x220a443c3c708e1 0x15e44414889850e 0x153a446c2871117)))) (q (q (q (w 0x166237ac6010dea 0x15c42cc488f8ada 0x168c14885c09123 0x225615881b29127) (w 0x1ed444bc3db10ed 0xab42e648998f6e 0x227643886509137 0x12f4253489f8476)) (q (w 0x228e38686a29143 0x1e543f084e50fd1 0x229619184b889cb 0x194a362c6c70d89) (w 0x8ba32ac2c10caa 0x1a92453c5f70ca6 0x168c2df46a58e02 0x1624192840c9153))) (q (q (w 0x22ae25f8844881b 0x8ea456c50d10e5 0x8ea0edc1df03b6 0xf1c23c41df8cba) (w 0x22be10b822e8cbb 0x22c62b9856d0f81 0x1872459c5070b85 0x15dc3da45fb8bf6)) (q (w 0x1afc34b461d8af2 0x22d60d483610c76 0x170245bc3250029 0x97c2e048b98aee) (w 0x227e44f88ae9177 0x22f6329870d0dfd 0x3ea44fc217113d 0x15e42e048bf855a))))) (q (q (q (q (w 0x15dc1fb48c18526 0x231638686529187 0x170a408c8110029 0x1b1c32c48c78a1a) (w 0x1bcc35348c98d52 0x232e24783ed0d9e 0x223a466c5a31181 0x1b1c354488f8b02)) (q (w 0x22de16c88b68d53 0x1bfa467c4ff0b85 0x234e1f688d19146 0x10e246ac7130da9) (w 0x15341f648d78b4a 0x18ee31d81a891b3 0x10e246dc5771105 0x1292064c3e50192))) (q (q (w 0x15021f2c6010daa 0x237e28788dd841a 0x170245fc127117d 0x154c2e648e18ab2) (w 0x18c4380866e91c7 0x19be17b849c8c63 0x8b22d6c5ad0ad5 0x10842cc48e58a9a)) (q (w 0xd8444286ec91cf 0x23a62d185c88ddb 0x18e4475c6fb0bd5 0xa440d948ed800e) (w 0x23ac349429184fe 0x1a1a475c361000e 0x10e2477c6a30e1a 0x85c11d48f1818e)))) (q (q (q (w 0xa0414a81b291e7 0x23d60a1848e852b 0x122a2f9c5f50be5 0x1a8c36683e90a92) (w 0x1b1c35745f58bee 0x1b362d2856a8d5f 0x1f8247bc3a90a7d 0x1f0a47cc7e905ca)) (q (w 0x142424b48fb8bae 0x23fe12f82ca91fb 0x14ec1ce851106dd 0x64c480c2d90a7e) (w 0x16ac0f4817b0366 0x17242e884fd0b52 0x12cc258803f0b06 0x14fc0e285388963))) (q (q (w 0x15c420a8598838b 0x14e40e285168967 0x24162d581b29207 0x1a2a483c1f50a7d) (w 0x17fc30b468b8d8e 0xfa2484c0bb0c2f 0x1a94387490b85ca 0x17b42f580068d4b)) (q (w 0x77e30081de8bd7 0x2ea2f6c56f092d 0x15341f546018c22 0xd02486c22f0e1f) (w 0xe1428b490f91de 0xd0228bc53b0a7e 0xf842d64911899e 0x244602889108b5b)))))) (q (q (q (q (q (w 0x244e3d982e50f75 0x24563e882e50f91 0x198a31ac5ff0c69 0x5dc0d946638bfe) (w 0x17fe2ff865a922f 0x23b40d4465b915e 0x18e631c81a891db 0xd0248cc54b0475)) (q (w 0x1a4c1b0491b80a2 0x9de13b81b28d27 0x9f6147827d0365 0x5ea48ec7ef0e82) (w 0x64e29f81e50326 0x1a242fc86130175 0x247e2d488f08bf3 0x17de2fb86a307e1))) (q (q (w 0x1722351c2690b8d 0x141c24c49218b52 0x194c38686109247 0x1c3643686868ca7) (w 0x18ba492c8d9045d 0x1bcc344492790da 0x23e04782268d13 0xfb2113c065039d)) (q (w 0x13438f492991de 0x144c24c492b80a2 0x4640878740925b 0x24c64518610925f) (w 0x1a499c0bb07da 0x18ca2f2c5e70bca 0x18ce30985e78de6 0x241249ac5ff045d)))) (q (q (q (w 0x4dc117490589fa 0x168c2e549378266 0x24ee056875c9273 0x24f605d8653045d) (w 0x24fe0a184cf0315 0x1d624a0c0650101 0x24fa4a1c76300a2 0x1c4c342494580a2)) (q (w 0x1c4e389862c928f 0x15aa4a4c3db0811 0x1ae24a5c25b04b2 0x221622d8361110a) (w 0xa6a13bc28304ed 0x123214cc299035a 0x14ea14dc22f0a96 0x6324a6c53f070a))) (q (q (w 0x1524252494f80a2 0x254e226887492a3 0xd124aac44d07d5 0x23bc1a249578d0e) (w 0x144025872891df 0x9e414481b292b3 0x256e47c83ec84f3 0xd0233dc70b0cf5)) (q (w 0xefc23c495d8e1a 0x1a9635285ba92bf 0x1b1c368496187de 0x1b6e37986da92c7) (w 0x1b524b2c3bb08ed 0x23241f747138e26 0x1b3e37986ce87df 0x972379c3090955))))) (q (q (q (q (w 0x10444a4425d818a 0x1344263881e9293 0x25a628385be92cf 0x14fa4b5c51d0b91) (w 0x1a4b6c4df078e 0x1b404145f38be6 0x25c628c85ca92df 0x19d24b9c47d094d)) (q (w 0x11f425546758cee 0x172a4bbc30f12eb 0x135c1a84979920a 0x258c30a497b878e) (w 0x1b544a3834092c7 0x1b6638086d88dab 0x1c06145827b0365 0x1cfa4a3c4810969))) (q (q (w 0x24124bec7db04da 0x25fe2e885cd0a4a 0x2d43ed4895912a 0x158424f49818ee6) (w 0xabc2e649838b7a 0x17424c2c9050366 0x215a2e7c5cf0ab2 0x5922e8c82505ca)) (q (w 0x7c24c3c0270392 0xb6419a41f1874a 0xcc616c8330866b 0xcba1d2c2dd0905) (w 0xb5c183432f85b2 0xc0616b8300860f 0xc12181c2d70605 0x105c43c430585ae)))) (q (q (q (w 0xcce16c83328907 0x23a259c5850965 0x13bc282408f84b2 0x140e277850284b3) (w 0x5c20b9c13502e5 0x4d40ba4171826a 0x88609b822082eb 0xc62179c2cf05e5)) (q (w 0xb4418e431985a2 0xc6e168831a863b 0x146a0a5c1330295 0xb3c178450589e2) (w 0x11fe279847e85e3 0x53a0a6c1330299 0x15e4449414f8266 0x15ee2bd866e8a37))) (q (q (w 0x25da337c5751259 0x15d44c148798982 0x6be0d789009127 0x1aa03fc36d00fd) (w 0x17c4003406b8022 0x17a62f480068be3 0x82003c5ef000d 0x18dc0d440218bfa)) (q (w 0x17be31e81e28353 0x8820f1c63f03c5 0x193c11045fd8c9a 0x18de34783608443) (w 0xd8231ec69106c1 0x1a5c1b0463f8d2a 0xd8634c83608c9b 0x153a23fc6c908fd))))))) (q (q (q (q (q (q (w 0x1bdc2a7464f8df2 0x185636386148a9f 0x182230fc6770c3d 0x19dc01046098cee) (w 0x78e33b81e28043 0x189a305c7090c15 0x1c2435b46278e12 0x1a3e38486ea8cef)) (q (w 0x18da0d4c7090351 0x1c2c30246378e12 0x1a4638586e28c0b 0x18f22f4c70b0bd1) (w 0x1bec33e463d8e16 0x191e37786468cfb 0x18fa003c6ef000d 0x1afc33f463f8dde))) (q (q (w 0x1a5635f869e8cff 0x19322f8c6bf0be1 0x19ac333464d8d7e 0x188633586208ccf) (w 0x52325c66b0c95 0xb5c00a42db85b6 0x19ae3be801485af 0x52166c2cd0029)) (q (w 0xb7400a42d985b2 0xdb61b6801485bb 0x5234bc7990029 0x1fdc00a4699900e) (w 0x1ade3fd80148d3f 0x5235fc7df0029 0x1ffc00a46c7902a 0x1b8e3e380148d93)))) (q (q (q (w 0x52375c80b0029 0x1ec400a46ef9006 0x563a280148def 0xdba009c01306dd) (w 0x441b7400d801a 0xdbe09c847e8023 0x1aa03fc36500fd 0x152c117406b8012)) (q (w 0xa6e0a1829a86cb 0x207223fc1430921 0x23b237cc4d1099a 0xd4a37dc21b0432) (w 0x1c261e384df05ee 0x3400880131021 0xf0c29c470b90c6 0x7342e047458a12))) (q (q (w 0x1e6645e822c8efb 0x22d23d8c8d30b1d 0x123c27781bd06fa 0x147429d47c7891a) (w 0x7bc15947df89b2 0x1fde2d188e90b9a 0x1fee41584cb102d 0x20923ffc3bb08e1)) (q (w 0x2412401c8570996 0x172c25b850b02ee 0x12042c3851d0fbe 0x19e4178480789c2) (w 0xf541e988ea9017 0x234e2fc8344902b 0x2ec480c93107e1 0x8b2498c445125b))))) (q (q (q (q (w 0x25de46288a311b2 0x23b60b4816d11d9 0x2124c1c5a30b99 0x4ec4c3818f0082) (w 0x2942f5498782fe 0x262e2b1840a9313 0x9724c6c16b12e5 0x8e40c6425d8446)) (q (w 0x4d409981888473 0x23c61f088f0931f 0xf8c04949918b4a 0x24e04a80c3044a) (w 0x183211cc6350471 0x17ca306c0b7000e 0x29405d80470086 0x265621d83e89327))) (q (q (w 0x22a24cbc5891305 0xb54402848b09fe 0xab43ae4999859e 0x26762d385c09337) (w 0x265a4cfc06d05ad 0x51417849a1855a 0xc0a4d1c48b091a 0x104c1c38237005a)) (q (w 0x170c1fb83fb0aca 0xf6c2bc809d0b82 0x269e0b584aa934b 0x26a604b809f0599) (w 0x1afa4d5c31f10dd 0x1afe00680110026 0x4d409980b90315 0xb941a240b98c6a)))) (q (q (q (w 0x16404249ad80a2 0x1544b7406380c6 0x26c615682ca935f 0x1e1a4d9c10f0e7d) (w 0x26d60998139091a 0x1b1a4c4c0af1311 0x11f40ba49b780da 0xc8c154885e9373)) (q (w 0xa418149bb8612 0x27407683fb0712 0x104c1fb40ed8afe 0x1f844dfc09d137b) (w 0x27061ed857f0e82 0x204603189af1021 0xfa21fcc57f07f1 0x1b1a4e1c2d3059e))) (q (q (w 0x24c1e58063135e 0x26be3aa87730e6a 0x8024e2c50f1151 0x265a0cfc19f034a) (w 0x696454850f054e 0x18d402180350315 0x272628782a6938f 0x43c0838117135d)) (q (w 0x47c4d849af81fe 0x96434886429397 0x27360de83770402 0x273e31b86e104b1) (w 0x74c4e8c0470315 0x192c33f820105e2 0xdf412c86e90dce 0x273a244c1bd0912)))))) (q (q (q (q (q (w 0x26943b246e789de 0xa9416549cf850e 0x18dc34d49d38a1e 0x18f416a89a28d37) (w 0x27561d9869d0cf6 0x12442a581810475 0x21b438386630916 0xc8c20249d78dfe)) (q (w 0x6f412c49d98b16 0x275427989a293b7 0x1a7433d869113b6 0x104c204467b8766) (w 0x147447449d587b6 0x2ea4eec7d30b16 0x2bc2f489df808e 0x276c4da89e1814a))) (q (q (w 0x19ec34e835f0d22 0x21b438386170766 0xb3c48843b38dfe 0x191c0cf467b85a2) (w 0x67e22d88850d7a 0xa14442c9b10eb9 0x27960ea823a93c7 0x279e09a81330315)) (q (w 0x14f24f4c1231361 0x122c40484ff0a3a 0xb4416782d50952 0x1bf446a86ff10da) (w 0x62c4dc848e93d7 0x27764ee87da9373 0x2ea4f6c0370955 0x27c624689ef830e)))) (q (q (q (w 0x2ec1ea8043016d 0x182c30a86a907d6 0x2de2c787050c82 0x182e0eb81d312e5) (w 0x1bf446a80b70402 0x17a205bc9dd0b1e 0x27ce1008643015e 0x7540e9870f0475)) (q (w 0x2944e189df13e6 0x1bfc33186171146 0x2de05b858f0e0e 0x1234387c6cf0e05) (w 0xfaa4fac47d0b1e 0x228c436848d0a92 0x6f40db858f0dfe 0x1dec4d0875693ef))) (q (q (w 0x2de4fb80b70f1e 0xfac1f882eb1029 0x228c4ef89f79386 0x1c1c30b80a90dfe) (w 0x27e605587d50b1e 0x6962bc82870349 0x27ee3c5878f0ef6 0x25cc4ed818113e9)) (q (w 0x182c22d850506b2 0x27f62c786fd11aa 0xe544ffc3990949 0x1a4433b868f13fa) (w 0x182c10086430c82 0x11f42c786fd11aa 0x514176848e8cef 0x116c35d819f0bd6))))) (q (q (q (q (w 0xd5c4ed89d6833f 0x2bc2a5819f059e 0x7540e980a50476 0x1af434886470402) (w 0x1c1c331845b0d72 0x190a0cfc6ff10da 0x191e30b820113c2 0xd0c4d146bb86be)) (q (w 0x1a0c374831d13b6 0x61c0a285f30d02 0x62c0288488863b 0xc74244c48d091e) (w 0x29411d80af0a96 0x18d433181d503a6 0x1a2c37f886d0e0e 0xd6435d858f0e0a))) (q (q (w 0x1c1c33b819f06be 0x185c4f7419f8b1e 0x8ec2a584890e0e 0xd6c32381d503a6) (w 0x198c31a886d033e 0x27742c787070dfe 0xbc20cfc9fb0cee 0x1a0405d831d80a2)) (q (w 0x277c1ac835f8be6 0x116c1aa835e8913 0x277c2f986c10912 0x123424882d5014a) (w 0x1bfc30b89c710da 0x27d44ee858f0e0e 0x2dc0cf81bd036e 0x277c18e40b793f6)))) (q (q (q (w 0x74c4f784910316 0xd8433e864b0402 0x27720cfc6e70d26 0xa143aa431d8c16) (w 0xbb44dc435f850e 0x19042f48627008e 0x28c18e82010c86 0x2354054819f13de)) (q (w 0x1bf430b863510da 0x27ec2c787070dfe 0x27d44ee419f8faa 0x1f140cf81bd036e) (w 0x114c22b89f90156 0x27ec2318465016e 0x27b205bc5d90ba6 0x2424383419f806a))) (q (q (w 0xc7602582ed8b1e 0x163a229c6ff0b1d 0x2da231c6150e0a 0x173205bc465063a) (w 0x278c4d944658b12 0x27344f8448981fe 0x2354362860b08da 0x1bf4382861710da)) (q (w 0x11f42c787070dfe 0x7d43e1848913ba 0x7d43e18489063a 0x1dcc4e78736863b) (w 0x12261af82cb055a 0x12243f988cd125d 0x802244c10f01fe 0x12340db818113ca)))))))) (q (q (q (q (q (q (q (w 0x17ac32286e513b6 0x15342a482ef05d6 0x2bc05283eb07e2 0x45c05c84891386) (w 0x123205cc66303ea 0x61c2a4837313b6 0xbae05d83eb07e2 0x185c4e189930dd2)) (q (w 0x1c1c37f886d1146 0xdcc17844898b1e 0x191e1bb89da8c83 0x1b9434086410922) (w 0xeca320c5eb0be6 0x61c320835b06ae 0x1bfc4368051008e 0x2bc24482ed0b1e))) (q (q (w 0x21b445180b9014a 0x174c2c787070dfe 0x27344da43b38bb2 0x17641d984898342) (w 0x163c37f886d0ba6 0x13de27b89c88767 0x19de2bc89971152 0x122a340c51d0a7d)) (q (w 0x12c05d46bb88fa 0x2e423683b30d7b 0x185c451886d0d8a 0x163c38386ff0e0a) (w 0x2e62e985d9063a 0xbac05185eb0dc9 0x21b44e189df0152 0xb5424642eb9146)))) (q (q (q (w 0x14402381870c82 0xc7605480bb0146 0xc721d9c0510315 0x27bc4e84641939a) (w 0xc72360c6e10bca 0x27ac05186c10c8e 0xbac32081d703a6 0x2a423683a90912)) (q (w 0x185c31a886d0d8a 0x163c38386ff0e0a 0x24e2175c10703ea 0x22343e1431d9392) (w 0x163a320c7db0913 0xbb24c9c5e70e06 0x2e4175804b020e 0x2de2ec85d3016e))) (q (q (w 0x2e61bd83810921 0x17a2175c3db1379 0x170a248c0af014a 0x15942e049a393a6) (w 0x22343f649b3846e 0x124432149b590ca 0x11a405b44918402 0x26f64e087e29373)) (q (w 0x26ca1c0c3810915 0x14742e749b38af2 0x61e0c382ec9383 0xbaa4e4c57f1069) (w 0x209441a82eb8afe 0xa8c0ce89f2939b 0x12342a5823b03aa 0x1c360866913b6))))) (q (q (q (q (w 0xbb4023804b030a 0x21b405c80a50156 0x198c30b8635138e 0x19042c787070dfe) (w 0x2de05b89b9030e 0x2e63c7888d0ef5 0x2dc409888d0fb9 0xc8c25a40b78172)) (q (w 0x67a0c2c51d09ae 0x176405b418788fa 0xa8e0288342816f 0x19a62bf83db137d) (w 0xb5a360c3ab0685 0x19a439b49b9805a 0x2ea334c7630eca 0xbac3e449bf80a2))) (q (q (w 0xec41a242eb8f96 0x2de2e980b6938f 0x1a62045c08b07d5 0x1a6600680130022) (w 0x214c2e981a510ad 0x2dc2ec87e9034b 0xf2c26b834c816f 0x209439a885f1376)) (q (w 0x1f2c04e82ea9377 0x15e44e442eb8e7e 0x20d404f86c69393 0x1d0414989a4939f) (w 0x63a4d2c7f30fc6 0x1c12319c0bb0c66 0x174c32049d18d16 0x4a407649d38bb2)))) (q (q (q (w 0xf6c1fb84130e52 0x147425d49d7850a 0x1b435b49dd8b12 0x2744eb49e18126) (w 0x25c20682d693af 0x104c1fc83f707e6 0x26fc3f049e587b6 0x27964e487e313ca)) (q (w 0x27364e488891399 0x25ba4f5c8831049 0x1dcc1e582150246 0x220c4b7c735139e) (w 0x273404b89c913d6 0xa1c4b78824939f 0x273404b80ab139e 0x2724444883492df))) (q (q (w 0x144025896e939b 0x185c4f289cd0082 0x174c05d858f0e0e 0x274c2c787070c2e) (w 0x23343f9496f8bb2 0x264c0c749cd8e82 0x110c2ec8640939f 0x1bc36349d392de)) (q (w 0x219c11182250366 0x2ac036877290cf 0x219c11b80950d8e 0x261c041808500ca) (w 0x4a41e5821500c6 0x1041af87550e6a 0x81c0d940958096 0x27ac441809490cf)))))) (q (q (q (q (q (w 0x163c383863506be 0x24c4db409580a2 0x26de0558772930f 0x8540318083130e) (w 0x209439a81290796 0x12c04a85790eaa 0x273405d804100a2 0x274c2c787070c2e)) (q (w 0x17644b78443088a 0x27840414095816e 0x205c1e5821500c6 0x261e4eb872b00c7) (w 0xfcc0418097133d 0x8541ed83f907ee 0x1c6c3a484130796 0x1d221fcc9870e8e))) (q (q (w 0xfe42bf872b00c6 0x104028866900c7 0x15402c86b687f3 0x275c049872b102e) (w 0xfdc04b8014930f 0x104c02c805507b6 0x261c3a3871b0e92 0x20b426b88a4802b)) (q (w 0x15442aa857f102e 0x18c175816b002a 0x268a00ac1670cd2 0x20843948763042a) (w 0x8544d74055904a 0x25202cc1170e6a 0x174c4d2406388d2 0x174c44187f2812b)))) (q (q (q (w 0x11a63f786be85d7 0x1624334c52511d1 0xbac2e987f30522 0xbb2175c5d90fde) (w 0xddc2fa46bf80a2 0x19a4148437386e6 0x17642e987f28cd3 0xbae17585790e37)) (q (w 0x26344dd82870ced 0x22c22b83990c1a 0x270c1f889f705be 0x1bfc37e88a311aa) (w 0x277c15a89b50172 0x163c02580430082 0x129444489ba88af 0x15241c9838f05be))) (q (q (w 0x11b41f589f707e2 0x1c1445188d50d8a 0x26d405c86ff0dfa 0x10c02089df056a) (w 0x2ec22b858f0096 0x226c3b940b988c6 0xad4055864088af 0x15442a9857908ae)) (q (w 0x25bc03185d30172 0xb9449640b985d6 0x25bc05c805105d7 0x264c0c640b980c6) (w 0x564de83f9002a 0x25608781190129 0x3b21fcc2150e45 0x20d43aa846387b6))))) (q (q (q (q (w 0x174c4e4835f1106 0x2dc00a8337012a 0x41c08c810f01fe 0x92a00ac0b9022e) (w 0xe4475409582fe 0xf4c1ea83730756 0x6341f489ad0682 0x1c1431a88a30d16)) (q (w 0xb9402887070dfe 0x154445805886e7 0x43c07f85d306be 0x15604a8117020e) (w 0x17d44e184ef06e5 0x163c17286ff1146 0x1444e78133028a 0x2dc05c801500aa))) (q (q (w 0x13cc245401580c6 0x148c474405589de 0x18e36d870280b3 0xef404040b78b1e) (w 0xc9c1d340b980ea 0xd7e03a83bd0a3e 0x1fa21b9c01305b1 0x17d600a84ef8bb2)) (q (w 0x47c4bf820f0595 0x143c0e74641855a 0x6942fa467780ca 0x13342774015802a) (w 0x5426681a5002a 0x696334888a802b 0x13be0fb81fb0c75 0x17d600a85d90fc9)))) (q (q (q (w 0x4c00680110d91 0x22344214669907e 0x5600a85f50ba6 0x147420785670969) (w 0x17d62c584d70646 0xfa2362c3db081d 0x101c1e78309121e 0x20cc21582e50812)) (q (w 0xf4c1f447039046 0x229648486de9113 0x147442e8909931a 0x1dc415685cf0a32) (w 0x14442a84cf0156 0x25fa487c7d91046 0x1c4c0c6496f854e 0x261e05587708e27))) (q (q (w 0x243e00a890f0129 0x83c10382a712f1 0xa1408f80ec840f 0x111c419875307b6) (w 0xba41a040ed8886 0x123c493818a92f3 0x208a4cfc47d02d6 0x143c2e149a3937e)) (q (w 0x26be0b5818a934b 0x130c4c683970955 0x24224dac16b08fa 0x173c39985190096) (w 0x2ac3b882ad13d2 0x2174141820f0986 0x162443185f512de 0x135c28e894c9213))))))) (q (q (q (q (q (q (w 0x1f624ddc51d040e 0x5442088551212 0x2762484c90f012a 0x6ca209c41307b6) (w 0x169c25c84b503d6 0x170c2e0850f0ac2 0x135c1918350921f 0x118e142846286a3)) (q (w 0x215422e80ed0e05 0x2644463870a8e07 0x162c1af870310d2 0x1bca1afc463050a) (w 0x1a84379c40711aa 0x117421580ed07e2 0x11f4411883305ca 0x19dc15240ed90aa))) (q (q (w 0x4ec07688690596 0xd7c42e816b133e 0x133c10a828510c6 0x208c231883305ca) (w 0x3b6411805110aa 0x85407683cb1021 0x1dc43ec87330126 0x41c08b87530fe2)) (q (w 0x242407f810f0232 0x16fa00ac0151082 0x2ac4a140ed8b4e 0xa9602887c902fe) (w 0x265c47481ef1309 0x175c412835f8a36 0x542c282a508c7 0x1443f080511042)))) (q (q (q (w 0x19de2eb8824854b 0x2ea381c5d71069 0x143c2df481192c6 0x103a431c1b30522) (w 0x1054204490987c6 0x1f6a4a1c58507b6 0x16143eb85d7034a 0x26e24dec7c3002a)) (q (w 0x3418149b98022 0x17242b084b6937f 0x12d24e6c4d50a3a 0x147425885c90ac2) (w 0x25fa4e6c4d5139a 0xa3c13e89cf8562 0x20c41af870293a7 0x250c2c280ab0eca))) (q (q (w 0x250c3f149d7802a 0x275e4de801513ae 0x161405584630ec5 0xf4c4ca44639042) (w 0x13bc1d583ad0c9a 0x179c344818d135a 0x133c30886131146 0xeb614f80bb05ca)) (q (w 0x15436982b90471 0x267c4e687888473 0x146425442b98266 0x27342e788d51012) (w 0xb4416a867b0d0a 0xa7411c82b9075a 0x8e617284cf0b0a 0x217c42d835f0ed9))))) (q (q (q (q (w 0x122c32389ac8573 0x197c330886d0d12 0x1b9431c821d0476 0x11f44cf81451312) (w 0xae21d6c2e5099e 0x18b215cc585139a 0x63410e81df83be 0x262409f83ad0c72)) (q (w 0xb94267899f028a 0x63431882c0843b 0x8740d181f704ea 0x51409f89890cca) (w 0xae417284cf133e 0xb9449882290bae 0x19ea0fbc2390156 0x204402a421d8bf2))) (q (q (w 0x87417284cf03ee 0x279c493848e83ef 0x69210ec1330272 0x16144e6885f10b6) (w 0x8740fb816b0bae 0x7de23184cf05ca 0xd7c11cc0ab0ed5 0x161442985d710ae)) (q (w 0x24b20fbc01503ee 0x262438c85dd0886 0x27343f5899f028a 0x1f743bd85850b1a) (w 0x23e43f484cf0fd2 0x544eb81f70fc2 0xfda0fbc9bd054a 0x231a13ac3db082a)))) (q (q (q (w 0x1c4c25542a58526 0xae6261847d02d6 0x7da1d6c20f10cd 0x173a0fbc015047e) (w 0xc2420744638a56 0x177622187da8953 0x24bc2b9809d04e9 0x75c24845f9847e)) (q (w 0x18d446a818d131a 0x11ac4d6868d0d0a 0x267c0b58145027e 0xb9426781170232) (w 0x27343f587c300a2 0x4643ee877b0b0a 0x4643f487e10fc6 0x540fb823f0bf2))) (q (q (w 0xc7c192837283ef 0x12d40f5817a864b 0x13ec1d241eb8972 0x15cc273859886e7) (w 0x7dc1d2c41b0b0a 0xf8c16d41f7802a 0x1246291890288d7 0x6940fb85d71085)) (q (w 0x542c087e5107e 0x187c06f41a583ee 0x824039808089f7 0x149415885ca80e7) (w 0x17e6036807c8103 0x1d9a318c5810b31 0x8fc0d246478156 0x1344e341a5802a)))))) (q (q (q (q (q (w 0xb8c280848a8ccb 0x14061c3830285c7 0x8ea389c17d0331 0x18e2410c2a102de) (w 0xe3c252485b9312 0xcf43fa43938726 0x52a433c2d1059e 0x16240c249038382)) (q (w 0x12d425884b6830b 0x7b403b44b18b02 0x16f203bc0f901ee 0x249e2ba80f78a0e) (w 0x25824cac5350b79 0x16ea2a1c5430a92 0x147410349618a8a 0x14242a049bd8b0e))) (q (q (w 0x275e28388a8938f 0x27663cd84c50f49 0xbce2f2867905e5 0x19e6285815d0931) (w 0xfc24f0c4810931 0xa3444149e585ca 0x27b60e086e693d7 0xd8405380b10be5)) (q (w 0x27c62c0898293df 0x27ce20e82f707e5 0x19724fbc3c70a81 0x10cc1f549f9882e) (w 0x4dc11d4433885e 0x13439349fb826a 0xb441d483cd067e 0x170440949fd859e)))) (q (q (q (w 0x17fc2e3825f04d6 0x16543fc83ed0d56 0x102416782d3082a 0x161421a84370f8a) (w 0x201424088089403 0x1a241a0867b0992 0x15ac02883ed0d4e 0x10542ca87f50ff2)) (q (w 0xb3c16982d10836 0xac1fb45958b0a 0x28162b88a0387e6 0x90c3cb85950811) (w 0x8a40478a010fba 0x23e2c28435086e 0x10222cac4e30b31 0x1d82500c585086a))) (q (q (w 0x1d0c0638a078156 0x1fe402881191262 0x106420a87f51002 0x1f743cb8a010836) (w 0x23c3d7823f0482 0x24c2047c7c5059e 0x175c4094931821e 0x28264e683309403)) (q (w 0x1ff2505c4431385 0x108c4434a0d8166 0x284622283f0941f 0x13a440489a70f2d) (w 0xb5416884bd09aa 0x1a9c50546db8db6 0x2832509c6db0ff2 0xfb2047c7c5011e))))) (q (q (q (q (w 0x270a50ac2cf05a6 0x232411649c3889a 0x285e29285ce9193 0x1a841f64a198556) (w 0x17341568a069437 0x1ff421b8a1d8b12 0x8f43cb4a1f8166 0x288e2088a0c9443)) (q (w 0x163a512c41110ed 0x287c3e24a278dfa 0xf1c20b8470943f 0x201426587f51453) (w 0x97c3fe85c10aea 0x1bfc2e380b30b1e 0xfb435588a30bfe 0x8b2515c2cf05a6))) (q (q (w 0x132c2454a2d84be 0xb3c27f8507100a 0x1c3c2454a2f85aa 0x161c40484bf0b1e) (w 0xb5416785250b92 0x13fc28381b3100a 0x17042de8253039a 0x204c518c437101a)) (q (w 0x28d61e684749467 0x28de3e284371455 0x1eba51cc3c70fe9 0x15dc2bc87f9146e) (w 0x204c2ec88011466 0x287c3ee808f101e 0x203c50f87dd0baa 0x285c431408f811e)))) (q (q (q (w 0x12d250fc5a3101a 0xc862c385290642 0x1f724b5c58712d5 0x17644004a338bb2) (w 0x28ee2ea8812946f 0x11d41e183bb0019 0x64425b4a3d901a 0x161c28e87df0932)) (q (w 0x1e5c40485750902 0x132c26884c5100a 0x1bfc517858f097a 0x148c2e741918d9e) (w 0x4c00682cc945f 0x8b2520c3bb147f 0x15d44b443ef87de 0x35a521c80512d3))) (q (q (w 0x123a142c253050a 0x1e5c266858f0e1e 0xb442688340948b 0x12040f54a47859e) (w 0x2024402858b0646 0x134426384cd0fea 0x1d0a0f5c797097a 0xb444d34a498186)) (q (w 0xf0c5204a4b85aa 0x125624a83fa9483 0x88c11288c101ad 0x15e404782370aca) (w 0x8f45224a4d850e 0x291616a82cf100a 0xa1c52688b30276 0x6cc1538462949b))))))))) (q (q (q (q (q (q (q (q (w 0x2024240858b1296 0x163c37e88d51496 0x1e5c3e2880d03d6 0xf1c4de868088c7) (w 0x2442318a0c9297 0x5840ae8157059a 0x4ec52287c50afa 0x23545258a2082c3)) (q (w 0x201425f858f0dfa 0x1a2c33d8a2088c7 0x2014265858f0e0a 0x200426b894a8cf7) (w 0x1fd423188090ba6 0x118e409880d0cf6 0x8dc1618a1704ed 0xa144e5467b901a))) (q (q (w 0x89406b80d9075a 0x118c2be867b0446 0x23c4068a4d02c2 0x8f40f541618f8a) (w 0x1bfc059858f0ffa 0x26a43fc83ed1146 0x1f1416782d302c2 0x7ae12b85cc82c3)) (q (w 0x49c4d882130491 0x8962c685d31002 0x12fc3fa84131011 0x288c23942858996) (w 0x104e2e98801025a 0x104c409857713d5 0x8b412f89988827 0x1c1c37f85ff10da)))) (q (q (q (w 0x147418e44638b1e 0x1e5c4de85870fbe 0x118c25f84cd1012 0x15dc4028217101a) (w 0x122c1428a0c863b 0x195c37a86cf0b62 0x204c138822d0ca2 0xb4c2098743063a)) (q (w 0x1f1410b82d5059e 0xa1640281610f5e 0x1fd418ec5f51011 0x163c3fe84cb097e) (w 0xfb445186ff0166 0xb4c40282850ff2 0x352142c7c5059e 0x94c14687010102))) (q (q (w 0x15d42d1858913ae 0x104e40685d31026 0x15d42d1828b0b7d 0x103c4fc833088c7) (w 0x35406c812d0122 0x172415685230a3a 0x281a2d8c5890b9a 0x89406a45f59396)) (q (w 0x194451687c50bea 0x204c2d8859b0dea 0x6b4107850b08c6 0xb4c406858912de) (w 0x1ebc3e2821705aa 0xa14209880102c2 0x5863e28a0d011e 0xb32112c2530b81))))) (q (q (q (q (w 0x28e204dc08d0136 0x28ec3ee428593fa 0x94c441441382c2 0x287a06ac0d508c7) (w 0x35406688630562 0x23342bc880d0b46 0x1d82066c413011e 0x30c50340d59492)) (q (w 0x16c620888c28187 0x2cc1f687fd0ff2 0x9a411686590d52 0xb3c16980c30e86) (w 0x200410b8091011a 0x1f1406687af0bb2 0x30e20981610fba 0x28f2066c50d0b79))) (q (q (w 0x95c06c80d70242 0x1f140478a0d132e 0x28dc06182cd0826 0x35a061c1610fba) (w 0x5862d1856d044a 0x23d2112c6db0d4d 0x1bd2209c2d5059e 0x17d616a82d30b36)) (q (w 0x17fc2e3825f0b82 0xb4c1f686ab0d42 0x19ee10b856d059e 0x203c36dc56d1105) (w 0x168c04048638186 0xa5406c85811187 0x20340b0886304a6 0x58604780c3101e)))) (q (q (q (w 0xb3c16985f51435 0x17fc3694863842e 0x18c24ccc22f1297 0x44c06a49a989ce) (w 0x186c06f40d58212 0x10642044109845a 0xb3c16983ee8227 0x9d62b6827487df)) (q (w 0x186e2c280910811 0xa4c4fec67b0f5d 0x111427d86aa9437 0x35450d87431422) (w 0x106420a88010ff2 0x97c05e82cf0c36 0x107c1fb40d5941a 0x11141f744fb8ada))) (q (q (w 0xfbc13a87f887df 0x1ff42c281131002 0x1d0c3d782170166 0x3543ee828d050e) (w 0x23404886db04be 0x30c40787c502c2 0x85c1388108811b 0x175c11f87dc81ab)) (q (w 0x111c08780d50f5e 0x2f440987431002 0x426525879681ab 0x44e400808d1401) (w 0x1ebc343886d0825 0x1e5c0d284cf1222 0xb3c16880b30486 0xbfc17c87f5100a)))))) (q (q (q (q (q (w 0x26c08987dd07ea 0x203c04680d5059a 0x44e40087c50186 0x28320b0c5810b99) (w 0x203c0898275882a 0xfda089c7c50186 0x26c089809104ea 0x203c3e2857101aa)) (q (w 0x292a04dc08d0186 0x85c37a40d58992 0x9042e487af0b36 0x1a8446a80d50f2e) (w 0xc9c50587f51012 0x21dc207841b0742 0x203c2c282d505a6 0x204c40087c50186))) (q (q (w 0x44e04d87f9011a 0x1ff4089852300e1 0x103c20d8a088227 0x1614048c09110ee) (w 0x6b40d8898484eb 0x6ca17cc80d01ae 0x126c2b0815f0102 0xbf428484dd0bda)) (q (w 0x203444a415f901a 0x1e5c1e088dc85fb 0xfbe26084c30fea 0x1e5c28c820d1299) (w 0xb541688a4b094a 0x4221f7c51107de 0xbf41f784bd09d2 0x2734404815f100a)))) (q (q (q (w 0x23542c282f9018a 0x204c4008a0b0d42 0x9d4166800d0ff2 0x7aa062c7fd101a) (w 0x57e2c2810984b6 0x3140af809101b1 0x1f1408987fd0b0a 0x26c061880f011e)) (q (w 0x2734404408d811a 0x1f14059808c811f 0x2464068a40811b 0x26e36e868b1221) (w 0x3162c184d50b31 0x11d2089c4191419 0x21dc506415f825a 0x16043e285990aae))) (q (q (w 0x26620f5c0c3101e 0x1e5a12dc4130286 0x201412d827589d2 0x44c0f584bd09ba) (w 0x2343e287af042e 0x1fd20f5c0c3101e 0x1b7434584e71222 0x1e5c26a88091496)) (q (w 0x12f416782d10482 0xb340898598859b 0x1662166c5730b02 0x1ff420c82f989ba) (w 0x15cc16688050166 0x203c046858103d6 0x11da046c7c50186 0xf343b080c3824a))))) (q (q (q (q (w 0xae40fe87270156 0x20220f5c80505a2 0x13740f582cd89aa 0x3620f5c41900a2) (w 0x158c1f085cd055a 0x1f7443b82fd8212 0x1f1420687f503d6 0x10642c2808d001e)) (q (w 0x8961128a0a83d7 0x10221f7c4151425 0x292c16643f58b0a 0xb361a0868511aa) (w 0x8943fc83db07e9 0x1f140f5880107de 0x20020f5c2751026 0x7de1ff841903ee))) (q (q (w 0x7dc3d7821704b5 0x94c2df41f7900a 0xa4c2e242258ada 0x158c1f0822501ae) (w 0x122c20487af09fe 0xb3c40281f70826 0x12f42c2800f05aa 0x21b426e87970ada)) (q (w 0x12f43cb8a4b0dae 0x7ac26a880909d2 0x27f20f5c08d0f8a 0x1b5406a42258482) (w 0x106c3fa80510992 0x15b411287970b32 0x1fe42c282cf05a2 0x9ac2e342259286)))) (q (q (q (w 0x90c3d787dd04eb 0x1e5c35585ff0482 0x282c35088d501aa 0x106420d88010fea) (w 0xfd62ab859887df 0x16fe2c284138812 0x1fe4112881307de 0x130c12d42259286)) (q (w 0x166212dc56f100a 0x17162b683ef8b0a 0x8960f582250f89 0x186e3cb817913b9) (w 0x12d236ac41b080d 0x133c40284810a3a 0x5e43cb86d50fea 0x166236dc32d0b0a))) (q (q (w 0x27723b0c5850832 0xfba36dc32d0db6 0x7dc30d43ef8aaa 0xfbe240832d07de) (w 0x106420585570ec1 0x102a30dc585065a 0x204a1fac58507ea 0x62c505813b1246)) (q (w 0x1a3434386351146 0x7dc028856f0682 0xb441fa84150ff2 0x161425c8167059e) (w 0x1e5c3fa861b1002 0xfbc25c81790daa 0x894404832d0db6 0x161404687c503d6))))))) (q (q (q (q (q (q (w 0x7de090847283d7 0x220a112c5831399 0x147425843ef8526 0x141c286830287eb) (w 0x1f140f58a0c8963 0x12e6273888e83d7 0x35a194c329081d 0x8b22c1c5a7086e)) (q (w 0x14bc165461b84e2 0x27ac23180d08d1b 0x118e2e988130aee 0x204c15689971419) (w 0x118e00785d308c6 0x1b6e2e989eb1025 0x1aac30f88bb01bd 0x160c508810f088a))) (q (q (w 0x2f416786db0e86 0x1fe42e98813001e 0x1fd40c288088db7 0x163c3fe84cb097e) (w 0x285445186ff0166 0x1b6c2aa8575100a 0x118c3fc85d31026 0x7ac407808d1466)) (q (w 0x2cc3e244638f8a 0x223e51587ae8db7 0x35c44ac257132d 0x154451848bb801e) (w 0x10d645d84350812 0x1ebc1afc58906bd 0x10d420887f91456 0x20342c1889501a2)))) (q (q (q (w 0x23044474435801e 0x10d420887f90b46 0x7ac40786db0ffa 0x118c40087c5011a) (w 0x15642b184088b07 0x28ac2bb87f8911f 0x230407187af0b82 0x10d42c1888f08e6)) (q (w 0x118c40086db0ffa 0x1f1404681eb101e 0x10d60f5880f1476 0x13442c789d1148d) (w 0x225610b861a8b07 0x42245dc12708e5 0x22ec50348dd8b12 0x118c40084350fba))) (q (q (w 0x13141f248bb8f8a 0x147414288090d0a 0x10dc2e484750a32 0xb4446e858901b2) (w 0x203c50687f505aa 0xf1c23a40d9825a 0x36609680d907cb 0x10a2342c4171419)) (q (w 0x10dc5118685143a 0x103a069c0d901a6 0x162445f82fd007a 0x3c0698a230852) (w 0x22ec069812707ca 0x118c40084350fba 0x1f14046800f03d6 0x34e34287c4811b))))) (q (q (q (q (w 0x204a06cc121140d 0x175435388a30322 0xb4c51187f907da 0x34c3fa87c5059e) (w 0x7ae50a87f88323 0x1e5c40482130d01 0x163c25e84d1098a 0x228c34486ff050a)) (q (w 0x1f1451181eb0d4e 0x6443ee80d30fea 0x6462ea87dc81a7 0xb6a0f5c0510b05) (w 0x8c1a583df0076 0x1c2417b89f30af6 0x8e0f587f5078e 0x494393804b1265))) (q (q (w 0x7ae07f82cf05a6 0x281a07bc5a301ed 0x8e01187f903d6 0x1f720c8c1270321) (w 0x141c40985d5047a 0x8c3cb81570932 0x8e2be87c501a6 0x11ca048c0110121)) (q (w 0x1ec2011c0d30046 0x7ae16782d3098a 0x20240f588870fe9 0x7ae06980230902) (w 0x16f44098191140d 0x7ac3fc83f30926 0x8c2b0856708e6 0x8e2be80d30f8a)))) (q (q (q (w 0x6463fa8051148d 0x1e5c06a86dd0d16 0x137c27088090fea 0x8e3e2802309a6) (w 0x221a0f5c4cd0b1d 0x1341da428581a6 0xd5c1ad86250d2a 0x6440a542f788ba)) (q (w 0x219c1a081c105ee 0x21b4345848f0916 0x132c2c786ff0e0a 0x8c40282850fea) (w 0xb54167800305a2 0x4451f40038452 0x3b628380ec8047 0x2461dd880d0121))) (q (q (w 0x14f2011c80d0045 0x23442c7414b83ce 0xb3c16987b08323 0xa162658a428383) (w 0x2ec18380ff12bd 0xc8c020805b0696 0x185c05987fd06a2 0xb3c16983ed0d56)) (q (w 0x12fc40484bd0ff2 0x25a440284cd0f2e 0x17d414287f5078e 0x1a8445186ff0b1e) (w 0x85c16782d307da 0x34c00187f90f5e 0x23241f642f78f8a 0x97c17ec2cf05a6)))))) (q (q (q (q (q (w 0x1ebc3e2821705ee 0x1bd217bc7f90006 0xfb417e86a10b66 0xb3c16982f71026) (w 0x1ebc3e2821705aa 0x10e2001c7f90006 0xc1e1ee82f78b52 0x11c2001c003011a)) (q (w 0x1ffc01183518786 0x173a001c0d30006 0x3642394023873e 0x228c3e289c30e86) (w 0x11c41d4833f0d0e 0x34e02882d1059e 0x23406983070ff1 0x3661f0840881a7))) (q (q (w 0x11c41e380d30fe9 0x10e2069c4710122 0x2652183c5530aae 0x11c42cc80910b4a) (w 0x203c06988130ada 0x10e404840d38006 0x15642ae833f811a 0x1662069c47101a6)) (q (w 0x203c04684e9060e 0x24406987970006 0xcfc238408d88e2 0xf0c046855d0ab2) (w 0x44c3e2408d88e2 0xe001880f011a 0x2002046c3230da9 0x15b440980030bae)))) (q (q (q (w 0x106c27385850b32 0x23412d88088123 0x2443ee82430f2e 0x106c2c284e70b32) (w 0x1f141d287af042e 0x23436d87fc811b 0xf140338084811b 0x235406a808e8123)) (q (w 0x12cc3fc8a150d42 0x1fd436d87fd0b0a 0xb32047c7c5011a 0xb44028808f097a) (w 0x2343fa87c5059e 0x1b6c25987fc811b 0x23e046879709d2 0x1f74135867b1025))) (q (q (w 0x9043d785c70486 0x1fe450a86ab0bfe 0x1f140468797011e 0x201425f831c811b) (w 0xa144b487fd0fea 0xbf40e0825f0166 0x174c409821710c6 0x203c00188010f8a)) (q (w 0x694510408f811a 0x15e4059828713ae 0x174c409808f0f5e 0x203c00188010f8a) (w 0xc51b408f811a 0x1f72069c08d101e 0x14fa047c0d3011e 0x236c3fc40d38772))))) (q (q (q (q (w 0x2864380408f811e 0x1f744068813011e 0x203c00188010ba6 0x1624461408f811a) (w 0x20042ec808e81ab 0xe046880f0006 0x13b2046c5270a75 0x142c24d408f82fe)) (q (w 0x3de2ba80f68227 0xfca0e0c1dd0a09 0x8344fb425b8aee 0x7240b142858a16) (w 0xd8c1dd84908393 0x3400986b6859b 0x97217ec8310022 0x241413e825d855e))) (q (q (w 0x82610882090366 0x101c204832d08d5 0xec19a43078b16 0xc761a583530742) (w 0xd02196c5870969 0x60e43c830f0306 0x224219ac5870975 0x7740b8433f883e)) (q (w 0x26c20b8c4a50956 0xf8446b4357824e 0xedc1df801086b7 0x73412881b28743) (w 0x8b21d2c5c10b7a 0x145424f43b78df6 0xf7e2eb8784877f 0xeca21ac4e70efd)))) (q (q (q (w 0x1e121d9c133026a 0xb9424744378ba6 0x11ae09c813308c7 0xd4a248c5d50f19) (w 0x264c1d943538796 0x6460c883ea8927 0x27ec24fc29d132d 0x13b64388a268977)) (q (w 0x3400880130cd5 0x15ee1e684788a2b 0x2ac3c1835f0ead 0x160e3bc878b0166) (w 0xecc2d9c23d0ee9 0xece2c787070c6a 0x10d22fac0b30ef1 0x24e221ac18b00a2))) (q (q (w 0x1d82335c51d0b0e 0x101a33dc57309aa 0x4d437946858612 0x18b421a46958272) (w 0x1e242cc84bd0d2a 0x4cc09a84190cf6 0x9043ba85850ae6 0x19ee28c85ce886b)) (q (w 0x8fc3bd843507bd 0x1e0a1efc5830f1e 0xf7e1ef84358bea 0x12ba34ac44310e9) (w 0x173428c85630952 0x162409c81350b9e 0x1e3c1ef8490895f 0x13442d945838b06)))))))) (q (q (q (q (q (q (q (w 0x160c3bd83df0f1a 0x160c11e877a8b67 0x1dec2d983b28d6f 0xece1ef878d0b06) (w 0x16ce1d981850efd 0x25ec16f80410439 0x1e1420b83c70696 0x12043c38015099a)) (q (w 0x1adc3ba84d70b66 0xffc1d9877f0646 0x5621a83df0f1a 0x163a10ec10b0175) (w 0x1adc3ba834b898e 0xf7c3c680150f12 0x1a0c32582008767 0x12ac02583970632))) (q (q (w 0x23544c789e7094e 0xecc38386fd0c6a 0x66c09c8005026a 0x131c2c185f50342) (w 0x543c486b70eea 0x131c24983df0f1a 0xf7c3c686b70eea 0x1412002c0150f12)) (q (w 0x8bc3bb40158dda 0x66e0998137000a 0x18c2069c52301a5 0x26a20d0c5710842) (w 0x108c2cc43b38842 0x108612f88ce87bf 0x114a21ac8a70c5d 0x14943804493918a)))) (q (q (q (w 0x16ce20e84788b07 0x164c1fa464b878e 0x13541fa45558aaa 0x1ade20c887687eb) (w 0x1e24479829d095d 0x194443888d5139a 0x1ddc09a89370ef2 0x17d43c18585000a)) (q (w 0x1b5627484b2895f 0x11aa28ac78b0a29 0x11ae257878d0996 0x66a36dc02d0601) (w 0x1e0c3bc84bb113a 0xf0c2a0419b8bea 0x227c3bc44bb8a1a 0xf6c2d846ed853a))) (q (q (w 0x66e0cd878e8b63 0x12460cd84af0921 0x25941e180d90a29 0x17d43c1858908ee) (w 0x4d437685cc8de7 0x162400287770266 0x1e2237dc5f50f06 0x146428e84991142)) (q (w 0x4d416585cf038e 0x25bc285820f0272 0x17d43c185890f16 0x158437684910ef6) (w 0x11ac3c386fb0aa6 0x194432b88d50d9e 0x1bcc2088781126e 0x4cc09a89f90efe))))) (q (q (q (q (w 0x143bb85f50f06 0x12bc3c6819b086e 0x17d42328782838f 0x4cc09a86ec88cb) (w 0x2282235c0050eee 0x1444328854111aa 0x1e2428a822b0786 0x146428e852304e2)) (q (w 0x4b44b785cf0e72 0x4e40998137026a 0x1ddc2fa87830b12 0x16ac1d685a9000a) (w 0x66c0e3846b08ca 0x10dc248877b0f16 0x160cd84af0f1a 0x22a2099c2d506dd))) (q (q (w 0x12fc4ba41358ada 0x4e625f8972826f 0x27a20c3c4bf030d 0x15d4076419b842a) (w 0x71e25f89f481db 0x26b2166c36b0599 0x161c4dd42d5899e 0xdbe261899e86d7)) (q (w 0xdaa21bc4c31319 0x1334428436786ce 0x11f447a436b898e 0x26cc2b1849488cb) (w 0x27414985c10b86 0x124600989b888d7 0x6541a4853f0a4e 0xe1c0b28303032e)))) (q (q (q (w 0xfdc1fd81b3005a 0x158c2d385a50396 0x23044d985c309fa 0x2762bb809d0526) (w 0x1bfa0b2c96713b1 0x163a0cac58f12ee 0x77c0c441978f32 0x5ac261860b03c2)) (q (w 0x85c21a41cb886e 0xf5432741df8286 0x276c2f882f10b3a 0x1f1c00d833b06fa) (w 0x196c369848f091a 0x77c0c581890066 0x18ec0d4867f0dc2 0x130c25589b50006))) (q (q (w 0x85c0e5847d02d6 0x1421b84f10286 0x16841ec864e8397 0xbc440a864e83bf) (w 0x1a4c373867d0b3e 0x202a178c00506fa 0x77c32785e507a6 0x6f40e582f10b42)) (q (w 0x123c246833b06fa 0x26d4001865b0da6 0xcc0c4843709e2 0x5ac26184ab0316) (w 0x8ba0e5c00508fa 0x23bc1f441df8292 0x5b4021818a85e3 0xbce00282f28087)))))) (q (q (q (q (q (w 0x1f9419dc0b30f85 0x23021f4c41b07b3 0xdd440a44358b4a 0xb544ad83f10626) (w 0x235434586a90956 0x122c0a286cb0da2 0x1fb423e816b06de 0x23e42e184ff0fba)) (q (w 0x1f8402887e9099e 0xcac0c94375800a 0x1fac48784b7073a 0x1fbc2cc83e906ea) (w 0x149c459838d0ada 0x64e3e182410f2a 0x135427383750fd5 0x9043ca87c30326))) (q (q (w 0x6cc3f188b3071a 0x15842d3809d0a1e 0x230445985c30ab2 0x10d423482930fde) (w 0x60c2474193854a 0x1a9c46a86890d9e 0x11f41e8890b0d42 0x6a410f854e8307)) (q (w 0x166c14885e503a2 0x20542de85c30dc2 0x51409f84ff04b2 0x122c1bb838f0626) (w 0x1b3c16a8911091e 0x279435386a90d12 0x16bc3ee87ed0fde 0x87e002847d0ada)))) (q (q (q (w 0x1b3c24584ff0941 0x1adc3f242a588fa 0x1a9c4ad83cf07a2 0x87c22287e7054a) (w 0x1d042b687e311f2 0x13a43ca84bd0326 0x13743f484d50fd6 0x170a10fc4e70fc2)) (q (w 0x8d418182a5870e 0x1f9c27d825b013e 0x1f941ed8415034a 0xdd61d483428657) (w 0x137410f833b0655 0x87e274879509ce 0x12cc195c0b30fc9 0x25a21c3c21f0f86))) (q (q (w 0x17b424d85610466 0x141c028893105be 0x1f9c1f481a50fc2 0x1f942c287610b32) (w 0x1f8c12087950676 0x64c3a0856d070e 0x252c2474193843e 0xf1c214421f845e)) (q (w 0x129a1c3c47308ea 0x75c0ea838d9232 0xfa618784a483af 0x1f3c42384370f41) (w 0x123623e83e8886b 0x11c224ac8530d31 0x23aa250c3c7083a 0x1420180a7062a))))) (q (q (q (q (w 0x18f435c8458895f 0x16241f0840e88b3 0x6de0db814e89e3 0x103a27dc30307f5) (w 0xf0c23a45158b12 0x166e208825a8a9f 0x23b22cec2190459 0x142f2459f800a)) (q (w 0x1e00280068b43 0x20522f2c0050bd1 0x142f945e9800a 0x17ae00285ea8be7) (w 0x18ea2f8c0050be1 0x1431c45f5800a 0x6a600281a88c73 0x22d2306c0050c19))) (q (q (w 0x14277463b800a 0x18f6002898889df 0x27ba327c00510b5 0x141db467d800a) (w 0x1f4425f87d2800b 0x20e40a1879e876f 0x1a662f886248cff 0x44377414d829a)) (q (w 0x1ade4258013001a 0xb2a370c5f306c1 0x18c21b41298252 0x1bb628385408dcf) (w 0x24e2377c143045d 0x257424545838b06 0xc1c19884068de7 0x6ac0d88296860f)))) (q (q (q (w 0x115422886928df7 0x115617086e088a3 0x24320c8c3d10321 0x1c1c37f85ff1146) (w 0x1c9e26984b68e13 0x172a39cc16b11e5 0x5ac0c647438b02 0xae01583008eaf)) (q (w 0x166a3bac2e507d9 0xf6c501459b87b6 0x16242e447778aee 0x167a27cc4f909fa) (w 0x1a0a10dc2190436 0x1f5a18cc3190be6 0x13e627c883f0166 0xcc2205c03f0815))) (q (q (w 0x13240c144fd807e 0x5c42f8862a8307 0x167e09d823082e3 0x18ae245870d0679) (w 0xcc2386c1430455 0x240c2454779807a 0xb944bb477b891e 0xb9421e88888eff)) (q (w 0x4fc0fd818e8f03 0x7ee34d83b4827f 0x1a6e0a282ef091d 0x5b60b68317026d) (w 0x12402285e50c85 0x1441a2431783fe 0x29c05885f28c87 0x7640f084a68be7))))))) (q (q (q (q (q (q (w 0x196e0a1865a83b3 0xc6c01980390319 0x69c2fe86f48073 0xe5c28241a789ea) (w 0x71c0c08973026e 0x182c37486f113b6 0xf9421a41818be6 0x68c160850501fe)) (q (w 0x1bd4110824f049a 0x1bc4227835d0862 0x23542f985f10d6a 0x19d4053847d0452) (w 0xdec16786fd0e0e 0xf441f682ef07d6 0x5b42c786ff1146 0x68e2c786fd11aa))) (q (q (w 0xd84257831513fd 0x71e2f98007034e 0x17540d1843f014e 0x2354356847d02da) (w 0xdec16782290dfa 0xf441f682ef07d6 0x68e2c786ff1146 0x1634126c121070d)) (q (w 0x49451a424f87ce 0x2ec0258731062b 0x1db41278751021a 0x1c1c30b81a3108e) (w 0x68e3c9858f015a 0xb3c37e88d50301 0xfb417783eb06f6 0x163c37f88a307a2)))) (q (q (q (w 0x1ab41e881c68303 0x60421e80a711aa 0x1bf446a847d02da 0xbbc1f5837b059e) (w 0x1bfc45183d107da 0x1acc227416d8b1e 0xffc0d141818c7e 0x1db409283868347)) (q (w 0x7f40b68731108e 0xffc1f3858d0346 0x113a0b6c0ad0452 0x100c2f984330d6a) (w 0xdec16786fd0d5a 0x228c1e883eb07da 0xf1c21341a38dfe 0x23a20e3c34f069a))) (q (q (w 0x1cd4127c51d0b0e 0xc6c092875c8637 0xf9c18dc58d070e 0xd4c397434d87fe) (w 0x2ec025834d084e 0x71c18481a3021a 0x185c1ff83e70b1a 0xfb416f80ad0e0e)) (q (w 0x163c37f88a307a2 0xd74227434d89ae 0x1ad40d1803906bb 0x2ec2f9810d0d06) (w 0x18d430b834d0082 0xfb41bd82cf0e0e 0x1bfc45183d107d6 0xb942ea84a30b1e))))) (q (q (q (q (w 0x228c1e883ed05de 0x1f3a01cc58f0dfe 0x2b41f383ff0636 0x5b401c85d503fa) (w 0x43446687468073 0x163c38386170176 0x25641e680c282db 0x12142ea85d102da)) (q (w 0xf9c2c683ff0852 0xb9440d80ad0ec6 0x1bfc45183d107da 0x1e4c2ec80390b1e) (w 0x30e27981a68073 0x1cfa01cc0b30071 0xe4244416d919a 0xf241d081f0834f))) (q (q (w 0x3e423a85cf018e 0x7c627c8127117e 0x266c3ae87c90f9e 0x254c22187c30e7e) (w 0xfb417281a70fb6 0x1bfc451803907d6 0xe6056858f07a2 0x62c0c781d302e9)) (q (w 0x1f3c1e4847482eb 0x18da0d3c7c90e46 0x113c0d186b1072a 0xfac1f6837b0866) (w 0x68e37f88a307a2 0x88201cc0b30071 0x5d437a814f033a 0x19f431486250862)))) (q (q (q (w 0x17c409980510616 0x2cc2f982f30bca 0x100c16880b1014e 0x1bb2099c37b0d5a) (w 0xafc0c7414f89be 0x5d600d801f13be 0x676168830f05e6 0x2cc00380c30265)) (q (w 0x100c16880b1014e 0xdec0ce41338d5a 0x6740ba8132833b 0x8a41f583ed0676) (w 0x228c38386350c2e 0x1ab41e884030dfe 0x2c4053858f0dfa 0x141c3e841758072))) (q (q (w 0x67605982870b86 0x29c099830f05e5 0x1ab420182d10162 0x278c39f413386f6) (w 0x7d43ed895303a7 0x7c4ef818f01fe 0xfb40ce81330036 0x18d430b822907d6)) (q (w 0x2cc37f88a30e0e 0x163c37e83d1015a 0xd82099c03902ea 0xbcc06182a30722) (w 0x2cc16785f3000e 0x1f0a003c401014e 0x63c4ef80b3057e 0x1c00d8635003e)))))) (q (q (q (w 0x185c05883eb06f6 0x1a2c09984330e0e 0x8a401c86fd0e0a 0x1bfc45183d107da) (w 0x3fc0e940c38b1e 0x1c1c31a818f03ea 0x42c0d341758b1e 0x3fc23080c302ea)) (q (w 0xb9c00d801f13be 0x8a405980ad000e 0x1c1434586fd0072 0x185c05881330866) (w 0xfac1f6837b0e0e 0x163c37f88a307a2 0x47c0968768800f 0x62c0db818c8073))) (q (w 0x4ce05987928187 0x174c3d44007800e 0x1904144897e82eb 0x6762e987c08317) (w 0x1e2c680070491 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,6247244621162532862840330510188548),(3,756671264831758421),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,33551602609416438540681262),(16,15975186632399147565061),(17,14027448510),(21,954875284611965077),(28,869283249305419806),(33,10920940922624901677063),(42,1603340298196131908),(44,16980558031),(49,3088743),(53,38884340957047103400135936313234882695),(56,1949907),(57,7674633752569565028492),(59,7600779221730224898182),(63,1139531116745236680),(64,137455463686303),(69,186923151433747),(70,1062977069301235887),(71,9150634525732254580777),(72,7563957791726800871560),(73,968373436358566035),(74,16644571177),(77,13245217148622695071785),(78,1139536064345972893),(91,24093073512),(92,7637744768021773295756),(97,6004316231099598000573751083728900),(98,136905574113496),(100,137453651599507),(102,139105000128717),(105,127557242003632),(106,139102650753183),(108,135254628827351),(118,139103590383803),(123,2072805),(132,16510312603),(137,1044961020786090148),(148,7121298999746992775313),(153,11275001896),(154,139104932954300),(155,13208413748962578186278),(156,13208413752811003355174),(159,89464348029149190027550728),(165,1071986467646464175),(166,247607956756593339174915981316),(167,1139536613766406320),(175,123709018349725),(176,16779255998),(178,1035937876733272169),(182,139100368060444),(184,487301631484059930168359232224634370834436),(185,10847144912192706764806),(186,1134999473195065384),(192,2515281263158786803703400460992540),(193,255046176864326375480163336233),(194,127008761372873),(195,1612355193965158407),(197,1107991623957209245),(200,544992735691202645),(201,1139547607808778304),(202,4464580486932766097461),(203,544992733543440434),(205,106115489849489),(206,1135006070264832052),(207,1612345848116297735),(208,136904768659657),(209,62642384582627319371169080459747622916),(210,1026920227353051177),(212,1751958533056086060),(215,8781695134059420057773),(224,201218077605927),(226,130857454665901),(227,614088385079247602024996962440),(228,810740302977540228),(229,59488956659663841706005026728650768388),(235,886458763716739078921877053478),(236,13208337187768711503919),(237,1396146124410445839),(239,1387164214124494853),(241,130870278536229392593764366),(245,206716307021865),(248,8301940162810023764125),(251,123709554942109),(253,262472305868950137102397882384),(259,1108016365921902769),(260,8633891475346074869905),(269,2150190453584401461496005454520324),(270,153933574184968),(271,31435797993673398306619428),(274,2040039),(275,71333560125763489279221905),(284,125354929586231),(294,9150598488138068517021),(295,2072807),(300,1639378441399271468),(301,1139529467276443844),(302,9224218816401206665373),(314,1387177409069375541),(315,1053948428361834670),(316,1053948428361777309),(318,1053946228801650845),(322,8560320698224448217257),(328,1139539361270243502),(330,1139539361270186141),(332,1135012671898681500),(333,107605761626497342771732521),(337,12101532530700077023273),(338,139101979844796),(339,128655814025388),(340,13208364209916567396422),(348,31133566412661804285370376),(358,1135034664748851407),(362,12101519022650443767849),(363,108311694327940),(364,109411205955716),(365,116008275722372),(366,124804368744580),(369,107599010100150317097787465),(373,3726656680789190901768),(374,66527433064456),(376,257519336601526065335468851208),(379,14698561690),(380,1121531563521908952),(382,981901280825409620),(384,954875284611965060),(385,1026932878649892996),(386,1026937276696404100),(387,7969961827025531486340),(394,15100797073),(395,1480779323962796200058799742124041),(396,212949263467218831024366600196),(398,591805464962424588981524570308),(400,1044962122311262409),(402,70730204196258027646017668),(404,1108003719927685255),(405,117660629598263),(406,1071984270166999238),(407,963883583378350214),(408,1035941177416278150),(409,1035945575462789254),(410,1071984270166769830),(413,12885614656),(415,1121531562716569813),(421,206716307038249),(424,15101264077),(425,8560262138234817093768),(427,1013416031648350367),(429,139102919516314),(430,105181121531399714988720156),(431,1139539363015073951),(434,169331434889252),(435,127007351972033),(437,1035953266741813289),(438,120406322233476),(439,31133566403654604560826376),(441,15436906723),(442,12102005421855090458632),(448,107598235323386772811522116),(451,1117016417009041568),(454,886458763938104537795170590758),(457,13208337187768711651407),(466,9335178535359999369390),(470,128655813984433),(473,136905573966025),(475,1035953266741813302),(479,73752924623204367514050724),(492,14362869824),(495,9187586568371679535305),(498,15101141152),(500,108202919607636519910301769),(503,139104596959389),(506,16711999714),(508,106114750791696),(510,1139540462594072724),(515,14497276102),(517,9076770979996205637767),(518,118761685852295),(521,1121531562716496087),(528,16979435581),(539,13208364209366676987945),(552,119687567288493311217205314),(553,27918278760),(554,17614096571487847391846150224063021060),(555,9298285048309339881502),(556,262472306053458110236139733022),(561,107598235323386772274618404),(562,107598235332395619655786537),(564,981897982156210240),(565,9335151505514488570013),(575,107598382910851808959569961),(577,123709488226505),(582,108202919607636520111628361),(584,8634058124478226407589),(585,20737630312),(586,1026940575633997924),(589,1062977070777794724),(591,16980303935),(592,15101239497),(596,135254360342599),(599,465523892308108917260761187703392753991684),(600,1139541011276013700),(601,136904768676053),(604,139104932790473),(605,1139538264174731440),(626,8597047484457519939624),(630,20871848040),(631,14905446628855839596585),(632,14698602694),(635,139104127295679),(636,235),(637,604183655802242451499356684420),(638,1035941177416278183),(640,1067478469435760772),(641,1639370194458083372),(642,201218077605934),(650,14430126278),(651,76171108339870595208839340),(653,16980025517),(673,37782916805584029322084412),(679,15101173920),(682,16712114407),(701,123709554950289),(705,9335160515461180276925),(714,9187586568371478134985),(717,1139534415213011140),(718,169328817692725),(719,169335864131637),(720,1751936540138848260),(726,74357940935341591244529842),(728,1139534415213011092),(729,1013427028107010208),(735,136904768684247),(737,16980476092),(738,1139547610493419735),(739,169328817659957),(743,1949886),(744,9298185943824139460677),(750,1134960438653132854),(754,1769950938648330244),(755,3481897),(756,262468981064678267941168398340),(757,1787965337157812228),(758,9187541525778134745284),(759,126941269622481847775969294),(760,1823994134176776196),(761,224855966892036),(762,1819512527466643500),(763,229254349103172),(764,53198639737299335484866695),(765,3514653),(767,3547445),(768,27917549576),(770,3219725),(772,3547409),(773,13208337187768912715823),(774,25994340335143130677428228),(778,3514649),(779,3547417),(781,1387177408264028189),(782,139104663273524),(783,3547421),(784,3350817),(787,3186983),(789,267426484283635819374929559620),(792,136905574121688),(793,3837138962656105070600),(794,3547433),(796,1783483730447679532),(797,262470492037476332793191841836),(798,218257487749124),(801,12101532530700077006889),(803,117658348077111),(805,123709353959584),(806,14942340130748496445506),(807,32038969451244420835147780),(809,2531609),(810,11400380605617169367072),(813,1950114167680049193),(814,123709555286176),(817,3547447),(818,12101532540045925842961),(819,3350845),(820,981902380337037398),(821,16980435134),(823,9335097462319832473764),(826,3547457),(827,1135017063770292289),(828,9003056068993060610221),(829,1556591),(830,32039855025576994484535300),(831,8412679160296561352741),(832,127558852673712),(834,14497275975),(836,3481929),(837,3514697),(838,8818611126460476784800),(839,3187055),(840,3219821),(841,14610298737421724516418),(842,1531292599292977237),(843,756685010740740136),(844,1319590975911280644),(845,107598235323386772274356229),(847,900800198816596040),(849,1387144423049437213),(850,12581242475300793319484),(852,3514709),(854,3383639),(855,3514711),(859,1008926177124515936),(861,13134568226422474448964),(862,153934379614225),(863,544992734415757344),(864,99135754568059523376398344),(866,135254360367302),(867,1134987379439861884),(868,963850593599782998),(870,76473634987712128990462130),(871,3481957),(874,136903627808937),(876,3449191),(877,954875284611965093),(880,262470492037476332790507159556),(881,80273342496822),(883,13909340484167639949353),(885,1035908187637710950),(887,1387164214124494889),(889,267426484283635815526437519368),(891,810728206269186100),(892,1026930674324283433),(893,864795044384989340),(896,1139539361538744494),(897,1135023660840157249),(900,1697907642758242340),(901,1117012568181407864),(902,11363649245956354228265),(903,3088741),(905,574473697957081921931403395206),(909,138551350992993),(915,9076870067985376362662),(924,11437445230550093045801),(929,137455665529022),(930,1071984270032773325),(939,89464348038150891925479432),(944,1121530463204942039),(954,1531279404348096585),(955,1139529467410686085),(956,1035941177416278159),(957,7221260807318735326679160785797124),(958,1139548161054711981),(959,15385039467770274086965),(960,12544348975607361216585),(1007,129757875667113),(1019,1139545958541377694),(1021,8412670170691841892436),(1023,15101264079),(1025,9298185943824139755625),(1027,1040457420756091049),(1032,23958126600),(1040,11437445232199360462895),(1077,12618036868861838114889),(1078,3416421),(1079,118761685926086),(1080,3383607),(1081,16980476117),(1083,14497276114),(1085,1387144422915194909),(1086,16980582636),(1087,139104798802156),(1088,9297884160865784561694),(1089,16980541628),(1090,7121289985949593681950),(1091,15101264073),(1093,16980082869),(1094,16980123829),(1095,16846094551),(1097,1139540463466348708),(1098,1387177408398270493),(1099,14497276117),(1100,972876481330577460),(1101,137455463833759),(1105,3416405),(1106,24092344328),(1109,8412724170455587283040),(1110,16980287693),(1111,169328482099236),(1112,136905640345652),(1113,16980418748),(1115,968384434159108228),(1116,139104999874748),(1118,3088693),(1121,139104731127967),(1122,3416373),(1123,16980222140),(1124,187470759501874),(1125,31435797993682746101760036),(1127,16980082797),(1129,3837283095438514454536),(1130,3383655),(1132,186922681532467),(1133,16980287676),(1135,1139538263033618601),(1136,139104798802108),(1137,16510787774),(1138,169330361204789),(1139,9187586568371679437001),(1140,16980558062),(1143,12581147876616525348872),(1144,1126020317795573917),(1145,1396149973036736550),(1147,130857454403665),(1148,8412616123095850721344),(1149,105561505669174),(1150,9003056068993060806852),(1151,869299193499615293),(1152,154487558414404),(1154,16845750444),(1155,130857454665777),(1156,135254360244371),(1160,12101519016052702871593),(1161,8412616116498780954676),(1162,1026930671908069430),(1163,8634116660276118233255),(1165,12101532526851584983081),(1166,7084401004151520624668),(1167,120410617405597),(1168,16510730459),(1169,9335151507164830122148),(1170,12545173125541533229092),(1171,16980590821),(1172,180875367694404),(1173,92368641007625),(1174,414377899525931016),(1175,105563586043937),(1176,436895897662758920),(1178,238047824592932),(1180,139104731644094),(1181,10603913270),(1182,238718270457511944),(1183,89464237222577360865640456),(1184,62870636653085369849487502),(1185,16711868629),(1186,10920927395334150496294),(1187,9076870068535266418886),(1188,135255031472341),(1189,2924853),(1190,130857454641328),(1191,10920940906132697063462),(1192,13208364209916567248966),(1193,1531292598621872157),(1194,1531292598487629853),(1195,15348159487672958091272),(1196,109960826789897),(1200,14020088505352483135548),(1201,2924825),(1203,1035937873579024425),(1204,139105000005820),(1205,2048231),(1206,1071982620496699568),(1207,135255635271852),(1208,137455463809135),(1211,1878047778421571637),(1212,99135754586070623149162501),(1214,1134992872366907446),(1215,16510337196),(1216,138549069316183),(1217,16980558014),(1218,1108014162871943327),(1219,136350046027831),(1221,1130538760897487046),(1224,1139531116677685405),(1225,19932323944),(1227,16980304062),(1229,106115690315806),(1230,139104597016763),(1232,139102650900639),(1233,10331293683944152965152),(1234,16980082861),(1235,108202698242201285109932073),(1236,136905573990601),(1237,972895731106570441),(1239,89464348038150891455676424),(1240,869298093987987615),(1242,13208332683068297371689),(1243,138549069316151),(1246,128658364178609),(1247,70730573144651400432124101),(1248,1892542),(1250,139104597016749),(1251,1044961021591658672),(1252,134702322122836),(1253,869298093987979421),(1255,135251675676831),(1257,9076852030493900923037),(1258,135254360367305),(1264,9003074085041173471396),(1266,1531279404817883209),(1270,37480722203628425615786021),(1272,16980582590),(1276,123709488177312),(1281,1098997070630109317),(1282,1121515068766961797),(1287,16711950537),(1288,1531277205324726301),(1290,22817710147),(1291,1556655),(1292,1581231),(1298,123709488275666),(1300,15101255881),(1303,1695934),(1306,15100805265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e13381470461 0x11ca0dbc4d7038d 0x49c0f881c78852 0x3dc3dd41d3855a) (w 0xc2c37041f18f82 0x17643d6422185ce 0xbce0958a34857f 0xc6e09e82670461)) (q (w 0xcb20c7c1bd031d 0x6f6269851d0902 0xd3639f828d0f85 0xd86224843d0d25) (w 0x224a1aec35506b9 0x141c459825f0b3e 0xb841888220872f 0x9e01381c88443))) (q (q (w 0x1c9a0e4c37d0a05 0xb862c384810a3a 0x125a188c16b0959 0x14ac474437d8ac2) (w 0x134c24b43a18b0e 0x5ac170885e8793 0x12041e4440182ce 0xa9e27c82a68793)) (q (w 0x1aa0d9c4f90365 0x13e428b406b89f2 0xa5627c82948863 0x9da13ec4f904f9) (w 0x13e413c427789f2 0x10ce27c870084f3 0x2612148c4f90521 0x13e4006443589f2)))) (q (q (q (w 0x4627c8010801b 0xd7a009c4f90025 0x13e4103435f89f2 0x118627c896e840f) (w 0x26fa244c4f913a5 0x13e41d644ad89f2 0x13ce27c89bc875b 0xe92192c4f90649)) (q (w 0x13e410443a589f2 0x124627c84908413 0x160a27ac4f9122d 0x7d40c444f989f2) (w 0x3437b41898276 0xa8615085f48a07 0x145e00680130dc5 0x23a22c1c0130d8d))) (q (q (w 0x1baa2cfc5870a52 0x17f600680130022 0x1722312c17f000d 0x8f400346298ac2) (w 0x142c15346378f86 0x4c00885028c7f 0x13840aa81128a07 0x3400986968227)) (q (w 0x1a0e04084348c83 0xa4434bc2b1142d 0x157c11187f68d67 0x154429688e88abf) (w 0x11d42d185c10b86 0x3400885828d8f 0x98413385f48b07 0xac415781b28dc3))))) (q (q (q (q (w 0xaa40e08136855f 0xac6283849a8383 0x170a247c47d091d 0xa5436346e9852a) (w 0x1bae359888a8d8f 0x1cfa22fc45f0321 0x9343e746ed8166 0x1bb4059858d0eba)) (q (w 0x1bb605683ff07ce 0x113437ac0b30fb5 0x1d72376c1910dda 0x117c05986ed0dd6) (w 0x17543af46ed815a 0x1c062ea87ac8def 0x1bb4393c0b30f55 0x81410681b28ddb))) (q (q (w 0x1e1605987ce8f07 0xdec1f6445f88be 0x1f0a3c3c42f08b2 0xf9c3ae873f03a6) (w 0x175422f858d07fe 0x1ec0dc827283a7 0x199c310811b0432 0x1ad405d822f0462)) (q (w 0xd7400d801f003a 0x1e1c1f683910736 0x185c2ff86091146 0x163c0d187070dfe) (w 0x1174376819107a2 0x5cc0f1401d88be 0xadc13386270352 0x1ac410c84a50576)))) (q (q (q (w 0x8c41ca839b0732 0x113c05d822f06ca 0x6c00f80010302 0xfb400e81a306f6) (w 0x17fc45188d5142a 0x1c1c37f86fd0c2e 0x18941e881d30b1e 0x11743768191085e)) (q (w 0x1d72000c0ad08be 0xe1c3e1801d824e 0x173c28e87d280f7 0x17c0fc82c1053a) (w 0x30406e81bf000a 0x12942f586070c32 0x1674118854b003e 0x1ec134887b021a))) (q (q (w 0xe541cc80b1014e 0x235450a83ed08b2 0x19d42ff861f1146 0x163c38386ff0dfa) (w 0x16341e883ff07ce 0x1bb422f845d085e 0x2b40c880010896 0x18dc3d540018166)) (q (w 0x1d744e5873e8183 0x2b43e182c70592 0xa3410982ca81bb 0x46e4cd873f0fb6) (w 0x136c17784af0fd5 0x5ce3f083d109ca 0x17405d81170e49 0x1f840b9834f0082)))))) (q (q (q (q (q (w 0x88418480dd0236 0x28541f6840305be 0x29c30b88a30d5a 0x1bfc37e80ad0162) (w 0x1114220858f0e0e 0xf440c8843b0886 0x109c00380010c4a 0x11741f3858d07fe)) (q (w 0x1ba2003c0b30bb2 0x33206ec52d0a4a 0x2cc06040cd8b46 0x161c29589388183) (w 0x15e414885c08237 0x2b4126875c82e7 0x1f4a0c8c3ff0e7e 0xa4400d83a1095e))) (q (q (w 0x4342e083ed0176 0x5b42bc844b087e 0xdc16887db0b46 0xf441f583d10806) (w 0x228c38386170baa 0x163c37e86ad0dfe 0x2cc06080010f56 0xf4411083ec8183)) (q (w 0x1c3c2416d887e 0xffc056807a800f 0x2cc003858d07ce 0x6462c6819080f7) (w 0x10425781b70fa5 0x8c43e480bb003e 0x9a421f816d021a 0x16341ff83e70322)))) (q (q (q (w 0x285438385ff0c2e 0x1ab420180370612 0xb7c1f5837b0dfa 0x1bfc45183d107da) (w 0x1ec00380a70b1e 0x605980010182 0x1902003c3a10d8d 0x4428b407b8022)) (q (w 0x7c133814c8183 0x5b61738340803f 0x115200ec01d0f9d 0xeec23a419185ce) (w 0x141c2ba837c8347 0x20d4c92709c2 0x1a92000c0b30faa 0x6de4aa844d04e2))) (q (q (w 0x12da0e9c1550cdd 0x241412e41e38a42 0x4ac2bd41f98366 0x8660e289048257) (w 0x582110c5130365 0x7bc1d24161855a 0x9764e78434849b 0x25b2133c50f0269)) (q (w 0x126a139c525040a 0x122a15bc50905ea 0x149421842bb8b6a 0x78a144c2790512) (w 0x1272168c1b309ea 0xfb21a7c5510ab6 0x175c434435d890e 0xdee05987d886cb))))) (q (q (q (q (w 0x15021bec25f0b8d 0x2cc3e443958782 0xe6e059893a8733 0x6ca1d0c5d70f09) (w 0x8ba101c20b0406 0x6ca00fc22d003e 0xa7c150420b8a1e 0xa8614a8882853f)) (q (w 0x1702217c5ff0b8d 0x241804431852a 0x172412685cc887f 0x15b42d18581049b) (w 0x135426e8850889f 0xb0e16184f888ab 0x64c3d644599106 0x121e08b86bc88bf))) (q (q (w 0x1eaa0c8c2cf0321 0x108414d44af847e 0x138c1ef429b8462 0x16f427b866a87bf) (w 0x108c3e444218b46 0x49c3ac44d58f9e 0x138e219888289b7 0x147433584f70a75)) (q (w 0xee42a044e589e6 0x16941d682f50922 0x248a1dcc499092e 0x15841dc44918aea) (w 0x141c2ba896901da 0xa2c153811a81db 0x15d442a411b8866 0xee60cd87328517)))) (q (q (q (w 0x3b227ac44f06f5 0xf1c0a740ed89be 0x13de07f82ca829f 0x4c00680110d3d) (w 0x2cc056801c89f3 0x144e3298230803b 0x1502168c58705a1 0x32c21c45178a1a)) (q (w 0x912065c5570aa6 0xc24315452b856a 0x1b6a303c3a909fe 0x15842f68499054a) (w 0x1374283856d12d2 0x17b626989e0854b 0x17042e185a70441 0x94414b4221852a))) (q (q (w 0x5a60b4818c852f 0xada304c4110eed 0x130c23242b789be 0x11ae2be846a88cb) (w 0x17a21efc56f07bd 0x131c3ab42d385a6 0x7e613e81f88bd3 0x75a110c5750441)) (q (w 0xab40c541d782de 0x72e0a181ca8317 0x123204ec46b0139 0xb940c1427d8982) (w 0xa2614682888307 0x126a146c4231351 0x13405d446b8602 0x150230cc115091b))))))) (q (q (q (q (q (q (w 0x179c0e54621840a 0x50411741cb91aa 0x189e0f482e08c4b 0x1e6a159c2510565) (w 0x132c3d146378df2 0xb4231bc6f90c6e 0x1ef2168c783035e 0x211a320c7bb097e)) (q (w 0x2cc3e946679156 0x13d400084bf0cdf 0x1a7c05987d08d3f 0x2ac3b6469f849e) (w 0x1a7a358c7d30d4b 0x26740d9469f81ee 0x207a35ac5790522 0x2142363c4cb097e))) (q (q (w 0x1b1e363881d098a 0x44009800d05b9 0x1ba60a1893485bb 0x1bb602881431279) (w 0x50c462886d0535 0x8c40a480048537 0x3fc2394005834e 0x168c3be8872834f)) (q (w 0x79c0d946f98aee 0x1b86370800483cf 0x10c213dc27b0759 0x4c16b44318aee) (w 0xb5e17f82fb0022 0x12b400982db07f5 0x1f217dc011001a 0xc0c12d406f80de)))) (q (q (q (w 0x12b610b870c8607 0x10ca3abc8c50ddd 0xe6c2bb88830d2e 0xdec2ec80b30f86) (w 0x1df611482488eef 0x1792201c5490805 0x134411478785d2 0xec03547898e66)) (q (w 0x16042bb845880d7 0xb0c13382a688b3 0x11643bb42678b02 0x1bec159898288b3) (w 0xacc14087f68567 0x168c2bb85c10b02 0x27c2140c4590eee 0x230c2d18577074a))) (q (q (w 0xa0614087770b02 0x16f4502850107e5 0x139c47342b38aee 0x11662ff870c87e7) (w 0xaca289c5130175 0xace2ac855d0b22 0x249c0d485a505ad 0x13ee00484fa8353)) (q (w 0x16042d186831275 0x1ddc14080b30a36 0x64e11f81928503 0x23ca2c8c2c708e5) (w 0x223412444ed89da 0xab4517424b8496 0x1c3614087848df7 0x74c3c1808d0365))))) (q (q (q (q (w 0x138428385610b4e 0x8c1288782811b 0x25a429185390a76 0x141c27081a9011a) (w 0x15dc50c84e28047 0xff428682fa811b 0x24ea0d4c07f0aee 0xbdc12981b30d2e)) (q (w 0x1be42bb888307ba 0x74e05988ad0182 0xbee2c7842f0e0d 0xe9c07484fb0665) (w 0x68c1d281ed052e 0x1be42ae85870b9e 0x168c44180590a46 0xffc1dd83630aee))) (q (q (w 0xe9c035833280b3 0x173c0d1813103da 0xeec1b483630dd6 0x136428d86b50a4e) (w 0x1ad410285270a7e 0x27428d83bb07fe 0xc0a02cc4a100b2 0x74a035c5771406)) (q (w 0x234125870d00b2 0x19ea011c24b0046 0x158c0354059853a 0x16442e185c10a1a) (w 0x1e1c488408d8aee 0x1c5c18780a70086 0x178c3f5862f0d0e 0x15dc2d780c50536)))) (q (q (q (w 0x1c3420f858d0502 0x1f840a187dd0046 0x107c04687950f5a 0x96a021c0230e1a) (w 0x170c2e085010ac6 0x10a046c235013e 0x10e29580230326 0x23204ec7ff0351)) (q (w 0x107c021809d0aee 0x11c2021c0230e1a 0x184c34482a30752 0xc3c0d380510176) (w 0x15dc159859908aa 0x10c3d1881d083e 0x166427480230e1a 0x1c3420f85770566))) (q (q (w 0x156419f40438046 0x1c3402184dd124e 0x249c15940438046 0x10c25e833f0ab2) (w 0x1c32011c0230e1a 0x1f2a011c0230942 0x8c34f80438166 0x23611482448047)) (q (w 0x11e204ec51b0d69 0x9ec0a7409f8752 0x1164383414f81da 0x17c441086e08327) (w 0x74e28c83e88353 0x7b61c28383092d 0x8d63f584bf0fd1 0x1e52125c30f1235)))))) (q (q (q (q (q (w 0xb7c449425b89b6 0xa061ee891e84f7 0x5c214bc04912f1 0x820b8c30f014e) (w 0x23540b84021828a 0xa6e2aa80c482e3 0xb9410f854d1195 0xfca159c143099e)) (q (w 0x2dc25243038ae2 0xcce20d84b8816f 0xfaa19fc51f128d 0xe44201436391ca) (w 0xfc0bd43918726 0x25520bdc4b7096a 0xf1c03f43a79192 0x18aa1fec83307e7))) (q (q (w 0xb94260847d09fe 0xc2442a85bd10ba 0x101c49385510b16 0x2104443882301b2) (w 0xea42d283fd0d3e 0x258c30c43fd88e2 0x20e417284c10d76 0x1f9440c872d1076)) (q (w 0x31449385350b8a 0x16942b685bd09fe 0x171403f8826818b 0x16f41e380c50a6a) (w 0x13d4062c5a50ada 0x494093847107fa 0x132c17643fd88e6 0x100e40c8839009a)))) (q (q (q (w 0x162c27e81f30365 0x7ce1b480d9080e 0x7cc217c4030e59 0x221c49385370a5a) (w 0x8c06780f501e6 0x11cc09280ff07fa 0x16f42e081cd08e2 0x249c20140cf8b4a)) (q (w 0x33c1ad872d078e 0x3fc1fe80230b4a 0x33e2388473024a 0x102439683c70805) (w 0x33c2a885570aea 0x11c409283fd0046 0xcc2067c47301fe 0x94c0688407001e))) (q (q (w 0x17042a8840881e7 0x154406c40f381e6 0x11cc1ad80e30b82 0x1a7c21740f58b4a) (w 0x11cc07f813101ea 0x16944938887019e 0x362098c471079a 0xf841ad80f30b16)) (q (w 0x33e06785a506d2 0x234a079c473025a 0x206402684cb05ca 0x4c4079872d1072) (w 0x3fc2d28927079a 0x1a7c23883a908e6 0x3d406740f3910e 0xf3416380c4819f))))) (q (q (q (q (w 0x21042d2856d0b82 0x1a7c2388473019e 0x31623883c701e6 0xfcc079c023104d) (w 0xf1c06780c508e2 0x12a41a140c588e2 0x205a067c7050d16 0x1c1c30b8103091a)) (q (w 0x10e021882681eb 0x3142c780f5082e 0x3d63b282f30e56 0x3d40908991070d) (w 0x249c41540f58b1a 0x249c3fd4131897e 0x8c4138417039b 0x3d62d280c501ea))) (q (q (w 0x1cb4101806f06d9 0x104026879f05fe 0x1aec1a286431072 0x1bfc382886d0d16) (w 0x1c41d84c50b1e 0x11d41fd83a905be 0x38c07280e709fe 0x16f421c843104a6)) (q (w 0xf7420888190b82 0x3d40118577083a 0x1e06285a50192 0x1be1fd89270a01) (w 0x132c071c9271071 0x65c10b87cc81cb 0x206412f80e501cf 0x1edc2bb841d0b82)))) (q (q (q (w 0x8c06285a5104e 0x169435985c081cb 0x2c04b806e81eb 0xf7421c80f501a2) (w 0x9fc0118827083a 0x3944e485c10b7a 0x1c06285a50b5e 0xb0430580048017)) (q (w 0x17fc46a80bb0062 0x1c1c37e86750c2e 0x7bc1d2858f0c3a 0x25ac41588e9105a) (w 0x127c4938589132e 0x1be0e687f9105e 0x97c134861d0b81 0x4bc51a406f80de))) (q (q (w 0xbb4026872b012f 0x73440b806f0fc6 0x3462c4889a80df 0x42c23a83cd0e55) (w 0x10443a4806f01fe 0x1694003800b082e 0x9a40ca4007818a 0x1be08582ec8017)) (q (w 0x1eda072c4d105d9 0xbb207ac7b50d3e 0xb9435d41cd898e 0x80e384858e83e7) (w 0x20e2129c27b12ed 0xb7c1cb427b8a0e 0x101213fc54d07da 0x162447442ff8ace)))))))) (q (q (q (q (q (q (q (w 0xda61e1850286b7 0x27e21b6c55110fd 0x15644c54387824e 0x14a4193832c872f) (w 0xf2c108808487bb 0x6f401f82e0810b 0x1f3434f87ca807f 0xacc2a487748423)) (q (w 0xfee01187b687e7 0x8ec01980890631 0x5ac0eb81d90bd2 0x118a019c6350cc6) (w 0xc3419e40899296 0xcc420741d78726 0x17342e785630a46 0xe7419843198b12))) (q (q (w 0x19440e58656867b 0x49c23b41cb842e 0xff608a86bc8727 0x97c2a488cf0915) (w 0x16ac168832c8807 0x147426c85610b52 0x236443d42d192d6 0xb02196c8a3118a)) (q (w 0x19d423e81d90c16 0x107637e88d50e0e 0x10be25386d90bdd 0x5c21d3c271074d) (w 0xcfa0b8c049008a 0x137447e433f864e 0x115624988ae8863 0x87a22cc051135d)))) (q (q (q (w 0x134176446388fa 0x118e0a1846288ef 0xfb2245c6d50489 0x228c43689770806) (w 0x151c2a681b68807 0xa2e2b6828a836f 0x32246c5110729 0x1f0218fc325063e)) (q (w 0x155c20443258046 0x12ca25cc585093f 0x99c24544db89ba 0x122e3e089f10f82) (w 0xc9624583250f6d 0xe92245c0511261 0xe963e085a31162 0xe940d880d50fed))) (q (q (w 0x1f0419280f50b02 0x1f044f887c104ce 0x3d61e2851681ab 0x12aa050c0090141) (w 0x26e23e84c90136 0x1d820d8c3bb06d1 0xc9612284e90972 0xe4c1b4c0ab0eb5)) (q (w 0xe4e2c280d90362 0x12ba1d2c12706d1 0xc9620c83250726 0x18c21c9c2ad06d1) (w 0xbe2255c56f09ba 0x10642c282f98ade 0x138e20884728973 0x10da1a0c3130681))))) (q (q (q (q (w 0xe4e46a839312e2 0xda227ac41b1351 0x12bc3df85810316 0xf9c44c44fb8f7e) (w 0x244c24544fd87fe 0x13d431887b309ba 0xb7c1a989128a03 0x121c50880410e42)) (q (w 0xe4c30786a10176 0x154c2b785930f76 0x12bc27e87b50a02 0x1cf408782430f22) (w 0x160419287b909f6 0xd4e3df82250f7a 0x30c1ea80af0d31 0x184c45185e712aa))) (q (q (w 0x2ec17282e70c22 0x1ed4028848b0992 0xd4c20d84150f66 0x43c11287bd02d6) (w 0x1ee412184af0f22 0x1efc06a87af064a 0x1eda061c4fb0e7a 0x30e06183538e4e)) (q (w 0x30c2c6817f0491 0x12be1e089c68727 0xf2219fc58b067d 0x1142f543c98a12) (w 0x17543e044fb8092 0xc4c186819089fb 0x1406038886e8627 0x3b21cfc39f073a)))) (q (q (q (w 0x28a43dc45178866 0x3543df85d907f6 0xb0c4d2452b8b5e 0x1eb429ac58908c2) (w 0x82a295c3fb0a56 0x140c15085c30196 0x4a2105c295118e 0x148c1ad4129842a)) (q (w 0xcfe269833e8a07 0x6761ff83fb0339 0x271229bc58908c1 0x14e62c485370586) (w 0x62a050c00f0141 0xf6c51245478b12 0x9362d1824c8aab 0x61c00245598aee))) (q (q (w 0x1bf420e85ff11aa 0x3fc12f858f0e0e 0xf0c28684750b86 0x93417e882b0c3a) (w 0x162400380f70262 0x8c2d188270a06 0x17542ec88351052 0xc02002c7f9105e)) (q (w 0xe42014c0290712 0x70c0f34131871e 0x241c0c6418784a2 0x14741978167073a) (w 0x134c0de803f05c2 0x28c05485ea82cf 0x2a62eb88368147 0x1b320e1c57d0cf1)))))) (q (q (q (q (q (w 0x5741df41e787c2 0x1a7c3cf43898afa 0xf441d343918f3a 0x20cc34f8840877f) (w 0x9e013838a883b 0x1dd22aec2d10f29 0x12431185a107aa 0x15bc2184045808a)) (q (w 0x12be26f84ae8863 0x1162125c4c90495 0x130c23144598992 0x5c6028817088c7) (w 0x217a00fc2cf003d 0x215a167c825098a 0x1a022b3c85f097e 0x13143e94591878e))) (q (q (w 0x9c15b45938f92 0xbd41e440278a12 0x3416c81bc8793 0xc842d3c0130022) (w 0xc862408001097a 0xbd41e4857d004d 0x9e16883c70642 0xe9a17ac5a912d5)) (q (w 0xbd401341b7836e 0x13fc0db87aa804f 0x84c39f8541047a 0xf442ea87c302be) (w 0x1f6c1e38001097a 0x1f4c26387930d3e 0x9e0598001004e 0xeda190c69f0de9)))) (q (q (q (w 0xe9e01380010166 0xede42b84cd0f51 0x13cc3ca84cd0fd1 0x12f41db85d50d02) (w 0xf1c000869f05a2 0x12da013c3a7004e 0x161c2b0890503ca 0x169c265849483cb)) (q (w 0x7141dd83c309f2 0xe9e25e851d05ea 0xc0400480250e25 0x44c0aa85410786) (w 0x594363820d0a16 0x44e25e81ab074e 0x173c31b86271209 0xe9e28e82d112d6))) (q (q (w 0x1a7c4c080b50ded 0xa9c1d380b58b26 0x9c08985cf055e 0x2d21dbc3e70002) (w 0xa9c1578001004e 0x9c1f38113074e 0x10a423840b58002 0xf9c157c3ff0b1a)) (q (w 0xc0424b852d004e 0x1b1c0b284bd02b2 0x156c2a883a7076e 0xf9c08980b512fe) (w 0x1c4a0acc001004e 0xc04012852f0012 0x156c0ac834f0932 0x12f405a897f0aa2))))) (q (q (q (q (w 0x44c1d386c702ca 0x1494013800107ce 0xf0c1574001876e 0x601383e70002) (w 0x9e3f887e30fca 0x1b406f81110e51 0x1b607c80fb017a 0x20ea05ac41f03ed)) (q (w 0x223c2de41118046 0x56620c856d070a 0x7de088841908e1 0x564157c7ff0bf9) (w 0x44420c80c503ee 0x3141a882ae82b3 0xf0c0d185fc83ef 0x1842157c1111322))) (q (q (w 0x1ac2180c2e50806 0x1882157c475055e 0x1b1c0b282210a0e 0x3fc23b4221897a) (w 0xbcc398846f0442 0x4440fb8417103e 0x446157815910ba 0xe7c2c280d90b05)) (q (w 0x11c41e1841908e2 0x14c423841598832 0xb4c27d834083ef 0xf4c1ea81d70d26) (w 0xabe20f86308443 0x5660ac80b31085 0x92e1e889290495 0xacc355854b1269)))) (q (q (q (w 0x1f6a159c14307e6 0x45c39a415982b2 0x1f7c31f88068683 0xbbc0e5434f8426) (w 0xe162d485cc8397 0x6421d3c6f51085 0xfc41f583d307aa 0xe3c34d82d28323)) (q (w 0xb544888549015e 0x228c43686890eea 0x24b430886130896 0xb94267810d0176) (w 0xfbc3a543b780a2 0x8fc3f287cd076e 0x1edc2b9883d1086 0xcdc1f384290566))) (q (q (w 0x7ee22481fa8793 0x24441f88781071e 0x1a2c35483fd05aa 0xb9436986d10c2e) (w 0x1dd42a482ba87df 0xb9426782bb87e2 0x1ff441e845d07de 0x7ee21e81fa87e7)) (q (w 0xb8c1bb82bd0a85 0x18401042bd85ca 0xed434e86050bca 0x1f3405281fb057a) (w 0x24440868037071e 0x2ec1fe813f05aa 0x1a9c30b86350d12 0x14417284cf0d56))))))) (q (q (q (q (q (q (w 0x109422e83c907de 0x1ff441e83e7066e 0xf9c19b842507e6 0x8fc3f240218792) (w 0xacc3db84290042 0x1cb2010c3e7066e 0x2ec1fe80ff0af6 0x69441b80510042)) (q (w 0x185c24282b30f6e 0xe3c1d78180806f 0x1dd416a891107a6 0x184430988a30d12) (w 0x14417280bb125a 0x20f43fe81a708ba 0x1cb2030c0db0042 0x18601080610256))) (q (q (w 0x8fc42081a705d9 0x69441b8051099e 0x121401082b30f6e 0x1f941db87cc8257) (w 0x20dc030874b0256 0x1edc242883d034a 0x1b4c15d40618566 0xb9426780370d56)) (q (w 0x27c16a403780c2 0x4ae11f8840813f 0x27c34587050b1e 0xfc4226874b025a) (w 0x20dc03082e5099e 0xacc3db8485034a 0x8601b87e50042 0x228c37f81eb0255)))) (q (q (q (w 0x1edc01b87e50042 0x17543df40218566 0x18618586c0806f 0x1eda04fc571055d) (w 0x352095c727064a 0x1eb409587b90bae 0x1dea061c58d0186 0x1dd402480450a92)) (q (w 0x30c01b40458176 0x3561fd87c1006f 0x4ae2ea824f0f81 0x1efa09fc029039d) (w 0x6063dc80c3033a 0x174c3e089a106d1 0x1ee406187bf0f56 0x1ee415f81810f6e))) (q (q (w 0x1efa0c0c0c30f7e 0xfea0cec0c30e02 0x6743e041a786b6 0x14520fdc51d034e) (w 0x1b9c0f542af8612 0x1f040d3851903e2 0x1e440fd87bd006e 0x1eb43d580c30f7e)) (q (w 0x1160868044806f 0x1ecc3da873d1226 0x15641058485097e 0x1ebc3e081f10a56) (w 0x5fc06187bf0f5a 0x16242918525006e 0x21b445187070c2e 0xde3de819d0dfe))))) (q (q (q (q (w 0x163c25f85d503e1 0x1eb401b80c30f7e 0xde3d680d50f7a 0x1eb401b81a709f9) (w 0x1eb409580c30f7e 0x33a01bc0c30f7e 0x1c8406ac3e1009a 0x6041d483cd0362)) (q (w 0x15540c0412b8b12 0xa14320419d86a6 0xdc29b84bd0226 0x1ed400087b705a2) (w 0x69e0c080c30f7e 0x1ecc09583a508e9 0x1e440d3858f1452 0x1ed400083930f6e))) (q (q (w 0x1efc0c08037033a 0x1de201bc7ab0186 0xab432340c38746 0x16341f381c68257) (w 0xdc12f82fa8303 0x209c2bb888d1106 0x11fa0c0c7cd0302 0x15d427f883905ca)) (q (w 0x223421085c3006e 0x1e7c2c786ff10da 0x20ec08d88db104e 0x12f426b84d91032) (w 0x20e208dc83b09ca 0xcc282419d81ee 0x1a6c4da8137086e 0x1bfc37e886d11aa)))) (q (q (q (w 0x1e7c0b5834b0e0e 0x23fa019c47d0ffa 0x237c10b8197054e 0x8f42758213006e) (w 0x53c41388390066 0x60419b864b078e 0x145a019c11b0f9a 0x20e43cf881904e6)) (q (w 0xcc25f84c7098a 0x177c38a868f0236 0xce2d7845d056a 0x38e2d184bf01c5) (w 0xf0c456842908f1 0xcb43a5411b8cd2 0x15e4474803701ba 0x7cc27f85bd06da))) (q (q (w 0x46c003847505ca 0x20642d1858d0346 0x163c37f886d07ca 0x14f2003c0e31072) (w 0xf0c28685c3030e 0xbd428e859f0cd2 0x3dc003883b0cd6 0xa22003c0330fca)) (q (w 0x1d2c2e782cb0a62 0x1c1c2ff88950256 0x8f410980370b1e 0x210c2ea87e50f9a) (w 0xbd441d84bf000e 0x68c33484751072 0x182c00a40338a9e 0x6341718437136a)))))) (q (q (q (q (q (w 0x1bf431a886d11aa 0x5ac02787070dfe 0x2064019879f0696 0x1cb41e3847d097e) (w 0x28d423a883b0f9a 0x68c334842d05ea 0x210c3fe883d0a9e 0x12ba00ac839000e)) (q (w 0xb2a019c2b70312 0x65c027c25f0256 0x20ec01b84c5042e 0x3761a7823d0426) (w 0xb2c1248a1704ed 0x20ec2f481f50256 0x163c383863502ce 0x3743cf84d100a2))) (q (q (w 0x3762c683e51032 0x147424084d302f5 0x3743e6411b8b0e 0x4de13b803681bb) (w 0x17543f280dd0029 0x2692003c0071086 0x5615582a70866 0x37614389690349)) (q (w 0x163c383865b0339 0x131c2d180dd006e 0x1e7c3e6866b1076 0x9ec29d40dd802a) (w 0x14940cb84bd097e 0xb2c10b825f0866 0x8f410980370f9a 0x54335883b01ba)))) (q (q (q (w 0x17642e987e51086 0x191a003c007106e 0x1f340038015824e 0x97c25f80e681bb) (w 0x15dc21088831076 0x223407b8839006e 0xdc1be888281cf 0x109c18e414f911a)) (q (w 0x1aec40c82df09d6 0x128c32d879f03e6 0x19ac41d4167904e 0xa9c2e5852d02ce) (w 0xb0c2e184ff0a1e 0x17fc436814f0aa2 0x16342c787070dfe 0x3dc41c80370b46))) (q (q (w 0x139441d414f911a 0x1f340a784bd097e 0x37407b883901ce 0x39e11e803681bb) (w 0x1c2e98015106d 0x73200ac0dd1086 0x543e640dd8096 0x9a432a822c802b)) (q (w 0x1c3c0f9414f842e 0x1bac32341678b1e 0x1f942ea8843006e 0x21ea0bdc7cd002a) (w 0x93c41d80e30926 0x543f285d51086 0x191a071c17b042e 0x20dc071874b0242))))) (q (q (q (q (w 0x1c00a87e50bb2 0xa1c01b40078f9a 0x38e08786be802b 0x5ee24084d30385) (w 0x1f6a0c0c2ad136d 0x2ac4404189936e 0x69e2228834833b 0xda0d8c13b039d)) (q (w 0x72c23141c7847e 0x16520e5c2170dde 0x26c449d41cd8ade 0x6dc39f852504f2) (w 0xf2c2a0853f09fe 0x1e4c243872307f2 0x1a5435586170166 0x18fc2a041b787a2))) (q (q (w 0x7c610a83cb0596 0x1584153868d0e85 0xb7c24d849d0a16 0x1cb408b804b125a) (w 0x90c3cf84e703e2 0x7241f8404b8ade 0x4ec025867e8393 0x110c2e388af04be)) (q (w 0x13c2dd404b8486 0x8541e5854109fe 0x121c1f5872d0a8a 0x17fc30a86a90e22) (w 0x1e7c3e6804b0cb2 0x90c2738443036e 0x24e434681348097 0x13e2c082670586)))) (q (q (q (w 0x684021804b074e 0x1662021c1c709ce 0x106c2c284e711c6 0x161427384128097) (w 0x872021c0430836 0x1d8a09ac61b0ca6 0x62c3b141b78156 0xc620f8c5810156)) (q (w 0x1d8c156806d044a 0x2cc05585fb1032 0x9c4223861b0cb2 0x1f2410b81f10e8e) (w 0x2092036c1c70086 0x10e021806d009e 0x13e40b89431031 0x1b63ce84b30f3d))) (q (q (w 0xbe442381cb1089 0x20a43d085810536 0x20da0f8c2430cba 0x108c20d81fb8166) (w 0xe6440c41f183e2 0x90c3cd420b8832 0xbe440f881d0396 0x206c2c0820b0536)) (q (w 0x13a0f8c1f1102e 0x10c0f883e70166 0x139c0d0404f838e 0x10c0f8804f0417) (w 0x135432e404f838e 0x10c02787c90f9e 0x13e0f4817c8087 0x1d1c39489590269))))))))) (q (q (q (q (q (q (q (q (w 0x2ac3b1811f0246 0x90c3cd87c9042e 0x268440c41358086 0x6dc09a88250046) (w 0x108441d41358f92 0x8441c888390396 0x15b419983e70d3e 0xc0c16388e083e3)) (q (w 0x15b419981f101e6 0x3cc16380ec81e7 0x3ce099879e81db 0xe6c24381230e45) (w 0x2cc34a86ab0c2e 0x34c1c282fc83e3 0xb2425782c503e2 0xf7c3c284e70606))) (q (q (w 0x1d2c08f8646847b 0x85c30888c50c36 0x1cb40918766823f 0x20dc08f84870156) (w 0xe9c079823d0f9a 0x139c1ef85990836 0x4d407685810ade 0x15843a1411f8086)) (q (w 0x20ec1fa851d058a 0x1f3441c88270396 0x10c08f80b3047b 0x1f2c0f8801c8493) (w 0x3b41d3823d0492 0x3b608f8043026a 0x3b4025c2c50095 0x3ca076c043026a)))) (q (q (q (w 0x10c09a80ed0096 0x90c09a84e70342 0x162406c4043838e 0x3b6107848c8097) (w 0x47e41d80011059 0x1d2209ac12708e9 0x103a0d0c443088e 0x8c41b41f1863e)) (q (w 0x9261c18540847b 0x312130c2610b39 0x56442742678832 0x14a4193850082b3) (w 0x1134086892c84e7 0x6960d2803684ef 0x9ee3b582b30ec5 0xa1628f83270669))) (q (q (w 0x186a120c241006d 0x247c3af42878bfe 0x1e6c172879c8513 0xaae05986468537) (w 0x9b63f2826d0e95 0xaee3f384190fc9 0x209215ec5d70f51 0x77a15fc3a70836)) (q (w 0x77e02480bb0ca6 0x85c49f87570c5d 0x10c3f042c780a2 0xb4620c84728593) (w 0xb563e484d5110d 0x1022171c88f0b99 0x254c37a42fd87c6 0xa1c39d43038d3e))))) (q (q (q (q (w 0x27943ac86ab0316 0xa1e22182170156 0xeb428582490861 0x15842d5846100f6) (w 0x58437d82ad070a 0x2ac3ac42498b02 0xa1c3d182490617 0x160411f80370086)) (q (w 0x1d82036c3ff00da 0x8fe2c08419093e 0x1e4a124c56d0a71 0x1e8412487a900da) (w 0x165c204406d847e 0x2ac3ac81610ac6 0x1604079806d0f26 0xad412d847280db))) (q (q (w 0xbbc0a4821e8493 0x162416188b8843f 0x5d42d180230f3e 0x1bd2143c06d0f4e) (w 0x1e9c3cf83910ba6 0x5d2177c3e700da 0xbbc03687a71342 0xa1c3ce41758616)) (q (w 0xdd20bac79302ea 0x27043d28475061e 0x2b43ac825b055a 0xad42c787050d16) (w 0x1e9c3d084110f3e 0xa1e0ba892b00da 0xb8408d81e91381 0xa1a08dc1650c6e)))) (q (q (q (w 0x1b43d3811b012e 0x46e3cd81750f42 0x924143c0ab0f25 0x46e0ba87a10236) (w 0x1e6c026810305d9 0x43cf85370226 0x46c03687a70f3a 0x1c7a124c1750f42)) (q (w 0x5d43d08249012e 0xe142a7807a812f 0x1d6412d82ad0df6 0x1e7c2c482b5012e) (w 0x1e9c08d879d0002 0x25e0ba87a100da 0x1e7400089f90f3d 0x96a08dc3c70b66))) (q (q (w 0x25c08d82b5050e 0x5d43d0806d0f4e 0x15241ae822e812f 0x228c38385ff0a96) (w 0xec19e411b8dfe 0x30c032894100fa 0x1f626b85908077 0x1b431885730489)) (q (w 0x21dc0fb807082eb 0x1b43ca85d70f42 0x4ce0ba81330f3e 0x5d62b685850499) (w 0x10640ba81330f51 0xd4403d40f381e6 0x17543d480c50a06 0x1e5203dc0f30f4e)))))) (q (q (q (q (q (w 0x1ee03d8097812e 0x1e8c01b829b0805 0x168c3ce80f702e6 0x14740b2858f0dfe) (w 0x105c1ad899703de 0x3cc3d3807b0822 0x4ce2ea809680f7 0x1ea4011807b0f3d)) (q (w 0x1ee07987a70266 0x1ec3d085d9012d 0x14940a585ca812f 0x8c0ba879e81e7) (w 0x1e5415e80970f4e 0x1e8404b87a700da 0xa3c01b406d80f6 0x25e0ad803680f7))) (q (q (w 0xda099c151006d 0x8dc01b414b8506 0x26604c803682a3 0xda0adc573006d) (w 0x15fc01b41658af2 0x5d62be803682e7 0xda0fbc223006d 0x57401b415782ae)) (q (w 0x88e114824682bb 0xa620b1c22902c5 0x8cc01b422f8452 0x8de14980368467) (w 0xda122c91d006d 0x24c01b42478522 0x92628d80368127 0xda12dc35f006d)))) (q (q (q (w 0x122401b42839116 0x8261048036850f 0xda147c55f006d 0x7e401b42918dd6) (w 0x27604e803683f3 0xda149c389006d 0x8a405041c38386 0xde0bd80368143)) (q (w 0x6600d80191249 0x20b200dc0071081 0x8720bdc833044a 0x1164021421d809a) (w 0x260a114c6570bce 0x4ae2c087cd0256 0x20ec12182290f3d 0x126a114c7cd044a))) (q (q (w 0x7d414cc5410706 0x144334818d0a12 0x10c26e8a2f0992 0x4ec33f8581070a) (w 0x179c479829d0452 0x71c328865710e2 0x90c3cf87cd02d6 0xa62114c2251076)) (q (w 0x62c3a542998a12 0x4ac42182290c36 0x1f3415581c7042e 0x253416e412b8b02) (w 0x4b43a94229896e 0xaf62c486c48537 0xd9216ec0150fe1 0x4842a742ed8046))))) (q (q (q (q (w 0x8ec2a589a685df 0x1c1c37e866311aa 0xc2e2c489208477 0x22ca18ec18b0ec9) (w 0x12c42cd4015802a 0xc9625085c30c12 0xc4211dc16b0475 0x8ec46a829d0cf6)) (q (w 0x1aa41f8423b8dfa 0x231445183628623 0x4f609e818e865b 0x1aa4388896107d5) (w 0x1f920c7c6590bfe 0x4ac420433d8256 0xd3e367848e8257 0x61e49c81870a75))) (q (q (w 0x7760ee81e109d9 0x4aa0f0c2d30ee9 0xb4e3f2812b800e 0xd4e39f82710fb5) (w 0xd761cd82ab0f99 0xa2623482890e81 0x1f9a1afc785106d 0x148c2ea80d3040e)) (q (w 0x142c0ae849a86c7 0xdb6059800686d3 0x21021bac6fb0021 0xdec42043778046) (w 0x1ec04b81508707 0x5460ae8150812f 0x126416f813b1249 0x106406c4389892e)))) (q (q (q (w 0x9fc43d438f8b0a 0xd601a88f284ff 0x143446380f30529 0x16e41f840f38782) (w 0x39602880e48723 0x1b2095c0230255 0xe040f042438486 0x46c0a485f700aa)) (q (w 0x1bfc43688a305ca 0x1c2c11285fc80ab 0x4ae29a812a8237 0x526286837d0b85) (w 0x882073c0e700d9 0x27943ba80490896 0x235434586a90176 0x1b4c36586d10c2e))) (q (q (w 0x786172847d0982 0x88630c83150e59 0xb9445781d700a9 0x67c382868b0bfe) (w 0x1bf446a847d0e0e 0x13041a786a680ab 0x7ca0cfc9e505ca 0x2bc2d041f38982)) (q (w 0x17743e5434f814a 0x6840d3875486fb 0x1f2c00087cc8343 0x283c40c41a78f9e) (w 0x11e02385128703 0x1b2119c2330549 0xa7c16042418482 0xb7c1888658853f))))))) (q (q (q (q (q (q (w 0x113c00d43118b8e 0x84e109806c8727 0x1b20abc15700d9 0x142c29e439989d2) (w 0xe9605587688747 0x270415683af8f9e 0x61419182fe876b 0x83c0e741858b0e)) (q (w 0xc8e15382ca85ff 0x14521e4c2251075 0x8440c43cb80e2 0x41608287708043) (w 0x266a1f1c10d0ea5 0xbcc39143e5815a 0x137404f43ef8e7e 0xfd636a806c87e7))) (q (q (w 0x14521fcc4eb00d9 0x97216cc2db05b2 0x12fc0e0425d8b12 0x836106806c8383) (w 0x1b20a9c15300d9 0x138403641338266 0xfee26c806c85b7 0x1b2102c20500d9)) (q (w 0x15c036405d80ba 0x14e029806c80af 0x1b20bbc17700d9 0x554036417982f2) (w 0x16e02d806c82ab 0x58a036c19900d9 0x5fc3be416382fe 0x2360bf808c8333)))) (q (q (q (w 0x5fe2c2841b0399 0xb940f983910efd 0xb1a0e6c86d1146 0x2cc37142c782d6) (w 0xc621c8c2d90d92 0x1bc218cc2ad1382 0xc3c46a81c10be6 0x163c03181388383)) (q (w 0x554036406390ae 0x640b64139841a 0x1bfc45187070bfe 0x25a00cc7050d16) (w 0x25e2b285530132 0x1f6204cc08b0be1 0x17fc12f82370b8e 0x11b4078845a82db))) (q (q (w 0x284435c88a30d86 0xde41bf80870bca 0x110407080df002e 0xc434f825f06b2) (w 0x18342e3825a81e3 0xf9c20e869f0ee2 0x21c07080170bfe 0x111412f861f01be)) (q (w 0x5b405d80310ea6 0xd5407842378c2e 0x10cc16087f081e3 0x17d402f81d100f2) (w 0x17e00b886104be 0x6fc160823105b9 0x2fc078805f0376 0x17c4301823701de))))) (q (q (q (q (w 0x37c00b80870b42 0x2ec018844501c2 0x17fc30f816d0ea6 0xc612f86750c2e) (w 0x5c0ff863d0c89 0x1ce405d80791042 0x197c308814f042e 0x1f6414e81b510ba)) (q (w 0x265c341896b065a 0x1fc412d85890b46 0x11141f3841d101e 0x8140d940178ee2) (w 0x10643ff405f841a 0x84c16d854080f3 0x1f9a043c3c30a12 0xc2a05fc5d5076a))) (q (q (w 0xc7c20340ef8a66 0x102c0be40f18096 0x11f42608088829f 0x9ac10b88450456) (w 0x22609d813302aa 0x17e2099c2650b39 0x61c2e1405380a6 0x93c427416d8a1a)) (q (w 0xd2420240bf817e 0x142c24d8541068e 0x1adc1f0853702aa 0xd8c3f38213095e) (w 0x162407b884f0baa 0x206c2638667097a 0x1c05f8847098a 0x26841d240bf8f0a)))) (q (q (q (w 0xb0a0ddc7cf047a 0x62c3b441bf8b12 0x162430d874d0156 0x163c38385ff042e) (w 0x8ec2b184a883a3 0x1da415681ff8b9a 0x7442c780e70156 0x1f3c2c483b5108e)) (q (w 0x2fc0dd835f109e 0x3360b280cc8377 0x26443fb80cb0499 0x52435b40cb8b12) (w 0x140c3a687cf0196 0x8f42c787070bfe 0x16242ac4149909e 0x52435187ce83a3))) (q (q (w 0x1f9c2c787070bfe 0x94445983728293 0x265c14787f70ad6 0x59406686b707c2) (w 0x1624127814904b6 0x213c11e85a30a06 0x2fc0dd87e70baa 0x11a4292830a817f)) (q (w 0x6fc28180cd048e 0x13c418480b68293 0x1d7c05587c2816f 0x834115c25d0377) (w 0x5b423442378a82 0x162428e83fb0616 0x23e40ca416d8a06 0x12fc11b83c1032b)))))) (q (q (q (q (q (w 0x33428687eb0fd2 0x8de12f88ad0fc6 0x97c11b83f90329 0x143406687e30b86) (w 0x5b43f584bf115a 0x146405b41958fd2 0x11f40ca84690616 0x140c0b687eb097e)) (q (w 0x80a05bc0f70fd2 0x1f8c0a18195888a 0x3242ac809d0e82 0x16242d1830b0a4a) (w 0x32607b87e9099a 0x6560a184cd0329 0xd3425688bd03d5 0x1f8c0ca88c704be))) (q (q (w 0x32423488ad019a 0x3dc28187e9016e 0x170a05bc5350722 0x54c03640c9837e) (w 0x84c02d853702a7 0x12f41b586c7046a 0x14dc10981528407 0x1634111805b07f2)) (q (w 0xaf421584068447 0x1ba442842378662 0x13b42c7816b0e0e 0x13c10182370446) (w 0x140c2c68997053a 0x27b2027c21701ee 0x11f40f9848f03ae 0x1c02780b683af)))) (q (q (q (w 0x13e05f85d90046 0x1c02785350f85 0x13e05f85d90046 0x340f38537051d) (w 0x96c0b28249019a 0x140c2c48373009e 0x8c00380b701ee 0x7aa027c0bf0bb2)) (q (w 0x231c0b6825f0326 0x3343f487c3042e 0x34064c50d0192 0x2dc027851d0616) (w 0x8c00380f70a06 0x42027c0bf0bb2 0x140c28e830b0192 0x8c29a8006816f))) (q (q (w 0x97c17d87c28193 0x2de05b82350b86 0x265c3fb82570871 0x143412e801107c2) (w 0x16242d180b70a1e 0x76421740b78a06 0x76c0ee860b02de 0x22c13185eb0c72)) (q (w 0x198c451832d11aa 0x1c1c37f86fd028e 0x85c2c78455043e 0x3dc05b414788fa) (w 0x2dc0a48282816f 0x8c003804f0192 0x1f6a027c0bf0bb2 0x151c0c440b78156))))) (q (q (q (q (w 0x13c2e9871b074e 0x13c400840c9817e 0xd9c18580108293 0x286413c416d8a3a) (w 0x9bc173814c8327 0x228c19683f10116 0x51c2c784550dfe 0x204c42f82cf01ce)) (q (w 0x1d540d0802f10ca 0x22e1f387db104a 0x5e418582850451 0x84c045851d07f6) (w 0x692045c3a70b12 0x5361908857032a 0x209404584d101c5 0xcc1ba408b8eaa))) (q (q (w 0x2ac0b584f10ee6 0x217c26387db1326 0x2445b814d007e 0x522019c00f074e) (w 0x51c42b80e3895e 0x22dc01788651026 0x34c00783a70012 0x38c2b3402f87f2)) (q (w 0x5b442f80e7005e 0x84c1fc80d30fb6 0x1d5404588b70066 0xf9c1d380c90342) (w 0x2fc027871b0ba6 0x3f2017c009001e 0x16ac15e80d7007a 0x115c1568547070a)))) (q (q (q (w 0x2ac2c4800f0ee6 0x1c6c3ed80b3000e 0xbc2e988350ba6 0x1dca017c0bf009e) (w 0x137c07640338632 0x9741c2856303e2 0x2ac3b984570066 0x217c263816b00c6)) (q (w 0x173c2c485190a3a 0x174c3ed8181074e 0xbc05f804f0e36 0x34c215839e807b) (w 0x1a04185894d0b06 0xe9c109851d07f6 0x148c1cf853e80c7 0x14240b388568117))) (q (q (w 0x11da064c82509fe 0x15041e287350682 0x12c04585830192 0x84c41282cf0856) (w 0xf9c031885f074e 0x9740c4404b8b1a 0x326109848d0117 0x16242d480b708ad)) (q (w 0x3242c140b7874e 0x84c06983a7016e 0x1543ed404b8096 0x215c41280e70b1e) (w 0x12c25e82db07f2 0x16341f3806310be 0x16244ea80328097 0x174c05980ab000e)))))))) (q (q (q (q (q (q (q (w 0x12c41a87db0e36 0x13c38d802f007a 0x78a017c0bf0ba6 0xe52019c3fb02ee) (w 0x5ac1c6403d87f2 0x1bf446a87070cc6 0x1f4448a84028097 0xfb4052801e809f)) (q (w 0xc2425282a90a92 0x13c10b8035081e 0x198c2ff88a311aa 0x163c38386ff0dfa) (w 0x1d44172800a803f 0xbc00f811110a2 0x2e3638023000e 0x2a002c0051059))) (q (q (w 0x3dc28c8997053a 0xd6c292809d0aae 0x168c4b58589049a 0x8c003802f1452) (w 0x235415782a88017 0x207440f858f0dfa 0x7e363835b0a32 0xd2c37f804b009d)) (q (w 0x1f4c1db8750809f 0x13c42c811110a2 0x7c00586c7005e 0x93404e8557000a) (w 0x14642928a2901ee 0x16241ad829d12d6 0x1c01789970b46 0x12ec36d400b8046)))) (q (q (q (w 0x158402f84970922 0x141c459892704aa 0x14fa00fc2db0aea 0xcd423d853b0c0e) (w 0x5dc2908033040a 0x4ac3f4404f87f6 0x2de09587e280c7 0x1fac2c780550f85)) (q (w 0x25ac07b86c70fc2 0x27403185350b46 0xd6c0f78a2901ee 0x2dc0118007132e) (w 0x58a005c02f0016 0x22b4035402d805a 0x12841ed87ff05ae 0x15620880c50b36))) (q (q (w 0xbc01180070016 0x1d5435187da8017 0x17fc30c873505e6 0xbc2c787070c2e) (w 0x1502031c5d50016 0x1ae16d850b041a 0x22e00585d50116 0xf342c180d50e69)) (q (w 0x22a04ec3a90786 0xbc23a80ff0d7e 0x1d5417987348117 0x204c01780450c32) (w 0x1c1c30b800b0baa 0x163c37f886d1146 0x22c42b85d10d7e 0x2094017847501fe))))) (q (q (q (q (w 0x272022c00b0baa 0x18c2c780450776 0x17540028825059e 0x160058589005e) (w 0x3fc35f806b0455 0xa22022c02f08ea 0x40c1dd846907c2 0x1c94026821d0176)) (q (w 0x1fa402283c3079a 0x1c1c37f8617039a 0x2c3f9802f0b1e 0x16d41f84063898a) (w 0x1ae451886d0d76 0x23e43f4858f0dfe 0x131400587f3008a 0x1bc12240458fc2))) (q (q (w 0x5741b48029039e 0x1a1a037c7e1009a 0x23e43f4834500d6 0x14b408481b300de) (w 0x13417b85250a62 0x1c941f0830b01de 0xeec1e183cd08d2 0x131403180450752)) (q (w 0x1f8c3f087f30fd6 0x2c2c4802f000a 0x9a002c02f1452 0x163400283a70baa) (w 0xba002c00b005e 0x1600280458aaa 0x175400587db06da 0xd0c09881c080c7)))) (q (q (q (w 0x23540b8868b052e 0xc3c37e87050d5a 0xcea035c47d098a 0x16002800700c6) (w 0x134c19f87450b05 0x12d40d7890480c7 0x14741fd804f00be 0x17e2d585610b0e)) (q (w 0x1d5405582ef0ee5 0x2c2ea8865076e 0x200c02f87db005e 0x18c42b896b0ba2) (w 0x209441a83a70a3a 0xbc2ea800505ea 0xc9c207405f8016 0x1c402f858300df))) (q (q (w 0x161c28e82f5074e 0x17e2ea800b000a 0xcbc1ce81e90431 0xfc0de82e100c6) (w 0x173c4b582f509a6 0x1bd4003403f8a3a 0x160c1e184710822 0x142ea805f05ea)) (q (w 0x9ca02fc00b005e 0x2541fd40638822 0x175401f805f059a 0x2c017858d000a) (w 0x7140f285c8807f 0x17e1e384d700fa 0x161c28e802f007e 0x3fc072403f800a)))))) (q (q (q (q (q (w 0xfc2ae87e108ea 0x11a401780050786 0x1f6002803f05ea 0xbc013807100de) (w 0x142c3858d0a3a 0x7140f24027807e 0x1a037c51d0d02 0xbc03e80630676)) (q (w 0x17c013803f000a 0xbc002851d0b0e 0x97c0ce82ca800b 0x11743ed8217032e) (w 0x1415a800b005e 0x171c2db8190804f 0x9c1568188807f 0x14109800b059e))) (q (q (w 0x4c0088390804f 0x734229400d801a 0x463e587d30fa2 0x1d243a881cd0e9d) (w 0x17e096854e8027 0x1bfc2ff88950026 0x21c008858f0e0e 0x16242e685a9001a)) (q (w 0xbc5178027000a 0x18e05981a68027 0x1174009807d800e 0x14dc08f4013805e) (w 0xbc00984c50226 0x1a43a34013800a 0x4ec12f8271039e 0x3422a81970a22)))) (q (q (q (w 0x173429b85a90226 0x410b80070b12 0x28bc00988170f92 0x9c0028213005e) (w 0x25dc12f82fe8003 0x126c37f82df0052 0xb6c0aa850b0b1e 0x193a008c7cb0022)) (q (w 0x5bc099830d0032 0x1dbc3b2876d007e 0x17fc45180350156 0x163c38386ff0cc6) (w 0x9c001801109da 0x44c0da82ad053a 0xbc0028001054e 0x440db87c88023))) (q (q (w 0x60028001055a 0x32008c58d0331 0x4e51785cd0b52 0x16240ff40198b12) (w 0x201ac29d004f 0x39c00240018022 0x9c1a540118002 0x17342d485fd0182)) (q (w 0x33a01fc589145e 0x16240af83e10752 0x14fc1d1808e80d3 0x1afa045c3bb0a46) (w 0x1a439f808f8202 0x266c028834b0182 0x83c04587c90fa6 0x144b3803f054e))))) (q (q (q (q (w 0x1a62c6802f0022 0x12c18485190795 0x163c352804b8476 0xfc034829d055a) (w 0xfe0088967000a 0x52c07f81011109 0x1cfc29b86bf041e 0x444b380010f92)) (q (w 0xbc002803f00be 0x4dc27b86be80d3 0x9c2d5881f075a 0x163c2c48a170b9a) (w 0x1d42013c967000a 0x12c3b6881f011e 0x163c013829d055a 0x259c01f805f00d2))) (q (q (w 0x14000802f0022 0x6017845d00fa 0x186c39f4011808a 0xfa41ae854b0502) (w 0x21c00685cf0a32 0x1f243e9806b0fa2 0x17fc51780030fb6 0x163c37e88d50e0e)) (q (w 0x2c0028001000e 0x1c0598011005e 0x2cc2c940018022 0x600880070002) (w 0x4400380b307c9 0x140738001000a 0xea409a839a8003 0x1f4c028830f0686)))) (q (q (q (w 0x163c382868b0f92 0x44b38007000a 0x1c0598011005e 0xeec00640018022) (w 0xf0c288853c8017 0x3416281a28023 0x2704153820f0022 0xbc00082f50a3a)) (q (w 0x189433e4001800a 0x46435854d07ae 0x27e4003845d00c5 0xbc3258001005e) (w 0xb1400c40078002 0x661fc853701da 0x1c093800106ba 0x1f4a003c02f000a))) (q (q (w 0x12a013c72301ba 0x1a94263834b006a 0x3fc0978027070e 0x420b818513f2) (w 0x1f40028007005e 0xba002c02f08ba 0x600080050942 0x972002c58905c5)) (q (w 0x32003c2db06d2 0x32013c0cb0a1a 0x16a4478402f80ea 0xfe1568004806b) (w 0x32022c50b08d5 0x168c28180cb01e6 0x228c13f404b8b12 0x18e246800c80bf))))))) (q (q (q (q (w 0x34c156825d070a 0x644fc40698b12 0x1ae2eb87ce8033 0x1bc1ee83c30019) (w 0x1d617a896b0ac2 0x140c066830b0019 0x5d403d815080fb 0x22e0fb85ac810f)) (q (w 0x91a047c25f044d 0x1f6459807d0a4a 0x4602880610021 0x3ea030c04d062d) (w 0x3c06b409d8186 0x3e061833101fa 0x20a03ac3fb00e9 0xbe08e8091005e))) (q (q (w 0x24401783bd0019 0x140c013887c805f 0x4ec16d82b0804f 0x25dc118885505be) (w 0x9a041c8c50efe 0x1b3c0eb4027856a 0x25dc32b86870dae 0x13c42e82e5045a)) (q (w 0xb94463825f052a 0x21543858823042e 0x140c02580cb0fb2 0x9c407858901ee) (w 0x110421d85af056a 0x61c290885c809f 0x143446384c1052a 0x32c42a870b1046)))) (q (q (q (w 0x162407b85030096 0x13e02782b5097a 0x13a048c1ed0019 0x744419404f804e) (w 0x9e013804f016f 0x9c3a98445016d 0x13e1b28027889e 0x9641d5830d0c55)) (q (w 0x77c31e86e50d26 0x204c42b85d108fa 0x2de10b882510ca 0x142c0aa813f0935) (w 0x130405b40bf841a 0xe6412f80bf10ae 0x89442f8119104a 0xa7a05bc1b5106a))) (q (q (w 0x2ec02480610be2 0x21c430a866d1042 0x194432c88c5014a 0x9740da80b70b8e) (w 0x85c05780ab0ee6 0x2194409811906fa 0x10ec412822510be 0xe6425988350882)) (w 0xc3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,67),(2,14497276094),(3,8449577167441669554216),(5,123709689569484),(6,14631420108),(7,4665494012964071927411402066878620),(8,255944746921214765678304919773894848500792100573847593),(9,16510451902),(10,139103590424628),(11,344406965286378836247131675784526109581325),(12,1013428127148810280),(13,16644751446),(14,106113677394007),(15,9335083949320987803688),(16,7896107239004271452201),(17,2072663),(19,626462644068862183402897842216),(20,116561655931021),(21,954875284611965077),(22,887303695665373225),(23,65892951143574597874622600),(24,8782909831001425921840417109196832),(25,1108012517094187048),(26,120410952949917),(27,127008962355252),(28,869283249305419806),(29,569512871704852527901645709457),(30,1062962225491607592),(31,118761685786783),(33,16711688264),(34,574473397053927716613052989572),(35,2213848002167801380869),(37,1139528916715176093),(39,614083243676008380653906599976),(41,53198639737299335484858408),(42,139103322169557),(43,79723788017704),(44,909375),(45,110510113595432),(46,110510650499112),(47,1032535089387201348057629630493),(48,41875732719590827021329165505236738088),(49,8560271148183186702509),(52,8560257634634988650655),(53,123153691451446),(54,8560081975006121230376),(55,138004280434896),(56,1949907),(57,7674633752569565028492),(58,127008694263848),(59,7600779221730224898182),(60,136904298913999),(61,103915459944500),(62,139103590604852),(63,1139531116745236680),(64,137455463686303),(65,8458391277340453386735906395168808),(66,7416370328337436999816),(67,8449410521610939695156),(68,304921748663476812814664170891522469191720),(69,74357940935341591244529716),(70,12885336105),(71,71333117390389973095686205),(72,73753035317191155002253518),(73,968361341596360756),(74,16644571177),(75,1130498624762978356),(76,122416283436329225825599492),(77,31133566426180850846867494),(78,8486403103246026801311),(79,136904768757973),(80,85771907293237),(81,218257487552516),(84,1008923972664475713),(90,1121520016568869021),(92,7637744768021773295756),(95,70126147101307335890804776),(98,139103322202328),(101,1139531116677955741),(102,16980222004),(104,137453383458975),(108,135254628827351),(115,12952436776),(120,118761685876937),(122,1139538262832316561),(123,2072805),(130,1116979577060073505),(136,1139537164662710374),(141,981897982155620454),(148,869299194304897169),(149,2072769),(156,8560320669634796781608),(158,89464532510094128935411720),(165,106115557072948),(167,74357424381469331744473255),(169,70124191570776442023223336),(170,125905692565544),(171,125905154768936),(172,138555176222816),(173,16712114228),(174,125905692565556),(176,137455665160351),(178,16980549684),(180,89464348038147043567673352),(184,8376892688969767052955846305038345),(185,16443416628),(186,16443547700),(189,116556286443604),(191,136904567349449),(193,31133566511758590756855849),(196,16912728188),(197,135252883529885),(199,11400650846885726822460),(201,12953559197),(204,16643432489),(205,106115489849489),(207,3800484193329771782180),(208,1135023664799686749),(209,15101190304),(210,1026874047126208553),(212,28320028682343657189770627135904773739536898375684),(216,8707709976289488240677),(217,12483674284),(221,12886196288),(223,139102650900669),(225,1044961022799355956),(227,16711688244),(228,110024793861848718532845612),(229,3800484189479467655209),(230,126035128844769811512238133),(232,16980304085),(233,108207678867607536974618697),(239,3726571094802541314053),(240,7241082702925541322193142831906845),(243,76473634987712128990503090),(249,13134568225872584286281),(252,783720903834050612),(253,123159664394295),(258,11879702568),(259,135255903707313),(260,797224555756265524),(261,16711852233),(262,11879686184),(264,139102583947318),(265,12953460776),(269,2150190453584401461496005454520324),(272,84633109371714948731314241),(274,2040039),(275,71333560125763489279221905),(279,1135012671898484789),(281,76473745600614878980382772),(284,125354929586231),(287,136904768757975),(288,16710533160),(289,16711688232),(293,3800421139085892550697),(297,1032518466029992391832404197429),(301,139102650622004),(302,14429814943),(304,169329153237045),(307,1139547610023682263),(310,7896071240446439505981),(314,1387177409069375541),(315,4612068861783472054280),(316,106115557081245),(317,68916151127278820704722974),(318,13208364209366677250121),(320,120410818732189),(323,1107989422853562420),(325,139104663568484),(326,136905574064329),(327,1139516270854783028),(328,16979845172),(329,8449626711987856973876),(332,1044961021390094500),(333,9150598476589773553692),(336,139104596902045),(337,12101532530700077023273),(338,9335174023512558469308),(341,14362591287),(345,454910296507981865),(347,125907840344228),(348,31133566412661804285370376),(349,9187455935386055524416),(351,1135044009858662472),(355,3800484182882397888553),(356,136902620020800),(360,136904298913952),(361,14362001472),(362,1121520008716419126),(363,1031444175731146949),(364,118207298977924),(365,15638241320),(373,3726656680789190901768),(374,1116958684795822145),(375,123708816744605),(376,257519336601526065335468851208),(377,15100780689),(378,1892571),(380,136905708314840),(382,135254427492499),(383,8707732500884695056524),(384,84936373348858888844812341),(385,186922815889437),(386,1026937276696404100),(387,7969961827025531486340),(392,7268431542940552585269),(393,262474421489152474352848510994),(394,15100797073),(397,1387144422915153961),(398,9076752953499510800414),(400,8322211925),(401,869298093988085920),(402,1139534415213011132),(404,1108003719927685255),(405,117660629598263),(406,1878051627853119541),(408,1035941177416278150),(409,139104932782281),(413,12885614656),(414,136903559659584),(415,127008962699471),(423,213859441238020),(424,15101264077),(425,1134992872098414645),(427,1013416031648350367),(429,16980492503),(430,1753246),(432,119688268305299409180672066),(434,1135043453593067585),(436,1044961020786090036),(439,31133566403654604560826376),(441,15436906723),(443,139104865665144),(445,16643981399),(446,1135023660840230966),(448,1121520016635379784),(449,16644751480),(450,16510574782),(452,6896781910058950643047596661841973),(455,136904298946775),(456,9798992004),(457,16980295766),(459,138003206561990),(460,16712015912),(461,1294423),(464,123153691631681),(466,123155906297911),(467,16913186940),(471,15033679968),(473,136905573966025),(476,9150454358652784410640),(479,4612077878327770497053),(484,136903559790678),(492,14362869824),(495,1121531562515243209),(497,1116978477548445729),(503,123698682232848),(505,136904567431381),(506,136903627808808),(509,15638257704),(510,153935990300689),(512,9298190405637694103591),(518,118761685852295),(526,1139547059529613432),(536,1121522216464916676),(538,135251608567967),(539,13208364209366676987945),(543,954875284611965063),(551,2072825),(552,119687567288493311217205314),(556,10920936402533539455012),(559,1139547607807819828),(560,16510361772),(562,13134545706772720951337),(577,123709488226505),(579,153938137784337),(581,3579051196404717658141),(582,1044947826982125741),(584,1139538264443338916),(589,1062977070777794724),(592,15101239497),(597,16711983320),(601,136904768676053),(604,136904567431383),(618,1121515610669908022),(621,136904567349461),(625,123709488275616),(631,14905446628855839596585),(632,14698602694),(634,136905573982409),(641,16980304079),(649,270245117116547080),(666,16980304065),(667,14429986988),(675,118210453299357),(682,15101255893),(728,1139534415213011092),(735,136904768684247),(739,169328817659957),(755,3481897),(757,1787965337157812228),(758,1099008066954502308),(763,229254349103172),(765,3514653),(767,3547445),(768,27917549576),(778,3514649),(780,153936527368209),(781,1387177408264028189),(788,16510730467),(792,136905574121688),(793,3837138962656105070600),(794,3547433),(797,262470492037476332793191841836),(798,218257487749124),(806,14942340130748496445506),(809,2531609),(817,3547447),(818,12101532540045925842961),(823,15435874391),(827,1135017063770292289),(834,14497275975),(836,3481929),(837,3514697),(840,3219821),(843,1433759),(847,16979255381),(849,1387144423049437213),(852,3514709),(855,3514711),(856,15436333158),(871,3481957),(886,3726571094802541387808),(889,267426484283635815526437519368),(890,16912449623),(893,13893116063),(897,1135023660840157249),(901,1117012568181407864),(924,11437445230550093045801),(929,137455665529022),(957,7221260807318735326679160785797124),(959,15385039467770274086965),(964,1117002668415320073),(1023,15101264079),(1032,23958126600),(1098,1387177408398270493),(1099,14497276117),(1101,137455463833759),(1105,3416405),(1106,24092344328),(1110,16980287693),(1113,16980418748),(1122,3416373),(1123,16980222140),(1130,3383655),(1143,12581147876616525348872),(1147,130857454403665),(1148,8412616123095850721344),(1149,105561505669174),(1152,154487558414404),(1156,135254360244371),(1167,120410617405597),(1171,16980590821),(1174,414377899525931016),(1175,105563586043937),(1185,16711868629),(1186,10920927395334150496294),(1188,135255031472341),(1191,10920940906132697063462),(1192,13208364209916567248966),(1194,1531292598487629853),(1195,15348159487672958091272),(1205,2048231),(1214,1134992872366907446),(1219,136350046027831),(1224,1139531116677685405),(1229,106115690315806),(1232,139102650900639),(1233,10331293683944152965152),(1236,136905573990601),(1237,972895731106570441),(1243,138549069316151),(1266,1531279404817883209),(1281,1098997070630109317),(1287,16711950537),(1300,15101255881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x97448f820d00c5 0xdf44d580ab0ee6 0xe642c285990aae 0x1841fa81a10836) (w 0x9e013804f0bae 0x13e2eb81d110d1 0x120426985070711 0x215414588c51146)) (q (w 0x208c4d182b30c22 0xad442e804b0232 0x1d4c2eb8869004e 0x1860278833088a) (w 0x3dc3ec81cb10a9 0x9c027883300c2 0x217a030c5d710d2 0x18411285d7089e))) (q (q (w 0x250c227883480c7 0x12440168496816f 0x182016c9270ac2 0xb205bc5d7016e) (w 0xb62b684dd0a0e 0x193431d84ef02d1 0xc6c2338343061a 0x23142f3868904c2)) (q (w 0x14405d86110c26 0x4642cc82bf0992 0x219442b856f09ba 0x10ec2c2844f1026) (w 0x72c3ed40c18882 0x18c05b80c1089e 0x9e01385d700c2 0x16c427180e90649)))) (q (q (q (w 0x18e088884680c3 0x1e41c783510019 0x250c41480b78832 0x2112061c0270183) (w 0x1862016c02d0566 0x97c39785c70ca6 0xc02064c8c701ea 0x1cbc42286190982)) (q (w 0x14fc29d83bd0a0e 0x2644064800d0a4e 0x8143e780ab0ed2 0xa840d5802d0732) (w 0x18c199881b0ada 0xcc41cb402d844a 0x3ac1c583050012 0x231c1e185bd08f2))) (q (q (w 0x1e4133800d0a1a 0xccc01684b90832 0x9c112856d07ce 0xad4046402d8186) (w 0x15c48482d880c7 0x206c01d808900da 0x15e11288470b0a 0x5f402b805d0109)) (q (w 0x89408e806500a6 0x14e3e7820d0732 0x206c20d848d01e1 0x1854029872f0c32) (w 0x8343e782750cb2 0xebc1cc825d0d2e 0x30c016815900c6 0x562016c0b7004e))))) (q (q (q (q (w 0x2dc3a6844d089e 0xb601680270182 0x48417781a30019 0x184409d825280a7) (w 0x14c08280bb0a26 0x249c283825f0b4a 0x14415988551166 0x176179873280af)) (q (w 0xd4029406d8c32 0x1e6013802d109a 0x1dc4042c0ab0fb1 0x1e601680790113) (w 0x184442a88c500bd 0x11344d182b310d2 0x104420b88331046 0x1d4c1f18027109a))) (q (q (w 0x3202fc02d00f2 0x3061a880c50ffe 0x21a422688971065 0x1d4c02f80c18182) (w 0xb4013884d00f2 0x1e4060875280bf 0x3060168027109a 0x1dc405187190bb5)) (q (w 0x2ec3998049062a 0x21a404186110c32 0x105c4198823089a 0x203c02f80c10822) (w 0x1e43a983e304d2 0x9e0168027109a 0x1f8c3f384430fe5 0x11940288810805b)))) (q (q (q (w 0x1e64a1802c80bf 0x20e2c280ab0639 0x151c0418443136d 0x1e44a181a106fa) (w 0x103a03cc027089e 0x5841568563013a 0x5fc05587690072 0x16143e781cb108a)) (q (w 0x1d341218225108e 0x5644a18829089a 0x9c03c87e7089e 0x9c29a87f08073) (w 0x151c04440798072 0x21a422387530107 0x9c3f8884d00f2 0x28418340398072))) (q (q (w 0x1e61ed8a0307ee 0x1ffc03c85511291 0x1d4c22688330822 0x1fc401c812b10d2) (w 0x7344ab4079804e 0x1e204ec2e50982 0x9c3f883370106 0x11e4226829a80f3)) (q (w 0x128420b83c71066 0x208a041c12b10d2 0x9c3f8808300f2 0x9e01c80b70072) (w 0xe61ea83d30625 0x1e2203cc9a1130d 0x3e42888123007a 0x9741c280bd0e16)))))) (q (q (q (q (q (w 0x2ec06f82ad0df6 0x162430a85fb0ee2 0x9c430d86590156 0x84c013807910d2) (w 0x1f6410b8753021e 0x54a01ec547109a 0xf44c3405b80b6 0x13c3f8403d8fb2)) (q (w 0x17ec00b80e0809f 0x21a400bc0ab0cb2 0x13c41985d70d46 0x1fc41348119004e) (w 0x213401e87d90ea6 0xc435589e4809f 0x20cc07b88c710aa 0x140c0e880cb0e16))) (q (q (w 0x203c01385d710d2 0x208c42687f10232 0x1a8a018c03d009e 0x1fc408c8269002e) (w 0x21a40e888330fb2 0x5e3f880270bae 0x1d4c2eb804b10d1 0x1fc44268031002e)) (q (w 0x3640064017807a 0x5e0cc80168063 0xc620b84830061 0x20cc4f281c9031d) (w 0x11842aa8691036a 0x1aa42f085890e2e 0x9c138861b0cb2 0x1fc4095886908ba)))) (q (q (q (w 0x261a01ec217002e 0xf43a9804b8a8e 0x643ec88230fe2 0x660cc80170fe2) (w 0xf600b8055003d 0x222027c555002d 0x8bc02780bf04ba 0x6415a82db007a)) (q (w 0x17fc35187d8807b 0x15641189e50d56 0x215402a804f1065 0x640138753007a) (w 0x7e030801e807b 0xcb402ac61100d9 0x21a4135804f1066 0x6400b8027003e))) (q (q (w 0x1b200fc03d1046 0x18441982e51202 0x1b600c8017004e 0x13c419877f00a9) (w 0x2154036886904d6 0x6400b803d003e 0xcb4308401f9046 0x155401ec8331346)) (q (w 0x9c3a983e304d2 0x15600f8019002e 0x5c03080571065 0x15400f88230032) (w 0xf408a805c80af 0x15c434826b009e 0x5c013801f00aa 0x5e00b8a290032))))) (q (q (q (q (w 0x662eb80f710d1 0xfaa00fc8ef07e1 0x183c45188d512a2 0x24b405d83390c22) (w 0xfac01c82a2807b 0x184430988a30d12 0xf400fc051003e 0xf64f288288073)) (q (w 0x9a4086832d0c01 0x14401c80ba809f 0x13fc04787408073 0x90c22787f280ab) (w 0x176055876480af 0x55412f83110935 0x1c92030c0bf0a16 0x22542e381f300aa))) (q (q (w 0x1a1c2ff86cf0cca 0x73435586a70276 0x23e426089e5033e 0x97410680610fd2) (w 0x1f8c3f080ab0ebe 0x15c12187eb0f86 0x1561cc84b3044a 0x15412182bb0b7d)) (q (w 0x5c01383ff0732 0x86c2f3894480ab 0x1bb417481b90c26 0x17c28986330176) (w 0x1f2a02bc0510286 0x192202fc7d10566 0x75410081410132 0x11640c686a9027a)))) (q (q (q (w 0x19640c78739090e 0x171c32f86110c5e 0x2bc2648003065a 0x20a2036c16b00a2) (w 0x8e203cc8450566 0x41c02b4083858e 0x20c3ea87d10eba 0x12f400182250d62)) (q (w 0x105425982f9007e 0x5c02180550b0a 0x20e0df82a4807f 0x15842d480910a81) (w 0x1bec0b0820f0a16 0x2262b784dd04ba 0x146400f820711ed 0x132402880390176))) (q (q (w 0x4ec2f38458803f 0x142c39c82ff0cc2 0x4a4191829d00ca 0x3fc08b871d042a) (w 0x2ac3b78737003e 0x174036825f04e2 0x22426e80430b0a 0x1d74083801e8073)) (q (w 0x62401c87d50f96 0x137404180890d62 0x7e0218585044a 0x158c2d4800f081d) (w 0x1bec0b082ad035a 0x1614112854704ba 0x3c13d805c801f 0x10c00f805f0156))))))) (q (q (q (q (q (q (w 0x5c02a8027007e 0x12e404483ae801f 0xb441628004803f 0x250c03c40058832) (w 0x10c007801f000a 0x1540468055002e 0x3e03587da800b 0xad4259808d0731)) (q (w 0xe62eb885e803f 0x26da01fc0610e05 0xfc12e80558bae 0x7c22e844f001e) (w 0x17fc0d4403f8732 0x77c35580a50cc6 0x175c42b886513ca 0x1c0c08c8217015e))) (q (q (w 0x19dc22e8003001e 0x89401f844f0072 0x5c0028063003e 0x9743b44039804e) (w 0x13743e780ab00c2 0xad404684b91052 0x9d43e7403f803e 0x206c01e86ab0bfe)) (q (w 0x113c0ac823f108a 0xf601f801f0732 0xf405b80791035 0x9c00f8039007e) (w 0x16a002c017000a 0x53c04682d9041a 0x974206808105fa 0xcdc0218585044a)))) (q (q (q (w 0x26a42ab855309ce 0x10c0dd401f8836 0x5c002801f066e 0x9c02a800e804f) (w 0x1400f833308ba 0x28a400f83af002e 0x1fc2002c017000a 0x141c1400f8256)) (q (w 0x7e1408052802f 0x126a013c3150ee1 0x554285817d087e 0x11201cc2db0272) (w 0x3c434403d8532 0xfe112866e801f 0x210a022c141008d 0x2cc1084047889e))) (q (q (w 0x1560238321106a 0x16e00b80050679 0x19643b386150441 0x16c05482750156) (w 0x1f3400b8005008e 0x16c0548381000a 0x16e0028017008e 0x18600b844f0fb5)) (q (w 0x16c19d8243002d 0x1e6059805a80db 0x20649385610921 0x1f3c2eb807900c1) (w 0x27a030c06d00f2 0x1e43e580170732 0xe84190406180c2 0x1f4203cc05b00da))))) (q (q (q (q (w 0x1a8405f81710982 0xc0c117804f0a96 0xad406d844d077e 0xc190869f07ce) (w 0x4ec01e404f866e 0x27428980090fa2 0x31c1d4804d00ee 0x14c0d184750e46)) (q (w 0x48419b83e7062a 0x10d4106804f0e7e 0xd74190826b0d2e 0x1f4c03c8399000a) (w 0x18411280b30b02 0xb5400b805b00da 0x2cc03c83210bae 0x16c0368061002e))) (q (q (w 0x43408a83ee8013 0x16c03c80b30012 0x11ca004c06100da 0x13e07f804d883e) (w 0x5a029c0430119 0x15201fc05b007e 0x11202ac6f5115a 0x11440c585eb06a6)) (q (w 0x1f42022c7d50006 0x1f54264800300ae 0x15e02d80090166 0x17fc34586af0021) (w 0x4626486df0dba 0x158423d81d30e85 0x3416b843080c3 0x114008806100ae)))) (q (q (q (w 0x132400180a70162 0x1542d783710faa 0x266c2c08385001a 0x2cc056875d0df6) (w 0x1400b805b0012 0xf1403982788023 0x1c8c39f819b00ce 0x11607f8117021e)) (q (w 0x4421284ab00bd 0x1bec1c2800d008a 0x1f0c3ae899b0b02 0x117401f80b3015a) (w 0x2402d8017000a 0x740264011866e 0x1584218401d8f9e 0xb7c4cd889b0026))) (q (q (w 0x17c12580ad06ba 0x1f0c2c0801d0f96 0x14008803f0166 0x16004805b002e) (w 0x12008c5d70de9 0x5c029800900c6 0x210a002c0010012 0xf0c00540098726)) (q (w 0x4e037896a8017 0x39a00bc0050115 0x14120401d800a 0x426d8868807f) (w 0x52022c00500fa 0x1141bb4015800a 0x11a029c00110d2 0x11602280530dea)))))) (q (q (q (q (q (w 0x116022844f00a5 0x743f840538bae 0xb5c2b0829280ab 0x34412e8385001a) (w 0x142c482ad0df6 0x1142eb87f1130e 0x15e00088410002 0x210402b85551099)) (q (w 0x43ec80b30002 0x15a02dc4db00af 0x14c41b405f8956 0x16c02b805f083e) (w 0x14c02d82d280a7 0x140e387e680a7 0x14e059805280b7 0x14c02283f300d5))) (q (q (w 0x71c3e1404580ae 0x1402b804500a6 0x70c2b48086808b 0x1f44204053800a) (w 0x20cc2eb832110d2 0x15e0028001008a 0x12c02fc0b31081 0x43ec80570fe2)) (q (w 0x974107806880af 0x17c26f80ab0ee2 0x43ec80190fe2 0x25541e7840880c3) (w 0x184442088a30b12 0x21a400e89a30166 0x1fc4030842b002a 0x15c3a9810f0032)))) (q (q (q (w 0x1f64022883308ba 0x142c11340158002 0x974104828702ba 0x11407b88348033) (w 0xc840bf8046803b 0x20200ec015003a 0x137441a80578466 0x2092030c005008a)) (q (w 0x129a031c00500fa 0x11ec2e48519114a 0x1dcc12e81c30ac2 0x217c20084c90156) (w 0xfc031805100fa 0x161426e82250232 0x140308321008e 0x18422f87f280c3))) (q (q (w 0x1f6a030c005038e 0x11400e806100ae 0x76002801509ba 0xcaa02bc5230b91) (w 0xcdc02185d702fe 0x5419b804311f6 0x140e34061803a 0x14120801480c7)) (q (w 0x1c9400c875e80cf 0x1408b8107125e 0xda416f892c8033 0x64055875f04ba) (w 0x14405987e50b0a 0xb243f1802d00ce 0x18c00e85af0bae 0x117400a84dd00c2))))) (q (q (q (q (w 0x18c47d8005008a 0x11a00ac015003a 0x441940198642 0xb6002807a803b) (w 0x56a023c0050295 0x140b24061800a 0x1a6002817280cf 0x572036c00502e9)) (q (w 0x14049406f800a 0x1de002825a80e7 0x69203cc005050d 0x14104407b800a) (w 0x20e002828e80fb 0x7e2043c0050521 0x143bd4089800a 0x23600281c28117))) (q (q (w 0xda201bc005006d 0x14119408f800a 0x24e00281568123 0x1a04cc0050199) (w 0x1404b4007800a 0x25e000884c800b 0x11419980910101 0x18a4046408189ba)) (q (w 0x7d44a7409184ba 0x1b7c0168635039e 0x11ec13b84a70e9a 0x23428c82df0052) (w 0x244037850b011e 0x14426483a504ba 0xfc0b584f51036 0x18c3f38081109e)))) (q (q (q (w 0x114414806d0b0a 0x2134112884709ba 0x540fd80150002 0x162415b80308053) (w 0xa640128038805b 0x1c34b820d007a 0xb6c049804504ba 0x128c000802d130e)) (q (w 0x1e04980290972 0x6cc28480170235 0xcfc2c580330bda 0x1b442e8481006e) (w 0x12e400380010126 0xa425c80950052 0x113c20e4007856a 0x209a00bc045074e))) (q (q (w 0x1a5c04440258166 0xc601f805e805b 0x137c02f84230c61 0xac029403380da) (w 0x114177802d011e 0x23c16f82768057 0xac21a874b006f 0xaac02288270d2e)) (q (w 0x137440c858100a2 0xc4019805f0166 0xa40038001002e 0x5e0008054800f) (w 0x83c0238357130d 0x12e400087f10a6e 0xb4a014c0070052 0x1e01480070166)))))))) (q (q (q (q (q (q (w 0xac21a80370e7d 0x1f0c028835d0d2e 0x12ac03183df09aa 0x12e400c803f0b02) (w 0x1f3c00087d909ba 0x5402280070f96 0x560ac8868800f 0xa63f180631065)) (q (w 0xe42015c3c91081 0x1ea002c0050652 0x442a4031800e 0x7f434282b88067) (w 0xb4402881250e56 0x20cc0bd88170832 0x20cc22682ea806f 0x2c23840398ea6))) (q (q (w 0x1bca01ec41f00fe 0x1c01940458b6a 0x3404181e68067 0x162403385030132) (w 0x128c1b982b5008f 0x1dc003884110d2 0x14e000884110d2 0x14a023c077008d)) (q (w 0x14e00088690046 0x28a404b40558bae 0x17e000884100aa 0x210402a8555012d) (w 0x404240678002 0x15c038800480db 0xbbc016800d0a46 0x1b43b88073006a)))) (q (q (q (w 0x210402a80970b12 0xd3c31140058002 0xe40f080490116 0xb94002875307c6) (w 0x208c2608067003a 0x443087d900be 0xcc029847d0006 0x14000837a800b)) (q (w 0x25c1ad8364800b 0x1442e80750a3a 0x417680011082 0xbd40058012805b) (w 0x2174016884d07f6 0x5c01f80050002 0x2e0188005807e 0x5e3ec80138166))) (q (q (w 0x2132016c0010416 0x1a4000802d0766 0x14011807a805b 0x1f40174023800e) (w 0x8c33b402f823a 0x4411881b0592 0xc6250802d805a 0xb42aa80b31031)) (q (w 0x1c0a016c0310f92 0x108c414801d089e 0x18402189a90fc6 0x76016801d102e) (w 0x14003801100f5 0xeba016c3af0023 0x7ea011c02d0046 0x443e7884d1286))))) (q (q (q (q (w 0x460008023010e 0x2c00b80630675 0x16c426400b8002 0x2e00880010016) (w 0x1f2a008c3ff00f5 0x2e00588290026 0x10dc009c0590581 0x18b42f388d50ce2)) (q (w 0x49439681fd129e 0x2d4026826d01fe 0x13040b580ab0ece 0x1f3401588390012) (w 0x142aa82b51082 0xff40024009800e 0x19cc009827c802f 0x5c307861511aa))) (q (q (w 0x25f4092872303fa 0x1f4c1ae801f009a 0x1f64112803d009e 0x155400480b30fa2) (w 0x1c00283370002 0x9401b805c8013 0x24000882b0f96 0x14005801d066e)) (q (w 0x18c1c14009800e 0x155416980010676 0x4c00080288027 0x25a004c0090016) (w 0x2e002800700f6 0x12009c3e70011 0x1ec40d4017812a 0xdba00ec007000a)))) (q (q (q (w 0x3402085110362 0x1f403280b9005e 0xec2788005023a 0x97403c811d00fa) (w 0x18bc1b085f6801b 0x1cbc0fe894f0c7a 0x1d340a2830d001a 0x9dc1b7809b074a)) (q (w 0x5417284cf02d6 0x211442488470f9e 0x1634112807b00a2 0x13d400e80030b0a) (w 0x1400483ff00c2 0x8941b98047000e 0x1f9a001c007002e 0x1400380030022))) (q (q (w 0x7ea001c017016e 0x5c00180190bae 0xc00c806b0012 0xf62006c009002e) (w 0x82006c00d0006 0xc0308839051a 0x24002800d002e 0x560598011800e)) (q (w 0x360068a0f002d 0x1e00380150fa1 0xc3c17280510089 0x5c00180190306) (w 0x44003847d0986 0x343e48009000a 0x89400a87d3002a 0x1e15a8003802e)))))) (q (q (q (w 0x44208a290015 0x2cc00183370086 0x460318002801b 0x64c1d883b90735) (w 0xf443a9844305e2 0x133c028848b0642 0x208c426800b05ca 0xc000800d0066)) (q (w 0xc03180050012 0xc000804a8013 0x40401387328007 0xc3a980390216) (w 0x208c0288009001e 0x4c019800d0002 0x6a001c007000a 0xe00880030166))) (w 0x4400180010fb1 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h11 h12 h28 h44 h58 h59 h64 h81 h91 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4085,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1206 u56 56),(R u11 Z2188 11),Z3341⟩,⟨Z403,Z1536,(R u121 Z2516 121),Z3641⟩,⟨(R u12 Z778 12),Z1760,Z2770,Z3861⟩,⟨Z990,(R u37 Z1913 37),(R u127 (R u121 Z3026 121) 127),Z3995⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4109,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1256,Z2263,Z3475⟩,⟨(R Z506 u76 76),Z1558,Z2593,Z3707⟩,⟨Z807,Z1797,(R u120 Z2839 120),Z3901⟩,⟨(R u21 Z1049 21),(R u101 Z1996 101),(R u57 Z3124 57),Z4025⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R u92 Z1435 92),Z2340,Z3545⟩,⟨(R Z644 u5 5),(R Z1627 u28 28),Z2650,Z3757⟩,⟨Z897,(R Z1842 u44 44),(R (R u120 Z2911 120) u128 128),Z3946⟩,⟨(R u21 Z1083 21),(R u120 Z2049 120),(R (R Z3207 u110 110) u128 128),Z4048⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4156,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1501,Z2439,Z3577⟩,⟨(R Z697 u10 10),Z1723,(R u120 Z2686 120),Z3810⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3967⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u64 (R (R Z3289 u56 56) u63 63) 64),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1218 120),(R (R Z2219 u75 75) u111 111),Z3399⟩,⟨(R u11 (R u1 Z420 1) 11),Z1540,Z2560,Z3656⟩,⟨Z787,Z1765,(R u120 Z2791 120),Z3866⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),(R u127 (R u121 Z3037 121) 127),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1288,(R Z2273 u76 76),Z3500⟩,⟨(R u12 (R u11 Z517 11) 12),Z1587,Z2617,Z3713⟩,⟨Z817,Z1809,(R u127 Z2849 127),Z3906⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u127 (R u121 Z3143 121) 127),Z4032⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4135,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2346,Z3550⟩,⟨Z651,(R u92 Z1649 92),Z2657,Z3774⟩,⟨Z903,Z1855,(R u57 Z2926 57),Z3950⟩,⟨(R u85 Z1108 85),Z2055,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z4053 u91 91)⟩⟩,⟨⟨⟨Z293,Z4165,Z293,Z293⟩,Z1512,(R u64 Z2451 64),Z3610⟩,⟨Z709,Z1728,(R u120 Z2691 120),Z3817⟩,⟨Z943,(R u101 Z1895 101),(R u121 Z2943 121),Z3972⟩,⟨(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3319,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1224 120),Z2250,Z3433⟩,⟨(R u65 Z450 65),Z1544,(R Z2567 u58 58),Z3663⟩,⟨Z792,Z1774,(R u120 Z2795 120),Z3879⟩,⟨Z1016,(R u37 Z1960 37),(R u92 Z3088 92),Z4017⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4119,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2284 37),Z3510⟩,⟨(R u12 (R u11 Z521 11) 12),(R u127 Z1599 127),Z2630,Z3742⟩,⟨(R Z824 u76 76),Z1814,(R u120 Z2891 120),Z3911⟩,⟨(R u85 Z1066 85),Z2029,(R u64 Z3160 64),Z4037⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4141,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1475 85),Z2383,Z3563⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),Z2667,Z3782⟩,⟨Z920,Z1869,(R u121 Z2930 121),Z3954⟩,⟨Z1129,(R u57 Z2067 57),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z4057 u91 91)⟩⟩,⟨⟨Z333,Z1519,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3617⟩,⟨(R u11 Z737 11),Z1734,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨Z957,Z1905,(R u121 Z2975 121),Z3978⟩,⟨(R u85 Z1171 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3325,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1242 57),Z2255,Z3445⟩,⟨Z502,Z1549,Z2589,Z3670⟩,⟨(R u12 Z796 12),Z1787,Z2806,Z3889⟩,⟨Z1038,(R u37 Z1972 37),(R Z3099 u128 128),Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u11 Z1358 11),(R (R Z2325 u110 110) u111 111),Z3521⟩,⟨(R u12 (R u11 Z570 11) 12),(R u64 Z1615 64),Z2644,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,(R (R u120 Z2906 120) u128 128),Z3941⟩,⟨(R u21 Z1078 21),(R u120 Z2043 120),Z3178,Z4041⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,(R u85 Z1490 85),(R Z2406 u63 63),Z3569⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),Z3787⟩,⟨Z925,(R u37 Z1875 37),(R u121 Z2935 121),Z3963⟩,⟨(R u21 Z1140 21),(R u57 Z2083 57),(R u64 Z3283 64),(R Z4062 u91 91)⟩⟩,⟨⟨Z365,Z1529,(R (R Z2487 u110 110) u128 128),Z3632⟩,⟨(R (R Z773 u75 75) u111 111),Z1753,(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨Z972,(R u37 Z1909 37),(R u121 Z2979 121),(R Z3985 u91 91)⟩,⟨Z1190,Z2167,Z3335,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1214,(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨Z404,Z1537,(R Z2537 u81 81),Z3651⟩,⟨(R u12 Z782 12),Z1761,(R Z2776 u56 56),Z3862⟩,⟨Z992,(R u101 Z1932 101),(R u121 Z3027 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),Z2266,Z3488⟩,⟨(R u12 (R u11 Z513 11) 12),(R Z1577 u63 63),Z2594,Z3708⟩,⟨Z811,Z1799,(R u127 (R u120 Z2840 120) 127),(R Z3902 u91 91)⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127),Z4026⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4131,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u92 Z1438 92),Z2341,Z3546⟩,⟨Z645,(R u92 Z1633 92),Z2651,Z3759⟩,⟨Z898,(R Z1843 u44 44),(R u57 Z2923 57),Z3947⟩,⟨(R u85 Z1104 85),(R u120 Z2051 120),(R (R Z3208 u110 110) u128 128),(R Z4050 u91 91)⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,Z1506,(R u64 Z2443 64),Z3579⟩,⟨Z700,Z1724,Z2687,Z3811⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R u121 Z2940 121),Z3969⟩,⟨Z1154,(R u121 Z2106 121),(R u64 (R Z3290 u56 56) 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,(R Z2220 u75 75),Z3422⟩,⟨(R u11 (R u1 Z421 1) 11),Z1541,(R Z2562 u58 58),Z3658⟩,⟨(R u12 Z788 12),Z1770,(R u120 Z2792 120),Z3868⟩,⟨(R Z1013 u28 28),(R Z1957 u110 110),(R u121 Z3039 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2275 u76 76),Z3505⟩,⟨(R u12 (R u11 Z518 11) 12),(R u127 Z1588 127),(R Z2618 u59 59),Z3715⟩,⟨Z818,Z1810,(R u127 Z2850 127),Z3907⟩,⟨(R u85 Z1060 85),Z2016,(R u127 (R u121 Z3144 121) 127),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4136,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2347,Z3551⟩,⟨Z654,(R Z1656 u128 128),Z2661,Z3775⟩,⟨Z904,Z1865,(R u57 Z2927 57),Z3951⟩,⟨(R u85 Z1109 85),(R u120 Z2056 120),(R (R u127 Z3259 127) u128 128),(R Z4054 u91 91)⟩⟩,⟨⟨(R Z298 u69 69),Z1513,(R u64 Z2455 64),Z3613⟩,⟨Z711,Z1729,(R u120 Z2692 120),Z3818⟩,⟨Z945,(R u101 Z1896 101),(R u121 Z2945 121),Z3973⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3321,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1226 120),Z2251,Z3436⟩,⟨(R Z455 u75 75),Z1545,Z2573,Z3665⟩,⟨Z793,Z1775,Z2797,Z3881⟩,⟨(R u92 Z1020 92),(R u37 Z1961 37),(R u92 Z3093 92),(R Z4018 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1325 92),(R u37 Z2287 37),Z3512⟩,⟨(R u12 (R u11 Z522 11) 12),(R Z1600 u91 91),Z2639,Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1815,(R u120 Z2895 120),Z3915⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2034 u56 56),(R u64 Z3162 64),Z4038⟩⟩,⟨⟨⟨Z173,Z4143,Z173,Z173⟩,(R u85 Z1481 85),Z2386,Z3564⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120),Z3783⟩,⟨Z921,Z1870,(R u121 Z2931 121),Z3958⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),(R u64 Z3276 64),(R Z4058 u91 91)⟩⟩,⟨⟨Z334,Z1524,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3618⟩,⟨Z752,Z1735,(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨Z960,(R u37 Z1906 37),(R u121 Z2976 121),Z3979⟩,⟨Z1180,(R Z2164 u110 110),Z3327,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4105,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),Z2257,Z3454⟩,⟨Z503,Z1552,Z2590,Z3689⟩,⟨Z801,Z1788,(R (R Z2830 u56 56) u63 63),Z3896⟩,⟨(R u21 Z1045 21),(R u37 Z1973 37),Z3105,Z4022⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1363 u28 28) u59 59),Z2330,Z3524⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1620,Z2645,Z3753⟩,⟨Z883,Z1822,(R (R u120 Z2907 120) u128 128),Z3943⟩,⟨(R u21 Z1079 21),(R u120 Z2045 120),(R Z3183 u58 58),Z4042⟩⟩,⟨⟨⟨Z183,Z4149,Z183,Z183⟩,(R u85 Z1493 85),(R Z2408 u63 63),Z3570⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2683,Z3789⟩,⟨Z926,(R u37 Z1878 37),(R u121 Z2936 121),Z3964⟩,⟨(R u21 Z1141 21),(R u121 Z2093 121),(R u64 (R (R Z3285 u56 56) u63 63) 64),(R Z4063 u91 91)⟩⟩,⟨⟨Z376,Z1530,Z2488,Z3633⟩,⟨(R (R Z775 u75 75) u111 111),Z1755,(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1910 37),(R u121 Z2980 121),Z3987⟩,⟨Z1193,(R Z2168 u110 110),Z3337,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4087,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u120 Z1215 120),(R Z2217 u111 111),Z3373⟩,⟨Z405,Z1538,Z2541,Z3652⟩,⟨(R u12 Z783 12),Z1762,(R Z2777 u56 56),Z3863⟩,⟨Z995,(R u101 Z1934 101),(R u121 Z3028 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R Z2271 u76 76),Z3495⟩,⟨(R u12 (R u11 Z515 11) 12),Z1582,(R Z2615 u59 59),Z3710⟩,⟨Z812,Z1800,(R u127 (R u120 Z2841 120) 127),Z3903⟩,⟨(R u21 Z1052 21),(R u101 Z2000 101),(R u121 Z3137 121),Z4027⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4133,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2342,Z3547⟩,⟨Z647,(R u92 Z1638 92),Z2655,Z3762⟩,⟨Z899,(R Z1844 u44 44),(R u57 Z2924 57),Z3948⟩,⟨(R u85 Z1106 85),(R u120 Z2053 120),(R Z3209 u110 110),(R Z4051 u91 91)⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,Z1507,(R u64 Z2445 64),Z3601⟩,⟨Z703,Z1726,Z2689,Z3813⟩,⟨(R Z932 u81 81),(R u101 Z1891 101),(R u121 Z2941 121),Z3970⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),Z3317,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1221 120),(R (R Z2221 u75 75) u111 111),Z3427⟩,⟨(R u65 Z437 65),Z1542,(R Z2563 u58 58),Z3660⟩,⟨(R u12 Z789 12),Z1771,(R u120 Z2793 120),Z3875⟩,⟨(R Z1014 u28 28),Z1958,Z3052,Z4011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2276,Z3508⟩,⟨(R u12 (R u11 Z519 11) 12),(R u127 Z1589 127),(R Z2619 u59 59),Z3716⟩,⟨Z819,Z1811,(R u120 Z2888 120),Z3908⟩,⟨(R u85 Z1062 85),Z2022,(R u121 Z3150 121),Z4035⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4138,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1452 21),Z2348,Z3559⟩,⟨Z656,Z1659,Z2662,Z3776⟩,⟨Z906,Z1867,(R u57 Z2928 57),Z3952⟩,⟨(R u85 Z1111 85),(R u120 Z2057 120),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z4055 u91 91)⟩⟩,⟨⟨Z331,Z1516,(R Z2457 u44 44),Z3615⟩,⟨(R Z723 u110 110),Z1731,Z2697,Z3820⟩,⟨Z946,(R u101 Z1898 101),(R u121 Z2973 121),Z3974⟩,⟨(R u85 Z1169 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4100,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u120 Z1228 120),Z2252,Z3437⟩,⟨Z491,Z1546,Z2586,Z3666⟩,⟨(R u12 Z794 12),Z1782,Z2798,Z3887⟩,⟨(R u92 Z1026 92),(R u37 Z1969 37),(R u92 Z3094 92),Z4019⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4122,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u92 Z1326 92),(R u101 Z2320 101),Z3515⟩,⟨(R u11 Z531 11),Z1606,Z2641,Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u120 Z2897 120),Z3916⟩,⟨Z1076,(R Z2035 u56 56),(R u64 Z3172 64),Z4039⟩⟩,⟨⟨⟨Z174,Z4145,Z174,Z174⟩,(R u85 Z1482 85),Z2387,Z3566⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1678 1) 37),(R u120 Z2678 120),Z3784⟩,⟨Z922,(R u37 Z1873 37),(R u121 Z2932 121),Z3959⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),(R u64 Z3277 64),(R Z4059 u91 91)⟩⟩,⟨⟨Z335,Z1525,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3619⟩,⟨Z753,Z1750,(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z962,(R u37 Z1907 37),(R u121 Z2977 121),Z3981⟩,⟨Z1182,(R Z2165 u110 110),Z3328,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4106,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1248 57),Z2260,Z3456⟩,⟨Z504,Z1553,Z2591,Z3690⟩,⟨Z805,Z1791,(R u127 (R u120 Z2837 120) 127),Z3897⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u57 Z3111 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1431 92),Z2335,Z3539⟩,⟨Z618,(R u64 Z1622 64),Z2647,Z3754⟩,⟨Z894,(R Z1839 u44 44),(R (R u120 Z2909 120) u128 128),Z3944⟩,⟨(R u21 Z1080 21),(R u120 Z2047 120),(R (R Z3205 u110 110) u128 128),Z4043⟩⟩,⟨⟨⟨Z186,Z4151,Z186,Z186⟩,Z1496,Z2435,Z3572⟩,⟨(R Z692 u10 10),(R u101 (R u65 Z1704 65) 101),(R u120 Z2684 120),Z3791⟩,⟨Z927,(R u37 Z1879 37),(R u121 Z2937 121),(R Z3965 u91 91)⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4065⟩⟩,⟨⟨Z400,Z1532,(R u57 Z2490 57),Z3635⟩,⟨(R (R Z776 u75 75) u111 111),Z1757,(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1911 37),(R u121 Z2981 121),Z3990⟩,⟨Z1199,(R Z2169 u110 110),Z3338,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1217 120),(R (R Z2218 u75 75) u111 111),Z3375⟩,⟨(R u11 (R u1 Z417 1) 11),Z1539,Z2551,Z3653⟩,⟨(R u12 Z784 12),Z1763,(R u120 Z2790 120),Z3864⟩,⟨Z1001,(R u101 Z1937 101),(R u127 (R u121 Z3036 121) 127),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1282 u81 81) u91 91),(R Z2272 u76 76),Z3498⟩,⟨(R u12 (R u11 Z516 11) 12),(R u127 Z1583 127),(R Z2616 u59 59),Z3712⟩,⟨Z813,Z1808,(R u120 Z2842 120),Z3904⟩,⟨(R u21 Z1057 21),(R Z2009 u111 111),(R u121 Z3138 121),Z4031⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4134,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2345,Z3548⟩,⟨Z648,(R u92 Z1644 92),Z2656,Z3763⟩,⟨Z901,Z1845,(R u57 Z2925 57),Z3949⟩,⟨(R u85 Z1107 85),(R u120 Z2054 120),(R (R Z3210 u110 110) u128 128),(R Z4052 u91 91)⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,Z1511,(R u64 Z2449 64),Z3604⟩,⟨Z705,Z1727,(R u120 Z2690 120),Z3816⟩,⟨Z936,(R u101 Z1892 101),(R u121 Z2942 121),Z3971⟩,⟨(R u85 Z1157 85),Z2117,Z3318,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1223 120),(R (R Z2222 u75 75) u111 111),Z3432⟩,⟨(R u65 Z449 65),Z1543,(R Z2565 u58 58),Z3661⟩,⟨(R u12 Z790 12),Z1773,(R u120 Z2794 120),Z3876⟩,⟨(R Z1015 u28 28),(R u37 Z1959 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4013⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2278 37),Z3509⟩,⟨(R u12 (R u11 Z520 11) 12),(R u127 Z1595 127),(R Z2620 u59 59),Z3722⟩,⟨Z823,Z1813,(R u120 Z2889 120),Z3909⟩,⟨(R u85 Z1064 85),Z2024,Z3158,Z4036⟩⟩,⟨⟨⟨Z160,Z4139,Z160,Z160⟩,(R u21 Z1458 21),Z2353,Z3560⟩,⟨Z660,(R u37 (R u1 Z1666 1) 37),Z2663,Z3780⟩,⟨Z908,Z1868,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩,⟨Z1128,Z2064,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z4056 u91 91)⟩⟩,⟨⟨Z332,Z1517,Z2479,Z3616⟩,⟨(R u11 Z736 11),Z1732,(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),(R u121 Z2974 121),Z3975⟩,⟨(R u85 Z1170 85),(R (R Z2142 u10 10) u58 58),Z3323,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4103,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1239 57),Z2254,Z3439⟩,⟨Z495,Z1547,Z2588,Z3668⟩,⟨(R u12 Z795 12),Z1785,Z2804,Z3888⟩,⟨(R u92 Z1030 92),(R u37 Z1970 37),(R u92 Z3098 92),Z4020⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4124,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1339,(R u101 Z2322 101),Z3517⟩,⟨(R u11 Z538 11),Z1609,Z2642,Z3750⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,(R u120 Z2901 120),Z3940⟩,⟨(R u21 Z1077 21),Z2042,(R u64 Z3174 64),Z4040⟩⟩,⟨⟨⟨Z179,Z4146,Z179,Z179⟩,(R u85 Z1487 85),Z2391,Z3568⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3786⟩,⟨Z924,(R u37 Z1874 37),(R u121 Z2933 121),Z3961⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R u64 Z3280 64),(R Z4060 u91 91)⟩⟩,⟨⟨(R Z349 u69 69),Z1527,(R (R Z2486 u111 111) u128 128),Z3620⟩,⟨(R (R Z772 u75 75) u111 111),Z1752,(R u101 (R u85 Z2736 85) 101),Z3840⟩,⟨Z969,(R u37 Z1908 37),(R u121 Z2978 121),Z3983⟩,⟨Z1187,(R Z2166 u110 110),Z3331,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1254 57),Z2261,Z3458⟩,⟨Z505,Z1554,Z2592,Z3694⟩,⟨Z806,Z1796,(R u120 Z2838 120),Z3900⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),(R u57 Z3112 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1433 92),Z2336,Z3543⟩,⟨Z621,(R u64 Z1626 64),Z2649,Z3756⟩,⟨Z896,(R Z1840 u44 44),(R (R u120 Z2910 120) u128 128),(R Z3945 u91 91)⟩,⟨(R u21 Z1082 21),Z2048,(R Z3206 u128 128),Z4047⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4152,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1500,(R u64 Z2438 64),Z3574⟩,⟨(R Z694 u10 10),Z1712,(R u120 Z2685 120),Z3792⟩,⟨Z928,(R u37 Z1882 37),(R u121 Z2938 121),Z3966⟩,⟨(R u21 Z1143 21),(R u121 Z2100 121),(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4066⟩⟩,⟨⟨Z402,Z1533,Z2511,Z3639⟩,⟨Z777,Z1758,Z2753,Z3859⟩,⟨Z989,(R u37 Z1912 37),(R u121 Z2982 121),Z3993⟩,⟨(R Z1205 u56 56),Z2170,Z3339,Z4084⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

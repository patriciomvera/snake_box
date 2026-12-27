import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2676430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (lf 319523) (lf 1026932878448541828) (lf 13429788191944845393964)) (node (node (lf 756683911430455428) (lf 11274616867) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104984289417) (lf 14027448519) (lf 16846119099)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 11879702673) (lf 136903762026649) (lf 3490077)) (node (lf 1261025489527685128) (lf 33539064504349) (lf 1053968771944571074) (lf 3211601))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 5436399685) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 14027448465) (lf 1007679)) (node (node (lf 117108525670533) (lf 125358687682646) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 51133398294557) (lf 3375401)) (node (lf 102815008792731) (lf 4362592303) (lf 1892455) (lf 3277149))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 1925325) (lf 1007667)) (node (node (lf 936828446616682632) (lf 126455917625396) (lf 936828446616682632) (lf 936828446616682632)) (lf 11611185293) (lf 186923151433748) (lf 3260675)) (node (node (lf 47832447000599) (lf 16644923512) (lf 47832447000599) (lf 47832447000599)) (lf 12148162708) (lf 16980353229) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 860289795624386718) (lf 66527500755045) (lf 3506535))) (node (node (node (lf 1677795335) (lf 138548935098396) (lf 1677795335) (lf 1677795335)) (lf 1035923583082487942) (lf 14832771277) (lf 16712130743)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 11745419407) (lf 122610110882003) (lf 3391763)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 14966972575) (lf 3506497)) (node (lf 855771350710796430) (lf 1614019) (lf 16712016101) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 6912925767) (lf 16980484301)) (node (node (lf 42333143965709) (lf 1597475) (lf 42333143965709) (lf 42333143965709)) (lf 1044928033423917192) (lf 14966972615) (lf 8389615677)) (node (node (lf 99516071190675) (lf 1925315) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 6376104027) (lf 3522847)) (node (lf 972861642219094152) (lf 68723839311925) (lf 13134568226422340206660) (lf 3424597))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 1477237857751449668) (lf 16040730801)) (node (node (lf 113811198713999) (lf 126455112319016) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 14027432081) (lf 8255168575)) (node (node (lf 7822122132367603810436) (lf 136353804124246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 68725718556701) (lf 3162411)) (node (lf 120407194820755) (lf 4228309023) (lf 13208364209916567371846) (lf 3162467))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 1794243) (lf 2023651)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 990910679573217476) (lf 3416479)) (node (lf 47830836371463) (lf 1499191) (lf 139103053652125) (lf 3359031)) (node (lf 990878240020267148) (lf 4362477601) (lf 66527500754985) (lf 3244397))) (node (node (node (lf 1677795333) (lf 100066161770526) (lf 1677795333) (lf 1677795333)) (lf 22542605918217) (lf 13758931085) (lf 2039929)) (node (node (lf 29139004465171) (lf 125357211287616) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 3277077)) (node (lf 100615985488007) (lf 4228358203) (lf 14967054545) (lf 3342663)) (node (lf 18144022470681) (lf 1613893) (lf 1117020816129425576) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 56630687883271) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 14966972559) (lf 139105067180253)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 11879653521) (lf 14967087323) (lf 3227941)) (node (lf 1269787) (lf 68723570810909) (lf 130307766132933) (lf 3359063))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (lf 1026919682631049348) (lf 1477237857751433224) (lf 15638077617)) (node (node (lf 927828394321764486) (lf 138549740404776) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094009381) (lf 14295916691) (lf 1024065)) (node (node (lf 17044108140563) (lf 15772450916) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 16980353243) (lf 3326251)) (node (lf 981886983818403986) (lf 106115691405471) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 5436448837) (lf 2056403)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 990910679573102740) (lf 3547567)) (node (lf 87421443301523) (lf 1396149973036711958) (lf 52232909938719) (lf 3522871)) (node (lf 120956816359564) (lf 1581246) (lf 7047258153) (lf 3244399))) (node (node (node (lf 2751602697) (lf 116558836432926) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331929608) (lf 1695823) (lf 16712122584)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622097) (lf 14564384981) (lf 3408153)) (node (lf 6715326495144419672198) (lf 94905178124558541550665754) (lf 14899970264) (lf 3490121)) (node (lf 35736342749209) (lf 5704818693) (lf 1007723) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 126453501706256) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 127008023044231) (lf 13503516619794991923246)) (node (node (lf 17043571204103) (lf 98967321215016) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380318609442) (lf 5436465169) (lf 139105000063196)) (node (node (lf 99516071190661) (lf 14227955796) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 16846119067) (lf 3227943)) (node (lf 10404369013426501156891) (lf 4362592315) (lf 1062977070778040484) (lf 3490135))) (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 30239321546759) (lf 12175328519692063703106) (lf 130857723101360)) (node (node (lf 82209907356971112272592904) (lf 13087703092) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7315234829) (lf 1744981) (lf 3187075)) (node (node (lf 30238650343447) (lf 15772467302) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 139103053766813) (lf 3277107)) (node (lf 51129237069845) (lf 105015911309471) (lf 9076843046387410583718) (lf 3539301))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 127005338427527) (lf 7315628109) (lf 1728691)) (node (node (lf 12013723795) (lf 12214689846) (lf 12013723795) (lf 12013723795)) (lf 7449468943) (lf 188022797295638) (lf 3178765)) (node (lf 100615985504407) (lf 135802505322647) (lf 14967070935) (lf 3277117)) (node (lf 86441664369572614550765582) (lf 1597507) (lf 128108608659625) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 10604077086) (lf 92919001325703) (lf 92919001325703)) (lf 128104447402149) (lf 6375989319) (lf 1007707)) (node (node (lf 46732801155093) (lf 14362001475) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 14564384921) (lf 3244315)) (node (lf 18143619751945) (lf 16845856923) (lf 1859683) (lf 3244363)) (node (lf 35736342732817) (lf 125908377247941) (lf 2056427) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 417827) (lf 1630279) (lf 16980484325)) (node (node (lf 756688309476966532) (lf 12080021539) (lf 756688309476966532) (lf 756688309476966532)) (lf 792726454291169416) (lf 14966989007) (lf 1135045110511911098)) (node (node (lf 83417800140907063963435012) (lf 15436636262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 16711884953) (lf 3522845)) (node (lf 1261025489527668744) (lf 68723570860085) (lf 1876069) (lf 3293521))) (node (node (node (lf 78582687194285503361908741) (lf 86871619387416) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229469349) (lf 4765294601) (lf 1076488969238724782)) (node (node (lf 96216999387271) (lf 116559507521576) (lf 96216999387271) (lf 96216999387271)) (lf 1925295) (lf 14027448465) (lf 909407)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 68725718605853) (lf 3408169)) (node (lf 120407194837147) (lf 4362592287) (lf 57731273482279) (lf 3342685))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 88858040197222780681601030) (lf 1695939) (lf 811059)) (node (node (lf 936845489248256140) (lf 12080472116) (lf 936845489248256140) (lf 936845489248256140)) (lf 15906218149) (lf 186922681532436) (lf 3293443)) (node (node (lf 30238650327059) (lf 16912449643) (lf 30238650327059) (lf 30238650327059)) (lf 99517749035156) (lf 14832738461) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 7047274597) (lf 3539303))) (node (node (node (lf 2751537159) (lf 10603487262) (lf 2751537159) (lf 2751537159)) (lf 1035927981531652230) (lf 15906513101) (lf 16577781975)) (node (node (lf 15944596496403) (lf 13087801408) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 122609976533143) (lf 3490067)) (node (lf 100615985488019) (lf 1107989974220062870) (lf 122610245099679) (lf 3522881)) (node (lf 999886538786652302) (lf 1630403) (lf 15638241449) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 5839052807) (lf 16980484269)) (node (node (lf 9887797121270329483268) (lf 14227767331) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915957384) (lf 16040714439) (lf 68727732019293)) (node (node (lf 117108257235091) (lf 16643981379) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 8255152219) (lf 3211553)) (node (lf 118757524684948) (lf 35738221912093) (lf 13134568226422340206628) (lf 3473749))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 1477224662940811272) (lf 15906709713)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 3288703013) (lf 1712273) (lf 7449862207)) (node (node (lf 7822230220957885309074) (lf 138552827412566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550856883) (lf 12839492372788972978204) (lf 3244331)) (node (lf 120409073901723) (lf 4228243487) (lf 13208364209916567371814) (lf 3228003))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 1925339) (lf 2023635)) (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 990910679573217428) (lf 3482023)) (node (lf 47832447049751) (lf 30239992635415) (lf 9298154428528259072156) (lf 3408183)) (node (lf 120956816408724) (lf 11806208975238779502624) (lf 7047274537) (lf 3309933))) (node (node (node (lf 2751537157) (lf 105563719991326) (lf 2751537157) (lf 2751537157)) (lf 26940786663433) (lf 15906611405) (lf 25233924200)) (node (node (lf 46731190509587) (lf 126456722931776) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 9076770979996205891734) (lf 3211543)) (node (lf 118208171532423) (lf 4094124083) (lf 14832836817) (lf 3375433)) (node (lf 18144022470673) (lf 5704884293) (lf 893035) (lf 3506553)))) (node (node (node (node (lf 106662426886276) (lf 116557896908816) (lf 106662426886276) (lf 106662426886276)) (lf 55528894341157) (lf 98531217821735768159698950) (lf 1957999)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 483375) (lf 16040714383) (lf 139105000063196)) (node (node (lf 86321931657349) (lf 117661971955796) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 14832853147) (lf 3309861)) (node (lf 17044376608787) (lf 95509714830349899919687708) (lf 130307766132901) (lf 3408215))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 647245) (lf 130857723298000)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 3020201997) (lf 14698602707) (lf 991297)) (node (node (lf 30238247673875) (lf 136354743648356) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 14832853149) (lf 3457325)) (node (lf 981886983952621714) (lf 106115691372719) (lf 9076870068535266394310) (lf 3391845))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 6241787981) (lf 2056371)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 3154436111) (lf 1761367) (lf 3358983)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 6376054863) (lf 3391803)) (node (lf 1302559) (lf 12953567408) (lf 8121032745) (lf 3285391))) (node (node (node (lf 2751668233) (lf 117658348077086) (lf 2751668233) (lf 2751668233)) (lf 10920940892388331913224) (lf 5436465223) (lf 16712007896)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 136903762043093) (lf 3473689)) (node (lf 1253401) (lf 12819325083) (lf 14899970256) (lf 3539273)) (node (lf 35736342749201) (lf 6778560517) (lf 1941739) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 15771762704) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 963883583311200390) (lf 16040911055)) (node (node (lf 25840603766799) (lf 100066832859176) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 5436448785) (lf 16980476124)) (node (node (lf 117108257235077) (lf 15772319828) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 9224371956933029675162) (lf 3260711)) (node (lf 10404369013426366930962) (lf 35738356211759) (lf 1044961022799544484) (lf 3539287))) (node (node (node (lf 2617319431) (lf 10201423896) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 1695949) (lf 130857454665904)) (node (node (lf 82209907429028706310520840) (lf 116560312827956) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 90673421238059478307602444) (lf 51132995510293) (lf 3195139)) (node (node (lf 47830836387863) (lf 136354877866086) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 14832804045) (lf 3309875)) (node (lf 51129237069837) (lf 105015642808479) (lf 9076870068535266164902) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 10469859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875298439) (lf 6241755149) (lf 1126035161941164210)) (node (node (lf 14161207443) (lf 15772074038) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 188022327394326) (lf 3244301)) (node (lf 118208171548823) (lf 855784546461073558) (lf 14967070879) (lf 3326269)) (node (lf 86441664369572064459407374) (lf 565315) (lf 16712016103) (lf 3391859))) (node (node (node (lf 84122371432581) (lf 15771877406) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 7449731143) (lf 1007675)) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (lf 11879702697) (lf 136903762043033) (lf 3277083)) (node (lf 10330320810210796666888) (lf 1126004372998078618) (lf 6913040483) (lf 3260747)) (node (lf 35736342700049) (lf 125907840311429) (lf 1941613) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 5839118407) (lf 15906676941)) (node (node (lf 1155085) (lf 12214255651) (lf 1155085) (lf 1155085)) (lf 1044931881915957412) (lf 16040730831) (lf 2072701)) (node (node (lf 83418980732527781374738436) (lf 1925187) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686313) (lf 1117012018962530456) (lf 3440927)) (node (lf 119307280490633) (lf 35738221977645) (lf 55531981545509) (lf 3375445))) (node (node (node (lf 9463472261) (lf 10200834072) (lf 9463472261) (lf 9463472261)) (lf 125905424130181) (lf 7047012361) (lf 16040960233)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 1925307) (lf 1712333) (lf 909375)) (node (node (lf 117110136283269) (lf 14362173526) (lf 117110136283269) (lf 117110136283269)) (lf 12282405043) (lf 68725718556749) (lf 3457321)) (node (lf 120407060603027) (lf 4228341815) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 1794255) (lf 203417839222834)) (node (node (lf 936845489248256136) (lf 15772057652) (lf 936845489248256136) (lf 936845489248256136)) (lf 15906218125) (lf 1531274456545656852) (lf 3326211)) (node (node (lf 47830836371475) (lf 16913358972) (lf 47830836371475) (lf 47830836371475)) (lf 99517749035156) (lf 16980353181) (lf 3506485)) (node (lf 121506572230805) (lf 35738356260897) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 92369580261406) (lf 13745036271621) (lf 13745036271621)) (lf 1384489) (lf 14832738501) (lf 16577781943)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 9076798002144061571270) (lf 3522835)) (node (lf 118208171532435) (lf 9076653868811560468630) (lf 14967087321) (lf 3547567)) (node (lf 999903581552459926) (lf 1728707) (lf 136904835899561) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 6912794631) (lf 139104127590605)) (node (node (lf 9887797121271134789636) (lf 14362001443) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881915941000) (lf 13893165199) (lf 8389501021)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 6241869851) (lf 3244321)) (node (lf 118757524684936) (lf 33538661785629) (lf 13134550210374361710628) (lf 3490133))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 810742502202318980) (lf 1477237857080344584) (lf 15906709681)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 4094042157) (lf 14430150867) (lf 1720442135247568958)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388627) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 981871590655615122) (lf 96111964126363120197550110) (lf 13208337187768711561254) (lf 3309923))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 972894631594852500) (lf 3514795)) (node (lf 47832446984199) (lf 34638307581975) (lf 1826911) (lf 3473719)) (node (lf 120956816408716) (lf 12953567408) (lf 8121032805) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 14832738445) (lf 136905708339416)) (node (node (lf 46732801122323) (lf 12885778496) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 9076798002144061472918) (lf 3277079)) (node (lf 118209782210711) (lf 4228341811) (lf 122060556402896) (lf 3408201)) (node (lf 35736342749213) (lf 6778626117) (lf 909419) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 117657408552976) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 127008023109831) (lf 7449927759)) (node (node (lf 918828891648401540) (lf 16643981347) (lf 918828891648401540) (lf 918828891648401540)) (lf 876591) (lf 8781650092566125265038) (lf 16980590828)) (node (node (lf 99516339658901) (lf 125358553464916) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 14967070875) (lf 3326245)) (node (lf 32437673631771) (lf 95509714830349899919622172) (lf 128108474179749) (lf 3424599))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 745551) (lf 130857723297968)) (node (node (lf 26939175854089) (lf 105565196386356) (lf 26939175854089) (lf 26939175854089)) (lf 7315234853) (lf 14430134419) (lf 8389599297)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 139103053766869) (lf 3178801)) (node (lf 1286173) (lf 106115691372703) (lf 9076870068535266394278) (lf 3457381))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 7315529805) (lf 1859795)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 52232641372183) (lf 3383707)) (node (lf 118207768879251) (lf 1396149973036613654) (lf 52232641437727) (lf 3178813)) (node (lf 86441664369572614550798358) (lf 12953567408) (lf 15638257893) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 125354929586206) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 6376005711) (lf 2056315)) (node (node (lf 29138736029701) (lf 14227767363) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 119311441764505) (lf 3490073)) (node (lf 18143619768341) (lf 16845889723) (lf 14899937488) (lf 3162443)) (node (lf 18143888220177) (lf 55531042086981) (lf 1958123) (lf 3359103)))) (node (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 1035941177349128326) (lf 16040911023)) (node (node (lf 43432789794823) (lf 105564391079976) (lf 43432789794823) (lf 43432789794823)) (lf 1532077) (lf 1513254010252525584) (lf 1007727)) (node (node (lf 117110136316053) (lf 136353669906516) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1810525) (lf 3309863)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 1062975421309026468) (lf 3359067))) (node (node (node (lf 4764803079) (lf 15771828248) (lf 4764803079) (lf 4764803079)) (lf 56627600613383) (lf 1679555) (lf 129757943038128)) (node (node (lf 114910844559497) (lf 117659824472116) (lf 114910844559497) (lf 114910844559497)) (lf 11879686309) (lf 186923151433796) (lf 3227907)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136010772) (lf 16980353237) (lf 3375413)) (node (lf 51131384569883) (lf 864796144299327662) (lf 9076870067985174806694) (lf 3408231))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 819750800968704134) (lf 7315496973) (lf 16712130791)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 1540282755446259734) (lf 3211535)) (node (lf 100615582834823) (lf 1107989974220161190) (lf 14967038159) (lf 3211583)) (node (lf 87421577519247) (lf 581699) (lf 15638257833) (lf 3506547))) (node (node (node (lf 92919001325701) (lf 136350046027806) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 5302181903) (lf 16980599003)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783057) (lf 16711885013) (lf 3391773)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 10625612834976808796176) (lf 125908377182341) (lf 68726792429645) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 6912860231) (lf 15906676909)) (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 14027448463) (lf 8389615725)) (node (node (lf 83418980840616371454885892) (lf 1597547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766673) (lf 1794139) (lf 3490079)) (node (lf 84122707067016) (lf 35738221977629) (lf 57731139018789) (lf 3391829))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 7046995977) (lf 16040960177)) (node (node (lf 113810124972175) (lf 125355600674856) (lf 113810124972175) (lf 113810124972175)) (lf 128655344124076) (lf 14027432081) (lf 778303)) (node (node (lf 6641530511650192507012) (lf 15772336214) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550840499) (lf 51132995575837) (lf 3522857)) (node (lf 120409073885339) (lf 4228309039) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 79187223900077411688054791) (lf 92369446043676) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88859811120685952352403462) (lf 1925327) (lf 2056439)) (node (node (lf 936845489248239752) (lf 136351522422836) (lf 936845489248239752) (lf 936845489248239752)) (lf 1062946280693858444) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 12148048020) (lf 139103053717661) (lf 3522869)) (node (lf 86321998758028) (lf 4362575921) (lf 8121032807) (lf 3195245))) (node (node (node (lf 22541666164741) (lf 98966650126366) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 15906480325) (lf 16577650871)) (node (node (lf 46730922074131) (lf 117660629778496) (lf 46730922074131) (lf 46730922074131)) (lf 16040452239) (lf 8191327264458147414166) (lf 3178773)) (node (lf 118209782145171) (lf 1531963) (lf 14967087313) (lf 3227975)) (node (lf 999903581552427150) (lf 1859779) (lf 16712016041) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 56630687948871) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 16040845519) (lf 8389369917)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 12953460905) (lf 12765696389844770185242) (lf 3178789)) (node (lf 118757524668552) (lf 68723570810925) (lf 13134568226422339960868) (lf 3539285))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 1026915284316102788) (lf 1477237857751449608) (lf 15906513073)) (node (node (lf 783713206245908614) (lf 136350717116456) (lf 783713206245908614) (lf 783713206245908614)) (lf 7315267629) (lf 14698586323) (lf 1024121)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 837769598330101906) (lf 14832853205) (lf 3309867)) (node (lf 981886983952629915) (lf 106115691405495) (lf 13208364209916567142438) (lf 3342691))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 1679437) (lf 2056419)) (node (node (lf 10109040946669330530323) (lf 13087719478) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449485359) (lf 990909030104334484) (lf 3522821)) (node (lf 84022336846697872777953286) (lf 1396149973036711974) (lf 6376087639) (lf 3506487)) (node (lf 990878240020267148) (lf 12953567408) (lf 66527500738601) (lf 3211631))) (node (node (node (lf 1677860873) (lf 13087522846) (lf 1677860873) (lf 1677860873)) (lf 10920940888539839889416) (lf 15906480269) (lf 16712122600)) (node (node (lf 15944596496389) (lf 15772155968) (lf 15944596496389) (lf 15944596496389)) (lf 26941189333009) (lf 9076798001593970114710) (lf 3375385)) (node (lf 118209782145159) (lf 3959840795) (lf 122060556402896) (lf 3457353)) (node (lf 18144022437905) (lf 6778691653) (lf 876643) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 125353990062096) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 118211393151111) (lf 7449927727)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 876603) (lf 1712209) (lf 16980590812)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14698569883) (lf 3211559)) (node (lf 50029859676187) (lf 1564735) (lf 1062977070778040516) (lf 3473751))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 876635) (lf 1071986469257216176)) (node (node (lf 82208726765350394861289480) (lf 12080144436) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315365933) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 17044108140551) (lf 15435915366) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136125460) (lf 121510733455517) (lf 3244337)) (node (lf 51129505521691) (lf 106115691307167) (lf 8781695141208057757862) (lf 3506533))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 6241755205) (lf 1859763)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 188022797295686) (lf 3178761)) (node (lf 87421443301511) (lf 11437260579116744491030) (lf 6376054815) (lf 3244349)) (node (lf 86441664369572614550798350) (lf 1581232) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 126454441230366) (lf 84122371432583) (lf 84122371432583)) (lf 92919941079177) (lf 7449747535) (lf 1024123)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (lf 11215908654132681342992) (lf 16711885015) (lf 3522841)) (node (lf 13745439023113) (lf 12550824091) (lf 14765719760) (lf 3195211)) (node (lf 35736342732825) (lf 55531042021381) (lf 1925347) (lf 3383707)))) (node (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 1035945575395639430) (lf 16040714415)) (node (node (lf 9961593105864873598982) (lf 11274838056) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925293) (lf 1712335) (lf 1007711)) (node (node (lf 99516339626117) (lf 138552693194836) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 68725718605909) (lf 3326247)) (node (lf 87421711769747) (lf 4362592311) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 1794253) (lf 1007715)) (node (node (lf 792713258540826760) (lf 125356405981236) (lf 792713258540826760) (lf 792713258540826760)) (lf 15906250925) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 12148162724) (lf 14832803997) (lf 3391797)) (node (lf 51131384602653) (lf 864796144299262110) (lf 1908841) (lf 3457383))) (node (node (node (lf 22541666164743) (lf 136349911810076) (lf 22541666164743) (lf 22541666164743)) (lf 1035927981531660455) (lf 14027432133) (lf 16712130775)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 1540282755446259734) (lf 3522833)) (node (lf 118207768879239) (lf 1107989974220161174) (lf 14967038111) (lf 3350935)) (node (lf 122606218076311) (lf 811075) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 684626317392527492) (lf 138549069316126) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104984289445) (lf 7449862223) (lf 16980598971)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 14564368537) (lf 3440925)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 15504023779) (lf 3342667)) (node (lf 303139) (lf 954875284410613892) (lf 68726792429613) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd8a4a4c40909ad 0xd1a1adc35b0c9a 0xd7a113c11f044e 0x8841a34363864a) (w 0x1fcc3d9494b823e 0x1b543c884dc8f67 0x253e0c0894d8dde 0xc644a8c0f9066d)) (q (w 0x25563fb879092a7 0x190c1a949578ed6 0x1b343df874f0b5a 0x13743cb87990d96) (w 0x1b2e20485cb0476 0x1bbc4acc7f70e91 0x5f44aec35112b7 0x258607c895f8632))) (q (q (w 0xa641d38235069d 0x1afc387872b0432 0x1435b86bd0d72 0x193432b85b492c7) (w 0x259e0a0817c92cb 0x132c30180330801 0x12bc33e86930992 0x25ae4aa86ee92d3)) (q (w 0x1bc0c0896d89b2 0x15842ad844c92df 0x1a4c32884ca92e3 0x25d618c835092e7) (w 0x1fdc3fa49778296 0x25e60a584da8feb 0x139e273864b09d9 0x1c6a276c0f1066d)))) (q (q (q (w 0x18fc356471b8fa6 0x232430188be92f7 0x247c301891492fb 0x2606323869292ff) (w 0x260e1d883b7054d 0x1bf24c2c57b0b51 0x47426546fd8fe6 0x1e443fb8784930f)) (q (w 0x12fe26b84bf1313 0x1bfa4bdc97b0b51 0x130a3a0c7410fce 0x263626b898b9312) (w 0x1f6636a87d90c89 0x263e3df87d70f2d 0xd3c4c8c9590e79 0x26563f987869327))) (q (q (w 0x227447885e511d1 0x26663018596932f 0x1e224cdc66706bd 0x70c26286ff0fce) (w 0x88c49882a68dff 0x1bac0a74789843a 0x267632683408dd7 0xf5a4cfc303054d)) (q (w 0x1d241a749a1861e 0x269618c83389347 0x269e463811d1239 0x1c024d4c6030d35) (w 0x47446446cd8d9a 0x1e943be4701923e 0x26ae14c84390e5e 0x19c24d6c65f0ce1))))) (q (q (q (q (w 0xca41a049af8cc2 0xf3a4d9c1111363 0x147434b49b5861e 0xa643638730936f) (w 0x264e4c989a48e63 0x26e639f87f30fc9 0x264a4ddc4ad0995 0x19fc15349938632)) (q (w 0x26fe2a384ca937b 0x1cfa4e0c2bd054d 0x243400949c38fe6 0x2716304869a921b) (w 0x1e9c3a249c78a92 0x130c19c89c98f1a 0x1e2a4e6c3191397 0x130c4e7c7b50fae))) (q (q (w 0x19942dd49d18b1a 0x1e9c3c649d384a2 0x27562fd869a8f1b 0xa9a4ebc9950fc9) (w 0xedc1d889d9857e 0xede2af84e68763 0x1ec44edc7f70f75 0x277e301863293bb)) (q (w 0x2786325865906c1 0xa624f1c5410ad9 0x151434b472f8e5e 0x279e2a2882093cb) (w 0x27a630583050c79 0x4a4f5c6470d2d 0x57c0aa886f90de 0x199c1b049ed82b6)))) (q (q (q (w 0x27c6192834093df 0xd3a4f9c65d0cd9 0xb6c1e649f5873e 0x196a4fcc2df13ef) (w 0x1f9c3ca49fb8d02 0x1c43ff47f98ff2 0x27fe3f086bc93fb 0x1de2500c0050e56)) (q (w 0x27fe21c800513fe 0xd0a501c65d0cdd 0x1fcc3b64a05864a 0x14e428d4a078f0e) (w 0xc641a74a098346 0x2836107858c9417 0x79c0f183730779 0x1b1636386c4877b))) (q (q (w 0x1b1e36487870979 0x1e62364c32b0cb5 0x28463a78a0f8f4e 0x27c24d8c10d1361) (w 0x83c1364a13821a 0x285e19582a6942b 0x282a50cc11f13e1 0xebc1e84a1b873e)) (q (w 0x287e1f788e8943b 0x288631d82bf0c65 0x1372511c4f30cd9 0x28441a94a259422) (w 0x1dc63d38770944f 0x60c37bc6d10ded 0xc0c4c183d09453 0xfbc25e430387ae)))))) (q (q (q (q (q (w 0x28b607988489457 0x1af635f86bd0009 0x60a35fc6d51345 0x125c31946d58de2) (w 0x18ec23186109347 0x17442164a2f8c6a 0x28ce0d081e49463 0x28c24fdc4b313f5)) (q (w 0xfbc45f4a3180e6 0x28de1f788d4946b 0x285e12b8a1706bd 0x1c9a51cc325067d) (w 0x1b443a847278da2 0x28ee12682a68ea3 0x1d1a51ec0f91349 0x280414c46d18da2))) (q (q (w 0x28061148a388e8f 0xd3a395c72b0531 0x1cc2164a3f8c86 0x1de63bc84389483) (w 0x60a521c1a30a35 0x1fcc3784a4580ba 0x291e0c1873f8e7e 0x1c8a524c7b30ed9)) (q (w 0xc41a04a4b8f66 0x293e07c8338949b 0x258609c83a912c1 0x1bcc3b7c7d70edd) (w 0x28b607c8a2c94a3 0x130a197c0dd065d 0xc5c1a24a53940e 0x1cc037880694ab)))) (q (q (q (w 0x2966307859894af 0x60252dc13906a9 0x26543784a5d92b6 0x1ae435b800494bf) (w 0x1ae61d48a5a8d6f 0x1c92530c9550e79 0x298e37987258fae 0x259c532c96b09b5)) (q (w 0x289c26d4a678282 0x29ae1da83d094d3 0x5f2536c6d1149d 0x293a537c4c114be) (w 0x23a2538c1ff0406 0x29ce103820f0b36 0x21a253ac32b06f5 0xff42cd4a778276))) (q (q (w 0x29ee07a818294f3 0x29f610785d104dd 0x30a528ca510301 0xff42684a7f8616) (w 0x2a0e09781e69503 0x1daa542c07314f9 0x1fdc3904a878fee 0x72a3a4c7491513)) (q (w 0x1d441ab4a8b8346 0x2a3e25684e8951b 0x2a461bc83770cb5 0x136a549c2e10165) (w 0x284426d4a95825e 0x36c25b435786ae 0x28464c8833681b7 0x2a5e07981f714cd))))) (q (q (q (q (w 0x1ec254cc4ad0999 0x190c2c54a9b8fee 0x52c1ab4a9d8672 0x297452d4a9f8752) (w 0x60a52ec39f0272 0x1cc1384aa194c6 0x2a9615e822e9547 0x196a553c2bd07ad)) (q (w 0x112c2fb890901b6 0x155c26e40db8bf2 0x3cc4254aa98812 0x2ab629484c09557) (w 0x164c19f4aaf81e6 0x19c4323864d0d2a 0x3440944ab18ce6 0x2ad62f0866e9567))) (q (q (w 0x15ca55bc4f71359 0xaf419f4ab98a3a 0x2aee15f86950ca6 0xf5255ec2291305) (w 0x293451c4abf8626 0xc241eb4a4d864a 0x6540cb89aa9583 0x13643fc86ac9587)) (q (w 0x2b1627e86708ff3 0x1974563c5db0cdd 0xa6c14e83be9593 0x175c2bf85b8877f) (w 0x281c2184acb8cba 0x2b3617283c0940f 0x28e2567c55d09c9 0x2a62553c2a7154e)))) (q (q (q (w 0x15642724a9989e2 0xfbc2614ad18966 0x2b56070834095a7 0x287c2614ad78986) (w 0x2b6e4c784da95b3 0xc9c56ec22f067d 0x1fcc3de4adf853a 0x15c02c836095c3)) (q (w 0x344018890c95c7 0x2b9619283411472 0x26aa573ca490859 0x8ba574c6150c2e) (w 0x255c2164aeb806a 0xf8c27b841e92af 0x2bb6025818c883f 0x1024260898909b5))) (q (q (w 0x2bc6281867095df 0xd02579c5e1045d 0xa41a14af5822a 0x137a57bc119031e) (w 0x140c3394af98f2e 0x1e9c3e085ac95f7 0xa9a3ccc7990c86 0xf5c18482ff143a)) (q (w 0x136c3cc8356943b 0x2bf656089828f33 0x2be60a5855715f1 0x162257fc7a70f6d) (w 0x17ec34a4b01939e 0x2c162f088d49607 0x22e4462897110cd 0x2bf657e83d092e3))))))) (q (q (q (q (q (q (w 0x1e1a3dfc7d70f7d 0x28d4261478795c2 0x2c1e24f857495c3 0x15d2584c55f0ae9) (w 0x15c2585c49f0aba 0x1eea586c5590a66 0x26c3a34a899512 0x7640ca81930132)) (q (w 0x12f204cc1eb03aa 0x125c2bb409b9312 0x26e294809a961f 0x2c46495855710fd) (w 0x2c4e119812f06c1 0x140c58ac65d0ce1 0x1ed63eb87b4962f 0x2c660c680270315))) (q (q (w 0xf441eb83071305 0x1a5c32983409637 0x147458fc0e1163b 0x163a590c4bd0986) (w 0xd0410386531606 0x100c2dc4b23868e 0x1abc4204b258466 0x2ca64aa87e2964f)) (q (w 0x2a3a595c3af054d 0xa41a34b2d89e2 0x6840e54b2f804e 0x199406883629663) (w 0x275e4eb84c09667 0x2a9a59ac6030d29 0x247a553c3af0766 0x2a6c3c84b378d5e)))) (q (q (q (w 0xfbc26d858d1537 0x237a59cc57b0812 0x3841a34b3b8d5e 0x270616e89c0967b) (w 0xd041a3832707ae 0x454556885e967f 0x1342dc4b4181c2 0x2d161ba8b349687)) (q (w 0x13625a3c11d0999 0xcfa5a4c4c11312 0x195c1a14b4b8cae 0x2d3e2568b46969b) (w 0x125a8c4630aed 0x21c56146c58d8a 0x21e0f581c10386 0x15fc2ea86630b71))) (q (q (w 0x2d56038843096a7 0xd725abc39707a1 0xf5a4fbc3b313ee 0x1abc4a24b5985d6) (w 0x2d76204879896b7 0x23c25afc0a503cd 0x8ac1a14b618d62 0x12f40dc81d496c7)) (q (w 0x1f9c3c287050986 0x13643c887950fee 0xb8c1ae41b987de 0xd8c16f83608e0b) (w 0x127c31d42df864a 0x19fc16f82a68f23 0x1abc47947958c8e 0x2d962bd85aa8fcf))))) (q (q (q (q (w 0x10b25b3c66506c5 0x1d943b14b6994a6 0xd6c17081e68ec7 0xb40e84b6b8776) (w 0x10242bd85ac96db 0x6e60f681b896df 0x1bd25b8c2eb07a9 0x14405f4aff95fe)) (q (w 0x260c1ea40bf8096 0x1eec543842c96e7 0x20840dc88368f77 0x3400381288373) (w 0x2dd628189ae950f 0x23225bbc53d0995 0x15342b84b798d5e 0x2df607f8aac96f7))) (q (q (w 0x23c45bfc9411439 0x2e0e2bf85b29703 0x63c5c2c02b0999 0x2e26325811b170f) (w 0x1c225c5c3b506b5 0x5640c547098eca 0x180c5758342971b 0x13444b986590c16)) (q (w 0x47427f853d130e 0x21fc0a588de95d7 0x2e46327859c971f 0x17cc34a4b938d26) (w 0xf441a08b3f0ca6 0x21dc0a588d6967f 0x2e5e1f78934972b 0x2e6601682c1045d)))) (q (q (q (w 0x1a0a549c0511525 0x17d431146838bf2 0x10761f1841c8c47 0x106a2c0c3e70b01) (w 0xf9425b441b87c6 0xffe1f083fe896f 0x1842200c3e10801 0x19841b146118be6)) (q (w 0x288e32f8a229737 0x19ba197c377065d 0x13d45a74b9d8cc2 0x18062f58600969f) (w 0x91a121c2010485 0x80412242478402 0xc8e1018322848b 0x85a209c3dd0825))) (q (q (w 0x17b430c421783fe 0x15f62f7857c8c33 0x86a10cc1ff0431 0x170c5b7421b83fe) (w 0x2aa609d8aa896df 0x297250bc665142d 0x11244b44a5d83e2 0x2ba62f68ae892d3)) (q (w 0x124b1c1ff12c5 0x1aec00246c38d86 0x1636080048d77 0x11a011c6cf0045) (w 0x1b8406740478da6 0x1b3e37180ce8d83 0xa62067c6e5019d 0x1cb414c46d38e52)))))) (q (q (q (q (q (w 0xaee39982ba8533 0xc8a370c7390645 0x1d4c1b843238e76 0x1b8e3ba843886e3) (w 0x10e2372c7770871 0x1df421c47298ef6 0x10e63bf84388e5b 0x15f2287c79d0a1d)) (q (w 0x1ebc2be47338f56 0x1cee3d6857c8e73 0x19122bec7a90af9 0x1f7c32247538fb6) (w 0x19163ee86448eeb 0x143a023c7f7008d 0x1fcc360450f8fee 0xdc63f983708d83))) (q (q (w 0xaea3a9c7f30ea5 0x1e9c37a42bb8fae 0x1c1e3d387068deb 0x1c0a367c7a70d9d) (w 0x1d9436f47038eca 0x8e3b280228dbf 0x1b4a067c765019d 0x1fbc37146d38fde)) (q (w 0x15f63f7857c8dc7 0x1aea3b2c7f10f8d 0x1fc437246bb8fe2 0x1c463f087108dcb) (w 0x1d9a38cc7e10e31 0x1f8439947678fc2 0x163e980048e67 0x1ca214cc7d30531)))) (q (q (q (w 0x1e943c147298fa6 0x1b0e3d286c28eef 0x1c52396c7a50e59 0x1d7c38f47158ebe) (w 0x1d6e3af875a8e3f 0x4a3afc9090025 0xf9400944438886 0xf861f0801287cb)) (q (w 0x4a3bdc8890025 0xf64009477d920e 0xf8e1f1801287b3 0x4a1f3c3e70025) (w 0x1124009443d887a 0x1dfe45080128893 0x4a3c1c8ff0025 0x238c009479d91ee))) (q (q (w 0x1e9e48880128f4b 0x4a3d4c8fb0025 0x240c00947ab919e 0x1ebe41880128f5b) (w 0x4a3e3c8b90025 0x214400947d39022 0x46008844c8027 0x1132005c00b0899)) (q (w 0x81439c400f801e 0x1ce6102873a889b 0x1cca2bec2050af9 0x285c1ad4733840a) (w 0x1f5e21f89688e77 0x2a723edc5c31671 0x83c2c747dd841e 0xc7418d87468fbf))))) (q (q (q (q (w 0xcf419b820d0fc3 0x3c008890c8fdf 0x24323f8c9410016 0xd423f9c15d02a6) (w 0x16e21cec39d0296 0x204612887f78cca 0xd1a418c75106a1 0xea44bb48518446)) (q (w 0x22864dc83369113 0x22e611183290685 0xd0a467c4091181 0x23de19288e38442) (w 0x15b247dc5cd1229 0x173445f48ff893e 0x241e2e689349207 0x242618c8a1112ed))) (q (q (w 0xf4417e83071655 0xc419f491187ae 0x285e56f832712d3 0xf4455d82dd054e) (w 0x74254ecb3f07ae 0x2cae1a38adf9732 0x131a59cc0f3098d 0x2e860c18b9f94be)) (q (w 0x26f25d1c9950985 0xafe34d8697057e 0x26f632f84f30ce1 0x2e9611b823d0e8d) (w 0xd0401882c3045d 0x1a6c34b8653067e 0xc9c50b8340974f 0xc1c17e82a6942f)))) (q (q (q (w 0xc1e32884ea85fb 0x9b25d4c23b16c9 0x28225d5c20103fe 0x282633e85630966) (w 0x2eb640588db05f9 0x4cc5d7c32106a1 0x2ece39287e89763 0x27525dac0e10985)) (q (w 0x26542604bb78a3a 0x29ba5ddc6f11773 0x19fc34b4bbd8272 0x1ba600286e8977f) (w 0x15ec5e0c23b0b59 0x44409283d89787 0x2f1e09284ca978b 0x1e925e4c0e30d85))) (q (q (w 0x2f2e005800f0022 0x2f3603983ef0861 0xf325e7c23906a5 0x162c4474bd1876a) (w 0xd425e9c1ff040a 0xe5c1e94bd58272 0x2f66017840097af 0x48c0e884cf08d2)) (q (w 0x5940b5890c97b7 0x2f7e1ed84bc97bb 0x1b8c3e2c7c50c01 0x105c0074be18bd6) (w 0x2f96103826e97c7 0x1cd617b86d30e69 0x2952157c2af0c01 0xb2417b4a55840e)))))))) (q (q (q (q (q (q (q (w 0x2f9e2f7858a85ef 0x1e9a5f4c6430b59 0xd3a5f5c16f02ce 0x7fc1374bed859a) (w 0x1ba40834bef8402 0x1ba602185ac820f 0x2d9616782cb16c9 0x2fc603380f70305)) (q (w 0x162c5f9c7b50fd1 0x16a25fac57b0cd6 0x1043744bf788fe 0x2fe637b87ec8dd3) (w 0xd425fdc66b0302 0x11541574bfd8c86 0x30062bd858897ff 0x163a601c07304dd))) (q (q (w 0x14b2602c45708b2 0x1af43d080e701c6 0x1a5a296c7790e52 0x30261a28c078ca6) (w 0x1a4a605c4590b11 0x1cc2174c0d8bf6 0x2f9e2f58be6981f 0x60a608c03507c1)) (q (w 0x182c1174c1380e6 0x305e00e826e982b 0x1e0a60cc0f310ad 0x306e0058011001e) (w 0x9ca60ec1250f4d 0x1faa60fc18314c6 0x5b41b24c218ee2 0x2f2e4778bca9847)))) (q (q (q (w 0x1b1a612c2070b1d 0x17bc2c4445188a2 0x4e41a94c278bd6 0x19ac3df87e89853) (w 0x29c25180c29857 0xbb4179872e8947 0x187412b85b4985b 0x2c00787a8985f)) (q (w 0x9c2618c9270022 0x1dbc2184c339512 0x292c1374c358de6 0x30de2bd823b0b1a) (w 0x9ba61cc12313e1 0x19f43f84c3b8476 0x30fe20184e6987b 0x31060c0895b0d71))) (q (q (w 0x16e42d982e3054d 0x1a5c305864f0cfe 0x186c3f84c438d36 0x310609c8c40988b) (w 0x1002623c9c70fe1 0x312626584cd08ca 0x60a625c67f0d29 0x29341174c4d95fe)) (q (w 0x182c34a4c4f9472 0xefc6274c51854e 0x2c20043bf9736 0x132c266846518a7) (w 0x315e3a887c298ab 0x31660c0895b06a9 0x163235fc6bf0e41 0x7fc1028bef1496))))) (q (q (q (q (w 0x31763d98c2698b7 0x15ec11d8c330b59 0x298c0c04c338b8a 0x246c50e4a6384e2) (w 0x2e8c3784c5f91a2 0xbfc1534c618306 0x287446a4c638612 0x19542dc4c659262)) (q (w 0x1ecc2c44c6789de 0x31ae18983d698d3 0x16e42d982e304b9 0x16062fb858098db) (w 0xd524b4c9690681 0x31c62738c6f825e 0x30a639c4b507c9 0xd02180c301014a))) (q (q (w 0x4e44394c758246 0x25a460a833e98ef 0x3056323864d0d2a 0x16223b4c7690825) (w 0x23d22fec3ed0bfa 0x119c2004c7997be 0x31f6201842a98f7 0x31fe3db878d0979)) (q (w 0xe6e1cd823f069d 0x11de23b84730b51 0x10a2640c2070685 0x30a641c3dd07b6) (w 0x106a642c0c5004a 0x138e02b848909c6 0x1a0a643c0d70365 0x13ec338468386ea)))) (q (q (q (w 0x9404b4c898cbe 0x3052645c0c3018a 0x26bc44d4c8d966a 0x2cfc35788b0991f) (w 0x324e25b865a9923 0x134264ac8ad1439 0x180c3494c978a7a 0x4b400680809933)) (q (w 0x2c640c5818d1937 0x327e2f088a6993b 0x22c2650c62b0aed 0x1e342624ca38d62) (w 0x329655b88a4898b 0x10b2647c503191d 0x32a62048ca787de 0x1294007800b0101))) (q (q (w 0x12c5a14cab8956 0x32b6005877e9687 0x27860b089e109d5 0xf5c1e883b10d29) (w 0x32be244841c8763 0x32b6008800f1959 0x22a2658c14b09b1 0x1240c74cb38b8e)) (q (w 0x19941304cb58316 0x2cc0f34cb785c2 0x181c11485989973 0x32f64aa84d89977) (w 0x166265fc603114d 0xb943824cc18afe 0x1c16086877e85cb 0x98259cc3ef1671)))))) (q (q (q (q (q (w 0x1543bf4cc380aa 0x33161af835d01a2 0x1974663c5d70cdd 0x332e15a8be09993) (w 0x136409a813f0d89 0x263c2d44ccd8872 0x260455a4ccf89ba 0x194c34949818c06)) (q (w 0x334e4c785ac99a3 0x170c66ac3ef13a1 0xbf41e64cd78af6 0x336e0c881c099b3) (w 0x136a66ec4f11375 0x13f44d74cdf92aa 0x338e29e869a99c3 0x1c12672cb010985))) (q (q (w 0x77c0e44705823e 0x339e28484c08393 0x33a61008203069d 0x203a675c14109b5) (w 0x125c255842b00de 0x2702676c3db07ba 0x33be1eb83d106e6 0xd42678c9590fc5)) (q (w 0x1a5c4874cf3873e 0x132401984ca99eb 0x33e65cf817c99ef 0xd1c1a083291821) (w 0x2445c840099f7 0x33fe078817c99fb 0x340627e8bc50995 0x10ae2b984970855)))) (q (q (q (w 0x10aa681c4970ae5 0x130a215c3db07ba 0x26541ed842b02f2 0x33ac3cb876f0f26) (w 0x252c1ec417987ba 0x5f4079884f034a 0x340447a8073113e 0x19ba215c5170a26)) (q (w 0xf74216894b8b7e 0x23d40bc842b07b6 0x144c28a85171a02 0x1dbc3cd86f70282) (w 0x5e61ee8ceb0f2e 0x3e447a84fd0995 0x130c47a442b81c2 0x22dc215857109fa))) (q (q (w 0x33ac3c9899502f2 0x145428b83db07ba 0xf620bcc8f90a26 0x132c67b842b81a6) (w 0x340628985170a02 0x2adc0bc8503105d 0x33aa0bcc671119a 0x140c2b84d0587ba)) (q (w 0x3042684c82f1a0f 0x2f14267834319fa 0xc6411d88b7113e 0x33da5e2c35106aa) (w 0x21b40d483d909fa 0x1e6c3a88bc50752 0x3404417814119d6 0x144c28b843f07ba))))) (q (q (q (q (w 0x2f16326865d1202 0x33f60798aad19e9 0x25dc45b811f0681 0x69443683d90752) (w 0x265467e884f0346 0x34143cd87930ea2 0x2f7a0d2c5130a32 0x6946844cfd8a52)) (q (w 0x5e43268bc511ea 0x14544668ab711f2 0x272419b41798a26 0x10ae08d842a834b) (w 0x243a4c3c4ff130d 0x7a45de4bc58d5e 0x34063f1866a977b 0x1abc4854d0992aa))) (q (q (w 0x33ac47c417982f2 0x14640bc8cf49a17 0x17342c441798a26 0x17ec30188fd1a1b) (w 0x15ca687c3df07b6 0x1acc4704d118956 0x3456359890a9a27 0x79a68bc3dd12f1)) (q (w 0xbc0e84d19815a 0x227a68dc3d9035a 0x1f42168d1d8ba6 0x347e1ed83dd00ba) (w 0x348668b898917bd 0x348e008800b07b1 0x24142308d25893e 0x34a61b983d09a4f)))) (q (q (q (w 0x34c0e28d2b8362 0x33be67783469a5b 0x1e14697c6770fb1 0x33bc45b831917be) (w 0x24146958545121e 0x34c6696851d07be 0x13e447c869f09ad 0x1a7e06b83dd0316)) (q (w 0x1f62699c0ff066d 0xf7c3c289550d3e 0x14741ed84bd0632 0x22e447e469f91ea) (w 0x10b458d85cd0102 0x1e2c690876f10da 0x17427c8bdf11f2 0x1a7c45b81870316))) (q (q (w 0x34b4698800901ae 0x14741ed890507ba 0x2fcc2c6469f91ea 0xd0245cc5cf0cd6) (w 0x13fc0c54bf381ba 0x1a7a696c0d71a43 0x23340bc8d1309fe 0x63c3b78d1e9a63)) (q (w 0xf7409784db0f2e 0x34b46908d3107b2 0x344c466869f0856 0x13d45c34d2182f2) (w 0xf6469088f9095a 0x344c34f842b1a5a 0x10b234fc8cd02f2 0x2e1e1ed83dd0ba6))))))) (q (q (q (q (q (q (w 0x8b2690c66309d5 0x15342b94d2d8586 0x25541ee88f909ae 0x10a424b84f90fc6) (w 0x1dc41ed83dd0ba6 0x268444f4d318fd6 0x62a698cd311a6b 0x25541ee84db025e)) (q (w 0x23e269bc42b0fc6 0x34c42158d371376 0x35c68f83d89377 0x2f0268fc18b031e) (w 0x347a69bc3df07ba 0x1a7c69887eb0ee2 0x26ec47a8bb51a26 0x344c1ed87e5132a))) (q (q (w 0x268468e469f8d3e 0x1a7c68989bb8cd6 0x34762528d248d3f 0x33aa68fc90519dd) (w 0x27940d84d259a12 0xd1432983270652 0x1f943354d3982f2 0x88445c889e9a77)) (q (w 0x81c1ef83db07b2 0x346245cc8fd17e6 0x4415389830ac2 0x15142a0867f035e) (w 0x35c482869b0d2a 0x8ac11483d90c06 0x2f140bc8d391172 0x6c41bb8968835f)))) (q (q (q (w 0x6bc06983d9023e 0x1a2467a41af82f2 0x1b443ec83370cea 0x23d4261878f0f0a) (w 0xf7c1ed81c50242 0x14f434b41c581c2 0xde4357890f0d13 0xc640e281b10256)) (q (w 0xf6446680d3116e 0x6bc34f817901a6 0x7162a386988257 0x13c447c85cd1a49) (w 0x1f643d88d0e8d33 0x151c34b869b0cea 0x22e61ef86af121e 0x33d234cc3dd0d31))) (q (q (w 0x14f434c84cb0ca2 0x343234cc8fd0d0a 0x1d0c3ec87b50d0e 0x243c1c883370e7a) (w 0x22e442780f10d32 0x1a7c41783df07b6 0x6bc45b88cd0632 0x19aa095c12b11fa)) (q (w 0x1a1e4ca87e50b9a 0x4ac47a80f90986 0x1a7c41783db11fa 0xd42095c1af116e) (w 0x1e145ef4699872e 0x147433a88f50fb2 0xf7c4d4869519c6 0xc64357890f0c06))))) (q (q (q (q (w 0x4ac0d788b7119a 0x6be418879a8257 0x1a5a095c12b1a25 0x14f467b869f8ca2) (w 0x2832418c3d909fa 0x23f245cc3df07b6 0x1e2c3da88b90bc2 0x22e62df83db097a)) (q (w 0x2f7e1ef86750fb1 0x44c0e880250311 0x1584231800a804b 0x140c6838bf38aee) (w 0x2fce5f9857099eb 0x22dc0708b6d0689 0x26541a883190986 0x34143cd87930ea2))) (q (q (w 0x2fcc27b88f90282 0xe7c0d98cf5105e 0x151434d86970cfe 0x33e25f9c3db120a) (w 0x20bc0a081f701e6 0xf6c27b850311f2 0x33e6693857499eb 0x2c28e8cf50ac2)) (q (w 0x6b41bc86970a82 0x23d45f9884f0362 0x5e446689051062 0x23841ec812b1216) (w 0x20c632989e486f3 0x5e41bc83770362 0xcbc08f8cee86f3 0x191c45c866e865f)))) (q (q (q (w 0x6cc18183b1113e 0x151c47a83d106e6 0xafa181c9050a3a 0xc0c1eb83d105ba) (w 0x1e142614303920a 0xc641ed80f917be 0x25a418188b68763 0xf640bc8905065e)) (q (w 0xc0e095890b06f2 0x1332197c4a10ae9 0xc0c69548b98c96 0x62a181c17906f2) (w 0xb744ec43798a06 0x276648283d107ae 0x27625efc3dd09b5 0x2fce34a89d99a52))) (q (q (w 0x343634b846b0d29 0x21b44078561065d 0x70268cc1ed03f2 0xe1c07f83370e82) (w 0x34641a088b70632 0x151429e884f11ea 0x34c06e81910a3a 0x33d442741918d2e)) (q (w 0x1a5c47a851d0a8a 0x3434008819109fa 0x6464828bf311c2 0x1d063ec873d066d) (w 0x23d25f9c5030aed 0x33d627e83b18762 0x20bc67a8b770761 0x37c1a088b706f2)))))) (q (q (q (q (q (w 0x37606980dd01ae 0x19c21d8c31917a9 0x3740c84cf58a02 0x242c0bc88cd0606) (w 0x119426640dd8256 0x172c69b41918996 0x34364828d1c8607 0x35e06980d706f1)) (q (w 0xd4428e812f0049 0x1d4c3c2874b097a 0xd0445b83190fb2 0xf640d9811306ee) (w 0x140c1ef83db01ae 0xdde43683a90cee 0x132c26880df1a35 0xddc47a842b0a7e))) (q (q (w 0x35c0d643778a06 0x2c641ec40d786ee 0x35c0ef837901a6 0x1dbc21640d78a06) (w 0x140c67c8d0683bf 0x5e4466890f01ae 0x35e06e812b1216 0xdde3e087711461)) (q (w 0x178444f88fd1a6e 0x10ae1ed83dd0bce 0x22dc0708d1f11c1 0x265418c84c30d62) (w 0x23d426b87930ea6 0x19cc27b84fd11f2 0xf7c1ed83dd0856 0x2402215c54d0cee)))) (q (q (q (w 0x31e2215c42b1592 0x1e4c4ca8cf99572 0x13dc27e88f919d6 0x1cc3dd4d0787ba) (w 0x179c480889f1a6e 0xf746838673162a 0x20bc686842b07b6 0x374487817901ae)) (q (w 0x10ae466812b1216 0x342a3ddc14109bd 0x1eea683c3dd09ee 0xea41d847bb87ba) (w 0x23e42af886d1a17 0x1dd450787510f76 0x19dc1ef83190c8a 0x197c47c46458a9a))) (q (q (w 0x1eee68387bb0cda 0x23d426180e11a3d 0x1ac4470867309fa 0x22dc3dd8793132a) (w 0x16fc1ed854d0c8a 0x13f46868cf88c8b 0x1e4c4ca85bf0ce6 0x13f433946458c8a)) (q (w 0x33e629d84d08f77 0x16fc3228d070ce5 0x242c0bc88cd0856 0x20bc06e890f0256) (w 0x3e44c540d781ae 0x13f447c88f51a0a 0x13a206ec3db09ee 0x227a095c4e500ae))))) (q (q (q (q (w 0x105c27341798bce 0x13ec520882e882f 0x34dc3e08771135a 0x16fc1ed83dd113e) (w 0x23342ed89010bce 0x191632f866e8857 0x5ac277442b8856 0x341e3018598935b)) (q (w 0x20ba68cc05509d5 0x2b5268dc50301ba 0x26543a984c3062e 0x140c4178d050f26) (w 0x22dc33b83df07b6 0x346e47a88f91a36 0xf6c06e8b21116d 0x34143c98995121e))) (q (q (w 0x23d468d8503105e 0x130a06ec4fd11f2 0x2c5268dc3db01f2 0x3476466842b01ba) (w 0x81c11187db11f9 0x179c337864d0686 0x5041ed84c301c2 0x1e5c3df8303113e)) (q (w 0x1e4c4ca8d1b116e 0x20bc27e88f51a0a 0x17843394d1f8a06 0x100423386929a4b) (w 0x19d43a94d278c8e 0x180c30484009a53 0x120c252800e9a57 0x34e62b885770a2a)))) (q (q (q (w 0x4bc44f80790319 0x34145ef8303105e 0x31e43c2895513b6 0x79a5efcd1f0972) (w 0x1bc0c04d3d82ae 0x35062b08b069a7f 0x14ec29f800f035a 0x14742898bdf11ea)) (q (w 0x2f7e68f800d120a 0x347c5ef89051a71 0x27d25efc8f91202 0x34745ef4d1f8ea2) (w 0x10ae46680d70856 0xa2a5efc51d18f1 0x14640d84d1d80f2 0xe4419b4d398cfe))) (q (q (w 0x35162e9866a9a87 0x34525efc99517bd 0x34e43444d158856 0x3412344c0d7001a) (w 0x34161ed80f31316 0x320c2e68c9911f9 0x34f26a3c573092e 0x6c400783730156)) (q (w 0x21b46a385130a82 0x15344aa876f1a2e 0x130c4c687850f16 0x34e41ed890507ba) (w 0x213c682882f001a 0x3fc67788b69a0b 0x213c4828d0501c2 0x35c34488f51a26))))))))) (q (q (q (q (q (q (q (q (w 0x1a26466842b1216 0x345447089d90d35 0x2f8a344c6890a8a 0x5ac2b984ef08c6) (w 0x19fc28c81b30abe 0x1a5c00686470ca2 0x146648285450d36 0x276628a855f0359)) (q (w 0x2f8e0068d390d2d 0x5ac1b980ab03cd 0x15040d681b1001e 0x14644ec8be30a26) (w 0x1a2447c800d120a 0x194409540d781ae 0x2d4434d41ad8c8e 0x1a2618c87528a33))) (q (q (w 0x2e1a4ecc319066d 0x2d462e9866b1842 0x10ac48580d71789 0x3cc0e5884e81af) (w 0x31e4261851d01c2 0x18f2215c8f507b6 0x174c44f8d0f061e 0x2e1e676866b0b7e)) (q (w 0x26543b787b50fca 0x1f8c5c34be38f16 0x1e5c4aa87b30ede 0x13c447c8ceb0f26) (w 0x35c1ee8be30856 0x2f1435988e1119a 0x1f945ef8d308857 0x20bc68984ff1376)))) (q (q (q (w 0x1c45a8442b8856 0x2d460078d0c9377 0x243c30186930cfa 0x15dc252849f0d5e) (w 0x320a5c3c42b120a 0x30ac69b4bdf961e 0x30862e7866a97c7 0x19ac3f5877117bd)) (q (w 0x10ac5c388fd0b9a 0x2f7e33f8bc4970f 0x318c5ef8b351789 0x3c6914bc5920a) (w 0x18ec235848f17bf 0x144628889050c7a 0x178c4808be3113d 0x14425f1c5bf0baa))) (q (q (w 0x2e1c5f18567178a 0x26ec69a4511919a 0x14442ba84ab101e 0x180c62545118856) (w 0x127c4828b50901f 0x344a5a8c4611377 0x2c2c5ef45118a22 0x15d42a684d711f2)) (q (w 0x31e4297853b16a2 0x1f943f1899512aa 0x23844d0889f1842 0xf7428888fd0d66) (w 0x2e1c28e842b120a 0x21b40a584de8857 0xf74585856111f2 0x24145ef45118a9a))))) (q (q (q (q (w 0x23f4288857491fb 0x57c20b451196a2 0x2d460708188882f 0x72a5c3c57f0b35) (w 0x6942614bc58a8a 0x15642ae88fc97bf 0x1324328869297c7 0x320e22f846318f3)) (q (w 0x23e426b898919f9 0x23d4487884f156e 0xf7429d85410a86 0x33b62bb85750a9a) (w 0x24020bcc1790ce5 0x242a682c5db0606 0x242a676c42b19da 0x1442686c42b0ce2))) (q (q (w 0x21b42ba85770ab6 0x283c55b88f915f2 0x227c18187c10f7e 0x2c5448086730bce) (w 0x10ac48588cd07ba 0x265467e451199da 0x23d442783030f7a 0x146c480852f0a66)) (q (w 0x2334323864b0cba 0x3434215890b01ae 0x26ea181c5111376 0x26ea06bc0d70a36) (w 0x191c32580d70a62 0x1444181890f1a1a 0x1974682866c81af 0x1efc1aa823b1202)))) (q (q (q (w 0x137c3cd87970ea2 0x156c436814b0752 0x2f8c24188f911fa 0x23341ee80d70a9a) (w 0x35e288842b1216 0x5e2181c5e70ce5 0x1294215890b01ae 0x13dc06e40d78a22)) (q (w 0x10ac48580d7119a 0x3762f3866e81af 0x5e62548093018d 0x372215ca5f02fd) (w 0x121431a44a98cbe 0x9942f445118c7a 0x213e20e84e48bd3 0x9c2466c1150395))) (q (q (w 0x12cc27448fd8466 0x166c69685969203 0x35c4828a1c9377 0x2ca426d49059a26) (w 0x340a594c3dd0cd6 0x198455a4be38a9a 0x162428e8c0c99db 0x3416199875299fb)) (q (w 0x242a686cb7501ad 0x1322482cd0d120a 0x9441b04d0d8a7a 0x12c02689e09a1f) (w 0x198467a49e18cce 0x345632b83609a27 0xd0a547c667151d 0x281268bc2230212)))))) (q (q (q (q (q (w 0x443ce4d238446 0x34b648d800f0016 0x34c608481190f39 0x139c274841918e5) (w 0xc9c19f4c738cc6 0xbe44cf4d358446 0x93417d828a933f 0x1024134842c9a6f)) (q (w 0x19943644d3996de 0x34f627e866c8d93 0xd41ff84651351 0x180c6a3c5970b32) (w 0x176c32e8d3d0afe 0x352e01a822c9a93 0x16a42d682d50485 0x353e2bf88109a9b))) (q (q (w 0x354607681010d89 0x2c00780110f5d 0xdcc0d84d53907a 0x25540a084d88363) (w 0x355e0f48cfe9aab 0xd6c02781590161 0x1f8419b404f9526 0x6c60d881e28163)) (q (w 0x192c280810b0999 0x353e2ec8d4e8fc3 0x136a6acc64f0d29 0x1d444aa8353008a) (w 0x356e0a687ed0fc6 0x20946aeca0f19d5 0x27d420485030e9e 0x80c100865d1122)))) (q (q (q (w 0x1d3c50784d89abf 0x19aa6b0c9770296 0x35960be8d6397f2 0x10245b7898f09b9) (w 0x35a607089f09acf 0x4645b14d6b8306 0x35be55388869adb 0x223c03983ef18b5)) (q (w 0x16fc2ef85d71102 0x2b6e56d85ac98b7 0x222c62d88910812 0x2adc56285bf111a) (w 0x19841028201173a 0x2a845f74c5b825e 0x35c62df80e100e6 0x27043bd82c1017d))) (q (q (w 0x20141dc810d054e 0x7dc0fd8863108a 0x220205fc89303e2 0x2fc33782791ae2) (w 0xd04526833f06c2 0x2e6c33082df064a 0x316c5cd8d6f18b6 0x2dd441240bf9126)) (q (w 0x10242d640bf817e 0x13aa13cc2050402 0x4944714c5b82c2 0x35be357889491c7) (w 0x7fc6b8c3ef0b19 0x224c50e4d73840a 0x35de35988949aeb 0x2fe6ba8887017e))))) (q (q (q (q (w 0x225a47bc11911ed 0x4643bd4d798d5e 0x2fe40c14d7b8212 0x35f625580c497f3) (w 0x221a6bfc06d0305 0x6326c0c6b31aea 0x2d1450b49e193c2 0x57c0c682a700f2)) (q (w 0xf446bd8abb05ba 0x2d164498b3f07ae 0x221c3598c891129 0x180c6604b45968a) (w 0x171c44788910446 0x27d26c1c5bf0b9a 0x9e26c2c2030402 0x35cc4454d878b7e))) (q (q (w 0x179c2f08aeb111e 0x361c3de87b30b7e 0x19c4339865d1122 0xd0a575cb45111a) (w 0x4bc0c64b458cb2 0x19ac67883529b0f 0x362e10182011b13 0x361c393805d17dd)) (q (w 0x22043358d8b0fda 0x2bac44a80bf110a 0x1e46bd818a9b1b 0x34026c3c12f1b0e) (w 0x362c4424d8f92b2 0x361c5758895017e 0x26844434d879b1a 0x2bac6c188949b1b)))) (q (q (q (w 0x174c4404d919b0e 0x22546c38d911b27 0x443bd4aeb95d6 0x36460058d87801e) (w 0x347e3358d1f0fd9 0x20146bd80a11af9 0x17403882eb030e 0x218c3938bef1756)) (q (w 0x19ac097814b0fda 0x2fc44285d31b16 0x80c1008d1e900b 0x20144408d831b1a) (w 0x140c44a80bf110a 0x201657584f9111a 0x33a2575cd831b25 0x19ac3f6875116ae))) (q (q (w 0x1acc44380bf110a 0x26844404aeb95d6 0xe5c20483569a3f 0x2234448814107a2) (w 0x804337865f0cba 0x209405f88850406 0xd5e5758895100a 0x19cc3378d5f1119)) (q (w 0xd5e1ab8887156e 0x225405f88850b7e 0xd5c4424d5f95d6 0xd5e5758895017e) (w 0x22346bdc14106a5 0x9bc3908959156e 0x7fc101820100e6 0x201441280bf110a))))))) (q (q (q (q (q (q (w 0x357e6af8aeb112a 0x2dbc2048d5d0f81 0x223c448888d1abb 0x22042f285df156e) (w 0x2bac44a83571abe 0x22141008805104a 0x12a44464357817e 0x20161118d068953)) (q (w 0xffa575c22914b1 0x1e4c6754d5f88ce 0x2bec41286770ea6 0x2fc44282050406) (w 0x22442048357112e 0x35f655b888d1592 0x33a45d5839716e1 0x22043e187510e4e))) (q (q (w 0x35f42df85e704f2 0x2fc4428ac91122 0x221a05fcab7111a 0xd5c44b80bf0d62) (w 0x8141018752817f 0x22541ab8d789afb 0x7d40c140bf817e 0x35e62f0888e86af)) (q (w 0x360e2da848b0835 0x362e0ae8079030d 0x300a6c1cd831021 0x35f2601c1ff0402) (w 0xd4c4424d7d8cee 0x9e456488909b1b 0x1abc44a8d7d0f7a 0x80c1008d7a9b27)))) (q (q (q (w 0x35ec5ce88849af7 0x1abc44a8d7d0e96 0x19ca6becd930b7e 0x35f44128d958a02) (w 0x1abc44a8d930b7e 0x27746b94d7d9116 0x176c447889116de 0x364e2df82010bc2)) (q (w 0x35bc6be8d9795f6 0x28f44c88d7a9b33 0x264605f888303fe 0x2fc441873d14e1) (w 0x209410282031a5e 0x223a697cd7d1b32 0x35f633a88971932 0x2cd42a289d517a5))) (q (q (w 0x1ecc19c80ff108a 0x19ac3f687e50da2 0x34bc44b81ff0406 0x35f26ccc0bf1106) (w 0x35f6260851d0b9a 0x15142e689a9111d 0x36646be80ff108a 0x1f6433a8d2f112e)) (q (w 0x2fc44182050406 0x130407f88449afb 0x2fc441851d0a8a 0x35f66be88949b33) (w 0xf5c1e88373133d 0x36640e585d31102 0x1acc07088871126 0xce433580ff108a))))) (q (q (q (q (w 0x80c6be873d0fc6 0x220c697889703fe 0x223a6bec895017e 0x36663358b350b9a) (w 0x26543ec87e50cea 0x80c44a8d7d0f0a 0x35f66978897040a 0x21126cdc9cf1455)) (q (w 0x80c19c80ff13ca 0x367605f888303fe 0x26444128d971af9 0x19846c9866e9323) (w 0x26466be8991110a 0x35f64c887bb1115 0x133a6c9c5471089 0x151c0e28d978ca2))) (q (q (w 0x33d444541c5908a 0x7126cfc6611322 0x38407885fb07d2 0x1ecc19c8bd30b1a) (w 0x2dbc3e187bd0da2 0x17942ef888f1122 0x8140ff82030402 0x264444580bf1106)) (q (w 0x35f42df8d2f112e 0x3c46c9869a838b 0x364e2c583390bf6 0x9e444885d7111e) (w 0x1c844e187b313b6 0x7144408c030e46 0x220c10281ff0406 0x222c6978897017e)))) (q (q (q (w 0x20946be85bf1322 0x22e467a42799b3e 0x163407083e91173 0x1ef436887b30672) (w 0x20945b785010f86 0x177c0e2888f1122 0x7fc10182010bca 0x16fc05f8883040a)) (q (w 0x7164c8888b1afa 0xce4097805d16a1 0x1c9c368835317de 0x7fc10182010ea2) (w 0x22142df80bf1106 0x7144408d7d04f2 0x22464c8888b0a02 0x2644445864b19e9))) (q (q (w 0x36141ea888696a3 0x33a45d5839705d6 0x1cf43a189590e4a 0x2d4426680e10672) (w 0x22443dc858d07d2 0x8140ff82030a02 0x71444089911116 0x35f42df8279110a)) (q (w 0x364a0e2c0bf1106 0x35ec3a589c30f66 0x7fc10181c5104a 0x222c05f8883040a) (w 0x225c13c88851322 0x35e46be85bf1a5e 0x151c34b41c59afa 0x15842ad8d9084f3)))))) (q (q (q (q (q (w 0x14f42bb85711906 0x52c431889309fe 0x222c101820106a6 0x209469788971322) (w 0x14f434f8b7690c7 0x2694070869f89fe 0x7fc431874b1386 0x34bc44b89911116)) (q (w 0x218e41280bf1106 0x120e2b884830aed 0x1dec6868467001e 0x46c08586510cfa) (w 0x224c34f8ce30d2e 0x225234fc53d09fe 0x218c44281c51b02 0x218e33c87528ef7))) (q (q (w 0x28e05183bb03cd 0x22120e2c1c51aed 0x1cf44ac8d7b143a 0x133a448c77b1126) (w 0x271c0e8865117b2 0x3c442286971352 0x80c448833901c2 0x1dec05f888303fe)) (q (w 0x225c4c8888b0a7a 0x7160e288871a5e 0x35ca3bdc9c90981 0x71425448918ba2) (w 0x264664488248953 0x22324e4c9bd1115 0x220a5a8c1c50c8a 0x1b444c880bf14e2)))) (q (q (q (w 0x178444788910f72 0x22040e2888d16a2 0x71444689c90952 0x361a440cd770953) (w 0x224c2a28559004a 0x3642012c1c5111a 0x5846c648919126 0x22341018201025e)) (q (w 0x14640124991838a 0x211427485450aba 0x367407f86470ca2 0x714446869f1116) (w 0x2fc44181ff0672 0x121431140258406 0x2252242c6350c7a 0x924e4c4a90ba6))) (q (q (w 0x1745f787231386 0x1a843ec40258312 0x38419c89930e7a 0x80c10089c9004a) (w 0x2fc441820503fe 0x9668f8d75110a 0x960128881110d 0x19f44228c871789)) (q (w 0x222c6ce80ff0cfe 0x270c19c80e10d3e 0x940ad89910e96 0x71444681ff0406) (w 0x223427c80bf1106 0xd41ff4025838a 0x29c413c888a8313 0x2f4a100c0bf1106))))) (q (q (q (q (w 0x26a42fd888f0b9a 0x12a444a85450d36 0x151c27884ca840b 0x804070888b0ca2) (w 0x1ee4368833914e2 0x22340ff8203040a 0x220c0128825038a 0x129431e4201817e)) (q (w 0x187c15342058c12 0x127c31e863b0c16 0x221c63182051122 0x12a444a88930d66) (w 0x1f946cc867d0cfe 0x211407883391386 0x225401288250402 0x2fc44182030952))) (q (q (w 0x150428c402583fe 0x146661f85ac8403 0x224234fc4ab0ae9 0x15c458585410a62) (w 0x1a860e2888d09f2 0x222c25684f116ed 0x80c19c8a7101c2 0x220c0e2888d03fe)) (q (w 0x1a8441280bf817e 0x80e4e18d3a83ff 0x16fc254889503fe 0x80c05f41ff804a) (w 0x942df84a9112a 0x2fe2528576804b 0x15742ac82011121 0x7fc012882509f2)))) (q (q (q (w 0x960e2888d112e 0x9601284a91add 0x1ce20e2c905105d 0xf7c39941ff87be) (w 0x11361ef844c8407 0x712254c3df0af9 0x474698457d9a36 0x1cce2ee8d368d43)) (q (w 0x2fd229ac5350fad 0x17445e647398b82 0x209624f8caa8faf 0x16ea417c5c5186d) (w 0x345a2dbc5b70c92 0x17145d445bb8652 0x11462298450908b 0x220623284690399))) (q (q (w 0x2f22441c57b1419 0x26a2077c02501de 0x48c58e48858a8a 0x174c65945478a8e) (w 0x222e03989fc910f 0x1f7a446cd050985 0x1ecc447ca2b176e 0x173433587e5132a)) (q (w 0x224e450866a9123 0xda406486e90e8d 0x9b419c8335059a 0x1c9c3688a0b06a6) (w 0x9411d83190ea2 0x9b415683348e8f 0xc6439386d10e8e 0x1afc13647478476)))))))) (q (q (q (q (q (q (q (w 0x8ec2e28b6505ae 0x32436142d7908a 0x16341a9801f0dd2 0x270c3d989590672) (w 0x35c18c87230e42 0x1714107857b0692 0xce235fc0250476 0xc643688747002e)) (q (w 0x16323a3c34901ae 0x1d1e3a387b90846 0x16b439786bf04de 0xb5c2bd823b0b8a) (w 0x21142f6820f0632 0x17b43a342d7804a 0x17142d6826f108a 0x1f6235fc57b0476))) (q (q (w 0x281c25e4747889a 0xc2c31e484587de 0x2674338430b8c16 0x213244bc503112b) (w 0x3cc58f88a18a8a 0x24160708897105a 0x14e633e85390d2d 0x26a432380dd174d)) (q (w 0x193c2cc49918d2e 0x160432d4993966a 0x26462a289908b03 0x180424e87770f95) (w 0x16342c484550416 0x1dbc3da81f50fae 0x2ce4039878b1742 0x1e1e3c38b6e8eef)))) (q (q (q (w 0x232c473823b0982 0x1ddc4168b751912 0x21343428471120a 0x179c44e85bf1322) (w 0x287c2ed88eb0af6 0x14742f088e911ca 0x1ed469c858c8eef 0x1e143c589db0ede)) (q (w 0x2f2a4e4c57b1456 0x2f8428389fd8a82 0x162422a84730416 0x1ed43eb8a310b1a) (w 0x20b459c878b0ede 0x1ddc4e488e71912 0x213434288e10a3a 0x179c44e85bf1322))) (q (q (w 0x287c2ed88eb0af6 0x1dde2f088e911ca 0x1ed4503c9d50b11 0x32244168b390f16) (w 0x28362bd89c911ce 0x2f8420386150b51 0x1efc2c685890416 0x15ec34288e10f6a)) (q (w 0x29c43c58ad894e3 0x28342908527120a 0x21344728a1f0eee 0x179c44e85bf1322) (w 0x178447485db11d6 0x2416233869a8eef 0x10ba506c9bd11cd 0x15343b8856d092e))))) (q (q (q (q (w 0x5045b786cb0f82 0x29c603984090476 0x14f453889af1195 0x283447485bf09fa) (w 0x176c47585e10eee 0x283641685e7113a 0x2256280811d1129 0x1eec3bbc777141a)) (q (w 0x26544028ad8941b 0x239c2048ceb0f26 0x192432e865f11d6 0x1ddc5ce88cb0cde) (w 0x213450688e501e6 0x33aa402c82d1322 0x1cc204817f12d6 0x21340798a718282))) (q (q (w 0x232c402889d1322 0x28344728777173a 0x352456c4b1f905a 0x1cc0bf86f1132a) (w 0x232c0a08b1f11d6 0x213450688e501e6 0x201444e882d1322 0x239a402c777173a)) (q (w 0x20163bb88050c8a 0x16644c8c4650311 0x283630189810b2e 0x1dde3bb8afb1009) (w 0x2016204813509b5 0x15c258fc5e71739 0x25b40be4b518a0a 0x2d960a08aee92db)))) (q (q (q (w 0x100251fca3f0b55 0x16a22cac0350b2a 0x2ea62bd8b778812 0x306a5d5c14102fd) (w 0x182c34d4bb79262 0x2f2609a84d8978b 0x4b25e6c53f0aed 0x27fa5e9c00d000e)) (q (w 0x136426b8135081e 0x102426d49ff804a 0x2dbc62b835297b3 0x51c190835297c3) (w 0x1adc373810297df 0xaac10d4103804a 0x554084818a97eb 0x306e68484d89807))) (q (q (w 0x1f4a125c24b0505 0x206c007800b0022 0x51c0a68102986f 0x150c2b94c3f8282) (w 0x13c46864c83894a 0x12402684e6990f 0xea40a583549957 0x4ec2a884d89967)) (q (w 0x153c2a989aa8aa3 0xc6c4a84ce9804a 0x129c250800a92a3 0x4ec0f88180894f) (w 0x26601280989a13 0x21a561c0251585 0x945744087804a 0x1fbe01287ee95d3)))))) (q (q (q (q (q (w 0x1ada5d2c0251749 0x9400246b7804a 0x1aee01286ba800b 0x1af2362c0250d89) (w 0x9436146bd804a 0x1cbe012872e8d87 0x1caa398c0250e61 0x94369472b804a)) (q (w 0xa6601282988da7 0x30b24d5c0251355 0x9439a4c2d804a 0x14b6012852c8e6b) (w 0x3332083c025020d 0x940584ccd804a 0x960128d508163 0x345e41f84f51251))) (q (q (w 0x345c27985011069 0x1e4127828a9a2f 0x347e58f882a9a37 0x34be361871d0489) (w 0x90a4e9c5dd13a5 0x20aa121c6c30e3a 0x17642da4d31973a 0x229269bc57f04a2)) (q (w 0xa9a6a4c921041e 0x194c33f83610492 0x6cc0e74d518c8e 0x260048031005a) (w 0x33520d9c6c30e25 0x5044b641cf8af6 0x35ce36284389adf 0xce2482c4651209)))) (q (q (q (w 0xa41424d75841e 0x3c44294d778516 0x13e42bb4d7981f2 0x35f616281d09af7) (w 0x16226c0ca3b0b6d 0x5845474ae795ce 0x31cc20e84e6951f 0x154c20284d689cf)) (q (w 0x102c012844c9b0b 0x1aec3754d878812 0x7c409d896c8dd7 0x364606481029b1b) (w 0x35ca6c9c3871a65 0x19946874d9987d6 0xc640a083509a1f 0x155c09d84d89b3b))) (q (q (w 0x368618788ac9b3f 0x17cc2fc869516b5 0x2b246d1c94116b7 0x17cc2fc86949b4b) (w 0x165c0c485989b4f 0x17dc2f984410313 0x36ae11985b49b53 0x106a69bc6651a6d)) (q (w 0x83c1394dad809a 0x33ec32c8b469b5f 0x2d1e08e8cb50682 0x36c62da80590b65) (w 0x26b26d9c207067d 0x8ec5f049ad8832 0x25a44f8831711b6 0x8ac5db8221115a))))) (q (q (q (q (w 0xd1c22384410896 0x5841e04db58232 0x4bc6da8c3102b6 0xa8c5978119030e) (w 0x112c2238441054a 0x17043c488ac9b6b 0x36de15282a30b92 0x2ab46dcc9951a75)) (q (w 0x47408a891b10ba 0x140c6d14dbb81c2 0x63c13e822e9b7b 0x2edc2e08dbb068e) (w 0x112c2238441053e 0x24e46d389451b6a 0x1d7a13ecdbd1b4a 0x32d40c5834101b2))) (q (q (w 0x16fc6db859881b3 0x17cc13e80d91b76 0x369c4a28db50bee 0x3666d289391b7a) (w 0x193419f827f15e5 0x36d414f86730ce2 0x9f66de8da51272 0x9fe3358bb304e1)) (q (w 0x36613e80d91281 0x9f60c680d1031d 0x282c2e0c74904e1 0x17414088ad0476) (w 0xd42140c5bf05d6 0x170618c823b0b82 0x9f43af81570781 0xa8c1a48281031a)))) (q (q (q (w 0x369449c8397054a 0x250433980d9118a 0x26bc46d427d96b6 0x9f65ad894104fa) (w 0x2c641ac86711b45 0x350c4a2435984fa 0x384089885d1b4e 0x1d2c4e18281031e)) (q (w 0x2c64097831906a2 0x24c4019859e8503 0x174103820f031e 0x25042e485c104da) (w 0x1d3439282810ce6 0xc3c456823b06a2 0x4bc1ac88db0632 0x17cc175827d1632))) (q (q (w 0x23146d28939072e 0x8ec50540d981b2 0x3666de80d884fb 0x3162140c23b14b5) (w 0x25a456e43598476 0xd3c13e8317118a 0x8ec138872112b2 0x246a2e0c8ad053e)) (q (w 0x2aa41f78c31137a 0x1c843d989551106 0x231410782730e46 0x236c1da8c4f10f6) (w 0x111c220829f0b82 0x1b42c183970896 0xc4c1878c37115a 0x112c06c8d5305d6))))))) (q (q (q (q (q (q (w 0x369449c8441088e 0x368206ccb5b1282 0x369449c80d90b8a 0x19cc27e8da881b3) (w 0x250406c89310bc2 0x7bc0c040d996b6 0x111e07c817e8883 0x2dda2e0c6f702fd)) (q (w 0x8ec138475f8c86 0xe9415b82d690bb 0x270c18c827d066a 0x162c39089db12b2) (w 0x15ec10787230f66 0x3641e842d78b8a 0xd74661835e81b3 0x25161f789c890f7))) (q (q (w 0x1d1452dc6f51aad 0x2bce039817e95bb 0x9b25adc07304e5 0x1cc13f4bb385ae) (w 0x330e01983fe84ff 0x350e2cc8d4b0b2d 0x15c26a5c113030d 0x1545764d578a96)) (q (w 0x36435988ee95db 0x369625586329b43 0x369e02b80530779 0xc542f985f51b49) (w 0x36a606c82a3053e 0x176c6dac6b31281 0x36de06c88ef1b52 0x40c29085270ef1)))) (q (q (q (w 0x9a44fa4dbb8d7a 0x36fe29f85729b7b 0xa8c49887890b31 0xa962fb85f3054a) (w 0x1e263f1895519d5 0x25042efc5df1405 0x321a6dbcdb71b42 0x12b467b4c87895a)) (q (w 0x5640c64dc18a7a 0x37160ac835a9b87 0x198419280db06c1 0x36845ce894081b7) (w 0xfbc4d184289b8f 0x367446282a50b86 0x1e6c3cb87510ede 0x371c46d839f19d6))) (q (q (w 0x246c41e89270812 0x17d427e850309ee 0x250406c88ef0be6 0x19cc6db89391b42) (w 0x2eca152cda11282 0x2ece2e2823b041e 0x2e9618d831d1749 0x220a6d4c2a51b51)) (q (w 0x53426d4dc787de 0x2fa41a74dc98822 0x372e3a889db17d3 0x231426b8a9b1b8d) (w 0x1024562891b01b6 0x4ec4a74dcd924e 0x2ae44e44dcf83e2 0x2b142a6891b07de))))) (q (q (q (q (w 0x2ae626986611b9a 0x1d442818c6f0319 0x17403987c3107a 0x8ec1cf8c3316de) (w 0x23bc1758ab911b6 0x24c431888ad0b7e 0x36a406c84090bc2 0x249a318cdb71272)) (q (w 0x179c3188ab9956e 0x193419f46319b52 0x23bc3188db498df 0x16468c463181b2) (w 0x36a64aa89489a33 0x9ee318827b0549 0x24c46e38a4b1429 0x24e417585bf0bc2))) (q (q (w 0x250431882331b6e 0xa9613d88ad1b42 0x324a50ac5cb1391 0xa9446283251912) (w 0x112c2fc8cf51236 0x1984130800d0bee 0x18c4151827b04be 0x97e6d089411b6e)) (q (w 0x1c844ed8b6f1571 0x24c412f883d1546 0x24e417585bf0bc2 0x22b46d089410466) (w 0x369413d8db70c62 0xa7c06c827b062a 0x3662f982a30bea 0x18d212fc409152d)))) (q (q (q (w 0x9ee06c85f30bea 0xa7e6a686c30e39 0xf5a151c5e704f5 0x3e45d142a581b2) (w 0x16245248428862b 0xa8e15188ac8897 0x371c11980db1189 0x1db439387b304e2)) (q (w 0x246c1f784290ee6 0x30cc46d8661158a 0x12ac40d807105ea 0x23bc2df89270812) (w 0x176c49c82a3054a 0x125c13d85e11262 0x3642f985f50c72 0x83c19a40d9956e))) (q (q (w 0x9ee029841c81b7 0x2e8a06cc0d91b45 0xa9607c82a387de 0x17ce1f7851f0979) (w 0x17d610582f304e5 0x17de10883f70b19 0x10c22fcc5530871 0x8e435e463180e6)) (q (w 0x4fc362481b8e56 0x15c20d483d826a 0xe841cc872e915b 0x23162a2869a8733) (w 0x18e2090c1211501 0x1f46a548db8956 0x246e0a686bc91df 0x249e11982070505)))))) (q (q (q (q (q (w 0x5fa498c20b0e5d 0x9c249cc05f027e 0x10c6c84941808a 0x1f8c4aa8c1b09ae) (w 0x982524c1c50cd6 0x143a525c05105c2 0x302c25e436f86de 0x1b843ec450f87ea)) (q (w 0x302214bc5f1052e 0x103c5fb46e18a8a 0x158465649ff93fe 0x36429c8b51138e) (w 0xa5c4ff87789503 0x276c4aa80050d7a 0x1ca43d0852a93ff 0x1e860398ca88e53))) (q (q (w 0x1b1426d805f1281 0x17bc14b4941907a 0x309c284852c852f 0xfbc515840b08a2) (w 0x1f943d989950fae 0x11e407b87eb0ee2 0x1b142f984388a5b 0x2ae61fa84bc952f)) (q (w 0x2fde33582a30fc9 0x14b42288c27152d 0x1ecc4ca87d707de 0x11e43f587710fca) (w 0x23f2228c0e701ee 0x2f441da835b05d6 0x14b646f88f310fe 0x23f613885a70d59)))) (q (q (q (w 0x23f41578db30e71 0x2e9a47ec3170f9a 0xc4c5e84a978b06 0x237c479881f10fe) (w 0xdb447e806d152e 0x142c28f87d90646 0x1acc19884c10a3a 0x4d43fa87ed0e4e)) (q (w 0x255426b8c1b0276 0x1ecc2bd850f0fc6 0xdb633587e5132a 0x142c2c68a550fb1) (w 0x1f943d987e30976 0xdbc19148fd81c2 0x19e43ec436f8c82 0xcc447e836f14ab))) (q (q (w 0x27fc1b6866b0fc6 0x17dc287883d0d86 0x26543f183310af6 0x4d433587e50f66) (w 0xd8a1b6cc1b027e 0x23cc43f8665076a 0x91a1b7c93d11be 0x23f613782730596)) (q (w 0x23f44ffc2071679 0x4d407b86bb0e2e 0x4fc1b68bf702ee 0x19ac3f687271836) (w 0x14cc2a18bca86db 0x2cf6357852a952f 0x19ac3f587710f41 0x302e02f817e8f43))))) (q (q (q (q (w 0x9ba649c6af1285 0x17c26d8ca9808a 0x5dc47e4cad827e 0x114435d84db0e2e) (w 0x25543f68727195a 0x27fc07380f70fc6 0x19ac1b687a117ee 0x27c4370884a86db)) (q (w 0x1b8c3cf8b3c8f43 0x130c4ff858c9a97 0x1ecc4ca83db07be 0xb342878ce887bf) (w 0x190c18f82710416 0x356c02f8cad06aa 0x1c9c3a884510472 0x1f943d989950fda))) (q (q (w 0x50426c8ceb17ee 0x17e33587e312aa 0x17c228c3ef184d 0x1f943d983df06da) (w 0x1a5c458405f8cd6 0x2e6467781c686db 0xf7e06c8583068e 0x2fdc07080f3108e)) (q (w 0x17e02f86b3113a 0xc8a4ffc54516a1 0x1f64148c21b0522 0x1c5c389850b11fa) (w 0x11340398405199a 0x50441e86bb0d86 0x135c1ee813f026a 0xfc4191c45712aa)))) (q (q (q (w 0x1fb4393840911da 0x255426b84c10662 0x1f944ca84c30fc6 0x9ca6d0cc1b0cd6) (w 0x6c0108bf10792 0x1414b83229b47 0xf7409f81350282 0x368c191c95509ae)) (q (w 0x13042618da10812 0x1fb439386f70662 0x255426b87e5132a 0x368660d866b0fc6) (w 0x23f26d1c51d1351 0xd1c1038da58812 0x1aec38b87ed0e4e 0x1f8c4aa84d707ba))) (q (q (w 0xa3c1234db38cd6 0x23f45fa821b04e2 0x3dc0bb8db2848f 0x50402f8da101c2) (w 0x368660d813f026a 0x846d9cb5904e5 0x36a43f14db58036 0x36d41914da98cd6)) (q (w 0x1fb439383311b52 0x130426187e31836 0x36d633587e5132a 0x255426b84090645) (w 0x237c5c5887e8647 0x2dc5d683d29b6f 0xa3c193809f1306 0x86c15983450552)))))))))) (q (q (q (w 0x1b7c198820717ea 0x3644f888690fda 0x91c20786dd1b66 0x1aec38b86c30e26) (w 0xcc43f6872707ba 0x19ac3f1895509ae 0x38407b817502ee 0x4fc09d8da11b6a)) (q (w 0x17c60d8141026a 0x303c23a8438813f 0xf6c41e8005052e 0x2de26a81350282) (w 0x339c49c845707e2 0x1f8c3f587710986 0x13043f686f70662 0x27c33587e5132a))) (w 0x19ac3f686f715e6 0x51f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,66498963696980992978034821),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(17,130868728892618215167950853),(18,15089819494550180372486),(35,124824173590529663033212935),(39,7600914342913118437519),(47,448185073570311969668955021337),(67,3166850113202627131669033295454382120826470417),(76,389300641935207681905832873525591345864708),(77,1544803397369626653),(79,3671532122687995624002882143330329),(81,67102135285160252923846791),(88,51177427936563469212387987540404125700),(91,309073252166776763560103625905461584441718661556781060),(95,14765719757),(103,15975105562108967944211),(107,1491011),(108,235),(109,11363649245956354228265),(110,16712122537),(119,14942159953224739758086),(129,163423802254450952530827460612),(131,207993875794555023565875363844),(144,8449599696438547423365),(149,9076798002144061571207),(188,923334691171475592),(196,8707908163813708038348),(200,972894631594926228),(210,1535760461839351828),(214,1130525566757953671),(215,1544768760739938326),(216,549711270947250233615007760526),(217,1319590975911280644),(220,310363441660972703317831638025889200144406),(226,548888),(228,67405731727066671241920652),(231,3837386693624247648276),(239,1914087020935282696),(255,222108194734179),(256,16980312269),(257,218259904036963),(258,139103791849648),(267,10773132750418941878276),(268,10773348923201055662084),(269,10773348927599370608644),(275,99517413433477),(289,163424407381515613988601249796),(290,10847144907794660253702),(291,3300910509964962717898521519793856967237222404),(293,6494042136800291520647),(303,31133049971387232856285209),(316,139104999874717),(317,126457663250575),(318,11437445230550093045801),(319,4464580466589988864025),(320,93695551328666361425813529),(327,3671532122687995592476582287187988),(328,8194816467083355486296141260275716),(332,1806001728584532012),(335,487301631484059930168359232224634370834436),(337,229254953082900),(338,1878056575655387161),(343,1639378441399271473),(349,128452353101016640017170444),(351,1139539363350585518),(363,10957829906074121445417),(367,1107986125795221654),(370,1108016912255041711),(379,11216408561937858002960),(382,1053948428160475281),(384,936844940431990924),(385,16711876777),(387,9261373529272213880982),(389,1139538263033618577),(394,1878047778421514265),(401,37728311665467396004192060167215103774492339658756),(407,122060287893649),(427,10330307299411780313096),(428,255034388472318876668064350216),(429,104465886920854),(433,1107989974220185750),(438,1126020864396984360),(439,623976489227750945065361915934),(440,126035017979635242799349786),(443,13245217146973293191193),(444,136899466543252),(460,1819512527936544812),(461,11437445232199360462895),(462,11437373174605322534943),(472,11437260579116945760281),(475,972895730300870806),(478,67102467358087024028598414),(479,616563055420211393316076634262),(492,80273342496835),(495,7121258456353955020901),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(511,116561924366468),(512,125358017388676),(521,12027736550504854511622),(523,8191327264457945718919),(525,117661570228358),(526,126457663250566),(527,1121522765616701574),(533,1535741218305245192),(540,15053020595190753755202),(542,112709740839044),(544,10330316306611169271816),(545,113809252466820),(547,10330559516384411435016),(548,120406322233476),(549,32644834507279763107266628),(550,224307217989731),(552,1603340298196131925),(571,13208337187768711651407),(577,14765719759),(578,1062977070844739758),(593,932341890560434316),(595,1053962173599064197),(596,213861857525859),(603,981902380739747986),(607,28413151353713249686683668),(610,1932094823381630996),(625,14966907031),(627,67103352950438941372235908),(630,11363464594523139842073),(647,107606942200102012205047885),(648,129757943029936),(652,7261652348774667755353967336112166),(662,49186547382681499841620859309154091016),(666,139102919524565),(668,16980336797),(675,139102516584605),(680,1540281106178498585),(702,186922681524277),(704,9224480048822248685746),(714,128106796458149),(731,1071984270166769830),(733,1031423831812808851),(736,1950072384023330824),(751,16711999657),(756,1117020816129425449),(761,1531292599561445461),(762,89464348029149190027550728),(763,107598235323386772274356229),(764,123314344738327250707513410),(766,13134644787616005505101),(768,1639378441399271468),(776,1135037413527748780),(780,1648378493358686254),(785,131407076245678),(792,12101532530699741241369),(802,16712007895),(833,138555311210687),(835,22885113957),(836,1878068121399910453),(844,1396220891536703510),(847,14899937425),(848,815235655193903188),(859,1751936540138848260),(860,1396146123605008409),(861,1769950938648330244),(862,1787965337157812228),(863,886454532439467932373360123940),(864,15384809751750262292499),(865,1823994134176776196),(866,1842008532686258180),(867,229254349103172),(868,9224412492627606724791),(869,3800452665381587591190),(870,3514653),(871,15827531609519291531283),(872,3547445),(873,1751958533056086060),(874,1873515038850056200),(879,3547409),(880,1139510222534189204),(881,14352044320389790793794),(882,14499618272979467206722),(884,13208337187768711176199),(885,163424406791147737239764647940),(890,3514649),(891,3547417),(894,3416349),(895,227806659411204209047674978316),(896,9297848145814540156980),(897,3547421),(898,6678478045741919027240),(899,3514655),(900,3547423),(904,3252517),(906,3350821),(908,3252519),(909,3285287),(911,3350823),(914,3481897),(915,3547433),(916,307041169708493860410606764060),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(921,127005338443912),(922,32038895664264827462058000),(924,544994935452770340),(925,8634116662475879710870),(927,2531609),(928,4501446939737518915604),(931,15238848140609112014898),(932,2548009),(936,3547447),(937,229256362475570),(941,3350845),(943,13208364209916567281715),(945,3547457),(946,3219821),(947,3252551),(948,15053002578593220976646),(951,3481929),(952,3514697),(954,237502699683890),(955,1139547607808778304),(956,14610298737421724516418),(957,169880721203220),(958,80273342496875),(959,756685010740740136),(961,1026900988382969956),(963,1535784104560877606),(964,1697904892972556313),(966,3514709),(968,130857454657712),(970,76473819410093227761827990),(972,257522661221262928768196198422),(974,954843394345042004),(976,9334867742999473209372),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,684627416702812184),(985,3416421),(986,3481957),(989,16712007893),(991,3481959),(994,1747464832456163372),(995,810728206269186100),(1001,657604719426961424),(1003,12101519022650443505689),(1004,227057339220018),(1005,3800484190580992409622),(1006,881506399244266231986032812052),(1007,107598382910851808959569961),(1008,9187591054926460166291),(1011,138551350992960),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1017,9150409303414520447096),(1018,3383679),(1019,8560329705973257527462),(1020,4501501001627026833430),(1026,1540287703248216083),(1031,16980418747),(1032,8560329705973257527465),(1037,17613609726801645310645872814238875652),(1042,1053962173599252617),(1047,31133566403654604560826376),(1048,16980009117),(1054,15089828501747556081668),(1058,3837377681477190942728),(1063,609136020754362200886062203014),(1064,125906229469332),(1070,89464348038150891925479432),(1073,229254751805490),(1079,711649014467035166),(1085,74357424264358147099312296),(1088,112713163579546),(1089,107598235332395619655786537),(1090,16980418717),(1091,126455112474729),(1092,1396163716932083743),(1093,83572547723273),(1094,1032544755960121346228140548133),(1095,7221379694595104197815075921633321),(1096,76469022657601429184094249),(1097,4464580473187864035348),(1098,136903493329049),(1099,136901345616020),(1104,1139532214645030940),(1110,117661570228375),(1116,9187451443338011680916),(1122,16980476061),(1126,990891434361176217),(1127,1035926876180766772),(1133,130857722839185),(1137,959366238378991749),(1143,761194658957279365),(1147,824258248953766021),(1149,1026937271394050132),(1150,6004321182859828938078344638955526),(1151,122060556402895),(1152,9076798003793396162710),(1153,1026919679208005684),(1154,16980222149),(1155,1135032458745421929),(1156,26296424243129542303277076),(1158,1116972980930379896),(1160,128655813959825),(1165,119989097627488584571437060),(1171,792726452276879397),(1176,122105418945716624359235621),(1180,10330568516986596392967),(1184,556758782783325891885285063127003167866884),(1186,31435871794173688448458793),(1188,188023401332823),(1189,16712122473),(1190,1265563178176659478),(1191,28412966809682178847457288),(1192,11363577188362718978073),(1193,11363577188362450542617),(1194,3383639),(1195,1544791851490902024),(1196,3383607),(1197,2547993),(1198,1265545583842967574),(1199,18740379584583234373206036),(1200,3136194219649335025689),(1201,3456759802112509794809503356636015011421011972),(1202,1071984270166614182),(1203,10330568524683647590420),(1204,12148162693),(1205,2810137),(1206,3468379716618840883220),(1207,3468379716618840883217),(1208,1004414879169675294),(1209,9335115471769868869780),(1210,1396149973036736534),(1211,11437373172956055117855),(1212,1540278906014588959),(1213,945894392933638166542572634174),(1214,1067452076055625780),(1215,1067469668241670228),(1216,139104932896988),(1217,1053948428495978655),(1218,13208364209916567396422),(1219,990909030104211609),(1220,2810197),(1221,188571948974100),(1222,3468379745758919294996),(1223,2941271),(1224,121510263562405),(1225,1139540463667945636),(1226,3416405),(1227,8597047495454515265576),(1228,1139538264443338948),(1229,968378385771675798),(1230,16577372308),(1231,1053948428160475305),(1232,1581225),(1233,130857723297873),(1234,1387138925356941332),(1235,9150274193224595308596),(1236,16980418780),(1237,262470492037476332793191841836),(1238,74357461301979076927676551),(1239,16711876791),(1240,12147990675),(1241,14295670931),(1242,12953567401),(1243,16980590685),(1244,3088693),(1245,70126147164355531113824388),(1246,16711868629),(1247,9335025395928627650708),(1248,1053947328648847525),(1249,3416373),(1250,16980345037),(1251,16980222109),(1252,257522661737870855769774653481),(1253,3136252766445698842644),(1254,3136252767545411797012),(1255,2924885),(1256,31435797993682745161973780),(1257,1071983718196240553),(1258,16980344941),(1259,207264116547604),(1260,1387141674270367764),(1261,3383655),(1262,2941285),(1263,1139541563179573456),(1264,7969961814377993781383),(1265,1139532766012637389),(1266,16980590749),(1267,1139532211960381464),(1268,1139538263033618601),(1269,16980566236),(1270,968358042658701342),(1271,968374537145335958),(1272,12282405012),(1273,136904768807128),(1274,1396151622304153638),(1275,1107991623487602863),(1276,12953444519),(1277,9076816018191838306482),(1278,9335047916675275423808),(1279,76473708675602634486554776),(1280,125906363785389),(1281,16712007911),(1282,100617461989524),(1283,107603732989052392986918980),(1284,1139531116677685405),(1285,1396149973036736550),(1286,9335174025162966974676),(1287,3514711),(1288,1400652473018236948),(1289,100617461932179),(1290,31133566511758590756814889),(1291,125356876406952),(1292,100617461932165),(1293,1396151622304178214),(1294,15705055415),(1295,1026926273861558336),(1296,130857454665901),(1297,136904768676053),(1298,1400671166997774358),(1299,1544764912113598486),(1300,1950076232515354632),(1301,186923755470933),(1302,810733700538114069),(1303,76171108339870595208839340),(1304,12101519014403300991001),(1305,8191210155471250104470),(1306,1026919676791791668),(1307,1026920776303419446),(1308,12282405028),(1309,8634116660276118233255),(1310,11363577185613537116185),(1311,886458763938104537795170590758),(1312,12101532525202183102489),(1313,75566055071195379098968221),(1314,1261083214357930004),(1315,1391629878721413128),(1316,2454429081982990209009982887862276),(1317,126455112851599),(1318,12282404997),(1319,11363577184513824161817),(1320,1481701871268839432),(1321,180875367579668),(1322,227055728549938),(1323,92368640614409),(1324,9335097462319832473764),(1325,15827545123067422515222),(1326,2398324448454548594696),(1327,2793753),(1328,2810165),(1329,257506036793998641153001570312),(1330,154487222747158),(1331,3210048751038095368212),(1332,3210048751039303434262),(1333,12953510047),(1334,15975263202941212065817),(1335,3394583733124747935764),(1336,3800421122591070298132),(1337,574472489769213077312093102117),(1338,1126004372998119578),(1339,6715326459403781218327),(1340,8560320698775009263749),(1341,10330415389651463372805),(1342,10920927384338228887560),(1343,936843839980814476),(1344,42041865949037972733940920228106141736),(1345,999903581552361495),(1346,10920927384338228887577),(1347,954848893111279751),(1348,2941225),(1349,990912325216346260),(1350,15975159621249294188566),(1351,8191327264458348617881),(1352,1108009767241474203),(1353,113260906021007),(1354,188026622500934),(1355,995408780232728640),(1356,118211795779732),(1357,2924887),(1358,9335106468967116873896),(1359,3210048751039303434271),(1360,1337586683192967176),(1361,10920940892388331929625),(1362,1026918033095172228),(1363,1053948428496068789),(1364,1540287703248265241),(1365,6715317451105014849557),(1366,1531292598487195668),(1367,1531292598487195673),(1368,1139547610292093109),(1369,7822122132367738052740),(1370,16712122597),(1371,2040023),(1372,1531279404817883213),(1373,139100369068205),(1374,70730609925541309285965983),(1375,12953567377),(1376,1581229),(1377,2150128559605231334346751075393563),(1378,16712122581),(1379,16712122599),(1380,2040039),(1381,1121523316177813670),(1382,1076465326785740958),(1383,9076770979996205965510),(1384,1108005919353659590),(1385,186923755413524),(1386,12148162581),(1387,1531323391054356548),(1388,12544812896396356616212),(1389,31435871780660139646042134),(1390,11400326545377130127382),(1391,8412706181899628028052),(1392,12544812889799286751252),(1393,1107994922022486151),(1394,9150409318807683252344),(1395,32644834507279762436161544),(1396,33551491928950896100589612),(1397,9335097462319832539309),(1398,118758464233607),(1399,3800443658184345960468),(1400,16712122521),(1401,1261030437330010132),(1402,99517748977817),(1403,972877037260972165),(1404,1909574075458969631),(1405,16712007833),(1406,15705055391),(1407,2924825),(1408,12581165904211053658180),(1409,16980590701),(1410,1121524412534521910),(1411,14899937487),(1412,118761685909663),(1413,14497276111),(1414,120411020517533),(1415,14765719633),(1416,1135024764445753439),(1417,1107986125592780823),(1418,16711999704),(1419,16711999641),(1420,118757524684933),(1421,128655813763217),(1422,139102986346644),(1423,16711606441),(1424,1531362973674283076),(1425,107603732813436196976631876),(1426,9076843046387409543207),(1427,138548666638360),(1428,544992735355494422),(1429,8412706189046654935188),(1430,1108007568553975958),(1431,12147826821),(1432,990894733030301844),(1433,8523251546600475107475),(1434,16980590821),(1435,138552693170260),(1436,12544240884268098887705),(1437,138550679904310),(1438,12839478861990090866716),(1439,139101174407316),(1440,841874186793285181288087486549),(1441,9076843046387410083975),(1442,116010624778388),(1443,118761551470745),(1444,3468402264857574031380),(1445,15235195044),(1446,124806717800596),(1447,968391031027835033),(1448,9150584980637855940760),(1449,1040457422433992870),(1450,12101532530699741241361),(1451,1581119),(1452,1581105),(1453,10920940892388331913241),(1454,31435871731106798842986518),(1455,8191210148874180280465),(1456,136352327770232),(1457,1031423832416747653),(1458,31133234447846164322787348),(1459,1040435979809628310),(1460,3837305611787383767048),(1461,999899734335545494),(1462,990882638268104837),(1463,1612345298226176038),(1464,12953567281),(1465,1053948427489345695),(1466,16711606425),(1467,13208364209916567371863),(1468,138550545686580),(1469,14765719647),(1470,1531292598487392285),(1471,136352395354232),(1472,136351723749440),(1473,9076870068535266418886),(1474,7969952822021810364549),(1475,1044962122512498852),(1476,1112507869511753861),(1477,869295344537821334),(1478,972878135497531540),(1479,9297978755151536250903),(1480,1130533264211607716),(1481,9335115476717939490980),(1482,8486322015906839584791),(1483,1135032458745126981),(1484,125355601207437),(1485,1121500773102297238),(1486,16712007863),(1487,1265562078530797588),(1488,27808430103891370167140360),(1489,229253879201812),(1490,2150190453584401461496005454520324),(1491,1139536064815734952),(1492,13208364209916567396439),(1493,10330568524683177787400),(1495,1396149973036482579),(1496,1396149973036507155),(1497,3800484172986658979881),(1498,186926976639044),(1499,1026940575633997924),(1500,229254349103124),(1501,154487558414356),(1502,27808430045344025523986452),(1503,16980345019),(1504,108202698242201285109932073),(1505,108202698242202934377373737),(1506,16980345005),(1507,8117540287063797440645),(1508,1540282755445891091),(1509,981897982156210240),(1510,118761551691933),(1511,11437229051169969717255),(1512,106115154444447),(1513,954862087519248519),(1514,11437260579116744433689),(1515,12953452607),(1516,188023401275414),(1517,8412706206641659748509),(1518,9150553421901131186296),(1519,3136252770294190981140),(1520,31133566489222998084861974),(1521,14764728401),(1522,10921215642751927107592),(1523,1603340298196131876),(1524,886458763716739087169086742566),(1525,9298127387684947132540),(1526,11437229051170506792998),(1527,1396163716931960851),(1528,10330559509787811454981),(1529,136903963312281),(1530,10773348927599706152964),(1531,544992736295165972),(1532,1697874653382606856),(1533,4464580457792821968904),(1534,1396170314471628822),(1535,1639378441399312433),(1536,13134568226422474448964),(1537,972895729159970963),(1538,13134550210374026240036),(1539,16980345011),(1540,1139531664151838868),(1541,10330361342607443001351),(1542,139104999932013),(1543,12101532530699875459097),(1544,108312969494662),(1545,1261030437799796756),(1546,1139546510713069736),(1547,89464347758918367367462917),(1548,8412417914134711181333),(1549,544992735825420310),(1550,76170185763930494244798588),(1551,257506036793989633953746812936),(1552,206716307021865),(1553,74356870862035935812698271),(1554,13134824933800324931652),(1555,1603340298196131908),(1556,11437229051169768464409),(1557,24093073512),(1558,14905446628855839596585),(1559,9076843046387410460847),(1560,981902380337037398),(1561,31133566412661804285370376),(1562,1265568675265019912),(1563,981897982155816976),(1564,117110270763165),(1565,89464348038150891455676424),(1566,9335183041156771053688),(1567,215421516141055859897210675204),(1568,2029313002488157380616),(1569,76473634942679432057028806),(1570,9150661547879103561848),(1571,9335169513865214140536),(1572,8412688192243149996164),(1573,16980476091),(1574,1607802660835196936),(1575,1026921332502528168),(1576,1139548160383205550),(1577,8634103167071704154309),(1578,579424855201029313284707827860),(1579,2941239),(1580,18740379517029239962648584),(1581,74356907868128918665355417),(1582,1878059875465732164),(1583,116561185243190),(1584,3136252754899148898312),(1585,128655813984433),(1586,125357278396470),(1587,609136625549340423124380074134),(1588,15385071003414905503812),(1589,1581201),(1590,609136625549358428175966994566),(1591,16577372324),(1592,767589927709886204974876516390),(1593,8523395679932774531204),(1594,117110136520861),(1595,7895918079571503816727),(1596,9335115471769868869828),(1597,130307430326404),(1598,1477290084553752584),(1599,196269000269892),(1600,99517748903973),(1601,14899847325),(1602,936845489248256133),(1603,139102651064516),(1604,16711868569),(1605,62871669684270893469147278),(1606,1139548161255579816),(1607,1121488676460085288),(1608,7121258456353350819880),(1609,16912425067),(1610,106115154378792),(1611,1139529467276329108),(1612,139105000005852),(1613,524940984517692547101650657412),(1614,534854176681308411147693768848),(1615,1121524411594997800),(1616,130307766059224),(1617,138549739921448),(1618,136900472651816),(1619,12101532542245754421256),(1620,89464347894028006462652423),(1621,999917878961578119),(1622,846840451219166193631501688839),(1623,126458804101254),(1624,1540282755446136863),(1625,1396163716931960863),(1626,118757524668551),(1627,9113515823514512384134),(1628,549707644132965457223742521478),(1629,1044961022799421613),(1630,227055460081686),(1631,1139541009127735336),(1632,1062977070912282788),(1633,116561924366485),(1634,609123930057148854216512536616),(1635,136905708331237),(1636,16711999717),(1637,37480722203628425615786021),(1638,56826646987983072070380302455355416580),(1639,272378244514564324466885181462),(1640,139104060407987),(1641,12654934865557425012774),(1642,3837377684775725465620),(1643,463926292660912148),(1644,1053948428428984465),(1645,85839452097665674579779604),(1646,120960709206164),(1647,227054990180374),(1648,16711852215),(1649,16980476117),(1650,32644834507279763442794516),(1651,1531276106215890964),(1652,262472003526792244406432153644),(1653,1540278906014588953),(1654,16711983287),(1655,1053948427824750740),(1656,3088695),(1657,1396151622304153622),(1658,136905708183705),(1659,990910679573217413),(1660,972894631259308180),(1661,108314043252870),(1662,881489781753121847771413585988),(1663,10330415389651731947542),(1664,27649843304),(1665,14899970129),(1666,15385134050507932082197),(1667,1139538264443338916),(1668,10330568530181138620424),(1669,1396146124611641369),(1670,1139529467276443844),(1671,1040432131183288470),(1672,14899970193),(1673,136903493345433),(1674,1108010315185176726),(1675,977398225181523992),(1676,9076770979996205637767),(1677,8560113505701406646407),(1678,8560081976655523029127),(1679,1121489226148790296),(1680,8523368657784919343254),(1681,1031424932129874068),(1682,16711983320),(1683,9335165015764084760708),(1684,229265019519026),(1685,139104127328388),(1686,981901280825409620),(1687,252559716987521837668862312452),(1688,1121523860765065240),(1689,11363577188362316300317),(1690,125906632220841),(1691,1071983720276615337),(1692,7261914758208941015404388179845157),(1693,27918278760),(1694,136905708339413),(1695,1261025489527685137),(1696,14497210527),(1697,71335183677961894102401192),(1698,25233924137),(1699,9335115478367811158228),(1700,8412679160296561352741),(1701,299613529472781578761212018716),(1702,7261830578286269596025549368918022),(1703,1040457421293019305),(1704,76473819410093227157823638),(1705,981897982155882520),(1706,1860038328989442073),(1707,76170517971993845298725020),(1708,16980476131),(1709,1697904891965882375),(1710,3800484190578979160089),(1711,130306356584580),(1712,3468379733113528819743),(1713,18858582120),(1714,4464580457792821968916),(1715,3800484194429417340950),(1716,12282404885),(1717,10331000939517107707912),(1718,1031423832416788613),(1719,3468379729263694389268),(1720,13134550210374361849892),(1721,262470492037476332790507159556),(1722,11363649242107862130708),(1723,1044931881915957381),(1724,954848886466486293),(1725,120960709165209),(1726,1067474069576982676),(1727,10330361346455935025169),(1728,589330189420618157237992784041),(1729,4990047236500344315675665480597638),(1730,22951944271),(1731,247617931981227830882779701269),(1732,4464580470438883541014),(1733,824251650810216583),(1734,3468379734761185419284),(1735,20871848040),(1736,163423802254450953630540414980),(1737,11363577191111095369757),(1738,136904768659609),(1739,1130524467044843668),(1740,2150158272886700103058918511525892),(1741,196269604307029),(1742,11437373172956055117849),(1743,188022327074841),(1745,16980418653),(1746,49187399129983185816162092474857226246),(1747,67102725657544451289243783),(1748,544992736429457495),(1749,9076870068535266394151),(1750,117661570228361),(1751,89464348029142593159110664),(1752,9076870068535266394247),(1755,76169447826614099730939934),(1756,22885113960),(1757,144295177574126863061208438789530416365572),(1758,93694149344588813329276937),(1759,122060086575261),(1760,1139529467410686085),(1761,972878135497531528),(1762,855784545655709849),(1763,107598235332395620796637225),(1764,1540287703248461831),(1765,1072180899449401205105204060198),(1767,28412966809700321191993352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac3b884bb0859 0xa5e26a81770cd6 0x1e9415380a30129 0xb4160819f0342) (w 0x21340e883470396 0x28e06c88cb10d6 0xa5e1478297013d 0xcc409f854f016d)) (q (w 0x28c2a288f2816f 0x153435786b3109a 0x50409d812f01c2 0xa5c25e80b7089e) (w 0x1dc43f289950fc6 0x3cc04f866b0fd6 0x2dc2051c28f01ee 0x81c11482731306))) (q (q (w 0x27c43d088d510d2 0x1abc06c83c30a5a 0x28c33587ed0e4e 0x4bc07980e100be) (w 0xa3c0bb813b0282 0x1b145fa8cac8147 0x23b205bc7151282 0x1c4c12342978d6a)) (q (w 0xace35d86c30e2e 0x2cf2296c3eb0871 0x142431884530f46 0x3cc3f587710976) (w 0x3dc0738b29016e 0x1fb439387e312aa 0x250a36ec3310cd6 0x24bc42d86af110a)))) (q (q (q (w 0x12f41f5854f0872 0x3cc3f289950dba 0x2ca405b84db08f2 0x1f8c4aa80f701ce) (w 0xcc433587ed0e4e 0x9bc5fa8270816f 0xa3c05180b68dbb 0x5fa04fc05f013e)) (q (w 0x782051c4db0846 0xb6c02882a70342 0x2f441ad8a010e0a 0x226c43289f1076a) (w 0x36409781410276 0x28e05184c2816f 0xd8c556864706d9 0x219405b83b5108e))) (q (q (w 0x4bc0a0813b1136 0x1474359889d0146 0x1bdc02f88a70982 0x25543f289950fda) (w 0x78604f866b0fc6 0x2dc147c6b31139 0x3cc423805f114e 0x2a0202fc09f03c2)) (q (w 0x19a435788b10a8a 0x134c2ab88650972 0x255402f84d902e6 0x3cc423866b0fc6) (w 0x9c202fc09f03c2 0x368c479409f85aa 0x265426086b311d2 0x333205bc66b0fca))))) (q (q (q (q (w 0x101405b851f052e 0x255426b83dd17ee 0x130426184570fc6 0x2de33587e5132a) (w 0x7861ca82990eb1 0x293c19e831b055a 0xcf214bc8ed116a 0x22d414b836d837e)) (q (w 0x13043f686d10792 0xb2c33587e5132a 0x2fc413782730d5e 0x130c05b801b0042) (w 0x26543f687270dee 0x22d205bc66b0fca 0x2dc07c82978d66 0xadc30040b780be))) (q (q (w 0xb4c05d42b7867a 0xc6c39782ef04e2 0x7f421b850b0fb2 0x1ab2046c52b011a) (w 0x17c414a85ed075a 0x14840df8ccd12a2 0x7fc47e8209011a 0x60c2048421080a)) (q (w 0x1bdc5fb83230846 0x1fb436f86d10e4e 0xf0c09d81410fea 0x1c2c41e87a30d86) (w 0x1b6435d875d0e2e 0x135c1ee81350d6e 0x306c09f87e312aa 0x265426084c308ae)))) (q (q (q (w 0x236357866b0fca 0xf4c0e581a118c5 0x22cc1da88c90a8a 0x28b435780d910ce) (w 0x50404680e101f2 0x130a046cc1b0276 0x2dc04680f707e2 0x17c33587e5132a)) (q (w 0x141424b856e811b 0x5cc26984d5181e 0x255425c80a30a9a 0x1fac3b884c10a3a) (w 0x1fb437b87e5132a 0x234334866b0fc6 0x2ee2a785f8816f 0x12e433489ff16f1))) (q (q (w 0x28b42a6817309a6 0x23402f80b701f2 0x20f42028438811b 0x84c19e40b787ba) (w 0x2341474295870a 0xb4e07c8ad2851f 0x19ac3f289951132 0x22c2191c08d00be)) (q (w 0x148428f8847110a 0x229c22b88ab016e 0xafc4fc8364816f 0x36434b83d30c8e) (w 0xeb434788b0875b 0x84527833d062e 0xa3c1da8323016e 0x50409d889b10ca)))))) (q (q (q (q (q (w 0x1b4460d84d7025e 0x14743f189550fda 0x226407c84c10986 0x17c33587e5132a) (w 0x1441b240b7811a 0x22a40cf86650efe 0x190c0df8d4d108e 0x29ec527833d062e)) (q (w 0x20f400a801b0042 0x4bc07c889f0e3e 0x21940a0889b027e 0x7940f385f90276) (w 0x135444d8865076a 0x28c09781410276 0x2dc2a68ce7051e 0x25543f686d10dee))) (q (q (w 0x22ac44f87e313b6 0x3e426084c308ae 0x1f944ca808d1132 0x2e5a02fc05f0cd6) (w 0x45459540b7974e 0x1c3c38c8246851f 0x27c2191c6e30ef2 0xd2c36e4421822a)) (q (w 0x1c7c12344378fb2 0x12a6254844d0e1e 0x12a43ec850b0645 0x10da191c2b3019a) (w 0x10de22687130a16 0x12a61f884051ae5 0x1f8c1f884050645 0x115c33587ed0e4e)))) (q (q (q (w 0x135c6d484230086 0x306c33587e312aa 0x1b1436184368647 0x102421183f10952) (w 0xc8c22b8043028e 0x255426b87ed0e4e 0x71460d866b0fc6 0x265426084c300be)) (q (w 0xc8e5fb866b0fca 0xcfc1e8867f1381 0x250c21bc69707ae 0x23b457a885b155a) (w 0x230c3ec83170d66 0xc8c2f885ef1076 0x2654260851d00be 0x36433587e30fca))) (q (q (w 0x213421088ca8647 0x103c11b89aa8adf 0x15be2b7882c8bf3 0x16e236cc0d90f29) (w 0xecc153470584b6 0x1c2e06c835f075e 0x1a6c60485fb1849 0x14842938d728e2b)) (q (w 0x1d66202871f81fa 0x9ca3aec017182d 0x2c8200ec017003a 0x265419187958976) (w 0x1acc3f3866b0fca 0x17c42f787d88f43 0x2a064f888de9283 0xcc419180e10d5e))))) (q (q (q (q (w 0xa3c55e83cc9653 0x1abc4308b8f068e 0x2c845938b290692 0x17c524801d05d6) (w 0xc8c25d851d01c2 0x1c9c19887a11836 0x19ac3f289950fda 0x250c3ac47a181b2)) (q (w 0x10c3d085290f2a 0x3244ca895509ae 0x19ac60d87e50fc6 0xcc4191805f038a) (w 0x1e864f888ca8f2b 0x108c25e4abd8d66 0x255426b87e5132a 0x19e42544b298fc6))) (q (q (w 0xd2c22683eb0fb2 0xfbc5fa826f0476 0x265425e87ed0e4e 0x1b0c38986c50fca) (w 0x23b460d84d70086 0x19ac3f189551652 0x19e430c86ac8697 0x3242544435886a)) (q (w 0x1e543f28995097a 0x255426b8043038a 0xc8c60d866b0fc6 0xfac476805f0662) (w 0x217411a834d086a 0x1f54594834b04e2 0x10c3fa8abd0d8a 0x12f400f81c509ae)))) (q (q (q (w 0x1c9c3ca87e5132a 0x38460d80c90fda 0x255402f83310646 0xd2e359866b0fc6) (w 0xd2a3f3c6b30fcd 0xcc419180e1167e 0x99e1338da48697 0x1b742c186af172d)) (q (w 0x4bc0c3805d04ce 0x265425e87ed0e4e 0x255426b80430fca 0x99e60d866b0fc6) (w 0x81c3578a05171d 0x4bc0c3805d04e6 0x99c33587ed0e4e 0x1c5c19886eb03a6))) (q (q (w 0x2c9c36187130d76 0x306c4aa84d70086 0x99e33587e3038a 0x12a411a834d0869) (w 0xfbc1f584090dba 0x1f543fa87ed0e4e 0x10c36187130d8a 0x19ac3f1895509ae)) (q (w 0x61c02e8abd9836 0x265425e8c1b025e 0x99c33587e51926 0x12f400f834b164e) (w 0x306c3f280c9132a 0x38402f81c50cd6 0x99e3ca83310646 0xab419e434b852e))))))) (q (q (q (q (q (q (w 0x81c5c947958412 0x108c204860311fa 0x1c9c35983e915b2 0x1304261851d0fda) (w 0x1aec38b87e5132a 0x1f8c4aa84d70086 0x23b2594cc1b0cd6 0x7145944b2b8d66)) (q (w 0x2cf64d488e89653 0xce41078bad8d66 0x1fb43688b29063a 0x1f944ca84c10a3a) (w 0xe9421a4b298cd6 0x10244b184a90526 0x1b1410782090faa 0x1d4418c8147134a))) (q (q (w 0x10c3fa87ed0da2 0x306c3f1895509ae 0x265426084c308ae 0x2ca421ac66b0fca) (w 0x2eb2594cb2b038a 0x130c28e8b2907ee 0x19ac3f289950982 0x15144488b3c9653)) (q (w 0x2cf607f884d0976 0x12f42a289a9143d 0x1f944ca884d167a 0x2ca435980ff0cd6) (w 0x12a46c38a549653 0x295607683ef07d6 0x83c2c78bff04e5 0x14ac28587d91b0e)))) (q (q (q (w 0x295425e843108a6 0x3fc070818700ba 0xc6401287cd0f46 0x1c9c097805f038a) (w 0x1f943d989950fda 0x135c02187eb0ee2 0x1f8c5958c1b12aa 0xd2a595c34b0cd6)) (q (w 0xaca1a5c05f1652 0x72159c01f07de 0x12f438f8a4916b2 0x17420284090566) (w 0x1c9c09781c5030e 0x10c3f289950fda 0x19ac3f1895509ae 0x32407088c31052))) (q (q (w 0x11ec30c4a499836 0x19ec1a786ad0476 0x11ee14983a5063e 0x255426b84231579) (w 0x71400f866b0fc6 0x292460d80c91186 0x17c133834b0646 0x7143ac8d90957b)) (q (w 0x1f8c4aa84d70086 0x306c06488c30cd6 0xf4c6be89828eb3 0x7442482eb118a) (w 0x12f428e875901fa 0x29246588867157a 0x99c02f832301c2 0x1f944ca87ed0e4e))))) (q (q (q (q (w 0xd2c33587e312aa 0xadc3ee401d81b2 0x26a441b42b7841e 0x1b143e682b70647) (w 0x1ecc3f686d1038a 0x1f8c4aa84d70086 0x115c28e86851836 0x1f944ca84c10986)) (q (w 0x301c1d647598cd6 0x4bc0a28823076a 0x1d641fb8322875b 0x130c60d882b075a) (w 0x1f944ca84c10a3a 0x83421a43238cd6 0xc8c21ac9a5075b 0x19ac3f686d1038a))) (q (q (w 0x12ec51543239076 0x26a441b820f0b1e 0x208446285fb0a8a 0x265402f832301fe) (w 0xc8e33587e50f66 0xeac35682cf013d 0x8243ec831b0e56 0x12a447e844d0a16)) (q (w 0x1c9c15b84230812 0x1fd43d987ed0da2 0x265426084c308ae 0x1b143e686bd0fca) (w 0x135c02186bb0e2e 0x306c33587e312aa 0x36450e88d8813f 0x71404f86ea859f)))) (q (q (q (w 0x1f8c4aa84d70086 0x319204fcc1b0cd6 0xce4107850b9352 0x1fb4368809f063a) (w 0x2654260851d0d0a 0x1d6633582cf0fca 0x130c3ac83f70a15 0x1f944ca84c10a3a)) (q (w 0x25041d647598cd6 0x7143ac8319134a 0x19ac3f686d10fc6 0x9cc1578738875b) (w 0xfd40c3805d11fa 0x1f3433587ed0e4e 0x1ecc4ca820f111e 0xabe342866b0fca))) (q (q (w 0x142e25e851d0a15 0x1f944ca833314aa 0x1aec38b82cf055e 0x38401280ed0202) (w 0x1f8c4aa84d70086 0xb3e60d812f0cd6 0x1c9c39cc4231b49 0x40435d87170fda)) (q (w 0x255426b804301da 0x142c60d866b0fc6 0x265409782af059e 0x1c5c01280e10fca) (w 0x135c02181010d76 0x306c33587e312aa 0xabe0e283ad01da 0x2952167c3ef1121)))))) (q (q (q (q (q (w 0x142e18c8941038a 0x1d6618c820912c5 0x11343ec86750d2d 0xe54156826d0476) (w 0x147423d8759066a 0x2504167850b097a 0x1f543ab82af0632 0x40407680250d7a)) (q (w 0x71419183ad01fe 0x1b44393875100be 0x1fd43f289950fda 0x1f8c4aa84d70086) (w 0xf0c3428c1b0cd6 0x167200ec01d0696 0x368c26042af8c1e 0xc8e3f28995059f))) (q (q (w 0x2de21a5c20f0eb1 0x27a133c01d04ce 0x29ac43f409f8d5e 0xeb60a286af11be) (w 0x17e435785210729 0x1b4c38c875511fa 0xc6c16587950e56 0xce419e826f04e6)) (q (w 0x1b44393820d0036 0x255426b80430fda 0x130c22b8c1b0fc6 0x19ac3f289950982) (w 0xb2c1d6809e8597 0x306c0e287e70786 0x19e43bc409f9926 0x12f421887d908a6)))) (q (q (q (w 0x1742028a551b0e 0x1af40708841030e 0x1abc0e2810101da 0x2654097820f0666) (w 0x10c64987eb0ee2 0x1f8c4aa84d7013e 0xb2e60d866b0fca 0x21040c3805d1b49)) (q (w 0x1aec38b82cb0d5e 0x27c070810101da 0x1fb4393812f038a 0x306c4aa84d70086) (w 0x10d204fc66b0fc6 0xb2e33587ed0da2 0x27c1658b2b1081 0x714133801d1926))) (q (q (w 0x28402d43ad80be 0x7440cf808f0f4e 0x12f440f851d0396 0x174119842300e2) (w 0xe54156827304da 0x21fc43083ad0786 0x11ec1a583350d5e 0x9435e87d50eae)) (q (w 0xb2c07080ff0202 0x27c6588319028e 0x10c00e82671926 0x25543fa84d70806) (w 0x1d4439386d1132a 0x1fb43f287e3025e 0x17c0e2866b1836 0x16e2b788b4803b))))) (q (q (q (q (w 0xd341ca82ad04d9 0x1014371409f873e 0x99e22b852b0f3e 0x1014204872d03fd) (w 0x149428f87788597 0xeb62a28856872b 0xaca21ac5451095 0x2692159c4090846)) (q (w 0x12f223dc101041a 0x3194474450b8a5a 0x17e62a2885a8adf 0x12a61f5840b0951) (w 0x9ba369c03d1951 0x1b4c26d80410072 0x10e46028ab88da7 0x1c664d4856e8dc7))) (q (q (w 0x12ac24f804f03cd 0x21fc2b983b502b2 0x1c64479884111be 0x1672027c4c10a3a) (w 0x1b4c10387579ab2 0x17e43018439004a 0x3fc0e28719075a 0x147425e83eb07d2)) (q (w 0x287446f47598e32 0x154c027875911e6 0x25542a685570a9e 0x1af43e4404f81b2) (w 0x30141fb831d056e 0x83c26084c30672 0x153c2a986e2856f 0x2f9c36982b7004a)))) (q (q (q (w 0x714359804f041e 0x1b44393801d00be 0x1f943d989950fda 0x13e33587e312aa) (w 0xcf215bc063085d 0x1ada371c209071a 0x99c3cf84db028e 0x1b3a3acc4570a56)) (q (w 0xe040de834b028e 0x250423d87510fd6 0xc6419b8d5b0fc6 0x26943f289950982) (w 0x1d6433587ed0da2 0x265426084c319ce 0x1b4423d89550fca 0x356c3f189410fda))) (q (q (w 0x16ba0dec66b0632 0x11ee11d827d0d56 0x25042a785530a59 0x1aae0e280250632) (w 0xd4411d86a90e8d 0x135421446cf86a6 0x142429584530d9e 0x26543a886ab097a)) (q (w 0x1f8c3f587710fca 0x6f401287a301fe 0xc646ad87ed003a 0x17c0e2804f0cd6) (w 0x3014284852a837b 0x12f41fa80ba8d57 0x83c18c89410d56 0x71401287a301fe)))))))) (q (q (q (q (q (q (q (w 0x356c0de820f134a 0x7402f804f0632 0x26543f686d10fc6 0x1abc33587e50f66) (w 0x15540a784da809f 0x1421c86ed08f2 0x3b408081c5004a 0x102c031842c8177)) (q (w 0x1aae11d85ae837b 0x136c5ec8423048d 0xfc436280cd048f 0x1cb421c87130e3a) (w 0x1fb43938955038a 0x1304261845719ce 0x1d1e33587e5132a 0x8400d871b11f9))) (q (q (w 0x3340a786eb0dda 0x11fc2aa84db0b52 0x190c0e2874708f2 0x1fb439389db12aa) (w 0x19ac3f289950986 0x53e3898290819b 0x1cb423c8475056d 0xc00086d3029e)) (q (w 0x130c6738457019a 0x1c9c4ca87710982 0x19ac3f687e50fd6 0x7402f8955038a) (w 0xc8c4a14003809e 0x3402066c92f0cd6 0x2a52001c0cd0006 0x2e4c10386d90e72)))) (q (q (q (w 0xfa43018bc51932 0x136c01c842e819b 0x136a0a7c47908ea 0x102c03186dd0082) (w 0x40a7872d0e26 0x3344323835e8003 0x22d434983b502b2 0x20a4459897d10ce)) (q (w 0x33606688e8829f 0x3640668aa707a1 0x3344d488d4819b 0x155c396871d029e) (w 0x25043b884570002 0x14740e287e312aa 0x26542618ce70982 0x1fac3f687270fca))) (q (q (w 0x14465b40cd8cd6 0x79c6db8363029f 0x21fc47983b502b2 0x334464884111be) (w 0xc359854d0aae 0x154c02f801d009e 0x1c741234003803a 0x136a066c0c90e26)) (q (w 0x7c0e286eb0566 0xfac000872d019a 0x165a066c1c5003e 0x3ac38f42478c9e) (w 0xace46180cc8523 0xacc59f88ed0199 0x121c54940cd81c2 0xd6c0f383d5017a))))) (q (q (q (q (w 0xed40ac81870ae6 0x20a44598867116a 0xc9464086d2817b 0x16c46588ed0522) (w 0x12f428e80bd167e 0x15340e286b3019a 0x26543f6872701c2 0x1dc43f189550fca)) (q (w 0x153c2ab866b0fd6 0x2a04464405b8aa6 0x7402f80e100b6 0x1f62001c003009e) (w 0xd44165805b8d52 0x1b140a3832109b6 0x41f885530872 0x1d440e288c3017b))) (q (q (w 0x1f8c4aa87ed0e4e 0x115c67387eb0ee2 0x1f944ca84c10986 0x17542cb40cd8cd6) (w 0xade0a38bae8567 0x1b1202dc32100b6 0xb2e0ff805b07e2 0x1b14010801b04dd)) (q (w 0x8ec165432397de 0x439684390646 0xb2e2a98955038a 0x25044768317086d) (w 0x1d4406686b30596 0x1dc43f187ed0e4e 0x115c28e8ce70fd6 0x1f944ca84c10986)))) (q (q (q (w 0x2f2066c0d90cd6 0x339c22b80cd1286 0x1d440e284c10986 0x1f944ca87ed0e4e) (w 0x1fac3b887e312aa 0x5c21840bd8cd6 0xace2bf82b2819b 0xb2e45f88c112fa)) (q (w 0x260a153c0d9054d 0x36439d443781b2 0x121e06c8a2e88ff 0x28722aac0d915f9) (w 0x3644e045a981b2 0x1bb606c8b1a8d53 0x2a38dc0d916e5 0x36454e400b81b2))) (q (q (w 0x1cee06c89108e73 0xbf215fc0d9057d 0x36400742fd81b2 0x4606c8010801f) (w 0x31423a3c0d91885 0x36462a475981b2 0x1e8e06c8c528f2b 0x318a3e4c0d91049)) (q (w 0x36466c47cd81b2 0x209606c8cee8fab 0x129a447c0d9133d 0x3646c044a781b2) (w 0x23f606c8a3a9123 0x23b206cc0d91aa1 0xfac3964911967e 0x2444254805b03fe)))))) (q (q (q (q (q (w 0x1d443f181c50596 0x153c1f480e10fda 0x7fe33580bd0aa6 0x30fc066c4530199) (w 0x714461871f0e52 0x2c740a680c90d0a 0x1dc43f1895509b6 0x13c05e80e10fd6)) (q (w 0x742a9854f011a 0x1f944ca84bd0a3a 0x99434280030cd6 0x1ca406681029307) (w 0x3360e281bd0522 0x154c2a787eb0ee2 0x19ac3f28995097a 0x2f407086b31222))) (q (q (w 0x7402786850006 0xaea4cfc265011a 0xe4c218826b04d2 0x1164229875b0e62) (w 0x1b3c11a83a508b6 0x32c5f782b70e52 0x714488899f01d6 0x1fb43a887e90fc6)) (q (w 0x38435987eb0ee2 0x153c046804f017a 0x1f944ca84bd0aa6 0x135434280030cd6) (w 0x32e132801d1306 0x230c06686a7056d 0x1fb43a884bd0196 0x1fac3b887e5132a)))) (q (q (q (w 0x13c00180bd0cd6 0x154c2a78685011a 0x14b2065c265003a 0x1b14070826b9222) (w 0xb2c0e2801f0192 0xfa40ff84db029a 0x19ac3f189550196 0x2340278003017a)) (q (w 0x154c2a786850d66 0x9aa065c265003a 0x154c2a780e10d66 0x1f8c4aa8dc90646) (w 0x32c11d8751038a 0x23400e804f017a 0xc33587ed0e4e 0x14b20ffc2650d0a))) (q (q (w 0x71419181ff1186 0x153c046804f0e4e 0x1fb43a8801d0aa6 0x2554065823b1b92) (w 0x1a14001866b0fc6 0x244446141ff84ca 0x12f43ae81030522 0x8ec5f78dc903fe)) (q (w 0x1acc07085530196 0x714027801d017a 0x1fb43938751011a 0x1f8c4aa87e5132a) (w 0x99434280030cd6 0x71406486ea8197 0x99435780028193 0x1b14101805a8207))))) (q (q (q (q (w 0x154c00084390ef2 0x13c35789430a9e 0x99400e808d038a 0x1fb439387510196) (w 0x1fac3b887e312aa 0xfac00f81030cd6 0x1ca407580cc8003 0x1dc404681c5009e)) (q (w 0x265425e85090fd6 0x99400e866b0fca 0x25417e871a803f 0xd1c0d0802d0582) (w 0x218446488cd03a2 0x21fc00f844f0a4e 0x234357884111e6 0x3840658265009e))) (q (q (w 0x265400084bd0a3a 0x742a9866b0fca 0x99400e855704ca 0x14a457a885a803f) (w 0x230c4a08943062e 0x425e801f1076 0x19ac3f287e3132a 0x32c132804f011a)) (q (w 0x61c0978bd88003 0x1adc38786dd00ba 0x25545f7875d1b92 0x1fb43f187510e4e) (w 0xc420823b0cd6 0x13c07080010d5e 0x32c132808d038a 0x7e00587c68003)))) (q (q (q (w 0xd6c1af814f03cd 0xb61928159076a 0xa02dc16906b5 0x23400086af017a) (w 0x1acc132804f003a 0x2e6441281c68003 0xfbc0004003868e 0x19ac3f28995097a)) (q (w 0x32e1d38ce8817b 0x1b4c18f83550416 0x40e0a68d5b0472 0x36dc0f385a11495) (w 0x21fc0ac83b506de 0x53e5d3884111be 0x22cc0ffca6b10cd 0x265456b414f829e))) (q (q (w 0x232c192866b0fca 0x155c1f7814f116a 0x742a6804f011a 0x1abc000858304ca) (w 0x130a0a7c0bd0a3a 0x40c14842038522 0x218429380b70986 0x160c0e28841051e)) (q (w 0x1d4405e851d0d5e 0x1f944ca87ed0e4e 0x53c61087e312aa 0x23400e85530002) (w 0x42c18ba704ca 0x2de13280bd0a3a 0x2fbc39482691809 0x10c457080cd0522))))))) (q (q (q (q (q (q (w 0x15cc24b8a35037a 0x2340e2804f016e 0x147435785830a9a 0x1fb43a880bd0a12) (w 0x1dc43f287b3132a 0x40a78c210fd6 0x76132801d0aa6 0x13e00580110f55)) (q (w 0x202a00ec6b30039 0x443d3408d9a22 0x2f63618930816f 0x2c008800f0f59) (w 0x1f943d98450819b 0x6000801d0cd6 0x76000805f104d 0x19aa067c193019d))) (q (q (w 0x53e07c810393ae 0x10a2135c3191ab5 0x1c6a147c47908ea 0x2f6215dc30f1582) (w 0x3c00f42cb9312 0x181c2cf401f8022 0x28b2191c5e3043e 0xf321b7c4b913fe)) (q (w 0x1dfa1c9c437111e 0x223a22cc00b0022 0x116e1eb83d1075e 0x79a23cc57b0b15) (w 0x2ae0ab80ab0362 0x6c645980f91055 0x136a296c6e91a99 0x17645c3403d807a)))) (q (q (q (w 0x2c00780b68da7 0xdf41c2872e816f 0x1bae301859e8dd3 0x102c26d471b8bc6) (w 0x1d762bd858c8eb7 0x28b441080ff1051 0x22fc07c88368eff 0x1d6e0a6875a8f8f)) (q (w 0xa9a369c2230da5 0x28a3f4c2fb060a 0x7a46b248258282 0x28e2488c13b119b) (w 0xee415349318446 0x20c457a49418776 0x32608080c89307 0x4a4c4c1411835))) (q (q (w 0x267e0058011001e 0x72a4e0caab1055 0x47c3d74a1d833e 0x80a086c821021a) (w 0x80e29084050952 0x343a067c31d019d 0x28be3d288eb065a 0x13a22cc00f08b1)) (q (w 0xebc1534a3b801e 0x292e1928d0e9493 0x912540cb31054d 0x2a565f782b705a2) (w 0x2a7600080e11921 0x1b140a38bd91529 0xb438e889b0eb6 0x153c432872d0872))))) (q (q (q (q (w 0xb644f854d0aae 0x211c4588115167d 0x51c25482030a3e 0x135c0218c951136) (w 0x115c1f8802d1836 0x361454e84c30982 0x1f8c3a8899512aa 0x226433587ed0fca)) (q (w 0x444f801d113a 0x2a562fd858a805b 0x72c1c9c1a10725 0x11b41868094953b) (w 0x10dc54e81c7079a 0x27fc58843938726 0x21821c9c54d0726 0x8741108393167e))) (q (q (w 0x2cfc4204393868e 0x38425c839301e6 0xf3641883408727 0x20b447980f3109a) (w 0x20921c9c0e10726 0x1f8c37b899512aa 0x11b633587ed0fca 0x16a412c9a10059)) (q (w 0x34c0f2405b849e 0x250402d87a501a2 0xc9451c8969043a 0x21ac23688cb13e2) (w 0x134c1c98825105a 0x155c2a6802d0cd2 0xdbc41443938d5e 0x11b422d88b286df)))) (q (q (q (w 0x22d441488c906de 0xb433484d30726 0x1e821b7c6af0a9a 0x3621c9c98901c2) (w 0x25a434b87a501a2 0x2f144a0805b064a 0x11b64f88b490a3a 0x924069837b054d)) (q (w 0x36402d835b0f4a 0x28e44b4821d1282 0x11b409789f1064a 0x26544988ad881a7) (w 0x21ac09d84d90f26 0xe4c35788f301a6 0x209441689891196 0x22d2069c36f005a))) (q (q (w 0x20a44c488b308b6 0x34e016836f01a6 0xdbe14886c50a15 0xe4e03c8157030d) (w 0xd0411083290f49 0x3ac1b74221868e 0xe4c110436f81fa 0x1c6a236c55710d6)) (q (w 0x142e1f48a1f0446 0x1ccc34a867f054d 0x2ea42c788eb0bf6 0x81c10e822311d2) (w 0x1d643f4824a8f43 0x1e8419f8653064e 0x1e143c589db0f6a 0x1e4351850b0986)))))) (q (q (q (q (q (w 0x38408481190f4a 0x209435788f308da 0x219a125c0d3005a 0x155c12588b50576) (w 0xecc524424b805a 0x1e4c4ca8b208767 0x232c4358cb108db 0x8844f88a1f0726)) (q (w 0x209435788f310a2 0x88601680d30496 0xa2c3f486271895 0x23ac12985dd0b6e) (w 0x142c4c684030812 0x1abc3d288f300f2 0x88407081090232 0x92c069802d104a))) (q (q (w 0x8864d088b481a7 0x912016c02d01a6 0x5c21640d385aa 0x3662122c3f10986) (w 0x3dc362424b87e2 0xe4216450b81ce 0x1f8c4aa840b09b6 0x371201cc7eb0ee2)) (q (w 0x265412247a19282 0x9163f587710fca 0x143a412c44d10c5 0x143e3d989950af6) (w 0x20c62ad8561003d 0x21aa016c6b30059 0x116c47548638b52 0x194c34b87e69493)))) (q (q (q (w 0x29241288d0f1716 0x32254ec1590d66 0x337c26185af0082 0x1db43b5899513b6) (w 0x15cc20484970852 0x1acc3518863153a 0x155c2a6802d02e6 0x12e45a84aa78a3a)) (q (w 0x2ae66dc84c29557 0x19a455ec4d31555 0x232a56bc51d0a9a 0x2bd643486b30576) (w 0x2a9e2ab8ad7154e 0x343c32b85dd1021 0x100c2048a491023 0x2a9c6dc84bc95af))) (q (q (w 0x2bf60708186954f 0x2ae2588c45b1059 0x127c2b94b1b8362 0x10c402e81869653) (w 0x38401c80bb08a6 0x25543b884c3097a 0x1f943f187eb132a 0x226c432866b02b2)) (q (w 0x4553805f003a 0x762a78557005a 0xe64a08a33054d 0x61c5e989411971) (w 0x127c255842f00ba 0x2dac1918573092e 0x56456b856f02b2 0x2ee6a78a4880bf))))) (q (q (q (q (w 0x287a519c4030812 0xc8c1534aa788b6 0x16bc1198dc50772 0x1dac4ed86a3153a) (w 0x15340ac8b6b00be 0x6d43598aa71466 0x12e41f786af0e52 0x14741f4802d0662)) (q (w 0xf6c2a9854f08ae 0x1acc431405f803a 0x17e02f85570773 0xc8c0cf894103c9) (w 0x15cc2a28b970f4e 0x67e6c5815907d2 0xc8c38d82770f41 0xfa40cf886110ae))) (q (q (w 0x16a43f3419f80fa 0x62c0cf856b0e32 0xb407080ff15fa 0xfbc357854d0d66) (w 0x29220cfc01d02b2 0x1e8423f82330b5e 0x276c0ac83231282 0x2b5c0cf84c10f0a)) (q (w 0xfa435986a3154e 0xee400e805f02b2 0x17e2ab8af50aae 0x6c010836d14f5) (w 0x12ec01680a3107a 0x154c2a784570872 0x1fb436886f707b6 0x1f8c4aa87e5132a)))) (q (q (q (w 0x1acc588801b8cd6 0x154c2a784570e52 0x1abc02f801d07b6 0x53c3598b10833f) (w 0x67e02f802d033e 0x53c00d84571a95 0xb402f819f1056 0x741ed85530a9e)) (q (w 0x226c535889c8037 0x155c00d88650d66 0x255c26b401b8002 0x17e34d87e6803b) (w 0x53e097801b1835 0x720cfc5a9145d 0x1f40cf801d8812 0x362c0a7818700ba))) (q (q (w 0x53e359801b01c2 0x136409786b315ad 0x130c4c6878512aa 0x232a0a7c01b029e) (w 0x53c0cfc6b31342 0x2ae407c8b10829f 0x2c6c0a7802d0d66 0x53e0168331029e)) (q (w 0xfbc20480bb0add 0x91a05dc4030d66 0x91e64c85e30c06 0x116c35987e715b2) (w 0x135c3c9899507d2 0x12ec28e801b0176 0x91c51b401b829e 0x237c0a783e90a3a))))))))) (q (q (q (q (q (q (q (q (w 0x91a00dc6af0036 0x15bc2d487e71142 0xfa407f86b307de 0x6c6dc84bd0982) (w 0x227200dc19f005a 0x6c44d86b30b52 0x1b14412401b8002 0x2ee1f883ef0496)) (q (w 0x10a436284530871 0x1fac3b8824b048a 0x153c1a480d704d6 0xd4426a82b70aa6) (w 0x1fb43a883190d4e 0x53e016801b0cd6 0xadc0a7824b0979 0x9ac2a785530d4e))) (q (q (w 0x1f944ca834901ae 0xb433587ed0ea2 0x34c356414f8036 0xe9439540d39416) (w 0x18fc10980d3074e 0x180c47485890b1e 0x1acc3f3805f0bf6 0x19e45ab80d280bf)) (q (w 0x17421884530e52 0x1aec38b805f15fa 0x408084bb0d7a 0x1fac3b887f50f66) (w 0x361428e812f0d5e 0x1f944ca82030812 0x9ac3f1895509ae 0x35c0a78c1b028e)))) (q (q (q (w 0x19ac3f687510692 0x354a02fc01b005a 0x2aac2b0855b138e 0xcc4411877f1082) (w 0x102405d84c300be 0xc6433484d31b0a 0x26541a480d704d6 0x1fb43a888890fca)) (q (w 0x255426b89890d5e 0x306c0a3866b0fc6 0x147400d802d029e 0x12f452a84c080bf) (w 0x25540a784d700be 0x35c3f287e3132a 0xd2418c866b04d6 0x23b200dc02d0036))) (q (q (w 0x6c45586b31342 0x16a447640018002 0x58c486401b8d66 0x263c5b7402d82d2) (w 0x1db4216405f97b2 0x217c079883e8177 0x67e3588946829f 0x80e42180f31045)) (q (w 0x31ba122c4570e51 0x22437f426b843a 0x130a044c52707ea 0x57409442778496) (w 0xa2a191c0d1000e 0x265413b436d9b5a 0x22fc3c38ae084ef 0x115e10f8a588773))))) (q (q (q (q (w 0xd0410380e113a1 0x18742da447f867e 0x15be29987f08977 0x15d42b88c83093e) (w 0x10ae21584c28e33 0x1dbc3b5c05d0859 0x130c52f8966904b 0x28be6698cea90c7)) (q (w 0x311a519c4ab0aed 0x1fc2524c67d0ac2 0x1fc252ac55b138a 0x29245a84a7b8ac2) (w 0x1ca2524c94713ca 0x249c02f43f587ea 0xbec399893b0fb6 0x249e2b08b288e67))) (q (q (w 0x1a6c33e86090fe2 0x118c2b94a9d8d2e 0x2a9e54e894688c7 0x16dc1938275067d) (w 0x186c4f488910c76 0x2f64201893b0bba 0x28ac3c2895509b6 0x14c42a087f1093e)) (q (w 0x2ac4864275953a 0x2c8c555c1090232 0x14c42a087f10ac2 0x260e4a38983154e) (w 0x217c0a781f714dd 0xb2c5154ab9907e 0x2b5e025890c8597 0x265437a8a0f0145)))) (q (q (q (w 0x243257ac74b0e9e 0x2c461c9818700fa 0x2c6e30185e30b31 0xa9a595c60f054d) (w 0x11941ff4a5994b2 0x34d45a58a589663 0x2966144828d05b6 0x1e9a59ec40914cd)) (q (w 0x16625b5c07d00f2 0x273c5904b739abe 0x5c6dd4b219646 0x135c2168a2b051e) (w 0x1edc4aa87710f1a 0x16340a3814d0f62 0x15ec20481cf0fb6 0x31fc2c6428f87de))) (q (q (w 0x29661118a589647 0x1a625c3c2330511 0x184c4d146998ea2 0x268e2048ba90852) (w 0xd425c5c50b0871 0x17043cd4b938e96 0x374326847e8b83 0x177c46b857b07de)) (q (w 0x3cc0fb886288ff 0x3cc1e68856975b 0x193406e4baf81c2 0x357a5e9c2230686) (w 0xce2cd85990066 0x2fbe324864d0686 0x2fc620882410f31 0xd1c193821d054d)))))) (q (q (q (q (q (w 0x100c6754bf78682 0x233c4ab8bd897ff 0x81c5c34c059182 0x301e3ed805f170f) (w 0x305e29985430021 0xc0a580cb010979 0x8945984c258a06 0x2ad43248b1b0b2e)) (q (w 0x160c342897d1302 0x33f425e4c438bca 0x29262a28a48988f 0x255a625c1a30fe1) (w 0x33aa628c75b0816 0x30d40c0495792ae 0x314e2a9824a986b 0x117c62ac22507fd))) (q (q (w 0x1a4c32785970b32 0x1dbc2174c638bca 0x7dc2a2884898cb 0x320622d8b6098ff) (w 0x283c3df87fb12f5 0x154c30a84d70f2e 0x1b6434b497b881e 0x251c47b87f3178a)) (q (w 0x3206000851d1902 0x4648c6b11701 0x15ec1f78b229927 0x348c1a18933040e) (w 0xfbc25f4c95864a 0x21f449885571266 0x93c1b0826b0f42 0x32540708109121a)))) (q (q (q (w 0x292c49d83250812 0x320400088f70fe6 0x9ae00088dd107e 0x9ac25fcc251a3d) (w 0x4bc024873284d7 0x19fc36c8933054e 0x284c4f28885121a 0x1b62399cbc51432)) (q (w 0x25a434b812901a2 0x2f14399832513e2 0x44a381730972 0x1ed42bd8a948e67) (w 0x1b643c5893b0d2a 0x4a406884c11496 0x25a44998207043a 0x12e449889f11472))) (q (q (w 0x14742a2814f064a 0x237464989470e66 0x19ba399c1730002 0x23de2f2822317de) (w 0x1ccc58f847f11aa 0x31a2135c4b904d6 0x17ec580447f8d1a 0x276c1f7857b1346)) (q (w 0x28ac3c5876f0f0a 0x284e4d088f08e67 0x9d250cc0010d62 0x136213aca9d0a3a) (w 0x9d443e855708da 0x260c28e8d9a84eb 0x9d40a5887d154e 0x11b6000894707de))))) (q (q (q (q (w 0x2c6c03e807907cd 0x88c2dd85e314b2 0x16ec23689328b77 0x1fc2236c001128e) (w 0x14e42a289c70906 0x41f78bad10be 0x193c2a08c989307 0x1c6c58d802b07fe)) (q (w 0x24cc11185e314b2 0x11b441f85051306 0x44a384d30972 0x41358a191426) (w 0x15be2a1856e88db 0xca38dc2fb0c75 0x301a428c8511696 0x102449a8b970ed6))) (q (q (w 0x1dae5ec87970ede 0x1dac111803317a5 0x3740a085e70c92 0x12e43588841127a) (w 0x16224c1cc250bbe 0x11fc3c94a198d1a 0x2966612846c88ff 0x2fc43c982911745)) (q (w 0x20844bd873317b2 0xfbc1a480d71072 0x301c4128796952b 0x2eb442c840917b2) (w 0x20961f7839f152a 0x1c7c28e8c0d19c9 0x20844bd857b0e66 0x5040a3814d1072)))) (q (q (q (w 0xd2406b83ef104a 0x27942f385df073e 0x215a38fc0dd0c8e 0x1c7c41b892d04be) (w 0x37432385df13ca 0x97c1118b1a84bf 0x260c52c80dd0c92 0x2cf212fc26b08da)) (q (w 0xaec43b471f83ee 0x268447548258aae 0x29664d0882c9307 0x504675847f0ed5) (w 0x10242bd873314b2 0x23a223fc3ef1306 0x23dc23f876b9342 0x30942f385df0972))) (q (q (w 0x9ae135846d04be 0x97c13589a10eed 0x174603425f88da 0x28d445f88c1180a) (w 0x2324358822084d7 0x504135422184be 0x1efc3af835084d7 0x2f643cd87970ea2)) (q (w 0x3094135882888db 0x22cc2ef8001118e 0x446385e7163e 0x88425c8c4304be) (w 0x886000825f118e 0x97e2988541003d 0x1a541e8860f086d 0x1e4c4ca888c84d7))))))) (q (q (q (q (q (q (w 0x15ec1f78bd90fb6 0x130c199858c88ff 0xcce4ca87b30ea6 0xcb468d8d771219) (w 0x5643d08d0f060a 0x1fa41b6475f84a2 0x204419589650916 0x27321b6c2511a1e)) (q (w 0x103c66747a1842a 0x2874588488d8aa6 0x1bd43c680a292cb 0x28e39e874512aa) (w 0x19242cd4a1d92a6 0x9445b7893a94b3 0x2b8c1f14a958466 0x2c4616d8262953b))) (q (q (w 0x7259ec23306a5 0x2e1c51e4bd380ba 0x2bd405185d906a6 0x2e1e18c80f91266) (w 0x26aa602c7511b39 0x130a603c5250a3e 0xcb448645858b0a 0x310e000819e981b)) (q (w 0x15cc0d1849f0fe1 0x23c2634cc830396 0xd92621c0011886 0x204449d4c818776) (w 0x204626b84030812 0x2fa621c9a11885 0x156c2b087f10ade 0x1a9c60247198e32)))) (q (q (q (w 0x3256358882c9927 0x1362654cb1f1885 0xe0c1c78d9d0196 0x1e145ef875112aa) (w 0x3e456c8a1f0f1e 0x2f4a065c1410632 0x2964674828907d2 0xe3c10383a70466)) (q (w 0x36741a988eb0706 0x3742ef8953147a 0x179c06580a315ea 0x88418c80f91886) (w 0x324c5a440cb8282 0x32c29284c10f1e 0x35c35888cb0282 0x309464a822101f2))) (q (q (w 0x2872065cca91886 0x5f250ec14101f2 0x28a43c74a5983e2 0x2f4e57a8d9c9453) (w 0x2c7c46f8141073e 0x310c612884101f2 0x32e06588f30442 0x3012621c5e51739)) (q (w 0x130c431878f078a 0x287607c83ef143a 0x19ba4d1c5e71345 0x1745b44c058bca) (w 0x140c1bc818d01c2 0x32e4d080ca9927 0xd42118cd770461 0x2f5c6ce4c9596ae))))) (q (q (q (q (w 0x2d5c6ce4ca995ea 0x103c6b94b5795ea 0x3034687440f8822 0x6421648ef91de) (w 0xdf43a8876f12c6 0x2f7c3c7878b070a 0x258e18c89cd0986 0x130a01dc03b085d)) (q (w 0x1dbc01d4c0d8042 0x1d6c205879714d2 0xce41c282188077 0xfd42604219866e) (w 0x270c4ca8d930986 0x130413384da870b 0x26545078d930986 0xd443a5874f1386))) (q (q (w 0xfdc3d042678632 0x6be0d784d887eb 0x1bc43c9803d02fd 0x353c49d403d827e) (w 0x1e8626d8bd90806 0x155c43e815912c9 0x155c43e49658a8a 0x24ec2ee875f195b)) (q (w 0x130c3c2895517b2 0x190c19d4cb787de 0xe145c9433b93a2 0xc642a9854f073e) (w 0x31a443e4b9391ba 0x217c2a285571973 0x32c11080e101fe 0x1fc2669c0010a9a)))) (q (q (q (w 0x20fa66cc5310a82 0x2e4c6698001196e 0x32c342822119a6 0x32b25c9c0011216) (w 0x32e2656c8f10576 0x15144b288dd0296 0x407080ff10be 0x36434a4cb78a9a)) (q (w 0xa0c14483050c5a 0x217c1c3833b040e 0x125c02e85730a8a 0x1dbc54a8429085a) (w 0x1e143c586d113b6 0x15341f784c30f1e 0x32b465b84d5025e 0x10a2141c001107e))) (q (q (w 0x217c2a28573092e 0x2f7c3c583870ede 0xc641f7833b8986 0x135465b828311ba) (w 0x32c1108cad1726 0xa0e2a68001107e 0x906120841114d1 0x33ca5c9c15915f9)) (q (w 0xdf41e54cb78632 0x75405a850d0336 0x21f41d181f303b2 0x1d465b88dd1726) (w 0x1adc00286d70df6 0x10a4218840b00ba 0x1c244ca876f1456 0x1e4c3cb87630ea2)))))) (q (q (q (q (q (w 0x242c13284d90f36 0x125c08080ed0506 0x32c2a283ef0ae6 0x20fc11080ff10be) (w 0x7449d40b58002 0x16da00ec05d11de 0x1fcc2718d770c4e 0xe8e47785dd0d36)) (q (w 0x1024667869d08fd 0x2a541d1893b0af6 0x1efc65b88dd1b16 0x13643cd87970ea2) (w 0x217c065854501c2 0x2d4000822101fe 0x2d60008283107e 0x2d426c82a30f25))) (q (q (w 0x2d60008a130506 0x766c5801d030d 0x21f44938a5518d1 0xa0c00e88dd0296) (w 0x217c065854501c2 0x2d409783ef01fe 0x138e0008221107e 0x130c3c289551021)) (q (w 0x4097869d87de 0x339431f80d28ec7 0x1cbc38b85fb0736 0x1fd435d86c30d36) (w 0x84c10a837d0ea2 0x27345ef878f0f0a 0xfbc1cf83190986 0x2f7a069c90b0a8a)))) (q (q (q (w 0x34c42f838707de 0x237418c814d028e 0x32c11082650ec6 0x138c05a80010506) (w 0x21f40a588dc81a7 0x34c47882bb08b6 0x237205ac001016a 0x30f464c40d388b6)) (q (w 0x21f421c844f124e 0x242c2a985570a9e 0x125c01d80250a8a 0xc642a685450ae6) (w 0x217c485896511ba 0x2d449980e101fe 0x411080cb107e 0x153c1cf82668077))) (q (q (w 0xfa428e82468427 0x265426184c104cf 0x43d082838f26 0x2d4499800111ba) (w 0xec10980cb0002 0x32c48586850442 0x129461e403b8002 0x15cc1bec9271932)) (q (w 0x79a1cdc0011266 0x27a431989410926 0x138e2f18603093e 0x14c42a087178fe2) (w 0x24cc2ab887d0736 0x446e80010a9a 0x1514634439b825e 0x153407080ff10be))))) (q (q (q (q (w 0x2d41cd814b10fa 0x401d82210196 0x1e346738c528ec7 0x1b0c38982190e8a) (w 0x51c3b1833b07e2 0x13541cd8319029a 0x884132854d0076 0x406580b51216)) (q (w 0x32643278b1a8077 0x3fc42f85450677 0x147419d439b8002 0x1fcc112839b1692) (w 0xe6e000883f11ba 0x130a3b1c3e9048d 0x72133cb4904ce 0x3fc42f85450ec6))) (q (q (w 0x99c00088dd01c2 0xe6c26c8793132a 0x217a00ec001107e 0x87c06c426781fe) (w 0xe6e30186930676 0x186c4aa89491275 0x127c26086330f0a 0x150442f87f101fe)) (q (w 0xe6c28e85450a62 0x4bc00085e30c06 0x7600088dd003a 0x1d8e18c839f035d) (w 0x326431e867f0fd1 0xdf62f1860306fa 0x743b1814b10fa 0x88405a89330076)))) (q (q (q (w 0x364a3b1c0010196 0x151442f80ff0ef6 0xc643b1877b8a3a 0x24cc110803b003a) (w 0x7600080cb016a 0x23c41eb82f9057d 0xee00080cb003a 0x14742a282671691)) (q (w 0x116c46e814b0076 0x23c465682bb10fa 0x40658221003a 0x203c3f48510803b) (w 0x1c6201dc5e30c06 0x155c6c640b58a0a 0xf2a288c87d04cf 0x25441cc873105e2))) (q (q (w 0x1bd44e18761052a 0x7dc1c380f90de2 0x60c032883c852b 0x10e4396829502fa) (w 0x7dc1c380f90112 0x78a032c54f0aa6 0x1e3c053870319b6 0x2ae426087f1025e)) (q (w 0x2d4428e85310a82 0x12e42a68065103a 0x3e40b9890b09a6 0x19642f81f7070e) (w 0x1fc425285050aed 0x2265a889270ab6 0x158424f85050ae9 0x22429885410fe2)))))))) (q (q (q (q (q (w 0x1b52044c4d30972 0x3e41f7831500de 0x224065429583ee 0x144400e800102e6) (w 0x88400e80f90002 0xcac25d82a68113 0x19944a083650cae 0x1e6c368895285e3)) (q (w 0x35bc26c81af078a 0xe660a0831901f2 0x4044845b11e1 0x15340b98abc878b) (w 0x36741868bd68caf 0x1e3c0fa8751103a 0x151453784c110be 0x50407c86570a3a))) (q (q (w 0x78615881e0861b 0x28f416881bf06d2 0x1d44368835312a6 0x13645a481af0f36) (w 0xc640a0830d1ade 0x32c34283c511ba 0x23c4110801d01f2 0x84a00ec0010112)) (q (w 0x66c0ed41bf8282 0x76e612882a8337 0x2bec41c865d0e8d 0x2f6428e84030bce) (w 0x265450784bd09b6 0x76c65b874b0e9e 0xde2158c0f9163e 0x19f434b43c581c2)))) (q (q (q (w 0x15144938d530caf 0x113c1e288211046 0x4bc0a680250872 0x155c0e280ff0562) (w 0x2c7c0ed854f0aa6 0x7411080f90196 0x1e6c3a88cb6804b 0x94125875b029a)) (q (w 0x153c2a981c501da 0x88407c8b1f03b6 0x2dd446b4025803a 0x1b5628185748563) (w 0x1a6c30485391aa5 0x208c2a289270a8a 0x4bc0a583c51042 0xc64012839f035e))) (q (q (w 0x32c00e8b1f03b6 0x9611080f901fe 0xf162f38b9d11ad 0x10b4214849b00e9) (w 0x1b143b686d70872 0x258c1fa83850d6e 0x1d618c81c50496 0x84c0a6814709aa)) (q (w 0x88413285530a9e 0x71401280cb0d0a 0x1ab42d28a1a870b 0x19e43a887fb0ea6) (w 0x1d43cd8793141e 0x126e204897b09ae 0x76a2d2cc250039 0xe1600e8b1f070a))))) (q (q (q (q (w 0x1bc0fb84350119 0x28da046c17f02fa 0x265426184c11b46 0x186c050804e886b) (w 0x18ec06282050a62 0x1bc40583111a22 0x10a4216849700ba 0x23409a84d50496)) (q (w 0x10d4378876d007a 0xf145ce80d710d2 0x94065801d0bce 0x153c2a985570a9a) (w 0x7dc122404f870a 0x26540be857d0986 0x2bbc3cd87930dee 0x15ec10c408d97b2))) (q (q (w 0x1c4c38e8d4d0c86 0x1dbc21680690d86 0x1e143c586d113b6 0x86612584c30f1e) (w 0x862122cb1f01ad 0x10240468135027e 0x1a141108265009e 0x32c00e8245004a)) (q (w 0x6fc1c2854f0aa6 0x943428221070a 0x13e065801d048a 0x2f7c1c389e70e8d) (w 0x1a1403a824b0806 0x1b1422640758632 0x2f7c3a083f107de 0x271c4938d52811b)))) (q (q (w 0x2341c388210a8a 0x1e7a046c5070cf2 0x130429580210d6e 0x26546c983390986) (w 0x135c3cd87930da2 0x23403a8433080a 0x1a1413288390cba 0x742f380250196)) (q (w 0xc640d78147029a 0x8841cf8d611046 0x6bc0a681470936 0x2c7c0ed8319073e) (w 0x94342822104ca 0x1694065801d048a 0x21809e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,8412584591856715931796),(2,1805979735667294212),(4,66498963696980992978034821),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,12281913451),(14,9150346227178059522133),(15,981897982156111924),(16,51081027056883904763404312),(17,130868728892618215167950853),(18,51081027056883904763404309),(22,9150409306713055330424),(25,8560320698774942154901),(28,67102135280663800726134934),(29,139103590539433),(30,1873545275419820039),(35,124824173590529663033212935),(39,51081027056888302944297025),(45,855784545857036423),(47,463926292795146262),(50,23112760149145027933151611724031078204657656832025),(67,3166850113202627131669033295454382120826470417),(68,74959636293042663605313601),(76,389300641935207681905832873525591345864708),(77,1544803397369626653),(79,3523920656295416308767243135123811084408160279),(81,11400479697451006214164),(85,549711271537546043973914738823),(88,51177427936563469212387987540404125700),(90,74961296977421099234164856),(91,1135026966690889852),(93,1873554624288948232),(94,17614319630945720442027993338986151940),(95,14765719757),(100,210466129132569437224426446854),(101,9297920179767735935061),(102,1035947774888738918),(103,130868175467782954218061843),(105,1116998821802344502),(107,1491011),(108,9335183005420361162902),(109,11363649245956354228265),(110,16712122537),(119,14942159953224739758086),(129,544992735691186196),(131,207993875794555023565875363844),(134,6678405983748827086872),(144,8449599696438547423365),(149,9076798002144061571207),(167,9150287705672744869909),(188,923334691171475592),(196,8707908163813708038348),(200,972894631594926228),(205,389329884951174371177438964367626783047694),(207,138555109081153),(210,1535760461839351828),(214,1130525566757953671),(215,3468379733113528795158),(216,6715425574331791884309),(217,1319590975911280644),(220,310363441660972703317831638025889200144406),(222,12101532534548031938567),(226,548888),(228,67405731727066671241920652),(231,3837386693624247648276),(239,1914087020935282696),(240,307041168638452088749129244700),(255,869295345476468766),(256,16980312269),(257,5829873772402676318229),(258,139103791849648),(265,168797668190773967619003056965342596349972),(267,10773132750418941878276),(269,10773348927599370608644),(272,6235476935654773530676),(275,99517413433477),(280,574473093641755076055350427813),(288,3800421122591674253319),(289,163424407381515613988601249796),(290,16711491651),(291,1139536614571671721),(293,262470492295739758674184388614),(303,1139532215585505332),(307,391848903789715476),(309,1139548160047718559),(314,42041865852465045859707903882916560918),(315,8458027275215042306543025616207878),(316,139104999874717),(317,126457663250575),(318,11437445230550093045801),(319,4464580466589988864025),(320,93695551328666361425813529),(321,12655605971175900618772),(327,144297005627761391776149103903480511496216),(328,262471398990104467994314973190),(330,30528513184525032068685841),(331,105565196853300),(332,1806001728584532012),(335,487301631484059930168359232224634370834436),(337,229254953082900),(338,1878056575655387161),(339,12483674284),(343,9335083949869669654692),(344,1121522761320939574),(345,129757876101316),(347,1396163717401862163),(349,12953395359),(351,139102986313902),(357,3800484193329906098198),(359,1531362976895508500),(361,1531279404347858969),(363,10957829906074121445417),(367,1107986125795221654),(370,1108016912255041711),(376,70126220757663846895968406),(379,11216408561937858002960),(382,106115355779217),(384,936844940431990924),(385,16711876777),(387,9261373529272213880982),(389,1139538263033618577),(390,344406965306782570926325832767334095691801),(394,1878047778421514265),(401,7822243731756700311687),(407,122060287893649),(409,1032478868838883080231423868981),(413,1139536614571450532),(421,421967748591690496340153399992239440052228),(427,10330307299411780313096),(428,255034388472318876668064350216),(429,104465886920854),(433,1107989974220185750),(438,8560329699375181013142),(439,6896281735733863683899087871188998),(440,126035017979635242799349786),(443,13245217146973293191193),(444,136899466543252),(446,76473708707131127527366776),(457,761195758468890759),(458,119688268305299409180672066),(460,28412966877254317213392921),(461,9335083946570262323350),(462,11437373174605322534943),(465,2821381866108091298740016059264430161464967288),(470,1139536064882180124),(472,11437260579116945760281),(473,106115691372716),(475,972895730300870806),(476,564555063376437202751345442836),(478,67102467358087024028598414),(479,616563055420211393316076634262),(482,1121522762394681398),(486,139100368904340),(492,80273342496835),(495,7121258456353955020901),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(506,3726625139097782616069),(511,116561924366468),(512,125358017388676),(519,2150190460839210870385628521054212),(521,12027736550504854511622),(523,8191327264457945718919),(525,117661570228358),(526,126457663250566),(527,1121522765616701574),(528,100617461932185),(533,3136252751050656874504),(538,15385724068240753606676),(539,106115691282591),(540,15053020595190753755202),(542,112709740839044),(544,10330316306611169271816),(545,113809252466820),(547,10330559516384411435016),(548,120406322233476),(549,32644834507279763107266628),(550,224307217989731),(552,1603340298196131925),(555,9335097462319832473769),(556,981897982156013608),(557,12953510057),(561,130307027861709),(566,33249297426088228427325462),(571,13208337187768711651407),(572,13134568226422474448932),(573,7261870192367526714683547325997097),(575,36876037982436770821087254),(577,14765719759),(578,1062977070844739758),(579,9298230997419579277484),(593,932341890560434316),(595,119860794368133),(596,262470492369558261266127536146),(603,981902380739747986),(605,9076843046387410395302),(607,136900539498520),(610,1932094823381630996),(625,626466879072862071085772038294),(627,67103352950438941372235908),(630,11363464594523139842073),(645,15089819494548301324294),(647,15385052988466640101453),(648,74959230527714089452642324),(652,7261652348774667755353967336112166),(662,7261830578286269596025549368918039),(666,139102919524565),(668,16980336797),(675,139102516584605),(680,1540281106178498585),(682,1581215),(695,1117014217448464504),(704,9224480048822248685746),(706,12544240888116389650452),(714,128106796458149),(724,1581239),(731,1071984270166769830),(733,1139536611954204825),(736,1544748417559986184),(751,16711999657),(756,1117020816129425449),(761,1531292599561445461),(762,89464348029149190027550728),(763,107598235323386772274356229),(764,139103052849180),(766,13134644787616005505101),(768,1639378441399271468),(776,1135037413527748780),(780,1648378493358686254),(785,131407076245678),(792,12101532530699741241369),(802,16712007895),(811,16980345051),(833,138555311210687),(835,22885113957),(836,1878068121399910453),(844,1950163645703274518),(846,41209779968758932740073175661173973012),(847,14899937425),(848,815235655193903188),(852,105015844151461),(853,108202919607636518030991401),(859,1751936540138848260),(860,1396146123605008409),(861,1769950938648330244),(862,1787965337157812228),(863,886454532439467932373360123940),(864,15384809751750262292499),(865,1823994134176776196),(866,1842008532686258180),(867,229254349103172),(868,9224412492627606724791),(869,3800452665381587591190),(870,3514653),(871,8377645419075637552215239942283286),(872,3547445),(873,1040457421158785193),(874,136904097530009),(876,9335183005420965167254),(878,6004316231099598000573751083728900),(879,3547409),(880,1139510222534189204),(881,11363433064927097757716),(882,14499618272979467206722),(884,14905446628856040955950),(885,1139538264443093156),(886,12953313425),(890,3514649),(891,3547417),(894,3416349),(895,227806659411204209047674978316),(896,9297848145814540156980),(897,3547421),(898,74357498236005667501957255),(899,3514655),(900,3547423),(901,9076667379610442629270),(904,3252517),(906,881489780646664006359073988676),(907,344406966037080567924654621496808607760504),(908,1117011465515278456),(909,1071984268623077545),(911,31133049881309741005873172),(914,3481897),(915,3547433),(916,307041169708493860410606764060),(917,1783483730447679532),(919,1819512527466643500),(920,1842030525603495980),(921,70121534924342116850786389),(922,32038895664264827462058000),(924,1139536063003795624),(925,12953510033),(927,2531609),(931,9335160514364219031750),(932,2548009),(936,3547447),(937,229256362475570),(939,1139540463466348708),(940,139104999653550),(941,188022327271431),(942,13134550211474074664996),(943,614088385706306278547124330616),(946,3219821),(947,3252551),(948,15053002578593220976646),(949,125355667783744),(951,3481929),(952,3514697),(954,237502699683890),(955,1139547607808778304),(956,14610298737421724516418),(957,626472621433219885376301604914),(958,80273342496875),(959,810733705034899477),(961,1026900988382969956),(963,1535784104560877606),(964,1697904892972556313),(966,3514709),(968,130857454657712),(970,68916815471344631917691028),(972,257522661221262928768196198422),(974,954843394345042004),(977,1026940575633998021),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,684627416702812184),(985,3416421),(986,3481957),(989,16712007893),(991,3481959),(994,1747464832456163372),(995,8412526029114077519893),(996,119860794556553),(998,12953534641),(1001,657604719426961424),(1002,106115624288401),(1003,12101519022650443505689),(1004,227057339220018),(1005,3800484190580992409622),(1006,881506399244266231986032812052),(1007,107598382910851808959569961),(1008,9187591054926460166291),(1011,16913006713),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1017,9150409303414520447096),(1018,3383679),(1019,8560329705973257527462),(1020,4501501001627026833430),(1026,1540287703248216083),(1031,16980418747),(1037,17613609726801645310645872814238875652),(1042,8486371561550054678615),(1047,31133566403654604560826376),(1048,1004414879170551860),(1058,3837377681477190942728),(1063,609136020754362200886062203014),(1064,8560320691076280426660),(1070,89464348038150891925479432),(1073,26297272829385728552280084),(1079,711649014467035166),(1085,74357424264358147099312296),(1088,112713163579546),(1089,107598235332395619655786537),(1090,16980418717),(1091,126455112474729),(1092,1396163716932083743),(1093,83572547723273),(1094,33249297426094277419196438),(1095,106115355779241),(1096,71939646596761015184359593),(1097,4464580473187864035348),(1098,136903493329049),(1099,136901345616020),(1104,1139532214645030940),(1110,117661570228375),(1116,9187451443338011680916),(1122,16980476061),(1126,36573843105737397166587924),(1127,1035926876180766772),(1133,130857722839185),(1137,959366238378991749),(1147,1121522215525195945),(1149,1026937271394050132),(1150,1040433780048076967),(1151,122060556402895),(1152,9076798003793396162710),(1153,1026919679208005684),(1154,16980222149),(1155,1135032458745421929),(1156,26296424243129542303277076),(1158,1116972980930379896),(1160,36573843357940076079423508),(1165,119989097627488584571437060),(1171,14765645983),(1176,125906363785385),(1180,10330568516986596392967),(1184,105015642783903),(1186,31435871794173688448458793),(1188,188023401332823),(1189,16712122473),(1190,1265563178176659478),(1191,28412966809682178847457288),(1193,11363577188362450542617),(1194,3383639),(1195,31435281358738545006813192),(1196,3383607),(1197,2547993),(1198,1265545583842967574),(1199,18740379584583234373206036),(1200,3136194219649335025689),(1203,10330568524683647590420),(1204,12148162693),(1205,2810137),(1206,3468379716618840883220),(1207,3468379716618840883217),(1208,1004414879169675294),(1209,9335115471769868869780),(1210,1396149973036736534),(1211,11437373172956055117855),(1212,1540278906014588959),(1213,468430991934480446),(1214,1067452076055625780),(1215,1067469668241670228),(1216,139104932896988),(1217,126455179427904),(1218,13208364209916567396422),(1219,990909030104211609),(1220,4464580491881843449881),(1221,188571948974100),(1222,3468379745758919294996),(1223,2941271),(1224,121510263562405),(1225,1139540463667945636),(1226,3416405),(1227,8597047495454515265576),(1228,1139538264443338948),(1229,968378385771675798),(1230,16577372308),(1231,981897982155915292),(1232,1581225),(1233,59489606058290455483288988573741277252),(1234,1387138925356941332),(1235,9150274193224595308596),(1236,16980418780),(1237,262470492037476332793191841836),(1238,74357461301979076927676551),(1239,16711876791),(1240,12147990675),(1241,14295670931),(1242,12953567401),(1243,16980590685),(1244,3088693),(1245,70126147164355531113824388),(1246,16711868629),(1247,9335025395928627650708),(1248,6715317487940734992405),(1249,3416373),(1250,16980345037),(1251,16980222109),(1252,257522661737870855769774653481),(1253,3136252766445698842644),(1255,2924885),(1256,31435797993682745161973780),(1257,1071983718196240553),(1258,16980344941),(1259,207264116547604),(1260,1387141674270367764),(1261,3383655),(1262,2941285),(1263,1139541563179573456),(1264,7969961814377993781383),(1265,1139532766012637389),(1266,16980590749),(1269,16980566236),(1270,968358042658701342),(1271,968374537145335958),(1272,12282405012),(1273,136904768807128),(1274,1396151622304153638),(1275,1107991623487602863),(1276,12953444519),(1277,9076816018191838306482),(1278,9335047916675275423808),(1279,76473708675602634486554776),(1280,125906363785389),(1281,16712007911),(1282,100617461989524),(1283,107603732989052392986918980),(1284,1139531116677685405),(1285,1396149973036736550),(1286,9335174025162966974676),(1287,3514711),(1288,1400652473018236948),(1290,31133566511758590756814889),(1291,125356876406952),(1292,107599010100150317097918532),(1293,1396151622304178214),(1294,30528587061579918269128729),(1295,1026926273861558336),(1296,130857454665901),(1297,136904768676053),(1298,1400671166997774358),(1299,1544764912113598486),(1300,1535745066797269000),(1301,186923755470933),(1302,810733700538114069),(1303,257522661627167863981518143513),(1304,12101519014403300991001),(1305,14765719697),(1306,1026919676791791668),(1307,1026920776303419446),(1308,12282405028),(1309,981897982156128310),(1310,11363577185613537116185),(1311,886458763938104537795170590758),(1312,12101532525202183102489),(1313,75566055071195379098968221),(1314,1261083214357930004),(1315,1391629878721413128),(1316,5132063712668711650903580853895288),(1317,1040432131384615062),(1318,12282404997),(1319,11363577184513824161817),(1320,1481701871268839432),(1321,180875367579668),(1323,92368640614409),(1324,10330469432297236119572),(1325,15827545123067422515222),(1326,2398324448454548594696),(1327,2793753),(1328,2810165),(1329,257506036793998641153001570312),(1330,154487222747158),(1331,3210048751038095368212),(1332,3210048751039303434262),(1333,12953510047),(1334,15975263202941212065817),(1335,3394583733124747935764),(1336,3800421122591070298132),(1337,574472489769213077312093102117),(1338,1126004372998119578),(1339,6715326459403781218327),(1340,8560320698775009263749),(1341,9150589483137300160632),(1342,10920927384338228887560),(1343,936843839980814476),(1344,8117351113336036761748),(1345,999903581552361495),(1346,10920927384338228887577),(1347,954848893111279751),(1348,2941225),(1349,990912325216346260),(1350,15975159621249294188566),(1351,8191327264458348617881),(1352,1108009767241474203),(1353,113260906021007),(1355,995408780232728640),(1356,118211795779732),(1357,2924887),(1358,9076694401208206639236),(1359,3210048751039303434271),(1360,1337586683192967176),(1361,10920940892388331929625),(1362,1026918033095172228),(1363,1117013664538263672),(1364,1540287703248265241),(1365,41210571104068828448880504870070820984),(1366,1531292598487195668),(1367,1531292598487195673),(1368,1139547610292093109),(1369,7822122132367738052740),(1370,16712122597),(1371,2040023),(1372,614065413200864267834006970390),(1373,139100369068205),(1375,12953567377),(1376,1581229),(1377,2150128559605231334346751075393563),(1378,16712122581),(1379,16712122599),(1380,2040039),(1381,1121523316177813670),(1382,1076465326785740958),(1383,9076770979996205965510),(1384,1108005919353659590),(1385,186923755413524),(1386,12148162581),(1387,9150337241971252297848),(1388,12544812896396356616212),(1389,31435871780660139646042134),(1390,11400326545377130127382),(1391,8412706181899628028052),(1392,12544812889799286751252),(1393,1107994922022486151),(1394,9150409318807683252344),(1395,32644834507279762436161544),(1396,33551491928950896100589612),(1397,9335097462319832539309),(1398,118758464233607),(1399,3800443658184345960468),(1400,16712122521),(1401,1261030437330010132),(1402,11474266673745844420628),(1403,972877037260972165),(1404,1909574075458969631),(1405,16712007833),(1406,84122706968597),(1407,2924825),(1408,32644834507279763912695876),(1409,16980590701),(1410,1121524412534521910),(1411,14899937487),(1412,118761685909663),(1413,14497276111),(1414,120411020517533),(1415,14765719633),(1416,1035927981732978822),(1417,1107986125592780823),(1418,16711999704),(1419,16711999641),(1420,118757524684933),(1421,1139536614974103716),(1422,139102986346644),(1423,16711606441),(1424,76471236478569904392020036),(1425,31435797993686594593783844),(1426,9076843046387409543207),(1427,138548666638360),(1428,14899970255),(1429,1139541013222080686),(1430,1108007568553975958),(1431,12147826821),(1432,121510263562372),(1433,8523251546600475107475),(1434,16980590821),(1435,138552693170260),(1436,12544240884268098887705),(1437,138550679904310),(1438,1396207697397170198),(1439,139101174407316),(1440,841874186793285181288087486549),(1441,9076843046387410083975),(1442,116010624778388),(1443,118761551470745),(1444,3468402264857574031380),(1445,15235195044),(1446,124806717800596),(1447,968391031027835033),(1449,1040457422433992870),(1450,12101532530699741241361),(1451,477871152436927623944476999700),(1452,1581105),(1453,10920940892388331913241),(1454,31435871731106798842986518),(1455,8191210148874180280465),(1456,136352327770232),(1457,1031423832416747653),(1458,31133234447846164322787348),(1459,1040435979809628310),(1460,3837305611787383767048),(1461,9297920205609078169724),(1462,990882638268104837),(1463,1612345298226176038),(1464,12953567281),(1465,70126147164364328347664516),(1466,16711606425),(1467,13208364209916567371863),(1468,138550545686580),(1469,14765719647),(1470,1531292598487392285),(1471,136352395354232),(1472,136351723749440),(1473,9076870068535266418886),(1474,7969952822021810364549),(1475,2765606853607532332488949450314181494238814230),(1476,1112507869511753861),(1477,2150158272886700134584116373004294),(1478,972878135497531540),(1479,9297978755151536250903),(1480,1130533264211607716),(1482,8486322015906839584791),(1483,1135032458745126981),(1484,125355601207437),(1485,1121500773102297238),(1486,16712007863),(1487,1265562078530797588),(1488,27808430103891370167140360),(1489,229253879201812),(1490,2150190453584401461496005454520324),(1491,1139536064815734952),(1492,13208364209916567396439),(1493,10330568524683177787400),(1494,26297272829391227653955609),(1495,76472970621129420695609365),(1496,1396149973036507155),(1497,3800484172986658979881),(1498,186926976639044),(1499,1026940575633997924),(1500,229254349103124),(1501,154487558414356),(1502,27808430045344025523986452),(1503,16980345019),(1504,108202698242201285109932073),(1505,108202698242202934377373737),(1506,16980345005),(1507,8117540287063797440645),(1508,1540282755445891091),(1509,981897982156210240),(1510,118761551691933),(1511,11437229051169969717255),(1512,106115154444447),(1513,215427258796966970960635936788),(1514,11437260579116744433689),(1516,188023401275414),(1517,8412706206641659748509),(1518,9150553421901131186296),(1519,3136252770294190981140),(1520,31133566489222998084861974),(1521,14764728401),(1522,10921215642751927107592),(1523,1603340298196131876),(1524,886458763716739087169086742566),(1525,9298127387684947132540),(1526,11437229051170506792998),(1527,9113736533434378395812),(1528,31435871731106798842855431),(1529,136903963312281),(1530,10773348927599706152964),(1531,99517480640660),(1532,1697874653382606856),(1533,4464580457792821968904),(1534,1396170314471628822),(1535,1540340479806595097),(1536,13134568226422474448964),(1537,972895729159970963),(1538,136905708314793),(1539,2535563671855448907461402672087084),(1540,1139531664151838868),(1541,10330361342607443001351),(1542,1531270605033340933),(1543,12101532530699875459097),(1544,108312969494662),(1545,1261030437799796756),(1546,1139546510713069736),(1547,121509860581523),(1548,8412417914134711181333),(1549,544992735825420310),(1550,76170185763930494244798588),(1551,257506036793989633953746812936),(1552,206716307021865),(1553,74356870862035935812698271),(1554,16711491737),(1555,1603340298196131908),(1556,11437229051169768464409),(1557,24093073512),(1558,14905446628855839596585),(1559,9076843046387410460847),(1560,981902380337037398),(1561,31133566412661804285370376),(1562,31435023095294520595759112),(1563,981897982155816976),(1564,117110270763165),(1565,89464348038150891455676424),(1567,215421516141055859897210675204),(1568,2029313002488157380616),(1569,136904567087273),(1570,9150661547879103561848),(1571,7221379694600490660604196099366980),(1572,8412688192243149996164),(1573,74961001793487122862399608),(1574,1607802660835196936),(1575,1026921332502528168),(1576,3837314617886254366727),(1577,2150170653798582344832527269773318),(1578,8449563661043385049253),(1579,2941239),(1580,18740379517029239962648584),(1581,74356907868128918665355417),(1582,1878059875465732164),(1583,116561185243190),(1584,3136252754899148898312),(1585,626472924218568077831166369961),(1586,1914087021606387720),(1587,609136625549340423124380074134),(1588,74961592161355075605921912),(1589,1581201),(1590,609136625549358428175966994566),(1591,16577372324),(1592,767589927709886204974876516390),(1593,8523395679932774531204),(1594,117110136520861),(1595,7895918079571503816727),(1596,9335115471769868869828),(1597,130307430326404),(1598,1477290084553752584),(1599,76472712362189545466503193),(1600,74355690216367624021074070),(1601,14899847325),(1602,936845489248256133),(1603,139102651064516),(1604,16711868569),(1605,62871669684270893469147278),(1606,1139548161255579816),(1607,1121488676460085288),(1608,136351723790456),(1609,75261277650294345663299652),(1610,1396221991048331286),(1611,1139529467276329108),(1612,139105000005852),(1613,524940984517692547101650657412),(1614,534854176681308411147693768848),(1615,1121524411594997800),(1616,130307766059224),(1617,138549739921448),(1618,136900472651816),(1619,12101532542245754421256),(1620,3914940834695873616516417404977172),(1621,999917878961578119),(1623,126458804101254),(1624,1540282755446136863),(1625,1396163716931960863),(1626,118757524668551),(1627,1396151622304178198),(1629,1044961022799421613),(1630,227055460081686),(1631,1139541009127735336),(1632,1062977070912282788),(1633,116561924366485),(1634,609123930057148854216512536616),(1635,136905708331237),(1636,16711999717),(1637,37480722203628425615786021),(1638,56826646987983072070380302455355416580),(1639,272378244514564324466885181462),(1640,139104060407987),(1642,3837377684775725465620),(1643,463926292660912148),(1644,1139547059999326328),(1646,120960709206164),(1647,227054990180374),(1648,16711852215),(1649,16980476117),(1650,32644834507279763442794516),(1653,1540278906014588953),(1654,16711983287),(1656,3088695),(1658,136905708183705),(1659,990910679573217413),(1660,972894631259308180),(1661,108314043252870),(1663,10330415389651731947542),(1665,14899970129),(1666,15385134050507932082197),(1667,1139538264443338916),(1668,10330568530181138620424),(1669,1396146124611641369),(1670,1139529467276443844),(1672,14899970193),(1673,136903493345433),(1674,1108010315185176726),(1675,977398225181523992),(1676,9076770979996205637767),(1678,8560081976655523029127),(1680,8523368657784919343254),(1682,16711983320),(1683,9335165015764084760708),(1684,229265019519026),(1685,139104127328388),(1686,981901280825409620),(1687,252559716987521837668862312452),(1688,1121523860765065240),(1689,11363577188362316300317),(1690,125906632220841),(1691,1071983720276615337),(1692,7261914758208941015404388179845157),(1693,27918278760),(1694,136905708339413),(1695,1261025489527685137),(1696,14497210527),(1697,71335183677961894102401192),(1698,25233924137),(1699,9335115478367811158228),(1700,8412679160296561352741),(1703,1040457421293019305),(1705,981897982155882520),(1706,1860038328989442073),(1707,76170517971993845298725020),(1710,3800484190578979160089),(1713,18858582120),(1714,4464580457792821968916),(1715,3800484194429417340950),(1716,12282404885),(1717,10331000939517107707912),(1718,1031423832416788613),(1719,3468379729263694389268),(1720,13134550210374361849892),(1721,262470492037476332790507159556),(1722,11363649242107862130708),(1723,1044931881915957381),(1724,954848886466486293),(1725,120960709165209),(1727,10330361346455935025169),(1729,4990047236500344315675665480597638),(1732,4464580470438883541014),(1733,824251650810216583),(1735,20871848040),(1737,11363577191111095369757),(1738,136904768659609),(1739,1130524467044843668),(1742,11437373172956055117849),(1743,188022327074841),(1747,67102725657544451289243783),(1749,9076870068535266394151),(1751,89464348029142593159110664),(1752,9076870068535266394247),(1756,22885113960),(1758,93694149344588813329276937),(1759,122060086575261),(1760,1139529467410686085),(1761,972878135497531528),(1763,107598235332395620796637225),(1765,1072180899449401205105204060198),(1767,28412966809700321191993352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c03ac5450e8d 0x130c3c786d11b26 0x149c0ce81c0811b 0x1c0c046831b199a) (w 0x100c25484c30f1e 0x1bec1c384d7080a 0x7dc0c18069000a 0x136409a803d0de2)) (q (w 0x161cc84350f26 0x148421180850dfd 0xc4425580c7000a 0x60c02e806f1016) (w 0x1d4425838703ee 0x1bc43c984d70806 0xf145ce865d086a 0x161cc82450bce))) (q (q (w 0x135c3c98b1f0869 0xe6413380050812 0x32c110804f0042 0x311a002c025003a) (w 0x1e4c33a89950f66 0x15ec1f78bd908fe 0xccc33a8c468043 0x14b2012c9950f66)) (q (w 0x4fc36187bd0e3a 0x8410a8025026a 0x3e40e783ef0af6 0x4ec52c403d8812) (w 0x1ef42fd89a2809f 0xfbc01240758eda 0x191c59a40258af6 0x23621b83d0810b)))) (q (q (q (w 0xfbc012807519c9 0x33c13b40758af6 0x25ec3cd87930a42 0xea44bc8aef17e2) (w 0x191c13588230296 0x1dfc03a8837180a 0x71411083311042 0x32e2ef88390812)) (q (w 0x27941eb867f111d 0x309425f882d0196 0xf442f28ad88197 0x8cc02e82070512) (w 0x26541a9817f147a 0xe5c3a886f70da2 0x13640d7879b0f26 0x33e0a0831901f2))) (q (q (w 0x67607c89b71691 0x8840a080f916ad 0x14744f58c04837f 0x6fc03a8b6511d2) (w 0x1d611080cb01f2 0x33c03a882511d5 0x1d62ef82210196 0x33e4348c4310e9)) (q (w 0x147422d898111a9 0x135c3c989950982 0x1e4c01280f90812 0x3720dfc40909ae) (w 0xf406741db8c8e 0x155c15d826510da 0x32c1108075037e 0x2e7401e8996819f))))) (q (q (q (q (w 0x19a406788cb11c2 0x32c110807504ca 0x23ac22d88d68197 0x1d603a80cb0bbe) (w 0x1cf4065c9db0d7d 0xc6410782d70672 0x6fe106834a819f 0x90210aca2709b1)) (q (w 0x21455a4219829a 0x324a120c8a7010b 0x102401083ef025e 0x9164138afb193e) (w 0x25544ed847b09ad 0xb7415f427792b2 0x147416bc3d707a2 0x2d6413843338982))) (q (q (w 0xb5a1a5cafd00ba 0xd2c41083858a8a 0x1c843c2833301fe 0x8ec534812f04ee) (w 0xc6403a8409048a 0x22a458b8826848b 0x27943768c9a8697 0x19740c68b19172a)) (q (w 0x2bc428183790c8e 0xfbc4e543c5825e 0x1a641e84433841e 0x12e41e283330f1e) (w 0xcce18c83490662 0xccc41b8cc91071 0xcce1a583190866 0x19741a5c9e510b1)))) (q (q (q (w 0xf1607f8af10c8e 0xccc1e28ac91071 0x792122c24500ea 0x102c53441e5886e) (w 0x27c19a43338472 0x1b4413e83a5037e 0x27e18c87510e4e 0x188424784930779)) (q (w 0x11ee58b88ea878b 0x85404f879b1291 0x228428185710a9a 0x40407686b70eaa) (w 0xc6410c868501fe 0x714416847b0476 0x27e03a8245113a 0x15c4241855b1795))) (q (q (w 0x21ac260851d0402 0x102413b8a9f0f0a 0x11ec11d809f0a06 0xc64122882d113a) (w 0x176c41c409f80ea 0x1dfa122c6610cde 0x73a23dc331070a 0x2ad441b41cf841e)) (q (w 0x1984122847b039e 0x235a122c8271056 0x11ee3378a030cc2 0x16a423d85db11ad) (w 0x1784496447f813e 0x279442544938bb6 0x3fc57886470cc2 0x126e03a809f048a)))))) (q (q (q (q (q (w 0x226c0e78b0515f5 0x91423f849b16ea 0x232a0e7c09f00ea 0x73c416824596ea) (w 0x1c9c065409f813e 0x83c2c587b90f62 0x191c64640cb8af6 0x11fe55a8738839f)) (q (w 0x272224dc3ef1641 0x10da25fc8bf146a 0x141e1eb83d11576 0x73e41481cf08fd) (w 0x28d444c89c91181 0x147459a8c15117e 0x2bc432e86470d2e 0x73e04f8075039e))) (q (q (w 0x73c295c7771169 0x3441b0409f813e 0x2742296c261039f 0x2f4a2bec4330c86) (w 0x10ca2d2c0f90282 0x5fa219c31901f2 0x1e6c51e86f704d2 0xc6426c80a3042a)) (q (w 0x136233ac0f90282 0x1b3c37746798b82 0x824134873102fe 0xe941d38353147a) (w 0xc642d28af50146 0x15f234cc0f90282 0x19d22bec20f07de 0x10d43c946758d32)))) (q (q (q (w 0x10d620480f909ae 0x10d22e0c5c117b1 0x153c12544358cea 0x4d45b484350aa6) (w 0x102403985c1027e 0x15f433a88d7086b 0x1a6606b8ac701f2 0x201c33f83970fa9)) (q (w 0x2bd403786971b3a 0x5045b285c10a3a 0x3e434c88a91136 0x155c33c4699958e) (w 0xf6c12546cf8276 0x1a662d486988daf 0x2304459823b1ab9 0x1c4e070849b0dff))) (q (q (w 0x1a14516897d1189 0x1c4e0708713167e 0x22ca38ec0730b81 0x1c4c23f88c114e2) (w 0x2262389c6991592 0x11fe34c871308fe 0xf5c32989f7057d 0x27c442489e50a8a)) (q (w 0x2aca389c0e101e6 0x8a42c9870b118a 0x27c451c8739149a 0x1cc36781ff064a) (w 0x1c4c33781730972 0x331411483b283ff 0x27c451c8739149a 0x11fc0ff8899064a))))) (q (q (q (q (w 0x7fe04f80750d32 0x130223fc4330ce9 0x162c3db878d136e 0x83c2bd86950bf6) (w 0x3e423f88d711aa 0x155c0f4896c8b17 0x3e421a45938276 0x160c33a88d701ae)) (q (w 0x198432e86470b16 0x8221ac09f03fe 0x9ac453458b8282 0x6742ab88650b16) (w 0x10d444d88a90282 0x1974323809f00ea 0x22fa0cec1ff0cc2 0x198432e8c150dfe))) (q (q (w 0x155c1d481ae886b 0x191c59a8434835f 0x6740ff809f00ea 0x9ac2c98864886b) (w 0xd0460a884701c2 0x67421a889913ca 0x1d40ff86470c9a 0x1b8c3f7419d813e)) (q (w 0xc6457a835283ff 0x27543ee44358282 0x3e42be889c8b17 0x164e0ce8075013e) (w 0x293a34cc0730cf1 0xfa42548a73063a 0x175c2bf84c309b6 0x1bbc475899512aa)))) (q (q (q (w 0x153c0bf85c10de2 0x3e447080a30d32 0x23aa051c07311d2 0x255426b8409198e) (w 0x26a428e84c10f0a 0x27c07c859311d2 0x92c5b44699833a 0x1a642a9854f09aa)) (q (w 0x1cc051813f026a 0x3e4470889d0b26 0x14ac0ce8075013e 0x3e421a40a3833a) (w 0x23ac465823b0a56 0x2274051865d0cc2 0x1d603a809f033a 0x24bc04fc3ef19c9))) (q (q (w 0x22ac38e89368147 0x24bc602819d8bae 0x17bc2f5866f013e 0x92e578883b01f2) (w 0x4ec46c8a6b10f1 0x10d6578883b0282 0x38407985f91639 0x24bc47b819c8b27)) (q (w 0x12e43378593013e 0x2bc441d85ef0bd6 0x92c461419d886a 0x1d44768435033a) (w 0x1a243de8b76833b 0x92e2f785ed0be2 0x140c4d08ab10e71 0x155c1d487f8886b))))))) (q (q (q (q (q (q (w 0x20ec0a0808d10f2 0x31bc34a82c3086a 0x24dc46c824b1186 0x674323865d0cc2) (w 0x1d42f885ed11da 0x130a0cec94b00eb 0x1b444ca8a3d0b0e 0x50426c879b0f26)) (q (w 0x1cfc0bf424b81f2 0x17444d088a88b0f 0x67403a85c30cba 0x12e4506892c8b27) (w 0x17e632e86490b7e 0x1a662df8a0d114d 0x172c34c8a0d0ed5 0x1d42df84b90bf2))) (q (q (w 0x164e2c9819d0c92 0x28322fcc9831151 0x12e42e188e90b7e 0x1974475864900ea) (w 0x312a03ac19d0b26 0x6220cec87d124e 0x15fc30185d5138e 0x6be0a581ae8313)) (q (w 0x351a2c9c90507fd 0x19262bf86030baa 0x6bc34cc55510f9 0x1c2e00080750632) (w 0x1c2c389c5a911b9 0x2432385c0750002 0x1ce4463471d84b6 0x1d4000801d0e16)))) (q (q (q (w 0xc640d7470b8b06 0x2aec40782a68e5b 0xb761e883d705ba 0x1c2c49984b90c91) (w 0x1c2e03a80011276 0x22bc32485d11265 0x1c2c03a84b91342 0x1ce2398c0751276)) (q (w 0x1d564d0874185ba 0x164a02ac0550b71 0x16643b1c5970456 0x1744499857f0c06) (w 0x2684457476b8b7e 0x221c32488a68eef 0x8942c985968f3f 0x8962bf8b1b0c06))) (q (q (w 0x174c2e689a10f3d 0x1cc438585938972 0x22ac112892e8e17 0x42df85d30b9a) (w 0x12e4385893f126e 0x1efc35f470b80ea 0x1cc6107874d0e4a 0x23743d0c72d10f9)) (q (w 0x1f5603a85a90aaa 0xfbc5d3851d1391 0x1f762e582650b06 0x1f763ee82dd1265) (w 0x8842e185bb1265 0x1f5446387dd115e 0x1d441f893f0e16 0x1f542e380008fab))))) (q (q (q (q (w 0x1b4367470b8e16 0x1cec1da881d10fa 0xf441cb85a511ba 0x1745c345a581f2) (w 0x504186824b0cf2 0x92e49f801d01f2 0x1d438585a5118d 0x12e44ff814e8b4b)) (q (w 0x168c69486968d9f 0x136410a851d0f26 0x3e40a083191692 0x1d449f801d01a6) (w 0xc3406942158e16 0x85603a870b042a 0xcf2186c6891185 0x17442be45a38e7e))) (q (q (w 0x854125893a8d13 0x22bc069870b00ea 0x34e03a88c70b4a 0x19e421384251319) (w 0x2f4a10ac1410002 0x50407c82150d4e 0x240c11288c0842b 0x89446b424b8b7e)) (q (w 0x16fc25c845b11aa 0x174c3cf85c70002 0x85425c80010b9a 0x17342e3879f0496) (w 0x12e406980010ba6 0x147438a40d38e16 0xfbc4ca87b31456 0x125c2a68574842b)))) (q (q (q (w 0x1db43c987d709b2 0xfbc21580e1042a 0x5cc26984b90a0a 0x24ea125c14100e6) (w 0x19e4365814f0312 0x50403981730972 0x5fc28e8bba8313 0x6242a686cf0ae2)) (q (w 0x12e4282824b1266 0x1d4069817309a6 0x626385814100e6 0x92e2e5876b1275) (w 0xf3c22dc80f0f99 0x1ce451c82290766 0x994125818911ba 0x34e03a80d30972))) (q (q (w 0x1dda0c4c22310a1 0x2069c07501a6 0x2f2a069c0d30b26 0x2cd431a867d0c36) (w 0x350c2cb82bd120a 0x23ac301857f0b32 0x9942e785c911d2 0x14c44fe424b8b7e)) (q (w 0x23a411288ea879f 0x22742df85cd0b8e 0x23c400084b90496 0x2112c07501a6) (w 0x34c03a88f10b9a 0x15fc2e388ea8b27 0x174c44e82230b32 0x16fc2c988e90c06)))))) (q (q (q (q (q (w 0x1d406988f10002 0x115c06c4075844a 0x187415340d38c9e 0x89630582a681b3) (w 0x193c33f8c2f0d36 0x18ea2c9c69708af 0x25041b282e305b6 0x1cc413e42e3854e)) (q (w 0x16964158839073e 0x215a23cc5c508f1 0x112a365c859128a 0x112e24b85fb0806) (w 0x322158c2b11071 0x1e4c0de84d70aae 0x102401080250eda 0x3e45ce85db0562))) (q (q (w 0xd242e8857d07de 0x32661782a68043 0x28a2367c64f0cfe 0x14741d684c103ee) (w 0x4bc2e0470b80ea 0x194c367892d05c6 0x95420f42e38cfe 0x18b42b682e90bb6)) (q (w 0x187c056849505c6 0xa9c4a0849f0ac2 0x19fc3058609176e 0x1c2c34b869b0cfa) (w 0x1f1c133807310ea 0x1d40108b75106e 0x4fc62940218cc2 0x2b625484db09ae)))) (q (q (q (w 0x1cca12aca030b49 0x191c34b834b0a3a 0x95428189f30cda 0x17442be80f901fe) (w 0x1514365425580ea 0x328434d42e38a3a 0x176c2d2850305c6 0x3fc07c802104aa)) (q (w 0x95603a85d10afa 0x364c26b83ad16f5 0x9dc3a7873d141e 0x124c171c40904fa) (w 0x1d41cf83190b7e 0x24b42e582e28697 0x20dc281834b13e6 0x235418c8675073e))) (q (q (w 0x1d40108255125e 0x1d1c63f81828043 0x2da43c784030dee 0x176c51a807515c2) (w 0x151422b89e484ab 0x176c12a8a2d05c7 0x9565ba88290cc2 0x15ec28e89d515cd)) (q (w 0x95446088cf097e 0x1cc45f85d1146a 0x162212acb751052 0x149c3d986b70f8a) (w 0x30fc3de814d028e 0x8441dc8b6f00be 0xa3c2bd823b0416 0x2b2446086ff097e))))) (q (q (q (q (w 0x28d42e882551166 0x8446188b7117e 0x193c6a340218d0a 0x17e2f08603166a) (w 0x2a0a010c0850041 0x201c0be8941014e 0x186c14a81f71442 0x15ac2b28459108e)) (q (w 0x3e42a085310a8a 0x1bdc02788650b26 0x3e426180750f1e 0x170c01e404f87de) (w 0x176c02789f2807b 0x2dd4413803d1152 0xf644f83490cc2 0x135c24b854d0da9))) (q (q (w 0x943b687930852 0x2b2445485c30812 0xf444d8a1d104e 0x90444c807507de) (w 0x199417140218042 0x122412b85bc804b 0x19fc2b987f1054e 0x18ac312864f0cfa)) (q (w 0x271c34d86970c16 0x217c01286650a8a 0x672012c68901fe 0x1f7c3dc8751073a) (w 0x271c34d81cb0bf6 0x174401288dd0632 0x217c2a280e107de 0x9603a868901fe)))) (q (q (q (w 0x1dc426b8be30851 0x371c3d887b712aa 0x1514012893b0812 0xfbc34480ff10be) (w 0x185c5bb40258ba2 0x17540de893b0fde 0x16742cc83e90b7e 0x1dbc371833d040e)) (q (w 0x1e143c586d113b6 0x3fc1c384c10f1e 0x1dec2a2864310be 0x2cd44d4864f0a3a) (w 0x180c03a890b127e 0x231c45780251266 0x175466040218042 0xf636186e8804b))) (q (q (w 0x1a4a027c67f1655 0x1a6a0cec60d0a92 0x3202027c697009e 0xc646c941bd84ae) (w 0x9566aa86ee8483 0xcd2027c545009d 0x19940de428f8412 0x37c28b84b6837b)) (q (w 0x37e19586c906f6 0xcca031c06304e1 0x13d45474295829a 0xd2e1928d6c8667) (w 0x220a1d6c4f11b81 0x199461743b98b8a 0x115e2e4885c883f 0x319a25bc5d11b8d)))))))) (q (q (q (q (q (q (q (w 0xf7425444bf8cc6 0x2ae00680aa8953 0x2fc2207c3dd081d 0x17140654517829a) (w 0xdb62ee836c8197 0x1afa2a4c5c31a71 0x1114555457d841e 0x164467b84008b27)) (q (w 0x192c26484670ce6 0x191c29e869309fa 0x170c5d44467958a 0x16661f78a148b23) (w 0x164a055c4450155 0x1cc60f4593822a 0x1cc5d545a583ee 0x189608a899c8b83))) (q (q (w 0x2e9a315c78715a5 0x34296462d8a8a 0xd0462781290536 0x4a61928661149a) (w 0x4a2284c5090e51 0x2b2402f852d8c5a 0x2da233ac1730972 0x172c02f86bf946e)) (q (w 0x19d456488d70812 0x24da33ac0730972 0x100c254892f1596 0xadc67582330986) (w 0x25644aa8ad306aa 0x1bc4377854f132a 0x5042e08a710cf2 0x1d40398675073e)))) (q (q (q (w 0x335c134862a8953 0x9a42048b6884d3 0x2b2441b82b107de 0x2e742df84b900be) (w 0x1afa158c4a916ea 0x12e402f8b0504d2 0x19cc46b84090b7e 0x20ac57885030cba)) (q (w 0x2f2134c4a90562 0x27d42fb89d1046a 0x2f6320863f0cf6 0x27c2c786431b79) (w 0x1ac362843908aa 0x17441f78b690852 0x1ed43b7878f0ea2 0x18aa158cad30f16))) (q (q (w 0x20e441b84558476 0x18ac60a8af08c57 0x17c25482691592 0x12e429642698972) (w 0x226c564805f16ea 0x1a6a254c2690972 0x26542a28ad3197e 0x33ac0fb8793108e)) (q (w 0x102403a84a914ce 0x14b61348ac91152 0xad415b81b3042d 0x1e3c00c809f0ea2) (w 0x2b4c66b857b16d2 0x6628b840907de 0x16fc00c805f114d 0x14b441385030ce6))))) (q (q (q (q (w 0x12a41cf8ac91152 0x841988269113e 0x89200cc0750972 0x6ce34b869b0cfe) (w 0x1d442f885ef0ee9 0xc641cc8d9d0426 0x5041a480d7073e 0x17ac2f780a28427)) (q (w 0x309c00240a3800a 0x1ed46758425042f 0x10ac3c2878b12aa 0x8960a083ef15a6) (w 0x9a60fd806f0305 0x1415ac5c308f5 0xbec31e439980ea 0x17c46a442598c6))) (q (q (w 0xe6625c8399173a 0xe661cc8b9d11b1 0x28e2df85e50145 0x84c112805f117d) (w 0x28c25c86850732 0x28c15a439980ea 0x140c69842b580ea 0xe6403a80a30606)) (q (w 0x11ee56488c08857 0x208416485450365 0xfd40a38d931a5e 0x32dc50d875b0632) (w 0x1d4436889551052 0x170c3c7878515f6 0x1d4051826515a6 0xfd62158399038a)))) (q (q (q (w 0xfd425c805f106d 0xe6457d883b000a 0xe6603a80190146 0xad42e182251071) (w 0x1e2c3da821700ea 0x85e03a83ef15a6 0x20dc496871f10ad 0x191c4f2821711aa)) (q (w 0x19bc5ce8afb0bbe 0x64051839911ee 0x15f200cc4b900ea 0xd92051c9db0e4a) (w 0x29ea10bc6470ca6 0x4bc17842258ab6 0x12ac18581f712da 0x2d440e885f00ca))) (q (q (w 0x24ec37b825104d2 0x12e456985c30f1e 0x1d404485bf09a6 0x19600c893f107e) (w 0x8943f8812f09c5 0x147429885411572 0x19449980b51352 0x8446384d30972)) (q (w 0x84a032c01900ea 0x144205ac0750d0a 0x2d446e807500ca 0x19600c88c7107e) (w 0x16fc2e1875f1275 0x15041128716816b 0x24cc0698c990a62 0x16fc0328159016a)))))) (q (q (q (q (q (w 0x24fc03a80210112 0x2540e640b58032 0x31a468881a30226 0x1a6c11287f10c16) (w 0xe1c493885f138e 0x1dec03283ef17be 0x2d446e831900ea 0x24ca032c019118e)) (q (w 0x1d43bd806506fa 0x231c05a88dd0632 0x32f2032c0190042 0x2b4c34e8785025e) (w 0x155c01088dd016b 0x34e00c806510fa 0x353c1b6848b1159 0xa0c4a441139a6e))) (q (q (w 0x155c26981131276 0x34c499802111ba 0x231c032887d0e5a 0x37c15340658032) (w 0x6f457586cf1282 0x34e192857f0cca 0x292206fc93b0baa 0x7dc43e885f0d0a)) (q (w 0x22ba0dec83f03e2 0x25a401641cd9826 0x24ec2ab8a4b10fa 0x24fc04485c3016a) (w 0x194192801900ea 0x20fc0de81cc816b 0x25a4084871c839b 0x24ec33289f106c2)))) (q (q (q (w 0xc9426c8949025e 0x2e9c2c98cd88427 0x15342ab887d0936 0x22bc2e881cd0426) (w 0x1e1437b8955016a 0x134c2c18ad30f1e 0x237403280750972 0x4bc06f40b58032)) (q (w 0x12e426984d91292 0x2014056842c81bf 0x84e03984090b96 0x8ac2ea802d01a5) (w 0x153c109893b004a 0x21f44aa876f01be 0x73413386ef0de6 0x24fc25c84d3115e))) (q (q (w 0x237403280751216 0x20fc05a89330c06 0x8a436c40d38032 0x1fcc1928b35067e) (w 0x24cc49880d30696 0x6446e8065016a 0x25045af8038816b 0x134c0de8d6e8073)) (q (w 0x2d403a883f0972 0x2b443140d38032 0x1bbc4ac89551762 0x34c0de854f12ce) (w 0x24fc25c84d3107e 0x1d405a839f1216 0x1d8c01240ad8032 0x34e30185d50afe))))) (q (q (q (q (w 0x37e3c78dcb0f09 0x125c2558b551039 0x8942c987f0837b 0xafc22783450a62) (w 0x18e43e582c90c02 0x17ec36186bd0e56 0x27c2fb82070416 0xc5c321831f0b1a)) (q (w 0x1ed4485893f0d0a 0x1e2c3b785d1037a 0x180204fc3ef15a6 0x8c2fa858f08ba) (w 0x1d9435d806b0422 0xd3a011c5d10e4e 0x186443e82d5013e 0x1ab40a584050c26))) (q (q (w 0x2b403284d909ae 0x24fc2e880bd0fea 0x25543ad80230f9e 0xe7c3a882b70f0a) (w 0x1e3c3c587b5016a 0x242c03a83ef15a6 0x27a011c6850032 0xd442a08531188a)) (q (w 0x21f415884d50ae6 0x15342ab85530a9e 0x242c49f893b0046 0x1d4415b80ad00ca) (w 0x1d6c03a839f0f1e 0x6f405a878512aa 0x2b4c3c5876f0ba2 0x2d422a801907de)))) (q (q (q (w 0x164c38d8bf68047 0x8943f8849f0c36 0x21f455385410a62 0x170c04fc14b1276) (w 0x22bc04482750b7e 0x24fc34283ef0046 0x2b405a806500ea 0x148436b40238032)) (q (w 0x37c0a384c30982 0x8ec28b897b0f32 0x217c49d84090b96 0x16ec44280d3115e) (w 0x24fc25c80231266 0x1d405a839f00ca 0x9d200cc019015a 0x24cc1f785c3013e))) (q (q (w 0x2242df86850b76 0x5f2011c93f00ea 0x187c153406583ee 0x103c2a784d88113) (w 0x1d2c3a7850f141e 0x8ec2e2879906aa 0x28bc3218a68813f 0x27c401040ad8282)) (q (w 0xa4205ac01901c2 0x172c2cc851712f6 0x6f65d78836817b 0x7362a28adf1811) (w 0x840e680b51381 0x2c0205ac01901c2 0x14742fd874b17fa 0xfbc34b8695042a))))))) (q (q (q (q (q (q (w 0x8d418f872a8427 0x1c8c1aa83510bea 0x314435e82150e96 0x216c42b85d107de) (w 0x3cc073814100e6 0xd2406b80e101ee 0xd3a133c075073e 0x2c0432185791b56)) (q (w 0x15042fd8d53078a 0x1a5c34a851d0a62 0x354a141c65d0692 0x8cc2a085b5078a) (w 0x190c3da834f0e2a 0xd245158b230f16 0xac610a874b07de 0x11c4304800b045d))) (q (q (w 0x1474148869b178a 0x19f41a282070562 0x1d2c141864f0ca6 0x19741a480d7042a) (w 0xfbc410883b0bb6 0x53407081cd106e 0x1d41cf83c3025e 0x73413388370ba2)) (q (w 0x136a141c0e1112e 0x1e4c3278355164a 0xa0c10a82130e96 0x176c13388370ba2) (w 0x225c32e8075073e 0x211a109c0e1039a 0x6e210ac82701e6 0x80c2ab814b04ce)))) (q (q (q (w 0x85403a839f0426 0x6e607081cd112e 0x216c42b809f10b1 0x3dc07980e70282) (w 0x208405e8838813f 0x6e404f883b106e 0xd2406b839f042a 0x3840e68897016a)) (q (w 0x27e01080750032 0x2d7205ac4a10ae5 0x17a05ec23b0b96 0x126a04fc09f0972) (w 0x8449988af0ba2 0x6e604f801901c2 0x15ca109c38b0795 0x1efc5f44267844a))) (q (q (w 0xa0e3cd87970ea2 0xa0c4a4854f06dd 0x8ec4bd851701be 0x10244f888dd073e) (w 0x221449d885f0b96 0x38425c802101a6 0x22bc485893f0032 0x8604f80750372)) (q (w 0x8843e385c308f5 0x6407c80211186 0x1a144be8424813f 0x13c2c185450972) (w 0x8842df809f0efe 0x6401080f91186 0x15a45218d52813f 0x18ec493864f0caa))))) (q (q (q (q (w 0x93430e88230976 0x182417d865d162a 0x20e439681b30d36 0x20a43bf85450b86) (w 0x142df8b9d0362 0x6401080751076 0x180c21240d3813e 0x16fc0698837009e)) (q (w 0x151404f883b000a 0x1dfc01084b900ea 0x27e0108c250032 0x34e41c80f310b1) (w 0x1f6c00281411075 0x81c06981bd0b86 0x19344f283431382 0x2bec3378b9d0c8e))) (q (q (w 0x23dc03a801901c2 0x8404f85df0972 0xfbc62e87bc81a7 0x17b449b892f0b22) (w 0x177c06985bf000a 0x27c25c807511ee 0x18bc2b9409f8042 0x9443f983a31aee)) (q (w 0x34e2a2869b06da 0x91c19d80350fe5 0x24ec2e189330736 0x15142df8d8b01a6) (w 0xa8430e889081a7 0x24ec34d860b1502 0xe4c499841b0b86 0x15142df837d124e)))) (q (q (q (w 0x134c06988dd0f42 0x3fc42f893f003a 0x3e441f80e10042 0x27c463809f0032) (w 0x6407083cc81a7 0x4bc52541b181a6 0xfbc011827511ba 0x24fc00e85c31276)) (q (w 0x53c01085bb1266 0x27c06980190362 0x6435980748033 0x174c2e688a6803b) (w 0x8e22f83fe8043 0xa9a03ac10d13e1 0x171c496409f977e 0x4443740d38b9a))) (q (q (w 0x6e632786968363 0x6f644c85d1117d 0x9d633282e310a5 0xa464e187b30b15) (w 0xa42150c94d02f9 0x9cc42987230a8a 0xac610780730b4a 0x26fa15ac67d0d25)) (q (w 0x1342087c10f0962 0x129c06040318062 0x79a0eec1a303ba 0x34b215fc561014e) (w 0x360a171c5310a82 0x1bca178c2510cca 0x1514429430b98ca 0x23c0ee433b8a7a)))))) (q (q (q (q (q (w 0xdfc1c5872e83bb 0xe041c6872e86db 0xdf622f840086df 0x18ea18dc31b066d) (w 0x441f0437f8626 0xe2e1fe83f9001e 0xe4e030840b129d 0x34fa13ac01d04e9)) (q (w 0x50453b439983f6 0x1adc37381048737 0x52426c4105838a 0x8d450541498d7a) (w 0x28406043a3874e 0x5360a68bce8183 0x441f283e11a19 0x14d4252800f0016))) (q (q (w 0x13fc29e85770906 0x3a407d86c2878b 0xf2e2008d0c81d3 0xdba1e6c1a31a59) (w 0xf340e540e981d2 0xcec4298927138e 0x3a648c80e101d2 0x13221b7c31901b5)) (q (w 0x8ec6c443cd895e 0x1d3a1fac3190b92 0xff60a58d9d14b6 0xea40a58a2512ed) (w 0x52c512839c8817 0x1bc40e439d8632 0xa6c14e83c0881f 0x10960a580bc853b)))) (q (q (q (w 0x10ae0a581411045 0x3c1f28127099d 0x18341c580110016 0xff61d483fc889f) (w 0x60a22ac9591111 0x2c0c065430b8616 0x85e10b869688bf 0x11ee5b78a8914f9)) (q (w 0x3c424dc5a30305 0x294421744a9870e 0x91c33e838a89b7 0x3262123c03b1932) (w 0x2cf42dc44e38cfa 0x1a407282428a1f 0x3961c9894f0542 0x17ec26783e90fbd))) (q (q (w 0x38467186970ca2 0x90e3d9853d0522 0x1f92148c53d05ad 0xf5a150c66b0486) (w 0x123c31c42d788b6 0x23a412582a08727 0x92e35988b5113a 0x99c43e80731a11)) (q (w 0x14f437883c5107e 0x90a133c49f115e 0x23c43f882670ba2 0x92c45788c71266) (w 0x338c34b86090cfa 0x14f44d4853d0522 0x92e11d8b6e8487 0x99e0a585571835))))) (q (q (q (q (w 0x90e121853d174d 0xa4610883f30b19 0x26a412142a18ba2 0x2c4c5b742438a7a) (w 0x10244aa89db09ba 0x13764d08242899f 0x338a288c53d0cad 0x7d469f45178c12)) (q (w 0x102e2ab840a8a5b 0x184c4758c2b0b21 0x129410286390bba 0x17342888bcb0c12) (w 0x2f1404f82fb11d2 0x100229ac6b30a7a 0x47464b865911c6 0x15a629e84ff130e))) (q (q (w 0xf2e29e8cf70795 0x2aa446589d311d5 0x123c244886b04ce 0x19ac3f189550ac2) (w 0x14f41e2882d1652 0x35ca244c8e90b9a 0xfb401f81970326 0x16240ec81d507e6)) (q (w 0x333c38487b30d4a 0x7a43cd87931ace 0x15ec2ab8aa90276 0x1acc244403f8812) (w 0x145c3f841938a6a 0x185401f41978a22 0x24ec2bd8409199e 0x24fc48585bf0bba)))) (q (q (q (w 0x65a01fc13b10be 0x65e12184dd0326 0x10246b3839d01c9 0xbec31d85dd1276) (w 0x4ec0f881b30592 0x123c43e83c5107e 0x14f4132854d0ac2 0x127c47889331216)) (q (w 0x65c29e8b29118e 0x39612184dd0326 0x15342b0803f10f9 0x18e42fd8b29107e) (w 0x27c17d861f0c76 0x3942a38bc50ad2 0x90c0c989330a7a 0x65c24f843b09ba))) (q (q (w 0xfe121853d048e 0x27e11d84090159 0x49a072c4ff0905 0x28446ce40d181a2) (w 0x35543778d088327 0x7dc10784a8832f 0x20b468988ca83ab 0x90e3df8af883b3)) (q (w 0x191c69e439d8496 0x122629e85e11932 0x14f41c5844f18f1 0x67400783e4889f) (w 0x343408781210ca2 0x43e29e838b089e 0x22ea01fc467007d 0x3054468891708be))))))))) (q (q (q (q (q (q (q (q (w 0x245432386610cba 0xfc00e88a3123a 0x6762aa88708243 0x269419a814d01d1) (w 0x23d410783a30632 0x1ce445d40e9803a 0x228c133887101d2 0x19ac3f686d10ea2)) (q (w 0x7448a891d0b9a 0xfc00e8c5f007e 0x53635988e481d3 0xfc00e891d01d2) (w 0xcd615d887081d3 0xfc35989a111c9 0xfc48e80e9003a 0x2b2448b40e9803a))) (q (q (w 0x1744419809f0747 0x484578803f003a 0x744518669122a 0x155c0cb4121807e) (w 0x16dc4aa8bfe889f 0x31640c082330dde 0x484074445f8282 0x7401f8c5f0243)) (q (w 0x13762ab8dce8953 0x14464a78be309b5 0x384688808f0391 0xf240fd82b11026) (w 0x58c0b4879d0a22 0x21c44a08217025e 0x102423d823309ba 0xcec0d9829b0ba2)))) (q (q (q (w 0x228c03981d510a6 0x2dd441984a911ca 0xfc48a812111a2 0x9d20e4c0e9003a) (w 0x7540e489170bb6 0x12a447288a300e6 0x4844688b751066 0x7401f891501d2)) (q (w 0x18b456481288393 0x23445ba81c91176 0x3a400e803f0242 0x204c188828a8243) (w 0x1a8c4a7896f00ba 0x23941cf81f708da 0x279411988531342 0x20cc3238141015a))) (q (q (w 0x2c7c61280dd11a2 0x245c20485c30bce 0x245401f801d0bbe 0x3a4090801d007e) (w 0x27e2e5809e815b 0x1f8a074c05f0159 0x10242e98d4504ee 0x48416e88ba8243)) (q (w 0xfc00e80ad1146 0x2b4324891718be 0x53400e803f123a 0x48600e803f123a) (w 0x3a6090803f01d1 0x127c17182b51a59 0x178c18782050c7a 0x3a4056801d0c06))))) (q (q (q (q (w 0xfc00e814d007e 0x3a402f891c81d3 0xfe01f801d015a 0x522056c3dd09ad) (w 0x246a074c4d9028a 0x13542874121828e 0x50467f41298806 0x5262e388c0828b)) (q (w 0xdb20a6c4091481 0x201414f40ef81de 0x14f412341c98812 0x337c1a685ae842f) (w 0x7a40c0424793b6 0x9de1d78a7484eb 0x7264aa89db0391 0xa7e10785d119a9))) (q (q (w 0x3c00580110ef9 0xad65fc866a8563 0x6e55b801b127d 0xac216ec61b1705) (w 0x2492158c5310a82 0x2f9a00dc8d90036 0x1714107898513ba 0x8d440d433b8bda)) (q (w 0xe542918104869b 0x4160e286bd0ef2 0x135a045c45d0115 0x16412e436d88ea) (w 0x32c202cc5b50b66 0x174450c43c98aae 0xd0222ec3ef1456 0x6bc46383171682)))) (q (q (q (w 0x265400c89470e5a 0x237443e83c90f26 0x3fc0d28b7c8033 0x8341f889ca834b) (w 0x11d6298857088db 0x244a254c1391ac9 0xfc47344d5807e 0x19f4298869689af)) (q (w 0x14460fa82b48a1f 0x145e0fd81f11005 0x145c43581ef1019 0x14d62e982b48a47) (w 0x151e45d801d1179 0x30022b4c55d1651 0x122c31c457d87de 0x16362af85728b17))) (q (q (w 0x221a2c7c0730569 0x1b422045938c92 0x24a42e7892080db 0x199c62d4441914a) (w 0x30c400e8d2c8b47 0x4b4040818e8b4b 0x139432a85bc8103 0x33c4505412d8cc6)) (q (w 0x204585800a8b5f 0x13e464e815f02aa 0x20629885450a82 0x16ee240800f0839) (w 0x8ec3f683a91519 0x28ec6a2831913da 0x97c0058459019a 0x4bc298854119b2)))))) (q (q (q (q (q (w 0x35ec2528d2c8b9f 0x13e42b885590906 0x2d541f78bb68bb7 0x80422c8c370c06) (w 0x19ac3f587710d36 0x822efc4970906 0x1fc22c9c5df0b26 0x35ec6448593094a)) (q (w 0x13e42b885590906 0x129400f45938bb6 0x20604085928bbf 0x12e427c8a330b25) (w 0x139433185ce8b27 0x441f183e509ce 0x12842b384a7001e 0x129e298854109f2))) (q (q (w 0x267c2e980ff0205 0x15d42ae8cd908b2 0x150428e8c8909f2 0x2022b3c5310a8a) (w 0x12e464485a9094e 0x157412f44a78b26 0x164c25385750ace 0xcbc04044a789f2)) (q (w 0x13e429e82e30aba 0xf846434081894e 0x2041e285da85c7 0x15741974081894e) (w 0x2063a08080865f 0x11d2253c4a51af5 0x268404044758ab2 0x159e2af81708103)))) (q (q (q (w 0x5f2183c647060d 0x252200bc181002e 0xa3a2c9c57d1536 0x2d3453c428f871e) (w 0x48c66e45cf8456 0xf8c1f284e48bb7 0x17b635987a48bd7 0x17de469801d11a1)) (q (w 0x2e92300cd151685 0x1ec42fa80db0522 0x170c2bd87210e7a 0x18ae2a789488c1b) (w 0xfb436286150872 0xee414888050b22 0x1c843d9895513b6 0xfb62bd85d10e46))) (q (q (w 0x36c01ec8050079 0x1ec45d286d112aa 0x2b9c23c83f30f72 0x83c204857b0ba2) (w 0x1cc23d8237047a 0x1834148803c8c7f 0x1f044ed87b3141e 0x18e430985910f7a)) (q (w 0x204c255863f0bf6 0x17d413982eb05ea 0x11ec11e823707da 0x1cc48c88f5041e) (w 0x1e7201ec57b0ba2 0x25040b48163044e 0xa46192835d06c2 0x1cc13782071471))))) (q (q (q (q (w 0xa441198b751066 0x2dbc3e187270cc2 0x174433082910466 0x133c35185908523) (w 0x7dc6b586ef13b6 0x22ec192829110a6 0x239426e8871007a 0x2b2448b84090b52)) (q (w 0x20cc48a866100e6 0x2c7c451403d96ea 0xc640c9403d807a 0xa4601f88bc8327) (w 0x92a1f6c5e11375 0x180c01244cf98ae 0xccc65784ea89bb 0x13d4256866702c2))) (q (q (w 0x11dc20384288667 0x11de2e4866a8853 0x1d0a275c3a904f9 0x33aa051c73d0146) (w 0x14fc268459194c2 0x1726230857089a3 0x4bc321855f0a31 0x183629785708a33)) (q (w 0x7ec6bf463f8ab2 0x176e29f85da8c93 0xede27c815b076d 0x195607380f70d85) (w 0x111a32bc4f30999 0x1aa41eb444780e6 0x13c4264467587a2 0x1a8e29f84c88d3b)))) (q (q (q (w 0x1704354ca5f15a5 0x134627f84d08d77 0x4aa055c5610155 0x156409546bf8aba) (w 0x247400e819e8257 0x1b2e01f819e8d93 0x1ea2371c03f128d 0x1ea2373c1090232)) (q (w 0x41a374c15302ba 0xd2406b82b71b3a 0xade2c88952820f 0x16460c885950999) (w 0x7220d2c3910349 0xb720e4c06900c2 0xb0c24242dd882a 0xc2242c29b057a))) (q (q (w 0x18142cb4031806a 0x1bfe2b189008b2b 0x1c2e11d840914d1 0x2b7232bc4ad0cad) (w 0x1c5607889a50272 0x31b238bc0731875 0x1054567405580aa 0x14ec05f471b8cc6)) (q (w 0x1c7e2e98b5a8e3b 0x1ca626e8c550565 0xa12395c5591201 0x14dc2654731861e) (w 0xc6405180da8e67 0x36e08b84d08147 0x137a268c55f09cd 0x22c411d85cb0506))))))) (q (q (q (q (q (q (w 0x137e204814b0aae 0x24d23a0c9af11bd 0x24f411d847b1a4a 0x2dac45886710cba) (w 0x62c02e810b0e02 0x12e42338503031a 0x137e1d484de8e03 0x24f40ab887f184a)) (q (w 0x19c4495865d0e02 0x42c3d385031912 0x21fa0abc4670236 0x31240a885e509be) (w 0x133449e8cb507c2 0x192c32e81570e02 0x19c449588df1712 0x119c64489af15f6))) (q (q (w 0x178c31e41518a06 0xfe467c41578c0a 0x1c06297801e89bf 0x20c436a8571093e) (w 0x25c23a3c5030e3a 0x1d6e2b88577094a 0x349445f81bd1089 0x1d6c28e87471176)) (q (w 0x1c424b850303a6 0x309444c84ab1012 0x22fc2cc88c0837b 0x2c2445e8d25162e) (w 0x226445d851d037a 0x140c61287470eb6 0x1ac445a41bd83a6 0x1d6e2f08afa8e8f)))) (q (q (q (w 0x22cc11d84cf1965 0x230464488bd135e 0x1d6c45f8503162e 0x6f44338c251132) (w 0x5ac0b285ea837b 0x344624416598e6 0x5ae3e683d681a3 0x15ec2e583770b59)) (q (w 0x97c05f801e86ef 0x177a12fc4751616 0x2adc2a344cf893e 0x22ea2a3c8c90972) (w 0x151e464854708ce 0x15c42bb8559099d 0x27c2d488b28bbf 0x6f441485e71132))) (q (q (w 0x1d7e55b88bd1182 0x226404f8b9d1165 0x2adc45e875f1342 0x6f646081bd1052) (w 0x2cb23afc29116f1 0x1c023b1c66702da 0x13c42ef8b0b0e3a 0x18cc17f86228bbf)) (q (w 0x1d263a486b88e03 0x6f64638ac90379 0x18f23b2c31f0699 0x100c35547018e02) (w 0x1dd627b8b148ed7 0xb723bbcbbb0b81 0x181415942dd8cc6 0x1af23bec38b0ef7))))) (q (q (q (q (w 0x2262030c06900c2 0x240c2e986030e52 0x6f43a347878292 0x13ec0ad8900837b) (w 0x1acc46344fb8cbe 0xb762ea82dc8e8f 0xd823ccc4191a41 0xcb6333832d02ce)) (q (w 0x2e123cfc31311b5 0x19a40de47a18236 0x157400f41bd8a8e 0x345c265401f8ab2) (w 0xbc23483fe8f8b 0xdb6239836c805f 0x2152234ca5702fd 0x22f43e3c83501e2))) (q (q (w 0x1f3e29688088f97 0x4c609881370d79 0x27c206ac0d513e1 0x35432d83751666) (w 0x356192857f0cca 0x35412b8a01054d 0x1f5419281ce8fab 0x8a41a241cf8cca)) (q (w 0x1f7417282a68fbb 0x3543ea85b5039e 0x356192857f0cca 0x73e115803316c5) (w 0x1b3c34b8b310b2d 0x15fc57586650c06 0x1f56357890c85cb 0x73c17247e98f4e)))) (q (q (q (w 0x1f72172c3250afe 0xc942bf82290066 0x96c57187f68fe7 0x1fde192857f0cca) (w 0x1fe63d38b9d0fa9 0x73c17280d50fee 0x3a0e7c3250afe 0x196c257838b0b2a)) (q (w 0x106c02b836506ea 0x32ec15383250b62 0x19940e7857f083e 0x8ac3f440578c36) (w 0x29e41f042e584b6 0x2e7417243658b36 0x16e412d83650c06 0x73c2bf80d500ae))) (q (q (w 0xd9460885970cca 0x15fc02b85b904b6 0x15e33281cf01aa 0x96c1f1822b06c9) (w 0x3542bf85b50b66 0x15e02b8665039e 0x8ac11486cf0ff1 0x12b432d80d506ca)) (q (w 0x19942bf832500ae 0x199420c8704839f 0xfec30d800a84b7 0x180c3fc42e587c2) (w 0xb942cd85970456 0x95c3f982a713f6 0xc9433285b90b66 0x15c12d81cf01aa)))))) (q (q (q (q (q (w 0x27ec06442578afe 0x8ac2cd83fb0016 0xc9433287f307c6 0x15fc12d81cf01aa) (w 0x175402b8257082a 0x32650083b280af 0x20d206ac1f11085 0x22920e7c833003a)) (q (w 0xaba12bc8a3003a 0x7449442af8452 0x14ec22c42e5923a 0x3c41ab43658a5e) (w 0xacc4c884dc86af 0x11408343758c06 0x1e244b38355002e 0x1fb437b87510282))) (q (q (w 0x41e2818dc2802f 0xfee297853b0fe1 0x1ba2045c2b90115 0x157c3b142b982c2) (w 0x13ee2b184fa8b2b 0x173a2b1c5451a21 0x12cc09545b1824a 0x12ce27e86a28257)) (q (w 0x329a2e7c6671845 0x198c0b246a38b9a 0x5362e5814c82cb 0x22320aec15d13c1) (w 0x180c39446cf8c2a 0x1c162e587168dd3 0x3a2363c3ef0d8d 0x40423640ad815a)))) (q (q (q (w 0x72603981c881d3 0x2362236c5c71279 0xc362f885ef061a 0x17c642080f91191) (w 0x88c69a88fd0e61 0x9da38bc57f1976 0x1620d3c681034e 0x16631b85b505b6)) (q (w 0x32a213bc5330ae5 0x127c24a46378282 0x1b4c1118b728e53 0x134c08946d38afe) (w 0x2102089c01d1676 0xc3c68e85f10c6e 0x94c00e86af0fce 0x42df80070da6))) (q (q (w 0x1b4c5bc81130972 0x42df801d0972 0x174c4584113800e 0x7408986af04a7) (w 0x1abc48341138002 0x400e81130c6f 0x7431b80008227 0x1cb415d887e8c6f)) (q (w 0x237c3f387171192 0x15fc357825305e2 0x7426981130c6e 0x11b2089c0010b7e) (w 0x7408982f18d5e 0xc3c01040018002 0xf942d187aa8227 0x7448a446d87c6))))) (q (q (q (q (w 0x15140e845a39242 0x239400088e68c6f 0x2fb413646d391e2 0x13b61c884ec8e2f) (w 0xda61b5836906a1 0x1621b5c6030ead 0x198c11582230046 0x175415980250afe)) (q (w 0x1662f086448047 0x19e03380f702fd 0x2c22234c0e108d1 0x13422e4c55f0b92) (w 0x13e458c818d009a 0x248a268c15b076e 0x6b44274731807e 0x6b632886470876))) (q (q (w 0x3323abc55d11fd 0x14e42a284a51652 0x3323b1c5450ae6 0x1d8c2ae8559138e) (w 0x449547318e62 0x1d8e27f84f9123e 0x18323c4c3191929 0x13f4181460d8ab6)) (q (w 0x1fce58a893c8fd3 0x11862b884610ae9 0x33aa3fbc98b17b1 0x4a64aa8d550252) (w 0x21040a08b9d11bd 0x22c42f3892b15f6 0x201661288b08ff3 0x17c43fb842702fd)))) (q (q (q (w 0x21042e1893511ee 0x247c5ec879b0dee 0x8843c488f2884f 0x1e6c3a88427000a) (w 0x2b2446f893d17b2 0x250c48f8805163e 0x1fa43fc892b1162 0x207a002cab71162)) (q (w 0x1cc0cb442780de 0x2f605e87f2832f 0x1e144aa89490fe5 0x4bc0c580e10986) (w 0x146928b97017a 0x1e26281839f0a9a 0x247a3f4c5d11b5d 0x7420a8c78902a2))) (q (q (w 0x207c43080930a86 0x3840fd81f7016e 0x17040c0855b0ac2 0x35540cb86ef10fe) (w 0x544420814100e6 0x14220a8c0050a9a 0x24d45cb8a2b175a 0x30ca0cbc90f1286)) (q (w 0x178449e89350812 0xbd433886730cba 0x1426281800500e2 0x140c284869f103d) (w 0x7dc430450982a2 0x1404f87f28f13 0x15c2284c5091082 0x9641de47f98a7e)))))))) (q (q (q (q (q (q (w 0x31b402a8acb0142 0x33ac0fd8403103e 0xd2437a8a0f0302 0x15fc32e81410786) (w 0x12ec6d340558bae 0x2b2c2da848b0836 0x1543a783550466 0xd24269857f0bae)) (q (w 0x19740a0839f0786 0x35c202ac44f10fe 0x17d410587230f66 0xd54321831f069a) (w 0x65a1dec5d106a2 0x28ac3eb84d908a6 0x1d3c4ca876f141e 0x10141de874b0e9a))) (q (q (w 0x1aec4ab80f701ce 0x15449a8b970ba2 0x50404f8073127a 0x140c27e8841123e) (w 0x243c4a1839f0a12 0x1560a8800504ca 0x54614f86431395 0x17245848481016d)) (q (w 0x65e28183b709f6 0x24ac02a855511e5 0x65e5ba88df032e 0x237c5c783a90179) (w 0x2adc4958b7510fe 0x2f62818197000a 0x65e02a89bd1255 0x297424b8b0910fd)))) (q (q (q (w 0x16fc5cb823b0c62 0x2c543228059127a 0x2f4420800500e6 0x247c02a892b09ee) (w 0x24aa0cbc771032e 0x21fa1dec0550eea 0xa041aa834f0a32 0xef449e823b0b96)) (q (w 0xe7c0cb874f0f82 0x1402a892b09ee 0x24aa02ac0bd1082 0x2f4420809f156e) (w 0xef63f98197800a 0x1bbc2eb857f0251 0x3e4223893515ea 0x50432e83190866))) (q (q (w 0x3cc00188608253 0x332449a86bb01c2 0x24ac48f81290a8e 0x24f41de84f709fa) (w 0x99402a88f3032e 0xe05e8841000a 0x24f202acd690a8d 0x1e2c3b7814d1592)) (q (w 0x24d45cb805515a6 0x24ac05e8841000a 0x237c27e891f09ee 0x28044a040558006) (w 0x4bc09d836310fe 0x2b540bf41299082 0x4a45ec89550dde 0xc9402a8057127a))))) (q (q (q (q (w 0xc46f86610a8e 0x2f4420800500e6 0x111a02ac4f71256 0x532094cbd912d6) (w 0x154c36b414d94a6 0xc67688de832f 0x65e2a78196877b 0x24d45cb820f02a1)) (q (w 0x247c02a80f9077a 0x2f4420800509fa 0x1e3c3218a6c800b 0x3e410782d3053e) (w 0x14001874080ab 0x162558bcc8007 0x2f60d185330a35 0x5460018001128d))) (q (q (w 0x68e08c81090f4d 0x62a14fc5a911bd 0x14c17442d38ec6 0x14e2ea82590b6e) (w 0x247a12cc895128d 0x2bda174c151168e 0xba21dec7a10cb2 0x54448f82590ec6)) (q (w 0x1ec03b87a684b3 0x57c0aa87a685d3 0x55412c892a82ab 0x4740c5818f077a) (w 0x300c5b5425989fe 0x247c0a8892b031e 0x54449584f904b2 0x251a1dec259123e)))) (q (q (q (w 0x13e40c6441b9912 0x4240aa8b6b0867 0x54449583bd0232 0x275a1dec259123e) (w 0x13e40c5866b01c2 0x24ac0af83bd04a6 0x113e12c891f02a2 0x247c0a884331255)) (q (w 0xc944f7443384b2 0x122e11d86dc88a7 0x10bc1f783f10826 0x1de4388876716aa) (w 0x2e40dd81d68827 0x2c3c217841308fa 0x2184293852103d6 0x21fc08a854d0752))) (q (q (w 0x1b7c3b8818b1956 0x13e41db87270e12 0x237c33587ed0fd6 0x134025881f08a6) (w 0x1474219805d05d2 0xcc44878943089e 0x341de82531162 0x544495815f006e)) (q (w 0x35c2006c259123e 0x2d8c1a689350416 0xc5c3218321063e 0x1d443d9835106aa) (w 0x5433587ed0fca 0x21fc09781550752 0x250c3f3855505a6 0x247c0a8892b121e)))))) (q (q (q (q (q (w 0xef412988b104b2 0x62a00ac00d0346 0x5446f816109f2 0x544495800d0346) (w 0x24ac20d8259123e 0x3612c891f02a2 0x563db878d15a5 0xcfa01bc6b111cd)) (q (w 0x2b4c3c287d9062e 0x15445e86770af6 0x55635481828173 0x24ac39c88e703ee) (w 0x15445e80730b06 0x155443941a384ca 0x7dc0f488e70377 0xfbc0d185291742))) (q (q (w 0x285c0b541d780e6 0x81c05c416b8b06 0x541f785d10eba 0x5cc2828ac91246) (w 0x18b449540b98972 0x15445e85830172 0x75c42a40b984ca 0x9941ef40b98172)) (q (w 0x215407c88bd01c2 0x30c20ebc8e701e6 0x28ca0f5c4830402 0x7dc40a88550a8a) (w 0x1cc05c81830c92 0x966358892b0dee 0x3cc169c1cd10a9 0x1ac4495825901c2)))) (q (q (q (w 0x160c02a88bd04ca 0x3cc16988bc84b3 0x160c13280e101f2 0x279433e81ea85a7) (w 0x24ac2a282d30172 0x2e40d188548173 0x2b4a05cc92b05a6 0x5aa0d1c2590f1e)) (q (w 0x239c02a88bd04ca 0xe54515416b8346 0x28c423980430d7a 0x9643b9878f0fae) (w 0x23e407380f703ae 0x68e05c83ef124a 0x15ec20685fd1715 0xb4e285876883d7))) (q (q (w 0x298a174c5251455 0x1e0424e81fb05ea 0xb4c02282e90dca 0x28c42f9847303d6) (w 0x1dcc3c787b90fae 0x5ac0eb81a304b2 0x249447c80730172 0x1842022c3ef0ba2)) (q (w 0x29fa05cc2c508de 0x6f43a340918122 0xbe01782c682d7 0x5ae0b585a91169) (w 0x68e14884f904bd 0x75e0de8297118d 0x10c20f5c04b04c5 0x1f3c424425980d2))))) (q (q (q (w 0x18244e386130f3e 0x1abc32088c90d5a 0x219c1d4813917aa 0x15cc2a6855f003e) (w 0x1f8c3a886f70fea 0x22cc0eb866b0fda 0x1d7c0de88c702d6 0x2de200fc1bd118e)) (q (w 0x231c00f84cf0a1e 0x12940ab401f837a 0x6f43af88c682af 0x177c3748b7882d7) (w 0x2264187815702d6 0x75c0a489030ba6 0x7e00f81bd118e 0x150451687870205))) (q (q (w 0x22ec00f851d0a8a 0x231c5bc81bd118e 0x14f45bc4149837a 0x6f4463801f0292) (w 0x20a40d18b78803f 0x7e0de88c7003e 0x52603781ef17f5 0xdea0abc48d04f5)) (q (w 0x1c9c38b416b8d02 0x19aa0d1c2350ea2 0x14c427141bd8b5e 0x3fc1e2891283af) (w 0x8d642a83310f96 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,16913473660),(2,118761551274129),(4,66498963696980992978034821),(5,119860593524869),(6,138550613057660),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,196269604249620),(11,933433086857085603257308643353),(12,74960116142602700926410837),(13,7181353014),(14,16979255381),(15,1474612),(16,125355600846953),(17,589330793846625478553500041397),(18,129757876101284),(22,9150409306713055330424),(23,8707818074225618821284),(24,990910679572848773),(25,8560320698774942154901),(27,117660630098006),(28,67102135271649454511538321),(29,139103590539433),(30,9187505485982911357012),(31,2072663),(34,7895661374394757095449),(35,124824173590529663033212935),(39,139103590269085),(41,71939609694261269792940167),(42,454910295165706265),(43,127008962437301),(44,16711983319),(45,855784545857036423),(47,139104932896980),(48,1787965337627672585),(49,10920940892388331929607),(50,10330469431197724491796),(51,10330559509787341668357),(54,10330361345906179227665),(58,6752323566082126479384),(64,139102650900633),(66,16980582629),(67,3166850113202627131669033295454382120826470417),(68,131405532577964),(69,1207024624592855044),(70,12953419935),(72,936843840786145422),(76,389300641935207681905832873525591345864708),(77,1544803397369626653),(79,463918594066292761),(81,3800484175735572308009),(85,932332544510337159),(86,14648255077280829923332),(88,51177427936563469212387987540404125700),(90,122060556329105),(91,1135026966690889852),(92,138554371768461),(93,1873554624288948232),(94,9224371956382669463709),(95,14765719757),(96,7674561686727914750087),(100,1031430430359216309),(101,3984960646211910934569),(102,1035947774888738918),(103,3800484172986658922516),(104,4624924244112600478662396315099268),(105,126459139006569),(106,5829873724570430832665),(107,1491011),(108,131407143190700),(109,117111142981785),(110,16712122537),(111,103064763508823717417771046),(114,120960574939289),(116,382835108740407301),(119,2150098845719558013830939430526982),(129,544992735691186196),(130,20771337599837721755763337266649415684),(131,1121496923200757896),(134,6678405983748827086872),(135,626466878925328667387899576472),(137,1026926829791813737),(144,14647106643980540108804),(148,31133049971380634846961686),(149,1108005919353659527),(150,71939609662750368669941926),(152,14647012049144898576388),(162,84628017354219986402648089),(164,4464580457243066155025),(166,31133049971388881184170004),(167,9150287705672744869909),(168,138546787311701),(170,3726625126451519848456),(171,15436669071),(174,972895729294188679),(178,8523395679932774604932),(181,986392784549593242),(188,923334691171475592),(196,1044961021859897513),(200,972894631594926228),(201,26296424243129542303227924),(203,32040039493021579400593414),(205,389329884951174371177438964367626783047694),(206,116561185243166),(207,138555109081153),(209,130870057143776410199203876),(210,562996686222671901),(211,986394433817075869),(214,9261301474976778084557),(215,47832447205407),(216,65894058146376852752597022),(217,16980345006),(220,16980402396),(221,117660696887326),(222,4464580474287509905446),(223,51509734935509093791522631834990166022),(226,548888),(228,8376892688969767052951997208797193),(230,9335079421529151479956),(231,1139528367697231896),(234,30527775260712291088408584),(235,16980418779),(236,9187437920985398296600),(237,16846364841),(238,48060594305461619596001413),(239,1914087020935282696),(240,307041168638452088749129244700),(242,8191223658023794983062),(245,1035927981531652233),(255,51177427936563469212387985891740778502),(256,16980312269),(257,5829873772402676318229),(258,139103791849648),(265,96716463925149484414402589),(266,6198808653876867432469),(267,139103590588585),(268,463918594066366471),(269,10773348927599370608644),(272,6235476935654773530676),(274,1117015316825890936),(275,99517413433477),(280,574473093641755076055350427813),(282,9335016357384969166869),(288,11363577191111229612061),(289,1616840099679887391),(290,1121501870599700534),(291,1022571721747150195295640870967),(293,13208332683068834242601),(297,1134999473396588649),(298,1265563178176536601),(299,1139528367697362984),(300,12101532530699741110277),(301,8560329705974398378119),(307,544992735355396127),(308,1261043631469527057),(309,1139548160047718559),(314,10330316308810393894920),(315,122060489228445),(316,139104999874717),(318,11437445230550093045801),(319,4464580466589988864025),(320,93695551328666361425813529),(321,103669226418631032005124134),(327,11363757328498919055401),(330,391843407506776071),(332,1806001728584532012),(334,105015575683230),(335,138551418126390),(336,1603336999258103813),(337,229254953082900),(338,1878056575655387161),(339,12483674284),(343,9335083949869669720237),(344,139103053660267),(345,129757876101316),(346,4464580457792821952520),(347,26297272838395678129823769),(348,824242854582845526),(349,12953395359),(351,932349587141869713),(357,3800484193329906098198),(359,1531362976895508500),(361,2069018730951779147328130038013958),(363,16980418753),(366,127008962699471),(367,1107986125795221654),(369,9335020892324705124484),(370,1139547059529613432),(376,138553901129833),(379,11216408561937858002960),(382,106115355779217),(384,936844940431990924),(385,16711876777),(387,1130522268155822230),(389,31435023104301719850483720),(390,229260389679211),(394,1878047778421514265),(397,1387141674538803220),(401,7822243731756700311687),(406,118209782268051),(407,118761685901457),(409,8486470664936548933766),(410,954869235216711710),(413,3948067158065498464297),(421,1031424932129742981),(422,2150098843603716459575852614696964),(427,10330415388002196004872),(428,255034388472318876668064350216),(429,104465886920854),(433,1107989974220185750),(434,995412629463040040),(436,1396149423549374486),(437,139103590449316),(438,188022327484495),(439,11363649245956488470569),(440,126035017979635242799349786),(442,1139537714687484116),(443,31133566412668950641164313),(444,136899466543252),(446,125358352932996),(447,1071984268623224977),(450,16980123805),(453,1031444175731146949),(457,1062972121566273712),(458,119688268305299409180672066),(460,1261043631469543441),(461,819741999438700567),(462,31133566489231244757639199),(465,136903425572948),(470,139102651064453),(472,11437260579116945760281),(473,106115691372716),(475,118210788843673),(476,13134545706772720951337),(479,616563055420211393316076634262),(482,16980287641),(484,188022327271455),(485,9335079440773625299148),(486,990912329042010308),(487,1139532215585603648),(492,80273342496835),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(502,75264081897717705106325636),(506,4464575966839457521686),(509,1117014217918627960),(510,3209981195944106106905),(511,116561924366468),(512,125358017388676),(517,391851654179627039),(519,1116971880478351369),(523,8191327264457945718919),(526,126457663250566),(527,1044962122311065775),(528,100617461932185),(530,3800421126440300650527),(531,1134986279256268809),(532,108210962388052657274740804),(533,711652309847171095),(538,1139547607875887257),(539,106115691282591),(540,15053020595190753755202),(542,112709740839044),(544,9150611998933997396054),(545,113809252466820),(547,10330559516385485201430),(548,120406322233476),(549,71636566447463096424087620),(550,224307217989731),(552,1603340298196131925),(553,968374537346662550),(554,1860034478551244831),(555,89464975227449398050234376),(556,981897982156013608),(557,139103590424753),(558,107606942294677604379828265),(559,4827787959666002072814074915397640),(560,14899937485),(561,130307027861709),(563,16980582613),(564,10330933367938027298838),(566,65289927048272686871511094),(570,139102919524567),(571,206716307038249),(572,13134568225872583925796),(573,31133566489221897969254408),(575,32039744336092707045056537),(577,14765719759),(578,127558785278117),(579,9298230997419579277484),(580,139104932896981),(581,49187358565168815286015369019484340228),(585,136904834859108),(589,18135842811238431282331656),(593,932341890560434316),(595,120960709140633),(596,36573843213825437893599252),(601,1121513419298078877),(603,13134545706773861802025),(605,9076843046387410395302),(607,70126220933327874010955926),(610,1932094823381630996),(616,118211325714585),(618,139102583947348),(619,139102583783488),(621,31435023104301719850500104),(622,139103724937380),(623,1031443076219510932),(627,67103352950438941372235908),(629,11437445226701668032543),(630,11363757328498918924313),(643,139101174407327),(647,2072795),(648,36573843096727998553006088),(651,711647910324084761),(657,864777999537676313),(661,1139547607807819828),(662,1261023840260243473),(666,4464296731016297611272),(668,16980336797),(676,886464203846024866999950450725),(680,1540281106178498585),(682,1581215),(689,139103120367761),(691,67405547363205976796840070),(692,14765711567),(695,1117014217448464504),(702,13134568226422474448981),(704,9224480048822248685746),(706,12544240888116389650452),(707,1391626030229389320),(709,1062963875161890992),(710,120960709165215),(711,4464580462741094080532),(712,8597155632980245651604),(713,32644834516288612569112661),(714,118211795673247),(716,3800484193329906098217),(721,1139536064413335652),(722,9335034403677772824780),(724,1581239),(728,1044961021927006341),(731,1071984270166769830),(733,1035947775090065607),(736,10330568524684251570196),(740,118761685885087),(743,7932955736241568268447),(749,118211795656861),(756,1117020816129425449),(757,74357129233564148096352388),(758,864771401797632121),(760,9297969744653746610197),(763,1139528367697477686),(764,126450682822696),(766,13134644787616005505101),(768,609136625549164755797656281223),(774,120411020501151),(776,1135037413527748780),(780,1648378493358686254),(785,131407076245678),(786,135801834021017),(789,188023401308247),(792,12101532530699741241369),(795,139098758217868),(799,120411020517589),(802,16712007895),(810,14942245541958624911366),(811,1121514519011033236),(826,12953534629),(828,3468379712770348843016),(833,138555311210687),(835,22885113957),(836,454910295165706260),(844,136352394838046),(846,990910129817403588),(847,14899937425),(848,815235655193903188),(849,12101609103439419719688),(852,154488162394132),(853,108202919607636518030991401),(859,1751936540138848260),(860,1396146123605008409),(861,30528587061574419771236372),(862,1787965337157812228),(863,9076770979996205965447),(864,15384809751750262292499),(865,1823994134176776196),(866,1842008532686258180),(867,229254953140309),(868,1117009263874203713),(869,136347495620673),(870,3514653),(871,3837386691975114776598),(872,3547445),(873,1117010369560707136),(874,136904097530009),(875,32039855016569794759639046),(876,9335183005420965167254),(880,1139510222534189204),(881,136347764326487),(883,7896021699202881994838),(884,9335092958719265833129),(885,1139538264443093156),(886,12953313425),(890,3514649),(891,3547417),(894,3416349),(895,9076784491345179041942),(896,8707908164362255843521),(897,3547421),(898,10920936392636995239961),(899,3514655),(901,3800421122591674408982),(904,3252517),(905,136352394838070),(906,2029380558681591226393),(908,1117011465515278456),(909,1040450275608510671),(910,14497259725),(911,10921017453581997211673),(914,3481897),(915,3547433),(916,1071978770998018190),(917,1108005919353659542),(918,47832447229983),(919,1819512527466643500),(920,139103657238630),(921,8080646798916378140820),(922,32038895664264827462058000),(924,1139536063003795624),(925,12953510033),(927,2531609),(932,1337599328449191961),(936,3547447),(937,229256362475570),(938,16980123829),(939,120960776331471),(940,139104999653550),(941,16711983257),(942,13134550211474074664996),(945,1135026413377650809),(946,2150098842696874520912291057254404),(949,108206203155103788065808425),(951,3481929),(952,3514697),(955,27808503967441504128147476),(957,127008962617540),(958,8523427206229543993549),(959,810733705034899477),(961,1026900988382969956),(964,9297861642865567080473),(968,130857454657712),(970,68916815471344631917691028),(972,8523368657784918950023),(974,954843394345042004),(975,130857722978449),(977,1026940575633998021),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,684627416702812184),(985,3416421),(986,3481957),(989,16712007893),(991,3481959),(994,66498779337617298539855896),(995,7895909108658213396501),(996,119860794556553),(998,12953534641),(1001,657604719426961424),(1002,1116972980930379901),(1003,12101519022650443505689),(1005,3800484190580992409622),(1006,1031423832416952468),(1007,107598382910851808959569961),(1008,9187591054926460166291),(1011,16913006713),(1012,10920927384338698674184),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1018,3383679),(1019,3800421139085556629524),(1020,122060287942813),(1031,16980418747),(1047,31133566403654604560826376),(1079,711649014467035166),(1085,74357424264358147099312296),(1088,112713163579546),(1090,16980418717),(1091,126455112474729),(1093,83572547723273),(1097,4464580473187864035348),(1098,136903493329049),(1104,1139532214645030940),(1116,9187451443338011680916),(1122,16980476061),(1126,36573843105737397166587924),(1147,1121522215525195945),(1149,1026937271394050132),(1155,1135032458745421929),(1156,26296424243129542303277076),(1158,1116972980930379896),(1160,36573843357940076079423508),(1180,10330568516986596392967),(1184,105015642783903),(1188,188023401332823),(1191,28412966809682178847457288),(1194,3383639),(1196,3383607),(1197,2547993),(1198,1265545583842967574),(1199,18740379584583234373206036),(1200,3136194219649335025689),(1204,12148162693),(1209,9335115471769868869780),(1210,1396149973036736534),(1211,11437373172956055117855),(1213,468430991934480446),(1215,1067469668241670228),(1216,139104932896988),(1220,4464580491881843449881),(1223,2941271),(1225,1139540463667945636),(1226,3416405),(1228,1139538264443338948),(1229,968378385771675798),(1231,981897982155915292),(1232,1581225),(1234,1387138925356941332),(1235,9150274193224595308596),(1236,16980418780),(1237,262470492037476332793191841836),(1238,74357461301979076927676551),(1239,16711876791),(1240,12147990675),(1241,14295670931),(1242,12953567401),(1244,3088693),(1246,16711868629),(1248,6715317487940734992405),(1249,3416373),(1250,16980345037),(1251,16980222109),(1255,2924885),(1259,207264116547604),(1260,1387141674270367764),(1261,3383655),(1262,2941285),(1263,1139541563179573456),(1265,1139532766012637389),(1266,16980590749),(1272,12282405012),(1274,1396151622304153638),(1276,12953444519),(1277,9076816018191838306482),(1280,125906363785389),(1282,100617461989524),(1283,107603732989052392986918980),(1284,1139531116677685405),(1285,1396149973036736550),(1287,3514711),(1295,1026926273861558336),(1297,136904768676053),(1301,186923755470933),(1305,14765719697),(1307,1026920776303419446),(1308,12282405028),(1309,981897982156128310),(1310,11363577185613537116185),(1311,886458763938104537795170590758),(1314,1261083214357930004),(1315,1391629878721413128),(1318,12282404997),(1319,11363577184513824161817),(1323,92368640614409),(1329,257506036793998641153001570312),(1330,154487222747158),(1331,3210048751038095368212),(1332,3210048751039303434262),(1335,3394583733124747935764),(1340,8560320698775009263749),(1342,10920927384338228887560),(1346,10920927384338228887577),(1347,954848893111279751),(1349,990912325216346260),(1352,1108009767241474203),(1353,113260906021007),(1355,995408780232728640),(1356,118211795779732),(1358,9076694401208206639236),(1360,1337586683192967176),(1361,10920940892388331929625),(1362,1026918033095172228),(1364,1540287703248265241),(1366,1531292598487195668),(1367,1531292598487195673),(1370,16712122597),(1371,2040023),(1375,12953567377),(1376,1581229),(1377,2150128559605231334346751075393563),(1378,16712122581),(1380,2040039),(1382,1076465326785740958),(1384,1108005919353659590),(1385,186923755413524),(1387,9150337241971252297848),(1388,12544812896396356616212),(1389,31435871780660139646042134),(1394,9150409318807683252344),(1395,32644834507279762436161544),(1396,33551491928950896100589612),(1398,118758464233607),(1399,3800443658184345960468),(1401,1261030437330010132),(1405,16712007833),(1407,2924825),(1410,1121524412534521910),(1411,14899937487),(1412,118761685909663),(1413,14497276111),(1414,120411020517533),(1416,1035927981732978822),(1417,1107986125592780823),(1423,16711606441),(1427,138548666638360),(1428,14899970255),(1430,1108007568553975958),(1431,12147826821),(1434,16980590821),(1435,138552693170260),(1436,12544240884268098887705),(1437,138550679904310),(1439,139101174407316),(1440,841874186793285181288087486549),(1442,116010624778388),(1444,3468402264857574031380),(1445,15235195044),(1447,968391031027835033),(1449,1040457422433992870),(1452,1581105),(1453,10920940892388331913241),(1456,136352327770232),(1457,1031423832416747653),(1458,31133234447846164322787348),(1459,1040435979809628310),(1462,990882638268104837),(1463,1612345298226176038),(1464,12953567281),(1466,16711606425),(1467,13208364209916567371863),(1471,136352395354232),(1472,136351723749440),(1476,1112507869511753861),(1478,972878135497531540),(1479,9297978755151536250903),(1480,1130533264211607716),(1484,125355601207437),(1485,1121500773102297238),(1486,16712007863),(1487,1265562078530797588),(1488,27808430103891370167140360),(1489,229253879201812),(1490,2150190453584401461496005454520324),(1496,1396149973036507155),(1497,3800484172986658979881),(1498,186926976639044),(1499,1026940575633997924),(1500,229254349103124),(1501,154487558414356),(1502,27808430045344025523986452),(1503,16980345019),(1504,108202698242201285109932073),(1505,108202698242202934377373737),(1506,16980345005),(1507,8117540287063797440645),(1508,1540282755445891091),(1509,981897982156210240),(1512,106115154444447),(1514,11437260579116744433689),(1516,188023401275414),(1517,8412706206641659748509),(1518,9150553421901131186296),(1520,31133566489222998084861974),(1522,10921215642751927107592),(1525,9298127387684947132540),(1527,9113736533434378395812),(1529,136903963312281),(1530,10773348927599706152964),(1533,4464580457792821968904),(1536,13134568226422474448964),(1537,972895729159970963),(1539,2535563671855448907461402672087084),(1540,1139531664151838868),(1541,10330361342607443001351),(1542,1531270605033340933),(1543,12101532530699875459097),(1545,1261030437799796756),(1546,1139546510713069736),(1547,121509860581523),(1548,8412417914134711181333),(1549,544992735825420310),(1550,76170185763930494244798588),(1551,257506036793989633953746812936),(1552,206716307021865),(1554,16711491737),(1556,11437229051169768464409),(1558,14905446628855839596585),(1560,981902380337037398),(1562,31435023095294520595759112),(1563,981897982155816976),(1564,117110270763165),(1567,215421516141055859897210675204),(1568,2029313002488157380616),(1572,8412688192243149996164),(1574,1607802660835196936),(1583,116561185243190),(1584,3136252754899148898312),(1589,1581201),(1592,767589927709886204974876516390),(1594,117110136520861),(1595,7895918079571503816727),(1597,130307430326404),(1598,1477290084553752584),(1601,14899847325),(1602,936845489248256133),(1603,139102651064516),(1604,16711868569),(1605,62871669684270893469147278),(1607,1121488676460085288),(1608,136351723790456),(1611,1139529467276329108),(1617,138549739921448),(1618,136900472651816),(1621,999917878961578119),(1626,118757524668551),(1629,1044961022799421613),(1633,116561924366485),(1637,37480722203628425615786021),(1639,272378244514564324466885181462),(1640,139104060407987),(1643,463926292660912148),(1644,1139547059999326328),(1648,16711852215),(1649,16980476117),(1654,16711983287),(1658,136905708183705),(1659,990910679573217413),(1661,108314043252870),(1665,14899970129),(1666,15385134050507932082197),(1667,1139538264443338916),(1669,1396146124611641369),(1672,14899970193),(1673,136903493345433),(1676,9076770979996205637767),(1682,16711983320),(1683,9335165015764084760708),(1685,139104127328388),(1686,981901280825409620),(1689,11363577188362316300317),(1693,27918278760),(1694,136905708339413),(1696,14497210527),(1698,25233924137),(1700,8412679160296561352741),(1705,981897982155882520),(1706,1860038328989442073),(1707,76170517971993845298725020),(1713,18858582120),(1715,3800484194429417340950),(1720,13134550210374361849892),(1722,11363649242107862130708),(1724,954848886466486293),(1725,120960709165209),(1735,20871848040),(1737,11363577191111095369757),(1738,136904768659609),(1739,1130524467044843668),(1742,11437373172956055117849),(1743,188022327074841),(1752,9076870068535266394247),(1756,22885113960),(1759,122060086575261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c491823b0379 0x338c1e98375072e 0x234c301845b1352 0x365c13c425f8b52) (w 0x98c1f7891284c7 0x23142fd87df07d2 0x35d407082350a8a 0x1fb43f286d10f66)) (q (w 0x97c49084411842 0x234c18c8669114a 0x7a11ac9a10b52 0x239c49582350eaa) (w 0x30c211ac6b30d5e 0x244a12fc5310a82 0x26cc60e4045808a 0x9e606483d084c7))) (q (q (w 0x244415e8bd110fd 0x30e44308279045e 0x28e4006884104a6 0xc944b489f101c2) (w 0xc4a3427991be 0x2a6213cc27904f7 0x2fac1318343006a 0xd6495832502de)) (q (w 0x27c413184f11a31 0x12b4333803506c2 0x237c19282791256 0x9e66b185c0806b) (w 0x3442084f11256 0x1c9c382429181c2 0x8a449a8c210fda 0x210421b833f040e)))) (q (q (q (w 0x4e44664297801a 0x34420829710fe 0x24ac2568799127a 0x98c430829104f2) (w 0x3442080e10246 0x4bc6b18af284c7 0xd41a080e104c6 0x94c00688411162)) (q (w 0x24ac2af8b2c84c7 0x2f54097814110fe 0xe5c006884106a2 0x98c32683171b1e) (w 0xd61e8803504a6 0x94e09586bf001d 0x32ea131c55510fd 0x207a13cc57f0baa))) (q (q (w 0x13c431f42918626 0xc7c1d28370852f 0x14dc54542c78cf6 0xdc60af879885d3) (w 0x247a190c3210ec9 0x2d221bdc92b02a2 0x5dc13743bd81f2 0x1c9c36881bf134a)) (q (w 0xe94099813d0ea2 0x19ac0de83f50fda 0x156c05e41778476 0xda416881e0817b) (w 0x18420f0c35306a2 0x1abc1bd436988d6 0x2154000885287bf 0x12c024835a87eb))))) (q (q (q (q (w 0x106e18980c48827 0x1754301845b0c79 0xdec4d080348867 0x11060068840806b) (w 0x2482227c03f0469 0x2dd4419447d807e 0x133e27b8474893b 0x21521dfc3bf003d)) (q (w 0x24d226cc853003a 0x291c6ba44e380aa 0x1426358800289f7 0x2a01ec03d1225) (w 0x1d12285c5430a66 0xe4407f833d098a 0xd12262c529041e 0xa121a2c3290222))) (q (q (w 0xd5228cc24d05f2 0xd2406b83510642 0x14de25787328a67 0x142e2858c1707c5) (w 0x31da061c2e70185 0x2c1f242e78282 0x4940188b448a8f 0x1144904031978e)) (q (w 0x3cc2948776808b 0x239400e88e68a9f 0x5ae548816a8b5f 0x13ea2a3c00f0a8d) (w 0x5d41a944fb80e6 0x1c844e189591aea 0x1cc18c8a7d0e46 0x342c4ad844682eb)))) (q (q (q (w 0x8c428c43538272 0x8c614d824d05f2 0x213217cc6b11255 0x1cfc4ec45198a7e) (w 0x161c27645c182fa 0x7a42e044ed81e2 0xf3629783cc8b0f 0x170600e8aad02a1)) (q (w 0x21922ebc65f15a1 0x102c44e85df8aaa 0x102400e80030d62 0x17ce6478ac91152) (w 0x17cc00f86250ce1 0x350422c45f38a06 0x17d6432860d0e3a 0x253c02e841b14ad))) (q (q (w 0x384484441b83d2 0x2e2400f8c490722 0x211c20d8827112a 0x120c2ba853f0922) (w 0xea4562864b093e 0x155c56488a90812 0x226c4de88a50296 0x13f469285f519c2)) (q (w 0x132220dc4671162 0xd942bb8cf706fa 0x3494562864b0836 0xc7c44d436589fa) (w 0xb542d48753180e 0x1e4c1658ccf0d9e 0x4ec6b386770bfe 0x5442ab85931552)))))) (q (q (q (q (q (w 0x2adc45282570812 0x19cc2df88ab113e 0x229c56488a90af6 0x95e1b288a31a4a) (w 0x155c423809b1291 0x22a400e81510be6 0x329404dc3ef1592 0x34944538257104e)) (q (w 0x95e2ef83651146 0xc5c63584690681 0x226c39681af003e 0x4ec3cd85a90dee) (w 0x209c56488a91552 0x95c27b88a50a06 0xe2c26442578bbe 0xd964b4801e85ab))) (q (q (w 0x3d603480f502fd 0x293a0a4c1390291 0x1fb436886430b0a 0xdf607c87e5132a) (w 0xe2e44382dd0041 0x20e0628c850105 0x7a20dc5db003d 0x80422c41238246)) (q (w 0x133c27b82019616 0x11a612b889d1946 0x2274452803f1945 0x278a12bc46904ae) (w 0x11d41004469894a 0x95c45786af1162 0x16162a089c48403 0x164e260851d1651)))) (q (q (q (w 0x15142b94215842a 0x19ac3f28995042a 0x8562ae838b093e 0x11621c5c7b3140d) (w 0x13e42c282150a1e 0x22bc10084f11146 0x22c401f88a504ae 0x80612b88af0d5e)) (q (w 0x7a08ac115003d 0xca400f42159736 0xca6526801e84af 0x7a22cc14b0e15) (w 0xcfc00f421d843a 0xd0e1a1801e867f 0x7a113c227003d 0xd0400f436386c6))) (q (q (w 0x47608e801e8683 0x49a1a3c347003d 0x47c00f41278662 0x426084801e823f) (w 0x7a088c111003d 0x49400f41198232 0xc96192801e824b 0x7a193c327003d)) (q (w 0x8a400f42238446 0x8ae115801e8453 0x7a116c3310459 0x28e400f45db93e2) (w 0x17ce502801e8bbf 0x7a2facb2f003d 0x2d0400f4611969e 0x18b6572801e8c4b))))) (q (q (q (q (w 0x7a16fc2df003d 0x2d2c00f463f96c6 0x192659f801e8c83 0x7a32ecbdb003d) (w 0x31d400f46819812 0x1b3e60a801e8d7f 0x7a36eca01003d 0x1a8400f46df99f6)) (q (w 0x1b96601801e8d43 0x7a1a5c34b003d 0x108400f46d98db2 0x1b86370801e8843) (w 0x1dfa384cb67003d 0x43400f47178662 0x1cce4d8801e821b 0x7a39cc739003d))) (q (q (w 0x23dc00f473f97de 0x10d621a801e8e83 0x7a0e6c1cd003d 0x1d400f41898312) (w 0x43e198810e80eb 0xfb22d8c5b1003d 0xcc406843ed8662 0x326064801e81a3)) (q (w 0x17c2283c507003d 0xcc418645f18662 0x1d1e3ee801e861b 0x7a157c2af003d) (w 0x8c00f405780ae 0x114e229801e8047 0x7a006c00d003d 0x1b9c00f44418882)))) (q (q (q (w 0xd601a801e8dcf 0x7a1a2c345003d 0xc400f427984f2 0xc61988230803f) (w 0x24a2118c3f70985 0xe8c48e4331846a 0x6600c89288747 0x302a1fbc3191a65)) (q (w 0x82419e413d827a 0xd5e03783568413 0x244a3aac3a5037d 0x1554439835309fa) (w 0x9946a485e10ce6 0x256461481ba8ebf 0x8ec18c87050e42 0x6ee3af8ac91246))) (q (q (w 0x14742be89cf1671 0x1d7e34a86970bf6 0x1d960dd82bb1149 0xb9c1d481e912bd) (w 0x21543e3876510e6 0x2684452476582e6 0x2dd449447678376 0x2c0d84769846a)) (q (w 0x7443941b1801e 0x74491477390e2 0xc9c1a147758746 0x13c425682d48eef) (w 0xd3403186c285ab 0x1dfe070817e8ef3 0x24f2236c46d0f5d 0x322426a47818d62))))))) (q (q (q (q (q (q (w 0x190c5e04787923a 0x1f8c3a889db069e 0x1ad448f478d8fda 0x330c1a146b5807e) (w 0x2cd41b584650ca6 0x34ac64347999352 0x237a3d0cce3075a 0x247c43f892b0b2a)) (q (w 0x21ac2ca84d68f73 0x234a26bc5a911ca 0x1ee426b88d10f42 0x237c2d488f289af) (w 0x135e26b803f0b2b 0x9fa0a8c01d02a1 0x20444d882b0ba6 0x26d40a882350b52))) (q (q (w 0xd7a13fc4d70b2a 0x5b433382a70656 0x266c465432b8b5e 0x13bc24683ce86bf) (w 0x182c1af865919a2 0x157c0f386670656 0x165446585af02da 0x135c13f886b0972)) (q (w 0xeac1d382cd05a2 0x9fe1cb82c90742 0x15645e589c50fcd 0xb2656488f10aba) (w 0x23c416485410fcd 0x15742ac8bcb1592 0x100c2d38c708593 0xb463268342859b)))) (q (q (q (w 0x217a195c23b0f19 0x12ac041435f87ea 0x2c2c66c85768107 0xb4616886708743) (w 0x63a1e7cb7511a5 0x231449543f58a06 0x12361c3838910aa 0x1d6c49080cf079d)) (q (w 0x22941fa80e10dce 0x1c5648923184a 0x35241f7882e819f 0x234c45c82d11226) (w 0x140c564892316ea 0xac014802700ba 0x1d6c490807d114a 0x12340514027819e))) (q (q (w 0x22941e780cb0bf6 0x30944908ac91246 0x1b3c17c40cf9252 0x33c2818c250ce2) (w 0x8bc19f40cf9252 0x19c432689a11582 0x2eca013c0270a06 0x9c61288a516b2)) (q (w 0x234c4908ac91246 0x24a406788e70ed2 0x1642013c9290eb6 0x19d2067c2d10c96) (w 0x8d401342d1864e 0xf3e01f892885f3 0xe4446f43f5889e 0xfc013448d9096))))) (q (q (q (q (w 0xe6c17388d289af 0x12c4257854685cf 0x7fe11b81fe895f 0x130a134c0f904d1) (w 0x12c607c859707d2 0x10722a3c22b0d01 0x197c27b85d70256 0xb3e07f82ce8257)) (q (w 0x13942b681ad0b75 0x1ac40a841ad8ca2 0x2b24222812a883b 0x282c02089748257) (w 0x1e642118be48083 0x20e411d827d0656 0x180c3a887270566 0xfbc33588370fda))) (q (q (w 0xfa441583a90ba6 0x174c25444238972 0x1cc29a44458402 0x108e100842303d2) (w 0x1041c08143037d 0xea41fb89a512ea 0x50e2d484228083 0x208a031c5d300c5)) (q (w 0x9aa0dfc1430aaa 0x205c30782bd1722 0x236376808d07ae 0x21dc38781770915) (w 0x4f409984330d6e 0x21a443c88750956 0x4ce0bf85a91006 0x344409ec51d0981)))) (q (q (q (w 0x1c9c046813284d7 0x19ac0fa87ed0dee 0x174c1f783f1056a 0xf6c1f4820100e6) (w 0x2692046c1bf0286 0x782099c66b1372 0x224c3f681e90ea2 0x4e433581330952)) (q (w 0x7411a41438632 0x78600e8027037f 0xf3a15ec53d0905 0x113c15e84fd09e2) (w 0x113a15ec2bd09e2 0x23426144238102 0x20cc1c288210e2e 0x108c3f28995057a))) (q (q (w 0x2b4c46287168867 0x26aa245c57d0bf6 0xe3426085210a4e 0x208438b83f70702) (w 0x1b4441d834901ae 0x19ac3f289950fda 0x122c01d88368703 0x10cc3f287b3132a)) (q (w 0x108c15e88330cd6 0xd3c13f83808077 0x16e43108233009e 0x20dc2bf85d90b66) (w 0x1d4423883190d0a 0x2b4a027c66b0fda 0x1514594427f8e2e 0x198c20a804f04fe)))))) (q (q (q (q (q (w 0x2654219803b1072 0x1574419866b0fca 0xee15e8423039e 0x171c41b82dd1071) (w 0x108c0e7803b0b9a 0x2adc41f403b857a 0xec15e81cf009f 0x9fc04084d684ff)) (q (w 0xfc3b3403b8076 0x9fe15e82e50076 0x217c40e85450169 0x1a644b081e903de) (w 0x9fc2ae8ab7123a 0x24ca05ac03b057a 0xaf419a427f956e 0x1cc5ac87e8866b))) (q (q (w 0x1fb439383350402 0xec05a85cd0cd6 0x19ac3f687511a16 0xcd605a803b0b9a) (w 0xcd4342897f1189 0x137448b4381857a 0x50c38a85c7040e 0x1a141c08d7910a6)) (q (w 0x246405a803b0786 0x67415e8335122a 0x26542c942bd857a 0x157407c866b0fca) (w 0x2d415e81bf0076 0x44c30d87908077 0xec15ec5bf01a6 0x81201dc0b505ae)))) (q (q (q (w 0xc40d940b58226 0x17345db85310063 0x174c100830f040a 0x814374803b0b7e) (w 0x16fc2e98201061e 0x34c0eb80cc8227 0xec18782050226 0x174c10085c70b7e)) (q (w 0x44e10b847c81a7 0x11d408780b50f45 0x44c0408c8709e2 0x174c2e6820101a6) (w 0x33205ac5bf0076 0x24ea069c7f11592 0x34c298812b0062 0x81401d80b50b86))) (q (q (w 0x24ca018c5bf061e 0xc4100410f8c8a 0x2d42df810f0ba2 0x43e66c89a88063) (w 0xec05a803100b2 0x150429880d28063 0x44e10089a90b96 0x43c089821700bd)) (q (w 0x1dcc1fe876480bf 0xaec1c281cf09b2 0xc42df8afb08ce 0x44e05a8031079e) (w 0x44c10085d108f9 0xec05a803100be 0x9c3b388348063 0x1fc202fc03f1252))))) (q (q (q (q (w 0x271c2b180b58ab2 0x7a40f7885f103a 0x20fc48e803b12c2 0x1e8434c805f0102) (w 0x17e02f8ab700be 0x1622089c50f1a59 0x1ecc43a83ef06fa 0x114449741d78fca)) (q (w 0x17ec0eb8143040b 0xf0c342869b1352 0x19ac07c87e50f66 0x6c20ebc05f0062) (w 0x75c29882b10286 0xc401d83c30d0a 0x1e0a0a1c0f900be 0x3c1f483ef06d6))) (q (q (w 0x14c4263800b0022 0x18bc1eb41d78a3a 0x157c0eb869b0ae6 0x3e451e82070286) (w 0x26543f686d10076 0x17c018866b0fca 0xc42878d528063 0x161408981bf0076)) (q (w 0x17c211805f0076 0xfc3d082348063 0x24a2018c05f0062 0x1a6a01dc03f08ce) (w 0x135202fc54108c6 0x2040f08649023a 0x62447d41138062 0x50e2e982010b7e)))) (q (q (q (w 0x1cc0bf80e10c91 0x358c4d088330402 0x2adc48e81430226 0x21c20a1c03109aa) (w 0x20cc0a181390a0e 0xfd20a1c0310226 0x18244d483cb09fa 0x1a5c3288ce30f42)) (q (w 0x6b20a1c1430a7a 0x1944323855d0e36 0x24cc0aa883e8313 0x17ac2b38306835b) (w 0x94c005801107c6 0x191c32881890c12 0x44c1a486970d36 0x7a4222418988ea))) (q (q (w 0x354c0d889a101e6 0x2adc2ae8cd9133e 0x151423a81130286 0x139a0d8c1890a82) (w 0x3c005801102e2 0x6242a081b11616 0x5c61a4811308ea 0x222c07985d30a21)) (q (w 0x33644cf8d53186e 0x268458584ab0402 0x50c55b81711612 0x15042a284750226) (w 0x53c5de41718312 0x62641f885f10fa 0x6c607081cd029d 0x1fc42408bdd09dd)))))))) (q (q (q (q (q (q (q (w 0x15cc3238651023e 0x1a5c0e6853900be 0x21f442f855f0a8a 0x6c40d681ef03ea) (w 0x80455b883f00e6 0x8ac5ee818880bf 0x194434884ef0b3a 0x2cd4323851d0c9e)) (q (w 0x1c14103836a8313 0xfa40c484151276 0x14742b28cd9098e 0x1bcc4ca87251352) (w 0x217c0fa81830de2 0x20fc0398171110a 0x2adc40e805f0402 0xc408981431342))) (q (q (w 0xb142a380948313 0x18dc2a288c508de 0x17c0c480e1029e 0x50c4d08ab7103a) (w 0xa9a02fc0310226 0x2a621d8c8b0152 0x2a4114802f055d 0x1a54327867f05fa)) (q (w 0x10dc5de887c805f 0x53c017860f07a2 0x15cc28e854510be 0x50c25c855d0942) (w 0x2adc02f8113107e 0x1ce455b810f0062 0x20da02fc9a10062 0x147451584c11832)))) (q (q (q (w 0x19ac3f289950a8a 0x17c4d080210226 0x1de439740218286 0x82087c34901ae) (w 0x2b3431c418988b6 0xf4c21b8603101e 0x15ac1a48189035b 0x626154802102e2)) (q (w 0x4f2031c23900c5 0x50c33587e5132a 0x17c4d082010ba6 0xd2417581ac827b) (w 0xaa401081710ad6 0x39c0758820835b 0xbf405440e78982 0xd3401783670c1e))) (q (q (w 0x35c139826d1116 0x18c35b402f8692 0x624017821b0e1e 0x15ac25c834901ae) (w 0x1c9c010858302e2 0x1f944ca80e70fda 0x268410085d30cd6 0xc402f851d0a8a)) (q (w 0x222a017c1130286 0x9bc04b805d018e 0xd0c3a382070456 0x1d4a031c34f062e) (w 0xc84362867b089a 0x18c11d8239069a 0x160c1a480d701c2 0x6b41e98397027a))))) (q (q (q (q (w 0x15ac2a0802f05d6 0x1c9c3a8802102e2 0x1f944ca80e70fda 0x268410085d30cd6) (w 0xc402f851d0a8a 0x2082010c1130286 0x8426080f701fa 0x26542a2851d0226)) (q (w 0x174c0a1866b0fca 0x8602f89a10402 0x216c079808d098d 0x1f944ca80211076) (w 0x268410085d30cd6 0x50c2a2851d00be 0x9ac61b40218226 0xad43f281f5132a))) (q (q (w 0x1cc2e9866b01e6 0x15940108d53133e 0x44c2a285410a62 0x17c4d0820102e2) (w 0x2ed434040218286 0x2edc00583ef045e 0x19f44d48bc50c12 0xc4010869b0d2e)) (q (w 0x50c33587e5132a 0x17c4d082010ba6 0xbc0108568805f 0xea403983588043) (w 0x2b2449187410402 0x13640f4834905ce 0x1dcc08981cf070a 0xc40df82e50a0e)))) (q (q (q (w 0x840a184b9003a 0x17e4d08200805f 0x840e7802f008a 0x44c0a184b9003a) (w 0x27943af84d88043 0x2b2433487750b86 0x119c01f891303b6 0xbc61281ce805f)) (q (w 0xbe1fa84670b46 0x52031c44f05c9 0x27c3ba401581e6 0xb940e780451592) (w 0x135c01782010076 0x1aaa01dc44f005f 0x365441c408d8812 0x243204bcac90bce))) (q (q (w 0x16c192873306ca 0x2a62e1857c80b7 0x31e468800111a5 0xbc30185e11325) (w 0x178401740e78cd2 0x19a401740eb8cd2 0x277c4078088805f 0x97c073849f090a)) (q (w 0x2b24075802f1302 0xbc5ce88d2805f 0x178423380448113 0x234c58f82010112) (w 0x19a40138835005e 0x1cc5508704805f 0x39e01783308113 0x3ae08e86df0c21)))))) (q (q (q (q (q (w 0x3ac27a811d1969 0xa3410040eb85f2 0x13e42fa818e81ef 0x3207ec2f90232) (w 0x50e040813d8d5e 0x13e43728ab7121a 0x19aa07ec2f901fa 0x8020b8c5c70656)) (q (w 0x88c1004189936a 0x6c617f83d6835b 0x17443808b531265 0x265431241bf8b7e) (w 0xcfc10382730e46 0xbac2358327037e 0x2b041eb8577054e 0x2adc48e87c90362))) (q (q (w 0x804026805d15da 0x32ac2ac855d001e 0x32d40af818d00f2 0x50c04084f9001a) (w 0x3617c80eb01fa 0x13608482570685 0xd02075c16105bd 0x6207ec34705a2)) (q (w 0x247200cc4d30002 0x44c09e4143893a 0x3400085a911a2 0x21d2089c0fd023a) (w 0x16645778b050296 0x212c2128842827b 0x245209ec13d0a52 0x4f44688871073a)))) (q (q (q (w 0xc0c69283970402 0xc204855507a2 0x10d45ba8afb0a06 0x47408a80e1001a) (w 0x16a400c413d81fa 0x4f44d3815f8aaa 0x4f608980fd001a 0x3203cc0790401)) (q (w 0x44c1d1415f82be 0x4f407e811d02be 0x57e2aa88768227 0x25545ba88d70792) (w 0x245c07085c10f0a 0x44c5648859023a 0x3409e80fd022a 0xc643858200801b))) (q (q (w 0x309425b809a81fb 0x25243c987b3160a 0x26e56488d70aae 0x3404d855510d1) (w 0x26e28189af15f6 0x256419c875504f9 0x1c8c39089c3061a 0x634070805d04e2)) (q (w 0x3f4097814706f2 0xd240b981c50476 0xa5457d85bf0a06 0x44e100800d0632) (w 0x25ec06f83950981 0xde41ea80e1072e 0x44c097812105d6 0x21e411d80fd0812))))) (q (q (q (q (w 0x714074855510ee 0x6bc1008ac902e6 0x26c0068319184a 0x129a04dcafb0b7e) (w 0x322401341138a86 0x26e334809b022b 0x26c33481510229 0x3f42aa8b8e8137)) (q (w 0x140468988df0606 0x2b24006837b127a 0x3f63348c89004e 0x3f43348c8909ad) (w 0x68c39a810e81fb 0x1ac03883830e4e 0x11ec05187c3028e 0x170c18c824b17c2))) (q (q (w 0x32c2ff820f0476 0x32e334811480d7 0xf0c612806b0401 0xe8c48c80fd001a) (w 0x32c5ba88d10cd2 0x1d6c48a40cb8136 0x21da04dc09b0196 0x35d4055873d08aa)) (q (w 0x1f8407080cd0f5a 0x100462480db079a 0x25c100871d1712 0x19a44de802702e6) (w 0x124c2f08cf50c96 0x26bc46b83191b2a 0x34564809b0a02 0x45c5c48c48812f)))) (q (q (q (w 0x178467a864b0a02 0xcca065c09b1b2a 0x28c42b40cd82ba 0x28c3c140db9096) (w 0x28c40b410f8f56 0x2ac00741159016 0x242209ec71d0c1a 0x57658288750752)) (q (w 0x17ec043879f0229 0x2dbc23c85fd046e 0x1d144ed87b50d9a 0x21a419e873d0e86) (w 0x15ec051820f0676 0x127c36a848f02ba 0x147409e800f08e2 0x1f8426480e1021e))) (q (q (w 0x2e242008c49079a 0x5cc0e280db0e3a 0x32c4d7800d01fa 0x192c28083030402) (w 0x36542f085bf19ea 0x26c4de80270812 0x1aa043c0970cd2 0xe44246885710b6)) (q (w 0x80401385e1010e 0xc0c06589bd1b2a 0x19a400683c3135e 0x26c28080fd0d0a) (w 0x90c5b7406b812e 0x25e3038638810f 0x200a04dc2890401 0x21f2065c1f903da))))))) (q (q (q (q (q (q (w 0x36e43988710002 0x3f60fb81ed1045 0x35607e80d51041 0x42400981ed10dd) (w 0x7b406d40fd8232 0x13fc28184f906be 0x7e403d880281b7 0x2002087c84310de)) (q (w 0x7b40f9801300f6 0x32d40c78153021e 0x32c1af40138316 0xd8422980770cc2) (w 0x3f41918aed031a 0xc9406d8013023a 0x207400088128027 0x4741af81f9102a))) (q (q (w 0x12c1b086610682 0x13440ac832500ee 0xbe203bc0130156 0xb940cf407b8002) (w 0x269a03dc07b0197 0x47403d89130d6a 0x134403b8187020e 0x1de00981590156)) (q (w 0x13e448680010dcd 0x41c08c81090d42 0x1ee0ac8187031a 0x2dd437380010fe1) (w 0x10f4221846d0892 0x46408481850d42 0x32a055c1730692 0x140c27c84ff0d66)))) (q (q (q (w 0x1dc03d80ab171a 0x71a009c4210026 0x1de04785f503ba 0xd0203dc04b0181) (w 0x6d403a408f821a 0x2ae08f834080eb 0x5a412482db0105 0x2ac0164083814a)) (q (w 0xeec041835d0cc2 0x47c03b4083864a 0x1694341887a80ef 0x2b243308b1f0cb6) (w 0xf9421e844307ce 0x1afc03b802d0892 0x58c0b4816d064a 0x1074439402d8106))) (q (q (w 0x21c4399886f02de 0x1de19286bf03e2 0x4340b7841d1069 0x6d403b81430682) (w 0x1acc01683250d7e 0x7c441f40838026 0xca403b40a590fa 0xb600986b3005a)) (q (w 0xb403a80070105 0x5a404740078026 0xc943ff81f31046 0xb600381b50026) (w 0x81c56287db0079 0x47c31f85f3102e 0x198440a87d31032 0x5b40b481631592))))) (q (q (q (q (w 0xb40fd8517103a 0x1acc192812f000e 0x205c1038cd6800f 0x48c36e88130bbe) (w 0x176c40c894101c2 0x145c40e8ac9042a 0xb600386b303f6 0x171413682a30e45)) (q (w 0x1b7410382f5106e 0x93c4a085df0402 0x4344118233093a 0x20e41b080e10246) (w 0x198410a85db03e6 0xb441f87ff1592 0x1acc0da8013064a 0x2ad4552402d800e))) (q (q (w 0x93c2ef84ab018a 0x47c086804b00a2 0x20fc33085db06c2 0x1acc0da8013064a) (w 0x1ea025c02d000e 0x2ad413083bf1732 0xb7c2ef84ab163e 0xc94564866106c2)) (q (w 0x14601680070786 0x104c11280930181 0x28404889410072 0x24c3f840398956) (w 0x192c13080bd0602 0xd6c15f805b0c8e 0xe425583630e12 0x89c399890c80b7)))) (q (q (q (w 0x21f401c805b1282 0xb402581f100a2 0x20fa003c6b3000e 0x2a1a016c85f03ee) (w 0xb433085db158a 0xe600980070d66 0xd8416f8b1f04c1 0x12e5648661064a)) (q (w 0x12c0b183650f5d 0xb401c80d5064a 0xe600980070d66 0x2adc284846709b1) (w 0x1acc016803903ee 0x2f12003c013000e 0x363c1d840138a8a 0x12e2f189988073))) (q (q (w 0x1eaa028c00d0bd9 0x243202dc5a90042 0xfc3d340758d66 0x1ea417187a680ef) (w 0x16c2f6407780ee 0x12c1f6405b8f4e 0x15406e82008097 0x12c3c18c890f5e)) (q (w 0xf9c02d87f10cbe 0x1dc2d2879d07c2 0x110c21e87a70892 0x1dc55b85a48097) (w 0x1e9c221843d0892 0x1de01f802e80b7 0x1df203dcaaf02a1 0x187402940838876)))))) (q (q (q (q (q (w 0x23e1ee82d280a7 0x542043c409010d 0x1abc02540918a9e 0x2a43458d048097) (w 0x804110857b0596 0x1e5c3df876f0a92 0x1d743fb8583040a 0x170c5ec87930f66)) (q (w 0x802050c3ef02a2 0xc1410040ab8bce 0x32e10e82008183 0x80206dc30f0401) (w 0x178c10040dd8bca 0x41e2ee820081fb 0x802086c3110401 0x1f4100410f85f6))) (q (q (w 0x456126820080fb 0x80208cc2510401 0x93c100413d843e 0x54e14282008287) (w 0x8020acc28b0401 0x99412e415d850e 0x58e132822e82c3 0x17b20b4c2650459)) (q (w 0x16c48687a70042 0x16e02d8074830b 0x1eac02d85a90f49 0x1d6357805b830a) (w 0x6b42cd4185921a 0x166c1618168830f 0x27746b841698b2e 0x61a0c5c57b16de)))) (q (q (q (w 0x12c028418781fa 0x6360558afa80a3 0x1ac3d286b100b5 0x1eba028c051121a) (w 0x5a20c7c05100aa 0x1e0c0c281698bc2 0x63e1f383e1031e 0x24340c780ab0c89)) (q (w 0x2ac511418f80ea 0x2220d1c18f0f3a 0x26bc3d5823b02ea 0x68c0b48783041e) (w 0x13cc32b87ad01c2 0x1ebc1f383e11592 0x6140c7879d00a2 0x12bc25987d48113))) (q (q (w 0xf8429f871d0906 0x27c055417580b6 0x1eb432587ab0cda 0xf8456484cd19c2) (w 0x49c0c280510f5e 0x2243d4805102ea 0x49c27e8184824f 0x3e41cf8192824f)) (q (w 0x1e741c480890f52 0x16c02887af024e 0x1e140e480ba80b7 0x15ec1f782a50812) (w 0x2ad43c185c315a6 0x1e9402d87ab0cc2 0xf6456487ad00be 0x1ea4093879d01f2))))) (q (q (q (q (w 0x16e02887af0112 0x16c0b480550f05 0x49c3ce804b121a 0x1443d783e707c2) (w 0x28458983768097 0x198455a878307de 0x12c04f87ab064a 0x1eb420480510f5e)) (q (w 0x504050405b9592 0x2e743c187ab0113 0xf8402d80ab030e 0x12c02887af07ce) (w 0x54a025cac90f5a 0x8cc31a84870586 0x2ac339405b8c26 0x1ebc27e809f0177))) (q (q (w 0x1e7456487ad00a2 0x33843d540518096 0x2434025879d00a2 0x12c55b87a88097) (w 0x14603a804b921a 0x18ea03ac0b90c71 0x127c30d852d0522 0x14bc29f80b710c2)) (q (w 0x14fc3c488f30a76 0xc4c03a84a28173 0x2dc2ea881f0c36 0x14ec29780b90a5a) (w 0x1d66df857310c2 0x5fc43080e105d1 0x2dc40f806f0a5a 0x1d424f84a50956)))) (q (q (q (w 0x2cdc49e887f11e6 0x2de0a08bfa80eb 0x15342ab8d6300e9 0x504001894702a2) (w 0x262449540759256 0x49e60d892a8173 0x5a608c810702b9 0x23aa0bac0f30a21)) (q (w 0x616564883900d6 0x61e060810f054d 0x12a05ac55d0169 0x4ac008800f0016) (w 0x13dc33484611616 0x64e27b8756831f 0x20a0d1c4ad0d39 0x43431e41bf887e))) (q (q (w 0x3f431e41c7903a 0x736252860501b6 0x24a40e6809f0e25 0x20fc29d83f90346) (w 0x75e27e893b09fe 0xfe40d186cb1251 0x13f40eb88f10a76 0x75e17085bc8347)) (q (w 0x21fa0d1c1bf0345 0x157c0f241bf8b1a 0x7761f784c483b7 0x19c408e80cf0ce5) (w 0x3dc588809a819f 0x1dc4214810483c3 0x41c0ac410593b6 0xe0c18d41598232))))))))) (q (q (q (q (q (q (q (q (w 0x1044532893883cb 0x12042c541ed827e 0x7de1c984ee83e7 0x332a0fcc51d0d8d) (w 0x15ec054875d0852 0x7ce0f981f683f7 0x7de08381150975 0x1fb43a8823b147d)) (q (w 0x142100c7e313b6 0x2e005800f0022 0x18ea007c5410a62 0x16dc2bc86350896) (w 0x45430e81f7021e 0xb840574011820e 0x1a7c20b83b7025a 0x157420a872909f2))) (q (q (w 0x23940108c5e815f 0x2c2c05f8bca825b 0x13e40408475017f 0x856359803f046a) (w 0x15cc2ac85851795 0x85e359803f046a 0x17ec3b687b30151 0x19f403786930862)) (q (w 0x12942558bcb101a 0x1acc0968217092e 0x17a40c342178b8e 0x34ea0c3c6330c72) (w 0x61c2fd80a90f66 0x287c10b849f0c3e 0x6cc5df89a911d2 0x19a4475882d0b8e)))) (q (q (q (w 0x61e10a86b3025a 0x19f42c285691475 0x61c01085a90d2e 0x341a0c3c03f046a) (w 0x85607e81ad0c82 0xea419582cd0401 0x2c2a10bc7ed0ea2 0x8d40c3800f09f2)) (q (w 0x171c081421b807e 0x275c23b410381e6 0x86c081882c843b 0x1acc09688eb1142) (w 0x17a081c1870a3a 0x16a446b89c1043a 0x151408180210102 0xfc11a81870a3a))) (q (q (w 0x2fa081c6b3025a 0x8d427c84750d66 0xdf41c540bf807e 0x287c2e6866b0fca) (w 0x20b409689a911d2 0x8a0c3c6b3017e 0x18c210dc60300ae 0x19ac3f587711a06)) (q (w 0x23a450f85cd0022 0x61c0d9861d0436 0x4b405f882d0592 0x8d408186630d66) (w 0x75c24a4011807e 0x28ec2ae849f082a 0x193c33e861d0b0a 0x842d486970366))))) (q (q (q (q (w 0x8d408186630022 0x1a1c59c4011807e 0x147445088e9105a 0x23546dc8b38817f) (w 0x16a415e882b1096 0x186c05780bf0042 0x14742a2800f06ea 0xfc11a81030022)) (q (w 0x8d43d086b3025a 0x30431e4011807e 0x10ba057c0fd0c0e 0x2fe24b84ab084e) (w 0x1f9a060c4ab103d 0x11942b941038022 0x247c2718840830f 0x237c01c887e83af))) (q (q (w 0x27c46f40399082 0x504093421b927a 0x2360468838824f 0xbc210ec4ff0ae9) (w 0x1abc3b1421f8022 0x85c43f42218022 0x44357893d11be 0x441ef42178cd6)) (q (w 0x89e0088b368447 0x40a114c3d50205 0x624081422d87a2 0x237c275887e8313) (w 0x1fb43a886af127a 0x17c081422f9a8a 0x56c0ab81e28487 0x2c2898217076e)))) (q (q (q (w 0x884585857108c2 0x55e1218223043e 0x24f446f81771081 0x90c0ab86af1286) (w 0x55e06b821f0022 0x90a01cc6af0071 0x88c0ab855f045e 0x2afc40f41578022)) (q (w 0x2104430835702ef 0x1fb437b81030022 0x78e357821f0cd6 0x24f44208409017d) (w 0x15cc27882350d5e 0x1dc40f1853f0ff2 0x87c008866b0fd6 0x4459341e382ae))) (q (q (w 0x88638e800a842f 0x8be278855d0ab2 0x127c124c52f0015 0x13fc10e871d0ae2) (w 0x1834585800a843b 0xe2126c4f10b92 0x2cea01cc21f0022 0xe412682351b3a)) (q (w 0x85c33587ed0ea2 0xe5c0ab821f0022 0x93e0088b3a8073 0x55c10e803903c5) (w 0x1abc4a4893c8073 0x4433587e312aa 0x15341178235043e 0x207a01cc1570072)))))) (q (q (q (q (q (w 0x115a0a4c87f0292 0x1fb4393893d16e2 0x62403980110cd6 0x3410b821f049e) (w 0x55e35781030072 0x1cbc36186551819 0x10c30b82ab063e 0x80422b834f06aa)) (q (w 0x24f411d870502e2 0x1f944ca87271286 0x19ac3f687511762 0xe5c12186af00e6) (w 0x4411380d702ae 0xe40068217043e 0x922021c24f0206 0x207c0c884cb065e))) (q (q (w 0x358c0be852d01c2 0x21fc430813903d2 0x155425684f10836 0x3410b8011006a) (w 0xe402186af0206 0x40a01ac21f049e 0xd601a80398b52 0x882021c1ef02ed)) (q (w 0x55e2788b0b052e 0x150c43080ff0081 0x12942e48d7b10fe 0x25d4097872b0016) (w 0x714127822d072e 0x1d4401a86631286 0x90c6a287ed0da2 0x85c3b182231616)))) (q (q (q (w 0x40c2d48011044e 0x18342b0800a8083 0x21fc133829e81ff 0x8d412185d301fe) (w 0x10410e81570e3a 0x40c10b80110ec6 0x2c34089800a8083 0x1abc02041139616)) (q (w 0x1a8c05789348083 0x12fc02e8403017e 0x10dc119812f02ba 0x21fc0de89750abe) (w 0x1dc41e98d0b072e 0x1fb43f582070ea2 0x17c4111866b0266 0x1040b98011044e))) (q (q (w 0x40c06d8035020e 0x21842558276815f 0x25840f781e9103e 0xffc01580f6817f) (w 0x10dc09e86070b3e 0x156411480bf10fe 0x241c0e682dd0016 0x89c0088041015e)) (q (w 0x36c01a81070446 0x40c008829f0206 0x93c1a982628057 0x10401582270206) (w 0x2afc05940af8022 0x10c43f855f03ce 0x30431e4043825e 0x21fc3e6860703de))))) (q (q (q (q (w 0x10c1da83af0766 0x111c057841f04b6 0x15fc16e87ed0dee 0x75c6a2858f0baa) (w 0x89c2f8802b0ba6 0x5cc01a81030446 0x512015c0110082 0x1a9c03a80171ac6)) (q (w 0x40c1e181270cd6 0x12e400880350b42 0x5e02082350056 0x55c00b803911bd) (w 0x4412185d30056 0x82c29940178d5e 0x190c1138d710542 0xea411a8bd502ae))) (q (q (w 0x93c4a182670272 0x1fb43a889350b52 0x4433587e50f66 0x3410b82430ba6) (w 0x6fa015c103002e 0x89c3eb849703f2 0x1dc43f28935049a 0x90c2e9866b0fd6)) (q (w 0x21fc00b800d042e 0x355201cc1030022 0xe411a80b700ea 0x1cc01a85a10786) (w 0x174c008866b0fc6 0x5c00682170486 0x1d405c40398206 0x16841e18235016e)))) (q (q (q (w 0x90c03985d3006a 0x40c00b800d042e 0xac01c40418022 0xae08185a9049e) (w 0x142c1e083730395 0x8cc5a984bb0832 0x21fc09c86b90efe 0x16a443083d3086e)) (q (w 0x9e42bf85d50cc6 0x144c2a5403985ba 0x76c31e81bf0c0a 0x7a409784ab10fe) (w 0x5d415a817f103e 0x9e401c81b501e6 0x1cc01a802b0baa 0x1fb437b8751044e))) (q (q (w 0x93c02081570cd6 0x90c2e980110b52 0x40c00b800d042e 0x1dfc09781da8057) (w 0x5d443087770342 0x1c7c40f8149040e 0xbac18983090f9a 0x1fb437b87270056)) (q (w 0x1040ab82270cd6 0x1cc2e985a9049e 0x5c00682170486 0x4635780110206) (w 0x176a00bc0cb0bbd 0x5bc229402b8212 0x265416740358286 0x106252800a8073))))))) (q (q (q (q (q (q (w 0xd0a021c327067d 0x27ea03ac11f16da 0x3441540af864e 0xc6414740b39196) (w 0x23a40068836816f 0x2fe09c82748173 0xfa410380fd0dd5 0xa945d1833d1266)) (q (w 0x12a060c9c301f2 0x12e256810b06e2 0x2a065c0dd0cdd 0xc26781930b0a) (w 0x247206ec51d0d62 0x42606e810382ae 0x1d5c3f884a50741 0x2ca4005410b88ea))) (q (q (w 0x24ca08fc55f1906 0x49e41f80551352 0x2d40bc80a51489 0x20742b1810d0abe) (w 0x4ce41f80f904d2 0xfbc09983150de1 0x20fc09389a91266 0x374084851d024f)) (q (w 0x67a084c0dd033e 0x42427c813d8216 0x2d2084c0dd0a3a 0x24ca0a1c19f0b0a) (w 0x1544a386f10072 0x13c448e85291826 0x217c41f80f1005a 0x2a01cc0dd0212)))) (q (q (q (w 0x51623484750eae 0x3740a18039033e 0x37409e40398a3a 0x344440e413d8a3a) (w 0x251c06086f104d2 0x4f4278891d0a52 0x217c41f83870072 0x147406e81090286)) (q (w 0x42627c810a8073 0x67c06e80390a3a 0xe3c104403981ba 0xee40398c4c81bb) (w 0x4f633189ac8217 0xb520a4c0210e25 0x9620aec5590aba 0x17c478417187e2))) (q (q (w 0x40a0bbc03902eb 0x5244a3885f0a52 0x298a081c03911e2 0x26ac11b82ef0262) (w 0x5c42178407072a 0x270c3b780dd03ca 0x7bc60986f10de6 0x125c40e855510fa)) (q (w 0x24fc28e85731a22 0x20fc07c80731216 0x55c48e85250a3e 0x5dc2e58149128e) (w 0x11a098c03911e2 0x8345d28137013a 0x126c19b87ef080e 0x1ab41d5868f180e))))) (q (q (q (q (w 0x1fd406e81e515d2 0x304c37886ef1386 0x3e4039890b127e 0x11e33b85250a3e) (w 0xc4c04980c30c45 0x11c0f7881d0f3e 0x2d443e84a50c0a 0x4c42a6855d0abe)) (q (w 0x24cc0a489471276 0x40c0ab891d00aa 0xe4478883f02ee 0xa9c30384b0808f) (w 0x107c37881a7132a 0xd4c0f788dd1826 0x1fc440e855510fa 0x175407c8c831a22))) (q (q (w 0x15449982dd0afe 0x27641f8157123a 0x304c37889950961 0x18f4189881d03de) (w 0x2d443e84a50c0a 0x17542bf809d0abe 0x3e402a8933008e 0x5dc0818157123a)) (q (w 0xe428e88f1107e 0x5742b84047956e 0x33446e80a31266 0x147408d804b1276) (w 0x24741c8817709f2 0x11c04089470a52 0x12b43e2803911e2 0x14742698529123a)))) (q (q (q (w 0x11c040894702e6 0x44a01cc03911e2 0xe442f804b89f2 0xe60238c89008e) (w 0x2572023cabf1039 0x4e41e88447072e 0x1a6441f88dd0632 0x5d44788157123a)) (q (w 0x13a204ec8f10b52 0x13c41d680d10286 0x28e04e891d095a 0x13c429e815d0289) (w 0x127c13481c68187 0x26a40608cd90de2 0x27430180c3123a 0x272060c0fd107e))) (q (q (w 0x3040cf40cd8d62 0x30604e885f070e 0xeb4643853d1a4d 0x3002051c91d0146) (w 0x1b6c49d808b0b86 0xc74103806102d2 0xcf40e1810d11ba 0x1a403782411b26)) (q (w 0x1c0c3da805d081e 0x1e3c3c58ba10da2 0x3c44858b3907de 0x251a030c387107e) (w 0x24cc03080a3019a 0xe442f802d0182 0x22140cf4061813a 0x4ca034c061013a)))))) (q (q (q (q (q (w 0x247407c83ef173e 0x27441f803902ae 0x1840348933033e 0x2eec6094061813a) (w 0xb40788157123a 0x18404e803910be 0x49c48e4039907e 0xe404e854502ae)) (q (w 0xeda01cc09d033e 0xea4352887d0ed6 0x1cf44ac89db04fa 0x237402f85cb07ee) (w 0x55c48e885f0722 0xe404089471276 0x1bfc6ab406191e2 0x13e42af815b0b92))) (q (q (w 0x153423040698102 0x1cac309800b0d5a 0xd44119812f0b6a 0x1a443e83a9069e) (w 0x1fd42bf85d50cee 0x77439e893312b2 0xc64331805f07ee 0x24745bf88dd00c2)) (q (w 0x251c58581570722 0xe447884f90102 0x2c2c66c406190be 0xe4034c4f90212) (w 0x23c2030c061033e 0x12c01c406f8aaa 0x7ac07b403980c2 0x15448b404b82a6)))) (q (q (q (w 0x1c945424055925a 0xfcc15686f3174a 0x126c60f818309f6 0x186039820f0216) (w 0x216201ccab70071 0x206496873103aa 0xe4045c6e31251 0x28e0788586813b)) (q (w 0x16b2060c1a309bd 0x190c3de86d103fe 0x1ec0d28bb90f1e 0x54407c83910a52) (w 0x28e1c880a280f7 0x1024037840b10f9 0x24ec38980391252 0xb640cd40cd91e2))) (q (q (w 0x1be43e886190526 0x15445e486ad015a 0x1c1c50787fd01ea 0x35543a787510dde) (w 0x28c1d48d0b080a 0x155c33b813b0816 0x1fc02486008147 0x56439d81530052)) (q (w 0x28c46e86650232 0x36c06685a1020e 0x21f441f80391252 0x23c40a4894700de) (w 0x237404f80a28053 0xe4494806f10fa 0x23c40a48947107e 0x2c2014cb810052))))) (q (q (q (q (w 0x2ba4356868f0756 0x1fec03380dd03ca 0x1e6c50786f70da2 0xef46cf85250a3e) (w 0x7b409d86770aae 0x12441fd404981f2 0x276358809c80ff 0x14340cc40298052)) (q (w 0x1bec36186c1036e 0x29a2056c2990e5e 0x5d2058c3190476 0xf140cf409d813a) (w 0x25c03f8c8a819b 0x184c18984ab1466 0x2643568933103a 0x1c1c3fe836f016e))) (q (q (w 0x1d3c3a880fb1386 0xea44bb89090e96 0x1534112887d0296 0x251c10e86770722) (w 0x24fc48581490e3a 0x13fc04e80391252 0x23c203fc85f0052 0x1fe014807f019a)) (q (w 0x1c7407285370fe1 0x1fc08b853f09fe 0x1b5a03fc02911ba 0x37c14184bd0c56) (w 0x107403740978812 0x1fc48e80290032 0x2d8200cc0391252 0x32444a340298e26)))) (q (q (q (w 0xe4494806f807e 0x14f417240198032 0x6140a088d680ff 0xe403b40999592) (w 0x1cc185409d8032 0x20ec03588ec819b 0x20dc03588e881a3 0x20cc03588e481bf)) (q (w 0xe403b800281cb 0x9c41a40f58032 0x3ee017892a804f 0x239a081c31908b1) (w 0x41e00c80390376 0x235a084cce111a5 0x21aa085cac919c2 0x1c2c081842b00d6))) (q (q (w 0x1ac41141038632 0x3384415411390d6 0x13f405d411780d6 0x1ac407d411b8032) (w 0xe408d8912824f 0x244c08381088263 0x41e09880190072 0x41a084c71d01fd)) (q (w 0x41e01c8019024e 0x1ac401c805f11cd 0x49e00c803901f6 0x11467681bb11a5) (w 0x12e401c801911ce 0x3ec3588127020e 0x67207dc0190072 0x2b2448b84090816)))))))) (q (q (q (q (q (q (w 0xf2083c01901f6 0x41c468412799da 0xe405d84fd024e 0x4242b841078032) (w 0x21ac42681098a7e 0x41c3dd88e48263 0x2b2083c0190156 0xfc41c1838f047e)) (q (w 0xadc5338a690f26 0x10245b28bd90fee 0x8640a080f902a2 0x2b2447588e10632) (w 0x3ec46588ed0032 0x17c07d88cb0e5a 0x7240ef40ad820e 0x170c3c2878b0812))) (q (q (w 0x23a450f8ad90af6 0x2b41a486610196 0x2b2402f88e111d6 0x3ec08380f90032) (w 0x1422056c0f50d62 0xc446b4107813a 0xc600c8ac911d6 0xc404f84670bed)) (q (w 0x2b407d80190072 0x216427e81088063 0x28c276891710ee 0x235c04c831908fe) (w 0xc410d8073126e 0x2b400c8ac901f6 0x125c27e85748133 0x253c26d88d10a9a)))) (q (q (q (w 0x10242e580730252 0x2c1c00540a3813e 0x13f438e860d01fe 0x13041b6839481ff) (w 0x1bbc35e899512aa 0x60c18583f10de2 0x3fc46880f9029a 0x28c09a813f05ce)) (q (w 0x172c03980d70072 0x2b404f88d90812 0x202a051c01901f6 0x7a40f7884b000a) (w 0x1627e80ff10d2 0x130460784990729 0x1e4c3cb89950ede 0x7f40cb89490213))) (q (q (w 0xfc403d86bd0e1a 0x53402481ed026a 0x1446880f90252 0x27c20488d90146) (w 0xc410d80990b96 0x2b2407d80d7015a 0x21404040318032 0x2b401880730f02)) (q (w 0x2342024c0191592 0x2060a8800308ce 0x64024809f0d62 0xc6056803101f6) (w 0x6401883490215 0x2162d480308093 0x4ec04cc557129d 0x1cc03080f10262))))) (q (q (q (q (w 0x23b447084090b96 0x7a428c8a3280c3 0x18407f886b0a46 0x34f427e85e111d2) (w 0x198405680fb010a 0x12602480190062 0x12602481070031 0x645648ced00a9)) (q (w 0x4b202ac031015a 0x17bc5bb401d803a 0x18ac1b68ae90872 0x25544ed81e501ba) (w 0x60c37886ef1386 0x10242e58073019a 0x252408481fc80c3 0x10242e5819700f6))) (q (q (w 0x18435e870d0276 0x4d40f683f10d8a 0x3e40a683eb0252 0x1ee676892e80c3) (w 0x53403d83db00c1 0x15409380f90d12 0xdec01880ad0032 0x12401c80fb003a)) (q (w 0x274358837a803b 0x7600e80490072 0x9c0c280ff0205 0x1ac400c8039003a) (w 0x45c35881d88063 0x3d40188019003a 0x1e1c28440318236 0x6401880e51066)))) (q (q (q (w 0x17c4164031803a 0x107400e8019031a 0xe400e80270062 0x25244c7808c8093) (w 0x1562e585530c2a 0x2dc39e86a5048d 0x25c1d283a70e5e 0x5445648055072a)) (q (w 0x1b0c090823b01a2 0x172c20480b1028e 0x7140748019030a 0x9c0188319052a) (w 0x1560248039003a 0x140c5f984830081 0x1046a08a968083 0x19b4323864b017a))) (q (q (w 0x1540358503109a 0x54418c8103034a 0xe402480270062 0x642f0801d030a) (w 0x156676882a8083 0x10402a806b0489 0x412020c019003a 0x62c3d887b7047a)) (q (w 0x15ec29280ed0202 0x1a241f7820f096e 0x172c02080df0b32 0x54400c80d1030a) (w 0x7402480270062 0x107401340198072 0xc400c8039003a 0x7607f81128033)))))) (q (q (q (q (w 0x62018c4890075 0x282408f40198022 0x106041800a8073 0x512024c15f11d5) (w 0x216202ac4f10a7a 0x173a030c93d0e62 0x29c007406b9282 0x20e00c80ae80f7)) (q (w 0x30c00889bd128d 0x214008808a810b 0x1da046c0030117 0x216046808b010a) (w 0x4441f408b8d62 0x25e00888f0811b 0x125c63e409d8116 0x156c02040a38b6e))) (q (q (w 0x3404640418ac2 0x29e204ec019013a 0xd12053c0190456 0x2b5c0a940ad8032) (w 0x3f406d85b101ee 0x23c400c81ad015a 0x24a2056c0110116 0x2a057c01102ae)) (q (w 0x344431d85150c36 0x74404a83130956 0x29c04588f10396 0x24ec2bf82790baa) (w 0x2b404e80af013e 0x48c00880c10a7e 0x1f3402940958032 0x6a40d5890d054e)))) (q (q (q (w 0x29c1fd87f10a36 0x10dc020857f0baa 0x64325864704f2 0x14e0d1871c8083) (w 0x29e2ab8255017d 0x2c622f86a71aa9 0x1fc4020832702d5 0x187430d82a7095e)) (q (w 0x6413c84370afe 0x14b405886ee8083 0x24ec0a0807303ea 0x10dc0208047013e) (w 0x23c413c80a710fa 0x25442f85d50d62 0x1cc057809f1276 0x44042809d015a))) (q (q (w 0x10600880530032 0x4446e808b1701 0x17843dd40418082 0x190c56d40418082) (w 0x11e204823b0e16 0x14e028807d03c1 0x6441a800d11cd 0x21600c821480fb)) (w 0x1041a386410065 0xce00c80fd035a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,16913473660),(2,9187437915487168897049),(3,100609676443681),(4,66498963696980992978034821),(5,14631420108),(6,12953264180),(7,16980353230),(8,121),(9,16979959965),(10,1607840598012960793),(11,100616924201000),(12,53),(13,7181353014),(14,1121513409498824728),(15,990910679572586548),(16,16980123703),(17,589330793846625478553500041268),(18,129757876101284),(19,117655797940248),(20,136347831435318),(21,100615582801972),(22,9150287705672744706081),(23,139104932773974),(24,1139547609285435447),(25,1876008),(26,968374534258720808),(27,117660630098006),(28,1139531666433499293),(29,139103523487799),(30,9187505487084369928276),(31,2072663),(32,1876181),(33,12550701108),(34,8412679184485817065497),(35,3837386685925653028886),(36,126450682822686),(37,70126183859674299409661992),(38,90170222338100),(39,118207701516312),(40,9798992004),(41,574473698178397806022343311400),(42,139103120842965),(43,127008962437172),(44,16711983319),(45,76170886951889318751567911),(47,1581096),(48,126452159528988),(49,139104865665236),(50,10330469431197724491796),(51,10330559509787341668357),(52,1139547059596238968),(53,7932924208294994952351),(54,10330361345906179227665),(55,136351723749463),(58,990889785093562420),(59,16980582614),(60,84121834545192),(61,1139532212431102095),(62,117653516058648),(63,1139547059999391864),(64,1121496371095593014),(65,1108009767845683387),(66,16980418600),(67,3800484190578979160095),(68,3800484190580992565273),(70,16644243480),(71,252565763055637102942576877574),(72,3210116305033109938201),(75,16644571200),(76,26296719264920736071073800),(77,1044926384022028328),(79,463918594066292761),(80,463926292795531286),(81,812160605417806227394980773896),(82,9150296712871999447073),(83,3209981183849343950856),(84,1603340847884836949),(85,16712015912),(89,819690320177823768),(90,1117015317564457080),(92,1026875694917255192),(93,16711876648),(99,963886880704634934),(100,1031430430359216180),(101,136905708314664),(103,1121515068766494772),(105,981897982155620454),(106,711654513232584737),(107,1491011),(108,131407143190700),(109,12953460776),(114,1121512861085466648),(115,16980295766),(117,9076766458802043297844),(119,2150098845719558013830939430526982),(126,15638241320),(134,11879456808),(135,11879702568),(136,117107988783156),(138,127005338427432),(140,127005875298344),(142,117108257234996),(145,117108525670452),(146,117107988668468),(149,16711901399),(158,8523395679382683246727),(164,139104865493112),(167,9150287705672744869909),(168,8322211925),(169,1044931881714614312),(170,3726625126451519848456),(171,1761493),(176,819750800901324841),(177,1026915284114505769),(178,8523395679932774604932),(186,136347495432232),(194,136896043286552),(195,122059751006405),(197,31435871794170939534786596),(198,16711360552),(199,16711925975),(201,136903963369679),(207,138555109081153),(214,125905154768936),(215,47832447205407),(216,1581231),(217,16980345006),(220,16980402396),(231,1139528367697231896),(249,609137833884810180351634047126),(251,1108012517094187048),(253,3992318007128340062201930750295545948561506370),(257,5829873772402676318229),(258,1603406818850963541),(265,96716463925149484414402589),(273,14363033721),(280,1531279404347588613),(293,13208332683068834242601),(316,127008962355252),(317,16912449656),(319,125358754955364),(320,93695551328666361425813529),(334,105015575683230),(339,12483674284),(345,129757876101316),(348,824242854582845526),(355,1878034033922203674),(366,127008962699471),(370,1139547059529613432),(371,963870386418819095),(379,11216408561937858002960),(380,14362550358),(387,1130522268155822230),(402,12282388532),(403,12550823988),(406,118209782268051),(415,11946721332),(416,11946590260),(417,97867541938228),(421,1031424930250530868),(431,1117010369560412188),(433,1107989974219931700),(434,11946467380),(436,1135037413527888044),(445,138552828133500),(447,1071984268623224977),(460,1261043631469543441),(461,819741999438700567),(464,9335169512766306910328),(465,116556286443604),(519,1116971880478351369),(533,711652309847171095),(539,106115691282591),(544,138546787024920),(558,107606942294677604379828265),(563,16980582613),(574,139103523487844),(605,9076843046387410395302),(644,16913473601),(661,1139547607807819828),(665,767554863178799545422083964932),(668,16980336797),(682,1581215),(689,139103120367761),(695,1117014217448464504),(704,9224480048822248685746),(706,2072781),(716,3800484193329906098217),(724,1581239),(756,1117020816129425449),(763,1139528367697477686),(764,126450682822696),(790,9150409302313867870260),(802,16712007895),(814,8412706206641659551796),(828,3468379712770348843016),(844,136352394838046),(852,154488162394132),(860,1396146123605008409),(861,30528587061574419771236372),(865,1823994134176776196),(868,1117009263874203713),(873,1117010369560707136),(876,9335183005420361007156),(880,1139500876215517236),(890,3514649),(894,3416349),(898,10920936392636995239961),(904,3252517),(908,1117011465515278456),(909,1040450275608510671),(914,3481897),(927,9113736533434378256436),(931,1031422182813761588),(932,1337599328449191961),(940,139104999653550),(941,16711983257),(951,3481929),(955,102815344263220),(957,127008962617540),(959,1261089810957910024),(970,68916815471344631917691028),(975,130857722978449),(985,3416421),(991,3481959),(1031,16980418747),(1088,112713163579546),(1090,16980418717),(1122,16980476061),(1196,3383607),(1209,9335115471769868869780),(1226,3416405),(1236,16980418780),(1239,16711876791),(1248,6715317487940734992405),(1251,16980222109),(1261,3383655),(1266,16980590749),(1274,1396151622304153638),(1276,12953444519),(1287,3514711),(1307,1026920776303419446),(1335,3394583733124747935764),(1352,1108009767241474203),(1353,113260906021007),(1358,9076694401208206639236),(1361,10920940892388331929625),(1370,16712122597),(1371,2040023),(1375,12953567377),(1376,1581229),(1377,2150128559605231334346751075393563),(1378,16712122581),(1380,2040039),(1385,186923755413524),(1395,32644834507279762436161544),(1396,33551491928950896100589612),(1398,118758464233607),(1407,2924825),(1434,16980590821),(1453,10920940892388331913241),(1456,136352327770232),(1466,16711606425),(1480,1130533264211607716),(1486,16712007863),(1488,27808430103891370167140360),(1502,27808430045344025523986452),(1503,16980345019),(1504,108202698242201285109932073),(1505,108202698242202934377373737),(1530,10773348927599706152964),(1545,1261030437799796756),(1558,14905446628855839596585),(1562,31435023095294520595759112),(1567,215421516141055859897210675204),(1568,2029313002488157380616),(1584,3136252754899148898312),(1597,130307430326404),(1601,14899847325),(1604,16711868569),(1611,1139529467276329108),(1633,116561924366485),(1639,272378244514564324466885181462),(1654,16711983287),(1659,990910679573217413),(1672,14899970193),(1706,1860038328989442073),(1715,3800484194429417340950),(1743,188022327074841),(1752,9076870068535266394247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676430 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20ca021c0190085 0x2472045c0410eb6 0x10404580958022 0x27600c833e8117) (w 0xd02056c0190685 0x6409140af8032 0x2de00c81108163 0xc9205ec0190249)) (q (w 0x6419340bf8032 0x30e00c862c8183 0x1972066c01906c5 0x641b240d18032) (w 0x37e00c8bf481bb 0x14aa074c019187d 0x641a540ed8032 0x3d600c86d881e3))) (q (q (w 0x1cfa07bc0190dc1 0x6406440f98032 0x3ee00c87468193 0x8a02bc01900ad) (w 0x6422040238032 0x40600c827881ff 0x7a081c0190239 0x643bb401f8032)) (q (w 0x41e00c81ac820b 0x1a006c0190019 0x6406740078032 0x3ae00c80ea819f) (w 0xaa026c0190099 0x6400b402b8032 0xd600c8034802f 0x2ca05cc0190171)))) (q (q (q (w 0x6403a40b38032 0x1d604280fe8033 0x13e464484ab0741 0x2cd420183068213) (w 0xd3c09786431782 0x1c844ac89db06aa 0x207417a807104e2 0x13e400885cb0212)) (q (w 0xbe4644823b073e 0x1d407f808b02a2 0x3417c8c89012e 0x232038c08b02a2) (w 0x1c40e7807580b2 0x2bb2038c0ff0082 0x14c03c809b09f2 0x1b4a026c107009a))) (q (q (w 0x340c6804d0d62 0x13607e85a10082 0x13407e86450119 0x3e4065405380e2) (w 0x20d4000883f00f3 0x41c07e804d00a6 0x6038808b0082 0x3224006801116c1)) (q (w 0x14e3588070809b 0x134029875b0da5 0x1360388041001a 0x1554416405380ea) (w 0x11c03ac42b0d62 0x13402988350b96 0x8a000c0710002 0x8e020810101b2))))) (q (q (q (q (w 0x16401180111275 0x54430180e7101e 0x404586b101fe 0x34008875b11e2) (w 0x36c44fc8160808f 0x2b24046404d8b6a 0x600080471072 0x1640428011128d)) (q (w 0x20c06940478d62 0x7dc01282a70c0a 0x15fc08082dd0cc6 0x2ba2012c1071276) (w 0xbcc2d585210a4e 0x9c4321831f0982 0x25644ed872513ea 0x1bc437786f3132a))) (q (q (w 0xb460980730b96 0x251c442885f029e 0x10411d8011123a 0x14e0b9805901ae) (w 0x251c301880f0045 0x16402980111276 0x8e00080470d62 0x8c023c0410445)) (q (w 0xdec03b82e480a7 0x10403c40718082 0x1c203bc0fd020e 0x8e01180530d62) (w 0x16840a989f90095 0x44478802501b6 0x164011810701fa 0x12e0c382b2804b)))) (q (q (q (w 0x1c441e0873705ed 0x37c1558abf020a 0x9c4033877f040e 0x1c9437a881d0e0a) (w 0x31043a6874f03de 0x160c0e981390d72 0x8ec0398041123a 0x401188f10b96)) (q (w 0x1a6401280590022 0x164008802311e2 0x22042708a9080a7 0x12943bd8c830aee) (w 0x1874153808301a6 0x4042bf856f009a 0x24ec33182dd0baa 0x12c069404d80b2))) (q (q (w 0xf4c04186270c52 0x15fc25d85b5054e 0x198c16e85d50202 0x29ba025c0591276) (w 0x2a4c0fa81e7025e 0x10dc0258abf103a 0x14a45de887d0abe 0xb74026885f029e)) (q (w 0x5cc029893b0202 0x844a38001004a 0x4448e802311e2 0x1da012c0590082) (w 0x10436988e7013e 0x13604f89288097 0x1554382874910e5 0x19bc07c809f040e)))))) (q (q (q (q (q (w 0x17c11d804d0bc2 0x9402380410096 0x1b4a025c0010046 0xdfa026c8eb1592) (w 0x1ab440e86130956 0x283c37787fb00da 0xea42ab8d9f1aaa 0x1c6443e40538282)) (q (w 0x2442ea835f00a6 0x5cc49485051276 0xe8c010837b0cee 0x38405740538082) (w 0x21dc033c5570cf2 0x155432680730282 0x2b242f0866f1246 0x12c026805f00a6))) (q (q (w 0x8c01280470082 0x4446e40018002 0x19a011c00100b2 0x1cc326886905ce) (w 0x1ac4465866f0aaa 0x17843ad80771056 0x234c06388df11ba 0x402080230bee)) (q (w 0x8e0ca82c68003 0x3ac54e83070eb1 0x3c415c802b09f2 0x433384d3017e) (w 0x10404a4025901e 0xac3338ab48057 0x127c0f9402b8002 0x26a459a800f0ca2)))) (q (q (q (w 0x11e30180010cce 0x70423883eb1585 0x26a428e800f098e 0x6c17682f3078e) (w 0x217c485834909a6 0x304c37889950dfa 0x9441f8885029e 0xcc00080070056)) (q (w 0x6e6618b90801f 0x81c2c28b35015a 0x2fc020800f16b6 0x15c49d85cb0c06) (w 0x53c60986f30e4a 0xac012883f110a 0x3e0198001000e 0x40b682eb008d))) (q (q (w 0x1d642c2801a808f 0x81c035829b01f6 0x11c5518b5b0466 0x1bcc392800f10fa) (w 0x203c41f8c130b96 0x22143018025029e 0x104008893b128e 0x40038057017e)) (q (w 0x16435880330056 0x104031837a800f 0x467686b1000e 0x3340b780c2800f) (w 0x23c449480c90cce 0x3e00380010022 0x3c26985a90da5 0x33b400380010082))))) (q (q (q (q (w 0x3740b140018002 0x2dc05e8050800f 0x3040038042801f 0x186c2f440078002) (w 0x960478ad28037 0x276c3b785c303f5 0xce35880fe8057 0x1bcc29085270055)) (q (w 0x3102015cba10dde 0x16c66740418476 0x10242bd85c31ace 0x11f449a40438002) (w 0x4413f40478002 0x58a025c0011242 0x11a004c0f70012 0x2e2023c04b09a6))) (q (q (w 0x11a029c0010d62 0x27c06d40578d62 0x23a42d488d507ae 0x12c023805300ae) (w 0x444998ac9125a 0x151401c40478002 0x3fc64480688073 0x64c005404b8d62)) (q (w 0x2e0958545138e 0x44013804b009d 0x3464488f0804f 0x9c03e8011009e) (w 0x3d408c8580804f 0x14425a8167065a 0x199c01a801701ba 0x1e5200bc001017e)))) (q (q (q (w 0x1c6c0078cf70a5e 0x12b42af813d02ca 0xe62007c00109e2 0x24ec40e80a915fe) (w 0x17ec05a81f70ac6 0x271c0d981b90c8e 0x2adc2a289e5118a 0x1aa4032403584f6)) (q (w 0x247401a885f029e 0x2adc0b9813902ae 0x344403d80c4806b 0x17420784ab021a) (w 0x3184025c55f156e 0xb448e80f307de 0x157c01c805510be 0x5cc55b803510fa))) (q (q (w 0x58c04e404f84f6 0x4c4f2865301ba 0x8c61640518002 0x103407186c301de) (w 0x2f0c0bd821105da 0x1efc37a87051546 0x1d2c3a6874f0e4a 0x214c140823b00e6)) (q (w 0xd2406b83a31232 0x8e09c81f1073e 0x2b24039804100c1 0xbcc109405390be) (w 0x1d8411882050a66 0x1bd44ca87b312b2 0x3cc03286f10dde 0x4e40ab802300a6))))))) (q (q (q (q (q (q (w 0xe7c027805103e2 0xaa011c00104f6 0x80c00ac183002a 0x21c403983ef10ee) (w 0x210c06a81571592 0x2472015c17310fa 0x552029c55f031e 0x5cc0a7802d00e6)) (q (w 0x154029818f00af 0x144011802b0abe 0x9ec0138047009e 0x8e1a480d70022) (w 0x8c015c0ed11e1 0x86008827b0042 0x9ec55b801711b9 0x318407080088047))) (q (q (w 0x2efc05283ef00e6 0x4c0058539123a 0x40b981570a8a 0x11c02b891c8013) (w 0x1cc51b80148017 0x35c468884b1382 0x2b2427b89af11ae 0x2406a81570016)) (q (w 0x5cc011827b008e 0x63c00540098002 0x242af803900aa 0x522004c27b0046) (w 0x84004802b156e 0x26008827b004e 0x18ea005c02f1251 0x43c30e81150146)))) (q (q (q (w 0x1bcc28e876f0366 0x53c1f781831742 0xe4025891d005a 0xd449d887d001e) (w 0x23c40b985d10b86 0x16fc322827b0292 0x23742e88016801f 0x242df8645001e)) (q (w 0x9c023827b0016 0x2e35880098022 0x1dbc21684730049 0x8e437886f3132a) (w 0x31040c08041186a 0x3e1f7813900e6 0x4e09c86a902fd 0x15cc0e880930169))) (q (q (w 0x6c31e40158956 0x542b783690f3e 0xc4c2558abf053a 0x4c070814f0002) (w 0x247400781ef103a 0x1a140b9887d02ae 0x23c402f80730692 0x11c01380090016)) (q (w 0x2c47885550022 0xa2007cab70022 0x2adc00780090022 0x17443588174801f) (w 0x3c02380090022 0x3e00785bf0c8a 0x6c456080070781 0x2c473805f07a2))))) (q (q (q (q (w 0x1140554007801e 0x43308b9d158a 0x1c2aa80368017 0x44494800b0012) (w 0x31ea003c027001e 0x1fc64b8973003e 0xcc000810309fe 0x20fc00688f109a6)) (q (w 0x20fc00688f10d92 0x9ea004c0070022 0x1c00886b1007e 0x3600881750017) (w 0x6405682c102c5 0x3e00080b103a2 0x134c0cf80010075 0x4e003801111ba))) (q (q (w 0x14fc0688659001d 0x1cc053400f8002 0x34003800f10be 0x4443e88dd0012) (w 0x1e143d8845c802b 0x24740d78d550c86 0x11c43e8557002a 0x2374004800d000e)) (q (w 0x4c4788149128e 0x4c47885550022 0x1bc00340098022 0x542004c0090022) (w 0x20cc41580a100ea 0x2b2400380471072 0x2e7405d84fd031a 0xa006c0090156)))) (q (q (q (w 0x2e7426980810076 0x10a001c0010156 0x461d188e501b6 0x4600880a10bf1) (w 0x4e43880a110ed 0x1ac400985570021 0x19a456480470736 0x2ac5ce80bb09fa)) (q (w 0x240018685001a 0x1ac40014011800e 0x232a001c0070012 0xc02688e50112) (w 0x13f400680110aaa 0x11c05580bb173a 0xe004800709a6 0x33c41580310a11))) (q (q (w 0x2400384d309fa 0x401d85f6801b 0x134c00680118a12 0x72006c009000e) (w 0x8ec0038047010e 0x4e0018009030a 0x8444ca80e915a5 0x16640c587bd0a52)) (q (w 0x3940a8824b0142 0x2cc2e2823b0026 0x1c023800d030a 0x3606b80030012) (w 0x4400484670a11 0x46004800709a6 0x155442c80a710ed 0x2b2404f88eb001e)))))) (q (q (q (w 0x264434400f80e6 0x235c20485550736 0x1cc00788cb000a 0xc0048ac9000e) (w 0x2ba002c011001a 0x38402481af062e 0x2b2404f83a30d76 0x1402380030cd2)) (q (w 0x3400380090022 0x2842aa82e6801f 0x3c46588d111ae 0x11c0068011000a) (w 0x24564800709a6 0x362d4882c800b 0x10242cc868d15cd 0xfbc00381510af6))) (q (w 0x23aa007c073008e 0x2c006800f0b52 0x2dd456285bf007a 0xc0028661173a) (w 0x1c26980091592 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h63 h64 h80 h81 h92 h94 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3896,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1761 u100 100),(R Z2777 u56 56)⟩,⟨⟨(R Z190 u100 100),Z3981,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1034,(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,(R u120 Z1218 120),Z2265,Z3456⟩,⟨(R (R Z590 u28 28) u44 44),Z1506,(R Z2537 u81 81),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R u36 Z1819 36),Z2851⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,(R u85 Z1066 85),(R u112 Z2046 112),(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z503,Z4125,Z503,Z503⟩,(R u57 Z1251 57),Z2336,Z3508⟩,⟨Z647,(R u63 Z1562 63),Z2594,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨(R Z401 u80 80),Z4043,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1108 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3323⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u112 Z2369 112),Z3566⟩,⟨Z694,(R Z1605 u127 127),Z2649,Z3791⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3959,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z985 u81 81),(R u101 Z1933 101),(R u121 Z3029 121)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,(R u85 Z1167 85),Z2197,Z3403⟩,⟨Z548,(R Z1391 u92 92),(R u112 Z2417 112),Z3618⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1692 65) 101),(R u120 Z2684 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u36 Z1773 36),(R u120 Z2793 120)⟩,⟨⟨Z262,Z3990,Z262,Z262⟩,(R Z1039 u92 92),(R u101 Z1995 101),(R u64 Z3162 64)⟩,⟨⟨Z488,Z4094,Z488,Z488⟩,(R u120 Z1223 120),(R u37 Z2278 37),Z3467⟩,⟨(R Z613 u80 80),Z1513,(R Z2562 u58 58),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,(R (R u36 Z1839 36) u44 44),(R u120 Z2895 120)⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,Z1076,(R u120 Z2053 120),(R u63 Z3227 63)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R u121 Z1271 121),Z2348,Z3517⟩,⟨Z657,(R u63 Z1572 63),(R Z2615 u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R Z2164 u122 122),Z3331⟩,⟨Z530,Z1341,Z2375,Z3572⟩,⟨(R Z719 u80 80),(R u64 Z1626 64),Z2656,Z3813⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3965,(R u36 Z156 36),(R u36 Z156 36)⟩,Z992,(R u101 Z1938 101),Z3052⟩,⟨⟨Z465,Z4071,Z465,Z465⟩,Z1180,Z2219,Z3417⟩,⟨Z555,(R u21 Z1449 21),(R u112 Z2466 112),Z3651⟩,⟨Z778,Z1712,(R Z2697 u100 100),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1785,Z2804⟩,⟨⟨Z287,Z4003,Z287,Z287⟩,(R u21 Z1046 21),(R u101 Z1999 101),Z3192⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,(R u120 Z1227 120),(R u101 Z2304 101),Z3491⟩,⟨Z618,Z1519,Z2579,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3927,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z934 u81 81),(R (R u36 Z1844 36) u44 44),(R u120 Z2904 120)⟩,⟨⟨(R Z348 u69 69),Z4032,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1081 21),(R u121 Z2100 121),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z513,Z4143,Z513,Z513⟩,Z1288,(R u112 Z2358 112),Z3525⟩,⟨(R Z669 u69 69),Z1582,Z2639,Z3775⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R Z2169 u122 122),Z3339⟩,⟨Z539,(R (R Z1364 u28 28) u59 59),Z2395,Z3579⟩,⟨(R (R Z723 u80 80) u94 94),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u36 Z2663 36),Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3970,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1014 u28 28),Z1958,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z471,Z4076,Z471,Z471⟩,Z1190,(R u112 Z2250 112),Z3433⟩,⟨Z559,Z1470,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3658⟩,⟨Z783,(R u36 Z1727 36),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3911,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1811,(R Z2829 u56 56)⟩,⟨⟨Z305,Z4017,Z305,Z305⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2018 36),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,(R u57 Z1239 57),(R u101 Z2322 101),Z3501⟩,⟨(R Z642 u5 5),(R u63 Z1557 63),(R Z2589 u122 122),Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z375,Z4037,Z375,Z375⟩,(R u21 Z1086 21),Z2117,Z3318⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3559⟩,⟨Z678,Z1591,Z2644,Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,Z981,(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z446 65),Z4059,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1145 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3372⟩,⟨Z544,Z1386,(R u112 Z2409 112),Z3602⟩,⟨Z749,Z1659,Z2677,Z3833⟩⟩,⟨⟨⟨Z175,Z3975,Z175,Z175⟩,Z1019,(R u37 Z1969 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z475,Z4083,Z475,Z475⟩,Z1213,(R u112 Z2256 112),Z3445⟩,⟨Z576,(R u85 Z1493 85),Z2488,Z3665⟩,⟨Z791,Z1755,(R u101 (R u85 Z2746 85) 101),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),Z1765,(R u120 Z2790 120)⟩,⟨⟨(R Z191 u100 100),Z3983,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R Z3155 u127 127)⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,Z1219,(R u112 Z2268 112),Z3458⟩,⟨(R (R Z591 u28 28) u44 44),Z1507,Z2541,Z3694⟩⟩,⟨⟨⟨Z61,Z3919,Z61,Z61⟩,Z924,(R u36 Z1822 36),(R Z2858 u127 127)⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u85 Z1068 85),(R u120 Z2047 120),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,Z1256,Z2339,Z3509⟩,⟨Z648,(R u63 Z1563 63),Z2598,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,Z957,(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨(R Z403 u80 80),Z4044,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1109 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3325⟩,⟨⟨Z524,Z4158,Z524,Z524⟩,(R (R Z1338 u92 92) u122 122),(R u112 Z2370 112),Z3568⟩,⟨Z697,Z1606,(R u36 Z2650 36),Z3792⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3961,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z988 u81 81),(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,(R u85 Z1168 85),Z2214,Z3408⟩,⟨Z550,(R Z1392 u92 92),Z2421,Z3619⟩,⟨(R Z772 u80 80),(R u101 (R u65 Z1698 65) 101),(R u120 Z2686 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,(R u36 Z1774 36),(R u120 Z2794 120)⟩,⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1040 u92 92),(R u101 Z1996 101),Z3166⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,(R u120 Z1224 120),(R u37 Z2284 37),Z3470⟩,⟨(R (R Z614 u80 80) u92 92),Z1514,(R Z2563 u58 58),Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,(R (R u36 Z1840 36) u44 44),(R u120 Z2897 120)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,(R u21 Z1077 21),(R u120 (R u112 Z2057 112) 120),(R u63 Z3231 63)⟩,⟨⟨Z508,Z4131,Z508,Z508⟩,(R u121 Z1274 121),(R Z2353 u48 48),Z3521⟩,⟨Z660,(R u63 Z1573 63),(R Z2616 u59 59),Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z414 1),Z4050,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1130 21),(R Z2166 u122 122),Z3335⟩,⟨Z531,Z1355,Z2380,Z3574⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1627 u28 28),(R u36 Z2657 36),Z3816⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3966,(R u36 Z157 36),(R u36 Z157 36)⟩,Z995,(R u101 Z1939 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z466,Z4072,Z466,Z466⟩,Z1182,Z2220,Z3424⟩,⟨Z556,(R u21 Z1452 21),(R u112 Z2472 112),Z3652⟩,⟨Z779,(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3907,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z901,Z1791,Z2806⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,(R u21 Z1050 21),(R u101 Z2000 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z496,Z4114,Z496,Z496⟩,(R u120 Z1228 120),(R u101 Z2311 101),Z3495⟩,⟨Z619,Z1523,Z2580,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3929,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1082 21),(R u121 Z2102 121),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,Z1296,(R u112 Z2359 112),Z3531⟩,⟨(R Z670 u69 69),Z1584,Z2641,Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1141 21),Z2170,Z3340⟩,⟨Z541,(R (R Z1365 u28 28) u59 59),(R u63 Z2399 63),Z3591⟩,⟨Z724,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u36 Z2667 36),Z3823⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3971,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1015 u28 28),(R u37 Z1959 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z472,Z4077,Z472,Z472⟩,Z1193,Z2252,Z3436⟩,⟨Z565,(R u85 Z1487 85),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3660⟩,⟨Z785,(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,(R Z1813 u100 100),(R u120 Z2838 120)⟩,⟨⟨Z308,Z4018,Z308,Z308⟩,(R u85 Z1060 85),(R u36 Z2024 36),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z500,Z4119,Z500,Z500⟩,(R u57 Z1242 57),Z2325,Z3503⟩,⟨(R Z643 u5 5),Z1558,(R Z2591 u122 122),Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3934,(R u1 Z91 1),(R u1 Z91 1)⟩,Z945,(R u101 Z1889 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z376,Z4039,Z376,Z376⟩,Z1102,Z2135,Z3319⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,(R Z1313 u58 58),(R u112 Z2366 112),Z3560⟩,⟨Z680,Z1596,Z2645,Z3784⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,Z982,(R u37 Z1914 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3375⟩,⟨Z545,(R Z1388 u92 92),(R u112 Z2412 112),Z3604⟩,⟨Z750,(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120),Z3835⟩⟩,⟨⟨⟨Z178,Z3976,Z178,Z178⟩,Z1022,(R u37 Z1970 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,(R u120 Z1215 120),Z2259,Z3446⟩,⟨(R Z586 u28 28),(R Z1496 u94 94),(R u57 Z2490 57),Z3666⟩,⟨Z794,Z1757,Z2753,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u120 Z2791 120)⟩,⟨⟨Z247,Z3985,Z247,Z247⟩,(R Z1037 u92 92),(R u101 Z1987 101),Z3158⟩,⟨⟨Z481,Z4092,Z481,Z481⟩,(R u120 Z1221 120),(R Z2273 u100 100),Z3463⟩,⟨Z606,Z1511,Z2551,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3920,(R u65 Z62 65),(R u65 Z62 65)⟩,Z925,(R u36 Z1828 36),(R u120 Z2886 120)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u85 Z1073 85),(R u120 (R u112 Z2051 112) 120),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z505,Z4127,Z505,Z505⟩,(R u121 Z1265 121),Z2346,Z3512⟩,⟨Z651,(R u63 Z1566 63),Z2607,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,Z959,(R u101 Z1895 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z404 u80 80),Z4045,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1112 85),(R (R Z2142 u41 41) u58 58),Z3327⟩,⟨⟨Z525,Z4159,Z525,Z525⟩,(R (R Z1339 u94 94) u122 122),(R u112 Z2371 112),Z3569⟩,⟨Z704,Z1609,Z2651,Z3810⟩⟩,⟨⟨⟨Z152,Z3963,Z152,Z152⟩,Z989,(R u101 Z1936 101),(R u121 Z3040 121)⟩,⟨⟨Z462,Z4068,Z462,Z462⟩,(R u85 Z1170 85),Z2217,Z3410⟩,⟨Z551,Z1393,(R u112 Z2462 112),Z3620⟩,⟨(R Z773 u80 80),(R u101 (R u65 Z1703 65) 101),Z2688,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u36 Z1775 36),Z2796⟩,⟨⟨(R Z272 u5 5),Z3997,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1041 u92 92),(R u101 Z1997 101),(R u64 Z3172 64)⟩,⟨⟨Z491,Z4098,Z491,Z491⟩,Z1225,(R u37 Z2285 37),Z3471⟩,⟨(R (R Z616 u80 80) u92 92),Z1517,(R Z2565 u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3925,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z930 u81 81),(R (R u36 Z1842 36) u44 44),(R u120 Z2898 120)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R u21 Z1078 21),(R u121 Z2093 121),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z510,Z4141,Z510,Z510⟩,(R u121 Z1277 121),Z2354,Z3522⟩,⟨(R Z666 u69 69),Z1574,(R Z2618 u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z420 1),Z4051,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1131 21),(R Z2167 u122 122),Z3337⟩,⟨Z532,Z1358,Z2382,Z3577⟩,⟨(R (R Z721 u80 80) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94),(R u36 Z2661 36),Z3817⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,(R Z1011 u28 28),(R u101 Z1940 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,Z1187,Z2221,Z3427⟩,⟨Z557,(R u21 Z1458 21),(R (R u112 Z2482 112) u128 128),Z3653⟩,⟨Z780,(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z903,Z1808,(R u63 Z2823 63)⟩,⟨⟨(R Z296 u69 69),Z4011,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1052 21),Z2009,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1229,(R u101 Z2317 101),Z3496⟩,⟨Z621,Z1524,Z2583,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,Z941,(R u37 Z1879 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z359,Z4035,Z359,Z359⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R u64 Z3277 64)⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),Z2361,Z3545⟩,⟨Z671,Z1585,Z2642,Z3780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),Z4057,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1142 21),Z2188,Z3341⟩,⟨Z542,(R (R Z1366 u28 28) u59 59),Z2400,Z3598⟩,⟨Z747,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2674 120),Z3825⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,Z1016,(R u37 Z1960 37),Z3105⟩,⟨⟨Z473,Z4081,Z473,Z473⟩,Z1199,Z2253,Z3437⟩,⟨Z566,(R u85 Z1488 85),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3661⟩,⟨Z788,Z1729,(R u101 (R u85 Z2742 85) 101),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R Z1814 u100 100),(R u120 Z2839 120)⟩,⟨⟨Z318,Z4019,Z318,Z318⟩,(R u85 Z1062 85),(R (R Z2035 u48 48) u56 56),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z501,Z4121,Z501,Z501⟩,(R u57 Z1245 57),Z2329,Z3505⟩,⟨(R Z644 u5 5),Z1559,(R Z2592 u122 122),Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3935,(R u1 Z92 1),(R u1 Z92 1)⟩,Z946,(R u101 Z1890 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z398,Z4040,Z398,Z398⟩,(R u85 Z1103 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2367 112),Z3563⟩,⟨Z681,(R Z1601 u127 127),Z2646,Z3786⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R Z983 u81 81),(R u37 Z1915 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨Z546,(R Z1389 u92 92),(R u112 Z2413 112),Z3608⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3840⟩⟩,⟨⟨⟨Z181,Z3978,Z181,Z181⟩,Z1027,(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1216,(R u112 Z2261 112),Z3452⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,Z2511,Z3668⟩,⟨(R Z801 u48 48),Z1758,Z2770,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R u36 Z1771 36),(R u120 Z2792 120)⟩,⟨⟨Z261,Z3987,Z261,Z261⟩,Z1038,(R u101 Z1988 101),(R u64 Z3160 64)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,Z1222,Z2276,Z3465⟩,⟨(R (R Z612 u80 80) u92 92),Z1512,Z2557,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u36 Z1834 36),(R u120 Z2889 120)⟩,⟨⟨Z335,Z4026,Z335,Z335⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2052 112),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,(R u121 Z1268 121),Z2347,Z3515⟩,⟨Z654,(R u63 Z1571 63),Z2613,Z3763⟩⟩,⟨⟨⟨Z113,Z3943,Z113,Z113⟩,Z962,(R u101 Z1896 101),(R u121 Z2935 121)⟩,⟨⟨(R Z405 u80 80),Z4047,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1128 u94 94),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,Z3570⟩,⟨(R (R Z718 u80 80) u94 94),(R u64 Z1621 64),(R u36 Z2655 36),Z3811⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,Z990,(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨Z463,Z4069,Z463,Z463⟩,(R u85 Z1171 85),Z2218,Z3412⟩,⟨Z554,Z1447,(R u112 Z2463 112),Z3645⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1704 65) 101),(R u120 Z2691 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,Z1782,Z2797⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R u64 Z3174 64)⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,(R u120 Z1226 120),(R Z2299 u41 41),Z3488⟩,⟨(R (R Z617 u80 80) u92 92),Z1518,(R Z2567 u58 58),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3926,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z932 u81 81),(R (R u36 Z1843 36) u44 44),(R u120 Z2901 120)⟩,⟨⟨(R Z347 u69 69),Z4031,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R Z1282 u81 81),(R u112 Z2356 112),Z3524⟩,⟨(R Z668 u69 69),Z1580,(R Z2619 u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z1905,(R u121 Z2939 121)⟩,⟨⟨(R Z429 u41 41),Z4052,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z3338⟩,⟨Z533,(R (R Z1363 u28 28) u59 59),(R u63 Z2394 63),Z3578⟩,⟨(R Z722 u94 94),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2662,Z3820⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3968,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1013 u28 28),(R u101 Z1941 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,Z1188,Z2222,Z3432⟩,⟨Z558,(R u21 Z1464 21),(R u112 (R Z2483 u80 80) 112),Z3656⟩,⟨Z782,(R u36 Z1726 36),(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3910,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1809,(R u63 Z2824 63)⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1057 21),Z2011,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,Z1235,(R u101 Z2320 101),Z3500⟩,⟨Z622,Z1553,(R Z2588 u122 122),Z3721⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,Z943,(R u37 Z1885 37),(R u120 Z2908 120)⟩,⟨⟨Z374,Z4036,Z374,Z374⟩,(R u21 Z1085 21),Z2112,Z3317⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R (R Z1311 u28 28) u58 58),Z2362,Z3547⟩,⟨Z675,Z1587,Z2643,Z3782⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1144 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3351⟩,⟨Z543,(R Z1367 u59 59),(R u63 Z2401 63),Z3601⟩,⟨Z748,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z2675,Z3830⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,Z1018,(R u37 Z1961 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,(R Z1206 u56 56),(R u112 Z2255 112),Z3439⟩,⟨Z567,(R u85 Z1490 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3663⟩,⟨Z789,Z1732,(R u101 (R u85 Z2745 85) 101),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R Z1815 u100 100),(R u120 Z2842 120)⟩,⟨⟨(R Z326 u5 5),Z4020,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1064 85),(R u120 (R u112 Z2045 112) 120),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,(R u57 Z1248 57),Z2335,Z3506⟩,⟨Z645,(R u63 Z1560 63),(R Z2593 u122 122),Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z954,(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨⟨(R Z400 u80 80),Z4042,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1106 85),(R (R Z2139 u41 41) u44 44),Z3322⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u112 Z2368 112),Z3564⟩,⟨Z687,(R Z1603 u127 127),Z2647,Z3789⟩⟩,⟨⟨⟨Z149,Z3958,Z149,Z149⟩,(R Z984 u81 81),(R u101 Z1932 101),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),(R (R Z2196 u41 41) u59 59),Z3399⟩,⟨Z547,(R Z1390 u92 92),(R u112 Z2415 112),Z3613⟩,⟨Z763,(R u37 (R u1 Z1678 1) 37),Z2682,Z3841⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3979,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1028,(R u37 Z1972 37),(R u121 Z3138 121)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,(R u120 Z1217 120),(R u112 Z2262 112),Z3454⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,(R u121 Z2516 121),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1760 u100 100),Z2771,Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

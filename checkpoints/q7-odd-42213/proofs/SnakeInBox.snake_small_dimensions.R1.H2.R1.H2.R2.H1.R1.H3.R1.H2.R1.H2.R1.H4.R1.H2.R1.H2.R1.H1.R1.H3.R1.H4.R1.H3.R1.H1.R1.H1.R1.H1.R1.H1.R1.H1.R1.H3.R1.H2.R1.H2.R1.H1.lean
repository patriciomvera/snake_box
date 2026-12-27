import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 104465954128022) (lf 193520556818524) (lf 1179664)) (node (lf 7748434236364146507923) (lf 175926021685296) (lf 17248936173) (lf 126459138850916)) (node (lf 7969822190145161560200) (lf 15101206733) (lf 1148555359906676926) (lf 7969822190145161560200)) (node (lf 3288703013) (lf 14832853203) (lf 3522881) (lf 3288703013))) (node (node (lf 13221601413) (lf 4228341811) (lf 7315693637) (lf 1277980)) (node (lf 83418980732527781374738436) (lf 127008023109831) (lf 2056371) (lf 83418980732527781374738436)) (node (lf 1288081172219478030) (lf 51132995510293) (lf 3293443) (lf 1288081172219478030)) (node (lf 7449600047) (lf 68725987057693) (lf 3424597) (lf 7449600047))) (node (node (lf 1122313) (lf 8389107765) (lf 1071983720075411622) (lf 116560312827956)) (node (lf 117110136283269) (lf 5167947789) (lf 8389615675) (lf 117110136283269)) (node (lf 125905692598437) (lf 52232641372183) (lf 3490073) (lf 125905692598437)) (node (lf 11879686313) (lf 139103053717709) (lf 3178861) (lf 11879686313))) (node (node (lf 112710479093893) (lf 1135011022429913244) (lf 139104127393965) (lf 123159530176596)) (node (lf 1253401) (lf 5302181903) (lf 1153060609606910172) (lf 1253401)) (node (lf 1384489) (lf 119311441764505) (lf 3309867) (lf 1384489)) (node (lf 1387141674136010772) (lf 8523604059) (lf 3187075) (lf 1387141674136010772)))) (node (node (node (lf 9798992004) (lf 12416622761) (lf 123709890961569) (lf 98966247473176)) (node (lf 46730922074131) (lf 55531042021381) (lf 140753462198480) (lf 136354877866086)) (node (lf 102265051635858) (lf 6107603027) (lf 17249067257) (lf 102265051635858)) (node (lf 4094009381) (lf 9224371956933029675162) (lf 3227975) (lf 4094009381))) (node (node (lf 1543577607) (lf 12685107355) (lf 125909249589412) (lf 125354795368476)) (node (lf 99516339626131) (lf 745549) (lf 137454121795762) (lf 99516339626131)) (node (lf 123705863938201) (lf 1531274456545656852) (lf 3449251) (lf 123705863938201)) (node (lf 11745419407) (lf 105181121517887267174711324) (lf 3408215) (lf 11745419407))) (node (node (lf 22541666230281) (lf 68723570810925) (lf 8120999977) (lf 136351522422836)) (node (lf 1677910035) (lf 14832771277) (lf 16980599003) (lf 1677910035)) (node (lf 125906229502117) (lf 1540282755446259734) (lf 3490077) (lf 125906229502117)) (node (lf 3959857203) (lf 9298154428528259072156) (lf 3285391) (lf 3959857203))) (node (node (lf 10035244958226898321416) (lf 516155) (lf 69826438291503) (lf 138552693194836)) (node (lf 153933305774088) (lf 14966989007) (lf 1153060608667254972) (lf 153933305774088)) (node (lf 828759099802173604) (lf 136904298930389) (lf 3227955) (lf 828759099802173604)) (node (lf 103915996881045) (lf 8523604047) (lf 3416479) (lf 103915996881045)))) (node (node (node (lf 4630585349) (lf 16711622825) (lf 9445746397716005191840) (lf 123155503644696)) (node (lf 29139004497941) (lf 125907840311429) (lf 140753461969072) (lf 139654620758136)) (node (lf 10478164998020038606868) (lf 14430150867) (lf 141304224751841) (lf 10478164998020038606868)) (node (lf 12685025453) (lf 53332555816989) (lf 3244363) (lf 12685025453))) (node (node (lf 9597689991) (lf 16845856923) (lf 7449927751) (lf 139648446742556)) (node (lf 99516339658901) (lf 1794255) (lf 17181909208) (lf 99516339658901)) (node (lf 123156108116112) (lf 121510599237781) (lf 3178761) (lf 123156108116112)) (node (lf 3288719401) (lf 121510733455517) (lf 3178845) (lf 3288719401))) (node (node (lf 92919001325701) (lf 139100906021045) (lf 16980484325) (lf 1753174)) (node (lf 47830433718279) (lf 13758931085) (lf 16846119099) (lf 47830433718279)) (node (lf 1026915284316102788) (lf 122609976533143) (lf 3178789) (lf 1026915284316102788)) (node (lf 12550840499) (lf 6510338139) (lf 3506547) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 1040447) (lf 16040911023) (lf 126458199326806)) (node (lf 101715094462601) (lf 13893165199) (lf 1720444884831944766) (lf 101715094462601)) (node (lf 828759099802157192) (lf 1117015867454570708) (lf 3506485) (lf 828759099802157192)) (node (lf 846776247694688404) (lf 140202833862871) (lf 3359103) (lf 846776247694688404)))) (node (node (node (lf 10000343173) (lf 136901614280857) (lf 6913040483) (lf 138548666662936)) (node (lf 46732801155093) (lf 1630279) (lf 679987) (lf 46732801155093)) (node (lf 6936696433977169445004) (lf 14430134419) (lf 3187075) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 68725987057749) (lf 3359055) (lf 15906349229))) (node (node (lf 11208351879) (lf 8389107771) (lf 130857387704518) (lf 117659019165736)) (node (lf 117110136316053) (lf 7315529805) (lf 140754200232120) (lf 117110136316053)) (node (lf 55528894308389) (lf 972894631594852500) (lf 3375385) (lf 55528894308389)) (node (lf 3288670225) (lf 123709890928797) (lf 3408225) (lf 3288670225))) (node (node (lf 24740957921293) (lf 139100905971869) (lf 16980484269) (lf 2031736)) (node (lf 14429659287) (lf 6376005711) (lf 1711436586065690684) (lf 14429659287)) (node (lf 11342766215) (lf 999917878962077846) (lf 3162411) (lf 11342766215)) (node (lf 1482805) (lf 69825498701903) (lf 3424633) (lf 1482805))) (node (node (lf 12013707411) (lf 4228358193) (lf 140203773452495) (lf 125359358771296)) (node (lf 6789122479188201341064) (lf 53331750395921) (lf 1153061709118554334) (lf 6789122479188201341064)) (node (lf 1532077) (lf 1117015867454554264) (lf 3375425) (lf 1532077)) (node (lf 12416508055) (lf 1008928926708973774) (lf 3506559) (lf 12416508055))))) (node (node (node (node (lf 1106053) (lf 101167016493206) (lf 193520556818512) (lf 136349106503696)) (node (lf 1220629) (lf 21475344432) (lf 16040960209) (lf 136354743648356)) (node (lf 3959660571) (lf 15101206673) (lf 141304359002361) (lf 3959660571)) (node (lf 4094042157) (lf 14967070931) (lf 3547567) (lf 4094042157))) (node (node (lf 11074183301) (lf 4228341787) (lf 130307497435301) (lf 116558702215196)) (node (lf 86321931657363) (lf 127008023044231) (lf 1859795) (lf 86321931657363)) (node (lf 1288081174635429910) (lf 1531274456545771588) (lf 3326211) (lf 1288081174635429910)) (node (lf 11879702695) (lf 68725718556749) (lf 3490133) (lf 11879702695))) (node (node (lf 13745036271623) (lf 4094009373) (lf 8121016421) (lf 117659824472116)) (node (lf 6641530511650192507012) (lf 7315628109) (lf 8523833435) (lf 6641530511650192507012)) (node (lf 99517145063557) (lf 1540282755446358086) (lf 3522841) (lf 99517145063557)) (node (lf 11879686289) (lf 121510330736797) (lf 3309933) (lf 11879686289))) (node (node (lf 3154255887) (lf 1135011022429847708) (lf 1135037413527748780) (lf 125358553464916)) (node (lf 153933305790484) (lf 7449731087) (lf 1153060609606910140) (lf 153933305790484)) (node (lf 2751766537) (lf 136904298930391) (lf 3326251) (lf 2751766537)) (node (lf 103915996995749) (lf 69825364418639) (lf 3219847) (lf 103915996995749)))) (node (node (node (lf 1089541) (lf 12416622745) (lf 123709890896033) (lf 1245208)) (node (lf 29139004465171) (lf 1459221259950268420) (lf 140753462198448) (lf 138553901154406)) (node (lf 119859250946194) (lf 5704933395) (lf 141304358969569) (lf 119859250946194)) (node (lf 7315234853) (lf 1810525) (lf 3342663) (lf 7315234853))) (node (node (lf 4764803079) (lf 16845873339) (lf 1062975421309026468) (lf 126454307012636)) (node (lf 117108525670547) (lf 181425459019852) (lf 2039929) (lf 117108525670547)) (node (lf 123705863938193) (lf 121510599237843) (lf 3514795) (lf 123705863938193)) (node (lf 16040452263) (lf 123709890978005) (lf 3424599) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 68723570810909) (lf 1941613) (lf 138550545711156)) (node (lf 47830433718291) (lf 15906513101) (lf 16980598971) (lf 47830433718291)) (node (lf 125906229436549) (lf 119311441748167) (lf 3522845) (lf 125906229436549)) (node (lf 3557187603) (lf 1826911) (lf 3342703) (lf 3557187603))) (node (node (lf 6493974569610265067656) (lf 8523341883) (lf 1648378493358686254) (lf 139652204838996)) (node (lf 88520954929301) (lf 16040730831) (lf 2089087) (lf 88520954929301)) (node (lf 792726454291169416) (lf 123709622493337) (lf 3375413) (lf 792726454291169416)) (node (lf 846777897163571364) (lf 123710025195735) (lf 3441021) (lf 846777897163571364)))) (node (node (node (lf 2483200005) (lf 16711622809) (lf 9445746397716005126304) (lf 125354526933016)) (node (lf 46731190542357) (lf 125908377182341) (lf 140753327751344) (lf 139654889193596)) (node (lf 10478164998020038557708) (lf 14698586323) (lf 17249050849) (lf 10478164998020038557708)) (node (lf 15906250925) (lf 68725718605909) (lf 3260747) (lf 15906250925))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 61029808365639) (lf 98967321215016)) (node (lf 117108525703317) (lf 14631420108) (lf 17181909176) (lf 117108525703317)) (node (lf 1351717) (lf 121510330671253) (lf 3178765) (lf 1351717)) (node (lf 3288719377) (lf 139103053766813) (lf 3277149) (lf 3288719377))) (node (node (lf 92919001391241) (lf 139100906021021) (lf 15906676941) (lf 1835104)) (node (lf 5838659591) (lf 15906611405) (lf 1144052860663316666) (lf 5838659591)) (node (lf 1026919682631049348) (lf 999917878962176198) (lf 3195173) (lf 1026919682631049348)) (node (lf 12148170899) (lf 53332690001999) (lf 3252619) (lf 12148170899))) (node (node (lf 1543675923) (lf 17114325179) (lf 17114718415) (lf 136353804124246)) (node (lf 119307280507017) (lf 16040845519) (lf 1720444884026638398) (lf 119307280507017)) (node (lf 483373) (lf 1008925627905638552) (lf 3522869) (lf 483373)) (node (lf 846777897163456660) (lf 140202833862863) (lf 3383707) (lf 846777897163456660)))) (node (node (node (lf 11074084997) (lf 136901614182553) (lf 15504023779) (lf 139648178307096)) (node (lf 29139004465157) (lf 56630687948871) (lf 1666398938913718322) (lf 29139004465157)) (node (lf 8117288054694580748428) (lf 14698569875) (lf 3227907) (lf 8117288054694580748428)) (node (lf 1433647) (lf 53332555767837) (lf 3178833) (lf 1433647))) (node (node (lf 11208417415) (lf 68723570860085) (lf 130857387704486) (lf 136350717116456)) (node (lf 99516339626117) (lf 5436448781) (lf 2056315) (lf 99516339626117)) (node (lf 55528894275589) (lf 990909030104334484) (lf 3408153) (lf 55528894275589)) (node (lf 11215841098488869093392) (lf 139103322218701) (lf 3490145) (lf 11215841098488869093392))) (node (node (lf 9887797121271134789636) (lf 139100905906333) (lf 15906480301) (lf 2064508)) (node (lf 14429642899) (lf 7449747535) (lf 1711436586065559612) (lf 14429642899)) (node (lf 15503532199) (lf 999917328870719638) (lf 3195179) (lf 15503532199)) (node (lf 1387141674136125476) (lf 8523620447) (lf 3449251) (lf 1387141674136125476))) (node (node (lf 14161191059) (lf 175926021685296) (lf 140203773452463) (lf 126458870415456)) (node (lf 7969714099905612644488) (lf 1513254010252525584) (lf 1153061709118554302) (lf 7969714099905612644488)) (node (lf 1532079) (lf 6376104027) (lf 3408193) (lf 1532079)) (node (lf 12819259559) (lf 1144037465621479630) (lf 3539327) (lf 12819259559))))) (node (node (node (node (lf 1204357) (lf 104465954029718) (lf 193520556802128) (lf 85772107743256)) (node (lf 15944596496403) (lf 21475328048) (lf 16040960177) (lf 138553766936676)) (node (lf 10404369013426366930962) (lf 1728595) (lf 17249067261) (lf 10404369013426366930962)) (node (lf 3288702989) (lf 16846151899) (lf 3178821) (lf 3288702989))) (node (node (lf 13221666949) (lf 12819341499) (lf 129757741859012) (lf 117658213859356)) (node (lf 99516071190675) (lf 117661570228358) (lf 1859763) (lf 99516071190675)) (node (lf 1288081174635429902) (lf 1531274456545771540) (lf 3350935) (lf 1288081174635429902)) (node (lf 12819243183) (lf 68725718556701) (lf 3539285) (lf 12819243183))) (node (node (lf 22541666164743) (lf 8389107757) (lf 6913040425) (lf 123157382692916)) (node (lf 7822122132367603810436) (lf 7315496973) (lf 8523833403) (lf 7822122132367603810436)) (node (lf 125906229469349) (lf 1540282755446358038) (lf 3277083) (lf 125906229469349)) (node (lf 11879653521) (lf 139103053717661) (lf 3342701) (lf 11879653521))) (node (node (lf 113261375774854) (lf 1135011022027194524) (lf 1957999) (lf 126458065109076)) (node (lf 1261021641035644936) (lf 100949364644900102929432590) (lf 1153060609606779068) (lf 1261021641035644936)) (node (lf 101716705222823) (lf 123709622509721) (lf 3178801) (lf 101716705222823)) (node (lf 103916265447589) (lf 6376054863) (lf 3375485) (lf 103916265447589)))) (node (node (node (lf 1409359877) (lf 16711622837) (lf 123709622460577) (lf 116558433779736)) (node (lf 46732801122323) (lf 125908377247941) (lf 130857723101360) (lf 139653412798566)) (node (lf 1286173) (lf 6107619411) (lf 17249067233) (lf 1286173)) (node (lf 7315365933) (lf 53332555817045) (lf 3162443) (lf 7315365933))) (node (node (lf 1543626759) (lf 16845889723) (lf 129757741613220) (lf 136349911810076)) (node (lf 117110136283283) (lf 1695949) (lf 3080313) (lf 117110136283283)) (node (lf 123705863905425) (lf 119311307530389) (lf 3547567) (lf 123705863905425)) (node (lf 16040583343) (lf 139103322218715) (lf 3490135) (lf 16040583343))) (node (node (lf 92919001325703) (lf 95509714816837451367415836) (lf 68726792429613) (lf 139650057355316)) (node (lf 1677910023) (lf 14832738501) (lf 17114816731) (lf 1677910023)) (node (lf 810742502202318980) (lf 122610110881991) (lf 3359007) (lf 810742502202318980)) (node (lf 1378133375302656018) (lf 53332690034775) (lf 3482023) (lf 1378133375302656018))) (node (node (lf 7674638247921714299016) (lf 516143) (lf 17114718439) (lf 123159664394326)) (node (lf 119307280507029) (lf 14966972615) (lf 1720444884832075870) (lf 119307280507029)) (node (lf 828755251310133384) (lf 136903762026649) (lf 3391797) (lf 828755251310133384)) (node (lf 846777897163571348) (lf 140202833862875) (lf 3506557) (lf 846777897163571348)))) (node (node (node (lf 4630683653) (lf 101716973658265) (lf 9445746397715736690848) (lf 126454038577176)) (node (lf 29138736029701) (lf 116561924366468) (lf 1007699) (lf 29138736029701)) (node (lf 103914654638235) (lf 14295916691) (lf 17249018081) (lf 103914654638235)) (node (lf 12684992677) (lf 68725718605853) (lf 3293515) (lf 12684992677))) (node (node (lf 11208302727) (lf 1548349) (lf 127008828350631) (lf 1376296)) (node (lf 99516071190661) (lf 5436448837) (lf 140754200232120) (lf 99516071190661)) (node (lf 29140078370853) (lf 990910679573217476) (lf 3457297) (lf 29140078370853)) (node (lf 3288703017) (lf 123709890928845) (lf 3318163) (lf 3288703017))) (node (node (lf 684626317392527492) (lf 103915996946589) (lf 15906676909) (lf 1867876)) (node (lf 10268893331) (lf 1695823) (lf 2072701) (lf 10268893331)) (node (lf 11745435815) (lf 999917878962176150) (lf 3227941) (lf 11745435815)) (node (lf 1532083) (lf 69825498701911) (lf 3375481) (lf 1532083))) (node (node (lf 5570224147) (lf 17114325167) (lf 17114718383) (lf 138552827412566)) (node (lf 88520954912905) (lf 1712209) (lf 141304358756543) (lf 88520954912905)) (node (lf 163831125229612) (lf 1117012018962530456) (lf 3277117) (lf 163831125229612)) (node (lf 12416606375) (lf 140202699612375) (lf 3408255) (lf 12416606375)))) (node (node (node (lf 13221568645) (lf 1116994424494424216) (lf 15436906723) (lf 92369446043676)) (node (lf 46732801187861) (lf 56630687883271) (lf 2056419) (lf 46732801187861)) (node (lf 8117414157133615890572) (lf 981902380739747986) (lf 3252619) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 68725987057741) (lf 3293521) (lf 4228259887))) (node (node (lf 13355901063) (lf 4094074925) (lf 127008761233574) (lf 139649252048936)) (node (lf 117108525670533) (lf 6241755205) (lf 8523849851) (lf 117108525670533)) (node (lf 10773348923201055662084) (lf 990910679573102740) (lf 3424537) (lf 10773348923201055662084)) (node (lf 11879702697) (lf 123709890863261) (lf 3514795) (lf 11879702697))) (node (node (lf 95118293082253) (lf 851282596235411612) (lf 139104127590605) (lf 2080894)) (node (lf 14429642887) (lf 5436465167) (lf 1711436585126035516) (lf 14429642887)) (node (lf 15503581351) (lf 123709622509781) (lf 3244331) (lf 15503581351)) (node (lf 1387141674136125460) (lf 69825364451415) (lf 3506553) (lf 1387141674136125460))) (node (node (lf 14161207443) (lf 175926021685296) (lf 131407143362735) (lf 136354475212896)) (node (lf 7969822190145161576596) (lf 15101206735) (lf 1153061709118423230) (lf 7969822190145161576596)) (node (lf 12483674284) (lf 6376087579) (lf 3440961) (lf 12483674284)) (node (lf 12819161239) (lf 1843297) (lf 83572547584016) (lf 12819161239))))) (node (node (node (node (lf 1204359) (lf 104465551376534) (lf 123709890961617) (lf 92369177608216)) (node (lf 29138736029715) (lf 1613893) (lf 17248919729) (lf 139653278580836)) (node (lf 120407060603027) (lf 5839167571) (lf 141304359002337) (lf 120407060603027)) (node (lf 7315267629) (lf 14698569883) (lf 3293509) (lf 7315267629))) (node (node (lf 13221798021) (lf 12685107379) (lf 129757741858980) (lf 123155772080156)) (node (lf 117108257235091) (lf 126457663250566) (lf 1728691) (lf 117108257235091)) (node (lf 88521223381137) (lf 1531270608053633044) (lf 3416479) (lf 88521223381137)) (node (lf 12819226791) (lf 68725718491165) (lf 3359063) (lf 12819226791))) (node (node (lf 22541666164741) (lf 8389107741) (lf 8121016361) (lf 126455917625396)) (node (lf 1237015) (lf 14027432133) (lf 17114833147) (lf 1237015)) (node (lf 125905424130181) (lf 1540278906820018198) (lf 3326235) (lf 125905424130181)) (node (lf 1466419) (lf 139103053652125) (lf 3211631) (lf 1466419))) (node (node (lf 44533509398537) (lf 1564735) (lf 69826438291535) (lf 136353669906516)) (node (lf 153933305790472) (lf 14027448519) (lf 1139548160517701820) (lf 153933305790472)) (node (lf 6789194545579406164104) (lf 136903762043033) (lf 3211569) (lf 6789194545579406164104)) (node (lf 101716973625493) (lf 8523604055) (lf 3391869) (lf 101716973625493)))) (node (node (node (lf 2483101701) (lf 12416524441) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 15944596496389) (lf 117111747289221) (lf 1153052362329948336) (lf 138555109113976)) (node (lf 51129237069845) (lf 5839151123) (lf 17249050873) (lf 51129237069845)) (node (lf 11879686309) (lf 68725987057755) (lf 3195211) (lf 11879686309))) (node (node (lf 4764917767) (lf 12550824091) (lf 1892455) (lf 138548935098396)) (node (lf 86321931657349) (lf 1794253) (lf 141303956054201) (lf 86321931657349)) (node (lf 88521156264080) (lf 121510599237829) (lf 3383707) (lf 88521156264080)) (node (lf 1450033) (lf 139103053766869) (lf 3539287) (lf 1450033))) (node (node (lf 92918464454789) (lf 103916399665309) (lf 1639370194458083372) (lf 1736788)) (node (lf 5838675991) (lf 15906480325) (lf 17114816699) (lf 5838675991)) (node (lf 1026919682631073957) (lf 119311441649815) (lf 3522847) (lf 1026919682631073957)) (node (lf 1482931) (lf 69825498701915) (lf 3391859) (lf 1482931))) (node (node (lf 7674638256168252850316) (lf 8523341871) (lf 16040911055) (lf 125358687682646)) (node (lf 88520954929289) (lf 16040714439) (lf 1720444884832075838) (lf 88520954929289)) (node (lf 828759099802173576) (lf 136904298930329) (lf 3424565) (lf 828759099802173576)) (node (lf 828761849185206420) (lf 123710025162959) (lf 3539325) (lf 828761849185206420)))) (node (node (node (lf 4630814725) (lf 136901614280873) (lf 9445746396616225063072) (lf 136349643374616)) (node (lf 46730922074117) (lf 125358017388676) (lf 1007667) (lf 46730922074117)) (node (lf 103914654638229) (lf 14698602707) (lf 3162371) (lf 103914654638229)) (node (lf 15906218149) (lf 53332555767885) (lf 3342667) (lf 15906218149))) (node (node (lf 13355786375) (lf 4094124085) (lf 131407143297191) (lf 116559507521576)) (node (lf 117108257235077) (lf 6241787981) (lf 16711876792) (lf 117108257235077)) (node (lf 29139809902597) (lf 990910679573217428) (lf 3178773) (lf 29139809902597)) (node (lf 3288702993) (lf 139103322218709) (lf 3375457) (lf 3288702993))) (node (node (lf 756683911430455428) (lf 139100905971885) (lf 16980484301) (lf 1884262)) (node (lf 10268893319) (lf 5436465223) (lf 1711436586065690716) (lf 10268893319)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3309861) (lf 127005338443943)) (node (lf 1466515) (lf 6510338135) (lf 3408249) (lf 1466515))) (node (node (lf 10134659219) (lf 139650796044462) (lf 16040714415) (lf 139652339056726)) (node (lf 101715631349909) (lf 53331750412305) (lf 140203773386943) (lf 101715631349909)) (node (lf 1433773) (lf 1117015867454570648) (lf 3350935) (lf 1433773)) (node (lf 12819308711) (lf 140202699579599) (lf 3441023) (lf 12819308711)))) (node (node (node (lf 11074117765) (lf 1531963) (lf 1876069) (lf 98966515908636)) (node (lf 46732801122309) (lf 1468229558850871302) (lf 2056403) (lf 46732801122309)) (node (lf 6375858203) (lf 1744981) (lf 3260675) (lf 6375858203)) (node (lf 7449485359) (lf 53332555702301) (lf 3391829) (lf 7449485359))) (node (node (lf 13356032135) (lf 4094074909) (lf 130857387475110) (lf 1474612)) (node (lf 117110136348821) (lf 7315497029) (lf 8389615707) (lf 117110136348821)) (node (lf 99517413531813) (lf 1761367) (lf 3473689) (lf 99517413531813)) (node (lf 11879702673) (lf 139103322218653) (lf 3539297) (lf 11879702673))) (node (node (lf 112710479126669) (lf 1135011022429913260) (lf 139104127590573) (lf 117661971955796)) (node (lf 963853893275631750) (lf 7449731143) (lf 139104127525053) (lf 963853893275631750)) (node (lf 15503515783) (lf 136903762043093) (lf 3260715) (lf 15503515783)) (node (lf 1387137825643986964) (lf 6376087639) (lf 3539321) (lf 1387137825643986964))) (node (node (lf 14161240211) (lf 21475344444) (lf 1144045712428351662) (lf 139653010145376)) (node (lf 7969822190145161576584) (lf 14027448465) (lf 1153061708313116862) (lf 7969822190145161576584)) (node (lf 1417261) (lf 14967087323) (lf 3506497) (lf 1417261)) (node (lf 104465954128038) (lf 1585320401457348688) (lf 98965710602256) (lf 104465954128038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5614d83d30685 0x13c234bc1cf0401 0xc1c1a24699897a 0x135c24a83228d37) (w 0x1a7e24a84f08d3b 0x14e429785a70691 0xf5c1a446a181ce 0x1a9604c81dc8d47)) (q (w 0x169a353c3f706a5 0x17a42f346a98be6 0x135c356c5b90d57 0x129421d46af8802) (w 0x1ace24f84f88d63 0xcdc2288025052d 0xc4c26484e1066a 0x474114810a8d6b))) (q (q (w 0x1aa429c410b8236 0x2235cc3450d6f 0xcd419b80250156 0x1af626384e08d77) (w 0x1afe05280b50011 0x1794360c5f30be1 0xf9c26d84f10d87 0x2440ee46c5897a)) (q (w 0x1b2624c823f0d8f 0x1af2351c0cf0d45 0x114433146cb8a06 0xdb432746cd8cd2) (w 0x1b4630586590d9f 0x182c32c836f0ca5 0x17c42f985d48da7 0x2e419b46d5895a)))) (q (q (q (w 0x1b662f4857a8daf 0x13922c7c5e30b1d 0x17cc2db46db898e 0x15ba36fc5f10dbb) (w 0xd9432846e18bb6 0x17a42cf46e38ca6 0x169a373c5b90dcb 0x16f42dd46dd8dba)) (q (w 0x15b2375c57f0dd3 0x176c2d046ed8db2 0x1bc624a84ec8ddf 0x131c27146f38686) (w 0x1bde2f985788deb 0x19e237cc5070db5 0x1b840f046fb8886 0x9ee13d86fd8afa))) (q (q (w 0x1bfe30f80b90c45 0x1c0631b80b90c65 0x193c381c0b90c7d 0x1c1e22884e88e0b) (w 0x17722a4c52b0a91 0x1c262dd84ad0a56 0xaac2b085b50b29 0x74c0f6470b82ea)) (q (w 0x1c3e05680088e1b 0xb8617082e30de5 0xb8e0ba85250ac5 0x158e2b685e90bad) (w 0x96427246f3895a 0x1c4e13382828e23 0x1bfc05880b30c81 0x1c561e283368dff))))) (q (q (q (q (w 0x1c5e1d883c30565 0x18ca38cc1cf03d9 0x5f238dc20b041e 0x17a42b6471d831e) (w 0xf1c22b84e88e3f 0x1c8e2de85708e43 0x9640f647258b46 0x1ca6139817c8e4f)) (q (w 0xa0c37bc6f70be1 0x1cb62de85a28e57 0x1762397c5030965 0x175a398c57d0bb6) (w 0xc1c25683270dca 0x1cd626184f08e67 0x103a39bc4c90711 0xecc15947398776))) (q (q (w 0x1cf624c83268e77 0xe222b0c56102e9 0x44a083c31b020e 0x73c393431b8742) (w 0x35c06a80088e4f 0xc440fc83548e7f 0x1b842f54741896e 0x1aee38b86ba8dc3)) (q (w 0x136a3a1c5db0bd5 0x4e425d81e10dc2 0x8440fa86350952 0x30438747458496) (w 0x1d143a3c63f0e1f 0x109419c86550106 0xf0416982cd0cb6 0x12dc1c5837f0566)))) (q (q (q (w 0x1d2618886bb0c42 0x196a3a2c3a10e89 0x19543a2874b8a1e 0x12a41c282b3051a) (w 0x2405680790c7e 0xcdc19a8083004a 0x1d0435d86210e92 0x193c18884b70962)) (q (w 0x1e621a803f054a 0x136c25e85090ced 0x1d060d782848d77 0x179a361c6c309b1) (w 0x1d1613f86d98db2 0x19aa3a4c0af0201 0x1344254474d8a12 0x1d4624c81dc8e9f))) (q (q (w 0x223a9c50f0961 0x163c2e3475580ee 0x163e137846b0556 0x17dc2d5c5db0b55) (w 0x1d5e13882828b8f 0x13fa3acc2710d3d 0x131c27c475b83ee 0x15742e9851a8ebb)) (q (w 0x95c0be475f8002 0x8b4269476184a2 0x1d8e0eb84a90402 0x7ba356c6ad09b5) (w 0xf541a14765839e 0x94c12d817c8ecf 0x1cee1e3873a84a7 0x13c23b4c1a900c9)))))) (q (q (q (q (q (w 0x1494291476b8dbe 0x2060e980808a47 0x12a2292c0a90011 0xa1c212476d83aa) (w 0x16f42d6476f8646 0x1dc62db84008b5b 0x169c1a147738732 0x1dce18387730a5e)) (q (w 0x5f2386c0a90e19 0x2ec393477583aa 0x169c29787708eef 0xc923bcc3430ee3) (w 0x12c23bdc39b013a 0x1bac13f477d86e6 0xd34258477f8802 0x1e0e3a284da8f03))) (q (q (w 0x1bb60ee86ed04fd 0x122c173845b0565 0x1ab420047858922 0x12440c984888d5b) (w 0x1dc63b886a28327 0x12cc15282ed0eb5 0x1e0427f475b807e 0x1d6e3ad84b303ee)) (q (w 0x1d6a3c0c35f0961 0x64c231475b886e 0x133c0be47878912 0x1b6636c84d88f13) (w 0x1e36120878b850a 0xa943c7c2e70921 0x1d063a084908f23 0x12240d7844b0f15)))) (q (q (q (w 0xa9421b82e70922 0x83401f863f0482 0x150a3c5c65d097a 0x1e0432745438a5a) (w 0x1e2e259875b0f16 0x17aa30fc0930c3d 0xa1c26b83290dde 0x1e4e21384290896)) (q (w 0x1e5626d84950649 0x14a429585eb0b46 0x22b7c56f0ae2 0x1a1a28dc51d0a36) (w 0x125c09981390f26 0x9042b781dd03c2 0x1684192451d8732 0x7742f584990a52))) (q (q (w 0x18f22d1c56f09b6 0x1d6c0ad84350a3a 0x14763c5860b0132 0xe643c9c2410b45) (w 0x12f43c5860b0132 0xf543b9451d8a3a 0xc7c1fe83728f17 0x1e6602480e68f2f)) (q (w 0x12cc3cdc20d0c7d 0x1d3a28ec51d0f3b 0x1e7e159874f862e 0x1e8622a845302fa) (w 0x1e4a3d1c0270299 0xe6431f87938132 0x1e9e17185ca8f4b 0x1ea617a844b0919))))) (q (q (q (q (w 0x17ac3d5c40509ae 0x168429385290b72 0x1e923d6c3990b3e 0x1e9630584bd041a) (w 0x113a3d7c2bf09ad 0x163428c85c10842 0xafc1e783d90556 0x136c26b8401048a)) (q (w 0x149c29585e70b76 0x12f4141857b0afe 0x16ec3d542bf8732 0x15fc293852b0bce) (w 0x1882295c3990af6 0x7ac01180090152 0x91c31f81cf03da 0x6bc295827f046a))) (q (q (w 0x12f41cc8793057e 0x5743ba8200857f 0x1a5c1a784b68a57 0x1e4c15f82670c7e) (w 0xe6425e8437007e 0x14ac0fd87a0857f 0x1d8a0fdc45502ba 0x9c0048295055e)) (q (w 0xd2c0fd8425084e 0x10d401f84b7069e 0x13ac26a831f0542 0x8d438c863e83f7) (w 0x16e429385e709b6 0xca417a8099080a 0x1d8e1cc87ad091a 0x12a434b822d02f9)))) (q (q (q (w 0xca20a7c14f039e 0x1eb43b187758106 0x63c0a747638732 0x1e860e781ea829f) (w 0x17ac26d82410c7d 0xe6419485a10a52 0x14a404c863e8a53 0x12a2294c1910f42)) (q (w 0x5f429581d5045a 0x1d8c0a7852902ba 0x10d421b834f0696 0x12f425b815d02b6) (w 0x5f20a7c1fb057e 0x8b413b41fb82ae 0x5740e786970952 0x18fc21a84b7069e))) (q (q (w 0x121c3d68323060a 0x1e9415f8793029e 0x13ac28e860b086e 0x15ca0a7c399097a) (w 0x1d7c0ba42bf8a5a 0x14b622584d68a53 0x1d922b9c2cf0529 0x142432e45a1841a)) (q (w 0x125c2b781dc8ebf 0x1e4c12080990adf 0x1d7a3c9c3990ec7 0x182a0a7c51d029e) (w 0x5d23afc3990ec6 0x125426b455d8aba 0x164415547a5864a 0x954127817c8b23))))))) (q (q (q (q (q (q (w 0x95624a84da849f 0x149c2cf85e70646 0x142428786928f57 0x5f4265876c8f5b) (w 0x1ec624881930346 0x109a3d9c04101d1 0x17a429d47b588a2 0x24c31047b78ada)) (q (w 0x1eee0ca81ec8f73 0x187a3dec09903bd 0x8343d0461f8132 0x1f0610686968f7f) (w 0x13a23e1c45f084d 0x1ec416487850322 0x132c159817d08c2 0x7d4230c4a90992))) (q (q (w 0x143c25944af895e 0x10dc1aa84af0f0b 0x12be0ae82a1086a 0x12ba3e2c34b0ea5) (w 0x1f143a9834d069e 0x1f1624b84f0895f 0x23e3c6e50a75 0x196a28bc5190a2e)) (q (w 0x14920a7c14f095e 0x93c3df81ed0046 0x12da257c1cf041a 0xff4106851986e6) (w 0x13fa292c14f063e 0x1d9c1e586930f5a 0x1f2621b82990686 0x14e43e5c0cf01c5)))) (q (q (q (w 0x7dc3e485a70a5e 0xd1a3e4c099060e 0x1f2432547cd8d6e 0x182c0a786750a4a) (w 0x53c18f83fd0a32 0x14961cd84008a33 0x1f02325c0c70691 0x9fc3e4c0c704ce)) (q (w 0x149c29d857b01c6 0x1dc23e7c3250b3e 0x91c3e7477187ae 0x57425786310126) (w 0xe6401f85090c9a 0x1f1c07147cf860e 0x1e2c3e747d1864a 0x9fa3e7c7930532))) (q (q (w 0x31c3e08267048e 0x1f4e29d857b01c6 0xc9424a824709b5 0x1f4c293859f0bce) (w 0xfc0ae84af0c4a 0x1f3c3af86430732 0x182c0a785190a3a 0x12be0ae84ae8b3f)) (q (w 0x189235dc5e70d75 0x190c2cf8093095e 0x182c01f87cf0ebe 0x146628c851d029e) (w 0x15f429ec5db0a79 0x1f422cfc28301c6 0x143c28c45db860e 0x1d7e26384fa8a33))))) (q (q (q (q (w 0x1df23e7c6a30ced 0xff418f814f0a32 0x11ac13587a6829f 0x146627684f10342) (w 0xfc3bec33f0f21 0x24413d4791886e 0x1884138813904f7 0x94c31f865d0caa)) (q (w 0x127c19584e5046a 0x1d7c24487b108a2 0xa123d3c1af03ee 0x8d43e9c52f0af2) (w 0xcac3b384e50b4e 0x18f43d88305093e 0xdcc15282e70f4e 0x1d7c19f83fd0532))) (q (q (w 0x10d40d7803f03ee 0x57410684b10c16 0x1e463c884370966 0xfc3c881650ef9) (w 0x11823bec4b3086e 0xff41b982a10696 0x7d60fa8435086e 0x4e4312827104f5)) (q (w 0x1394337823504a6 0x122424f832b08a2 0xb9c3c781af0f62 0x18e415286430cee) (w 0x7dc3af81f506be 0x5743be815b041a 0x182c21a8437007e 0x1a7a0fac4b30962)))) (q (q (q (w 0x17c43b383490f92 0x7d213dc3d50b4e 0xa4c21441f58a1e 0x19743e9827a8657) (w 0x118c24681af0ca2 0x12a418a80090296 0x5f411582250a02 0xa9415682e705da)) (q (w 0x7b40ca835f046a 0x8340e785a1096e 0xfc14c870f02ba 0x9ee0fa8435086e) (w 0x1e0a1a5c3a10ee1 0x12dc1a787c104ce 0x19a433584bd041a 0xa641a5865f0a12))) (q (q (w 0x91c1d0860b0a3a 0x7d40a7827b0cd2 0xd2c25786228697 0x9ee13d814f007e) (w 0x3a21a5c24109b1 0x6bc3d44435812a 0x1794142840309b2 0x193a230c5790b6e)) (q (w 0xfc15244af829e 0x1df602e806e8ee3 0x7743c1c49709b5 0x149c2b685e70f1f) (w 0x150439181dc8a4f 0x1b74201456d81c6 0x71c10045e78692 0x70e0e1806e838f)))))) (q (q (q (q (q (w 0x196a391c2930679 0xd7c03c479183ea 0x9c41ed869880f3 0xa642d385f10f9e) (w 0x136425e865c8b4f 0xa140d7848d0896 0x169c29785790bca 0xa841738241086e)) (q (w 0x14be28487910c16 0x169e31c83d50c79 0x17c618a81d70951 0x16f412285f90a31) (w 0x12f420085bb0d5a 0x14bc31f45bb87aa 0x147432d427b84f6 0xa920fac1f504f6))) (q (q (w 0x12bc0fa814f00f2 0x15c43c74079807e 0xd9c25b414f8bda 0x9ee03c81f58426) (w 0x12ca257c50f0cd1 0x1e4109851d8e96 0x17b61b684b68a5f 0xd523c7c27109e1)) (q (w 0x8bc25447918622 0x1b04230422f8462 0x12f4120827109e2 0x8c6297843707b6) (w 0x1de2230c21300f1 0x19dc3bcc30707ae 0x12dc33583670732 0xa6411884610bda)))) (q (q (q (w 0x97a118c52f00f2 0x6e414247a78452 0x8c628482308f53 0x1dca10cc219096d) (w 0x1904297829907ae 0x190c03c84610bda 0x98a118c23104f6 0x16ec3a64643832a)) (q (w 0x57412786230742 0xa9416a852f085e 0x17b413d865f007e 0x16ee03c823108c2) (w 0x16e43a6c3db0801 0xe6433b86bb0bd2 0x16ec1cc87790a12 0x8c435f8719046a))) (q (q (w 0xfc14c827b08c2 0x992118c52f00f2 0x12ca130c26102f2 0x1e611880790426) (w 0x1972118c20d0965 0x145433f42658eb6 0x994284826500f2 0x9ee1f3878e84cb)) (q (w 0xb2e24882cb0915 0x12ca230c35f096d 0x5e413b452f8a2a 0x106c21e45bb82ee) (w 0x1400180de8d77 0x1d6e06d80088e33 0x80a3b9c0490c01 0x1c2a3bcc03d007e))))) (q (q (q (q (w 0x10ea3c7c46708d2 0x6c0f747b18836 0x10523e4c0b50202 0x110220ac2fd07de) (w 0x12e23e7c4650532 0x89432147d38a2a 0x1762321c1ef03da 0x17522ecc4db0e86)) (q (w 0x119421c47438d52 0x1f5e22386568fab 0x1c723ecc45109c5 0x127427d471d834a) (w 0x1f7625281ea8fb7 0x80a291c5230001 0x89413b47df82be 0x1b1613886c48fc3))) (q (q (w 0x7ba394c2750e51 0x6ac0ff47e38296 0x131c13a84fb0fcb 0x1a5c0d382028fcf) (w 0x1bdc27941a7839e 0x132c0d3817c8fd3 0x1a5c0d387e08fd7 0x1eee3dd81ee8fc3)) (q (w 0x1b123f6c22b0951 0x1602362c247074a 0x1ca434b45818b06 0x9ec2e383448fdf) (w 0x7b22e3c4bd07ce 0x136a3f0c1cf0fc2 0x1f9c3b047f1897a 0xec0ff47e7839e)))) (q (q (q (w 0x1fd61db83368fe7 0x10e23eac2990fa9 0x7419c47f78836 0x153e2c1854e8673) (w 0x9ea361c6c30d31 0x1cc414147f9897a 0x1ff613887fb895a 0x13fc27e84750f11)) (q (w 0x196c12386208fff 0x1fe4138872a9003 0x138424e842a9007 0x20161f386988857) (w 0x12da01cc0390ed1 0xf8c17047698422 0x1486290800085c3 0x5d2000c51f0001))) (q (q (w 0x156c0ba451f8ab2 0x5d62af81748ab3 0xaaa0e6c5690399 0x164c155455b8b1a) (w 0x15a62ca82aa8abf 0xb92155c5970555 0x173c24d42e58b32 0x126e2e8849a8b1b)) (q (w 0xb922a6c5f30a99 0x17a42c642e58be6 0x14d62e685348b1b 0x152a2a0c5bd0a81) (w 0x178428f454b8b06 0x156e2f0855a8a3f 0x15622a9c5e30aa5 0x174c2aa45598bc6)))))))) (q (q (q (q (q (q (q (w 0x160e2e985888aab 0x20e6c5d30399 0x17240ba40018b92 0x157e2e4855e82eb) (w 0x16722c3c5b50b0d 0x16d429045898b6a 0x15a62da85688a43 0x8122a3c5770a8d)) (q (w 0xabc35a452b8a56 0x164e22486548aef 0x16560e581c90a51 0x165e0f081dd026e) (w 0x9722ccc15b0879 0x138424984cb0382 0x13922cec45109d2 0x98c0f645b58332))) (q (q (w 0x98e25084cf0f76 0x9fa2dec7290401 0x9c42e4c4ad0e62 0x122a2e7c23f0b9b) (w 0xf7c2b445d188da 0x50c0f745d387ca 0xbf420745e1839e 0x17a618a80088bc7)) (q (w 0x13a22f9c7310959 0xe2c20046b5878a 0x110423284ee8e63 0x7aa403c49d0976) (w 0x1f1c19440238046 0x1f1e1cd809301d2 0x1c7c372873d03b9 0x15be2b785a29013)))) (q (q (q (w 0x1cd22d1c4c709f9 0x23c0744735879e 0xf461e884009017 0x1cd4406c6df0801) (w 0x1002407c38d079e 0x204e1c68811879e 0x38a40ac38d07a1 0x139240bc0890192)) (q (w 0x5d42ba48198996 0xe444084175849a 0xf1405f8336849b 0x204616984e48aeb) (w 0x39a40dc0850a41 0x136a40ec045019a 0x3743ad481f8982 0x6740cf84f29043))) (q (q (w 0xbec2ad859a9047 0x2096282875c8b37 0x73611081cd0ab9 0x207a110c18309b9) (w 0x25c074481f8472 0x150c2ef4827808e 0x20ae23684909053 0x20b60f884a109c9)) (q (w 0x20be13584c509e1 0xf6420182db09d9 0x20ce01380089063 0x8e611c826904fd) (w 0x20d604480750649 0x13c2110c1870441 0x9b4141483784ce 0x20ee239875c9073))))) (q (q (q (q (w 0x95c41ec4590de9 0x1b6e28286da907f 0xad615a82b90d39 0x1a762b485c3089d) (w 0x14a2235c5cb08d5 0x8e4413881d102e 0x6d40d885810a86 0xad416c870a8b97)) (q (w 0x10142008815103e 0x172c2d285bf0bde 0x172e1cc81b50362 0xd6e28081fd06b5) (w 0x205c13682450a51 0xa1411c8827103a 0x16fc2c085430506 0x10ea294c3990802))) (q (q (w 0x6d42b0481588da 0x57421d48418362 0x141441f484388e2 0x15e436084f0908b) (w 0x212611a87f0908f 0x1b043ab82790d31 0x1ab42df85b70b02 0x9e625e83db0802)) (q (w 0x1962425c49d0a01 0x1ca427e484d8b26 0x20fe2638505107e 0x9fa427c58104fd) (w 0x20bc3854847908e 0xc26184832290a3 0x214e29e857d04fd 0x13b23f4c7e90505)))) (q (q (q (w 0x6ac0be485588ca 0x1274265843d0872 0x215e27484e508b2 0x19741ed85cb0a51) (w 0x143c284864f0cb6 0x14a6106823108c2 0x1fc242cc4450cad 0xb6c2cd47458e8a)) (q (w 0x2036406869890b7 0x213242ec50f0f01 0x143c11845298a52 0x217e238843e909b) (w 0x207440b88270a35 0x209e25e86ac903b 0x9fa430c5090f01 0xd7c19b46d98db2))) (q (q (w 0x1bac20048638622 0x21961cc84008dd7 0x100217cc2f90809 0x1b9c19248678742) (w 0x7b2434c4010dcf 0xc6400440238046 0x100436f84ec90d7 0x21b625e84ec8dbf)) (q (w 0x1af23c3c4730f0d 0x7b21e0c4570782 0x1942437c0bf049e 0x9c43f445298a52) (w 0x6cc41c47e987b6 0x21c638484049073 0x170a439c2cf052d 0x54227828b0b0e)))))) (q (q (q (q (q (w 0xa122e1c325031a 0xfd41a94875836e 0x21e62eb84ac90ef 0x13ac21c82650875) (w 0xed41d582b284cb 0xbb41a882a490f7 0x144425a4351807a 0x21fe28984e090fb)) (q (w 0x138243ec36f10f9 0x114c249488188a2 0x221624a83449107 0x1b7620086dd0689) (w 0x1b72443c2c10225 0xbb4153488987ae 0x402446c3551117 0x1b72447c0fd0066))) (q (q (w 0xa2a448c6ad092a 0x5422c2c5170b0a 0x109a449c1ef0f76 0x10ea44ac4550292) (w 0x100a03cc43900f2 0x106c213489787ae 0x226e28484b29133 0x1f9244ec41b0849)) (q (w 0xc441ab47e5835a 0x73c3f987c0913f 0x1dae3b584008fe7 0xb92450c41b00f1) (w 0xedc27442e185c2 0xf3418686dc85cb 0x88414248a3871e 0x1b5427748a5848a)))) (q (q (q (w 0x1d0c25648a7897a 0x22a620d84a88e87 0x22ae19a8025066d 0x38a456c6e50645) (w 0xf5429248af8122 0x22ce2ea84ac9163 0x104a36bc36b0dad 0x1d0c1a348b58606)) (q (w 0x22e623684f8916f 0x42a45dc24104fd 0xfcc27f406180c2 0x22b42eb410b88e6) (w 0x2740ee48ad895a 0x108e211833a917b 0xd5245fc3c509cd 0xbb41fd48c186be))) (q (q (w 0x6e414143fb86ae 0x142e28584b09187 0x77a3e9c36f0fa5 0xf41aa48c5857e) (w 0xc441af88c786a6 0x232e28a84b09193 0x79421348cd86c6 0x114422b8296919f)) (q (w 0x234e059871491a3 0x12b208ac11509c9 0xc5419b48d58bba 0x17ce2f9828491af) (w 0x10a246cc1a5091d 0xfac39b48db8836 0xfb426683888e6f 0xba417584fe8713))))) (q (q (q (q (w 0x237e18b88c691bb 0x10b2470c24109b9 0x11dc24548e38266 0x239e133827e91cb) (w 0x1002474c4730921 0xa9c1a948eb87ae 0x23b618b835486a7 0x1382477c5130e0d)) (q (w 0x23c626384510a0a 0x1af2479c3b70669 0x80a47ac3b70a0e 0x2e40f748f782b6) (w 0x23ee10985ec91f3 0x23f60a280a503dd 0x7b241dc3f31075 0x5143b248ff8412))) (q (q (w 0xbf43c349018412 0x21aa3c3c50d055a 0xd561ac83550546 0x7ae0a281d103d5) (w 0x94c23881bd0915 0x6f40b7435989d2 0xc1c45b486b82ae 0x2416236843e9207)) (q (w 0x1aba483c3690961 0x1e8a357c399097a 0x109c484c425032a 0x114438384e1093a) (w 0x2fc0f7490b8a1e 0x1b7a486c1cf041a 0x148a36fc399097a 0x1eaa487c08d013e)))) (q (q (q (w 0xc5c39b47ab8732 0x1ca43af4737875a 0x664112817c9223 0x772489c4e509c2) (w 0xc5c43b45958b2a 0x5dc0bd825e862f 0x21de16b829e84bf 0x1d0c1a286d50d3d)) (q (w 0x123236ac3e704e2 0x1ab23a1c297058e 0x8c248ac3a1048e 0x214c07149178a06) (w 0x178248cc0c710a7 0x3a248dc209016a 0x5b2414c4ad1052 0x235248ec1430032))) (q (q (w 0x247e07188d58a82 0x1a7a36ac0cf0da9 0x5743d849218d82 0x1bc637883448f63) (w 0x2262024c04901d1 0x5243e1492388a2 0x1d7e236875e924b 0x249e25e83d509d9)) (q (w 0xa9242fc15710bd 0x24ae21d892985de 0x3e606b804d01f1 0x3f2132c46d04c9) (w 0x844259437186e2 0x21f6109887c925b 0x1392497c32f1139 0x1bcc0ed4931878a))))))) (q (q (q (q (q (q (w 0xba617484168de7 0xea2499c27104fd 0x12543b343a9856e 0xa5249ac83105ae) (w 0x11642744937804e 0x115c18084929273 0xc441ae87f49277 0x1fce10687f28feb)) (q (w 0x1d7a460c3111181 0x8242f0475f8a0a 0x23f610a88fc8bc3 0x15da07cc20f01f1) (w 0x131c1314577875e 0x23f60e988fc84c7 0x1a0215ac3a30569 0xaaa49ec4470892))) (q (q (w 0x206a49fc38d072e 0x127c211481b811e 0xf1427284e9105a 0x21ca211c0bf04b2) (w 0x13a424f833b004e 0x2fc12c8711105a 0x1f5c31a4711878a 0x21ce3b9860a905b)) (q (w 0x22d209dc13b03bd 0x1c940f048b58a1a 0x250620e84a88e4b 0x24da4a1c2cf09d1) (w 0x251e2138945859a 0x1ade07186b70d35 0x13a24a4c4c70951 0xd124a5c45904ae)))) (q (q (q (w 0x112431e494d8196 0xe8c3d78322929f 0xdc23d7c6ab0dca 0xa5c19d4371842a) (w 0xf6c1eb867692a3 0xba6174841092a7 0x23fa4aac35d11e5 0x176425648ff839e)) (q (w 0x130c1ee84ec8bb3 0x33c1ef834487bb 0x255e2c5829e87bf 0x1002352c1c90d49) (w 0x124a15bc403056e 0x24b24acc1af05ea 0x1f14376495b8a1e 0x16ca376c27107b6))) (q (q (w 0x148a2afc3a90abe 0x22c0918125005a 0x492045c09b021e 0x243c0828123005a) (w 0x16c404583a9011a 0xb6c155855b0a8e 0x15342008403056e 0x9fc2bf86e90af2)) (q (w 0x131439a869909e6 0x1bb413883db09e2 0x166c0db870a805b 0x23635882028117) (w 0x17ea04dc47f0919 0xb6138802d109e 0x132c101815502f9 0x145c298410f8942))))) (q (q (q (q (w 0x148c155404b8096 0x49616689428247 0x6e0b7801b02d1 0x6de04c80910c45) (w 0x69a1d4c1fb087d 0x3643c8447f8416 0x13c606786b6898b 0x14c60bb817b04b9)) (q (w 0x1f8a2a3c2090f41 0x14022a6c0b50416 0x8fc45e45018e52 0xde01b82a48b63) (w 0xa7e2c88583053d 0x4022c1c0d90405 0x1e3a2d9c0ff00ee 0xf86277869907c2))) (q (q (w 0x255a376c0b70201 0xa64325478f8a46 0x9414a464b840e 0x109c3d184248f23) (w 0x122618184888f47 0x2552427c3630549 0xc4445548bd8622 0x6843854943876e)) (q (w 0x2556122870a8343 0x135a389c1af0e25 0x17ca4abc4bf0726 0x2e40f6495d8482) (w 0x1bae37582848173 0x76a4afc13903b5 0x119c27649618392 0x147c2e043d987b2)))) (q (q (q (w 0x258e29088408b83 0x148a4b2c2450be5 0x13624b3c0cb01a2 0xa92260c4c10476) (w 0x9ac2b04969807a 0xb6c385496b84de 0xbe61ce82f892db 0x1dea4b7c01d0529)) (q (w 0xafc37285b10932 0x11406880e48b63 0xd0c16f886c8ef7 0x21dc1a1497187c6) (w 0x34402280e690ef 0xe4c25f85d892e7 0x24fe4b3893e92eb 0x25de27384bb09d9))) (q (q (w 0x100a4bcc0110b09 0x82c393497b85ae 0x82c101497d8162 0x26060af843c92ff) (w 0x20de25d88370401 0x25fa4c1c20b0c31 0x8f40f0497f839e 0x166c2014135826a)) (q (w 0x261e23687f6930b 0x26261d183930b21 0x262e32983bf0c41 0x25824c6c4510859) (w 0x9b42ae49618476 0xaf42c2498f84d2 0x20524c8c325064e 0x35c00448158836)))))) (q (q (q (q (q (w 0x265624e84249327 0x5044cbc455084d 0x50422a842c9333 0xd1e01583469337) (w 0x15824cec49703b5 0x19124cfc237047a 0x136a4d0c6110132 0x27430449a3933a)) (q (w 0x39a30fc61f0c0a 0x7040be40438086 0x33c45749a5837a 0x151e0a28546915f) (w 0x1d844d28475091d 0x138427182c904a2 0x13a24d3c4c708ae 0x2ec00449a9832a))) (q (q (w 0x26b630289ab8152 0xa1200bc0171321 0x70424549af8302 0x1c9c31849b188da) (w 0x23da318c0830126 0xb5c15548f7839e 0x100c40982b712ce 0x18a2409c3d5012e)) (q (w 0x76a4d9c6850e4e 0x11444ca418b8316 0x62409e49b59102 0x24ac21e418983ba) (w 0x1a6c40983429257 0x1a6e18385ad0dd2 0x171a3f7c73f0fdd 0xe6c3734813819e)))) (q (q (q (w 0x5ba373c3071162 0xbbc0be81c1006e 0x8143588599035a 0x22c610181d5094a) (w 0x10ea4dbc1410f85 0x11dc24749b988e2 0x137e3b084df037a 0x5f24ddc5131101)) (q (w 0xb3414a49bd8f86 0x7ac3ee89bc859b 0x5b40b881a30ec2 0x144026800883d7) (w 0x26f62b984268fbb 0x26fe31586e70cf5 0x15ca0f5c14503d5 0x15ce2148427004a))) (q (q (w 0x5f24e0c26f0d31 0x7b40f981d1027e 0x137e17e84de9387 0x7ae47e87dd03d5) (w 0x1f761f683f30565 0xd0a47ec15b1161 0x56c49549c58532 0x239e47382009257)) (q (w 0x113a4e3c7790011 0xc0414a45c18b82 0x21de43b83fe9393 0x48a4e5c301082d) (w 0x392091c29d0536 0x34429d85a9068e 0xc94144893e81cb 0xaca1a3c307064e))))) (q (q (q (q (w 0x1ed22d4c3ad0776 0x43a49fc9bb093a 0x114443f893f0282 0x13c61f384f0821f) (w 0xbf443fc3010565 0x26ec2ce84c9139b 0x202400b81e08b3b 0x23f200bc71f0dca)) (q (w 0x94c42b49cf8422 0x94c272485790be 0x215642a807893a3 0x274e17682e70825) (w 0x131c27d82f30b45 0x275615f81e08b47 0x162a4ebc4c909c9 0xc1c1928877121e))) (q (q (w 0x5bc07788fc8b17 0x253c343487782b6 0x253e2248612921f 0x1f641c5849d0edd) (w 0x26423b7c4510e0e 0x1edc0f049918396 0x89c11281fe8f6f 0x5540b74227934a)) (q (w 0x26c622c89b093b3 0x262c192823f0e49 0x11640be47258716 0x132c42184e913b7) (w 0x1c944eec4e5093a 0x38404c837307fa 0x18fc183833f063e 0x277e109860a8e4b)))) (q (q (q (w 0x12cc25881390e4a 0x122a392c6590c7e 0x24444f0c4590322 0x26427849e388da) (w 0x18fc25982130c16 0x195439289e30cba 0x143c32c44f18cb2 0x122a278c4f10e4b)) (q (w 0x278e4dc848b8346 0xaca42cc8590ca9 0x13c442c49e588ae 0x96c23a891089e3) (w 0x6ac24549e784a6 0x122e22286548357 0x22724f4c18f0925 0x1e5a4a3c41b128e))) (q (q (w 0x84c28784b1067e 0x1f2c36947978f0a 0xc942d285430f2e 0x12c4485838b060e) (w 0x182a278c4f10a1e 0x1e1410984f10132 0x27a421344f18c7e 0x63c21347978f46)) (q (w 0x13c432c418f8f46 0x210c0be44f18c6a 0x27ae24e84cb13d3 0x10942138125126d) (w 0x114428787d9093a 0x12d610984b4824b 0x215624e84bb10a9 0x21a24f6c1f7087d))))))))) (q (q (q (q (q (q (q (q (w 0xf1c27049ef860e 0xe2c48943c788ba 0x27ce112825c93e3 0x1f0e22f89a90f85) (w 0xc7223dc47b0f61 0x8cc03fc07f070e 0x13121c3c1d50eda 0x73c2a644c586c2)) (q (w 0x250e1ae89428a9b 0x20ea47bc20911ed 0x144c49d483b8a0e 0xf7e18683de9277) (w 0x7aa4d3c505134d 0x14144f341eb842a 0x20de2508836842b 0x1c3226fc51309bd))) (q (q (w 0x108c388470d84b2 0x1c4601589788847 0x276a278c84d09e1 0x94c27284e90996) (w 0x13a61b9876884a7 0x13c2426c2950859 0x144449644f192b6 0x13c627886588a23)) (q (w 0xe2c143899509cd 0x265623f876092f3 0x13ca408c8110de9 0xc1c44447d58faa) (w 0x15343dd87ee9353 0x182a3f7c20b039e 0x27431f47b98f72 0x18c430d409d8c42)))) (q (q (q (w 0x1854049862a8c63 0x1d844d289d893b7 0x270a47fc8ff04a2 0x164c31a49c38ec2) (w 0x1ccc4bc832493b3 0x12b42eb86e5060e 0x253c303497989e2 0x27d64ec84f093cf)) (q (w 0x1ca422c89e109c5 0x131c282875f08da 0x1774374897a89c7 0x175435483d50ece) (w 0xa7a4bdc307095a 0xbc2c58397071a 0x25ec2c5c307068a 0x1b9418383d50ece))) (q (q (w 0x1ba42ea86a90bae 0x14624bdc4ad0bba 0xf543b3897705be 0x25de27384bb060e) (w 0x22b24f0c4bb04f5 0x22b622884e70716 0x27161e589c50871 0x11440c785d10cb9)) (q (w 0x22b20c7c9f50836 0xa1c492876113d6 0x106c4218451084a 0x1974282818e8ba3) (w 0x6ae0d589b8831f 0x114420d876f0ec2 0x27de282865c915b 0x12b42eb86e5115a))))) (q (q (q (q (w 0x27d42788307031e 0x194a0c7c4f1105a 0x1aa40bf819512ee 0x226421785d50d82) (w 0x109414383230716 0xc1c4fa84510836 0x63c25685d70dca 0x17444fa418f89e2)) (q (w 0x63c3d1830709e2 0x63e4fa84510836 0xb7c218858b0c8d 0x25de25282008ba3) (w 0x63e278818f1059 0x242620d89091131 0x20b24fcc451105a 0x1b943b789f9115a))) (q (q (w 0x63c28984ad0bae 0x63e278830713ea 0x9c41f387d50685 0xd0c16b858a8edf) (w 0xcfc3268953112e 0x1aa42eb86e5060e 0x162e2ee86e90baa 0x14143af89b10e51)) (q (w 0x162e2c5867e8fab 0x141423689c51171 0x10bc183858b098e 0x13c425685d50d52) (w 0x5416a878e915b 0xc9419183f900e6 0x217c489838b06fe 0xd141a18299005e)))) (q (q (q (w 0x14143af88b90796 0xcfc456849d0b16 0x1b94217818f060e 0x12b42ea86a90bae) (w 0xa64481401589e2 0xa640ad89048647 0x131c45c83cb0686 0x1aa400a85130cba)) (q (w 0x13c418384ad0baa 0x110c34643f9831e 0xb5c14f458b8d0e 0x1bee37d867a915b) (w 0x13c44a9c4430cad 0xfe61fc89b18caa 0x1194103826709e5 0x31c21e843f094a))) (q (q (w 0x1b043b383450532 0x22cc4e2c3d50d52 0x10bc4bd86529167 0x25ee27883f90c7e) (w 0x18841a1829910ad 0x1aa42e783e71316 0x63c18384ad0baa 0x18fc278851307fa)) (q (w 0xfe64d8897b07f2 0x175436086a90edd 0x106c00a8307095a 0xd6200ac4f107f2) (w 0xd662898451077e 0xd642ce83bb0529 0x10940a380150a26 0x63c18f841b1132)))))) (q (q (q (q (q (w 0x23aa00ac3f908a2 0x1ba432e88f10716 0x13c41fc84ad0bba 0x174427941478ca6) (w 0xc1c1ea876704e2 0x1b0435485d70dca 0x12b42ee86e90baa 0x4cc4c6435989e2)) (q (w 0xc9c11a828703c2 0xafc228830712f2 0x12b42eb86e50bbe 0x10c41a1459d89e2) (w 0x9c41f384f30863 0x1aa418383590cf6 0x13c425685d50d82 0x13ca00ac147002a))) (q (q (w 0x354419414784e2 0x24fc08789b501f2 0x83c28983bf0252 0x264041860b013a) (w 0x541fc818f0b3a 0x246c39f40158c7e 0x186c318891e813b 0x23dc3ea80c7013a)) (q (w 0xe0c15940f98412 0x20fc4d3891105e6 0x162c4a488450a0a 0x3e60e780f9083a) (w 0x43e30984430c29 0x540c780f909e1 0x13c418388b281f3 0x18421acc18f02b6)))) (q (q (q (w 0x3e41ac891f013a 0x63c47b80c709e2 0xc8c42f409d802a 0x31c04e80831386) (w 0x540c7820911ee 0xb5c1a3409d89e2 0x3a43b384030e22 0x150c37286a90dd2)) (q (w 0x17542ee80cb072e 0x1adc43485df0bae 0xf5418384ad0e66 0x26fc22186288647) (w 0x1b9c191810f12fa 0x26ca191c4f10df6 0x43c4ed80930886 0x4c41b843478106))) (q (q (w 0x23fc1a380530e7e 0xc8c04185e10e4e 0xc7c26a833f0412 0x3e400a818f0956) (w 0x69a029c4f1013a 0x1d8401280c500ee 0x8242a3890104b2 0x14c0f58145131a)) (q (w 0x14e00a818f063e 0x217c40389f10649 0x175414c86e50d82 0xc1c25689030bae) (w 0x31c27880530a26 0x73c0ff826711ee 0x63c00a820902b6 0x20c42f89c2813b))))) (q (q (q (q (w 0x31c481809d0532 0x63c00a820911ee 0x5f204ec4f101f2 0x5ba07cc7611032) (w 0x3e40aa81bd0f66 0xe2c289894b0412 0x1c9c1a34131864a 0x150c37281310106)) (q (w 0x43c25685df0bae 0x14c18384d5013a 0x13c40c780150412 0x43e4a98654813b) (w 0x27448d873f11ee 0x27600a818f09e2 0x11c443580370751 0x137c159413182f6))) (q (q (w 0xeb41dd849d0fb2 0x2740a2893f0f6a 0x63c00a80530a26 0x14e24e84e4802b) (w 0x2761ea80cf0689 0x63e2df81391189 0x20c402482b71309 0x15c436085410dd2)) (q (w 0xb20efc1df0ad6 0x33c35c41eb847e 0x27142b543238f96 0x94c11a815d03c2) (w 0x22b21a3c3c513ba 0x1d9c15b8403049a 0x1c7c35486e901ca 0x8fc0f0856b0ae2)))) (q (q (q (w 0xf5421783470c42 0x77a072c0150c9e 0x39424c8495061a 0x18fc31a86550272) (w 0x20c42c740e587aa 0x17ec15b869f09da 0x19720efc4950b7e 0x39639284e301ca)) (q (w 0x196432789070ca5 0x144c33e4347802a 0x182c07283470a1e 0x32c35c80e281cb) (w 0x24bc1b94359861e 0xdc63a984511216 0x242c1b88907128d 0x39419f850f08a2))) (q (q (w 0x114448488ee81cb 0x396072865886e3 0xea605583150e29 0x20da1fcc4710921) (w 0x33c48f44df87aa 0x131c2da86bc89e3 0x77413381c68b1f 0x13c407241c784fe)) (q (w 0x226409c86128b3b 0x139c11a819503c2 0xb6c428419588b2 0xa0c39a84f30362) (w 0xe2c0ca852b04ce 0x137c2008403056e 0x65609a861b07aa 0x1ca41e587310b1d))))))) (q (q (q (q (q (q (w 0x1166263875f1172 0x116226fc9310c09 0x181c0ca84598a0a 0x1a7c16f81a0832b) (w 0xd141a486f1061a 0x6861ea882f056e 0x31c0d084590c35 0x182410e8135032a)) (q (w 0x1aa42ef82bf0b02 0x177437485d50d82 0x6562558607095a 0x6520d0c70713cd) (w 0x6820cac0e50b3a 0x31c0e382350a26 0x5430683b70c12 0x12b42ef82bf0b02))) (q (q (w 0x8742ce81950c22 0x184a0d0c0e50956 0xedc0f0813906e2 0x177c15f80150c1a) (w 0x3940ca8611095a 0x71e2ce86070c12 0x87613d83e71109 0x71c11a86f90c36)) (q (w 0x5430683b70342 0x12b42ea86c10d52 0x3942ce81950c22 0xcfc274866681cb) (w 0x16fc4754195802a 0xe2c06780e30a86 0x24ac01e85988343 0x6c0cb8152838f)))) (q (q (q (w 0x6bc2cf401b82d2 0x139c0ff82670036 0x71c24e84a50836 0xcfc10889cf018e) (w 0xc340ef419782b6 0x1f5434883d5068a 0x38c29c85430d52 0x10bc0d08197019e)) (q (w 0x1264191419781ca 0x6940be41a183ba 0x12940ff8225034b 0x273c0b481c70322) (w 0x6820efc15b0422 0x65e0cb823507ae 0x65c2b885410f95 0x22fc0d7801a832f))) (q (q (w 0x8fc2bf86270506 0x77c07188530a82 0x99c38c85bb02a6 0x1274252841b03fe) (w 0x1cbc45881c7018e 0x6540cb867d0422 0x6e072815b067e 0x39400d895b0c91)) (q (w 0x54e489875e8037 0x38c29d871f0341 0x12ec13d8690832b 0x199c1db84e50df2) (w 0xf2c0ca4197802a 0x1a4413384c709fa 0x65c11a893310a6 0x14e42a086c10afe))))) (q (q (q (q (w 0x144432480cf0f96 0xc8c4908538832f 0x1a4413883e70f96 0x6c28881970a0e) (w 0x192a00dc4f101ca 0x99c232843f0d62 0x271424a869f09da 0x39636086a907aa)) (q (w 0x39200dc01b0c15 0x7240ee419782b6 0x12b40cb85d48343 0x110425281fe838f) (w 0x1a7c14c846504ce 0x1b041a283490de2 0x26bc0f041df8d52 0x8fc26f4441847a))) (q (q (w 0xf144e84459846a 0x13a614682b289bf 0x166a276c6d50cb1 0xd1437882df061a) (w 0x13c61ea83490f32 0x194a288c95b09d9 0x14ae276875306d2 0x21540ae84df0c41)) (q (w 0xf5404886c101ca 0x11c40df849081cb 0x18d4310877304a6 0x100c073838b05ea) (w 0x33c1ea80910802 0x143c07285390b6e 0x144400d84ed0a56 0x1b043ac809c81cb)))) (q (q (q (w 0x1d0204ec3d50d52 0x94c4ee8471046a 0x100c20082f50716 0xf5404e85790b6e) (w 0x394311850f068e 0x24427684ab002a 0x9ac420409d8036 0x18fa072c28504fe)) (q (w 0x854390409d813a 0x138c04e865c837f 0x8a6114825c813b 0x28628b85370141) (w 0x1164050801303b5 0x1f1425d807301a6 0x1aa4360827b043a 0x9c42ef85d5057e))) (q (q (w 0x5430684ad0b9e 0x184428983e70c12 0x27430b861b0036 0x13cc39a885a8037) (w 0x9c444b82b71186 0x1b040cb86e90c0e 0x177c2ea85dd0b02 0xf5404e8617095a)) (q (w 0x6e04e861b0036 0x2743a984ab0da1 0x6e271801b002a 0x87204ec7cf0685) (w 0x27427940a1818e 0x15dc43f409d8d3e 0xdac1db841705d2 0x8d44ee40d38a26)))))) (q (q (q (q (q (w 0x34c43b81af050a 0x65e28983b7041e 0x139210ec5cf0c39 0x1604499823513c2) (w 0x12b42ea86c10bbe 0xcfc0cb8371121e 0x160428983b70036 0x21da0cbc4ad0bbe)) (q (w 0x83c06989dd044e 0x89e28983b702b6 0x26ec31d895f0d05 0x9ec3e284bb044e) (w 0x15e42bd86c10e3e 0x9c41f3823f04fe 0xcfc0cb86910c5a 0x6c0698129076e))) (q (q (w 0x97610788fc832f 0xb7c1a3c2e308d5 0x13cc34f83431046 0x8f413883e70ffa) (w 0x175436086a9046e 0x16042178933095a 0x19fc33e84ad0bbe 0x89c3194197832e)) (q (w 0x17fc19f87fd0372 0x192400d80d3025a 0x4b60cb864d0c8a 0x1d4a0cbc29711e5) (w 0x6c096822786da 0x10941dd8936825b 0x198c20d83711132 0x97431b84490d9a)))) (q (q (q (w 0x6c26a833f0142 0x175436086a90cc2 0x4b43358667095a 0x4b4330887d002a) (w 0x1b22050c01b002a 0x22bc191853b0e3e 0xbb4152425d8122 0xb7e2288908852f)) (q (w 0x3a2191c0910329 0xcbc212436d8f6e 0x26d426484e886e3 0x132444043bb9102) (w 0x2274237832f09d2 0xcbe3a984511142 0x5f220bc3ed1171 0x132c4db89a511ca))) (q (q (w 0xb9222cc451093a 0x131c0a9446b93ca 0x11ac298865d021e 0xdac06985770252) (w 0x2542069c60b076e 0xe240848005015a 0x108c1e082b30626 0xedc4a580f902f6)) (q (w 0x20ec32e41098cba 0xedc455819682a7 0xeee22c83ba832f 0xe2436b88d30451) (w 0xdac1db86f90626 0x1acc36b89f28453 0x103c09482eb11ba 0xba61f9836b05d2))))) (q (q (q (q (w 0x233a1c4c0770185 0x1e14383890b093a 0x3e2211c4511102 0x6c414144599296) (w 0x124047896688d7 0x1c2c12188748093 0x93449a808f8b36 0x16043748403056e)) (q (w 0x20bc35485df0bba 0x11aa26fc3d50d82 0x7644fc446b84de 0x7a419d44f38e0e) (w 0x278c41641e98856 0x11640f484e908ee 0x1274228863303d3 0x1c1c44084c9093e))) (q (q (w 0x111c323442b89e6 0x10ac279870705be 0x127424f84c903d2 0x7a622888810e0e) (w 0x8d414289590809 0x177437488ea8857 0x27640f4838b095a 0x162417d41e98ca6)) (q (w 0x100c15b896b126a 0x1aa436086e904fe 0x17740da81b90b02 0x12b42f985df0baa) (w 0x8d4499447787aa 0x9bc411828289e7 0x141431e85a709be 0x1b042ef8581067e)))) (q (q (q (w 0xff40f484df8baa 0x130c13d4511895a 0x100420189350abe 0x1aa400a84d5056e) (w 0x177437485d50d82 0x14142d3863d095a 0x144419f83fd03d2 0x13c4024859a84f7)) (q (w 0xadc20189350556 0x259a024c3d5049a 0x11c40544c3808e 0x10d6023843489e3) (w 0x1b0435489350805 0x177437485d50a23 0x11de11f84768a57 0x12213dc59304f5))) (q (q (w 0x15f435486c10a7a 0x9ac137808f0af2 0x100c2cd81b90ff6 0x12638483d5049a) (w 0x23e1ea852b0959 0x90e12181b50509 0x9361ea8709056d 0xd0c1a2802f053d)) (q (w 0x15d424f88be805f 0x1cfc4ca425984b2 0x1c0438d81cf03da 0xa4c00a821d0c66) (w 0x1144416841b084a 0x7a4282863d04f6 0x82c3f0421d87fa 0x1c1431f82930e7e)))))))) (q (q (q (q (q (q (q (w 0x197420d8477084a 0x141400a8621105a 0x9ec22883fd03d2 0x12ec28c421d843a) (w 0x175445f817f0d82 0x25f425682df0f46 0x106c2178451011e 0x7a4282865d105a)) (q (w 0x87613d821d07fa 0x7a430e84df0959 0x23c024429f87fa 0x182c310865d049a) (w 0x7a4282821d053e 0x96400d404987fa 0x12ac19f882d06ee 0x9ec1fe84510092))) (q (q (w 0xf544fb4049843a 0x1261fe81e90092 0x7a604a80870a45 0x23c43ec838b0855) (w 0x160428284c708a2 0x8762ee86e90bbe 0x936186843107b9 0x96622c81bd07f1)) (q (w 0xadc2af824d0cad 0xf5404784010806 0x1ba410e865d0b9e 0x17542ee86a90d82) (w 0x5426a863f095a 0x5540b4408f821e 0x151c1288761134a 0x43c0478209028a)))) (q (q (q (w 0x71c32e408f8092 0x126024808f0faa 0x23e289815301a5 0x23c28981530211) (w 0x34e0438358811f 0x26ea084c30f1299 0xaca0a9c3b70776 0x1be428382e90452)) (q (w 0x23d422f845d076e 0x194c2898152838f 0x54e087882d0092 0x87621c87710875) (w 0x23a114c0490ca5 0x28411480e109d6 0x23e0a9801b0092 0x5aa050c17b08b1))) (q (q (w 0x10fc098803703ca 0x9644d2847105fa 0x2840fd84e508b2 0xde28983b71296) (w 0xdc24e89b901f1 0xedc4a580a103f6 0x54c19f808f0a26 0x4b201bc9d90452)) (q (w 0x54c024801b038e 0x11440d54049806e 0x54c3b085130836 0x23bc1148049006e) (w 0xde01b8229076e 0x344022829d0d41 0x23e12086d88093 0xd2a050c3630a15))))) (q (q (q (q (w 0x1fda07cc5d70d56 0x9c4453412d88de 0x23e138808e82a7 0xcba0bdc7510649) (w 0x1de415241ab8a1e 0x10f4101846f069e 0x36447641c78876 0x1cda0fdc0150ca2)) (q (w 0xeb42648411022a 0x8a600a8650822b 0x7ec208812f022a 0x4561d6840f0606) (w 0x45608a85770c9d 0x5e24c81cb002d 0x10e208ac3eb0229 0x13fa0e5c4790542))) (q (q (w 0x7ee2868987052e 0x36073800d01c5 0x936452881f0ab9 0x9464c3803f1029) (w 0x7b20d9c1b30b35 0x76411a82470dfe 0x866367821884b3 0x84c13dc89b0cd5)) (q (w 0xa7e120802c852f 0x1e1433482190c82 0x84c3e98661052e 0xdbc28a84b48433) (w 0xba603b80de852f 0x26e15682c70135 0x1232186c2410de5 0x222c1ab430f88c6)))) (q (q (q (w 0xd8418880d9098a 0x131c28287d8865f 0xc2e18583248687 0x175c37286ab0f49) (w 0xee419e4345895a 0xfac1d58410869f 0xd864e982a486af 0xdde04480970a41)) (q (w 0xcee1c5870f0675 0xd3a1d5c4970bb1 0x1aac4d1434f86d6 0x1aac3c1895e875b) (w 0x1c7c1d643bb8e3e 0xfe6150812c875b 0x1092208c515120d 0xed44e5442b88a6))) (q (q (w 0x6340c385f2876b 0x34402181ba831b 0x15842ac85210ace 0x10e142827f033a) (w 0x101420082d905f5 0x46c3d3811c85f7 0x10c61f588ec8237 0x16e21a7c0b3069d)) (q (w 0x161222cc5bf0b62 0xca441a80450582 0x38c27880e90226 0x24c2a085490e5a) (w 0xcdc00e85e8808b 0xee41a7888f0202 0x143441540938252 0xb0606789a88203)))))) (q (q (q (q (q (w 0xad61cc82b510e1 0x1821a7c3d5104d 0x1d12030c2af077a 0x6e440143b984e2) (w 0x117e0d6817c88bb 0x1d4a061c0030185 0x66422f446386ce 0x117e11284930922)) (q (w 0x1e223bc39913dd 0x1fc117448d8fb6 0x10ec01f836080ff 0x227201fc41b0fee) (w 0x39a25ac4e908a6 0x237c15344df91aa 0x94415242a7862e 0x12f42ec4317930e))) (q (q (w 0xb9c35986a689ff 0x1a5438542eb85d6 0x139c24084e48a0f 0x51e1ed814689cb) (w 0x146623983f71049 0x14ae0eb80db0405 0xce2160c3990581 0x1d544604339816e)) (q (w 0x1c06145379192 0xa1413689548187 0xf02141c2390506 0x6b43ae43c18a0a) (w 0x157e26384fd1226 0xd7c455853710c5 0x14142af45378622 0x1405780608aeb)))) (q (q (q (w 0xb4414a40618252 0xb0c2b440218042 0x136426d83e312d6 0x17bc1ee886d09de) (w 0x12f42b582bf0d82 0xf761ea851085a3 0x69611281910349 0x56c104891d0b41)) (q (w 0xd4410345118286 0xd460ad86b1087e 0x4c415682e7061d 0x129443781bd10be) (w 0x1e610b846100f2 0x32606480cd0a35 0x4c613682690a3d 0x73c0f681f90101))) (q (q (w 0x1ec40d682068103 0x24a421e41ad82ba 0x7e618c80070836 0x73c11281f703d9) (w 0x7944de8428842f 0x1420d83870d2e 0x1f418c8315093e 0x85c0fc843a80fb)) (q (w 0x1ee20d807b00fa 0xbbc03ec0db0549 0x1c21e843b040e 0x73c03d84a9045a) (w 0x79c2b941e58836 0x20405680770d2e 0x8bc115822d03ca 0x73c20d807b0952))))) (q (q (q (q (w 0x7c4056857280f7 0x5f40a484270332 0x1ec0e7841b02ba 0x5f40f389968103) (w 0x73c03b81ad0406 0x1de20d808100f6 0x524213819903e1 0x1a443c586728333)) (q (w 0x19b20f2c6670cfa 0x240c33a41e78ff2 0x6b20fcc68f0cd2 0x1dc0cc817d00fa) (w 0x20421e843b05de 0x73c20d800700f6 0x52c2b987e2800f 0x19b443987c680ef))) (q (q (w 0x18e4307865f0c4a 0x1f645b81e480f7 0x12a4182807b0cb6 0xacc0be824f09a2) (w 0x120c24281f100da 0xa1c148801d08aa 0x10a421385730042 0x57c01c80090296)) (q (w 0x73c21e8439025a 0x82420d8843000e 0xc743f640398416 0x115415881f102fa) (w 0x52c21382a50ae6 0x229c33b406d8006 0x8b4254830500fa 0x57c103826704ee)))) (q (q (q (w 0xe40368009007a 0x106c4218007039e 0x1f7a01cc1f903ca 0x271c004843d0076) (w 0x1c0e7841b00ee 0x109201cc0390077 0x11444f584e5059a 0x10ec01e81ad0ec2)) (q (w 0x24940e7815f087a 0x1c03dc0090836 0x6b43b081f080fb 0x1f40a587190ae6) (w 0x1f610581cf0836 0x106c03e807700f5 0x260a03dc007039e 0x229c32e407d819e))) (q (q (w 0x99c328807d03ca 0x31c0e7815f040e 0x197436286208103 0x183436a866a825b) (w 0x194403e81e5025a 0x52c2b981f1049e 0x31c0d680810012 0x106c01d80390416)) (q (w 0xe603d8007039e 0x19cc33a81530ced 0x184436f861a8077 0x1f41a080cf0c1a) (w 0x2203ec20b0076 0x1c0e7807d00ee 0xa6421e815f00f6 0x19aa03ec41b0072))))))) (q (q (q (q (q (q (w 0x1a4a040c5c7025a 0x2044c1868f0daa 0x93c11584a9060a 0x6640f8803b02fa) (w 0x240a580770ae6 0x10f40ae815f00fa 0x73c20d80390532 0x2201cc07b000e)) (q (w 0x10e43d8815f00da 0x1c0e7841b0876 0x662036c46d0077 0x73c20d81490ae6) (w 0x1204241840e80f7 0xe041578295084a 0x8b4254831d0706 0x82c10383750072))) (q (q (w 0x10f43bc803d041a 0x1c0e7841b02be 0x1c004803b08ca 0x1f603d806d02fa) (w 0xacc1c18381081d 0x11bc24084830952 0x7c401c83750456 0x109c2b9820d0522)) (q (w 0x15340a580770852 0x106c0be806d00fa 0x1ec01d8465039e 0x6b44b4843c8073) (w 0x106c01c815d08fa 0xaca01cc03b039e 0x12a418984e90856 0xa9401e8207045a)))) (q (q (q (w 0x22540be81cf086e 0x11bc01c841b1086 0x1b60a580088077 0xcac004407782be) (w 0x1de0af807700fb 0x106c003803b087a 0x52c03e403b8072 0x1dc21d407d8012)) (q (w 0xec01c80070836 0x106c003807c8073 0x1de15189808077 0x24148846f0565) (w 0x1f4036842880fb 0x57403d817d0e9e 0x1c0e7843d0872 0x106c01c80770076))) (q (q (w 0xacc3a789e880db 0x240a584290522 0xec00381cf00f6 0x1b4150841b00ee) (w 0x1fe432e40078072 0x13ba01cc65b0ca2 0x1f7a01dc4bd0e56 0x3743ef406d81ae)) (q (w 0x1eec2de87e080f7 0x13a4212407d839e 0x199c00a86728103 0x4b60ea871c81af) (w 0x13740ce82b90e15 0x229440f828504fe 0x13c44b9851a8297 0x22744a2892282a7))))) (q (q (q (q (w 0x4ac45a415f88a2 0x9f40c384d88333 0x141441e41ad848a 0x7e61fb82ea83cb) (w 0x26a10bc1a508bd 0x9440fd409b859e 0x22e0d9808a83f7 0x23841d6844b11c5)) (q (w 0x90435582870642 0x255c2e183088367 0xc1c154839312ea 0x12b42eb86ab0dca) (w 0x14342668416845b 0x9b639487fe845f 0x255c11684210611 0x175c35586e50726))) (q (q (w 0x68c21d422d895a 0x64a0d1c49d0f12 0x1434236822f139a 0x5c40fb84fc84ef) (w 0x7426683ed02d6 0xbf418082950566 0x11544cd81410926 0x9dc416810f0382)) (q (w 0x151c31f401d8a1a 0x17cc11a824102d7 0xacc1808883035e 0xd440fd89d884ef) (w 0x9dc32d41fb88da 0xfb40fd882d021e 0xcfc136872907e6 0xc7c00e850d002a)))) (q (q (q (w 0x9de003863e83f7 0x12b42ea86c10ff1 0x7ec32e80150cb6 0x12fc1bd84da83f7) (w 0xa8e00a866284fb 0x1bdc49942a58cde 0x92c36342a98ff2 0xb361f888c6855f)) (q (w 0x235a167c51305c9 0x1ee42ed40ab8156 0xb96305810d074a 0x210402d806300d1) (w 0xb8c3008873026e 0x4d40f086a50a66 0x14d42ad82ab0332 0xf2c1f285d30e3e))) (q (q (w 0x14fc1c583a30726 0x38c3e881950a76 0x83431f80990482 0xc1c31a889b019e) (w 0x5432d81fb0cb2 0x16e32e810d01c2 0x5432d80cf05c9 0x16e02d862101c2)) (q (w 0x18e00a80370cc9 0x21b2034c3ef0bc5 0x5f209ac2db05b2 0x9042e441959332) (w 0x81e06e82068333 0x65625281d50329 0x1400180df00f9 0x56c0e342db9126)))))) (q (q (q (q (q (w 0x150c2df83dc838f 0x11b424642e38a72 0x129c3e442e58a12 0x73c10142e78672) (w 0x38c26180e885d7 0xc161ea89c085df 0x1daa147c28f0679 0xf72184c27107b6)) (q (w 0xc3e2bc857f0dd2 0x70a190c39904f1 0xe8420241c380ba 0x5f43c4876c8657) (w 0xcf60a584048673 0x135a1a0c00d0245 0xae61ce83ff0572 0x1a8c06781090681))) (q (q (w 0x1cfc34b434187ae 0x60c4b643518a9a 0x1cd441782b70806 0x1ba449981471046) (w 0x17542ee85810d82 0x51e13887fb0bbe 0xd5a1bac41b1129 0xe6c334435786ba)) (q (w 0xe0e289873886f7 0xa8a1c9c20b00f9 0x98c31f42a3806e 0x3cc07782e684c7) (w 0x73c10588f881df 0xf544b8802e81e7 0xb9e1cc8324805f 0x11da192c4bd0d85)))) (q (q (q (w 0xe841d543a387aa 0x1e3a157c2af0496 0xadc16b802b0682 0xf5c45186a30806) (w 0x177437485d50d52 0x177c2a1800d01ce 0x12b42b182ae801b 0x39e1f8826c8057)) (q (w 0xabe33b81fb0cd5 0xb5e31281fb0c45 0xd601a80330409 0x37e18a80df0fc1) (w 0xc561cc83a10c45 0x19ba031c0630ce1 0x1b840f043ab8546 0x57c21143ad8696))) (q (q (w 0xf9601389c887bb 0x1a920d5c1ab07b9 0x267c07243dd846e 0x6540e340e588d6) (w 0x65620d88430422 0x9940e3c29f0cb9 0xfb6003863f0836 0x196a10cc2190c19)) (q (w 0xe1426943ed87da 0x143c4ad81aa870b 0xb7c09241ab87da 0x22a216fc00712b6) (w 0x1dc41981d70632 0x6543b443ed8836 0x26425e83ac832b 0xeb6327865d0482))))) (q (q (q (q (w 0xd2a148c2910565 0xdc416f43f3892e 0x143c22887530846 0x90415442df8836) (w 0xd7c336867f06e3 0x994003863f06d2 0xffe16f865b0836 0x7844d0836703cd)) (q (w 0x17bc2f282bf0d82 0x198412084bd0696 0x19aa0f3c63f0cfe 0x1b043b7861b0132) (w 0x12641a585e50d52 0x9040ed81e1092e 0x15ac360803883b7 0x12f404741db83b6))) (q (q (w 0x23e31f81db0cee 0x23a0edc4d1070d 0x4cc0f3836f06c6 0x1c44e88db0896) (w 0xb7c32d841b04ca 0xf943cb408f87fe 0x120c01f41e7884e 0x14541b18407081a)) (q (w 0xacc0fb81da870f 0xd8413082f3087a 0x106c08d8413007e 0x19aa01fc003000e) (w 0xe20edc65f0552 0xe604c88090bea 0x183c30d845d0bf9 0x4ac0ed80390c0e)))) (q (q (q (w 0xe631f823504c2 0x11bc24881af0f19 0x18fc25d84d10522 0x213c35d412b800e) (w 0x8cc18e81f70562 0xfc01c812b1152 0xdbc14382df04ca 0x1e4422580210a5e)) (q (w 0xa54001800503aa 0x5f403f838708a6 0x1c28a81e708aa 0xe20d83631086) (w 0xe626883811151 0xf243b6822b0231 0xc2048039063a 0xa540ea800500fe))) (q (q (w 0x1154229817d0f22 0xd8c28a802103ce 0xb7c20d8843000e 0x196c1ff808f0ca6) (w 0xe141aa400385be 0x109c01383ed1042 0x9940bc8455084a 0x7543cf40058836)) (w 0x143d1817d08a6 0x106c421800707f2 0x2c00305be 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(1,9187519006129924669536),(2,9187519006129790451808),(3,15504023733),(6,113945870621594221392609298),(10,16979255381),(11,1032472219045714252643984113670),(13,1139537711398584407),(14,1148541614266097785),(17,846777897163571333),(21,4612231007312170688537),(22,69825498415157),(23,63477573697288734476364013758879252556),(26,104465953792135),(27,139102516093015),(29,572025879535271984),(33,53174799121505360246841867837464788996),(34,1062182780246930390111800762393),(36,3800452665380647936007),(37,1475820599486753849348),(41,1153060608063275196),(45,8301791507181768187929),(48,1013422626637553797),(49,1139537163924217958),(52,9445746396616225120463),(54,1040432680938971271),(59,127008761372807),(60,343046002905460259561503988127787908309089),(61,1040449723772059783),(62,101167217688724),(64,8707894651365021622478),(69,3320778767723590533169),(70,1071983717256577174),(73,68010047306130619840536724),(77,9371981930071911170222),(78,7748727289405614060789395989651518),(80,140204444491991),(85,990910679572783251),(92,7859159753297432559769),(97,810733705035423879),(100,218254736023556),(105,423386197285609491),(107,1139547059529613432),(111,5152261942047423679680215075946630),(114,1819630179841384489),(115,1153061707440644268),(119,64382089111533783996244101),(121,117110136406169),(124,1697925787183579189),(128,1148544913673683120),(131,9224371956933029240979),(132,1540282755445891091),(133,1153061707440578750),(135,15436906617),(138,9445872500154771898583),(141,623988277361513036796581281932),(145,31133160660864922755940356),(146,1139547610292060348),(150,105015374389413),(152,26105864236),(154,1720444885033164879),(157,11363649242107861958661),(163,1697926886628008030),(165,940931148534558578333876600892),(167,15790975927630359339028),(169,119996218165268932454457362),(175,1139537714687484116),(181,125906699231284),(186,37478951172067865758367772),(189,102770058275970783923052564),(196,6247705145132758223095811149037572),(197,11363685274753373192237),(198,8121065517),(199,13023856208741721776148),(201,140753461969069),(202,136904701681833),(203,76472970819351584565772492),(204,68727597416501),(208,1387141674538803220),(209,9408970011955728621740),(210,12819341489),(211,101167217893526),(213,136904701681761),(214,14020966716627682312237),(217,126038965866607537734197269),(219,954848886466486293),(223,1153061709319610525),(225,7674624745370176069774),(227,139646366130229),(229,1148544913740849359),(230,2324523968508660645906),(239,1022608294704956338390071697430),(242,140204712624301),(244,1842001386330562566),(245,69825498357789),(250,16711868569),(252,9445881502405955821775),(253,123703179010133),(259,968378385436033159),(266,140204712632477),(267,140751448563901),(268,136903425425432),(270,1071983720075542734),(272,1711436584051941421),(275,139104932765849),(276,16980295765),(278,563016479982411861),(279,140203236532443),(280,17181909173),(284,21475860539),(289,175924880678941),(294,14611532850166615474222),(295,103915996954781),(296,140203236565127),(297,1153060607593136285),(298,1711436584052219964),(300,55617266225352479594938429),(302,423386197285642265),(303,138551150149807),(305,9408969982263881269300),(306,140204444541154),(310,140754602934444),(315,15504023604),(316,69827377766492),(317,1121512867796861012),(318,1711436584253612092),(321,11806479206610792710192),(327,8117540287063461625989),(331,16711950489),(335,69827377766453),(337,1139536058171293783),(338,1139536064413335652),(339,77077507502626044578029774),(340,69827377684540),(341,224306412503116),(343,9371959417022582866041),(346,114860497212376374477234253),(347,193520556818509),(348,114860939934234693262360653),(351,3547445),(352,563003285574426649),(357,140753461944496),(358,9408852906269715611783),(359,1139540463198052540),(360,93394205601235258371964972),(363,8301998720048258031644),(365,564565342234699856540326887572),(367,1139547610426417320),(368,68629144009654251201440942259461283910),(369,1265581320789745743),(370,1148554809680838753),(371,12544348973407935283220),(372,963853893275656326),(373,101167217819798),(375,15090697708021584437268),(380,1585335794821341201),(381,12988021090698809409552),(386,14093884498192760496175),(388,69827176439900),(389,1531274456545263635),(390,563016477431971876),(391,1445725305884565583),(394,954848891298914397),(395,1148544913942167758),(397,85838345315539249942134796),(400,69827377766485),(401,28412966764657727714304022),(402,4686036004055584063548),(405,1585335794821365789),(407,1035946126090641542),(412,1148542163887702188),(413,7859258839086304116829),(414,7708187255893969360901993266790460),(416,846835615479039309905115316249),(417,140204712960188),(418,4612231013362102345748),(419,4095636594410358423596),(421,1711436586065690677),(423,4686035998008136097852),(424,1031428780621996185),(425,69521425955105635693084806),(427,9445746396066402181280),(428,423386195406520339),(429,631424986680919950936589779111),(438,2213847999418284015624),(440,69827377684533),(442,127008962420909),(443,1824004580007124998),(445,9298113844446847803421),(449,9335065933273479381197),(452,6641530511650326749316),(457,99516071198868),(465,4686035998007800537108),(468,1139529467276009619),(469,1139536064412590180),(470,76774611528025536050003993),(474,9445746394417000456352),(476,69827377725500),(477,126035128835757662777286697),(480,140204712829133),(483,9445872513899338244253),(488,193520556802139),(492,14093884496543895789647),(494,1387155418434150425),(495,188022595969049),(496,7748194943148349920961368431214636),(505,1711436585125716019),(508,127008962699471),(509,628941248031101359237451366550),(520,16711950549),(522,9445746394417134690464),(536,1013430327178879126),(538,1261037035473543173),(544,1441321209106374676),(556,1589824000480419869),(560,136903627808952),(561,139104932782233),(565,175930383654953),(571,4612122919274128515092),(573,140203236565167),(575,99517547618454),(580,1153052362330087569),(581,15301664809),(582,77380661416341023655182433),(589,1927607717301207090),(599,1157562007659970644),(602,8523427206229543993549),(608,1711436585125765173),(610,122060220833945),(623,66522131382280),(625,17114833127),(628,1031444175731146949),(630,136347965382681),(632,1261030437598470149),(633,21476384895),(639,572025880273715260),(640,1148555359906676908),(643,56826586148181901351099326660969087020),(645,140204444491992),(648,1121523312956350597),(651,213856219611140),(652,140204712845519),(653,218254266122244),(654,16711614588),(656,222652312633348),(657,224851335888900),(658,1585320401457291293),(659,15385147558008749203476),(660,8412530502476195242009),(661,118209849376915),(662,1711498158918287452),(663,16711950520),(664,103915929854108),(667,1121518367771648213),(670,3449113),(672,3514649),(673,3547417),(676,3514653),(677,3547421),(678,125906229338245),(679,3547423),(681,3219749),(682,3252517),(684,216057927548972),(686,217707194990636),(687,1153061709319749852),(688,222105241501740),(692,222657145061452),(694,2213848007114865426452),(695,4612100396326377136148),(697,1031448573710205077),(698,140204712902876),(699,1153060607526371541),(704,3547457),(705,968375086901149849),(707,3318085),(708,3318097),(709,1144040764491153529),(710,1878068121400131634),(712,217709342736460),(713,15301812265),(714,762589200042650530362150666244),(715,762589200042650530363560067078),(717,405368501919383568),(720,136901345706132),(721,1153061709319626942),(724,139103322218702),(725,3449175),(726,3514711),(729,7969822190145161552008),(734,1148519071996018838),(736,4021840609816753848364),(741,4612122914323775692825),(742,8523817020),(743,69827108970525),(755,3579091736498750930966),(758,136903493353625),(760,137454121820307),(761,8120664112),(783,810733705034899477),(801,76169374120719644240347284),(844,1720444885033271358),(845,1062190940680720776838831611925),(846,4021840617514677665836),(849,1540284404713701401),(852,3383639),(853,3416445),(854,4612235510914550038588),(855,4686036004055785652309),(856,130857387319462),(858,9445872506201682968733),(863,99516071190662),(864,3383679),(866,572025877991956509),(869,1148557009912430812),(871,136903761535060),(872,119305065365528),(873,119305065463832),(874,69827109249049),(877,140204712886460),(878,3579091739247999860758),(879,4686036005155297280085),(881,119307280056406),(882,3416405),(884,3514721),(885,436900847075950640),(886,65289853400915678338285701),(887,3449173),(890,1153061709319864508),(891,3137857),(894,1445688469291827220),(897,117108257234996),(899,1153060608197492924),(900,2891897),(901,3320765255823988736044),(902,1139511872942481555),(905,21476401329),(907,121510330744989),(908,117657945956485),(909,101715093651496),(911,3416373),(912,1153060606586618013),(913,8449599696438547349637),(916,17114325164),(925,139103053660317),(926,1531270607113969684),(927,10268893316),(929,8781713153955353460868),(931,117107988676660),(932,65288783381671362859958405),(933,17249017980),(934,193522570109020),(937,16980582616),(939,21475876912),(941,118207634522244),(943,140204712976574),(944,139100905971886),(945,563000536660877337),(946,101167217803412),(947,12618144956902162448454),(948,16711876777),(949,4686022487209388245054),(954,1531305793096949828),(955,1139511872942481541),(957,10330568516986596392967),(958,62870636653085369849487502),(959,436900847075967036),(960,140754200223957),(962,16980582584),(963,1148556458747240655),(964,140204578291884),(965,4686035998007800537158),(969,563003285439946777),(970,114860497212360430753120276),(973,16711622708),(974,17181909044),(976,103366442524836),(980,175925887311889),(981,15385147560759206117436),(982,141303955308668),(983,15385147574503101579341),(986,139103590695076),(988,85772108210197),(989,828761849185280148),(990,11363577184513824161817),(991,136901815607460),(992,136901949825174),(993,9445872502354264948909),(996,65288783476258500376731781),(997,153937466564628),(998,1265559329550417942),(1003,15436029993),(1006,140202833862860),(1008,1144015472569794708),(1010,131403989008559),(1011,9445881522745175900341),(1012,69826371133488),(1013,9335183005970720981142),(1015,1148543811208814740),(1016,1711437685778513980),(1017,136901949825159),(1018,1139534415213011092),(1020,210015244755031),(1021,8120680496),(1022,8523817008),(1023,1153061707239112876),(1024,16912711741),(1026,1720444885033214014),(1030,4686035998008270356542),(1031,572010485097603134),(1032,9445881522749269713084),(1033,572025877991931929),(1034,140203236565158),(1035,153937332346899),(1037,1823973793681547270),(1038,1788082989398564889),(1039,208915598639163),(1040,14429642884),(1041,1720444882952527919),(1044,66522131365896),(1047,210015244501051),(1048,14094897809210108289103),(1049,108312969494662),(1052,21475221521),(1053,140204712927439),(1055,140204712902837),(1056,222105241526313),(1057,15503999151),(1058,140204712566957),(1059,572024229194088508),(1060,1711471770773463132),(1061,1148548762098712766),(1062,8707894643667500302468),(1064,945824576877196547209141010476),(1068,15436906537),(1070,139104932782293),(1072,140204444410069),(1073,1121517267924459668),(1074,1585335794821480533),(1075,1585335794821480477),(1076,3579091739247865643028),(1079,7859141737249454276765),(1084,3407993),(1085,123709890928846),(1087,123709689569486),(1088,1153060609606852828),(1091,85837127740363342447091732),(1092,436899747228958742),(1094,69521204589670402033369222),(1096,37782510954696409709248534),(1099,193520556761168),(1100,129757876101284),(1101,17114800312),(1102,129757876101316),(1103,972895731307823254),(1107,572025880273862718),(1108,1126026915805282482),(1109,990910679573217413),(1116,1153061709118496990),(1117,175930249560117),(1118,1139534415213011140),(1124,1121518367436087431),(1125,16711950552),(1126,16711950551),(1128,139104127328388),(1132,9445804952206936891567),(1139,1441253047774920764),(1140,1153061706299728048),(1144,140204712960220),(1149,16711852185),(1154,140203236311206),(1155,140754200305877),(1158,1121513417351659677),(1160,1153061709319880876),(1162,563017030140936221),(1163,140204713124021),(1164,680077632620142612),(1167,66522131382292),(1169,139103724937380),(1171,14093884498193632993367),(1174,17181909161),(1177,21475876924),(1179,116561924366501),(1180,1153060607593250989),(1181,139103322087600),(1182,126459139006505),(1184,1126026365982359730),(1185,1139534415213011077),(1189,1153060607593193645),(1191,1026904286044692504),(1193,15436030053),(1197,16980582569),(1198,68727597342768),(1200,1387177408666705956),(1201,2140043011473245519876),(1202,68727597301805),(1203,1842020078028251140),(1205,222109872152620),(1207,116561924366473),(1209,1261055727171215367),(1211,124807321944214),(1215,99516943638678),(1219,140203236565190),(1220,1783494178157273166),(1223,26575626284),(1224,6896266878942124191754822730432516),(1225,84122774159492),(1230,1387176309222187044),(1237,99516339626118),(1238,6678405983748827086872),(1244,127008761045158),(1258,1950091627557322772),(1259,1153060607593504956),(1263,16711622680),(1266,139104127500494),(1270,1071983718196306105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90400282a90cd9 0x196c00188cb0cfe 0x18fc20d826505be 0xe0ca81ab000e) (w 0x1a1c002c3071025 0x4240a940078cde 0xe61f981dc8043 0x16e201fc3690a15)) (q (w 0x9041cc88650776 0x27b4246407f87ae 0x4661e28862811f 0x1ea2095c5290c7d) (w 0x19420a9c0990dfa 0x14bc329401b8036 0x16c275800682f3 0x6c32d864f0ca2))) (q (q (w 0x8c414b81790422 0x194c0018515120e 0x18042328488800f 0x54c225844d05a2) (w 0x1c09c83ad03c2 0x18d4328805b09d6 0x6c04c865b0482 0x18fc48382970c9e)) (q (w 0x84432985150462 0x1e32988cd02f2 0x12ac00386d31195 0x11c403c40078ca6) (w 0x1e611a802c80b7 0x21a42008499031d 0x182c04c838b07b6 0x138c32e86550c6a)))) (q (q (q (w 0x24b4258835f0c9e 0x8c431f84b30426 0x18820a9c0070006 0x1e4029417983d6) (w 0x54c0bc82531086 0x1c32d84e30cba 0x196a029c2310c7e 0x84c118801b8036)) (q (w 0x193a029c4b300a6 0x1c328835f0f26 0x8c431f80530962 0x54e25982130c16) (w 0x181c309807f0da1 0x18fc00380030956 0x84c258892d0462 0x1fe0a980530966))) (q (q (w 0x64c14c82f50bcd 0x11b41728729011e 0x54c06783d70966 0xa7c32e800700fe) (w 0x1c118863f00a6 0x73c05f82da80a7 0x23e0fa865080ff 0x220a9c7930255)) (q (w 0x14ac0e7851100f6 0x18fa03dc21102b6 0x1c03d8179853e 0x182c0a9863480f7) (w 0xc047865100f6 0x8340bc407b800e 0x1c328864f08c2 0x1d2c029407b80f6))))) (q (q (q (q (w 0x23a03dc07b011f 0x16a0a9c007053e 0x1fc486886f027e 0x1c1fe800306e6) (w 0x12dc0e780530a1e 0xe641844003841a 0x245431080030d9e 0x1ec00383d5067e)) (q (w 0x83425b808f097a 0x188a001c1530c7e 0x1bdc34c40079356 0xc32e405b9176) (w 0xcd2001c0530a12 0xa3a029c31106be 0x139a03dc2b30e2e 0xebc18988a903c6))) (q (q (w 0x140c2af407f8992 0x9240c584d8811f 0x5e6274833482a7 0x320c5c33b0c7d) (w 0x1aa408484ad019e 0x18fa006c4ad0baa 0xf6c0a340238046 0x51e13e814a8213)) (q (w 0x18fa006c3d70019 0xc041c140bf817e 0x1144274889c8297 0x11d446c84fa831f) (w 0x7240ce8506832b 0xe3c45d82850932 0x1aa42bf81dd0882 0x14e42a0871f0a4e)))) (q (q (q (w 0x18fa0d5c2410a76 0x9042b740b18162 0x78e3e0863e83b7 0x14ec0d5839d0a4d) (w 0xac41fa82a68357 0x74e0e9863e83cf 0x7ae25f838f0d59 0x11020a9c49902a5)) (q (w 0x6044ce41f78122 0x8f40c682850696 0x16942f787948303 0x6342a58112831b) (w 0x4fc31f4113874a 0x7be0f7863e827f 0x18fa0f6c1ed0c7d 0x7cc31f41f183e2))) (q (q (w 0x2ee05d863e83e7 0x18fa054c0a90c7d 0x2b431f40a5814a 0x2d605a863e815b) (w 0x18fa060c0c10c7d 0x82431f41438286 0x82e105863e8413 0x18fa0e7c1cf0c7d)) (q (w 0x51431f41d183a2 0x5260a4863e828b 0x18fa0a6c1d90299 0x1e8431f420d84ae) (w 0x8ce3df863e8463 0x18fa124c7770c7d 0x168431f424f849e 0x9863dd863e84af)))))) (q (q (q (q (q (w 0x18fa132c6430c7d 0x1f8431f428f8ec2 0xa563f3863e8523 0x18fa0d3c1a70c7d) (w 0x20fc31f42a78f92 0xb46422863e8563 0x18fa16dc86f0c7d 0x1afc31f42df8fe6)) (q (w 0x97e0ec825e85cb 0x18fa179c7650c7d 0x252c31f4309921a 0xcd623f863e863b) (w 0x14c219dc54d0c7d 0x1fac31f434b83b2 0xd864bf863e86ab 0x18fa1b4c1d90c3d))) (q (q (w 0x1c3431f436f935a 0xe0e3f7863e8703 0x18fa12cc2590c7d 0x7641c44385922e) (w 0x2e605c863e870f 0x18fa08dc1d90235 0x764061407d80fa 0xbae175863e8187)) (q (w 0x18fa1a8c3510c7d 0xe4c31f40f381e6 0x3be077863e8713 0x6a003c0070c7d) (w 0x37c31f401b83b2 0x7661ba863e81bf 0x4ea03fc07f0c7d 0x1ef209dc2890e7a)))) (q (q (q (w 0x3c144c3270932 0xc33240118022 0xb1c21643758cce 0x10fa163c4530926) (w 0x11e424e84a306b6 0xa8615083f70396 0xd6e1ba80150ce1 0x5e61ae831102f1)) (q (w 0x1c8a049c36b0125 0x14f401040b7816e 0x862bc857d0d52 0x8413f824312d5) (w 0xe441ea85690b22 0x206c1ac4021873e 0x25ac2ae89730a36 0x90c23584f104d6))) (q (q (w 0x8418782e304fe 0x2141ac402187aa 0x90e24a8914810b 0xe638f86ab0071) (w 0x22f2171c4bd07c1 0xb3e167894311a2 0x196a1acc2b70b21 0x9dc0954391802a)) (q (w 0xb5e16b862c8727 0x5ee38f86e502f5 0x2be05780a30011 0x113a1cfc3e9068d) (w 0x6cc3d542c38586 0x6ce1cc81db0482 0xb0a0edc1090959 0x5cc4b084c10272))))) (q (q (q (q (w 0x175c35585df057e 0x92c1d085268273 0x92e18982b282e7 0xb0e22a81490859) (w 0x7a2189c72909f5 0xd02177c2ef12e6 0x1434085434187be 0x1c2c17b81ba8217)) (q (w 0x8e4098819d0aca 0x257413f82b703d6 0x1002098c8970302 0x20ba15bc3cf071e) (w 0x1fc49142f787b6 0x6ce0d9887880ff 0x109c14381330511 0xa0a099c099084a))) (q (q (w 0x1b141c842838116 0xb6412081468513 0xeb63ba81f0828f 0xa1204fc09f0275) (w 0xda4306406780ce 0x11141ba413b836e 0x119c1f182e0836f 0x4d636086a9026a)) (q (w 0x18d2170c6d1096d 0xe641a2416b82d6 0xc541bd862e868b 0x19ac00a867686d3) (w 0x254023836c802b 0xdb64ad8634808f 0x1ff21bdc0990ad9 0x160419e43bb835e)))) (q (q (q (w 0x1ba42eb86ab0bbe 0x5c431a433d8bba 0x5160a2863482e3 0x74e05281d303dd) (w 0xf26327839b0c41 0x199a1e7c3d70cc1 0x13431a43df8432 0x1b60e7806c809b)) (q (w 0x18d2049c0b30125 0x1c4c16540b382da 0x6742ca416d89f6 0x160415f827f03ee) (w 0x247c2f985df0052 0x24411f84ad1052 0xdfc16982b283ef 0xdfe3cd878485a7))) (q (q (w 0xac437a85a305a5 0xac639486db0a0a 0x2042169c2770b25 0xd7c3b443e1898e) (w 0xadc42843e38c6a 0x24b431a42b79062 0x1e3a3800687cb 0x1b21adc06306b5)) (q (w 0x1e2c1c8406d8416 0xe8e1d1839087d3 0x3ba03dc0bd00f5 0xab425a40ef81e2) (w 0xab6432839081e3 0xe421f6c4770721 0x82c1a843f38582 0x39e28680e686a3))))))) (q (q (q (q (q (q (w 0xe4212cc24104b1 0x90401c422d845a 0xffe1ea869a8073 0x1a7209ac29b0269) (w 0xc4406f4187830e 0x4604b801081bf 0x18d204bc1cf0b79 0x70431a421b8436)) (q (w 0x4fe09f86348383 0x18d2108c2110c69 0x6f431a41c5838a 0x5960b28634837b) (w 0x18d2028c0510c69 0x50c31a404f809e 0x83e10786348287 0x18d2104c2090c69))) (q (q (w 0x55c31a415582aa 0x56e0ad863482af 0x18d20a0c1410c69 0x5a431a415982b2) (w 0x59e0b3863482d3 0x5420b7c16f0c69 0x5840a6415182c2 0x15e0b08056829b)) (q (w 0xf420b0c2410355 0x86c25b41ab871e 0x3dc0b8421b86ce 0x125c07c40f581ea) (w 0x2e207bc30d095a 0x12e205cc1cf0416 0x3e628a83630422 0x146c42081390499)))) (q (q (q (w 0x17142cb80870a42 0x9041778973086a 0x177c15f85430b02 0xf9209cc5d70d56) (w 0x9f419e424d8a2a 0x101416c85d70d56 0x264213ec5dd0dd2 0xaf4145429b8932)) (q (w 0x83c2c1428b864e 0x177c00789d4857b 0x8fc25681f71052 0x564004400f8122) (w 0x25dc10285f103ef 0xc2c29042ef8422 0x6f40be430b86ee 0x56c0b7430d8382))) (q (q (w 0x6fe28281be864f 0xa36229828d0859 0xc6038803100dd 0x1be2d9899301fd) (w 0x1832038c0cf0c15 0x27219ec619006e 0x8141018267094a 0x1aa40ad81df018e)) (q (w 0x134004409d8d82 0xdc32741df80de 0x774009813c86c7 0x156411d81c912c2) (w 0x50c07940138aa6 0x7760e281708393 0xc321b3c88d113d 0x83c15e816f03aa))))) (q (q (q (q (w 0x1be376806e86ef 0x7ce05a814303e5 0x23221c7c211096d 0x15dc18880dd07f6) (w 0x2f400443d18a1e 0xd9a05ec1190752 0x82c14841198622 0x80c096816e86cf)) (q (w 0x5540be412d840a 0x1ca40ea82050753 0x7040b843fb8b7a 0xbce0a282f28807) (w 0x2320d0c23b0341 0x2ca11dc46d02b6 0x6940b4412d825a 0x13c0ee440783fe))) (q (q (w 0xa743e6877a809f 0xb240ca41dd81a2 0x115c1f084e1051e 0x7e42484195898e) (w 0x4fc0b441f988e6 0x55e0ab89b8853b 0x10943da893b126d 0x2204115849d061a)) (q (w 0x9b2115c4510e0e 0x9c0a643e19272 0x124a0a6c7c3004f 0x9b4204c4550382) (w 0x10360a2842c84db 0xb361f882cd06a5 0xd4e27484530819 0x11b408081930345)))) (q (q (q (w 0x15600c80548203 0x123a0d1c2fd11d1 0xaca207c30108b6 0xd7420a8357076a) (w 0xed60a0842686af 0x104e02680510011 0x4fc11841d783ae 0x354052807c882b)) (q (w 0x1c6c15381de814b 0x2d40fb41df839e 0x1c6c052807d06c2 0x7de0a181ee816b) (w 0x8240ac80dd05d5 0x824106841481bb 0xb4414a82b0841b 0x9b214ac71b0a0a))) (q (q (w 0x149420283cb05ea 0xe2c10a862108b2 0x141414a88f10686 0x3ac0ef426d821e) (w 0xbcc05a80a501da 0x6cc32d40a5841e 0x29608780a504da 0x79c05ac1950565)) (q (w 0x1ffa075c5050a32 0x85c22c85250796 0xf1c16486210812 0x23c41a185190566) (w 0x79c08784c70a0a 0x6cc32d83910ca2 0x88c2e040ed821e 0x4440c282c5033a)))))) (q (q (q (q (q (w 0x152c18d827f050a 0x6341a286210b02 0x8d40aa8083049e 0x73c0b5840705e6) (w 0x43c0a289530412 0x3ac0c2c65b0732 0x3ae255837901da 0x3b407582290309)) (q (w 0x193c25580a506f2 0x99c0cc40a58ca6 0xb1c0d182b281d7 0x39a076c50d028a) (w 0x1944052801d803a 0x29632780a503f6 0x15720c2c4551099 0x334064804b1072))) (q (q (w 0xecc1f0404b902e 0x6fc10a82b307ea 0xe2064c5050a32 0x3da01cc1a10b82) (w 0x263c2e08555027a 0x1aac15f81810472 0x12b42ef85810bae 0x6ec17c8039012a)) (q (w 0x9fc0ce80130ace 0x6042ee86e90be6 0x16042eb86ab057e 0x4e12084ad0bbe) (w 0xa0a01cc13f0805 0x12941d640cd85b2 0x3de2168427050e 0x1b94355825505cd)))) (q (q (q (w 0x6940b3413d8732 0x57c478416783fa 0x56c35882bc82bf 0x656052846d0c16) (w 0x194a0ccc4e30cb5 0x2940ca81990f26 0x6661c88650832b 0x9cc209830d064d)) (q (w 0x83c04681ff01aa 0x236236815b0d62 0x66405287930c16 0x21fa0cac1950ca6) (w 0x22e424e81010396 0x676117850d07e2 0xc4c3ee81c1081d 0x56c21d849d09f2))) (q (q (w 0x2940ca850d08da 0x5f40e881ee832b 0x7640a281570ae6 0x101c11841578836) (w 0x14ac06e80090286 0x2940e7820902b6 0x68e0cc81a1832a 0xc1c11d80c71111)) (q (w 0x6541cc86510e36 0xba413041bb814a 0x7fc4828729007a 0x73c104815b0476) (w 0x68405281950376 0x2d201ec6530346 0x55a05ac50d1076 0x8bc40a80ed02ca))))) (q (q (q (q (w 0x177c2c0816c81db 0xc0408084ad0a1a 0x2d407687870566 0x294236822f0a1a) (w 0xf6327803d032a 0x9cc394830d0539 0x73c104815b03fe 0x1f5c3af865a816b)) (q (w 0x2574076c267007a 0x18541a8893c8203 0x55e01e82d3088e 0x21940d580cd0809) (w 0x1aac2bf85bf056a 0x14ec2a085430dca 0x17cc122898f103a 0xf4133826902ae))) (q (q (w 0x33607681010732 0x112433d82770cf1 0xf408080cd088e 0x3b60ce87d6819b) (w 0x760fd801d0ca1 0x196a066c7fb019a 0x138c342410182be 0x40601e84490202)) (q (w 0x15842c482b505f5 0x1aac3728399103e 0x1f5c01e41578e12 0x6e40d8815682bf) (w 0x55e35583990442 0x175a080c10102bd 0x33408084ad02ae 0x7600e8653007a)))) (q (q (q (w 0x4e201ec1b512c9 0x3362f981810362 0x136200ec01d0c9d 0x20c48f4101830e) (w 0x15d41d782b28273 0x9f20abc3c10a32 0x1ba412388670742 0x596310815f8bba)) (q (w 0xed20b6c2d50565 0x4c305418788aa 0x55c32d865312a6 0x212a0cac01d098a) (w 0x56c21d865b01d6 0x740ab819508da 0x6563a3807c81d7 0x36c00480c103ed))) (q (q (w 0x73c10480dd032a 0x7e2075c01d01d6 0x11cc27c84cf061a 0x14341ae819d059a) (w 0x3ae00e831101d6 0x55e00e81570cb5 0x20cc26683b1020d 0x115444e88990102)) (q (w 0x11ec20d82510672 0x7418885930542 0xac31087d701d6 0x3ac00e84c50c16) (w 0x1f5a083c65302ae 0x3ac305833f0726 0x194c083801d098a 0x41c07680ea820f)))))))) (q (q (q (q (q (q (q (w 0x182c046832e81d7 0x182c026837681db 0x13600e80ed02b2 0x1dc08784530101) (w 0xfdc1fa82b3003a 0xc34165408181d6 0x81c27b84f504e6 0xfd41598081094a)) (q (w 0x2060ac80eb07ee 0x3b63eb80f10b25 0xfdc1fa82b3003a 0x13602680f181d6) (w 0x2412009c9530025 0xf0432d801302b6 0xfdc1fa82b3069a 0x4e075804d003a))) (q (q (w 0xf0c03d80ab0011 0x196c01580810c42 0xfd415980130782 0x13400e80eb07ee) (w 0x2d4087401381e2 0xfdc1fa82b306a6 0x3b400e80eb0026 0xfdc1fa82b3003a)) (q (w 0x3ac1f8865301d6 0xddc29584128027 0x4c32e402b82b6 0x114420d8132809b) (w 0x5fc0ea83a880f7 0x1c2a040c201040a 0x8d411e872102da 0x66c11a823713ae)))) (q (q (q (w 0xdb432c40ab84a6 0x23c1fa89e481d7 0x462047c5190d96 0x226a061c3870186) (w 0xf8c33580ed8422 0x25aa078c6590732 0x3c2040c2670102 0x3ae075865b053e)) (q (w 0x79c1fb84e90915 0xc14f86570cba 0x193c29b805306be 0xe2c07583990cb2) (w 0x18ac055802c80a7 0x143c1cb838d0736 0xc1c5808f0d1a 0x14c345885d06ea))) (q (q (w 0x19aa016c6590006 0x1eb43c08669011e 0x1ed40138424811f 0x2f2013c881093a) (w 0x111401640ab87a2 0xd7c05540bd81d6 0x1e603c81248157 0xff432d80ab0cc6)) (q (w 0x14c32c808f09d6 0x30a047c0bd0716 0xc441af88631156 0x5f205ec0030157) (w 0xd2c24e84cb0f86 0x2f433181251102 0x2ac33440bd8a1e 0x1182055c003017a))))) (q (q (q (q (w 0x2ac23186690426 0x3ac047838b088a 0x23e016865900a6 0x9e2878451004d) (w 0x143c12981770caa 0xf24222865b0716 0x1964016808f063e 0x233432980eb00a6)) (q (w 0x14e4668652805b 0xb3c289811706ad 0xb432c408f8fea 0x45403482b2805b) (w 0x5e2034c5130296 0x1012055c3eb07de 0x15fc2df8401028e 0x14ec2a085430d56))) (q (q (w 0xedc0558068817b 0x144c115406986ba 0x4ba055c3bf011e 0x29c20940c3838a) (w 0xae107802a814f 0x3fc07e80a30825 0x3ae3c9865a8147 0x3a2078c7890a01)) (q (w 0x9041dc40bd817a 0x10b404d896e820f 0x70422a814102e2 0xdb432d409b82ee) (w 0xf8c3278793022b 0x1e143b1865a822f 0xf8c08b86610422 0x196a08bc60b119a)))) (q (q (q (w 0xd7c3a9865d053e 0x19fc083865a8233 0x23341af87530232 0x1e4c03c865a820f) (w 0x14c083865d0c9e 0x3ac32740538c16 0x3ae001885880f3 0xb432c811700a6)) (q (w 0x15c40b181e080a7 0x14ec0748621008a 0x8d409d864f02f6 0x107c43081250192) (w 0x116430807901da 0x14c02280eb01d9 0x194a016c02d0cb2 0x1964029802d0142))) (q (q (w 0xb632c81f50c16 0xc8a022c16101c5 0x85436d4053847e 0x2441d080bc80f3) (w 0x2f613589628143 0xcac03382bb0b35 0x1524374857b0636 0xe84050814f0a4e)) (q (w 0x24411f83cd07a6 0x276107809c80cf 0x56c10181d70259 0xf1403c40a1841e) (w 0x32606a841280f3 0x19206ac2c70309 0x64402e877d0062 0xc608e811b04be)))))) (q (q (q (q (q (w 0x11a02ec24b066d 0x34405e4047826e 0xe3a032c77f0dd6 0xb432840bd86e6) (w 0x41e1f2865881d7 0xbba08bc6590e96 0x80429084a10016 0xc32b400b8102)) (q (w 0xa141ec808a8103 0x16bc2d685810bf2 0x21c09185e70692 0x7ac25e8045012a) (w 0x9ac120834f073a 0x2a08cc3d500b6 0x46406380cb01a2 0x99c32c80810422))) (q (q (w 0x3ac08b83d500b6 0x1454070802d017a 0x14543298659020e 0x142432e8659020e) (w 0x1962005c659020e 0x226c32e405b8102 0x148418780e4820f 0x96c01340e58556)) (q (w 0x196428783c50d6a 0x11c032402788a2 0x8fc02980850042 0x9c310402187aa) (w 0x392013c00b0caa 0x32c068839d12ce 0x4641a781eb008e 0x9a032c3d50482)))) (q (q (q (w 0x2c010805b088a 0x2c032865b01d6 0x194a010c0eb00b6 0x196401080278822) (w 0x141c840218c9e 0x1ca2010c0eb0042 0x16e08584730326 0x219a010c0210cb9)) (q (w 0x24403381730b72 0x19e1e681ea80cb 0x153c09082390209 0x179c2d782dd0b02) (w 0x48c15585450d46 0x7a4000c39d0002 0x114448804700ce 0x188403c865b0482))) (q (q (w 0xf5c029804901a6 0x20400580e100e2 0x11632c802101d6 0x79439d84731221) (w 0x97431182150db6 0x14241fe80eb079e 0x8602286590042 0x34c44885230001)) (q (w 0x1941e780cf0092 0x196c1208067008e 0x2c1fe80450042 0x607586590102) (w 0x193c00080270cb1 0xdec00b853a8003 0x1c40ee84450f96 0x26418380e10cae))))) (q (q (q (q (w 0xc00083910482 0x182c32c800b01d6 0x193c32c88fb0003 0x5e109889a8017) (w 0xb432881c70721 0x194c32c80170016 0xa5c000400b8002 0x1a2a000c00b0cb2)) (q (w 0xdc312400b80c6 0x5540ff40178c5e 0x3e00780008043 0x1d9a016c05f0061) (w 0x63a018c4bd02a6 0x16a40a6404587f2 0x106c4918451113a 0x16a023c51307f2))) (q (q (w 0x126286831705fa 0x2029c4f3059d 0x12c074405b83b6 0x2641ee809f01c6) (w 0x23c055864f0caa 0x196c329800f0c42 0x177c15f85430b02 0x425685d70dca)) (q (w 0x30c49d404b80b6 0x65c289808f06ae 0x12c32e405f8622 0x12e32880010026) (w 0xcfc00dc01b0015 0x24ca025c0010096 0x12b42ef8581047a 0x12c00080130cba)))) (q (q (q (w 0x194a025c0010036 0x177c2c0810900a6 0x164a029c001095a 0x14c327800100f6) (w 0x1b942ef82bf0096 0x195c00084ad0bae 0x12c02680008097 0x6e000801b0cb6)) (q (w 0x4009805b0cb9 0x14e1c8864e8097 0x1e433b40638ca2 0x40078037002e) (w 0x3c00e8014801f 0x3e000804b00b6 0x26414d81890f79 0xc2c03a828a802b))) (q (q (w 0x15442ab85170b0e 0x17a00ac099002a 0x193c00bc35d00d2 0x52007c00f0ca6) (w 0x38c07480110052 0x150c15f86e50132 0x3c25685df0bae 0x3e00d80010886)) (q (w 0x3c328803700c5 0xd8c328400f8002 0x6c223800e8023 0x1942007c65b0002) (w 0x743354015809a 0x8e40c080428037 0xafc2a185810482 0x12b42eb86ab0bbe))))))) (q (q (q (q (q (q (w 0x1f2c04380950002 0x425685df0a86 0x17340004029801e 0x5400780438482) (w 0xa6000802900b7 0x33202dc05b0001 0x177c15f85810482 0x425685d70d56)) (q (w 0x182c02d8029001e 0xa61c8833c801f 0x1d2202dc3a7110d 0x83c051873f00a2) (w 0xeec193405f801e 0x83c050873f00a2 0x1972032c001001e 0x196032800f011a))) (q (q (w 0x3c07e80a701fd 0x1a61eb813080cf 0x3c03780c900cd 0x1aac374806880cf) (w 0x175c2ee8581057e 0x90400084ad0bbe 0xfec4bb818680d3 0x42c43d80b70e7e)) (q (w 0x172037c20f06d6 0xa3407a840b05fa 0x1ca40a081c10812 0x1434107806700de) (w 0x194c1b5810f0cba 0x4032800f00d2 0x5400080370cb6 0xdc32d83710002)))) (q (q (q (w 0x162a02ec6510002 0xabc1c886530366 0x19402e80a50cd6 0x17402983710002) (w 0x196025805d8ca2 0x1b8c329812900bd 0x17419f800f00ca 0x1962e7800080bf)) (q (w 0x4026805f0c42 0x3ec02b804d80ba 0x15e00780d906ca 0x15a02ec1db0029) (w 0x1841de80af005a 0xc0403286210252 0x194c21880470566 0x5400780d90096))) (q (q (w 0x106c03b83f9067e 0x13400087d70b26 0xb402e86e2805b 0xb6000833f001e) (w 0xbb417881c301e1 0x20544c382ff02ba 0x42023c46d062e 0x12e18f8001005a)) (q (w 0xd1a02bc02d0ca1 0x87414c82d50062 0x111c016882f0872 0x175c35585df057e) (w 0xf543eb841b0d52 0x1b044938465060a 0x196c02b84ad0baa 0xc602680010096))))) (q (q (q (q (w 0x18843008127008d 0x1974120815f0f52 0x160401687d70062 0x12c32d84ad0bbe) (w 0x164c007804d0002 0x196a007c04d0002 0x12432e804b0086 0xb400786530fae)) (q (w 0x42c98001009a 0x1b04017400f809a 0x17543d786530d52 0x7ec11684bd0bae) (w 0x193c32e84ad060e 0x13422380630ca2 0xb4000800f003a 0x3e06c83668003))) (q (q (w 0x196c016c31f0021 0x139c19981f0805f 0x20840d340318002 0xc414780010412) (w 0x103424e84a50526 0x40a284510f6a 0xb632d802d0cb6 0x4228807f0089)) (q (w 0xbc016865b0fae 0x5643a3402d8cb2 0xbe0b582f3080e 0xb4018c00106fd) (w 0x1c0c007402d8cb6 0x9dc3eb400f8002 0x69401a40438002 0x56410481690166)))) (q (q (q (w 0x82401740358002 0x1f5c00081cf028a 0xbe32c800104ee 0xaa2022c8fb0c15) (w 0x73c05f81ed046a 0x31c0f140478002 0xe8412182670dba 0x11c4008621108e)) (q (w 0x135408384bd07aa 0xbc3cd84610ca2 0xba016c001005a 0x3da013c02d004e) (w 0x437286ab0a5a 0xbe2438170805b 0x10cc13781cd0935 0x1b7c04483ff048a))) (q (q (w 0xe8c1a783e9101a 0x418384bd07aa 0x12600081ee808f 0x2fa025c00103d9) (w 0x4056404d8002 0x17600080c080af 0x52202fc001039d 0x411840618002)) (q (w 0x196000823280c7 0x922033c00103c5 0x412740698002 0x1c6000825680df) (w 0x98203ac0010f39 0x413240778002 0x1ee000828e80f3 0x73203fc00104c5)))))) (q (q (q (q (q (w 0x40ba40818002 0x21e000812a810b 0xb7a044c00105b5 0x4011408d8002) (w 0x23e00083088047 0xcea048c0010639 0x41aa40958002 0x27e00082908133)) (q (w 0xcd2050c00106dd 0x41c040a38002 0x29e0008382814b 0x62a055c0010709) (w 0x403e40ad8002 0x2be000874680fb 0xbaa059c00104ed 0x407940b78002))) (q (q (w 0x3060008388817f 0x1a061c00101dd 0x406f40078002 0x2a600080a88193) (w 0x82a065c00105c9 0x43cd40cd8002 0x2c600080b081a3 0x2ea069c0010e05)) (q (w 0x416140bb8002 0x38e000814481bf 0x50a036c00100d9 0x404b40e58002) (w 0x3a60008208812f 0x74a075c001027d 0x40b540ef8002 0x3ce00082f281e3)))) (q (q (q (w 0x7ca05cc0010171 0x410640f58002 0xe6000803881ef 0x37207dc0010819) (w 0x40e440dd8002 0x600080b481fb 0xb205ac4470d21 0xb625e86ab1092)) (q (w 0x2f205dc0bb0011 0xa5c32c40ff804e 0x6c33341058c16 0x3e410d8610820f) (w 0x185c00e861a8213 0x183401a80ca8217 0x3cc07880e3004e 0x554203411781d2))) (q (q (w 0x38c02f865b00f6 0x239a08cc0f101d2 0x247c2ef80c70b02 0x3c411a805f095a) (w 0x46e07480f30106 0x38c04a80ef0011 0xee408540ef81d2 0x3bc0788235004e)) (q (w 0x9e430d411d81ba 0xe9408e889b0212 0x3cc06e80ef0142 0x28608c811701d2) (w 0xe8c01a80ef0215 0x9c25581fb0ca6 0x3cc04180f101c6 0x3ba084c65101d2))))) (q (q (q (q (w 0x3c40718617006a 0x3bc12680bc823b 0x284084811d006a 0x3c40718027022e) (w 0x19ac18a82788143 0x199c07c889b0cc2 0x1c08680270236 0x3a407980e3006a)) (q (w 0x4d408040bd81e2 0xe542eb85d50d56 0x13fc25685f3074e 0x197c20f801b097a) (w 0x6e05980270cca 0x99c36e80c700cd 0xc541ea880d0486 0x93444d86610cd6))) (q (q (w 0x2f432f801b0cce 0x9c01a8007021a 0x8d407480f301c6 0x1e050811901e2) (w 0xa0200dc11b0141 0xdf408f81030116 0x219408882d90576 0x15ec2dc854b0656)) (q (w 0xe6409e8113031a 0x20c11a867d0c5a 0x6c08c800701e6 0x38c203815500de) (w 0xd6078805f01d2 0x9400c802f01f5 0x89403380db018a 0x1d444d809b02fa)))) (q (q (q (w 0x101c0aa806f006a 0x38c059805f004e 0x38407480f301e2 0x16430140198142) (w 0x2084027827105c6 0x5f410f82250402 0xca4143805b01be 0x17ac2fa854b0dde)) (q (w 0x1fc40168113031a 0x1a240798083046a 0x1bc31683a50166 0x3a4071840702aa) (w 0x152012c0f100be 0x39c20480390606 0x3e401286910a1a 0x3a407980dd0032))) (q (q (w 0x1c05080e10232 0xb0433e40198036 0x38407f40258ce6 0x1c00d8019004a) (w 0x1962003c1190142 0x1e003824d0036 0x21200cc0270c9d 0x6e1ed82f70a4a)) (q (w 0x14f4374881d06b1 0x1fa42be857f08ce 0x9c440783db0eae 0x19640218006804b) (w 0x186c1908610805b 0x34400c889b03ea 0xb4018865b005a 0xb4068851c805f))))))))) (q (q (q (q (q (q (w 0x642e586528063 0xd60038031005e 0x19ec33f84670075 0x194a01cc3991312) (w 0x1ba440e80390e9a 0x1d5c2be857f0a7a 0x226c01a865d04e2 0x6401680d10166)) (q (w 0x23340188007005e 0x111c06b4019805a 0x2cc013865b06b6 0xf7a017c019000e) (w 0x1ba41568665088e 0x2cc01387f90bf2 0x194c32883d7000e 0x2d434640318032))) (q (q (w 0x29a01ac0070166 0x42c1f680350106 0x9c0178031020e 0x64328865307ae) (w 0x8d406388908063 0x21a4041804b00fa 0x8641c883070732 0x194c1eb803101a2)) (q (w 0x64328805f004e 0x33412c82a88063 0x17c013860d020e 0x12a01ac0190ca2) (w 0xaa416b82350162 0x33402f80270512 0x194401a81fb0c2e 0x35201cc0310032)))) (q (q (q (w 0x25c03080630322 0x1cfc01c86910a1a 0x7ec30b8095019a 0x1944013802f006a) (w 0xc2017c0310032 0xbe01784ab020a 0xd02018c01d0cb1 0x17dc1ce85430b56)) (q (w 0x2014330876b0bf6 0x12cc2578515097a 0x9c332865f07ce 0x34401780190166) (w 0x9201ac271005a 0x12cc28a866d0b96 0x1c01780b30ce2 0x6401a819901a2))) (q (q (w 0xd40cc8005005a 0x9ea002c02f0032 0x19da003c0d1004e 0x19fa012c0d11136) (w 0xfcc44d80d10a5e 0x64012802f01a2 0x160168005000e 0x1ab404182350095)) (q (w 0x17c1ea83a30732 0xe640234007897a 0x17407280488033 0x2402b807c804b) (w 0x3a406e80251042 0x3c30b8087004f 0x13ac02f81db0cce 0x76c339400f800a))))) (q (q (q (q (w 0x17c013400f801e 0x3e0078652804f 0x6a015c02b021d 0x1d5c49988230306) (w 0x1b042ef858110ca 0x12b42ee86e90baa 0x22007c00f07b6 0x194a00dc0a500d2)) (q (w 0x2ea007c659001e 0x3943ad402d8152 0x3740168071013e 0x1944275800f0422) (w 0xbe1b48278805b 0x196a01ac9150c41 0x3c1088461005e 0xdb43298651005a))) (q (q (w 0x14245402d801e 0xb40018657005f 0x110c151400f801e 0x39439f402d800a) (w 0x56c06582030092 0xb4005803980da 0xcfc014820f00be 0x28c03d400b8cb6)) (q (w 0x199c07e80b90e7e 0x196c1c8800b0c2e 0x1432a400b801e 0x28a016c4430053) (w 0x17c07e80890e7e 0x1e40ff403b841e 0x10e315805f02b6 0x245426a80d30076)))) (q (q (q (w 0xee10784bd07aa 0xf5433287090559 0x16dc156864e808f 0xec1ea8047013a) (w 0x302016c02d0c16 0xee07e873f01a6 0x11a422680810b19 0x203436e80730b72)) (q (w 0xe8c15686df0d5e 0xec33383070732 0x185c25e83d50832 0x1a2201dc0050d06) (w 0x83c02f803b0072 0x3c005802d0c2e 0x454005c00f09da 0x182c10885ec805b))) (q (q (w 0x2b422587428073 0x99c01983250192 0x5543f281ff02de 0x6f411a834f013e) (w 0x13ac01280890096 0x141ea804d01c2 0xf5401a821100be 0x2c0078039097a)) (q (w 0x643314039805a 0x193a00cc0050d02 0xe40078211000e 0x1962005c00b005a) (w 0xb6007865b006e 0xcfc32d84490549 0xe4401686670016 0xada016c005001e)))))) (q (q (q (q (q (w 0x17543608305007a 0x12f42ee86e90572 0xf5425685d70d56 0xb40058659001e) (w 0xe603b8150805b 0xb432d82270c15 0x1dc38c81508077 0x13ac038803d813e)) (q (w 0x34402f80e1067e 0x8d40324047800a 0x99c25d8151108e 0xcc404684a90122) (w 0x12c402e80af065a 0xf54287805f008e 0x196c0028003083a 0xb4005800f0076))) (q (q (w 0x116022802c8077 0xd625e83d50069 0xd4026803d011d 0x114070805f01a2) (w 0x2c007833f09d6 0xd6002803b005a 0x640688007036d 0x662558003001e)) (q (w 0x6410c89df000d 0xb4005800f00a6 0xeac3424007806a 0x194a005c0050d06) (w 0x140154007800e 0x182c01484490ca2 0x660828006801f 0x56c4a0400f801e)))) (q (q (q (w 0xc6406d852b0132 0x37407b80230012 0x8e002805f01d2 0x9c405b87b91231) (w 0x8c0ad801b046a 0x43c32780e901ba 0x1c224865b002e 0x1400780e10052)) (q (w 0x6b41cf8698801f 0x1ff4453819f0472 0x177c2c084bd04e2 0x175436085d70d56) (w 0xa40078443095a 0x6bc193400f8ca2 0x31c26f87fb0082 0x56c0ff82670406))) (q (q (w 0x196200bc05f01d2 0x3c0038651119a 0x6e107860a801f 0xaa2011c0930c9d) (w 0x34c32d8043048e 0x1c0fd8023006e 0x182c00381fb0c9e 0x3c014801b0886)) (q (w 0x1b5400740198032 0xa422486590032 0xe4024400f8cb2 0x145403a4019800a) (w 0x59a003c007001e 0x4c30d400f81ca 0x17c200dc0070c1e 0x26057800900fe))))) (q (q (q (q (w 0x182c069873f00f9 0x8e074805f004a 0x8c014c01d0b15 0xae0038005085e) (w 0x2e01384430015 0x3a402f82750041 0x14003858a8043 0x31c09c8078804f)) (q (w 0x240ac820303fe 0x135401380210112 0x10bc20e80250016 0x1401580e900be) (w 0x14003842f0052 0x3ac0b380628017 0x80c0ff80330e52 0x94044800902b2))) (q (q (w 0x2601080e900be 0x72005c00b0cb1 0x86003868d0046 0x1cfc028800f01e9) (w 0x56c10181ff0c16 0x3e074805f0042 0x107434680090039 0x3c00b8005000e)) (q (w 0x434840098016 0x2c00480070d12 0x26003865c8003 0x1124000c00101da) (w 0x6c30b400b8cb2 0x1f406c8650801f 0x3e00780d3019a 0x6a4300812700d5)))) (q (q (q (w 0x6bc0dc81650112 0x2e411a84ad0be6 0x34c0668019003e 0x196c00080bf00be) (w 0x30c0078653006e 0x1ca40ff807d0032 0x2432780d300ee 0x196400080cd00be)) (q (w 0x3c4a78616801f 0xb82007c0050002 0x3e00784ab01a2 0x200bc4490d21) (w 0x3c08280050b26 0x33c1eb8890801f 0x6438c807c8037 0x3432d4019809a))) (q (q (w 0x3c0098011002a 0x3600386530012 0x4068805f0031 0x20041d0801a8023) (w 0x2ac32d80110c42 0x3432c8087067e 0x2400780e10ca6 0x2a006c0050002)) (q (w 0x240068655007e 0x2618f864f000a 0x1c00080170d0d 0x160048031000a) (w 0xc32b802f0001 0xa 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h52 h58 h59 h64 h79 h91 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3969 u36 36) u79 79) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u91 Z1390 91) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3906 u36 36) u100 100)⟩,⟨Z455,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u120 Z2887 120),Z4141⟩,⟨Z617,(R u120 Z2051 120),(R Z3263 u123 123),Z617⟩,⟨(R u21 Z1077 21),(R u101 Z2307 101),Z3619,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1458 21),(R u52 Z2553 52),(R (R Z3949 u36 36) u100 100)⟩,⟨Z481,Z1808,(R u121 Z2941 121),Z481⟩,⟨(R (R u15 Z746 15) u16 16),Z2135,Z3325,(R (R u15 Z746 15) u16 16)⟩,⟨(R u21 Z1144 21),Z2345,Z3710,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,(R u32 Z1513 32),(R Z2646 u123 123),Z4039⟩,⟨Z505,(R u37 Z1912 37),(R u57 Z3112 57),Z505⟩,⟨Z922,Z2188,Z3437,Z922⟩,⟨(R u120 Z1221 120),Z2372,Z3810,(R u120 Z1221 120)⟩⟩,⟨⟨Z291,(R Z1549 u96 96),Z2799,Z4115⟩,⟨Z565,(R u37 Z1971 37),(R Z3205 u122 122),Z565⟩,⟨Z989,Z2253,Z3524,Z989⟩,⟨(R (R Z1314 u28 28) u58 58),(R u15 Z2398 15),Z3866,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1422 91),Z2474,Z3923⟩,⟨Z463,Z1732,(R u120 (R Z2906 u116 116) 120),Z4151⟩,⟨(R (R Z665 u69 69) u79 79),(R u57 Z2070 57),(R u120 Z3295 120),(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1081 21),Z2325,Z3645,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1481 85),(R (R Z2591 u116 116) u122 122),Z3953⟩,⟨Z491,(R u37 Z1875 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z491⟩,⟨Z816,(R (R Z2143 u44 44) u58 58),Z3333,Z816⟩,⟨(R u85 Z1167 85),Z2354,Z3718,(R u85 Z1167 85)⟩⟩,⟨⟨Z158,Z1518,(R u52 Z2662 52),Z4047⟩,⟨(R u15 Z513 15),(R u101 Z1933 101),(R u121 Z3137 121),(R u15 Z513 15)⟩,⟨Z927,(R (R Z2195 u44 44) u59 59),Z3456,Z927⟩,⟨(R u57 Z1242 57),Z2380,Z3823,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z374 u16 16),(R u32 (R u15 Z1556 15) 32),Z2824,Z4122⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1986 101),(R Z3210 u122 122),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R Z1037 u116 116),Z2261,Z3557,(R Z1037 u116 116)⟩,⟨Z1331,(R u15 Z2402 15),Z3875,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1429 91),Z2484,Z3931⟩,⟨Z471,Z1757,(R u120 (R Z2910 u116 116) 120),Z4166⟩,⟨(R Z694 u16 16),(R u121 Z2093 121),Z3302,(R Z694 u16 16)⟩,⟨(R u85 Z1104 85),Z2333,Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1493 85),(R u52 Z2600 52),Z3960⟩,⟨Z497,(R u101 Z1895 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z497⟩,⟨(R (R Z827 u79 79) u96 96),Z2156,Z3351,(R (R Z827 u79 79) u96 96)⟩,⟨(R u32 Z1187 32),Z2362,Z3742,(R u32 Z1187 32)⟩⟩,⟨⟨Z181,Z1533,(R u120 Z2790 120),(R (R Z4104 u36 36) u100 100)⟩,⟨Z521,(R u101 Z1938 101),(R u121 Z3150 121),Z521⟩,⟨(R Z932 u81 81),Z2214,Z3488,(R Z932 u81 81)⟩,⟨(R u121 Z1268 121),(R u15 Z2386 15),Z3840,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,(R u32 (R u15 Z1563 15) 32),(R u120 Z2839 120),Z4126⟩,⟨Z599,(R u101 Z1997 101),(R (R Z3234 u59 59) u64 64),Z599⟩,⟨(R Z1041 u116 116),(R Z2270 u100 100),Z3569,(R Z1041 u116 116)⟩,⟨(R Z1339 u122 122),Z2414,Z3880,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1436,(R u57 Z2490 57),Z3938⟩,⟨Z475,Z1765,(R u57 Z2928 57),Z475⟩,⟨Z718,(R u121 Z2106 121),Z3318,Z718⟩,⟨(R u85 Z1111 85),Z2341,Z3680,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1504 32),(R (R Z2641 u116 116) u123 123),Z4024⟩,⟨Z501,(R u37 Z1908 37),(R (R Z3104 u116 116) u122 122),Z501⟩,⟨Z898,(R Z2167 u122 122),Z3432,Z898⟩,⟨(R u32 Z1199 32),Z2368,Z3759,(R u32 Z1199 32)⟩⟩,⟨⟨Z261,Z1545,(R u120 Z2794 120),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u91 Z548 91),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),(R u91 Z548 91)⟩,⟨(R u91 Z970 91),(R Z2221 u123 123),Z3517,(R u91 Z970 91)⟩,⟨Z1288,Z2390,Z3860,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1608 32),Z2849,Z4133⟩,⟨Z612,Z2026,(R Z3258 u123 123),Z612⟩,⟨(R u85 Z1062 85),(R Z2275 u100 100),Z3614,(R u85 Z1062 85)⟩,⟨(R u91 Z1375 91),(R Z2430 u79 79),Z3885,(R u91 Z1375 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u91 Z1391 91) u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3915⟩,⟨Z459,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u120 Z2888 120),Z4145⟩,⟨(R u15 Z621 15),(R u120 Z2057 120),Z3291,(R u15 Z621 15)⟩,⟨(R u21 Z1078 21),(R u101 Z2313 101),Z3620,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1461 21),Z2586,Z3950⟩,⟨Z486,Z1811,(R u121 Z2942 121),Z486⟩,⟨(R (R u15 Z747 15) u16 16),(R (R Z2138 u44 44) u58 58),Z3327,(R (R u15 Z747 15) u16 16)⟩,⟨(R u85 Z1156 85),Z2346,Z3713,(R u85 Z1156 85)⟩⟩,⟨⟨Z146,(R u32 Z1514 32),(R u52 Z2649 52),Z4040⟩,⟨Z506,(R u37 Z1913 37),(R u57 Z3117 57),Z506⟩,⟨Z923,(R (R Z2191 u44 44) u59 59),Z3439,Z923⟩,⟨(R u120 Z1224 120),Z2373,Z3816,(R u120 Z1224 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1550 u96 96),(R Z2804 u117 117),Z4116⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1974 37),(R Z3206 u122 122),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u52 Z1005 52),Z2255,Z3525,(R u52 Z1005 52)⟩,⟨Z1319,Z2399,Z3868,Z1319⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1423 91),Z2476,(R (R Z3928 u36 36) u100 100)⟩,⟨Z465,(R (R Z1735 u33 33) u36 36),(R u120 (R Z2907 u116 116) 120),Z4152⟩,⟨(R (R Z670 u69 69) u79 79),(R u57 Z2074 57),Z3296,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),Z2329,Z3651,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1482 85),(R Z2592 u122 122),Z3954⟩,⟨Z492,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,Z492⟩,⟨Z818,Z2144,Z3337,Z818⟩,⟨(R u85 Z1168 85),Z2356,Z3719,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1519,Z2753,Z4048⟩,⟨Z516,(R u101 Z1934 101),(R u121 Z3138 121),Z516⟩,⟨Z929,Z2198,Z3458,Z929⟩,⟨(R u57 Z1245 57),Z2382,Z3825,(R u57 Z1245 57)⟩⟩,⟨⟨Z400,(R u32 Z1557 32),(R (R Z2829 u53 53) u56 56),Z4123⟩,⟨Z592,(R u101 Z1987 101),Z3211,Z592⟩,⟨(R Z1038 u116 116),Z2262,Z3563,(R Z1038 u116 116)⟩,⟨(R Z1336 u122 122),Z2409,Z3876,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1430 91),Z2485,Z3932⟩,⟨Z472,Z1758,(R u120 (R Z2911 u116 116) 120),Z4167⟩,⟨(R Z697 u16 16),(R u121 Z2096 121),(R u120 Z3304 120),(R Z697 u16 16)⟩,⟨(R u85 Z1106 85),Z2335,Z3666,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,Z2606,Z4017⟩,⟨Z498,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3100 u116 116) u122 122) u123 123),Z498⟩,⟨Z883,Z2161,Z3372,Z883⟩,⟨(R u32 Z1190 32),Z2365,Z3746,(R u32 Z1190 32)⟩⟩,⟨⟨Z184,Z1536,(R u120 Z2791 120),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u15 Z530 15),(R u101 Z1939 101),(R Z3155 u117 117),(R u15 Z530 15)⟩,⟨(R Z934 u81 81),(R Z2217 u123 123),Z3489,(R Z934 u81 81)⟩,⟨(R u121 Z1271 121),Z2387,Z3854,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u91 Z1592 91),(R u120 Z2840 120),Z4130⟩,⟨Z600,(R u101 Z1998 101),(R (R Z3236 u59 59) u64 64),Z600⟩,⟨(R u21 Z1046 21),(R Z2271 u100 100),Z3570,(R u21 Z1046 21)⟩,⟨(R Z1340 u122 122),Z2416,Z3881,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1440,(R u121 Z2516 121),Z3939⟩,⟨Z476,Z1782,(R (R (R u57 Z2929 57) u58 58) u59 59),Z476⟩,⟨Z719,(R u121 Z2109 121),Z3321,Z719⟩,⟨Z1129,Z2342,Z3689,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1507,(R (R Z2642 u116 116) u123 123),Z4031⟩,⟨Z502,(R u37 Z1909 37),Z3105,Z502⟩,⟨Z903,(R Z2168 u122 122),Z3433,Z903⟩,⟨(R Z1205 u56 56),Z2369,Z3762,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z272 u5 5),Z1546,(R u120 Z2795 120),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u91 Z554 91),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),(R u91 Z554 91)⟩,⟨(R u91 Z971 91),(R Z2222 u123 123),Z3519,(R u91 Z971 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u15 Z2392 15),Z3861,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2850,Z4134⟩,⟨Z613,(R (R Z2034 u36 36) u56 56),(R Z3259 u123 123),Z613⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3615,(R u85 Z1066 85)⟩,⟨(R u91 Z1378 91),(R Z2432 u79 79),Z3886,(R u91 Z1378 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u91 Z1392 91) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3918⟩,⟨Z460,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2889 120),Z4146⟩,⟨(R Z643 u5 5),Z2064,(R u120 Z3292 120),(R Z643 u5 5)⟩,⟨(R u21 Z1079 21),(R u101 Z2316 101),Z3632,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1475 85),(R (R Z2588 u116 116) u122 122),Z3951⟩,⟨Z488,(R (R Z1813 u97 97) u100 100),(R u121 Z2943 121),Z488⟩,⟨(R (R u15 Z748 15) u16 16),(R (R Z2140 u44 44) u58 58),Z3328,(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1157 85),Z2348,Z3715,(R u85 Z1157 85)⟩⟩,⟨⟨Z149,(R u32 Z1515 32),(R u52 Z2651 52),Z4041⟩,⟨Z507,(R u37 Z1915 37),(R u57 Z3118 57),Z507⟩,⟨Z924,(R (R Z2193 u44 44) u59 59),Z3446,Z924⟩,⟨(R u120 Z1227 120),Z2374,Z3817,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1552 u96 96),Z2806,Z4117⟩,⟨(R (R Z589 u28 28) u44 44),Z1983,(R Z3207 u122 122),(R (R Z589 u28 28) u44 44)⟩,⟨Z1020,Z2256,Z3545,Z1020⟩,⟨Z1325,(R u15 Z2400 15),Z3873,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1424 91),Z2479,Z3929⟩,⟨Z469,Z1755,(R u120 (R Z2908 u116 116) 120),Z4153⟩,⟨Z671,(R u57 Z2076 57),(R u120 Z3298 120),Z671⟩,⟨(R u21 Z1085 21),Z2330,Z3661,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1488 85),(R (R Z2593 u116 116) u122 122),Z3958⟩,⟨Z495,(R u101 Z1889 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z495⟩,⟨Z821,Z2147,Z3339,Z821⟩,⟨(R u85 Z1170 85),Z2358,Z3722,(R u85 Z1170 85)⟩⟩,⟨⟨Z175,Z1525,Z2771,Z4049⟩,⟨(R u15 Z517 15),(R u101 Z1936 101),(R u121 Z3143 121),(R u15 Z517 15)⟩,⟨(R Z930 u81 81),Z2201,Z3460,(R Z930 u81 81)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2383,Z3830,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z402,(R u32 (R u15 Z1561 15) 32),(R u120 Z2837 120),Z4124⟩,⟨Z595,(R u101 Z1995 101),(R (R Z3232 u59 59) u64 64),Z595⟩,⟨(R Z1039 u116 116),Z2265,Z3564,(R Z1039 u116 116)⟩,⟨(R Z1337 u122 122),Z2411,Z3878,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1434,Z2486,Z3933⟩,⟨Z473,(R (R Z1760 u97 97) u100 100),(R u57 Z2924 57),Z473⟩,⟨Z700,(R u121 Z2100 121),(R u120 Z3307 120),Z700⟩,⟨(R u85 Z1107 85),Z2339,Z3668,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2636,(R (R Z4022 u36 36) u100 100)⟩,⟨Z499,(R u37 Z1906 37),(R (R Z3101 u122 122) u123 123),Z499⟩,⟨Z894,(R Z2164 u122 122),Z3395,Z894⟩,⟨(R u32 Z1193 32),Z2366,Z3756,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z189 u100 100),Z1543,(R u120 Z2792 120),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u91 Z541 91),Z1958,Z3158,(R u91 Z541 91)⟩,⟨(R u91 Z967 91),(R Z2219 u123 123),Z3491,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2388,Z3858,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u91 Z1597 91),(R u120 Z2841 120),Z4131⟩,⟨Z602,Z2011,Z3247,Z602⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2273 u100 100),Z3602,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 Z1369 91),Z2420,Z3882,(R u91 Z1369 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1446 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3943⟩,⟨Z478,Z1785,(R u121 Z2939 121),Z478⟩,⟨Z723,(R Z2112 u97 97),Z3322,Z723⟩,⟨(R u21 Z1131 21),Z2343,Z3694,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1511 32),(R (R Z2644 u116 116) u123 123),Z4033⟩,⟨Z503,(R u37 Z1910 37),(R u57 Z3106 57),Z503⟩,⟨(R Z906 u17 17),(R Z2169 u122 122),Z3434,(R Z906 u17 17)⟩,⟨(R u120 Z1215 120),Z2370,Z3763,(R u120 Z1215 120)⟩⟩,⟨⟨Z287,(R Z1547 u96 96),Z2796,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u91 Z558 91),(R u37 Z1962 37),(R (R Z3184 u58 58) u64 64),(R u91 Z558 91)⟩,⟨(R u91 Z980 91),Z2250,Z3521,(R u91 Z980 91)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2394,Z3863,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2851,Z4138⟩,⟨Z614,(R u120 Z2045 120),(R Z3260 u123 123),Z614⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2291 37),Z3616,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1384 91),Z2435,Z3895,(R u91 Z1384 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u91 Z1393 91) u123 123),Z2472,Z3922⟩,⟨Z462,Z1712,(R u120 Z2900 120),Z4147⟩,⟨Z651,(R u57 Z2067 57),Z3293,Z651⟩,⟨(R u21 Z1080 21),(R u101 Z2320 101),Z3639,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1478 85),(R (R Z2589 u116 116) u122 122),Z3952⟩,⟨Z489,(R (R Z1814 u97 97) u100 100),(R u121 Z2944 121),Z489⟩,⟨Z814,(R (R Z2141 u44 44) u58 58),Z3331,Z814⟩,⟨(R u85 Z1166 85),Z2349,Z3716,(R u85 Z1166 85)⟩⟩,⟨⟨Z155,(R u32 Z1516 32),(R u52 Z2656 52),Z4043⟩,⟨Z512,(R u101 Z1932 101),(R u121 Z3132 121),Z512⟩,⟨Z925,(R (R Z2194 u44 44) u59 59),Z3449,Z925⟩,⟨Z1235,Z2375,Z3820,Z1235⟩⟩,⟨⟨Z372,Z1553,Z2823,Z4121⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1985 101),(R Z3209 u122 122),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1036,Z2259,Z3546,Z1036⟩,⟨Z1328,(R u15 Z2401 15),Z3874,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1428 91),Z2482,Z3930⟩,⟨Z470,Z1756,(R u120 Z2909 120),Z4165⟩,⟨Z678,(R u57 Z2080 57),(R u120 Z3301 120),Z678⟩,⟨(R u85 Z1103 85),Z2332,Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1490 85),Z2594,Z3959⟩,⟨Z496,(R u101 Z1891 101),Z3097,Z496⟩,⟨(R (R Z824 u79 79) u96 96),Z2154,Z3341,(R (R Z824 u79 79) u96 96)⟩,⟨Z1182,Z2361,Z3724,Z1182⟩⟩,⟨⟨Z179,Z1532,(R (R Z2776 u53 53) u56 56),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u15 Z519 15),(R u101 Z1937 101),(R u121 Z3144 121),(R u15 Z519 15)⟩,⟨(R Z931 u81 81),Z2205,Z3467,(R Z931 u81 81)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2385,Z3835,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z403,(R u32 Z1562 32),(R u120 Z2838 120),Z4125⟩,⟨Z596,(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64),Z596⟩,⟨(R Z1040 u116 116),Z2268,Z3566,(R Z1040 u116 116)⟩,⟨(R Z1338 u122 122),Z2413,Z3879,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1435,Z2487,Z3937⟩,⟨Z474,(R (R Z1761 u97 97) u100 100),(R u57 Z2925 57),Z474⟩,⟨Z709,(R u121 Z2102 121),Z3317,Z709⟩,⟨(R u85 Z1109 85),Z2340,Z3670,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1501 32),Z2639,Z4023⟩,⟨Z500,(R u37 Z1907 37),(R (R (R Z3102 u116 116) u122 122) u123 123),Z500⟩,⟨Z897,(R Z2166 u122 122),Z3412,Z897⟩,⟨(R u32 Z1196 32),Z2367,Z3758,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z190 u100 100),Z1544,(R u120 Z2793 120),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u91 Z546 91),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),(R u91 Z546 91)⟩,⟨Z969,(R Z2220 u123 123),Z3495,Z969⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u15 Z2389 15),Z3859,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1603 u79 79) u96 96),(R u120 Z2842 120),Z4132⟩,⟨Z603,Z2020,Z3257,Z603⟩,⟨(R u85 Z1060 85),(R Z2274 u100 100),Z3613,(R u85 Z1060 85)⟩,⟨(R u91 Z1372 91),Z2425,Z3883,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1447,Z2541,Z3944⟩,⟨Z479,(R (R Z1788 u33 33) u36 36),(R u121 Z2940 121),Z479⟩,⟨(R u15 Z740 15),Z2117,Z3323,(R u15 Z740 15)⟩,⟨(R u21 Z1133 21),Z2344,Z3708,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1512 32),(R (R Z2645 u116 116) u123 123),(R (R Z4038 u36 36) u100 100)⟩,⟨Z504,(R u37 Z1911 37),(R u57 Z3111 57),Z504⟩,⟨Z920,Z2170,Z3436,Z920⟩,⟨(R u120 Z1218 120),Z2371,Z3764,(R u120 Z1218 120)⟩⟩,⟨⟨Z288,(R Z1548 u96 96),Z2797,Z4114⟩,⟨(R Z560 u79 79),(R u37 Z1970 37),Z3204,(R Z560 u79 79)⟩,⟨(R u91 Z982 91),Z2252,Z3522,(R u91 Z982 91)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u15 Z2395 15),Z3864,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2858 u117 117),Z4140⟩,⟨Z616,(R u120 Z2047 120),(R Z3262 u123 123),Z616⟩,⟨Z1076,(R u101 Z2304 101),Z3618,Z1076⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3901,(R (R u91 Z1389 91) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

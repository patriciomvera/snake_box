import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2752736 : Store4 := (node (node (node (node (node (lf 155655) (lf 33538661720085) (lf 121510330736797) (lf 3244369)) (node (lf 112710479126669) (lf 811075) (lf 136904835670185) (lf 98965710602256)) (node (lf 253969) (lf 1925327) (lf 2023635) (lf 16912769148)) (node (lf 1433773) (lf 6107586579) (lf 3162371) (lf 14362173526))) (node (node (lf 2483200005) (lf 170428463366166) (lf 140202833862863) (lf 3244383)) (node (lf 29139004465171) (lf 117111747322053) (lf 68727060930605) (lf 117658213859356)) (node (lf 1351717) (lf 5436465223) (lf 140754200477880) (lf 13087703092)) (node (lf 15906250925) (lf 990909030104334484) (lf 3227913) (lf 16644866148))) (node (node (lf 4765048839) (lf 68723570860085) (lf 140752589652176) (lf 3506535)) (node (lf 14295408773) (lf 4899528711) (lf 7584211023) (lf 14362001438)) (node (lf 125905692565637) (lf 8781650092566125265038) (lf 1711436586065690716) (lf 15033172035)) (node (lf 16040468655) (lf 8255168603) (lf 3309867) (lf 16040468655))) (node (node (lf 9740205138888510980100) (lf 1135011022429913260) (lf 1044961022799544484) (lf 3252619)) (node (lf 10067542152) (lf 128106595147973) (lf 141303419347121) (lf 13423108168)) (node (lf 22542605918217) (lf 132506252353743) (lf 9445881521099197104318) (lf 13422649416)) (node (lf 132503030833321) (lf 51132995575837) (lf 3547567) (lf 132503030833321)))) (node (node (node (lf 1335429) (lf 1387141674136010772) (lf 9298167940976811278492) (lf 3424597)) (node (lf 113811198713999) (lf 1859779) (lf 893035) (lf 15771762704)) (node (lf 6509797393) (lf 6241787981) (lf 2056371) (lf 11274838056)) (node (lf 1532079) (lf 14698602707) (lf 3252619) (lf 138552827412566))) (node (node (lf 11074117765) (lf 16711622837) (lf 1144036915530088654) (lf 3408225)) (node (lf 46732801122309) (lf 125907571875973) (lf 110016824881924623630434348) (lf 131951865233436)) (node (lf 55528894308389) (lf 7449731143) (lf 8389615707) (lf 123157382692916)) (node (lf 12684992653) (lf 1540282755446358086) (lf 3178789) (lf 16108052592))) (node (node (lf 13355786375) (lf 8389107757) (lf 1876069) (lf 3211631)) (node (lf 117110136348821) (lf 118211393167559) (lf 140203907735727) (lf 1925150)) (node (lf 8412526037914533249156) (lf 62128917192783) (lf 1711436585126035516) (lf 1597547)) (node (lf 1450033) (lf 9224371956933029675162) (lf 3473717) (lf 1450033))) (node (node (lf 13490004103) (lf 1564735) (lf 196819964149798) (lf 3375485)) (node (lf 12349243528) (lf 1044945627757707400) (lf 9445818464107209818288) (lf 14362632278)) (node (lf 1333091880732508168) (lf 132506252353741) (lf 141304359002353) (lf 17047289928)) (node (lf 1080961229026328720) (lf 139103322218715) (lf 3375433) (lf 1080961229026328720)))) (node (node (node (lf 1597575) (lf 846777897163571364) (lf 53332690001951) (lf 3359063)) (node (lf 936845489248256136) (lf 55531042054213) (lf 1941739) (lf 10469228572)) (node (lf 303139) (lf 14832771277) (lf 1126035161941164210) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 51132995510293) (lf 3416479) (lf 15772418144))) (node (node (lf 13221798021) (lf 8254906427) (lf 1585320401457348688) (lf 3424613)) (node (lf 12147925139) (lf 7822338331541218279556) (lf 139104396091565) (lf 286750)) (node (lf 88253503491431971867082756) (lf 16040730831) (lf 16980599003) (lf 16644472884)) (node (lf 3288719399) (lf 122609976631447) (lf 3375401) (lf 2080875))) (node (node (lf 13356032135) (lf 103916399665309) (lf 1603340847750594596) (lf 3408241)) (node (lf 47830836371463) (lf 927851487757353094) (lf 1974385) (lf 2080798)) (node (lf 335911) (lf 62128917192777) (lf 1153060609606910172) (lf 2031811)) (node (lf 7583703085) (lf 68725718605909) (lf 3408183) (lf 7583703085))) (node (node (lf 11342520453) (lf 4228341791) (lf 132506789388489) (lf 3473789)) (node (lf 6241361941) (lf 745549) (lf 1007699) (lf 15302156388)) (node (lf 6789194545579406164104) (lf 132505178546321) (lf 141304358904033) (lf 14227955796)) (node (lf 3557187603) (lf 139103053766813) (lf 3490121) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 846777897163456660) (lf 123710025195735) (lf 3539287)) (node (lf 10403094675) (lf 55531042021381) (lf 1941613) (lf 98966515908636)) (node (lf 1351843) (lf 13758931085) (lf 141303956299961) (lf 16644374568)) (node (lf 7315267629) (lf 1531274456545656852) (lf 3547567) (lf 17047486560))) (node (node (lf 2617319431) (lf 12819325107) (lf 123709958095056) (lf 3359079)) (node (lf 10537312389) (lf 47834058006599) (lf 8855504637150434525356) (lf 548894)) (node (lf 125905692598437) (lf 13893165199) (lf 9372081034554964132026) (lf 14227767363)) (node (lf 7449600047) (lf 1108003719927611542) (lf 3522857) (lf 17047617648))) (node (node (lf 40134925950983) (lf 139100905971885) (lf 130307766132933) (lf 3539313)) (node (lf 14429642887) (lf 1477224663142154308) (lf 1657386792662171696) (lf 12080930868)) (node (lf 96218610196615) (lf 101553901350691461298487312) (lf 1153060608667254972) (lf 116561655005256)) (node (lf 7583703057) (lf 53332555767837) (lf 3350935) (lf 7583703057))) (node (node (lf 13490069641) (lf 1597507) (lf 128108474212521) (lf 85771570872336)) (node (lf 990895282651824268) (lf 1679555) (lf 679987) (lf 16107462768)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 141303956250849) (lf 138552693194836)) (node (lf 12148170899) (lf 139103322218701) (lf 3244363) (lf 12148170899))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136125476) (lf 139103053717661) (lf 3342673)) (node (lf 112710479093893) (lf 1614019) (lf 1117024664621449384) (lf 13087408144)) (node (lf 6509813777) (lf 1794243) (lf 2023603) (lf 2080803)) (node (lf 1417379) (lf 14430150867) (lf 3187075) (lf 15772336214))) (node (node (lf 4630683653) (lf 1396149972701069334) (lf 140202699612375) (lf 3318163)) (node (lf 46732801122323) (lf 125907840344261) (lf 68726792429645) (lf 123155772080156)) (node (lf 29140078370853) (lf 6376005711) (lf 136905708339384) (lf 109963242962996)) (node (lf 12684992677) (lf 120960574849172) (lf 3178773) (lf 138553766936676))) (node (node (lf 9597689991) (lf 4094074925) (lf 1859683) (lf 3539303)) (node (lf 14295670933) (lf 5839118407) (lf 7584210991) (lf 15033171998)) (node (lf 125906229436549) (lf 1712209) (lf 1711436586065690684) (lf 15033983072)) (node (lf 16040452263) (lf 14967087323) (lf 3375413) (lf 16040452263))) (node (node (lf 9731907719) (lf 1135011022429913244) (lf 1062975421309026468) (lf 3449251)) (node (lf 12349259924) (lf 128107132035271) (lf 141303419117745) (lf 14227767331)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 9445881518900173848766) (lf 131954818023496)) (node (lf 132503030833297) (lf 68725718556701) (lf 3178821) (lf 132503030833297)))) (node (node (node (lf 1597573) (lf 103915996995749) (lf 1826911) (lf 3473749)) (node (lf 792713258540826760) (lf 1613893) (lf 909419) (lf 16644177936)) (node (lf 794653) (lf 6241755205) (lf 1859795) (lf 13087604776)) (node (lf 1925295) (lf 14430134419) (lf 3293443) (lf 17047404630))) (node (node (lf 13221601413) (lf 16711622825) (lf 1843297) (lf 3514795)) (node (lf 10182836931262867980292) (lf 125908377247941) (lf 110016824868412175078228012) (lf 16644276252)) (node (lf 55528088969221) (lf 7449862223) (lf 8389615675) (lf 125356405981236)) (node (lf 15906349229) (lf 1540282755446358038) (lf 3227941) (lf 2031723))) (node (node (lf 13355835527) (lf 8389107741) (lf 59930162520101) (lf 3244399)) (node (lf 117110136283269) (lf 113812943986823) (lf 132507191861423) (lf 16107044894)) (node (lf 1368103) (lf 53331750395977) (lf 139105067049149) (lf 16107044931)) (node (lf 3288719401) (lf 1810525) (lf 3506485) (lf 3288719401))) (node (node (lf 110512261111943) (lf 516155) (lf 196819158614054) (lf 3391869)) (node (lf 119859250954395) (lf 1044949476249747592) (lf 9445818464106941382832) (lf 15033172003)) (node (lf 1333091880732491784) (lf 123709085556881) (lf 141304359002337) (lf 117661971955796)) (node (lf 1466419) (lf 123709890977949) (lf 3408201) (lf 1466419)))) (node (node (node (lf 1335443) (lf 846777897163571348) (lf 52232909938719) (lf 3408215)) (node (lf 936845489248239752) (lf 46734143692805) (lf 1958123) (lf 10469269532)) (node (lf 319523) (lf 15906513101) (lf 17114800375) (lf 123156577386536)) (node (lf 1417261) (lf 1531274456545771588) (lf 3449251) (lf 131956428636256))) (node (node (lf 7231862348606289805445) (lf 12819341499) (lf 141302345490653) (lf 3457381)) (node (lf 14295408787) (lf 8412634141899923931268) (lf 139104127590605) (lf 1335326)) (node (lf 88255274378863047984037892) (lf 14027448463) (lf 16980598971) (lf 138550545711156)) (node (lf 4228259887) (lf 1108007568553951430) (lf 3408169) (lf 2081003))) (node (node (lf 7305658333200028598407) (lf 139100906021045) (lf 1603336999258325028) (lf 3441009)) (node (lf 5838725143) (lf 963883583311200390) (lf 62129856946257) (lf 11274616867)) (node (lf 2751782919) (lf 53331750363153) (lf 1153060609606910140) (lf 16913031292)) (node (lf 3288670225) (lf 51133398294557) (lf 3473719) (lf 3288670225))) (node (node (lf 13490004101) (lf 12819316910) (lf 132506789388457) (lf 3506557)) (node (lf 846763051944411276) (lf 745551) (lf 1007667) (lf 1335403)) (node (lf 8560118009301034123428) (lf 132506252353681) (lf 141304224751857) (lf 15772319828)) (node (lf 483379) (lf 123709890928845) (lf 3539273) (lf 483379)))) (node (node (node (lf 1409359877) (lf 170428463464486) (lf 140202833862875) (lf 3277149)) (node (lf 10403111059) (lf 97926090784102505085681668) (lf 68727060930661) (lf 13087506460)) (node (lf 1368227) (lf 15906611405) (lf 141303956185273) (lf 138549740404776)) (node (lf 7315234853) (lf 120960574963908) (lf 3383707) (lf 15301697636))) (node (node (lf 4764803079) (lf 1548349) (lf 140752589668572) (lf 3408231)) (node (lf 12147990677) (lf 5302198343) (lf 9298240007368015970476) (lf 1597470)) (node (lf 99517145063557) (lf 16040845519) (lf 2072701) (lf 14228676692)) (node (lf 11879702695) (lf 1108007568553853078) (lf 3162411) (lf 16913465468))) (node (node (lf 40134925950981) (lf 139100905971869) (lf 128108474179749) (lf 3359091)) (node (lf 117657878806662) (lf 1477220814650114056) (lf 13577312605488510795824) (lf 1335363)) (node (lf 95668720124038) (lf 123709085573321) (lf 9445881521099734106334) (lf 117661166649416)) (node (lf 97318524493969) (lf 68725987057741) (lf 3375425) (lf 97318524493969))) (node (node (lf 13490266249) (lf 565315) (lf 136905372803273) (lf 9663922192)) (node (lf 6375596055) (lf 1794253) (lf 1666398938913718322) (lf 2031651)) (node (lf 385069) (lf 5704933395) (lf 1157564759124410608) (lf 17047388244)) (node (lf 837768498751226002) (lf 123709890863261) (lf 3260747) (lf 837768498751226002))))) (node (node (node (node (lf 1106053) (lf 1387141674136125460) (lf 139103053652125) (lf 3375445)) (node (lf 918828891648401540) (lf 1630403) (lf 1080992018976014504) (lf 123154966773776)) (node (lf 794655) (lf 1053962173398220994) (lf 2056419) (lf 2080931)) (node (lf 1532077) (lf 14698586323) (lf 3195139) (lf 131955757547606))) (node (node (lf 11074084997) (lf 12416622761) (lf 140202699579599) (lf 3342687)) (node (lf 29139004465157) (lf 125908377215173) (lf 68726792429613) (lf 125354795368476)) (node (lf 55528357437477) (lf 7449747535) (lf 140754200363192) (lf 116560312827956)) (node (lf 11611185293) (lf 1761367) (lf 3227925) (lf 17047519332))) (node (node (lf 10134560903) (lf 4094074909) (lf 827491) (lf 3178861)) (node (lf 99516339626117) (lf 5302181895) (lf 13503521126143666798638) (lf 15301640222)) (node (lf 6641602578041397330052) (lf 53331750412361) (lf 1711436586065559612) (lf 15301640259)) (node (lf 16040583343) (lf 14832853147) (lf 3391797) (lf 16040583343))) (node (node (lf 92918464454791) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3187075)) (node (lf 101165137297544) (lf 1044949476249747652) (lf 9445818464107210014928) (lf 14228414548)) (node (lf 1333091880732508196) (lf 123709085556937) (lf 9408965512754617893054) (lf 16644636744)) (node (lf 797232803100295312) (lf 105181121531399715726917660) (lf 3227973) (lf 797232803100295312)))) (node (node (node (lf 1204359) (lf 103916265447589) (lf 53332690034775) (lf 3490133)) (node (lf 936828446616682632) (lf 46734412161093) (lf 876643) (lf 138548129792016)) (node (lf 794641) (lf 7315497029) (lf 1859763) (lf 109962437656616)) (node (lf 1532067) (lf 8043744303020015894674) (lf 3326211) (lf 125359358771296))) (node (node (lf 11074183301) (lf 136351858458792) (lf 6510338141) (lf 3375461)) (node (lf 10182981046450943836164) (lf 125908377182341) (lf 139104396091621) (lf 138548935098396)) (node (lf 55528894341157) (lf 14027448519) (lf 8255135803) (lf 12080472116)) (node (lf 15906218125) (lf 1540278906820018198) (lf 3309861) (lf 2031851))) (node (node (lf 11208417415) (lf 68723570810925) (lf 59930162274341) (lf 3285391)) (node (lf 1237015) (lf 118210990497927) (lf 1080995317913600174) (lf 2031646)) (node (lf 3154452519) (lf 62127843418185) (lf 141304224522429) (lf 16107724912)) (node (lf 7583703087) (lf 53332555817045) (lf 3522869) (lf 7583703087))) (node (node (lf 9731907717) (lf 516143) (lf 196819963920422) (lf 3416479)) (node (lf 119859250946194) (lf 1044949476249731208) (lf 9445818463007429755056) (lf 15033720928)) (node (lf 128104447385737) (lf 132506252353737) (lf 141304358969585) (lf 123159530176596)) (node (lf 434227) (lf 139103053766869) (lf 3424585) (lf 434227)))) (node (node (node (lf 1597587) (lf 828761849185206420) (lf 52232641437727) (lf 3473751)) (node (lf 1543675923) (lf 55530236715013) (lf 1925347) (lf 10940022812)) (node (lf 417827) (lf 14832738501) (lf 16712130775) (lf 125355600674856)) (node (lf 3288703013) (lf 1531274456545771540) (lf 3482023) (lf 16644833376))) (node (node (lf 1105927) (lf 12685107355) (lf 141302345490641) (lf 3506533)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 139104127590573) (lf 11274616862)) (node (lf 88255274414894044026257412) (lf 14966972615) (lf 17114816731) (lf 17047126068)) (node (lf 7449485359) (lf 999917328870719638) (lf 3457321) (lf 16644964464))) (node (node (lf 1122313) (lf 139100906021021) (lf 1603340847750348836) (lf 3457393)) (node (lf 5838659591) (lf 1646665) (lf 62129856946225) (lf 11275624488)) (node (lf 385063) (lf 62127843385361) (lf 1153060609606779068) (lf 2080835)) (node (lf 7583703081) (lf 53332555767885) (lf 3506487) (lf 7583703081))) (node (node (lf 110512261111941) (lf 4228358193) (lf 136904835899593) (lf 3539325)) (node (lf 990878240020267148) (lf 12175328519692063703106) (lf 811091) (lf 1925283)) (node (lf 8560118005452542083208) (lf 1728595) (lf 141304224751841) (lf 131955623329876)) (node (lf 417811) (lf 139103322218709) (lf 3162443) (lf 417811)))) (node (node (node (lf 2483101701) (lf 170428463464470) (lf 123710025162959) (lf 3342685)) (node (lf 7748434236364146507923) (lf 97926681079912863791333380) (lf 62129722662957) (lf 109961632350236)) (node (lf 1466531) (lf 15906480269) (lf 140754200477928) (lf 17047027752)) (node (lf 11879686309) (lf 120960574963860) (lf 3178761) (lf 15772450916))) (node (node (lf 2617434119) (lf 4094124085) (lf 1153045214564942032) (lf 3424615)) (node (lf 14295474325) (lf 5839069255) (lf 9298226494919463764140) (lf 13422362654)) (node (lf 125906229469349) (lf 14966972559) (lf 68727732019293) (lf 14362001475)) (node (lf 12819243183) (lf 1794139) (lf 3195179) (lf 2081016))) (node (node (lf 40134926016521) (lf 139100905906333) (lf 1062977070778040516) (lf 3391859)) (node (lf 12416376981) (lf 1477224663142154248) (lf 1657386792661942320) (lf 1597603)) (node (lf 1384489) (lf 132505178595529) (lf 9445881521099734106302) (lf 123158724870216)) (node (lf 132503030849705) (lf 68725987057693) (lf 3408193) (lf 132503030849705))) (node (node (lf 86321394720901) (lf 581699) (lf 136905372803241) (lf 10939924496)) (node (lf 253981) (lf 1695939) (lf 2056439) (lf 2031779)) (node (lf 483373) (lf 6107619411) (lf 1157564759124345056) (lf 123159664394326)) (node (lf 1482805) (lf 139103322218653) (lf 3293515) (lf 1482805))))) (node (node (node (node (lf 1204357) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3391829)) (node (lf 113809185431687) (lf 1728707) (lf 1117020815994978472) (lf 125353990062096)) (node (lf 237585) (lf 5436448837) (lf 2056403) (lf 98967321215016)) (node (lf 1433763) (lf 14295916691) (lf 3227907) (lf 16644751446))) (node (node (lf 13221568645) (lf 136901614280873) (lf 1008928926708973774) (lf 3375457)) (node (lf 46732801187861) (lf 117111478853765) (lf 110016382146554406048989228) (lf 10469859356)) (node (lf 29139809902597) (lf 6375989319) (lf 2056315) (lf 117659824472116)) (node (lf 15906218149) (lf 47834326425623) (lf 3211553) (lf 16107044971))) (node (node (lf 11208302727) (lf 8389107765) (lf 1053967672365564066) (lf 3309933)) (node (lf 117108525670533) (lf 5839052807) (lf 140203907735759) (lf 876574)) (node (lf 8412490009117514285188) (lf 62127843434569) (lf 14020088513050138345532) (lf 15302418532)) (node (lf 16040452239) (lf 14967070875) (lf 3424565) (lf 16040452239))) (node (node (lf 11342520455) (lf 1135011022027194524) (lf 196819964149830) (lf 3219847)) (node (lf 12349259912) (lf 936859236700815496) (lf 9445818464107210014896) (lf 14362001443)) (node (lf 1333088032240467976) (lf 132505178579145) (lf 141304359002361) (lf 138551887888456)) (node (lf 1080961229026328744) (lf 123709890978005) (lf 3293509) (lf 1080961229026328744)))) (node (node (node (lf 1335431) (lf 103915996881045) (lf 53332690001999) (lf 3539285)) (node (lf 936845489248256140) (lf 55530505183301) (lf 1007723) (lf 17046831120)) (node (lf 1297089471254331408) (lf 14027432133) (lf 1728691) (lf 116559507521576)) (node (lf 1925307) (lf 1744981) (lf 3350935) (lf 15033262176))) (node (node (lf 13221666949) (lf 4228358203) (lf 6510321745) (lf 3391845)) (node (lf 10537312403) (lf 8412670172896167502018) (lf 139104396091597) (lf 17046929436)) (node (lf 55528894275589) (lf 14966989007) (lf 17114833147) (lf 131953475846196)) (node (lf 1433647) (lf 1540282755446259734) (lf 3326245) (lf 16912449643))) (node (node (lf 13355901063) (lf 68723570810909) (lf 1603340847750594628) (lf 3375473)) (node (lf 5838659603) (lf 118211393151111) (lf 1144045712696787118) (lf 16912449566)) (node (lf 2751782919) (lf 62128917192781) (lf 139104127525053) (lf 2031683)) (node (lf 3288703017) (lf 68725987057755) (lf 3359031) (lf 3288703017))) (node (node (lf 92918464454789) (lf 516127) (lf 136905372803301) (lf 3441021)) (node (lf 1286173) (lf 647245) (lf 1007715) (lf 15301640227)) (node (lf 128105521225897) (lf 123709085524113) (lf 141304358969569) (lf 125358553464916)) (node (lf 3959857203) (lf 121510733455517) (lf 3457353) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 846776247694688404) (lf 12913153249393756454942) (lf 3490135)) (node (lf 10134659219) (lf 55531042086981) (lf 2056427) (lf 92369446043676)) (node (lf 811043) (lf 15906480325) (lf 17114783959) (lf 131952670539816)) (node (lf 4094042157) (lf 1531270608053633044) (lf 3514795) (lf 138553498501216))) (node (node (lf 1543577607) (lf 16845873339) (lf 1153045214564942032) (lf 3539301)) (node (lf 117110136283283) (lf 1630279) (lf 139104127393965) (lf 12080021534)) (node (lf 99517413531813) (lf 16040714439) (lf 17114816699) (lf 13423370312)) (node (lf 7449468967) (lf 1108007568553951382) (lf 3506473) (lf 138554572243056))) (node (node (lf 22541129293831) (lf 103915996946589) (lf 130307766132963) (lf 3482023)) (node (lf 14429642899) (lf 40136939708425) (lf 1657386792662171728) (lf 12080021539)) (node (lf 319495) (lf 101553901283135817486237712) (lf 1139548160517701820) (lf 2080963)) (node (lf 62125695639569) (lf 68725987057749) (lf 3522871) (lf 62125695639569))) (node (node (lf 11342585993) (lf 175926021685296) (lf 136904835899561) (lf 3383707)) (node (lf 990895282651873428) (lf 1695949) (lf 811059) (lf 16107044899)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 141304224686305) (lf 16644735060)) (node (lf 12550840499) (lf 123709890928797) (lf 3195211) (lf 12550840499)))) (node (node (node (lf 4630585349) (lf 170427658059798) (lf 140202833862871) (lf 3211615)) (node (lf 1220629) (lf 97926681115943859833552900) (lf 68727060930637) (lf 116558702215196)) (node (lf 1859747) (lf 1695823) (lf 1153058410315186360) (lf 12080144436)) (node (lf 12685025453) (lf 117112082825364) (lf 3211529) (lf 131956697071716))) (node (node (lf 4764917767) (lf 8389107771) (lf 140752589668560) (lf 3457383)) (node (lf 12147925125) (lf 47833655336967) (lf 1957999) (lf 14227767326)) (node (lf 125905424130181) (lf 16040714383) (lf 68727731888189) (lf 14362894422)) (node (lf 11879702671) (lf 6376104027) (lf 3244331) (lf 17047715964))) (node (node (lf 9740061023700435124228) (lf 851282596235411612) (lf 1062977070778040484) (lf 3539315)) (node (lf 101165137297544) (lf 1477224663142137864) (lf 1657386792527724592) (lf 13422362659)) (node (lf 26940786663461) (lf 114912858284177) (lf 9445881521099733975230) (lf 125357748158536)) (node (lf 132503030849681) (lf 68725718556749) (lf 3522881) (lf 132503030849681))) (node (node (lf 95118293082253) (lf 680003) (lf 132506789159081) (lf 92368640737296)) (node (lf 6509813789) (lf 1794255) (lf 2023651) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 1157563659344281824) (lf 125358687682646)) (node (lf 29140480991253) (lf 139103053717709) (lf 3342667) (lf 29140480991253))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xea23e0c2bd0751 0xeaa3e1c2c3081e 0x13c41c947c586ee 0x19bc30587c78a82) (w 0x18c431985930b2a 0x1f2624d829108aa 0x2123e5c66d0c5d 0x10941d940858632)) (q (w 0x19dc30847cd8a2e 0x87a3e8c5e90f9f 0x18fc2ea846b09ee 0x185430b85950b2e) (w 0x165615e8151075e 0x19aa3e9c6770b9d 0x1f5e31487d58cda 0x141c2ad47d98a82))) (q (q (w 0xbc15947db8a02 0x15441cd839d095a 0x3b23eec3850a62 0x1f7e07a80f9046a) (w 0x15443f0c5070739 0x34c0f6821c8fc7 0x1f9e29785508fcb 0xeda3f4c3770729)) (q (w 0x34c1d647eb8a2e 0x14041dd47ed86ee 0x107416483b5876a 0x32c153839e8777) (w 0x1fbe3ea86508197 0x1cd43f8c5670fcd 0x15423f9c7310e66 0x111423347f589fa)))) (q (q (q (w 0x1fe6061839c8fef 0x8ac3fdc4810a49 0x184433b86048ffb 0x1da423d87b88fff) (w 0x200629085250a26 0x10da401c4ad0fcd 0x14bc2aa480586da 0x189e33b8626900f)) (q (w 0x13ea404c7ff072d 0x1c6232dc59b0cb6 0x171a405c2250452 0xb34029480d8cc6) (w 0x18fc32b861480a7 0x20463e985c2901f 0x1172409c66d0c0d 0x189c308481588f2))) (q (q (w 0x205e33186088c4f 0x1cc240cc2a10735 0x202e40587070456 0xed240dc52f0aa5) (w 0x207e20f881d859a 0x176a410c56b100d 0x11ec29248238fa6 0x1aac1158696904b)) (q (w 0x1a64061869e904f 0x20ae28182129053 0xe8a416c0bb01bd 0x173c10d482f8542) (w 0x20ce1b684409063 0x20d628985150f15 0x20de31c86770c9d 0x1dea41cc4ad0ab1))))) (q (q (q (q (w 0x17f241dc7350186 0x5fc17a85c10c46 0x20fe28a8520907b 0x5a420c4810a45) (w 0x14542914843859a 0x211e1c1839c908b 0x1552424c4f708a5 0x2f4392484b84b6)) (q (w 0xe72414c8290176 0xc3c175484d8806 0x19b42e2484f85d2 0x1bf43a8801690a3) (w 0x101425785588ea3 0x183431585ca90a7 0xe5c42bc20710ab 0x182a42dc1ed10b3))) (q (q (w 0xe5c42ec6330cae 0x2d41d1485f88a6 0x1832150c2a10802 0x159c28f48618c56) (w 0x89c28f48638a26 0x210e142884290cb 0x219e08c811b02e9 0x18e2434c4191039)) (q (w 0x21b6316886b8cee 0x13e41cb486f88d6 0x17062e0817e90e3 0x10ea439c5130a41) (w 0xff44254875878a 0x21e619b84ce90ef 0xcd41e183150609 0x5a43dc43f0882)))) (q (q (q (w 0x35c35dc6b30d76 0x21fe360887d81b2 0x19ba406c80d0cdd 0x20342a248818cc6) (w 0x2216200882e9107 0x221e35080fd0d81 0x3a2444c07901c1 0x414360488b80aa)) (q (w 0x223e3e98668911b 0x16ca448c2290e49 0x80c0b285c50cda 0x392449c12903aa) (w 0x2e40744895813e 0x226618b84ba912f 0x80a44dc2a508c1 0x13e410248839106))) (q (q (w 0x3de07680f6913b 0x17b244fc12102c9 0x14bc2ad48a18cc6 0x229633085869147) (w 0x12ea453c0030b7e 0x22a622e8461034e 0x96612982590321 0xbd400188a50bf1)) (q (w 0x1f663ec8430914b 0x1512455c49f07b6 0x1512456c5910cd6 0x7b410147d78fae) (w 0x22c633085f8915f 0x17aa459c4ef08a1 0x20c245ac6070cda 0x12cc22e48318b36)))))) (q (q (q (q (q (w 0x22e6259845e916f 0x64245dc1ed0435 0x114a45ec25504ba 0x163c2c648bf8252) (w 0x68427088988b1b 0x4f422f817908c2 0x13d422744e1844e 0x181c31783930b1f)) (q (w 0x18ac30b462f8b22 0xea2460c5d51133 0x5922cdc59b0c22 0x29c1ca48c38252) (w 0x91c10248c587b2 0x23261bb83a8918f 0x68627581a109c9 0x12f2465c8c1075d))) (q (q (w 0x6420d0c4e50342 0x7540b445378a6e 0x17c42cb85b7119b 0x87a467c35105ba) (w 0x12842a148d19182 0x17c246ac24711a7 0x16de2db85f18c56 0xe4a46bc16905ba)) (q (w 0x205c33748d98522 0xa2c2a0839911b7 0x237622f84610932 0x18342a284f10729) (w 0x172c2c985970cde 0x161c00145978b8e 0x18241ca45878b12 0x81433784f90b26)))) (q (q (q (w 0x1d8a2c4c5970a8a 0x1caa2c9c75f0936 0x1a022e3c7230522 0x16642dc435386a6) (w 0x175e2cc85d68b73 0x5fa304c5990b99 0x165c10248a7914e 0x5fa46fc4f30b2f)) (q (w 0x236c1ca45bf8b7e 0x13bc22748e18a82 0x17e62fc82f491c7 0x239612b82510321) (w 0x19ac1c984f10a89 0x1952473c5910c0e 0xa4416c46558cae 0x159c2b687b691d3))) (q (q (w 0x1efc2b987b891d7 0x61413948eb91d6 0x23be3e585ea91db 0x1962478c1d51185) (w 0x16662ef84df0b32 0x17ba479c1a30425 0x22d41cb45ef8cae 0x23de25a845e91eb)) (q (w 0x16062c185810005 0x160e2c886070729 0x16d247cc26f0d9d 0x23441d648fb8cae) (w 0x14de24b853691fb 0x157247fc26f0441 0x41436849018a5e 0x24160f6821e9207))))) (q (q (q (q (w 0x59a483c2470a85 0x13cc2a249098252 0x171433582051217 0xab41d145918b22) (w 0x243607e86b68cd7 0x222a487c10b0d59 0x18d422a4911813e 0x41436749138c56)) (q (w 0x245e036808c922b 0x1af248cc1050d69 0x414365491b820a 0x247e33b85b0923b) (w 0x9bc36845cf8b9e 0x29c2cb49219176 0x9bc45d4597849e 0x249624d85409247))) (q (q (w 0x10c2493c0d30da1 0x15406f49298c4e 0x245e03e89169257 0x3a2130c23504c1) (w 0x24be115892d80f6 0x24c611188c10759 0x19c2499c1050d7d 0x13cc2da85430cae)) (q (w 0x126c123889311e2 0x24d603880e88b6b 0x1ada49bc2290a45 0x19cc4924939820a) (w 0x24f608586ae9277 0x98e131818504cd 0x2482133c8110409 0x17162e2866d0ba2)))) (q (q (q (w 0x5a42dbc5b705b5 0x250614583a2927f 0x15244a1c8db0725 0x16e40b249458522) (w 0x25261c1839e928f 0x1b0a2cbc3e30b2d 0x3f4361494b81a6 0x19dc316494d8d46)) (q (w 0x253e27b84508cef 0x17343188951840e 0x19d433785e10cc6 0x254e27a84668b9b) (w 0xb7a4aac3e30729 0x22043184957916a 0x256622a85431103 0x256e1c484190765))) (q (q (w 0x11b44aec80f0759 0x7dc0a3821092bf 0x19b431d4961830a 0x2596090821892c7) (w 0x3e24b3c8ef05b5 0x13d42354969834a 0x25b63e882da92d7 0x1364329c6630ca5)) (q (w 0x39a31ec4690c7a 0x1ffc1d64047808e 0x25be1bb82bd0fd2 0x11aa4b8c86d08a1) (w 0x185c27b862b0c82 0x110230bc3ad1262 0x18c2315c3f906ca 0x217422746318cc6))))))) (q (q (q (q (q (q (w 0x217624c85528cc7 0x181a31fc6570c7d 0x171c1cb460792c6 0x10fa498c2d506ee) (w 0x107421f496386c2 0xfec220497386c2 0x10ea4bbc36912eb 0x25ee20c897987d6)) (q (w 0x1dd231cc91f0c71 0x225a48fc75908f6 0x126c2a1497d80e6 0xa4424d895892ff) (w 0x1836489860c92b3 0x862319c6570c65 0x194c2f646578176 0xd5416f84df0bdb))) (q (q (w 0x25ac1d6465380ba 0x259604f89649227 0x1d8a4c0c4ad0aa5 0x18424c1c785057a) (w 0xa441d684530cee 0x1aaa308c445057a 0x19de04f80bb12aa 0x137a4c2c0c3073d)) (q (w 0x8424c3c5410fde 0x262e22f89898a1a 0x26124c6c50d0429 0xc4c220498f8706) (w 0x16362c680029323 0xed24c9c4190769 0xaf430b4995883e 0x1e2c3b48377132f)))) (q (q (q (w 0x34c36549998ef6 0x11a622284689337 0x1faa479c8f30429 0x1406d499d883e) (w 0x23d416d40db800e 0x177e2f085de91eb 0x3e22f0c35509bd 0x111423540298052)) (q (w 0xfd41ce499f857a 0x268e205843a9343 0xe7a4d2c0a712a9 0x18341c949a7804e) (w 0x157c26485368c1b 0x22c42f245378ac6 0x127c14e88b185ea 0x34c36749a98936))) (q (q (w 0x26b628284629357 0x13f42b149af8aa2 0xa443d145618ac2 0xac04245638ece) (w 0x7ee08e81fa810b 0x133a29cc4970a71 0xa1416944cf8926 0x133624984cc85a7)) (q (w 0x111a168c28505a1 0xa0c15744478512 0xe36143838c855f 0xac215ac2830569) (w 0xa0c15942b18506 0x56e08d815a8567 0x12ea25cc4910971 0x124425e44bb8922))))) (q (q (q (q (w 0x51e08c8146897b 0x5220a2c1190289 0x124c43c41498232 0x26c628a851c90f3) (w 0x12aa4d9c5791049 0x122425444ab8912 0x129e24484a68953 0xa7214fc27b053d)) (q (w 0x444098429d84f6 0x131624584c48263 0x4ca14dc27b0535 0x44409a41338222) (w 0x23fe06988fe826b 0x258243dc28310f5 0xc0c3ee4961831a 0x75e0eb86528fbb))) (q (q (w 0xa329c4891351 0x1614001458b8b16 0x16162dd817e8007 0xbd20bfc5bd02fd) (w 0x17dc17a45bb8bea 0x17d62fd82f48b7b 0xbd22fbc5fd05e9 0x197427d42f58bfe)) (q (w 0x13ee32f84fa8bf7 0x16122fdc66d0bf5 0x19942dd45858cca 0xe33380028b77) (w 0x16f20bfc66702fd 0x19842d045bd8cce 0x169633085a48b43 0x17922d5c6610b55)))) (q (q (q (w 0x19342fa45e58cc2 0x179e31185e68beb 0x17da2c5c6230b15 0x17642d745f78c46) (w 0xbf617e80168b5f 0x5a143c287002d 0x1d2400b42838506 0x9e613c80168bb3)) (q (w 0x5a142c285002d 0xbe400b42898512 0xc0e181801685f3 0x5a2fec70b002d) (w 0x1cdc00b45ff8e8e 0x193639d80168c47 0x5a32ec753002d 0x1d3400b465f8eae))) (q (q (w 0x199639f80168cc3 0x5a333c743002d 0x1a0c00b466d8e42 0x5e34d80168d07) (w 0xc1200ac0150609 0x2c182469b8dba 0x4600883048017 0x111a182c6f50d35)) (q (w 0x1bcc2ec4447823e 0x9e636d82788bb3 0x17f2144c11f0511 0x1bc42ff45fd8daa) (w 0x188e37086228bff 0x1972326c6e50c99 0x1c1432f465d8e02 0x198637c86608cbf)))))) (q (q (q (q (q (w 0x199a332c6e90cc9 0x1b6433646678dda 0x19f633e86828cdb 0x1f7200bc695002d) (w 0x9ec329468385f6 0x138623b84e08ca7 0xa1a34ac12912a1 0x131c34dc0110016)) (q (w 0x118a36cc3870fb6 0x212410146dd8932 0x108434d46e18252 0xe1424884af0db2) (w 0xfd41ce87e3070e 0x91412386ac8923 0x7c40f788a68d37 0x82410281270db3))) (q (q (w 0x23cc01281468dcb 0x1f2c3704025842a 0x543a846e190a2 0x1bd63d6800b0022) (w 0x11c41b682a905d9 0x18c44a782028e17 0x150c33a866f0c12 0x872390c1290936)) (q (w 0x4239bc26f01a6 0x155239dc41b0842 0x1d0e25c873f8356 0xe741d183170a0e) (w 0xe7a3a3c3f50fc6 0x126c2f047498516 0x11fc17545e183b2 0xc3441e474d86da)))) (q (q (q (w 0x114422984890332 0x1d5e15e87228ea7 0x228c2af81c504e5 0xafc2c347dd8a5e) (w 0x21261d583af06fe 0x253e20a84130bed 0x25463d282910ed1 0x1a624d4c1ed0e6d)) (q (w 0x15424dac2470496 0xd8421b47438e86 0xe1c14149b78842 0x26ee13786bc9373) (w 0x99e0f682670fc9 0x18cc22849bd84de 0x80c27789bf8b92 0x270624d81290e42))) (q (q (w 0x27024e1c4030ab1 0x842390c72109e6 0x25864b081f7005a 0x15024e0c5e30535) (w 0x1f2c3ea845109de 0xdec1bc88a4938b 0x271e2dc816a914b 0x13d410c812108a5)) (q (w 0x27261cc8393013e 0x27224e5c1a70971 0x272a4e4c8130f96 0x154c2aa82110636) (w 0x8124e5c4fd0a06 0x21c6428881310e2 0x229a2c4c8df0b11 0x157a0a6c14d02a6))))) (q (q (q (q (w 0x12fc26c48df8a5e 0x7dc4b08212939b 0x273e0a8846892c3 0x2746244848b09b1) (w 0x274e089811102c9 0x12aa4eac3cd05e9 0xe52255c5f70c8e 0x145c46f49d7885a)) (q (w 0x276e18d84b893b3 0x11aa4eec4230de9 0x278622289df82a2 0x15524f1c2cb05cd) (w 0xb243e6431b8636 0x279e1ff881893cb 0x87a16fc5ed05bd 0x4432f45ed829e))) (q (q (w 0x1bba4f4c7b30016 0x27ae088811708a2 0x27b624d83d71389 0xaca4f7c09f0739) (w 0x3e41d083190056 0x123c2a043198192 0x27c629585448743 0x12a22b2c5170ac9)) (q (w 0x12242dd89f38c8a 0x12a60cc84a893eb 0x11424fbc5691145 0x70c12c49f9891a) (w 0x11aa0e1c11b0926 0x12241d049fb89ee 0x27f611f89f08743 0x11a201fc03f08d5)))) (q (q (q (w 0x119a0d8c1b50362 0xf401f41b58656 0x27fe134821a807f 0x1542500c445089d) (w 0x12244fc4a038932 0x2816471854293f3 0x196a503c0310505 0x840b34a09888a)) (q (w 0x5400885fe9417 0x4645034a0d8016 0x1224246844e940f 0x284626388a2941f) (w 0x1702509c0150509 0x19920e5c1cb039e 0x1e0c00a800b0022 0x285631c81688f07))) (q (q (w 0x11aa50bc881089d 0x54422289cf0652 0x286e04480909433 0xd761ae83670de9) (w 0xaca11bc23712c1 0xd9e1ce839f062a 0x190a4b0c007016e 0x20c42d84a1d8bae)) (q (w 0x1ecc00a89e89063 0x287e2b689b093d3 0x11aa510c7cb141d 0x28562228151142a) (w 0x239a511c5671035 0x18ba4e4c9c90476 0x113a317c3d70936 0xb345094a258f96)))))))) (q (q (q (q (q (q (q (w 0x443304a138592 0x872513c7a9002a 0x32a514c5db0fa6 0xad417440cb8706) (w 0x12542234a2b909e 0xbac01382e4888f 0x28b615a82e4892b 0x228c517c1c50999)) (q (w 0xc6c51149d993b2 0x217611d885c9463 0x1144234815f09b1 0x131c0d044698caa) (w 0x12bc1ff87e69467 0x144c2b6851c946b 0x6d615d81b4946f 0x28e614784a3089d))) (q (q (w 0x191a51dc3170565 0x129e253829d0bce 0x191e31a88610725 0x55613681550435) (w 0x1b3251ec157043d 0x19242624a3f81fa 0x290621183b28c93 0x84a521c33705a1)) (q (w 0xd6c21f4a458176 0x29262ba8520948f 0x3a2525c56f10e5 0xe8a526c073017e) (w 0x12b42a84a4f87ea 0x294e22c874294a3 0x178252ac02501d1 0xb4216fc35505be)))) (q (q (q (w 0x285c2a443558092 0x1a5a50bc2470936 0x1b40744a578806 0x296e2b6852494b3) (w 0x148a52ec069050d 0xcd41684a5f88ea 0x14541c583b9076e 0x130415d846694c3)) (q (w 0xc422d814694c7 0x2206440854894cb 0x299e071804501d1 0xa762c085e30539) (w 0x1f02534c83708d9 0xa44306496b92d6 0x2bc05c85fc8c1b 0x1f043ff88d894d7))) (q (q (w 0x29be237851e94db 0xe0c1dc4a718ada 0x29be2b98a6e94e7 0x119a53ac19b13e9) (w 0x1fd45374a77901e 0xe0c1cd47f5895a 0x29e628988de94df 0x217a53dc8f314c9)) (q (w 0xe6a53ec4450522 0xfd42ac4a7f854a 0x2a0e1b684ec9503 0x1142542c663072d) (w 0xdb421f4a87888a 0x44c08a821a9513 0x2a360f682049517 0x1c82547c1050d71))))) (q (q (q (q (w 0xbc1ce4a91848e 0x6ac1324a938736 0x2a5e4098392952b 0x281a44bc071112d) (w 0x281e10c821303f2 0x812547ca8f0e81 0xa9c1d14a9990aa 0x4f410c4a9b818e)) (q (w 0x20c3ef4a9d844a 0x2a7e02a82da8107 0x2a8620e835b0871 0x2a8e26384210ac1) (w 0x812552c2a905cd 0x69c0a24aa7814e 0x2aae03d80e49553 0xa06140827d13bd))) (q (q (w 0x28b2556c2a5073d 0x8ac4204a2d892a 0x251e4a386369083 0x18da557c363087d) (w 0x14041cf4ab18c12 0xedc19a83b89567 0x2ad628a83b6866b 0x28da55bc2290425)) (q (w 0x159c53c4ab988f6 0xe7418a839e94f3 0x1c7c0a889229577 0x2af611582290e12) (w 0xeda55fc3f30745 0xed2560c3b3009e 0x2af435c4ac3859e 0x14541c18ac08d73)))) (q (q (q (w 0x190c2eb86b8957b 0x15e428e42818502 0xee2562c5150d73 0xac42304ac781b2) (w 0x83422f48b99172 0x140422c851c841b 0x157a527c7e3149e 0x144c517c55b145e)) (q (w 0x2b2e0a888fe9593 0x279a566c5131081 0x2f44264acf8706 0x2b02569c38315a3) (w 0x10ea56ac4fd0a0e 0x26442ac4ad787fa 0xf1e1e3887495b3 0xb9a43ac3650871))) (q (q (w 0xe8a56dc3650546 0x2b7e0618add854a 0x2c40fc838b0139 0x21a4008409d81ae) (w 0xe1c1ce48698776 0x2b0e06c8ac295c3 0x21a2385c0730e15 0x1a406c82cd15b6)) (q (w 0x2b6e0d684ba90d3 0xe5a571c3871559 0x14d41e44a999532 0x1ec1754ae58836) (w 0xe6c283855095cf 0x234a574c30f0626 0x8ac38448d38492 0x1d3c1408a4a8e13)))))) (q (q (q (q (q (w 0x1d3c3aa8a4b0e12 0x1c2611485208503 0x2b02575c1ab0975 0x8ac2904aed8712) (w 0x2bc6115883e95df 0x1522579c1d509b9 0x91c1014af5848e 0x2be6066821c95ef)) (q (w 0x184a57dc0bd108d 0xa045474a25944a 0x2a3e16883b28503 0x211a57ec0cd043d) (w 0xe241db4aff8186 0x1184554845c9603 0xbb2581c50b1553 0x2cc5714b0586da))) (q (q (w 0x2c2603480e6960f 0x10f2585c05501cd 0x1482586c40b0686 0xf2c5014b0f8ace) (w 0x15b42904b11889e 0x2c560ff85fa9627 0xe6a58bc5730a3d 0x30c10a4b1987ea)) (q (w 0x4f405882149637 0x2c7e03d80e6963b 0x28ca508c4211421 0x28ce2b882f706c2) (w 0x4400580150c99 0x2fc32647738ee6 0x2544534b218162 0x86c0aa821f04d6)))) (q (q (q (w 0x4f40fb82109647 0xaf40b082da964b 0xc40a24161933e 0x117c22e81a3164f) (w 0x20e42a885051653 0x19ea595c573095a 0x1632596c10d020a 0x239a597c0a30152)) (q (w 0xd940084b3187ae 0x8cc0c84b3386b6 0x2cd62aa85510356 0x1ea63d4800b144d) (w 0x290236cc6d90409 0x2062513c5170712 0x17b4099481987e6 0x16fc2c585ab01aa))) (q (q (w 0x66c2a445ab8b82 0x71c19f84cc8337 0x9340cd8202838f 0x274a0cdc7d510a2) (w 0xaf40ea846b0c72 0x45c089846f0dee 0x2cde28987029483 0x2bde088811515ed)) (q (w 0x2ce62ea88990f89 0x1ac259dc7e501a6 0x176c13b4b3d820a 0x2d062b78702967f) (w 0x1ac45a081050dd5 0x15e459e86ea9683 0x18461bb8610967b 0x16e45a1c1d513a5))))) (q (q (q (q (w 0x25764ae846a968b 0x44c5a3c2bd08d5 0xa442294b49822e 0x2d3608b81111697) (w 0xeca5a7c40b0755 0x20fa5a8c3750816 0xfd457f4b538aea 0x2d5e287821496ab)) (q (w 0x1b7a5acc0d30d61 0x2d7623d8b5b9692 0x8a45afc8730e05 0x2a2c13786b096c3) (w 0x2d865b086fa96c7 0x262e09e84791315 0x1bea5b2c5d716c5 0x1b4a5b0cb610ace))) (q (q (w 0x2d843814b679686 0x2da62b3870296c3 0x147a5b5c229107d 0xac25b6c47d0ada) (w 0x8a442242b1862e 0x11445b2863696df 0x44423b86ef0936 0x2dbc5b086ff022e)) (q (w 0x16c43e98b6296cb 0x2d9436981d513a6 0x1bdc2b68b6a96c7 0x147a5b1c70316c6) (w 0x18da5b2c5130ade 0x2d1624d8451168a 0x11d436986f70dde 0x45c088848108f6)))) (q (q (q (w 0x2d125b8cb610dfe 0x2d8437f81170222 0x1c0c2b68708968b 0x29043778b450dee) (w 0x1b9c5b886df166e 0x25c45a44b4596c6 0x11dc37b86ef0936 0x1b7c5a286d308fa)) (q (w 0x1bfc08b811116e2 0x25c65b186e716c2 0x2d1629185031635 0x1c0c5a4c513126d) (w 0x2bda4b8c6fb12e2 0x2d864b886d710a2 0x1bbc4f5849b0ded 0x1b5a5b1c47708fa))) (q (q (w 0x28da5b8c97115ee 0x2d0c37b4b5d96ba 0x8ac3698b5d16e7 0x18ec2d987030df6) (w 0xc4c22e4b7596c2 0x1b4c47886ee96ef 0x1b5c089884108ea 0x2cdc2918b5b12e2)) (q (w 0x2dd45b0863b0b66 0x2d743814b5b8df6 0x18ec5ad8b5d8dee 0x1ac25adc6fb16c2) (w 0x21b45a646b19246 0x11bc36f86ef133e 0x1bba5bac11308f6 0x80a5bcc6df169a))))))) (q (q (q (q (q (q (w 0x182454589d304ea 0x1472545c5d70b72 0x2dee37d8b37966e 0x2d0c2d887d30d61) (w 0x1b4c5bd8b750dee 0x1b5c37d81130456 0x2d7c37d46b192e2 0x290436f46b18d62)) (q (w 0x1bec5a086b09483 0x2d0e1fe85548d63 0x80c053823b0d26 0x1b5c0888115040e) (w 0x27c4a04b5f92e2 0x2cde5a08b369283 0x29025bac6090c85 0x1482520cb3708ea))) (q (q (w 0x27c5a0828b1566 0x18243e5820708a6 0x267c11586430c76 0x120423b86df0dde) (w 0x45c08881150226 0x1b8c59b89710dae 0x4545454ab38d62 0x1b4c4b886d70222)) (q (w 0x224c5ae4a8b9566 0x44c28385530476 0x2acc3698b69022a 0x12643218b5b0dfe) (w 0x45c545863708a2 0x2cde4b886d70222 0x170c3e98b59043d 0x2cdc1cf809f040e)))) (q (q (q (w 0x2a2c31b84530516 0x45c08881150226 0x25c436b86b10dc6 0x1ac452086ee8d63) (w 0x382358cab30da6 0xcbc2204a4180f6 0x1ac635886fa9517 0x2bc2559c8550729)) (q (w 0x2cde35886e7167a 0x1474237847b16f1 0x1b9c28a85c90c66 0x9d44e94b598d62) (w 0x18dc2eb85b91176 0x11ec37786df169a 0x2d64101851d08de 0x145408881150226))) (q (q (w 0x2cdc36986b10dce 0x2cde5a089710dae 0x59c22982d708d5 0x172443588fb0c66) (w 0x45c08881130b86 0x27c42686928227 0x80c10386ff048a 0x1bbc36f811315ee)) (q (w 0x2cf44d8846f08f6 0x25c436b8111022a 0x1b9c59b86e30706 0x8ac42241138d62) (w 0x44c369847d022f 0xba2089c6b10dce 0x27c3a446ef856e 0x1b9c5b48af08e93))))) (q (q (q (q (w 0x17241014b378d62 0x75412289d311f6 0x2b443498b370da6 0x25c436b8111022a) (w 0x1b9c1c181130dee 0x2dc437f46938d62 0x2d8c5b34b378d26 0x16cc59b85c90c66)) (q (w 0x1bfc08986f716c2 0x2d044d846938d26 0x1a4e35886e70d26 0x172447d811316e5) (w 0x91c1eb8588966f 0x1ac408b86e6967b 0x2de208bcb370da6 0x1a4c37184770902))) (q (q (w 0x18cc59b86d3022e 0xd4436f41178b92 0x1bac4f5847509be 0x2d7c24c87cb0cb2) (w 0x14bc51185b30b72 0x80c38189d30476 0x45457886d303aa 0x1bdc35886e70222)) (q (w 0x1b5c34986e30226 0x4465a0811712e2 0x1b5c0888af70dfd 0x1472088c11712e2) (w 0x1b9c28a81111682 0x107c21d41118d62 0x13b419884ce8227 0xfe456c411589ce)))) (q (q (q (w 0x133e1b9843e822f 0x1bea273c3690881 0xfdc1ce41118222 0xc7618e8ada8d27) (w 0x2c82358c3831569 0x144c58746d38186 0x1b7e2b889b68daf 0x1fd2371c31115d1)) (q (w 0x89458e46e78ae6 0x1bde1148b448dd7 0x2982341c3ed0d05 0x14bc518400d801a) (w 0xc061808a328df7 0x12aa248c5710921 0x145c4ec44ab8912 0x1c0e2898a708dff))) (q (q (w 0x2582375c1f90dd5 0x159c37d47f5870e 0x25862378b2a8df7 0x25c6174802f1455) (w 0x229459789d50725 0xb6c1a5834500b2 0x26de08880a905b2 0x274e1e683d505e9)) (q (w 0x212a45fc445117d 0x1f8620180c90fc2 0x229a425cb15072d 0x6cc1178095007e) (w 0x87c0b282070406 0x175c2dc86091176 0x6ce088815103da 0x6cc0b281970405)))))) (q (q (q (q (q (w 0x5440f685b90c12 0x6e44188164832f 0x6c64e781510362 0x8c01f80950b15) (w 0x1f4c1038453043e 0x16cc2d888510f96 0x4a4222828103da 0x81a0d9c11102a2)) (q (w 0x7b430481970036 0xdec27d41978502 0x12a42c5829b0a52 0x7c16b830d09aa) (w 0x18dc22984510ea6 0x59c0b2803b032e 0x16142f386450366 0x11ac50c82810b82))) (q (q (w 0x7b40d8844502a2 0x4444e7848b0252 0x14b41c084fa8363 0xa6c45284fa8367) (w 0x17e44fa85e50a56 0x27020dcc111061a 0x6cc27d858106f2 0x6640d881b90a5a)) (q (w 0x114416b830d09aa 0xa040cb863708a6 0x5944e7848b1432 0x54423581670076) (w 0x1f020ccc111088a 0x6e630281b38f9e 0xe4a117c12f040d 0xa6e1bb829112ae)))) (q (q (q (w 0x228a14ec1110539 0x215410442d78ad6 0x154c1e5823b072a 0x11f458b43798aa2) (w 0xe06303899e86f7 0x17bc319816108a5 0x2364302860b10d6 0x2c6a254c44506ee)) (q (w 0x1404281898514f6 0x135611480c30a42 0x23641cb8b2f13a5 0x2ac422944fb8222) (w 0x116c159452d840e 0xaf4233445b8062 0x2832303c4450bcf 0xfa41fc86458f3a))) (q (q (w 0x6ac59a85368ea7 0x191420d88a30992 0x1d4c4108551095e 0x14bc378879d1422) (w 0x14de20f84ce8993 0x197a112c2251489 0x105a3a9c0d901ae 0xeb230fc5bd0c3e)) (q (w 0x287410f479d857a 0x7d410f4831933e 0x168c05548a7819e 0x29624abc1110b02) (w 0x2c407149c1817e 0x10443c549d581ae 0x22cc4bf49d98da2 0x22064408a869167))))) (q (q (q (q (w 0x42633d81090d21 0x42407f81030cf1 0x2c00a867c8207 0x10ea084c6890022) (w 0x159c45146799516 0x10c431387c48d13 0x3544ab462787ae 0x108421e49eb819e)) (q (w 0x28a413b49f586b6 0x13402883b4941b 0x11402483b49433 0x14542b9851c808b) (w 0x1b9608886e49453 0x16020a6c1110299 0x44400145818222 0x229608888a48007))) (q (q (w 0x161a2c6c1110b19 0x4442c545878222 0x170608885c08b17 0x16122dfc1110b7d) (w 0x4440bf45858222 0x2126088884882ff 0x72a41ec1111079 0x44459141cb8222)) (q (w 0x1b6608886d89463 0x16aa519c111165d 0x2e43a841118222 0x162c2e045ab815e) (w 0x1dfc0948710948b 0x120403d817894b3 0x29c603b817094c3 0x167253dca3305e9)))) (q (q (q (w 0x162c2d6459d8b02 0x144c3444a8b8266 0x2b661a884dc956b 0x5400580110ccd) (w 0x163417a4adb8f22 0xd1415c82d895d3 0x81e0948206868b 0x3e257bc4a31079)) (q (w 0x113a587c1ad0356 0x114070496792ce 0x1140294b1b81b2 0x2a2a022c0d91432) (w 0x14e10182050042 0x6260c0818904bd 0x2866207840d0bf1 0x2ba2545c245154d))) (q (q (w 0x3041d14b1d851a 0x143c4c24b21854e 0x30c5338213140e 0x39c04b80e89647) (w 0x173e2e781689657 0x1442597c1511175 0x145452f41fb83f6 0x2af41c18a8e966f)) (q (w 0x128441e4a8f8a2a 0x2d1623a85249683 0x12a24a3c94708a1 0x3040744b4d8522) (w 0x2d6e15e82d896b3 0x2c9e22f8b2708b9 0x11a5aec0cf0755 0x4143644047809a))))))))) (q (q (q (q (q (q (q (q (w 0xbc04c82848d93 0x2e405782848133 0xf842fc4b5f81c2 0xf4e2c3895707a6) (w 0x15724abc04f05a5 0x1b243c8856f04e6 0x63c0c58493092e 0x9920c5c7ad0a26)) (q (w 0x63e10882150176 0x124e0f781f10299 0x25aa24bc291117d 0x167403046c9857a) (w 0xb1c06a89128b3b 0x14a41e885408f23 0x244e06985948f5b 0x1eca4b5c9fb0435))) (q (q (w 0x140c108418b8316 0xee41aa80e08f67 0x27ee04f80e886ab 0x156a5b0c4c31079) (w 0x75459f455b8a26 0x24a44644b638fa6 0x2da6319844e96cf 0x19c4435863108d1)) (q (w 0x11a622286690cde 0x179a5b8c3770725 0x23bc16c4b73906e 0x14a441e4b79889e) (w 0xe7c05e840896f7 0x2f40714b7d8736 0x2e062138ac896ff 0x80a5c1c8db11b1)))) (q (q (q (w 0x1f4c5974b858252 0x2e2613b85db170f 0x2e22025c04b05a1 0xa441cb4b8983aa) (w 0x2e360f782029717 0x11aa5c7c1f30435 0xa642294b91829a 0xdbc21c4b938256)) (q (w 0x2e5e0ea84de972b 0x150a5ccc1d504ed 0x9da5cdc52b0482 0x161a5cec24903a2) (w 0x52c5a34b9f8076 0x31e063866a968f 0x22ea335c0d50b0d 0x1e420afc27702be))) (q (q (w 0x4840b8479182ae 0x65c0b34ba18296 0x161a0cbc129088a 0x4942e04ba38152) (w 0xcac19184dc974b 0x2ea62b588de974f 0x17d62fa861b07c9 0x275a179c2f307c9)) (q (w 0x59a1f2c81306ee 0x14ac2a140418082 0x275e26b87a68c37 0x241a5d5c14d11e1) (w 0x186a5d6c489091e 0xae45744baf847e 0x6c5054bb18526 0x123c246865a9417))))) (q (q (q (q (w 0xc8419484d69767 0x48c12182088643 0xf7c1e885f88653 0x1d741fe869c976b) (w 0x2e361208b8c976f 0x196a179c2ef05e5 0x1502118c21b0462 0xff43534bb989e6)) (q (w 0xafc5d84bbb8f1e 0x3445194bb1851a 0xa345d882f5075a 0x27a25d8c0a306ee) (w 0xec02049e98a62 0xf401b81668077 0x5a201dc03b075a 0x33c1d6404180aa))) (q (q (w 0xafc02c82da977b 0x2f060a8846c977f 0x21ea0c8c18b0321 0x62c270487b8316) (w 0x22f60c588bc89c3 0x22a2472c18b11c9 0x62c0d048a98316 0x9660c582588343)) (q (w 0x42005c18b0015 0x62c00a40118316 0x1cee0c5873a802b 0x21a2509c18b1425) (w 0x62c59a48698316 0x62e0c58b32966b 0x8c2599c1f30cb5 0x14ac599423183e6)))) (q (q (q (w 0x2f0e005866c9667 0x17025e2c3270c3d 0x9c430f4bc784da 0x5432e4271907a) (w 0xd6c0c5800b1793 0x162c5d24bcb86ca 0xc9c19182d8974b 0x2f363ff879c8647)) (q (w 0x2f3e03d847f1609 0x2f0e00a80111785 0x2f4608e81190429 0x187a5e9c19b00a5) (w 0x6d627783c1036a 0xbc617782f1082d 0xf0600580150bf9 0x80a5eac07d0065))) (q (q (w 0x445e44bd789e6 0x65413b4bc98016 0x17020cac20300a6 0x15125ecc23d0486) (w 0x1ec3a64bdb97ae 0x2f7615f83ac8e9b 0x1ad25efc44508a5 0xeb25f0c69701fa)) (q (w 0x2b5a377c0cd0dde 0x3545ee4ad78ad6 0x2f9624d845497c7 0x1a025f3c0fd0d2d) (w 0x34c35b4be98202 0x2bc05c866697d7 0x7740f0819097db 0x1894519839683c3)))))) (q (q (q (q (q (w 0xefc30f84170616 0x3460688bdc8617 0x2f7633f8b950e19 0x109a5f7c3a513b1) (w 0x2fc646f89010676 0x2c00a8011002d 0x1a1c375867c97e7 0x2fd6033807700e2)) (q (w 0x2fde35e88d90d89 0x13ae1b6847f09d5 0x2fe6121812d0405 0x1aba1e0c0110781) (w 0x2c7c3b44bfb87b2 0x564033817097fb 0x2c761498b1c82b3 0x28c05485871769))) (q (q (w 0xea25ffc3970726 0x24b24b6c2bd12da 0x203c4cf4c018176 0x203c3ce4c038f3a) (w 0x2896512879c901f 0xca602c47716c9 0x1b32232c465063a 0x42c00b4c078822)) (q (w 0x302e49c87289813 0x3036355810b0f29 0x201a607ca3f0d55 0x15d45a14c118ace) (w 0x1cac1c089309687 0x13bc22188dc8703 0x17843f7897e91bb 0x76c0ee868b0f6a)))) (q (q (q (w 0x304e0a58c029263 0x1bd260ac3eb0de9 0x2a7a60bc36306d6 0x52c30a81710bde) (w 0x1844601879d0242 0xa441bb81dd057a 0x178403b868a953f 0x19c4090865502e2)) (q (w 0x24c64bf893112b2 0xa441bb84ef1449 0x28946098930944b 0x239454f87b50936) (w 0x24c637e83770476 0x864512c1210c21 0x1d9406680bb1262 0x24c41124a9f9802))) (q (q (w 0x1b343a880d303f2 0x2ec06f807100ce 0x106c1fd86f481bf 0x37c3b242258842) (w 0x5e206fca9f1802 0x414366493183ba 0x2322609c795153f 0x37c6074c19836a)) (q (w 0x306e08586aa81bf 0xddc3088ba11805 0x289410a4ba183ba 0x19c3a881f90162) (w 0x1bf412c8ba100e2 0x70c0bb4a258eca 0x77403d847f09d6 0x15dc37e8259144a))))) (q (q (q (q (w 0x5dc41087bc82ef 0x70e07e86aa82ef 0x5de069817707fa 0x7761bb8bcd11b1) (w 0x13ae366825b0385 0x12e421081850fb9 0x272c1f483f90dea 0x1ef42b588211036)) (q (w 0x13ac3ca87bb0892 0x1b343dd879502ee 0x37e06f86cd020a 0x5c20bbc3770f39) (w 0x4f43458bf503b6 0x88c0a581010f42 0x5dc30c85d704de 0x23940bbc1eb0d9a))) (q (q (w 0x2ec3b28219042a 0x1e8409e86fd1802 0x852111c3e30d56 0x2ec472876502ee) (w 0x1e8409e86fd1802 0x262c3b24177981e 0x19cc2a4849912de 0x19dc35588610496)) (q (w 0x5dc54e809f0176 0x5de11187a106ee 0x5dc111c0d30d99 0x96c32b417781be) (w 0x1e8409e8c0f09d7 0x12d40c846578f76 0x19de47b8190896b 0x37e06f81770cad)))) (q (q (q (w 0x96459289890ced 0x5de0ba81790376 0x151232bc0cf1639 0xb7c33046779706) (w 0xc0c084847d0522 0xbe449b865d0c46 0x7e402a807705fa 0x8540748a670a06)) (q (w 0x42605d889717a2 0x1ee43d9847d126d 0x292c33b89250476 0x23de46c88610ce6) (w 0x11f44c4c5790a49 0x182c2778b689317 0xf8c24d88d911ee 0xddc14886af0f72))) (q (q (w 0x292c3b4898b1496 0x42652581090f7e 0x1da43dc82df0d1d 0x1d9a16fc44912a2) (w 0x15403b82df0c22 0x2ec07180e9019a 0xb7e090898b1496 0x1abc3dc83e30f91)) (q (w 0x1b3a47bc98b0ed2 0x23dc512c6ad01fa 0x292c084812105be 0x129457b410981be) (w 0x25140d785290a56 0x86411d88e50cee 0x238c49242df8176 0x23de0908bde91c7))))))) (q (q (q (q (q (q (w 0x3062498c47d1261 0x1f3c435865b0fda 0x111415e844f0c5a 0x1e4c24d894507be) (w 0xa441bb879916da 0xb7c2f5834495ef 0xa4457b83d71662 0x2f4410c823b06ee)) (q (w 0x2ec10a81eb0a06 0x2c9648d875c85bf 0xb7e06f828105be 0x84c5b4c1eb1411) (w 0x2db43c989590476 0x14fc57b49598a26 0x2f94316895909e6 0x144c5b687930f92))) (q (q (w 0xa4405d83770f32 0x182c3198bde8a7f 0xa4429f83d711b2 0x104435e453f86ee) (w 0xa644f587c50f93 0x19bc40b89598726 0x3bc1bb892511c2 0x2bde4f6861307ae)) (q (w 0x18d443089590729 0x184c57b84ef08a2 0xf5c3b1859313da 0x1da43ae851316da) (w 0x3bc16f81210a7e 0x112406f828106ee 0x42c3ae42df8212 0x19cc471453f8d3a)))) (q (q (q (w 0x126c30588610c66 0x2db41f1879311b2 0xa443cc86a30a26 0x27b6033865e92b3) (w 0x11f45b681e102f2 0x8ec5b4821095ef 0x84646c86050cee 0x4c400e82bd05b5)) (q (w 0x114c17a84a50b5e 0x13bc294844f1472 0x18cc140815d0422 0xd141bb88d90c16) (w 0xa441eb89c90bd6 0x2364305863311ee 0xddc148895907ae 0x1e442c6413181be))) (q (q (w 0x14fa108c7c305ea 0x4c608482df0262 0xb7e03880670cb9 0x1e742d7c02113d5) (w 0x1f2c3e7839708a6 0xb642f585e91026 0xd441bb8445057a 0x1efc2898b6d0f6e)) (q (w 0x158c3b3828101de 0x1e5c48787970892 0x42606f81090262 0x225c3d286eb0cbd) (w 0x4c605d8a4b14ce 0x117c2b1c3170975 0x11dc381889788c2 0x24c247bc78d0f32))))) (q (q (q (q (w 0x1a1a487caf700e2 0x17fa498c1db021a 0x7e44988159126a 0x2f4410c88e5042a) (w 0x11dc44b49318176 0x7e447b890f1262 0x239412882570a06 0x2f4410c898d042a)) (q (w 0x41436248978176 0x4f4487c78d11ef 0x42406f8131112e 0x117c0fb8a948263) (w 0x11dc54e898d042a 0x292c3d24897827a 0x24d6085878c9263 0x225c498c6a51262))) (q (q (w 0x1184158845e912f 0x1e9423b893709fe 0x1a924acc38f1496 0x110c235498d926a) (w 0x21ac0a584e1057a 0x144c30281750a3e 0x199c3cc895500ce 0x11dc1bb875d0d46)) (q (w 0x19c5a3817492ab 0x11dc5a449c98cbe 0x28e44e487689473 0xe54302886b11ba) (w 0x263423b895507ae 0x27c05880bf12b2 0x4240988377112e 0x4f4498489781be)))) (q (q (q (w 0x42406f8131112e 0x2ec47282188263 0x149427f84e0912f 0x1bac16f8477126e) (w 0x37c08481310f46 0x4c615a82ec8213 0x6ec4b8805102b5 0x12045308175042a)) (q (w 0xad6420850300f6 0x28ac17b832d0261 0xb4c02780e68263 0xad409d8a2b0262) (w 0x13fc29284e1056b 0x424240884100f6 0x42606f83a5071e 0x18b216fc10b0d39))) (q (q (w 0x2b24227840b0b36 0x1d0c2a882f70932 0x252c0ee44e18ace 0x111415e84e10796) (w 0xddc3ae87990522 0x1aba2cdc2150a12 0xddc1e583d909c2 0x134c1a58a7489c3)) (q (w 0xb64229844f081a 0x18cc46487c30c0e 0x182c3e7886b0bde 0xaf427088d90c0a) (w 0x14ec1bb8291088a 0x11f42cd82df09c3 0x292428484eb0502 0x1da246ec2150a06)))))) (q (q (q (q (q (w 0x147c2b3859b09c2 0x142452488dd162e 0x13ac14082150a06 0xc4c21484368b37) (w 0x1d0c2a882f705f6 0x113c26982d891bb 0x254422282bd0c0e 0x17bc31987690f72)) (q (w 0xe54302860b10d6 0x292427e88dd0796 0xe942ba8a4b1316 0x15cc29248e586ee) (w 0x1a243dc493188fa 0xb6425f840b09a6 0xaf4303844f1192 0x21ac2f78633088a))) (q (q (w 0xe5c302860b0f9e 0x27c29f83770522 0x5624aac4eb06f6 0x94c12c84e103c2) (w 0x1da43cc865f0e0a 0x255427e85130f66 0x27c05880bf11ca 0x78627582810b36)) (q (w 0x1e7416c840d0cad 0x2f8c15e87c10f86 0x292449a425386ee 0x13ac35282150a06) (w 0x76c083868689c3 0x29244e5825902b2 0x1a9437885751316 0x13ac352893509d6)))) (q (q (q (w 0x138405880bf0bfe 0x23bc474415983c2 0x76e22282bd08a6 0x2364191801b07a5) (w 0x17c443088c905b6 0x35431686350f9e 0x29f43088453019e 0xa441bb8445057a)) (q (w 0x78609082810037 0xc8e37d84b91445 0xb7a1e9c64708a5 0x4dc3b4832304b6) (w 0xdec524875d02b2 0x37c084815903c2 0x166e0b680e889c3 0x1af2323c5750a4a))) (q (q (w 0x78434e865781fa 0x564270882b04b6 0x29f20f0c0df0212 0x2ec472853f06ee) (w 0x56409081e1013e 0x1e920f0c0df0212 0xdec09b825b0646 0x3fe07f86c4826f)) (q (w 0x1e3407f81370d49 0x191c49a40ff9492 0x4de415825b0d4a 0x24d42ba898b1395) (w 0x4dc05d820f0d4a 0x37c0ac81e101fe 0x219c0bb40ff8212 0xa2445c4137827a))))) (q (q (q (q (w 0x1bac09b807100ce 0xe3c07f8477027a 0xad207fc10901be 0x3fc240807b026e) (w 0x37c1d2838f0212 0x117c01782b081bf 0x13fc281821508c2 0x144c2b3886481ff)) (q (w 0x1f3c43582108213 0x117c1518aea826f 0x5de24f8b4082b3 0x11144b389111509) (w 0x1cac39183770eae 0x262c397849b0b8e 0x78639587310e52 0x11f4397835104a5))) (q (q (w 0x6ec0ad420f8e62 0xac60ba817902b7 0x52e0ba814b133d 0x15403b83530535) (w 0x6c090814a8537 0x182c2f7820f10d6 0xddc46c86050f9e 0x37c1eb829b0502)) (q (w 0x37c395872303c2 0xfac1fd80148297 0x37c0a5873283c3 0x83e52587348297) (w 0x182c3e785ef04a5 0xf5c1bb83930c0a 0x402f429b86a2 0xb74085810d0156)))) (q (q (q (w 0x28642f785a10b4a 0x1e74313896f0c2a 0x2d9a000c3d706ee 0x33c06a85871432) (w 0xf5c39187570002 0xd4414d828d0526 0x1ca439a87030e5e 0x1ccc140815d041e)) (q (w 0x37c398814b0e46 0x2ae33183928003 0x2ac43084ef1275 0x1cd20a5c49b0726) (w 0x406f8731159a 0x1cc436b87348003 0xe4a000c0df0002 0x57440540df9622))) (q (q (w 0xc9426c40018002 0x1ffc5f1429b89be 0x150215ac37711b2 0x2ac43084ef0ce6) (w 0xc9625182970726 0x14721a9c26f0d6d 0x21921bdc5130ade 0x136623b813d01fe)) (q (w 0x1bd2270c3fb1829 0x1ee229fc41b0842 0x13622d0c7931496 0xa4405544d9844e) (w 0xfa41fc8bc28157 0x184c409884a8b4b 0xa441bb879d0c22 0x7fc2294611888a)))))))) (q (q (q (q (q (q (q (w 0x204c3e585fb072e 0x28cc097885a83ff 0xf7c5da82f50b0e 0x15c43de462787a2) (w 0x198e4de86cc8c8f 0xddc4bf8a090cd1 0xc84138468783da 0x2fe41d687c504da)) (q (w 0x1f3c3288271843a 0x18b43e585d70c12 0x285c22783df0c6e 0x13bc0f6849b06ee) (w 0x1bae12386870a52 0x18243e7865504e1 0x19d433486710bae 0x187a138c1ed06ee))) (q (q (w 0x19541d687c50642 0x8142e185c90f9e 0x9c457a8391137a 0x1a1c29486eb052e) (w 0x7b424d824706ee 0xae42f888e884e3 0x113c3138635068e 0x91c1bb8291128a)) (q (w 0x88c13846eb8936 0x1ffe000874f0856 0x1eec3d086470f6a 0x91c34380008c8f) (w 0x2ff2343c7b90002 0x33406780d50dd6 0x1a1c27787b904e2 0x1a1e21580010502)))) (q (q (q (w 0x212e11585790ade 0xba4176832d05a5 0x15bc42587be90b7 0x15bc3d2484b8c8e) (w 0x24ba323c6471096 0xe44af484b813e 0xb6c1a384d317fe 0x241c2a2839105b2)) (q (w 0x1f5440982bd048e 0x1e7430a85ef0c26 0x404345403986ee 0x219e5318b1c90cb) (w 0x2ffa45cc3650de9 0x55c409863f14c6 0x23f4309861509de 0xddc15e879d0072))) (q (q (w 0x18fc43348e583da 0x1854277852902ae 0x1e7401c88e511fa 0x28c0f68377057a) (w 0x219e4288bd28073 0xeb43e282b90c3d 0xf7c1e885c30f9e 0x23961bb8589040a)) (q (w 0x22642ed80d10329 0x17442ea87d310a2 0x26f439b826f0146 0x4420cac1ed06ee) (w 0x87410189fd04da 0x175c30487d50336 0x7b412386190c26 0x184c3048bd291df))))) (q (q (q (q (w 0x65436649118c32 0x1d3c224815d0eca 0x4ca49ac001048e 0x1f145ce894f0b5a) (w 0x214444c85db0406 0x9bc2e885d50fa6 0x57405486cd0e6e 0x1eec123874f0892)) (q (w 0x4ce3da80cd03da 0x1f3c1d68bc50f89 0x4cc4de82050b86 0x1d3c1bb83df07a2) (w 0x3340f687bb048e 0x2bd414589429277 0x1ec477849f0dde 0x162405180a90266))) (q (q (w 0x1ef42b887b51276 0x11242158377019a 0x11e400082470e9e 0x1bbe32387bb126a) (w 0xeb43e283270615 0x172c01a87cf10c2 0x162410287510b86 0x27c05c80af137a)) (q (w 0x1d3c21583771482 0x7b42cb86ab048e 0x1eec49a86ef0446 0x239201ac6470002) (w 0x1da40f681950072 0x10ac0ae87550f72 0x33400082470892 0x1bbe4de86d08617)))) (q (q (q (w 0x4123830b1096 0x2bc4f680e68617 0x212e11580e30172 0xc2c0f685970d5e) (w 0x15e42b786470002 0xd42b787bf006a 0xc2e04f8a40806b 0xbd22cbc4ff08c1)) (q (w 0x14a451985eb068a 0xa4433b82b51662 0xad61bb83d7064a 0x2cc4101844d15e9) (w 0xf5c12388510faa 0x4341ab42f583da 0x28cc218860306af 0x8443c887c3081a))) (q (q (w 0x84605480a306ee 0x1e62323c0351825 0xad43d246779206 0x23961eb82470b12) (w 0x1e4a477c56d0ced 0x161a138c78d04e2 0xe5450c80a3058e 0x1f3c40b83ad0f8a)) (q (w 0x2bd414c86690cde 0xc94365849b0296 0x41eb81050502 0x33408286c506ee) (w 0x33447782710b0f 0xa040008647006a 0x80c22585428f8b 0x112e42887d50bf6)))))) (q (q (q (q (q (w 0x1ec072809f0b11 0x239411582470ed2 0x1e641eb82810002 0x23963e28647006a) (w 0xae4477c5eb11d1 0x13bc313844b068e 0xddc3758291128a 0xae624d81ed048e)) (q (w 0x35415c8b1f0eb9 0x1e343c98271019e 0x2fda138c2810002 0x205c1ca809f1556) (w 0x1b2c24d8af50cde 0xf5c115800106ee 0x9c415cc8f7020a 0x8ac3e288e50ada))) (q (q (w 0x29b2138c647006a 0x24543cb444b86ee 0x9c4375c0350c4f 0x1f1642a8a8a84e3) (w 0x1b0a3e8c7d105b1 0x574420875d032a 0x11243cc8513048e 0xa0413886470002)) (q (w 0x17ac1294035806a 0xe406a88671222 0x57436586bd06a2 0x1624051810503da) (w 0xe600083d7048e 0x240c289856d1082 0x191c01a82810892 0x2cea01ac6eb04e2)))) (q (q (q (w 0x94e208819584de 0xf8c545880d15e9 0xf7c1e8883c84e3 0x52e148814a8c8f) (w 0x1bae1a889290f81 0x18440ee853d089d 0x184c3e584450522 0x2ffa308c3770f3a)) (q (w 0x204c44c8bb101a2 0x17442ea84150826 0x26f413787e51676 0x1b34068c24706ee) (w 0x1eec3a78001101b 0x7b43e289a4902f 0x1d3443d8bce8f8b 0x223c57a474d86da))) (q (q (w 0x1b3424f826f0fca 0x1e8449d85890266 0x1d943a687b50ffe 0x1eec1238035102e) (w 0x2032099c7950002 0xc2c331474d8e9e 0x91c09988170eca 0x842099c0010f76)) (q (w 0xc9430986290c76 0xf5c2c4837705ea 0x2a7c0994211848e 0xc2e20d86f48267) (w 0x160a192c22b1315 0xc9409945838796 0x11dc34387a48fff 0x4cc01a822b0a4a))))) (q (q (q (q (w 0x20361158a4a8d0f 0x1a1e3ff86870266 0x1fb63f688c10e6d 0x1d9c15e81ed0d9e) (w 0x4343822b0ff6 0x52a343c133006a 0x104436547ff87ae 0x7fc43581b4902f)) (q (w 0x25b42f585e905e2 0x2254312805505b6 0x33406a8a991466 0xaf40f680d1088a) (w 0x1d7411582910c22 0x4123828106ee 0x91c15a858881a3 0x6d6000828107ae))) (q (q (w 0x84426885870571 0x4cc00080d1036a 0xd43fe84490502 0x144c3cc40d18266) (w 0x11dc115851f036b 0x11dc28f42118f1a 0x8ac38186c4856b 0xa0409989030072)) (q (w 0x4cc0688211020a 0x4cc01a87fd006a 0x1a1c31340358d0e 0xb0c5744035806a) (w 0x15ac3de4039858e 0x4ce59c873681a3 0x1cdc36642118822 0xbc606982108573)))) (q (q (q (w 0x137a28fc59904ed 0x1aaa2c3c5c1039a 0x1ef436680fd15ae 0x16663ca840b006a) (w 0x23f207dc0fb0d99 0x2912308c157058e 0x1662312c26b04da 0x7b40994599980e)) (q (w 0x4ce2cc80010d9a 0x16663ca862b0ec9 0x1f0a099c2230265 0x274c01c84c114ee) (w 0x1a1e1bb83d5079a 0x1b3242ac26b178d 0x2acc54548678fda 0xf2c1fe86ab014e))) (q (q (w 0x15d42b38798911f 0x1b4244ac0350266 0x4472c1ed05e2 0x225409980350ace) (w 0x24461158524912b 0xb641c9834d0be9 0x37a2fac6050bd2 0x204c3e581ff0a4e)) (q (w 0x7fe1158a4881bf 0x18ec47484d30fed 0x111454280df0bd6 0xbec5c044d38522) (w 0x1e62474c74305ee 0x29c35741ff83fe 0x237426983fd1253 0x1da423b82bd0f4a))))))) (q (q (q (q (q (q (w 0x1ff42d084fd0a4a 0x1e640ff83250456 0x1a220ffc377074a 0x2324303840b097e) (w 0xa4406f86130c76 0xaf42898377088a 0x7fc2898aee926b 0x4cc44a88e503ff)) (q (w 0x1b1249dc001006a 0xbc4289822b056a 0x7fc49d893503da 0x22540998001006a) (w 0x24ec3fe86bc9277 0x4cc01a81ff05e2 0xd600081ed112a 0x37e222829101bd))) (q (q (w 0xeaa0ffc86b0331 0x35430848d191a2 0x4a414888588c23 0x215e42b83949277) (w 0x250e0a782bf11f9 0x18dc31685b903fd 0x7b4222812908a2 0x8c24a2c49903ff)) (q (w 0xcec46f42318fa6 0x144219dc52f0aba 0x171c25442398472 0x266246fc2d50e56) (w 0x13dc42f494f81a6 0x4a4148893b12ab 0x256613d8b1c9277 0x182c30486330d29)))) (q (q (q (w 0x182410446958c1e 0x259e23a851c92bf 0x5124b6c5310aa9 0x2acc11749718346) (w 0x53c468422f8152 0x2554117414f81aa 0x1d42117c0a90532 0x18a4218498b80d2)) (q (w 0x18fc5c981989333 0x17442e987cb11f6 0x27260f68129088a 0x217c14c858d0d0d) (w 0x1a1e1bb84450252 0x5400580110c45 0x22de15188b693db 0x304a4fec4b10321))) (q (q (w 0x1cc4c54a098aee 0xf2c11781fe9317 0x154c51cc5550932 0x1e94094851d09fa) (w 0x29162b98a3706ee 0x4a42978a391445 0x15cc23d875f0ed2 0x1cd251cc377148a)) (q (w 0x28e4522c7231572 0x29864e48b2e9473 0x2a1a531c811165d 0xde42e484990c66) (w 0x1392536c1290412 0x23ec0b244cb8996 0x80c51885c9039e 0x5444e480a90c22))))) (q (q (q (q (w 0x13f43d88a6d03da 0x15cc1bb851d146e 0x1af2272c1290502 0x29d60f689c90e6e) (w 0x1e92272c23b09c9 0x1d7a272c4e5146e 0x28e4272847b14ea 0x28e655c872289cb)) (q (w 0xae2272c4e51489 0x1cc43d081ed1392 0x67427642b989ca 0x13fc594898089cb) (w 0x11bc2b984ad09fa 0x229c135811089db 0x49c2eb8b2f02aa 0xe5442b860f0246))) (q (q (w 0x26060a881ed06ee 0x291623784ed0a39 0x117a53ac2b90ae6 0x14141ae8b2709ca) (w 0x12b42ac855307e2 0x132c37a44e588e2 0x294420283f106ba 0x97445e8b270a0a)) (q (w 0x11c437e84ad09ca 0x29c12286628997 0x1d9415c84cb0d56 0x29d45048a750e62) (w 0x7b417886b48573 0x11ec51b871c85e3 0xae615c87190e1a 0x13dc0f881ef1721)))) (q (q (q (w 0x26da272c2050997 0xaf431a85eb10c2 0x1ec44a8849701be 0xa0416a83770f4a) (w 0x1836094860c8cc7 0x24ec129c2530d89 0xf2c40349b786ee 0x94c1bb860d0cc6)) (q (w 0x201e4db85730932 0x15cc403881b0cc5 0x18244574663936e 0x4a414884550c6e) (w 0xf4c27b820288ab 0x163430789d30c12 0x17ac1a28bbf09f6 0xa4422a86e10912))) (q (q (w 0x2a414083770252 0x26dc11d82530146 0x6cc31643d38cc6 0xe042d78c0288ab) (w 0x237c0a8801b07b2 0x1cac396828106ee 0xd621e9c2b907a6 0xb64179805d0612)) (q (w 0x187415e84a905b6 0xb6e5df8a330c06 0x155424c83cb0c19 0x27a2179c52f1446) (w 0x2d0c42983598cf2 0x15cc3cc86af07fa 0x24ec053857305e6 0x7b40cc42f386ee)))))) (q (q (q (q (q (w 0x17ac16d458d8252 0x29c179823b0dc2 0x14ec1bb893b0522 0xae41e9828109a2) (w 0x15cc28984c885b7 0xf4c16d878d0f4a 0x16044f9844e85b7 0x35406783e10f96)) (q (w 0x267c60189eb0c76 0x544092812b0702 0x171c46f801b088a 0xb6c396871f0e56) (w 0xb54268853b06ee 0x1fb4361401b8572 0x2fac30b42db83da 0x15cc522801a85e7))) (q (q (w 0xaf43f686b48037 0x6c383838183da 0x2efc27d401b8572 0xddc2f88861068a) (w 0x18d424b43458522 0xd163a787ab068a 0x17c41d48b0d05b1 0x125c31686350f9e)) (q (w 0x1e542bb83fd057a 0x24ec05386ab068a 0x304a1a2c3770522 0x206c3de43d38036) (w 0x15dc1a287a1095a 0xff440187bc87c3 0xf4c2bb83450f42 0xae400d87310e32)))) (q (q (q (w 0x21ac15e8b908993 0xde43028123024e 0xe5427b81f103de 0xddc1e5888f0a96) (w 0x1e84256874f0f56 0xde61f08577068a 0x11ac47a805b0299 0x18ec27b81f103de)) (q (w 0xa2c4388a99057a 0x97c0c981a3135e 0xddc1bc8a510a66 0x1e84256874f0f56) (w 0xf8411d8577068a 0x132439886ab014e 0xae400d871907a6 0x1d543d88baa8037))) (q (q (w 0x126422842b98f72 0x8f427b82b91446 0x16e4094820910ae 0x1824194860b0c66) (w 0x7c411783950c1e 0x2602117c12910ae 0xa0411782b98f36 0xb1c372434586ee)) (q (w 0x53445e846b035e 0x7bc3cd86f10e8a 0x49c09484f703e2 0xd1411d8209040a) (w 0x1814304886b0652 0xd161bb83950c1e 0x1ee41bcc9451445 0xf8624e8a3087a7))))) (q (q (q (q (w 0x18dc0a9859d138d 0x12645438947021a 0xf4c0ea89031446 0xa0405180a9088a) (w 0xde43cc43d38252 0x1e321bcc0a907a6 0xde61bc825384a6 0xf4e19d826914c1)) (q (w 0x224a264c5130f52 0x240c26481ed02a2 0x144c1e944c98476 0xde42648adb0f32) (w 0xf2c1f88405068a 0x27321a2c2530036 0x8ec4af43798ca2 0x4a41ca822f0c1e))) (q (q (w 0x196c0f88686845f 0x2a1c4a3862d02a6 0x1d543d881d5088a 0x149c29787b90f32) (w 0xddc2ac85550932 0x21ac2c643d38252 0x13262e488fb0b86 0xe5c14c81290412)) (q (w 0x4a410485cb10c2 0xddc11783d30476 0x1e9429788e887a7 0xd1400d83a507a6) (w 0x152e213868889f7 0x7fa2cec9450ab1 0x1ee42d7c52f1406 0x152c3e583788b8f)))) (q (q (q (w 0x126417b82fb150e 0x14bc28985510e86 0x75409483a51206 0x1e621bcc0a90b8e) (w 0x13ec05483790b5e 0x94e129801b068a 0x1abc51184990d29 0x4a4104823b048a)) (q (w 0x1a921a2c60f0c12 0xd144c643798216 0x1e3446286a489f7 0x152c1e583d28a97) (w 0x6c1bb84fb072a 0x18441f043d384a6 0x7b44e4815103fe 0xf8635486a50d4e))) (q (q (w 0xf4c05380a90502 0x94e00d837704a6 0x14bc410823b14d9 0x167227dc7b907a7) (w 0x12740a6454b87fa 0x7c40f788f1150e 0x149c32d88fb0c66 0x82453685c30b92)) (q (w 0x217c14c854b0476 0x4a43aa87b1088a 0xf4c1bb83fd09f6 0x1d0a0a6c3fd06ee) (w 0x1e940f7c52f0c56 0x6c1fe814d0ebe 0x1334480414d84a6 0x23ec0a888f083e3)))))))))) (q (q (q (q (w 0x167411d82090b92 0xf2c1cb84fb0532 0xddc094822f068a 0xae63a282b8845f) (w 0x62417b8b3503e1 0xae41e588210e86 0x1bc43d2852f0a26 0x94c00d814d045e)) (q (w 0x15444c88742829b 0x23743158358845f 0x121215cc3fd0ed2 0x14bc1bd87430c56) (w 0xff400d83a50572 0x2a414083e104a6 0x6c1bb814d014e 0x1c741fe81ee829b))) (q (q (w 0x9144de86b483df 0x1c4c0f782538d2e 0x1c4a15cc70d05e2 0x29c34b82f103de) (w 0x6c0a6870d0572 0x159c2ba8676829b 0xae62c58bd883df 0x1e4a0a6c1ef0299)) (q (w 0x184c01d42f1923a 0x144c28e403b8b66 0x1ee41acc475068b 0x14cc25a43d38ec6) (w 0x23ec44f859687c3 0x81454c85c90516 0x7b41e585550476 0x144c3d8898102a2)))) (q (q (q (w 0xddc23a851d09fa 0x1af225ac1d50892 0xf2c2aa823b137a 0x1d843b4852f1302) (w 0x6c1e98281096a 0x1e621e9c14d0892 0x15d425ac56711ca 0x246a1e9c3d3099b)) (q (w 0x10142a8435986b2 0xd6447244fb8966 0x102c49388d086b3 0x7b41fe843b02a2) (w 0x27b22a5c7990d5e 0x13ec33c843b0836 0x11d43ae869d176e 0x152c29785130a3a))) (w 0x29c0a6837706b2 0x1acc4cd07a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,761166616981053492),(1,1769950938648330244),(5,119860593524869),(6,1121514518138241171),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,9335137967774550909013),(18,68915560935102388437680265),(20,8117414159882394960005),(26,92915846799445),(28,262470492369517728869279481860),(29,15348082927576656674823),(31,196819158228999),(32,1333140809469730854),(34,999917328266281095),(35,12349399175),(37,113263121064079),(41,51177306242105847302383458256748167174),(65,66498963782544987180384389),(66,108313439240333),(76,7342691439533838475398),(78,118209647952019),(85,32644723813301223768604745),(99,1031445275242373253),(101,968391031363379333),(104,141304224743649),(109,14362534021),(111,1032519373350969897127196041269),(123,66498963705999737037684882),(125,16643776535),(127,611612505554079163135789801636),(129,10470162529),(132,9408979025202364457129),(136,3456759802112935745219127364654724322785640452),(137,1153061707440685271),(138,77380624486822979772481710),(139,1153060607928934588),(152,70126110207823037634510980),(153,1116985623434682453),(154,10773348927599370608644),(155,68623545458001840678131886163247644676),(162,810742502202318980),(163,1026915284316102788),(164,1026919682362613892),(165,37783101282031965672456265),(166,5132066192778850039188524594954293),(167,3468379744108309454855),(170,20804157487),(172,5111761501465225093724939937620132),(173,11879637126),(175,96725502829752199701405733),(176,886464203772174832613747662885),(187,2535581007852476998544656895000622),(191,1769972931565568044),(196,103915929854108),(197,1013429776953188487),(199,76169189653278907144962212),(200,102266259734690),(202,423386199433322527),(203,1072164283802944756099227918374),(204,886454532365464780546823716868),(205,15385147558008279416877),(208,633901471333153050184327495884),(216,13208323652227797712937),(217,1860038328989663305),(218,136905775382624),(220,1535779155818987593),(225,16644276255),(227,16108085391),(229,1819512527466668073),(235,4169450589554852831249),(237,30528587061588165814419492),(238,3726656681889508171798),(240,1013431426018943123),(247,17249050873),(248,633902378470275652118826696878),(253,75566940541927565508903058),(255,486444288650321924),(259,11363649242107862130708),(262,71335183677961894706487477),(263,1121520014622883892),(264,3579060210199834124310),(273,16643710999),(274,9408956494009484419229),(279,77380587633869427754934492),(280,1860040527677186086),(283,9261292448533922095272),(284,9224480046622017315003),(297,6198808618140592046100),(300,1139514621721690274),(304,1135011022027194523),(305,138551150149788),(307,3210012724991264808980),(312,4612172453919945277469),(316,80273342496835),(320,67),(321,887298196832829572),(322,896305396087570564),(323,950348591616016516),(324,124804368744580),(333,1657386792527716400),(334,247610980104290664207699984388),(335,11953940565911115702276),(336,959379434061930643),(343,1026937276964864197),(344,8560118005452407636102),(345,1026932878649892996),(346,9445854497301805334697),(348,262463237855265752722788368388),(360,113263121064070),(361,117661570228358),(363,9408979023553500029150),(365,8264573738420567326773),(367,109961632555080),(376,16107962480),(377,54404871985460794836287526),(378,15385147562959034818613),(380,923326993851793540),(382,932334193106534532),(384,77078319244940828349309135),(385,986377388634980484),(386,119860593524899),(389,9408956494009484296396),(396,564567156693471051244407005341),(397,9445872513899875115196),(398,138554573168781),(400,1657386792527716423),(401,77078356174462170833584300),(402,136905372737705),(404,1387137825308483604),(410,1108003719927685270),(413,9445881522749001294014),(418,140754603155688),(425,12080111668),(426,74356870952120574220091540),(427,101553901355195060925857864),(428,5132066178271297117162535268032553),(430,1117025213370474697),(435,8412674679794329354372),(444,125354795368545),(445,140204444549345),(448,6198497868668134137896),(454,981902380739747986),(464,208915598762076),(474,122060220711062),(477,1013428127551529110),(480,981897982156013608),(483,140752589643931),(496,9335183035111000359074),(498,15385021458870262472724),(547,1868003),(549,3726665691837676298313),(554,1607836749856915529),(557,1049450876786745509),(562,5111761501465224958596606862622853),(564,14056927951404959309865),(584,77078356138425126470566036),(585,262463237560108839246212947972),(586,1044949476249747589),(587,13134536690777708732457),(595,277331515718200808123054522372),(596,30528771538038850943746089),(597,307042076661112988414421516332),(602,77682819084260679864721461),(604,1080994217999302828),(605,1135039063399170220),(606,1135037413527748780),(610,1648379043718479918),(612,1391667813751791620),(613,7261365102554263564583955543171076),(615,1153054010859307153),(617,42540427594552009197296123934350417940),(618,9445854490153905987752),(620,77380439965325850861543593),(624,1117016417478754461),(626,487335526858730348482726124236206172700676),(627,1153054010859290829),(629,1139511872942538909),(630,76473745681695617137934504),(637,9445872513899338244253),(655,4169450593402741030960),(662,30528992813381748808515604),(667,9445881516150522306705),(668,1144052860663316666),(671,1148554259522642124),(685,9445881521099935432926),(688,1153061708313116862),(689,1135039063399112876),(690,9408965508355497582782),(704,1751936540138848260),(705,1878122546353291284),(706,1751958533056086060),(707,1000366777087442415700165476396),(708,4612100396326377136148),(709,1823994134176776196),(710,13209201877794634932228),(711,1603340847750471748),(712,15385147558008749203476),(713,8855464086055177527368),(714,423386198627917846),(715,1112516666678870180),(716,9445872512798215110728),(717,1049439879589830804),(720,1121528260959535200),(722,9335065932723052249140),(725,136349979156614),(730,4612194980714175078438),(731,1337609226201628680),(732,3547433),(733,14352044320389790793794),(734,14499618272979467206722),(735,1783483730447679532),(736,1819512527466643500),(738,169891592577062),(742,14056905428455328612372),(743,1400645875143065608),(747,3547447),(748,80273342496875),(751,3547457),(752,13577366650332836864017),(754,3252549),(755,1612349146315546697),(758,1396143375027191815),(759,3481929),(760,3514697),(762,308306329282955699068290434073145370751350228503773212),(763,14942340130748496445506),(764,14610298737421724516418),(765,1878068121400131634),(766,756685010740740136),(767,1026900988382969956),(771,1612349146516873289),(772,3547445),(776,47834259144711),(781,1711436585125773371),(783,262472306053458110236139733022),(785,900800198816596040),(786,32038969473756369778688004),(787,16913268860),(791,126035128889805808591347780),(792,3449189),(793,3481957),(796,2941225),(798,4169459615997574381606),(799,3481959),(802,1026940575633997924),(803,2535563671855448907461402672087084),(804,1765472634030112814),(806,954843394345042004),(809,309519165997544756919897989124),(810,3481969),(811,13422362653),(814,1134987379439861884),(815,139647775719556),(816,1080944183911415920),(818,963850593599782998),(819,1008886589873487968),(821,14647106643978392584196),(822,810728206269186100),(827,2080992),(828,140752589652175),(830,657604719426961424),(833,9445872508950864896200),(836,9408979025203304448222),(841,1013427028240867476),(845,138548934582325),(856,1121518367436087446),(860,1121531563320606945),(861,80273342496798),(868,13209409039531485241382),(873,99515802632276),(875,140204713124024),(876,51177427936563469212387987540404125700),(878,1031448572636463213),(879,1148550411231920335),(880,15385039458423552778281),(881,1153060607123661005),(882,51177427936563469212387987541813526534),(883,9335174030110769250488),(885,34155733495852522185310281),(887,1143962138134880276),(890,136354073264332),(891,1121523864859746468),(893,1148557009912176828),(895,77380661434356521072517326),(897,1148554810352246968),(900,140754200477877),(901,1085493419378811013),(912,4612194980714644938793),(923,170430141186079),(925,1148541615004549255),(927,9445872513899875238061),(929,77380587633869427754893516),(931,77380587588826834210037908),(932,117112081784853),(934,74958012979554831181619253),(936,136349240836228),(937,139652406370436),(939,900818887359651892),(953,981901280825409620),(961,981902380337037398),(968,196835533316103),(974,1540278906820042774),(980,1080983771162443888),(982,1711436585126027349),(985,1112492474403037348),(992,1540282755446358089),(993,1540284404713799759),(994,562996688168853533),(995,114860497212369227316109380),(996,900773258164101192),(997,3416421),(998,1148536116574019782),(999,3383639),(1000,1544778657552711748),(1001,3383607),(1002,3416445),(1003,1589839396126556220),(1004,37783433354953239219109968),(1005,1153061708313116883),(1006,9445881522749001416890),(1007,8117549263472565567628),(1008,1153060607123431581),(1009,9445872506202152935572),(1010,1396163717401845791),(1011,1153061709319864540),(1012,1531274456680013844),(1013,1148539965200285846),(1014,391859901523443743),(1015,3121521),(1016,1148557009912430812),(1017,1062970470419103796),(1018,1026937826452086931),(1019,196819964174406),(1020,120960574963893),(1021,1153058407294894249),(1022,140754200109225),(1023,37783101282034714451525705),(1024,1153058406153453640),(1026,9445818456959444811977),(1028,1544781406935744532),(1029,12415565864),(1030,140204444491945),(1031,1616840100485341206),(1032,2548021),(1033,3416405),(1034,8707894651363880632489),(1035,1080925489730412631),(1036,1013427028241260745),(1037,1153061709319864508),(1038,999917328266346631),(1039,9408852905719019782279),(1040,1148557008301686972),(1041,2629943),(1042,1153058409979388088),(1043,101715294879772),(1044,81919253839900),(1045,1112492474403037332),(1046,828761847775805576),(1047,990909029768831124),(1048,3726634156192440827926),(1049,1153054010859290825),(1050,16712130646),(1051,3023207),(1052,9445872508951536042172),(1053,139647976636468),(1054,262470492037476332793191841836),(1055,140754200223928),(1056,136905708085417),(1057,7933005284632488460420),(1058,136904768676024),(1059,120960709206164),(1060,983027757818548728225922727940),(1061,1144051205892448406),(1062,1139527817807241364),(1063,1044947826982305928),(1064,3416373),(1065,9445872508949925167261),(1066,222108462866476),(1068,25692699239112873404039188),(1069,8560253131035562279046),(1070,1153060609605869629),(1071,30528992889958886600376340),(1072,3514709),(1073,1148557009912398008),(1074,16644177951),(1075,1116940542048518194),(1076,1031448024156020871),(1077,3383655),(1078,2941285),(1079,196269402800166),(1080,15384967400829514850324),(1081,140754603155640),(1082,1013431976714674377),(1083,9445872513899069612189),(1084,139654017376430),(1085,1153045213625245893),(1086,118207634505758),(1087,83021986971678),(1088,4612172462718655627300),(1089,37783433282875301464260644),(1090,959379434061930644),(1091,14362574934),(1092,110510986133649),(1093,12349243401),(1094,14362091606),(1096,1121512867863625780),(1097,34155880916661281571020838),(1098,1157518020081016917),(1099,6789217066326187851933),(1100,3514711),(1101,8560320698775009566884),(1102,1387154318989631508),(1104,3449161),(1105,9445881522749001547998),(1106,262468981064678267941168398340),(1107,170430141087763),(1108,76171182117838041390874820),(1109,37783433377471237355864141),(1110,1878069772278267964),(1111,169328817643556),(1112,11990861078954968186946),(1113,940942028867029695485570416676),(1114,2793801),(1115,9335097462319832735945),(1116,9150598490336890831049),(1117,170428463489062),(1118,1139514621251829917),(1119,1603336997244936233),(1120,2810167),(1121,10920927384338698674214),(1122,12544222866021097578525),(1123,1387177408264028180),(1124,1540282755446382662),(1125,1400671166997774358),(1126,1333127614860410888),(1127,34155733401264832295256072),(1128,3468379744108309430294),(1129,1711436586065731629),(1130,14020088513050473570349),(1131,24181209932205710035435528),(1132,12544240884268099321929),(1133,3121493),(1134,5192925808548567145361565156081878),(1136,37783433354950489835978772),(1137,940942028867029695485570678852),(1139,15385147558010427047996),(1141,141303955292272),(1142,12819218605),(1143,15348145979623324852294),(1144,10920981453922841731110),(1145,828761849185280148),(1147,15301640289),(1148,16912449599),(1149,3481897),(1150,3210102802481169088534),(1151,170430141087775),(1152,9445881522749001547966),(1153,2080865),(1154,170427859386390),(1155,1711436586065690677),(1156,10920927384338228887560),(1157,1711436584052031539),(1158,12080021533),(1159,15302656100),(1160,140754200363177),(1161,423386198627917855),(1162,16912449633),(1163,936835043887792261),(1164,11275083816),(1165,13422567496),(1166,16107044961),(1167,9187528003976283455560),(1168,170441348390950),(1169,170427859386399),(1170,14020088513050473963612),(1171,17046364183),(1172,1144000072963760149),(1173,101165137297417),(1174,110513268007060),(1175,136902687924372),(1176,1139547611097137321),(1177,14227873876),(1178,5192928284428608196556094364524597),(1179,136905708339381),(1180,12080390196),(1181,30528513261097222461005844),(1182,17046929505),(1183,22065479058408467467649032),(1184,120960573808661),(1185,26297162171436536256708615),(1187,32644723813277031559643172),(1188,118211795779732),(1189,123151745474583),(1190,15033663584),(1191,628938225310642817320842739743),(1192,1144039663100141637),(1193,196819964026950),(1194,30528513261094473547677716),(1195,117661570228375),(1196,262470492295739760873408970758),(1197,1108009218089869510),(1198,3615953696699328020502),(1200,76473745654667421699965096),(1201,1153054010859307215),(1202,846777897162416149),(1203,1153058410315161801),(1204,8117414164280978415764),(1205,1612459095599071270),(1206,1153060607593504956),(1207,3394592769464282038292),(1208,851279296895164548),(1209,1153054010859249871),(1210,1153045213625295005),(1211,1153054010859167901),(1212,1153045214564933789),(1213,1153045214363574429),(1214,110513267908741),(1215,14020088513050473963580),(1216,2150183033803438108440940708700180),(1217,1080981571735781447),(1218,117112082825397),(1219,37783433377477284535599152),(1220,1121528813937500344),(1221,136352931922057),(1223,118211795779765),(1225,1013430327111630998),(1226,1148541614467629206),(1227,3210102804131241836566),(1228,1873550777609060432),(1229,131948912238615),(1230,1148541614467727510),(1231,1612344197774909478),(1232,1139534415078768788),(1233,140752589652063),(1234,12544348966810663952413),(1235,959382179284066437),(1236,170430141210655),(1237,138546787311639),(1238,1130533264211607716),(1240,140754200363223),(1241,1121528813467541688),(1242,98966516506685),(1244,7859263343234412232836),(1245,13422362687),(1246,391846156487090196),(1247,1391671665264181284),(1248,101167217647749),(1249,9445872506201682968733),(1250,15385147566807594008612),(1252,1400675015154114601),(1253,633901773785977887723682726069),(1255,196819964174377),(1256,202317723689008),(1258,118209849499795),(1259,13577884562641187070032),(1260,139652338819167),(1261,1080994217999442092),(1262,9408956492909435797708),(1263,196819158614057),(1264,196819359940649),(1265,7674777890300112208007),(1266,1148536116574019785),(1267,1139527817807634633),(1269,26296571781038489540403204),(1270,981897982156275784),(1271,120960574963733),(1272,1711436584052031547),(1274,9445881507354093674697),(1275,9408979023553701462238),(1276,195720251220004),(1277,12349145109),(1278,9335137999111840972962),(1279,170437120507942),(1280,195720318328900),(1282,114861087508179586625601596),(1283,7268863942938726662278),(1284,141304224743665),(1285,1333088032240345093),(1286,279256165601640470),(1287,195720251220036),(1288,77380661434359820882550991),(1289,65894390187793823386845316),(1290,454902048492953608),(1291,37783101282035264676986933),(1292,119687567288493311217205314),(1293,7674777876554807648392),(1294,2941239),(1295,1148554810352271575),(1296,229255355867204),(1297,1148557009912430780),(1298,16912711804),(1299,140202431144134),(1300,1139547611097530583),(1301,70126110207819738898301060),(1302,70126110207823587592184006),(1303,77380661420849021933306062),(1304,6287809440369467228269954585378820),(1306,9445881522748665798861),(1307,140204444623080),(1308,9408961006402317910068),(1309,1067478469435760772),(1310,170427657928711),(1311,2031645),(1312,110512261218452),(1313,131405062922374),(1315,1153045214564835529),(1316,1139547611433017528),(1317,140204444491960),(1318,110513268105349),(1319,5192923331458787924176897119510676),(1320,9445872513900143747292),(1321,5192923331761425261500518847054021),(1322,8412544059460740776084),(1323,9335047913923944972316),(1324,8412679160296561352741),(1325,1148554810352271544),(1326,7785431311700773118084),(1327,1121531562515046584),(1328,454910295769784361),(1329,169878707675177),(1330,1049447026616762533),(1331,12349243527),(1332,202867277873190),(1333,756691059061342248),(1335,120960709206212),(1336,6789194545579406164113),(1337,1108003720128938134),(1340,1148557009912316094),(1341,2150158272886700134584118252052486),(1343,1031445275242807497),(1344,9445872506202488479932),(1345,77380144848956865694474416),(1347,195720318328868),(1348,1153054010859307209),(1349,1387155418031472669),(1350,169328817643540),(1351,9187478466036428816584),(1352,563012082606710825),(1353,120960574963845),(1355,1878051627853299780),(1357,990909029500035205),(1359,2031713),(1360,1013430876867518665),(1361,9445881516150522241214),(1362,8449545644995674964101),(1363,11363577188362316300317),(1364,70126147164355531113824388),(1366,1031441426750709908),(1367,1153045214564835473),(1368,2924853),(1370,1148557009912447198),(1371,1121499673456427156),(1372,140204444623049),(1373,117112082899092),(1374,1121518367436087431),(1375,1013427027905642644),(1376,1108007568553951367),(1377,122060220784775),(1378,1121528813937500375),(1379,1108003719927611527),(1380,77380661420850671200747726),(1381,170430141112351),(1383,1139528917520589001),(1384,139102516822173),(1385,139102651064477),(1386,138003609215111),(1388,13577312605487772540976),(1389,1008926177124515936),(1390,1031445275242733716),(1391,1031445275242733749),(1392,120960574455955),(1393,1031441426146295955),(1394,9408852908469007302810),(1395,1044949476249747625),(1398,1108007568822427783),(1399,140754200477865),(1400,140754200223913),(1401,1657386792661942313),(1402,1711436585126035509),(1404,170434436251698),(1405,120960709206173),(1406,170434436153382),(1407,120960709206197),(1408,1108007568822427798),(1409,70126147096801536703266948),(1410,8892375602350102446216),(1411,125908377215123),(1412,110513267851399),(1413,12349259785),(1415,1067474069576982676),(1417,1148554810687889592),(1418,126035018141776923609833493),(1420,1139534415078768836),(1421,122060220301447),(1422,2150158272886700121074969509773318),(1423,110513268007062),(1424,120960574890117),(1425,117110606332085),(1426,15034024008),(1429,12349235336),(1430,1179745),(1431,170428463489065),(1432,15385147560759206117436),(1433,1860055372158091323),(1434,77380587633858430155210914),(1435,1121522215726686392),(1438,563003285439946772),(1439,226503556562992),(1441,9335178538108174434461),(1442,1153058409174081720),(1445,13134536697925339783204),(1446,3726656681889508171817),(1447,1540353673946349590),(1448,1108003719121461331),(1449,1139547610023649464),(1450,1139534415213011125),(1451,950360688592978068),(1452,117110337503365),(1453,1477228511902638148),(1454,1540282755446358035),(1455,7342533810797765787782),(1456,2292187139941215097370564656316460),(1457,1400681610680434729),(1458,1148554809748234424),(1461,140754200223925),(1463,136904768676021),(1464,1531274456680013892),(1465,1661888742216622153),(1466,2941237),(1467,8560320698774741164228),(1468,32644723813294625893433412),(1469,2535605765745535260714062871642156),(1470,76170591758968490735272132),(1471,117110337675414),(1472,5192928283521914457920796161130702),(1474,11363649245956354228265),(1475,227053312319529),(1476,508940846780293161),(1477,12544240880419607224340),(1478,1387177408666705956),(1479,170428463538214),(1481,13134536697925339521029),(1482,1013431976714641553),(1483,1657386792527724585),(1484,1441214007326769193),(1485,1711436585125765173),(1487,14647034586384019038212),(1489,119989023840511190087385094),(1490,17614319630945720442027993338986151940),(1491,1657386791655301168),(1492,9408979023552627589310),(1494,208915598762037),(1495,208915598770235),(1497,227056332455986),(1498,119688268305299409180672066),(1500,1711436585126035507),(1501,1139532208941039644),(1502,1540278906820018195),(1504,196819963920425),(1505,981897982156111924),(1508,1135026966690889852),(1509,9298172442926567202940),(1514,59243416400319521383055493),(1515,1387176309222187044),(1516,1819512527668027438),(1517,114859316620739711664037924),(1518,68010268698575899948548112),(1519,195719848296484),(1520,11275567144),(1522,13134644792563807584292),(1523,92369446043679),(1524,98965710602271),(1526,1008892638194090080),(1527,139644487065687),(1528,633902378470275643323539177662),(1529,981897982155915292),(1532,1387164214124494893),(1533,1144000073769394261),(1538,9408960999808268959913),(1539,136345952182359),(1540,702641815212294241),(1541,15033860148),(1542,16644833436),(1543,2031772),(1544,1148557009912299708),(1545,2031840),(1547,1117016417277452433),(1549,16644276321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752736,get4 s2752736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d41a2c5670689 0x5341ac870d0e3a 0x169421087dc829b 0x259c1918821030a) (w 0x23041d543238a26 0x54435b80d311fe 0x53449c435986ee 0xc8c11987dc87a7)) (q (w 0x1ca41ac840b14f2 0x6c39a851307a6 0xc8e0a687070e46 0x53419185751815) (w 0x155411d84e4829b 0x1fa41cb83cb0526 0x1824409863f0652 0x1f0430c86130c2a))) (q (q (w 0x1d2c3dc852f057a 0x193a191c3770f4e 0xca20d9c3770366 0xf3430c84ab0c12) (w 0x1bac3e084c107aa 0xa041bb893b0a76 0x7540d984df09ba 0xc8e19181b386a2)) (q (w 0xaf43e083910fa1 0x24741a883770dd6 0xf9432843238646 0xd6634484bf15e6) (w 0x5ac02c86c71639 0x9dc21682010726 0x19442ef85b91026 0x12fc1348af30cb2)))) (q (q (q (w 0xd620b5c68914f2 0xd442058bef0a26 0x2fbc289816a8403 0x75410080a30502) (w 0x1034208881706a2 0xddc191840b081e 0xc4c3a1416b9232 0xf2c1a184408403)) (q (w 0x254409484a903b6 0x15620edc2d50f4a 0xc8e45e855507c2 0x81415cc0cf0571) (w 0xa4c0f6859501aa 0x184c3048813072e 0x1d541bb83a90c32 0x6bc4d182bd0f62))) (q (q (w 0x76c38283fd0646 0x1b420edc16b0f32 0xf4e357835981fa 0x16e402041db83b6) (w 0xea4066861901c2 0x7b40a8840b11a2 0x29c35783fd0876 0x75415e81db013e)) (q (w 0x5ac1bb87b90f32 0x8ec4de86ca8083 0x76e29787931686 0x1b9402c815302d1) (w 0xc8c2aa81af0476 0x204c19487e90796 0x186430985b90c12 0x2cd41e589808647))))) (q (q (q (q (w 0x102c3448a79038a 0x1e3c15e83230752 0x14bc3c687410dda 0xf861bb893b0a26) (w 0x7ea1f2c48506f5 0x115c20d8015071a 0x144c1bd86790fba 0x2d0c12a83fd0aa2)) (q (w 0xf940fdc52f09f6 0x76c0ea83e104ab 0x76e16a83a5071e 0x2a2c1c6c2930995) (w 0x1824438863f0652 0x91430c86130c2a 0xbfc2038b3487c3 0x29e456481c505ee))) (q (q (w 0xf841d4840b0d12 0x1bb43c786a3057a 0x14bc1bb838f0e82 0xcec0f843e18a26) (w 0x18642eb8b2e83e3 0x7c413482bd0752 0x1fa21f2c51306ee 0x62441083cb0372)) (q (w 0x6e61f0837707ca 0x10fa12fc23304bd 0x102c3448ac90662 0x14bc0ed83e10372) (w 0x9a459741b98a26 0xd1c58e85f483b7 0x15440a9849909b6 0x12fc1de83f108da)))) (q (q (q (w 0x76c19d890115b6 0x18fc32a878d09f6 0x18543e785d701be 0x14ec1bb86190c26) (w 0x7543c785130a5e 0x1e7206fc2bd0f26 0x29c1bb80df1296 0xe3c12a82810146)) (q (w 0x37e0dc82d5074a 0xaf40f687ed0d21 0x1040dc80a701be 0xe3c0fd404182d6) (w 0x1c541298713074a 0x1c5c1bb82bd09a6 0x37e020871d02d6 0x8ba0dcc2010aa1))) (q (q (w 0x29c34b83fd03f6 0x1c74389852f01be 0xe941c7816b0082 0x12345b989d08083) (w 0x7b454540df8916 0x1060f7804082d7 0xbca0edc9190e25 0xddc3ab835302a2)) (q (w 0x6c020870705aa 0x53654f8041829a 0xc2a0f7c4c116c1 0xff421d859913ea) (w 0x1ef43ca856b0eca 0x1040a686cd0386 0x7ee0918202829b 0x6ce3da8c070365)))))) (q (q (q (q (q (w 0xc8c3ce80fb0f81 0x1e8437e874f0f56 0x15ac29783771276 0x1ef40d98795181e) (w 0x1c6400d87b503aa 0x6e020814d0e62 0x250a07dc0630ea1 0x7b443341b381aa)) (q (w 0x104398814d057a 0x8062b58a10829b 0x2c7a129c5710a6d 0x15e454442558456) (w 0xc2e13f88a485e7 0x5da13dc27b0539 0x9f401c41778912 0x7be24581ee8073))) (q (q (w 0x12e20ccc1290331 0xacc2aa81ab104a 0xc5c29284591526 0xfd42a885010736) (w 0x6ae2ba852109fa 0x1b5a14ec2291495 0x42c34b43238452 0xef6475880086a7)) (q (w 0x12642d985830aad 0x484284894702ca 0x96c05d84eb156e 0x2e4c5d243e18452) (w 0x18cc45381650f22 0x16e43e7886b0462 0x183c302860b0bae 0x9641e581af072a)))) (q (q (q (w 0x292427e89cb11ba 0x1abc08587990aea 0xef426881d507c2 0x14ec3d284450452) (w 0x1ec43828377074a 0x2ec415423182a2 0x15d43cc893d04b6 0x11d41148b45126e)) (q (w 0x253a118c7690462 0x96636883a504de 0x1c740a8823105aa 0x1041918281071e) (w 0x42c08286908463 0xf863b08034877b 0x1ec444a43e58ffa 0x8c41f2c3e50ace))) (q (q (w 0xf8624083e088af 0x15542ac853313f9 0x283c01a44a9917a 0x12e63d880348957) (w 0x2e2c30586330955 0xd2255c3770522 0x144c2b382b50f36 0x115c11584ab0972)) (q (w 0xfa446e42318462 0x4cc00d44578a62 0x1ef200dc2310f56 0xd6c00544ab8462) (w 0x287423544cb86ca 0xc6e18d881a899b 0x303a269c231153d 0x1e542b5852f10ee))))) (q (q (q (q (w 0x8c400d84ab09a6 0x8c62108a468037 0x2adc0f582110da1 0x249c08586af04b6) (w 0x6c0208799013e 0xc8c0a642118f7a 0xc8e54f821104b7 0x1e52255c06d01c1)) (q (w 0x846108832304b6 0x23cc07280db028d 0x29242818025042a 0x6c04f83a50452) (w 0x265a012c0410422 0x54412c425b82a2 0x8a45a2838f0e3a 0x1041088575004a))) (q (q (w 0x961088041053a 0x6240f8823304e5 0x175c31f896a8083 0x70a12cc6190c2a) (w 0x1b34108852f10ee 0x943de8025029a 0x96012821101a2 0x53600d809f125e)) (q (w 0x8461f088630ed1 0xad401a89350f35 0x8ac10884b90a26 0x8460a68025096a) (w 0x20a6c14d1649 0x84601282110e5a 0x29c01a8bbb11b9 0x292c107847709fa)))) (q (q (q (w 0x15d419289111492 0x6c1d282110856 0x28aa00dc0250456 0x12e2098c13112ae) (w 0x426012801b0212 0xd4415e829116f1 0x12343c787a70f36 0x11dc23e80350912)) (q (w 0x426012814d0212 0x18ea0a6c3e50049 0x1e6c30382911442 0x13640a680350916) (w 0xe3c08485750ff6 0x6e012801b044e 0x6c3d581330049 0x96080868e8037))) (q (q (w 0x4260f687370d85 0x1d0a099c5750a39 0xe1c426414d8a62 0xb41d14211816a) (w 0x14bc39f87e6844f 0xfa41fc8772853b 0xc8e1978090856b 0xf861fa83fd0d3d)) (q (w 0xc1400880150505 0xea21f2c2ad0556 0x44213ec27d04fe 0x58a088c1290246) (w 0x7b408841238246 0x168c05641118502 0x2d72056c2810b02 0x3f435d416386fe))))))) (q (q (q (q (q (q (w 0x123602c858a84ff 0x199a25ac0fd0d95 0x20a225cc0b30182 0x3542f644d3921a) (w 0xa1c1418b1889b3 0x440058015060a 0x110433c868306d2 0x136e2bb83f51066)) (q (w 0x139637089410411 0x2e12284c2b31631 0x21ac0d8453383da 0x135626a85248a6f) (w 0x18fc10380a50331 0x17442e9885111f6 0x27bc133419983da 0x175444c83ab06ea))) (q (q (w 0x1cda2a5c0d30fca 0x16060f680d31196 0x14422c1c7e11835 0x47408f8305070a) (w 0x1f7414382388b33 0x109c00a800b0022 0x8e65f8852f0b32 0x152c35a81ff0d89)) (q (w 0x1c1c069825a884f 0x642138a390d6e 0xe8c1ba84991476 0x100c05e8ad109d2) (w 0x8cc1398189037a 0x11bc23d847d0476 0x102c13485130a3a 0xaf42c04019956a)))) (q (q (q (w 0xb7a0dec6b50e1a 0x175431f88990d92 0x6f40a88b2f0ba6 0x1c1a0dec47b08fa) (w 0x6f451c86b71226 0xcbc00c85550806 0x8e42638ab50816 0x1a0c2238bf104d2)) (q (w 0x147423e847b08de 0x144c297842b074a 0x67c2744019946a 0x60447641bd8962) (w 0x2a4c51d839a8473 0x282c10342df8aa2 0x2a1c31b85b90c12 0x5440f6812903fe))) (q (q (w 0xcbe23d851c83ff 0x7b40ff885d1709 0x267c31c8908884f 0x12c61158930888f) (w 0xb7e27e850105bd 0x23f410f84f50999 0x135611484d4899b 0x12fc1108a1d139d)) (q (w 0x54453c8ab504d2 0x154655882088a97 0x114a2c0c151133d 0x1da2229c12b052a) (w 0x166634189ed146a 0x14261fa8a930a11 0x8322cec3750f39 0x1b9c41c89610a0a))))) (q (q (q (q (w 0x83623784ad14a2 0x2c62256c5070a11 0x1b8c25645058a0e 0x4ca0dcc3f50372) (w 0x293c4d044ad89fa 0x116428245a387ea 0x14161fa8a810aaa 0x12b2182c305050d)) (q (w 0x12b61fa85550a0a 0x14163218609084d 0x65e2dc8151032d 0x6422d7ca63084d) (w 0x58c05641df83be 0xcee134833a82c7 0x171e26082c30fed 0xa9403d847905d9))) (q (q (w 0x46c538867c8bdb 0x4c004800f0232 0x180e067866a8beb 0x275a306c48b0c0d) (w 0x1922245c4890916 0x181c4cf85bd036e 0x7c14f41b78c1a 0x2ef214fc2dd05b2)) (q (w 0x17c2cf800306fe 0x1e4416c82dd003e 0x226a02fc281057a 0x2c143437f88f2) (w 0xfd40dc84408b7b 0x183606187468c0f 0x8ba307c0c11605 0x8be1fa852f0ad6)))) (q (q (q (w 0x16fc2c586031479 0x2b230bc26b10aa 0xab42314095812a 0x14142c0461d8286) (w 0xd4e1a987128c57 0x109a31ac1ff0f49 0x1ef430486498a5e 0x1c6439885810c86)) (q (w 0x1e9232dc7650f42 0x13f41a986638c56 0x140456887690e6a 0xd4e32d83450a3a) (w 0x15a42dc88f10f69 0x16040a887bd0c86 0x1d943d087190e62 0x160431c88f08cb7))) (q (q (w 0x1cd40a887a511d6 0x196c2b387690e3a 0x1c4a1a9c53b06a6 0x6231cc5730032) (w 0x18ac3c6465b8ae6 0x18ae29785730cb6 0x18e431580190e51 0xcec2d740198ae6)) (q (w 0x1d7c38687230b32 0x15cc29785130032 0x661a98487090a 0x141c19dcad11279) (w 0x1cd438e87990cc6 0xd4c24384850ae6 0x6600c87690032 0x141c28482f70851)))))) (q (q (q (q (q (w 0x6e422b88dd086e 0x15d43de41b987ea 0x136c1d2822f0372 0x160c3ca40198032) (w 0x6e600c84d50032 0x8be0dc85731411 0x59416c844d172d 0x21ac2dc85f10c9e)) (q (w 0x5442c086430c82 0x1ed41a881d5057a 0x8bc3ca87a10e32 0x20ac2a6839c86a7) (w 0x30c11489370a02 0x8bc24283530853 0x10a2117c0190372 0x1d940dc8573090a))) (q (q (w 0x136c0dcc019045e 0x6600c81b90c1a 0x6e400c857501a1 0x6e6148862e8033) (w 0x122a117c41f0765 0x217a1a9c7a706a2 0x4a4148852d09f2 0x18cc33889068853)) (q (w 0x123c244812913f2 0x121e1c183b288af 0xe52244c291141d 0x243434c4395913a) (w 0x2e22247c2290917 0x1ab2247c48f0d36 0x15e43dc450981fa 0x15b43cc45838ade)))) (q (q (q (w 0x123e24785830f26 0x1c4c2c1c56f0e39 0x80a247c22b091e 0x7b42eb86090222) (w 0x9bc1bd86c28b33 0xe6a2f8c51b091e 0x1b42306c3a30c1e 0x123e247826f0be2)) (q (w 0x124c10145f1877a 0xa4c42c449382ca 0x13fc454460f824e 0x18be2b586fe8c57) (w 0x1afa31cc3e90875 0x6c393465b81fa 0xb241d946638e4a 0x19f63e58a008cd7))) (q (q (w 0x81a343c2911401 0x10743354689937e 0x1a5620e8a468cd7 0x1a763c1801b0ee5) (w 0xb4216bc51705ad 0x2aba353c32d0022 0x106431c46e5883a 0x8be28b822e8dcf)) (q (w 0x14e250849b00a5 0x1bfe1b881e30125 0x1e9a38fc8551419 0x107c5d4472593a2) (w 0x115434347298a2e 0x9340fd445586ee 0xa1414383b283f7 0x10dc1e58af48e5b))))) (q (q (q (q (w 0x147c2ee83430faa 0x1204521473784ee 0x1584283851d0766 0x15bc39b82690abe) (w 0x145424d865f083e 0x1cfe08286ba8e6f 0x8ec12588290425 0x24cc3b6474583fa)) (q (w 0x5da3aaca4b0e97 0x9da3abc52b0a52 0x29a456c4773848e 0x1a6607e86988f23) (w 0x12ea3e8c46f1551 0x1bc4230845f0546 0x60c1a287011522 0xa8e37c811f0232))) (q (q (w 0x16cc38088510c91 0x146c2ff88c30b6a 0x5440ea82a308ea 0x17f43368ab90df2) (w 0x24009822b0452 0x60c0c745b5801e 0x63e0c68119023a 0x1b54240807b0561)) (q (w 0x1be40c7866d1522 0x1b5c55c85ff0e02 0x4c08c85b5166e 0x16d6382800f0012) (w 0xa8e23a8a370545 0x7a2324c56d1049 0x60c0b982b100ee 0x61c08d8119001e)))) (q (q (q (w 0x5a443f8b0a8237 0x17243e988fb1246 0x21fc07141738b86 0x5a42d887d31246) (w 0x5cc102809f1116 0x7b400481d502a2 0x9bc3594173848e 0x1bb41a8851f03d3)) (q (w 0x3c00480130e6e 0x17d239bc49b048e 0x1bc22fac1c903b2 0x17d439b811b08ee) (w 0x1be41d281730daa 0x63c33687011626 0x14542da86230dae 0x5ce00780090026))) (q (q (w 0x7c42d7846f0de1 0x159c35d827304de 0x6340c3852f068a 0x19b411585fd0a2a) (w 0x3c00481730452 0x2e6437c418d8026 0x176c5c286f108de 0x248c2e887d310a2)) (q (w 0x1acc12381ed04de 0x8a4336822b0bfa 0x16d6009800f0012 0x118422f8a370ac5) (w 0x17444288b850de2 0x91c2da86bb1246 0x7b40a8818d0e02 0x8ac11485fd0cda)))))))) (q (q (q (q (q (q (q (w 0x47c08c818302e6 0x1c1400780090026 0x2cbc50e8580823f 0x63c00d86d282e7) (w 0x3c08e8229042a 0x46608f86e90232 0x6c208ec56d10e5 0x91c25288af16ea)) (q (w 0x6c530870104d6 0x3c33681ff0252 0x16620c1c0130012 0x190c067805b048e) (w 0x111c380826d04d6 0x640b985811062 0x60c326832f0c46 0x8ac2fe81ed02a2))) (q (q (w 0x1c14289856d023a 0x112408f86e90de6 0x2400781190cda 0x1c1208ec6fd0026) (w 0x474378846f146e 0x102c364411d8dfa 0x1dcc3808ab50307 0x188c15e846d097e)) (q (w 0x176c47886f10546 0x1f4c47d863f1132 0x1ba459785d30baa 0x464336865f023e) (w 0x4c0ea81510dfa 0x47437c800f0012 0x144c2b381f0831b 0x16fc30184cc831f)))) (q (q (q (w 0x170c0b281fb024e 0x7b437986db0b62 0xaf4135826d02a2 0x12fc0c185608ac7) (w 0xaf43e7886b08da 0x4dc1ed89868307 0x233c206805b02ee 0x13d437683510f82)) (q (w 0x11ac2b784c109de 0x21ac0c188a708da 0xaf42b187d30f9e 0x2a4437882a30c46) (w 0x9b4135818f0e02 0x5440ea818d04d2 0x1be437986db030e 0x197c08f86e9023a))) (q (q (w 0x4c37e81190cda 0x2dea08fc00f0012 0x5545fc85430c36 0x21443ea834d068e) (w 0x176c2ee851f0fa6 0x1b6c12387730936 0x2bba09bc1ed0de6 0x7a409b87010ace)) (q (w 0x120423b86230bfe 0x1b5411585f50236 0x1be408c866d023e 0x4c32f8513023a) (w 0x2637e8009001e 0x10e2007c41f05ad 0xf2c2a4401386d6 0x466145844d0746))))) (q (q (q (q (w 0x8b208dc3fb10e9 0x2e8a08ec0e31482 0xcb4168411f8146 0xf5c0dc8998826f) (w 0x127c3e3417786a2 0xfdc1d14183851a 0x10641f3843a830f 0x7a61c88548831b)) (q (w 0x1cb2151c5150765 0x2432f8517083e 0xb5c39f8ada85af 0x2417c82fd0606) (w 0xd361e8854485af 0xa8a0c1c3df0305 0x11d445442a3883e 0x1bd45488645089b))) (q (q (w 0xa0c181828909a2 0x14ec00482f905fa 0x150e1fb839a8a3f 0x1a722b1ca910bfd) (w 0xa0c28f865d1632 0xbe417e82d7050e 0x158a28fc0090606 0x134434e865d089a)) (q (w 0xbf416b82830512 0x158e004830305f2 0x24945dc84ef0d11 0x17fc24d81290b9a) (w 0xa24268853b089a 0xf2c1cf809f05f2 0x2414182870736 0x100c60445b58ac6)))) (q (q (q (w 0x158c1cd85b50cba 0x147c56d82870506 0x2418182f905fa 0xbf418189ed0ea2) (w 0x2f5a28fc00905f2 0x158e46a824d025a 0x1aea2dac07b05d1 0x12042da45cd81a6)) (q (w 0xa0c28f85fd0dea 0xbf418189ed050a 0x193228fc00905f2 0xa0c2ec8001130a) (w 0xc0c16b8783050e 0x19b400482f905fa 0xa0c4c245b58a3e 0xc1c5cb45d5850e))) (q (q (w 0x113c09289cf03de 0x1f2c4e2863f0caa 0x126c13c85d10ba6 0x4940958616860f) (w 0x86c0ea826d128e 0x1e0c13c85d9114e 0x16d42fe815105ae 0x2417c82fd0606)) (q (w 0x14a429583070beb 0x17fc24d84f309de 0x1344141853b089a 0x27b42da86f50bfa) (w 0x2417c82fd0606 0xe9c10f43078512 0x162c2e081f31666 0xb1c092812b114e)))))) (q (q (q (q (q (w 0x18c4261846b08a2 0x19bc23485d710d6 0x111449286750cd2 0x9e42ec8151060e) (w 0x17fc24d85b50bfa 0x27b429d86f5089a 0x1e0c26882890506 0xc0c17c82fd05ae)) (q (w 0x292c29c41f38012 0x147c3368229046e 0x1344144853b089a 0xc0c4f685b50506) (w 0x8de00482f905fa 0x20f42e8852b0bf5 0x130c26081250bea 0x9e42ec863d128e))) (q (q (w 0xf441ef83770936 0xe6c32685b50bfa 0x1e0c0f982870796 0x11342ff844505ae) (w 0xbf418189ed0a76 0xa24004828305f2 0x5440f581d509a2 0x16d42fe82890a22)) (q (w 0x19341eb8adb046e 0xbf414182870736 0xf2c004830305f2 0x144c32f41f383e6) (w 0x7ce3a881f3046f 0x7cc32e89850d39 0xc0c16b82870506 0x19b400482f905fa)))) (q (q (q (w 0x242ea41f38a3e 0x1bac20886ba860f 0x1136525865e874f 0x1a7432e83d715b6) (w 0xb5c183864d0452 0x2418182fd05f2 0x1136114844c88d3 0xddc22683a715b5)) (q (w 0x7cc326878308d2 0xbf418182d7060e 0x1e0a183c00905f2 0xbe417e82d70b9a) (w 0x17f21d3c0090606 0x12ec2314035806a 0x68c4b4444d828a 0x1446587846308d3))) (q (q (w 0x6e61a881b911dd 0x19742ec8a910069 0xbf416b87830036 0xd6004830305f2) (w 0xe361cb838d0409 0xf2c09086dd15e9 0x27c05485110926 0x2fcc12381d5071a)) (q (w 0x204c3ea863f134a 0x184c30a85b90c12 0xaf43ce81930c32 0x22a423b85fd089a) (w 0x9e42ec828909a2 0xc1c33683770506 0x1e0c00d865d03e6 0xc0c17c82fd05ae))))) (q (q (q (q (w 0x17fa0c9c3a70012 0xc1c3368193006a 0x150c13f8016806b 0xa0c14380350c9a) (w 0x14ec5be40178012 0x193400b82870506 0x2418182f9006a 0x14bc2b38b80806b)) (q (w 0x5c32f80350cba 0xc0c17e82d709a2 0xd63a880178012 0x2d6a0c9c4191581) (w 0x7ce1bb8393116a 0x22a213cc56b0c71 0x13bc055427f96ee 0x3041cf40ab89e2))) (q (q (w 0x2ae0558540860f 0x543d4800b002d 0x110420d83650316 0x5e2b7843b0cf2) (w 0xe3655d845b073d 0x1f545ed43938432 0x1f544858b84874f 0x21441d3444d90a2)) (q (w 0x116e2778544874f 0x1472249c5a30e8d 0x1404283831714a6 0xc5e1ce83a30fc6) (w 0x2952288c2291645 0x82e288820b0452 0x147e1c38a670cbd 0x1b442d887d311fd)))) (q (q (q (w 0x20d43dc81d502ca 0x165229cc1510a46 0x59a2a0c0cd13b2 0x150407280550b6e) (w 0x54429c85790f32 0x148c4228835057a 0x2ab41458a650ed2 0x82c0a1851f130a)) (q (w 0x135438e82290242 0xaca105c5110346 0x14044c28abb125a 0x4ec2cd82290a46) (w 0x20ec114820b027a 0x45209dc7350ef6 0x4560c0819d034e 0x6760a88445128d))) (q (q (w 0x241209dc13b0f79 0xc4113420b82a2 0x89e1528b028063 0x22a08ac46f0229) (w 0x2ab2045c0930666 0x270c3574227844e 0xace12382450f7e 0x68c1598121115d)) (q (w 0xace0fe8145034e 0x1ee40b2c1d502c9 0xacc2e488fb022a 0x52438e812102a2) (w 0x133208ac1fd028a 0x4520a4c151057a 0x1e642ba83f50062 0x7543b940319206))))))) (q (q (q (q (q (q (w 0x170c1378b86822b 0x1efc12388af0da2 0x1ef4090871d0062 0x1f4c57c884a8063) (w 0x22bc07e85c30d5e 0x1efc0f6824704de 0x484368822b0356 0x6ac08287988357)) (q (w 0xc601887bd0da2 0x80c0d5c4f312fd 0x18dc31986090ce2 0x4ea159c49b150e) (w 0x1a9a018c77b0062 0x10ec21f83e707e6 0x10041f7800a8277 0x1446222852c8667))) (q (q (w 0x3ca28fc3f309cd 0x3b204dc0970136 0xcac26240ed878a 0x3d413080f8898b) (w 0x1a3c08086d081eb 0x15e4237852484c3 0x144609485108a73 0x10da2a0c47d0c0d)) (q (w 0xc1a2a1c3610af2 0xfbc1ce42a7854e 0x22fc0a8886e860f 0xa54264459b888a) (w 0x166e0f68b850b36 0x10e20c3c0bd030d 0x11ec51445b587ee 0x1706525877a8b6f)))) (q (q (q (w 0x173636b8a4b0f2d 0x3a41ce80271371 0x9e1fb818714ce 0xb2650982c90015) (w 0x11022eac2ab157d 0xd8c5e145d987ee 0x40435b45f586d6 0x17d420d89788bf7)) (q (w 0x17ee39a85fb0d02 0xfac5e184210e69 0x17ec220843f07f6 0x186e23b89108bf7) (w 0x176c13b85fb1369 0x186c38381d50fa6 0x28ba13bc46f0e5e 0x141c3ed8a43059e))) (q (q (w 0x33420f83b7076a 0x9dc47f82210e4e 0x186c383815104de 0x1adc289847508de) (w 0x134c24942778e6a 0x1ccc39386630036 0xed2167c46f04ee 0x1074561843f026e)) (q (w 0x2f0c25987f289a7 0x173a2fdc7330b4a 0x9bc340822100ba 0x134c06686b70dca) (w 0x75416786e70bf6 0x1cbc39182770e66 0x1c1c0a8846f08ea 0xdec39a405d8c36))))) (q (q (q (q (w 0x15bc39a405d80ba 0x20a02ec05d04ef 0x2fa2041c2fb07f6 0x2e407042cf899e) (w 0x19bc318868689a7 0xb3e16786b68b9f 0x11022fdc15d0909 0x1cd42b78be90bea)) (q (w 0x17d41fd86988beb 0x106c21086b71786 0xfdc24545f58e6a 0x186e2fa843a8917) (w 0x149c39a83310ab5 0xc441f589871786 0x75421f86990686 0x126c35b820f1016))) (q (q (w 0x1cac39785f50e66 0x83e30d83cb00ba 0x1a5457884850a39 0x83c2d286630a2a) (w 0x10ea02ec05d0c36 0xb3c02e85f50916 0x17660582770bea 0xdea107c573065d)) (q (w 0x1f5c218427788de 0x289c57682d0859f 0x122e3ed87cc8687 0x121a2adc331065a) (w 0xfc51e45a58a2a 0x17d620f862e807f 0x27da30dc07314b9 0x18be26384250a2e)))) (q (q (q (w 0x4d41498021072d 0x18e606089a6872f 0x178424d867d0ca1 0x1ac404b82848bc3) (w 0xf2204bc5a5157a 0x28ba04cc39b0132 0x15a451a43c98a6a 0x2cd40e288a28a6b)) (q (w 0x211a322c52f0abe 0x25e1c18a93012e 0x198e3e587d51409 0x19b600380b90105) (w 0xa4424d858f1715 0x19822c7c7cb1026 0xffc2ab4661806a 0x1c4446687848aaf))) (q (q (w 0x1c3c00d87108ce3 0x1a1408086c28cfb 0x1b32081c1030d03 0x6c3c3468990ca) (w 0x30417e46998eee 0xfcc1e046b18166 0xfcc37a46b387ce 0xfd415a46b787ce)) (q (w 0x9e620d8278856b 0x12b22d1c5750b45 0xe240c944ad8aea 0x124e2ba84928327) (w 0x20a2adc4250ab5 0x10942454007800e 0xb7e28c82de8107 0xd5213ec27d1091)))))) (q (q (q (q (q (w 0x2a43074355866a 0x10602082628917 0x98e18e8b0f01e9 0x1982042c08501e9) (w 0xefc2a240f58016 0x6c3b745198a52 0x364333460f8efe 0x292c3b446bb81ae)) (q (w 0x2b82364c7230452 0x11bc56246d3816a 0xd8c20e84388db7 0x1bc6384805c8dbb) (w 0x1422379c3f70a11 0x142237cc30f030e 0x2f241c2839d017a 0x1bcc37c86cf0cf2))) (q (q (w 0x11ec56245098d9e 0x2f244bc8a248de7 0x10ec21f83110ab6 0x10fa37cc41f0ade) (w 0xc4421f46fd8ab6 0x20243ce47018876 0xddc5c5470586ee 0x1c6c40687be8e0f)) (q (w 0x7b44d581488e47 0x15bc28987230de2 0xfcc5e447238f7e 0x10fc22084210836) (w 0xfec35645098a12 0x21445e58a8b0882 0x26a439185d10ece 0x1e2428986f103da)))) (q (q (q (w 0x108420d8bc90df2 0x41c35647278ef2 0x2f2c1b789790d1a 0x1e2421f87230ece) (w 0x1c9c367468d8df2 0x1de2346c38f0d1a 0x14263df868d0a12 0x1efa039c07309a5)) (q (w 0x28b2269c5090ade 0x2c1218ac2e5062a 0x255442c450990f6 0x1be615689488d1b) (w 0x29fa08dc11b0591 0x57a391c38507ce 0x1bfa0afc5d70bbe 0x134c3dd45df80fe))) (q (q (w 0x1c9e14c84c88dff 0x189a30bc1550c2d 0x3544ae46278dfe 0x144c2be42c7858e) (w 0xe141f387f88e57 0x1bfe37f87968e5f 0x2672399c0d91611 0x220239ac0d70716)) (q (w 0x84c10a823b0242 0x7bc2f347378936 0x179e2b8880483df 0x25f4595804f0cc1) (w 0x6a407b474781ce 0xe8c3ef8085030a 0x3de0f181de810b 0x2d7a055c5cf0155))))) (q (q (q (q (w 0x28da0d4c2cd00f2 0x203c4ef41df88de 0x78e0a484f709f2 0x22b227cc3d716e1) (w 0x12aa2e7c62909e2 0xbfc1e444ab8172 0x17602e87308793 0x258a025c3390095)) (q (w 0x10843c143398842 0xf643bc47318836 0x18240af88ae8f07 0x1ea621289dc82bf) (w 0x7b410387270a21 0x58e01081628a23 0x2c02186c30d094d 0x20ba253c5170846))) (q (q (w 0x1f1e061872787e6 0x29344ea87330cc1 0x1f7650389488faf 0x1a7a3efc4191009) (w 0x1b9a1eec3d707ba 0x134c3cb46e78aea 0x52c15b8b508fc3 0x5de1eb81b902ee)) (q (w 0x25d20dcc3fd0ab1 0x2f4013455986d6 0x1f8e08086b4804f 0x1a7e34f801b0d41) (w 0x1396094885109c9 0x1f9627283cb0899 0x1f9e11d84991445 0x1a323f4ca910f11)))) (q (q (q (w 0x22ca214c42909ea 0x1a3624d87cb0faa 0x1422076c0ed01e5 0x4a421440f386da) (w 0xccc54944298522 0x1fce0f688c68a13 0x2de0fc80b7042d 0x1fde0f681290a59)) (q (w 0x3842558063050d 0x1f2c3ea88e28ffb 0x8a402e48018936 0x135626a805c9007) (w 0xeba284c50906cd 0xb3a1d7c0d5057e 0x162a167c3cf0a52 0x2fe442a80d50042))) (q (q (w 0x87c4538203040a 0xa042eb86091176 0xafc53d480783da 0x1fb44de8413082a) (w 0xafe0f68281032a 0x17441ef828d152d 0xafe1bb89a9057e 0x104e24d82910cc5)) (q (w 0x17220ac93700b9 0xddc3ff47dd8fba 0xc1e1c283068fdb 0x126c33181190d19) (w 0x2adc02e41198faa 0x57c26c86248fff 0x57e0f682810bae 0xb5a26cc8550439))))))))) (q (q (q (q (q (q (q (q (w 0x275405d89c114ce 0x643b742298452 0xa4438742d78036 0x159c32246258e1a) (w 0x8a6114805c9013 0x2e6224ac4cb0929 0x62c2de44cb8496 0xc122dec36506b6)) (q (w 0x4407a43058016 0xfec0f083eb01eb 0x3d600a80f483c3 0x17ac1a3832105b1) (w 0x8ec4b243218ca2 0x1f2c209858f17ca 0x14a43ec44138522 0xc121e7c40d079e))) (q (q (w 0x12cc39843058022 0x15d437487f10c8a 0xfc420280f48b1f 0xfb41ff80f487e3) (w 0x1ba61b280f487ff 0x19542b18b9b0b0d 0x17442e988510faa 0x8c40f045638936)) (q (w 0x1da22c3c56f002e 0x20341e94731901a 0x1ec3a38ae68fb3 0x120411587fb086a) (w 0x198c0f48204886b 0x1f620f4c8510faa 0x10d64068769086a 0x7040c084bd1505)))) (q (q (q (w 0xdb451681a110f2 0x68619284348303 0x1ccc158802d0e59 0x2cac49784810a2a) (w 0x285a016c22b00f6 0xbc42d41c1888a 0x2b9c1b78024805f 0x120432f804f0da2)) (q (w 0x8ac03d8b2b04aa 0x94002802e804b 0x2403d892f005a 0x1cc424081a1101a) (w 0xb61fb86d2804b 0x126c3ea81ab03d1 0x5960a88164805f 0x686389837b0e39))) (q (q (w 0x134413885870d2d 0x259c38a849b03da 0x6ae28987130ade 0x15bc00b82310d65) (w 0x134438981ab0e1e 0x216c0028226802f 0xe7c280861b126e 0x6ae58382a508ea)) (q (w 0x1c720f4c51512b5 0x89e1c0880b1496 0x1b944bd85590781 0xd9420c83c08463) (w 0x95634a84410876 0x14c41f680990739 0x4ee09d85a48133 0x9c628a83830cd5))))) (q (q (q (q (w 0xf220a6c2fb0299 0xa7a158c5130836 0x14b21b2c49b093e 0x532097c299025e) (w 0xf94537414d87da 0x1d0a1c0c3ff0533 0xcdc451439f94fe 0xcde28b84250f9a)) (q (w 0xd261a4840f0861 0x1aca1e4c0bd1109 0xfb621f84410842 0x1acc1e0841b0875) (w 0xfb628f83ed06c2 0x183220bc519082d 0xfdc5f04435854a 0xfdc5f34519908e))) (q (q (w 0x146405e8be68a5b 0x1c0435345198d6a 0x15bc40f8995087e 0x10fe06c84a7083e) (w 0x10fc298c1050e25 0x17412382670e22 0x1c645f380bb14d6 0x99e137871d013e)) (q (w 0x1c22064c0c900b9 0x10742a1443f8ade 0x15740de825e8a87 0x1cdc02e41bd8a5e) (w 0x1576308811e8ab3 0x162205dc0bb00b9 0x108c1a14589848e 0x7e402e434385fe)))) (q (q (q (w 0x1696069814883f3 0x17212bc25700b9 0x84c02e4215842a 0x30e061805c8427) (w 0x17210bc21700b9 0x31402e42198432 0x2c6058805c818b 0x17205fc0bf00b9)) (q (w 0x94402e41f783ee 0x4f609e805c84a3 0x8b20a1c14300b9 0x7f40a2422d83fa) (w 0x18363fc805c828b 0x172335c98500b9 0x23cc02e46a7931e 0xc6618c805c8dcb))) (q (q (w 0x172384c7f500b9 0x2b7c02e472d90ee 0x27604e805c8e63 0x17239bcb6b00b9) (w 0x7f4581474396aa 0x32e065805c8e8f 0x1723eccaff00b9 0x1ecc02e46f78dee)) (q (w 0x6260fe81888f67 0x1723fac82b00b9 0x3fc02e47f9912e 0x13ae275805c81ff) (w 0x102276c1fd09d9 0x7f412f404183fa 0x187630e805c84bf 0x1f423a2c74500b9)))))) (q (q (q (q (q (w 0x7f408e47d183fa 0x1fee416805c823b 0x172406cb6f00b9 0x7f44b843938726) (w 0x98e0fe8262901f 0x172397c72f00b9 0x7f4042481796ae 0x1f5e3eb805c810b)) (q (w 0x17205bc0b700b9 0x104c02e47c78f8e 0x10d60fe84348827 0x6f202ec43f00b9) (w 0x7b455341bd83fa 0x10fe05c8bd483fb 0x206e1f7840101e9 0xb7e28e82df0a49))) (q (q (w 0x1a32374c35b0dd1 0xa5c400468d8476 0x1f543d68647107a 0x94410b46478936) (w 0xf14075425183ee 0x25ec45c844081d7 0xaca1e2c69509c2 0x2792096c24d025a)) (q (w 0x203c231424d8706 0xe6c1d1850b0182 0x20061c188188567 0xb341dd89930021) (w 0xe6c14180d9101f 0xe0c59080b30012 0x2414148019002 0xe0c400839c8507)))) (q (q (q (w 0x9c412687bc9003 0xfcc1f380f504e3 0x9c435b48199002 0x9c640088190de6) (w 0x1ade1f483f90591 0xdc02d826d0571 0x111c0b988310b36 0xae60f68151057a)) (q (w 0xae43ac8ab90ef5 0xc9438787390ee2 0x11bc09944478eee 0x80415a44ed89da) (w 0x1dac28a877b0fe2 0x1dbc0ff84470932 0x1ddc192870f09da 0x1bc4289877a856b))) (q (q (w 0xad62bb8777056a 0x1cda192c01b0c4d 0x140c10a44478af2 0x1bce20f86fc89db) (w 0xe52076c0ed01f1 0xbe21cac8511026 0x1e1237ec0b9015e 0x1ce62ba85790fd2)) (q (w 0x1fa640184ed0de1 0x1f4c360c9230d81 0x1a840dc87889003 0x6e611d8245048e) (w 0x7b454588010b85 0x7c45f480182a2 0x23ec319801f82ce 0x6e429985c90992))))) (q (q (q (q (w 0x1ce40a881ff0932 0x59e3bf871114b2 0x1e2c41a856f15dd 0x1e2a0b3c78702ce) (w 0x59c40181b99496 0x200435041678f0e 0x163c1fa83fd0ed6 0x163e388878b106a)) (q (w 0x2152360c1510d81 0x282c08a80a3091a 0x176c54681fb0ce2 0x174c3e9885111f6) (w 0x1e043b586c10ba2 0x91c0f681510e7a 0x1e1441a89670eb6 0x163c3c4878b04ee))) (q (q (w 0x123638881b91006 0xb41f283630109 0x2f40c385d907ee 0x123444382770562) (w 0x6e4401858f0f16 0x2142b7878a810b 0x1e2a042c78702ce 0x59c042822b180a)) (q (w 0x22343be40858f0e 0x14041c64167810a 0x126c05541b98fd2 0x22fc011858c8157) (w 0x6c2011c1ed040e 0x21ac45d820784d6 0x14cc25285c30fa6 0x1bc213bc15103fe)))) (q (q (q (w 0x153c25d438d8ada 0x153e05d80e8891b 0x3922c6c0bd1559 0xca2c7c0db045a) (w 0x5060a08463035a 0xb2c358858f0509 0xa9417382ed08ea 0xe0c583861b0bda)) (q (w 0x123410b41ad8012 0x5040d681430c3a 0xb2c358828515ba 0xb9c285850f05ee) (w 0x2430d82ed08e2 0x3820a0c2a5160e 0x504169804f0186 0x186c15282e70706))) (q (q (w 0x39a0d6cb070012 0x6b4169804f045a 0xbb417384750282 0x186c1c182a50bda) (w 0x1022027cb070012 0x11d460641418622 0x16f40a08435035b 0x245838385009e)) (q (w 0xd7418984ba8283 0xdfc42088150272 0xe142858501054a 0x4343454139809e) (w 0xc14169c79506be 0x2f444281ab8356 0x2402785bd0282 0x4e41c18b07070a))))))) (q (q (q (q (q (q (w 0x506196800a8273 0xba4189832d0609 0x142c1528479102a 0x2c1c004861b070a) (w 0x22dc0a042e7809e 0x50628582e90e8e 0xffc18982b30aad 0xb4c1c28507060a)) (q (w 0x4e40a0847508e2 0x13c2de861b054a 0xb9c58383850012 0x30c18881aa8273) (w 0x16f417381390e62 0x241c28383009e 0x278c07a404f960e 0xa9439183f30316))) (q (q (w 0x2c1c330806914fe 0x303209cc04f054e 0x17c4606414192ce 0x15fc0a0418b8282) (w 0xffc315818b14be 0x163409c82e3065a 0x13c53f8311054a 0x5040d682e88283)) (q (w 0x2c1c330813900d2 0xa94027858d054e 0x5040d682ec8283 0x2c1c33080690272) (w 0x13c153858d054a 0xb9403482848283 0x1634081418b85da 0xa9c0c5837106da)))) (q (q (q (w 0x11c40278009160e 0xc12027c2a50282 0x2b8a081c387070a 0x254c1d440b5816a) (w 0x130416187cf10d6 0xdb42da4141881e 0x6ae2b88aa28317 0xcd20d6c3370701)) (q (w 0x146438942b381b2 0x1ba421b42c39232 0x1c642c1843a85a7 0x62171c6b50a5a) (w 0x15cc107851d08de 0xb8e17181da85cb 0x64107850115a1 0x8362018573041a))) (q (q (w 0x295a173c5131011 0x1ba422042f78216 0x15d41fa814d829a 0xc16027871909a2) (w 0x1c6438e856709a9 0x62412f818e8627 0x304414e8317017a 0x1c742b3831305ee)) (q (w 0x1c6426883050e26 0x12b405e8040831f 0x76c2b385130926 0x1c6438e856709aa) (w 0x1c440c7801909a2 0x136c389418f8586 0x1c5c10686970216 0x1c641618711031e))))) (q (q (q (q (w 0x1c5c00b8484831f 0x135438e83ed06f6 0x63c48c87130e36 0x99c1d140178e32) (w 0x106c35a86b307ca 0xb8c00b871d0842 0x63c48c87130e36 0x1c6448c87130b06)) (q (w 0xd0c36e83c0802f 0x4c20f8517172a 0x1c4c20f87e30cfe 0x1c620c7c71d1232) (w 0x83600b870f044e 0x15bc4b382278e1a 0x63c38887190a26 0x63e38e89190e26))) (q (q (w 0xb42133c34709ad 0x64e28a81e90326 0x7a6146834b05b1 0x1c620c9c2ff0325) (w 0xfac1e086f30ade 0x1c4438e818f07f6 0x76c3868be1041a 0x83623a880c831f)) (q (w 0x63c38c84750341 0x1454099418f9232 0x11d41bd41a188ea 0xb0e28d8718853b) (w 0xc5406b85fd12fa 0xeec20e8ac30d2a 0xfac1e082c906b6 0x63c00b86d507f6)))) (q (q (q (w 0x10640808bdc85a3 0x1ad42fe80070782 0xb4455082d501ae 0x1cd438e42d994d6) (w 0xb6616c80730bfa 0x1a439982c31455 0x95416c8005059a 0x14c40c7801705a2)) (q (w 0x131c04140058d6a 0x160c11840698592 0x4cc38d85e10cfe 0x1c5400b86250e1a) (w 0x63c26884850a2a 0x20e0ed8719000a 0x15e44b989770781 0x140c980830e2e))) (q (q (w 0x1638c89190e26 0x15e423d83010301 0x4ce20d84368107 0xdb417d83eb0302) (w 0x5c04183c08303 0xfec4194083831e 0x63c23d81810106 0x5c38c85790cfa)) (q (w 0x89c3884017800a 0x161c38e4005800a 0x76c38c8005002e 0x9e4169400597c2) (w 0xad200bc41f0ad6 0x106437a40838036 0x1d84244879a8303 0x15d42a082de831f)))))) (q (q (q (q (q (w 0x1bd20edc3f505aa 0x1ef41fa85350dbe 0x89e16a85770d06 0xb5411380d10c0d) (w 0x8ac2e040d183b6 0x34434c81670036 0x200c431877a81a3 0x1dc434c82b9090a)) (q (w 0x6c00c808305ae 0x1416a8281010a 0x6242aa401981a2 0x1d92041c52f03e2) (w 0x1552042c0d9103a 0xed2068c55313b6 0x14a41a641898236 0x7c647c88ba83b7))) (q (q (w 0x89e1ee87830d59 0x8c63bd801b0f15 0x120bcc1790009 0x143c109413d827a) (w 0x2c40fc82148427 0xae650e89de84ab 0xb0e06b80d90ea1 0x39402482130771)) (q (w 0x13e4192404981b2 0x19e03380048427 0x32168c15111ad 0x1c84002400d81ae) (w 0x166c2ff4025804a 0xb5e2cd878c85a7 0xb220bac1750009 0xb341c18acf0132)))) (q (q (q (w 0x8601080948133 0x95c03f809b01d9 0x2cb4340407f830a 0x26e39f8666812b) (w 0x3d2076c52f0635 0xee212bc423084a 0x15cc41f851501ba 0xa0c33089490ea2)) (q (w 0x19740048287050a 0x12c411b82e48593 0x198416486650dea 0x2417c830305fa) (w 0x11fc00242378cba 0x7b44e48afc8593 0x1f441dc81510bfe 0xa0c1448af1000a))) (q (q (w 0x15cc3268287050a 0x1a7437a85150cc2 0xbe432e8303046e 0x1cda16cc00905fa) (w 0xc0c34e86610ae6 0x2417e82f90cba 0x1ba211bc2d9046e 0x15bc15842d986da)) (q (w 0xb7e28b83428563 0x2e52009c3fb0025 0x1b421f42e387ee 0x4ee138813a85cb) (w 0xb1a17bc2470e89 0x2a4097415782ae 0x4460938110825f 0xc920dec5690379))))) (q (q (q (q (w 0x7b438f42bf857e 0x8ae1158004858f 0x14f458a42fb8a4a 0x422281dd0d0e) (w 0x18fc2f78161000a 0xb54224818f0c2a 0x184c3e58bdf0e0a 0xa4419283770f3a)) (q (w 0x58623e80048003 0x120c7c4770009 0x11cc00241dd8902 0xc1623c800485ff) (w 0x120b7c16f0009 0x1ec002407780ee 0x1c6038800480f7 0x12037c06f0009))) (q (q (w 0x1ac002406580ca 0x4fe09f800480d7 0x1203ac0750009 0x5c4002416d82da) (w 0x51e0ae8146800b 0x7920a2c15d0289 0x5740f3417182ba 0x79e0ae848283cb)) (q (w 0x1d420aec15d0459 0x69c0a2422d846e 0x148a0d3c45d08c2 0xc4e28a82378456) (w 0x2d2a18ac07b05d1 0xc6e222899f10da 0xcb611581611311 0x26e33087510136)))) (q (q (q (w 0x17fa0dbc1e9036d 0x200c0d3824704ee 0x1d441448283045a 0x15b432f41e98136) (w 0x1d4433081e90a4a 0x9de289838c83d3 0xa2633087510cbe 0x11ec31182bd05a5)) (q (w 0x26c144822d048e 0x1d4433081e908de 0xcd609784c885a7 0x2df40f685330c9a) (w 0x197c16981670546 0x17fc2228289048e 0xc0c04d81e908de 0x24143828505f2))) (q (q (w 0x14ec14186610ea2 0xf5c57a409b845a 0x4fc154846483d3 0x1ec16482ea827f) (w 0x60620e8180845b 0x54008800b0135 0x5626082668017 0x10e0498043011d)) (q (w 0x14ca047c3331535 0x245c04a42679022 0x23ec31f80228507 0x17442e988510f96) (w 0x14742fd822a8047 0x208c08a42858a42 0x452143c26f1246 0x63c18942898bb6)))))))) (q (q (q (q (q (q (q (w 0x54414386c28547 0x159c3c982d38f2e 0x144c4b3820d03be 0x298440142eb8f2a) (w 0x1aec17cc26f01ce 0x1db4376838b0c36 0x48434643038706 0x200c40b87ff0ba2)) (q (w 0x152c53082210f2e 0x3341d8815104de 0x1e4c18180b905f2 0xe2c30d8ab90eda) (w 0xbe6376850f0706 0x298440182770fad 0x2794047876d04de 0x200c072408f85f2))) (q (q (w 0x9bc50a8a6100aa 0x1a1415081d30eda 0xb340d488430dfa 0x129c1dc8adb056e) (w 0xbe44f2808f0d76 0x144c37682eb0f1a 0x26a047c6c30f2a 0x43a035c07500d6)) (q (w 0x16fc2d3811f00ae 0x2a34136826b02fe 0x170c5cc816903f6 0x1e3c3a085db0b62) (w 0x15e0ea824703da 0xe8c11d845905ad 0x30443f8822b1006 0x1f842e683450806)))) (q (q (q (w 0x180c163410f817a 0x127c0bfc5f90bee 0x91c2a285490a52 0x44613581108353) (w 0x5441378b6311fd 0xbdc287839283a7 0x9b60e9826b8476 0xa8620082ab0745)) (q (w 0x229c0aa811102c9 0x17243e988fb0436 0x4460a881ed0b86 0x123a0d6c3830359) (w 0x11d452f8967068a 0x116c4ef42ab8a26 0x170c304886b0cea 0x13dc4ff8564859b))) (q (q (w 0x21ac5e089df097e 0x8da16bc1510fa6 0xbea175c18f0a26 0xbe60b082f78ada) (w 0x1a9a181c2b9165d 0x2ec3514333855a 0x30c0dc85248687 0x1bda0dcc8030de2)) (q (w 0x15343064347827a 0x69e28581a68697 0x1c240fc813d0429 0x174408441f99016) (w 0xd9a084c2470232 0x46406d86130b3a 0x1734291810904d6 0xe3c11583a50a26))))) (q (q (q (q (w 0x426066875d0892 0x1e6408480bd1299 0x58417b87988213 0x1e62084c1090f26) (w 0x19c25c42f785d6 0x1e321a6c0e301ce 0x8ac1a6810905ee 0xbde0c783468213)) (q (w 0x63c09e80ff0a45 0x6d60da8522868f 0xc8430f434d8456 0x104c22a83bf07be) (w 0x5843c9849b0296 0x414880d3069a 0x1e3c3a083470f1a 0xddc192875d0456))) (q (q (w 0x2fb20a5c1090eda 0xa4607180e700ce 0x4243b682db0295 0x5d2084c75d057a) (w 0x187a0a5c17902b6 0x7741a6415b8612 0xd0c10c41098212 0x1b0c0e9823b0496)) (q (w 0x2a4424d819d0242 0x7543cc86d70f2e 0x1e34084847b0f26 0x28c20dac1b508ea) (w 0x184402b80a90fa6 0x44414387f303f6 0x3bc3c9879706ee 0xaac0ef83450eda)))) (q (q (q (w 0x1e3c3a08475009e 0x6d40a8880303da 0x1e4a02bc7990212 0x1e4a16dca911572) (w 0x159c55c84270222 0x1e3416d87970a5e 0x6d4401879900ae 0x230a02bc1090f1e)) (q (w 0x166c13a86430b72 0xaf40a881730b02 0x42402b875d02e7 0x148c13b85fa836b) (w 0x42422481b51006 0x1b0a0dac51300ae 0x30c20a85cd04da 0x42428980571006))) (q (q (w 0x1e340ef8793071e 0x3bc010426d836a 0x91c3f9894d115e 0x43c4a64275871e) (w 0x4440a480d504ea 0x77c3c9826d03da 0x15c3ae82bd0f1e 0x43e08481b50f1a)) (q (w 0xcac24c8bb50a8d 0x110c4648bc108be 0x9643ea863f09de 0x4842e885d30606) (w 0x7ec4578a3110aa 0x91c0f681510fe6 0x13145e04259864a 0x1f3c43581551192)))))) (q (q (q (q (q (w 0x7b42e181110fa6 0x1f4c144879284db 0x964518885508de 0x162c13687f303f6) (w 0x6cc30180cf0c96 0x1d040f6848b0292 0xc940a882bd0f1e 0x13bc469427586ee)) (q (w 0x18fc0b2846b072e 0x174c40987d511f6 0x5a2144c1510ba2 0x23842dc809f1256) (w 0x13044698bb50cea 0x5442358bc109de 0x17e216dc4a103aa 0x193c0c187ad002a))) (q (q (w 0x18ec43588130faa 0x86c30b84a105b6 0x180c2c585ad0512 0xc941bb8151057a) (w 0x60e0a480cf019a 0xa26149805b127d 0x1f540b288d3072d 0x18ec2d685b91026)) (q (w 0x7d44ef858b0c86 0xddc0c184f309ee 0x5440ea8289064a 0x13dc3084183857a) (w 0x1c0c3c9818302ae 0x1db41bb82751006 0x1d743c78741021e 0x6d43c6810900ae)))) (q (q (q (w 0x4263ca879900af 0x43e1d683270755 0x1c40b682550135 0x21545c7415780ce) (w 0x296a0b6c1cf0396 0x69c1cd418382c2 0x14ca0d3c475054a 0x8cc06841b58c12)) (q (w 0x26a068c2730472 0xe2c022861b154a 0xfe41f4800a808b 0x14bc02280d08397) (w 0xcfc19b855b038a 0x1adc20f800f0396 0x5e3948009002e 0x11638588690135))) (q (q (w 0x182437087490411 0x34609486430c76 0x4ca0b8c1bf02e1 0xd84005413387ce) (w 0x63428f800a837f 0x1084005418d92e6 0x73e20d800a838b 0x7d603380710135)) (q (w 0x1df2104c3530ec1 0x290c1d942338212 0x157c2b0850715aa 0x1bcc2fa42738a2e) (w 0xcc421e42758ad6 0x15ac2fa800f07fa 0xb14233400f883e 0x36403380e68513))))) (q (q (q (q (w 0x21c07a42c58136 0x10e02180910102 0x10c1b5836301e9 0x191410081ca8087) (w 0x246257800a810f 0x2a07ac3fb0015 0xb7c0e5c9630e02 0x21a16dc41f0ae2)) (q (w 0x21e28b841f0ae2 0x5a029c0530029 0xc1409f40178ad6 0x17e424f8548827f) (w 0x2a181cbb503b6 0x241fd83eb00d2 0x1a620f8571100a 0x153a182c52f0e59))) (q (q (w 0x52a184c07b1016 0xa22028c17500a2 0x194c277827b0982 0x76c2a48545093e) (w 0x9ee3ea83d71662 0x2a144c1f501cd 0xadc16b432186d2 0x145c1db83b50a0e)) (q (w 0x85a193c20b019a 0x792014c0c50052 0x129c0c440898112 0x15ac18240c5883e) (w 0x15240ad83aa8313 0x13c42948b970536 0x75412488d30942 0x7965d3841682b7)))) (q (q (q (w 0xa6e0cd830d03d1 0x27c2182c1ed03f5 0x91c44142418482 0x3d61f580f4861b) (w 0x1f72043c009010d 0x1f64061854d0092 0x95c04c84868093 0x2660048517159e)) (q (w 0x196032806f0cc1 0x2a037cbd90db1 0x30404d432b863e 0xe0c0618aba8663) (w 0xcfe5fd877a866f 0xd0e3b484970f49 0x1b442b3822b107d 0xd1e08286cd020a))) (q (q (w 0x1af411bc1dd046d 0xcac41e434d820a 0x25b411d824310a6 0x12a40d7823b047a) (w 0x108c04842438012 0x2431787f105ce 0x20c25b825e8123 0xb9c608856704ae)) (q (w 0x24400485150fe2 0xf2c57d83bc8107 0x97c1eb893284bf 0xcae1a3891504bf) (w 0xd1e0948551117d 0x5121a9c1df04ad 0x13ec12b425d84ba 0x2429782e70ace))))))) (q (q (q (q (q (w 0x2b4c57d877886b7 0x97c1de89330796 0x17e426084dc86bf 0x1c940a9811f085e) (w 0x1f2c2dc865111e2 0xf541e688bf0c6e 0x54e0ea82810722 0xd8647b835b1205)) (q (w 0x54e48a83cb02a6 0xd6c24c81ff0f3d 0xf2c0a987b90fe2 0x20c4944153922a) (w 0xe3c1e58153044e 0xd8448a41538a22 0x1aba0a9c3cb02a6 0xf640a982270106))) (q (q (w 0xcac1e5835f071e 0x1dea0a9ca9f04be 0xf2c57d87790122 0xd7e12f8a9f02a6) (w 0xd86514846f06f1 0x11bc42285f11361 0x1fda1b0c3610f46 0x29bc423828b013e)) (q (w 0xdae041877b088a 0x211c145809f068d 0xdac3bc869b14de 0xcac1e5835f06c2) (w 0xd7e0a98a9f04be 0xd0c12181b50c6d 0x28a423787a50f62 0xf2c2b985b70122)))) (q (q (q (w 0x6d614083d5079a 0x90e0da81df0f7d 0x1e8c0a889c903e1 0xcfa0dac1b50486) (w 0xe3c0da82270106 0x97c54f815306be 0x1e320a9c3cb0656 0x6320dac79903be)) (q (w 0x1f7c0c9418d8af2 0x15e422083210af2 0xd1c3d241f18a86 0x44e2b78112844f) (w 0xf2c57d876d0ef6 0x2443cc424382a6 0x1b9c273800a84bf 0x97e2b9825f0a86))) (q (q (w 0x159c1ad808f0509 0x1e62195c5150f32 0x97c195822b0dae 0x26b2195c3cb02a6) (w 0x13ec187811704ba 0x2c142866d0966 0x1454220867905b2 0x8ac08bc5750dce)) (q (w 0xf2c12f832b16a6 0x27240da425d82a6 0x54414389230f26 0x584189425f8d86) (w 0x87406682908627 0xc4c3c9802f0ba2 0x1e3436181ed04de 0x91c12f822b0546))))) (q (q (q (w 0x90c0a9825d0fc2 0x97e0a882868487 0x7c408986d10f72 0x54c12e87e10796) (w 0x2cac04d41f18486 0x90e03d897d0e66 0x3a406c80b90135 0x90c00681f501ce)) (q (w 0x181a0f8c1f10456 0x1b9c537827107ca 0x89a12ec5750cf2 0x1064145809f07ca) (w 0x25c5378847083a 0x44c357877b048a 0xb1204bc009129a 0xe0c4238a930166))) (w 0x25c3bd82278456 0x4bc94d0226 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,454911396825079830),(1,1769950938648330244),(2,6789194543930004275240),(3,1013422626637512837),(4,163),(5,14631420108),(6,136903627702419),(7,9408979020254092648605),(8,119860593524871),(9,1013431975707648145),(10,1657386792527716425),(11,9408979020254092648649),(12,1139536065151549513),(13,16979255381),(15,881502772208323254499223568389),(16,3099219652964123844614),(17,170980836548649),(18,616562146253667680506291388469),(19,1013427026496077981),(20,8117414167029220417588),(22,123709353599123),(23,126035128889805807785836597),(24,17047003220),(26,80273342496881),(28,32039855025575894636969988),(29,15348082927576656674823),(31,1612459097478021127),(32,77380661402831321465847861),(33,594279228977908990835833241735),(34,8892362091552159899794),(35,12349399175),(36,77682819070744941636812852),(37,13423403151),(39,15369674953),(40,8560185567693155401768),(41,33617972143531301243049359205188067950834313478150),(43,1148554809210306647),(46,1148554810687758388),(47,886468443387365297128621801488),(50,1080944184649654312),(51,9195020328),(52,9408924968811555791005),(53,110510717607976),(55,67132261031759413856219153544220033028),(56,9195003944),(57,110511455912069),(58,110510113595432),(59,9731907624),(61,13490004008),(63,6383280597668063223860),(65,77078356174451174844629045),(66,1117014767808077896),(67,1148557009375469783),(68,72543186926155968013262889),(69,932341889620869256),(71,77077286110162063106768937),(72,9408979025202968756439),(74,1835152),(75,75263749806762786562932789),(76,9408979020253421543625),(77,9798992004),(78,118207835955252),(85,4612194980716792684617),(86,3099179116718851145732),(88,10000425012),(90,1031441426146369683),(91,959370085729984564),(93,10537312308),(95,10000310324),(97,14295408692),(98,77077323003650210861916310),(99,1031445275242373253),(100,117108525670452),(101,968391031362986036),(104,108508951569199819810840617),(109,14362534021),(111,508965587604021296),(117,121508518396059),(118,1153061709319610556),(121,77380144830938617283666056),(122,123709890871453),(123,1085469776657268881),(125,1116972981668618372),(127,611612505554079163135789662260),(129,117112150016204),(132,15033172055),(135,1540278906820091926),(136,11400596802590350942249),(137,1148554809278431447),(138,11806479219254102499369),(139,5132066196407287939256600177844265),(140,126038375674401963643805756),(141,557140121105158536195325837469),(142,1117003218574016565),(143,14647097636781151133702),(145,89462466222551896017911816),(150,563012082606710829),(151,3726683702385613094917),(152,574473094896295818595895672964),(153,9445881507354026614992),(154,10773348927599370608644),(155,114912388505734),(156,1080989819751538889),(157,9445854485756463734997),(158,125905154768936),(159,623994323798522626956705439784),(160,1860048775021256783),(161,125905155432500),(162,774709854475821097),(163,1026915284114505769),(164,391853303111426070),(165,8560118002701749501992),(166,633901773527669425849100837065),(167,3468379744108309454855),(169,118204010307637),(170,20804157487),(171,1049439877441421352),(172,5111761501465225093724939937620132),(173,34714767689252523369448272195981433973882126319638),(174,136351857418281),(175,8782545827965852218809440375291908),(176,136905372803112),(177,846779399838072843353612001286),(178,162735304548388),(179,1753174),(181,169330495365149),(182,14906365385719207501862),(183,128105521225768),(184,797231701709414441),(185,454911396019609641),(186,8560118003803140194344),(187,609131483703406362285637804105),(188,8560118009300698333224),(191,144294679154193265947890660727594902978564),(192,1117016417613045964),(193,1148554810351878184),(195,123709353918621),(196,1148557008301170740),(197,8892344075504248758429),(198,1121528813467656405),(199,136904835899432),(200,102266259734690),(201,1121520016971981000),(202,423386199433322527),(203,15976492714779965038633),(204,1400675013006532637),(205,15385147558008279416877),(206,486444288314777636),(208,9335174023513431007433),(211,616563358684819084082625814569),(212,4237311747681774469810706184014048685703135236),(213,1148550411231813822),(214,633902378470248624474554032341),(216,13208323652227797712937),(217,3210102804130436554759),(218,1121528813399605344),(219,3992279859613622518145320220076544872271102018),(220,1153058408100331572),(222,5172640920948884669439943491420213),(223,1085491219885859020),(224,4612194980716792545333),(225,16644276255),(226,1148541615004664012),(227,16108085391),(229,1153054010859307226),(231,1148541615004565708),(233,508954590675542047),(235,4169450589554852831249),(237,1711436583985127484),(238,136904835670056),(239,140204444623077),(240,1080987620459790493),(241,391853304453603350),(242,63145794593113458378672555996301623326),(243,1117024664621449257),(244,14020088505352818696245),(247,59485244966323649692154917557346189356),(248,1121514515252092981),(249,3394592769464752218180),(250,9799016488),(251,12550823988),(252,7859213776699468972072),(253,11363757328498919055401),(254,1387155418501259293),(255,59380406329385),(256,9408979023553701355727),(259,13208323654976576782377),(260,1657456617690325089),(261,170427859410966),(262,1121522215726686260),(263,1139547611433148617),(264,139102516387987),(265,1531277205459083332),(266,828760198978109492),(267,846774597487591476),(268,846777896022474804),(273,16643710999),(274,9408956494009484419229),(275,1121517267924459560),(276,1121514515252518964),(277,16711622696),(278,1085481872896081960),(279,1148541614467727558),(280,139654957023444),(281,15034138720),(283,136905708085288),(284,1564845),(288,1711436584052023349),(289,968384433152565288),(294,1148536116775346377),(296,842263300809064500),(297,1148550411231879313),(298,101166076813364),(299,1148549861341847756),(300,302344866278777127333341466356365094778902417925783556),(301,3210102804131241861142),(302,76473745650161623049625813),(303,563012079385387039),(304,2080912),(305,76171182140351087094431797),(307,1400675013476393001),(309,4726328860560654829928870392078388),(310,906265502187565194857853394985),(312,123709488275657),(313,9445881505704490631358),(314,1148557009308360919),(315,140204444622900),(316,140204712927451),(317,567650473512517737174283131059254327394308),(318,119998505593084561550655492),(319,76171182117838041390915780),(320,67),(321,1008920676277534853),(322,9445854497302543892680),(324,101165137281064),(332,8449599697538193727694),(333,38094623734684172804971796834266414497363988463620),(334,1148554809546907849),(335,812186592452325406393152118854),(336,1031441426414805140),(337,136904567349288),(339,117112082866309),(341,9408960999806658117728),(343,1026937276964864197),(344,1148554810285105371),(345,1108003719927685255),(346,1139543211977113684),(348,170980635361321),(351,32039744336102603119566879),(353,136353871487108),(355,122105418761066290992218134),(356,132506789158952),(358,11400650838088157200425),(359,4612122919274396909628),(360,2951807853052454838280),(361,9298167881594994860073),(363,124830999840710021222023209),(364,123709689569481),(365,1148550411231879368),(367,140202431144136),(369,8302034749398053003409),(370,882795697455374469),(371,9408979025201693687970),(373,140204444524584),(376,16107962480),(377,1121528813467713737),(378,15385147562959034818613),(379,1121522215591247912),(380,140204444622888),(381,140754200363048),(382,932334193106534532),(383,132506789388328),(384,77078319244940828349309135),(385,8032775075259019681438149892390972),(386,1387177408263987241),(387,120410818715796),(388,110511455109160),(389,32039670540121858879045636),(390,4612235508163019161636),(393,136905372655656),(394,1044945627757707304),(395,77380587629365827590594708),(396,564567156693471051244406808628),(397,3726634162791054098468),(398,138554573168781),(400,1085491219885859022),(401,8228180198764080906376),(402,8322211925),(403,124833029005076127409414185),(404,1387137825308483604),(406,136905372737576),(407,1153058410315260105),(408,117107988775046),(409,1031442526463107124),(410,93393246248932489359147049),(411,118211795853364),(412,1153061708514468047),(413,1144053407868928097),(417,107603769918622112909008937),(418,140204713124072),(420,12987016787981905879119),(421,9482765981704517034036),(422,1121531553655619624),(425,9408960999808134996172),(426,9076766473647127969940),(427,101553901355195060925857864),(428,2080797),(430,1117025213370474697),(434,6653432572926306143529197363601478),(435,8412674679794329354372),(445,140204444549345),(458,15384998935372755279892),(463,5192923331761425184928329394389193),(464,208915598762076),(467,15385147558008749203492),(471,1540282755446284295),(477,1013428127551529110),(478,1278049),(482,9445849982156366487709),(483,140752589643931),(484,117111747322013),(487,4612172460519565484112),(489,2080924),(496,1139534415614607388),(498,1031444175731146949),(504,1139542661952815261),(522,136905708339252),(531,93096733982840337199439913),(532,3726625148993387438100),(547,1121528813467656244),(549,3726665691837676298313),(550,126035128835757662777286697),(553,13134536697924534214661),(555,563008784071827497),(564,990887036851560596),(581,25692699261630871540932613),(584,77078356138425126470566036),(585,9335174029560744943764),(586,8560302679977648242821),(597,86321730297989),(602,16107044893),(606,1135037413527748780),(612,1391667813751791620),(613,11806479219254102401053),(614,391851653843959830),(615,1153054010859307153),(617,138555177050236),(620,14906365385719274635286),(621,139104395993301),(624,1117016417478754461),(626,126038634221539773659914281),(629,1139511871801630772),(630,1112490274037334068),(637,9445872513899338244253),(642,108510538182926859176943657),(644,68916630976878448095764628),(648,454910295165706260),(655,1153054010859233485),(665,1387164214594281513),(666,1148557009375371469),(667,15237465500335848390697),(668,1121528813736173752),(671,1148554259522642124),(679,101165606961204),(684,455615737116792050061786447924),(685,1153061706769506511),(686,982950688465484380441963544597),(689,1000349550337257283003001471029),(704,1612344197774909481),(706,1751958533056086060),(707,9408961005855583051933),(708,563000536660877332),(709,1823994134176776196),(712,15385147558008749203476),(713,8855464086055177527368),(714,423386198627917846),(715,1112516666678870180),(716,71946615422696261560994911438455848964),(720,1121528260959535200),(721,9335174023513430990996),(722,391853303111426079),(725,136349979156614),(727,77380587633793000555323433),(730,1013431976244936861),(733,14352044320389790793794),(735,1783483730447679532),(736,1121520016501964884),(738,169891592577062),(739,1612350795784314959),(743,1589839394113216572),(746,1031448024021835924),(747,3547447),(751,8892235962171398430856),(752,4612194980715517476881),(754,3252549),(755,9408924968812025708745),(759,3481929),(760,1157563659410940060),(763,14942340130748496445506),(764,14610298737421724516418),(765,1080992018976014377),(769,1787976885251268612),(772,3547445),(774,120960574963764),(775,1139536064413335652),(776,47834259144711),(779,6287809446716918162632107991646212),(781,950370033166598281),(783,262472306053458110236139733022),(787,2064508),(791,1148557009375387855),(792,3449189),(793,3481957),(794,1144039656925863977),(796,117112082342021),(798,4169459615997574381606),(799,3481959),(803,567611759503734255396903468784800263159852),(804,1148554810352017592),(809,309519165997544756919897989124),(810,3481969),(811,13422362653),(813,14227767325),(816,131951194325124),(817,15385147566807593812028),(821,117112082825268),(822,123708816728197),(827,2080992),(828,140752589652175),(836,2031760),(841,1013427028240867476),(844,139104865665236),(847,1139528367697264668),(851,118211795779636),(856,959380530956247174),(860,1121531563320606945),(868,1121520015695740980),(873,120960574529683),(875,140204713124024),(877,1121528813736173783),(879,1148550411231920335),(881,1153060607123661005),(882,828760199582089268),(885,34155733495852522185310281),(887,1143962138134880276),(888,140754200477748),(889,1153061707440644303),(890,136354073264332),(891,1121523864859607092),(892,1031442526463230085),(893,1148557009912176828),(895,16912449632),(897,1148554810352246968),(899,12544240881519320178708),(900,1026937826451808308),(915,1013427027905683604),(917,9482761497898582409440),(919,123709756710964),(922,140202833797267),(923,140754200223796),(925,1148541615004549255),(929,1139534415213010996),(933,15034122324),(934,74958012979554831181619253),(937,139652406370436),(938,1148554808405721172),(939,37783470270965980770877486),(953,1441220604396478512),(968,34156213124698791014170662),(974,1540278906820042774),(980,1148554259388358860),(985,1112492474402897972),(992,1540282755446358089),(993,1540284404713799759),(994,562996688168853533),(995,1013427027905683508),(996,900773258164101192),(997,3416421),(998,1148536116574019782),(999,3383639),(1001,3383607),(1002,3416445),(1003,1080982121559294004),(1004,120960709206068),(1005,1153061708313116883),(1008,138555176222816),(1010,126038375570805974517588009),(1011,1148557009911390269),(1012,1153058404811571252),(1013,1148539965200285846),(1014,37783101282034714585768009),(1015,3121521),(1016,1148557009912430812),(1017,169333179719700),(1018,1112492474402766900),(1020,6789185535631103860788),(1021,828748653166395444),(1022,63776814436899185663033489),(1023,1121499673254854708),(1025,16711622708),(1027,130870131137938629734080550),(1029,12415565864),(1030,136904768675892),(1031,8302003219252859027591),(1032,2548021),(1033,3416405),(1035,950360687451996212),(1037,1080985420899664029),(1043,101715294879772),(1049,1153054010859290825),(1051,3023207),(1053,139647976636468),(1054,262470492037476332793191841836),(1057,7933005284632488460420),(1063,1044947826982305928),(1064,3416373),(1069,8560253131035562279046),(1072,3514709),(1074,16644177951),(1075,1116940542048518194),(1076,1031448024156020871),(1077,3383655),(1086,118207634505758),(1092,110510986133649),(1096,1121512867863625780),(1097,34155880916661281571020838),(1100,3514711),(1104,3449161),(1107,170430141087763),(1109,37783433377471237355864141),(1111,169328817643556),(1112,11990861078954968186946),(1122,12544222866021097578525),(1127,34155733401264832295256072),(1128,3468379744108309430294),(1132,12544240884268099321929),(1133,3121493),(1139,15385147558010427047996),(1141,141303955292272),(1144,10920981453922841731110),(1147,15301640289),(1149,3481897),(1151,170430141087775),(1153,2080865),(1159,15302656100),(1162,16912449633),(1163,936835043887792261),(1165,13422567496),(1166,16107044961),(1167,9187528003976283455560),(1168,170441348390950),(1169,170427859386399),(1171,17046364183),(1177,14227873876),(1188,118211795779732),(1192,1144039663100141637),(1196,262470492295739760873408970758),(1203,1153058410315161801),(1207,3394592769464282038292),(1212,1153045214564933789),(1214,110513267908741),(1217,1080981571735781447),(1221,136352931922057),(1225,1013430327111630998),(1229,131948912238615),(1232,1139534415078768788),(1236,170430141210655),(1238,1130533264211607716),(1241,1121528813467541688),(1245,13422362687),(1246,391846156487090196),(1252,1400675015154114601),(1255,196819964174377),(1256,202317723689008),(1263,196819158614057),(1264,196819359940649),(1267,1139527817807634633),(1269,26296571781038489540403204),(1277,12349145109),(1292,119687567288493311217205314),(1293,7674777876554807648392),(1295,1148554810352271575),(1304,6287809440369467228269954585378820),(1307,140204444623080),(1311,2031645),(1316,1139547611433017528),(1317,140204444491960),(1327,1121531562515046584),(1328,454910295769784361),(1331,12349243527),(1337,1108003720128938134),(1347,195720318328868),(1348,1153054010859307209),(1350,169328817643540),(1351,9187478466036428816584),(1352,563012082606710825),(1357,990909029500035205),(1359,2031713),(1370,1148557009912447198),(1372,140204444623049),(1373,117112082899092),(1374,1121518367436087431),(1377,122060220784775),(1379,1108003719927611527),(1380,77380661420850671200747726),(1381,170430141112351),(1385,139102651064477),(1394,9408852908469007302810),(1398,1108007568822427783),(1402,1711436585126035509),(1405,120960709206173),(1421,122060220301447),(1424,120960574890117),(1431,170428463489065),(1432,15385147560759206117436),(1433,1860055372158091323),(1435,1121522215726686392),(1438,563003285439946772),(1439,226503556562992),(1442,1153058409174081720),(1446,3726656681889508171817),(1447,1540353673946349590),(1449,1139547610023649464),(1452,117110337503365),(1458,1148554809748234424),(1468,32644723813294625893433412),(1471,117110337675414),(1474,11363649245956354228265),(1478,1387177408666705956),(1482,1013431976714641553),(1487,14647034586384019038212),(1494,208915598762037),(1495,208915598770235),(1497,227056332455986),(1498,119688268305299409180672066),(1532,1387164214124494893),(1542,16644833436),(1543,2031772),(1545,2031840),(1547,1117016417277452433),(1549,16644276321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c3f080830f31 0x5aa041c3cb0d46 0x44c35781510b8a 0x1aba143c3cb0106) (w 0x8ac5a987e107c6 0x25c0418113050e 0x20e0a983cb03e2 0x22c021807d0135)) (q (w 0x2a045c06500fb 0x305c04580930102 0xdcc432406580ca 0x107c3de408b8872) (w 0x22e366808b012f 0x20c0a980970f29 0x2e5416f8c16812f 0x25c3de88650872))) (q (q (w 0x20c3ca83cb0d9a 0x4dc046408382a6 0x12cc12b404b8096 0x23600487f105ce) (w 0xa6204bc33d0645 0xb0a09bc419083a 0xfbc005415380e2 0x1d409f41f18802)) (q (w 0x4fe004819080eb 0xbf20c8c0090921 0x243fc42878012 0xa66004861a8523) (w 0x3da162c0090d61 0x2408d40f78012 0xb9e00487fc8237 0x210a013c009004d)))) (q (q (q (w 0x2406242fd8012 0x30606086f88013 0xfc23582bb0615 0x2314149828d09ea) (w 0x18ec2e588610732 0x7b41ca81fd0ba2 0x2bc0fa403f814e 0xb9a062c0e701c6)) (q (w 0x1a2a173c3550716 0x2b0c00881010026 0x1dca008cc0f0b56 0x1a2c2ed807d0392) (w 0x19b408087d30dea 0x38406682c3043a 0x1eec366826f0022 0x1cd420f800f03ea))) (q (q (w 0x304c0f687bd05be 0xb6c3de4011981e 0x4660980110617 0x3c3dd825f0d99) (w 0x303c60987b50f7a 0x304c1858011001f 0x404021868a8023 0x203c4c9884f02de)) (q (w 0x47405785ab05fa 0x1b34121807b00e6 0x10e6078c130022 0x19b40c08b9510c9) (w 0x15ec1fe80430586 0x304c00886cd078a 0xbc3d04043981e 0x91c10e80750ba2))))) (q (q (q (q (w 0x1eec06682c301ba 0x1ed402180170012 0x7b412182710eee 0x304c00886cd04de) (w 0x1a43de4009981e 0x303c60980110012 0x25f2007c00f0013 0x13841dd82c302ba)) (q (w 0x44004800f0116 0x2bea004cc0f1826 0x1f54181400f87ee 0xaec2d9811f0023) (w 0x91c46781690582 0x66c2e8402f83aa 0x1ce2b381ac8087 0x1d5a021c043058d))) (q (q (w 0x1bcc0f04075863e 0x4dc1f9800a8117 0x2e434840af883a 0x42c07480e710fa) (w 0x340fa822b020a 0xd205cc7990012 0x7d407380d916b2 0xd648e800d0456)) (q (w 0x1e8c3b789fb0b11 0x24cc0bb891481bb 0x7d4151851501ba 0x247411586d7001a) (w 0x27c3f94035806a 0x1db433a89490c12 0x7040558af50516 0x1e4c3c687e10936)))) (q (q (q (w 0x20c05c86d7006a 0xd6004822b0546 0x2af454782c501d1 0x145429082270866) (w 0x2ae00681f50456 0x1e943bd89510381 0x10ac3f082a30f72 0x2ac28a822b1492)) (q (w 0x8ac04180351496 0x27ec3f940358012 0x164c57a86750c12 0xd43b486d70ece) (w 0x20c151822b03ea 0xa1a01ac009001a 0xb3454640ab8566 0x3761fa825c8173))) (q (q (w 0x134c073c25f0da1 0x45a06ec0dd023b 0x21440b586af07fa 0x2436889230ba2) (w 0x1dec08e803502a2 0x19dc004803501ba 0x10437d40dd8f72 0x2e2020c567080e)) (q (w 0x2aec15b809f048e 0x2af406c825714e6 0x14541c180c10136 0x19840e382828173) (w 0xd4c2ad8ac3156a 0x1cc02084fb07e2 0x14bc2b38285011a 0x10616f800d0a2a)))))) (q (q (q (q (q (w 0x1b3c54880b911ed 0x87a039c2d3020a 0x164066858b0086 0x28c054802f05ce) (w 0x162433d8691013e 0x1b3c086810b048e 0xa0408286c70d7e 0xb4c0a881ed03aa)) (q (w 0x3428a804100e6 0x15bc20f813a8083 0x149c3798ac88087 0x4542ee87d50a8a) (w 0x9a413a84d3048e 0x10420f856f04e6 0x1aa2039c2f10083 0x91c42881fd0116))) (q (q (w 0x248c26987750ba2 0x15bc36582750086 0x1040a880730226 0xd4004808301ba) (w 0x9d412f87668083 0x1da448d875d0d7a 0xd601a80410ec6 0xc52020c515046d)) (q (w 0x213c12b404380a2 0xb342e882b7064e 0x1ce54685910b86 0x240c3f081a10f31) (w 0x22e02087b901ce 0x17441728121074d 0x33443e820b0552 0x1e4039809f1112)))) (q (q (q (w 0x4143678247012a 0x11d459b85f1053a 0x14544b3808b0ace 0x159c2f8808f0082) (w 0x2cdc4b3808b053a 0x2401a80410a2a 0x8f429b40738106 0x23c4449808b8b62)) (q (w 0x18d40a887a5093a 0x1cc020808d83da 0x23e3dc8009006a 0x7fc44987e70d9d) (w 0x54408286c51522 0x1f8205cc04103da 0x1b143c6825f002e 0x224c3f387e081bb))) (q (q (w 0x5440f68a9103fe 0x2e602080b901ba 0x159c21383350ee9 0x7b422280990a5e) (w 0x37629581b08133 0x113418684a50c76 0x2643db80e7848e 0x10409481ed03fe)) (q (w 0x1cc04780b90f3e 0xd60048083006a 0x1ce31785350015 0x1e62047c26f14c1) (w 0x21ac0cb4099831a 0xd0c3d286370c5a 0x1ec43bd87990db6 0x26648183130132))))) (q (q (q (q (w 0x1b3c3d180231245 0x129406e402382a2 0x4a40ff80d1061a 0x8c12381050d8a) (w 0x287c039816103da 0x26416f81df0706 0x1dbc01f86a48173 0x273a01fc75f0f36)) (q (w 0x6f425f803f0a0a 0xc4420280ed0476 0x18bc29780910016 0xb7c0ef856d0a2a) (w 0x39c011403f82a2 0xfc47b812903fe 0xbe40ef80b903da 0x99c59740238132))) (q (q (w 0x1f840da826f048e 0xb7c039818d0d86 0x29c351403f85f2 0x6d43b684050852) (w 0x244043800b0eba 0xbe401f82df0c5e 0x77c16d878c80e7 0x4bc2298758810f)) (q (w 0x14cc2e484c90c66 0x91c043844503da 0x8c01f80730fc2 0x8dc011c09905f2) (w 0x2724490403f8a2a 0x9c436d877b0f4a 0x8c481879902a2 0x8c23d8a1f007e)))) (q (q (q (w 0x260418009006a 0x1a2a011c8990f85 0x1ed40e481d900ca 0xfe1fb85e6806b) (w 0x1960f681510999 0x13741b284c11161 0x25640f9407389be 0x10c42e786ea8107)) (q (w 0xd24181408786a2 0x2cc443086290ce6 0xcc2048c3d70426 0x1b407d40998166) (w 0x239c17a829a80db 0x162405482470faa 0xc3c29f40b387ae 0xd205cc43b0882))) (q (q (w 0x1eec3b9802d060e 0x1f4c2ed80b90ad6 0x1ef436689a904de 0x1e1c1fb8187017a) (w 0x2a7c3ca8c0f0012 0x1f3c30f827c806b 0x170c1ef83d1176a 0x91c15f87f30b12)) (q (w 0x4430940d1864a 0x7b4308879d023e 0x43a008c32506ee 0x1fcc06885c30f9e) (w 0xc92068c32506ee 0xd406ec7770e9a 0x243c387ab0eca 0x14fc1718864806b))))))) (q (q (q (q (q (q (w 0x1ef454f87950792 0x1512073c7770d9a 0xf2c0f08af500ea 0x24c040853f172a) (w 0xdbc0e481cd0f7a 0x1f542ed868b0ee6 0x9bc2e887d30202 0xc9412386cd1352)) (q (w 0x303c01a807b01ce 0x243c3874f0f6a 0x2e201aca9f0f2a 0xfdc0c387bd0ae2) (w 0x2a7c3ca8a3f0d56 0x1d9406e803500eb 0x20600487870f56 0x8b43de857101e5))) (q (q (w 0x2041b6807b0592 0xd654f8795006a 0x2dfc355408182ba 0xb42040c081147e) (w 0x20406e4093857a 0x1d9400487870f56 0x28fc01386aa8103 0xd40ae8a9f0f2a)) (q (w 0x196433a815a8173 0x5f40bd85990c32 0xafc051858b058e 0x122c12381b301a2) (w 0x2e43bb8377064a 0x1ed404080cd03aa 0xd43c387ab0e9e 0x7b40048765153e)))) (q (q (q (w 0x2e60ae80268103 0x1eac06e80750101 0x1d63b280090f0e 0x15c428f853f099d) (w 0x1eec05c86988103 0xd454f87950012 0x5744fd89bc8173 0x91c01a80090f0e)) (q (w 0x1a2403c8c0f0172 0x2a2201ac6cd00ea 0x17a03ac833044a 0x17e3e7886b1142) (w 0x2e600483bd0465 0x13f428089e7073d 0x13c3d140d18a3a 0x39e0ee82fa81bb))) (q (q (w 0x10ec371873b06b1 0xfd424980990882 0x1f84192865b0aea 0x240b3842b006a) (w 0x8ac52586d081db 0x3c42a240f381fa 0x190c33a89df09de 0x81405080a502be)) (q (w 0x9140f6811103f6 0x3cc0ea80df057a 0x59c05c803501da 0x28625a86570012) (w 0x29601a857501cd 0xfd406884750299 0xaac30740d18aea 0x7b40a888930462))))) (q (q (q (q (w 0x1f8400480a501a2 0x91401a80b90856 0x3443ba40a58142 0x1f840b3801b014a) (w 0xd4050842b0012 0x240b3401b8172 0x7741bd8358814b 0x34605080b9006a)) (q (w 0x3b6548825f0d89 0x12945978643040d 0x5440ff8199100e 0x3b43d387850f3e) (w 0x28405c80090272 0x3b6068801b049e 0x1ec4078c11102d5 0x1e6c07840f38ef6))) (q (q (w 0x144c2b789670ede 0xd454880a501e6 0x1ee4155879e81e3 0x3c43ba80a70a22) (w 0xd4050842b01da 0x6e068801b0172 0x10ec35786e30e75 0x124c2ba80990882)) (q (w 0x1f84192869f07c2 0xd400486a10856 0x292a04cc01b0172 0x2e401a86af104e) (w 0x97c34840a18036 0x6c35480990142 0xe6c285827e8037 0x3a204cc2a505da)))) (q (q (q (w 0x28611580bd03ea 0x245401a801b0422 0x69a053c0090466 0xaf403240b99536) (w 0x2f42b3831681a3 0x3c6201876901db 0x100c05c80ed0119 0xd4053801b01e2)) (q (w 0x162c194806e81db 0x1e4402d84c3015a 0x35404980cf0222 0xaf414081d502a2) (w 0x37c02dc0d106a2 0xc9400d80ef01da 0x8cc05381d502ce 0x3bc02d406f8012))) (q (q (w 0x2b63d7832500b7 0x5945c28bf90115 0x37409481ed0222 0x1bc3d780ad0ece) (w 0x59c00d80a70466 0xc94499406f8012 0x1bc3b6800902ce 0x1be0048167064a)) (q (w 0x100c05e88eb062d 0x6c03787b70eea 0x2401a8167064a 0x134c05e849280df) (w 0x2c27d82848117 0x144c15885870a5e 0x15d404586790462 0x2403784d307fa)))))) (q (q (q (q (q (w 0x206a037c01b006a 0x264174885b0596 0x77415280b500d6 0x2eb43f7820880d7) (w 0x171c41b80148117 0x554120883c802b 0x17ac2eb87d50336 0x28642f2829f0be6)) (q (w 0x7b415e840f081a 0x19a402f866e8133 0x26424f805f95ea 0x17a04cc3510502) (w 0x126c1a8810d085a 0x1da4175875e80bf 0x4342168098814f 0xe3c02f80a70133))) (q (q (w 0x104401a86bd0116 0x1bc00481670466 0x8141d7816280bf 0x17a430487cf115e) (w 0x282056c1ed0be6 0x91c04383cb0da6 0x59c00d80351236 0x17c004823300de)) (q (w 0x148c28986d080bf 0xd402f81dd0456 0x17e0048233020a 0x16ea050c1ed0b49) (w 0x1cc2f1864f0282 0x1ce15e8351053e 0x1bc0b3808b00b5 0xe3c004823300be)))) (q (q (q (w 0x8446840b58036 0xd3c4554021829e 0x84278837d02fe 0xc143f988af024e) (w 0x1f240f681510222 0x1d7c150800b063e 0x91c14080ef016a 0x2f41838a9103aa)) (q (w 0x8cc03781670116 0x6c02f838f0012 0x2d602786c48043 0x17c0378a9104be) (w 0x24119891d0042 0x17e11580268043 0x346010801b006a 0x146c22f84690289))) (q (q (w 0xc1c06383e50cf2 0x31e1fb839d0a16 0x31c046856f0509 0x9c1ce82630a02) (w 0xfdc29d80bd030e 0x8401a806f01a2 0xdec3d2408d8036 0x6c00481dd00d6)) (q (w 0xb5401080250a76 0xd4046806f048e 0x2e42c387a480d7 0xb54123802500d6) (w 0xfdc01a806f011a 0x1e7a035c01b0042 0x9c13180c702e6 0x1d8c06880bd030e))))) (q (q (q (q (w 0x841fb806f0a76 0x1ac3c280350036 0x26a4365408d8012 0x2e43cf84e50ba2) (w 0x1e14046824700be 0x2401083f700d6 0x86037801b006a 0x7b4301855d12dd)) (q (w 0x170c5c6405f86ee 0x16ec2c281210282 0x7340e885e302f2 0x154039829f0392) (w 0x21c16782dd07b6 0x63c1158099015a 0xaf414082470ede 0x13bc0f7406b86a2))) (q (q (w 0x7a42a282410942 0x184c30a87d50c7e 0xd440f9828d048e 0xf5c1bb86eb081a) (w 0xa4c02f8a1880e7 0xf5c0f986eb051a 0xd44045806b06ee 0x3bc01a891b0502)) (q (w 0x8cc03780210036 0x136202fc00902ce 0x7b43018563025a 0xa5414785f90bee) (w 0xd4400a8b79079e 0x22c222849b057a 0xa0402f891b00de 0x5600481670466)))) (q (q (q (w 0x1bc045805b0035 0xba02dc00902ce 0x10340418037007a 0x1bac3e1879d0146) (w 0xddc1eb80730b12 0x59c140835100b6 0xbe037808b0012 0x28c4321827b0ba1)) (q (w 0x444308830502be 0x2a4412381ed02a2 0x162405480a306ee 0xbc48d403787ae) (w 0x560048233002a 0x2cf4017c0211265 0xf603780090466 0x8ac03d8a6710b5))) (q (q (w 0x184408f80910516 0x1bc123800903da 0x27c01a81dd06ee 0x8cc0b3802f007a) (w 0x1b1c00a82810012 0xf60048233020a 0x76c32080230ca5 0x1f5413d8b3103d2)) (q (w 0xda011c377048e 0x2a4011865113a2 0x75454885890146 0x59c01783d7007a) (w 0x5416a82810466 0x56178806f0012 0x28c40b680610245 0x17442d9859f021a)))))))) (q (q (q (q (q (q (q (w 0x544059858b0006 0x28c1bb81ed0c22 0x8ac2e040038152 0x8e00a8021006a) (w 0x1fcc05180530021 0x186430a86090caa 0x8ac06280cd075a 0xa0412381ed0c22)) (q (w 0x2eb2008c2bd06ee 0x7b40088bb30cd2 0x1bc052802306ee 0x29a008c0350036) (w 0x5401a8011004a 0x1bba008c06f048e 0x1ec2c380e9013e 0xd405280110456))) (q (q (w 0x1bc12380150036 0x91c0e986be8023 0x19d40f287c08047 0x57c31086190cb2) (w 0x4440678603060a 0xaf406f80650916 0x74c0f6837703aa 0x10ac0e986bd048e)) (q (w 0x59c0118281048e 0x8400a80110012 0xa743bd402380de 0x130423640258ede) (w 0x6a2017c03902fe 0x76c01782ef07be 0x28c0af86430cea 0x7ec10187f3024e)))) (q (q (q (w 0x1ec40f681510222 0xa040b380250b0e 0x440ea8a910046 0x6c01a8009048e) (w 0x4600a802100de 0x1d8c011c0010f3d 0x3343dc858705d6 0x522017c22b018a)) (q (w 0x161c3b181ed1336 0x1e143ba802f0f72 0x6c01080150022 0x1e92008c0350012) (w 0x1d7200ac769009e 0x6e027846f0d72 0x1d7c3c68579065d 0xbe4481401b8036))) (q (q (w 0x1b12010c0350022 0x77c00481670142 0x4448180350042 0x84004816702e6) (w 0x144271822c8043 0xc43b4807b02f2 0x440b0822b05f6 0xd417c8021006a)) (q (w 0x140419d402f8022 0xd40088769041e 0x7a01bc7bf0042 0x1f9426486370b66) (w 0x4a401cc533100e 0x91c0a887b1002a 0xdc0048167002b 0x16ba01bc02f0042))))) (q (q (q (q (w 0xe201ec52f1376 0x54401e8767048e 0x2ae43b0875f0252 0x59c01b856d03be) (w 0x8401a80110012 0x23ec00f4037805e 0x201c2e484c90c6e 0x189c0948247115e)) (q (w 0x1dec0ef83450ede 0xdc3b8891f02a2 0x134401a8021005e 0x7e00481670022) (w 0x24119832d0021 0x136c3f0402f806a 0x2411980350022 0x59c05086d0806f))) (q (q (w 0xe600f802f0012 0x2a01ec8111351 0x14629a820104f2 0x40c1f383c715c9) (w 0xe428f83390016 0x7c11980110af2 0x8ca01cc0350012 0x5401b4053865a)) (q (w 0x2400f8167005e 0xf435e40158072 0x1f840948247115e 0x2ae4028801b02c2) (w 0x59c00a8513146e 0xe4004801f0466 0x1dea00ac0350022 0x59c0b9876f03be)))) (q (q (q (w 0x4401a832d0012 0x14cc01e86be8037 0x91c00d8759004a 0x5419682b50fc2) (w 0x4401a801f0466 0x6da00ac00902ce 0x1034207886b0bde 0x2401080528037)) (q (w 0xc8200fc011006a 0x862bc84410cf2 0x77c3d8826d04b1 0x4401a82bd08de) (w 0x192c0d980cf0b16 0x7b424581490c06 0x59c00a801f06ee 0x28436282810012))) (q (q (w 0x5cc004801f02ce 0x7e0048167003e 0x15e421d841b0041 0x10c2010c33901ea) (w 0x963008a1906ae 0x128c10988db03d1 0x1da2017c325052e 0x1ec0744037803e)) (q (w 0x27c01a822b006e 0x59c19283d70b12 0x1d7a01cc0150012 0x8ac01c86490e06) (w 0xe600f8011006a 0xc5d986690741 0x134401c858903da 0xf5c00f83770502)))))) (q (q (q (q (q (w 0x59c19280110212 0x422001c0150012 0xe600481671206 0xec08f84570049) (w 0x246c08440258f86 0x4401c856d01ce 0x240b38035003e 0x184c31480248073)) (q (w 0xe409482f50b12 0x4241eb8003005e 0xc94140801109a2 0x240b3801506ee) (w 0x6543684003803e 0x59c00a82f30816 0x4400180370012 0x15e4010401f806a))) (q (q (w 0x1a4404786a48043 0x7c0ef80210f8a 0xc941bb8003065a 0x59c0088035002a) (w 0xda40df40038012 0xfc36f81ce8013 0x4639383f70da2 0x1af200ac0bd0d25)) (q (w 0x414119401f816a 0x96031809a8043 0xce428f81330015 0xd61b9802f8ae2) (w 0x202c0fc84ed0155 0xe0c02780c3027a 0x12201bc0030666 0xc39b88030a2a)))) (q (q (q (w 0x1e545698c1a8073 0x189c00180390e86 0xee00182f68073 0x202c09e84eb1835) (w 0xfd4306403d8006 0x205c01d803d0f2a 0xc061813d1016 0x205c1a58218807b)) (q (w 0x200c0dc86d70062 0x13c061838f153e 0x9bc12d403f8006 0xdd4366804981a6) (w 0x8cc2d189a10eca 0x13c061803d007e 0x189c01c800302ce 0x26c1e18aec8073))) (q (q (w 0xccc27682550016 0x30c40580370fb2 0xc19b8003027a 0x1402680e4806f) (w 0xab40cf809b00ce 0x95433581f704ca 0x86440b8215004e 0xe429d80c31016)) (q (w 0x8ca002c003027a 0xdc002803d953e 0x1ea416187ea800b 0x59c1c183370666) (w 0xe9401040378006 0x1ed426586aa8043 0x1a2c0408c170b6a 0xfe001872f0202))))) (q (q (q (q (w 0xfc2ed87d31595 0x17543de853f04de 0xc06180390042 0x143de80370d9a) (w 0xde1ba8b4e800b 0xfe001857d0de1 0xcdc04d82571579 0x2032026c003001a)) (q (w 0xfa028c00308de 0x30401c853b009a 0x14028804f0a2a 0x2af4006809a807f) (w 0x13c01f8193015e 0xfe00281670182 0x1bda01dc03b0009 0xe3c23781df0062))) (q (q (w 0x7a026c003000a 0x144c291826b03a6 0x1da43b180c31006 0x165200fc003071e) (w 0x14e4cd86cb0822 0x233a02dc2bd03c5 0x200c072805300aa 0xc15e81510186)) (q (w 0x13c00f805b019a 0x1401f80390892 0x1b4200fc04d0076 0x1684357824b03a6) (w 0xe44018a4b004e 0x7c1198003000a 0x13401d803f074a 0x7e001880a800b)))) (q (q (q (w 0xe604d80710295 0x2b1a01dc0030fad 0x24ca01fc09b05fa 0x33c4ac404d800a) (w 0x7cc207840d00b2 0xddc375809300b6 0x13e1a8832507ae 0x240a029c32502cd)) (q (w 0xc54f88030e06 0x1cac52f4055923a 0x1b1c0274059968a 0x8340b3404f8d7a) (w 0x16202fc003064a 0x17c29d80031006 0x1542688a9f0856 0x8a404a4059809a))) (q (q (w 0x17e001842b077a 0x5d40dd82910779 0x95401c806702f2 0x2a7c401813d031e) (w 0x13c0b340618006 0x2a7c03081d500be 0x13402c810500aa 0x13e0018214809b)) (q (w 0x86202ac003042d 0xc06440598006 0x18600180b080bf 0x4d2031c003017d) (w 0xc0a140658006 0x1be001889080d7 0x19aa038c0030829 0xc35340738006))))))) (q (q (q (q (q (q (w 0x20e00186e48103 0x1c22043c0030631 0xc3ff408b8006 0x23e001809c811b) (w 0x32a048c0030e6d 0xc3ec40938006 0x27600186f68133 0x1eca04fc00313d5)) (q (w 0xc3fa40a18006 0x29600180fe8147 0x1fea053c0031075 0xc40640a98006) (w 0x2b600186c88157 0x205a057c0030ab1 0xc05b40b18006 0x2d600187c68167))) (q (q (w 0x1cba05bc0030e85 0xc11440b98006 0x2fe00186f0817b 0x200a02ec00300b9) (w 0xc05d40c18006 0x30e00180c28177 0x942062c0030fd1 0xc22340c78006)) (q (w 0x32e001813c8193 0x9da03fc00300fd 0xc12a40cf8006 0x356001815681a3) (w 0x153a06ec0030611 0xc01440df8006 0xe00181888053 0x1ed4073c51300b9)))) (q (q (q (w 0x11c0ba40ed8f72 0x7c068803900ce 0x1e5201cc2ff0196 0x11e026823300a2) (w 0x35c03088890d11 0x92022c0c9008a 0x9605d80e10956 0x11606480450615)) (q (w 0x1d2028c0c10a71 0x18636681c30ae2 0x16a033c0510f7a 0x1443b280758446) (w 0x11c022816700ce 0x5642cb40398072 0x1c427f80a50142 0x7c0658005031e))) (q (q (w 0x1ed406085a0808b 0x4fa01cc04d0072 0x2b43b24047835e 0x1b3406e81c280a3) (w 0x38a050c76500cf 0x7c05d80df02a6 0x219a052c787181e 0x32c05d804f03d6)) (q (w 0x28460782bd003e 0x13e0028777014a 0x8cc5b282310089 0x134402680050546) (w 0x13c115818f0072 0x9bc16b8b3e808b 0x8bc11d86cd056e 0x118c286850b00aa))))) (q (q (q (q (w 0xaa4019831d135a 0x262c04d806300d6 0x107c39a801710d2 0x75426887bd0eca) (w 0x22200bc0450072 0x9448b807d00fe 0x2c345836300da 0x1b3405d80070202)) (q (w 0x107c05d8b1b0136 0x303c16a82df0e6a 0xe4026879509a2 0x1e5400b87bd008a) (w 0x1612003c787009a 0x31c2d4807f008e 0x48400e806501c2 0x1a2c0b2816900f2))) (q (q (w 0x8fc124810111f6 0x1b3447f81d30ba6 0x5440ea87ab0892 0x74c36640178176) (w 0xc9400b86ab0496 0x1400387770eca 0x112002c0450072 0x16003800500ea)) (q (w 0x40435180bd0d09 0x1b0c002804d01fa 0x2f41304007809a 0x174002801787a6) (w 0x1e00280070a2a 0x8ec35780bb0119 0x140c36881d301fa 0x16a00ec0c114be)))) (q (q (q (w 0xe400e8769124e 0x114003800502ce 0x14026823301ce 0x51c0594005800e) (w 0x23c0758185046a 0x23da003c0050132 0x18c074401d800a 0x88201cc09b0067)) (q (w 0xecc06682b70572 0x17ea022c151076e 0xee05580c10076 0x51a023c0050f41) (w 0xe7428780b10106 0x148a026c0051642 0x51a027c0c10146 0x13c28081a3054e))) (q (q (w 0x30c0608523013a 0x9a027c47b000a 0x30c074401f803e 0x1540d2814680b7) (w 0x1402f80f90052 0x26ca014c0870a1e 0x1400c40558182 0x204c04f87068033)) (q (w 0xc6c31d83e30256 0x1762c08001169a 0x1742031c1f115f5 0x88c00040658c8e) (w 0x2a7c3ca801f0eee 0x19c3b280a5008e 0x934031401f981e 0xe3c018809c80c7)))))) (q (q (q (q (q (w 0x7c196867680cf 0x1b6006828880d7 0x1d600f80410456 0x35403a80330ea5) (w 0x7c11581670156 0x1d605380e48067 0x4840ee822b0085 0x113c228828b12a2)) (q (w 0x92c2a4866f0c62 0x126c05486af07c6 0x1114115807500a6 0xe943d2801f0f72) (w 0x10e002806b0066 0x7c11580a701d1 0x77406d813080eb 0x1d41c780010ed2))) (q (q (w 0x1e9400f8043019a 0x60028033074a 0x1dec02989510bc1 0x354347876900ce) (w 0xe94000807700f6 0x1e9403587b90066 0x6002801f0456 0x8ac0b3804100d9)) (q (w 0x30c0724033803e 0x292c01980571266 0x10600f80010456 0x10e00f822b00b5) (w 0x1814305801b0895 0x246c3f688d91306 0xc941bb83d7003a 0x10401983a500ae)))) (q (q (q (w 0x8ac52581830502 0x7c0008513046e 0x411587548037 0xe2019c043003e) (w 0x8dc115800d01b2 0x6c00f80010a26 0x7c289834c801b 0x8e00280228073)) (q (w 0xe401187ed0d89 0x59c1198053020a 0x6c0668033001a 0x41158a4b0306) (w 0x148a006c005003e 0x4289800d01aa 0x162000c01f0456 0x464543823b0242))) (q (q (w 0x16d2006c49b0f96 0x1ef200dc015006e 0x43b487b9009e 0x1bc324401f8ef6) (w 0x8e3bb87590eea 0x286a019c0630ec9 0x51c063813f01ee 0x1e42ef80e101b6)) (q (w 0xd74005810d0d16 0x17c3b283070792 0x1400080230066 0x1e5400f8c0d0f6a) (w 0xde06787628067 0x18c0498007007d 0xbc2003c0010706 0x7c01980371572))))) (q (q (q (q (w 0x1a3c07b8096803f 0x31c08082990316 0x2c008802d002a 0x29c1e980b9016a) (w 0x7c3b480310f72 0xb640e285b48023 0xba00ac0b9016a 0x5c41a040098012)) (q (w 0x1cc25e82e109d2 0x131c18087db0472 0xb642b880350356 0x2e405a800b0842) (w 0x30c0c880050002 0x7c02880e70f6a 0x8c3bd400b8022 0x12c3e6400b8016))) (q (q (w 0x142431c802b01b2 0x204045802506ce 0x1b3401081670706 0x25402f82d5019e) (w 0x33c6064011800a 0x1401440118022 0x44005401f8002 0x185c10d400b8cee)) (q (w 0x1dec06787768023 0x17ec038400b8016 0x2e00582f08043 0x29c3de85790189) (w 0x1dda011c00b0062 0x2e4004402981ce 0x2600580230052 0x144c2b785fb0a39)))) (q (q (q (w 0x3b2011c001000a 0x1a004c00b0012 0x843b240078a2e 0x1c005c001000a) (w 0x42003c4d10a2e 0x1744092812b114e 0x2bc006819d03d6 0x41436386c50936)) (q (w 0x1400081d502a2 0x159c02686270796 0xf428980bf0182 0x411981670186) (w 0x2a003c0070502 0x134400387650a26 0x1e3a586770012 0x1ef4060802707a5))) (q (q (w 0x39c00a8c0e8017 0x2e00380510016 0x2c006c0290ef5 0x144c0384007800e) (w 0x304c2fd80670017 0x2400382d509a2 0x1dea008c0050002 0x443bb85fb0016)) (q (w 0x24268800705aa 0x62005c0050002 0x303a008c627016e 0x2c3bb8787001e) (w 0x94066801a801f 0x198c3458613182e 0x7c145823b03ae 0x2e424d83f7030e))))))))) (q (q (q (q (q (w 0x1400082d50116 0x440078047181e 0x1ddc00580070012 0x17ec0118066801f) (w 0x134400680050002 0x2c00382d50012 0x261c78007801e 0x1252005c069181d)) (q (w 0x3f41c486ab0236 0x107c28b826f008a 0x1400087a1088a 0x21404d81e70d9a) (w 0x1d94005841f0e6a 0x1ef460980050002 0x3603087648017 0x8fc26084c300c9))) (q (q (w 0x74c31e82210492 0x126c0ea844502a2 0x400380d304de 0x1e1c3a787a10f56) (w 0x1400387b500a6 0x5a45cf89e0801f 0x17442d9863b114e 0x49409586470b7e)) (q (w 0x18f426184c1033a 0x424d844502a2 0x2ccc3344011800e 0xddc2228011175e) (w 0x1c000849b03aa 0x3400786cc8023 0x2e60987bd0016 0x15c420f89790395)))) (q (q (q (w 0x1a2a006c7bd1826 0x34355810704a6 0x672006c7bd1826 0xabc16182e50242) (w 0x107c39a8013004a 0x10ac00186ff0936 0x1400087a10f6a 0xb54080868b0012)) (q (w 0x1b3400087b503aa 0x1ef40068c130016 0xddc0244003981e 0x1c001800b0f0e) (w 0x5c001c6cd0002 0xc2b680908013 0xec00140098012 0x2600280010012))) (q (q (w 0x2e0018ab90ced 0x41400e8b4d0d79 0x14c0b3823307ae 0x4003800b0012) (w 0x36002890e8017 0xa0436586c70021 0x14c0b38109020a 0x1c00680090016)) (q (w 0x3600481668017 0x2c00180e70f49 0x1540014005800a 0xa0402e400f8016) (w 0x6000800702a2 0x4005800f00a1 0x24029800d000a 0x443dc4001800e))))) (q (w 0x2400680530f62 0x1c00080050502 0x5800301ce 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h51 h52 h58 h59 h63 h64 h76 h79 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752736 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1305,Z2373,Z3691⟩,⟨Z288,(R u37 (R u1 Z1678 1) 37),Z2693,Z3901⟩,⟨(R u32 (R u16 Z785 16) 32),(R u101 Z1896 101),(R u121 Z2937 121),Z4014⟩,⟨(R u85 Z1060 85),(R u57 Z2083 57),Z3317,Z4127⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2416,Z3753⟩,⟨Z465,Z1749,Z2768,Z3951⟩,⟨Z883,(R u37 Z1959 37),(R (R Z3101 u108 108) u122 122),Z4037⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),Z3353,(R Z4145 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,(R (R Z2487 u80 80) u108 108),Z3791⟩,⟨(R u76 Z500 76),(R u51 Z1775 51),(R u51 Z2812 51),(R Z3971 u79 79)⟩,⟨Z928,Z2009,(R (R Z3179 u58 58) u64 64),Z4085⟩,⟨(R u85 Z1159 85),(R u37 Z2290 37),Z3524,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1548 u96 96),(R Z2591 u122 122),Z3854⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1847,Z2900,Z3994⟩,⟨Z992,Z2045,Z3261,Z4108⟩,⟨Z1221,Z2347,Z3620,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1314 u28 28) u58 58),Z2379,Z3710⟩,⟨Z336,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨(R u16 Z792 16),(R u37 Z1907 37),(R u121 Z2941 121),Z4020⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3322,Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u76 Z1436 76),(R Z2434 u79 79),Z3759⟩,⟨Z479,Z1754,Z2777,Z3957⟩,⟨Z898,(R u37 Z1970 37),(R u57 Z3111 57),Z4041⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),Z3488,Z4155⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1515 32),Z2541,Z3820⟩,⟨Z504,Z1796,Z2841,(R Z3976 u79 79)⟩,⟨Z933,Z2019,(R (R Z3184 u58 58) u64 64),Z4093⟩,⟨Z1182,Z2325,Z3568,Z1182⟩⟩,⟨⟨(R u76 Z176 76),Z1553,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3873⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z1868 u108 108),Z2909,Z3998⟩,⟨(R (R Z1014 u28 28) u52 52),Z2051,Z3292,(R Z4113 u63 63)⟩,⟨(R Z1232 u96 96),Z2358,Z3652,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1336 u122 122),Z2389,Z3716⟩,⟨(R Z404 u80 80),Z1726,(R u101 (R u85 Z2736 85) 101),(R Z3940 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2135,Z3331,Z4136⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),(R (R Z2456 u44 44) u64 64),Z3778⟩,⟨(R u76 Z488 76),Z1760,Z2794,(R Z3961 u79 79)⟩,⟨Z904,(R u101 Z1987 101),(R u121 Z3137 121),(R Z4047 u60 60)⟩,⟨(R u21 Z1130 21),Z2209,Z3508,(R Z4160 u63 63)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R (R Z2563 u52 52) u58 58),Z3827⟩,⟨Z530,(R Z1814 u115 115),Z2859,(R (R Z3980 u63 63) u79 79)⟩,⟨(R u51 (R u27 Z945 27) 51),Z2028,(R Z3205 u122 122),(R Z4098 u60 60)⟩,⟨(R u32 Z1197 32),Z2335,Z3574,(R u32 Z1197 32)⟩⟩,⟨⟨(R u76 Z181 76),(R u27 Z1565 27),Z2685,Z3877⟩,⟨(R u16 Z684 16),(R u37 Z1875 37),(R u57 Z2924 57),Z4002⟩,⟨Z1036,Z2056,Z3298,Z4118⟩,⟨(R u57 Z1245 57),Z2365,Z3658,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1340 u122 122),Z2409,Z3724⟩,⟨(R u65 Z437 65),Z1732,Z2753,Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),Z3085,(R Z4031 u60 60)⟩,⟨(R u21 Z1080 21),(R (R Z2143 u44 44) u58 58),Z3339,(R Z4140 u63 63)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1484 85),(R (R Z2483 u80 80) u108 108),Z3784⟩,⟨(R u76 Z496 76),Z1770,Z2802,(R Z3967 u79 79)⟩,⟨Z922,(R u101 Z1997 101),Z3155,Z4081⟩,⟨(R u21 Z1144 21),(R Z2220 u108 108),Z3515,(R Z4164 u63 63)⟩⟩,⟨⟨Z151,Z1544,Z2579,Z3832⟩,⟨(R u76 Z547 76),(R (R Z1839 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3984⟩,⟨Z968,Z2035,(R Z3210 u122 122),Z4103⟩,⟨(R u32 Z1202 32),Z2342,Z3613,(R u32 Z1202 32)⟩⟩,⟨⟨(R u76 Z185 76),Z1659,Z2689,Z3896⟩,⟨(R Z723 u80 80),(R u101 Z1890 101),(R u57 Z2928 57),Z4010⟩,⟨Z1041,(R u57 Z2070 57),Z3307,Z4122⟩,⟨(R u121 Z1271 121),Z2369,Z3665,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1310 u28 28) u58 58),Z2374,Z3696⟩,⟨Z291,(R u101 (R u65 Z1692 65) 101),(R Z2695 u115 115),Z3905⟩,⟨(R u16 Z786 16),(R u101 Z1898 101),(R u121 Z2938 121),(R Z4015 u63 63)⟩,⟨(R u85 Z1061 85),(R u121 Z2093 121),Z3318,Z4128⟩⟩,⟨⟨(R u1 Z44 1),(R (R u27 Z1367 27) u59 59),Z2420,Z3756⟩,⟨Z469,Z1750,Z2770,Z3952⟩,⟨Z894,(R u37 Z1960 37),(R (R Z3102 u108 108) u122 122),Z4038⟩,⟨(R u85 Z1107 85),(R (R Z2169 u108 108) u122 122),Z3412,Z4146⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1511 32),Z2488,Z3792⟩,⟨(R u76 Z501 76),(R u51 Z1782 51),(R u51 Z2813 51),(R Z3972 u79 79)⟩,⟨Z929,Z2011,(R (R Z3180 u58 58) u64 64),Z4086⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3563,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1549 u96 96),(R Z2592 u122 122),Z3861⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1850,Z2905,Z3995⟩,⟨(R Z1010 u28 28),Z2046,Z3262,Z4110⟩,⟨Z1224,Z2348,Z3632,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1319,Z2382,Z3712⟩,⟨(R Z400 u80 80),Z1712,(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩,⟨(R u32 (R u16 Z793 16) 32),(R u37 Z1910 37),(R u121 Z2942 121),Z4021⟩,⟨(R u85 Z1068 85),(R u121 Z2106 121),Z3325,(R Z4132 u63 63)⟩⟩,⟨⟨(R u65 Z68 65),(R u76 Z1440 76),Z2435,Z3763⟩,⟨(R Z480 u12 12),Z1755,Z2778,(R Z3958 u60 60)⟩,⟨Z899,(R u37 Z1972 37),(R u57 Z3112 57),Z4042⟩,⟨(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),Z3491,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1516 32),Z2548,Z3821⟩,⟨Z505,Z1798,Z2842,(R Z3977 u79 79)⟩,⟨Z936,Z2022,Z3194,Z4095⟩,⟨(R u32 Z1187 32),Z2329,Z3569,(R u32 Z1187 32)⟩⟩,⟨⟨Z177,(R u32 (R u27 Z1554 27) 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3874⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1869 u108 108),Z2910,Z3999⟩,⟨(R (R Z1015 u28 28) u52 52),Z2052,Z3293,Z4114⟩,⟨Z1235,Z2359,Z3653,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1337 u122 122),Z2395,Z3718⟩,⟨(R Z405 u80 80),Z1727,(R u101 (R u85 Z2742 85) 101),Z3941⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),(R u121 Z3026 121),Z4025⟩,⟨Z1076,(R (R Z2138 u44 44) u58 58),Z3333,Z4137⟩⟩,⟨⟨Z87,(R u85 Z1475 85),Z2464,Z3780⟩,⟨(R u76 Z489 76),Z1761,Z2796,(R Z3962 u79 79)⟩,⟨Z906,(R u101 Z1988 101),(R u121 Z3138 121),Z4048⟩,⟨(R u21 Z1131 21),(R Z2217 u108 108),Z3509,(R Z4161 u63 63)⟩⟩,⟨⟨Z139,Z1533,(R (R Z2565 u52 52) u58 58),Z3828⟩,⟨(R u27 Z531 27),(R Z1817 u115 115),Z2862,Z3981⟩,⟨(R u51 Z946 51),Z2029,(R Z3206 u122 122),Z4100⟩,⟨(R u32 Z1199 32),Z2336,Z3577,(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2686,Z3878⟩,⟨(R Z718 u80 80),(R u37 Z1879 37),(R u57 Z2925 57),Z4007⟩,⟨Z1037,Z2057,Z3301,Z4119⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2366,Z3660,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2411,Z3746⟩,⟨(R u65 Z443 65),Z1734,Z2764,Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),Z3096,Z4032⟩,⟨(R u21 Z1083 21),(R (R Z2164 u108 108) u122 122),Z3341,Z4142⟩⟩,⟨⟨(R u1 Z92 1),Z1500,(R (R Z2484 u80 80) u108 108),Z3786⟩,⟨(R u76 Z497 76),(R u51 Z1771 51),Z2803,(R Z3968 u79 79)⟩,⟨Z923,(R u101 Z1998 101),Z3158,Z4082⟩,⟨(R u85 Z1156 85),(R Z2221 u108 108),Z3517,(R Z4165 u60 60)⟩⟩,⟨⟨Z157,Z1545,Z2583,Z3833⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1842 u44 44) u52 52),(R Z2882 u52 52),Z3991⟩,⟨(R (R Z988 u91 91) u115 115),Z2042,Z3258,Z4104⟩,⟨Z1214,Z2343,Z3614,Z1214⟩⟩,⟨⟨(R u76 Z187 76),(R u37 (R u1 Z1666 1) 37),Z2690,(R Z3897 u79 79)⟩,⟨(R u16 Z731 16),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),(R Z3312 u96 96),(R Z4123 u63 63)⟩,⟨(R Z1282 u91 91),Z2370,Z3666,(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1311 u28 28) u58 58),Z2375,Z3707⟩,⟨(R Z296 u69 69),(R u101 (R u65 Z1698 65) 101),(R Z2696 u115 115),Z3909⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),(R Z4016 u63 63)⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),Z3319,Z4129⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1434 76),Z2425,Z3757⟩,⟨Z476,Z1752,Z2771,Z3953⟩,⟨Z896,(R u37 Z1961 37),(R (R Z3104 u108 108) u122 122),Z4039⟩,⟨(R u85 Z1108 85),Z2170,Z3415,(R Z4147 u63 63)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1512 32),(R u57 (R u51 Z2490 51) 57),Z3810⟩,⟨Z502,(R u51 Z1784 51),(R Z2830 u63 63),(R Z3973 u79 79)⟩,⟨Z930,Z2016,(R (R Z3181 u58 58) u64 64),Z4087⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3564,(R u85 Z1170 85)⟩⟩,⟨⟨Z173,(R Z1550 u96 96),(R Z2593 u122 122),Z3866⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1865 u108 108),Z2906,Z3996⟩,⟨(R (R Z1011 u28 28) u52 52),Z2048,Z3263,(R Z4111 u60 60)⟩,⟨(R Z1229 u96 96),Z2353,Z3635,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1325,Z2383,Z3713⟩,⟨(R Z401 u80 80),Z1723,(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R u32 (R u16 Z797 16) 32),(R u37 Z1911 37),(R u121 Z2943 121),Z4022⟩,⟨(R u85 Z1069 85),Z2112,Z3327,Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1442 u91 91) u96 96),(R u16 Z2439 16),Z3775⟩,⟨(R Z481 u12 12),Z1758,Z2790,Z3959⟩,⟨Z901,(R u101 Z1985 101),(R u57 Z3124 57),Z4044⟩,⟨(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),Z3495,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1518,Z2560,Z3823⟩,⟨Z512,Z1800,(R Z2855 u115 115),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u51 Z943 51),Z2023,Z3200,Z4096⟩,⟨(R u32 Z1191 32),Z2330,Z3570,(R u32 Z1191 32)⟩⟩,⟨⟨(R u76 Z178 76),(R u32 (R u27 Z1558 27) 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3875⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1870 u108 108),Z2911,Z4000⟩,⟨Z1031,Z2054,Z3295,Z4115⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2361,Z3654,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1338 u122 122),Z2400,Z3721⟩,⟨(R u1 Z408 1),Z1728,(R u101 (R u85 Z2745 85) 101),Z3942⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),(R u121 Z3028 121),Z4026⟩,⟨(R u21 Z1077 21),(R (R Z2140 u44 44) u58 58),Z3335,(R Z4138 u60 60)⟩⟩,⟨⟨Z88,(R u85 Z1481 85),Z2469,Z3782⟩,⟨Z492,Z1763,Z2797,(R Z3963 u79 79)⟩,⟨Z908,(R u101 Z1995 101),(R u121 Z3143 121),(R Z4049 u63 63)⟩,⟨(R u21 Z1133 21),(R Z2218 u108 108),Z3512,(R Z4162 u60 60)⟩⟩,⟨⟨Z141,Z1536,(R (R Z2567 u52 52) u58 58),Z3829⟩,⟨(R u27 Z532 27),Z1818,Z2863,Z3982⟩,⟨(R u51 (R u27 Z954 27) 51),Z2030,(R Z3207 u122 122),(R Z4101 u63 63)⟩,⟨(R u32 Z1200 32),Z2340,Z3578,(R u32 Z1200 32)⟩⟩,⟨⟨Z183,(R u32 Z1608 32),Z2687,Z3879⟩,⟨(R Z719 u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4008⟩,⟨Z1039,Z2064,Z3302,Z4120⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2367,Z3661,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2413,Z3749⟩,⟨Z455,Z1735,Z2766,Z3949⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1941 101),(R (R Z3099 u108 108) u122 122),(R Z4033 u63 63)⟩,⟨(R u85 Z1103 85),(R (R Z2166 u108 108) u122 122),Z3351,Z4143⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1501 32),(R Z2485 u80 80),Z3787⟩,⟨(R u76 Z498 76),(R u51 Z1773 51),Z2804,(R Z3969 u79 79)⟩,⟨Z924,(R u101 Z1999 101),Z3166,Z4083⟩,⟨(R u85 Z1157 85),Z2276,Z3519,(R (R Z4166 u60 60) u63 63)⟩⟩,⟨⟨Z160,Z1546,(R Z2588 u122 122),Z3835⟩,⟨(R u76 Z594 76),(R (R Z1843 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3992⟩,⟨Z989,Z2043,Z3259,Z4105⟩,⟨Z1215,Z2345,Z3615,Z1215⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1672 1) 37),Z2691,Z3899⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1894 101),(R u121 Z2935 121),(R Z4012 u60 60)⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),(R Z3314 u96 96),Z4124⟩,⟨Z1288,Z2371,Z3668,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1312 u28 28) u58 58),Z2377,Z3708⟩,⟨Z333,(R u101 (R u65 Z1703 65) 101),(R Z2697 u115 115),Z3910⟩,⟨(R u32 (R u16 Z791 16) 32),(R u37 Z1906 37),(R u121 Z2940 121),Z4017⟩,⟨(R u85 Z1065 85),(R u121 Z2100 121),Z3321,(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1435,(R Z2430 u79 79),Z3758⟩,⟨Z478,Z1753,Z2776,Z3955⟩,⟨Z897,(R u37 Z1969 37),Z3105,Z4040⟩,⟨(R u85 Z1109 85),Z2185,Z3470,Z4154⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1513 32),(R Z2537 u115 115),Z3816⟩,⟨Z503,(R u51 Z1785 51),Z2840,(R Z3975 u79 79)⟩,⟨Z932,Z2017,(R Z3183 u58 58),Z4088⟩,⟨(R u85 Z1171 85),(R u101 Z2317 101),Z3566,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1552 u96 96),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3868⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z1866 u108 108),Z2907,Z3997⟩,⟨(R (R Z1013 u28 28) u52 52),Z2049,Z3291,Z4112⟩,⟨(R Z1230 u96 96),Z2356,Z3639,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1331,Z2387,Z3715⟩,⟨(R Z403 u80 80),Z1724,(R u37 (R u21 Z2720 21) 37),(R Z3917 u63 63)⟩,⟨(R u16 (R Z799 u12 12) 16),(R u101 Z1932 101),(R u121 Z2944 121),Z4023⟩,⟨(R u85 Z1073 85),Z2117,Z3328,Z4135⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1449 21),(R u16 Z2450 16),Z3776⟩,⟨(R u76 Z486 76),Z1759,Z2793,(R Z3960 u63 63)⟩,⟨Z903,(R u101 Z1986 101),(R u121 Z3132 121),Z4046⟩,⟨Z1129,(R (R Z2195 u44 44) u59 59),Z3496,Z4158⟩⟩,⟨⟨(R u65 Z129 65),Z1519,(R (R Z2562 u52 52) u58 58),Z3826⟩,⟨(R u27 Z528 27),Z1809,(R Z2858 u115 115),(R Z3979 u79 79)⟩,⟨(R u27 Z944 27),Z2025,Z3204,(R Z4097 u60 60)⟩,⟨(R u32 Z1193 32),Z2332,Z3572,(R u32 Z1193 32)⟩⟩,⟨⟨Z179,(R u32 (R u27 Z1559 27) 32),Z2684,Z3876⟩,⟨Z671,(R u37 Z1873 37),(R u57 Z2923 57),Z4001⟩,⟨Z1033,Z2055,Z3296,Z4116⟩,⟨(R u57 Z1242 57),Z2362,Z3656,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1339 u122 122),(R Z2406 u63 63),Z3722⟩,⟨(R u65 Z434 65),Z1729,(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u121 Z3037 121),Z4030⟩,⟨(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),Z3337,Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1482 85),(R Z2482 u108 108),Z3783⟩,⟨Z495,Z1765,Z2799,(R Z3964 u79 79)⟩,⟨Z920,(R u101 Z1996 101),(R u121 Z3144 121),Z4080⟩,⟨(R u21 Z1142 21),(R Z2219 u108 108),Z3514,Z4163⟩⟩,⟨⟨Z147,Z1543,Z2568,Z3830⟩,⟨(R u76 Z542 76),Z1822,(R (R Z2880 u52 52) u64 64),Z3983⟩,⟨(R u51 (R u27 Z956 27) 51),Z2034,(R Z3209 u122 122),(R Z4102 u63 63)⟩,⟨Z1201,Z2341,Z3579,Z1201⟩⟩,⟨⟨(R u76 Z184 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2688,Z3881⟩,⟨(R Z720 u80 80),(R u101 Z1889 101),(R u57 Z2927 57),Z4009⟩,⟨Z1040,(R u57 Z2067 57),Z3304,(R Z4121 u60 60)⟩,⟨(R u121 Z1268 121),Z2368,Z3663,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2414,Z3752⟩,⟨Z459,Z1737,Z2767,Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,(R Z3100 u122 122),Z4036⟩,⟨(R u85 Z1104 85),(R (R Z2167 u108 108) u122 122),Z3352,Z4144⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1504 32),(R (R Z2486 u80 80) u108 108),Z3789⟩,⟨(R u76 Z499 76),Z1774,Z2806,(R Z3970 u79 79)⟩,⟨Z925,(R u101 Z2000 101),Z3168,Z4084⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3521,(R Z4167 u63 63)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1547 u96 96),(R Z2589 u122 122),Z3841⟩,⟨(R (R u76 Z612 76) u80 80),(R (R Z1844 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3993⟩,⟨Z990,Z2044,Z3260,Z4106⟩,⟨Z1218,Z2346,Z3619,Z1218⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1677 1) 37),Z2692,Z3900⟩,⟨(R u16 Z781 16),(R u101 Z1895 101),(R u121 Z2936 121),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R Z3316 u96 96),Z4125⟩,⟨Z1296,Z2372,Z3670,Z1296⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047683198) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 14832803997) (lf 3440955)) (node (lf 13892706439) (lf 12685107355) (lf 1080992019110461608) (lf 3539303)) (node (lf 103914386186381) (lf 6912925767) (lf 9445818464106941382832) (lf 2031772)) (node (lf 127005875314855) (lf 1513271052884099148) (lf 3195139) (lf 131953610063926))) (node (node (lf 9463472261) (lf 132503030833297) (lf 14967038159) (lf 3457353)) (node (lf 1220629) (lf 139100905971869) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 122058542629006) (lf 180324605132808) (lf 1892567) (lf 15302156388)) (node (lf 8560118009301034123428) (lf 51132995510293) (lf 3326221) (lf 2031683))) (node (node (lf 4765048839) (lf 1387137825643986964) (lf 6913040483) (lf 3473749)) (node (lf 954862087049461892) (lf 1144019321196298414) (lf 62129856897071) (lf 3441023)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 1711436586065690716) (lf 13087604776)) (node (lf 1532067) (lf 1540282755446358086) (lf 3211559) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 11437260579116744491030) (lf 61029808136231) (lf 3293535)) (node (lf 188437) (lf 5167947781) (lf 62129856946257) (lf 16912613500)) (node (lf 30239724216359) (lf 5436465223) (lf 1720444884832075838) (lf 125356405981236)) (node (lf 15906349229) (lf 122060556427418) (lf 3309873) (lf 131956831289446)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 139103053717709) (lf 3473729)) (node (lf 936828446616682632) (lf 4094124085) (lf 876643) (lf 3342701)) (node (lf 121508719730829) (lf 47834057990151) (lf 1007667) (lf 11275624488)) (node (lf 1384489) (lf 16174948557) (lf 3293443) (lf 14227767363))) (node (node (lf 11074117765) (lf 3691421747) (lf 1827023) (lf 3195211)) (node (lf 3556941829) (lf 1564735) (lf 132507057823917) (lf 3187075)) (node (lf 417827) (lf 745549) (lf 17249018041) (lf 1925283)) (node (lf 8560118009301034107016) (lf 12544200348022960848916) (lf 3408153) (lf 17046683715))) (node (node (lf 13355835527) (lf 103366442524836) (lf 1603340847750594628) (lf 3408215)) (node (lf 3691175943) (lf 499761) (lf 69826438291535) (lf 1335440)) (node (lf 99517413531813) (lf 7315628109) (lf 1711436585126035516) (lf 126455112319016)) (node (lf 3288703013) (lf 12617996332616565440534) (lf 3375401) (lf 16644751446))) (node (node (lf 95117487743109) (lf 101717107974313) (lf 1612349146650951718) (lf 3342691)) (node (lf 155035032051730) (lf 55531042086981) (lf 1657386792661942320) (lf 11275567144)) (node (lf 56628540153895) (lf 7449731143) (lf 141304359002361) (lf 131953475846196)) (node (lf 3288719399) (lf 12839492372788973043788) (lf 3424565) (lf 16107044971)))) (node (node (node (lf 873787397950718084) (lf 7583703085) (lf 1826911) (lf 3178821)) (node (lf 1204243) (lf 8389107765) (lf 1941613) (lf 3375473)) (node (lf 990895282651873420) (lf 127008023044231) (lf 1666398938913718322) (lf 12215148598)) (node (lf 1333091880732508196) (lf 1080978823360118928) (lf 3449251) (lf 15301640259))) (node (node (lf 13221798021) (lf 3691405331) (lf 14967054545) (lf 3342667)) (node (lf 99516339626131) (lf 8523341879) (lf 130307497500845) (lf 3416479)) (node (lf 1351717) (lf 1794253) (lf 8523849851) (lf 2031779)) (node (lf 876603) (lf 120960776315076) (lf 3162395) (lf 126458065109076))) (node (node (lf 1122313) (lf 846777897163456660) (lf 130307766132933) (lf 3539287)) (node (lf 47832446984199) (lf 581699) (lf 132507192058031) (lf 1179715)) (node (lf 125905424130181) (lf 14027432077) (lf 140754468700348) (lf 16644374568)) (node (lf 4094009381) (lf 136354006221012) (lf 3522857) (lf 15301697636))) (node (node (lf 112710479093893) (lf 101717040857256) (lf 128108608659625) (lf 3457381)) (node (lf 12550643867) (lf 117111747289221) (lf 141303419347153) (lf 1597596)) (node (lf 56628540137479) (lf 100949364644900102929432590) (lf 17249067249) (lf 12214362166)) (node (lf 91277957943850287122137102) (lf 14832853205) (lf 3359031) (lf 16912449643)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 1576329145188302926) (lf 3342663)) (node (lf 82814444134824463330082835) (lf 139100906021045) (lf 68727060930637) (lf 3482023)) (node (lf 14966546575) (lf 5436399625) (lf 2039991) (lf 14228414548)) (node (lf 101716168335497) (lf 6107619411) (lf 3522821) (lf 1925187))) (node (node (lf 4764803079) (lf 29140480991253) (lf 140752388325592) (lf 3342673)) (node (lf 117108525670533) (lf 12819325111) (lf 9298226494919463764140) (lf 3539325)) (node (lf 55528894308389) (lf 1794243) (lf 8523833403) (lf 17046986878)) (node (lf 1925293) (lf 990910679573102740) (lf 3178789) (lf 16644735060))) (node (node (lf 2751537157) (lf 1396149973036711974) (lf 127558718357668) (lf 3277149)) (node (lf 12282159239) (lf 1630403) (lf 140203773255855) (lf 15302000740)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 69827243663455) (lf 12080144436)) (node (lf 15906250925) (lf 8255168603) (lf 3309867) (lf 138553766936676))) (node (node (lf 11745239183) (lf 1531963) (lf 136905372803301) (lf 3408231)) (node (lf 981886983818403986) (lf 1026937276495052932) (lf 9445818464107210014928) (lf 15436316774)) (node (lf 100617059377319) (lf 8781650092566125265038) (lf 17249018097) (lf 125356540198966)) (node (lf 16040468655) (lf 121510733455517) (lf 3506487) (lf 16644964464))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 16980353229) (lf 3350935)) (node (lf 13892968591) (lf 12819325083) (lf 1925227) (lf 3178861)) (node (lf 121506572230797) (lf 5839052807) (lf 9445818463007429755056) (lf 16912711804)) (node (lf 127004935774343) (lf 16174948559) (lf 3227907) (lf 16644489270))) (node (node (lf 10000343173) (lf 132503030800529) (lf 17114587351) (lf 3490121)) (node (lf 3556941843) (lf 139100905906333) (lf 110016824868412175078228012) (lf 3539315)) (node (lf 122058542596238) (lf 180325276237832) (lf 1892535) (lf 15435874339)) (node (lf 8560081976655523119240) (lf 1531274456545771588) (lf 3358995) (lf 2031811))) (node (node (lf 10134560903) (lf 1387141674136010772) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 1237015) (lf 4228358193) (lf 69826572574799) (lf 3473791)) (node (lf 88255274414894044227608610) (lf 7315529805) (lf 1711436586065690684) (lf 116559507521576)) (node (lf 1925307) (lf 1540282755446358038) (lf 3227943) (lf 14362173526))) (node (node (lf 92368171745412) (lf 105015777091735) (lf 1612349146651181126) (lf 3318163)) (node (lf 188425) (lf 6778691653) (lf 62129856946225) (lf 17046831230)) (node (lf 25841275035655) (lf 6376005711) (lf 1720444884831944766) (lf 126455917625396)) (node (lf 15906218125) (lf 1810525) (lf 3277107) (lf 16644882534)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 121510330736797) (lf 3506497)) (node (lf 936845489248256140) (lf 8389107771) (lf 1007723) (lf 3211631)) (node (lf 846763051944411276) (lf 56630687883271) (lf 811091) (lf 12080021539)) (node (lf 26940786663461) (lf 14027432081) (lf 3326211) (lf 14228676692))) (node (node (lf 13221601413) (lf 3959857203) (lf 2089183) (lf 3244363)) (node (lf 5704425477) (lf 4228341815) (lf 139104396091597) (lf 3219847)) (node (lf 811043) (lf 12175328519692063703106) (lf 16712016057) (lf 16107044899)) (node (lf 385069) (lf 1531274456545656852) (lf 3473689) (lf 17047249022))) (node (node (lf 11208417415) (lf 103366442524820) (lf 1603340847750594596) (lf 3424599)) (node (lf 5838659591) (lf 175926021685296) (lf 69826438291503) (lf 11275468840)) (node (lf 125905692598437) (lf 14027432133) (lf 141304224522429) (lf 11275165736)) (node (lf 4094042157) (lf 14564384981) (lf 3408169) (lf 138552827412566))) (node (node (lf 112709673787525) (lf 136901614297269) (lf 1071984270166769830) (lf 3375461)) (node (lf 155037179535378) (lf 55531042021381) (lf 1657386792527724592) (lf 12080873524)) (node (lf 56627600613383) (lf 5302181903) (lf 141304359002353) (lf 16644472884)) (node (lf 4228259887) (lf 1567303803656110156) (lf 3473717) (lf 16108052592)))) (node (node (node (lf 1409359877) (lf 7583703081) (lf 69825364451415) (lf 3227973)) (node (lf 1543675923) (lf 8389107757) (lf 68727060930661) (lf 3408241)) (node (lf 990895282651824268) (lf 963883583311200390) (lf 2089209) (lf 1335363)) (node (lf 1333088032240467976) (lf 5839167571) (lf 3482023) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 92484965266054652776169490) (lf 17248788689) (lf 3359055)) (node (lf 117108525670547) (lf 8523341871) (lf 9298240007368016167084) (lf 3441021)) (node (lf 29140078370853) (lf 1925325) (lf 8389615707) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 120960776315028) (lf 3195163) (lf 14227955796))) (node (node (lf 2751537159) (lf 1499191) (lf 130307497435301) (lf 3440987)) (node (lf 10256777044238822162438) (lf 680003) (lf 140203907735759) (lf 1597584)) (node (lf 99517413499013) (lf 14832738501) (lf 139104060407996) (lf 138549740404776)) (node (lf 7315234853) (lf 1794139) (lf 3162411) (lf 15772450916))) (node (node (lf 918828891648401540) (lf 136351858475188) (lf 136905372803303) (lf 3506533)) (node (lf 14698127515) (lf 125908377182341) (lf 141303419347121) (lf 14228357204)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 141304224751857) (lf 13087719478)) (node (lf 11879702695) (lf 16980353243) (lf 3408183) (lf 16913358972)))) (node (node (node (lf 4630683653) (lf 132503030849681) (lf 14967070935) (lf 3375433)) (node (lf 10134659219) (lf 139100906021021) (lf 68727060930605) (lf 3506545)) (node (lf 104463940632718) (lf 5436383241) (lf 2089191) (lf 14362001443)) (node (lf 128105521225897) (lf 5839151123) (lf 3547567) (lf 1597547))) (node (node (lf 1543626759) (lf 33538661720085) (lf 140752388325584) (lf 3375445)) (node (lf 117110136348821) (lf 17114325179) (lf 1957999) (lf 3359103)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 2072701) (lf 98967321215016)) (node (lf 1433763) (lf 1761367) (lf 3227941) (lf 138552693194836))) (node (node (lf 73733) (lf 1396149973036711958) (lf 129757741613220) (lf 3293533)) (node (lf 14429642887) (lf 1613893) (lf 9372026984762366017710) (lf 15436218470)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 69827243532351) (lf 13087703092)) (node (lf 12684992677) (lf 6376087579) (lf 3326251) (lf 139653278580836))) (node (node (lf 13892722831) (lf 4228358203) (lf 132506789388457) (lf 3424615)) (node (lf 86322065875085) (lf 1630279) (lf 9445818464107210014896) (lf 1278059)) (node (lf 96218610196615) (lf 1712209) (lf 1157564759124410608) (lf 126456051843126)) (node (lf 12819226791) (lf 139103053766813) (lf 3522871) (lf 138554572243056))))) (node (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 14832738461) (lf 3375425)) (node (lf 927837190414786694) (lf 104466222637210) (lf 893035) (lf 3244397)) (node (lf 121508719730843) (lf 6912794631) (lf 1007715) (lf 17046929534)) (node (lf 8486285992611741450374) (lf 14027448465) (lf 3252619) (lf 138550679928886))) (node (node (lf 11074084997) (lf 797232803100295312) (lf 1827031) (lf 3539273)) (node (lf 5704425491) (lf 1135011022429913260) (lf 139104396091621) (lf 3252619)) (node (lf 303139) (lf 180325276221448) (lf 1761463) (lf 15436374118)) (node (lf 8560118005452542083208) (lf 1531274456545771540) (lf 3277079) (lf 16912449603))) (node (node (lf 11208302727) (lf 103916265447573) (lf 1876069) (lf 3539285)) (node (lf 3691175955) (lf 516157) (lf 69826572574767) (lf 3506559)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 1711436586065559612) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 1540278906820018198) (lf 3309863) (lf 15772336214))) (node (node (lf 147339658756109) (lf 12819292327) (lf 1612349146651181094) (lf 3514795)) (node (lf 172041) (lf 5704818693) (lf 1657386792662171728) (lf 1277987)) (node (lf 56628003282983) (lf 7449747535) (lf 1720444884026638398) (lf 12080472116)) (node (lf 8707709976289488437388) (lf 68725718605909) (lf 3375413) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 139103053717661) (lf 3522881)) (node (lf 936845489248256136) (lf 68723570860085) (lf 1941739) (lf 3285391)) (node (lf 990878240020267148) (lf 98531217821735768159698950) (lf 811059) (lf 12080930868)) (node (lf 22542605918217) (lf 132505178579089) (lf 3350935) (lf 14362001475))) (node (node (lf 11074183301) (lf 3557187603) (lf 14967070935) (lf 3260747)) (node (lf 5704687637) (lf 8523341883) (lf 139104127590605) (lf 3375485)) (node (lf 1351843) (lf 1695949) (lf 16711884985) (lf 16107462768)) (node (lf 483373) (lf 121510599237829) (lf 3490073) (lf 117661971955796))) (node (node (lf 13355901063) (lf 101167217803412) (lf 1603336999258325028) (lf 3473751)) (node (lf 5838921751) (lf 1597507) (lf 110620845065368920025317422) (lf 12080775220)) (node (lf 99517145063557) (lf 14832771277) (lf 140754468831452) (lf 15771959336)) (node (lf 3288702989) (lf 16711885015) (lf 3424553) (lf 139652339056726))) (node (node (lf 95118293082253) (lf 136901614297257) (lf 132506789404901) (lf 3391845)) (node (lf 155037179789339) (lf 97926681115943859833552900) (lf 141303419363565) (lf 12215091254)) (node (lf 30239724199943) (lf 7449862223) (lf 17249067261) (lf 138550545711156)) (node (lf 7449485359) (lf 1567320846287716428) (lf 3506485) (lf 2031723)))) (node (node (node (lf 2483101701) (lf 11216124826914795126824) (lf 69825364418639) (lf 3342661)) (node (lf 1812127763) (lf 68723570810925) (lf 62129722662989) (lf 3441009)) (node (lf 10403111055) (lf 5436399685) (lf 2040039) (lf 1597603)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3490053) (lf 15435874371))) (node (node (lf 1105927) (lf 1482805) (lf 1153043565163249872) (lf 3457359)) (node (lf 117110136283283) (lf 69823216705591) (lf 8855504637150434525356) (lf 3473789)) (node (lf 55528357437477) (lf 1695939) (lf 8389615675) (lf 16912769148)) (node (lf 1433773) (lf 118761551593620) (lf 3293467) (lf 15772319828))) (node (node (lf 73735) (lf 34638307680295) (lf 129757943210180) (lf 3178845)) (node (lf 12282159251) (lf 811075) (lf 140203907735727) (lf 14228258900)) (node (lf 125906229502117) (lf 15906480325) (lf 1153060608667254972) (lf 139649252048936)) (node (lf 7315365933) (lf 6376104027) (lf 3195179) (lf 131956697071716))) (node (node (lf 9731956871) (lf 136351858475176) (lf 132506789404841) (lf 3539301)) (node (lf 120409073885339) (lf 954875284410613892) (lf 141303419314385) (lf 14362574934)) (node (lf 88859811084653856798556166) (lf 14027448463) (lf 17249050873) (lf 116560447045686)) (node (lf 12819243183) (lf 14832853149) (lf 3424567) (lf 17046683755)))) (node (node (node (lf 4630814725) (lf 97318390276241) (lf 17114587355) (lf 3408201)) (node (lf 10403111059) (lf 103915996946589) (lf 68726792429645) (lf 3539313)) (node (lf 122056126677134) (lf 180325276237892) (lf 2089175) (lf 14362632278)) (node (lf 128105521160329) (lf 1744981) (lf 3383707) (lf 16107044931))) (node (node (lf 2617434119) (lf 1387141674136125476) (lf 140752388292816) (lf 3391829)) (node (lf 117110136283269) (lf 12819292335) (lf 69826572574823) (lf 3383707)) (node (lf 55528894341157) (lf 1679437) (lf 68727732019293) (lf 100066832859176)) (node (lf 1532079) (lf 52232641470535) (lf 3309861) (lf 139652204838996))) (node (node (lf 335881) (lf 1396146124410372118) (lf 1062977070777794724) (lf 3342685)) (node (lf 14429905047) (lf 5704884293) (lf 9372022478413690945710) (lf 1925264)) (node (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 69826438225983) (lf 116560312827956)) (node (lf 11611185293) (lf 104576584825608357357961242) (lf 3522863) (lf 15435915366))) (node (node (lf 113811198713999) (lf 8254890043) (lf 136904835899561) (lf 3457383)) (node (lf 103914386186389) (lf 5839118407) (lf 8892402629997261095088) (lf 1925276)) (node (lf 127005338443943) (lf 7583965263) (lf 3162371) (lf 12214689846)) (node (lf 11745419407) (lf 14832804045) (lf 3359035) (lf 139654083887216))))) (node (node (node (node (lf 1597573) (lf 1450033) (lf 16980353181) (lf 3408193)) (node (lf 792713258540826760) (lf 1548349) (lf 909419) (lf 3309933)) (node (lf 121508719730837) (lf 56630687948871) (lf 1007699) (lf 11274616867)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 3260675) (lf 139650191573046))) (node (node (lf 13221568645) (lf 1080961229026328744) (lf 17114587343) (lf 3162443)) (node (lf 46732801122323) (lf 1135011022429847708) (lf 132507057823949) (lf 3449251)) (node (lf 319523) (lf 647245) (lf 17249018089) (lf 1335403)) (node (lf 8560118009301034123400) (lf 1531270608053633044) (lf 3375385) (lf 16913031292))) (node (node (lf 10134610055) (lf 103915996881045) (lf 59930162520101) (lf 3359063)) (node (lf 5838659603) (lf 516145) (lf 62129856700463) (lf 3539327)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 14020088513050138345532) (lf 125355600674856)) (node (lf 1417261) (lf 1540282755446259734) (lf 3326247) (lf 131955757547606))) (node (node (lf 86321394720901) (lf 855785096552431766) (lf 1612345298024710182) (lf 3228003)) (node (lf 153933104447496) (lf 6778560517) (lf 1657386792662171696) (lf 1335452)) (node (lf 30239321546759) (lf 6375989319) (lf 1153061708313116862) (lf 15772057652)) (node (lf 1433647) (lf 68725718556749) (lf 3391797) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 139103053652125) (lf 3547567)) (node (lf 936845489248239752) (lf 4094074925) (lf 1958123) (lf 3309935)) (node (lf 990895282651873428) (lf 118211393151111) (lf 679987) (lf 12214255651)) (node (lf 10920688686960707141640) (lf 16174948497) (lf 3416479) (lf 14362894422))) (node (node (lf 13221666949) (lf 3959873587) (lf 17114587355) (lf 3293515)) (node (lf 46732801122309) (lf 4228309039) (lf 139104127590573) (lf 3391869)) (node (lf 1368227) (lf 1679555) (lf 1153058409375531192) (lf 2031651)) (node (lf 483375) (lf 119311307415701) (lf 3522841) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 103366241058964) (lf 1603340847750348836) (lf 3490135)) (node (lf 47832446984211) (lf 565315) (lf 132507192058063) (lf 12214992950)) (node (lf 125906229469349) (lf 15906513101) (lf 140754468831420) (lf 131952670539816)) (node (lf 7315267629) (lf 16711885013) (lf 3457321) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 136901614280873) (lf 136904835916005) (lf 3424613)) (node (lf 10537361555) (lf 125908377247941) (lf 141303419363537) (lf 1278019)) (node (lf 56628540203047) (lf 7449731087) (lf 17249067257) (lf 139650057355316)) (node (lf 7449468967) (lf 1567320846287667276) (lf 3522869) (lf 2031851)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 1576312102422495310) (lf 3211591)) (node (lf 3422740499) (lf 103916399665309) (lf 62129722662957) (lf 3457393)) (node (lf 12819062927) (lf 4765294601) (lf 2040023) (lf 14227767331)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3514795) (lf 15436636262))) (node (node (lf 2617319431) (lf 33538661834789) (lf 122060556402896) (lf 3178833)) (node (lf 99516339626117) (lf 69823216672815) (lf 9298240007368015970476) (lf 3506557)) (node (lf 29139809902597) (lf 1794255) (lf 8523833435) (lf 17046683683)) (node (lf 1417379) (lf 120960574849172) (lf 3326235) (lf 131955623329876))) (node (node (lf 2751537159) (lf 30239992635415) (lf 129757943210148) (lf 3244381)) (node (lf 14429642899) (lf 1614019) (lf 132507191861423) (lf 14362476630)) (node (lf 125906229436549) (lf 13758931085) (lf 2089087) (lf 100067638165556)) (node (lf 11879686309) (lf 6376087635) (lf 3244331) (lf 16644866148))) (node (node (lf 113809185431687) (lf 136351858458792) (lf 136904835915945) (lf 3359079)) (node (lf 14698373275) (lf 1026932878448541828) (lf 141303419117745) (lf 15302099044)) (node (lf 88859811120682653817520134) (lf 16040845519) (lf 17249050865) (lf 117659958689846)) (node (lf 11879702671) (lf 139103053766869) (lf 3473719) (lf 17047576702)))) (node (node (node (lf 78582687194285503361908741) (lf 132503030833321) (lf 1827035) (lf 3424585)) (node (lf 84672462880915) (lf 139100905971885) (lf 68726792429613) (lf 3359091)) (node (lf 122058542629014) (lf 1477224662940811272) (lf 2089143) (lf 15301640227)) (node (lf 6789194545579406164104) (lf 51132995624981) (lf 3293453) (lf 16107724912))) (node (node (lf 4764917767) (lf 1387141674136125460) (lf 140752254075088) (lf 3424597)) (node (lf 810733704834072708) (lf 17114325167) (lf 62129856897103) (lf 3408255)) (node (lf 55528894275589) (lf 5436448837) (lf 68726792364093) (lf 11274838056)) (node (lf 1925295) (lf 52232641372183) (lf 3326245) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 1396149973036613654) (lf 1892455) (lf 3211615)) (node (lf 963870385950048390) (lf 6778626117) (lf 1974385) (lf 2031760)) (node (lf 1368103) (lf 1695823) (lf 1720444884832075870) (lf 117659824472116)) (node (lf 15906218149) (lf 14832853147) (lf 3211569) (lf 15772467302))) (node (node (lf 11745222791) (lf 94905178124558541550665754) (lf 136905372803241) (lf 3506535)) (node (lf 121506572230805) (lf 6912860231) (lf 9445818464107209818288) (lf 16107405424)) (node (lf 100616656707719) (lf 7583965261) (lf 3187075) (lf 15772074038)) (node (lf 16040452263) (lf 16980353237) (lf 3391803) (lf 16913465468))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x942402c3010781 0x54e05b8153053a 0x201e05b814d04a1 0xf0a404c5310ac5) (w 0x141c1d1480b8726 0x1acc320880d8a82 0x19bc33885910b26 0x164e24982e3089e)) (q (w 0xde2407c5070ac5 0x7e42148123009a 0x1ac433641f983ea 0x8fa409c6931023) (w 0x191a40ac229015a 0x206630d88178d7a 0x1aba40dc6bd0be1 0x58412c481d8d62))) (q (q (w 0x175c0a281b3056e 0x160c2bf85850b72 0x158240fc0010afa 0x205c2d34821897a) (w 0x158c284825a9047 0x16442cb86c10bf2 0xcea412c64b0c9e 0xf0a413c429083e)) (q (w 0x8a412d48298a1e 0x20b61c983a49057 0x1a4a417c6bd0d75 0x15a42a64831903a) (w 0x15a63b5876d0ede 0x1da43b684a50ec1 0x20d622084629067 0x191c41bc6bd0c75)))) (q (q (q (w 0x20ee35886069073 0x18a241ec4a50a99 0x20e41d3483f8d56 0x167434f85109083) (w 0x1a7e35385e88b3b 0x210e33e86990c99 0x1132422c81b0bc9 0x1ac431e48478a16)) (q (w 0x20ee41d85e69093 0x157a425c6a70c7d 0x1b12426c3c10a0e 0x1f4c0e2484f8b2e) (w 0x21460968149029e 0x1812429c2b10ac5 0x15b42a848558d7a 0x16ce35585b290af))) (q (q (w 0x1f3242cc2290481 0x1a4242dc5130a2e 0x217e33b885d8d7a 0x18ba430c4a50aa9) (w 0x6cc19585d90cc6 0x219605a824a90c7 0xdbe1b5836f1099 0x176a426c2870aa1)) (q (w 0x11322edc1b30b1a 0xa842a848678a1a 0x21ae20683b290d3 0x42436c6b10bcd) (w 0x15523d1c7310f46 0x17b2437c40f0956 0x904438c6430cca 0x21d61148873874e))))) (q (q (q (q (w 0x21de33886990c81 0x4243cc44d074e 0xa84125487b81de 0x5e4133487d8176) (w 0x215642a86ba90ff 0xe9a440c6650c85 0x12442aa488390e2 0x221e1ff8438910b)) (q (w 0xe9a444c6bd0ced 0x17640d9488b8a1e 0x217642e86ba8bb3 0x21742b0488d89d2) (w 0x22462038868911f 0x1aca407c80f0785 0x224e11f869f8d3e 0x151244ac6a70d65))) (q (q (w 0x226612188978d3e 0x96244dc81b0d59 0x1ac42e5489d8562 0x1a2a450c5e7113f) (w 0x1a2e266832b107e 0x1b04325c6a70c95 0x187a452c3c11147 0x1a9c2fa48a78d4e)) (q (w 0x964454c6c10beb 0x1a942c148ab8ac6 0x22be00085d7115b 0x115422c81df096d) (w 0x22ce14f81c49163 0x22ca2e6c6a70b99 0x22b431542998532 0x8f2456c32b0002)))) (q (q (q (w 0x1a9431548b38452 0x18f4358861c916b 0x3cc1fd83e0916f 0x22e6286825887f7) (w 0x71245dc22904b1 0xb0245ec29b0546 0xa0e091811d0506 0x1122160c58d0b15)) (q (w 0x19b41d1858b8a16 0x1ab22c6c58f0c7a 0x1994327466d902e 0x92a460c5f9117f) (w 0xac445d48c38162 0x231e28583a6918b 0x1e02464c291047d 0xf02465c7790926))) (q (q (w 0x76427c48cd8726 0x76627c84b90a02 0x972467c2130329 0x126c2a148d19182) (w 0x188a46ac29111a7 0x138c2a146238cca 0x16be2cd85ae91af 0xe8a46cc05d0645)) (q (w 0x212c35948db85c6 0xb6c2a083ab11bb 0x237e22b84590922 0x23862a285070749) (w 0x16442cb86b30c86 0x22cbc5e90bda 0xe922c1c5850b06 0x1acc28785910c7e)))))) (q (q (q (q (q (w 0x16162cb8545047e 0x16122c8c89f0c79 0xdec27c45e98522 0x190e078811e8c7f) (w 0xc8244fc2870a89 0xb8c3b048e380ba 0x17a605685e891cb 0x1502473c2e30ef1)) (q (w 0x2b43ab4347868e 0x17462cd85d091d3 0x7122fdc59b0bf5 0x2b442c48eb82fa) (w 0x23b62cd85ee90b3 0xc72457c8af0365 0x12442a048ef8c3a 0x23ce0aa824891e3))) (q (q (w 0x8fa47ac26b0499 0x2b42cbc5090b2e 0x6ca2f4c5e90522 0x23741d245d78bae) (w 0x141422448f78a82 0x18ae315832a91f3 0x23ee14e82970389 0x1abc1d185070a89)) (q (w 0x1a5a47ec58f0c7a 0x3cc1f046978d32 0x16a2217c42f11ff 0x172a480c5e70d62) (w 0x166c34e49039022 0x92a2cdc60d09d6 0x2b4120490583b6 0x188634c8620920f)))) (q (q (q (w 0xe9a484c0ad0dd5 0x3c4142490b916e 0x24362578456850b 0x2487c8490b51) (w 0xe922bec57f0afa 0x17922bfc58f0c7a 0x1a642e74911902e 0xf12489c5ab0b9f)) (q (w 0x213c2af49159046 0x23441e2484f8c9e 0x24664768906922f 0xc4a48dc5090abd) (w 0x240412042d985b2 0x2841f183b28627 0x247e1488542923b 0x43a490c1390325))) (q (q (w 0x1b4045492381de 0x8fc2848544924b 0x163e2c785e70d5e 0x21ea2d8c6a90b61) (w 0xeb4089810f00ce 0x88404543ad875e 0x1abe17983b88bcf 0x2cc43dc0ef013d)) (q (w 0x24a635e85c8924f 0x3cc08745f18be2 0x24b624985409257 0x20fe195883f0cbd) (w 0xf12152c2810549 0x24be13088c19182 0x24c62af885d09cd 0x10ea499c53110a5))))) (q (q (q (q (w 0x211411f493587c6 0x224e4498542926f 0x115a49cc425086d 0x1c1249dc45906aa) (w 0x23741d1493d8802 0x25061718549127f 0x112a4a1c6bd0cd5 0x251e12089458a1a)) (q (w 0x183c35385ef0cde 0x6522f7c6b90d66 0x223c273494980ba 0xf142858462911f) (w 0x25361ff83b09297 0x157a4a7c0790119 0x22342af4951897a 0x254e35386c0911b))) (q (q (w 0xc924aac06d0225 0x22543374957916e 0x25662278543112b 0x256e1718847074d) (w 0xe924aec9290c8d 0x116a4afc80b1072 0x210c1e2496185b6 0x1ac433c496388d2)) (q (w 0x259e0ee811292cb 0x25a626484cb10c5 0xc824b5c50b08cd 0x1a9c34a496d9032) (w 0x25c633d84e712df 0xad415b841310c5 0x157c1b183430936 0x1b0427484e70ac2)))) (q (q (q (w 0x19ec35e86a70d22 0x14c40b484690cee 0x1a442744973897a 0x25c64b8846492eb) (w 0xc0441688390789 0x124c4b849778726 0x139a4b8c441097a 0x19fc23349799026)) (q (w 0x193e327850d0cca 0x24ba4bdc50508c5 0x151a327c3c50c9e 0xba424e83a911ba) (w 0x19be353866e8753 0x1122497c31909d1 0x254c33d487790ee 0x1aee41b86ba92a7))) (q (q (w 0x209a41bc5311119 0x19f2413c75b0ece 0x259431e467d8d32 0xe4c47283a68c7b) (w 0x25961c1843c911b 0x10e24bec4250879 0x19da4bfc41b07ea 0x124c2a146779252)) (q (w 0xb8c24989589253 0x113c44a854692b3 0x19c634c8670912b 0x81230fc96f0c3d) (w 0x25ac1e2420580f2 0x8c012825092d7 0x2606078810e92df 0x1f024c1c4a50a9d))))))) (q (q (q (q (q (q (w 0x1f1a4c2c7b10726 0x250c32349878602 0xc0417183c5089a 0xd3c21f46478882) (w 0xb0616080009287 0x11a24c4c3010c9d 0x1e4091498b8602 0x263e0de82a6931b)) (q (w 0x11924c8c1570499 0x241412649938882 0x26564858320920b 0x18324cbc4bd09cd) (w 0x7f4091460d8c1e 0x23a4ccc2bd04ce 0xa4089499b871e 0xc042208466933b))) (q (q (w 0x26862988544933f 0x258a4d1c07b06f1 0x15924b1c4bd0602 0x1a9c33d49a592a6) (w 0x1a9e1ff83b28cf7 0x15324afc39312bd 0x14c42b049a788a2 0xcac45a86129353)) (q (w 0x26ae17187d8916b 0x4b401481dd02b5 0x137624784dc935b 0xbd226dc48f09b5) (w 0xb5c17b42f585ae 0xbe616b82f885ef 0x6120c3c12f030d 0x123425a4185825e)))) (q (q (q (w 0x12de24684b6896b 0x12e2259c48d0965 0x4b40ad44b9891a 0x566096815882b7) (w 0x128a0aec12d02b9 0x121425044a3890a 0x5de09381768943 0x5d20b9c12702e5)) (q (w 0x4a41194175824e 0xbb616782ec8467 0x502186c2d10619 0x121c2664141824a) (w 0x110e2448442899b 0x51a0a2c1250289 0x4940a14147824a 0xea61f383a88287))) (q (q (w 0x25a21b7c41506dd 0x7dc0fc4969890e 0x7e616b83ac83ef 0x21d6c125103d) (w 0x160400045898b12 0x62c380008b03 0x7a2c3c595003d 0x168c04c401f8b32)) (q (w 0x16562e981b28133 0x7c20d9c5d50365 0x178c11941f18bba 0x16662fe827e8467) (w 0x9fa2d1c5ff04fd 0x189c195427f8c02 0x1756314832a8ba7 0xcaa2eec62d0655))))) (q (q (q (q (w 0x18c419545e38c5e 0x17f631983708657 0xf721b8c63506e1 0x199c22143dd8ca6) (w 0x110e33484428bff 0x1442300c6a10a21 0x1af404c45118d46 0x166635e85988133)) (q (w 0x168a2fec6bd0bf9 0x1ac430045a38d62 0xdc634c83708c03 0x161a2d6c6650b59) (w 0x183c00f45878cca 0x7c630781f0803f 0x174a2cac6a90b29 0x1aac2c045d38d52))) (q (q (w 0x6ce35581b28b03 0x16ea2eac6ab0ba9 0x1a942e145bb8d4a 0x183e35286128b87) (w 0x22ffc6a50bfd 0x1a342ee40018d1a 0x167e331859e8bbb 0x196a2dac6630b69)) (q (w 0x198c33046138cc6 0x162633185888c4f 0x16fa2f1c6630bc5 0x180c2db45bf8c06) (w 0x171e30185c68b6f 0x422d0c6030b41 0xb5c0084335866a 0x180e3cd801085af)))) (q (q (q (w 0x42166c2cd0021 0xce4008432f865e 0x18a63a080108673 0x42316c7930021) (w 0x1e9c008462f8f16 0x18ce3d580108c63 0x4231ac79f0021 0x1dcc00846538f1e)) (q (w 0x19863cb80108cb7 0x42331c75b0021 0x1bc400846658da6 0x3e007833a8023) (w 0xcea333c7150675 0x2c19d4007800e 0xcee39486668017 0xb32301c7270c05))) (q (q (w 0x4ac22142cd8e26 0x17fe09585fe8887 0x18b2314c7090c51 0x1c64317462d8e42) (w 0x18c639a86308c5f 0x18d2319c7390c65 0x1c7432946358e5a 0x196e388865a8ca7)) (q (w 0x198a330c7250cc1 0x1b2433246638e1a 0x4637380108ccb 0x116a333c139128d) (w 0x4e422746698922 0x4e4433823c8d1b 0x8b411588ae8d33 0x90c11f81370d43)))))) (q (q (q (q (q (w 0x2414012815a8d47 0x204434c46a5849a 0x3c3d1469990da 0x1aa63f780070016) (w 0x23b433789450479 0x124c2a186b90d66 0x17ec12d46ab8272 0x154235ec6c70d63)) (q (w 0x1b4e25a86c983c2 0x1d8a378c14f0499 0xc0c2c147118602 0x1c561e183c70736) (w 0x1c9e3b484bd0ec5 0x932394c2e30fb5 0x1b4c2a64741829a 0x15341d883550da7))) (q (q (w 0x2094405475b87fe 0x17ac338844a8ee7 0x4e4355823d0a0a 0xb6c1db478b8926) (w 0x1aac284878a8f1f 0xb601682488d57 0x22b23c5c9ad0225 0x11323c9c397072a)) (q (w 0x28428582510262 0x12d23cbc3ab0746 0x20443cb479b83be 0xd643cd47979092) (w 0xd662a785510492 0x21b4424888b047d 0x16162cb85848a9f 0x165e0b2816b115d)))) (q (q (q (w 0x3aa3cdc0c50b05 0x5a44c94095812a 0x42d280d28f3f 0x169611788ae81a7) (w 0x1e9e242848709cd 0x1eae09381250321 0x27a1fdc42d07f5 0x27e05880ef01ae)) (q (w 0x128a216c0a1049d 0x96a40fc5e30d0e 0x222e06288678462 0x56a4a3c50f04b5) (w 0x5a4233415b83ae 0x26c605d83b2935f 0x12f423149b3881a 0xc924dbc441136b))) (q (q (w 0x9724dcc05d05c6 0x2c31949bb82ce 0x21a319c7f7000e 0x1c7a4dec07500da) (w 0x26fe092812b0896 0x11223cdc0c90f35 0x150c3f849c18926 0x24a24e1c4850916)) (q (w 0x2841d949c58a62 0x272629a8544938f 0x35e06b80db0f45 0x272e0f581ed0ac1) (w 0x273616982cf0745 0x81231bc5d30c6d 0x4940c94205857a 0xba42c649cf824e))))) (q (q (q (q (w 0xa2c4e4458d893a 0xfe01f84669393 0xd9c4e8c36d08c5 0xfe01e803e93a7) (w 0x11224eac50d04b5 0x121c2af49d78882 0x143422449d98916 0x27761a4844893b7)) (q (w 0xb5a4efc8f90a85 0x2c31649e18062 0x65a4f1c007001e 0x65a4f2c13b00b2) (w 0x1e2c12749139226 0x278609689e08f17 0x279e24284890891 0x22a4f4c5390ac1))) (q (q (w 0x12824f5c07b070e 0x17624f6c5e30d0e 0x93a4f7c209041e 0x2c32949f18542) (w 0x27ce3e2800f000e 0x6524fac3950745 0xb9c19049f78cee 0x27e60b4819285cf)) (q (w 0x11043cf836908cd 0xd4c17b49fb82d2 0x22524fec3b3076a 0x225609a8293093e) (w 0x1a02423c8470745 0x3c31949ff8bf6 0x20444f346338fee 0x5a44fb84669403)))) (q (q (q (w 0x4b412449f78882 0x1e5c14388fc9407 0x2ec05e8010940b 0x282610d808a940f) (w 0x282e302881b04b5 0x92a503c0b5140d 0x62c273402d805a 0x283634b844b1326)) (q (w 0x44a507c5310abd 0x10242a64a1180de 0x1e40454a138956 0x92a50bc21b142b) (w 0x21a50cc0bb11f6 0x12742244a1b80ea 0x27343c44a1d85be 0x287e1aa82f6939b))) (q (q (w 0x288616882cf0639 0x288e33988810745 0x2896157816f04b1 0x16243cd817104b9) (w 0x118a513c5d90bae 0x22a514c36506c2 0x99a010c08d0042 0x8040424a2b8186)) (q (w 0xcdc20f811f023a 0x80630086be810b 0xcde25e85311261 0x223e2498531111d) (w 0x1392498c5770a99 0x1172516c64d0d2e 0x205c4024a2f8922 0x12fc17f84629463)))))))) (q (q (q (q (q (q (q (w 0x28d625e85649467 0x115a51bc4af0aa5 0xf1a254c4a902aa 0x130c2af4a398602) (w 0xbf41b785fc9477 0xdbe41788170986 0xf1c2fec84308c5 0x270622089c0947b)) (q (w 0x139251fc84308cd 0xb6c1d8485d90ba 0x110417188789483 0x29161e583b29487) (w 0x252e40b88891295 0xc8a523c1f30309 0x254c2b04a498c36 0x293643b83a69497))) (q (q (w 0x258a479c29d11e5 0x162c1d349638726 0x293e220844a8b17 0x96c445816f0b49) (w 0xf5c1d245a584be 0x3341e243d787aa 0x294e114823e94a3 0x1aaa52ac0f30ddd)) (q (w 0xbc1d946ab8522 0xb441904a578762 0x3941d34a59859e 0x192442482cf14b2) (w 0xb4c528864d0c42 0x235c2b04a5985a2 0x181c35f86ad0596 0x8a414886010b3a)))) (q (q (q (w 0xac429882d505a6 0xb4c1688a5091af 0x21c6438823e94b7 0x93a26ac4d50acd) (w 0xe3c21d4a5d913e 0x48a530c57714bf 0x1441904a638106 0x299e1bd831c94cb)) (q (w 0x29a626984270acd 0x29ae00780070599 0x3bc3774a6d8706 0xb5416889ae94df) (w 0x29b61c48a6c935f 0x159a531c42914c5 0x10342a94a718856 0x29d640b8a5094e7))) (q (q (w 0x295a53bc6b10ca1 0x29e616683cf07fe 0x10fc214834f000d 0x2b4441881494f7) (w 0xa843ac82cf05a6 0x3e6143828101f2 0x93a140ca7b0871 0xe9c3ac80a1133a)) (q (w 0x17ec424825b0452 0x33452d86510c92 0xac414083cd0f1a 0x101c42b85550f52) (w 0x15d416782d30f32 0x29e43c486ef01f2 0xb343d08a550ee2 0xa062ba889081f3))))) (q (q (q (q (w 0x1a9a166c3850879 0x29bc07c4883879e 0x267626884fc81f3 0x29be2f586710899) (w 0x24ca536c79914d9 0x1e341e088bf0d8a 0x14c4100893294f3 0xb4c208842b0f52)) (q (w 0x118a100c22905aa 0xb4425e882112a6 0x14543ca495385aa 0x1e94298895314f7) (w 0x806100875894fb 0x29fe33f862311c5 0xb4423f873f135e 0x1b0c4994a81859e))) (q (q (w 0x9bc1004a838cfa 0x104454189af0e7e 0x14bc1e68a788403 0xb4c1688a810402) (w 0x80653d84110af2 0x192442489351399 0xf341e7878d14a2 0x10f249ac2d305a2)) (q (w 0x29b410089350af2 0xdec21b42018af2 0x29e61588a7c926b 0x10da53dc2b10ac1) (w 0x1e7253ec37b07c6 0x29541008a7994f2 0x1dc43d080f90f4a 0x80606683c881f3)))) (q (q (q (w 0x1b0432584250f1a 0x1e9416982d11266 0xb4c16882008793 0x2956212878c8403) (w 0x1ea2540c3fd0771 0x3e63d080f90a26 0x254a541c0ad074d 0x129422b49538562)) (q (w 0x112440984e4950b 0x206640c8a509027 0xac412d4a878642 0x2a0a545c2291513) (w 0x254a541c2cf05a6 0x1ea43d2879d0a62 0x254e2b785750af2 0x4c40a786470f21))) (q (q (w 0xb4c1d380a1049a 0x1cfc13780cd059e 0x1d64326867d135e 0x296c32488491506) (w 0x10d24d7c3cf0f12 0x33412e4a8d8852 0x18ec40b8a5a951f 0x10f252dc39d139a)) (q (w 0x2944326862114ce 0x10a416782d305a2 0x296c3c483fd0016 0x26bc3cc83e307be) (w 0x299c21f43df92a6 0xb44528864d0c42 0x254c1ef82cf05a6 0xf7e3c68795135e)))))) (q (q (q (q (q (w 0x3e24a9c5fb1139 0x14543b8851707be 0xf7e0fb808c81f3 0x15524d7c4070871) (w 0x8a430049439286 0x3e607c87a094b7 0x29aa533c00b14d9 0x1e645334a6b8016)) (q (w 0x1e645354a678706 0x29b60f184b694d7 0xe9a548c429086d 0x10741f0487190e2) (w 0x29ae20f8a6a9527 0xd2c1d84a958852 0xf8c1fe89cc952f 0x8043248849087e))) (q (q (w 0x1ea2100c41114aa 0x8042b785750792 0x1bc08842018822 0x234e14988d28793) (w 0x1bbc4e6c405086d 0x8063b887a10402 0x10f252ac0cd1515 0x2a5421e4a998856)) (q (w 0x78425b42018402 0xf841fa86ee952b 0x15e453c87a88ddf 0x1dc4100856f0aea) (w 0xdcc53542018f42 0x19fc3118a2094d7 0x12f416a82d108c6 0x1e5428987a91443)))) (q (q (q (w 0x1e84100837b0a2a 0x1e743778a6694f3 0x29ac10080f914f2 0xe2c36840f98402) (w 0x1e3207cc20101f2 0xf3c3c483cd14b2 0x3e63d080f90ee2 0x1522100c21309d1)) (q (w 0xa4411e46d18522 0xe34037808e8ddf 0x296648780e68ee3 0x1402533c2a11305) (w 0x15dc4304a6b89a6 0x8e611c860090c3 0x26d253cc56d0a99 0x18ba4dac2d505a2))) (q (q (w 0x1ed40058007001e 0x2a7615d82849537 0x88410d81c511f6 0x1014037810c953f) (w 0x2a8e0a782489543 0x22f4268821909f5 0x6341904aa58aaa 0xcaa553c99f0602)) (q (w 0x218a554c34907aa 0x562555c2b5056e 0x2ab622a81db0062 0x15cc41e4aaf88ae) (w 0x119c0f781729563 0x22f42a94ab388c6 0x29c05782c0956b 0xa6451b81c4956f))))) (q (q (q (q (w 0x96a51bc2bd0572 0x205c40d80cd1052 0x96c2fd86449573 0x2aee1c980cd074a) (w 0x512350c6a1047d 0x16242dd80d11376 0x15224ddc5d90bae 0x21b414a823d03a6)) (q (w 0xe4c5284abd903a 0xf3c2fc8717117e 0x1cdc391889d0602 0x4a409385130a2a) (w 0x2b06171844c957f 0x1bbe09281290ddd 0x273a323c3930c8d 0xb6c22e49cf8b9e))) (q (q (w 0x281650286489587 0x4ac093830108cd 0x1eac48189be8257 0x1c1c38f82130926) (w 0x1cba38fc47708de 0xaf413347ab8a32 0x1c8a4dfc1791207 0x2afc38d4ac58256)) (q (w 0x1b9255fc5170a5e 0x17da372c72f0502 0x24324e7c05d139e 0x62413a4ac782aa) (w 0x26964d284649593 0x11ce239871f0e55 0x1c7e15888a90ac1 0x2a3a565c35505e9)))) (q (q (q (w 0x1c3c547c129024e 0x2b3628b871b0f56 0x1c8a239c4731589 0x1cac25e87238a2a) (w 0xac42b08abf0af2 0x11cc28987370a62 0x17dc2fd867d0d8e 0x1ccc3d5870f159a)) (q (w 0x11ce28b871b0dca 0x1c1c06689cf04b9 0x4a4093847304de 0x145c38d87ab0e1e) (w 0x11ce35f88528253 0x1cba372c4a10a85 0x21b437741298252 0x1c8a377c1290e16))) (q (q (w 0x1cbc37786790256 0x21644228a8e8257 0x1bbe094870b024a 0x12d2383c2871109) (w 0x1c3a391c35b03c6 0x1bbe39786ef0a32 0x2312395c4070aa1 0x28412185e51036)) (q (w 0xecc3878737050e 0xffc28c85130aa2 0x4940938575079e 0x1bbc38b81290e16) (w 0x253a092c12b0e66 0xdcc21f4127842e 0x4ae29b86008253 0x1bbe1a4834109d5))))))) (q (q (q (q (q (q (w 0x1c6a092c1250e5d 0x49639781250a2e 0xbd2385c38f12f9 0x100c4a140318062) (w 0x17fe16a85fe8e1f 0x29b2221c2d50885 0x9a43a0471786b6 0xd361a68a968e37)) (q (w 0x1632397c4851551 0x121440f458d87ce 0xdbe20a836e8e67 0xdba39bc4751549) (w 0x10342a8436f86fa 0x8e41d347ab8542 0x1c8e3918112903f 0x9ec049803f115d))) (q (q (w 0x644120823d03d6 0x174447688bb04ba 0x4940b482290bf6 0x6440e5823c83d7) (w 0x8a42e888ed03d6 0x4c12041cb82d2 0x3e411488ed0396 0xc5c22641cb84a6)) (q (w 0x1e7c24381cb0cea 0x11040b484670326 0x7ae221859c8397 0xe8a13dc13f0481) (w 0x15c452f479f92ae 0x19c4553844c915f 0x18ec32088890c42 0x250e220839311b6)))) (q (q (q (w 0x29422aac3550aa9 0x17418080e71046 0xd4c0184957819a 0x1294558845508ae) (w 0xe6c06383c4939f 0x29bc1204a6d8602 0x2a3e1e8843894df 0x119254bc0cd12ed)) (q (w 0xc0423148b99172 0x39a554c441154b 0x1f4c4f14abf819a 0x31c18388ac93c7) (w 0x22b6092880b0782 0x2b162ea865f0831 0x1122566c3010789 0x2b3e28582df092a))) (q (q (w 0x21241f383470745 0x7240a34ad1903a 0x2b4e17b83b6828f 0x154a094c1290871) (w 0x101421d4ad5880e 0x7bc2744ad78712 0x141c51d41e983d2 0x25361e5894c9477)) (q (w 0xb2a56cc2930a89 0x282e15882291416 0x2b6e29b84130abd 0x494209841510c5) (w 0x1ae430682ca95bb 0xe2c1c2800695bf 0x25ce092897295c3 0x1a8a4b4c12512d1))))) (q (q (q (q (w 0x4942cb46a3824a 0x15f6092857c8b2f 0x1602000c1250001 0x4943c94581824a) (w 0xb0609282c08f27 0x16222c1c1250b05 0x4942ec4589824a 0x176e09285da8bb3)) (q (w 0x16522ebc1250bad 0x4940d94595824a 0x1c5609287148367 0x218a069c12501a5) (w 0x4944f74863824a 0x1e6e092879a93df 0x1692513c125144d 0x49455545a5824a))) (q (q (w 0x1a8609286a09557 0x26ea55bc125156d 0x13243f04125824a 0x17140ba49bb8986) (w 0x177432c4ae38b12 0x2b9e182846695cb 0x2ba60a285890b79 0x1464575c5130f0d)) (q (w 0x175c2e1817295db 0x2bbe20a856482e7 0x2bc628985150fcd 0x1552579c2c10655) (w 0x4e4120455586a6 0x69c01281a095eb 0x78c0f08112804b 0x4be09788ea834f)))) (q (q (q (w 0x7862e9865507d5 0x8f411f801915d1 0xc0c55b844287d7 0x9a412448eb8602) (w 0x2be616e8af295ef 0x64457dc5cd0d81 0x14c425e81690ac2 0x8a4066825a8323)) (q (w 0x1154018845695fb 0x22ea018c48d0666 0x14c4410433382d2 0x2c0625e888e95ff) (w 0x39a581c0ad01cd 0x126c4314b058b5e 0x2c262868aa4960f 0x250a585c5130fed))) (q (q (w 0x246c11f494385c6 0x2c36180831c9237 0x1bf2587c8a1032d 0x1532588c7f314e6) (w 0xe3c27c4b13891a 0x2c56246848f0af2 0x115a58bc4010875 0x70c0df87d310a2)) (q (w 0x251c52841c3891a 0x251e28a87ee90a3 0x2c6641085051549 0x123414382911621) (w 0x2c6e15988209623 0x1fba58ec5130fdd 0x15e431f4b1f8a32 0x208417187eb063a)))))) (q (q (q (q (q (w 0x96c3b385090386 0x17ec31086c515fa 0x2944328864d117e 0x2c7c3bf82b1019a) (w 0x1ed43e283930602 0x123424783cf079a 0x1f7c58e87f70fde 0x3741334b1f928e)) (q (w 0x20ee41d82ca9643 0xf0c145816f15b9 0x192c165825f11a6 0x2b4430685fb103a) (w 0x14c436386bf0d82 0x15d43f587f315fe 0x1f141c980cd0af2 0x1e64241852f0a2e))) (q (q (w 0x2c8e4a387df040e 0xf8c1488b130fe5 0x1f140668abb1416 0x8a410385170a52) (w 0x2c043f94abb815a 0x1d9a592c5750fd6 0x2aee591826f1576 0x334591c5170f89)) (q (w 0x81c3b38b111416 0x15e45924b118efe 0x2c4413781c30a5e 0x1dfc1588abb0f6a) (w 0x251c3ef82070a32 0x1fbc58e87f7163e 0x89c58a82248387 0x1fbc0df81b90386)))) (q (q (q (w 0xc2c068896a8387 0x14cc1f28540844b 0x153420386fc92d7 0x27da588c48d1577) (w 0x81c28c877f00ba 0xc0423c87d30e9a 0x70c0df81b9044e 0x6e659189470fbe)) (q (w 0xaa41588b210efd 0x1ed41c988da837f 0x2c4c1f189f787fe 0x139c24987f30aea) (w 0x19e444488490d22 0x1f4c2208207154a 0x11fc3f584bd08fa 0x2c743fb81c30372))) (q (q (w 0x1fbc59189470fbe 0x70e02e81968373 0x8f24a3c2a91455 0x13044314a2b8262) (w 0x2c5624684569627 0x2aee2468abb0fe5 0xeca585c2b11615 0x1ed40508401079e)) (q (w 0x1dfc1148815047e 0x1bf413787670522 0x2c8a58ec5191576 0x2c742f2881b15fa) (w 0x1dfc585826f0ece 0x4c458a4b1d8a32 0x1fdc4b881910fa6 0x84c3ef81690a26))))) (q (q (q (q (w 0x2c2c58e874d0a2a 0x6e427d87eb1576 0x14643bf848d091e 0x252c33584488323) (w 0x12f4249844105c6 0x1f7c3fb87d30602 0x1fac28a85130062 0x123424781b909f6)) (q (w 0xf3c3da83cd0f8a 0x2c443f981910a5e 0x14bc1e687c5019a 0x14643bf40318322) (w 0x6462ba80318062 0xfaa27dc1310341 0xccc11f825b0126 0x234c49481710452))) (q (q (w 0x17ec2988291118a 0x1afc40e86c711da 0xc23dac2b115fe 0x13ec2254abb8ade) (w 0x124c58082130e9a 0x1afc40881b90882 0x2c5227dc5311042 0x1f4c3b3874d029e)) (q (w 0x57c27d87b502d2 0x208436385fb04be 0xac406685790fd6 0x145c3ef877f0f8a) (w 0x1fdc29885150a32 0x1fcc01887991576 0xc601885290322 0x28320c8c1310485)))) (q (q (q (w 0x1acc35a88890cde 0x27da27dc4410d5a 0xf8c55486791092 0x144c3fb8b23097a) (w 0x11dc3ef848d0a9a 0x11fc3f5847d0fa6 0xb0c41045298062 0x1a44361892909ce)) (q (w 0x19e4444867d103a 0x1d9e29884bd0926 0x2c8a4fbc0ad0a9d 0x1fdc25e87671552) (w 0x1fac29487f30a26 0x1f7c23e87d308fe 0x2a92294c03108ee 0x15bc294485f90be))) (q (q (w 0x15d42944a0d8e9a 0xc5427245298e9a 0x1b0c40886970892 0x57c0df8aff0d7e) (w 0x26dc55489930f8a 0x14a43f984930ece 0x110450687f7097a 0x11fc3ef87d30fd6)) (q (w 0xc43a6847708fa 0x13fc1c786dc837f 0x6e424687eb091e 0x218a0dcc7eb0af2) (w 0x1af2247c497092a 0x13fe49988251052 0x1202294c2b1019a 0x6fc0c480310a2a))))))))) (q (q (q (q (q (q (q (q (w 0x1532240c1b909be 0x236a246c48d080e 0x1b762a086bd91ba 0x1f143f9830112e5) (w 0x146428b848d0efe 0x84c3cc84830a4e 0x11bc3ef81bf0372 0x22944a841b98062)) (q (w 0x120e30f88d8837f 0x1fdc37e81b90901 0x1d9c4db41b98a26 0x142c33d8aa48903) (w 0x12f44a881bf0d82 0x4e411e448d8602 0x6e429580308a4f 0x6e656f89288063))) (q (q (w 0x5a457f8afb1291 0xb2a295c2130562 0xe9a37ecaff10aa 0x8bc12c474d85c6) (w 0x2b4171854e84b3 0x10941e584368eff 0x27d23e2c4010f33 0xf023e9c2e307ca)) (q (w 0x1f7e18083990826 0x65a3f5c5950d05 0xe023f9c135041e 0x35449346378c6e) (w 0x209605280e68fef 0xbac2264829818e 0x105431549278276 0x27a24b9c5830826)))) (q (q (q (w 0x28ec1e049f5855a 0xf9c2a04a0d86c2 0x2aee26184e89477 0x160a57dc05d0649) (w 0x13aa580c5d702ce 0x84c1654b0b8426 0x2c561808a509623 0x2c7606380cb0581)) (q (w 0xb2a58fc53112a1 0x1392590c2930422 0xfb2591c4e9039e 0x1fba2eec5dd0cb2) (w 0xab42ec40318062 0x25ec41046598566 0xe4c56847ef897a 0x90c09986a292f7))) (q (q (w 0x1abe05c86ae964b 0x2c9e2b081ef15b9 0x2544594c50508c9 0x3442c14b2b897a) (w 0xb2c0c588ba965b 0x8960b882249177 0xeaa597c02705e9 0x12408e4b3185ca)) (q (w 0x14c06580e68093 0xdb41b184e89667 0x2dc058862c966b 0xb0418583c4966f) (w 0x19645774b39963a 0x2cf62bb88909677 0x277617489dd0745 0x122c0d882330b39))))) (q (q (q (q (w 0x22b418389d08363 0xf041b48a0e8467 0x8cc31549d1882a 0xe4c00085830362) (w 0xfb2000c889102e 0xe4c3a641b18cba 0x197621588ae8467 0xe0259fc5710acd)) (q (w 0x1e2a1c0c2c10c72 0xcaa31cc2a1080e 0x150a5a0c2c10fa6 0xc0c5a04b43893e) (w 0x2d1e424874c968b 0x14c12f82c70329 0x14c0734b4982ce 0xf1402081929697))) (q (q (w 0x299a020c0cb00a6 0x14d43724a678aee 0x14d42a146e58d06 0x64c0a38194969b) (w 0xf1418b80e6828f 0xb020c9c393074e 0x2a3a5a7c32b0606 0x122c48f4b518856)) (q (w 0x29843b44b53890a 0x2d5e1ce8a8e96ab 0x1054298897b0655 0x4f41214b598826) (w 0x2b43a64b5b851e 0xa4c5a14b5d8726 0x2d7e2b88a8e9687 0x17620c5c18b1325)))) (q (q (q (w 0xa2c5a64b61845e 0xb9417e8af296c7 0x9f613e859c96cb 0x4e0098019032d) (w 0x661b0836909c9 0x2d9e099828f0485 0x158c1b485370655 0x73c0cb43698aca)) (q (w 0x8a409983ac8acb 0x2d042214b698272 0x1d40274b418582 0x1de428f87da809f) (w 0x195417e85d296d7 0x128a32ac34507da 0xf9431544a38692 0x101c3764b6d87ce))) (q (q (w 0x2dc6284854096df 0x2d925b9c4a51261 0x17725b2c2dd0606 0x1bbe59a83d50dde) (w 0x7aa5bac2370b39 0x97412d81690ab6 0xc0c02b832083d7 0x2dde23684548ab7)) (q (w 0x1d8a433c0cf10cd 0xc725bcc76f0a36 0x2ddc3b44b7b86c6 0x2df63b087631066) (w 0x22f20e2c0310389 0xc447d48bd8062 0x22c601888b091f7 0xa620ecc03103b1)))))) (q (q (q (q (q (w 0xc400342998062 0x2e018800a800f 0x2862007c031001d 0xc451b4a198062) (w 0x1cde0188736946f 0x2ad254fc031153d 0xc45704ab58062 0xc6018812e95c3)) (q (w 0x198a097c22f04f9 0x364133427d800e 0x2e0615785d896ff 0x2b1218cc31909d5) (w 0xb8c4f34b839556 0x1b3c5308780970b 0x2e260078630970f 0x1c007800b0cc1))) (q (q (w 0x2e3617d83c49717 0x2b325bdc36716f5 0x2d941914b8f9072 0x2e4616780a501ca) (w 0x9f6007800b04f9 0x18a25c9c69709cd 0x13525cac007001e 0xafc0e244d5857e)) (q (w 0x2e6601f8ab2972f 0xf12019c0670065 0x2c5c440398072 0x7241654b89800e) (w 0x17620e4c23d07d6 0x1db25cdc289051e 0xc0c1e24b9d815a 0x11042264b9f81a2)))) (q (q (q (w 0x2e8e05687689743 0x1534369834f0875 0x2e9e0568760974b 0x113a5d4c8bd0aa1) (w 0x1e40434bab8926 0x86410f81c4975b 0x2ec616486ee975f 0x43c03680f10389)) (q (w 0x5125d9c8bd0226 0x53c57b4bb58b72 0xaf415c81c4976f 0x2ee62208ab28573) (w 0x2eee2ee8345074d 0xe9a57bc14915ed 0x2c0084bbd96ca 0x2d425dfc007001e))) (q (q (w 0x8f25a8c5710776 0x2e525e0c28f027a 0xa3c5744b958016 0xbac5794ae9803a) (w 0x2f16518866a9787 0x260645e89810389 0x2f1e0908047023d 0x21fa5e4c17f16fd)) (q (w 0x7bc0ba487f8572 0x2be61728af89797 0x2f3605280ab0581 0x2f345e7caf9074d) (w 0x2f4e1678af897a3 0x15825eac3410639 0x2ac58e4bd7898a 0x4aa5ecc3e50656))))) (q (q (q (q (w 0x11044ee412b8886 0x11625edc8111092 0x74c11e4bdd829e 0x158427182ca97bf) (w 0xa442a188d50cb2 0xe0c21d4be18a62 0x7125f2c57717c7 0xb2a321c2b90c86)) (q (w 0xd142ee49cb9396 0x2fa626284e697cf 0x2bc5f5c58316d9 0x2fb61d383a3014e) (w 0x8fc0e8c1d10289 0xb040954bef8482 0x4ae17282e315f2 0x4b438688f50e61))) (q (q (w 0x36406a87a291eb 0x2b34421899e97e3 0x2fd628c876a97e7 0x20025fbc5190e01) (w 0x210c5664bf98a3e 0x210e3b18711106a 0x23ea5fdc5130ed5 0x2fc4125890510fe)) (q (w 0x2bda3a0c8f50e82 0x99c15e82b911f6 0x2dc3d1817f17e2 0x1c0439887410162) (w 0x144c38247418a32 0x1d063a08bf490ff 0x1caa47ac5130edd 0x2fec3b7472b8aea)))) (q (q (q (w 0x24360a5890c920b 0x9a613682690ed5 0x20c449447418e82 0x2bde10b86de9063) (w 0x10dc56683e31409 0x15ec23a84f50fc6 0x13d6171853b0726 0x22fc1d38b9f1799)) (q (w 0x17cc2fc884916b2 0x8bc56e4a058726 0x4c4050887897eb 0x1aa25fdc2490496) (w 0x2b5c1c18bfd87ea 0x11aa5ffc43d0872 0x19ac2688817171a 0x4c4323844d0fc6))) (q (q (w 0xe4c5ff84f50342 0xf8c4a044f585c6 0x1fe42bd84930872 0xa1c47d8af709ea) (w 0x155c29d87310726 0x296652c83a689eb 0x14340af84f517f5 0x1044502825b04be)) (q (w 0xb8c1e880cd0a52 0xac41c983bb073a 0x1c043a0878301f2 0x2bde2b88bfe89eb) (w 0x2e361c2838b0d51 0xf8c090843701e6 0x23ec4a082bf00f2 0x1fe42498731050e))))))) (q (q (q (q (q (q (w 0x2b12600c42b15ee 0x205c311880b16f6 0x19ac33983e707ca 0x164e1718bab0b26) (w 0x39c52882070631 0x16bc40b8697033e 0x18ec320804b0086 0x26c1d380df0c8a)) (q (w 0x164c09882510142 0x1fe424986df1802 0xe7421583d115ee 0xeec3c180f90726) (w 0x12e17180c31002 0x12a04dca9d0389 0x2752025c4f50e82 0x19c409184490552))) (q (q (w 0x191432080750bf6 0x28405883a70f46 0x4c4600880704a2 0x1fe424985930dbe) (w 0xb8c1c9842b15ee 0x3341ce83bb07a2 0x101435442519002 0x2bdc21f8427083a)) (q (w 0x294218cc571071e 0xd9c1b1836d145a 0x12c1284363958a 0x13d43a0878301f2) (w 0x94651f8a508097 0x10fa025c04b0e01 0x164e2bb84f5871e 0x17ec12d850d17f5)))) (q (q (q (w 0x92c05083a70c8a 0xac4150839305c6 0x1ffc15088571002 0x275621486a8900f) (w 0x1772516cb3d0ffd 0x10a45f24a3f85d2 0x15b42158ba4953b 0x1c042038806974b)) (q (w 0x201e3ff8783019a 0x2e3e1c98b8f11b5 0x12e3a0804b100d 0xac4400842b167d) (w 0x7fc0fd87e31312 0x8640d0815f0062 0x1cc447d8297053a 0xc60a7847b1546))) (q (q (w 0x15ec2948411151d 0x14ec1dd839d1002 0x3f45e387a283f7 0x10ac37880b1016e) (w 0x3f639888fb057e 0x16b40ffc8bf0325 0x1bc62f985f91092 0x1c040fd81070499)) (q (w 0x1e0c380814f01fa 0xe4c38080310492 0x3343eb814f0f06 0xc602587410f06) (w 0x292207ec05f1379 0x922083c36f05fa 0x11ec22b41fb8542 0x7ec3804807894a))))) (q (q (q (q (w 0x7ee3ff87d7029e 0x7ea0fac1f50245 0x1c02018c04b0062 0x1af42a2404b8542) (w 0x11fc2bc852e83f7 0x23e647c892c8d7b 0x23e204dc8fb0135 0x190444086710d6e)) (q (w 0x2c5247cc8db0926 0xc0418e861b102e 0x288c22649bd8726 0x276e4ed825a9447) (w 0xc041d38a750c75 0x682524c39305c6 0x69253ac17d042e 0x12ec31f4aa382be))) (q (q (w 0x18fe1808aa9063a 0x158447d81e70999 0x178c55586f90d1e 0x29440fd82fd07ca) (w 0x1dec57887250a62 0x124424f849d0c7e 0x145407c839313be 0x133617184df050e)) (q (w 0x13343c28b150fc9 0x20bc31086710d6e 0x190444088171112 0xe4c17183a70c76) (w 0x92423f85790a2a 0x1f82266c24d0142 0x277c46584931492 0x220435b86410ce2)))) (q (q (q (w 0x18fe1c982e3074e 0x18fc3c28a490fc9 0xa1c28a8741099a 0xc412680a10492) (w 0xb2c0e785a4899b 0x2cdc17280350562 0x207437b83a70a86 0x192430685fb1092)) (q (w 0x14c40668acd0ca2 0x1de43ec87db0f9e 0x28414380f90726 0x1454124824d099a) (w 0x133601887410a26 0x5d231fcbcd0655 0x1434358468f83d2 0x228c41046b18c8a))) (q (q (w 0x1544b648cb959a 0x79c5718b9f0606 0x281412f824b11f6 0x2b8a4efc0cd0726) (w 0x2e7c2b0805b098a 0x16bc40b882f01ce 0x292606686450c76 0x18fa582cb050ca1)) (q (w 0xf9c1f2837d00aa 0x2c561d1831d0642 0x193c59081710b49 0xf940004b37819a) (w 0x24c055866b07ce 0x290c2268a230196 0xe4c3bd84410c8e 0x14a2000c2e301f2)))))) (q (q (q (q (q (w 0x2ac37c82b113be 0x982049c0a1014a 0x2aac2e385611796 0x104c24f849d0656) (w 0x2944405844f05fa 0x205c4178671173e 0x18ec320850d0bf6 0x24c1d388790c8a)) (q (w 0x3343238af10a62 0x4b407c83930002 0x617185150262 0x1e143f280cd0c8d) (w 0x62428a81310002 0x601884cd0e82 0x104c5ac817117a1 0x214c445825f082a))) (q (q (w 0x17ec42486c50562 0x2b343288649117e 0x1f6c3e780cd0a62 0x145400087790fb2) (w 0x1d0407c83930a26 0xa0437640018062 0x145414086f88127 0x97c2848a4884c3)) (q (w 0x334158888b04b6 0x932227c6450bf6 0x4c442483a70142 0x33452886470c92) (w 0xc41c982610602 0xc43a0809305c6 0xa0437b40938002 0x601880010126)))) (q (q (q (w 0x116422b802f1595 0x53c130c24d0127 0xe7400084cd88fa 0x5c432740018062) (w 0x14242b040318616 0x27fc4c945c784b6 0x288e159880893bf 0x293207ec21d01f9)) (q (w 0x2c1a521c2e90692 0x281412f4a498932 0x2aae06682b10a52 0x1d8c388896d1599) (w 0x2fcc0988aa29597 0x3a551c3930c8e 0x1d8a583c3f5080a 0xb045ac4b3f8a2a))) (q (q (w 0x2b34018805b0c92 0x3341c987631596 0xac42948a0510ce 0x1d5c07c8b598a2a) (w 0x1dac289876f0e82 0x17ec4454bc78002 0x2b34018865115f2 0x2cfc5e5c0cd0726)) (q (w 0x10542098bc717a3 0x1db407c82b10a52 0x144c3b787410eae 0xe8a5e3c0010ed6) (w 0x11fc3b4487790ee 0x57c02884e1034a 0x2b2c18e84490262 0x1104323884317e6))))) (q (q (q (q (w 0x1dac1c9876111ca 0x10ea270c7110ec6 0xdec2a684ad104e 0x15d41d1831d07c6) (w 0x188432488490ed6 0xe4c3888a510c9a 0xdf44148af89087 0x5c42728adb0636)) (q (w 0x12444198963097a 0x111406682db08aa 0x11f4289876f1086 0x188434b86c509c2) (w 0x193445f85af1022 0x33452886510c92 0xe4c28a87630e22 0x14ec3a0875701f2))) (q (q (w 0x6000876b178e 0xb8c5c78a7d1379 0x3341dd839d07a2 0x3343b9841109c3) (w 0x9bc3a087830562 0x13402448338002 0x1aa423580f305b2 0x1261c184ef0712)) (q (w 0xa4c24e882f164d 0x236c0fd88770c76 0x8bc024843707c6 0x28140af825b0a1a) (w 0x15dc3ff85311556 0xf44171870117fe 0x10441c983bb073a 0x13606682b10ee6)))) (q (q (q (w 0x2b640f7849d15b9 0x97c2b085411392 0x22042fd882f0d6e 0x14c415886450c76) (w 0x1f8c23a804c85b3 0x1d043c180f91066 0x2a3a026c00104de 0xeec1ce853b0af6)) (q (w 0xe4c22783a689df 0x1aa41c280729067 0x93c07980290292 0x20cc050810f0226) (w 0x177419e84e1086e 0xe741e882e30e02 0x1fe4209841501f2 0xf8c27787ff0096))) (q (q (w 0xeec3b98411009a 0x3343eb85570562 0x9bc3a087830312 0xb6446d40738002) (w 0x33415887730726 0x7a60f48ae285b3 0x205c34b825f173e 0xdec05280ab0bf6)) (q (w 0x20cc322863b0c82 0x138417188db086e 0x10441dd839d07a2 0xac41c980cd0ee6) (w 0x1c0416c87ff080e 0x3e402687f900e6 0x1f5c3a087830312 0x2ffa026c00104de)))))))) (q (q (q (q (q (q (q (w 0xeec1ce83d10856 0x9bc38088010ae2 0xe1407986a880e7 0x10dc087811306a2) (w 0x210216cc42b1802 0xd8c16c880b0142 0xe741e882e30dbe 0x200406683930776)) (q (w 0xf9c1f184930e02 0xb8c47c42d987ca 0x3e416c839306a3 0x413787410f06) (w 0x13ac1b284e685b3 0x15b4448870086cb 0x1fe416c87ff09c3 0x1f5c026880100e6))) (q (q (w 0x2e7a026c00104de 0x1ce1c988db1072 0xb661d186b10899 0x10dc01880490fc5) (w 0x2db40af8583151e 0x3341c984151556 0x29420883e30e02 0xeec1e883a10156)) (q (w 0x2d7c4004031873a 0xf8c1dd839d0062 0xc6137847b0822 0x14ec2ab857b0871) (w 0xbf440c8b7a889b 0x1134358cac509df 0xe4c1dd839d07a2 0x10441f283e707c6)))) (q (q (q (w 0x20e621786a89033 0x9bc1d080311031 0x117459781a28063 0x10dc27884f70712) (w 0x13de1e8847b151e 0x53c40cc3bb073a 0xe4c358484387c6 0x1f8c238845c8d63)) (q (w 0x18341b18b370922 0xb945b28a510ca2 0xf4422686b105b6 0xf8c1c983bb073a) (w 0x1fe420883e507ce 0x97c445815f1086 0x33407c80310de2 0x10441378783029e))) (q (q (w 0x1a5c1638b348063 0x2d7c52887f90c9a 0xac44008ac506ce 0xeec1ce84110062) (w 0x9bc3c180f90726 0xc61f283e707c6 0xeec1e883190dbd 0xc0c0f38ae28633)) (q (w 0x93c58a88fb0602 0xe4c05080ab0742 0xdc59b81e886c7 0xe9c02d83170636) (w 0x97c445836301ce 0x2faa01bc0cd0726 0xe8458a830305fa 0xd8e1c980a50156))))) (q (q (q (q (w 0xb1c16d866909d5 0x10dc1bd8363074e 0xe741e880370856 0x1c0439883930776) (w 0x1834294880107c6 0x212432885af0bf6 0x193434b86210c92 0x2d443fc80cd1016)) (q (w 0xf8c01885291002 0x53c07c8189073a 0x2aaa018c26f0f06 0x20040af84f11586) (w 0x2d7c54784f7086e 0x11ec1ce83bb07a2 0x22c084824e806f 0x28436f822300f6))) (q (q (w 0x101429886a911be 0xdc400843307ea 0x53c23d8af717fe 0xe741dd83d10e02) (w 0xe2c41c40378822 0x2004084c6df070a 0x16940f4825e86c7 0x190402a85fb0d2e)) (q (w 0x2941d1879f0c8a 0xd8c21b41e98156 0x104422683638822 0x12dc0e381e88867) (w 0x2f7422b837b05b6 0x15ec3f18471087a 0xe4c2ab85311196 0x14ec0a780cd0312)))) (q (q (q (w 0xf6444f41e98ff2 0xdfc35b8ac5085a 0x3941d1879f1102 0x6740cd808c87b3) (w 0x1ec1ec82db08b2 0x1fe40a786df070a 0x1aa40f4826f06be 0xe4c21983f5080a)) (q (w 0x237a0cdc26f0822 0x96c3f1850908e2 0xdc0cd86f112ee 0xf44380814f019a) (w 0xde1ce826f0776 0x40c06f805f0111 0x1ec0918121013a 0xfd420286a9070a))) (q (q (w 0xf4420886df06c6 0xac4380839d0776 0x1e0c07c80370552 0x297201bc03104de) (w 0xdf4524409d8a12 0x15142a485331722 0x27412d82af058a 0xc641d189c90ff2)) (q (w 0x17ec424881d0c42 0x192432688010142 0x202c294895f0ca2 0x3e41c9839d006e) (w 0x1e0c380814f019a 0x1c02018c03104de 0xde0a780a113e2 0x232c2ee83451065)))))) (q (q (q (q (q (w 0x10e42b68801082a 0xf8c3ff80cd0726 0x20643fc83d50822 0x97c12d815f0a12) (w 0xf4406681890de2 0x10441f1839d0776 0x12c42b409d829e 0xdc04e87731002)) (q (w 0x12e3ff80cd07c6 0x1f8c2388093049d 0xe7438089770542 0x12c01b814f019a) (w 0x138440040378ffe 0xc43ff80370562 0x3e41378783009a 0x25b2018c0010e82))) (q (q (w 0x2a1a01bcb9f0606 0xdc5e6832b05fa 0xf9c07280378726 0x3e4025c3a107ca) (w 0x13601887410eae 0x2e7c277805b17d5 0x205c55c888b01ce 0x191431d85fb0b5e)) (q (w 0x3341c982e3111a 0x1d5c07c804d0ec2 0x502026c0310e82 0x97c16c81750356) (w 0x17ec33885bd0b8a 0x1cc32286410b12 0xe4c1718b8f11b6 0x27605280ab00e7)))) (q (q (q (w 0x1d5c0c480cd01f2 0x1ca0a0c0310e82 0x16bc44580e700b6 0x5041d286450bf6) (w 0x33407c8393009a 0x1d843a087570312 0xe3c369404d8062 0x1db42ba843b0d9a)) (q (w 0xf5427785dd067a 0x1d5c07c83930822 0xc41f1876b0e82 0x12444ed40738742) (w 0x19442b4866b0bf6 0x33440587731572 0x1d5c1d080730283 0xc402687610e82))) (q (q (w 0x1434521407387c6 0x13bc2fd85dd04b6 0x22340a0864507aa 0x1d84066839305c6) (w 0x1d5c07c807307c6 0x1ce018804d0e82 0x27606681890139 0x14243b78821089d)) (q (w 0x298412d8769174a 0x1b342fd882f080e 0x1044322863b0dd6 0x1cc04e895f074a) (w 0x3e41c9804d0eda 0x1d043ab8189019a 0x23d2026c0310ec2 0x1d5c02680738562))))) (q (q (q (q (w 0x136018876b0e82 0x2763b58b590d61 0x2be420a89d316f1 0x16bc33e80e700aa) (w 0x2d9452886510c9a 0x2760668393013a 0x1da42e28b370d1d 0xc5c18d88af0b12)) (q (w 0x10ac366805b00aa 0x18ec34880e7074e 0x2ae43b786050b4e 0x96c286809d0a52) (w 0x12c378888b04be 0xf9c1f180cd0726 0x12e3b5807307ca 0x1dac2ba852d0871))) (q (q (w 0x1db41f18411013b 0x1d0407c87570096 0x12e0c480010062 0x334025877311e9) (w 0xc43a087570ed6 0x142446588328097 0x506066839304b6 0x12a0bac2dd0bb9)) (q (w 0x1dac3a0875700e6 0x2d643b5404b8062 0x10543b580f917a2 0x1d5c06687730826) (w 0x2720cdc0310e82 0x1dcc2088909080e 0x43a08757019a 0x6018819b0eda)))) (q (q (q (w 0x17ec366814116a9 0x1dcc20883ab0c8a 0x113c1d2409d819a 0xe4c16d8bcb16fa) (w 0x12c026844501f2 0x3343b98413082a 0x66c0c487410eae 0x1baa026c0010062)) (q (w 0x4026809d080e 0x62407c819b0eda 0x12c01887410eae 0x12e1c588b08003) (w 0x1cc01880011209 0xc43b587410eae 0xc62028bfc8003 0x13620e84270d51))) (q (q (w 0x1f644d58a651545 0x2b3432686210602 0x9bc26640738726 0x19f4584825a813b) (w 0x2b34328864d0bf6 0x1924424881e8283 0xb8c1c98acd0c8e 0x12421b419b8882)) (q (w 0x126324880b0822 0x212445f8b9f17d9 0x1dcc2f985f9082a 0x67611482b104b6) (w 0xbf449988a31199 0xe4c0ce41e9882a 0xf443bf8048833b 0x11d40ce87830302))))))) (q (q (q (q (q (q (w 0xeec1ce819b0fc6 0xf8c38082e30f42 0x2004298829103f6 0x272a024c3930ae2) (w 0x4fc35081fb8566 0x1914476824316b6 0x1dfc1d386070d7e 0x12405680cb05b3)) (q (w 0xa443d0839305c6 0x42b888010a62 0x29c5a040498fae 0xe9c22480190606) (w 0x212c3378697078a 0x1ab435986b5102e 0x2564494819b027e 0x124c4a083e705c6))) (q (q (w 0x645a243178726 0x205c4408693078a 0x2bc33586731022 0x14145268449014e) (w 0xb8c4a083e7062e 0x1e8414884930726 0x147c3c140af8002 0x2be3fc80af019a)) (q (w 0xf1440580191589 0x1ab435a88170d2e 0x131c27340198726 0x1a8458e820d0656) (w 0x23b434b813f027a 0x32c35c86b50bde 0x124057857a862f 0x2fa2024c7ff0fae)))) (q (q (q (w 0xc241e040af841a 0x2bc3508add10c6 0x39a184c23f0456 0xb642d480cb00aa) (w 0xc661c982e30efe 0x2e8c3ce87fd0a62 0xa442bc856f046a 0x2b400043638002)) (q (w 0xc2418b80188743 0xe9c5ad83e505d6 0x2a0c1d088f70752 0x23b440b884b0d2e) (w 0x1ae435686b30d6a 0x124c14883931252 0x1ca452640198002 0x642828531015a))) (q (q (w 0x15bc1c983630926 0x211457e40198002 0x1e04184c2b1102a 0x26ac1d343178ffa) (w 0xd8e11f85ed1102 0x2b440187a50631 0xd8a1d4c56f0002 0x2b41c983a90a12)) (q (w 0xd8e02480190002 0x6041d4c4bb08d5 0xbec16287e50ac2 0x1ce1c983c500e6) (w 0x1ca0c0c301136d 0x18ec23b8817105e 0x26ac0cd83a70fca 0x18ea039c0ad0726))))) (q (q (q (q (w 0x66e1d3887916ea 0x111c2c180af0bad 0x23b434b824104f6 0x32c32286410a1a) (w 0x1cc1d3819b018e 0x200c3d283931356 0x642bc87fb015a 0xa2414780490ade)) (q (w 0x24ba039c00106c6 0x39c1e2820d098a 0x205c1b7869710c6 0x18ec32084950b5e) (w 0x26ac1d38a4d0c8a 0x28f21ecc7a50726 0xf62216c415060e 0x14143fd8001015a))) (q (q (w 0xcaa1ecc8030a6e 0x12541b78433963a 0x29bc526863b027e 0x1e941c989ab074e) (w 0x141429b83d9015a 0xa3c14480730a12 0x15e43fd880306c6 0x402480190ade)) (q (w 0x20545d883a480e7 0x17dc43688490d2e 0xd8e57e87730be6 0x1cc3c282b1019a) (w 0x1e940008393015a 0x6440185790ff6 0xd8a039c0490ade 0x1e1415880cd015a)))) (q (q (q (w 0x200c3fd807304da 0x41c980190f4a 0x6602485790ade 0xb2c039c4e3123d) (w 0x20bc30386b90ac2 0x8fc2f2886d11da 0x1de411482b1174e 0x15e43ea82350a32)) (q (w 0x1f6c29880010522 0x1bc457e43638ade 0x111e15883d9819a 0x12400c83630fb1) (w 0x247c16d8a2e8033 0x644148881d13ee 0xa44328864911da 0x27dc4774049815a))) (q (q (w 0x105421b8af906f6 0x29b41e080cb0822 0x6461c98301159a 0x6441b1c5230fc5) (w 0x15ec298847b0092 0xa443d080191002 0x42f483e507c6 0xe741dd83d10ffe)) (q (w 0x3bc3d141918a3e 0x18ac56685fe889b 0x10542098601117e 0x1dcc2f985f905ba) (w 0x8a41c9825b033a 0x3340cec2b10a62 0xbf4562444f8f42 0x179440b83c51016)))))) (q (q (q (q (q (w 0x161411f83e707ca 0x113c05680cd0726 0x11143d082910452 0x23b40e4444f8002) (w 0xf9457c44c78c1a 0x191435c8bed1342 0x34406781e9098e 0xa441c982b1033a)) (q (w 0x113c3c1419d8452 0x16b44408192889f 0x131e2f285ed102e 0x64422744cd902a) (w 0x247a0c8c0190ffe 0xb6c24883a711ba 0x4c4227c45908ae 0xa441c984c70486))) (q (q (w 0x22045e744ef8a62 0x17942f6836f09e3 0x32c22781310486 0x17a41f284ef018e) (w 0x6241c9819d11d2 0x41488445046a 0xc5c277c53101f2 0xc5e000829108fa)) (q (w 0x2b4266c0cd0999 0x146418b878709ef 0x15bc00c80010522 0x5ca00cc1910af2) (w 0x111c3c243178566 0x111e40180ad0a32 0x40c8856f0032 0x64652589928033)))) (q (q (q (w 0x44a2b4c5fb15f9 0xf9443145a58e2e 0x1fac25045ef87ce 0x201428285fc8bff) (w 0x1b7a2fec48d0602 0x107c35486478716 0xf4421f84390252 0xe742f483e30cd3)) (q (w 0x43ff80190776 0x1ac61c4843e8d1f 0x13c2394c5190d1d 0xf0406585ed082a) (w 0xc045368acd0486 0x1454227877b0262 0xf940ce87790092 0xe4c14885e90632))) (q (q (w 0x14c407c847f0312 0x126000868f015a 0x1220cec5150ef5 0xa4426640498e52) (w 0x1243c380ad089f 0x1a3a024c0010e52 0x1a3a024c0490a26 0x15fa223c001088e)) (q (w 0x2bf445785f307c6 0x2b41c982c50dc2 0x10ac28c878509ee 0x1a3c0008049088e) (w 0x293428688708093 0x1e02223c49305c6 0x2b41c9844709ee 0x13362158438888f))))) (q (q (q (q (w 0x111e0008291088d 0x2b8401780f30219 0x12c1c582f50056 0x1e1c215843b0d9e) (w 0x17a427783e30dda 0x13dc3c0877908fa 0xa443478019073a 0x12439484470002)) (q (w 0x21c428483188033 0x15a2015c0ad0726 0x13dc1d38645058a 0xbe056839305c6) (w 0x13dc37882c515f9 0x14643c280cd0093 0x1a3c00080ad0032 0x12e3b381808033))) (q (q (w 0xc66185830715e5 0xc821d4c2fb0751 0x17ec31083ad002a 0x1914320828f0512) (w 0x8a443a83a710e2 0x104c29b848c875b 0x13be2cd82ca888f 0x13c655b837f0655)) (q (w 0x128c1a0855909c9 0xcac1d1828f0c02 0x2d940e488eb0d12 0x18145cf83c5156e) (w 0x17e440d8697117e 0x6241c9825b0bee 0xac411480190a76 0x21244368413082a)))) (q (q (w 0x13920e4c001014e 0x13de18e84a38c3e 0x18041a483410ab2 0x2be4221832b0746) (w 0x72406883bf156e 0x104c20a82290726 0x72600080a71092 0xe8c1a4834109ed)) (w 0x34455b8af90656 0x72418084bd0282 0xac40008393014e 0x29e4248413082a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,761166616981053492),(3,119860593524869),(5,119860593524871),(7,119860593524883),(8,85771705958532),(9,1333091880732368901),(12,1135000021944164437),(15,130868728892618215167950853),(16,936845489248256133),(18,8560118009301034123397),(21,2576128493480677706041147802484789),(22,103366442524805),(23,454911396824932405),(24,136354274590877),(25,59243416400319521383055493),(27,17614096576441723279847957769828343816),(28,12617964804666367746055),(31,1612345298024325127),(32,103374078441400680801665031),(36,3210116305033915187220),(37,4686036006804967432279),(38,140204377366732),(39,7305658333200229924999),(57,114852565098909483380678705),(66,986372990856986758),(73,1044961021859758229),(74,155037179535383),(76,124824616366432827151122451),(77,9408654724793481052317),(78,1121522215525195945),(79,118209647976595),(83,4649935425877460087255765601451868284705497109),(87,1657394489444892719),(105,25994340335139282386731012),(107,136353871487108),(124,1491011),(126,779215654804922503),(131,4685981949314244141064),(132,1148554259186983069),(146,28317776298909169624835092882556359134184931999748),(147,936844941103079560),(148,140752254075087),(149,4649878254950370722153936976326051671744593926),(151,15237452002731642806327),(160,33249260460539738191224854),(161,10773348927599370633253),(162,10773348923201055662084),(163,732948758531360015135107252228),(169,828761848849604741),(172,810742502202318980),(173,1026918033095172228),(174,1026919682631049348),(185,262460819745340580137078677510),(186,307041169708493864259031703618),(187,10847144912192706764806),(192,13208440776058035019863),(194,1035923583082487942),(195,1035927981531652230),(197,108202919603131817482592293),(200,38387896273771052065603622),(201,103375702624076647056457748),(205,2474704065155258334920596617863188),(206,136901412306998),(211,1067474069576982676),(216,1837536823929946188),(217,1769972931565568044),(220,37783433377473434231472176),(223,314473646385412919117069566022),(225,162730942472228),(226,102266259734690),(229,886454532439467932373360123940),(232,10773348932546904498180),(236,633901471333153050184327495884),(240,32039965719555534293139522),(244,4686035992510108131383),(245,562214267069036816479660004715971211501590),(248,130870278536229392593764366),(250,999896435800588430),(251,936862533826240647),(252,537330359618613449152261136518),(253,14094753694022032130095),(255,129669839200694831606317076),(256,1657386792661942313),(258,8781474434586324025489),(274,13209409044479287418887),(281,1531279404482338836),(284,126035018141776923609833493),(296,31133455808773400576843814),(300,1396149973305188390),(304,8560320691076481851556),(308,101717107875892),(317,11363649242107861958661),(318,981897982156111924),(319,126941712344346214680379418),(320,139104932503709),(321,9371945888628964769934),(322,104466222637213),(332,1139514621721690274),(338,1135011022027194523),(348,105015642783906),(352,1842008532686258180),(358,1153043564894740625),(363,887298196832829572),(364,1416263395516071665452384538681071099355234310),(371,1477236207812411397),(374,11953940565911115702276),(378,116561924366468),(379,125358017388676),(380,125358554259588),(388,4685864854623078506549),(390,12027736550504854511622),(393,1265540635704983572),(395,2576128481994812368921111155761158),(396,2150190460839210870385628521054212),(405,15053020595190753755202),(407,923326993851793540),(409,11437445230550093045801),(410,932334193106534532),(411,38388006967749042118574128),(412,986377388634980484),(413,119860593524899),(419,14020088513049064480837),(422,118761551700173),(424,4612194980716792684626),(428,77380587588826831726772405),(433,16644497510),(434,1657386792527716400),(436,8276168942867201469388755357417534),(439,1860056472676393039),(440,128452427041132916653998094),(448,277323052425806763173653561348),(464,761166616981053461),(468,1044962118283944007),(470,11601851321936635515429769528364472150105564266502),(484,8117490733720444027025),(491,1531276106215890964),(492,3210116308882340356116),(494,126941712488478997090025498),(495,62871780360216891752513671),(501,51177306242105847302383458256748167174),(509,139102919516317),(534,38387453520385335926317078),(535,140202498285725),(537,262470492369526738817313333252),(545,224307217989731),(547,572019281995980887),(550,1116979029653635204),(551,4612077878327904739348),(569,1873567272162541623),(576,4686036006804967432262),(577,202865264607273),(582,4686022496006085263447),(583,2292182188181463838263381710028846),(592,13429734148748914294828),(593,1481746407194722384),(596,1085495068914524333),(601,1135039063399366828),(602,1080994217999302828),(603,1135039063399170220),(604,1135037413527748780),(611,1391660119317725204),(614,140754602918104),(618,1153061708514443439),(621,1144046262788341934),(622,1144045712428351662),(624,140204713115829),(631,4169450593402741030960),(632,18777495598734823515590330486223970310),(634,1153054010523713681),(637,115154353777909426801123369),(639,38388006882169101574660118),(648,1945622115810689074),(659,11363649245956354228265),(660,572025878461734967),(661,4686036006804967055401),(679,15384967400829514850324),(682,1153060606586691772),(685,1477228511097069575),(690,10920963408737201324040),(702,1751936540138848260),(704,1769950938648330244),(705,1787965337157812228),(706,4612100396326377136148),(707,129659803073003585993244677),(708,1823994134176776196),(709,107606942218116409841975316),(710,1878069770868924493),(711,15385147558008749203476),(712,2793769),(713,1139543211641602193),(714,1751958533056086060),(715,2150190453584585897409895756611588),(716,124826092160020613624643610),(718,1860053722890649650),(719,3318029),(720,3350797),(721,126035017979635242799349786),(722,76171182140351089174880404),(726,3514649),(727,3547417),(728,3186971),(729,3219739),(730,3318043),(731,3350811),(733,3252517),(735,3350821),(737,3252519),(739,115463853326540416083222550),(742,3449129),(743,3481897),(744,3547433),(745,14352044320389790793794),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,1842030525603495980),(750,37480611536681379444654146),(753,14942340130748496445506),(755,8892267487367984693388),(756,68725651447861),(759,2535563671855448907461402672087084),(760,2548009),(762,3449143),(765,3547447),(766,38387564232377724824117330),(767,277331515939669825596911108140),(769,80273342496875),(774,3547457),(775,3252549),(777,3318109),(783,3023177),(784,3481929),(785,3514697),(787,3318111),(788,756685010740740136),(789,14610298737421724516418),(790,1026900988382969956),(791,954843394345042004),(792,1134987379439861884),(793,1144034165945630846),(794,1080944183911415920),(795,33853834064321745236099138),(796,9335079421529151479956),(798,2941269),(799,262470492295739762522475110406),(801,67102135280663800927461526),(803,16644710605),(805,3449175),(807,255041945254946268964603609110),(809,963850593599782998),(810,307041169708493865358073569346),(812,1819524075560099884),(813,819735405523927094),(814,140203907580049),(816,1035908187637710950),(817,810728206269186100),(818,80274013601924),(819,107605761626495690282967060),(820,1153057858814394580),(822,3121495),(823,3449189),(824,3481957),(827,2941225),(829,3449191),(830,3481959),(837,2271904730338006202848682145497134),(838,13134568224770857803817),(843,3481969),(844,15385039458423552778281),(847,3121461),(848,51177427936563469212387987540404125700),(849,51177427936563469212387987541813526534),(850,8412544059460069523593),(851,139102718173332),(852,136354073264332),(853,563012082606710825),(855,8449599696438547423365),(856,1153054010523713741),(861,3137877),(862,1121528812863422633),(868,1153060608734363821),(872,1711436585126035509),(873,9445872508401713119436),(878,37783433354955438108090450),(882,7870515798429769397531877688434732),(887,911161349783889530282075242544),(888,1400667318572466196),(894,38388006967746290587762736),(899,1153060607592603709),(901,1153054010255270033),(903,1153060607324954812),(904,1035926876180766772),(906,119998505593084561080893444),(907,138554573168781),(909,824258248953725061),(911,1400689311288770615),(913,72544293960510362747117716),(915,8855473082259450224692),(917,139104932561053),(919,15053034108739421585474),(921,307042076661112988414421516332),(923,5192923329041194566386265514852509),(934,1531279404348096532),(941,9445872508401713086677),(947,13245334270803194994789),(952,8892253978219175354504),(953,38386863152510234679238678),(959,1878056575655444533),(965,68916889132202542184505492),(967,120960574455877),(969,262468981064678267941168398340),(971,1032498819066746063026261762116),(972,120960709206224),(973,1787965339640979460),(977,136349240836228),(979,202317723689008),(981,1153060607123431581),(986,38388006967746290856157237),(994,118211795878045),(1001,1531292599561445461),(1007,1540300898462031959),(1015,115465624213973144219205694),(1017,1333121018059104264),(1019,117110270566547),(1026,1540287703718486098),(1027,1139543212245196964),(1028,1720444885033271358),(1029,1540282755446382614),(1030,114860497212369227316109380),(1031,115465033918152339079282710),(1032,3416421),(1033,34156213174253781957345348),(1034,1387155418501275701),(1035,3383639),(1037,3383607),(1038,3416445),(1040,14093884496544566927422),(1041,2810137),(1042,1261054626384470024),(1043,122609238179892),(1044,1261055730123956232),(1045,1396149973036736534),(1046,1531274456680013844),(1047,3383679),(1048,13614260143428863828028),(1050,1612349146651205702),(1051,38388006967750141026107440),(1052,9408956491259564359837),(1053,169878707732528),(1054,1153060609002873052),(1055,12950091770787864870978),(1056,1544781406935744532),(1059,107606942186586264648056868),(1060,3416405),(1061,3449173),(1062,140754468700221),(1063,1544804499364626526),(1064,103374594950228149008785430),(1065,1720444884831944759),(1066,3137857),(1068,1387155418165714980),(1069,16711139414),(1070,1724940787072729168),(1071,1661888742552256599),(1072,1139543212245614780),(1073,262470492037476332793191841836),(1074,959370087072440467),(1075,1396163717401862163),(1076,1153060607593193629),(1077,1139529467276009620),(1078,3416373),(1079,9445872508949925167261),(1080,25692699239116721896177684),(1081,25692699239112873404039188),(1084,30528992889958886600376340),(1085,86321730322579),(1086,1139527816062607517),(1087,16711385214),(1088,3514709),(1089,139104932765844),(1090,1153060607593250925),(1091,1153060607727698133),(1092,3383655),(1093,170428463505427),(1095,38388006967750141495722032),(1096,140754468380829),(1097,37783433354932895502188564),(1098,37783433323425291303231529),(1099,1391681012522254396),(1100,37783433282875301464145940),(1101,3121463),(1102,1396185707164614694),(1104,2531625),(1106,1724930340168548422),(1107,3449161),(1108,3137847),(1109,38387896201690914952200230),(1110,3813571725788028250200155760373684982306095108),(1111,1148550411030593681),(1113,1387141674270367780),(1114,11990861078954968186946),(1115,2793801),(1116,108210298332287599078989862),(1117,792375319181330021054232731685),(1118,1139514621251829917),(1119,3514711),(1120,1400667318371532822),(1121,846777897163399315),(1122,1396185707164639270),(1123,1531278304836354068),(1124,1387177408264028180),(1126,1540282755446382662),(1127,1333127614860410888),(1128,1544764912113598486),(1129,1711436586065731629),(1130,14020088513050473570349),(1131,4686036006802551136309),(1132,180325276237865),(1133,1531279404817883218),(1136,114860497212360430753120276),(1137,180324605132841),(1139,1026920776303419446),(1142,3547445),(1144,1711498158918287452),(1145,1031425481885720733),(1146,136901278285876),(1149,851279847053607069),(1150,15385147558010427047996),(1151,122060556427421),(1152,2531609),(1153,828762948495523990),(1155,1387155418031472676),(1156,98966516178965),(1157,1481731012152557588),(1158,1139538264442904745),(1159,2793753),(1160,2810165),(1161,1265537886321934344),(1162,1265559329550417942),(1163,26297162157928486757777430),(1164,1950105371452784676),(1165,945879281988109298831693619220),(1166,118761550749717),(1167,1711436586065690677),(1168,10920927384338228887560),(1169,990895282651824275),(1170,7674638263315883761806),(1171,13134536697925339521029),(1172,14020088513050473963580),(1173,990912327162503316),(1174,14020088513050473963612),(1176,139104396083420),(1177,1720444885033271351),(1178,122060556402769),(1179,1400652473018236948),(1180,120960776331472),(1181,127558718431396),(1182,139652809531518),(1183,1715922041267961924),(1185,3800484193329906098217),(1186,1603340847750209572),(1187,828762947890700311),(1188,162730942472230),(1189,15237506057473788264470),(1190,139102651064516),(1191,936845491261546632),(1192,14093884496544566927454),(1193,1950128461331185702),(1194,8117414164280441471121),(1195,3800421137435416928276),(1197,13135613059885548470292),(1198,2810153),(1199,3468402264857574031380),(1200,129757741350981),(1202,1153054010657931471),(1203,8117414164280978415764),(1204,314470321470415540720478142508),(1205,1711436585126027349),(1207,846777897163235461),(1208,38388006967746293204910118),(1209,2576128491667288936085704660795396),(1210,1855545176266244144),(1211,3800443658184345960468),(1212,1607847196761096240),(1213,15385147574503235821645),(1214,140751985631440),(1215,1153041915627364509),(1216,76472675441738631538253972),(1217,1153060609002873020),(1218,1035945576267300947),(1219,1080981565830127687),(1220,31133049957874784706805782),(1221,1612349146651090982),(1222,999903582626168977),(1223,1135011021691650204),(1224,1031425481885515909),(1226,3136315826187538694152),(1227,13577375657532561612848),(1228,999900284628361366),(1229,1085464276951466120),(1230,72846488539946319787458735),(1231,1612345298226176038),(1232,1711437685778513980),(1233,8781650092566125265041),(1234,38387453520385336395939878),(1235,9445872504553489531077),(1236,1720444885033402430),(1238,125355601207437),(1239,1153060607727698077),(1240,990910679572979869),(1241,1139529467276206237),(1242,1612358493171146819),(1244,1477236208819634217),(1245,1080990362929848399),(1247,828762948495548566),(1248,13134644792563942072388),(1249,208924121587772),(1250,14020097521898996146236),(1251,120960776314901),(1252,208915598639163),(1254,999917878492373149),(1255,9335174030110970650836),(1256,115465033918169381509677135),(1258,136354408906956),(1259,1603340847884836932),(1260,210015244607582),(1262,107606942186589563183054925),(1263,1400679964164792358),(1264,108312969494662),(1265,1026940575633997924),(1266,1333121018260430853),(1267,195720251220036),(1268,1720444884026376251),(1269,1085481321462112396),(1270,2271899778577775274351287710793772),(1271,1819512527466668073),(1273,981902380337037398),(1274,210015244632123),(1275,1878047778421571637),(1276,10920936392636995239944),(1277,13208332683068297371689),(1278,1026939476591673476),(1279,2941239),(1280,229255355867204),(1281,103366442524835),(1283,117110136283270),(1284,8892267488467496321164),(1285,4685743240939995267094),(1286,945889557857589533980372901967),(1287,1720444885033402462),(1288,8117490733720443977873),(1289,1153060609002741965),(1290,936845491261546636),(1291,1085481871150817420),(1292,7859141737249185743005),(1293,792713258406576263),(1294,1603350193599430733),(1295,130307430326404),(1296,572019281995890755),(1297,1720444885033271343),(1298,1396172513025081391),(1299,421967749342159459622661963987299036446724),(1300,1612345298024800335),(1301,1387199398966370354),(1302,1117025210887020668),(1304,1860043277261791314),(1305,1612350795918622799),(1306,14093884491596093440062),(1307,76473007690307987939172514),(1308,1540287703718486038),(1309,14020088513050138288205),(1311,2515281264669944078225535354314818),(1312,120960776314949),(1314,120960709206164),(1315,1035925232349929606),(1316,2535581007852476998544656895000622),(1319,1603340847884836900),(1320,1540278906820018231),(1321,1387141674270367764),(1322,1396185709312139317),(1323,120960776315013),(1324,3136315825084940058632),(1325,15385134050509878386741),(1327,1153054010657964177),(1328,1139543211775852689),(1329,113812205592726),(1331,1139543212245295261),(1332,1153061708514320574),(1333,77380661380308926557970608),(1334,188023401275411),(1335,30528992813381748808515604),(1336,140754603065534),(1337,1139540462392541341),(1338,70126220762169095992148113),(1339,1544768760739938326),(1340,140204713017564),(1341,1720444884832075831),(1343,197367035363369),(1344,972894631259308180),(1345,186922681524277),(1346,1139543212447015076),(1347,3210102802482377187336),(1348,1396185707164614678),(1349,1396185707164639254),(1350,1153042465383121103),(1351,9445849980507434696916),(1352,120960776274127),(1353,140202498285722),(1354,1135039063399170237),(1355,3800443658184346230804),(1356,140754602885328),(1357,981901280825409620),(1358,139104395952335),(1359,77077913146324988097437841),(1360,923324245609709713),(1362,1612349146651181143),(1363,886464203846024866999950450725),(1364,1612349146651205719),(1366,71335183677941553137254565),(1367,8707908163811224748200),(1368,1139547611097506012),(1369,886453927976544622506294968326),(1370,9335115471767049879709),(1373,13577375657530682368048),(1374,15385147558008279416877),(1375,1261055728110698504),(1376,1603336999258464292),(1378,38085074455495893286748226),(1379,1139538264442970285),(1380,136351858475049),(1382,1540287703248683030),(1383,1603343596529541197),(1384,15385147574503101579341),(1385,8412706206641256824964),(1386,139104060145821),(1387,1153054010657841309),(1388,1711436586065559597),(1389,1720444884026613847),(1390,2576128491667288936085707345477676),(1391,209461126332464),(1392,119860794368133),(1394,12876304794493026664514),(1395,1612345298024448007),(1396,2028411816040115190003808122060806),(1397,136901412503606),(1398,16711139382),(1399,14093884489945752133694),(1400,16711139430),(1402,11363649242107862130708),(1404,262470492295739758674184388614),(1405,180325276221481),(1406,1396163717401862197),(1407,14093884498193834369086),(1408,17613609726801645310645872814238875652),(1409,1261054628464869384),(1410,188567720722440),(1411,121509860581523),(1412,1612349146651090995),(1413,1657386792527724585),(1414,1477237308465479748),(1415,1391638675888308232),(1416,1441214007326769193),(1417,18777597050402363529304283675741339692),(1419,1153043564693422237),(1420,945894393560868001294238539838),(1421,14093884496544566927407),(1422,1842020080779714564),(1423,14093884498193834369118),(1424,1441220607819104301),(1425,1657386792661942317),(1426,6247244621162532862840330308976646),(1428,1612356293946564646),(1429,115465624213973144219402278),(1430,119989097627488584571437060),(1432,1531274456545263621),(1433,1261055727171174407),(1434,1657386791655301168),(1436,1012738319093439253098075930628),(1437,1000371008844328908165869068332),(1438,139104395632797),(1439,136901278089268),(1441,1711436586065633325),(1443,1878056575655624724),(1444,11438314421428945076231),(1445,1261030437128667143),(1446,1711436585125773371),(1447,2150158273491163044394182490865668),(1449,208915598762037),(1451,9445849980507434696789),(1453,1387164214124453908),(1454,1531279404482338869),(1456,14905446623357811671084),(1457,208915598770235),(1458,262470492369558261266127536146),(1459,1387137825308483604),(1460,3456788386828252150479121295447848218536230916),(1461,125352782102582),(1462,119688268305299409180672066),(1463,139103053463606),(1464,1711436585126035507),(1465,139104396026076),(1467,1085497268072390852),(1469,180326282944580),(1471,855785096552431751),(1472,14905446627756328017964),(1473,2150170653798250262905154383044652),(1474,195720251220053),(1475,9335052421372803153974),(1476,1135026966690889852),(1477,1035947774888738918),(1478,136354073288849),(1479,3800484193329906098198),(1481,1914091971422289968),(1482,981897982156013608),(1483,1148522920823586978),(1484,886453927976544622506294968343),(1485,1819512527668027438),(1486,1135006070466060309),(1487,1540278906819895303),(1488,1603338098971279396),(1490,1148557009308385500),(1492,9445872497402972487837),(1493,13134644792563807584292),(1494,792729751416569992),(1495,1085469776657326242),(1497,76472675441733133644497041),(1498,14315123785353289572356),(1499,1031427681043259561),(1500,886453927976558133305177079814),(1501,56494705102121176580147812249257918484),(1502,56494339979132416019737632874103472146),(1503,119860593524892),(1504,1387164214124494893),(1505,17614319690375003757757909580850020358),(1506,1607841698129043538),(1508,855785096552456327),(1510,1842018981268070406),(1513,32039855016569794759639046),(1514,1477231810236170308),(1515,14093884496544566591535),(1516,20771337599840442171142088128733569045),(1517,15385048483766427336781),(1519,11363685274753373192237),(1520,8195039380925048233427537897537589),(1521,1153054010657964239),(1522,1139543211775852751),(1523,37480611536681379444596802),(1527,762659319474213650280250245124),(1528,136351724003460),(1529,3800484190580791099414),(1530,21103644603738430964414112925221240876),(1531,1499292),(1532,16644497534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d61d381750749 0x14ec1c98849014e 0x29e20984150032 0x2be418e84f10759) (w 0x96c4338b9f077e 0x29c2f9861d0c92 0x8a41c984150826 0xe92053c2b10002)) (q (w 0x72642483a7147e 0xf121d6c2e91785 0x22fc1d383a50caa 0x96c2f985f91092) (w 0x712278c2290726 0x202a27bc21d042e 0x1314247455994ee 0xdec16484eb09d2))) (q (q (w 0x1c0434b8407086e 0xac1d382890c82 0xeec1ce83d105c6 0x104405687a10726) (w 0x10542bb87f90002 0x642b688010826 0x14240cd82d88057 0x8b41d6819b8a1a)) (q (w 0x175c24a80ae85b3 0x9ec16085830656 0x1914147828911da 0xeb61d683a710e2) (w 0x16a4324803901cd 0x2b341b140398196 0x15a64248174891f 0x29c3c1848f0c92)))) (q (q (q (w 0x2b43d0853b0726 0x10542bb87f90002 0x642b688010826 0x162432c402b8056) (w 0x8fc5748906814f 0x16c219448f815a 0x188418e832106fe 0xe4c57c83a70c82)) (q (w 0x166e1df857f818e 0x405687a10056 0x104c20a85770ff2 0xae00c856d1002) (w 0x104c01585690071 0xe4c2b68801082a 0x6405687a10a76 0x2d1c2d4402b8002))) (q (q (w 0x130c3098b3a8ad3 0x1922300cbe707da 0x2b41c9880b168e 0x1a4c1d646558002) (w 0x6c20e4c2d90392 0xe9c1d282eb163a 0x13a20d8c0ad0726 0x8fc5068aef0586)) (q (w 0x23b440b882f0d2e 0x6c4322863b0c82 0x32c0e484c3064e 0x14ec0568655018e) (w 0x6c61c980010032 0xdac0bb820d03e1 0xf0445685d90cb2 0x23b432585c116b6))))) (q (q (q (q (w 0x1b1c36085810b12 0x8ac0cd855f05d6 0xc9c26181b10a12 0x14ec0c483930392) (w 0x33400080ad0032 0x5de32a80cb018e 0x2d6c13d80a70ac5 0x191431d88ed105e)) (q (w 0x32c06380ad16ba 0xb8c0cd40a78a6e 0x19540658177014e 0x29e00080ad0726) (w 0x1804261828f1235 0x1b141d3834517ce 0x131c32488bf1092 0x2b41c9880b12be))) (q (q (w 0x28d418b8b2a82ef 0x222441785230fc6 0xe9c14782890c76 0x6241c9848f047e) (w 0x1fe40538001015a 0x642b688010aee 0x32c06387a10056 0xf02053c0cd0f06)) (q (w 0x17b440b8881177a 0x2b43d083930bca 0x148c24687e28337 0x66c05385090363) (w 0x5dc06680c70f06 0x15dc3fc80010a76 0xac00c856d1002 0x148c3c140a78f42)))) (q (q (q (w 0x254442987e302ef 0x6c43c1419b8a6e 0x21243258193019a 0x1b1c35f86c10b5e) (w 0x1fe405385370336 0x642b685771002 0xae0158001015a 0x13c2053c2ab1701)) (q (w 0x20e20c9c4130562 0x22f415f856709b2 0x1cc42a68551095a 0x1534256804c8337) (w 0xe74334419b8336 0x101c01583bb0363 0x2052015c7010032 0x1564162865111da))) (q (q (w 0x72606682291016 0x17720f8c0cd0325 0x12f42fe427b86fe 0xb6628c877a8587) (w 0x2dca18bcb6f170d 0xe9c1d288e707c6 0x146418b43279092 0xc5e20880190056)) (q (w 0x19244248a831775 0xdae1c98acd12ee 0x2acc286844117dd 0x16c2c485bd0b8a) (w 0x23b444486210642 0xe9c322863b0c82 0x146407c43ad95f2 0x40f8831689e3)))))) (q (q (q (q (q (w 0xac27883a10a76 0xb0422143178032 0x13c628a82d88887 0xc9c3c045598392) (w 0xc041e086490a32 0xe4c18b81c90ab2 0xe8401580190002 0x7c60f881c8862f)) (q (w 0xaa193c5190055 0x1566193877b0a2a 0xeb4541863d1369 0xc041b580c70196) (w 0xe4c20a84130ab2 0x6429d80010312 0x6721d6c3170742 0xe4c1d682c3064e))) (q (q (w 0x20cec3170056 0xe8400c853b03e2 0x2bb40ce825301f2 0x2b402440198056) (w 0x400c8049819a 0x4b4403872c8033 0x7c609b8b68833b 0x21ca18bc8d10785)) (q (w 0x7c2193c13905c6 0x191431d85fb025e 0x8fc12081370886 0x4be114864511da) (w 0x7c60b38303122d 0xc9e193850d10f1 0x39a1d0c0ad07b1 0x194442c85af031a)))) (q (q (q (w 0x8a440584c7062e 0xeb60568393019a 0x169a1eccb051015 0x6342ed80e703d6) (w 0xadc12e88590266 0xe8437884c7056a 0x2b41c980cd0452 0x4e41718326831b)) (q (w 0x6360c683ac83d7 0x39a193cb051599 0x3345f943a19226 0xeb63b1875702d2) (w 0x33411486f104b9 0x90c38386668887 0x110e0568442898f 0x7122acc90101cd))) (q (q (w 0x59c18b456780fe 0x19f40e5431781a2 0x72e09c85f70b9e 0x2052221c1690885) (w 0x7462dc885903a2 0x140a2deca5b0ec9 0x12ac28145c18446 0x17f610d894e8bbb)) (q (w 0xcca300c2850389 0x135c27c41cb8396 0x129455789828667 0xea226bc4790ae6) (w 0xab44b443a982be 0x2e5a2b1c5630abe 0x2b40f542bb8576 0xf0232ac3930c7b))))) (q (q (q (q (w 0x205c01c882912e6 0x191431d88490b5e 0x6343ed46678726 0x19543e887790a26) (w 0x14541d6418d8a32 0xe4c0c687610a32 0xbc39e418d89ae 0x1d1a017c73b0a32)) (q (w 0xbe0c6802f09ae 0x19543eb84071079 0xbc3b587510aee 0xeb62368456831b) (w 0xbe017818d0e01 0xe9a0c6c979149d 0x135e17589e50b22 0x5842c8c5891735))) (q (q (w 0x12bc15c86008cab 0x103c2a646018aa6 0x178c32c440f895a 0x32c02983d88cd3) (w 0xd0e1a1873280a7 0x254a347c20109ce 0x1c1e4d286c70a1a 0x1b4a394c8ed16cd)) (q (w 0x144c3fe46d3869e 0x1e7e2038ba88e83 0x18f61c9863d0fb5 0x20a435182890b2d) (w 0x84c02e80531292 0x23b45b385d10b5e 0x21241d382e50ca2 0xe4c18083c10c92)))) (q (q (q (w 0x1532029c7f50f52 0x1e40418391095a 0x30c15c81230876 0x17422183270f0e) (w 0x14c20881b50726 0x18f42038ba903ce 0x1ff428a87e70e72 0x14e28980ad0e0a)) (q (w 0x14e02985130ea9 0x1a3a041c6d30a99 0x1904476869716ce 0x5d4221c2130c8a) (w 0x28c231ec4150826 0x2c941f685e50826 0x199c5cd8657105a 0xb7417285890b06))) (q (q (w 0xc9c4ca80cb018e 0x2ea4180805d03ce 0x1cb43f4879d0fc2 0x15fa1f6c53b0726) (w 0x195e209857f8196 0x110c306855d0595 0x1f72221c2130c8a 0x121c24487a710be)) (q (w 0xb0c0e482d88abb 0x166c07342d98726 0x191442485af0072 0x265201cc39302ea) (w 0x104c01c82d1059e 0xe4c02e82d9082a 0xfb4109855d0a76 0x31c5e942d9880e))))))) (q (q (q (q (q (q (w 0x1741b589950196 0x104c180853b0726 0x157437c82c3082a 0xb641c986ff0426) (w 0xb6605680530a2a 0xdaa076c3db01d9 0xb0c20a84130afe 0xe4c28a87490602)) (q (w 0x1d3c39f874b0a76 0x15d4056805305b2 0x1ccc32c84ee80a7 0x1ca434e42d98bc6) (w 0xb6610984e905b2 0xdf41b784c312e9 0xbc02988f486d7 0xdfc32c836887db))) (q (q (w 0x20a42c483bf163a 0x29644dc88e30fe6 0x84c1c9805d09ae 0xc9a1b4c2e30ab6) (w 0x1d941c9805d0afe 0x1c443b187690eb2 0x13be241820089af 0x2424203843b06f6)) (q (w 0xb0c208841309ae 0x145439387630e22 0x84c1f6836b0aea 0xe4c02987690e76) (w 0x12fc5894053805e 0x135e099823c87db 0x18f22adc83b0485 0x66a2bfc53b0726)))) (q (q (q (w 0xe4c0f587d7080e 0x1d4440087010ada 0x2bea0cdc0530ed6 0x2b7431082dd06fe) (w 0x15fc0ba84c50c82 0xa3c1b5853b0826 0x84c1c981eb0512 0x4ac29b84728aff)) (q (w 0x33c09783a702ea 0x8a415883170ee6 0x14ec22f85230f06 0x84c1c981eb06d6) (w 0xbc3fc819b0afe 0x1fb43d0876b0ea2 0xb0c3f1412b80a6 0x1fb41c9857f0256))) (q (q (w 0x66c3a8876b0f42 0x4ae01780530ff2 0x8fa02bc0570329 0x4be11482b11076) (w 0x4cc30487331725 0xc5e109855b0596 0x19640998b0f16cd 0x178c16c831b062e)) (q (w 0x104c22183a705ba 0x148c3f184bd0586 0xdac095812f0f06 0x14ec1c981eb0336) (w 0x84c3b587a10fda 0xbc02987f90ea2 0x14c3b580ad005f 0x34606881f08257))))) (q (q (q (q (w 0x2d920cdc2d30f25 0x121452441eb85a2 0xb66168831883e3 0xfb218bc479139d) (w 0xdf40834319890e 0xfb63d386ee820f 0x14bc2288a5705ed 0x15341e783b106aa)) (q (w 0x1802221c57507fe 0x17455f4451917a 0x156e14086e888e7 0x1f9c3aa89570f0d) (w 0x145428c85130726 0x12f43838a348aff 0x180647389948b37 0xc043008a670dd9))) (q (q (w 0xe4c28c85150ef6 0x27641b4460180ba 0x16bc2e8882f0c42 0x18ec32082d1077e) (w 0x1d3452c89950c8a 0xda602e839305c6 0xc041618657064d 0x1e0408385150ef6)) (q (w 0x180428c80f90efa 0x1f72193c05d0726 0xe9c0f583bf8a2a 0x206c40b886714a2) (w 0x16a42d384131092 0x334239895707b2 0xe4c02e83270562 0x219c0208bd283d7)))) (q (q (q (w 0x1a442fd85d1102e 0x2f4a020c3930d3a 0x206c40b8867173e 0x2c2c18d81970b92) (w 0x116424881310082 0x84c1c982db08aa 0xc6e1a184e88083 0x156a193c5190e79)) (q (w 0x7ae029857f03d6 0x21a1c0490edd 0x122428843d98eca 0x2bf40c985fb0916) (w 0xac41c982290392 0x64e066825301f2 0x72628c877d0031 0x190433889e70031))) (q (q (w 0x13a61c982e30e9a 0xd0e0e485130685 0x7aa288c7d10031 0xe3c2e043438686) (w 0x15fe28c877c8ab7 0x14ec0e4819307b1 0x14420c9c1eb0686 0x64c1ce809d09d2)) (q (w 0x1364354419383d6 0x7ae0338bf08393 0xba1a1c41f13a9 0xbe0c987ed0056) (w 0xbc380853b1459 0xda43a844d98326 0xbc11a87ed0002 0x64c40084d90ff2)))))) (q (q (q (q (q (w 0xae44c6864286d3 0xe4c161836289d3 0x1e0c40084d90ff2 0x1e409043638326) (w 0x1aa40798a3708a2 0x104421b83850716 0x1c0436f840706c6 0xeec1b487d707a2)) (q (w 0x1e0c0178731073a 0xac43b943638326 0x64c1b18801019a 0x13e4268829886c7) (w 0x55c17a83890aaa 0x15dc23683ad08aa 0xac3a84369894a 0x64c26c87f888a3))) (q (q (w 0x119e4ff846689b3 0xd8c02e84130071 0xdac3d087ed0a76 0x64c40084d90426) (w 0x13840c987ed08a2 0x218a017c193005e 0x104c1e140398a6e 0x17e45ed88bf05b2)) (q (w 0x5a4327825f0be6 0x94428689168327 0xfb41d14251819a 0x187431188490d36) (w 0x10401b837f15f6 0x106150878a806f 0x18e416cc5190dd9 0xd8e01780a100a6)))) (q (q (q (w 0x1bec37b81930df1 0xe4c05580a5019a 0x1c1415886e90a2a 0xbc050863906c6) (w 0xa0416c419380a6 0xd8e1c2843a85b3 0xda1f6c1691311 0x84c3b981070826)) (q (w 0x1be41b4846f0dfe 0x33437d805d07da 0x3e41c9839d0a76 0x1ba415886e704a6) (w 0xbc16c82810e0a 0xde289819300a6 0x18e2029c72315a9 0x1c04095802f0142))) (q (q (w 0x7d41414193806e 0xa0e1a1843a83eb 0x2b420388690ed5 0xb6601b802f0e02) (w 0x48c3f184110585 0x1cc45f882b90a46 0xda413a824a86d3 0x3c43d181c500fe)) (q (w 0x5540ab810f01de 0x1c0420382a1049e 0x1cc401780a10726 0x1fe42b688010326) (w 0x4ac01b82d90aee 0x1fe5948820806f 0xbc05683d9006d 0xb8c5008678805f))))) (q (q (q (q (w 0x121c3ee87d11552 0xe7404e85150032 0x176a017c037005e 0xda04ec211041a) (w 0xae01787ed0056 0xbe1f9841f0871 0x1cda01bcaad0759 0x137c0ce84a5080e)) (q (w 0xa241f5412b8aee 0x20442634157835a 0x1e0a0c9c13910da 0x278a0cec5230a2a) (w 0x10fc094834d005e 0xd34413402f87fe 0x15d41ff843f0872 0x9c42214275879e))) (q (q (w 0x129401b886085b3 0xe1421b403788da 0xfdc2048b94869b 0xfb628a876a86d3) (w 0x1402228c0b310d5 0x1b242a6446f89a2 0x19c05c8112898f 0x454570808889b3)) (q (w 0x1ec091411581e6 0x77c0ae44e18852 0x1542012c1a1004a 0xdfc272415d87fe) (w 0xffc05c805283bf 0xfdc2048bbe8a23 0x101c3794555881a 0xe3c23745c187fe)))) (q (q (q (w 0x11be2bb8ba90446 0x8fa08ac0670229 0x14dc1ee4601845a 0x12540ef43dd8732) (w 0x18aa0efcadb0656 0xf0c38a8399159e 0x18f61a582f6892b 0x14241168bd70b21)) (q (w 0xb161218241058a 0x22f416582a90509 0x29d411b8211038a 0x16e40988bef028a) (w 0x11140c4857d058a 0x3a41ee4237921a 0x184c2f18add07de 0x13ac5cd837f0b6a))) (q (q (w 0xb242a98491015e 0x14ec143828f0512 0x8ac11f40af8056 0x3c41e484b481d3) (w 0x87410b81c5156a 0xf260598922858b 0xb140cf81830f46 0x90414381310a22)) (q (w 0x9cc36f8701047e 0x11dc23a84710e62 0x24411b43dd87fe 0x6a40c182c50f46) (w 0xa1c09884d9034a 0x1fe43f6823f0482 0x145439883ff08de 0x145413986df0e02)))))))) (q (q (q (q (q (q (q (w 0x21b430286c707ba 0x2a2c2f9881b0bf6 0x144114825301f2 0x2460ce80cd01ce) (w 0x1caa0d2c3851535 0x21b4114823f050e 0x1ee454585f30de6 0x39c02a805b0122)) (q (w 0x2460ce802b019a 0x2442d3881b1515 0x2002048c19d019a 0x146c4004237974a) (w 0xfb40488515058b 0x17e42d684728123 0x2a2c16243dd8ea2 0x67428a80cd07ba))) (q (q (w 0x94c16c43dd8122 0xf74015875d0ed6 0x4ba048c19d0122 0xb5a0cec28f0422) (w 0xbbc19d800b001e 0x86401242d985e6 0xc8c16f8b4e804b 0x22f402943dd864a)) (q (w 0xb4416983c080a7 0xb4e0378ad285a3 0x3aa1f6c40d11fd 0xa2429c85a30b6e) (w 0x79c1bf8add0656 0x1f5c02983dd1782 0x10343fc87310fda 0x21b401587b90e02)))) (q (q (q (w 0x29d2029c4150826 0x24344c080af1456 0x94c07c805308e2 0x103439887ed0452) (w 0x18842f9886d0bea 0x2a2c20a85f70d2e 0x1b7c01587b90e02 0x14415887f9019a)) (q (w 0x10441f68b8d024e 0x1ee420686df1766 0x203c39887010056 0x1b1c2fc88bf0562) (w 0x14e0668a8b0bf6 0x3940c781670ca9 0x17dc50585cf0476 0x1fe43a88a8b0426))) (q (q (w 0x33405080530fda 0x28c054825301f2 0x1cdc0be802480a7 0x11d42bb812b1752) (w 0x4e4426823c804b 0x943a880370fae 0x2a2c2f9886d0aee 0x1cc43dc8701081a)) (q (w 0x334015822900a6 0x94c04882730ed6 0x4cc092402582ee 0x145401240378272) (w 0x14e0508882804b 0xda057c8a9101d 0xde12980f90452 0x14c092c0250589))))) (q (q (q (q (w 0x144c3de40538122 0x9401580530123 0x1d40444025824a 0x4964a2852680a7) (w 0x64c34c80a10f1d 0x65c4508242824f 0x63e24889608257 0xec20c9c83b0a4d)) (q (w 0x287c1d8423b87ee 0x2482139c54d14ae 0x9ca144c99f0cee 0x142c23342738a5a) (w 0x944287891704ba 0x21341ff812684a3 0x5a44cf412787fe 0xfbe255893087bb))) (q (q (w 0x5a4128c0cd04a1 0x5a4180825088cf 0x11de05083b688df 0x11ca255c93715f9) (w 0x9142a843138626 0x110c1ff8272896b 0x14461c18a8c89b3 0xba25ac3ff0969)) (q (w 0xffc041402f879e 0x149e1ff883c8107 0x4922c8c9a70475 0x15442a682870922) (w 0xc0447141258272 0x17d610d81c48b73 0xb0e24685070585 0xb0a246ca030e19)))) (q (q (q (w 0x1c8c53946138822 0x86c4ce464f881a 0x103405d80408437 0x10362be86108083) (w 0x15f61808a410641 0x1252308c4bd15b5 0x33c596449585fa 0xc7400b82ec819f)) (q (w 0x28c16040178646 0xef423146558152 0x16c17343bd8a16 0x32c185894a85cf) (w 0x22244178b1888c7 0x8ac0ab4657897a 0xb8402d832082af 0x1064562865f0b02))) (q (q (w 0xf1c1cc848706da 0x89452880f91296 0xc044448253019a 0x13a2112c81714da) (w 0x12541e342e18822 0x199e1618754892b 0x19de0c08677032d 0x1d42139c2730885)) (q (w 0x1a662bb868f89b2 0xbc093861d0af9 0x1742bb83ff079e 0x81c25d8204805f) (w 0x57c0cb8aa91752 0x1b7c2e586790e02 0x1e0c09c81270512 0x11bc01787310fae)))))) (q (q (q (q (q (w 0xffc2bb869900ba 0x21b44088124805f 0x4e410981970b96 0x1741ff87d70ff2) (w 0x4961ff868f04e6 0x84c09c805d0ced 0x1f5c3a887f91002 0xbc09285750ada)) (q (w 0x4962ba8272805f 0xbe1ff802f0fc6 0xbe01782750ed5 0x143c1de89ff04b5) (w 0xbc3d58700824f 0x110c25a86a6840b 0xbe0178205079e 0x196416582870aa5))) (q (q (w 0xdf424884970bc6 0x8042738adb06fe 0x19f430686910d86 0x12f40c086811112) (w 0x1f8c3fc88010426 0x1e843f687d70ea2 0xbc2ba85770ada 0x8d4012402f87fe)) (q (w 0x1d54158873c840b 0x220c25a8024840f 0x9ce01785750886 0xbc01280410e01) (w 0x143c43c402f84e6 0x10609c82e314de 0x150a139c0bd1321 0x2c0213ac22f03e2)))) (q (q (q (w 0x1cc2b0428982c2 0x1794476882f0d72 0x14c4114823f025e 0x4be214834c80e7) (w 0x2a4144879b04b9 0x6421a6c2290146 0x7fa0c8c2b702de 0x10e20ffc5ad1102)) (q (w 0xac3af43bd87e6 0x20444eb44b58eba 0x19de17189d68afb 0x2532347c4250875) (w 0x2c007833b05ae 0xcee1c58ae11536 0xef2166c4210599 0xfe4217441b8836))) (q (q (w 0x5c418582508843 0xa4c1458adc885f 0xe4c5e286768d33 0x19ec0c5844a8d3b) (w 0xcdc35f86c11022 0x124c2208b1f097a 0xb641fe83b08317 0x135e14a84d68d47)) (q (w 0x6e2353c0bb1489 0x1dd20dcc2b10a62 0x7c2364c7770056 0x1bf2369c5350a66) (w 0x104450746e78426 0x188c17346ef8976 0x8a425542e78cfe 0x104285874c8957))))) (q (q (q (q (w 0x1c1e1c589cc8df7 0x782391c34517a9 0x20fc20b47278692 0x1cde09684568e53) (w 0x1dce51482ff0639 0x1e2e09684a508b5 0x12f457f89471295 0xa44246478f905e)) (q (w 0x4b449d4793850e 0x6dc22b84b70f4b 0x2fc1da47a7825a 0x1c34503824e817f) (w 0x1fae15a89e88f53 0x203237dc0ad0df5 0x2942403c2dd0932 0xe2c21f480b9222))) (q (q (w 0x93405d82a6901b 0x70409681b7091a 0x100400841c18e1a 0x12362898738854f) (w 0x196c109816912e2 0x1c36137826b0c52 0x3428a86610382 0x8d439a8009000a)) (q (w 0x145438686608383 0x1c360048005001a 0x12f4298883109cd 0x19bc33b480f8926) (w 0x14c449488198d66 0x1c343c985130e72 0x145433081c10e32 0x124c0048005001a)))) (q (q (q (w 0x146432d41c18e6a 0x198438987b50e1b 0x24002800d0a2a 0x1cd40e08663091a) (w 0x7060048005001a 0xbd41ab834b011d 0x1c5c1a7808e86af 0x19941ab845b096e)) (q (w 0x6dc0dd8227025a 0x137c3d3847d00c6 0x1400681c10e42 0xa443d441b78012) (w 0x4b60968009050e 0x6dc1e784010999 0x1400680110ade 0x14ac38641b78012))) (q (q (w 0x11f431481b70e72 0x1cd40e087210f4e 0x3428a866109be 0x10e20dbc009000a) (w 0x145c39c871d0c26 0x3428a86610a26 0xf3c2ba8009000a 0x9c20e0c1b707fe)) (q (w 0x26bc00842278a32 0xac32983cd084a 0x6dc2ba81c10e32 0x6de00680050012) (w 0x1a9a0e0c3f10871 0x6dc3d1434f8802 0x6de004800d000a 0x13a21abc8850891))))))) (q (q (q (q (q (q (w 0x145c3d1448d81ba 0x1a9e1f285448c27 0x1622389c3e7100d 0x2c0a390c0a50156) (w 0xf2c1d8473580ba 0x1e9e036810a8f27 0x13323d4c4010761 0x281c1da44cd8ade)) (q (w 0x180c000862f079e 0xcd430989f305ae 0x8d40db8339065e 0xe4c2b48472876b) (w 0xf0c5c1825a8ad3 0xf9c1c98b6d019e 0x2dec46640cf87ca 0x4d428680cf05fa))) (q (q (w 0x19c45d584490276 0x19042fd88170c42 0x33e17186450c76 0x196c28a846f0cc1) (w 0xed431488078a32 0xcbc19a861313e6 0x621dac1b70672 0xcd430989f30c06)) (q (w 0x180e0db8339065e 0x207e0ac84b708b5 0x69c22d81db12cd 0xb5c06085e907c6) (w 0x18c43318bbf073a 0xcbc30989f30056 0x207c0db83350672 0x180c31486ab13c6)))) (q (q (q (w 0xed433182d709be 0x184c4f9802b0c62 0x6dc19c832f066a 0xf3c3d480be83b7) (w 0xb5c1da81db0c5e 0x12f455240bf836e 0x2fe05f87a283b7 0x16021dac5070789)) (q (w 0x202c40a45818146 0xe2c31946038726 0x20444234629870a 0x2ec38246339092) (w 0xf3c0a7814d13fa 0x198e400876f0f7a 0x91c1e7893d0765 0x11bc3f342479002))) (q (q (w 0xb643148a909017 0x44c08789ad01e6 0x1b8c20080bb0772 0x198c12383cf0e0a) (w 0x91e3de88010ede 0xc4a331c5190f0d 0xdd404343138452 0x18a43714087811e)) (q (w 0xf3c21c843f083e 0x8943e64375927a 0x188428a85170fce 0x1e1c45985e50bd6) (w 0x15d440182910a32 0x142449442258262 0x19c447686b5047a 0x18a62498a4f0cea))))) (q (q (q (q (w 0x91c400822506e9 0x1744fc42258f7a 0xdd61fe86b0848f 0x44a338c28d0511) (w 0xbb2152c10d054a 0x11e4297433f867e 0x142c1ab46b18af2 0x20444fb83a7050e)) (q (w 0xdf413d43579092 0x207e1fc83b284f7 0x1282413c4250f95 0x2a02414c54115b2) (w 0xe1413e483185de 0x142c36e427d8716 0x24b4359866f0892 0x43ae44498a62))) (q (q (w 0xac40b4859a8cdf 0x17761c685dc8b37 0x20ce2fd867b1171 0x106c366827d12f9) (w 0x1db42ba841b879a 0x20e426c84b49073 0x13663b68575088a 0x10d441cc27d0d99)) (q (w 0x1da41618411077a 0x12d41e783ff0a4e 0x15d4289876f0ebe 0x106c26c87610eda) (w 0x1d7a1dec76d0aea 0xef43b180250836 0x2c2a012c76d0aea 0xc1419043bd8c3e)))) (q (q (q (w 0x10d602d83248837 0x66a25ac22f0511 0x20cc36044d993f6 0x482293c5610d8e) (w 0x243c416461f81e6 0x129c5bb476188e6 0x1542c1476385b2 0xfd4375482d80b6)) (q (w 0xf6439d48339072 0x195c1b7866887b3 0xc74266861b0ede 0x145c1d8875f05b6) (w 0x1d943ac876b079e 0x126424d83d306f6 0x1daa1b7c75d1066 0xdbc388875f0a2e))) (q (q (w 0x12f447a436f88be 0xc74311869b09ca 0xdec28b875f0e22 0xf3c1d882db08be) (w 0x1d741b7876b1066 0xdbc012876a86df 0x1c6038835c86df 0x10e21e9c30d0641)) (q (w 0xe8a22fc43d1066 0x1a4a32bc0ab0336 0x20444e0457d8afa 0x1c461fc88fe8cd3) (w 0x284a3acc0750115 0x15f4273456b8ad6 0x124c2c5457d897a 0x162e408884905c6)))))) (q (q (q (q (q (w 0x105432c83490bc5 0x283c2b085430a8a 0x23b441786b915b6 0x160232cc5310bca) (w 0x142c5cc45818152 0x222440b83c70782 0xbc4035835c9067 0xbc62858a6e80d7)) (q (w 0x1cb205fc0bf0c69 0xac37a41b7836e 0x3cc20f811c8c6b 0x102620485528e5b) (w 0x154e3a288cf0f8d 0x20e605880b7017d 0x20ee3a1802b0e89 0x1f2222ac2d908a9))) (q (q (w 0xeaa41fc7b90056 0x39419146578cae 0xb2c0e785429087 0xff435441cf8526) (w 0x230412f43f187e2 0x482422c393019a 0x1e2c0db484781e2 0x21362038a608f17)) (q (w 0x1ea2429c57502b9 0x235c3da47a9879e 0xfde1fb85908f6b 0x10b219dc3850675) (w 0xb8c319442d8992 0x18ce16887148b23 0x1252247c2cf091d 0x2b41ab42d185a2)))) (q (q (q (w 0x12242de877c86af 0x69c152448b8916 0x107c21d44958e2e 0x1a6437245bd87ea) (w 0x132c24385d312d2 0x1b961c183788ba7 0x3bc38ac007017d 0x6d44c7485781e6)) (q (w 0x14cc1ea854490bf 0x1efc01587ae90c3 0x13d62bc84f490cf 0x21a620382a10225) (w 0x21ae20083cf0999 0xeca438c2b10a4d 0xd9c5c148758166 0x205c5288afd0786))) (q (q (w 0x39a1e1c0cd1036 0xa2243bc0590156 0x8bc2848255039e 0xe3c50442558462) (w 0x22161c58b8a90f3 0xf344bf82cd087e 0x1ec41138442911b 0x15d444687c10056)) (q (w 0xfec3e04227880e 0xe14442488d8056 0x101c4468939110b 0x1ca2446c02b0f82) (w 0x109442643d787ae 0xde410184da913f 0x80e06d830f0246 0x1f8a187c0ef0239))))) (q (q (q (q (w 0xac3e0888d079a 0x17c0bd81a286f3 0xa6c113845309ee 0x214c3cf83f70a9a) (w 0x20c05c823b0672 0x164c43a83b3110a 0x15d41e7843f0f56 0x1c941bc87b10fc6)) (q (w 0x97a113c6db080e 0x3e4158825b04aa 0xcfc190423b84a6 0x107c0e042558646) (w 0xa6e52a88268383 0x2ba19fc50d03b5 0xac42fc88bf0822 0x2be3b6829b019a))) (q (q (w 0x18ac0cd882d0835 0xa6e1ca83970ee6 0xde61c988411599 0x1d4c00cc7f10031) (w 0x14643c243f78f76 0x136e3e580cd0837 0x5021fbc3f70f95 0x106c093c2b1024e)) (q (w 0x200c25e87cb0586 0x13de28a87e50a26 0x19f42fd86c30b8d 0x1fea2e3c2b10d02) (w 0xfdc1e786bd09ee 0xfde28b84db0ea6 0xe2c1c287111711 0x1c0c1e78401086e)))) (q (q (q (w 0x1f2c13780af0dc2 0xfdc13687850a2e 0x2e7437840af8ea6 0x1db452a80af0f76) (w 0x145c3e580cd04de 0x1d4c1fb826d0f0a 0x145c00c87ca815f 0x21ac38140198ea6)) (q (w 0x2bc40180190f76 0x2be1de89b88033 0x6423785150fc9 0x172c4088ac08033) (w 0x8bc14487f3026a 0x4d612d825f0a1a 0x6600c85170f95 0xef64a485f104bd))) (q (q (w 0xe4c56688230e69 0xe4c48585b887ef 0x1914286891889b7 0x2b409c86fb0082) (w 0x2124408895a8083 0x9520e1c1c30b96 0x6420d440d881a 0x3cc1fa83e08033)) (q (w 0x17ec30688ba87c3 0x13de00c87fe8837 0xe941ca839717a5 0xd0414d43a58756) (w 0x22044dc83ab0e9a 0x19ac33988890c46 0x66a14dc2e30882 0xb8c1d5874d0692))))))))) (q (q (q (q (q (q (q (q (w 0x188e28c87768be3 0x160c1438b6d1341 0x1adc07380970492 0x18ec44085af0b3a) (w 0x1e342f8819b0c8a 0x25e29884410f86 0x132417f8a7f1069 0x19dc50e80968b3b)) (q (w 0x1743e1878d0536 0x167422080410ebe 0x1adc4b5409785c6 0x1d3430b88810baa) (w 0xf4230819b061a 0x2794471837f06fa 0x13ac4a484e701ce 0x16a42e5861d0d26))) (q (q (w 0xb8c2c584930426 0x144c3e6403d80ba 0x249c0988097061b 0x11041ce83d11742) (w 0x25e17188e3060a 0x27940e685a100c9 0x7c1f3832b0ba2 0x220409d83ab0fa6)) (q (w 0x25c33a86730536 0xb8c4dc88e306c2 0x1f0c28a87c100ba 0x7e1ce83d10f1a) (w 0xe5c01f84d901a5 0x2224073874d124e 0x16bc42488110b1a 0x7c312861d0c36)))) (q (q (q (w 0x1e3428a87c10882 0xe741e8805d0f86 0x7c14087ca803f 0xe74020875f07a2) (w 0xe741e8852d0dea 0xfe1f38636803f 0x238c1d587d306c2 0xf9401f40979372)) (q (w 0x1740708134807f 0x29c2fd80ab014a 0x1c8402e85d10fe6 0x1f22069c78d0f86) (w 0x34e06987770a32 0x14643bb80c91691 0x17442fd80d30f92 0x10f421489f281a7))) (q (q (w 0x13d42bc840507ea 0x1f1c37a838f0f92 0x34c00f803d0dae 0x27ca069c7c30f1a) (w 0x9ea09ac1290e1e 0x15d43e441cd872a 0x20e403a872d026a 0x101c15086390b26)) (q (w 0x39c06186d70dea 0x1d7c02e8189003e 0x1f2c2d784450082 0x18e437a413581a6) (w 0x1f2c09a80a104f7 0x1043af818901a6 0x9ec3af40d3888a 0x11140c480a1015a))))) (q (q (q (q (w 0xd841a0819a826b 0x238c3a683ab0276 0x189432281c31372 0x20e401a80d30426) (w 0x1b5c31c85930f8e 0x1f0c20380410ebe 0x7c17184450312 0x7e37a87cb026a)) (q (w 0xf43128645012d 0xb8c3e1878d01a6 0x287431f4035803e 0x1f2201ec441060a) (w 0xf404bc7c10a2a 0x7c33a86450fa6 0x1e344dc83610f86 0xd4069862511c6))) (q (q (w 0xd6c25c401f85c6 0x2b7c5a6403583c6 0x119201ec28b055a 0x1b72069c4c102ca) (w 0x2cfa09ac49d07ce 0x21420e1c75708de 0x2cfa0f1c81b102e 0x100421b827d06de)) (q (w 0xf6213dc39d079e 0x1044294427d8386 0x1d74435876f04f6 0x1d5c36686eb04fa) (w 0x70a13dc519004a 0x117a0e1c73b0a32 0x1d5c3b785290822 0x941e785190a26)))) (q (q (q (w 0x19bc13d87690af2 0x8842fa40258eca 0x9601281c284f7 0x1d7a0e1c7210bb1) (w 0x179a012c0250a2e 0x104c2e9427d80da 0x13242988809039e 0xa6e15785948503)) (q (w 0x10da0c3c045030d 0x943b542af8802 0xc162138be2804b 0xd6e1f9840313e5) (w 0x1eb21a2c345068d 0x11b42544347803e 0x8bc15a85a286df 0x40450b42b58a72))) (q (q (w 0xf7a080c0790242 0xfe44954395870a 0xdb427189ec87b3 0x20242b082cb123e) (w 0x23b441786070d72 0x22ca1efc5e510da 0x1efa1f9c8ed0836 0x11bc3e743f9884a)) (q (w 0x106e12780248807 0x2fa118c2310969 0xf8205cc0b90166 0xa3452943e1883e) (w 0x1140218266884f 0x117e05687b08087 0xfaa232c8b70755 0x247a1f5c23f0146)))))) (q (q (q (q (q (w 0x8d413844b58a12 0x12e614985da84e3 0xa4428785071125 0x12d625a823e8983) (w 0x44a26cc6350de5 0xc0c31f44e391f6 0x2bc543837d0a5b 0x124c12980f900ba)) (q (w 0xe4c1a883e507ce 0x33c119802b09ee 0x2322057c49306a2 0x101c21f40cf8452) (w 0x93e05a824e86a3 0x3e412d823104bd 0x64c250453984a6 0x1a2c34381ab0412))) (q (q (w 0xf541a4836d0bc6 0x270c2a189330ac2 0xfcc35c86c71342 0x8a412980f90a62) (w 0xa5433841938522 0x8f40d5c25301f2 0x14ec15881928413 0xfce17187428327)) (q (w 0xafe03c82bf0241 0xafc04d88fb0f4d 0xa222c5c0b101de 0x2f5c13a459393ca) (w 0x206c417881d04b6 0x3e416586050c0e 0x9d6158853104a6 0x169c2fd88770475)))) (q (q (q (w 0x78c32886050d5a 0xe4c15880cd14a2 0x167643b85388477 0x164e4a4828b0b25) (w 0x1c5213ac21304e9 0x2c1c1fa85a18016 0xd1c3df45d1880a 0x168600785a0868f)) (q (w 0xb36406897f059a 0xe42224c4930891 0xc42b810d00ce 0xdb61b687288ba7) (w 0xf9c174893f1259 0x1126171844885d3 0x96c29c849b16e1 0xbc617888728937))) (q (q (w 0x206c57a80e104b9 0x24842e585c910da 0x2bd229cc05d0452 0x1c7c54545e78ab2) (w 0x180c3a245f18a62 0x1642f345f58e86 0x82412e46178152 0x82611485fb11da)) (q (w 0x73a2f3c05d0bcd 0x23b41ef86070d72 0x20541f383e510da 0x14c4148825301f2) (w 0x1a7c52943df8562 0x14cc1e146258a86 0xe6c07680988787 0xc4c09b80370c66))))) (q (q (q (q (w 0x175c2ec834d0b6a 0x58440b825301f2 0x8a4066881b04ba 0x18941e185e4806f) (w 0x94c07c84c114a6 0x4a420e85a08133 0x14e2076c80d0872 0x18ac1ea85470356)) (q (w 0x3441e2858305fa 0x112c16f85050a16 0x19d435c82d10d1a 0x4e405182090ca2) (w 0x3e424985e70c2e 0x346066822904a6 0x6ae14a8bdf0a85 0xde11484d7006d))) (q (q (w 0xc62104c26f0049 0x97627384eb0682 0x632137c40110e9 0x6361088497027a) (w 0xa6a168c9df1189 0x10ac333429b8556 0x9ec01042df8822 0x1b1c34087ee84f7)) (q (w 0x17b42ca81d08627 0x7fc0b783f305ca 0xa3414a891706f2 0x17d41c984f7015a) (w 0x8a43a587431076 0x7463a28301019a 0xc662498499002d 0x4fe175813f14dd)))) (q (q (q (w 0x39a016c02d0049 0x70a054c05b0152 0x2a5a0e1c16f02e2 0x12fc11781c30bde) (w 0x5bc590814104b6 0xf1432885fb04a2 0xd3606683010726 0x1d0c1a68513040d)) (q (w 0x1d4428a83cf0e92 0x1d3c3a5873f0c0a 0xd3c012439b84a6 0xf0e05d8024869f) (w 0x2b5c03689eb1729 0x135404d8a9f0b7a 0x1b2c374838f0856 0x1d2438481d1004a))) (q (q (w 0x1d442b41d18a2a 0x138408f81230e0e 0x2ee05d84e28897 0x21bc0378a171179) (w 0x15dc54e85bd1536 0x125e2e08719071e 0x692260c5750f71 0x14541e841a58716)) (q (w 0x1edc20882c30f62 0x10ac21287bd0f5a 0x125c2e084c10876 0x135e47f81a4892f) (w 0x10c62e084970862 0x107c0d284c106a1 0x135c21b41a58862 0x6962e08431034a))))))) (q (q (q (q (q (q (w 0x10c632286b911c1 0x9214ec29d0049 0x92401241498292 0x93612680248493) (w 0x920a9c1530049 0x9ac012424b8496 0x30611a80c084d7 0x9205bc0b70049)) (q (w 0x2d401240b18162 0x9161228024816b 0x9205ec0bd0049 0xa5c012414d829a) (w 0x53e0a78024852f 0x9da0aac1550049 0x8d40ac4277846a 0xa86150802482b3))) (q (q (w 0x9214fc29f0049 0x25bc012449791f6 0xa6614c80248983 0x9226bc9910049) (w 0x27c01244e39366 0xd661ac8024813f 0x92275c7970049 0x2864012450b8d4a)) (q (w 0x151e44880248a73 0x922cac8f30049 0x1eac01245b594ce 0x17d659e80248bcf) (w 0x9204dc09b0049 0x2edc01246179186 0x98613080248c67 0x9231ac87d0049)))) (q (q (q (w 0x8d41524639958e 0x18fe4328024854b 0x92245c2350915 0x20e401244a98952) (w 0x9ce13980248c8b 0x9211ac2350929 0x1c6c012449590d2 0x93e12780248ccf)) (q (w 0x921b7c36f0049 0x26c4012458b8b16 0x9605d80248cdf 0x2ee3dc85150f61) (w 0x2022338c0c91695 0xdb6298856106da 0x1172339c1330485 0x19d625385030696))) (q (q (w 0x1afc44587eb144d 0x4fc20383570be6 0x1e343e180ad05c6 0xb440b784410452) (w 0xd42168c2b10dea 0xb443d683cf0106 0x137c222818d0dea 0x20e3da87cb097a)) (q (w 0x10441bd885d1469 0x124425e8439087e 0xffc15883cf0a9a 0xb463e487b50f96) (w 0x22244408a3302e9 0xa1c40a85e50bda 0x141428385370aa2 0x7341924175815a))))) (q (q (q (q (w 0x289c00a83ab074e 0x222c42c8157091e 0x17ec4768849114e 0x1afc360816902e2) (w 0x5d441085270d8e 0x1bd42038ba903ce 0xb443d680ad033a 0x1e3438e87c30106)) (q (w 0x1f2c15884bd0452 0x1f2c3e485750f6a 0xac3e040158f6a 0x255404d41578176) (w 0xa5c20d4175892e 0x7cc0fe808c833b 0xa2c25c41cd892e 0xa2402b858883cf))) (q (q (w 0xa5409e862880af 0x10741fa88ae83e7 0x21b440e84b483fb 0xc9607780be85a3) (w 0x15921a8c02b09ed 0xf0c32743a78266 0xd2425043ab8542 0x10761488545123e)) (q (w 0x20bc41089e90071 0x834108837d06fe 0x19dc2be88130cd6 0xe625e844105c6) (w 0x17dc293867d1651 0x83615888c5097a 0x2ed2247c16910e1 0x34c350429b8536)))) (q (q (q (w 0x8fc09981370a1a 0xccc14c44b58486 0x100437443338a96 0x141e2b88a688973) (w 0x285a0aac1550835 0x102c508454b80de 0x154628b87508817 0x23522b2c67903b5)) (q (w 0x14c447686590d72 0xecc1e186e88bdb 0x18a63a883cf0972 0x1ad434b893509c9) (w 0x105415981f10a86 0x25444fa85610c22 0xf3c2a887450e7e 0x14543a484bd0a62))) (q (q (w 0x8fa327c4b90ea2 0x19ec0ed850d138e 0x17b425c864f0d82 0x1cfc3a584bd0c52) (w 0x15443a285150e92 0x10e2314c751079e 0x12e43a88579079e 0x19ba25cc6290e9e)) (q (w 0x1ba414886298802 0x12e63a883cf0972 0x12e43aa886b0dd1 0x15d444344b98ea2) (w 0x1d441e784b90032 0x145416f87488973 0x12e42a887450ea2 0xdcc1bb84f885bf)))))) (q (q (q (q (q (w 0x11e4252883d06d2 0xb7c3a785730972 0x15443a2802f0ea2 0x1044294875485bf) (w 0x15443a2873d0972 0x12e421582df0ea6 0x1d1216fc7510a32 0x81a1b4c2c30aa2)) (q (w 0x74c27343738a4a 0x8f61478211047a 0x84427381d50595 0x1d141c9880483ab) (w 0x1d0c32587510a2e 0x1464103428f85be 0x1d141a888090ea2 0x81e2ab82df0e86))) (q (q (w 0x1d4c404855706e5 0x2dcc14786c1040e 0x20ea103c3690e9e 0x1d52147c2df0a3a) (w 0x1b2a1b4c2070a3a 0x1cf40e8839b01da 0xc041e088170a32 0x1d141c987510ade)) (q (w 0x1d54147875306d2 0x3b616f8743040e 0x3b43a485150ea1 0x19c05b811281db) (w 0xa3e1be84e4840f 0x294440b839b0871 0xc0428c873d03a2 0xd4407684110ade)))) (q (q (q (w 0x1d243a187450726 0xb7c2a887510a2a 0x2b44362828083a3 0x192445f86050d5a) (w 0x49c56681e3097a 0x14c415883930602 0x1d0c39f80cd06a2 0x1cf428a874905be)) (q (w 0x1d543a884450a32 0x3b42a8874503a2 0x1284053834c81db 0x2f4c299896b15b2) (w 0x212440e83a305ba 0x194432486870c1a 0x2a5c52880a50e42 0x1cf421783010726))) (q (q (w 0x1cfc3a587450a32 0xfd45ca835f088a 0x1d4428a8749080a 0xf8c37484070ea6) (w 0x3b616f874301da 0x7461d289c90385 0x3b63a8851701d9 0x1dcc052882d16d9)) (q (w 0x19f411983a30642 0x192432688490c42 0xc04220839306a2 0xa0452883268503) (w 0x1cfc3a583f30602 0x1d4428a87490726 0x15443a282df0e86 0xd8a076c0ed0e8e))))) (q (q (q (q (w 0x28e43e442818852 0x1aa428a8b8a85bf 0xd365c287d0864f 0x94c07c80570bb1) (w 0x1b540d286f280af 0xac442d41a58056 0x110c39584d886c7 0x179c38043698412)) (q (w 0xda61b4883f06d2 0xdce1b48575107d 0x15d41b983ab0e01 0x110a1b4c3690aee) (w 0xa8438084d90412 0xffc092436986d2 0x29542fd831286e7 0xffc3fc82370562))) (q (q (w 0x15ac02684d4846f 0x104452f43138aee 0x17e445f83c70dbe 0x2ea4189880114aa) (w 0xc0438082370aee 0x1cc410287e3019a 0x1f2211bc3ff06e6 0xffc11b8125824a)) (q (w 0x20c186423786d2 0x14540ab85750f8e 0x27ca041c1a5107e 0x297c2ee8a9d083e) (w 0x289c13c86d7175e 0xd5c2f98a251116 0x1c743e1825301f2 0xbc409e8441027e)))) (q (q (q (w 0x4f6056822905c6 0x4f409fc4070de9 0x11fc0d287ad06c6 0x14542ba81570106) (w 0xda411b8867107e 0xffc01781248107 0x14542378156805f 0x3b4017883f068e)) (q (w 0x49c161402f8106 0x1e8a092c0cd097a 0x26fc24b8617005a 0x49e1348bc90e62) (w 0x49c5f880b70ccd 0x18402f87a2824f 0x20bc03f413d81da 0x151203fc4bd1112))) (q (q (w 0x18cc07641a5923a 0x9e629986a6846f 0x4dc25a859715cd 0x90c286822b045a) (w 0xac3e6422b847e 0x1fc2e4422d8f7a 0x72c18b886685e3 0x38e07185c68397)) (q (w 0x123c2e48b290aa6 0x1f043e384bd00fe 0xc4e0c482b10a2a 0x260a18bc479005d) (w 0xd6c0e583830666 0xbc2528ab107fe 0xc5c2b9871d0562 0x72e42d85150f82)))))))) (q (q (q (q (q (q (q (w 0x20c252855b0dad 0x15cc18b81cb01da 0xc4c18640838c46 0x20c28a87c102d2) (w 0x72e28c877701da 0xc4e1ac814f0491 0x20c18982a10de9 0x15820e5c1cb0412)) (q (w 0x15d40e5431390ba 0x1f3400a8622862f 0x1f0404187c70a26 0x2dca00ac3170a2a) (w 0x6a40764083827e 0x53e0a780ec827f 0x21b440e81a514a5 0x6a63518326834b))) (q (q (w 0x48c08f80750899 0x3ec1c58052862f 0x114270811b0016 0x11603a83e104ca) (w 0x42a07dc01f0f7d 0x42e03384c1022a 0xe141c585d10ba5 0x2dc033802110f2)) (q (w 0x142c044402180f2 0x49c05b84d700ce 0x14641f08bf1171a 0x42a08dc2bd00f2) (w 0x14645f8410b816e 0x1cc2085c4970216 0x46c08582658a32 0x46e28c86de8217)))) (q (q (q (w 0x1bc029410b8216 0xae427480430686 0xe3c398807504fa 0x285c03786a880a7) (w 0x1384093818507c2 0x14c1c7852304ce 0x54c30b87a28667 0x54e15e82b9092e)) (q (w 0xcce39880530666 0x1e8a0a9c73102a5 0x614523887b0042 0x54c2918267024e) (w 0x92a010c3330c8a 0x99c0218045039a 0x24940ad82488087 0xae424b859501fa))) (q (q (w 0x1cb45c68043057a 0x1cc4010800300ea 0xe085811b0a32 0x2fda010c44309b1) (w 0xca420b40038006 0xc13587008087 0x20fc1e18bb2808b 0x6d420385250dbe)) (q (w 0x3f6022800304d6 0x298c2d084ad0811 0x20fc1e183d91302 0xae406c84070542) (w 0x42c1d5883e8217 0x43c01483248217 0xa8432284950836 0x1494085411b880e))))) (q (q (q (q (w 0x9ac07e85f50236 0x9ac39880450006 0x1b408640fd8006 0xce404280b7091a) (w 0x27c06e83f501e6 0xc40884085884a 0x88413e89eb022e 0xaf415c849700da)) (q (w 0x285c0e240dd871e 0xd0c13e828500de 0x1e8c5f8831700ea 0x42e06e838f040e) (w 0x1e443c806f0685 0x4061c784970202 0x1ec5f8884704f5 0x1014018834309c2))) (q (q (w 0x2c40874117871e 0x40408b810b01de 0x47206ec6df01ba 0x372080c12104c6) (w 0x1cc4022800304d6 0x1f5a06ec00304d6 0x1fe43ff87e30316 0x148c1db82d91002)) (q (w 0x3b421d85bd0822 0x11420082810786 0x9ac28f80fd0af6 0x42e06e800304d2) (w 0x3cc20f80750201 0xe2c2e985a1017e 0xf0c3fb82810216 0x3742bd80450802)))) (q (q (q (w 0x147c07e800304d6 0x40403a80848217 0x9ac079841f151e 0xe2c34783d0810b) (w 0x174404285a1101a 0x106a042c1b704d6 0xf44045848d03ae 0x10f4082810301fe)) (q (w 0x1ec14083850202 0x6dc02280850852 0x3f406e851f0af6 0x1b7c085800304d6) (w 0x782001c00304d6 0x14543d140458682 0xb5c076846f0e4a 0x11fc27c40858ca6))) (q (q (w 0x14542bc84dd010a 0x184c16b81bb017e 0xd2c196865b0f46 0xb5c132855706aa) (w 0xd4c32e866481bb 0xb5c06e8739017e 0x3f630e85b881bb 0x82206ec0dd05ed)) (q (w 0x14c405080850c4a 0x12441d9865b025a 0x2a1439b85190c62 0x278405f86b108f2) (w 0xa9c06e82d70c26 0x21616b8731079e 0x21439c85130f45 0x1e9417a408585ae)))))) (q (q (q (q (q (w 0x21439880bf08f2 0x21604282f905ae 0x1994212884d0021 0x18bc1a88653017e) (w 0x3fe28b873081bb 0x1cc428c802f0cb5 0x18c4042878b01fe 0xce41e786a881ff)) (q (w 0x40607f832f066a 0x21408085550761 0x3fe07f83350c62 0x1d8a080c5710609) (w 0x145c0104103865a 0x4164bd83508043 0x17fa085c00504f5 0x132c0c84117890a))) (q (q (w 0x486243868a8237 0xd4203ec07d0729 0x342c5412783d2 0x54e14882d0825b) (w 0x7ea039c29100e5 0x204101415b8a62 0x19dc29e82388103 0x3b40008441171e)) (q (w 0x193433e8621154e 0x2e841bc8445069a 0xe4c56686491022 0x3b2000c2e306a2) (w 0x874076419188fe 0x6de10f80ec836b 0x3b20a4c14901d9 0x11ec07641bb88fa)))) (q (q (q (w 0x75e23880ec839b 0x3b20f4c47501d9 0x88c07641fb84da 0x86610c80ec8407) (w 0x3b210bc21701d9 0x17c076406180c2 0x5360a680ec80bf 0x3b210ec26901d9)) (q (w 0x5ec076417982f2 0x5f60be80ec82f7 0x3b20c1c18301d9 0x544076414b8296) (w 0x6660cc80ec82a3 0x3b20bfc17f01d9 0x68407642098412 0x67e0cf80ec8343))) (q (q (w 0x612076c1a301d9 0x6240ac41858312 0x18e0c4806282b3 0x9c20d1c18904ed) (w 0x37431841898312 0x53c22c40dd81fe 0x87e0e6845881ff 0x42111c1cd01fd)) (q (w 0x463d180850f52 0x145433083010c05 0x18bc14886130ca6 0x1e8c38680dd0022) (w 0x37606680008023 0x88c28c862d0cb6 0x4404280bf100e 0x14ba042c5150cc2))))) (q (q (q (q (w 0x15e423781910412 0x198400880bf079e 0x1c34042862f0a2a 0x1c2c33240118f46) (w 0x194c1e680bf0af2 0x266a008c7a30022 0x8e603380858406 0x1a40da8061011d)) (q (w 0x98e1df87ec80d3 0x6de0db82190389 0x86625382ef08b9 0x1c02132c0c31295) (w 0xbbc1ae826980de 0x9b61c583cf07fa 0x65c0b5801d0819 0x192c2e68a6d1292))) (q (q (w 0x9c62dc805d0602 0x1fe43f1899717f1 0x9c6453827084ef 0x84c138869504ed) (w 0x9b424884a70ff2 0x1e0c3d08445073a 0x1e4c3e487e308de 0x1b7c1e783fd05de)) (q (w 0x73422a426d879e 0x9b4198832d094e 0xf3c13486de84ef 0x9ee5c686de84d3) (w 0xbbc13d826906b9 0x9a619883cf07fa 0x13a213ec4bf051d 0xa163c184110186)))) (q (q (q (w 0x18ac30a837d002d 0x16c02a882d0582 0xa1c1e18112802f 0x1560f085490da2) (w 0xe7400b832306fa 0x15202dc7a10fda 0x1e843f6839d04fa 0x229c536805a80ab)) (q (w 0x1543488695102e 0xb8441940558602 0x39c06180cd0f06 0x171430782550036) (w 0x9f419085e30c56 0x229c34b8a6d002e 0x1acc35a85af102e 0xe7402a86b90d5a))) (q (q (w 0xc043d087310fda 0x20141428acc802f 0x6e180873114a2 0x9402ac2171429) (w 0x6c324881d123e 0x1b7c00b85330732 0x1c5c25887ff0e02 0x9ec1348491095a)) (q (w 0x1cc42228331067a 0x1fe413687c90fc6 0xbbc3c983cf04ee 0xd940f0401787fa) (w 0x1ae410885330da2 0xa4404c86250d2e 0x11dc12085eb11da 0x1f243f6839d0452))))))) (q (q (q (q (w 0x1ffc0bb87f90f42 0x116424884ad0262 0xcb40eb845501fe 0xcc408182ef067a) (w 0x9629180168037 0xd740ee802902b1 0x109c01b402988b6 0x11cc2d485a710da)) (q (w 0x191c01482350142 0x1ffc01287830e02 0x40c3e487ed040a 0x1e4c00b801b0662) (w 0x5e1e783fd05de 0x5c1db83c30e01 0x5e1fe82ef079e 0x6e1c484a70051))) (q (q (w 0x652011c02300c5 0x42012c21305e2 0x48c07780f10ace 0xdfc3994029823e) (w 0x12f418d8996806f 0x26614680e880b7 0x83c4f780a704b1 0x176c1da8b1a81d3)) (q (w 0x1b0c0ef89f5163a 0x222433e88bf0d22 0xc040c0818d0cfe 0x40e1618415097a) (w 0x6d4036805f1435 0x44e3fb84e90022 0x47e15984cb1351 0x2cca091c5590485)))) (q (q (q (w 0x566065830b122a 0x16602c81370255 0x2a12095c1690419 0x420c0c1cd029e) (w 0x1e007800b000e 0xdd4003400b8706 0x7042148006801f 0x1b40da81e4831b)) (q (w 0x524124414b8296 0xcaa0cac21d053e 0x53420d409d813a 0x27c06d86450022) (w 0x19c030808883bb 0x5142dd86848113 0x77e11386f8828b 0x1dc2d041e58fca))) (w 0x1de3ac808d00de 0x1dc1c583850b41 0xef 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,463926292795531286),(1,1499188),(3,14631420108),(5,132505782591692),(7,9445818453110751404238),(8,9798992004),(9,1333091880732368901),(10,139104932773974),(11,125908645748941),(12,16913473660),(13,72846230231471797867814953),(15,963825851366547497),(16,139104932528284),(17,81922811281449),(18,38387564200829983886983176),(20,67102393526068135712702596),(21,16979255381),(22,103366442131508),(23,139103523487799),(24,136354274590877),(25,59243416400319521383055493),(26,138554371768461),(27,2515298598248603967193475201908780),(28,2576145826757548943048334918565950),(30,572025879401029680),(31,309518863655422903468123865154),(32,55531041890345),(33,1576312102153994317),(34,32039965719555534494482498),(36,47834460512309),(37,4686036006804967432279),(38,140204377366732),(39,7305658333200229924999),(41,614091104055406461936395755655),(42,936844939492425768),(43,49183585923077543432724233529443106820),(44,2213848006016427524101),(45,500916748117353100192785007846526124687404),(47,79723788034088),(48,79723788017704),(49,75325540171817),(52,936843839980740648),(53,71334740884036637108084869),(56,71334740861516989099909253),(57,38388006967723750129573908),(59,72543592750013743658762375),(62,932341339865022599),(63,15237582624166085378086),(64,628946083992652248634367795335),(65,1139543212245565526),(66,1085447234185658408),(67,932341889620869256),(68,7674552679528794202152),(72,136903425769556),(73,1044961021859758229),(74,155037179535383),(75,14362132566),(76,1387177408666705940),(77,9408623198495906701364),(78,279806488733480985624857493553),(79,118208037281844),(83,1819512527802261548),(84,153935184838661),(87,170159960956095201840677674187821268000809),(88,86321663205428),(90,117107988783156),(91,86321663090740),(92,1080981019094589574),(93,14227914836),(94,117107988668468),(95,131951194325124),(96,954845044417790005),(103,1387177408398270484),(104,309519165886913837020203098153),(105,13208377720165357707305),(107,136353871487108),(110,463926292795531319),(113,1616862092596797449),(116,122112945239815046927032358),(118,8560081975006121230376),(124,1491011),(125,1026938368556703785),(126,1873554075673985065),(127,1044961020785098792),(128,140203907580111),(129,2576145826152975343761680962592772),(130,1878068120661958733),(131,572019280922140680),(132,1148554259186983069),(133,8892267494514810273925),(137,4503222349781740105710178051063848),(138,5792975780109901430917),(139,33853944789819433645621292),(141,4686022490508392587311),(143,1720444885033345071),(144,277332120254960645426268094510),(145,2213847999418082689032),(146,572019281995948087),(147,572004987136761911),(148,140752254075087),(149,4685981958108659228713),(150,9408839363030676545588),(151,120960776265873),(154,4612235513112969232461),(158,1116972981668618280),(159,8560118009300698333224),(160,33249260460539738191224854),(161,10773348927599370633253),(162,13466573557962650198020),(163,732948758531360015135107252228),(164,95118829191208),(165,71335072812820728521039912),(166,90718635196456),(167,125905154768936),(168,125905155432488),(169,1878069771338424340),(170,1031427680371900468),(171,1139537163924963430),(172,3800421137434477232135),(173,14094753694022233456687),(174,140754468643004),(185,262460819745340580137078677510),(186,631415917375819351915316256820),(187,16644890678),(188,100617059360808),(189,96218475716648),(190,127005338427432),(191,100616522227752),(192,1139543212244238376),(193,127004801294376),(194,1035923583015108649),(195,1035927981531652233),(196,101717039816745),(197,38388006967746293205286953),(198,1153044114650603724),(199,125905088127045),(200,136905372803112),(201,38388006963242140734758953),(202,1139511322648936488),(204,101716033871912),(205,32039670540121858879045636),(206,842263300809064500),(207,6789194543930004275240),(208,8560118009300832780328),(209,136351857418281),(210,1032507282617142331669230313525),(211,1067474069576982676),(212,8449590689239293083750),(213,114859316620756203868667949),(216,1153057858814394453),(217,1769972931565568044),(218,97318390079528),(219,1085469776657268776),(220,38388006967745190941876272),(221,136904835899432),(223,314473646385412919117069566022),(224,140752186966229),(225,2150190459327278751542655389589525),(226,102266259734690),(228,9408956501705730130095),(229,9445872513348574822452),(230,132506789388328),(231,14020966716627682312237),(232,34714455183451492334000953552023570889049138061318),(234,13578244852260778000429),(235,128108608659496),(236,633901471333153050184327495884),(237,13208440776058034995287),(238,72543482123592497331863592),(239,16980426854),(240,32039965719555534293139522),(241,15237402456538739040278),(242,15436054630),(243,1842040974185308206),(244,132506789404712),(245,9150409305613543809165),(248,309519165997544756919495245870),(249,4612194981816908029997),(250,9371945888629166096526),(251,936862533826240647),(252,537330359618613449152261136518),(253,136901614297128),(254,1148550410828750993),(255,1932092074602184724),(256,1657386792661942313),(257,132503030603816),(258,139103723774005),(259,8117414155483543019572),(260,136901613223976),(267,97318524297256),(268,8892375604549931081892),(269,72846488539946319787450513),(270,101717106917416),(271,1085493417432350760),(273,1085493417431433256),(274,139649050722388),(275,139103657238630),(277,487335527000796358573901588477979444715540),(278,1144053407936053374),(280,262463237633895815541051154436),(281,1531279404482338836),(283,1031427681042202664),(284,8892037788393221955624),(285,314474552821451150514035548201),(286,111232539107862523746336813),(290,103916265185332),(291,1333122118241820708),(292,103366442385460),(293,103366442254388),(294,101166076821556),(295,959370085729984564),(296,463918595073040422),(302,61146779985817524549330004855967055916),(304,8560320691076481712180),(305,876646),(306,15237690708907875033158),(309,136901614297140),(311,118761551274131),(312,1042376646607885942259720781865),(313,1031441425005322292),(314,2576175538829058658270327574175766),(316,1711436583985127484),(318,1657386792527913039),(319,126941712344346214680379418),(320,140752254001297),(321,1153057858814345420),(324,2150098843603716459575852614696964),(331,103916399468596),(332,1139514621251829812),(333,262473513798528459466831339524),(334,103915459944500),(336,139100905775156),(338,76170443977819527712964661),(343,999917878827942045),(346,15385156547615750807578),(348,105015642783906),(349,140200551743650),(351,1148539962515472529),(352,1842008532686258180),(353,572019281996005463),(354,16644890750),(358,77380107883402327472971921),(361,564567156693232331873968038020),(367,12618689956779578343446),(371,197369115754501),(372,37783433377473435775156301),(374,11953940565911115702276),(378,116561924366468),(379,125358017388676),(388,4685864854623078506549),(390,136903559987286),(391,999885439006564494),(393,38387896287285699708321854),(396,812186593374793230411278975046),(403,119860593524838),(405,15053020595190753755202),(411,38388006967749042118574128),(413,9335034404227326812244),(415,13208440776058034905139),(417,16644825292),(418,1711436586065436741),(419,1026938377012428841),(423,118211795460148),(424,8322211925),(437,572019280922140720),(438,7748194943147759566609713067475006),(439,1085494519158644788),(440,128452427041132916653998094),(442,1153054010255253709),(448,277323052425806763173653561348),(464,1771072098453525004296),(466,102762605791365006471888902),(467,10920963413135516311560),(468,1044962114592628775),(470,1085497268072390820),(478,2287643989510520619030),(481,117108525670452),(484,990909028627619987),(489,812187196989031196101783388166),(491,6896281737245057883437319374520340),(492,986405429000249492),(494,13208332683068834242601),(495,314474552821509701708244508725),(496,1794205),(501,6247229765882061438279230744231942),(502,1139532766214004893),(503,139104395952333),(504,136354274648270),(507,3800421139084550152214),(508,125359291662422),(509,139102919516317),(513,8486529149602854527017),(517,7859236316688510255249),(519,1153060608197370013),(526,940944446718709459339522252844),(528,140202431127709),(534,4685936919365754150934),(535,56630687752199),(536,15938549880221713530900),(537,262470492369526738817313333252),(538,180325276221445),(545,139104932765880),(547,572019281995980887),(548,4686036006804833140821),(549,72543740504128461177274513),(551,4612077878327904739348),(552,1139529467276009619),(559,1035944469373296661),(561,1860047126156468231),(562,1481734860644581396),(563,463918595073040425),(567,56630687752233),(576,4686036006804967432262),(577,202865264607273),(581,1878101107352944693),(583,4686022494356817502249),(587,851275997957562420),(589,517280707840244136899670424706059063181316),(592,13429734148748914294828),(593,1481746407194722384),(596,1085495068914458676),(597,3210012724991399206932),(601,1135039063399366828),(603,1135039063399170220),(611,140754468700333),(614,140204444451032),(618,1153061708514443439),(621,3800421139085556785172),(622,1144045712428351662),(625,1139529467276009524),(628,67102135271651103778979985),(629,1032498819066385770107799896116),(631,508967236401676329),(632,16710942774),(634,1121528813132120209),(635,2064508),(637,115154353777909426801123369),(639,38388006882169101574660118),(643,140203907473598),(648,1153054010523713743),(659,38387896273771049448300582),(660,572025878461734967),(661,4686036006804967055401),(662,2150158273491421307821162794336277),(668,7859141733400089698356),(675,140754468184116),(677,8892267504962184126609),(679,15384967400829514850324),(686,1035890043883544624),(689,7748194942240954539450896461873196),(690,15348263088608342982743),(692,3726634162789846163476),(702,38387564223370526038982704),(703,16710983734),(704,1769950940997263366),(705,1787965337157812228),(706,4612100396326377136148),(707,129659803073003585993244677),(708,1823994134176776196),(710,1878069770868924493),(711,15385147558008749203476),(712,1878056576125411364),(713,402915093772010781875689143081213387677714),(716,124826092160020613624643610),(717,4685981958111276490793),(718,6288240255593688089911211581579286),(719,3318029),(721,126035017979635242799349786),(722,76171182140351089174880404),(726,3514649),(727,3547417),(728,3186971),(729,3219739),(730,1139543212245098548),(731,3350811),(732,1477237308465381417),(733,3252517),(734,140752186900637),(735,3350821),(736,16980353108),(737,3252519),(743,3481897),(744,131956228079773),(745,594277717488728213050742702213),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,1842030525603495980),(753,14942340130748496445506),(756,68725651447861),(758,51344007512731205387563696612996251701),(759,2535563671855448907461402672087084),(760,4686036005152478371862),(765,3547447),(766,1085481871150817416),(768,1387141674135879699),(769,3210116313280722427957),(774,3547457),(776,14093884491596093415511),(783,999919526551462030),(784,3481929),(785,136903559659574),(787,3318111),(788,118761551274036),(789,14610298737421724516418),(794,1139527816062410804),(795,33853834064321745236099138),(796,1139538264442904628),(798,125358352932996),(799,959370087072161844),(801,67102135280663800927461526),(805,3449175),(810,1842008535035191302),(811,841831266642862133021472489478),(817,139654687866934),(820,15385147569556507369540),(822,3121495),(824,1261038134985129991),(825,11363464594522804396052),(826,77380144830940816575168676),(829,3449191),(830,3481959),(843,3481969),(844,2576175536713622981926657091674158),(846,3984960646214528458837),(852,136354073264332),(853,563012082606710825),(855,8449599696438547423365),(861,3137877),(868,1139528367697477686),(872,1711436585126035509),(873,37783470270965980770877486),(882,8892402622299001897102),(883,38388006967746290587762729),(887,1720506464261365885),(888,1400667318572466196),(894,38388006967746290587762736),(899,999917878290653329),(904,122060489269405),(905,14021056788619625930829),(913,180326148710470),(915,32947139713126520442175554),(916,32040039506532928642973762),(918,120407060562062),(919,15053034108739421585474),(922,1261054628465025046),(928,136905304817776),(934,1531279404348096532),(941,9445872508401713086677),(944,3394592769463074234388),(947,13245334270803194994789),(952,8892253978219175354504),(953,13209345994085242626116),(959,1878056575655444533),(967,68625127698899583332016240310006505542),(972,120960709206224),(973,1787965339640979460),(975,1153060604506030237),(980,136903493451933),(986,4686036006804967055413),(994,118211795878045),(1001,1531292599561445461),(1007,1540300898462031959),(1017,1333121018059104264),(1019,117110270566547),(1026,1540287703718486098),(1029,9371981886633818906665),(1031,38388006967746293205008432),(1032,3416421),(1035,3383639),(1036,1715930838569099349),(1037,3383607),(1038,3416445),(1039,986407079945412756),(1040,14093884496544566927422),(1042,1261054626384470024),(1044,940944446718709459339522572364),(1045,1396149973036736534),(1046,218257487446025),(1047,3383679),(1048,1031443076219510932),(1051,38388006967750141026107440),(1054,1153060609002873052),(1055,139104865665236),(1057,180325276237845),(1058,3210116313280856645670),(1060,3416405),(1061,3449173),(1062,1139543211775336593),(1063,1544804499364626526),(1065,139104932765884),(1066,3137857),(1069,16711139414),(1071,138551150108828),(1072,1711436584253612092),(1073,262470492037476332793191841836),(1075,1139536064413335652),(1077,140204444393629),(1078,3416373),(1083,1261054627659563013),(1087,16711385214),(1089,139104932765844),(1092,3383655),(1093,170428463505427),(1095,38388006967750141495722032),(1098,37783433323425291303231529),(1099,1391681012522254396),(1100,37783433282875301464145940),(1101,3121463),(1102,1396185707164614694),(1103,1139543211305574545),(1106,1724930340168548422),(1107,3449161),(1109,38387896201690914952200230),(1113,1387141674270367780),(1114,11990861078954968186946),(1118,1139514621251829917),(1119,3514711),(1123,1531278304836354068),(1129,1711436586065731629),(1132,180325276237865),(1133,1531279404817883218),(1139,1026920776303419446),(1142,3547445),(1144,1711498158918287452),(1150,15385147558010427047996),(1153,828762948495523990),(1163,26297162157928486757777430),(1167,1711436586065690677),(1170,7674638263315883761806),(1171,13134536697925339521029),(1172,14020088513050473963580),(1177,1720444885033271351),(1185,3800484193329906098217),(1188,162730942472230),(1189,15237506057473788264470),(1191,936845491261546632),(1198,2810153),(1202,1153054010657931471),(1216,76472675441738631538253972),(1218,1035945576267300947),(1219,1080981565830127687),(1221,1612349146651090982),(1227,13577375657532561612848),(1228,999900284628361366),(1229,1085464276951466120),(1232,1711437685778513980),(1233,8781650092566125265041),(1236,1720444885033402430),(1242,1612358493171146819),(1244,1477236208819634217),(1245,1080990362929848399),(1250,14020097521898996146236),(1252,208915598639163),(1254,999917878492373149),(1256,115465033918169381509677135),(1262,107606942186589563183054925),(1274,210015244632123),(1275,1878047778421571637),(1285,4685743240939995267094),(1287,1720444885033402462),(1291,1085481871150817420),(1294,1603350193599430733),(1296,572019281995890755),(1297,1720444885033271343),(1298,1396172513025081391),(1299,421967749342159459622661963987299036446724),(1305,1612350795918622799),(1309,14020088513050138288205),(1320,1540278906820018231),(1321,1387141674270367764),(1322,1396185709312139317),(1323,120960776315013),(1325,15385134050509878386741),(1327,1153054010657964177),(1333,77380661380308926557970608),(1334,188023401275411),(1336,140754603065534),(1340,140204713017564),(1341,1720444884832075831),(1347,3210102802482377187336),(1348,1396185707164614678),(1349,1396185707164639254),(1353,140202498285722),(1354,1135039063399170237),(1355,3800443658184346230804),(1356,140754602885328),(1360,923324245609709713),(1364,1612349146651205719),(1373,13577375657530682368048),(1374,15385147558008279416877),(1378,38085074455495893286748226),(1380,136351858475049),(1382,1540287703248683030),(1384,15385147574503101579341),(1387,1153054010657841309),(1390,2576128491667288936085707345477676),(1394,12876304794493026664514),(1397,136901412503606),(1398,16711139382),(1400,16711139430),(1406,1396163717401862197),(1407,14093884498193834369086),(1410,188567720722440),(1411,121509860581523),(1412,1612349146651090995),(1414,1477237308465479748),(1416,1441214007326769193),(1419,1153043564693422237),(1422,1842020080779714564),(1423,14093884498193834369118),(1424,1441220607819104301),(1425,1657386792661942317),(1428,1612356293946564646),(1432,1531274456545263621),(1434,1657386791655301168),(1436,1012738319093439253098075930628),(1441,1711436586065633325),(1449,208915598762037),(1451,9445849980507434696789),(1456,14905446623357811671084),(1457,208915598770235),(1461,125352782102582),(1462,119688268305299409180672066),(1465,139104396026076),(1469,180326282944580),(1471,855785096552431751),(1478,136354073288849),(1492,9445872497402972487837),(1494,792729751416569992),(1497,76472675441733133644497041),(1500,886453927976558133305177079814),(1510,1842018981268070406),(1513,32039855016569794759639046),(1515,14093884496544566591535),(1516,20771337599840442171142088128733569045),(1520,8195039380925048233427537897537589),(1522,1139543211775852751),(1528,136351724003460),(1530,21103644603738430964414112925221240876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1072106c15f1315 0x1ec0034145828a 0x1c1c18a6a841f 0x15c40e6814f0cea) (w 0x14d411785a28423 0x177c2d981b301d6 0x45c0a940eb842a 0x12bc0a541b38132)) (q (w 0x1b44299825c8297 0xa4414d84931252 0x6d404742358556 0x36c027424180da) (w 0x13e188818300be 0x29e20c1c3551529 0xa740aa4255895a 0x9662b6854682ab))) (q (q (w 0x1502009c0131661 0x18405f425d822e 0x73407640bf80be 0x240084269829e) (w 0x232002c00d000a 0x1a004c771041e 0x80c3b88009070e 0x1b415d8028801b)) (q (w 0x115a014c00500ce 0xa8c0a5408d83ae 0x83e0a880ec8297 0x129c50b84dd09f1) (w 0x512136c38d00de 0xdf40f8414585ca 0x9de25e8337106e 0xdf41b384831669)))) (q (q (q (w 0x1a13bc2770e52 0x33a13dc3850716 0x1afc4768a5b073e 0x147440042858d8e) (w 0x1e641fd833a851f 0xf8c14dc6df0f72 0x1c44354429f8a2e 0x10943e283890706)) (q (w 0x1f8a151c5170f72 0xb3436f42a78a42 0xf8c2ab82a30af6 0x145c14f87b90796) (w 0x1a14fc517051e 0x15dc2128ad717ca 0xaae44f86de8547 0x1fe409585250f05))) (q (q (w 0x145c095c2ab054e 0x35c1878010857b 0x1ec04080898112 0x30403481c48103) (w 0x2ecc08880ef01e2 0x1c0378055117a 0x141fd8b8d0102 0x1dc033801080ab)) (q (w 0x1a040c0bf010e 0x2e34040808f00de 0x109402a4081817e 0xaac2ab839d0dbe) (w 0x145c15e83e3053e 0x2262128088810f 0x3c405f82410389 0x1c037811101de))))) (q (q (q (q (w 0x22403c807b117a 0x141fd804f171a 0xaf404380898dbe 0x21e28b83e30556) (w 0xdb2047c05f0021 0xf7c1588441050a 0x1e0c29883e707ca 0x1fb41dd87e30a4a)) (q (w 0xa7c04387ff0f42 0x1a043c5210a2e 0x306080857115ae 0x1c0428b8087051d) (w 0x85c5d640878a2e 0x44625e83128203 0x10d2142c2950ce5 0x264431429f85ca))) (q (q (w 0xe842d4813310da 0xaf602e80ad0e6a 0x4dc29f86010581 0x65c27385ef02c6) (w 0x1a5c14280991292 0x16a42d5886d0b9e 0xf94195805d015a 0x225c529413787ce)) (q (w 0xb94232829e82c7 0x71600281c4853f 0x7e2168c005092d 0x1414c41f9800a) (w 0xb5e00285388533 0x26a15cc0050571 0x14321409b800a 0xb86002879e85b3)))) (q (q (q (w 0x2602178c0051751 0x1427442f9800a 0xaee00282ba860b 0x44a0bac00502e9) (w 0x140db4113800a 0x6de203829a800b 0x109404480550dbd 0x14741ce8701080e)) (q (w 0x1ee202ac701036e 0x14742bd40898bd2 0xf2c20086df059a 0x1c0402a87ff0112) (w 0x3845454055810e 0x23b42928783019e 0x20044d086b90bf6 0x1ffc14880870a3a))) (q (q (w 0x15438082ab010f 0x1474095880080ab 0x145c04380550e02 0x28cc36986d080ab) (w 0x17cc33c86b9144a 0x58c2c788ed0a0a 0x21e1488229019e 0x8aa095c5e90f61)) (q (w 0x1ae409989b511da 0x163c2a288990cf2 0x117c03941338a62 0x4fa039c2b10f6a) (w 0x1de209fc1a1030e 0x1f92020c7750082 0x2a820b1c77b0326 0x20435480b301de)))))) (q (q (q (q (q (w 0x2224106878e8103 0x1c8a059c301097a 0x3be1a483410946 0x1cd415e84c5026d) (w 0x6fa09bc3e507ce 0xfa20c3c307082a 0x3bc1ea841515ca 0x1fb43d083010586)) (q (w 0x1f8c25e87c906a2 0x1543e487ff040a 0x2d5c0f041a19002 0xb0c077841107aa) (w 0x1e843f184bd0602 0x1543e483e30fda 0x17ec52a817681df 0xd2448f81b78d72))) (q (q (w 0x1fb43d083d503c2 0x1543e488010a62 0x20042948176837f 0x3bc02a87c9037e) (w 0x20040d0853b0af6 0x15ec1f181b10ff2 0x1fe40d080550a76 0x143c46c83ea81df)) (q (w 0xdc41e383c10076 0x1f243d082fd06fa 0x229c469892900aa 0x1b04361881d0c96) (w 0x10542f68a0f0d7e 0xa4429880ef0986 0x1fe43f687a10342 0xee02a87c91002)))) (q (q (q (w 0x2e417981510065 0x1fdc05f80d917e2 0xcc0a583048067 0x1e0c20886df0e02) (w 0x1fe4161883f024a 0x1f243ff82050fc6 0x1722019c80100aa 0x71c1d3830504ca)) (q (w 0x1a5402d89970e02 0x17410982710dbe 0xc0425e83510f42 0x4943c184150822) (w 0x1ffc10287e30586 0x1fe401980550f92 0x1a52019c7d71002 0x16e109820104e2))) (q (q (w 0xcc55482e70205 0x12f43f687a10602 0x1f243ff82050fc6 0xce40087f900aa) (w 0xca077c343086d 0x1ffc10287e3088e 0x1543e488010ff2 0xadc0b083bc8067)) (q (w 0x2682081c20b019a 0x1f244008291036e 0x8f40b9414b80aa 0x118c4c5850d0346) (w 0x12f40ed80b313ea 0x1fe43f6814b0fc6 0x1ad434b888911da 0x1834356882f02b6))))) (q (q (q (q (w 0x1ae42fd8a550f06 0xcc148803b1342 0xce02a87c91002 0xd7201dc0171061) (w 0x6d415284b3075e 0x5c3eb80d10102 0x1f243f686a900de 0x10043ff87f900aa)) (q (w 0x146c3f1401784f6 0x722059c0330103 0x1c0417082550842 0xaec5388055005e) (w 0x3462b683ff098e 0xe64430866d1599 0x54c30e87228297 0x197c24c8581010e))) (q (q (w 0x3340a58419158a 0x21e180842f0522 0xc8430a872305d9 0x39432a8abd03e6) (w 0x294c45982c7046a 0x188434b8afd0152 0x17ec2d788ed103a 0xb7c32886490c9a)) (q (w 0x10dc00b835f010e 0x11bc18086df04f6 0x8a41ce87ed0f42 0x10043fc842f019a) (w 0x1f243c187ff0522 0x155c380842100aa 0x1e0c05980d10856 0x5e019851f0066)))) (q (q (q (w 0xf8c1e88109086d 0x17a438080330856 0x1f2400b87b906a2 0xe0c141401780aa) (w 0x4f40064033865a 0xd0c1f686a88167 0xffc380803307de 0x1ffc00b8577107e)) (q (w 0x1084060403380aa 0x2fc416c40c18802 0x3aa068c2410bfa 0x21b440e80a30356) (w 0x17c42f984ab03da 0x33452a82b11416 0x28e29882910452 0x1ee43fb87110165))) (q (q (w 0x176a075c017015a 0x26439781d302b6 0x163c0a9882f0c16 0x16a42d385ad10da) (w 0x26614880e70246 0x44c58383d1086d 0x2494034813d00f6 0x30c034c3050482)) (q (w 0x28c3c180eb0132 0x1fb43d08413082a 0xcc02a84df0f92 0x80c1c787010822) (w 0xf42075c0170dbe 0x15c454c8109962e 0x8e40684113871e 0x3ac05180510f06))))))) (q (q (q (q (q (q (w 0xe3c08988010826 0x1543e487ed0dbe 0x1044019801709be 0x42421e40d18e02) (w 0x426237819281d7 0x14c44d087270a85 0xa940f583048247 0x1aa403580628297)) (q (w 0x69c004807b00ea 0x1c440a58221124a 0x28405687b90802 0x1b7c1c784110a76) (w 0x34408487830e02 0x1f2400b84df0066 0x1c4354400980aa 0x69c086802701e6))) (q (q (w 0x266c018802300c6 0x884492806d00f6 0x30c18280530047 0x4243c180090132) (w 0x105438086df071e 0x137c3e487ed0f42 0x10440198055002e 0x2606881a300ba)) (q (w 0x1c04031c1130dbd 0x5c02a80091002 0x4f411c40098822 0x512035c0d517e2) (w 0x153c3bf824303a6 0xa44436881d02a6 0x27440908a0e80e3 0x192435f815b100a)))) (q (q (q (w 0x28403840998c0e 0x2241c983e50132 0x4643fb810d0f72 0x1bc3b8808b027a) (w 0x10a41a18031067a 0xe3c101806b00d2 0x14c429487830dbe 0x5c26f87c90f42)) (q (w 0x24019829100aa 0x10ac03140698e02 0x154034880100c7 0x6ca034c701002e) (w 0x90c1a48a230272 0x163c0a9882f050a 0xa442d485a710da 0x8e1c7802280df))) (q (q (w 0x99c1a1854b0309 0x8c15c83050a46 0x39a029c38f00a6 0x10043dc406f80de) (w 0x1bc05080ad021a 0x19c50b81c501e2 0x30c06c8bf10046 0x1c0436f838f00a6)) (q (w 0x137c3e485290f06 0x240198055002e 0x18a011c0690346 0x8c400801700aa) (w 0x107c18240238e02 0x1c04006824100d6 0x1543e485290f06 0x17402880090066))))) (q (q (q (q (w 0x5c01186df071e 0x1dc402680ea8013 0x2440085710e02 0x1b7c02e838f0406) (w 0x5c02a802300a2 0x5e452855e8013 0x2a22011c1cd041d 0x178a019c9c51136)) (q (w 0x1b0c5f0871304f2 0xa4430486b50c82 0xb2c42a89a880a7 0x1a620a81f080cf) (w 0x5bc34d827d10c5 0xf9429f828d052a 0x180c48b81ff07ce 0xe4c11480cd152e))) (q (q (w 0x49443f406b8602 0x1bb428a86f90dea 0x6437f802103f6 0x22628c818880df) (w 0x15400c806f0042 0x1ed443f40218012 0x146437685150df2 0x8637f80210012)) (q (w 0x3b200ac0150f95 0x2fc0dd82f1042e 0x103c3d4839108a6 0x5ec2a68129087e) (w 0x15d4203875b05c2 0x220c05c83cf08a2 0x1bc044844280df 0x1be00480210032)))) (q (q (q (w 0x1dd409285130459 0x145411387b70a32 0xd4403780190042 0x1be02a8009002a) (w 0x139418c83451169 0xc0425e8531161a 0x1ab416184150826 0x33a044c6910c36)) (q (w 0x252c2f2861b1086 0x334043837d097e 0xbb2043c3010f6a 0xc8430a81f306fe) (w 0x39432a82350646 0x2a406788b3058e 0x207431086971056 0x19342fd85af11da))) (q (q (w 0x10bc1e386510c92 0x22e1808291019a 0x1f043da886b0f99 0x84004851500aa) (w 0x226c09140a180de 0x14a4209841514aa 0x14543ee84cd0fce 0x2a612980f90522)) (q (w 0x3e426687f5010d 0x100405487b504a6 0x1ab205cc39d079e 0x30e2438b531296) (w 0xc0406180b90115 0x2a4066825301f2 0x2841ce83cf0802 0x2a603780090042)))))) (q (q (q (q (q (w 0x2e600480550c45 0x47c4fa8b2302e5 0x20bc231869708d2 0x48c04486b51112) (w 0x105420984bd0602 0xdec510857f0586 0x2bb41618411086e 0x100414880b909e2)) (q (w 0xf3c0548021073a 0x202a044c06f0012 0x28406685131416 0x1bc28a82910426) (w 0x2e4050c0890012 0x1d439681a88153 0x4406c86db025e 0x10043bd87cf0d5e))) (q (q (w 0x145401083cf04de 0x1bc35580a10012 0x288402d40c38112 0xb0c208843706f6) (w 0xe74576805b897a 0x30c35583cf0802 0x8403780a10152 0x28a044c0090112)) (q (w 0x1ff2050c5290826 0x28e3f480a110d6 0x28c054c5190f01 0x8404480550f8e) (w 0x2a2010c06f0012 0x8428a87e108de 0x15404487c70012 0x1924245806a8043)))) (q (q (q (w 0xe4c1298a5101f2 0x216a035c0ad0602 0x1bc004851500e6 0x22a039c0b90042) (w 0x1ec43c487b3010e 0x14643ba40878a2a 0x8400480870113 0x1dea043c07300de)) (q (w 0x145428c80ad089e 0x8fc33e8b088117 0x1df4029c5ed00a6 0x1ed429884bd030e) (w 0x28e07c83930522 0x2b4051806b15d5 0x2b4148805280d7 0xe4c2988187097a))) (q (q (w 0xb544fb856480a7 0x54c2b240a3859e 0x28c02984850912 0x1aa029c0ad0522) (w 0x24043808b0a32 0x9da035c07300de 0xacc15683e707ca 0x1eb437e80ad0266)) (q (w 0x1543c687c30f82 0x84c03782910042 0x21e004851500d6 0xf9402c8433026d) (w 0x4ac056836b07ce 0x1663ca87dd0f62 0x9c420986b30245 0x1ecc3c482c306d6))))) (q (q (q (q (w 0x84043805900a6 0x1bc35582130522 0x14e004851500d6 0x13ba02cc46f0111) (w 0x31c5e9837d097e 0xc041fb84db0aba 0xf940ac80ad0426 0x1642f48393015a)) (q (w 0x84029807315e2 0x2428a806b00de 0x1844034899680a7 0x1ad44178697163e) (w 0x20b418f40598d5a 0xfc065862b17a6 0x1afc5368acd13a2 0x261c038861d0c92))) (q (q (w 0x14c41c987e90f3a 0x2b42c283e507ce 0x14543f082910f8e 0x1bc02a80210f6e) (w 0x201201fc0530012 0x2f4c20a89bb109e 0xe4c1fb84db018e 0xf9401f8159015a)) (q (w 0x14543f085310b0a 0xa4405683930fd2 0x1543e380210f6e 0x1d04004806f00a6) (w 0x632010c00900a6 0x1b5c1c7843d06ea 0x243d68579079e 0x140201fc0550042)))) (q (q (q (w 0xe3c1018a5f0dde 0x1c41f186bf0dae 0x2b426f85310bd2 0x15400a85790322) (w 0x216c01f80210012 0x9b400340538012 0x1b5c52f8281083e 0x155c2f486f507c6)) (q (w 0x11e400a85790a2a 0xe7402a8053068e 0xc340108009007e 0x23a01fc0550012) (w 0x170441e405380c2 0x1560108055005e 0x295429881a50be5 0x13d437140698522))) (q (q (w 0x144c03487050802 0xfc0048021079e 0x1404269800680d3 0x2b5c1c7820303fa) (w 0x1bcc3de86d50856 0x6403487b30142 0x840c884df00aa 0x3a02ac03f0012)) (q (w 0x1bb420083e10a22 0x8402a8775079e 0x3e00485190012 0x1561a882910611) (w 0x2642088a5f0d9d 0xf9c1f2805500e2 0x137c29885e907c6 0xa4405683930042)))))))) (q (q (q (q (q (q (q (w 0x3c07c803f06a2 0x1540248aea80ab 0x14640078009007e 0x8400485790012) (w 0x6344b28006801f 0x1261e783750382 0x8426f81df02c5 0x1560048515001e)) (q (w 0xd4400c84430ee9 0xa0400d800680d3 0x16142de82db07c6 0x1041c780ad09b6) (w 0x12437686cf0eea 0x11bc2bc80690522 0xfc010800900aa 0x2200dc00f0312))) (q (q (w 0x11bc575402195e2 0x3c01f80090042 0x15e4024400f8036 0x2428c800e8037) (w 0x132418380168013 0xfec151400f882a 0xfe442686d8802f 0xe2400540218dee)) (q (w 0xfe10b894e8017 0xdb2020c42b0181 0x1a024c3e707ca 0x26a202ac3d90816) (w 0x24271406b8d7e 0x1c6004800280df 0x24039c34f0e01 0x2662044c517010f)))) (q (q (q (w 0x8dc139829917e2 0x4942088783043a 0x2dcc3fc87e30586 0x1f2045c00907fe) (w 0x7e402a82f9017e 0xffc150806f0792 0x1b7c38083c30012 0x22c0eb80ff0c72)) (q (w 0x2243e483ff16e6 0x1c0202ac0090ffe 0x1ffc02a880104b2 0x18d438040558012) (w 0x1543ff80711592 0x91442940558012 0x1be00488830886 0x123a02ac05509ee))) (q (q (w 0x60c22c407d897a 0x15429d81d7011a 0xaba044c009029e 0x2fc01f408b84f6) (w 0xf0c200812d02ea 0x2d8201fc0090856 0x23e12f825b02c2 0xfa04cc0b50499)) (q (w 0x2242d240a184f6 0x53c02a853b011a 0x9a2044c0090786 0x2402886df0406) (w 0x2403987c880a3 0x266004809880e7 0x2a4c07b84a90389 0x141c26a83f10d52))))) (q (q (q (q (w 0xac44008571009a 0x2ca026c0090552 0x241e1824f07b2 0x28c14381228147) (w 0x200427f84150826 0x3e41ce87010082 0x1b7c35687ed04a6 0x154066830103c6)) (q (w 0x53c10c804d00e6 0xc7a056c009039a 0x1ab430d8549008a 0x14423582fb03c6) (w 0x13b414382d102fa 0x1b7c2008a5f0146 0x104420a84130e02 0x124440082db09fe))) (q (q (w 0x1f8c046851b043e 0x73410c804d015a 0x94c07c8055073a 0x1cc06687ed029e) (w 0x2e3401f40458012 0x1f8c09288010842 0x1c0436f84010112 0xfe03980450ff2)) (q (w 0xedc16b84530435 0x2423683c3049a 0x94c56486df071e 0x1cc23787e30802) (w 0xa1c1ec4045807e 0xa0c36f8275171a 0x14a4083857b0826 0xf0c066853b0aae)))) (q (q (q (w 0x243fc805d0802 0x11423787e3058a 0x1cc02a83c30076 0xee3808009007e) (w 0x2401d80030f05 0x4fa01dc5170007 0xbbc42f8a9509e6 0x93422c84570786)) (q (w 0x8240dd82490a5e 0x145402a853b029e 0x1bd201fc0090006 0xf3c01d80090c52) (w 0x241a7403b8006 0xc1e7803e808b 0x1360048628807f 0x1b6c1e1881f0115))) (q (q (w 0x11bc29484110df2 0x2402a80030a2a 0xfc01d8003079e 0xec237803e80ab) (w 0x1f9c43586f88113 0xc28a808900aa 0x22600d800280ab 0x1004435805b0f0d)) (q (w 0x2243c083cf0dda 0x111401f80550ef6 0xec0018515073a 0x24254400380e2) (w 0x207447884568077 0x15628e87c8807f 0x16e00482970491 0x16bc42586710749)))))) (q (q (q (q (q (w 0x2262a284310d66 0x1fe158816900fd 0xa72045c3510029 0x24124408d8012) (w 0x2b6004824c8147 0xf0a059c0090495 0x2412240b58012 0x2f600480bc8173)) (q (w 0xa82060c0090285 0x2416840c38012 0x33e0048298818f 0x13aa04fc009013d) (w 0x2416b40d18012 0xb6004802c81ab 0x51a06cc0090b69 0x2404d40eb8012))) (q (q (w 0x3b600482608137 0xdba078c0090c7d 0x2431a40f78012 0x2c600480b081ff) (w 0x4b2084c00904d5 0x2405b410d8012 0x44e0048206816f 0x82208cc0090339)) (q (w 0x240a741298012 0x4b600481ca8257 0x872097c0090299 0x240a441338012) (w 0x4e60048210826f 0x65209fc00903b9 0x2411141438012 0x51e0048180828b)))) (q (q (q (w 0x3b2004c00902a9 0x3a416540ed8252 0xdb4363860d0bf6 0x13242f1832b03ce) (w 0xf9415881690996 0x4c401f40e987ce 0x17cc2fb85cf048e 0x18240e7825c8263)) (q (w 0x172c2e7881d15a2 0xc0a387ba8293 0x145c0a387fe8297 0x1afc40e81ce828f) (w 0x79c165836d042a 0x13242ea832b0bbe 0x53629882b10996 0x128404a85b10d05))) (q (q (w 0xa2c5b182b5029f 0x3042c34151903a 0x167c2dd82e500ca 0x17640e185d7144e) (w 0xac4445825702a2 0x8bc0e1406582de 0x144032825b01ce 0x1fb4158844502be)) (q (w 0x73c29380030f72 0x1b142fd85af103a 0x5344d486c70d7e 0x14c407c83e707ca) (w 0xac400187b90fda 0x19628b83bb028e 0xe0201fc531007d 0xc8419182e505ba))))) (q (q (q (q (w 0x57c0b8846100a2 0x14600187b901f2 0x176408b86270085 0xe92021c1cf0a82) (w 0x10c359884b01c2 0x97c44e80c9045e 0x47c4d484c900a2 0x1fb429884451266)) (q (w 0xfc2f9888b0c3a 0x145c00183bb0f72 0xac409581cd028e 0x51c032803f0d7e) (w 0xfa028c12b039a 0x1814303882f0092 0x1ee415880f900a2 0x7340a387ed0006))) (q (q (w 0xfe28b83bb0256 0x2d8c12d814f04fd 0xa3a024c22f0516 0x145c1538517007e) (w 0x1ffc06c8700807f 0x2dc00840518a2e 0x524164894880cb 0x384287822f0112)) (q (w 0x14c4158825f113a 0x27240218932816f 0x17ec40e86050d8e 0x3a405b85f31036) (w 0x5a424784cb0992 0xac41dd80f9088a 0xc3dc87ed0a62 0xa9c28b803f00a2)))) (q (q (q (w 0xfe28b828f0a2e 0xac0a5846f0175 0x10e00184f70106 0x734095800301d9) (w 0x73c0248adc80a3 0x181435685fb020a 0x1944324864b02de 0xc04566884503c6)) (q (w 0xe4c06685310562 0x8a024c5290826 0x140e2802702fa 0x24c253811905ea) (w 0x1f8c07b83ad028a 0x1fb43e487010092 0x4ac0e680510f72 0x10c07c8003088a))) (q (q (w 0x133c4d14005807e 0xe3c38380ef0062 0xbec3f186df0822 0x1c0411d846f0a52) (w 0x1ee43f687c907a2 0x9e23787ac8047 0x13240748131016d 0x11143e1848f0996)) (q (w 0x9c0b4853101f2 0x1aa013c46f0006 0x1b9419584bb020a 0xc9c3b0807b179a) (w 0x297c56b85bd07c6 0x1b6c2088413071e 0xbec18185290df2 0x1f0405d823b024e))))))) (q (q (q (q (q (q (w 0x11e42bc802704c6 0x14c400280230a2a 0x10c07c80030562 0x135404d4005807e) (w 0x80c0fe8138804f 0x14440087010dbe 0x200423780808063 0xec01340438f92)) (q (w 0x1f3437a80278856 0x1be201dc57908f2 0xec405846f004e 0x10c28a84790af2) (w 0x1601f80050062 0x1fe2018c46f0f91 0xfe002803b8a2e 0x1f843f484450091))) (q (q (w 0x1edc1a887f90a2a 0x1f1c3fc87410006 0x1607c8005007e 0x1e0a01fc0610471) (w 0x18600280438a2e 0x16fc160816b01d5 0xcac1f2882880d7 0x294035407b8d12)) (q (w 0x2c14536406b8156 0x1f7a041c2c1163a 0x20c195807b0cda 0x56426d82e505ba) (w 0x1741c98531001e 0x4141a280fc8107 0x1ac4ae8b38816f 0x1ae05280ab0726)))) (q (q (q (w 0x2f4a03dc0b700f5 0xf143ef85b90196 0x1ab43598817114e 0x20c052806b00f6) (w 0x3e4007830100ba 0x1dec29883930efa 0x1e143c180510a2a 0x111403086c90eee)) (q (w 0x143c080030eea 0x11e401386ec80a3 0x1443c385710f06 0xda002c0050f02) (w 0x139c29b81d5166a 0x1f430286910402 0xac403f84bd0b36 0x1d40fa40278426))) (q (q (w 0x4fc05f801100ee 0x30c1fd809f0226 0x1b7c3808425080e 0xde2ab84df0ffe) (w 0x2a22028c517000a 0xa2c15a85b7012a 0x186431832b045e 0xbfc13e818f0639)) (q (w 0x1a5c36088a706fa 0x70c1d2406b8d86 0x1841f281d080f7 0x1a5c0ea871300d6) (w 0x18342fd8849103a 0x1afc361816f02e2 0xac441085270d8e 0x14c425e87ed01f2))))) (q (q (q (q (w 0x14400187b9000a 0x148428b812b0fc6 0x940718b2880a3 0xac40b484bd00fa) (w 0x14400281e500d7 0x2f5c284889c80ff 0x20bc40d82b102c2 0x1fe290807e8107)) (q (w 0x209204ac37d1575 0x1e6c24d40c1818a 0x17bc2eb83d70156 0x212440e88d30e26) (w 0x59c30c83d28187 0x252402b81e7003a 0x18745888b21032e 0x130c06186070b96))) (q (q (w 0x20c44589a91266 0x84c158881b105e 0x7602e853100fa 0x58414485ef0025) (w 0x2c840608949012a 0x169c2e4863b0d22 0x84c158801d0c0a 0xf6c499401380ba)) (q (w 0x206c417859900c2 0x126430286070986 0xa2c01e8b1100ce 0x4c0d681af045e) (w 0x98c15883bb01f2 0x14c403e80030176 0x144002821300fe 0x13dc045883e8027)))) (q (q (q (w 0x294378888a803b 0xe142e8403d819a 0x104421e84390dbe 0x137c38085290af6) (w 0x20fc27b83d10aae 0x1400180518f92 0x6ec07640578026 0xc095805700fb)) (q (w 0x234c13c806080ff 0x131440d881d15a2 0x2c4403386050c0e 0x19e10982b10a62) (w 0x5604b852b0029 0x111427b802702ad 0x1fc02b851501f2 0x9e00180050026))) (q (q (w 0xf9c1bf80ab053d 0x1a6414582930512 0x14a4033803d077a 0x33408182b10426) (w 0x1f744c2805d020e 0x54013846f0f62 0xc03f80570a2a 0x4e009800501f2)) (q (w 0xa412081010135 0xafa00ac0bf04f6 0x90406b809b022a 0x108c05f827b002a) (w 0x137c36f83e1013e 0x4c40087c9000a 0x17bc03d40158e02 0x2c8412d84bf045e)))))) (q (q (q (q (q (w 0x5bc21783510282 0x17ec306830104a2 0x2b3432488490ca2 0x26a013c0cd0726) (w 0x1dc003824103ee 0x37c023861f04f6 0x1c1c01382a90896 0x10ac36f810d017e)) (q (w 0xeec26f80f90fc6 0x2425b40278fda 0x115c049845906aa 0x137c380802703ae) (w 0x2004015812b000a 0x4c3dc83bb07a2 0x4ac03e80150006 0x4c14740098006))) (q (q (w 0x2401887e2802b 0x2340514015802a 0x200428d8014804f 0xa628b80158026) (w 0x1454009880b0f99 0x144c0048029002a 0x4e0218009802a 0xc3c1812b00f9)) (q (w 0x41456e40158012 0x1afc149828b02ca 0x14c441086e7004a 0x150c05b8698804b) (w 0xacc15681f100b2 0xb0c1b58413004a 0x2bac02e82130a62 0x743be800501f2)))) (q (q (q (w 0x543c185150ef6 0x243ba80130eee 0x32001c0710006 0x1d402f811d01e6) (w 0xb242c9400581b6 0x3c401680108013 0x4e09780ac801b 0x33c0064015817a)) (q (w 0xae4133817902fe 0xdb2006c1330286 0x9642487d30b1a 0x22aa014c28701a1) (w 0x4ec28783970512 0x20742c883a31392 0xac449986bf1092 0x192015c53105c6))) (q (q (w 0x231c493402d8162 0x1dcc030403d85d6 0x2074453867b1686 0x1b1c35f86c10bf6) (w 0x11041f283e706da 0x14c408d82b105c6 0xa601488fc8087 0x11e09981791205)) (q (w 0x15e099817f16fd 0x1a6202cc0030fad 0x17e0918a1d0236 0x8600180210fa9) (w 0x1f62032c0710ef1 0x1de2010c0030042 0x1f3c084812908de 0x16443385150886))))) (q (q (q (q (w 0xc3ec80210776 0x1efc28b87d68043 0x64429740678006 0xf3c23780758252) (w 0xc28a87cf0af2 0x1dc02487ae80ef 0x14543e787d10f22 0x843ea80670fae)) (q (w 0x8600180650006 0x150200bc407002d 0x1400840499032 0x1c43c04005807e) (w 0x19628b8700807f 0x192033c0710f05 0x1f2200bc4f7002e 0x13dc2bb8017025a))) (q (q (w 0x1c07a810e802f 0x134426780c7038a 0x1dc401a806d09fa 0x80c1c781e9010a) (w 0x109400240078006 0x1638086df013e 0xc844dc83610335 0x2044453803d0e9a)) (q (w 0xdb435f86c11092 0x94c07c83e507ce 0x22201ec2e300ba 0x1874004802b16f6) (w 0xf401488950b96 0x14c406480c501c2 0xb8c158825301f2 0x20740e7859c8013)))) (q (q (q (w 0x1afc30685fb0b5e 0x1fcc11840298d8e 0x172c12f8a8910ee 0xa401285f30b52) (w 0x3e429887b90012 0x2b2402e82b10fda 0x14043800984a6 0x195a002c021002e)) (q (w 0x12012c8490b1a 0x145c03340058a2e 0x127451d4005800a 0xe3c10185028053) (w 0x10c02484910dae 0x15e43e1878d0322 0x14643bb80210a62 0x8400d87ad003e))) (q (q (w 0x143e48097002e 0x1401d87c6800b 0x5e0178782800b 0x1a6200fc0030266) (w 0x1ab43358123143a 0x10b4180841303c6 0x1fb4220811b0a52 0xac400280cd0f42)) (q (w 0xae1ce80210a62 0x1b7c1e4813d000d 0x1fb43568123050e 0x10041ce87ff0f42) (w 0xea44d44007816a 0x206c41781e304be 0xec00387008077 0x7a429484150826))))))))) (q (q (q (q (q (q (w 0xac4066802b0fc6 0xeec00f87ff000f 0xae0998783000a 0x78c12f84611351) (w 0x85201ec81b105e 0x1a642f182cb0bc2 0x18ec3358b4313ba 0x46c01e86050d5a)) (q (w 0xac406680210882 0x104c20a83930a62 0x212021c0050a52 0x80c0cc84fd006a) (w 0xbec36f846b071e 0x12ec09081ef108a 0x14a420984151352 0x7a401d86ad0052))) (q (q (w 0x1fb43d080430fc6 0x4cc3c180cd0562 0x1ffc298802b0f72 0x8400283bb003e) (w 0x2f3411940358006 0x17ec12f806102da 0xcac01a86c70d7e 0x1ab431d8b430052)) (q (w 0x10c3f181e90076 0x1ee429484150826 0x3343d087ed0056 0x1ffc01085310562) (w 0x1e0c00283bb003e 0xc0c18f401f8266 0x8cc0728bcd0c6e 0x545f8800c8057)))) (q (q (q (w 0x13dc41f802f0f06 0x1a006c0030776 0x1400f800d0a76 0x2cc05a8700800f) (w 0x1c0334015850e 0xcac171802a800f 0x1ab430d863b0052 0x10c3f181e90076)) (q (w 0xac429484150826 0x1e843f68021019a 0x1ee400f800d0a62 0x2ca003c005000e) (w 0x2fc2006c057005a 0xb406380470026 0x9a006c057001a 0x1e0c00682b9026e))) (q (q (w 0x1e00f8701000e 0xb4a006c003005d 0x6f403c8a170216 0x2d436f838f01aa) (w 0x1c0401180030802 0xeec564800d0ffe 0x1c40028783000e 0x1a40178018800f)) (q (w 0xc28c81290776 0x13c400087748027 0x1f4c2b1401f8a32 0x192445f88490d8a) (w 0xe4c09a83c1093e 0x13c43ba83010d3a 0x3e400280210a52 0x17a011c5310a32))))) (q (q (q (q (w 0x110401e86ad0cd6 0x2ec3d980cd0562 0x8429880f90eea 0x9e0028413082a) (w 0x12ec46d86bb14f5 0x2c21d81d907c6 0x437c83e115ae 0x15e428a8021019a)) (q (w 0x2e00180050726 0x170c58e82e71771 0xc04315832b0196 0x2c278877d003e) (w 0x104c0138393026a 0xf3c0118411082a 0x64428c80f900ea 0x4c298853b0af2))) (q (q (w 0x2e0108005000e 0x4e001802f0d91 0x227450e8bf51265 0x204440e86c3039e) (w 0x19e433e860d0bf6 0xf740b4811b0d02 0x1405d87b30882 0x7e15880210a62)) (q (w 0x6200dc01b000d 0x4d429640138026 0x26142b484130476 0x7c093852904c6) (w 0x2c28a802108de 0x6c009853101f2 0x7e00283bb000e 0x136c09a800f17b1)))) (q (q (q (w 0x239c1c980011286 0x7c3ba877d0ef6 0x8400d80130a62 0x1c28a80050776) (w 0x1c400180f90016 0x572005c7f9000f 0x1bc005400f8172 0x273420884fe8037)) (q (w 0xee452b82f70c7a 0xac437f8401016a 0x641e78005019a 0xc003800b0036) (w 0x119a00dc007007e 0x1e741dd8043130e 0x2c28a87e10fd2 0x1c00d87b706a2))) (q (q (w 0x1c00580a9000a 0x1f3c003c06b000b 0x1be2005c0030ef2 0xc54334401b800e) (w 0x120457f81110d7e 0x8601b8004803f 0x1e0c0108007054d 0x441c585d2800f)) (q (w 0x27c140843b005a 0x1f8c1f18425009e 0x15ec36f80390892 0x1fb42ab84df0a76) (w 0xac400287d70926 0x2400180450f72 0x1f5c3c18701008a 0x1c400180f9000e)))))) (q (q (q (q (q (w 0x343e540078a2e 0x1c3e44009800e 0x145400f87c0801b 0x242988493001a) (w 0xac400387bf000a 0x1c400387770006 0x1f5c28a800a800f 0xcfc54440098006)) (q (w 0x1b042fd867b019a 0x110c00c8aff0d8e 0xac43e780090252 0x143eb87790a2a) (w 0x5a004c003000e 0xc00383bb0252 0x2c22180168017 0x2e00180070776))) (q (q (w 0x36003804b0009 0xe2c1db85d305ed 0x1b7c20882810876 0x137c20080b50a52) (w 0x1c040018007000a 0x137c2ab87830af6 0x46002800b09ee 0x1be200bc3cf0099)) (q (w 0x145400b84f7001a 0x2e004800b0022 0x2b244418575001d 0x110c07f8700801f) (w 0x6a007c00b001e 0x461e78515009a 0x13ec06983450d31 0x1d9c2be818b101e)))) (q (q (q (w 0x1df43bd84bd0882 0x14c407c85150022 0x3c27b80090926 0x2c00380050426) (w 0x2b2400a81b88023 0x3c27b80110f06 0x14004800b0426 0xeec02887828013)) (q (w 0x2e0048005000e 0x3e00383bb0025 0x145400281250f9d 0x223a008c003000e) (w 0xa2c34c809d098a 0x3413182b1000a 0x1c2948413082a 0xcc117809c8027))) (q (q (w 0x105420980130372 0x1ec44c2852905d2 0x334008800d04c6 0x145400280070776) (w 0x12c3bd400d8a62 0x1c002800d0ef2 0x2c007851501f2 0x1603880030012)) (q (w 0x1e00280551001 0x1c0421080410141 0x1ee436f80051002 0x1c3c180cd0002) (w 0x2004040807100b2 0x1143824007800a 0x1c12005c0050013 0x85c0da81c500b6))))) (q (q (q (q (w 0x1b8c0af8053033e 0x2c3e6830104a2 0x1f9c3de82250132 0x1c09485150f0e) (w 0x2e0038513000a 0x1400185130fb5 0x145c06e87cc801b 0x144c00285150fce)) (q (w 0x1c0028aeb001a 0x1464003400b8016 0x1440040078016 0x1e0c01880808017) (w 0x1ee403983bb0016 0x216a006c071000e 0x243e6400f800a 0x32004c0050a26))) (q (q (w 0x3400480050122 0x144c40586628013 0x2400380050a2a 0x361ce8009801a) (w 0x18c008c51d0015 0x2bc3fc40138016 0x1e843f687830026 0xe4c00e87d705c6)) (q (w 0x1c00480110f92 0x2c28f800d0006 0xeec007400b8e02 0x1c07d800d8016) (w 0x100a007c0030012 0xc007800b0a2a 0x3740044011800e 0x23a009c00f0022)))) (q (q (w 0x17cc2e587f3014e 0x16242c18b6d004a 0x29405582fd0606 0xb8c02e8569150e) (w 0x3e400683930116 0x334131801104a6 0x1c007800b0026 0xc5b5800d8012)) (q (w 0x38426d4003800a 0x1c007800305c6 0x3c00180010012 0x2c00684f10012) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h112 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4166 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),(R u112 Z2368 112),Z3593⟩,⟨(R u79 Z344 79),(R u85 Z1481 85),(R Z2696 u100 100),Z3792⟩,⟨Z705,(R u36 Z1773 36),Z2910,(R (R Z3958 u14 14) u60 60)⟩,⟨Z971,(R (R Z2035 u8 8) u48 48),Z3319,Z4061⟩⟩,⟨⟨(R u65 Z62 65),Z1224,(R u112 Z2413 112),Z3656⟩,⟨Z459,Z1545,Z2776,Z3835⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u123 (R u121 Z3039 121) 123),Z4002⟩,⟨Z1037,Z2135,Z3380,(R Z4097 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3712⟩,⟨(R Z509 u76 76),(R Z1601 u96 96),Z2813,Z3883⟩,⟨Z904,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64),Z4021⟩,⟨(R u85 Z1069 85),(R (R Z2191 u44 44) u59 59),Z3500,Z4126⟩⟩,⟨⟨Z179,(R Z1367 u59 59),Z2613,Z3755⟩,⟨(R u16 (R u12 Z566 12) 16),(R u36 Z1725 36),Z2862,(R Z3916 u8 8)⟩,⟨Z941,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),Z4042⟩,⟨(R u85 Z1111 85),(R (R Z2325 u105 105) u125 125),Z3550,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1187 32),Z2372,Z3617⟩,⟨(R Z401 u80 80),(R u32 Z1501 32),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z717,Z1783,(R u57 Z2925 57),Z3982⟩,⟨Z989,(R u112 Z2051 112),Z3325,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R u112 (R u79 Z2417 79) 112),Z3663⟩,⟨(R u12 Z473 12),Z1553,Z2792,Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R u123 Z3085 123),Z4008⟩,⟨Z1041,(R Z2142 u58 58),Z3433,Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1336 u89 89) u122 122),(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨(R u12 Z520 12),(R u32 (R u16 Z1620 16) 32),Z2823,(R Z3899 u8 8)⟩,⟨Z920,(R u37 Z1913 37),(R (R Z3184 u58 58) u64 64),Z4027⟩,⟨(R u21 Z1077 21),(R Z2196 u59 59),Z3508,(R Z4130 u60 60)⟩⟩,⟨⟨Z285,Z1422,(R (R Z2619 u52 52) u59 59),Z3774⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1729,(R (R Z2884 u52 52) u64 64),(R Z3943 u14 14)⟩,⟨Z945,(R u37 Z1970 37),Z3291,Z4046⟩,⟨(R u21 Z1130 21),(R Z2350 u48 48),Z3566,Z4154⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1197 32),Z2382,Z3632⟩,⟨Z406,(R u32 Z1513 32),Z2753,Z3826⟩,⟨(R Z721 u80 80),Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3986⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2060 u100 100),Z3333,Z4087⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R u112 Z2466 112),Z3670⟩,⟨Z491,(R u32 Z1560 32),Z2798,Z3875⟩,⟨Z883,(R u101 Z1891 101),(R u57 Z3106 57),(R Z4012 u60 60)⟩,⟨(R u21 Z1057 21),(R (R Z2164 u105 105) u122 122),Z3441,Z4117⟩⟩,⟨⟨Z141,(R Z1340 u122 122),Z2579,Z3724⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2839,(R Z3904 u8 8)⟩,⟨Z925,(R u101 Z1935 101),(R (R Z3207 u122 122) u125 125),(R Z4031 u60 60)⟩,⟨(R u21 Z1081 21),(R (R Z2273 u76 76) u100 100),Z3515,Z4142⟩⟩,⟨⟨Z291,(R (R Z1441 u76 76) u96 96),Z2677,Z3780⟩,⟨(R u79 Z647 79),Z1756,Z2899,(R Z3948 u14 14)⟩,⟨Z956,Z1983,(R u112 Z3298 112),Z4051⟩,⟨Z1154,(R u112 Z2356 112),Z3572,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,(R (R Z2406 u15 15) u48 48),Z3651⟩,⟨Z429,Z1533,Z2767,Z3830⟩,⟨(R u79 Z765 79),(R u36 Z1825 36),(R u123 (R u121 Z3029 121) 123),Z3996⟩,⟨Z1023,(R u57 Z2076 57),Z3338,Z4092⟩⟩,⟨⟨(R u1 Z92 1),Z1296,(R u112 (R Z2484 u80 80) 112),Z3696⟩,⟨Z503,(R u79 Z1591 79),Z2804,Z3879⟩,⟨Z898,(R u101 Z1898 101),(R u57 Z3118 57),Z4016⟩,⟨(R u85 Z1064 85),(R Z2169 u122 122),Z3488,(R Z4121 u60 60)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1363 u28 28) u59 59),(R (R Z2591 u113 113) u122 122),Z3746⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1698 65) 101),Z2852,(R Z3910 u8 8)⟩,⟨Z930,(R u101 Z1939 101),Z3225,Z4036⟩,⟨(R u85 Z1106 85),(R u37 Z2290 37),Z3524,Z4146⟩⟩,⟨⟨(R u79 Z334 79),Z1447,Z2684,Z3786⟩,⟨(R Z669 u69 69),(R Z1762 u100 100),Z2906,(R Z3954 u14 14)⟩,⟨Z967,Z2009,(R u112 Z3307 112),Z4057⟩,⟨(R u85 Z1159 85),Z2362,Z3578,(R Z4162 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R u112 Z2369 112),Z3613⟩,⟨(R u79 Z346 79),(R u85 Z1487 85),Z2700,Z3810⟩,⟨Z706,(R u36 Z1774 36),Z2911,(R Z3959 u14 14)⟩,⟨Z972,(R u112 Z2045 112),Z3321,(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),Z1227,(R u112 Z2414 112),Z3658⟩,⟨(R u12 Z462 12),Z1546,Z2778,Z3841⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u123 (R u121 Z3040 121) 123),Z4003⟩,⟨Z1038,(R (R Z2138 u44 44) u58 58),Z3401,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1314 u28 28) u58 58),Z2511,Z3713⟩,⟨Z512,(R u32 Z1608 32),Z2814,Z3884⟩,⟨Z905,(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64),Z4023⟩,⟨(R u85 Z1073 85),(R (R Z2193 u44 44) u59 59),Z3501,Z4127⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1373,(R (R Z2615 u52 52) u59 59),Z3756⟩,⟨(R u16 (R u12 Z570 12) 16),(R u36 Z1726 36),Z2863,(R Z3917 u8 8)⟩,⟨Z942,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),Z4043⟩,⟨(R u85 Z1112 85),Z2329,Z3559,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,Z2373,Z3618⟩,⟨(R Z403 u80 80),(R u32 Z1504 32),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R Z718 u80 80),Z1785,(R u57 Z2926 57),Z3983⟩,⟨Z990,(R u112 Z2052 112),Z3327,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u112 (R u79 Z2418 79) 112),Z3665⟩,⟨(R u12 Z474 12),(R u32 Z1554 32),Z2793,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u123 Z3087 123),Z4009⟩,⟨(R u21 Z1044 21),(R (R Z2143 u44 44) u58 58),Z3436,Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1337 u89 89) u122 122),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R u12 Z521 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2824,(R Z3900 u8 8)⟩,⟨Z922,(R u101 Z1932 101),Z3200,Z4028⟩,⟨(R u21 Z1078 21),(R u112 Z2250 112),Z3509,Z4131⟩⟩,⟨⟨Z286,Z1424,(R Z2643 u113 113),Z3775⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1732,(R (R Z2885 u52 52) u64 64),(R Z3944 u14 14)⟩,⟨Z946,(R u37 Z1971 37),Z3292,(R Z4047 u60 60)⟩,⟨(R u21 Z1131 21),(R (R Z2351 u14 14) u48 48),Z3568,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1200 32),Z2394,Z3635⟩,⟨(R u1 Z408 1),(R u32 Z1515 32),Z2764,Z3827⟩,⟨(R Z723 u80 80),(R Z1813 u100 100),(R u123 (R u121 Z3026 121) 123),Z3991⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2067 57),Z3335,Z4088⟩⟩,⟨⟨Z87,Z1256,(R u112 Z2475 112),Z3680⟩,⟨Z492,(R u32 Z1562 32),Z2801,Z3876⟩,⟨Z894,(R u101 Z1892 101),(R u57 Z3111 57),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2166 u105 105) u122 122),Z3443,Z4118⟩⟩,⟨⟨(R u12 Z149 12),Z1341,Z2586,Z3737⟩,⟨(R Z538 u15 15),(R u37 (R u1 Z1677 1) 37),Z2840,(R Z3905 u8 8)⟩,⟨Z926,(R u101 Z1936 101),(R (R Z3209 u122 122) u125 125),Z4032⟩,⟨(R u21 Z1083 21),Z2276,Z3517,Z4143⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1443 u76 76) u96 96),Z2678,Z3782⟩,⟨(R u79 Z648 79),Z1758,Z2900,(R Z3950 u14 14)⟩,⟨Z957,(R u101 Z1986 101),Z3301,Z4052⟩,⟨(R u85 Z1156 85),(R u112 Z2358 112),Z3574,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1218,(R u112 Z2409 112),Z3652⟩,⟨(R u65 Z434 65),Z1536,Z2768,Z3831⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z1831 36),(R u123 (R u121 Z3036 121) 123),Z3997⟩,⟨Z1033,(R u57 Z2080 57),Z3339,Z4093⟩⟩,⟨⟨(R u1 Z99 1),Z1305,(R u112 (R Z2485 u80 80) 112),Z3707⟩,⟨Z504,(R u79 Z1595 79),Z2806,Z3880⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z3158,Z4017⟩,⟨(R u85 Z1065 85),Z2170,Z3491,Z4122⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1364 u28 28) u59 59),(R (R Z2592 u113 113) u122 122),Z3747⟩,⟨(R u79 Z556 79),Z1712,Z2854,(R Z3911 u8 8)⟩,⟨Z932,(R u101 Z1941 101),Z3227,Z4037⟩,⟨(R u85 Z1107 85),(R u37 Z2291 37),Z3525,Z4147⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1449 21),Z2686,Z3787⟩,⟨Z702,Z1765,Z2907,(R Z3955 u14 14)⟩,⟨Z968,Z2011,(R Z3312 u96 96),Z4058⟩,⟨(R u85 Z1166 85),Z2365,Z3579,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1180,(R u112 Z2370 112),Z3614⟩,⟨(R Z349 u69 69),(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨Z707,(R u36 Z1775 36),(R u57 Z2923 57),(R Z3960 u14 14)⟩,⟨Z985,(R u112 Z2046 112),Z3322,Z4063⟩⟩,⟨⟨(R u65 Z64 65),(R Z1229 u96 96),(R u112 (R u79 Z2415 79) 112),Z3660⟩,⟨(R u12 Z463 12),(R Z1548 u96 96),Z2790,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u123 (R u121 Z3041 121) 123),Z4004⟩,⟨Z1039,(R (R Z2140 u44 44) u58 58),Z3427,Z4099⟩⟩,⟨⟨(R u65 Z117 65),Z1326,Z2541,Z3715⟩,⟨(R u12 Z515 12),(R u32 (R u16 Z1609 16) 32),Z2815,Z3885⟩,⟨Z906,(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64),Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2194 u44 44) u59 59),Z3505,Z4128⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R u123 Z1385 123),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨(R u16 (R u12 Z576 12) 16),(R u36 Z1727 36),(R (R Z2880 u52 52) u64 64),(R Z3941 u14 14)⟩,⟨Z943,(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨Z1128,Z2335,Z3563,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2374,Z3619⟩,⟨(R Z404 u80 80),Z1507,(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R Z719 u80 80),Z1791,(R u57 Z2927 57),Z3984⟩,⟨Z992,Z2053,Z3328,Z4083⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R u79 Z2421 79),Z3666⟩,⟨(R u12 Z475 12),(R u32 Z1557 32),Z2796,Z3873⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u123 Z3088 123),Z4010⟩,⟨(R u21 Z1046 21),Z2154,Z3437,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1338 u89 89) u122 122),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R u12 Z522 12),Z1659,Z2829,(R Z3901 u8 8)⟩,⟨Z923,(R u101 Z1933 101),(R (R Z3205 u122 122) u125 125),Z4029⟩,⟨(R u21 Z1079 21),(R u112 Z2255 112),Z3510,Z4132⟩⟩,⟨⟨Z287,Z1429,Z2674,Z3776⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1737,Z2887,(R Z3945 u14 14)⟩,⟨Z953,(R u37 Z1972 37),(R u112 Z3293 112),Z4048⟩,⟨(R u21 Z1133 21),(R (R Z2353 u14 14) u48 48),Z3569,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1205 u8 8),Z2399,Z3641⟩,⟨(R u1 Z417 1),Z1518,Z2765,Z3828⟩,⟨(R u79 Z761 79),(R u36 Z1819 36),(R u123 (R u121 Z3027 121) 123),Z3992⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2070 57),Z3336,Z4089⟩⟩,⟨⟨Z88,Z1288,(R u112 Z2482 112),Z3684⟩,⟨Z495,Z1566,Z2802,Z3877⟩,⟨Z896,(R u101 Z1894 101),(R u57 Z3112 57),Z4014⟩,⟨(R u85 Z1060 85),(R (R Z2167 u105 105) u122 122),Z3447,Z4119⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1352,(R (R Z2588 u113 113) u122 122),Z3742⟩,⟨(R u79 Z550 79),(R u37 (R u1 Z1678 1) 37),Z2841,(R Z3907 u8 8)⟩,⟨Z927,(R u101 Z1937 101),(R Z3210 u122 122),Z4033⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3519,Z4144⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1445 u76 76) u96 96),Z2680,Z3783⟩,⟨Z654,(R Z1760 u100 100),Z2902,(R Z3951 u14 14)⟩,⟨Z959,(R u101 Z1988 101),(R u112 Z3302 112),Z4054⟩,⟨(R u85 Z1157 85),(R u112 Z2359 112),Z3575,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1220,(R u112 Z2411 112),Z3653⟩,⟨(R u65 Z443 65),Z1543,Z2770,Z3832⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u123 (R u121 Z3037 121) 123),Z3998⟩,⟨Z1035,Z2117,Z3341,Z4095⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1310 u28 28) u58 58),(R u112 (R Z2486 u80 80) 112),Z3708⟩,⟨Z505,(R u79 Z1596 79),Z2811,Z3881⟩,⟨Z901,Z1905,Z3166,Z4018⟩,⟨(R u85 Z1066 85),Z2181,Z3495,Z4123⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1365 u28 28) u59 59),(R Z2593 u122 122),Z3749⟩,⟨(R u79 Z557 79),(R u36 Z1723 36),Z2858,(R Z3913 u8 8)⟩,⟨Z934,Z1957,Z3231,Z4039⟩,⟨(R u85 Z1108 85),Z2299,Z3543,Z4148⟩⟩,⟨⟨Z336,(R u21 Z1456 21),Z2688,Z3789⟩,⟨Z703,(R u36 Z1770 36),Z2908,(R Z3956 u14 14)⟩,⟨Z969,(R u36 Z2017 36),Z3317,Z4059⟩,⟨(R u85 Z1167 85),(R u112 Z2366 112),Z3589,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1182,(R u112 Z2371 112),Z3615⟩,⟨(R Z400 u80 80),Z1500,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z716,Z1782,(R u57 Z2924 57),Z3981⟩,⟨Z988,Z2047,Z3323,Z4064⟩⟩,⟨⟨(R u65 Z65 65),(R Z1230 u96 96),(R u112 Z2416 112),Z3661⟩,⟨Z469,(R Z1550 u96 96),Z2791,Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u123 Z3083 123),Z4007⟩,⟨Z1040,(R (R Z2141 u44 44) u58 58),Z3432,Z4100⟩⟩,⟨⟨(R u65 Z125 65),Z1331,Z2548,Z3716⟩,⟨(R u12 Z516 12),(R u32 (R u16 Z1614 16) 32),Z2816,Z3886⟩,⟨Z908,(R u37 Z1911 37),(R Z3183 u58 58),Z4026⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),Z3506,Z4129⟩⟩,⟨⟨Z284,(R Z1388 u89 89),(R (R Z2618 u52 52) u59 59),Z3769⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1728 36),(R (R Z2881 u52 52) u64 64),(R Z3942 u14 14)⟩,⟨Z944,(R u37 Z1969 37),(R Z3261 u125 125),Z4045⟩,⟨Z1129,Z2346,Z3564,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1193 32),Z2375,Z3620⟩,⟨(R Z405 u80 80),(R u32 Z1511 32),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨(R Z720 u80 80),Z1809,(R u57 Z2928 57),Z3985⟩,⟨(R Z1010 u28 28),(R u112 Z2057 112),Z3331,Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u79 Z2424 79),Z3668⟩,⟨Z479,(R u32 Z1558 32),Z2797,Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R Z3104 u122 122),(R Z4011 u60 60)⟩,⟨(R u21 Z1050 21),Z2158,Z3439,Z4116⟩⟩,⟨⟨Z139,(R (R Z1339 u89 89) u122 122),(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),Z2838,(R Z3902 u8 8)⟩,⟨Z924,(R u101 Z1934 101),(R (R Z3206 u122 122) u125 125),Z4030⟩,⟨(R u21 Z1080 21),(R u112 Z2261 112),Z3512,Z4141⟩⟩,⟨⟨Z288,Z1435,Z2675,Z3778⟩,⟨(R u79 Z645 79),Z1755,Z2893,(R Z3947 u14 14)⟩,⟨Z954,(R u37 Z1974 37),(R u112 Z3296 112),Z4049⟩,⟨(R u21 Z1142 21),(R (R Z2355 u14 14) u48 48),Z3570,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,(R (R Z2404 u15 15) u48 48),Z3644⟩,⟨(R u1 Z420 1),Z1532,Z2766,Z3829⟩,⟨(R u79 Z764 79),(R u36 Z1822 36),(R u123 (R u121 Z3028 121) 123),Z3995⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2074 57),Z3337,Z4090⟩⟩,⟨⟨(R u1 Z91 1),Z1293,(R u112 (R Z2483 u80 80) 112),Z3689⟩,⟨Z502,Z1571,Z2803,Z3878⟩,⟨Z897,(R u101 Z1895 101),(R u57 Z3117 57),Z4015⟩,⟨(R u85 Z1061 85),(R (R Z2168 u105 105) u122 122),Z3449,Z4120⟩⟩,⟨⟨(R u36 Z151 36),Z1355,(R (R Z2589 u113 113) u122 122),Z3745⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1692 65) 101),Z2842,(R Z3908 u8 8)⟩,⟨Z929,(R u101 Z1938 101),Z3211,Z4034⟩,⟨(R u85 Z1103 85),(R u37 Z2287 37),Z3521,(R Z4145 u60 60)⟩⟩,⟨⟨Z333,(R (R Z1446 u76 76) u96 96),Z2682,Z3784⟩,⟨(R u79 Z660 79),(R Z1761 u100 100),Z2905,(R Z3953 u14 14)⟩,⟨Z960,(R u101 Z1998 101),(R u112 Z3304 112),Z4055⟩,⟨(R u85 Z1158 85),Z2361,Z3577,Z4161⟩⟩⟩,⟨⟨⟨Z61,Z1221,(R u112 (R u79 Z2412 79) 112),Z3654⟩,⟨(R (R Z455 u89 89) u105 105),Z1544,Z2771,Z3833⟩,⟨(R (R u79 Z773 79) u80 80),(R (R u36 Z1840 36) u44 44),(R u123 (R u121 Z3038 121) 123),Z4001⟩,⟨Z1036,Z2124,Z3378,Z4096⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1311 u28 28) u58 58),(R u112 (R Z2487 u80 80) 112),Z3710⟩,⟨(R Z506 u76 76),(R u79 Z1599 79),Z2812,Z3882⟩,⟨Z903,(R u37 Z1906 37),Z3178,Z4020⟩,⟨(R u85 Z1068 85),Z2188,Z3496,Z4125⟩⟩,⟨⟨Z173,(R (R Z1366 u28 28) u59 59),Z2594,Z3752⟩,⟨(R Z562 u76 76),(R u36 Z1724 36),Z2859,(R (R Z3915 u8 8) u60 60)⟩,⟨Z936,Z1958,(R (R Z3232 u59 59) u64 64),Z4040⟩,⟨(R u85 Z1109 85),(R u101 Z2311 101),Z3546,Z4149⟩⟩,⟨⟨(R u79 Z343 79),Z1470,Z2691,Z3791⟩,⟨Z704,(R u36 Z1771 36),Z2909,(R Z3957 u14 14)⟩,⟨Z970,(R u36 Z2023 36),Z3318,Z4060⟩,⟨(R u85 Z1168 85),(R u112 Z2367 112),Z3591,(R Z4165 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

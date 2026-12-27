import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s2753599 : Store4 := (node (node (node (node (node (lf 286725) (lf 68723570860085) (lf 128658095751330) (lf 12885450816)) (node (lf 1812127763) (lf 14295801989) (lf 8523849851) (lf 1812127763)) (node (lf 6509830161) (lf 15101206735) (lf 3309861) (lf 6509830161)) (node (lf 11611185293) (lf 6510321755) (lf 9664004112) (lf 11611185293))) (node (node (lf 2483200005) (lf 139101174472885) (lf 876643) (lf 15033983072)) (node (lf 696341) (lf 647245) (lf 9445872513900345131228) (lf 696341)) (node (lf 55528357437477) (lf 102157552558725185994768402) (lf 3277119) (lf 55528357437477)) (node (lf 26941189333009) (lf 139103322218709) (lf 12080021539) (lf 26941189333009))) (node (node (lf 10134560903) (lf 140200686117039) (lf 69826438291503) (lf 14227955796)) (node (lf 5838659603) (lf 6241787981) (lf 9408965512754617893054) (lf 5838659603)) (node (lf 6912532487) (lf 9002984002601856041108) (lf 3293515) (lf 6912532487)) (node (lf 483379) (lf 140202833862875) (lf 1335398) (lf 483379))) (node (node (lf 112161729912964) (lf 9445602264933327044768) (lf 2023669) (lf 139653010145376)) (node (lf 6241624097) (lf 7449731143) (lf 3252619) (lf 6241624097)) (node (lf 10994736881380318609442) (lf 14564384981) (lf 3178861) (lf 10994736881380318609442)) (node (lf 4161159206) (lf 53332690051153) (lf 876584) (lf 4161159206)))) (node (node (node (lf 1335429) (lf 68723839311925) (lf 55531914428452) (lf 123158187999296)) (node (lf 10403094675) (lf 56630687948871) (lf 8523833403) (lf 10403094675)) (node (lf 15100813457) (lf 15101206733) (lf 3162411) (lf 15100813457)) (node (lf 4228259887) (lf 68725987057749) (lf 13087408144) (lf 4228259887))) (node (node (lf 11074084997) (lf 1564735) (lf 1925347) (lf 1597542)) (node (lf 3556941829) (lf 647235) (lf 9445872510601273245884) (lf 3556941829)) (node (lf 55528894341157) (lf 14430134419) (lf 3227973) (lf 55528894341157)) (node (lf 35737416572945) (lf 1135030266232520908) (lf 548899) (lf 35737416572945))) (node (node (lf 1122313) (lf 1581121) (lf 17114718415) (lf 123159664394326)) (node (lf 1543675913) (lf 7315497029) (lf 17249067233) (lf 1543675913)) (node (lf 26940786663433) (lf 52232641372183) (lf 3244369) (lf 26940786663433)) (node (lf 1482805) (lf 15101321431) (lf 16912769148) (lf 1482805))) (node (node (lf 11745239183) (lf 680003) (lf 2056439) (lf 16912449636)) (node (lf 414348759649124364) (lf 16040730831) (lf 3350935) (lf 414348759649124364)) (node (lf 1053944579064430754) (lf 6376104027) (lf 3342701) (lf 1053944579064430754)) (node (lf 1515700) (lf 436900847076114464) (lf 105565196386356) (lf 1515700)))) (node (node (node (lf 1597575) (lf 4094074925) (lf 60480052543558) (lf 15772155968)) (node (lf 172051) (lf 14430101703) (lf 17114816731) (lf 172051)) (node (lf 319523) (lf 1712273) (lf 3309867) (lf 319523)) (node (lf 7449468967) (lf 8389402717) (lf 9664495632) (lf 7449468967))) (node (node (lf 13221666949) (lf 8523358271) (lf 68726792429613) (lf 16912449603)) (node (lf 98966046916740) (lf 1695949) (lf 69827176546366) (lf 98966046916740)) (node (lf 94569074278532) (lf 50583239802948) (lf 3211591) (lf 94569074278532)) (node (lf 11879702673) (lf 53332690001999) (lf 14228414548) (lf 11879702673))) (node (node (lf 1140924421) (lf 35738289045536) (lf 1153052362329948336) (lf 15772336214)) (node (lf 2147647496) (lf 15906611405) (lf 17249050817) (lf 2147647496)) (node (lf 26391030841352) (lf 51682885550102) (lf 3277139) (lf 26391030841352)) (node (lf 32988905898004) (lf 140202699612375) (lf 12885426216) (lf 32988905898004))) (node (node (lf 1771031555610981269512) (lf 1728707) (lf 2056371) (lf 16912449638)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3326221) (lf 1318945)) (node (lf 3288702989) (lf 4501428942933745877018) (lf 3285391) (lf 3288702989)) (node (lf 8254906427) (lf 141302345441441) (lf 117659824472116) (lf 8254906427)))) (node (node (node (lf 872488965) (lf 106115557187765) (lf 60480052314150) (lf 14228676692)) (node (lf 5704425491) (lf 1712327) (lf 68727664902204) (lf 5704425491)) (node (lf 1466531) (lf 6107603027) (lf 3260721) (lf 1466531)) (node (lf 12819243183) (lf 123709890978005) (lf 138548129792016) (lf 12819243183))) (node (node (lf 4764803079) (lf 11732696719620923932718) (lf 16980484269) (lf 117661971955796)) (node (lf 5838659603) (lf 1794243) (lf 9445881521099734106302) (lf 5838659603)) (node (lf 6912548903) (lf 121510330671253) (lf 3162443) (lf 6912548903)) (node (lf 1466419) (lf 69825364418639) (lf 15033720928) (lf 1466419))) (node (node (lf 9731907719) (lf 141300197728441) (lf 811091) (lf 15033221216)) (node (lf 14698373275) (lf 5436465223) (lf 3162371) (lf 14698373275)) (node (lf 876589) (lf 9076770979996205891734) (lf 3277151) (lf 876589)) (node (lf 9002839869819446395028) (lf 14967038159) (lf 14362001448) (lf 9002839869819446395028))) (node (node (lf 7674638256168252850312) (lf 55531042021381) (lf 16980549813) (lf 17046683755)) (node (lf 4362346513) (lf 1513254010252525584) (lf 3277083) (lf 4362346513)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3187075) (lf 7315365933)) (node (lf 35738222026805) (lf 9445746397716005126304) (lf 12080472116) (lf 35738222026805))))) (node (node (node (node (lf 286727) (lf 8389107771) (lf 59930162274341) (lf 13087801408)) (node (lf 3422740499) (lf 117111747289221) (lf 8389615707) (lf 3422740499)) (node (lf 6510092321) (lf 123709085573265) (lf 3326245) (lf 6510092321)) (node (lf 15906349229) (lf 68725718605909) (lf 98965710602256) (lf 15906349229))) (node (node (lf 4630683653) (lf 139101174472877) (lf 1007723) (lf 819267)) (node (lf 3556941829) (lf 630851) (lf 9445872513900345131196) (lf 3556941829)) (node (lf 29139809902597) (lf 14430150867) (lf 3350935) (lf 29139809902597)) (node (lf 35737416605737) (lf 139103322218701) (lf 12080930868) (lf 35737416605737))) (node (node (lf 13355786375) (lf 17114341567) (lf 13503584176538450182222) (lf 15772319828)) (node (lf 5838659591) (lf 7315529805) (lf 17249067261) (lf 5838659591)) (node (lf 88859811084653856798556166) (lf 9003002017000365523092) (lf 3342667) (lf 88859811084653856798556166)) (node (lf 417811) (lf 15101321435) (lf 1335403) (lf 417811))) (node (node (lf 1216014781417381894) (lf 1597507) (lf 2056437) (lf 835684)) (node (lf 4093812749) (lf 7449862223) (lf 3260675) (lf 4093812749)) (node (lf 1433773) (lf 15101272279) (lf 3195245) (lf 1433773)) (node (lf 4161159190) (lf 53332690051105) (lf 1925160) (lf 4161159190)))) (node (node (node (lf 1597573) (lf 4362575917) (lf 59380406452260) (lf 12885721152)) (node (lf 10403111059) (lf 56630687883271) (lf 17114833147) (lf 10403111059)) (node (lf 15101075617) (lf 123709085556881) (lf 3195179) (lf 15101075617)) (node (lf 7449485359) (lf 6510321749) (lf 116557896908816) (lf 7449485359))) (node (node (lf 10000375941) (lf 4362592315) (lf 2056427) (lf 876611)) (node (lf 5704687637) (lf 745551) (lf 2089087) (lf 5704687637)) (node (lf 55528894275589) (lf 14698569875) (lf 3293509) (lf 55528894275589)) (node (lf 11215841098488869093392) (lf 1826911) (lf 1335363) (lf 11215841098488869093392))) (node (node (lf 1140924423) (lf 35738356260913) (lf 17114718383) (lf 14362116182)) (node (lf 2147663892) (lf 7315628109) (lf 17249067201) (lf 2147663892)) (node (lf 26940786647049) (lf 51682885648454) (lf 3260753) (lf 26940786647049)) (node (lf 32988906012708) (lf 140202833862863) (lf 17046683683) (lf 32988906012708))) (node (node (lf 13892722831) (lf 811075) (lf 2023635) (lf 17046683748)) (node (lf 414364153214615564) (lf 14966972615) (lf 3178761) (lf 414364153214615564)) (node (lf 1417261) (lf 6376087635) (lf 3162479) (lf 1417261)) (node (lf 1573049) (lf 53332622835744) (lf 12080144436) (lf 1573049)))) (node (node (node (lf 1335443) (lf 68723570810925) (lf 60480052543526) (lf 138551351017536)) (node (lf 3556941843) (lf 14430036103) (lf 17114816699) (lf 3556941843)) (node (lf 417827) (lf 15101206673) (lf 3326251) (lf 417827)) (node (lf 4228243471) (lf 68725718556749) (lf 9664512016) (lf 4228243471))) (node (node (lf 13221798021) (lf 69823350956079) (lf 13429720636300764741676) (lf 16913031292)) (node (lf 116558232961156) (lf 1679555) (lf 69827176415294) (lf 116558232961156)) (node (lf 3154452519) (lf 50583239802900) (lf 3227975) (lf 3154452519)) (node (lf 12953460909) (lf 69825498701911) (lf 14362001443) (lf 12953460909))) (node (node (lf 2751537157) (lf 35738154827808) (lf 1007715) (lf 138552827412566)) (node (lf 6107127827) (lf 14832738445) (lf 141304224555201) (lf 6107127827)) (node (lf 26391030824968) (lf 9076798002144061571270) (lf 3162463) (lf 26391030824968)) (node (lf 6936804533563976614036) (lf 14967070935) (lf 548904) (lf 6936804533563976614036))) (node (node (lf 2951623176328392572936) (lf 1859779) (lf 1728691) (lf 17046683750)) (node (lf 270353) (lf 1712209) (lf 3162383) (lf 270353)) (node (lf 7315267629) (lf 14967087323) (lf 3309935) (lf 7315267629)) (node (lf 12819341499) (lf 9445746397716005191888) (lf 123157382692916) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 139101174472891) (lf 1925227) (lf 14362001475)) (node (lf 46732801122323) (lf 1777861) (lf 68727664771132) (lf 46732801122323)) (node (lf 1859747) (lf 5704933395) (lf 3309873) (lf 1859747)) (node (lf 16040583343) (lf 139103322218715) (lf 139647641436176) (lf 16040583343))) (node (node (lf 2617434119) (lf 12953575611) (lf 1135037413930401964) (lf 123159530176596)) (node (lf 188423) (lf 1053962173398220994) (lf 9445881521099733975230) (lf 188423)) (node (lf 56627600613383) (lf 9003002018649834406084) (lf 3195211) (lf 56627600613383)) (node (lf 434227) (lf 12913153249393756520526) (lf 819235) (lf 434227))) (node (node (lf 79174032212100) (lf 7121298999747529801888) (lf 811059) (lf 15033262176)) (node (lf 4093911067) (lf 6376005711) (lf 3187075) (lf 4093911067)) (node (lf 385059) (lf 9076798002144061472918) (lf 3293535) (lf 385059)) (node (lf 9002857884217955877012) (lf 17114587351) (lf 15033172008) (lf 9002857884217955877012))) (node (node (lf 7674638256168252833928) (lf 11953868503918561476612) (lf 16443416757) (lf 17047576702)) (node (lf 6509830161) (lf 15101206735) (lf 3293467) (lf 6509830161)) (node (lf 11879686309) (lf 1810525) (lf 3219847) (lf 11879686309)) (node (lf 4362575931) (lf 9445746397715736690848) (lf 15772057652) (lf 4362575931))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738221977645) (lf 59380406698052) (lf 116561118134336)) (node (lf 3025491222364862709779) (lf 954875284410613892) (lf 8389615675) (lf 3025491222364862709779)) (node (lf 53330676293649) (lf 15101206733) (lf 3211559) (lf 53330676293649)) (node (lf 1433647) (lf 8389369947) (lf 105562780467216) (lf 1433647))) (node (node (lf 4630814725) (lf 139100905971885) (lf 1941739) (lf 1597540)) (node (lf 5704425477) (lf 745549) (lf 9445872513900345000124) (lf 5704425477)) (node (lf 55528894308389) (lf 14295916691) (lf 3178821) (lf 55528894308389)) (node (lf 26941055115281) (lf 139103053717709) (lf 12885426211) (lf 26941055115281))) (node (node (lf 10134610055) (lf 17114325179) (lf 13503516619794991923246) (lf 138552693194836)) (node (lf 14429642899) (lf 5436448781) (lf 141304359002337) (lf 14429642899)) (node (lf 26940786663461) (lf 9003002018649834291348) (lf 3178833) (lf 26940786663461)) (node (lf 12550840499) (lf 123710025162959) (lf 1925283) (lf 12550840499))) (node (node (lf 1216014783430647814) (lf 565315) (lf 2007251) (lf 876644)) (node (lf 6241296397) (lf 14027448519) (lf 3293443) (lf 6241296397)) (node (lf 1417379) (lf 15101272277) (lf 3244397) (lf 1417379)) (node (lf 3355754518) (lf 53332622934096) (lf 16912449576) (lf 3355754518)))) (node (node (node (lf 1204359) (lf 68723839311917) (lf 61029808365639) (lf 12885737536)) (node (lf 7748434236364146507923) (lf 12027664488512300269574) (lf 16980599003) (lf 7748434236364146507923)) (node (lf 123708011454609) (lf 1843409) (lf 3244331) (lf 123708011454609)) (node (lf 4228243495) (lf 68725987057741) (lf 117657408552976) (lf 4228243495))) (node (node (lf 11074117765) (lf 69823350956091) (lf 1941613) (lf 1925187)) (node (lf 117110136283283) (lf 745539) (lf 69826438225983) (lf 117110136283283)) (node (lf 88255274378863047984037892) (lf 1744981) (lf 3342661) (lf 88255274378863047984037892)) (node (lf 11215908654132681342992) (lf 53332690034775) (lf 1597603) (lf 11215908654132681342992))) (node (node (lf 22541129293831) (lf 35738289143856) (lf 2105581) (lf 14362132566)) (node (lf 1476558856) (lf 14832771277) (lf 141304358772929) (lf 1476558856)) (node (lf 26391030841380) (lf 51682885648406) (lf 3293521) (lf 26391030841380)) (node (lf 32988906012692) (lf 15101321423) (lf 17046986878) (lf 32988906012692))) (node (node (lf 113811198713999) (lf 1614019) (lf 2023603) (lf 876646)) (node (lf 10805797015) (lf 16040714439) (lf 3227913) (lf 10805797015)) (node (lf 3288703013) (lf 8255168603) (lf 3211631) (lf 3288703013)) (node (lf 4228358203) (lf 53332488618016) (lf 13087703092) (lf 4228358203)))) (node (node (node (lf 1597587) (lf 8389107765) (lf 495452590436827174) (lf 139650862661696)) (node (lf 5704425491) (lf 14564253893) (lf 2072701) (lf 5704425491)) (node (lf 811043) (lf 1728595) (lf 3178801) (lf 811043)) (node (lf 7449600047) (lf 8389369941) (lf 9664552976) (lf 7449600047))) (node (node (lf 1543577607) (lf 8523341883) (lf 13429788191944845393964) (lf 17046683715)) (node (lf 1237015) (lf 1695939) (lf 69826371108926) (lf 1237015)) (node (lf 56628003282983) (lf 46734747664404) (lf 3293511) (lf 56628003282983)) (node (lf 11879686289) (lf 69825498701903) (lf 14362632278) (lf 11879686289))) (node (node (lf 2751602697) (lf 106115557171377) (lf 1007699) (lf 139652339056726)) (node (lf 1270064576834265106) (lf 8707854109071898083468) (lf 17248821441) (lf 1270064576834265106)) (node (lf 385069) (lf 8191327264458147414166) (lf 3211615) (lf 385069)) (node (lf 9002857885867424759972) (lf 17114587355) (lf 1597480) (lf 9002857885867424759972))) (node (node (lf 7674566190327676371080) (lf 1613893) (lf 9224480056518695862450) (lf 16912449643)) (node (lf 532513) (lf 53331750412305) (lf 3211535) (lf 532513)) (node (lf 4094009381) (lf 16846135515) (lf 3342703) (lf 4094009381)) (node (lf 9224227824150620029082) (lf 8302034753247350751392) (lf 12080414772) (lf 9224227824150620029082)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 893035) (lf 14362894422)) (node (lf 172037) (lf 1777873) (lf 68726725247036) (lf 172037)) (node (lf 1351717) (lf 6107619411) (lf 3326257) (lf 1351717)) (node (lf 1450033) (lf 139103053766869) (lf 327715) (lf 1450033))) (node (node (lf 4764917767) (lf 140200686117051) (lf 1957999) (lf 14227898452)) (node (lf 5838659591) (lf 1679437) (lf 9445881521099197104318) (lf 5838659591)) (node (lf 3154436103) (lf 8117540287063797563540) (lf 3244363) (lf 3154436103)) (node (lf 3959857203) (lf 12913288357382577635406) (lf 1335396) (lf 3959857203))) (node (node (lf 5167521805) (lf 9445602264933595545776) (lf 679987) (lf 15772418144)) (node (lf 4093911061) (lf 7449747535) (lf 3195139) (lf 4093911061)) (node (lf 483375) (lf 9076798001593970114710) (lf 3318163) (lf 483375)) (node (lf 9002857885867424645268) (lf 17114587343) (lf 819240) (lf 9002857885867424645268))) (node (node (lf 1543675923) (lf 11953940561512599404548) (lf 17114783959) (lf 139654889193596)) (node (lf 6510092321) (lf 1712335) (lf 3178789) (lf 6510092321)) (node (lf 11879686285) (lf 53332555817045) (lf 9663963152) (lf 11879686285)) (node (lf 68723839311931) (lf 9445746396616225063072) (lf 138550545711156) (lf 68723839311931))))) (node (node (node (node (lf 1106053) (lf 4362575925) (lf 59380406698020) (lf 117660629778496)) (node (lf 10134659219) (lf 1630279) (lf 8523833435) (lf 10134659219)) (node (lf 12953329809) (lf 1712333) (lf 3309863) (lf 12953329809)) (node (lf 3288719399) (lf 53332555767885) (lf 9664225296) (lf 3288719399))) (node (node (lf 10000343173) (lf 1135012671898730668) (lf 1958123) (lf 835651)) (node (lf 5704687637) (lf 876621) (lf 9445872513899808129212) (lf 5704687637)) (node (lf 55528088969221) (lf 14698602707) (lf 3195205) (lf 55528088969221)) (node (lf 35737416605713) (lf 1008927827197329612) (lf 12886237248) (lf 35737416605713))) (node (node (lf 13355901063) (lf 17114325167) (lf 13503584176538449985582) (lf 139652204838996)) (node (lf 14429642887) (lf 6241755205) (lf 141304359002305) (lf 14429642887)) (node (lf 22542605918217) (lf 1761367) (lf 3211601) (lf 22542605918217)) (node (lf 12148170899) (lf 140202833862871) (lf 16912449571) (lf 12148170899))) (node (node (lf 9731956871) (lf 581699) (lf 2007219) (lf 1925220)) (node (lf 270233571573268492) (lf 14966989007) (lf 3326211) (lf 270233571573268492)) (node (lf 1532067) (lf 1794139) (lf 3309933) (lf 1532067)) (node (lf 4161060886) (lf 53332622934048) (lf 17046683688) (lf 4161060886)))) (node (node (node (lf 1335431) (lf 8389140541) (lf 61029808136231) (lf 12885778496)) (node (lf 1220629) (lf 12027736546106338197510) (lf 16980598971) (lf 1220629)) (node (lf 303139) (lf 15101206673) (lf 3260715) (lf 303139)) (node (lf 3154436111) (lf 6510321741) (lf 123154966773776) (lf 3154436111))) (node (node (lf 11074183301) (lf 4362592303) (lf 68726792429645) (lf 1597547)) (node (lf 117110136283269) (lf 12175328519692063703106) (lf 69827176546398) (lf 117110136283269)) (node (lf 88255274414894044026257412) (lf 51132995510293) (lf 3162439) (lf 88255274414894044026257412)) (node (lf 12953460911) (lf 69825498701915) (lf 14227767331) (lf 12953460911))) (node (node (lf 2751537159) (lf 35738289143840) (lf 2105521) (lf 14362173526)) (node (lf 2147663880) (lf 14832738501) (lf 17249050849) (lf 2147663880)) (node (lf 22542538801160) (lf 47834259308566) (lf 3342673) (lf 22542538801160)) (node (lf 29140413874196) (lf 17114603743) (lf 12080021544) (lf 29140413874196))) (node (node (lf 44533509398541) (lf 1630403) (lf 2056403) (lf 1925222)) (node (lf 10805764239) (lf 16040845519) (lf 3195149) (lf 10805764239)) (node (lf 4094042157) (lf 6376087579) (lf 3244399) (lf 4094042157)) (node (lf 4094124083) (lf 123709890961617) (lf 116560312827956) (lf 4094124083)))) (node (node (node (lf 873787397950718084) (lf 8389107757) (lf 56631426072614) (lf 14227767363)) (node (lf 3556941843) (lf 1630405) (lf 68727664902236) (lf 3556941843)) (node (lf 1351843) (lf 5839167571) (lf 3211569) (lf 1351843)) (node (lf 4058562945784431820814) (lf 8389369933) (lf 15771762704) (lf 4058562945784431820814))) (node (node (lf 2617319431) (lf 8523341871) (lf 16980484301) (lf 17047249022)) (node (lf 188435) (lf 1794255) (lf 9445881521099734106334) (lf 188435)) (node (lf 2751782919) (lf 50583239688212) (lf 3342663) (lf 2751782919)) (node (lf 12953460881) (lf 69825364451415) (lf 15033172003) (lf 12953460881))) (node (node (lf 9740061023700435124228) (lf 106115557171361) (lf 1007667) (lf 15033204832)) (node (lf 14698111123) (lf 1695823) (lf 1157564759124213952) (lf 14698111123)) (node (lf 483373) (lf 9076798002144061571222) (lf 3244383) (lf 483373)) (node (lf 9002857885867424759956) (lf 140202699579599) (lf 14227767336) (lf 9002857885867424759956))) (node (node (lf 7674638247921714299016) (lf 55531042086981) (lf 16980549845) (lf 16913358972)) (node (lf 794657) (lf 53331750395921) (lf 3244315) (lf 794657)) (node (lf 7315234853) (lf 14832853147) (lf 3252619) (lf 7315234853)) (node (lf 1548349) (lf 9445746397716005191840) (lf 12080431156) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 909419) (lf 15033172035)) (node (lf 434197) (lf 972891882010476680) (lf 139104127525053) (lf 434197)) (node (lf 29140078370853) (lf 5839151123) (lf 3211583) (lf 29140078370853)) (node (lf 35737416622121) (lf 123709890928845) (lf 1335336) (lf 35737416622121))) (node (node (lf 4765048839) (lf 12953575599) (lf 69826438291535) (lf 14227914836)) (node (lf 712727) (lf 5436448837) (lf 9445881518900173848766) (lf 712727)) (node (lf 6912598055) (lf 9003002018649834406036) (lf 3260747) (lf 6912598055)) (node (lf 3557187603) (lf 123710025195735) (lf 835619) (lf 3557187603))) (node (node (lf 9887797121270329483268) (lf 9445602264933595480224) (lf 67076786634802) (lf 138553498501216)) (node (lf 6241394709) (lf 6375989319) (lf 3227907) (lf 6241394709)) (node (lf 876591) (lf 123709622509781) (lf 3342687) (lf 876591)) (node (lf 4228177943) (lf 1843297) (lf 835624) (lf 4228177943))) (node (node (lf 3422724115) (lf 14295867589) (lf 2056315) (lf 3422724115)) (node (lf 4362346513) (lf 14027448465) (lf 3227941) (lf 4362346513)) (node (lf 12684992677) (lf 68725987057755) (lf 10939924496) (lf 12684992677)) (node (lf 4094124085) (lf 6913040483) (lf 139650057355316) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2614483b10695 0x74e0e9846703b9 0xd320eec4810965 0x11541984467862e) (w 0x9040b4467f892e 0x11ec142423d847a 0x12a423184a68483 0x6ec05381cc894f)) (q (w 0x11f41eb83528953 0x105c22d81e48d03 0x13c02980048d07 0x8dc09981e08d0b) (w 0x13f4286812d02c2 0x136426f84db09c2 0x2fc0654687800a 0x11ac23784b68d13))) (q (q (w 0x1a3622b81e28d17 0xcf2347c45d0699 0x78a19ec34508ca 0x122c25043458376) (w 0x120424d469188ee 0xd54235835a8d27 0xd6e1e2829106ab 0x2bc34ac2810681)) (q (w 0x1a6604f81cc8d2f 0x42c309469b840e 0x8fc0b4469d8cbe 0xffc208469f8476) (w 0x122c26384a48d43 0x1a962bd853a8d47 0x1a8a353c48b0949 0xfda354c22108f2)))) (q (q (q (w 0x1aae08583cf099a 0x12ba356c2430975 0x6ec0e746af8902 0x1ace1e483568d63) (w 0xcda35ac455095d 0x9fc19d46b78716 0x1aee24084b08d73 0xd5235ec48b0945)) (q (w 0x131435346bf8526 0x64c0c781e08d83 0x64e13f833c831f 0x17ba1f4c3ab07d1) (w 0x39a361c47908ee 0x15742a040198032 0x39e0b082af0a22 0x88c213844b02d1))) (q (q (w 0xa4c00b46c58436 0x1b2623b84a48d8f 0x1b2e23c82210949 0x144e0b084e90a25) (w 0x942366c45b0811 0x9bc36346cf8462 0x1b461ff84088d8f 0x12ca369c42d094d)) (q (w 0x12341bc46d5890e 0x1b661d183f28daf 0x1b02288c51102c1 0xfea360c4770742) (w 0xdd423a46db879e 0x1b7e11881e08dbb 0x111415786a50ad9 0x1b8e24584b68dc3))))) (q (q (q (q (w 0x1434372c57709bd 0x8940b446e7800a 0x1b9429e46e9843a 0x72a372c2af000a) (w 0x15dc29e46eb8376 0x1bbe22984068ddb 0x782378c3b30695 0x13a427346f38376)) (q (w 0xcc422c840489cf 0x1bd6240849689d3 0x11d237bc4590669 0x124c0b446f9891a) (w 0x1bee05f83508927 0x1bf627084df0009 0x1bfe0e7845d0665 0x126a380c055019d))) (q (q (w 0x144c2ba47038412 0x1c1e16484968e0b 0x732373c6e702c1 0x29c381820908ae) (w 0x143628681608e07 0x125a384c45b03c1 0x1012385c33308aa 0x3c4068470d88a6)) (q (w 0x14f629e82ae8e1f 0x126a10cc21902d1 0x1c4e198871188aa 0x73a0bfc17f03ad) (w 0x6e40ed4715814e 0x138426f86848e2f 0x138622b84b289bf 0x136626d84d90009)))) (q (q (q (w 0xf9a26dc38b0665 0x3dc1f346858716 0x124e21584928e33 0x33a38dc0550b19) (w 0x23c065471d8176 0x12e2390c0b50e3f 0x8b438247238916 0x12bc2598195088a)) (q (w 0x1c960dd81e48e0b 0x1c9e1a7845d03c9 0x126a394c0a301a1 0x24c065472b88ae) (w 0x17641d985e68e5b 0x1cc60dc81d88e5f 0x1552399c32306ad 0xef4352c2af0d4a))) (q (q (w 0x1cde0d482528e6b 0x163a10cc21f0431 0x3c41fc473980aa 0xf241fa473b86f6) (w 0x1cfe13a833c8e7b 0x101a3a0c3230681 0x1d160e7874388b6 0x1d1e1a784590821)) (q (w 0xcca034c06900f1 0xc3414f4749872a 0xf3c25d474b86c6 0x1d3e1ff84128e9b) (w 0x151c293c57b0a4d 0x1d4e1ca849a8ea3 0x110407347558902 0x116420b4757887e)))))) (q (q (q (q (q (w 0x1d6e18283fc8eb3 0xf241fd475d8746 0xc041e283fa8ebf 0x1d8e21e84108ec3) (w 0x1cca3acc759069d 0x139c002473386be 0x1d961e3835489cf 0x762033c06700f1)) (q (w 0x10f4260417f82fe 0x83c34947678452 0x1dae1ff84168ed3 0x12e23b6c06b05e1) (w 0xe8419f476f8926 0x88c10d81688ee3 0x12ec22584928ee7 0x1bb42944775897e))) (q (q (w 0x12ea376c27d055e 0x124e2498169048a 0x12f625e8469097d 0x45c01681810261) (w 0x6061398400805b 0x902142c26d0509 0xd8c1ad424184da 0x1006212843a86b7)) (q (w 0x10d2098c1170261 0x10742194435883a 0x50e08881428867 0x9f2190c2690641) (w 0x99c146427d84ca 0xa3e133828e851b 0x9ea21dc41f088d 0x107c221427b84ca)))) (q (q (q (w 0x111620f84448887 0x4ba096c10f0259 0x107c3ab412f821e 0x12fe0878686888f) (w 0x12272c4e50009 0x138c00244dd89ba 0x138e2848160800b 0x582284c50b02c1)) (q (w 0x14e415741618a1e 0x143e29d82ae8a17 0xaba29cc53f055d 0x150c157453b8a82) (w 0xc862a88320855f 0x14ba279c57909e5 0x15e42a9452f8af2 0x15062bc856a8a7f))) (q (q (w 0x142a271c57909c5 0x15ec277450b8af2 0x150e2bd856289df 0x142226ec57b09b9) (w 0x15ec28745098af6 0x13b62bb84ec8a1f 0x14a227fc57709fd 0x15dc29945298aee)) (q (w 0x14662b885188a67 0x122a5c5710a95 0x15c40b040058ae2 0x14e62b8853882c3) (w 0x14aa27dc55d09f5 0x157429a452b8aba 0x15362ae854c8a6b 0x13922a8c55d0ab5))))) (q (q (q (q (w 0x157429d44e58aba 0x140e29185028a77 0x1472278c52309e1 0xad400b451d8a46) (w 0x9c61388016856b 0x5a136c26d002d 0x98c00b45238c5e 0x9be137801684c7)) (q (w 0x5a139c273002d 0xae400b42b38566 0x154e2ea80168573 0x5a2adc625002d) (w 0x180c00b455d8c32 0x15ae31980168ac7 0x5a2b8c637002d 0x18a400b45778c3a))) (q (q (w 0x15ee31080168af3 0x5a2eac5ed002d 0x5415d40178b12 0x16262d682ba802b) (w 0xaea005c00b0575 0x17142c440118022 0x60608d81808577 0x98a291c5c30a45)) (q (w 0x46c13942638b56 0x154e2cf855284e7 0x15722adc5bd0ab5 0x169c2b1455d8b62) (w 0x15ae2e4856a8ac7 0x15da2b8c5cd0ae1 0x17042bc45778b6a 0x15ee2dc857a8af3)))) (q (q (q (w 0x5a2c4c5a30ba9 0x4943a240178afe 0x16b6092840a8aff 0x171609286cd0395) (w 0x17560df81bd0dcd 0x17b60e881cd0246 0x7640bf80290261 0x180e10382528053)) (q (w 0xfca30cc1bb0399 0x18861e5861d8602 0xd0a312c1250395 0xd841a0462984ea) (w 0xbe01781d48c5f 0x18ce18d83190dc9 0x34231bc0a1066d 0x13c31946878142))) (q (q (w 0x4d409d86e68d9b 0x1d1624584ba826b 0x1ea3abc1070b15 0x47401681530092) (w 0x1dde05b86fc80f7 0x14423bcc1390825 0x77c11a814d0242 0xebc36a477b846e)) (q (w 0xdc624383708dab 0x1d3a3bec09d01a1 0x77c0a8477f8272 0x2dc3724781819e) (w 0x444087814c8f07 0xca4062808c8f0b 0x1e1e05083328653 0x41c2c847898716))))))) (q (q (q (q (q (q (w 0x2dc272877a8f17 0x1e040658053009e 0xccc02986cc8ef7 0x1b361c580a101a2) (w 0x139a3c6c2c9066d 0x29404a878f8176 0x32a3c8c0d1019e 0x139a3c9c0b7012a)) (q (w 0x1e4c3c88053009e 0x2dc0e181e28f23 0x1e5e099850c8f2b 0xf9a3ccc37d0661) (w 0xdf61be879b875e 0x11f43cec3db0e89 0x1e8623e87448f3f 0x13023d1c45d03c5))) (q (q (w 0x123c25247a587b6 0x1ea612187a08f4f 0x1e6a3d5c4c707b6 0x31c136479b8702) (w 0x1eb623681c706ae 0x76c03d817b0261 0xa041f383ab0f5a 0xc8c19f834106f6)) (q (w 0x49c13d407b86c2 0x3a20bdc405080e 0x82c12947ad8122 0x2dc04880ca8f5f) (w 0x1e0426f850c8f63 0x82c128822b045e 0x137e3d8878504a6 0xffc3d9c139082d)))) (q (q (q (w 0xeac12184bc8f6b 0xb4425247b7887a 0x1eee14886808f73 0x13923dec3a50d71) (w 0x542b147bf8122 0x7823e0c00b0022 0x442b847c388ae 0x19a3e2c67b0016)) (q (w 0x90c12f405980b2 0x45420385ba8f8f 0x2ec3bb47c9821e 0xc8c1b083568eef) (w 0xcfc39083568f97 0xfb41f5837b0756 0x31c35f47218646 0x33c04e878e8d7f))) (q (q (w 0x14823c7c0d10f62 0x1f360f6823902c2 0xcfa3e7c423092d 0x120c39a47d186c2) (w 0x12c23e9c6930936 0x14ec39a851103da 0x1f5e0e0845e8fab 0x80c3ecc4850935)) (q (w 0x1f7623e84c08fb7 0x1a5a3efc08f0681 0x62c258469788f6 0x99419847e18312) (w 0x62c25a47e384d2 0x131c35e47e58312 0x44401d84d88fcf 0x25420180cf029e))))) (q (q (q (q (w 0xccc1988055014a 0x142c2a6831905f2 0xb6c21a85610ace 0x1f8c1f683e70586) (w 0x2560b980f7083a 0x12c43f4c43d08a1 0x5640af81ac8fd7 0x57e3c882ae82b3)) (q (w 0x1f9c21c823d0f41 0x1fbe04780d08fdb 0x74a3f8c7910a9d 0xec0a747f383d6) (w 0x1a1a3fac04f019e 0x1fc417c87f780aa 0x3dc1f683e705b6 0x13a413b87c90fc6))) (q (q (w 0x150c28b4095812a 0x5cc16181ad086a 0x142c2b084348fe3 0x10740b982c30ff3) (w 0x1ff6029814e8ff7 0x97a3fcc41d0ff1 0x5cc3fc47ff8d3e 0x61c3e187e09003)) (q (w 0x132c3e347c38312 0xffc22284ae8f8f 0x138c28a480388a6 0x8c2054805835a) (w 0xbe42858544900f 0x202e11a81e09013 0x116c0b68145100a 0x203615f84050816)))) (q (q (q (w 0x149c287826b02f5 0x782407c2f90a8e 0x1014205845b028a 0x153c28e81589023) (w 0x204415f82f9101e 0x1fc4268825f0452 0x566124819d0f86 0x203a409c2351009)) (q (w 0x16543f8880d901a 0x56408387c30afa 0xb6c1d782210492 0x15f60b9843482b3) (w 0x5ec1ff87c70ce5 0x151c29385430afa 0x16560ce822105f2 0x5b40c485190359))) (q (q (w 0xef420588110ab2 0x165415282bf0586 0x1ea228cc24905b6 0x1464083859b09a2) (w 0x202a0acc1590756 0x102427181450382 0x16a4132826b0ac2 0x146620e87f9086a)) (q (w 0x8c13d84e70a59 0x49c372455984ca 0x1014205842104d6 0x2ec28c87c90ab2) (w 0x1e3a2cac3af00fa 0x1f9c2b486350b96 0x88423c842d086a 0x1cd41b780ea8dcb)))))) (q (q (q (q (q (w 0x2044210826b0f9a 0x1b943e48559080a 0x33c03e80bb0b2a 0x6940d082f701a2) (w 0x9240ac805500de 0x1be1f683e705b6 0x15f4407842102f5 0xbe42a385270a86)) (q (w 0x1b7c409881082b3 0x114c0b681450fc2 0x101420587c908b6 0x56415382bf0586) (w 0x3442ca80ce854f 0x6940d0859585ee 0xb6c1d782a700aa 0x1b9626186e2854f))) (q (q (w 0x202e067814903c9 0x102c409c02301a1 0x2ec26e812700a6 0x5ec22d880b016e) (w 0x149c2a1857d0f92 0xbe40ac8547055a 0x13742aa83bc8a4f 0x202c05b80bb0aab)) (q (w 0x102c3e4845b024e 0xa9415f82c3080a 0x205616d85270546 0x185405a847d0f95) (w 0x1540d480cf0c0a 0x25403782a7102a 0x3dc1f383ab07da 0xa9e08e871680df)))) (q (q (q (w 0x1e8238bc421080d 0x1dfc30648158986 0x130c23e86e3087a 0x7ec28848178c2a) (w 0x165240cc24f09ca 0xb6c4068055034a 0x9240d2c7c3075e 0xebc3fd85c70cea)) (q (w 0x12c22cac63105b6 0x206e244880d888a 0x8c440882bf0a4d 0x1fec2ca86130352) (w 0x149e31882db075e 0x5242cac45b082d 0xa1c067880b0ce2 0xd843e58353016a))) (q (q (w 0x149c33e847d0646 0xf9c1d5806f0c8a 0x1be04a80f707da 0x10bc0d6851d055d) (w 0x125c3f0816f083a 0x120434983af076a 0x6240c381e6812b 0x20140f7845e8a3b)) (q (w 0x9a42d4862b04d6 0x1a4c04a87e102de 0x6240f040958902 0x16a620e87ce8a4f) (w 0x1b7c0a780550129 0x1e440888113021e 0xb6c2d487e3055e 0x125c21783af07da))))) (q (q (q (q (w 0x135c3f5462b8902 0x12540ce82490496 0x117a26bc4810956 0x1f540e0844507fe) (w 0x15ce29d857301ce 0x1f3e088810f029d 0x15ce29c83210ae5 0x102422f847b054d)) (q (w 0x15cc134826b0c2e 0x1f405d87cf0ab2 0x15406880cf011e 0x10bc31584d7012a) (w 0x1f840fb816f085a 0x120434983af092e 0xb6c17985a907be 0x5bc24e409587da))) (q (q (w 0x1b3226bc431054f 0x1f8c1f682db0b52 0x10bc13b84e88ae7 0xbe22b9c5730c57) (w 0x6b428d87d58a9a 0xb6c26b857302b6 0x14422b9c62b07da 0x1f4c0fe87d58faa)) (q (w 0x20463f182db0b52 0xfb23ecc1fd0fb1 0x10542df48119022 0x14bc2a0828d0876) (w 0xc08a82f90a8a 0x15cc0cf88110222 0x18ac1f682db09ae 0x1f6c40240038fee)))) (q (q (q (w 0x1eb22b9c4d70b52 0x151c27784dd00be 0x13be029804f05f2 0x1eb637e854905f1) (w 0x53c05b81270176 0x1cd41b784ef019e 0x1f1a408c2db0b52 0x18d410c881d820e)) (q (w 0x16ac31686010b0e 0x105431348119022 0xfb220ac26704d6 0x1c3424b48119022) (w 0x2042386c42f057e 0x6742b98185030e 0x3dc1f6870d09ae 0x9ec295851a8ae7))) (q (q (w 0x4540ad8409035a 0x135c2b98001021e 0x146e07b83ed0e1a 0x1c3416d85a90fa9) (w 0xbe22b9c7d907da 0x102413d87518ea2 0x15cc000810f022a 0xb6c26b851b033e)) (q (w 0x607b83ed0e1a 0xab404e80bb0df9 0x14442868551077a 0x1f3c03e85a90fb6) (w 0x1540d080d1019e 0xb6c04a80030002 0x1bc26b80f707da 0x1be1ed86148003)))))))) (q (q (q (q (q (q (q (w 0x1c6228dc11d0fe5 0xf420b40018002 0x62c0c3874e8aa3 0x137405d880a8ae7) (w 0x6b440285170382 0x204640b86128fab 0x205e02980a501a1 0x18ca40fc3ff080d)) (q (w 0x1f8c199833704ee 0x11e411087ec9043 0xb7c17184108fdb 0x204e02988129047) (w 0x344067807d09cd 0x1542412c14b024e 0x8c20445518076 0x1fc42034827824e))) (q (q (w 0x202c28e814b08b6 0xafc13d4829819e 0x20b6161857c9057 0x1f22417c3db0cf9) (w 0x7820adc15b0fe2 0xffc20248318452 0x201e09388069067 0x15a426c88250ff9)) (q (w 0xa9417c47fd8ac2 0xb2c20542ab8556 0x24437e4835858e 0x134430048378a7a) (w 0x39403948398c62 0x39619187d080e7 0x2ec41dc0b709b9 0x49c0d680cf0a2e)))) (q (q (q (w 0x20f6087816d0296 0x108440987831015 0x1f24203840b08b6 0x1e0e3fa88351002) (w 0x137427a806500e5 0x33c06880bb016e 0x43c0a58127107a 0xf841b483b50f06)) (q (w 0xb74222407387c6 0x204c37e84af0ade 0x102c3fa80b708a6 0x20f4414881f080e) (w 0x56e3e187f102b6 0x5ee0bd832f0809 0x14b42ba882d1006 0xb040a288250ffa))) (q (q (w 0x1e0c0ef86d487c3 0x2ec05b83e1029e 0xbd406780d10f9e 0x56e1f5815b00aa) (w 0x20e43e1807301ee 0x1f0c03942f58002 0x76c23884a480e7 0xf8e23c822107c3)) (q (w 0x403987e502b5 0x884369407381ee 0x18c4300815b880a 0xbd4039826504d6) (w 0x2002039c00106f6 0x15b440642cb8596 0x1084073850f045a 0x20d4203881f08a6))))) (q (q (q (q (w 0x23c0f5873085eb 0x52c0a280d10dbe 0xb2c3e482f5023a 0x9240008369076a) (w 0x1cc0d1819f0206 0x144c2b4473188f2 0x12ba3c1c41d0afa 0x12ba3e7c423083e)) (q (w 0x39c16e817b08a6 0x1e0c289852d0702 0x1fcc0fb824f045a 0x43c0a580d1011e) (w 0x68c0cf8249023a 0x1f3c08183eb0582 0xb2c11686d48fe3 0x114c38248038f06))) (q (q (w 0x1f3c4018407103e 0x114c3c184068e0b 0xb7425a84af045a 0x1b7a382c2c10e0a) (w 0x1fc438281110226 0x40c000873107d6 0x1cc603981a3033e 0x12c422283ff02f5)) (q (w 0x15b4294822d0912 0x5ee287853d01ce 0xe1c322847b01c9 0x52c068808f02f6) (w 0xda41da82cb05ea 0x68c0cf810306f6 0x12ca165c5c70cea 0x1c12222c22d0912)))) (q (q (q (w 0xb2c382c3eb0fe2 0x40c00087310b8e 0xb2e03981a3033e 0xa8c15685190809) (w 0xb2c154826504d6 0x1ce039819f0346 0x19d430786a90cf1 0x130c26886148597)) (q (w 0xcbe19785588a33 0x146430984cb0cf9 0xe041c782ae8a33 0x33c05b80bb09ce) (w 0xf8623c83e08e63 0x1dfa3f8c06f1021 0x19c425e8803887a 0xf8c33e882f0486))) (q (q (w 0x52c068808f0fe2 0x1fc628c837b023a 0xcba406c47b0c89 0xcbc20448118122) (w 0x202c065845b0386 0x102a409c8350fea 0x1bf42b2857d065e 0x204c05b88350fea)) (q (w 0xcbe068809d01a2 0x62411c81570fa9 0x15f4203845b03c2 0x52400287fd0a42) (w 0x2dc197805300aa 0x1fc43fa88351026 0x1cc1bd82cb01ee 0x1aa42d242cb8002)))))) (q (q (q (q (q (w 0x18d2197c5c70b96 0xb2c31886010d52 0x1cc000837b065e 0xcbe1ff85508597) (w 0x102c2be80910ff9 0x33c06581491022 0x93a0a4c8350fea 0x130c3ce456583ee)) (q (w 0x19d433c85a588fa 0x93c114822b0a1a 0x23c37e81d303ee 0x33c06880b70176) (w 0x67c08e814b024e 0x7ec12741d38346 0x1084288879d8456 0x13942b4857d080e))) (q (q (w 0x20d40d1819f09ce 0x1df6029877c8afb 0x1fd40a480b70afa 0x1cc00081eb03a6) (w 0x52616581030492 0x130c245842d0941 0x172c3e481d388f2 0x74c20242cb8b8e)) (q (w 0x99413586310c6a 0xdec03982cb0292 0xb7425740738002 0x1c5a0a4c3b507d6) (w 0x5bc24c41d3883a 0x8b412742cb8862 0xef417c83ea8afb 0xce019826c8b8f)))) (q (q (q (w 0xb2e21886ef0595 0x6000839100e5 0xcfc14980ad0ab5 0xc8c1b083590d2e) (w 0x1f422e5c0b500e7 0x1bbe19180cb011e 0x206238bc4390261 0x19ac068823100a6)) (q (w 0x1cc19f847d011e 0x188c2dd866506c2 0x2ec05b80b50646 0xdec0cf81a30dde) (w 0x14c3c7407388f2 0x14f415786fd0f93 0x1bbc3d881490176 0x19ac23f8381071e))) (q (q (w 0x88426886a3094a 0x16ec33280730c16 0x1ce23c837b0c46 0x52238ec04f0e39) (w 0xe2c31e47f188fe 0xe4407b866900e6 0x1f2c31e40738002 0x204e010814e8ffb)) (q (w 0x14c33180d10272 0x188c2dd80b709ca 0x14c27248198e3a 0x206440580cf0386) (w 0x188c2dd86650a22 0x67c081879d0e3a 0x4bc3fa479d8346 0x144428684e509fe))))) (q (q (q (q (w 0x16ec3e484e689ff 0x1f2605b871d0c46 0x106422d84ad03c1 0x198c09c828d082e) (w 0x14dc3fe847d0cd6 0xeac38e80b50f92 0xaac06a47c985b6 0x5bc27b854901d6)) (q (w 0x15440286fd02e2 0x33c0e081c300a6 0xfb43e4851d1016 0x16ec332871d07ce) (w 0x156a075c79d0c46 0x5c600580150022 0x403980f701d5 0x1214219849681d7))) (q (q (w 0x6b60d684ff05ee 0x19aa153c173054d 0x1f0c10c878b0f8e 0x16f40ce81850342) (w 0xa9c0d644ff8cce 0x97c0b5869e835b 0xabc17b878b0faa 0x13443d4866b06fa)) (q (w 0x13fc0d686690442 0x199433385bd0392 0xfb416d83ab0c16 0x137428b87910ad2) (w 0x1c742dd86230f26 0x3dc40b819d07ce 0x4039879d01d6 0x49c02981528003)))) (q (q (q (w 0x9d41b0833a80e7 0x190420284790646 0x3ae20e84210cea 0x20d40ef88110195) (w 0x4840bc814d0816 0x171a0b5c71d0f0a 0xe3c2a2855f0552 0x138c289838109be)) (q (w 0x1541c880eb02d6 0xdec3c0822f0462 0x94c12881ed0f0a 0x2032075c0010716) (w 0x2bc2b5416b88f2 0xd520efc645035b 0xa4c00880b507a6 0x23c056826d0196))) (q (q (w 0x1a5c3de833f0676 0xc8c30885a706c2 0x181437e853d05ae 0x1c7430986010c1e) (w 0x5ac3e842a982d6 0x41c03344ff8646 0x16640ef8311036e 0xbac0a487c480cf)) (q (w 0x1c841ac87cb05f2 0xc8c234847f091a 0x134425241df86c2 0xcec13f854903be) (w 0x19c351832306c2 0x32c05a80ad02d6 0x19a0efc4ff011e 0x13fc05681df0442))))))) (q (q (q (q (q (q (w 0x20e40ad40678dfa 0x56e132826b0c62 0x1a8c25287f10c8d 0x191429e84d10442) (w 0x19a0efc16b0c82 0x1bf40ef804900aa 0x19e154815b0e3a 0x19c068808f09fd)) (q (w 0xaa40ad86fd03be 0xe441c0838f0f62 0x438e878500e6 0x146a033c0eb06f6) (w 0x3ae0688153011e 0x19e07b838b00cd 0x754019c1170065 0xd54236829303d6))) (q (q (w 0x2d41b087cb0676 0x39404780ad0196 0x56e19183e70756 0xf9c05a83ab06a9) (w 0x158c14982a98196 0x1a5c19f808f015a 0x56c0fb825306c2 0x137c302415b8646)) (q (w 0x56e0ad86170c82 0x56a175c6110f81 0x94a0adc0670002 0x5ac30284ff841e) (w 0x56e000815b08f6 0x15e228dc11d0815 0xaa414382930f6a 0x23c05780ad06c2)))) (q (q (q (w 0x85c3cb455f81ca 0xbe402a87d302a2 0x1c743d886fd0a92 0x1f6c1f683e705b6) (w 0x185c2d7870d0b8f 0x1c861f680730c82 0x77c12f82f70ead 0x5a437e869f035e)) (q (w 0x123c21c871d0f62 0x191c25284a7075e 0x191411086a309a2 0x1cc1f683e70e42) (w 0x16c430b85af0c86 0x56c03380010abe 0x77e26584ba82b7 0x56c23d872102d5))) (q (q (w 0x1f4a0adc0670002 0x13a22afc0eb03ee 0x1eb2274c2bf0586 0x34418d804f00aa) (w 0xb6c27480a10666 0x205c3f183ed07ce 0x19c00085af8f0a 0x1c20adc15b0e43)) (q (w 0x20bc356406580ca 0x3dc0ad40718cfa 0x13be1b784ee82b7 0x18043e9850f042e) (w 0x16a4000878509fe 0x1c3402a82f90a8e 0x19c1f683e705b6 0x1e4e3c082508eaf))))) (q (q (q (q (w 0x16a43c986010abd 0xfb438683e705b6 0x157e03380010eae 0x1d4641582bf0ea1) (w 0x74c204826b09bd 0xbe4278854e89bf 0xbe202fc2c500be 0x13e42a580050546)) (q (w 0x3a4040836f01aa 0x1fcc04780cb00be 0x1d4410584df023a 0x7b4075804f00aa) (w 0x1e14129825103ee 0xfb41f382db00e6 0x31406382b4800b 0xbac34b829106aa))) (q (q (w 0xc8c1d2839d06c2 0x1430285a70c26 0x56c00083e70756 0xef202fc55f00ce) (w 0x206349849b0906 0xef2075c1330299 0x1e142e38237055a 0x16a41f683e705b6)) (q (w 0x16a43c287db0a12 0xfb416d8081042e 0x189c285415b87ce 0x56c0cb84430f36) (w 0x142407581470ed6 0xa3404087db042e 0x14bc29f854100c6 0xbe42a3854509e6)))) (q (q (q (w 0x1cc3c2804f00aa 0x1c342d483e705b6 0x90c0ef406387da 0x1f4c31a847f08fa) (w 0x16a41d586930936 0x3ae09985088103 0x151c17c813300c9 0x20407180eb09ea)) (q (w 0x54401d81210fb6 0x18c06780d102a6 0x16a41f382db0f0a 0x1052031c3ed0e1a) (w 0x6dc26581470fd2 0x9ac2c386350812 0x203c2a3842d0a1e 0xbcc02a875105f2))) (q (q (w 0x19cc3d0867080cb 0x78c22f822907fe 0xdb4065851900fe 0x143c41d83af06d6) (w 0xbe42a383ab09ba 0x1dec2aa407f85b6 0x7940f080c9016e 0x1014205845b028e)) (q (w 0x1e1403f82a50586 0xb6c02a8751009e 0x1084202407f80e6 0x92403f4081883a) (w 0xb6c02a87510102 0x150c21a407f80e6 0x102417c81210a8e 0x1fc13582a3080a)))))) (q (q (q (q (q (w 0xb6c03980550ea2 0x19cc3d4807080ff 0x1432038c2490a32 0x1e3c37e85751036) (w 0x38e06780d100fa 0x202075c7cb0c2d 0x1e3c071852d1056 0x4e4099807101d6)) (q (w 0x76c23684710f02 0x2d4039816b0f0a 0x23c0a880cf0076 0x54c090811d01a2) (w 0x88409c867080e3 0xeac03f815100e2 0xfb41f3806305b6 0x17e033800100be))) (q (q (w 0x18e1a082cf0751 0x1af2033c4490dc5 0x1c623c82250872 0x17e07b872100bd) (w 0x1fe23d85cb0ddd 0x1a9a040c10309fd 0x19a2071c4790986 0x94c0fb80e30102)) (q (w 0x5413740eb8206 0x20440a866882b7 0x3ac1bd83e70756 0x408182510452) (w 0x19aa075c05f0c16 0x40c12880eb0462 0x3ae02f80010c16 0x5ae15f82c30cfd)))) (q (q (q (w 0xfb41f382db0d9a 0x188c2dd86650712 0xa8c03f863c8547 0xab623e86a90cd2) (w 0xd841a982970681 0xfb43e480cb011e 0xc8c23d83e70756 0xa5e23e82a30c7a)) (q (w 0xeac14b87ed0cd1 0x132c156837b07ce 0xf9a14bc6670b7a 0x1bbc1c883ed0f92) (w 0x10ca151c32d08f6 0x5e4156c53b0ace 0xfb4349849702d6 0xb16240837d0712))) (q (q (w 0xebc0bc82c30559 0xfb41f38693092e 0xb1431e82a306f6 0x188c33284810292) (w 0x1ffa151c2970cd6 0xe1c1f682f70f16 0x18f41be8791055e 0x5240b481af00fe)) (q (w 0x10e4234847f091e 0x199c2de84a7094a 0x134431185bb0cca 0x1ea03fc4790442) (w 0x23c02a85910f16 0xcb43e480cb019e 0x18da03dc2f30b7a 0x18f43c882af057e))))) (q (q (q (q (w 0xf9c16d83af00f6 0x88403f837b07da 0x19ac151866908f2 0x188c2dd8665052e) (w 0x1fe299853c80f7 0x17c07580f700f5 0xe241f340018002 0x67c0ca825080bf)) (q (w 0xa34299856f0876 0x4e43bf876b05c2 0x181c255864d0e3a 0x3ae0fe857c80f7) (w 0x7f60cf81a30a21 0x944106823301cd 0x3ac0fe8253052f 0xe341bf81490a76))) (q (q (w 0x67c38242a38902 0x5ec06842c58346 0x67c40082f50296 0xb141b483b50346) (w 0x16cc1c786cf0546 0x52e303864f0c36 0xa5a0bdc23304a1 0x1a4c3ec870d012a)) (q (w 0xb6c327861b0b66 0x192c1f383af07da 0x116c36f42978002 0xafc2058405028a) (w 0x140d487fb02b2 0xfb416d83af052e 0x1ec32a814b07ce 0x192c303861b065a)))) (q (q (q (w 0x1ec32540058002 0xb6c404407b8002 0xf9c1f684e90352 0x19541be838b0b5e) (w 0x186c002863900f6 0x432586070c9e 0x10f43bf864c800b 0x52e261807080f7)) (q (w 0xafc20283ff0c99 0x1aa41c8865282b3 0x13bc032429786f6 0x1c3416d805300aa) (w 0x14340d082aa80cb 0x1c743c786fd0a9e 0x34403e809d0e6a 0x16cc3ed8065019e))) (q (q (w 0xb6c255864f0c36 0x135c1f6870d07ce 0xf9c2558003052e 0x171a001c64b052e) (w 0x1c34327861b0b66 0xc14b807307da 0x1ec25e40038c96 0x2c008857680cb)) (q (w 0xf7403dc651002a 0x8f403241a186e6 0x19442da84cb00e2 0x1aa43f382d10342) (w 0xc32984790442 0x1ec437e40038c96 0x1c3429e80730e3a 0xf9c1f683af012a))))))))) (q (q (q (q (q (q (q (q (w 0x16cc24081490722 0xc32a864f0c36 0x196000864b000a 0x25606888070e61) (w 0xb4030802b07c5 0x163417e806d00ee 0x6bc04a804900aa 0x123403d81690292)) (q (w 0x10dc21c847f091e 0xdec25384a5085a 0x186c2d985b50ca2 0x88423c864b0c9e) (w 0x13a40af402d89a2 0x186c2d987fb034a 0xfb416d82490c9e 0x194c01683e7075e))) (q (q (w 0x1b600186550c96 0x1bf429e82c302b1 0x193c30d85b30f62 0x1cc1f683e705b6) (w 0xf9c1d7806d0e3a 0x19540328653005a 0x432580050006 0x1114073400181ee)) (q (w 0x1618c83308007 0xb6265823d0ee9 0x6cc0d7823d0edd 0x41c12f40658996) (w 0xb8420b406d836e 0x1de09c83ff0efe 0x124a04ac2db07cd 0x1c43d086e30336)))) (q (q (q (w 0xe041c7880882b3 0x1ba421c84a282bf 0xe441f341a182d2 0xa5e1238774834b) (w 0xa8e1da83af0a75 0xb161da83af0a79 0x1f12168c3190f31 0x191a17ac67b002a)) (q (w 0xdec1f3436d87b6 0xdf617b83ec86df 0xe1e21584b70cf5 0xea608c811703a9) (w 0x8f21c3c427070d 0xa1c1ae407180e2 0x56a1f1c0b5077b 0x9ba0adc2910526))) (q (q (w 0xc8c34b440b815a 0x110e2418496882b 0x9bc08c86f90575 0x10a40c0427384e6) (w 0xbe01781d68303 0x75e1aa80b503cd 0x10a621b83a50d21 0x11c622582470971)) (q (w 0x128c017871703a9 0x1d2225bc46908da 0x137e18c84d78142 0x792277c51d04a1) (w 0xfaa278c1110226 0xfc14644f39046 0x9f4295856689eb 0x2541f644f98866))))) (q (q (q (q (w 0x13fe0a081e4812b 0x144428684e50eee 0xb7416c84108a17 0x69c12944f389e6) (w 0x9e405283368a3b 0x130421e84128a57 0x14be24d847f08a6 0xfea29fc231049d)) (q (w 0x18217dc3cd05f6 0x1e40be802b05a6 0x10b4202406180ea 0x131c391407587fe) (w 0x1364292827c82fb 0x7640bf813085a7 0x5fe18a834c8263 0x150605780ad0aa5))) (q (q (w 0x129a2a1c0f70d09 0xeb41f345458742 0xa9c129454b86fe 0xc341fd42a7841a) (w 0xcca2aac3630a9f 0xd3a1b5c36906d6 0x9a4133855f817e 0x9a405383348adf)) (q (w 0xc419f457d84ca 0x3dc06545878676 0x16be07b83ec8b23 0x3dc2ddc09f0195) (w 0x172e08180ca8b8f 0xf9a31bc0a10d6d 0x112c25e467f81fa 0xc341b183f28d2f)))) (q (q (q (w 0x6ec10381cc8d4f 0x133c18983f88d6f 0x9a413386f087f3 0x1bbe07e824e8d9b) (w 0x1c1622483cb0979 0x1eca38bc1250811 0x189c135c26b04ce 0xf3c25e46278ba6)) (q (w 0x11241ee84bc8e43 0x27c10a81cc8e63 0x1a6e0dd869a8ea3 0x12823abc4770ee1) (w 0x11c23b7c37b086e 0xc0c1fd47718916 0xcfc16783408ef7 0x18e031833e859f))) (q (q (w 0xfea3c0c1a904a1 0x11c1ab47858212 0xc8c317404786a6 0x1e2e23b87bc8c5f) (w 0x1afa3c7c32306c2 0xdec38c479187b2 0x1e5e1b083548f27 0x93a2bec57d0c2d)) (q (w 0x1e76107879981ea 0xf2435f47a98462 0x1ec602a80d08f5b 0x11423dec0f904a5) (w 0x8c412647c18332 0xb9c17484bc8f8b 0x6ec11881e285cf 0x1e161e787848f93)))))) (q (q (q (q (q (w 0x1dc234cc1bb0d31 0x130c0ac47718986 0x1f46193835682b3 0x10ea3e9c2070499) (w 0x11dc19d47d58322 0xf2c03347e38742 0x1fa634781e480cf 0x4400580150ab9)) (q (w 0x8dc07346438c86 0xbfc3b647ed846a 0x1db608587c685ff 0x78a389c3890e25) (w 0x5a2347c0bf0d1e 0x1294250818303e6 0x7ce2ea81cc8307 0x12722eac39f0d71))) (q (q (w 0x1ae610981cb02ee 0x30c0f2803f069d 0x10561b084148f8f 0x32a0d2c0fd0349) (w 0xeac1a647f181ea 0x1ad635a834c8fe7 0xd5414384170b7d 0x2fc2d983630792)) (q (w 0x45408884f1016a 0x2fc000859c8223 0x44608885b709e2 0x12f208ac2750c6d) (w 0xd72278c43d0756 0x16ce260859d88de 0x16de24083b3095d 0x3422dfc39107d9)))) (q (q (q (w 0x4041f347f581e6 0x1b4e0fb86d28ff7 0x16840878113039d 0x23c39f410f8222) (w 0x1cfe22587728227 0x43a3fec3b30cfd 0x43e08885a1013e 0x446186836507f9)) (q (w 0x52416c84550de1 0x1bc618983fa8b43 0x18823d6c3630f59 0x6dc40e46218992) (w 0x18ae1c9862a8fff 0x1c225bc461096d 0x11e40d040718996 0xb2e0b682ca8343))) (q (q (w 0x1c32274c2c109d1 0xe4c0b5470d8582 0x56623e815882d7 0x1c5a400c1250d61) (w 0x2743df471787fe 0x154437347bf821e 0x72c0c481ed00fa 0x1bcc0f2814d039e)) (q (w 0x1b9e08781390376 0x1b9c0a6816f0395 0x73a373c1390376 0x189c0dd86e70036) (w 0x4941ff8139029e 0x201e3bf841f0dcf 0x53a095c12b039d 0xb4a405c13b009e))))) (q (q (q (q (w 0x4e40f242d3821e 0xc7c05c834e901b 0x1c263848412901f 0x332408c18b0312) (w 0x199c0b84819817e 0x10e411284a682e3 0xc341b283f2844b 0x33c03e85589037)) (q (w 0xd3240ec10f01a2 0xdec1f648238172 0x2be057840a904b 0x2bc1a18295067d) (w 0x3040e181e4852b 0xe4c38383308817 0x20b627e812e9053 0xfb2417c0bf0fd1))) (q (q (w 0x5dc21a483581f6 0x20ee22c8409080a 0x440058015002d 0xf1c1ae483d8b2e) (w 0xd7c3f1483f88fa 0x2106121874c8fc7 0x1472106c20d0935 0x10c1aa451d81fe)) (q (w 0x1a3425840418082 0x1a3629b828e8087 0xb061f582c107cd 0x17b2223c10f088d) (w 0x43c09a45ed821e 0x136608784d8826b 0x18ca26ec10f09b9 0x43c2734633821e)))) (q (q (q (w 0x1bf608786fc89cf 0x1442272c10f09c9 0x43c2894511821e 0x1436087850c8a27) (w 0x1422271c10f09c5 0x43c0b04509821e 0x2086087882082c3 0x39a001c10f0005)) (q (w 0x43c0fe40e7821e 0x2016087880483fb 0x156241bc10f106d 0x43c3c14559821e) (w 0x1f3608787cc8f07 0x142a3bbc10f0eed 0x43c3f6450b821e 0x43e08781f28fdb))) (q (q (w 0x7ce27285070285 0x10d2283c4e50a21 0xffc38b84070592 0x13642754435824a) (w 0x139428044eb80ae 0x442bd412d825a 0x210e32e80150016 0x7f2422c4e7055d)) (q (w 0x211e12782530456 0x21260f2845b0825 0x12341d3484b8272 0x73a1d3c4a3094e) (w 0x1cfc0be484d824a 0x734010812c8e7f 0xeb429e412d8396 0x9c14f484f8762))))))) (q (q (q (q (q (q (w 0x78a428c281067a 0x165a429c1bb017e 0x11e42514855836e 0x78242bc4250856) (w 0x4e40a848598272 0x21660dd885890b7 0x215242ec4470961 0x2fc233485580aa)) (q (w 0x21861b283fa90bf 0xeac431c139105d 0x216c42a85e290cb 0x79a42ac5e3033a) (w 0x2fc3bf8867895a 0x1a62434c13910c6 0x4341fe486b83ee 0x21be00085fa90db))) (q (q (w 0x19ba346c4e70d19 0x83c126485590aa 0xc4044826e90e3 0x21ce16d88448063) (w 0x78243ac0fd04a1 0x1e8c2af44e189c2 0x3d412847a3817e 0x1f8e19187e290ef)) (q (w 0x1e9611887a50cf5 0x21e642a82310c21 0x21e433d83cf0981 0x1f4c213842b0452) (w 0x1f4e42a8611033a 0x1dac43cc34903cd 0x10ac11487a490f7 0x11f433d47a5884e)))) (q (q (q (w 0x1b7a3d2c7a50462 0x14da2cac1390b2a 0x1e7229bc28d09ce 0x1e9443a487d8452) (w 0x1e9642a8611033a 0x30e14580c30eb1 0x1d66081817504a5 0x8bc06186fd0a1a)) (q (w 0x194420588750456 0x674316841b0f4a 0x7442a86110cde 0x67409c885b029a) (w 0x1c823d2c5e30cde 0x2206213887f8452 0x220e09c887b10c5 0x1844440819d10e1))) (q (q (w 0x1e9432e844f10aa 0x11843e985fa90e3 0x9340fb84a310ae 0x22040ce84250856) (w 0x197422788550c22 0x113e43886770f4a 0x19ec33782870b29 0x21542f18611089e)) (q (w 0x118423681d48947 0x6e423281d48f4b 0x17ec08e87a506ba 0x1b7c42c814d03ee) (w 0x8c40ce84a30f8a 0x2154308844f0cf6 0x6e633785e30272 0x6e40eac3ab09c1))))) (q (q (q (q (w 0x8c433785e30272 0x2154308844f0cf6 0xd7609c81e68373 0x19bc0dc80b50bc6) (w 0x1844227867b0462 0x6e642a81eb10aa 0x8c42ca887909c1 0x19bc2f184a38272)) (q (w 0x113c33d88550c22 0x1c0a0dcc1b90ca2 0x120424c444f8712 0x1c0e1d983e489c3) (w 0x21ba3d2c0f70b7d 0x33c09287c5817e 0x165c02a8101029e 0x6e422883110cce))) (q (q (w 0x178c09c8425084e 0x19723e9c66f0996 0x132c22887d3061a 0x1f4e0dc8425084e) (w 0xeac1d983550ca1 0x40406783eb016a 0xc442f1859700aa 0x11441798299053a)) (q (w 0xa660dc8425084e 0x18443e9867b0cba 0x19463bb850c853b 0x109c228830d0539) (w 0x1bea14ec1b9084a 0xdfc1f246fb8766 0x18b420d82c50a7a 0x215e05b80ca90ab)))) (q (q (q (w 0x10fe1da843f095d 0x1c540e780a304f5 0x4043f08804839f 0x1bf4029872900e6) (w 0x14a40e781bd037e 0x1f4c33d862d0836 0x1fea039c1250c22 0xb1429e82f906fe)) (q (w 0x10c4039854910aa 0x1c5c40f880b085e 0x10fc316841b024a 0x18443e9867b0902) (w 0x41d9886280e7 0x178c33780730bf6 0x134432e86770cce 0x1f4c33d829d09aa))) (q (q (w 0xd7c1fa40738c22 0xb2c28341cf8792 0x1aec12887950882 0x3ac316841b0462) (w 0x161c1800484f7 0x54a14ec4e30ac1 0x16fa165c1210346 0xc3432e84318206)) (q (w 0x207438b443f85e6 0x40c067832f089e 0x199c08180cf0f8a 0xeb4104886e889f) (w 0x120c1bf83e70936 0x13cc22780551012 0x10c433383ff0e1a 0x19bc081862d0836)))))) (q (q (q (q (q (w 0x7f40a844318bc6 0x18b420d84e5026a 0xb2c197807d104e 0x4d61ff80cf01a2) (w 0x4d4027805304f5 0x9ee33785e301d6 0xb2e09382790811 0x4ee09d828b0ed5)) (q (w 0x19ec33380f504f5 0x1cc218865d0992 0x1974189859684f7 0x1142145c10301fe) (w 0x6e42128427087e 0x57a13dc07304f6 0x11141f5813500aa 0x18b420d83b30ffa))) (q (q (w 0x19bc33383ff09e6 0x81c29f41358206 0x178c09a80010bf6 0x1cc08184c30cf6) (w 0x9ec33b84cf0cba 0x4d41868450826b 0x57e0dc8425084e 0x12842308299070d)) (q (w 0xfb41f5837b0756 0xbcc145815f0cba 0x109c215813508a2 0x19dc03981b9084a) (w 0x11dc072407384f6 0x4d60c8851281cb 0x10620afc3630e79 0x4dc37e41b98272)))) (q (q (q (w 0x2f4273427b8a1a 0x8a425e428b8172 0xe1e0fb84a68533 0x15a204c3910e31) (w 0x15e29e84ed01e6 0x1c9a20dc77703c5 0x109605f8039006e 0x1442213c0bf0b75)) (q (w 0x17b2215c233045a 0x1142218c1d1023e 0x3f4160443f8626 0x13b606f8618889f) (w 0x30a1bec38d06f9 0x65420940c38282 0x5140e54141831a 0x14a60dd824d0de6))) (q (q (w 0x10aa2a4c1050f01 0x54a2cbc2530416 0x13143a245bf804a 0x17b617086ae8bc7) (w 0x3422fdc3b90696 0x13242f3461181ea 0x102c20f88448c5b 0x143a32ec1390efe)) (q (w 0x102c298814703a6 0x109432e868d051e 0x20641b582c704f2 0xb7c2b78333066a) (w 0x2fc23383170abe 0x199e02780cc8cbb 0x1972337c03f029d 0x109402b465d8142))))) (q (q (q (q (w 0x20641b582c704f2 0xb7c19983350d12 0x2fc23383170abe 0x19742e985e10142) (w 0x157e13282d280af 0xb7c02986650dd9 0xb1c05f834f019a 0xccc19a836b04ca)) (q (w 0x99642f8057062e 0x99232ec2bf07d9 0x7c16942658142 0xb7c00f86ec85a7) (w 0x119c1b5834f019a 0xc5c1998335058e 0x15c2f085d3017e 0x94202bc0a104ca))) (q (q (w 0x742132c1fd0b2e 0x7c2df4317840e 0xf84216851a866b 0x6c409436b894e) (w 0x6c010815287c3 0x108c210845e8037 0x6ec08f84be8043 0x7b42594153824a)) (q (w 0x68c3d744678912 0x7840f8845e8913 0x117e22b849683e3 0x53a259c0390cdd) (w 0x12cc1a7803b006a 0x133c26886088967 0x21606080848a37 0x53a060c4cf0be5)))) (q (q (q (w 0x102c2738025003e 0x165e09c828e89cf 0x5a211ec0730479 0x1cc34f416980e6) (w 0x86603982188b7f 0x1ba2337c0730ee5 0x1cc249467780e6 0x2e039800a8927)) (q (w 0x52008c0730021 0x1cc0ac401580e6 0x196039806482b3 0xb20d0c0730341) (w 0x1cc038402d80e6 0x56e039815a80e3 0x1cfa0c1c0730305 0x7040f8407380e6))) (q (q (w 0x19ee2d4867483e3 0x1f5a346c10b0de1 0x2c2c4469f890a 0x1bb618683f28dd3) (w 0x15e2378c0150ad5 0x1c5600580150022 0x4e421e829910f5 0x4437442998efe)) (q (w 0x542a946e9802a 0x11c424947278016 0x1cf6123869688e3 0x91c0b4473f8cee) (w 0x2c00886f08ee7 0x7e410285108de3 0x46408b81d883f3 0x76621e84bc822f)))))))) (q (q (q (q (q (q (q (w 0x1cfe261873f01c5 0xbaa025c04b019d 0x1c9a3c0c3d507ba 0x5b412947278022) (w 0x1354267861282db 0x1f161ea84bc8f5f 0x124a3e9c7ed10b9 0xe8c3744297852e)) (q (w 0xe0c07344938736 0x6343e643838726 0x10ca3f0c1e50faf 0x4a4073429d853a) (w 0x1e603580788253 0x2323fdc01d03a1 0x48c0a9408d88da 0xffc092840682a7))) (q (q (w 0x201608087008ffb 0x15fa3d8c1010f61 0x10c22bfc1d10da6 0x3c40654431817a) (w 0x202e21c81688da7 0x1a2409c24502d1 0x9143b940698362 0x15407f80d08ee7)) (q (w 0x7e627281f8904f 0x1d32422c53b0855 0x13c067474d8452 0x21761ea871490ab) (w 0x19a0e5c11f0395 0x13344204067898a 0x18ce1348632898b 0x1e0a0acc3db02b1)))) (q (q (q (w 0x99c169478382e6 0x2160e1808485a7 0x204214ac47b0529 0xe41694811827e) (w 0x21618f808485a7 0x91c420c2450341 0x202a42fc48b0b7a 0x123e25284a7091e)) (q (w 0x1af2405c22910b1 0xdec3c347b98f72 0x21c615f855e90df 0x11e433b87a702d1) (w 0x15fe092857e8f4f 0xfd243cc0b90195 0xe94393487b8606 0x6bc12f4881873a))) (q (q (w 0x5ee0cf817a835f 0x221626784c30cc1 0x342443c0f50ba1 0x1ce607881070e72) (w 0x22260fd820b0a21 0xdc61db831d06e1 0x141418f80210a11 0x5d40f6814303e6)) (q (w 0x18640c6801d084a 0x1ac442981e51032 0x8605f86270376 0x50e102816d03a1) (w 0x21520b6c10907f1 0xc744044205817a 0x20141a686b505c2 0x1ba21fcc3b306a2))))) (q (q (q (q (w 0xd32282c39d074a 0xede1db831d863a 0x1bca411c31f1045 0x1bba42ac2370266) (w 0x1892445c2070452 0x195c21681250e86 0x23c31447438942 0x223623b857f0b8a)) (q (w 0x4942e2811303a1 0x223e10386248227 0x1562095c0a90255 0x1f322acc1d1037e) (w 0x3dc21347cd8422 0x20360dd880c884f 0xf5435186c50979 0x10a423b87271102))) (q (q (w 0x5c2362c2430e62 0x10a423b86a3073a 0x32c04f84309123 0x3dc3444431813e) (w 0x10ec27385749127 0x5a41ea873c912b 0x88c10d85a30dd2 0x86e12187310442)) (q (w 0x14b425e882b07d1 0x30c3bf84e7087a 0x4e440f8127080a 0x3ec36283ff0c4e) (w 0x10b441e87150576 0x1ffc448837b073a 0x1cc410d86a30fce 0x90c23b80570852)))) (q (q (q (w 0x86e05f8804824f 0x88403685e70b36 0x220c2f343e98bfe 0x19cc33583e90452) (w 0x91439843e9824e 0x139e0d082eb048b 0x8f6111823d00e5 0x91e24582470305)) (q (w 0x176c32b87fd0cb1 0x11bc3a146a38be6 0x16b23a1c477111a 0x11bc216834304ea) (w 0x1d0c0fb84a5094e 0x15fe23b857f011e 0x136406d801f1039 0x1fe42b0837101a6))) (q (q (w 0x1c5c21a813b0592 0x84430f86590d46 0x176c32b81250dd6 0x11bc19d40d38be6) (w 0x15864058658886b 0x11242d6c8650979 0x1c41ce86591086 0x10a42ed85b90d52)) (q (w 0xcfc14d83428d47 0x3d405f80cb011e 0x11ac3b8429b88ee 0xa6e2dc86770536) (w 0xbf422881990e61 0xa6c1ce849f1086 0x10a42dc86770896 0x8a41d5868e8333)))))) (q (q (q (q (q (w 0x7ac25b87230dc6 0x38c1ce88430892 0x10a435186090332 0x163c2df806c8333) (w 0x1cf214dc5b901e6 0x3c438f449f87ba 0xe841b281110eae 0x11dc314836a896f)) (q (w 0xdae365846f0442 0x210a247c66f091d 0x1d12314c39d074a 0xd0c23583150fe6) (w 0x214c30c8229011e 0x2c21a1c0bf08ee 0xc141f9466f810e 0xaec13846a386ca))) (q (q (w 0x89611287a68d97 0x15660fb85590c49 0x101c164842d0fce 0xffc092813b0e2e) (w 0x6642f9440780ae 0x1cc424f88128333 0x13c611484f08e3f 0xb2421685590d79)) (q (w 0x49409d8717103e 0x223c2ef455980ae 0x139235ec1bb0cc6 0x6fc01181fd0966) (w 0x17140e8845d037a 0x6fe09281d30c4a 0x1c520e8c3dd10b9 0x1cf41ce81a1048a)))) (q (q (q (w 0x17042fb81d10e7e 0x1cfa0e8c4290916 0x5c41ce81d387aa 0x5c62fa885f0e62) (w 0x9160dd888f0bcd 0x3f410381bf0c05 0x12ce0c880e6837f 0x32a1f4c3e90c29)) (q (w 0x222442345c5813a 0x8bc0cf82508c07 0x14ec13247158c06 0x27414542658f36) (w 0x167c36285e68e47 0x103c0f946c58ba2 0x1ad401f8237013a 0x3dc34780cb0fd2))) (q (q (w 0xecc41180bf0df6 0x17a20f9c5d30d8a 0x1a3e21383e9024e 0x1aa42d387810e7d) (w 0x1cf427346c58852 0x122c362839d0f02 0x72409385a70852 0x49e34781c907d2)) (q (w 0xecc3e780bf07f1 0xecc36682c107d6 0x1ec20f9c1f301ee 0x7cc09343e98e46) (w 0x6642038658824f 0x7ce32b85db08ee 0xdec31482d701a5 0x15c24a81c90afe))))) (q (q (q (q (w 0x7cc33086570bb6 0x1e2069c1270c12 0x18a40db8311020e 0x12402a836b0b1e) (w 0x1e606580cf011e 0x1144114843d0085 0x6cc21c831100da 0x1e4079829b0b1e)) (q (w 0x34c2f98221017e 0x7cc33086570bb6 0x1cc2021c1270c12 0xd0a03cc8811116) (w 0x10b40fb840504ea 0x201c03c8691094a 0x91424586bd07fe 0x210203cc04308ee))) (q (q (w 0x34e2458731093e 0x34c393888103a5 0x167c2f385cf0852 0x1dfc03b843a81a7) (w 0x10f43e241278ada 0x17dc398877f0dd2 0x17fc2d18429048e 0x225420241d388ee)) (q (w 0x4ec09c877f00ee 0x15bc11781d107fe 0x38c21681f70dde 0x172a071c1d30d22) (w 0x180c05f871d0f7e 0x173411280fd030a 0x15bc0e980e30cf2 0xa640e840e381a6)))) (q (q (q (w 0x4ee1bd867f0756 0x8bc17b853b0c05 0xd2417f81e70b36 0x1dfc3b5843d050e) (w 0x3f433c856f0272 0x19cc1d683ab05ae 0xbd407e83e707da 0xdec1ce83a50276)) (q (w 0x1d3a069c0d301c6 0x2222071c81f028a 0x6a42a482530282 0x4ee07e853b1012) (w 0x4ec15f82c30809 0x1e4069413b87fe 0x13cc09440798086 0x1e0c2ef83ff103e))) (q (q (w 0x1e6c12782530466 0x1f3c3668495040e 0x3f41d982c1088a 0x1472069c6cd037e) (w 0x168440480e70416 0xdec11281850253 0x1e6c1f583e70582 0x1b342cf85cf01fa)) (q (w 0x5161d984450f9e 0xfac16085a104c9 0xecc22287cf0d9a 0x1e407e80d3028a) (w 0x67c21840798086 0x188c332820704a6 0x5c402180790bba 0x1e407e85bd0852))))))) (q (q (q (q (q (q (w 0x6a440440d38086 0x1684103879b04a6 0x188c33283eb0582 0x5161d980fd0bba) (w 0xfac160879b0251 0x614094c3b3088a 0x188c2de8665044a 0xdbc0a285f501fa)) (q (w 0x3f4069866b0766 0x1af203cc04300f2 0x176c23b81990ab2 0x34e02180790cae) (w 0x10c2ed84a30cb1 0x10e03c80d30cc2 0x224a03cc1b102d1 0x9a41a540d3811e))) (q (q (w 0x10d4252414584ce 0xea42d1416988ee 0x1e6c2d0853a82e3 0x68c21583eb0582) (w 0x6161d98253049e 0x17420ccc867105d 0x6c61ef804309a2 0x4a411987e510e9)) (q (w 0xd1c26185e70e5e 0x4a607e85e10ba6 0x6604e801901a1 0x6c41ef81290085) (w 0xfe41f48808813b 0xb041f585a1055e 0x183c1d980f70f36 0x125426888390a32)))) (q (q (q (w 0x4a604e83df0086 0x20da0d8c0530515 0xa2c06580cf009e 0x7462d083ea837f) (w 0xaba0e9c7cf0cf1 0x20ac41d41bf837e 0xd44145852d0ad2 0x1df40df82d90696)) (q (w 0xf9c1f581d30702 0x51607e81450582 0xe3c1f6813b0ce5 0x18d433c877d037e) (w 0x5141d983b1075a 0x10c02b84950986 0x4a407e809d07be 0x5ec3cd80028277))) (q (q (w 0xecc0c281d10416 0x1994094809d01fa 0x10c261866b0c46 0x113a001c13b07be) (w 0x130c33580030766 0x4ec09483df0086 0x2763df87148007 0x82094c0e109d9)) (q (w 0x1fec0684021813e 0xeac0bf84b68277 0x133c05f83a11036 0x176c2518884828b) (w 0x146c00186590086 0xe0a280030086 0x10e3df887909c9 0x93c129822d03fa))))) (q (q (q (q (w 0x42c2e8414581ea 0x61621e887e82ff 0x4420dfc7bf1111 0x12b41a841d18216) (w 0x74e05f87a30e8e 0x1fc438a871d0f7d 0x7f605f81f381ea 0x8b61e3836306a5)) (q (w 0xd4a119c3890935 0x1cda122c32306be 0x107c2094105820a 0x11941a942478842) (w 0x99e099827a84cb 0x9a61e1839907e9 0x10ca13dc3cd10f5 0xe6c376428b8592))) (q (q (w 0xa6e23e84c48533 0x11d216cc03501a1 0x129a17bc1190236 0x17c2111c4390446) (w 0x15721a1c5ef00ae 0xd2e001834980ae 0x4c004800f0b6a 0xdbe148835286d7)) (q (w 0x18721c0c36307f5 0xd8c1b743a9878a 0xd8c3b0436f878a 0x1ec02b864287d3) (w 0xfe61e2877a87d7 0x99214cc3bf0531 0x11f4116426588c2 0x101610a8698845b)))) (q (q (q (w 0x101e23e83c70bc5 0x32c06880351041 0x84c0e544218a56 0xd400f86328397) (w 0x32c06883370666 0xdc01c84168427 0x141a197c32f019e 0x171406781c1006e)) (q (w 0x1e5427781e303ce 0x11b42398352806f 0x8c420385708863 0x3fc39b44358452) (w 0x15c001863a81ff 0x17c40018342888b 0x14c40f88508889f 0x5320f8c28d0c66))) (q (q (w 0x486090881f02e6 0x15b40f281c10a11 0x15c0f8843b0aa2 0xe4041853683e3) (w 0x50442d81e703c2 0xbda01cc1391022 0x20e245832308ee 0x20a0a0c6a50775)) (q (w 0xc6c199408388fa 0x11ce1cf875a88cb 0xa3223ac7110665 0x1fe2e185ab00fe) (w 0xa3620984f50821 0x1c2a208c37f0885 0x42c3af44438712 0x5941138170893f)))))) (q (q (q (q (q (w 0x28423a416782ce 0x89e1ca81f702e3 0xaea251c39907ed 0xe6415d44a584f6) (w 0xc3c0af44a7873e 0xc3e23d833a82bf 0x2c2256c0b50f2d 0x3d42b144b78392)) (q (w 0x139e1e28046898b 0x21b2276c3bf008d 0x1892277c4d50626 0x42c17d44f58e56) (w 0x31406385708a37 0x14b623086b28a3b 0x5ce0bc817304a5 0x99a29bc2290689))) (q (q (w 0x72c04980a30402 0x6ec0f286b10dd6 0x2f402581aa8127 0x144428484e50a2e) (w 0x12e129824f0312 0xfb41f382db05f1 0xbe63f081e2817b 0xcfa28bc20f0f79)) (q (w 0xc9623d8325015a 0xfb22a4c20f0a7d 0x2a0b5c38902d6 0x1ba20adc15b0522) (w 0x2c2185c30b0606 0x1fdc2c14559800e 0x7c22b7c0f1021a 0xf6c2f8457f8072)))) (q (q (q (w 0x14ba2cdc5ff00ae 0x17cc1c4805f0756 0x1cc078856f0bfa 0x90c12e826103ee) (w 0x11f42d181e90272 0x17dc02b85f10bfe 0x6cc2cd802c80bf 0x17fc23e85a300be)) (q (w 0x17a202fc0570be2 0x20d42f9407381fa 0xbcc188830d0b06 0x1a2c340426186f6) (w 0x12c2172c2e905ca 0xe540b842e98462 0x84a179c20f02e3 0x14be2fc80a101ea))) (q (q (w 0x5b42c188270b9d 0x28429782d70926 0x17d20b6c44f0792 0x3d40b682a10842) (w 0x13fa0b6c0a10bf2 0x42c2aa42a18aa2 0xf24267816d0bd2 0xf64374416d889e)) (q (w 0xd8c14c44ff87a6 0x14be22785f30182 0x161a2a8c0c50b11 0x11f437245558a0a) (w 0xd8c24983f28adf 0x113c2f980c1061a 0xffc14387b28927 0x166e2e785f50bee))))) (q (q (q (w 0x17cc15883c90925 0xdec0b642b1889e 0xea42f983a10bde 0x30429782b10dd2) (w 0x30622785f306c6 0x1a843a7803f0c65 0x13a43c4852b09e6 0xdec28285ef104a)) (q (w 0x15bc21e80c10bf2 0x17d42fb83ff089e 0x10e407e824f070e 0x8a43d584710bd2) (w 0x11f406085a3102a 0x17fc261848b089e 0xfe22785ff07b6 0x5b61aa86bf0aa1))) (w 0x5b2158c2310ac9 0x150c060438787a6 0x8e3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578089),(1,16980287575),(2,68725584339012),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,32987496529925),(13,26391030702085),(16,56080931921960),(20,9002839869819446263945),(22,9408947485158948569250),(23,9002857885867424759941),(24,7342691439533838475398),(25,108312969494662),(27,32038969482773466383122454),(28,2089330851418605121782333638516740),(31,1139523967503024180),(32,999917878961578119),(33,14942254549158349291524),(35,9076798002144061571207),(37,144294180267732053650733324581469654499332),(43,712789),(44,936845490254913671),(47,77378373709265926932037673),(48,66800826099900788803485832),(49,623995532539951399431013286036),(50,9408947493955041632418),(51,1148557009711014095),(52,936844940499099784),(54,1153027620231151761),(55,1004420927289540672),(56,9408978994413287415970),(57,864790091011620897),(58,130299040931908),(59,56631627472937),(60,837766849014022289),(61,981902380337037398),(63,49267047950581860596768774),(64,68725986828336),(65,1148557007630540963),(66,47830500802579),(70,9113637413006729183379),(73,37782842869967503350857750),(74,53332488609824),(78,32038969482761920705634310),(87,7859209291242790887558),(94,12396648917279309037584),(96,139100301295668),(97,6912925703),(105,10000015447),(113,4058770141607484596265),(114,1139531666433941652),(115,262470492037476332793191841836),(117,572025876515348512),(127,35738154770449),(130,436884902009708561),(135,2150098844208105591415719610859524),(136,1153045214430666912),(137,66498890031566697129222185),(138,13221240917),(139,1098979476296196244),(144,463926289976598566),(147,14462814863972964352041),(148,6241558561),(149,55528894382085),(150,2028404386586195586886435954900998),(151,10773348927599370608644),(152,9002839869819446263940),(154,15089936610131060293671),(157,270245116848013317),(160,262472306053458114634320543810),(161,292763115857379348),(162,2576128489248662484062457617760260),(164,572024229395554336),(165,140204712566957),(169,2576128482901506729126833940480006),(172,1148557007630278818),(173,981902929958592674),(175,1013430876867133585),(176,1806001728584532012),(179,9298257997024158048308),(180,77380587498748243787415740),(181,563003285440143392),(182,67103352950434545338974260),(184,8389304380),(185,59927746158624),(189,571992889958408224),(190,9408979023553499766974),(191,123705863176232),(192,227),(193,633901773896676362166604251298),(194,1153061707439792191),(199,3355828239),(201,990910679573176468),(204,572018181410177046),(208,77380587633839737786450082),(210,68725987065921),(214,76170185763930494244798588),(215,9445602264933595472032),(216,15089828501748629823497),(220,60480052314153),(223,32038969482772916761436166),(229,562979093835259945),(231,8302025743299115614368),(232,1153045214430666945),(233,69825901289542),(234,122604069830694),(235,8191327264457340993574),(236,1153061707239112815),(238,69827377741886),(239,9408965512753543913662),(248,11510563229636218303248627131739254389726381391876),(249,477417848747401238),(252,2150098845719558045365482201071620),(254,477429393686798377),(258,47831507533831),(262,563017029805154349),(265,32039928803546090067722260),(268,869298644079460514),(269,53332152754193),(273,1153060607593291949),(274,9445872497403442348194),(275,12684599381),(278,1148541614467727558),(281,563017030140862524),(286,9408979023550479835298),(288,1103494072113733764),(290,9076811516241478590662),(291,7181492262),(304,121510062096436),(305,80273342496835),(306,1103503968993730758),(307,262463237744544753136515039236),(308,8302021240249244057760),(309,6912761897),(310,887298196832829572),(311,896305396087570564),(312,950348591616016516),(313,42041825443638678169279933591151755396),(317,8302025743848468381841),(318,1459221259950268420),(322,116561924366468),(324,463924093772251215),(325,1639370194458026028),(326,12027772588649064611918),(327,1468229558850871302),(330,66498779337645340180627590),(331,9445881518899099697314),(332,9445872500154771898583),(333,1148555359034204353),(334,32947139744644019507281964),(336,56631425908743),(337,122408425186410819356295234),(339,563000535318634528),(340,65289927250907729248911380),(341,184724061036560),(342,269902968788186869195566759980),(343,15053020595190753755202),(344,103912372183072),(345,923326993851793540),(346,932334193106534532),(348,986377388634980484),(349,119860593524899),(352,53332622811168),(354,119688342092277903713206338),(357,454917444138770437),(359,9002984002601856114836),(360,53332421550148),(361,3689691127350883926025),(364,17593729712135),(370,77380661294731738014687439),(371,1153061706366836926),(372,69827176546369),(373,981897982156210240),(377,8389304385),(378,1144034165945630846),(379,1126035163149123747),(380,38085074315868360040349718),(381,1153045214162182304),(383,1071978770998018193),(389,8302016732799110881332),(391,8117540287063797563573),(395,35737684967444),(398,51683154124822),(400,14757800630218742456338),(402,990910679572979859),(404,968371786755506323),(407,463926293533294599),(410,37936372719621),(414,990910679573102740),(417,117661972725812),(418,4161183766),(420,954843394345042007),(421,1139490979067232343),(426,999917878962077846),(429,123709488226454),(430,56629009915926),(437,16980295843),(438,1004420928631717972),(439,1108009217821393103),(440,572007736318550042),(446,563003284902903825),(448,9445746397715669581984),(449,2535563671855448907461402672087084),(451,66196658585723573457944628),(467,633901773675279406685503455420),(468,9445746396616225120463),(475,69825095983126),(478,9076798001593969721415),(496,22542538678277),(497,9076798001593969074199),(500,1153045214095073440),(501,981902380739707084),(508,77379554463065167384281233),(512,138554371571884),(514,1024053),(515,1148557008301646014),(516,8389402718),(517,5838782483),(520,68726725288027),(522,118211795656837),(525,1787965340110962692),(528,32040260876468462656159764),(530,5838544903),(531,6510272565),(532,1153061709319676109),(533,14905541226988472623148),(536,999917878962077875),(537,1639370194458083372),(538,626465669888513292906875330623),(541,1648386740299874350),(543,9445804952208077619345),(545,563009333559468052),(546,139103254085719),(547,314470321470415540720478142508),(551,139102583685172),(559,68726725247027),(562,50583239294995),(563,69825297096763),(568,1139509668080164916),(569,9445746394417000456352),(570,563000536660934676),(580,35737148137504),(583,77380587606836832525205666),(591,9445746394417134698689),(593,77379554490088964776173728),(594,557139516642253234127217361041),(595,1013431426489106595),(596,5704745013),(598,999917329072046103),(601,2251609936497372893390938084573223),(603,81923415244853),(606,1153061708313116862),(607,172881056695185275556332245608118544809988),(610,864771401797632033),(619,8389304402),(620,1751936540138848260),(621,53332018872340),(622,1769950938648330244),(623,8389353557),(624,69827377856572),(625,1751958533056086060),(626,1823994134176776196),(627,74357239914028594649227399),(629,19948751844240868136501252),(630,74357239927539943622721671),(631,1013430876934512785),(632,1153061699789250623),(634,4612140932571314167849),(636,4021840609817492029444),(637,3318043),(639,1004420928095289396),(641,3350821),(642,9335047913926496256052),(643,262463237744553761983627837444),(644,1769972931565568044),(645,2150190453584585924434242635448324),(646,1783483730447679532),(647,14499618272979467206722),(648,1819512527466643500),(649,1842030525603495980),(651,68723839205393),(652,141295700901952),(653,1153045214162182337),(654,1144032512986611838),(657,80273342496875),(659,27491079413798),(660,292768064666509353),(661,55531511914501),(662,9039918024795524579478),(665,3252551),(666,3318087),(667,12818227222),(668,14794766178158820032578),(669,14942340130748496445506),(670,14610298737421724516418),(671,69823350931488),(672,959366236432547880),(673,6510329941),(674,9445872506202488479932),(676,69827377504288),(677,563003285842878496),(678,3318097),(679,1153045214564909216),(680,7932910682650155450420),(681,80273342496808),(682,5132053809752897400867364577255476),(684,98966046916743),(685,80273342496868),(686,954843394345042004),(687,3689691126247949647876),(688,1008911326334328873),(689,864771401797632064),(693,1134987379439861884),(695,1148557009174118615),(696,1143994578694602878),(697,56631627227183),(699,963850593599782998),(700,80273342496870),(701,1008886589873487968),(702,14227628085),(703,772460822341057743587189171851893318584208995117194067972),(707,9003002018649834406021),(708,810728206269186100),(712,6509740052),(714,572013782223036457),(715,12027628455864977121286),(717,13356138548),(718,9261373532570748764310),(722,140204712845502),(724,8389484636),(726,77380661366775030884261929),(727,6510313552),(729,631423777755100336306609701014),(731,572025879535558743),(733,3557031958),(735,106115691282594),(738,2147663877),(739,6509994006),(741,53330676203540),(746,9003024536647971258573),(758,572025878461669447),(765,572025877991931983),(776,4362240008),(780,4026966036),(784,1148541614803321039),(787,67),(789,68726255427661),(790,141302344695848),(791,1098996520874180756),(795,6510256196),(808,32038969451239472898433028),(814,436899746557763616),(819,22541464928263),(823,98966181159044),(827,1139514621721690274),(829,16912310364),(832,9408812373322977894598),(833,56629546762262),(834,53332622876704),(835,5704515592),(836,5838733332),(837,1153061708313116883),(838,9445746397715736567953),(841,69827377725500),(842,9002984002601855647877),(843,1153061707239112879),(845,532533),(846,1134995625105686592),(847,68726054076475),(848,60480052568134),(849,9445746397716005167309),(851,1153045214564942039),(852,1148557007965921461),(853,1148541614803321025),(854,9445881521099733975233),(855,69827377872990),(856,3557064724),(858,572017632124526614),(859,4362510356),(860,563000534513369133),(861,69827377872958),(863,122060287959175),(864,1148557008301629628),(865,139104663273524),(867,968383332164452484),(868,9445872513898734330044),(869,65894242622850078675615876),(871,69823350833184),(872,56631627382820),(873,10804707348),(874,69825498669118),(875,9335052421375286984858),(876,77380587521269540660576461),(877,9445881507353825247392),(878,74357940935342691024781490),(879,69823350849574),(880,274854729019115366590001463342),(881,9445881522749001547998),(883,477438192128532521),(884,981897982156111924),(886,1153045214564942040),(887,53330676531260),(888,1135026966690889852),(889,4161183782),(890,69827377856604),(891,54431530385428),(892,76473634987712128990462130),(894,1787965337157812228),(895,414377898519330836),(896,22542136033297),(897,572010485164728400),(898,1153061707440578750),(899,563017029805252677),(900,60480052248614),(901,563009333223923732),(902,68726255394893),(903,10804690952),(905,563003285440069692),(906,1819512527936364576),(907,463926291520200745),(908,6510329948),(909,963849490866184201),(910,2751725575),(911,1153061706232332450),(912,1153061708313141438),(914,3557081110),(915,119860593524776),(916,29139205685253),(917,68725651243059),(918,29139205799955),(919,1144031959606616104),(921,9076811516241478590614),(922,311992929939422362203222278210),(924,8265010628267090452500),(925,9445746397715198877729),(926,140754602934447),(928,9002984003701568995476),(932,68725181661204),(933,1013428126947508360),(934,9445881521099733999679),(936,8389042226),(937,68727664713788),(938,69827377668156),(939,9335065929974743187604),(940,436884901204434981),(942,9445872500154570481824),(943,9445746394417134698656),(945,131398552535110),(946,9408852906269715513494),(947,9408965512753543241791),(948,69827377725505),(949,56631627399206),(950,1148541612991152304),(951,9445872513900344877149),(953,140200551743650),(954,77380661402821425928437922),(955,218257487486980),(956,60480052543529),(958,2751725573),(959,60480052568105),(962,9445881507353825247377),(963,6174711890),(965,1139529467276443853),(966,490942942623146004),(967,139102651064525),(968,118761685901447),(969,14831853662),(970,507923),(972,4362584124),(973,69825498669088),(974,8389140542),(975,1153061709319692478),(976,9445881522747390746814),(978,8389402704),(980,8523849793),(981,140204712845505),(982,15101255815),(983,141302344679488),(984,53329065574417),(985,56631426072617),(986,56631627399209),(987,1153061705292308575),(988,77380661434362020106969276),(989,1148536666665402575),(991,222655533981702),(992,9445804952206936891567),(993,8523227183),(995,47834259144711),(996,69823350874134),(997,1108007568553975958),(998,38085074315869460290248750),(1000,9076798003793396162710),(1001,21103969149531606475260609450996088876),(1002,1648386740299874343),(1003,38085074315869460290175015),(1004,68725651284027),(1005,8389361723),(1006,9408965508355497582782),(1007,9002984002601856040981),(1009,1139534415213011140),(1013,77379960255384546129690686),(1014,314468809833471633322033012780),(1015,9999482888),(1016,4362256404),(1018,1342316552),(1019,46731995906065),(1023,140200686092433),(1024,55528894308372),(1025,131398552559657),(1027,56631627259945),(1028,32039854998555396720312336),(1030,56628405936150),(1031,5839044627),(1032,6912614447),(1034,1148557008100319422),(1035,46731995906053),(1036,5838635016),(1037,1153045214564942037),(1040,262473817100029646078455365636),(1044,563017029335531597),(1046,14315123789751604518916),(1047,6308945958),(1048,12818202662),(1049,59380540940356),(1055,9408852905719624155286),(1057,1008926177124515936),(1058,2576128490155799620174094575067180),(1060,60480052051990),(1061,60480052076566),(1062,454892702778335252),(1063,119687567288493311217205314),(1064,8117540287063663362181),(1066,69822545518633),(1067,2147647507),(1068,56629010014249),(1069,56628070391816),(1072,9445746397715535364256),(1073,56631157776425),(1075,572018181947047958),(1076,572013784303591465),(1077,1548341),(1079,14831755346),(1080,3689713644246086500356),(1081,2150170653798360943369593620054020),(1082,53330676531248),(1083,4362584112),(1084,47830903455763),(1086,12818817089),(1087,1153061708313141311),(1088,1139532216055480360),(1091,12885229601),(1092,1819512527936528430),(1097,6510272532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753599,get4 s2753599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc36183230aa9 0x17ba238c44f08e2 0xe1c374878f0a86 0x3042cd844f08e2) (w 0x11c607b80c0870f 0xe1c1b085ef0d0a 0x2c21c3c0c1089e 0x35c1b080e50b0e)) (q (w 0xe2c36b85ef0d86 0x113c19383ab06f6 0x219a249c0c1070e 0x17dc2e7877f0272) (w 0x13a61d58355016a 0xd842f780a10841 0x17d42fc849309d2 0xfc1c38471076a))) (q (q (w 0x124e227859b0182 0x284279c38b0841 0x124c374878f0bde 0xfc1c383b508e2) (w 0x3042fa844f0bf2 0x28407b84f2807f 0xd842f783878bf2 0x166c2fa844f09d2)) (q (w 0x11c6060803f05ae 0x17fa249c4490add 0x113c01f849308e2 0xd84428816c88e3) (w 0xf9c1bd83870bde 0x17d417f85830202 0xfc17e82d70b36 0xb0217ec0c1089e)))) (q (q (q (w 0xa34298850f01ee 0x12bc2fb8453090e 0x17e42f582fd087a 0x124c2ff82d7068e) (w 0x11c4060844f007e 0xfe01f844f07b2 0x30622483d70add 0x14fa160c47d0059)) (q (w 0x135421f42fd8206 0x2c41674387836e 0xd641aa846109fe 0xd841498007001a) (w 0x17f2003c0c70646 0xeac3c940b1807e 0xd661cf86e88527 0xdcc14985f3078a))) (q (q (w 0xdce06385508527 0xa4e149819309fd 0x56c1ab83770119 0xa042c4816d06e6) (w 0xa4c19185a3000e 0xd5c1408372800f 0xc8c003833f08c2 0x70425940078526)) (q (w 0x1fb435d81e303ce 0xed4046c719075e 0x2d40bc842f0e32 0x17f42fa86930dea) (w 0x118423b837b06ae 0x17cc0038341067a 0xa4c19185f90bd6 0x42c26a875e800f))))) (q (q (q (q (w 0x1a4c10785e902db 0x98419187570bfa 0xae2003c00706f6 0x56c14083790116) (w 0x9941ab80470646 0xcfc19e846108c6 0xa4c19185a3000e 0xcf41418372800f)) (q (w 0xb3c149846106ae 0x232141c323000e 0x1e4c34983b5042e 0xa0c1bd839f0be6) (w 0x11dc1ab85fd016a 0x1c15e82cf08c2 0xc8c2fc85eb0526 0x1e6c3e985f6800f))) (q (q (w 0x1a4c10182170292 0x17cc2fe848101ee 0x17ac1bd839f074a 0x1a7a141c2bd0bf2) (w 0x17dc223843307fe 0x159c05b86bb0642 0xa8c04685390fda 0x1bd438c8179075e)) (q (w 0xcb41a385f90bd6 0x1022149c3910d26 0xaf414942a38756 0x3dc0a443218be6) (w 0x2c42f984810642 0x52429685d48293 0x135423941498646 0xa0c18481ce8643)))) (q (q (q (w 0x52405a808f0da6 0x16442f94283800e 0x23c0a480b50506 0x342ac4149800e) (w 0xdce2d1815a8507 0xed437a82c30525 0x14141f385af0bfa 0xd541b982b706f6)) (q (w 0x1c04780cb016a 0xde2149c14901ee 0xa4c018c33b0062 0xd5c230846906e6) (w 0x52419185a306aa 0x23c07b80cb016a 0x52427f80070506 0xefc1e286e88507))) (q (q (w 0x1ac03081ce8527 0x3cc02485830616 0x23c06580cd01e2 0x18405a835a80c3) (w 0xa0c2f980070dd2 0x15242f440078292 0xfd41f980f109aa 0x1c1cc81490526)) (q (w 0xfc2fe82830be6 0x1e14185f3061a 0x942030c46306f1 0xdc17e806b82de) (w 0x1a066c1030462 0xe44058400786c2 0xf1c26686ec8293 0x73e00385ff06be)))))) (q (q (q (q (q (w 0xdec0e781490be5 0x73e26184288293 0x12ec0c1819b0dc5 0x11dc26181838916) (w 0xa0e1cc83588337 0xffc2b9832f0a0d 0x28c00e86b08527 0xc30b40a38e52)) (q (w 0xcac36e42b78c62 0xcae10786048617 0x1c9a197c3270df1 0x39a1acc399073e) (w 0x93c24e81890586 0xdce15387d904a6 0x1bf2086c10d07f1 0x1b7a1bbc77d040a))) (q (q (w 0x129c1f943f988ae 0x1eec1e3830d0992 0x1bba1f9c3610646 0xfcc2dc8429841e) (w 0x1b6a041c0830b92 0x169c114824f01e2 0xc341b2820f0992 0xd2c2e484290b72)) (q (w 0x4c11480830b6a 0x20e2d3800f0012 0xcca1a5c87d0b4d 0xcbc18a82bb0ede) (w 0x15dc08d811905ee 0x4c004800f00ae 0x11e435b85a28237 0x15dc23e80c10236)))) (q (q (q (w 0x15c24580a10986 0x20c2d8834b0b92 0x169c00780090026 0x1dac3ea86a08107) (w 0x114c3b184c08237 0x65435742f788fe 0xe7c351432f83ba 0xfce1b285d48697)) (q (w 0x57a193c32709d9 0xf5c172415f8212 0x10a6268848e85cb 0xdca219c2070f99) (w 0xc0417843738b52 0x120c1b4849a85e3 0xda602b863c8603 0x149c0a6443f8c96))) (q (q (w 0x7bc0f681e28893 0x7b6267854483c7 0x193402b80030c7d 0x11c616f85ec83df) (w 0x37e06e80df0d25 0x123e16e82db0d5d 0x124e2f280030bad 0x12be0c681950831)) (q (w 0x1a0a1e1c3c30945 0x103c35a44a38272 0x74e05f81d30766 0x75e2ca828703ad) (w 0x215a06bc0d700c5 0x1df438a84e50f7e 0x1440d5440f81ea 0x1efc28a805181a2))))) (q (q (q (q (w 0x1f0c44484e309ca 0x82c05d80b70d9e 0x40c17e80cd03f6 0x189c06680bb081e) (w 0x32c0d880d0819b 0xeb410783728357 0x6c61f383ed05b6 0xc34105c363093d)) (q (w 0x36c34942fd89aa 0xecc1bf837107ce 0xcbe1d9832e86e3 0x5e40f181350ae9) (w 0x125c08d86a10ed6 0x90c17b85f50936 0x1f2c05a81490bf2 0xc8c1b08353050e))) (q (q (w 0x17dc00385ff08fa 0xf6c1f383ed05b6 0x3dc00385ff0292 0x132440d411b8162) (w 0x37e06f80ce826b 0x138203cc1b500f1 0x13540e8414982e6 0x6d63ce85e882e7)) (q (w 0x74602b81730bdd 0x17e25584cb00bd 0x113c2fe82490369 0xdcc1f641b5800e) (w 0x10620f1c391041e 0x12bc12881870316 0xf941618496830f 0xc4402c418b871a)))) (q (q (q (w 0x1ddc0464059836e 0x1c641d785eb0a7a 0x17ac156852b0bf2 0x17e438c83b5075e) (w 0x5aa046c5ef0712 0x125c0bc808d01ee 0x17bc1c484810936 0x17c2ff803f0bfa)) (q (w 0x17e2f985cf0bde 0xf4292818709c5 0x5ac153855f04fa 0x1f642fc807d00e6) (w 0xf62f485ef0712 0x115c414820d03e1 0x79411782e1081a 0xf442481e70946))) (q (q (w 0x17e4199833107c2 0x4e42f783890bd2 0x7941f18416807b 0x1ce22e831508b2) (w 0x1dac1ff81210afd 0xf8413b877f00ee 0x1cc1998331007a 0x17ac2fc85f70272)) (q (w 0xf6c23e8389068e 0xd0c2ff85ef0b9e 0x1f611784e2807b 0x17bc1c487690079) (w 0x17cc02f80b10bd2 0x1dfc21e85ac807b 0x46c2f882430bee 0x17cc01e85f50996))))))) (q (q (q (q (q (q (w 0x103a02fc5ff0b9e 0x17c2f481030e3a 0x173c2f985eb0bf2 0x1b8409c812080bf) (w 0xe44381408d8fda 0x17ac2fc808d05ba 0x62c0ee85b7065e 0x120400385f10766)) (q (w 0x1c2f883710bea 0xf42f9805f0b9e 0x78a003c03f0bfa 0x8c40da403d81fa) (w 0x4e40eb403f8bd2 0xf242fb805f8462 0x17bc02b85f106c6 0x173c2f48007007e))) (q (q (w 0x23643f8006807f 0x1ecc2f88287107d 0x79c22d80b5017e 0xf3c046868b03c2) (w 0x1d32046c0070272 0x78423e883f08de 0x2fc143845b0be2 0x212420c8413016a)) (q (w 0x4e4003808d087a 0xfc2ff84c90bee 0xa6a01fc0070b9e 0x744003408d8922) (w 0xf242f840b1807e 0x1fd208dc0070162 0x1a9c2f841878142 0xfc26a811b0162)))) (q (q (q (w 0x146c14140b1800e 0x135402b85ef06ca 0x46e0588007007e 0x135408d820b0be1) (w 0x2c41308007007e 0xfe05f8198800f 0x216a058c1330891 0x46e0ce81b70e36)) (q (w 0x2132099c219000d 0x6ec2ec864b013e 0x6d61d081108333 0x7462da823f0449) (w 0xccc1ff845d0541 0xb5c050864d1042 0xe6c1d1852b07d6 0x193c12f81d106f6))) (q (q (w 0x19320e8c6390442 0x192c0e8811b8236 0x1a0dac1b50bb2 0x1c1a0e8c86b0442) (w 0xf2c03d41d7858e 0xfe4258407b8782 0x53a105c2310272 0x2b40d640c98192)) (q (w 0x6b605b850a829f 0x83619384e70021 0xda2110c4cf0db1 0x161c2b142258006) (w 0x1912130c47b064a 0xcda13ec65300ae 0x32435842838516 0x8d405b80bb02a6))))) (q (q (q (q (w 0x32609c86f3101a 0x54e1d981d3105d 0x65a0e9c0a30eed 0x63c220813f0f86) (w 0x494049413f846e 0x63e23883508127 0x13e20cbc37b09e9 0x100c27c428b8592)) (q (w 0x1ac43858337004a 0x64e1cf81928537 0x21ca153c0c506b5 0xc6400f82bf0176) (w 0x32c1f680d10636 0x28426d86370d0a 0xfb200fc0f70716 0x25421042bf85b6))) (q (q (w 0xb1e1be853c812b 0x1d4410a83910e55 0xb761d984088593 0x18e42ec87f70b19) (w 0x195402b864685ef 0x16c402b85b48633 0x64e1b281928637 0xc9e32680570c7d)) (q (w 0xad20d0c1a1000d 0x11143244027804e 0x2561c580948667 0x44a112c2250c95) (w 0x40034113832e 0x78e18081e2832f 0x1b2a180c3ad0639 0x83c2f2431d8016)))) (q (q (q (w 0x600085d88687 0x181a1a8c3430ba1 0x43244369841e 0xc76008831c8003) (w 0x9b204ac0f70129 0xcec2c383790112 0xcee1e4864a8113 0x31e06280c70ac5)) (q (w 0x1c9a03ec22b00f9 0xff41fb8305077e 0x1b221b9c3e906c6 0x80c223437d9102) (w 0xc8417d87268407 0xdfe124817f0786 0xf5c34082ed0dc5 0x8f41be42ed88fa))) (q (q (w 0x176423e832305da 0x167c263848b0006 0xbb61ed85e6847b 0x11ec25d8537000d) (w 0xb242f2437d88c6 0xcfc1ba86ac871b 0xe34003854100c6 0x11c11e83df06fa)) (q (w 0xc8c23e8357016a 0xbb62f382ed0996 0x1bf4096842f0a79 0x120c04b80a90f8e) (w 0x126c30c849d08aa 0x25e0dd82150d72 0x25c24d84550511 0x177204bc391042a)))))) (q (q (q (q (q (w 0x8640ed811d0da2 0xd0413a8097000e 0x12ec2ef846b08da 0x17842e984cb0d2e) (w 0x23c11e85e50b3e 0x11bc2488062812f 0x90c1ef808f012e 0x77a04bc893047a)) (q (w 0x90c04b846108c6 0x179417685d90546 0x7a04bc5e7047a 0x175c054c5e10ba6) (w 0xb1c2754097812e 0x24421283b10dfa 0x33c204854b0b8a 0x174c05f80f71126))) (q (q (w 0x176405484930bc2 0x25c05485d706c2 0xbe0178006812f 0x176c26683c70701) (w 0x179a08ec5e7012e 0x218404b85db079e 0x15c2eb85e7099a 0x25c2ed811d0bb2)) (q (w 0xb940468726823b 0x47426683ef059a 0x25c2ed80570bb2 0x15c2ec83730bce) (w 0x179c04b85db099a 0x25c1b285da811b 0x1aaa096c08d0bae 0x133412182e706b2)))) (q (q (q (w 0x4b408e80970bb6 0x5fc2f3808d0bae 0x23604b85db0492 0xdfa04bc0570bad) (w 0x176402b85d706ca 0x84a08ec2fd09aa 0x28431b838b0cba 0x54c370412d8bc2)) (q (w 0x12040c585e10ba6 0x124c19785b70766 0x124c1b8808d00ae 0x154a0a9c08d00ae) (w 0x105435f8355018a 0x7c2eb417f86c2 0xa442f085d302fe 0xb5c0a985d907b2))) (q (q (w 0x175a0bfc11d0bb6 0x1c00f85c7095a 0xa442f085d302fe 0xb5c0a985d907b2) (w 0x176a0a9c11d0bb6 0xcda054c11d0152 0x119c073417f8806 0x1764397832f0316)) (q (w 0x5e425585e10ba6 0x23424084970936 0xffc101828c81cf 0xab428785310bbe) (w 0x5e404685e10ba6 0x10bc2ee418b868e 0x125c24d80e70316 0x234240811d0bb6))))) (q (q (q (q (w 0x151c07d82aa81cf 0xf9423381950a12 0xebc36a86af07ce 0x125c24d81790bc2) (w 0x234240811d0bb6 0x123c1da83e481f7 0x4742ed80fb01ce 0x4742ed8391011a)) (q (w 0xf4c35f8088811b 0x1e3c0728727091a 0x11dc2ec832306c2 0x167c2f284931102) (w 0x54c054808d0bae 0x23606283548113 0x1a062c1490855 0x882073c5410d36))) (q (q (w 0x1f0425c40fb8612 0xf6c14b411d8896 0x54e1ec87268293 0x19020bcc1c7000d) (w 0x88a0c5c6750006 0x21a42eb41c789a2 0x15c31f80570c7a 0x3d404f814283bf)) (q (w 0x1bc410782ea8287 0x84e10f80068407 0x1a0edc1db000d 0x2b400342158482) (w 0x86623c8006815b 0x1a10fc47b000d 0x87400341c5838a 0x7a60e481e8843b)))) (q (q (q (w 0x1a111c677000d 0x52c00340298052 0x5660ac80068297 0x1a11ec6a9000d) (w 0x1054003407180e2 0xa2614a80068483 0x1a057c0af000d 0x7243374117822e)) (q (w 0xa3619280068393 0x1a14ac30f000d 0x98400341318262 0x53e0a7800684c3) (w 0x1a0dac1b5000d 0x4cc3b640018002 0xb40d9816303d2 0x7ac1e3847d0b62))) (q (q (w 0xb605d8666800f 0x58e2c680f305ed 0x6d214bc1390c99 0x666085819909a6) (w 0x12c40ee82e30281 0xe5413e41418902 0x106a0dac6390332 0xcdc22e8557014a)) (q (w 0xa940eb88290776 0x29426f8140814b 0x6d430d864f07be 0x18e425881dd05c6) (w 0x2960cc827d0902 0x8a412f81b702c5 0x7dc08584d5014a 0x9f424081b50936)))))))) (q (q (q (q (q (q (q (w 0xa5c2ec40a58332 0x78422e87868283 0x9f41ca86390282 0x97a0a0c6390332) (w 0x13342ec810b0236 0x50411480a50632 0x18e40cc827d044e 0x79442a8650814b)) (q (w 0x47c37982350376 0x2dc27241418246 0x43626a810c82c7 0x66619183610f75) (w 0x4d20dac09110f1 0x1eb42bc41d7878e 0xac22682d4844f 0xf241a587330392))) (q (q (w 0xc8c1f98461052a 0x64c1b1830504fe 0x161c030800a8057 0xdbc39981c901da) (w 0x186015832306c6 0xd5400980310029 0x161c0e484b706b6 0xc8c1b1846108d2)) (q (w 0xc341fa40318056 0xd8c018806180c2 0x53a076c7ad0756 0x15c426782610a92) (w 0x3cc0eb881b02e6 0x3b4120828d002e 0xc8c1b187ad02be 0xc43e840ed8756)))) (q (q (q (w 0x21c1ad8015077e 0xac1b1800d051a 0x8c40ee814e801b 0x5cc40d8261099e) (w 0x11f401885870ae2 0x3b4191836308c2 0xc600683c90f5a 0x3cc28e854904c1)) (q (w 0x5c0a781d702e6 0xd8c10f824104e6 0xdbc0af87ad0056 0xf2412287330646) (w 0x341e4803100c2 0x10142b5400d86c6 0x87c19e828101ca 0x3419f8461041a))) (q (q (w 0xc61b1802b0646 0xefc3e8808b06f1 0x118c1b78031002a 0xac006833f08c2) (w 0x4c2006c32306c6 0xae26a83fb04ae 0xe7c1cc82a70029 0x1040134031801a)) (q (w 0x89a013c339053e 0x170401383410502 0x9941868031001a 0xc8c1b18291078a) (w 0x76c01581ea8083 0x154c136880d022e 0xa7c14083390066 0x4342d34061861a))))) (q (q (q (q (w 0x242cf805b0416 0x1a5415a405b86c6 0xa441328323004e 0x2d402d8060804f) (w 0x11b4148826506b6 0x1eb4013804106de 0x34018830d078a 0x9c2e683630646)) (q (w 0xc400683630f5a 0x1061e28199061a 0x3cc26a8549018d 0x17342e4801705f6) (w 0x9c17f80ef0012 0x10421e82f1008a 0xc34018800d0742 0xd8c1e2835b0332))) (q (q (w 0x5b410140278522 0x8b417a84810936 0x129c00586f104de 0xc418680270022) (w 0xdec1d08399073e 0x361b18323001a 0x2122013c4c90f09 0x18fc018c139007e)) (q (w 0x1bd201fc639017e 0xfc2eb4041872e 0x78422d87b2808b 0x65c17e863a80b7) (w 0x18e201fc1df007e 0x12f423e83ab105e 0x4e43bf843d02fa 0xfc32380710c7e)))) (q (q (q (w 0x175c2d8863d09a2 0x16c41b682c0807f 0x1e3414d40618c8e 0x4e402d40878e16) (w 0x8a40ec81b880b7 0x1d9c0f3408b80b6 0x8b405a846f1092 0xd8c23e83c70eca)) (q (w 0x3be0b887ae81db 0x7dc077886f0d4d 0x31c0f2802f08ba 0xd542188265016a) (w 0x3b430a80c90792 0x7ac09c860f0c02 0xbe006860506c6 0xf2435384d70f5d))) (q (q (w 0xa1c3d9845910de 0xbe0068605005e 0x31e0c881950de5 0x3b60b085210471) (w 0x3be0ff82110ca1 0x4360f4886b04b9 0x132c08683df0001 0x132c39040018486)) (q (w 0x612180010c92 0x6000811b0bb1 0x1934086c77f0c95 0x181c2ec8001087a) (w 0xf9c1d881e28003 0x45e2ec85db06a2 0x6aa018c0bf0061 0x179208dc3770122)))))) (q (q (q (q (q (w 0x174407e85d3022e 0xf7c2f283910bb6 0x53e02b8492822f 0xdfa062c0c5049d) (w 0x1a4c316415f89aa 0xfec1bd808906a2 0xc0c08483cd04f6 0x342ec814f0006)) (q (w 0x5b6264870482c3 0x1a4c1cb83851089 0x69c114816d0bce 0xd4407c8517049e) (w 0xb5c2e985e10ba2 0x17640a780030112 0x3e60b08581001a 0x3ac02580d50031))) (q (q (w 0x31412984fb034e 0x9a40848581036a 0x53c2e985e106ce 0x342ec800306a2) (w 0xa5200cc15f0ba2 0x17ec22e8315039a 0x126c06283850a76 0x64c13f808f0902)) (q (w 0x178400c8727057a 0x3e41ac814f0ba6 0x342ec800306a2 0x66186815f0ba2) (w 0x6600c815f110d 0x642f383cf0269 0x661b280f906b2 0x1742025c249022d)))) (q (q (q (w 0xd1c02580c58112 0x12e00c85db0006 0x54a075c0c70961 0xb6c0d240f987a6) (w 0x126c24183ed007a 0xd4408bc391007b 0x174c04485d10206 0x53e24a80190bb6)) (q (w 0x642ed85e10199 0x6642f380890ba2 0x17640a785e51102 0x1afc07340198096) (w 0x174400c80e501f2 0x179404483610f16 0x12c2ec8323029e 0x12e05485d08033))) (q (q (w 0x642eb835102e1 0x1ac12740a98bca 0x4b41c582be80d7 0x25a066c0190bae) (w 0x4f437940978032 0xec1a240e7846e 0x334342403b8de6 0x642eb80cd8206)) (q (w 0x4b61e4822081f3 0xd6c05482990e4e 0x28407a80cb016a 0x17641b180190bae) (w 0x2242e8830d012e 0x22407c85da8113 0x12e00c85d70096 0x17941a187550bcd))))) (q (q (q (q (w 0x642eb84cf0992 0x176a025c0c50096 0x642eb804b019a 0xc3234019818a) (w 0x12e17e865500ae 0x22619680570149 0xe84360886b0479 0x6342194097814a)) (q (w 0x27c1a287250c32 0x2fc24a818b007e 0x12c04b80890006 0x77c052403f85fa) (w 0x5ca01fc2fd007e 0x3aa01fc03f0742 0x29c3d84089846e 0x1ec09a4097832e))) (q (q (w 0x181a03dc3a1039e 0x7ba054c03f0562 0x5a421682751066 0xd9407880a903da) (w 0x133c1d0864b0222 0x210a03dc07b0caa 0x43a054c3d907a6 0xd412781430312)) (q (w 0x81c06880cb04a6 0x15c2c54035813e 0x122c3dc40c58b1a 0x213c08d82ae819b) (w 0x12741f382c30762 0x641f6849b0906 0x65a075c39101ee 0xd8c2bd80f98dce)))) (q (q (q (w 0x43e2ad83470a46 0x157406884770fbd 0x15ec02a80970202 0x25e188830d002e) (w 0x1842080c807032d 0xfc017855d0142 0xa7c0248843001a 0x404087831d012e)) (q (w 0x25e00c83470ab6 0x1574050870f0eb9 0xa208dc4cf0f1e 0x25c1e280b30862) (w 0x7ac3a580490236 0x43c2678299001a 0xbc21a88590432 0xd1c080857b007e))) (q (q (w 0xa600c855b0af2 0x10d4014828700b5 0x4042bd803f005e 0x642ad83470af2) (w 0xc3409682848053 0x43c080857b001a 0xd1c00c855b0052 0x70415040298af2)) (q (w 0xabc01c807f0a26 0x48403b876b0596 0x142ad862b07fe 0x4e413a82630a46) (w 0x157413683470af2 0x129a002c019001a 0x444228802f85de 0x7ac12c82550056))))))) (q (q (q (q (q (q (w 0x3c4047813103b6 0x2fc08c80cf1032 0x13ba015c365061a 0x13541c3868d005e) (w 0xbc0f58166805f 0x8540158055002e 0xd942ad84010126 0x98c291831b04fe)) (q (w 0x9b40b280330032 0xae2bb80bf092a 0x1601480050ad5 0x15aa017c08302d9) (w 0xae002803f0056 0x5c08482690949 0x64349837b01fe 0x9b401585a7041e))) (q (q (w 0x5e13f8365061a 0xac136802f094d 0x18841e082ba8057 0x9fc136802b026a) (w 0xc2e4402b86ca 0x15dc0158571002e 0x15dc1a4826d000a 0x1c5c0cb4005800a)) (q (w 0x1408a857a802f 0x5c00c402b8aba 0x15ec2ad82750af2 0x1c5c2e04017800a) (w 0x76c0fb80ea805f 0x15ac017821501a6 0x9d413185230006 0x156c13681190066)))) (q (q (q (w 0x9fc00b80050af6 0xdaa002c0190056 0x18ba00bc56b0052 0xbe002802b896e) (w 0x15ec019c1970031 0x11dc017856b007e 0xbe2b580030aee 0xaa201cc0030ad5)) (q (w 0x1d0414a808f06f6 0x9c4081847704de 0x158c3f1857b002e 0x15dc2b58005005e) (w 0xe42bb83610072 0x11dc01c85770056 0xfaa015c56b000a 0xacc15c802b0052))) (q (q (w 0x5e2b58017056a 0x62a014c057056d 0xf24054402b80ae 0xe60838058805f) (w 0x52202cc36508e5 0x107414e407f88fa 0x23e05080948107 0x6c2049c0b70e59)) (q (w 0x5c1c882630206 0x101400b40958af6 0x34343855c802f 0x643da855a812f) (w 0xd8c14f8579050e 0x25c0248005061a 0x1417e84c4800b 0x15ec1a38032800b))))) (q (q (q (q (w 0x1cd200bc017000a 0x15da04bc4110dea 0x79a054c01700ae 0x1dfc43180b389e2) (w 0x642bc80bf0272 0x158a069c0170aee 0x34c26484cb012a 0x15e204ac0170aee)) (q (w 0x15dc04a85710062 0x10200bc019002e 0x5c2ad4041885e 0x9a419086f0802f) (w 0xd94186869d05f6 0x1354124834704fa 0xd204ac6530cbe 0x3d404f82070276))) (q (q (w 0x96c1f8825c806b 0x3ae104811281a7 0x10f422d88310fb9 0x3fe09c81b90f66) (w 0x40622888030031 0x17e09c81d500bd 0x8e01280230d61 0x43e1a782df0699)) (q (w 0x1fa088c055030d 0x197c20285b90426 0x171438e84dc80ff 0x10ec12f856d01e2) (w 0x6540e1822900ca 0x7940f3843d05c2 0x19609c84a31096 0x12ec045846f0779)))) (q (q (q (w 0x19405a83db0486 0x19642dc861f0032 0x562032c07f08fa 0x1fe32f83330b72) (w 0x128411182cd0239 0x8642458437019a 0xf442b087a08227 0x49432b41158666)) (q (w 0x73c31d80ab062e 0xccc06081151086 0x1fe32f860900fe 0x1c22055c84b0c7d) (w 0x5400241158272 0xe8c1cd800b0022 0x46601f8604800b 0x10f405a868b107d))) (q (q (w 0x22c08a81e7050e 0x5a08dc3c70272 0x2e00a80110016 0x153a008c3c3079a) (w 0x4761e7801586ca 0x185c1c8832b0079 0x19c002403d81fa 0x11f41e384c90306)) (q (w 0x496094833680cf 0x1f72094c1f70ed9 0x11bc1a9412d887a 0x6ec35c80868263) (w 0x189c0e980ca810f 0x1606080048277 0xf6322803d0c09 0x4f6307801f0c11)))))) (q (q (q (q (q (w 0x4c004800f0151 0x197c33a801e8153 0xf4400541438c4e 0x189c2d4801e8293) (w 0x2a605485b0829f 0x12ea0a7c389029d 0x8a405a82870b3a 0x11f442c880d0116)) (q (w 0x5663d5860c82a7 0xd54237828701fd 0x119207fc47d06ae 0x1214119409b8136) (w 0x8a4096415f8402 0x4b609c81e71096 0x4b4143846f0459 0x3fc05a83c70946))) (q (q (w 0x19d207fc363078e 0x44c0a4412d8b4a 0x11f426188150182 0x8a4096801e8227) (w 0x1f4416401f8c4e 0x48416581f080fb 0x1dfc03b83ff0ed6 0x20400f40778272)) (q (w 0x203408f81ac803f 0x8bc11586270376 0x216c09c814d003a 0x1424093807c8103) (w 0x2043ac822f0456 0x216c09c814d003a 0x12ac02b864d0c9e 0x50a00fc01f0032)))) (q (q (q (w 0x425585190f3e 0x7c03ec22900ae 0xe2405380868103 0x127400d828a810f) (w 0x47e1c484750e26 0x4861c482830885 0x13640b5804d0179 0x15a4090809901ba)) (q (w 0x13f428085030a9a 0x1f5c0a68151025e 0x12541c4867b0c4e 0x6c19b404d823e) (w 0x2c4076401b866a 0x127422b84850806 0x125433d849b0e26 0x5fc22140bd8712))) (q (q (w 0x100c16840ed8712 0xfb416d80970e6a 0x53407680dd0d0a 0x13431580bd0fae) (w 0x21c24a867b0c4e 0x1372026c3890036 0x4dc11c851f0132 0x11d424e8177029a)) (q (w 0x55c1c4801b0c4e 0xd1c026821702aa 0x20400f80190956 0x13402b8000809b) (w 0x1b9c32b401f803e 0x197c32c86490226 0x196c00c80a900ae 0x10f43bc8658809b))))) (q (q (q (q (w 0x20623f84530982 0x126c24c83930105 0xf6c0408752810f 0x8a400f804d08fa) (w 0x134324820f0032 0x25e02b8229003e 0x2f625584cb00c9 0x192405e80970c11)) (q (w 0x7c026849500ae 0x1cec24d401f8452 0x3fc338409784a6 0xc24107809681bb) (w 0x11fc248800b01ba 0x11f420383c70976 0x25e00c816d0992 0x1c8421e810d064d))) (q (q (w 0x642648229012e 0x3b606e8018812f 0x400c80ff0cc5 0x6cc094410d80ae) (w 0x1dfc1ca860d0936 0x11fc05487750032 0x11f425d84bd087a 0x132402b8001078e)) (q (w 0x101c076810d821a 0x7c02b80970002 0x25e43b801f8452 0x10f414380b50b65) (w 0x4e408a805b03ce 0x205433880ed88fa 0x48600c83db023f 0x1bcc0af809b04cd)))) (q (q (q (w 0x12541c4867b0c4e 0x19641c4801b0066 0x48400c805701da 0x21d200dc3db003e) (w 0x130c32f40ed803e 0x924107807f80fe 0x3b400f8019049a 0x21640ac867081db)) (q (w 0x48602b80330032 0x20a4198840305a5 0x1d2404c845708be 0x16c0f0814d00e6) (w 0x1ce1c4885b0272 0x1cc04cc2430c19 0x6400f812108fa 0x1cc121806e80e7))) (q (q (w 0x1be076801b0956 0x194038c85900e1 0x1bc30486590996 0x2a4255801b01da) (w 0x192200dc01f0032 0x7c00d800110ea 0x484000401b80ae 0x6ec0e5406f80ae)) (q (w 0x6c00f806f0066 0x6e00c805701da 0x19412188590225 0x6c30486590996) (w 0x2a425580ed0002 0x6e02b801f0032 0xf1c26480050d4d 0xf1c086811e800b))))))))) (q (q (q (q (q (q (q (w 0x26400c80570002 0x400f80190236 0x6c2648057012e 0x117c41480828037) (w 0xce1ed8152803f 0xcc33180a71001 0x38c33640338032 0x19620e841f0cca)) (q (w 0x130c33886e70cd1 0x6400d80650066 0x15c00c81970067 0x193c07c864a80cb) (w 0x92403f80650c9a 0x1ba032c0570032 0x1c2032c06500fa 0x1fc026865f0452))) (q (q (w 0x6405480650cb2 0x11740e0801e809b 0x18ac03b401f88ae 0x21c1ed808080cb) (w 0x11f4114822b0496 0x7a037c6090346 0x78417081c10706 0x189c037811500b6)) (q (w 0x68c40881390cb6 0x2f440880650c12 0x53c32d86590c92 0x12ac02b804d092a) (w 0x86200fc0190036 0x7c05480670066 0xce00c801f01ba 0x1dc080827700e9)))) (q (q (q (w 0x31421f8313064e 0x6a40cf80330c9e 0x15c00d819d0956 0xce00c801f0992) (w 0x8a4109869d04bd 0x6c0ce811b02a6 0x184c16084c907be 0xcc00083c7000a)) (q (w 0x6400f80a900ae 0xcc00080050ce2 0xbcc002c01f00ae 0x46c114810c8037) (w 0x6c00080050992 0xce00c801f00ae 0x1401980990219 0x162a002c01f0036))) (q (q (w 0x1b9c31e401b820a 0x7e00286410032 0x7d406680d90015 0x88c3b9871f038a) (w 0x7c0a582190342 0x2a424584c30e7a 0x92401e80050c7e 0x6a019c0050c76)) (q (w 0x4040fb821d00f2 0x7c10c863d019a 0x6405484c3086e 0xf418380050c76) (w 0xcc1ea83dd0016 0x1431d82490c7e 0x7e00c80ff0037 0x2fc425818503cd))))) (q (q (q (q (w 0x1409c801f0c72 0x18fc00c801b0992 0x4c425d401b800a 0x46c0458229050e) (w 0x132400c847d078e 0x12ac1b68152803f 0x132c1a381970067 0x64002801b0c0a)) (q (w 0x20bc3db884a807b 0x4e401e8639017e 0x6c30284cb0c7e 0xf6002863b0032) (w 0x84c11481b301a5 0xcc08d8061000e 0x181426584ab003e 0x64002863f0036))) (q (q (w 0x20bc05980aa800f 0x4e40038639017e 0x64302863f0996 0x16002801b007a) (w 0x66c003c39d0015 0x6e23e81cf0182 0x5a00fc20f022d 0x260098009001e)) (q (w 0x18a007c0fd003d 0x2bc14481790616 0x11c1a981810d8e 0xc8c23e83610482) (w 0x14004821f0036 0xb242e3865e8027 0x6c23e87cb016a 0x182200fc009000a)))) (q (q (q (w 0xd8432b80bd01d6 0x1400d801f0cbe 0x3400980090032 0xba2009c3db000a) (w 0x12d200dc423083e 0x7e200fc237018e 0x215411885290076 0xee1e9800a8067)) (q (w 0x3ec14c83a90015 0x242df403d899e 0x1360048132808f 0x56a02dc0090341) (w 0x2421440618012 0x2402381ae8013 0x27c0924009838e 0x1960f7867080c7))) (q (q (w 0xca033c03f0c0d 0x1912019c7c9016e 0x19c329406f8232 0x19cc009864c80cf) (w 0x6000865480e3 0x1ce33e80130ca5 0x1d630a80130c0d 0x1de32480130cc1)) (q (w 0xf61af83a10079 0x1e609c82470191 0x1f630c81750d61 0x1862003c3a5000d) (w 0x27c2e3812b01de 0x7fc0e6407f8376 0xb642dd4081837a 0x19c3244083813e)))))) (q (q (q (q (q (w 0x4c025866080cf 0x13aa025c07300ce 0x192a043c0d10146 0x18fa045c66b0026) (w 0x12fa04bc065001a 0x20404180a30126 0x1ac40dd80f700fe 0xe3c02e80e880ff)) (q (w 0x21c27b82c501aa 0x121c3ca80f70276 0x22400f823701ce 0x7e04f807f02ba) (w 0xfb404d802510e1 0xe2c31b80830dfe 0x9605380f7011e 0x19c30682fd0cb1))) (q (q (w 0x94323401f803e 0xd400f8070804b 0x7e01086270cda 0x7e00f809f00f9) (w 0xfc06880f70cb1 0xcc0a0860d028e 0x1c404f86b10246 0x7c31383470cda)) (q (w 0x47200fc0650ce2 0x141a010c4cd0d3a 0x1f405d80b70146 0x27c2e380f70102) (w 0xce0dd813f0c4e 0x201c13580790115 0x17600f80190006 0x4e403c82470049)))) (q (q (q (w 0x6402e857d000a 0xac3274025803e 0x8c04d850a80bb 0x6ec09d806301c2) (w 0x29c040850d0952 0x29c0dd807d027e 0x15c001806e8047 0x62031c33300ce)) (q (w 0x1d2032c62700f2 0x18c1a380650096 0x27c00f80250d6e 0x7c33a8032804b) (w 0x2142754033804a 0x30c06d80f3003a 0x1ac430c86891032 0x343298631013e))) (q (q (w 0x164008401d8cbe 0x1e2008c365002a 0x7c322801d0c62 0x8a00ac0250066) (w 0x7c00a86750c62 0x109c0394015804a 0x184a00ec025002a 0xd432f80050042)) (q (w 0x19f433a8631003a 0xea00ac025002a 0x14323401d87b2 0x562028014803f) (w 0x1812008c10b0021 0x4d2010c00d05fa 0x1632005c00b0732 0x341b28655004e))))) (q (q (q (q (w 0x23400b4023861a 0xa0403083d90f22 0x3941a0839d000e 0x1e3c23b832306c2) (w 0x96118805e800f 0x102c407810f0b2d 0x189c29986fd063e 0x37c40c4027817e)) (q (w 0x13c44174033817e 0xd609c835d1096 0x5e201dc0150159 0x5410c404b802a) (w 0x17e00a821e80b3 0x16a026c0150099 0x540cb405b802a 0x5600a824080c3))) (q (q (w 0x5a032c0050ca9 0x7400a83610d7e 0x1e003878f0076 0x1ddc28a81bf00a1) (w 0xdc28684e30176 0x1f0c00d816f03f6 0x7611886cf049e 0x197a01bc0610031)) (q (w 0x93c107863b000e 0x192430480f50462 0x3d400e4051806e 0x1c52033c627003b) (w 0x3d440b871d09ca 0x189c03ac06700e3 0x14400d82310f2a 0x6e0288627027a)))) (q (q (q (w 0x12c01d80d70651 0x1fbc1674017802e 0x163c017805501e6 0xc8c02f80390d7e) (w 0xd84003801706c2 0x18ec191805f002a 0x1e00c80370036 0x139420180b10a21)) (q (w 0x85c295849708ba 0x1f6c0168465066e 0x2843aa839509ae 0x187c32f80158902) (w 0x5e03086570cb6 0x11fc1d382cd0fd5 0x8ec004805b0872 0x1ce4114823f008e))) (q (q (w 0xcb426881b700da 0x163c05081d100b2 0x1bdc16540098222 0x2400b402f84f2) (w 0x1c00c801b00c2 0x1c01b8648800f 0x260018612800f 0x6400180310ce1)) (q (w 0x5e00382dd000e 0x5e00b81df000d 0xa3a00dc2250cd1 0x2e418f880f021e) (w 0x17140134037840a 0x196201cc0bf0e3a 0x6400b80070062 0xf403a863c800f))))))) (q (q (q (q (q (w 0x199431187950676 0x1c01f860b0462 0x6a00bc6690c96 0x182a00bc017068e) (w 0x1ea400b401b85fa 0x192c003801b002f 0x15c008863c8037 0x5c30584d50036)) (q (w 0x4242c94017800e 0x19c4267875f0222 0xd8c1868025012e 0x6e3d4800700ce) (w 0x42400c81110b09 0x1ebc03782fd0ebe 0xc341b1800d0036 0x840034025800e))) (q (q (w 0x8400a80188043 0xbf430740158c4e 0x6c0038025002a 0x186c00e4015802e) (w 0x18e43ca8071002a 0x186c003865300f6 0x6e11880150c9e 0x181c11883690f31)) (q (w 0x6e00a86070036 0x29400ec4d50021 0x5600a80070036 0x7ec0df88790525) (w 0x93c03582510efa 0x3d410280290056 0x1df4021842a8037 0xa4015801b0912)))) (q (q (q (w 0x5c07a817b040a 0xdc272401b802a 0x1df40a288890a6a 0x814014802b0036) (w 0x1ea400a80f502f6 0x254004401b8032 0xd1c1ef806f00c6 0x6c00a800700ae)) (q (w 0x9600e860e8043 0x9429e83b9031d 0x1040278053004e 0x1c05f83b70066) (w 0x1143138015002e 0xd1c02b801b0042 0x213a003c019002a 0x5620487a50e1a))) (q (q (w 0x32c33e809106ee 0x19ac31a86790006 0x6407b8061017e 0x19e40f94017800e) (w 0x6e00380190c6a 0x2fc00d801d0c29 0x1984003800d0caa 0x1c5200bc007002e)) (q (w 0x8143df800f0cea 0x18405f81030b96 0xe400a400f8032 0x3dc004860b0c1e) (w 0x132004c01900c2 0x1243ff810700d2 0x166407b8311019e 0x64030821b017e))))) (q (q (q (q (w 0x117c10b82f8802b 0xb6c40482c3093a 0xe443d284090cf6 0xc040078009002a) (w 0xc31380bf0436 0x64003801700c2 0x260fe80188007 0x182432c84cb0069)) (q (w 0x196c32480bf0012 0x5c00986270006 0x6a401140038032 0x1ec039820f04a6) (w 0x2600c8007001a 0x189c02e809d0d11 0xd2c005400f8032 0x93c114816d079e))) (q (q (w 0x34102800f041e 0x132408e80f10012 0x2600180170032 0x4242c280bf0e01) (w 0x132408e80f10022 0x5c00480010032 0x60038003001a 0x1da001c007003e)) (q (w 0x26003801900c2 0xb407a81630e29 0x19e4050802f0fe2 0xc00c866b0c6a) (w 0x140038615000e 0xbf400440058002 0x14003805700ca 0x30002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h60 h64 h76 h79 h91 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753599 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1507,(R (R Z2537 u114 114) u115 115),Z4065⟩,⟨(R u1 Z417 1),(R u100 Z1753 100),(R u57 Z3106 57),(R u1 Z417 1)⟩,⟨(R u12 Z795 12),(R u120 Z2045 120),Z3495,(R u12 Z795 12)⟩,⟨(R u85 Z1108 85),(R u14 Z2333 14),(R Z3900 u84 84),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1539,(R u37 (R u21 Z2719 21) 37),Z4086⟩,⟨(R u14 (R u12 Z472 12) 14),(R u37 Z1873 37),Z3205,(R u14 (R u12 Z472 12) 14)⟩,⟨Z896,Z2086,Z3610,Z896⟩,⟨Z1188,Z2367,Z3983,Z1188⟩⟩,⟨⟨(R u65 Z116 65),Z1588,Z2824,Z4118⟩,⟨(R u27 Z528 27),(R u37 Z1907 37),Z3263,(R u27 Z528 27)⟩,⟨(R u27 Z956 27),Z2167,Z3668,(R u27 Z956 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2411,(R Z4004 u115 115),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1657,(R u121 Z2930 121),Z4140⟩,⟨(R u14 Z687 14),(R u37 Z1970 37),Z3322,(R u14 Z687 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2251 100),Z3810,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,(R Z4028 u84 84),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1513,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4070⟩,⟨(R u65 Z437 65),Z1782,(R u57 Z3118 57),(R u65 Z437 65)⟩,⟨(R u79 Z812 79),(R u120 Z2051 120),Z3517,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),Z2341,Z3905,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1553,(R u101 (R u85 Z2745 85) 101),(R Z4090 u115 115)⟩,⟨(R u14 Z476 14),(R u37 Z1878 37),Z3210,(R u14 Z476 14)⟩,⟨Z901,(R u121 Z2106 121),Z3635,Z901⟩,⟨Z1199,(R Z2379 u78 78),Z3989,Z1199⟩⟩,⟨⟨Z141,Z1606,(R u120 Z2840 120),Z4124⟩,⟨(R u12 Z567 12),(R u37 Z1911 37),(R u120 Z3298 120),(R u12 Z567 12)⟩,⟨Z995,Z2188,Z3691,Z995⟩,⟨Z1288,(R u79 Z2415 79),Z4014,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1677 1) 37),(R u121 Z2935 121),(R Z4146 u114 114)⟩,⟨(R (R u14 Z693 14) u142 142),(R u101 Z1987 101),Z3328,(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3817,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R Z2459 u64 64) u176 176),Z4035,(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u14 Z1517 14),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4074⟩,⟨(R u14 (R u12 Z460 12) 14),(R u100 Z1796 100),(R u121 Z3143 121),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 (R u100 Z2056 100) 120),Z3524,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R u14 Z2345 14),(R Z3910 u114 114),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u27 Z1560 27),Z2771,Z4099⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z932 u84 84) u114 114),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3644,(R (R Z932 u84 84) u114 114)⟩,⟨(R u120 Z1218 120),Z2387,Z3996,(R u120 Z1218 120)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2909 120),Z4128⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1939 101),(R u120 Z3305 120),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3703,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,(R Z4019 u84 84),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z374 u136 136),(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),(R Z4152 u115 115)⟩,⟨Z777,Z2009,Z3380,Z777⟩,⟨(R u21 Z1079 21),(R Z2299 u173 173),Z3823,(R u21 Z1079 21)⟩,⟨(R u21 Z1462 21),Z2480,Z4040,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1527,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4082⟩,⟨(R u14 Z466 14),(R u116 (R u100 Z1850 100) 116),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z466 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2070 57),Z3548,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),Z2356,Z3916,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1577 u15 15),(R u120 Z2794 120),Z4114⟩,⟨(R u12 Z516 12),(R u101 Z1898 101),Z3259,(R u12 Z516 12)⟩,⟨(R u27 Z945 27),Z2161,Z3661,(R u27 Z945 27)⟩,⟨Z1235,Z2399,Z4000,Z1235⟩⟩,⟨⟨(R u100 Z174 100),Z1645,(R u57 Z2926 57),(R Z4134 u115 115)⟩,⟨(R u79 Z660 79),(R u37 Z1959 37),Z3317,(R u79 Z660 79)⟩,⟨(R u21 Z1048 21),Z2220,Z3754,(R u21 Z1048 21)⟩,⟨Z1338,(R u79 Z2426 79),(R Z4024 u84 84),Z1338⟩⟩,⟨⟨Z404,Z1732,(R u121 Z2979 121),Z4160⟩,⟨(R u14 Z791 14),(R (R Z2034 u36 36) u56 56),Z3446,(R u14 Z791 14)⟩,⟨(R u21 Z1085 21),Z2325,Z3866,(R u21 Z1085 21)⟩,⟨Z1501,Z2485,Z4044,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u14 Z1510 14),Z2560,Z4066⟩,⟨(R u1 Z420 1),Z1756,(R u57 Z3111 57),(R u1 Z420 1)⟩,⟨(R u12 Z796 12),Z2046,Z3496,(R u12 Z796 12)⟩,⟨(R u85 Z1111 85),Z2335,Z3901,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1541,(R u37 (R u21 Z2720 21) 37),(R Z4087 u114 114)⟩,⟨(R u12 Z473 12),(R u37 Z1874 37),Z3206,(R u12 Z473 12)⟩,⟨Z897,(R u121 Z2093 121),Z3613,Z897⟩,⟨Z1193,Z2369,Z3984,Z1193⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1589 79),(R Z2827 u56 56),Z4119⟩,⟨(R u27 Z532 27),(R u37 Z1908 37),(R u120 Z3292 120),(R u27 Z532 27)⟩,⟨Z959,Z2168,Z3670,Z959⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u79 Z2412 79),Z4007,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1659,(R u121 Z2931 121),(R (R Z4141 u114 114) u115 115)⟩,⟨(R u14 Z688 14),(R u37 Z1972 37),Z3323,(R u14 Z688 14)⟩,⟨(R u85 Z1060 85),(R u100 Z2254 100),Z3811,(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2439,(R Z4029 u84 84),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u14 Z1514 14),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4071 u114 114)⟩,⟨(R u65 Z443 65),Z1785,(R u121 Z3132 121),(R u65 Z443 65)⟩,⟨(R u79 Z813 79),Z2052,Z3519,(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),(R u14 Z2342 14),Z3907,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u27 Z1554 27),(R u101 (R u85 Z2746 85) 101),Z4091⟩,⟨(R u14 Z478 14),(R u37 Z1879 37),Z3211,(R u14 Z478 14)⟩,⟨Z903,(R u121 Z2109 121),Z3639,Z903⟩,⟨(R Z1205 u56 56),Z2382,Z3991,(R Z1205 u56 56)⟩⟩,⟨⟨(R u12 Z146 12),Z1608,(R u120 Z2841 120),(R Z4125 u114 114)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 Z1913 37),(R u120 Z3299 120),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1001,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3692,Z1001⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2416,Z4015,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121),(R Z4147 u114 114)⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1995 101),Z3351,(R (R u14 Z695 14) u142 142)⟩,⟨Z1076,(R u37 Z2287 37),Z3818,Z1076⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4036,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1518,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4077⟩,⟨(R u12 Z462 12),(R u100 Z1800 100),(R u121 Z3144 121),(R u12 Z462 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2057 120),Z3525,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1143 21),Z2346,(R Z3911 u115 115),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1562,(R Z2776 u56 56),Z4100⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 Z1890 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z941 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3645,(R u27 Z941 27)⟩,⟨(R u120 Z1223 120),Z2388,Z3997,(R u120 Z1223 120)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2923 57),Z4131⟩,⟨(R u14 Z625 14),(R u101 Z1940 101),Z3306,(R u14 Z625 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2217,Z3750,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1335,(R u79 Z2421 79),(R Z4020 u84 84),Z1335⟩⟩,⟨⟨(R Z375 u136 136),(R u101 (R u65 Z1704 65) 101),(R u121 Z2944 121),(R Z4153 u115 115)⟩,⟨(R u14 (R u12 Z788 12) 14),Z2011,Z3382,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3824,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z2482,Z4041,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1530,Z2700,Z4083⟩,⟨Z469,(R u116 (R u100 Z1858 100) 116),(R (R (R Z3181 u58 58) u64 64) u190 190),Z469⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2074 57),Z3550,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1170 85),Z2358,Z3917,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1582 79),(R Z2804 u114 114),Z4115⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R Z1904 u69 69) 101),Z3260,(R u27 (R u12 Z520 12) 27)⟩,⟨Z946,Z2164,Z3663,Z946⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2404 u15 15),(R Z4001 u114 114),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1653,(R u57 Z2927 57),Z4135⟩,⟨(R u14 Z674 14),(R u37 Z1960 37),Z3318,(R u14 Z674 14)⟩,⟨(R u21 Z1049 21),Z2221,Z3755,(R u21 Z1049 21)⟩,⟨Z1339,(R u79 Z2427 79),(R Z4025 u84 84),Z1339⟩⟩,⟨⟨Z405,(R Z1734 u36 36),(R u121 Z2982 121),Z4161⟩,⟨(R u14 Z792 14),(R u100 Z2042 100),Z3447,(R u14 Z792 14)⟩,⟨(R u85 Z1103 85),Z2329,Z3868,(R u85 Z1103 85)⟩,⟨(R u14 Z1503 14),Z2486,Z4045,(R u14 Z1503 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1511,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4068⟩,⟨(R Z429 u137 137),(R Z1763 u114 114),(R u57 Z3112 57),(R Z429 u137 137)⟩,⟨Z797,(R u100 Z2048 100),Z3500,Z797⟩,⟨Z1129,(R u14 Z2339 14),Z3903,Z1129⟩⟩,⟨⟨(R u1 Z45 1),Z1544,(R u101 (R u85 Z2736 85) 101),(R Z4088 u114 114)⟩,⟨(R u12 Z474 12),(R u37 Z1875 37),Z3207,(R u12 Z474 12)⟩,⟨Z898,(R u121 Z2100 121),Z3632,Z898⟩,⟨Z1194,Z2372,Z3987,Z1194⟩⟩,⟨⟨(R u65 Z125 65),(R u79 Z1595 79),(R Z2829 u56 56),Z4122⟩,⟨(R u79 Z551 79),(R u37 Z1909 37),Z3293,(R u79 Z551 79)⟩,⟨Z990,Z2169,Z3689,Z990⟩,⟨(R u121 Z1268 121),Z2413,Z4008,(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R u121 Z2933 121),(R Z4142 u114 114)⟩,⟨(R u14 Z689 14),(R u101 Z1985 101),Z3325,(R u14 Z689 14)⟩,⟨(R u85 Z1061 85),(R u100 Z2260 100),Z3813,(R u85 Z1061 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4032 u84 84),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1515,Z2606,(R Z4072 u115 115)⟩,⟨Z455,(R Z1787 u36 36),(R u121 Z3137 121),Z455⟩,⟨Z823,(R u120 (R u100 Z2054 100) 120),Z3521,Z823⟩,⟨(R u21 Z1140 21),Z2343,Z3908,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1557,Z2753,Z4092⟩,⟨Z495,(R u37 Z1882 37),Z3231,Z495⟩,⟨Z906,Z2117,Z3641,Z906⟩,⟨(R Z1206 u56 56),Z2383,Z3992,(R Z1206 u56 56)⟩⟩,⟨⟨Z147,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u116 Z2896 116) 120),(R Z4126 u115 115)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3300,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3694,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z4016,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z336,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),(R Z4148 u115 115)⟩,⟨(R u79 Z751 79),(R u101 Z1996 101),Z3353,(R u79 Z751 79)⟩,⟨(R u21 Z1077 21),(R u37 Z2290 37),Z3820,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4037,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u14 Z1519 14),(R (R Z2617 u52 52) u179 179),Z4078⟩,⟨(R u12 Z463 12),(R u100 Z1846 100),Z3158,(R u12 Z463 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2064,Z3545,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),(R u14 Z2348 14),Z3912,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u27 Z1566 27),(R Z2777 u56 56),Z4101⟩,⟨Z512,(R u101 Z1894 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z512⟩,⟨Z943,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3649,Z943⟩,⟨(R u120 Z1224 120),Z2390,Z3998,(R u120 Z1224 120)⟩⟩,⟨⟨(R u12 Z158 12),Z1643,(R u57 Z2924 57),Z4132⟩,⟨(R (R Z644 u5 5) u15 15),Z1957,(R u120 Z3310 120),(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1044 21),Z2218,Z3752,(R u21 Z1044 21)⟩,⟨Z1336,(R u79 Z2424 79),(R Z4021 u84 84),Z1336⟩⟩,⟨⟨Z401,Z1712,(R u121 Z2945 121),Z4158⟩,⟨(R u14 (R u12 Z789 12) 14),Z2020,Z3384,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1081 21),(R u101 Z2310 101),Z3825,(R u21 Z1081 21)⟩,⟨Z1496,Z2483,(R Z4042 u114 114),Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,(R u37 (R u21 Z2710 21) 37),Z4084⟩,⟨(R u14 (R u12 Z470 12) 14),(R u116 (R u100 Z1861 100) 116),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u14 (R u12 Z470 12) 14)⟩,⟨Z883,(R u57 Z2076 57),Z3551,Z883⟩,⟨Z1182,Z2361,(R Z3981 u84 84),Z1182⟩⟩,⟨⟨(R u1 Z103 1),Z1583,Z2806,(R Z4116 u114 114)⟩,⟨(R u12 Z521 12),Z1905,Z3261,(R u12 Z521 12)⟩,⟨(R u27 Z953 27),Z2165,Z3665,(R u27 Z953 27)⟩,⟨(R u57 Z1242 57),(R Z2408 u15 15),(R Z4002 u114 114),(R u57 Z1242 57)⟩⟩,⟨⟨(R u14 Z262 14),Z1654,(R u57 Z2928 57),Z4136⟩,⟨(R u14 Z683 14),(R u37 Z1961 37),Z3319,(R u14 Z683 14)⟩,⟨(R u21 Z1050 21),Z2222,Z3756,(R u21 Z1050 21)⟩,⟨Z1340,(R u79 Z2428 79),(R (R Z4026 u84 84) u114 114),Z1340⟩⟩,⟨⟨(R u1 Z408 1),(R Z1735 u36 36),(R u121 Z3037 121),Z4167⟩,⟨(R u14 Z793 14),(R u120 (R u100 Z2043 100) 120),Z3488,(R u14 Z793 14)⟩,⟨(R u85 Z1105 85),Z2330,Z3898,(R u85 Z1105 85)⟩,⟨Z1504,Z2487,Z4048,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u14 Z1512 14),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4069⟩,⟨(R u65 Z434 65),Z1765,(R u57 Z3117 57),(R u65 Z434 65)⟩,⟨(R u79 Z811 79),(R u120 (R u100 Z2049 100) 120),Z3505,(R u79 Z811 79)⟩,⟨(R u21 Z1130 21),Z2340,Z3904,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1550 u78 78),(R u101 (R u85 Z2742 85) 101),(R Z4089 u115 115)⟩,⟨(R u12 Z475 12),(R u37 Z1876 37),Z3208,(R u12 Z475 12)⟩,⟨Z899,(R u121 Z2102 121),Z3633,Z899⟩,⟨Z1196,(R Z2377 u78 78),Z3988,Z1196⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1599 79),(R Z2830 u56 56),Z4123⟩,⟨(R u79 Z556 79),(R u37 Z1910 37),Z3294,(R u79 Z556 79)⟩,⟨Z992,Z2170,Z3690,Z992⟩,⟨(R u121 Z1271 121),Z2414,Z4013,(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),(R Z4143 u114 114)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1986 101),Z3327,(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1069 85),Z2276,Z3816,(R u85 Z1069 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4033 u84 84),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u14 Z1516 14),Z2613,Z4073⟩,⟨Z459,(R Z1788 u36 36),(R u121 Z3138 121),Z459⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2055 100),Z3522,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1141 21),(R u14 Z2344 14),Z3909,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1558 27),Z2770,Z4093⟩,⟨Z505,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z505⟩,⟨Z908,Z2135,Z3642,Z908⟩,⟨(R u120 Z1217 120),Z2385,Z3995,(R u120 Z1217 120)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 (R u116 Z2903 116) 120),Z4127⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1936 101),(R u120 Z3304 120),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3696,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2418 79),(R Z4017 u84 84),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z369,(R u101 (R u65 Z1698 65) 101),(R u121 Z2940 121),(R Z4149 u115 115)⟩,⟨(R u79 Z755 79),(R u101 Z1998 101),Z3373,(R u79 Z755 79)⟩,⟨(R u21 Z1078 21),(R u37 Z2291 37),Z3821,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z2472,Z4039,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u14 Z1520 14),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4081⟩,⟨(R u14 Z465 14),(R u116 (R u100 Z1847 100) 116),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 Z465 14)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2067 57),Z3546,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1154 u151 151),(R u14 Z2349 14),Z3913,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1571 27),(R u120 Z2793 120),Z4102⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1895 101),Z3258,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u27 Z944 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3651,(R u27 Z944 27)⟩,⟨(R u120 Z1228 120),Z2394,Z3999,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z164 u36 36),Z1644,(R u57 Z2925 57),(R Z4133 u114 114)⟩,⟨(R u79 Z657 79),Z1958,(R Z3313 u124 124),(R u79 Z657 79)⟩,⟨(R u21 Z1046 21),Z2219,Z3753,(R u21 Z1046 21)⟩,⟨Z1337,Z2425,(R Z4023 u84 84),Z1337⟩⟩,⟨⟨Z402,Z1729,(R u121 Z2978 121),Z4159⟩,⟨(R u14 (R u12 Z790 12) 14),Z2026,Z3445,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3854,(R u21 Z1083 21)⟩,⟨Z1500,Z2484,(R Z4043 u115 115),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,(R u37 (R u21 Z2716 21) 37),Z4085⟩,⟨(R u14 (R u12 Z471 12) 14),(R u100 Z1866 100),Z3204,(R u14 (R u12 Z471 12) 14)⟩,⟨Z894,(R u57 Z2080 57),Z3608,Z894⟩,⟨Z1187,Z2366,(R Z3982 u84 84),Z1187⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1587 79),Z2823,(R Z4117 u115 115)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u37 Z1906 37),Z3262,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u27 Z954 27),Z2166,Z3666,(R u27 Z954 27)⟩,⟨(R u57 Z1245 57),Z2409,(R Z4003 u115 115),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z270 u5 5),Z1656,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨(R u14 Z684 14),(R u37 Z1969 37),Z3321,(R u14 Z684 14)⟩,⟨(R u21 Z1052 21),Z2250,Z3757,(R u21 Z1052 21)⟩,⟨(R u27 Z1358 27),Z2435,(R (R Z4027 u84 84) u115 115),(R u27 Z1358 27)⟩⟩,⟨⟨(R u1 Z414 1),(R u100 Z1749 100),Z3105,(R u1 Z414 1)⟩,⟨(R u12 Z794 12),(R u100 Z2044 100),Z3491,(R u12 Z794 12)⟩,⟨(R u85 Z1107 85),Z2332,Z3899,(R u85 Z1107 85)⟩,⟨(R u14 Z1506 14),(R u57 Z2490 57),Z4049,(R u14 Z1506 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

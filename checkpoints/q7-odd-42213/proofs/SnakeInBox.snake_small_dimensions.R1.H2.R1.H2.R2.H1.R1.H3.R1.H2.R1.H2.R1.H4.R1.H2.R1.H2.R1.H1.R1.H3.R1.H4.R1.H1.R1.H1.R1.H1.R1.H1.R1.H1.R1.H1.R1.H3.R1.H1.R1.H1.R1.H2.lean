import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85772107743256) (lf 57349) (lf 57349)) (lf 1035927981531652230) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 11342651529) (lf 125356540198966) (lf 11342651529) (lf 11342651529)) (lf 16040452263) (lf 14027432081) (lf 17114783959)) (node (lf 47832446984211) (lf 105015642742935) (lf 16711884953) (lf 3211529)) (node (lf 10625756967207516209176) (lf 69823216705591) (lf 123709957996704) (lf 3342663))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 745549) (lf 16040960209)) (node (node (lf 26940249612297) (lf 126458065109076) (lf 26940249612297) (lf 26940249612297)) (lf 97318524493969) (lf 14295916691) (lf 13946306041455445753914)) (node (lf 18143619768329) (lf 12685107355) (lf 6107602973) (lf 3244321)) (node (lf 29140078370853) (lf 35738356260913) (lf 486445941139210276) (lf 3244381))) (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 13758931085) (lf 67076786634802)) (node (node (lf 369322658980085779) (lf 136354743648356) (lf 369322658980085779) (lf 369322658980085779)) (lf 3557187603) (lf 52232641470487) (lf 139105000128700)) (node (lf 1270064574820999186) (lf 68723839311901) (lf 12839492374437837766684) (lf 3260715)) (node (lf 125906229469349) (lf 106115624304800) (lf 495453140528414758) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 16040730831) (lf 9224480056518695862450)) (node (lf 99516071190661) (lf 4026966052) (lf 14564384981) (lf 1148555360443547838)) (node (lf 846764701413228692) (lf 106115557073053) (lf 140202833862863) (lf 3309885)) (node (lf 56628540137479) (lf 117111747289221) (lf 1941613) (lf 3277179)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 57727112241189) (lf 13356277897) (lf 1648378493358686254)) (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 15101206673) (lf 16577650871)) (node (lf 10256777044238822162438) (lf 1107986125593821334) (lf 745555) (lf 3244301)) (node (lf 123705863938201) (lf 11732696719070832541742) (lf 6913040483) (lf 3260747))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 92919873962120) (lf 1794253) (lf 15973843152)) (node (node (lf 114910844559501) (lf 123159664394326) (lf 114910844559501) (lf 114910844559501)) (lf 11879702673) (lf 1744981) (lf 17114816731)) (node (lf 17593863946248) (lf 9224227824150620029082) (lf 6510256157) (lf 3227941)) (node (lf 55528088969221) (lf 292768064666468384) (lf 1062975421309026468) (lf 3162463))) (node (node (node (lf 13355835527) (lf 2031736) (lf 13355835527) (lf 13355835527)) (lf 3020201997) (lf 5436465223) (lf 2007251)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 11289668611578937106450) (lf 47834259308566) (lf 2089087)) (node (lf 120409073885339) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3211569)) (node (lf 125906229436549) (lf 1613893) (lf 131407143297191) (lf 3244397))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 16040845519) (lf 16712114357)) (node (lf 117108525670533) (lf 1098981675319574676) (lf 123709622509721) (lf 3162371)) (node (lf 18143888220177) (lf 139100905971885) (lf 1144037465621479638) (lf 3309887)) (node (lf 10847144912193109417990) (lf 56630687948871) (lf 1639370194458083372) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 14564335753) (lf 16040911023)) (node (node (lf 918828892453707908) (lf 125357211287616) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 5839167571) (lf 136905708437720)) (node (lf 118207768879239) (lf 4228358203) (lf 16846151899) (lf 3227927)) (node (lf 106113677861009) (lf 140200686117047) (lf 1876069) (lf 3211601))) (node (node (node (lf 1543577607) (lf 136349911810076) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 663629) (lf 15973613744)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 134704470204565) (lf 8389615725)) (node (lf 119307280507017) (lf 68723839311931) (lf 8389304397) (lf 3211559)) (node (lf 55528894275589) (lf 35738289045536) (lf 1892455) (lf 3293535))) (node (node (node (lf 7305658333200028598407) (lf 100066832859176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3984766962290204639244) (lf 7449731143) (lf 2023635)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 135804653068439) (lf 69826438225983)) (node (lf 119859250946194) (lf 106115557187741) (lf 69825364418639) (lf 3162419)) (node (lf 1368103) (lf 1459221259950268420) (lf 1108012517094375590) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 126455917625396) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 1513254010252525584) (lf 16443547861)) (node (lf 7822122132367603810436) (lf 1499191) (lf 15101272277) (lf 3227907)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 1843297) (lf 3195205)) (node (lf 100616656707719) (lf 14430101703) (lf 15906676909) (lf 105562780467216)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 468400752277356552) (lf 118760544960648) (lf 140203773452495)) (node (node (lf 95667176464518) (lf 139650862661696) (lf 95667176464518) (lf 95667176464518)) (lf 11215908654132681343016) (lf 5839151123) (lf 8523849851)) (node (lf 819738705199775878) (lf 4228341787) (lf 6510305365) (lf 3162395)) (node (lf 864779649611399312) (lf 864796144299327662) (lf 59930162274341) (lf 3227987))) (node (node (node (lf 4764917767) (lf 1474612) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 893005) (lf 1007667)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 9002984002601856041108) (lf 139105067180221)) (node (lf 972865490711134356) (lf 35738221977629) (lf 12839366270349736509468) (lf 3326247)) (node (lf 99517413531813) (lf 106115691323553) (lf 61029808365607) (lf 3228003))) (node (node (node (lf 22541666164743) (lf 123156577386536) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 7449731087) (lf 2056371)) (node (lf 117110136283283) (lf 33538661834789) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 4093878285) (lf 139100906021021) (lf 123710025195735) (lf 3326259)) (node (lf 56628540153895) (lf 15369674949) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 11342520453) (lf 105565330604086) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 123709085573265) (lf 16712130791)) (node (lf 47830433718291) (lf 34088551858214) (lf 14564368537) (lf 3318163)) (node (lf 53330676293657) (lf 69823350956091) (lf 123710025113761) (lf 3342661)) (node (lf 127005875298439) (lf 14430036103) (lf 139104127590605) (lf 125353990062096))))) (node (node (node (node (node (lf 155653) (lf 1245208) (lf 155653) (lf 155653)) (lf 1384489) (lf 1035945575865442438) (lf 69826438291503)) (node (node (lf 6198790635083801870468) (lf 126456051843126) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226767) (lf 15101206733) (lf 17114783927)) (node (lf 47832446984199) (lf 855784546461073558) (lf 9150593986187843240088) (lf 3293449)) (node (lf 10625756967207516209168) (lf 69823216672815) (lf 1013431976446263456) (lf 3162443))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 745551) (lf 16040960177)) (node (node (lf 2951623176328392572936) (lf 136353669906516) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879702697) (lf 14698602707) (lf 17114833147)) (node (lf 17593863946248) (lf 16845873339) (lf 8389353501) (lf 3293473)) (node (lf 55528357437477) (lf 35738356260897) (lf 130307497681061) (lf 3277149))) (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 15906480269) (lf 2023669)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 52232641372183) (lf 139105000063164)) (node (lf 1270064576834273307) (lf 33538661785629) (lf 1826911) (lf 3309867)) (node (lf 125905424130181) (lf 869299194305052832) (lf 468430992672604198) (lf 3228009))) (node (node (node (lf 9739988966106397196292) (lf 139649252048936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 14966972615) (lf 16980582645)) (node (lf 117108257235077) (lf 103915996881045) (lf 119311441764505) (lf 1148555359906676926)) (node (lf 846764701413228684) (lf 139101174472877) (lf 140202699612375) (lf 3326269)) (node (lf 10846928735012546469894) (lf 125908377182341) (lf 68726792429645) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 14564335815) (lf 1648386740299874350)) (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 1712273) (lf 2039929)) (node (lf 100615582834835) (lf 1107989974220062870) (lf 1007707) (lf 3293453)) (node (lf 106113677893777) (lf 106115691405495) (lf 194620404039779) (lf 3293515))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 96768366002312) (lf 1794255) (lf 15973843120)) (node (node (lf 97317584773257) (lf 125358687682646) (lf 97317584773257) (lf 97317584773257)) (lf 106114751766697) (lf 5704925252) (lf 17114816699)) (node (lf 2147688456) (lf 1548349) (lf 8389402701) (lf 3309861)) (node (lf 29140078338053) (lf 35738289143856) (lf 1099004218327990436) (lf 3211615))) (node (node (node (lf 11208417415) (lf 2064508) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 6376005711) (lf 2007219)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 51682885550102) (lf 69827243663455)) (node (lf 102265051635858) (lf 95509714830349899919622172) (lf 69825498701911) (lf 3244337)) (node (lf 810742502202318980) (lf 55531042086981) (lf 1108016365720846534) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 8781650092566125265038) (lf 16980549861)) (node (lf 117110136348821) (lf 1098977826827436180) (lf 16711885015) (lf 3187075)) (node (lf 35736342732825) (lf 139100905971869) (lf 1144037465621479630) (lf 3326271)) (node (lf 100617059377319) (lf 56630687883271) (lf 1639378441399271468) (lf 1179664)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 118761216065732) (lf 17114718415)) (node (node (lf 1216014783430647814) (lf 126456722931776) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26941055115281) (lf 6107603027) (lf 16712122584)) (node (lf 118209782161559) (lf 4094124083) (lf 14967070875) (lf 3277079)) (node (lf 123705863905425) (lf 140200686117039) (lf 59930162520133) (lf 3244369))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 7315529805) (lf 15839396016)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460909) (lf 1098997070630109380) (lf 8389615677)) (node (lf 88520954912905) (lf 33539064504349) (lf 5704884253) (lf 3227943)) (node (lf 10773132750418941878276) (lf 35738154827808) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 5302181903) (lf 2023603)) (node (lf 117108257235091) (lf 12282388627) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 1286173) (lf 139101174472891) (lf 12913153249393756520526) (lf 3227955)) (node (lf 30239724216359) (lf 14295867589) (lf 1108016365720617126) (lf 3285391))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 15101206735) (lf 16443547829)) (node (lf 7822230220957683957892) (lf 34638307680279) (lf 136904298930389) (lf 3252619)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 6510338129) (lf 3227973)) (node (lf 127005875314855) (lf 15503843527) (lf 16980484301) (lf 116557896908816)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 118761216065672) (lf 140203773452463)) (node (node (lf 113259362508934) (lf 117661971955796) (lf 113259362508934) (lf 113259362508934)) (lf 11215841098488869093392) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 963853893275631750) (lf 4501284810151336230938) (lf 8389402715) (lf 3195163)) (node (lf 1008894837687255184) (lf 1144019871287689390) (lf 486445941139456068) (lf 3277139))) (node (node (node (lf 4765048839) (lf 1490998) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14027432133) (lf 811091)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1098995421161226388) (lf 139104664527037)) (node (lf 972861642219094152) (lf 68723839311925) (lf 12839492374438240485404) (lf 3162411)) (node (lf 95119098552453) (lf 106115557105825) (lf 56631493189671) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 125355600674856) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 4058707078566841466894) (lf 1859795)) (node (lf 86321931657349) (lf 32988906012708) (lf 9076798002144061472918) (lf 140203773386943)) (node (lf 270233571774644236) (lf 106115557138605) (lf 140202833862875) (lf 3178813)) (node (lf 56627600613383) (lf 14295801989) (lf 66527500754985) (lf 3162491))) (node (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 14027448465) (lf 16712130775)) (node (lf 30238247673863) (lf 34088551858198) (lf 16711950553) (lf 3326211)) (node (lf 53330676293649) (lf 35738356211759) (lf 123709958062288) (lf 3211591)) (node (lf 819750800968704134) (lf 15503777927) (lf 139104127590573) (lf 126453501706256))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 14027382981) (lf 61029808201775)) (node (node (lf 9887797121270329483268) (lf 136351656640566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 123709085556881) (lf 16577781975)) (node (lf 10256632912558071889926) (lf 1107989974220161190) (lf 1794139) (lf 3326217)) (node (lf 88521223381137) (lf 11732417495893935570990) (lf 123709555343520) (lf 3195211))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (lf 96768366002340) (lf 181425459019852) (lf 16040730801)) (node (node (lf 2951695233922430500872) (lf 138552693194836) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751783057) (lf 14430134419) (lf 16980599003)) (node (lf 2147688470) (lf 12819325083) (lf 6510256205) (lf 3326241)) (node (lf 29139809902597) (lf 35738356162593) (lf 1099008066820260036) (lf 3293533))) (node (node (node (lf 10134610055) (lf 1867876) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 1062963875027648652) (lf 2056437)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 51682885648454) (lf 1139548161054703804)) (node (lf 1270064576834265106) (lf 68723570810925) (lf 53332690034775) (lf 3326251)) (node (lf 99517413499013) (lf 106115624206496) (lf 495453140528185382) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 100067638165556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 16040714439) (lf 16712114405)) (node (lf 117110136316053) (lf 846776247694688404) (lf 15101272279) (lf 1148553160883421374)) (node (lf 846764701413179532) (lf 139101174472861) (lf 140202699579599) (lf 3211583)) (node (lf 10847144907794660253702) (lf 1026937276964839556) (lf 68726792429613) (lf 3342715)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 57727649128487) (lf 14564253833) (lf 17114718439)) (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 15101206673) (lf 16712122612)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 6376087635) (lf 3211535)) (node (lf 123705863938193) (lf 140200686117051) (lf 15504023779) (lf 3342667))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 96768365985928) (lf 14631420108) (lf 130857723101360)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 119311307530389) (lf 16846119099)) (node (lf 88520954929289) (lf 35738222026805) (lf 6510190621) (lf 3326245)) (node (lf 55528894341157) (lf 35738289143840) (lf 9003074083391570215076) (lf 3244383))) (node (node (node (lf 13355901063) (lf 2080894) (lf 13355901063) (lf 13355901063)) (lf 4094009357) (lf 7449747535) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 122610110881991) (lf 69827243663423)) (node (lf 119857237680274) (lf 95509714816837451367415836) (lf 69825498701903) (lf 3309873)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 1108016365720846502) (lf 3342701))) (node (node (node (lf 10268778631) (lf 123157382692916) (lf 10268778631) (lf 10268778631)) (lf 3154436111) (lf 1712209) (lf 16980549845)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 14564384921) (lf 3195139)) (node (lf 53328528777241) (lf 139100905906333) (lf 1144037465621446862) (lf 3350935)) (node (lf 96218610196615) (lf 1468220762757849094) (lf 16980484325) (lf 98965710602256)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 972891882010476680) (lf 17114718383)) (node (node (lf 96216999387271) (lf 136352327729216) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 5704933395) (lf 16712106200)) (node (lf 118209782145171) (lf 8254890043) (lf 16846119067) (lf 3293463)) (node (lf 123708011454617) (lf 140200551866551) (lf 55531981545509) (lf 3260753))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 630853) (lf 1007715)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460905) (lf 972894631594852500) (lf 8389500989)) (node (lf 720660063086346376) (lf 68723570860085) (lf 8389304349) (lf 3260711)) (node (lf 10773348923201055662084) (lf 106115691421873) (lf 57731273252903) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 116559507521576) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 7449862223) (lf 2056419)) (node (lf 99516339626131) (lf 12550824083) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 4093878299) (lf 103916399665309) (lf 12913288357932669026382) (lf 3277107)) (node (lf 56628003282983) (lf 15369609413) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 138550545711156) (lf 92919001325701) (lf 92919001325701)) (lf 4058562945784431820814) (lf 1712335) (lf 16443416757)) (node (lf 1237015) (lf 30239992635415) (lf 123709622493337) (lf 3260675)) (node (lf 35736342700049) (lf 1564735) (lf 6510338081) (lf 3260741)) (node (lf 127004935774343) (lf 13893165191) (lf 16980484269) (lf 117657408552976)))) (node (node (node (node (lf 9463472261) (lf 1277980) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 118761216049288) (lf 140203773255855)) (node (node (lf 113261375774854) (lf 123159530176596) (lf 113261375774854) (lf 113261375774854)) (lf 11215908654132681342992) (lf 14430150867) (lf 8523833435)) (node (lf 963870385950048390) (lf 12819341499) (lf 6510305309) (lf 3244315)) (node (lf 1008911880453062800) (lf 1144019321196298414) (lf 486445941139456036) (lf 3178845))) (node (node (node (lf 9597689991) (lf 1572928) (lf 9597689991) (lf 9597689991)) (lf 12483674284) (lf 15906513101) (lf 811059)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 1098997070629994644) (lf 139105000128748)) (node (lf 972865490711134344) (lf 35738221912093) (lf 12839492374438240419868) (lf 3195179)) (node (lf 125905692598437) (lf 869299194305052832) (lf 61029808136231) (lf 3342691))) (node (node (node (lf 22541129293829) (lf 126455112319016) (lf 22541129293829) (lf 22541129293829)) (lf 15906218149) (lf 14027448519) (lf 1859763)) (node (lf 99516339658901) (lf 4026966066) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 123710025162959) (lf 3244349)) (node (lf 30239724199943) (lf 15369543813) (lf 66527500738601) (lf 3187075))) (node (node (node (lf 10268844169) (lf 117659958689846) (lf 10268844169) (lf 10268844169)) (lf 12819226791) (lf 15101206733) (lf 16712130743)) (node (lf 47830433718279) (lf 30239925518358) (lf 15101272217) (lf 3350935)) (node (lf 10625612834976674545680) (lf 69823350956087) (lf 1013431976446263456) (lf 3227975)) (node (lf 1035927981531660455) (lf 127008023109831) (lf 1135037413527748780) (lf 138548129792016))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 22542605918217) (lf 14564253893) (lf 69826438094895)) (node (node (lf 9887797121271134789636) (lf 138550679928886) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8781505959783715618958) (lf 1843409) (lf 16577781943)) (node (lf 10256777027746147745798) (lf 1107989974220161174) (lf 778331) (lf 3178765)) (node (lf 106113677893785) (lf 11732696719620923932718) (lf 1859683) (lf 3244363))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 1695949) (lf 15906513073)) (node (node (lf 2951695242168969052172) (lf 139652204838996) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12953460911) (lf 14698569875) (lf 16980598971)) (node (lf 1677901832) (lf 16845889723) (lf 8389402709) (lf 3178789)) (node (lf 55528894308389) (lf 35738221944865) (lf 1099008066820260004) (lf 3342685))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 1695823) (lf 2007267)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 51682885648406) (lf 139104597409980)) (node (lf 120407060603027) (lf 68723570810909) (lf 69825498701915) (lf 3178801)) (node (lf 125906229502117) (lf 106115489988768) (lf 131407143526599) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 105565196386356) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 13893165199) (lf 16712114389)) (node (lf 99516339626117) (lf 1098981675319574692) (lf 136904298930391) (lf 9408965512754617893054)) (node (lf 1318945) (lf 103915996946589) (lf 1008928926708973774) (lf 3277119)) (node (lf 10847144912192706764806) (lf 1630279) (lf 1639378441399468108) (lf 83572547584016)))) (node (node (node (node (lf 9798992004) (lf 117657945423896) (lf 9798992004) (lf 9798992004)) (lf 26940786647049) (lf 14564237449) (lf 16040911055)) (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 1728595) (lf 136905708437720)) (node (lf 100615582834823) (lf 1531963) (lf 14967070931) (lf 3211543)) (node (lf 123708011454621) (lf 106115691372719) (lf 15436906723) (lf 3178833))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 385069) (lf 5436448837) (lf 130857723101360)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686313) (lf 117112149942421) (lf 2072701)) (node (lf 119307817394327) (lf 35738222026781) (lf 8389402653) (lf 3162407)) (node (lf 55528357404677) (lf 292768064666468384) (lf 1099008066820014244) (lf 3277151))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 6375989319) (lf 2023651)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 122609976533143) (lf 69827243532351)) (node (lf 119859250954395) (lf 106115557187765) (lf 69825364451415) (lf 3326257)) (node (lf 1026919682631049348) (lf 1459212463857246212) (lf 1071983720075411622) (lf 3211631))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 53331750412305) (lf 16980549813)) (node (lf 6641530511650192507012) (lf 1098981675319459988) (lf 136903762043033) (lf 3219847)) (node (lf 35736342732817) (lf 7084401006900703232156) (lf 1144036915530088654) (lf 3178821)) (node (lf 127005338443943) (lf 1468229558850871302) (lf 15906676941) (lf 100065222246416)))) (node (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (lf 468400752277372936) (lf 114362498449544) (lf 16040714415)) (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 6107619411) (lf 2056315)) (node (lf 118209782145159) (lf 4228341811) (lf 1126021967331868826) (lf 3326231)) (node (lf 123708011454609) (lf 140200551833775) (lf 57731139018789) (lf 3293521))) (node (node (node (lf 2617434119) (lf 1376296) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 7315497029) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 1098997070630109332) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 35738221977645) (lf 8389238813) (lf 3309863)) (node (lf 10773348927599370608644) (lf 106115691421857) (lf 61029808365639) (lf 3195235))) (node (node (node (lf 22541129293831) (lf 117659019165736) (lf 22541129293831) (lf 22541129293831)) (lf 15906250925) (lf 6375989263) (lf 2056403)) (node (lf 117108525670547) (lf 1482805) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 4093911069) (lf 139100906021045) (lf 12913288357382577635406) (lf 3309875)) (node (lf 30239321546759) (lf 13758931077) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (lf 11879702695) (lf 15101206735) (lf 17114800375)) (node (lf 30238247673875) (lf 34638307581975) (lf 16711885013) (lf 3293443)) (node (lf 53328528744465) (lf 35738356244535) (lf 53332622835744) (lf 3293509)) (node (lf 127005875364007) (lf 15503909063) (lf 15906480301) (lf 123154966773776)))) (node (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 647245) (lf 1144045712428351662)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 14698586323) (lf 8523833403)) (node (lf 1253401) (lf 12685107379) (lf 8389353557) (lf 3326235)) (node (lf 1351717) (lf 1581121) (lf 468429893160960036) (lf 3195229))) (node (node (node (lf 10134560903) (lf 1736788) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 15906480325) (lf 679987)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 1761367) (lf 1139548161054703804)) (node (lf 972865490711117960) (lf 68723839311917) (lf 12839492371139302883356) (lf 3244331)) (node (lf 99517145063557) (lf 106115624304816) (lf 495453140528414790) (lf 3178857))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 14966989007) (lf 1728691)) (node (lf 117108525703317) (lf 3557179428) (lf 123709622509781) (lf 1148555360443678910)) (node (lf 720662262378037388) (lf 139101174472885) (lf 140202833862871) (lf 3277117)) (node (lf 56628540203047) (lf 125908377247941) (lf 1621353597059760168) (lf 3219847))) (node (node (node (lf 11342585993) (lf 123157516910646) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 1712333) (lf 17114783975)) (node (lf 47832447000599) (lf 34088551759894) (lf 136904298930329) (lf 3178761)) (node (lf 10625756950164750401552) (lf 69823350956079) (lf 123709958062240) (lf 3293511)) (node (lf 1035923583082487942) (lf 118211393151111) (lf 1957999) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234e1f485490989 0xc0e18186530615 0xb96172864b05dd 0x71607381c506ce) (w 0xb92185c2cb060d 0x1b5a46ac0e7037e 0x124426348d78d32 0x96412d815c91b3)) (q (w 0xe341c9823c91b7 0x237631b86d6871b 0x237e0368077001d 0x1b0e36386450d85) (w 0xba2363c2bd05b9 0x159426948e186ba 0x17c00348e38d02 0xa0418648e580b2))) (q (q (w 0xdb411e83970dbe 0x16ba473c6c306b2 0xbe22d4c5a90c8e 0x6d411a838303a6) (w 0x1bac37987270e7e 0x16be00386e90de2 0x23a6329865d0b99 0x2c2475c0ff0249)) (q (w 0x25e2168091012e 0x23b632886570db9 0x57c0b2832102a1 0x23c631c82fa91df) (w 0x3a479c63f098d 0x192425a48f581ae 0x195c25b44b5897a 0xbea25ec66d0d7a)))) (q (q (q (w 0x1a8c35e48f7857a 0x38400748f98cda 0x194426d48fb81a2 0x15741f884d589aa) (w 0x23f632182e889b7 0x3b447fc3db0971 0x240e19c82dc9203 0x1f4c39a49058c7e)) (q (w 0x21d42f6886e8e6b 0x24262c485be920f 0x242e28084f91145 0x242c40b84f71019) (w 0x140427e88b89217 0x205c27d8810921b 0x13e4434490d921a 0x244635186c0921f))) (q (q (w 0x1a4a489c0e5096d 0x23e234ac6950c86 0x218c430885b0bda 0x1f7c3c2491590aa) (w 0x24c212870d122f 0x65442140938002 0x15ea48cc13d0e1b 0x19bc488491b890e)) (q (w 0x1b0248fc35f123b 0x2272490c6a306d2 0x223a491c4fd09f2 0x65441e49199232) (w 0x1b7a48cc13d1232 0x1a1c35183910c1a 0x20ec423884b109a 0x249e27c888a924b))))) (q (q (q (q (w 0x1a3a494c3f709b1 0x18dc369492b8cc6 0x12ca497c4c5125b 0x13f4421493187a6) (w 0x24d635186be9267 0x21ea489c6751225 0xdf436b493789f2 0x24ee2eb88b49273)) (q (w 0x207238dc7df0e35 0x24fe41e893d830e 0x8f24a0c70f0209 0x39441349438372) (w 0x37441c49459042 0x25263878106928f 0xbe24a5c2ab0479 0x12d2136c27104da))) (q (q (w 0xad41e3427187a6 0x253e2438584929b 0x20aa047c08f02c5 0xaf416f495189fa) (w 0x19dc33d88b292a7 0x19a4331887492ab 0x256633e869092af 0x256e43980e51145)) (q (w 0x1c524aec5ed0d85 0x19b445146f98df2 0x1ecc3c547158cc6 0x257e11a84250e86) (w 0x1a3a4b0c6150479 0x7c418449638cf6 0x259e16782e892cb 0x364007496981b2)))) (q (q (q (w 0x114c22c892e92d7 0x24be15a83be88a7 0xb924b6c3f9001d 0x1854315496f8372) (w 0x25ce1ba830692e3 0x25d6337835f0d81 0x25de0ad832b0d81 0x1d1611a86fd0e89)) (q (w 0xc1a4bcc49d096d 0x13c114497b8d06 0x25fe0f8830292fb 0x1b02028c1f100a1) (w 0x8f24c0c36b0cde 0xdd41d849838d4e 0x1c463ec8710930b 0x251406e80df10d1))) (q (q (w 0x261e33684b6928b 0x262620c843b0835 0x8f238bc6fd0e2d 0x1924360498b84a6) (w 0x263e2f986c2931b 0x26461e980d70969 0x3a4c9c6a31301 0xdac174499585a6)) (q (w 0x26660f58302932f 0x12ea4cdc3950479 0x7041ec82ed0cbe 0x19dc346499d8cea) (w 0x26862938818933f 0x268e436819510cd 0x269645481951119 0x210a4d3c2b50459)))))) (q (q (q (q (q (w 0x178436149a98312 0x26b624884aa9357 0x18a24d7c69d0dad 0x197c18449b18bda) (w 0x17b431549b38ca2 0x26de3418308936b 0x8d24dcc63f0955 0x19dc34747438e86)) (q (w 0x26f633689109377 0xc224dfc1f50455 0x7cc34383fb132a 0x270632586bc932b) (w 0x51c28b48e791ce 0xabc3194147894e 0x237426349c38bea 0x444086800e938b))) (q (q (w 0xc224e4c841138f 0x97431549cb8d12 0x19bc4cb49cd845a 0x42c00749978596) (w 0xad411549cf821e 0x274e4e7888893a3 0x27560c38365078d 0xb824ebc0ed12d5)) (q (w 0x9c421649d9834e 0x2776069800e93b7 0x1f409b49df81c6 0x11b4029841c93c3) (w 0x27961be83b093c7 0x3a4f3c37d05f1 0x27ae06d89e9819e 0x16aa4f6c0db027d)))) (q (q (q (w 0x1ab433049ef87b2 0xf4c23f841c93e3 0x27d631f82dc93e7 0x27de21289170f9d) (w 0x18e449c49f98c12 0x27f635186dc93f7 0x8f24ffc7d90de1 0x69c1094a0186d2)) (q (w 0x28061ab8a009407 0x109400389ff0f0d 0x28161bf860893ff 0x2502503c01b0429) (w 0x1bbe00386ed0dde 0x1e1a4a0c2bd05b5 0x18d42ce4a098fb2 0x283616582ea9417))) (q (q (w 0x1692507c54b0989 0x1a9c3304a118bf2 0xaf417c4a1385aa 0x285e04680ae942b) (w 0xd661ac836d0479 0x1bea50cc1a70b3d 0xb3c06646fb8dfa 0x286e06a800e8dfb)) (q (w 0xb443304a1d81ce 0x288630486d4943f 0x1b5a4b3c0d512cd 0x8f2511c3750d2e) (w 0x39c4cb4a2585a2 0x28a624884c4944f 0x1982515c37d1429 0xe2c1e04a2d8d4a))))) (q (q (q (q (w 0x28c63348838945f 0x18ac22e85f70859 0x95c3144a338c62 0x28de11e8a358c62) (w 0x1a5432284cd0db9 0x28d42fe44cd8d1a 0x28cc11e4a398c52 0x28f6333883e9477)) (q (w 0x132a51fc6ab0479 0x290e2a58a4181fe 0x1a32522c2890c61 0x291e33c8a3d947a) (w 0x1b1a524c6690d19 0x1cfc11a4a4b8676 0x1c37886f30e7f 0x1bcc3788006949b))) (q (q (w 0x291e2938a46949f 0x294613e8277077d 0x4aa529c2b30479 0x10f42fe4a5582f2) (w 0x4a252bc62b0c62 0x128c4f84a5980c2 0x297601681ca94b7 0x49252fc7450fad)) (q (w 0x28941834a6181ea 0xb2c1734a6383ee 0xb44193866094cb 0x299e0fb823d14c6) (w 0x1b52534c1ef0479 0x71c5324a6b86ea 0x29be31c82dc94db 0x1092538c63d05f1)))) (q (q (q (w 0xd3c11e47878f0e 0xd9c1aa823c94e7 0x29de331868c94eb 0xb7a53cc5ed0b4d) (w 0x9641744a7b9372 0x29fe33c8a7694fb 0x2392540c6790d19 0x169a378c6f30de2)) (q (w 0xf2425546f38bf6 0x5e40b6882491cb 0x2a1631c86d69507 0x1ba637586e9000d) (w 0x29fc42546eb81f6 0x3fc2644a47948e 0x2a261c886de950f 0x2a1a545c0f50995))) (q (q (w 0x3ec0944a8d8922 0x2a461688328951f 0x208a549c6a30dbd 0xde452f4a958a52) (w 0x1b4c36b82730c12 0x2a6615e82fc952f 0x1a4254dc0530251 0x12840074a9d89ee)) (q (w 0x2a861f185aa953f 0x1c62551c2bb05b9 0xaec18347198fba 0x2a9e1f184b4954b) (w 0x2aa625082d30cc1 0x2aae43c81f310a5 0x4d2556c7c50bd5 0x1ec05a4aaf81ea))))))) (q (q (q (q (q (q (w 0x2ace52f86089563 0x1eaa55ac49d09ad 0x155c48bc425122e 0x2ae613f80ac956f) (w 0xeca55dc081027d 0xd1c4124abd852e 0x2b063348690957f 0xdc2539c35b14e5)) (q (w 0xadc5584ac384b2 0x2b160b385809563 0x28de13e8395146d 0x22a451b8a4110fd) (w 0x150c20584fb121a 0x133432286df0dba 0x19e4345868d0d26 0x213452385c907ce))) (q (q (w 0x19e624e84b8899b 0x1a4e1a0816b0765 0xb7c51bc63d0b39 0x18c421e862a9483) (w 0x27613f809c958f 0x2b26264863b0b7d 0xb9a273c4e712c5 0x95c35f865904a6)) (q (w 0x2b2e15383c492c7 0xe6a566c4890829 0x8f2567c2370472 0x46a568c38b071e) (w 0x8f2569c00b0012 0x19a42734ad58c36 0x128c2ac84d295af 0x45425284d895b3)))) (q (q (q (w 0x4540074adb8d12 0xe442af86e095bb 0xd8411e4adf8d12 0xacc1e34ae186a2) (w 0x1dc63ef877095c7 0xb9a572c4fb0d21 0x2b9e11c82cd039a 0xc22574c18f078d)) (q (w 0x257a575c04d009e 0x1072576c6010c06 0x13ec34a4aef890e 0x2bce2c685cc95e3) (w 0xbaa57ac0410279 0x2bde070813f0042 0xf141e3838f15c1 0x8f45708a2e95f3))) (q (q (w 0x28be57c82b3054e 0x2b8a57dc2a714e5 0x11f42c24ae386b6 0x11dc2ae858295fb) (w 0x9dc08781fe95ff 0x27b2580c305060e 0xf9c2ea4b0380ee 0xdd446b4b058bfe)) (q (w 0x74407a8308960f 0x4f400f81389613 0xba418e8ac29617 0x19641744ac385d6) (w 0xe2c1c78a52961b 0xc12529c3c1078e 0xe2c11e4b0f83ee 0x1a0c1c883049623))))) (q (q (q (q (w 0x7c01082e49627 0x2c5e2ff85ca962b 0x7ea58cc0830835 0x2c6e13e83010096) (w 0x262a58ec5ed0d7d 0xbbc166898b84f2 0x12e2177c3c705d2 0x195436f4b1f81ca)) (q (w 0x2b2a590c67f0baa 0x19741734b23871a 0x183436e4b258c8e 0x191c32e82ea964f) (w 0x19d424e8b1e9653 0x2cb613d86de9657 0x1a597c4870c61 0x156426a46fb8df6))) (q (q (w 0x2cce34285d09663 0x190c5444b358b1a 0x7e41844a898c8a 0xf141c78a72966f) (w 0xc741cd4b39878e 0x266e1cb899a9677 0x2cf633981c905d5 0x1b7c59fc2810609)) (q (w 0x2d0634186a3072e 0xb2c185827d0611 0x1934353823d1687 0x2d1e2c485c0968b) (w 0xc2a587c687161d 0x2d0c59d4b498d0e 0x29f41754b4b8616 0x2c004811c94fb)))) (q (q (q (w 0x2d3e13b8302969b 0x170a5a8c99b0615 0x2d2c1744b538b12 0x1a0c5a84b4b8596) (w 0x2d5612e86c296a3 0x2d5e1c886830615 0x2d061658b411401 0x7325acca3f0dbd)) (q (w 0xbac25c8b5b87b2 0x2d7e243841a96bb 0x2d86006800901e1 0x2b2a5b1c04b0609) (w 0xd8c1a9823d071e 0xd8c1a9823c9597 0x2c5e1f38b1696cb 0x8ee11b823b06e5))) (q (q (w 0xdce5b2827b1525 0x172a5b3c6590dbd 0x2d3c1e24b698b1a 0x8c25c4b4f871e) (w 0x2db634c86d496d7 0x28fa5b7c3fb16bd 0x2dc637286e10c2a 0xf442128a090ee5)) (q (w 0x2ce457d8a529413 0x1af432a85ac9673 0xd7c17783c08b5b 0x1b8c32686e485df) (w 0xb2c167811c8dc7 0x9c12d81cc823b 0x276023809c8dcb 0x299226dc4e509b5)))))) (q (q (q (q (q (w 0x19f41854b738cd2 0x28363348a0c96eb 0x2caa5bbc67d1491 0x3744704b2b89c6) (w 0x23f632988fc91c3 0x26fa490c66f1241 0x19c44f749bf80de 0x1bce33586f293df)) (q (w 0x2c7a550c6711541 0x19ac2d64b1f8cea 0x258e1b489628b5b 0x298a4e6c2af1399) (w 0x15442294a638d0e 0x299e3438a6688a7 0x1a473c6a311cd 0x1bb400346f78dee))) (q (q (w 0x1e37a80068ddb 0x8d237ac73b0469 0x1d0411a473b8e7a 0x1cf63a982c8846b) (w 0xb223a0c7550591 0x1d4416447538eae 0xb263ac82c88ea3 0x10923aac7830849)) (q (w 0x1e2421247578f0a 0x1e0e3c584248eb3 0x126a212c78d0849 0x1e6c24d47858f32) (w 0x1e263dc858a8937 0x162a3c5c7bd0b15 0x1eec2c5478d8f6e 0x162e3da858a8f33)))) (q (q (q (w 0x1a823cdc7e10d41 0x1f8c35047b58fca 0x1a863ed86a08f6f 0x1ea2397c7dd0e5d) (w 0x1f7437a47a98fba 0x1d463ee87508deb 0x162a3aac7dd0ea9 0x1f74350458b8fba)) (q (w 0x1e7e3ef879e8d43 0x1bb23dcc7df0f8d 0x1f7c39d46ed8fbe 0x1d5e3ef87568e77) (w 0x1ca23c6c7df0f19 0x1f6439947298fb2 0x1dce3ec87728e67 0x1f0a3bec7d90ef9))) (q (q (w 0x1f6439e47bb8fb2 0x1e163ec87848e7b 0x1dd23c4c7d90f11 0x1f4c3ca47758fa6) (w 0x1e3e980068f2b 0x1d6211ac7d30469 0x1ecc38147598fa6 0x1c2e3d9870a8e07)) (q (w 0x1dda391c7b30e45 0x1ecc3bf47778f66 0x1e5e3d987968eff 0x1ec23d2c7b30f49) (w 0x1ecc37b47b18f66 0x1e0e3d987828def 0x1cb23b5c76d0ed5 0x1db438f472d8eda))))) (q (q (q (q (w 0x1ce63b687388e3f 0x1d8a382c76d0e09 0x1db439247638eda 0x1d3e3b6874e8e4b) (w 0x258a164c76d0591 0x298c181476d8cde 0xdce1da83728f67 0x25a3dec68311cd)) (q (w 0x18f416f40978012 0x1f1e0d38a408f87 0x1f4e47686130859 0x1f4c3ecc5610859) (w 0x12dc25e849f0be6 0x1b45b744bd8cda 0x1f6e1ed800e8fa7 0x19b425b84b50942))) (q (q (w 0xb0415f8a4c8fbb 0xb8416e81a50fbf 0x1f8e1ec841c8fc3 0x840e647e5890e) (w 0x1742473c2eb14fa 0x258e0f988ed8d0e 0x1b02520c55b0fb1 0x94c0e74a6384be)) (q (w 0x2de60fa89bf0452 0x1aac53e837105d1 0x266c4bd43718cb2 0x2df619c83b296f7) (w 0x257a5bfc0e3001d 0x16742cf8245086e 0x1b8414283989703 0xbaa1ccc6a313fa)))) (q (q (q (w 0x2e161658b83837e 0x19141b84b878cde 0x2e2623b857a86e3 0x2a7c4894b8b8ac2) (w 0x2e3e0f985cc971b 0x1a0c2c68b918c1a 0x2e561c983c49727 0x2c421b9cb6506e6)) (q (w 0xf1c1e082a50562 0x2c461c783c48563 0xac61588b65054a 0xf025cbc3c90975) (w 0x17fc36a437386e6 0x2e6632a86970baa 0xb345cdc02905cd 0x9e411e8ae795ce))) (q (q (w 0xbbc1e383c10eda 0xb943728164973b 0x2e862a184dc973f 0x260a5d1c9b905b9) (w 0x260e36186c104ae 0x2e960ea81db1499 0x2e725d3c6a30dc1 0x7325cec35f0cde)) (q (w 0xb9c174802904ba 0x2ea636186c10cb2 0x2b9e1668ae705d1 0x1d0a5d5c0f7149d) (w 0xbdc1c082130346 0x151c4d74bad8706 0x2ee05d8140935f 0x2d1a0a0c65709b1)))))))) (q (q (q (q (q (q (q (w 0xbdc10b4baf83b2 0x3dc4ff4bb18252 0x2ed634b86c09767 0x1bdc5d64bb78dae) (w 0x49402f805901ee 0x1c3894bad9762 0x62c4114bb98212 0x3dc0924bbb8fde)) (q (w 0x2efe16282fa977b 0x74c39f4bc181ee 0x2f160b383c09787 0x2c261098b090249) (w 0x19025e3c681174d 0xe444264bc98b2a 0x158c2164bcb9076 0x2f3e31f82fa979b))) (q (q (w 0x1b025e8c5930c81 0x8d43af4bd38d4e 0x25aa5ebc34d17ab 0x6a41e7496b87f2) (w 0x2c225ecc59b0b3a 0x1a241658a65033e 0x2f6631a8bd89613 0x3ac5edc4e1096d)) (q (w 0x2f7e24e866f17bb 0x1cfa5f0c0ed001d 0xddc1bd8bb10de2 0x2ef41d9833d0762) (w 0x2f960ec85c297c7 0x238a5f3c0eb096d 0x68c2ce48e387e2 0x2fae31c82f897d3)))) (q (q (q (w 0x2fb60448073016d 0x2eaa5f7c16d1039 0x8d43b34bab81f6 0x2fce1888bf1870e) (w 0xf9c1fb89091191 0x19d45ee882497eb 0x17c1e74bf7893a 0x1caa5fcc2190b42)) (q (w 0x19d44804bfb8dee 0x2b7608b8adc9203 0x2ff613382690da9 0x1b625e2c3751789) (w 0x4aa5ffc26704d2 0x1d5c3c84c0180c2 0x4a401b82149807 0x17d41c64c0580b2))) (q (q (w 0x300e6018470980f 0xa742f587b90e91 0x10ce12284331813 0x914556c7551559) (w 0x9945f58bfc9817 0x18243694beb84ce 0x9045c086350b12 0x1d243e7829d0462)) (q (w 0x1bd43a34c0d8eae 0x134a608c29d181f 0x17aa609c68507ee 0x83c0954c15848a) (w 0x30661f8842c982f 0x306e1e786fb0ef1 0x135a60ec2cb05d1 0x27f260fc49d09c2))))) (q (q (q (q (w 0x22243428c218c1a 0x82c17e4c239106 0x17c0954c258252 0x30a60fb8a00984f) (w 0x30ae18b873d0e7d 0x2802614cc291195 0x18f42e14c2d8502 0x2f2c1ae83bc985f)) (q (w 0x30ce13382f89863 0x190261ac5890c81 0x308c4434c3785ea 0x30e601c85c29847) (w 0x30ee1348265168d 0x16fa61ec5890b39 0x31062278c3f88aa 0x310e1af835d1065))) (q (q (w 0x3116337835f1839 0xf3a61cc0371871 0xfdc599442f885e 0x18343184b339196) (w 0x31262c4859a988f 0x312e337835f14c9 0x3136211842108e1 0xefa627c91f1111)) (q (w 0x10e42d04c518722 0xe1436a4c53886a 0x2ff414e86090462 0x18d43b3874f0faa) (w 0x16743ac84250f06 0x305c6298c0b187a 0x30042a685070aea 0x22c11e474f8aea)))) (q (q (q (w 0x49c07a830a98ab 0x304434f86d706ea 0x2ffc3448241041e 0x30261228c0898af) (w 0x316616586890609 0x1d2418c80c10dd9 0x50a62dc29d1822 0x1bb41e780c10a32)) (q (w 0xe143b2871b0ee2 0x1640908c5b0462 0x31640e8821500be 0x18d431d86d706ea) (w 0x30242ce85a10c7a 0x5b40bb8c5718a6 0x1dc4217471b97fe 0x182460687cf0a32))) (q (q (w 0x18d461386d3089a 0x305c61e859d0b42 0x15dc2188bff0866 0x2f6e24e8bda8867) (w 0x303607d80f70dd9 0x18f46138bb31849 0x30146298c0b0b3a 0x15d4283854d182e)) (q (w 0x303410781269767 0x9040d4829d0e92 0xbf410581268e93 0x48417b8214981b) (w 0x18f431a86d7181a 0x1d246298c090b3a 0x2eda3a4cbeb02ee 0x21e4337835f178a)))))) (q (q (q (q (q (w 0x15d43a4871b110e 0x1d265d9874e8e37 0x1d3e17686590d81 0x1c6c3a48c010865) (w 0x1c6e21c8c0a8867 0x28823a4c179182d 0x257c3ab83790f9e 0x314c2ce8c3d0c6a)) (q (w 0x141c2a6871b0e92 0x288621982910516 0x2ece60a87450f99 0x2ecc38d8379135d) (w 0x30f431a8a968e37 0x167238dc71b0b3a 0x1b4c1bc86351766 0x10c438d844d0db2))) (q (q (w 0x5e451085770e92 0x10ce21982910516 0x1c6e1bc869f0dad 0x222a510c507156d) (w 0x10e42cd4ab797ee 0x1d3e337874e976f 0x22925fbc60d0dc5 0x19d45ed4c098cea)) (q (w 0x2132606c8a517b7 0x19bc1af8c259222 0x315e219883d1096 0x183462cc3f70b95) (w 0x31762c48c3898b7 0x12ea62fc36b1039 0x1d2462b4c61893a 0x28866298a208e93)))) (q (q (q (w 0x168421785190ead 0x1e443b887b9182a 0x7a2217cc5308e2 0x10bc2bb4791987a) (w 0x122c20b442f9442 0x232c3ff83f71443 0x1a8c6148b3298c7 0x19bc36186bd0caa)) (q (w 0x30a619583ac9667 0x1a8c5e386c106ea 0x17842d083c918c6 0x308c425866f1666) (w 0x308e2a1844f16a6 0xdd45498c2d0619 0x1a8c360832b075a 0x17842d083c918c6))) (q (q (w 0xb2c425866f1666 0x11245a9883b0d12 0x82c2178c230aee 0x49407a812b00a6) (w 0x1d246138179052e 0x10be62b81790866 0xbe4219c20b0255 0x167431e874306ee)) (q (w 0x1bec37b87cd182a 0x309c62982910516 0x305c602812501ee 0x10be62b8179085e) (w 0x15342bb844d0da5 0x179412186b68e93 0x305e1bc83ac9667 0x2f7633a849d17b9))))) (q (q (q (q (w 0x2072611c02d001d 0x14bc616c83f17ba 0x21ea632c52718af 0x31942174bdb97b6) (w 0x17945058b32885f 0x24044b584b69417 0x17d40e6496b89b2 0x312c62280290d86)) (q (w 0x2a3e02c8a8e9667 0x2112632c6970e91 0x17c37b442f885e 0x31a63a4838898cf) (w 0x93c1098c050f21 0x1d9c39d87350346 0x2f643a447918eca 0x147429687830bd6))) (q (q (w 0x1d6c3b787c5069a 0x1e441c486f50e86 0x2f661d883b30622 0x2fe40f487390ef1) (w 0x84c6298c05187a 0xecc5ec81a3049e 0x6a402f821897b3 0x141c626857698d7)) (q (w 0x10c42ab857698db 0x1e94636853f083e 0x1d7c3b087a90f2a 0x25da2abc34d0eb6) (w 0x138449447a98d46 0x229c4658977893a 0x1a24425866f0f52 0x2d1c0aa8a611076)))) (q (q (q (w 0x85c030855702b2 0x8bc139837f04d6 0xecc1d8831105ae 0x56616b8c5717b2) (w 0x3dc3d4c20705f9 0x1dbc37b8bf9058a 0xcfc63586f50e86 0x4925ecc52b0d6a)) (q (w 0x2fe60d1821305ee 0x2f645fc8be30aad 0x2ec41bd837d00c2 0xc4416b8159151e) (w 0x1d5a0acc3b30762 0x30140f4873118d2 0x84c61e859d0c6a 0x1e445eb81a3049e))) (q (q (w 0x14a429285270622 0x28822abc2d70a32 0x318c48e87fd17ea 0x1ba424a84ab0792) (w 0x1d6c029805900c2 0x9ac1a6812b168e 0x155c117827306fe 0xec4188832b05ae)) (q (w 0x14a42938c6b0766 0xd322abc42f02b2 0x2a3c003875f17f2 0x149c2948557177a) (w 0xec41888c6b02b2 0x1e21782d70766 0x25aa0acc66f1811 0x21e424e84e10d12))))))) (q (q (q (q (q (q (w 0x1a2418545579116 0x17d435280968f23 0x24c436186c1001e 0x13841af80ed01b2) (w 0x2f6c15c848b093a 0x1e443f7887b110e 0x318204bc1590aae 0x3114007888b07b6)) (q (w 0x2f6c6068117022a 0x2f84445496b82b2 0x18453080969763 0x2ec44b5409780a6) (w 0x21e42ab8117022a 0x310c584455782b2 0x221a4b5c159156e 0x25ac411887b17be))) (q (q (w 0x155e62b855692d7 0x25c1c78a731611 0x315c2ab812b02b2 0x315c4b581531076) (w 0x174a04bc007085e 0x235a2abc6810c1a 0x2ed43a4496b8a86 0x118c2164ab78f0e)) (q (w 0x193435284d9183e 0xf4c36084e1093a 0x212c24e84e10966 0x2ec609280f502b2) (w 0x2ec65d8835f1095 0x24443608c65114d 0x564452878706be 0x20f45478a4f1762)))) (q (q (q (w 0x30b428e852d177a 0x10bc04b8c6b18ae 0x264c44c4097800e 0xa0c11e4159912e) (w 0x1a9c2fa80b50786 0x2604361848b0572 0x221c41187ef1776 0xe2c62a4bb19886)) (q (w 0xae41de80b7071e 0x20cc3fe818b0916 0x2dc3378b08816f 0x310c02980611762) (w 0x1c217883d0256 0x2de04b85290a4e 0x15dc2268bad0db1 0x293c0ac87870a9a))) (q (q (w 0x3a0acca8f104a 0x1d243c34095812a 0xa9c11e4b09909a 0x260434b8b08975b) (w 0x2a3c527884b1222 0x2c266218c27177a 0x24445848ab71069 0x2a3c5278c431096)) (q (w 0x212a55bcc27177a 0x2ef40ac8ab70cde 0x14a428c80b7184e 0x1c04b85270a4a) (w 0x5b46164007885e 0x5e441e4097800e 0x5661ba86d6816f 0x10be621884d0786))))) (q (q (q (q (w 0x17d434b86a7175a 0x59c62186c31302 0x1b0434b842e956f 0x244455b87e90572) (w 0x5dc0b68c431096 0x2dc425866f02ce 0x1c2ba80970a4e 0x25e0cf85a0800f)) (q (w 0x1b52217c54d0dad 0x161c2cf45a18d3e 0x2c2630989fc956f 0x1822003c0071089) (w 0x1df43c34bb18fae 0x2eee2ee8844976b 0x18342e64007800e 0x2f6e1988c1697b3))) (q (q (w 0x2f7e14582910e85 0x17325f0c37f0761 0x21025f1c61103ee 0xe3c1df4007800e) (w 0x1e003884897eb 0xe225fcc3890759 0x196c2e54c058ece 0x30261fb860d09ba)) (q (w 0x1b9a606c37b0761 0x172c58d8c178caa 0x1a1430685571812 0x2b7426b455787ee) (w 0x29f45ae4b1b8d12 0x240433a82cf01b2 0xfe408b84d896bb 0xf4c20a4c098d12)))) (q (q (q (w 0x158c01f842d08fe 0x1a0447184d309b2 0x1b8260fc3f9093a 0x30b635189211336) (w 0xdfc62ac33d0e85 0x1c6c4af4c5786f2 0x27ee4fd82fa98c3 0x2d62632c38d16e1)) (q (w 0x2d6615982a7071a 0x3072634c5890b3d 0x31b633a835d01d6 0xbea637c7d50c11) (w 0x11442e14c718586 0x7642c485d9175e 0x2d643068ac698e7 0x12746094c758c1a))) (q (q (w 0xf9c26a4c1389c2 0x183c2164c7781ea 0x31ee31186be98f3 0x10b263ec3f70835) (w 0x1afa63fc47508fe 0xdf446b4c818d4e 0x321630885d29907 0x8f450085f50d7d)) (q (w 0x15342a38782990f 0x30361458c0c9913 0x151e2a685470f0d 0x1b62645c24312bd) (w 0xb0c17c4c8d8bfe 0x324631c89e6991f 0x2eb2649c6a50859 0x24841c64bad8566)))))) (q (q (q (q (q (w 0x137432d85d0992b 0x32662938886992f 0x240264dc2a90165 0xf5c20e4c9d893a) (w 0x327e1fb84d487af 0x26264c483e50831 0x7ea4fdc37d13f5 0x32862e885cb0502)) (q (w 0x328e034848b0835 0x329620d80230825 0x12e2653c3e50825 0x2e6c1744ca981b2) (w 0x32ae0ec82129737 0x2b02656c03f0829 0x1e00384eb0cf6 0x32be1fc811709a9))) (q (q (w 0x1b4a658c4a5001d 0x184c51c4cb38d32 0x32de30a86de996b 0x210265cc5f311f1) (w 0x29d41744007800e 0x111c2164cbb81d6 0x32fe61d83b0997b 0xfb2620cc410aed)) (q (w 0x14c1134cc18076 0xdec0ef82f89987 0x331e0f082fc998b 0x1d0c39f86f71756) (w 0x113422485be9993 0xeca620cc411997 0x7ac1824ccd852a 0x33462eb8846999f)))) (q (q (q (w 0x6ca669c56309a5 0x1a0462d41b38496 0x172c26685cc98b7 0x1ada266c6770d92) (w 0x3240a84cd58676 0x1bd43e285e899af 0x336e27b869499b3 0x2cc05a801d0121)) (q (w 0x2461be83ac803b 0x100a233c4670805 0x1b40074cdd88c6 0xbbe33782ee99bf) (w 0x732670c6831525 0x338e35f825d0bda 0x19ac672c5ed0d79 0xe44341837299cf))) (q (q (w 0x2b2e5658a5286e7 0x1a3a59bc687166d 0x44c09c4ce989fe 0x19fc3068b5899d7) (w 0x33b6241842c96b3 0x135a677c5ef0c65 0x188c49a4cf18226 0x2a4c30a8b65077e)) (q (w 0x33d62fa86c299e7 0x13c14085c903fd 0x33de038813e8b93 0x33e608989b309b1) (w 0xf02495c67b1255 0x33f65718cfb871a 0x33fe09c803f027d 0xf425adc3db16b5))))) (q (q (q (q (w 0x732680c6e90ede 0x19d41744d0394fa 0x341e1b083bc9a0b 0x34262f881c70b4d) (w 0x169a5d0c48f1741 0xa1459f4d0b8b1a 0x343624e84d8967f 0x2dd25adcb5b0969)) (q (w 0x2d8e165867d16c6 0x1a32687c04b03fd 0x344e33b8d118cca 0x1bea68ac3651221) (w 0x116a68bc0f901fa 0x1274259445388a6 0x1a46275869088b7 0x1b8c3708b3f147d))) (q (q (w 0xa9c1df4d199336 0x347648f88609a37 0x347e27883d90965 0x25e25adc4f116b5) (w 0x2d6c1754d2189be 0x348e13b81fe96b7 0xac2692c4870c65 0xd9c53642b1832e)) (q (w 0x349e08b8d0c94db 0x160a5c4c55d1711 0x34ae2728d29890e 0x34b6259802b096d) (w 0xb9417482cf1845 0x34c60b681249a5f 0x1b8a699c1790249 0x13d44894d358c2a)))) (q (q (q (w 0x121c272857a9a6f 0x3a41ed84b49a73 0x34f624685809a77 0x186469fc3f30b95) (w 0x7041724d418cfe 0x2c9e33f8b269a87 0x1b8a6a2c4770859 0x35263098d478ac2)) (q (w 0x136258ec66b1639 0x9740e54d4b8d0a 0x353e1b286c29a9b 0x24a26a8c0810275) (w 0xd9436049298d0a 0x12e26aac66b1aa7 0x121c6524d5787b2 0x32946534d5987ee))) (q (q (w 0x121c27285f3194f 0x16344f74d5b9a4a 0x135c23184d89abb 0x358614b83b09abf) (w 0x19026b1c66905d1 0x63c2c04d65857a 0x134c02684d69acf 0xffe1ff84d49ad3)) (q (w 0x13326b5c04b09b1 0x18c2266c6470c1a 0x152c6414d6d856e 0x355e3388d569adf) (w 0x13846b8c66d1261 0x37c25b4d73893a 0x12742718d758cda 0x35e61a382dc9aef))))))))) (q (q (q (q (q (q (q (q (w 0x26326bdc4750839 0x195c360498d8cae 0x35fe15e8d789afb 0x25326c0c2b50c65) (w 0x9ec3144d8386be 0xb3c25280cc9b0b 0x12da6c3c10d01a2 0x17b46404d898942)) (q (w 0x362e13c862e9903 0x355a1ffc11107fd 0x16342d54d578942 0x363e02981369b1b) (w 0x34526c8c37d0755 0x1aa428b4d158cda 0x365624f8d938ab6 0x365e25986570d79))) (q (q (w 0x10ee336843b087a 0x366634283f70ba5 0x24a26cdc6990c81 0x2044734d9d894a) (w 0x367e1b5895c91cf 0x3686351836b1639 0x18aa6d1c4750c61 0x18aa6d2c63308c2)) (q (w 0xfcc20d4da78c2e 0x1b422f84149b53 0x25e26d5c11109aa 0x116a4bcc0e509c6) (w 0x128c26b445b87b2 0x16ac6a685a49b5b 0x355a6a6c6490cb6 0x1b409e4d5781a6)))) (q (q (q (w 0xeca6d8c10f1b5f 0x17c42d44db382f6 0x19ac3518ce49b6b 0x1336266868c99cb) (w 0x10726dbc3910605 0x7cc1844db98102 0x39433a82ea9b77 0x8c015813a9b7b)) (q (w 0x1040218cf89b7f 0x10a42b54dc18d12 0x371632e83089b87 0xbaa55ac6891569) (w 0x4ea6e3c2cb0ce6 0x158458448e791ce 0x372639981e89613 0x169a12dc25b0395))) (q (q (w 0x7046e34dcb8be2 0x373e19d83ac9b9b 0x104c652843f07c9 0x109c23b8cb49ba3) (w 0x374e47982fc996b 0x135426b84011961 0x2340af4cb18d0a 0x70416682e69bab)) (q (w 0x252e14f894a85cf 0x375e0f782a30455 0x13226ecc6870609 0x10c2014ddb8922) (w 0x3776209841d08ca 0x10926efc67f0b95 0x25da6f0c4390a0e 0x1a1c50f49778d0a))))) (q (q (q (q (w 0x183433f85d2943f 0xe041c1895e9bc7 0x379e1b588249bcb 0x16fc2e1826f03c5) (w 0x37ae2c689629bd3 0x1faa6f6c1210aed 0x5e44014def82f6 0x128406c86fc9be3)) (q (w 0x33864cd8ce08dfb 0x37ce07f88f305f5 0x1af412f831d0479 0x1f7c16e4df58d82) (w 0x116e338845a8fbf 0x334e34084a319a5 0x37de04084f9027d 0x1bba6fcc07d0269))) (q (q (w 0xb8415e82c10036 0x13a426a4dfb85ba 0xec2644dfd8226 0xfba6ffc10305fa) (w 0x152c4e24e018892 0x1e0c3db4e0386fa 0x381627d89ba8f6f 0x19a633e866919d1)) (q (w 0x33a633a80e50975 0x2e0e33a80ed1705 0x32724b2c11712c9 0x157c6fe4c9d89c2) (w 0x38260708b869c0f 0x382e0df801f0451 0x38360f880c90235 0x2bca707c4f91201)))) (q (q (q (w 0xfdc59a4af383ee 0x24b649684c6966b 0x182423887970fa9 0x15dc21886d30e92) (w 0x316a708c54b02f2 0x370409e4e138b1a 0x385633f8a929b83 0x1c140314e178c1a)) (q (w 0x31662c68c589c33 0xe3270dc1b90449 0x152c3694e1d86b6 0x17a435b4e1f8d32) (w 0x32160f78c849c43 0xb9a5aec4a116b9 0x29ca711c673069e 0x2b8e67e8ae31646))) (q (q (w 0x2c8e33883d90975 0x121c278818f0b09 0x368e3098da299fb 0x389633384f71375) (w 0x8b20c5c18b0785 0xb441824e278376 0x253e27e894e9c53 0x2aea4d5c32b1355)) (q (w 0x20409a4abb89fa 0xf443ba875e9c57 0xf9c507475f8696 0x38be30a8b649c5b) (w 0x19b427a8d7d096d 0x38c622f85849afb 0x1612719c4310a7d 0x38de2438e3589e2)))))) (q (q (q (q (q (w 0x1d242248637141d 0x2bce3438af29c73 0x367271dc46d0aed 0x118430f4d9d821a) (w 0x338271ec62b0c66 0x120c3194e3f8c1a 0x13b44944e418be6 0x64c24685829c87)) (q (w 0x39161b2898e8b07 0x355a22dc4e108b5 0x19d44bc4d5789f2 0x391e33b8a4892f3) (w 0x3672266c67f0999 0x13c43f24d9d89da 0x1f4e27e87d28fcb 0x2d1a5a9c5d716a5))) (q (q (w 0x175c62e4e498bae 0x2e4633f8b909c97 0x347a536c67314d9 0x19ac6404d1f8ce2) (w 0x349e3448d269903 0x37524b2c68912c9 0x19cc1734dd5831a 0x1f7627887dc85cf)) (q (w 0x30f21b8c6a306e1 0x1a2467c4e4d8bae 0x2e262728b8899f3 0x30b25bcc00916f1) (w 0x19fc63a4c2d8d06 0x307e2708c1e98eb 0x2ea265dc6751975 0x19345cc4ba98cde)))) (q (q (q (w 0x321e3378c869733 0x3462505c2411415 0x29f45ad4d198d06 0x15a4215856c96b7) (w 0x173c32785d28ad3 0x173e2ec8bae8adb 0x2d6a2e9c06f16f1 0xac4c44b5b8cea)) (q (w 0x177445f4b798832 0x175c3fd4baf8bb6 0x69c4a94e4f8ff2 0x394e0dc8c4a9ca3) (w 0x395628c85250849 0x260250cc5891431 0x19b4075836b161a 0x395e61d8212961b))) (q (q (w 0x85272cc1b105bd 0x1a3272dc1db00b2 0x76417e468d8cfa 0x397e07f88d89cbb) (w 0x1b0a730c6a51301 0x12242c24e63887e 0x126407c84c89ccb 0x39a624385809ccf)) (q (w 0x39ae188831305f1 0x99c538ca710b81 0x3fc0934e6d84d2 0x1a8c34186609cdf) (w 0x17d41b486c29ce3 0x121c278857a9ce7 0x39de07c84c69ceb 0x39e603581f10451))))) (q (q (q (q (w 0x3ca73dc5dd10c5 0x27fa73ec00d0012 0x131407c8e7f87d2 0x1eac2aa4e8191b2) (w 0x101c25b4e838eae 0x3a164eb84bb080f 0x3a1e34084a309b9 0x3a2608082c505f9)) (q (w 0x33da745c241036d 0x34409c4cf781c2 0x3fc6e94e8d821a 0x19d46818dbc9d1f) (w 0x65409f4d0381ca 0x197c7074e9189ea 0xad41114e939706 0x3a5e2a5884c9d2b))) (q (q (w 0x235c4254e999082 0x3a760f682229d37 0x3a7e1dd8221027d 0x13e474f80810455) (w 0xa0452b4e9f81ca 0x3a7411e4ea1847a 0xb3c007806b1296 0xb94175835b069e)) (q (w 0x3a7674980e50cea 0x7041af834f1d41 0x3a8674e821b0372 0xba46978b2b0239) (w 0x87409d804b1d42 0x3a7427c80e50cea 0x3c03589d0823b 0x39433a82e9059e)))) (q (q (q (w 0x47474f811d1d26 0x5c440e411d9d3a 0x38c42bf4b2b8fd6 0x126e286849a9a5f) (w 0x1352286c1751999 0x2b62718c04b009e 0x1b4a56cc68507ee 0x1b52749c69d0a9e)) (q (w 0x1e041f74e9d91e2 0x153c2a8895e9d3f 0x3a8e15f82dc9d43 0x3a96323865b0975) (w 0x8aa218c4310aed 0x131a753c06b03e2 0x1cdc0f24ea981ea 0x175c4414eab8dee))) (q (q (w 0x1d643d14ead9102 0x22b2758ce331d5f 0x257a759c8ab1aba 0x10c475acc03052a) (w 0x23a41844eb78aee 0x2e3e2c68b8e9d73 0x3aee45581a710ad 0x28642ce84370bd5)) (q (w 0x8f275ec1a70b12 0x1964353830903d6 0x94c3164ebf8c9a 0x1ba437f4ec184ba) (w 0x6d2762c0651d87 0x1ccc0f14bfb97f6 0x198c3464ec78e7e 0x3b262a886d88d1b))))))) (q (q (q (q (q (q (w 0x1ede320850b0f6d 0x1e6c765c54b0db1 0xddc5ef479b8c82 0x2ba2766c3ad0766) (w 0x18f42e04ae995c2 0xe0c50a4ecf85fa 0x45426b4ed183be 0x18ca769c4a50d12)) (q (w 0x3b5e2438ed58bda 0x2a4a76cc1a705bd 0x841124e2f9c5e 0x19644e04edb8456) (w 0x65427485849383 0x194408983069dbb 0x44c55a4edf8cbe 0x1d543ce8538956b))) (q (q (w 0x97c12b83c29dc3 0x2db41378a149dc7 0x14c428f8de512be 0x1f7a772c345066a) (w 0xb8407e80130482 0x3012773c1250256 0x6b416d4c05846a 0x15242a287869dd3)) (q (w 0x3bb613486089dd7 0xc0c5bd81eb1449 0x2cf60708b3c9ddf 0x36ea373c99b0dcd) (w 0x13e425a4dbb8d0e 0x1052778c3db01c6 0x3bce1ed84b5003e 0x3bd615e80ff05f5)))) (q (q (q (w 0x235a5c7c687171d 0x197c58f4ef79d32 0x1e1c3be83ee963f 0x4f4061813e9df3) (w 0x3bf60ec8a149df7 0x1a4277fc10313fd 0x85a33dc67b0cca 0x343c183469183b2)) (q (w 0x1b4417f4d0f860a 0x3c0e7078d029e03 0x4fa748c0e31d21 0x65c2c24f0581c6) (w 0x3c2633f86de9e0f 0x3a7a785c3e70ad9 0xf9c5454e9f8df6 0x18fc5434a8b861a))) (q (q (w 0x29742d24f0d85fa 0x12643204a5d8b4e 0x3c463c486409e1f 0x4ea57ac04b15e9) (w 0x4f2789c10d01a6 0x3140074f158226 0x3fc4fd40c58056 0xb2c6814f178a96)) (q (w 0x3c6637784c89a07 0x2a1a78dca8505f1 0x34b25e7c0ff179e 0xc1278ec66d093a) (w 0x130c17f4f1f8596 0x1672791cb531e43 0x1d12792c247049e 0x3954793c32d066e))))) (q (q (q (q (w 0x3cae03e841a9e53 0x2e9615f82c11749 0x279a796c1790761 0x257a617c1d9185e) (w 0x3caa797c331067e 0x1bb44a44f2b89da 0x69410c4949858a 0xdd407a830c9e63)) (q (w 0x3b0e76180629e67 0xc0a79ac7290e7d 0x150c78d4f378226 0x30bc7908f1a9e73) (w 0x35aa790c1d906fa 0x1a6435b4d6b809e 0x3cf61be86d89e77 0xb8279fc51b15d9))) (q (q (w 0x19c09e4f41833e 0x3d160d382da9e87 0x19027a3cbab0e7d 0x6cc2cd4f49817e) (w 0xafc16d41b38b3e 0x153430086d29e97 0x68c14882189e9b 0x3d4607c81269e9f)) (q (w 0x3d4e0d483cd0b3d 0x76e0ed83eb16a5 0x16827aac5510849 0x1cf43204f5786f2) (w 0x3d6e1888b6c9eb3 0x1ada633cc670255 0x1b8a7aec69b066a 0xf244d64f5f86ea)))) (q (q (q (w 0x373e0bc8dce9ec3 0x3e407e80150df5 0xcc7864f638256 0x50a7b2c0ff006a) (w 0x1cec39841438632 0x3da628680649ecf 0x1d0a7b3cf6703c9 0x376a7b5c37f06f2)) (q (w 0x11442124f6d9c96 0x2a9e0748aa69edf 0xbfa7b8c4090b51 0x2045af4f7383a2) (w 0x3dde06e8e2a9eeb 0x17027bcc29716f9 0x40c5274f7b8c6a 0xeac1028a149efb))) (q (q (w 0x9ac13985c09eff 0x3e0e071813a9f03 0x10526a8c4ed1aa1 0x5ec6b04f8588da) (w 0x16407e81269ac3 0xd401d82169f0f 0x315c1d94f8987de 0x3e2e77c84c898af)) (q (w 0x13227c6c01b0431 0x3e3e68b86fb07d6 0x28243bb8f6b1d91 0xc4c1d54f9187a2) (w 0x2eda7c9c753062e 0x11443054bb78796 0x8145a38f9596a6 0x1f343eb8c151c9a)))))) (q (q (q (q (q (w 0x153c38d4f979876 0x2d1c3008743084a 0x3e5c60a8e4d040a 0xa447c786f70f9a) (w 0x190260ac1db0516 0x1e9c7c9853d0a16 0x14f27cbcf8f0dee 0x141c2278f999d5e)) (q (w 0x3e5c07c88d90992 0x12ac1e6843505ae 0x3e5e0ed85890922 0x109474083e9187d) (w 0x3e3e2488f8f187f 0x81c4af85e51c99 0x68c5764f9b83aa 0x3e6c7cecb470426))) (q (q (w 0x162434c8641058e 0x2364264844f1d06 0x147c7c780f91ea2 0x3e6e0ed85890922) (w 0x14840928d17187d 0x76c7cd8f9702d6 0x12ac1e684350b12 0x11446594c3f8922)) (q (w 0x3e6e2a884c51f2f 0x1927b6c3eb1ed9 0x302c7264f9f82ea 0x13241078507089e) (w 0x305407c8f5111b2 0x124425583cd086a 0x1ac416386409817 0x83c2278e4d1702)))) (q (q (q (w 0x3e47a888d90992 0x76c605851f1f1e 0x12ac1e684350b12 0x211a605c28b0922) (w 0x302c4234c15987e 0x1e9c29e4c15982a 0x13242628d170a0e 0x30fe24884ab086a)) (q (w 0x106420b84870a05 0x3e8e33f89fc9f43 0x1a1c6104fa58c1a 0x3dac70b884c9843) (w 0xecc1ba833d1096 0x3f40b586f70762 0xf9c2648c3f01f2 0x12fc254868b1f42))) (q (q (w 0x124425583c9023e 0x3ea6211853c9f4f 0x1e043d38c3f1f12 0x49c0958d1702d6) (w 0x12ac21a8fa700a6 0xeaa7d3c5b10922 0x7a4320826b0d66 0x1bb437b87311f26)) (q (w 0x85c10c80fd0b2a 0xf342488f51024e 0x1d0c13582129f57 0x1acc19f86410b2a) (w 0xec41d98f930622 0x132407c81210dee 0x14c02c8fa107ce 0x12a43458fa71f56))))) (q (q (q (q (w 0xf341e4811f097e 0xb5c2d884910956 0x14f421183ee9f4f 0x5ac3c087a71f57) (w 0x49c09580fd1a2e 0x12fc1f38fa100a6 0xc640ad4fad823e 0x2143a1832f075a)) (q (w 0x5ac37b86e90e0e 0x132461f80f901fa 0xf24254868b1f5a 0x124425583cd086a) (w 0xa2c14882970b62 0x8542cc86b68633 0x1cc43a181e90d36 0x3f41d386ed0dee))) (q (q (w 0xf347a881270256 0x1902383c28b0522 0x1adc1d68593062e 0x1bdc3a1869b0662) (w 0xf9c26480f90242 0x1c1c02980591f42 0x12fc254868b0632 0x12ac1e683c9023e)) (q (w 0xa2c14885b10922 0x1e9c7d58c3e8243 0x3f468b816b0f02 0x12ac21a81270256) (w 0x4847d343198922 0x16247084121982a 0x8bc79283890c6a 0x3cb41d98311069a)))) (q (q (q (w 0x3804262434d82f2 0xd346058eeb0aee 0x1842948527086a 0x345c3c08a4f0256) (w 0x1bdc3b086ed0eca 0x5e409280fd01f2 0xd3624884ab079a 0x482383c44f0ea9)) (q (w 0x48641b82d7069a 0x3dac2a88eed0b41 0x112428c8786869b 0x12442bb84c50862) (w 0x302c2a48e549817 0x5e407e8d17149e 0x38462f286b6982b 0x3e9e0ec8e8913fd))) (q (q (w 0x10d41e68f651df2 0x113c2558e6f0a0e 0x3fc46c8491150e 0x3ebe2278e9e9f57) (w 0x4860908fab106d 0x208c4128c431665 0x16441b58ba89f63 0x147c42585911f62)) (q (w 0x379a7d8c1210a42 0x2d5c4124de786be 0x3e3a7d9c8351046 0x16247a98bb71f62) (w 0x3ec646c80fd01f2 0x22227dac91d1131 0x2f2c48888cb1692 0x3ede337883d06be)))))))) (q (q (q (q (q (q (q (w 0x1b027dcc3170ea5 0x1b641c282631402 0x1b4c34b869f0cde 0x1d9407a81211f6e) (w 0xf3474f84510dda 0x236407c80fd0956 0x3eee24884c51f62 0x2d5c18586871195)) (q (w 0x20f45e58fbd9076 0x11447dd884b1966 0x48425583cd1d3e 0x3e407a8491098a) (w 0x3ec67d888d901fa 0x85410c826503d1 0x1fc469e888e9f77 0x312c01480f09f7f))) (q (q (w 0x34f443f4fc1988a 0x14f40a98fc10fde 0x3f0e25486af1f7e 0x22ea7e2c5750305) (w 0x3f1429a87fd1a7a 0x1d54392879d1f86 0x113c0b38575084a 0x3d44264812500c2)) (q (w 0x141c7c780b901f2 0x3ec42a18121023e 0x16245db8f5303b6 0x1c1c3ce4f518922) (w 0x10d4283853d187e 0x3952383c4910956 0x15240928c3f9a2e 0x1640934f8f8aea)))) (q (q (q (w 0x3f1668b86fb1f87 0x1dec264800507dd 0x10943ab8d171f8a 0x132407a8fb69f8f) (w 0x3ef27dbc44f0aa2 0x15442648bcb01ea 0x2db27dec491089e 0x3ef47e34fc986ea)) (q (w 0x141c21a83cd107a 0x8527dec4910956 0x3d447de4fc78076 0x20dc7d581211f62) (w 0x3d461af8ba88243 0xb140b481430181 0x1c1437d80651782 0xf347b284250e3e))) (q (q (w 0x23ac7378507086a 0x1244543844f0956 0x14f27d5c0ff11b2 0x8c43a94fb18f3a) (w 0x3e46804fbd836e 0x10d47e6c0fd1f97 0x1b1434b86d29f9f 0x24446cf88c49fa3)) (q (w 0x22226cfc66f103a 0x3f4e44088231b42 0x1b6462fcc5f1b3d 0x8640b585bd074a) (w 0x5400d8c27042a 0x5ac29e4d9f9a02 0x1e7c3bf83ef0846 0x3eec0bc87310e6e))))) (q (q (q (q (w 0x3f3c00a801b184e 0x124426286af1b3e 0x10d407e80f901fe 0x3f5634d8e209b3f) (w 0x1d544af8fd78f8a 0xa444258fd98a3e 0x85410c83a703aa 0x340400a801b184e)) (q (w 0x1ada7edc43507d2 0x108c29e8fdd8d36 0x1dfc2f483ef0e76 0x1cdc148879f0f72) (w 0x5ac1d382650e62 0x8547dd821902f2 0x3f3c00a801b184e 0x10d441e8d9f1fb6))) (q (q (w 0x3fc24884c50956 0x1e7e46c80fd01f2 0x6dc10b822f03d1 0x1e7a6cfcfbb1d16) (w 0xd7c1e3479f8242 0x3f7e2f688809fb7 0x8640b382891fb5 0x340400a801b184e)) (q (w 0x10d446c80fd01f2 0x3eca7f0c4910956 0x212c6598c319862 0x1ce47dd4fe3873e) (w 0x16f422884251fcb 0x212c29a851f1fc6 0x85410c81670512 0x3f3c00a801b184e)))) (q (q (q (w 0x3d425584351fc2 0x131446c80fd01fe 0x1e7e090879f0922 0x317c7f0c5510ea9) (w 0x15d4357853d0f3a 0x3f9e2dc86409fc7 0x3ec63aa8fd91f61 0x1c6437a80bb0635)) (q (w 0x18d435b85e90f8a 0x11542df884b0c7a 0xe9c14883a51f62 0x15d42618fe3107a) (w 0x5a47df471984ca 0x8542a1871902d6 0x59c00a801b0432 0x10d47e58c270aea))) (q (q (w 0x48425585071f0e 0x212a38cc79f0922 0x1cec7ee816b18be 0x20f41d382910bd2) (w 0x1cc43dc87570aa2 0x309c07f87191f76 0x6c10c821504ca 0x3e1c21a8fcb002a)) (q (w 0x12ac090879f0a0e 0x3f843ce47198922 0x1abc48f853d109a 0xc4c7f38b6c9f7f) (w 0x1a644af8fb10622 0x3eec0c185550526 0x1d6439c87250f5e 0x9942ba8491084a)))))) (q (q (q (q (q (w 0x30c23d7c219042a 0x15443d74c31873e 0x59c7df884b1862 0xe7c10c82890aea) (w 0x14d47ed884a8f5f 0x59c14487190f5e 0x5400d8c270432 0x48407a80ff1f96)) (q (w 0x10d47c3879f0a0e 0x282238cc4910956 0x1324093844f00be 0x12ac28384350e32) (w 0x4863cf81210922 0x210a38cc3311fa9 0x16f436a479f831e 0x75c74f47af8d3e))) (q (q (w 0x30c61be8f2105fe 0x20d27dfc37d0da9 0x2574673836b0d46 0x13242278c309fab) (w 0x313c4434c318922 0x8547458216989f 0x220462288c29d17 0x3f6e00a8d009fb3)) (q (w 0x49c22780151411 0x540954fe18992 0x12ac7c785751fc7 0x48441b4f8f8922) (w 0x23642838fe08243 0x3f9e24884ab086a 0x3fa674e85bd05fd 0xb8415f8f250695)))) (q (q (q (w 0x3af27f5c867034e 0x20e40d382e1066e 0x3a7c2c486411fd6 0x1d8429e84230a16) (w 0x1ad417047618dee 0x20e475ec7c7034e 0x10d407e87611fd7 0x3f143e687a70956)) (q (w 0x236407c8491098a 0x1a0c4654fed82a6 0x34027f7c3090d0e 0x236407e80f91fda) (w 0x3fb624884ab086a 0x2f7c62bcc570761 0x69c19c82e09fe3 0x10d43b0883d1072))) (q (q (w 0x3f143e687a701fa 0x12ac46c80f9098a 0x3af441047618922 0x34047f687610a6a) (w 0x10d446c80fd01f2 0xd2a3b0c4910956 0x3af61218bd597aa 0x3fb61d382e11071)) (q (w 0x20f27f9c15705c1 0x6c61382191fda 0x12442558761002a 0x93c2f547618242) (w 0x3fb63e381a705c2 0x236468b87cd1072 0x3f3c24884ab086a 0x3f3e24884ab11b2))))) (q (q (q (q (w 0x10d47e78feb1a01 0x236407e80f90956 0x55c75e4fcf8922 0x20e416f82e1057e) (w 0x11444af4ebd873e 0x2f2c1de4ff59966 0xafc19583451fea 0x147c41c82df05c2)) (q (w 0x86414482651d7a 0x59c21a801b042a 0x3f3c02f8c270956 0x236426280ff0ec2) (w 0x3f823b0c1210922 0x10d42838f871f96 0x17aa75ec4910956 0xb047928fc50f9a))) (q (q (w 0x69c2c982df05c2 0x12ac21a88390f8e 0x3af47f58ebd0922 0x1d4a75ec7610242) (w 0x14c42124fc58dee 0x20e27e5c54f0aa2 0x16fc7dd4fcf8242 0x257c39d84550e62)) (q (w 0x3fae10a821904ca 0xb8431e82bf0486 0x130c10c8fcf05be 0x39bc09384350036) (w 0x402f84ab0a0e 0x1d8624887611d7a 0x3a042248ded1f75 0x345c3768e550e62)))) (q (q (q (w 0x3e407f83cd034e 0x12ac26288d901fa 0x37b624885250a32 0xafc121826517a9) (w 0xb7c17082150432 0x4ac0bc8fcd0036 0x14942938ded1fb6 0x3f441c85290956)) (q (w 0x3e3c24888d901f2 0xb82090c1210ec2 0x3dba3b0c337035a 0x37b636b86d90a16) (w 0x3dbe37b8ebd9ed6 0x10d41e687611a2e 0x3fd27e6c0fd01f2 0x3f3e65988d704e6))) (q (q (w 0x3e7a7fac121106d 0x13240938125006a 0x1c1a7cfc7051a2e 0x5a416085891b36) (w 0xd403286fb07de 0x1df42648127024a 0x10943c387051a2e 0xf3428384350aa2)) (q (w 0x31ba6cdc4910956 0x38427fbc3ef0efe 0x1a1c4234e11867e 0x84a7fcc2cb060e) (w 0x2f7c0f48ffb8346 0x3af638d87371d7a 0x1df405e8c3507dd 0x114421287870df6))))))) (q (q (q (q (q (q (w 0x30d601c8cb30d32 0x2d427fecff51005 0x28045d44fff9242 0x222446586871686) (w 0x400e2438412a003 0x400a802cb511045 0xf9c1e4900789fa 0x124426284ab1ffa)) (q (w 0xd9c5cf50099086 0x3741ae8b9ea017 0xfbc2db8640a01b 0x403e211850b1d26) (w 0x265a808c55b0859 0x32342b6501381ba 0x21dc672886e991b 0x3f943c5501590ea))) (q (q (w 0x4127f2c2150b76 0xcc47d850178df2 0x3f727d8c51f12be 0x1c6439d50198662) (w 0x3eec39887198f72 0x9941488fb107d2 0x5400d8219042a 0x281c68047b9886a)) (q (w 0x367a503cfdb03b2 0x1dbc3bc872f0e5a 0x25d44254d9f87a2 0x234432689749f63) (w 0x313c1658b570612 0x21dc6db8864a037 0x1ddc1e8501ba036 0xf1280fc72b203b)))) (q (q (q (w 0x3dba70ec3c71c3a 0x26044004f6f8df6 0x408629388190a52 0x3be45ef85bd1f39) (w 0x1a5c36984510f06 0x202c28c871b2042 0x408c48e881aa047 0x201c40c880106d6)) (q (w 0x124426280391fea 0x408e294852711b2 0x225c412901310f1 0x15dc1d28ec8a04b) (w 0xa2c4af844908a2 0x7544af50278e36 0x372439f502987d2 0x1144764837f1b93))) (q (q (w 0x409c10b90291df2 0x40ae812871b1e9e 0xbdc3a181a30429 0x114476483830702) (w 0x40437d86f71caa 0x124426280392056 0x14a4293851911b2 0x409e1489026a057)) (q (w 0x1c147928db300c5 0xfa47ce8e552052 0x3af26d9c5190b12 0xdfc03187050e06) (w 0x11442bb8ec902f6 0x409c6d98ef90892 0x131401c90250e36 0x149c28c88d90922))))) (q (q (q (q (w 0x1cfa382d02b0a52 0xe0c1c082f71ff6 0x11442bb8ec90142 0x1bec5278e550892) (w 0x40ac38281011d86 0x236424884c50072 0xdd432e830c8e0b 0x11443438ec90ba2)) (q (w 0x40477c887110ca 0x85c7b781d12052 0xf9c21a80f51e9e 0x3af638d84c50072) (w 0x1fb60bd8a210fd9 0x36cc77c84490aee 0x1c6c8138ebd00a6 0x10d41e4870510ce))) (q (q (w 0x1244262803907ce 0x1c161e6851911b2 0x36ce41a90131111 0x36cc49089812009) (w 0x3d44258db30d46 0x225c6f38fb49d7b 0x18d4102859c9f6b 0xe9c161831b05f2)) (q (w 0x190218dcbdf074a 0x16543a183ab062a 0x8640e982f705ea 0x3d3c2f5831b042e) (w 0x3ed4605817b1d86 0x1bdc3e6871d0176 0x3af408086fb149e 0x12442628039086a)))) (q (q (q (w 0x14a4293851911b2 0x408c41c8705079a 0x41205dc4351fea 0x395450487170006) (w 0x1b4c49c84510637 0xe421a90210d2e 0x206a382c80b0a32 0x206440087051b42)) (q (w 0x14a429388071026 0x24e646c8491098a 0x114410a82f71d91 0x3f6c6808ef90036) (w 0x3af601c8101140e 0xc6e28c84350635 0xf446cf8e190ef1 0x367c00a8f8c9b3f))) (q (q (w 0x234c224857702f6 0x3af401c90270636 0x124426284350a32 0x40944334d9f91b2) (w 0x146421a8ebd1b3e 0x124426285290a4e 0x22626cfc93911b2 0x224444b88251b42)) (q (w 0x404c40e4e1990ce 0x14a4293884b1fa6 0x1ffc03e8a209f1b 0x33944c0882c9f6b) (w 0x378c4644fd38d46 0xa5c0e88fb51fa6 0x340400d8219042a 0x3e340808a071fb6)))))) (q (q (q (q (q (w 0xe41f384350792 0x16927c6c5290a4e 0x234c438858d120e 0x241e43a886f0cd6) (w 0x3be418d8003140d 0x38647c689071412 0x3fd405d89391b3e 0x131401c84350792)) (q (w 0x149c28c88d90922 0x114477c40bb8a52 0x24e62c88b32920f 0x18d42f08be90e85) (w 0x1b4c7e883810706 0x1bdc72a84511d92 0x24e440481010df6 0x201c40c8c430cde))) (q (q (w 0x24e629485270072 0x2bb47ce81a31701 0x2cce2c485bd0c06 0x2d1c36c81d50709) (w 0x2f4320869f1666 0x3be43b586fb0b12 0x146401c84911caa 0x208c5a4882e9667)) (q (w 0x3b240b38375201a 0x234c22484510aee 0x124426280f51666 0x2fa62c8839f0a52) (w 0xef439f82891ff5 0xdd41c0838305ee 0x11442bb8ec902ce 0x1bec5278e550892)))) (q (q (q (w 0xe46218be90202 0x14a42938491098a 0x192c12b8fd097d3 0xdd418383bd0f66) (w 0x11444388ec90d0e 0x3d44328b3311a6 0x61c1cf8491098a 0x21d4294882106ca)) (q (w 0xa4c1094b338a4e 0xe0c17b873f0346 0x15dc764817d0702 0x3954390844908a2) (w 0x2ccc08086fb149e 0xe47fa893917d2 0x14a446c8491098a 0x247c40d417d873e))) (q (q (w 0x403249cc8071032 0xe441834b33830e 0x20cc48f883497d3 0x24e441c8d9f9666) (w 0x3fd42c883cd02fa 0x2ec2948527086a 0x15dc5e28ec882fb 0x1314504844908a2)) (q (w 0xc0c0c388229c33 0x16f477c4f8d877a 0x3e341ba86d908a2 0x86410a828903a2) (w 0x310c70c80150036 0xe475e880301ea 0x238270cc839098a 0xe7c7d98c4f0596))))) (q (q (q (q (w 0x15dc0b383c691c3 0x6c22482190512 0x281c7ed8d011df2 0x367c33988e10202) (w 0xe421a80f51886 0x146446c8491098a 0x3552470c5290a4e 0x21dc43788210d46)) (q (w 0x386449c88e110ea 0x23647fa80bb02fa 0x149c28c84350922 0x124425590090a52) (w 0x5f60fc85d08177 0x23863608a230781 0x193434b8159060d 0x281e568830682b3))) (q (q (w 0x1b0c3a785e1012d 0x1d3e80b8bde812f 0x313e35189811045 0x253a6aac2cb136d) (w 0x264c40e4d9f8312 0x3af60c987ea9c33 0x1bba7c6cdb31035 0x12442628f9d8072)) (q (w 0xa3439f4fb591b2 0x68419b82e0851b 0x8641d08a849fa3 0x5400d82df05c2) (w 0x12ac7e884351ede 0x68412182e09fa7 0x40164ae88909ff7 0x1b6434e84511f31)))) (q (q (q (w 0x40747b550098dae 0x4014806c9032012 0xb740d381a10656 0x13147da82c105be) (w 0x124425584350d5e 0x405e0d38d00a00b 0x131401c810112a6 0x1244255843511b2)) (q (w 0x2572802d0052047 0x3f4c17088910656 0x401400181a5079a 0x124426280390956) (w 0x40167fa80bb11b2 0x408e4a981a52045 0x6544ae8a531101 0xb740d390258656))) (q (q (w 0x409e7da82c105be 0x6941e6902505c1 0x408c24884ab204e 0x409e5658880a04b) (w 0x864815c0a71d85 0x936121824d205b 0x40be15e81a10b5d 0x40147fa90251ff9)) (q (w 0xb047da50058176 0x12ac0d383cd05be 0x69c81750258922 0x40168028842a05f) (w 0x10d4262900d112d 0x3f3a806c4910956 0x4034818c51f066a 0x6847da82c105ba)))))))))) (q (q (q (q (q (w 0x10d426281a5034e 0x3f3a806c4910956 0x3f4c44b851f068a 0xb7c17082c1057e) (w 0x23642628039201a 0x3f3e24884ab086a 0xb0416e90311095 0x12442558435098a)) (q (w 0x32cc290834aa01b 0x1d6c7dd85bd2052 0x3fec39f86f50e66 0x85410c82bf04ca) (w 0x69400a82df05c2 0x10d446c84c50072 0x4032818c4910956 0x3ed416082df0342))) (q (q (w 0x408c7e7839f2062 0x3f3e7fa90050176 0x40164038c451011 0x1b4c7dc84510f05) (w 0x3eea806c639150a 0x1cfc81490338e66 0x234c5045035842a 0x1a7c18886d6a06f)) (q (w 0x149428c8ef8a073 0x11447c8875ea077 0xb7481b90392076 0x6940d08fb50582) (w 0x14a446c84c50072 0x409429285190956 0x3ed23afc4910a4e 0xb7c1608fd32062)))) (q (q (q (w 0x124426280390ebe 0x3fd405d902311b2 0x16346ef475f9f9e 0x6943774f918c1a) (w 0x1d3c10c4fb58072 0xb7c15f8f9d002a 0x2fa23a7c0391f6a 0x69480b4be98d06)) (q (w 0x1ad42f54f9d886a 0x1f3468087c71e4a 0xe425584350df6 0xb8446c8491098a) (w 0xd2a7dac2df0c7a 0x40d43ad85210a3e 0x8647fd82650dea 0xafc7da8015042a))) (q (q (w 0x1d3c7ce82df05c2 0x131401c84ab086a 0xf427cec8d90922 0x10d429e87a30eea) (w 0x3f3e3c187989f6b 0x28243b783e90b15 0x3ed4359864107a2 0x19ac6124fd3886a)) (q (w 0x3f4c28f884b108a 0x1902612c32b0922 0x1ddc1f486a10f32 0xccc1e88a090ede) (w 0x69c61285350a42 0xc16082df05ba 0x131425584351f3a 0x1d7c7fa80bb0922))))) (q (q (q (q (w 0x1a86341830c8a43 0x1d7e411836510f1 0x3096298851f0f0d 0x16a2146c2930519) (w 0x3b0c10a42938bda 0x293c39f828d04ca 0x3b0e19a8f4a851b 0x3d2e44790071015)) (q (w 0xa7220fc41f1f51 0x40ac10b40a38146 0x2f0e5e18212853b 0x3e7625584351a01) (w 0x3ea628583150f69 0x3e7280bc1a512a5 0x408e80b84911ca2 0x39ac816820b0145))) (q (q (w 0x404811420b8466 0x1cfa812c1032047 0xb0c17982f504ea 0x40b64ba8838a057) (w 0x2ea818c9330271 0x148629088d9204a 0xcb41d1858b0f35 0xb742bb876f0eea)) (q (w 0x234c224845107a2 0x1d3c18d80030582 0x236424884c50072 0x408a3a7c5250a32) (w 0x131446c874f0072 0x3f6c798474f8922 0x40dc3cc47759a02 0x1d8c1a583150c82)))) (q (w 0xb7c3bc87770342 0xc16083d105ba 0xafc13290348f37 0x405c7fd82df042a) (w 0x34047ed8775034a 0xe4294874f0f36 0x146446c8491098a 0x1d3e24884ab0a4a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(14,515044718053547161499015979150),(40,59848580340445931772117127),(71,7564011842069356322970),(72,571992890830938144),(73,3320765255823183175685),(74,788210208870621316),(75,76471494881629913486237764),(78,13825794191),(81,50512286591066231371096169223242743816),(91,105559626096665),(93,415984427043277268429660651561),(98,108312298430598),(142,959372835650085017),(144,50779349004302458756079641),(160,9261373529272213880982),(161,1270064577169817627),(163,1126021967331434643),(172,9261089781600605954142),(190,9076838540037124972679),(197,7121298999746992775313),(217,722988418740655753939327975428),(226,99517413433477),(237,4464575992130506661895),(261,125063569395501970057542602129509831475281341370239648002922823684),(282,220455974060076),(285,1135011022027219100),(294,1159747650817283381482278220590130634397106180),(301,810740302977540228),(310,30239925592079),(312,118761551667348),(326,17281140446292341691412265411371122692),(329,139103590449316),(334,1159747648657206751264525863732923117592428548),(344,1139534413736370321),(356,15089697890763104739346),(370,103366241058964),(371,1031427681311695017),(375,1139516820744831124),(385,104465886920854),(389,1107989974220185750),(396,2515271359638251137207168367919108),(397,2028481146425340075832486924574726),(422,67133437463520789185177407016944410668),(428,139100905914525),(440,9408969986663605567636),(441,1148557006153900192),(454,140200686117036),(460,77078356160941473930887350),(491,972891882479747205),(511,8191327264457945718919),(515,9002970490152968298644),(527,1567320846488952860),(530,224306412503116),(535,572024229395554366),(536,53332622811168),(537,220698924347031577),(541,1139529467276435661),(553,38387453479846891496267846),(557,15369691349),(563,1035945575395221638),(589,14757823148216879308818),(602,118761551593620),(606,9408979012007151444116),(614,17114800359),(618,999917878962077846),(621,123709488226454),(627,136905574064343),(646,292766964148019217),(656,415984427043286279477340577833),(675,1783495277937418316),(683,1148544913472413864),(692,139653010940118),(694,130857387475110),(705,1013431976445812881),(709,213861857525859),(720,69826370846779),(724,129757741613220),(726,1139540463466348708),(727,21103522817663573781386730943262277636),(740,131404995559591),(743,495452590638030889),(745,1040456870329131143),(820,1121520014555783321),(828,9002984003701568995476),(829,16711983319),(838,16980582583),(840,3837386668332997222408),(841,562985690770677785),(842,2040024),(848,9408695262138332397718),(865,16980476092),(867,4026982453),(881,140203706269886),(882,125355601207437),(883,77078245480485829779841196),(884,213856219611140),(885,14351814601070975533060),(886,216055242866692),(887,1992356458997280194564),(888,1787951593732325385),(889,1139536614974136484),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,959366236768223379),(897,3318025),(898,2141117928750498614585369561278639351326244887),(899,307038147467718293178695229444),(901,3318029),(902,106113677860960),(904,3252503),(906,139104663568468),(907,3350807),(908,118781573913557492344143916),(909,69825297129531),(911,3350811),(913,3318049),(914,3350817),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,3285287),(924,3350823),(925,216057927548972),(926,14646976032994075500562),(927,217707194990636),(928,14757656497436332810258),(929,222105241501740),(930,224854020571180),(932,572024229395554336),(935,20605143552882303580314555443568779288),(936,14351828127814722674706),(937,14905230450026009223186),(938,213861052039244),(939,216060075294796),(940,220458121805900),(943,9334903781686459678748),(944,55529699713069),(945,3350845),(949,3350847),(950,139100369068205),(952,3219781),(953,3252549),(955,3318085),(958,3252551),(959,3318087),(961,222657145061452),(962,14647120165776485146642),(963,217709342736460),(964,218259904036963),(965,224307217989731),(966,216060880781411),(968,968378385771700374),(970,3285329),(971,3318097),(972,222108194734179),(975,106113677893728),(978,3318109),(980,2029367050631890780169),(983,4685936904520669290535),(984,3318111),(985,1040435979809554582),(986,15053110685878018850874),(987,311998370216255059281565925426),(988,93545605664988380446511585477623075626514510438776837),(989,3252585),(990,9408979018052250345622),(993,6644211748),(995,486445941139087401),(1001,127008693756039),(1004,1148541615004664012),(1005,117111210000518),(1006,1139534415078260870),(1007,2213848004917117108228),(1008,2213848004917117394950),(1009,1031443076219535496),(1010,125909182619784),(1014,490283499563612115105051213857),(1129,463924093772251215),(1130,846776247090651269),(1131,69827377741886),(1132,51682885672982),(1133,6383316631413488566420),(1134,69825297276990),(1135,10268852361),(1136,76473560971031358475329630),(1137,1148536666665402575),(1138,13221142610),(1139,604183655912792297255614988436),(1140,130857387319462),(1141,47832447057945),(1142,1040455772025577638),(1143,8043501078399339872396),(1144,67624126308374),(1145,51682885394454),(1146,959353042293014660),(1147,34088551882774),(1148,140204713017557),(1149,99516071190662),(1150,135802303979668),(1151,9002984002601855647877),(1152,972894631594729605),(1153,35737685082141),(1154,45634095063069),(1155,4095636601008636354566),(1156,495453140528439366),(1157,119305065365528),(1158,119305065463832),(1159,977380085454241844),(1160,140204713083068),(1161,972894631594729625),(1162,6198673530495890522152),(1163,192970331111500),(1164,7969682573058013659200),(1165,15101313240),(1166,140204712624309),(1167,140204712665269),(1168,140204712566957),(1169,119307280056404),(1170,869264005637390390),(1171,977386682524008512),(1172,1040450275608510614),(1173,139104932790487),(1174,572017632124526614),(1175,106115624304809),(1176,1098997070630109389),(1177,14563876960),(1178,1148557009576886460),(1179,977381184965869622),(1180,7121127828872801714200),(1181,8412724170455587283040),(1182,106113677860892),(1183,88520954216476),(1184,32989040255012),(1185,837769048171552933),(1186,689132662241525788),(1187,86321931657268),(1188,25993934493259411985842180),(1189,106115355779241),(1190,106115489931424),(1191,15100805273),(1192,977366891314806812),(1193,3691421732),(1194,136905774579798),(1195,136905640345652),(1196,136905573990583),(1197,9150274193224595308596),(1198,16980418748),(1199,3320765255823988736044),(1200,140203773083820),(1201,1040455772025577641),(1202,968374537145360519),(1203,1098981675319402643),(1204,1098995419684708499),(1205,122604070346814),(1206,118210855846020),(1207,846776247359185044),(1208,140203571675311),(1209,1107986125593690175),(1210,139104999710901),(1211,127008023158934),(1212,118211795656857),(1213,1148522370866495638),(1214,896309245586243719),(1215,855784545856962695),(1216,139104999612573),(1217,1139544858761240750),(1218,105007722922016),(1219,1139529467276443796),(1220,8412688191692588777604),(1221,105015844151461),(1222,16980271292),(1223,16980222140),(1224,972894631258988691),(1225,140204712566941),(1226,8523292078996316143748),(1227,1139511323186667668),(1228,855784546259771542),(1229,140200551833772),(1230,8449568155845845655700),(1231,17114800372),(1232,1134990675491332120),(1233,6641553030194527731764),(1234,7895931627206777421888),(1235,106114214822024),(1236,88521223381088),(1237,16979435581),(1238,5839167556),(1239,69825498669118),(1240,139104194699472),(1241,116010759012502),(1242,139104194699440),(1243,1148518522240155798),(1244,5704810547),(1245,140204444647640),(1246,140204712829116),(1247,127005405552775),(1248,16980476083),(1249,139102180974761),(1250,572008835561537558),(1251,118207768879236),(1252,84122774044758),(1253,968374537145335958),(1254,130853494923400),(1255,100615582834820),(1256,106114214838408),(1257,9371635123209427206198),(1258,1139516820409262233),(1259,117110136283270),(1260,55529364168745),(1261,981903480318443668),(1262,959350843269759108),(1263,117108257235078),(1264,7969714099905612644497),(1265,118760409800713),(1266,571992890495336480),(1267,571992890495352870),(1268,707149264137011332),(1269,86321931657350),(1270,7969714102104837128325),(1271,125909249728676),(1272,74357940935341590908985522),(1273,118761551667336),(1274,5570527285),(1275,201766424133708),(1276,4095636601008770613294),(1277,572008834085085206),(1278,1148557009711120606),(1279,3320765255821304053764),(1280,139100905971886),(1281,3837377660034230853670),(1282,110621398467688930677891135),(1283,9076667379610442629270),(1284,3689754181594427990020),(1285,563007134804353069),(1286,1121496924677243028),(1287,572010484829143110),(1288,9335151505515361181892),(1289,76473634987712128386293907),(1290,34088551882790),(1291,62871706505693199774892168),(1292,3837386693623106936873),(1293,815237854217158788),(1294,99516339626118),(1295,75566866777478066511241399),(1296,108864805675144),(1297,138001528119390),(1298,100617327853740),(1299,1139511323186667653),(1300,51682885673030),(1301,571992890495377446),(1302,76473634987712128990462130),(1303,106115154313373),(1304,16712114228),(1305,1071976571437711533),(1306,15973613741),(1307,486445941139071012),(1308,1135037963283595468),(1309,8781632073218403991726),(1310,16712122452),(1311,140204578291884),(1312,140202833862860),(1313,4685909891719534927897),(1314,15973613617),(1315,16711999585),(1316,16712122549),(1317,68723839262773),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1321,106115490046112),(1322,53330676228104),(1323,1135037963283333292),(1324,184665178586136593),(1325,74357940935341591244529842),(1326,73753182891143742128226472),(1327,201764276387884),(1328,10133700633),(1329,1139548161054711981),(1330,1098981675453816996),(1331,604184562976222496840935071894),(1332,1040433780048076967),(1333,105011884277870),(1334,1031424932129906845),(1335,8254881845),(1336,4058752127206357917734),(1337,106115557138606),(1338,103915996954781),(1339,16980582646),(1340,1139544861513105572),(1341,46733808017444),(1342,1098977826827509908),(1343,16980582631),(1344,16712106215),(1345,864776896871931929),(1346,69825297104947),(1347,391858252256043033),(1348,1148552611127369911),(1349,609126650398519927660924878935),(1350,391859901523484697),(1351,247720521641435143),(1352,9224227824150620070042),(1353,1148557009711120574),(1354,819740900598652982),(1355,38387896237737305700835372),(1356,30240126844950),(1357,75318694191126),(1358,136905708437717),(1359,117112149426308),(1360,1031448573777313925),(1361,12012978229),(1362,1107989974219931699),(1363,1031443076219117701),(1364,75566940623001156706558099),(1365,8523260544995784310824),(1366,4575283472122610548780),(1367,720660062952030231),(1368,7674606730971398152334),(1369,4095636594410358423596),(1370,8191327264458348617881),(1371,1022374296796299300),(1372,53199193175658590463164552),(1373,1013402835629580436),(1374,292766963879641105),(1375,7084252354570109820981),(1376,136905708208309),(1377,623995531359238162279860240532),(1378,123709957996577),(1379,15973589168),(1380,4058752127208035762198),(1381,139101174423712),(1382,8302007719553615929480),(1383,139650863194285),(1384,106115691372716),(1385,117657945956485),(1386,1148549312122667180),(1387,136904298913973),(1388,1040455223679320279),(1389,972895730301067411),(1390,118209782145156),(1391,9408965501208202059959),(1392,106115557081245),(1393,140200686035104),(1394,136905708437729),(1395,9003038032051945513128),(1396,1013416030843027613),(1397,1107994922022486151),(1398,38387490413869084560539692),(1399,123709555245192),(1400,2040033),(1401,1071983720276615343),(1402,972869339471618183),(1403,73752444805181622010978437),(1404,869295345208918173),(1405,106115557138609),(1406,123709555318944),(1407,1013428677844263072),(1408,609136019573621941037767655577),(1409,972865490979594373),(1410,9076838540034976899143),(1411,105011884302430),(1412,1148557009711014095),(1413,972865490711134341),(1414,139102516584605),(1415,1040435979809603759),(1416,869295345209041056),(1417,1148524020133937318),(1418,103366240837765),(1419,1108012517093662791),(1420,534852968419571580972435554436),(1421,8191327264458147291268),(1422,139105000005820),(1423,7969952814327443906713),(1424,9408911461310067622054),(1425,125908377288852),(1426,124807187701924),(1427,140204511650014),(1428,124806717800596),(1429,85771571437601),(1430,9408965512751396298927),(1431,15973753008),(1432,8302021240249378193558),(1433,8412584591856715931801),(1434,127008962699430),(1435,1040432131183132807),(1436,106115154485408),(1437,1144019871287713966),(1438,1031423832416788613),(1439,1108016912255041711),(1440,1148557005885464757),(1441,1107986125795221654),(1442,9335183005420965167254),(1443,495453140528439334),(1444,1040435979809628310),(1445,628947897897755379059177734292),(1446,117659959222405),(1447,869295345141809302),(1448,1148518522441531542),(1449,544992186539229222),(1450,139100838797477),(1451,1148524020133961878),(1452,140203236270257),(1453,8301994199407677210772),(1454,972894629648466067),(1455,123709555261576),(1456,954848893111279751),(1457,1121500773102297223),(1458,139101174472878),(1459,1148553160883159219),(1460,1108016365720871110),(1461,73752444949314401467441285),(1462,69827377872958),(1463,1040455223477338247),(1464,1148553159809417388),(1465,1121499673590669476),(1466,1121500773102297238),(1467,16711606453),(1468,8412688191692588884104),(1469,1148518522240204950),(1470,292763116058705949),(1471,959350843269857414),(1472,2109620692289712716710386317246500),(1473,959366238378991749),(1474,9002835366219214913669),(1475,9334876759545986842757),(1476,15101255887),(1477,140202833805519),(1478,7969952806079227281540),(1479,1071983720276615337),(1480,1148544913740587177),(1481,1148544913941913769),(1482,1148524019664150688),(1483,1098995421160833093),(1484,9261305965378909757502),(1485,1098981675319574661),(1486,9335079428127093751968),(1487,68915708509049480019157140),(1488,9076766467046702309459),(1489,46733808074805),(1490,31131795439656287464644612),(1491,1148557009710989502),(1492,1139536062668251304),(1493,1787959290313760772),(1494,12953534641),(1495,1035953266741813289),(1496,1837529677708247086),(1497,37480722140567033904218156),(1498,179776191578188),(1499,468429893161099341),(1500,3173083187703512612868),(1501,125352446599209),(1502,30238717452307),(1503,34088551628819),(1504,34088551653395),(1505,980479945325401194999694303268),(1506,106115489062945),(1507,1148557008100319422),(1508,4501460462632102674469),(1509,106115690905654),(1510,1148540514956067020),(1511,391851654649405465),(1512,4501496501875354673202),(1513,139104597016763),(1514,37479061866046405432672284),(1515,37478951172067865758367772),(1516,1148553160413692070),(1517,572025876515348512),(1518,118211795656861),(1519,1819489987478298665),(1520,571992890025566240),(1521,1108012517094252719),(1522,3837386691973973729321),(1523,9002984002601855918237),(1524,1148524020133937302),(1525,69822679752751),(1526,7674638256169058181253),(1527,85768416796697),(1528,4648867771589467684908),(1529,4648867771589669011500),(1530,869298094457880751),(1531,140203236507838),(1532,787367948547166693104191651872),(1533,30224768984008543076139012),(1534,69827176046639),(1535,69825296998447),(1536,22542136057873),(1537,405368501919383568),(1538,4648863265240792809516),(1539,1148557009106772159),(1540,972895731106373767),(1541,14610258207224705490976),(1542,292764215503298592),(1543,167679415926828),(1544,2361444477154332344336),(1545,127008492937429),(1546,240186664894179631766821814276),(1547,9408947493957323702462),(1548,119861197504711),(1549,3099395315889243996164),(1550,1098981675453816980),(1551,140202162692231),(1552,1148557008704356535),(1553,108312969494662),(1554,217711691604046),(1555,22542136057861),(1556,103908211408928),(1557,19042574141505591390339090),(1558,1148557008100057269),(1559,38387232159441056772317225),(1560,172880724286826282951558387770916390191108),(1561,247725470584791078),(1562,21104029984378296954341960026960355332),(1563,4501446951832280948759),(1564,468430992672219143),(1565,468430992873758767),(1566,486445941273698340),(1567,29319661241972433906491396),(1568,3837386691975785865248),(1569,869298644079050780),(1570,1139516820879220884),(1571,140203236393136),(1572,486445941273698372),(1573,1139516820879220900),(1574,184724061036560),(1575,9408978988365301334044),(1576,1148524020469522608),(1577,57181383270436),(1578,14905261979072094126109),(1579,14905541204447343149085),(1580,1108016365720871127),(1581,140203236540631),(1582,468430992873545735),(1583,1139510219983585308),(1584,314465183056012789434441646124),(1585,76774722528260949912895504),(1586,1148553159809441964),(1587,14942047364883322912774),(1588,468430992873914404),(1589,3837377657284981891077),(1590,959372835784401053),(1591,1819515279198765102),(1592,34088820334614),(1593,463926292258414633),(1594,140203236368577),(1595,999917878961037335),(1596,131407143452876),(1597,9335178535360334889137),(1598,1040450275608494216),(1599,1786065),(1600,139103590383803),(1601,572025878461554743),(1602,1108012515215138985),(1603,1139548157161939118),(1604,1824027674583752780),(1605,27203708975711765798461486),(1606,8523287566048020906046),(1607,34088820334630),(1608,572024777003687974),(1609,139105066926284),(1610,1148557006153965749),(1611,74357461301979076122427542),(1612,1135007168165748790),(1613,7674633752568625479820),(1614,118211795656837),(1615,1040453574210543766),(1616,74357461319984127709347974),(1617,118760544542855),(1618,118761216065669),(1619,8412688191693260423366),(1620,73752444949314404689027219),(1621,3837386668332997222436),(1622,7969930297429825085575),(1623,999917878961954951),(1624,8523395679932774531204),(1625,69827377872990),(1626,1148556458747240655),(1627,1148555360443285679),(1628,140204712829133),(1629,959366238379032733),(1630,14631403599),(1631,31435871794158843363450912),(1632,1468220762757849127),(1633,792726454291169289),(1634,463906499438460975),(1635,463901001544548359),(1636,2089231806845254059076751080964100),(1637,468430992672694351),(1638,292766964148076561),(1639,9076653868811560542377),(1640,126451958227045),(1641,1148538315999994054),(1642,563017030878896181),(1643,119859250946199),(1644,4021840609816753848364),(1645,2040021),(1646,1035950524204638342),(1647,84122438541444),(1648,1148557009173799084),(1649,76473782561643824523026564),(1650,17114833125),(1651,16980590821),(1652,959382182505652377),(1653,7969961814378463568020),(1654,123709689569486),(1655,125908041703600),(1656,74357129233564152391721113),(1657,9408979023553902420158),(1658,16980082861),(1659,7969808679346279424133),(1660,7969961822626344386713),(1661,1148524020469432480),(1662,123709353894045),(1663,972865490711117959),(1664,3689691126247949647876),(1665,68916630855267512113897604),(1666,959370086871089300),(1667,7121298993149721706653),(1668,1099004218327867565),(1669,1099008066954502308),(1670,9076770979996407218326),(1671,74357424264358147099312296),(1672,16712122597),(1673,17114800357),(1674,1148557007496159389),(1675,1842020078028251140),(1676,1148539963052540076),(1677,106115624304815),(1678,9408708771837031448616),(1679,125909182619858),(1680,1099002018566676628),(1681,1035925232349929606),(1682,15839535280),(1683,7969961830873688367239),(1684,123709958062240),(1685,123709958054048),(1686,1098997070630109317),(1687,123709555335328),(1688,53328260309014),(1689,53330676228118),(1690,140202632265903),(1691,1013427028241064089),(1692,15101313239),(1693,118761551274117),(1694,123709957603473),(1695,1108016365720846543),(1696,140203236540623),(1697,1031427680908943508),(1698,123709689569484),(1699,1148548761964372158),(1700,140202833731774),(1701,8523368657784919343254),(1702,8449559153044570308740),(1703,139104060186781),(1704,968366838886088852),(1705,1139548161054351517),(1706,1148518522441482390),(1707,125908376821907),(1708,1040455223477985413),(1709,76472970819351034742751408),(1710,127008962683044),(1711,9076770979996205965462),(1712,436884902143926289),(1713,1121499673456427156),(1714,549493036112338997),(1715,1013431975909269661),(1716,9076798002144061571207),(1717,9076770979996205637767),(1718,130855843733649),(1719,4686035998007800373303),(1720,1139529467276443853),(1721,139102651064525),(1722,9335025395928627650713),(1723,1139528917520195737),(1724,68723033915421),(1725,118761148940424),(1726,9335065928323797557396),(1727,68723168157725),(1728,129756332302505),(1729,1139516820744904864),(1730,129756332171439),(1731,968373436022988947),(1732,1098997070629601427),(1733,1071986467646464175),(1734,1099005318040944804),(1735,7969714099905612644361),(1736,571992890830938160),(1737,1148541614736162970),(1738,1148541614736187546),(1739,9335151509362980856004),(1740,130857387614374),(1741,2576116112569422734641835926683673),(1742,127008022667411),(1743,15100780697),(1744,1148557008569802909),(1745,17114456240),(1746,15839387824),(1747,129756265054383),(1748,1040450275138723976),(1749,65289927291495658212761735),(1750,9076798003793396162710),(1751,972865490711134343),(1752,972878135564640391),(1753,76776124413265903276703772),(1754,125907236135076),(1755,1148524020133838998),(1756,972891881876037785),(1757,1040432131183288470),(1758,959366238378950809),(1759,972885831676248197),(1760,65289927183388373549236359),(1761,1144037465621381325),(1762,1108010315185176726),(1763,1031424932129833108),(1764,30829748465705265861550086),(1765,1099004218327802020),(1766,1031424932129874068),(1767,4612122903329531928601),(1768,8744783630414852522182),(1769,423386197419933718),(1770,8301958157414907936913),(1771,127005338443912),(1772,1040435979809603750),(1773,47834460635158),(1774,8818579613909079687364),(1775,1148548762367180998),(1776,224307687710798),(1777,140203236311206),(1778,38386715538020300621275180),(1779,1139514621720789020),(1780,727940178971584252433408524294),(1781,1040457421293019305),(1782,15053115172981817532478),(1783,79171347292193),(1784,83569393803297),(1785,423386197889835033),(1786,1139548161054335150),(1787,959359640101134484),(1788,720660063086346385),(1789,2545920927288229289990),(1790,8302034750497363517593),(1791,391858251249369095),(1792,1468229559052197894),(1793,4685909891719199383574),(1794,140204444647649),(1795,9408852905718818726041),(1796,9334876759545986883717),(1797,815244452427899013),(1798,64684283618913795192324247),(1799,959382181498790021),(1800,563017030409134125),(1801,140203236565207),(1802,1148557009174192318),(1803,140204712976574),(1804,140204712566812),(1805,815248301188522150),(1806,1148524019999703200),(1807,572025879535558743),(1808,110016861820443817507520556),(1809,1031430430090764457),(1810,17114800341),(1811,792728653515522181),(1812,1107989974488637606),(1813,761196308224721044),(1814,896286151345365074),(1815,9408979023550479843517),(1816,999917878961823879),(1817,12839492371139302924316),(1818,123709354016928),(1819,15101239456),(1820,4685909891720273322016),(1821,114905475432480),(1822,1144044063160664238),(1823,1148557008704037036),(1824,139103322087600),(1825,1040449725516685462),(1826,139101979811997),(1827,17114800309),(1828,544996034964398118),(1829,544992186538844167),(1830,544994935452770340),(1831,8486529173794392449040),(1832,55529028624425),(1833,9334921796642577686697),(1834,224306882322510),(1835,31435871794148946349441060),(1836,55528894382085),(1837,3837386660635610390535),(1838,463901001544704022),(1839,423386199433338905),(1840,139102919237789),(1841,139101979844796),(1842,123709554950289),(1843,47833453633555),(1844,15101313184),(1845,33539064520742),(1846,3837386668333064380454),(1847,47832447000584),(1848,77078356151936474907336882),(1849,16980025517),(1850,15101313237),(1851,423386199231766547),(1852,824251651548455047),(1853,9371702663459204046949),(1854,954862087519248519),(1855,255042852133805447216663412740),(1856,17115717215089039464917264092310323204),(1857,4649011904371877331020),(1858,9002970490152968167558),(1859,9408839397120100843670),(1860,47832447107091),(1861,722988418703555085364703068164),(1862,7969961813278951940243),(1863,423386197419933721),(1864,8301994206003068993669),(1865,69826371084375),(1866,869287647956467848),(1867,139644487065687),(1868,139652338819167),(1869,138546988695614),(1870,572017629976780822),(1871,3763487110841554223108),(1872,38386900045993434027507756),(1873,4027015221),(1874,124808865546388),(1875,824255500174696583),(1876,83019436843090),(1877,30829305680793252013326340),(1878,8486529194685113376822),(1879,191870819483724),(1880,37480021200333676290342940),(1881,7896165820435117408342),(1882,222853690697250030531020988462),(1883,1967626491485306608785084436037664),(1884,9076870067982288863382),(1885,8412679160296561352741),(1886,123705863905296),(1887,9335183005420361162902),(1888,130855843766437),(1889,68723436593188),(1890,1475820599486753849348),(1891,17531416839961858464342022),(1892,572017631654699070),(1893,572017632325853246),(1894,14905261978522136944672),(1895,4058752127205888016406),(1896,572013781216305199),(1897,999917878961954963),(1898,139103590547632),(1899,139103590686896),(1900,55528894382121),(1901,96768366002309),(1902,1013428127618572441),(1903,968389931113570457),(1904,3542180232303420735516),(1905,1067459227310989472),(1906,38388006841631757058891829),(1907,26296350424624751068839961),(1908,454896551270432813),(1909,1783478785128718412),(1910,1648378493358686257),(1911,9408695262137929769110),(1912,14295441541),(1913,972894631460651141),(1914,391847256133115929),(1915,9371909829592087273534),(1916,3763541157889266212870),(1917,972865490711109768),(1918,463904850171043881),(1919,222855504085979446974875844612),(1920,4685972946511357853718),(1921,68916630976864702724112537),(1922,7969952794534355206277),(1923,1013428677374386321),(1924,1148555359906750654),(1925,130857387212871),(1926,3210048751038498021398),(1927,549493036447842323),(1928,14647264289761727758386),(1929,7969961830870668173448),(1930,7969961814378463568008),(1931,4685909891719199383577),(1932,215426352397745645625091866628),(1933,572008833883758630),(1934,1139529467410686085),(1935,1107989974220185766),(1936,38387232159450402621153321),(1937,299612623073587295913683378214),(1938,468429893160902701),(1939,1842007985816510510),(1940,29319587423463797267275822),(1941,968388282382753937),(1942,436884902143983641),(1943,37782252628212986168188974),(1945,9076622340864583655447),(1946,161082346160172),(1947,968378385771577497),(1948,1004372540053184550),(1949,69827377856572),(1950,572017632124346423),(1951,314474553005990655442641436716),(1952,11073454133),(1953,7969714099905612619911),(1954,454896551270432809),(1955,17531453733450004876681220),(1956,549493033964593171),(1957,7305793464275506298904),(1958,572024229798355023),(1959,3837377666631099293704),(1960,1139536063003795624),(1961,3837377684775725506565),(1962,15053115173532513001548),(1963,69826370871355),(1964,982961267046021349965711179794),(1965,572025879535263803),(1966,68726724976693),(1967,140203706269759),(1968,13221158997),(1969,15089828503397293301783),(1970,391843405828792327),(1971,30829748429675369062522886),(1972,5354717085704695772701612300091396),(1973,1819524072808636460),(1974,4464575992130507022343),(1975,2576098775363358098427569267326980),(1976,1062975419496824969),(1977,91813382119446),(1978,1013428676703101081),(1979,6678482550991350866070),(1980,2398315442904628437009),(1981,554003234286264358),(1982,14647106637931078631428),(1983,19647332235249081842475045),(1984,468430992672546863),(1985,7969952790685863182469),(1986,972886384317628497),(1987,47831507476487),(1988,98531291680769657035685929),(1989,252566972055261712116812529670),(1990,76776124413251055037677592),(1991,436901396496424985),(1992,140203236565190),(1993,122103906101030099490308114),(1994,906210194384828244073138995238),(1995,572025878461669447),(1996,4575224925327454732316),(1997,572025877991931983),(1998,3689731665791421562884),(1999,123615875158395564832530436),(2000,74961296977442542328152200),(2001,1148557009174192350),(2002,140204712976606),(2003,2089311044680208033113542966165508),(2004,1837537925522219069),(2005,3726634162789846155289),(2006,2765580996633547393457523144715450015994290180),(2007,3763563672035219521540),(2008,137451906965628),(2009,54709649397322185169092636),(2010,37480390189263293207773188),(2011,5131897794849207598323469688242230),(2012,14905252968024146075666),(2013,727940178934492589958258294790),(2014,8194816467083355486296141260275716),(2015,572024230267854903),(2016,626461740068109465145184551058),(2017,22541666271239),(2018,17531416866987303042596868),(2019,3837242545447534395399),(2020,105011884302446),(2021,15053115190025522962517),(2022,172880225806045454004675802411797051547671),(2023,3763586205431351590988),(2024,35737685041193),(2025,136128899329957095056909733520793298763780),(2026,1139536611953852444),(2027,117270416639039205540323372),(2028,68915892976479219582009398),(2029,3689691126247949672454),(2030,68726724984891),(2031,1139541010067259446),(2032,2028476196176672308781893372026902),(2033,37935298846725),(2034,2109618216711164516482955071258630),(2035,450407797197316118),(2036,4685936904520669257750),(2037,9500853508487851755403542096947454462464077398022),(2038,110016824845891426551504937),(2039,6752310062980900307046),(2040,122106193546838133239447581),(2041,29139474325533),(2042,6198651001501764984857),(2043,4095636594411230838790),(2044,855784546662269030),(2046,6198790622437203173461),(2047,1148557005482795158),(2048,5152358505902852886177455826321462),(2049,123709555261636),(2050,76471679218466258032164888),(2051,123708347285657),(2052,314474250221092885632207274012),(2053,68915450218603651066470548),(2054,2576098779594782961546606078746642),(2055,807175292366539983377987420166),(2056,1148541615004565708),(2057,1139511323186667673),(2058,810717210481557556),(2059,30240126869509),(2060,68726725025851),(2061,58336795791047550910775348),(2062,1824012829767278596),(2063,1319609671501783044),(2064,9224187271956723834904),(2067,9335079428125683908662),(2068,2089311044680134223620899460161575),(2069,980481758603432138102689423374),(2070,139104999710772),(2071,2576009637333004807194080471728132),(2072,720660063086346336),(2073,982955827027280926587477884934),(2074,9500764294615695641006561732046626002703617163270),(2076,69825297096763),(2077,3763572686935082721286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14823bad0271121 0x14842938ff50e9e 0x3ecc410474f8176 0x1bec3e68fec8f37) (w 0x149c798c3cd0582 0x69c25582df0a4a 0x124446c84c50072 0x2ee05d874f0a42)) (q (w 0x2f7a290cce51089 0x1484425474f857e 0x3fb67a085ac9f67 0x3fee2f6895d0656) (w 0xf247d988d1118a 0x34a2811c4910956 0x3a6445e4d2989fa 0x15243d2841ea04b))) (q (q (w 0x17ac55683390f96 0x141c7e882e118a6 0x3f1a556c1a70f8e 0x30844234fc7806a) (w 0xc410a4c219076 0x3f1e7e384c9006e 0x2ab605d8aad2045 0xce4481874f0755)) (q (w 0x1d647b587a30a7a 0x12ac7e884350f06 0x1e8e0c4881c8e9f 0x152c2a785510e9d) (w 0x1d3e2488aad0176 0x1dd445a81951121 0xf244258ffb1026 0x1244811854b0956)))) (q (q (q (w 0xb7c6298f308eeb 0x69c7e381a70956 0x3fd4248874f0eea 0x9c12d474f8176) (w 0x1a0c1c88ba6804f 0x6841a182e084b7 0x378416086fa8eeb 0x12ac3e382df079a)) (q (w 0x113c78c4aad834e 0xb7c55683cd0582 0x2ab60d384910956 0x3e74060c1010181) (w 0xb746ff901702aa 0x2822629c491057a 0x10d46298fb50a92 0x124480b84ab0a0e))) (q (q (w 0x37863068f0898a7 0x314e3a78c530175 0x314a78cc54f1ea9 0x34023a7c74f1ca2) (w 0x2bb42e24c538582 0x1e243d581d50aaa 0x3cc63c3875712be 0x17127aac77907a1)) (q (w 0x1dbc2c58fb583aa 0x11547aa874507a2 0x1acc7e986411e62 0xb7c16e81a1066a) (w 0x14c4293853518a6 0x162e24884ab0a0e 0xf443bb87cb1c41 0x68431c82d90f97))))) (q (q (q (q (w 0x1ddc3cc4c539f8e 0xdc2e28e2187a2 0x282432084c908aa 0x314c16e86b31fa6) (w 0x14c429385350b16 0x162e24884ab0a0e 0xd1413290351fd5 0x85410c863d057e)) (q (w 0x69400a82df05c2 0x141c298858b0002 0x2f622c5c4910956 0x1b82629c67f0b1a) (w 0x2fe2798c6830722 0x8d4391876702fe 0x1e243e447678e86 0x1f2632086b70bd2))) (q (q (w 0x162e3a7858b0175 0x162c0d38fc71559 0x162e05d8ff50922 0x3f4c26481011a01) (w 0x141c16e85270a62 0x37fc80b85350956 0x1712556c491057a 0x2ab405d4bf983b2)) (q (w 0x162c728858b0e9e 0x15543d784c88b17 0x39a44084555820a 0x1eac38785548e9f) (w 0x1e0c39b8fbb0eae 0xeb40514555842a 0x15542b985750126 0x86411882330626)))) (q (q (q (w 0x5400c87531f72 0x1dbc1e880030036 0x141c3c187550e9a 0x24e24884ab086a) (w 0x6c00a87351f75 0x2f408286ef0e26 0x113c22a84c90b7e 0x1244255863d0126)) (q (w 0x40743958fbc8127 0x24c00280011f8e 0x3fd424884ab086a 0x3a0a049c58b0176) (w 0x2d1444440a3886a 0x21146728e7319ce 0x132441c884b01ea 0x315a051c0a3089e))) (q (q (w 0x28222aac29702de 0x3dac2d04735886a 0x13241488bdf0b7a 0x4147dd8219042a) (w 0x1cdc001801b002a 0x1e0c3ab870f0e6a 0x3fd405d85510922 0x141c2c580a3086a)) (q (w 0x28e24884ab0176 0xc401b901f1d15 0x2824000844f0992 0x141c39a476f8002) (w 0x25d239ac4910956 0x3d2c41c86410d2e 0x41426483e71fca 0x1cd4001801b002a)))))) (q (q (q (q (q (w 0x1dbc3ab870f0792 0x12442558507086a 0x10d43b780a31096 0x162c04984ab0a0e) (w 0x24e2488ff50176 0x20f42e281d12035 0x20e442580f51f6e 0x113c22a85510992)) (q (w 0x10d43b780a30126 0x2ec24884ab0a0e 0x14847c640938b16 0x152c4258529202a) (w 0x162c05d8ff50126 0x219412d88668127 0x19542d240a390ee 0x1ebe36786408e6b))) (q (q (w 0x232c2c685ed0b49 0x2fe43378521118a 0x2ab6741844f08aa 0x2f7a5dfc101177d) (w 0x5410c8291069a 0x10943ea86fb0036 0x2efc2a8876f0f06 0xf24556837d1e42)) (q (w 0xb143d78bbe869b 0x1af42f688908f5f 0x132262bc66f12ea 0x5410a83ef05ea) (w 0x1ebc32086fb0036 0x1ebe2a884910f32 0x1bec00d80150429 0x1a5c62b4d019d12)))) (q (q (q (w 0x1dec68081d90f5e 0x1dbc3c18757084a 0xd3455685510922 0x10d41e485071072) (w 0xd3642584910956 0x7440ec8c531191 0x315e2fd81ca955b 0x24a745c58b1071)) (q (w 0x2ec2c5834d869a 0xdf45df8c309e97 0x3ede2c685a49863 0x34a27ddc2c30c81) (w 0x3d2a7dec8071346 0x20e27f2c2030d5e 0x152c2c5852918be 0x317e10180bb1fca))) (q (q (w 0x3be27f2c3ef0991 0x1a6c7dd4feb889e 0x406e38688029f77 0x40760c381951055) (w 0x406c811cb391075 0x1df40ec87aea04f 0x407481847af9a02 0x3745718834a063)) (q (w 0x113c26480f52062 0x14c405d85071d06 0x80c2488527203a 0x1d3a818c535107a) (w 0x20444009035831e 0x2ec2a181212062 0x14d4293883d0406 0x40c41018e8aa063))))) (q (q (q (q (w 0x20e2745cc5f1096 0x1dbc3d75027a04e 0x12447e58c250f06 0x2ec2a8854f0b16) (w 0x1ebe29886990406 0x48424884ab204e 0x3a2c2a5883d0b16 0x152c1a682030176)) (q (w 0x80c2c580bb1d16 0x3a2e2278e82869b 0x1c6438750278992 0x3c4439f4719820a) (w 0x2f7a818c3310d66 0xeb434d817f0e46 0xbd417b90310f92 0x1acc710864082ff))) (q (q (w 0x7543a28f5485eb 0x1bbc05e82f50b8a 0x3a0c22784550992 0xbd619f83310ede) (w 0x1d9e14582970ecd 0x3886109901f036d 0xeac710826b1b91 0x1f263e4869b0ece)) (q (w 0x1f242df86350f95 0x1d943b883d08f93 0x8bc14883ab0712 0x1bbc05e87c90462) (w 0x3a0c22784550992 0x4842c582f50ede 0x149c05d85070956 0xd3424885310a6a)))) (q (q (q (w 0xa4438c422f8406 0x1ee410c84c90516 0x149c001801b002a 0x14c4255876f0a6a) (w 0x2ec2c5834d0a0e 0x8c624882030242 0x8c411785511411 0x14c405d85070956)) (q (w 0x1d0a117c2030922 0x1dbc7ce423186f6 0x113c26481010b16 0x141c25587af1d06) (w 0x80c05d85310a4e 0x5fa17ac22f0922 0x8541458291052e 0xbd400d80150432))) (q (q (w 0x113c22a84c917f2 0x141c25587af1d06 0x124429885350a4e 0x48405d834d045e) (w 0x2ab4461417f8406 0x1dbc680422f91a2 0x149472a822f0956 0x3d2c2a4854b0a8a)) (q (w 0x124462f817f0126 0x24e101858b0176 0x395a0bfcf250691 0x2ccc415422fa052) (w 0xbd6408886d111e 0x2db21a6c5071d05 0x84c1c4c26f04d6 0x1d0a38cc69917fa))))))) (q (q (q (q (q (q (w 0x179432082c7045e 0x8be2c4859d0d62 0xf02358c6b117a1 0x20f45e5901b06ba) (w 0x132407a879b1f7a 0x2ec2a1834d089e 0x14d417a84910a62 0x4842c585910a4e)) (q (w 0x8ba17ac0930406 0x5fc26486b70b32 0x162432082c7017a 0x3bb47ad87428edf) (w 0x1c640f482131416 0x1ac432086b70b2a 0x1dbc77c84c9017a 0x1e0c3ea8699000a))) (q (q (w 0x1adc18982c883d3 0x3f1c2ca85990c82 0x1ce43b181e90df6 0xbd42a886991f96) (w 0x14d429884ab079a 0x162c05d84910a0e 0x1b9a0f4c0930406 0x3745cf42f5967e)) (q (w 0x59c41c8803103a 0x84c13583b10edf 0x1e6e1018bdf0e86 0x864031876f014d) (w 0x18c81940a78406 0x29c14582970e7e 0x1e6c381870b010e 0x1adc1958331067e)))) (q (q (q (w 0xf342c8859d0c6a 0x29e694880880c7 0x59c0538ff91071 0x1d9c1d583b306ea) (w 0x1654320869b0d66 0x1ac448480630346 0x132442180f5017a 0x113c225845708aa)) (q (w 0x4842488005069a 0x14c405d85430b16 0x24c0f485270406 0x29e7ee876680c7) (w 0xcc43598f590e7d 0x16542cc828b014e 0xc47e38f4f042e 0x113c26486ef006e))) (q (q (w 0x12441e680631d06 0x24c29881210b16 0x2ec0f485070a4e 0x18e24884ab0406) (w 0x143c1822f1df1 0x1ac479786b6814f 0x1c6405384c9017a 0x2bb47c540a78d32)) (q (w 0x190436a82c7017a 0x29c0d185951ed6 0x15443c186990922 0x2ec28380930a62) (w 0x124425580050406 0x1cf2053c1e900c6 0x166432086b70662 0xf345278fc70b2a))))) (q (q (q (q (w 0x1a643c380a70956 0x124428380630aa2 0x24c298858b0176 0x18e29a820303d2) (w 0x3faa053cde51d05 0x40474484c903b2 0x18c2988491000a 0x7a610180bb0a0e)) (q (w 0x1ac47dd828d2055 0x8be52785930bca 0x9341a480870415 0x1d743a587090d6e) (w 0x8bc2ce8635149e 0x115c22a84c90302 0x1c84612844f0896 0x2ec2488fc7149e))) (q (q (w 0x162c29380630a62 0xf340f482030242 0x18e435b420b8126 0xa7413382f9045f) (w 0x112c22b81d30302 0x309439f808702fe 0x293c38487210eba 0x162c29385310176)) (q (w 0xf340f482030242 0x16547dd85990346 0x124403180930416 0xbfc22780a6810f) (w 0x21c08181d70992 0x14c4248820b0346 0x141c293809300c6 0x124425582030176)))) (q (q (q (w 0x29e1468bc2810f 0x293c2c985e51f76 0x29e52780a682ff 0x5fa043c535010d) (w 0x29a0bfc5991f8e 0x18d435b8331067e 0x9d2053cfc70b3a 0x115c22a81d306f6)) (q (w 0x1bdc612873f17be 0x30c48134181949e 0x16547dd81810206 0xf340bf80a70346) (w 0x18c29881210922 0x141c29380870126 0x12ac0f482030176 0x3e9c7f240638922))) (q (q (w 0x1d0a043c0050202 0xbfc0d18f8904ce 0x3f1c0ed84c90586 0x293c0818dff03ae) (w 0x3bac3c1877d010e 0x21d2043c5490a8a 0x3d4442540a38146 0x80c2c5883d1072)) (q (w 0x29e03180930b22 0x20220bfc0631095 0x150c40d8181985a 0x7a470c8db283d3) (w 0x48442585291072 0x2ec2a580630b16 0xf3404341e98406 0x24c10180bb0922)))))) (q (q (q (q (q (w 0x1244255852503d2 0x20748098c4e810f 0x2d0417441e99f1a 0x484401420b8596) (w 0x60440c424d8406 0x40020c0c8071036 0x132448480f51ffe 0x1644101844f08aa)) (q (w 0x7a42998e82851b 0x5fc41d828d0a0e 0x21c0c080930922 0x162c05d854300c6) (w 0x162c41c82030242 0xf2c25541218406 0x3af44a741819f32 0x60429987830aaa))) (q (q (w 0x24c248824d1086 0x1544283808700c6 0x29c09082030176 0x17fc7af8f2280c7) (w 0x21e2a185cf03b2 0x150c0438fa5108d 0x5fc03180bb109a 0x30c2043c2030126)) (q (w 0x24c1e683cb1dfe 0x2efc05d85510a9e 0x80c053808706fa 0x18e24884ab00c6) (w 0xaf46ff4087906e 0x406c55d88428127 0x29cc67d40a7823e 0x2ee70e829f0556)))) (q (q (q (w 0xf141e383610719 0x2045774121856a 0x6063cf881c82ff 0xf041e382ab0719) (w 0x9360de8dca83d3 0x2dc2146c1bd1b69 0x20e214ec6831336 0x325449742c785de)) (q (w 0x252c1e2434986be 0x7a41b18353071a 0x252a1a6c93d03d3 0x15561e383c10716) (w 0xd4c5b2894b1621 0x19bc105458b8aaa 0x194c16683988417 0x82c33782e90b27))) (q (q (w 0xca470683048417 0x1a0c777823d05a2 0x1a6e61c8de88653 0xf243f7807b1441) (w 0x1c662cc81b48e17 0x200a390c63905b5 0x113c41d874b950e 0x113c3a5475d9d06)) (q (w 0x16ec0f2474b8922 0xcb419b87428ecf 0x1e6e27e8f748edf 0xbd20bfc4fd02fd) (w 0x1b8a17ac6a30d06 0x26a440e47af8bfe 0x20740c287ea8f73 0x149c70c884a8f93))))) (q (q (q (q (w 0x12443ae47cb8a52 0x1d7642585310a0e 0x2074299874b1d05 0x1d74283883b1326) (w 0x10d4255474b8f96 0x1244556ce830ebb 0x2162588c7cb0a0e 0x2aec0434b339c56)) (q (w 0x18c06e8b331577 0x113c6ed80f50f72 0x1d2c3e58b11103a 0x211c4848fb29623) (w 0x24441ab83990cfe 0x2cce0ca884b0cde 0x20f25b8cd1d10a5 0x2ec44b4bc3923e))) (q (q (w 0x2ee0318b711786 0xe6421686511b25 0x160421e83570296 0x1a8c33786bd0d82) (w 0xe7c55d80d11096 0x11544218b330176 0x14cc7418447089e 0x150c58881530a6a)) (q (w 0x2ee3a587cb0a0e 0xeb23a5c2b70455 0x7046c64abb8662 0x1f2c4214b118ce6) (w 0x29b6536900a9667 0x207c06e81891a32 0x2dc616580631ffa 0x36ec0e885c5108d)))) (q (q (q (w 0x11546ed80f50612 0x14c42838e83089e 0x14d45b882cb0d06 0x266c66745c58a86) (w 0x1f2c2e280ba96e3 0x29d44b745c59666 0x26da3e5c3971336 0x30b4425496f83e2)) (q (w 0x20427e813a936f 0x150c2e289b69667 0x14c474140bb8176 0x2a3422785070a4e) (w 0x2ee05d88388b8b 0x25fa4dbc5271085 0xabc11e497f821e 0x50c0604bc38546))) (q (q (w 0x12ac00d8a4f177e 0x124404982bd05be 0x3e3c40141438e3e 0x2f4607f8fe68e3f) (w 0x1c7c4214c319f56 0x3db459388828e3f 0x313e44386a30a42 0x24fc42583731079)) (q (w 0x14847b68c2098bf 0x1ede19687b6992b 0xb0444182dd0b12 0x14841e68a4f164e) (w 0x333e44386a30956 0x293c16087b705b9 0x1ede25583cd0b12 0x21e42a18491199d)))))))) (q (q (q (q (q (q (q (w 0x221c0318851069a 0x14943c38143136e 0x14a438f85491caa 0x150c62780bb0a0e) (w 0x14943c38143136e 0x2ec29485491caa 0x1edc6104c4f8a0e 0x317c42584910a42)) (q (w 0x14943c38143136e 0x152472a85070176 0x150c38f8c4f0a52 0x1e1c0a1884b192a) (w 0x14a42a48e550a4a 0x150c4db85070176 0x141c55645219086 0x1e9c0a187a08e3f))) (q (q (w 0x1244283871f083e 0x1ede0c7883c8287 0x207429085431cd2 0x200c1338ee6955b) (w 0x313e0b383ad0766 0x1d3e2b885430e9d 0x166412587270369 0x18e400d86b70dd2)) (q (w 0x3e45d182dd05c2 0x1d3a62fc06301fa 0xcec6ed8c5f189e 0x141c741844f155a) (w 0x14c429085710176 0x294121834a8e9f 0x1d8c3928183057e 0x1e9c09582df05c2)))) (q (q (q (w 0x107c00a801b0032 0x1c7c255844b08ae 0x15c405d84910e0e 0x79c13a441f8a42) (w 0xe8c19b872f0dea 0x1e7415f85bf074e 0xb84227845708aa 0x14f409582df0f86)) (q (w 0x5400d80011f32 0x12ac20f8707086a 0x18c248874f1006 0x14842b880bb0a0e) (w 0x20f4798883a83cf 0x1c1e425841f8d46 0x1f7c042828f16f9 0x1c740a2815b0492))) (q (q (w 0xb8400d8a4f0e12 0x1c1c19c816b1d46 0x113c26480fd01f2 0x124440184ab1d06) (w 0x14842b885070a86 0x79c29985350176 0x208c0908878810b 0x624412412190a2)) (q (w 0x150c6944145832a 0x148404287a302b7 0x14d42a18706810b 0x16fc61041e7810a) (w 0x212c741844f08aa 0x240c31e85710a86 0x2ec290850703ce 0x21604285330a6a))))) (q (q (q (q (w 0x79e43c81e9110d 0x2184428825b10a5 0x200481a880a8493 0x5140ad425b8ae2) (w 0x150c04285c504b6 0x2ec0428a4b0a42 0x56e3b38640828b 0x14842b881450285)) (q (w 0x6d20a1c0bb010a 0x1ed439386410b2a 0xd0c06086fb0dd2 0x12ac00d833302aa) (w 0x50c29a895305ba 0x2ec0428093057a 0x21628380630922 0x2ee33981c114c9))) (q (q (w 0x2132060c5891bd1 0x3d446c4085810a 0x51649c880a8287 0x124468b8fe30955) (w 0x15dc2248e5482ab 0xaac683415582aa 0xa7c155832884b7 0xd94194c391077e)) (q (w 0x202c40c88010d46 0x38042bb45219012 0x5468b8e810f02 0x131407e81670256) (w 0x341c41945338922 0xb440f48eef1296 0x79c41e8bcb12f6 0x236407a84ab0a66)))) (q (q (q (w 0x3ff424884bf0a42 0x149429485270a32 0x14c7c241e7810a 0x104a290c12b0aee) (w 0x15dc23689ad0792 0x12a434584bf0a06 0x124426283e70ae2 0xf2403f84188a67)) (q (w 0x14cc0bd87e7135a 0x1a2c25f85031ffa 0x13141f385710952 0x14ce04281e70922) (w 0x14cc0aac17902a9 0x12440f388d9098a 0x397c40141e7810a 0x79e04281e70a67))) (q (q (w 0xe4415a8e2f077d 0x208c41985c58d06 0x118c23286dc8e0f 0x11a42b347098806) (w 0x3bba38ecba71526 0x61c1b9471f9336 0x21444298861103e 0x1c7c0c3825a86e7)) (q (w 0x96e44388330722 0x96c0f481870e0d 0x18c1b988d901ea 0x96e2fa87bc83d3) (w 0x20940a187078e3e 0xdcc0f4889710f2 0x50e03185270a52 0x1bec2ca8fa90c81)))))) (q (q (q (q (q (w 0x12ac00d8f9d03d3 0xdce15e89530d8e 0x24f44198f7710ea 0x3d40808103069a) (w 0x14a4293849111b2 0x2140f38143010e 0x1a8c2f986bc8287 0x20f2392c66f069b)) (q (w 0x39640f441438286 0x7a625582df05ba 0x1a0c06e87cb0615 0x2184443883310ea) (w 0x207c809884e8e5f 0x264c41c474f90a2 0xda40dc8a648ecf 0x208c4108b510cde))) (q (q (w 0x3d4397874f0ece 0x207c4c9884e8e5f 0x2043f68c0a8e9f 0x12ac1e483cd149e) (w 0x131401c83e7202a 0x1d3c4c981010922 0x149c294872f1096 0x50c04288d900c6)) (q (w 0x1cbe294881d03ce 0x38ea3a7c5271095 0xf24385841702f6 0x3d425587070102) (w 0x1c1e24884c507ce 0x1c1c1b9c10106e5 0x131446c80390a4e 0x2140a1872f0922)))) (q (q (q (w 0x50e043874f03ce 0x17d411682590d85 0x3d4411871f055e 0x14a40a180810e9e) (w 0x21c0f3808511b2 0xe4293872f06e6 0x21424888d9098a 0x21e40c781208287)) (q (w 0x266a090c15310fe 0x373445a41e7946a 0x2874400437390da 0x71450d87ca8e0f) (w 0xc2c18481f1103a 0x20ec34182cb0e3e 0x236407a8ffd0a6a 0x1c7c490884a8e17))) (q (q (w 0x236407a870b1076 0x14cc41c80851ffa 0xb2c4b7470b810a 0x1d9e06e881c8e5f) (w 0x5fa3cec2891309 0x20dc3d1c4ab0792 0x1c2c03184911086 0x6c7ce470b8286)) (q (w 0x1f9e0a188428f6b 0x3e723f6c9eb1c55 0xb0400d86b70b32 0xb7417084ab0c72) (w 0x7a43da496f8922 0x3ba20f4c4ab05be 0x48441147b5866e 0xb7c3598bc88243))))) (q (q (q (q (w 0x2f2c4bd46b385ba 0x3f4a4c9c0f5107a 0xb7416f86b30036 0xaec4c981208d67) (w 0x18c29a851f0d66 0x21446c84ab0286 0x7a2090c70b0922 0xe407c89930576)) (q (w 0xd8c19441438922 0x50c40588190d46 0x3d425f883b0e3e 0x3ff404288d90242) (w 0x21424884c50e16 0x25ba090c0850a66 0x211a0a1c0390676 0x17fc0e881f30b82))) (q (q (w 0x1a0c4cd8ce1061a 0x7a42fa863d0576 0x3ff4425881d0f7a 0x13140a1803901ea) (w 0x20ec46c80f90922 0x21438581211006 0xea41ba897a8287 0x1c043a18065051e)) (q (w 0x3f6c37686f70ec2 0xafc170812b0036 0x240c19c816b0576 0x200c07c883b0286) (w 0x3d403184ab086a 0x236424884c50072 0x14cc042870b0242 0xb4c6dd4085810a)))) (q (q (q (w 0x1834157862a8243 0x7a624887a28287 0x20da1d4c3391bf5 0x1f9c042806303d2) (w 0x14d441a4085909a 0x36ec32e89628d67 0x15545a78b648e17 0x1ef61658dba8f47)) (q (w 0x1f9e40590051031 0x19741668a690ba1 0x19bc62282e91106 0x6e41e68e811096) (w 0x350c17288fd1fb2 0x20924b7c4911886 0x25bc43c8897132e 0x1bc20c47e78fce))) (q (q (w 0x23544b7c0d5001e 0x3ec246ac3c91046 0x310c46a82cb02b2 0x235646c80f5010a) (w 0x225c4128a2712dd 0x1f9c1e488d510f2 0x1a2c25f85710a06 0x283c01c83e70952)) (q (w 0x10d4293854b11b2 0x124429485190956 0x14cc41c8087010a 0x37623f3c0850a96) (w 0x345c7e548d583e6 0x1f9c0c0902292df 0x30c440149978a6a 0x20e441e8063132e))))))) (q (q (q (q (q (q (w 0x286e475883a932f 0x59c80d884b188a 0x2d3e6c18818955b 0xbbe55682ef1095) (w 0x3f040618ebf12e9 0x286c3cf84a91ca6 0x1e7e0b3901b1096 0x1e7c59c8d83110d)) (q (w 0x21c3f3899705de 0xbbc3cf8b4f1862 0x21c3f3899700c6 0x1e7e0318c3085df) (w 0xbbe41c82ef1079 0xbf4367838302b5 0x16dc3cc415b85f6 0x3f7418b86b10c82))) (q (q (w 0xc5e34c86d32072 0x29e042854b014d 0x1c34358cd831095 0x29a3ccc0850a96) (w 0x8b2053c5350ece 0x1d9e0e08e231296 0xbbc04380a70f31 0x24f2053c839107a)) (q (w 0x1e66177870d0a52 0x3ddc419866f11c1 0x236429480f51886 0xef23f3c0850a4e) (w 0x2542470c2e50442 0x4e4470835d0a6a 0x23641ba80f5026a 0x1e643f3808511ae)))) (q (q (q (w 0x1ac404382ef014e 0x210a358c0870f32 0x13f409e47e78fce 0x236407a800f00d6) (w 0x1ac11147e78fce 0x3843f348e183da 0x21c3cc86b101a2 0x20e441e80a705de)) (q (w 0x79439c8bb0814f 0x16f4137803b05df 0x12442648e9d05fe 0x18c042837d0aa2) (w 0x16f413782ee8d63 0xdf436c8f1b08a2 0x1244262803900c6 0x3e7a177c08511b2))) (q (q (w 0x3f840318491079a 0x12447e5854f0f33 0x10923f3c0850a62 0x153c25584350f32) (w 0x200c24880850aa2 0x37a44414799814e 0x7042d585870b1a 0xf241e688810ce6)) (q (w 0x3f2c4b787390956 0x130c04280630922 0x5ac7f1495181fa 0x10d42128f991f3e) (w 0x20244a889978956 0x21c05380630922 0x2142a8854f0a96 0x392c0604aad8f32))))) (q (q (q (q (w 0x2112060c813102a 0x3044b783cd1b9a 0x12442558fcb0e72 0x3734261808500c6) (w 0x2ab43cc80f50f7a 0x265c40140c1810e 0x29c03184910182 0x2142a8854f0a96)) (q (w 0x1ac407f88028183 0x12aa060c0c1014e 0x1d2a3ccc4910fce 0x1fe450e807f03e2) (w 0x16a23f3c3cd105a 0x2ec19586b70bc2 0x4ac0ba87e70382 0x1e644a88d17002a))) (q (q (w 0xf2434c85351006 0x15442a78435084a 0x1e6604284910956 0x200c0b58f630249) (w 0x10942a587991f32 0x12ac2a8854f086a 0x30da3ccc0850922 0x20542df85c30d96)) (q (w 0x7042d585870b1a 0x1bec1e688130ce6 0x1e7c5df84c30206 0x10943cc837d0d62) (w 0x30425583c9086a 0x153c04380a70922 0x3a060c0850aa2 0x1ef442346b180ea)))) (q (q (q (w 0x210c4e78b328d97 0x9e41114799970e 0x5fc421479f9402 0x124425587e78792) (w 0x21c4a8c0850a96 0x9cc30440c18182 0x2ccc1b9887e8c13 0x25be28f8c3486e7)) (q (w 0x212a4cbcb3310fd 0xf344b789970f32 0x124426280f506e6 0x3c941d74373886a) (w 0x1b643018aed1d6e 0x78c5a343af8b12 0x19041d7837f0d9a 0x41418d80bd0b12))) (q (q (w 0x1ccc77c8519086a 0x15dc60584490e22 0xdcc28c8e2b02ce 0x1c6c03184ab086a) (w 0x1244262803901ea 0x21405380c111b2 0x37d20f1c087023e 0x25fc02881590506)) (q (w 0x3c04082cb0cde 0x14a429388231066 0x34407084ab0fce 0x3d404381e301ba) (w 0x30426283e711b2 0x2eda028c0850922 0x2f480641e38b12 0x147c77c85b70c82)))))) (q (q (q (q (q (w 0x1a64659853108a2 0x236424884c50072 0x2664500431b810a 0x179c128437386ea) (w 0x19043a88c2b0f8a 0xe9434e8e930b6e 0x40247cc837f0746 0xfa4401812b02d6)) (q (w 0xf3400d80190d96 0x10d438d8491002a 0xcf47b483188033 0x1c04807853d1d02) (w 0x3dbc37787810f4e 0x1c6c37d86ed1f8a 0x94624884c50072 0x5ac592836b1045))) (q (q (w 0x19cc0e0812b0b56 0x644408809110e 0x3d424884c5010e 0xf3400a83c900a2) (w 0x236418d843504a2 0x18c04280a70182 0x3e44014019935a 0x30402888d90032)) (q (w 0x21e60a86ee8033 0x541e68a550e09 0x5648104251873e 0x236407a88090596) (w 0x3e412880868633 0x1444d680190632 0x236424884c50072 0xbbc04280a70182)))) (q (q (q (w 0x6641c80a70182 0x14624881550989 0x223c45d870d1595 0x29e7b58b6c810f) (w 0x30636a8eed0755 0xeaa0aaca2f1079 0x6c38c425197fa 0xcec35b82e10496)) (q (w 0xc663db8a2e85df 0xbbc29a881d107a 0x21434c8fcb0e5a 0x210c0318019135a) (w 0x4aa18dc0850a96 0x345c00a801b1fe6 0x640318d9b1fce 0x153c21a84250a96))) (q (q (w 0x3e6440180850aa2 0x15442a7854b086a 0xc6c4a889ad010a 0xc6e03188371076) (w 0x1d9418b82ef0709 0x30943ab87830e52 0x9cc34c85310a3e 0x131465984510956)) (q (w 0x21403188d70922 0x1e6a177c31b0032 0xc6c24884c507ce 0x17b43358734862f) (w 0xe8c17043a599ce 0x3f6c7ce812b0036 0x10d42488fcd01f2 0x402440183af8072))))) (q (q (q (q (w 0x2a122f3c571086a 0xe448183a9075e 0x6404285e70d97 0xc6c46c8491098a) (w 0xc6618c88328bcf 0x20f418c81811595 0x5a43f843198ae2 0x3e84029807f0256)) (q (w 0x1a2c25f84a91016 0x124426283e70792 0x4ac0298fa08d9b 0x200c42587a302ce) (w 0x1a2c25f84a90d9a 0x13141f380f50792 0x23642f383190922 0xc5c4d682ef0636))) (q (q (w 0x20641d28812862f 0x3b6c0e782248633 0x1b364ca870a8bcf 0x59c377c577116d) (w 0x1b62380cacb0e16 0x37ea382cf6b15da 0x10d43c18705066e 0x26a44bf87ec8e0b)) (q (w 0x1464415900906ea 0xe41f487048e23 0xe8c0f986ee8e0b 0x18e41ba82dd0606) (w 0x112422886d30db2 0xea438887051df2 0x3d408f84350e36 0x61c56546ef8072)))) (q (q (q (w 0x224c464882f0e23 0x27a441947198e16 0x59c7158acb0052 0x3a9c20b846d0aee) (w 0x3e6404082b5045a 0x22ec80e8aca8e5b 0xfa441e872d0a32 0xf9c21a83c90e32)) (q (w 0x1c6429480868e33 0x236426286ef01ea 0xc6c00c80850922 0x21e18b89ad05de) (w 0x10d440883af2011 0x1b641d18dfa875f 0x3be422484510aee 0x146402886ef8e0a))) (q (q (w 0x10d438d86cb075e 0x236424884c50072 0x2324224870080a3 0xebe1f38ef91126) (w 0x3e840bb807f0fe1 0x12fc254880b0a42 0x13141f383c90d16 0x59c71d46cb8922)) (q (w 0x353c56585ed1ba2 0xe12380c8191002 0x18f415f8a851f02 0x1c04740801b05be) (w 0xebc1f48e550ed6 0x1b2c01c80f50e16 0xf9c42185190a52 0x14446c8491098a))))))))) (q (q (q (q (q (q (q (q (w 0x12fc281808505de 0x21c18b84a90d16 0x6418d89ad086a 0x1c6c37740519076) (w 0x21e01c8519086a 0x12ac1d48d9f103d 0xe47fe8ff50032 0xc6c46c8491098a)) (q (w 0x253a177c05100c6 0xbbc4298317832a 0xbbe03180511ffa 0xea616e82470369) (w 0x2184043871110a5 0x3fd40428527135a 0x236426288511ffa 0x2164294881f0636))) (q (q (w 0x14400c849105de 0x16ec1f7405180c6 0x1cdc367877f0c82 0x130c0ad82fd05f6) (w 0x6c4ff40878aa2 0x40425582df086a 0x153c2a880870992 0x124404982bd00c6)) (q (w 0x18e0288019010a 0x293c39f83831bd9 0x40e400d82470df6 0x12ac21a8dfb05be) (w 0x18c51488d90202 0x124404982bd023e 0x660288019010a 0x14400c80630a65)))) (q (q (q (w 0x1460c78a2e8033 0x155457c829f15c1 0x62427f813880c7 0x88c12a899a810b) (w 0x2122043c683060a 0x281c5a540938032 0x18a0adc2cb14fa 0xb8c3cf4063831e)) (q (w 0x2408780f085df 0x280456140f18186 0x6f4379431b85d2 0x14ce03f874a875f) (w 0x1732365c54b11b1 0x7b411546ef8c22 0x17ec11e47018546 0x1bce379823c8e0b))) (q (q (w 0x1c2e040897d0f35 0xf9423184290add 0x5fc3cd84870af6 0x5fc39283e48e23) (w 0xb9c59286f28e33 0x8a411682771402 0x492173c1c10102 0x29d417246f382d6)) (q (w 0x13c100472d81ba 0x167c2c488468e6f 0x1d4628086948e97 0x3212365c0ff0d95) (w 0x250a3b5cdd7081a 0x1e6617482e5059a 0x5e4475479f94ea 0x235a3f3c8bd0f47))))) (q (q (q (q (w 0x198c4cf47ed8a96 0x20841b288669287 0x2c0c77d800e92a3 0x25f613786d492df) (w 0x36fa4bfc18d1a79 0x18647d14995969a 0x18541518b2e932f 0x17bc1ea85a89353)) (q (w 0x28762c68a7893ff 0x1854115827d0dc5 0x82c1ab8a011786 0xd8430a8a568417) (w 0xdfc128436195c2 0x28a61f384c484a3 0x106420e845d0805 0x29562ff856c945f))) (q (q (w 0x23da556cd170849 0x6c5d14af986fa 0x2ce6575800e9667 0x257a5a7c2770401) (w 0x12aa5d8c5310a3e 0x9ac5f945958b2a 0x2efe77a8bb785fa 0x2be25e4c47f0c65)) (q (w 0x37446924bf381fe 0x14c1f384169817 0x30863a88802982b 0x30d60c38ae1078d) (w 0x2f1261bcaf11085 0x1b1c17d88eb0656 0x39fa5e2c2bd01fe 0xf9c52a4c4387d6)))) (q (q (q (w 0x3e7400d84aa94ab 0x2b544744c4f85be 0x282256acdd905a2 0x12ac0018c5f8a4a) (w 0xcdc0da4c95989e 0x317a667c2dd05be 0x3cd40da4c5f8002 0x340637b8f6a99f7)) (q (w 0x124425583cd187d 0x341e14783b0987f 0x2bf2290c3e70a41 0x8f268cc8b9121a) (w 0x34f63618d1d8bea 0x29e2118c3770461 0x350e3358ce70caa 0x4aa6c1c05b1a2d))) (q (q (w 0x1bbc11e4d8d80b6 0x36ce00982e09b37 0x2f526dac2bd1205 0x2b441df4dcb848e) (w 0xca26e8c2b50bea 0x374436143298d46 0x37ee346883a9bdb 0x23aa706c3590d81)) (q (w 0x37ec72f8e1d8aea 0x38860d2902e9bf7 0xf1c1e082791305 0x395e32a8b1c9c47) (w 0x1a8c36f8469174d 0x29660bb8a589cd3 0xc2273fc1771801 0x81c0934e818186)))))) (q (q (q (q (q (w 0x3fc15e82fd12a6 0x2b963318ae49d6f 0x343a773c32b05c1 0x1f82774c30514a2) (w 0xd7c41c4eef8eea 0x3c8e3318d529dff 0xdb4797c61519c1 0x26ac3e3436d86b2)) (q (w 0x183c2b649ab85c2 0x3d2e1f284169e6b 0x12aa7aace5f1075 0x8244a94f598b2e) (w 0x30dc6fd8c209eb7 0x3d7e0b388ea9bf7 0x21227b1c60f0c61 0x37ec0494f699bf6))) (q (q (w 0x169462b85aa9bf7 0x301c3154c578cd6 0x3db65ac860d1c2e 0x3dbe1ee81c90b55) (w 0x2c7431586a518f1 0x190c32385ca98f3 0x59c1e186c10c46 0x1b4c2bb83750d2e)) (q (w 0x3be422884491d92 0xe429285190d86 0x152c50788d907ce 0x36942164ec98922) (w 0x16943528bad07aa 0x20b430889b49b4b 0xd9440f85dd16ca 0x21642ee88b49eeb)))) (q (q (q (w 0x18ac24385ed1eef 0x177441b4f858c62 0x2eb46408f89908a 0x6544ae8f769f17) (w 0x19ac53c4f77878e 0x3b247c58f7694f3 0x3dde6fd8f691006 0x18447ba85291f09)) (q (w 0x3ddc1a98b65175a 0x406a7bbcf691bf6 0x3e2e15a83c71d92 0x3b6c31585ed039d) (w 0x2d945348611044a 0xad47c5836306a6 0x252c1154f8d85ae 0x3e367c68f769f1f))) (q (q (w 0x2c7464086551b49 0x22da6d2c5ed0cd6 0x2eb44178d250a52 0x17b46d2835306ca) (w 0x211a7ccc85d175e 0x39ec4624f8d9f1a 0x3e7e6d28f6d1cf7 0x177431585ed1189)) (q (w 0x3db45b288630c22 0x38527d0c353175a 0x3e847cf4e158c36 0x3e8e7b6884c9f43) (w 0x25c27d2c61b0b99 0x2c741a98b65175a 0x25c63518baf0bda 0x3e367c68fa3108d))))) (q (q (q (q (w 0x28727c5cf8b1eed 0x3e3a50ec6730382 0xd7c53488070102 0x3ddc7c5836306a6) (w 0x21727bbc8471f1a 0x3e844b8c8cb12e2 0x232c1a488709f17 0x3e347bb8f8b1f46)) (q (w 0x1eca6fdcf691bf6 0x216a7bbcad10216 0x36944224f8d9b4a 0x3da400c85d71f43) (w 0xa043154fa39bf6 0x2045b285ed1f1e 0xd4c40f882d1296 0x3b5c42c4fa786ca))) (q (q (w 0x17b445a4fa990b6 0x3e3c1408b2f0c56 0x2eb42948fa90102 0x200c7d3835316ca) (w 0x642eb85db1f46 0x38526fdcdfb1ed2 0x38565b28363071a 0x3e727c7ce5315a1)) (q (w 0x36944404fa38582 0x642ee8fa09f4f 0x20bc5d68f749f57 0x3e127bac36506a6) (w 0x80c7cc8bad0c22 0x3dd400c85db0a52 0x176c7d5835316ca 0x220a7bac0190406)))) (q (q (q (w 0x647648f991ba2 0x3e346e88fa69d93 0x1b0c00c8ec90bae 0x20da46cc8d901fe) (w 0x34944214ec99eea 0x3e1615a883b1ba2 0x3dd446c8ec91cbe 0x3b2607f883a91b3)) (q (w 0x3e347cf85d712e1 0x21c47b6887692e3 0x22247b688829f33 0x397c5e583be9f3f) (w 0x36944624fa7856a 0x647d389709f57 0x26b246ccf7511b2 0x20e400c89530b2e))) (q (q (w 0x3e9c7c288369f4f 0x3e1646c854b1eea 0x3d7e41b8f5f1299 0xad441d8f8f077d) (w 0x3e847c28f5f106e 0x2f141244f5f9eea 0x3dd43578863109e 0x3da47af88d90a86)) (q (w 0x3dd461842499bf6 0x40925e2cf691bf6 0x3e7c1948dd11a4a 0x12fc2eb8bc5056a) (w 0x3d7c46c8019023e 0x3e841248dfb1ed2 0x8f435389748493 0x121c59789c30c22))))))) (q (q (q (q (q (q (w 0xd244658e97117a 0x642eb8971056a 0x3e341a48faa8653 0x23647af82490652) (w 0x9266fd8f691eea 0xb82194c611165d 0x6441c89ad0b2e 0x179e0f585e68693)) (q (w 0x207c2948bad1f51 0x25c62f3888091b3 0x25c44d683c90749 0x3b5c4214bc59cbe) (w 0x2f142a58c3112e2 0x2d941a488d91296 0xd941a983630656 0x3e621a4cf7506be))) (q (q (w 0x1b1c7cf48d98bae 0x3e2c4a585e711b2 0x236600c85910bae 0x208429489a910d9) (w 0x2d94363884f10ee 0x21b6195835f06ca 0x26a64318f2f10a1 0x20d476b85291179)) (q (w 0x25c42f6862b0c2a 0x236443689a91296 0xd8c1958f7516ca 0xd241af836506a6) (w 0x9266fd8f690492 0x2eb21a4c2631ddd 0x2b441df886d9902 0x398c63c48d9838e)))) (q (q (q (w 0x29742d2825904a6 0x25c62f6858d0b4e 0x176c44888930cd6 0x20f24d4c2030bba) (w 0xfcc79a42498492 0x50e2fa8142978b 0x19fc11e8a691f49 0x28461ea8a1094d3)) (q (w 0x212263cc4751ec5 0x2f8c69e4a819502 0x34f636086550d4e 0x37ee2fa82550c55) (w 0x145a731c6871d71 0x19243228eb98292 0x34fe3078d3e9e5f 0x18aa79ac6631091))) (q (q (w 0x3cd45404f5f84ee 0x3cd623a842c9503 0x3bf261ec5d91879 0xa047af4f6386fa) (w 0x3dd628089ba9ebf 0x169a7c2c2530c65 0x1b127c5ca5d04a6 0x74452a4f8d8d4a)) (q (w 0x1b4c1bc8aec9f33 0x2f8c11e4f9f8dae 0x2f7a7d2c6550d4e 0xd627d3c23d061e) (w 0x15da7d4cce10c36 0x1bdc3b74fab88de 0x1c1635387049f63 0x317e64a8c5f0955))))) (q (q (q (q (w 0x325635e865514b9 0x4f27ddc0590251 0x2c0e5818fbd939e 0x1b0a7e3c2bf12bd) (w 0x1c161ac86c10e0a 0x15fa579c61b15e5 0x144c0a84fcba022 0x2b662728ad882a3)) (q (w 0x2e0a743c5631d0d 0x1a1462c4b838596 0x2ad62718ab498b3 0x3c7259ec2cb1679) (w 0x54c49f4f1d89be 0x28662ec8a18927f 0x3dba789c4e31e25 0x1a1c5f14f6f8ce6))) (q (q (w 0x2ece1228bb297c7 0x1b9a348c5db0d21 0x1a1464b46e78d06 0x1c163358704992f) (w 0x164a742c6751d09 0x8dc17a45938596 0x356e76b8d5a85eb 0x562736c1df1cd9)) (q (w 0xbc44c941598cb2 0x1c4627e87109327 0x3f36337836b12cd 0x264a7e9c0351fb5) (w 0xd941b049938d92 0x3f661ea842c86c3 0x20ba7edc27b0479 0x34727eec8b70a52)))) (q (q (q (w 0x347636086c30d4e 0x185c3184fe186b2 0x263c6494fe388ea 0x37743144c938d82) (w 0x2b9633e8ae49bbb 0x3f9632686590619 0x1b127f3c6550d89 0x106a39ac3c90e6a)) (q (w 0x26540bf4ff380da 0x69416f47198e32 0x3f2e6978fca9feb 0x1c4245cc8b91a32) (w 0x1c624cac17f132a 0x2a6c20b471985ce 0x3fe60b980909a33 0x2b9a7fec053082d))) (q (q (w 0x2e727ffc66f06ae 0x7ac1154b9d832a 0x30741ab8a011786 0x28043cc50018cde) (w 0x1c6638c89948f33 0x3da44cacf890031 0x216c2eb885ca00b 0x1cd44d65009975e)) (q (w 0x21642ed88b68e6b 0x20142ed8814a017 0x283c0bc8520a01b 0x248471f45218a96) (w 0x218c2ed88ca9c7f 0x1b641d18a6ea01f 0x112422885770da6 0x29be248854b141e)))))) (q (q (q (q (q (w 0x124426380392075 0x152c5078a6f202b 0x3e6436c501d8922 0x40862a58a0f1e36) (w 0x17b42c68f610b49 0x19ac36250238cd6 0x1b4c31c8c5ea04b 0x283c53785b31d26)) (q (w 0x29be00c84910a96 0x19ac417836b0e69 0x377a62fc5290bda 0x4082514c5431452) (w 0x408c802502786fa 0x408c672900ea047 0x40a68028f690032 0x6422885b32029))) (q (q (w 0x193c32e8306a02b 0x297412c8b1ca057 0x19ac0ac902b0b4e 0x176c42841598bda) (w 0xdd40ac837d1106 0x283c80290150db2 0x402c2a584c701ea 0x92481480192046)) (q (w 0x1cd20accf690922 0x1694327815b05c6 0x40142f6866b0526 0x152c26380f50d92) (w 0x40a400c90232016 0x3d840ac8f690922 0x16cc79e885082b7 0x5640ad8c5f0bb6)))) (q (q (q (w 0x408c805854b141e 0x92400c84912052 0x29720acd0051ed2 0x56e2c68d0b04b2) (w 0x19741ba8d0f1075 0x9ec1d58d910c9e 0x3b5c31482891f16 0x17b4335815b090e)) (q (w 0x361476b4c5f8656 0x257462f8a01090e 0x40142f681592052 0x50c4cd41598492) (w 0x28cc53441439c2e 0x28a45934a339786 0x124442686a30c1a 0xf9c6428df49453))) (q (q (w 0x2c9c2a18a69898a 0x1954323884d1c2e 0x5642488a290c9e 0x23142eb88ca9453) (w 0x21bc2eb887098bf 0x334666880189b0b 0x28a67b48a29108a 0x3c6249dc93b116d)) (q (w 0x3eb46ed84c51a2e 0x26b41e48435079a 0x3c6634584910952 0x17fc18683750db1) (w 0x3d42e8856d0cba 0x1a1c50784c707ce 0x40744214f3d8a96 0x92451488390b62))))) (q (q (q (q (w 0x13142a1857a9f17 0x200c27e879b07ce 0x15c424884871e32 0x28a40ac86af1e33) (w 0x3e2c2d88f690492 0x29bc45a4f8b908a 0x3e2c6c28cd1117e 0x3da41248a290032)) (q (w 0x1abc2eb8f1894df 0x3da412481590032 0x28a65148a6f108a 0xa4a537c9cf0d99) (w 0xcac1e482e1033e 0x19ac24887350956 0x16cc26247358bda 0x20e439a8a2899a3))) (q (q (w 0xbc470489d28e6b 0x274c092881a93a7 0x22f429987ff02f6 0x1ef40f9814301ea) (w 0x11a4287842c9453 0x2484616872519c2 0x1c962c78c5f1ce2 0x28a633782cb1452)) (q (w 0x3766eb80dd0f3d 0x206c2948081106a 0x80c45e88891862 0x5642488a688f3f) (w 0x19fc70b87350cde 0x1e7c3518b270a86 0x56439a8a290cde 0x1e7e7b480190492)))) (q (q (q (w 0x375a3ccc66f0f31 0x2072514c7990102 0x29a635185291302 0x30b640985d71029) (w 0x1e7c62f8a691275 0x1e7e39a8f690032 0x5640f984911e79 0x33860ba812494d3)) (q (w 0x33844088e09139d 0x1e7c53485330fee 0x1ef407a81f30492 0x2022534c73502b2) (w 0x26b481383c90a42 0x124425484bf0a06 0x20406e45038d16 0x14a424890271046))) (q (q (w 0x260c4df40dd8a06 0x1e6407080d1001e 0x20440408dd71402 0x80c06e887f1862) (w 0x1e7c39a866f02b2 0x3765348f690492 0x15dc7e98449187d 0x3e4292812b141e)) (q (w 0x12440bc89ad024a 0x175c41645038a96 0x140c61690131fba 0x6449d82490a52) (w 0x3743cf87351ed2 0x283c2da88468a43 0x1484756837d1e36 0x1e7c06e893b0a96)))))))) (q (q (q (q (q (q (w 0x3da412480190922 0x7047b0829281bb 0x37639a815901ba 0x3d42998ce10ffd) (w 0x50c3de81f31036 0x148639a81590492 0x1c96165866f0e49 0x3da400c87350a42)) (q (w 0x1c940a187bd13a6 0x1cd40ac8f690032 0x32145cc8df48a43 0x1a1c3378ddb07ce) (w 0x37641ba87bd01ea 0x56439a81f30596 0x2f4c11e47258a42 0x723cfc66f1402))) (q (q (w 0x3afc24682831302 0x5d407a8e4f0606 0x14c095812702ce 0x7ac1518e410456) (w 0x1c946168e730f3e 0x56439a80dd0032 0x1c4200ecf690492 0x1484364801d1c12)) (q (w 0x1cd40ac84a9097e 0xa8c194401d81ba 0x564124ce730f3e 0x30c2141c0dd0e6a) (w 0x7475681590406 0x3da400c8283185a 0xa0c27e87188507 0x56425484bf003a)))) (q (q (q (w 0x350a00ec0dd0e6a 0x56439a801d0382 0x195432386c0803b 0x266c6fd891081bb) (w 0x26aa0acce170c1a 0xb0416f4283834e 0x148607c81248653 0x1f7a388c0fd0249)) (q (w 0x1c663b082e10362 0x1e0c70085090989 0x3f426347258efe 0x14263c187250a12) (w 0x315c39ac0290969 0x16341ec89ef09e2 0x35c25089869303 0x26fe70a89109357))) (q (q (w 0x2d94534c6110c61 0xf8c39a8aa09733 0xf0c152898287c7 0x2f4e00e883e854b) (w 0x30fe1d9820f05c1 0xcac62bc6871a79 0x4ac5e9866d187e 0x24444444ce19072)) (q (w 0x2f7c3b783b106fe 0x3e437b832b065a 0x4ac092805f187e 0x219443d866d1f0e) (w 0x23e2670c01d19c2 0x298e33686a314c6 0x2492670cce1106d 0x34f2492c5b10d5e))))) (q (q (q (q (w 0x1fac33682b91732 0x11b4343801d107e 0x39fc492854b0aee 0x213470a89bc924b) (w 0x249441e4b99907e 0x2d92492c83719c2 0xd26195875f0692 0x1b02492c9251075)) (q (w 0x152c1b282a51446 0x2e643f5881d0cda 0x59c00e80b7107e 0x2de492816d02ee) (w 0xeb416e83751549 0x249615d830c854b 0x2492511c4511d3d 0x2d9416e8ad103ee))) (q (q (w 0x2a96343832b06c6 0x299a05bc0b71005 0x195c32c83090bea 0x1a1c06e86c10d86) (w 0x20f461f832b14cf 0x3d400e883f0cda 0x20ec41c88370256 0x17743e34b99824a)) (q (w 0x299e3368a66987f 0xdd41d5828b0fbd 0xb8415d81a5060e 0x3f44533832b05ba) (w 0x25c44484a678d0e 0x19b453389a90506 0x3d400e8f87107e 0x39924d4c8391502)))) (q (q (q (w 0x210c3f58a6789e2 0x2e640b380b717a6 0x26a64d4812700c2 0xb044798faf0991) (w 0x26a441b4ce18c7e 0x5d453387ee9353 0x26a443d887f10f2 0x7405b8b9902ce)) (q (w 0x2e6607784b69353 0x1a9424f8aa91a5a 0x7dc7f24d3d8cda 0x375e1e186c11306) (w 0x375a05bc0b71085 0x30fc4224dd7954a 0x8f436185e10bf6 0x375c1c7838b16ca))) (q (q (w 0x1fe22fdc66d01ea 0xb7c0d38a671302 0x49c030805f19c2 0x20e47c385b10bf6) (w 0x1843f545fb906e 0x65c4c0c12b106e 0x2dc2fd8ce182ce 0x2de4d48a8117a6)) (q (w 0x286a1a4c39f0691 0x19b41a48e2302ce 0x2144432887b1f0e 0x2de00e89a9016e) (w 0xb840d389711025 0x20343368c568693 0x19b41a445fb803a 0x2014403801d101a)))))) (q (q (q (q (q (w 0xcac2fd4349816e 0x2de05b88090692 0x89476d825d039d 0x17ee13c823c8693) (w 0x2b4435f825d0449 0x36ec18186590772 0xeb24b8c58b03e6 0x26a60b586f31e66)) (q (w 0xecc09582891985 0x2a040bc88429503 0x330e0f982e1033e 0x223c44c89f51e79) (w 0x330c41c49f590ce 0x50c62b832b13ea 0x3d0454049f583e6 0xce455189a89503))) (q (q (w 0x16340e18aa09353 0x15b44748a8a9543 0x237436983750bfe 0x1a1c2a58f3d0c6e) (w 0x27d64fa80b691d3 0x27d4545c66d107d 0xa141cd49f5803a 0x3743538fe50b9a)) (q (w 0x315e0f986870d82 0x49407a8a810656 0x102c2c04a8183e6 0xf9c26585430afe) (w 0x315c06e80f512c6 0x1604312856c92c7 0x14c2a183e7044e 0x18fc09388f30992)))) (q (q (q (w 0x1c645c78844844f 0xe6c1d58bfd050a 0xc341ba831d109a 0x67c11380f501fa) (w 0xb7417082bb0c72 0x1a1c0f989630656 0x3ea2113ca8102ce 0x1a8c35e881d04be)) (q (w 0x1a1c4d482271222 0x2dc41e883903e6 0x89e00e8a8b13ea 0x1c62312c76f0e31) (w 0x31524b1c37f0746 0x6b43ef49f5865e 0x192c4b841ad85c2 0x49407a8dbb154a))) (q (q (w 0x89c41c858b02ce 0x542cf40b7816e 0x200c05b883a844f 0x175432e8dd8816f) (w 0x23741f385ff06ea 0x1a1c26384cb125a 0x17fc7858bce8b3f 0x3fc7b980ff1d3a)) (q (w 0x91c1888f668c97 0x39bc363826b1eca 0xaf44a98ef505fa 0x3e64496497181fe) (w 0x2a965218dd31503 0xaf44a987a912e1 0x16c4737883901fe 0x9041d940b7816e))))) (q (q (q (q (w 0x2a923d4c33705c2 0x200a552c54b01fe 0x237481040b7816e 0xec2654c558a96) (w 0x383262bc10305fa 0x1edc4124cc38cda 0xf7e1ef842c8f6f 0x23a26ddc1f71fc1)) (q (w 0x5e41d64dd783e6 0x38060c78e229bf7 0x132c49680591445 0x3f47dd4a238252) (w 0x114424b8c029c13 0x132c52c84c7125a 0xd947004a598a96 0xeb41bc8bde9c03))) (q (q (w 0xdb44c74e158766 0x39c677a883a9c47 0x153c74fc497098d 0x74452a8a0e9d7f) (w 0x152c4f388dd0db2 0x74c50a4edb86fa 0x2c142624f0b8706 0x4860858120960b)) (q (w 0x1b6278ccef1001d 0x2b2a582c8dd160a 0x28dc7a24f33832a 0x3cf63358d0a946f) (w 0xf141e3827d16c9 0x3dce06984b69ecb 0xefc31985f515a1 0x19443298f029f17)))) (q (q (q (w 0x19b424f84b28ca7 0x3e6615e8e5c9e07 0x301e49a8c07077d 0xad4603832b0d8d) (w 0x39444224c078cda 0x1b1c1958b1d1f53 0x20f43518c07106e 0x20ec3418cf2980f)) (q (w 0x33ce364866d1796 0x39324dac9b51d59 0x301c6794fad834e 0x34b44e7871e980f) (w 0x33ce336849f14c6 0x2742603cc071079 0x17b40ad4faf8102 0x3eee31d84c482b7))) (w 0x3f763ff847b0c5d 0x24427f2cda30859 0x802c66d1dfe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8412530502476195242009),(12,66527433515093),(14,16979255381),(19,98967322140813),(40,123708011634845),(49,1013416031312748701),(66,9187491944945446731924),(67,631406548532830796058300022920),(71,7564011842069356322970),(72,571992890830938144),(73,136346421878869),(74,788210208870621316),(75,76471494881629913486237764),(78,13825794191),(81,67102024384000181699788852),(83,14905541237436853002284),(91,1139537711398584407),(93,1031427681043259561),(96,906210496653136089734894305340),(98,108312298430598),(110,16980402364),(120,7822243731756700311687),(142,959372835650085017),(144,1040432130579177619),(160,9261373529272213880982),(161,1148557008704037033),(162,5608377720134768689176),(163,1126021967331434643),(168,122608030015634),(170,100616052645952),(172,1148557009576845495),(173,76473561142190686250369192),(190,9076838540037124972679),(191,123708212846745),(192,106113677393948),(197,7121298999746992775313),(214,3726512548007116849156),(217,722988418740655753939327975428),(226,99517413433477),(237,4464575992130506661895),(241,468430992874053709),(243,1148548760823390391),(244,1013402835159277653),(261,631425892784853724866494496904),(275,3837377684772436910085),(279,68726724984883),(280,1819489987813892140),(282,220455974060076),(285,1135011022027219100),(292,1139537714418720937),(294,1099004218327802025),(296,572024227247915055),(301,9408978988914521120918),(310,30239925592079),(312,118761551667348),(321,1139467887107809321),(326,125907236135081),(329,139103590449316),(334,140202632208556),(338,74355690090206354200764448),(344,1139534413736370321),(355,1139516819335446580),(356,15089697890763104739346),(370,103366241058964),(371,1139536611954204825),(375,626455393059973521956687487112),(378,9408979010355669123247),(385,104465886920854),(389,1107989974220185750),(395,15101075609),(396,882789098170646552),(397,604172774658078561908974387348),(404,3557064723),(420,8744783610621226983590),(422,140204713083085),(428,139100905914525),(432,9408866404422468894877),(438,1148557005885464733),(440,9408969986663605567636),(441,76471531784143406464417855),(452,69827377356839),(454,140200686117036),(460,77078356160941473930887350),(466,16980418756),(468,88255274419400942389862404),(471,1139536614974136489),(491,972891882479747205),(495,1031444175731146949),(497,1031448573979041925),(511,8191327264457945718919),(515,9002970490152968298644),(527,1148557008099082294),(530,224306412503116),(535,572024229395554366),(536,53332622811168),(537,220698924347031577),(541,1139529467276435661),(553,38387453479846891496267846),(557,15369691349),(563,1035945575395221638),(589,14757823148216879308818),(602,118761551593620),(606,9408979012007151444116),(614,17114800359),(618,999917878962077846),(621,123709488226454),(627,136905574064343),(641,4685909891720541642777),(644,1002762262897937939272678604825),(646,292766964148019217),(656,47830903496723),(665,11342758033),(675,1783495277937418316),(682,869298094457823392),(683,1148544913472413864),(692,139653010940118),(694,130857387475110),(705,1013431976445812881),(709,1139516820879122592),(713,9408979010356273127603),(714,454917993894920229),(719,69822218338743175975985174),(720,69826370846779),(724,129757741613220),(726,1139540463466348708),(727,21103522817663573781386730943262277636),(738,1148557006153900201),(740,131404995559591),(743,495452590638030889),(745,1040456870329131143),(755,68915524037109542349537449),(765,105015844151468),(772,1648378493358686271),(786,14905424110857367175174),(805,8522967767039405907993),(809,9113718510237695410329),(820,1121520014555783321),(828,9002984003701568995476),(829,16711983319),(838,16980582583),(840,4464575966839121977352),(841,562985690770677785),(842,2040024),(845,727940178971584252433408524311),(848,9408695262138332397718),(856,761192459464155270),(857,1144000075715813461),(865,16980476092),(867,4026982453),(869,4685909891720541560857),(870,1040432130579153028),(881,140203706269886),(882,125355601207437),(883,9408965508355497320620),(884,213856219611140),(885,14351814601070975533060),(886,216055242866692),(887,1108012517094187174),(888,1787951593732325385),(889,35736074264598),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,959366236768223379),(896,96218609942663),(897,3318025),(898,139103590269085),(899,6678405983748827086872),(900,77078245480481431196590214),(901,1013402835898015879),(902,106113677860960),(904,47830903496711),(906,139104663568468),(907,3350807),(908,3726535069854014488582),(909,69825297129531),(910,77078356160942575187574974),(911,1148518521837527190),(912,67623992074276),(913,3318049),(914,1002762262897937939272678604806),(916,3252517),(918,815247201072816281),(919,9408663735840825065607),(921,3252519),(922,972894630655074437),(923,1035937327917416615),(924,3350823),(925,216057927548972),(926,14646976032994075500562),(927,217707194990636),(928,14757656497436332810258),(929,222105241501740),(930,224854020571180),(932,572024229395554336),(933,1035885095678410788),(935,16912228437),(936,2039961),(937,14905230450026009223186),(938,213861052039244),(939,216060075294796),(940,220458121805900),(942,5704925261),(943,9334903781686459678748),(944,55529699713069),(945,3350845),(947,1031430429688012936),(949,1108012516490207401),(950,139100369068205),(951,1819489987679658030),(952,3219781),(953,3252549),(954,29140078370845),(955,3318085),(958,3252551),(959,3318087),(961,222657145061452),(962,14647120165776485146642),(963,217709342736460),(964,218259904036963),(965,224307217989731),(966,216060880781411),(968,968378385771700374),(970,3285329),(971,3318097),(972,1139510223205376148),(973,123708347064473),(974,105015239254048),(975,139100369043628),(977,436896996973273113),(978,3318109),(980,35737685041184),(983,140202632265839),(984,3318111),(985,1040435979809554582),(986,454899300049502253),(987,1013415480079679516),(988,88520954478620),(989,3252585),(990,1040432131384615062),(993,6644211748),(995,486445941139087401),(996,88520953921552),(997,77076068480927015890034836),(1001,127008693756039),(1004,1148541615004664012),(1005,117111210000518),(1006,1139534415078260870),(1007,2213848004917117108228),(1008,2213848004917117394950),(1009,1031443076219535496),(1010,125909182619784),(1011,76775054254375360639983641),(1014,572025878663061566),(1078,1139536612759666865),(1116,77078171558358658321219608),(1129,463924093772251215),(1130,1040435979809603753),(1131,69827377741886),(1132,76473007568709148732727461),(1133,6383316631413488566420),(1134,69825297276990),(1135,10268852361),(1136,6494042136800291659911),(1137,1148536666665402575),(1138,13221142610),(1139,604183655912792297255614988436),(1140,8523220012053610373207),(1141,47832447057945),(1142,1040455772025577638),(1143,8043501078399339872396),(1144,67624126308374),(1145,51682885394454),(1146,959353042293014660),(1147,34088551882774),(1148,140204713017557),(1149,99516071190662),(1150,135802303979668),(1151,9002984002601855647877),(1152,972894631594729605),(1153,35737685082141),(1154,45634095063069),(1155,4095636601008636354566),(1156,495453140528439366),(1157,119305065365528),(1158,119305065463832),(1159,977380085454241844),(1160,140204713083068),(1161,972894631594729625),(1162,6198673530495890522152),(1163,192970331111500),(1164,7969682573058013659200),(1165,15101313240),(1166,140204712624309),(1167,140204712665269),(1168,140204712566957),(1169,119307280056404),(1170,9076653868810755031091),(1171,977386682524008512),(1172,1040450275608510614),(1173,139104932790487),(1174,572017632124526614),(1175,106115624304809),(1176,1098997070630109389),(1177,14563876960),(1178,1148557009576886460),(1179,977381184965869622),(1180,7121127828872801714200),(1181,8486529217774857560160),(1182,106113677860892),(1183,88521223381056),(1184,32989040255012),(1185,17114833145),(1186,689132662241525788),(1187,86321931657268),(1188,25993934493259411985842180),(1189,106115355779241),(1190,106115489931424),(1191,15100805273),(1192,9334903780586948034588),(1193,3691421732),(1194,136905774579798),(1195,136905640345652),(1196,136905573990583),(1197,9150274193224595308596),(1198,16980418748),(1199,3320765255823988736044),(1200,140203773083820),(1201,38387121307835979578744838),(1202,968374537145360519),(1203,1098981675319402643),(1204,1098995419684708499),(1205,122604070346814),(1206,118210855846020),(1207,7969714102104837128326),(1208,3763527634444456624153),(1209,1107986125593690175),(1210,139104999710901),(1211,127008023158934),(1212,118211795656857),(1213,1148522370866495638),(1214,572024227046481959),(1215,123709957578897),(1216,92368640671769),(1217,1139544858761240750),(1218,105007722922016),(1219,1139529467276443796),(1220,8412688191692588777604),(1221,105015844151461),(1222,16980271292),(1223,16980222140),(1224,972894631258988691),(1225,1148518522239320087),(1226,1026913082138091605),(1227,1148557008704356559),(1228,855784546259771542),(1229,140200551833772),(1230,8449568155845845655700),(1231,17114800372),(1232,1134990675491332120),(1233,6641553030194527731764),(1234,7895931627206777421888),(1235,106114214822024),(1236,74355690162263947768733721),(1237,1139529467276009619),(1238,5839167556),(1239,69825498669118),(1240,139104194699472),(1241,116010759012502),(1242,626469599450991515338571325494),(1243,15033409621),(1244,5704810547),(1245,140204444647640),(1246,140204712829116),(1247,1148557009576845505),(1248,16980476083),(1249,139102180974761),(1250,572008835561537558),(1251,118207768879236),(1252,84122774044758),(1253,968374537145335958),(1254,130853494923400),(1255,100615582834820),(1256,106114214838408),(1257,628950011267387380373306663038),(1258,1139516820409262233),(1259,117110136283270),(1260,55529364168745),(1261,981903480318443668),(1262,959350843269759108),(1263,117108257235078),(1264,7969714099905612644497),(1265,118760409800713),(1266,571992890495336480),(1267,571992890495352870),(1268,707149264137011332),(1269,86321931657350),(1270,7969714102104837128325),(1271,125909249728676),(1272,74357940935341590908985522),(1273,118761551667336),(1274,1819489987679600669),(1275,201766424133708),(1276,4095636601008770613294),(1277,572008834085085206),(1278,1148557009711120606),(1279,15369609380),(1280,139100905971886),(1281,3837377660034230853670),(1282,110621398467688930677891135),(1283,9076667379610442629270),(1284,3689754181594427990020),(1285,563007134804353069),(1286,1121496924677243028),(1287,572010484829143110),(1288,1139544861513105613),(1289,76473634987712128386293907),(1290,34088551882790),(1291,62871706505693199774892168),(1292,463926291520200745),(1293,100061396860953),(1294,1139537714687156393),(1295,75566866777478066511241399),(1296,108864805675144),(1297,21103563471624134987736432544797835268),(1298,100617327853740),(1299,1139511323186667653),(1300,9335092932328100667540),(1301,571992890495377446),(1302,76473634987712128990462130),(1303,8486475169086804394118),(1304,16712114228),(1305,631421359645224706064170565801),(1306,15973613741),(1307,32644834507258870574161956),(1308,1135037963283595468),(1309,8781632073218403991726),(1310,16712122452),(1311,140204578291884),(1312,140202833862860),(1313,4685909891719534927897),(1314,15973613617),(1315,16711999585),(1316,16712122549),(1317,68723839262773),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1321,106115490046112),(1322,127004733988935),(1323,1135037963283333292),(1324,314466089639710546761336692758),(1325,74357940935341591244529842),(1326,73753182891143742128226472),(1327,201764276387884),(1328,10133700633),(1329,140204712829101),(1330,1098981675453816996),(1331,123709353623697),(1332,127007553093807),(1333,105011884277870),(1334,55315034747939072851026068),(1335,1040432130579177604),(1336,4058752127206357917734),(1337,106115557138606),(1338,103915996954781),(1339,16980582646),(1340,139103590695076),(1341,46733808017444),(1342,1098977826827509908),(1343,16980582631),(1344,69820151979125755559075862),(1345,864776896871931929),(1346,69825297104947),(1347,391858252256043033),(1348,1148552611127369911),(1349,16980549716),(1350,391859901523484697),(1351,247720521641435143),(1352,9224227824150620070042),(1353,1148557009711120574),(1354,819740900598652982),(1355,38387896237737305700835372),(1356,30240126844950),(1357,75318694191126),(1358,136905708437717),(1359,117112149426308),(1360,1040457422299537541),(1361,12012978229),(1362,8522967772538641768473),(1363,1031443076219117701),(1364,75566940623001156706558099),(1365,8523260544995784310824),(1366,27204041026120535947534340),(1367,720660062952030231),(1368,7674606730971398152334),(1369,4095636594410358423596),(1370,999917329071923353),(1371,1022374296796299300),(1372,53199193175658590463164552),(1373,562985691710447648),(1374,292766963879641105),(1375,7084252354570109820981),(1376,136905708208309),(1377,623995531359238162279860240532),(1378,123709957996577),(1379,15973589168),(1380,4058752127208035762198),(1381,139101174423712),(1382,8302007719553615929480),(1383,139650863194285),(1384,106115691372716),(1385,117657945956485),(1386,9408879913571680878758),(1387,136904298913973),(1388,127008694296791),(1389,972895730301067411),(1390,118209782145156),(1391,9408965501208202059959),(1392,106115557081245),(1393,140200686035104),(1394,139104932864183),(1395,9003038032051945513128),(1396,1013416030843027613),(1397,1107994922022486151),(1398,38387490413869084560539692),(1399,123709555245192),(1400,2040033),(1401,1148544913941913775),(1402,972869339471618183),(1403,73752444805181622010978437),(1404,571992890495377430),(1405,106115557138609),(1406,123709555318944),(1407,1013428677844263072),(1408,609136019573621941037767655577),(1409,7969817686545802666120),(1410,609136323133165828765366542398),(1411,105011884302430),(1412,1148557009711014095),(1413,972865490711134341),(1414,139102516584605),(1415,1040435979809603759),(1416,1040457421158785193),(1417,1148524020133937318),(1418,103366240837765),(1419,1108012517093662791),(1420,534852968419571580972435554436),(1421,8191327264458147291268),(1422,139105000005820),(1423,7969952814327443906713),(1424,9408911461310067622054),(1425,125908377288852),(1426,124807187701924),(1427,140204511650014),(1428,124806717800596),(1429,85771571437601),(1430,9408965512751396298927),(1431,15973753008),(1432,8302021240249378193558),(1433,382838957232398341),(1434,127008962699430),(1435,1040432131183132807),(1436,9076694401208206639236),(1437,1144019871287713966),(1438,1031424932129742981),(1439,1108016912255041711),(1440,1148557005885464757),(1441,1107986125795221654),(1442,9335183005420965167254),(1443,495453140528439334),(1444,1040435979809628310),(1445,628947897897755379059177734292),(1446,117659959222405),(1447,1035927981732978822),(1448,1148518522441531542),(1449,544992186539229222),(1450,139100838797477),(1451,1148524020133961878),(1452,140203236270257),(1453,8301994199407677210772),(1454,972894629648466067),(1455,123709555261576),(1456,954848893111279751),(1457,1121500773102297223),(1458,139101174472878),(1459,1148553160883159219),(1460,1108016365720871110),(1461,73752444949314401467441285),(1462,69827377872958),(1463,1040455223477338247),(1464,77078097622773475076047017),(1465,1121499673590669476),(1466,1121500773102297238),(1467,16711606453),(1468,8412688191692588884104),(1469,1148518522240204950),(1470,292763116058705949),(1471,959350843269857414),(1472,2109620692289712716710386317246500),(1473,959367338091946117),(1474,9002835366219214913669),(1475,9334876759545986842757),(1476,15101255887),(1477,140202833805519),(1478,7969952806079227281540),(1479,1071983720276615337),(1480,1148544913740587177),(1481,1148544913941913769),(1482,1148524019664150688),(1483,1098995421160833093),(1484,4949442797771027205445552335634564),(1485,1098981675319574661),(1486,76472970819338938034225305),(1487,68915708509049480019157140),(1488,9076766467046702309459),(1489,46733808074805),(1490,31131795439656287464644612),(1491,1148557009710989502),(1492,1139536062668251304),(1493,1787959290313760772),(1494,12953534641),(1495,1035953266741813289),(1496,4612068867280560570412),(1497,4575283464424686755886),(1498,179776191578188),(1499,311980235037594166445973274646),(1500,3173083187703512612868),(1501,125352446599209),(1502,30238717452307),(1503,20937105661722705870220209271324483606),(1504,34088551653395),(1505,12483698857),(1506,15503843494),(1507,1148557008100319422),(1508,15839371440),(1509,106115690905654),(1510,1148540514956067020),(1511,391851654649405465),(1512,450407797197561881),(1513,16980279383),(1514,37479061866046405432672284),(1515,37478951172067865758367772),(1516,1148553160413692070),(1517,572025876515348512),(1518,118211795656861),(1519,1819489987478298665),(1520,571992890025566240),(1521,127008761110703),(1522,3837386691973973729321),(1523,9002984002601855918237),(1524,1148524020133937302),(1525,69822679752751),(1526,7674638256169058181253),(1527,85768416796697),(1528,4648867771589467684908),(1529,4685864843627626668057),(1530,869298094457880751),(1531,140203236507838),(1532,4058752127206894788649),(1533,30224768984008543076139012),(1534,69827176046639),(1535,69825296998447),(1536,22542136057873),(1537,405368501919383568),(1538,4648863265240792809516),(1539,1148557007495102517),(1540,972895731106373767),(1541,68917073725761113961316528),(1542,292764215503298592),(1543,167679415926828),(1544,2361444477154332344336),(1545,127008492937429),(1546,114362363207689),(1547,9408947493957323702462),(1548,119861197504711),(1549,3099395315889243996164),(1550,1098981675453816980),(1551,140202162692231),(1552,2039832),(1553,108312969494662),(1554,217711691604046),(1555,22542136057861),(1556,103908211408928),(1557,19042574141505591390339090),(1558,8486529178192438960152),(1559,38387232159441056772317225),(1560,391859900516728857),(1561,247725470584791078),(1562,869291496783978649),(1563,2039904),(1564,468430992672219143),(1565,468430992873758767),(1566,486445391383175204),(1567,544994935318159401),(1568,3837386691975785865248),(1569,31133160660864922755940356),(1570,1139516820879220884),(1571,140203236393136),(1572,486445941273698372),(1573,1139516820879220900),(1574,184724061036560),(1575,30226281806182569849536518),(1576,1148524020469522608),(1577,140203236565158),(1578,8522967772538641825847),(1579,423386197420032007),(1580,130857387729111),(1581,140203236540631),(1582,468430992873545735),(1583,9371981942711529709673),(1584,314465183056012789434441646124),(1585,76774722528260949912895504),(1586,1148553159809441964),(1587,14942047364883322912774),(1588,468430992873914404),(1589,3837377657284981891077),(1590,959372835784401053),(1591,1819515279198765102),(1592,34088820334614),(1593,463926292258414633),(1594,140203236368577),(1595,999917878961037335),(1596,15503843504),(1597,9335178535360334889137),(1598,1040450275608494216),(1599,1786065),(1600,139103590383803),(1601,572025878461554743),(1602,1108012515215138985),(1603,1139548157161939118),(1604,1824027674583752780),(1605,27203708975711765798461486),(1606,8523287566048020906046),(1607,34088820334630),(1608,572024777003687974),(1609,139104597164220),(1610,76473561164708683783176360),(1611,8523395679381877997718),(1612,1135007168165748790),(1613,7674633752568625479820),(1614,118211795656837),(1615,1040453574210543766),(1616,74357461319984127709347974),(1617,118760544542855),(1618,118761216065669),(1619,8412688191693260423366),(1620,73752444949314404689027219),(1621,3837386668332997222436),(1622,7969930297429825085575),(1623,999917878961954951),(1624,8523395679932774531204),(1625,69827377872990),(1626,1148556458747240655),(1627,1148555360443285679),(1628,140204712829133),(1629,959366238379032733),(1630,14631403599),(1631,31435871794158843363450912),(1632,1468220762757849127),(1633,1139548158973821085),(1634,463906499438460975),(1635,463901001544548359),(1636,2089231806845254059076751080964100),(1637,468430992672694351),(1638,292766964148076561),(1639,88255274473445787856863236),(1640,4095650118955552137298),(1641,1148538315999994054),(1642,563017030878896181),(1643,119859250946199),(1644,4021840609816753848364),(1645,2040021),(1646,1035950524204638342),(1647,84122438541444),(1648,1013416030306050073),(1649,76473782561643824523026564),(1650,17114833125),(1651,16980590821),(1652,959382182505652377),(1653,7969961814378463568020),(1654,123709689569486),(1655,125908041703600),(1656,74357129233564152391721113),(1657,631425892674281364408419819673),(1658,16980082861),(1659,7969808679346279424133),(1660,7969961822626344386713),(1661,30225285519868054475153412),(1662,123709353894045),(1663,972865490711117959),(1664,38385793133245025526792196),(1665,68916630855267512113897604),(1666,959370086871089300),(1667,292768063793922065),(1668,1099004218327867565),(1669,1099008066954502308),(1670,9076770979996407218326),(1671,74357424264358147099312296),(1672,16712122597),(1673,17114800357),(1674,1148557007496159389),(1675,1842020078028251140),(1676,7674737355143680040982),(1677,106115624304815),(1678,139104597016750),(1679,125909182619858),(1680,1099002018566676628),(1681,1035925232349929606),(1682,15839535280),(1683,7969961830873688367239),(1684,123709957603481),(1685,123709958054048),(1686,1098997070630109317),(1687,123709555335328),(1688,53328260309014),(1689,53330676228118),(1690,140202632265903),(1691,1013427028241064089),(1692,15101313239),(1693,118761551274117),(1694,42041825399075557207075781687452598424),(1695,135255434215631),(1696,140203236540623),(1697,16980418724),(1698,123709689569484),(1699,1148548761964372158),(1700,140202833731774),(1701,8523368657784919343254),(1702,8449559153044570308740),(1703,139104060186781),(1704,968366838886088852),(1705,1139548161054351517),(1706,1148518522441482390),(1707,125908376821907),(1708,1040455223477985413),(1709,9335065929424920166576),(1710,127008962683044),(1711,9076770979996205965462),(1712,436884902143926289),(1713,1121499673456427156),(1714,549493036112338997),(1715,1013431975909269661),(1716,9076798002144061571207),(1717,9076770979996205637767),(1718,130855843733649),(1719,4686035998007800373303),(1720,1139529467276443853),(1721,139102651064525),(1722,9335025395928627650713),(1723,1139528917520195737),(1724,68723033915421),(1725,118761148940424),(1726,9335065928323797557396),(1727,68723168157725),(1728,129756332302505),(1729,15089828479207433445385),(1730,8486529193585601749044),(1731,968373436022988947),(1732,1098997070629601427),(1733,1071986467646464175),(1734,17593863905285),(1735,7969714099905612644361),(1736,571992890830938160),(1737,1148541614736162970),(1738,1148541614736187546),(1739,9335151509362980856004),(1740,130857387614374),(1741,9076838540036319576230),(1742,127008022667411),(1743,15100780697),(1744,1148557008569802909),(1745,17114456240),(1746,139103590424764),(1747,129756265054383),(1748,1040450275138723976),(1749,65289927291495658212761735),(1750,9076798003793396162710),(1751,972865490711134343),(1752,972878135564640391),(1753,32988905676805),(1754,35737819324445),(1755,1148524020133838998),(1756,972891881876037785),(1757,9335151506611986817181),(1758,959366238378950809),(1759,972885831676248197),(1760,65289927183388373549236359),(1761,1144037465621381325),(1762,1108010315185176726),(1763,1031424932129833108),(1764,30829748465705265861550086),(1765,37479061866046405432614940),(1766,1031424932129874068),(1767,4612122903329531928601),(1768,9335119960524209971369),(1769,423386197419933718),(1770,8301958157414907936913),(1771,8523220013702877814871),(1772,1040435979809603750),(1773,47834460635158),(1774,8707899149466822377668),(1775,1148548762367180998),(1776,140204511649982),(1777,140203236311206),(1778,38386715538020300621275180),(1779,1139514621720789020),(1780,727940178971584252433408524294),(1781,1040457421293019305),(1782,1139516821214781609),(1783,79171347292193),(1784,83569393803297),(1785,423386197889835033),(1786,1139548161054335150),(1787,959359640101134484),(1788,720660063086346385),(1789,436884902144081945),(1790,8302034750497363517593),(1791,391858251249369095),(1792,1139544861244399773),(1793,4685909891719199383574),(1794,140204444647649),(1795,9408852905718818726041),(1796,391835709717291015),(1797,815244452427899013),(1798,1139548161054195869),(1799,959382181498790021),(1800,563017030409134125),(1801,140203236565207),(1802,14905541204448148529184),(1803,140204712976574),(1804,140204712566812),(1805,815248301188522150),(1806,436901396496179225),(1807,572025879535558743),(1808,314454301432251563378183651334),(1809,1148557006959206557),(1810,17114800341),(1811,792728653515522181),(1812,1107989974488637606),(1813,761196308224721044),(1814,896286151345365074),(1815,9408979023550479843517),(1816,999917878961823879),(1817,12839492371139302924316),(1818,123709354016928),(1819,15101239456),(1820,4685909891720273322016),(1821,114905475432480),(1822,1144044063160664238),(1823,1148557008704037045),(1824,139103322087600),(1825,1040449725516685462),(1826,139101979811997),(1827,17114800309),(1828,544996034964398118),(1829,544992186538844167),(1830,544994935452770340),(1831,8486529173794392449040),(1832,55529028624425),(1833,9334921796642577686697),(1834,224306882322510),(1835,139103590703292),(1836,55528894382085),(1837,3837386660635610390535),(1838,463901001544704022),(1839,423386199433338905),(1840,139102919237789),(1841,1071983717189468310),(1842,123709554950289),(1843,47833453633555),(1844,1148557009710866622),(1845,33539064520742),(1846,468430989786751023),(1847,47832447000584),(1848,819702965098422297),(1849,16980025517),(1850,15101313237),(1851,423386199231766547),(1852,824251651548455047),(1853,9371972902526926135401),(1854,954862087519248519),(1855,53329065615377),(1856,9076622340864584360083),(1857,4649011904371877331020),(1858,959382182706978950),(1859,1148538315932745878),(1860,47832447107091),(1861,4649011904371877314631),(1862,7969961813278951940243),(1863,423386197419933721),(1864,8301994206003068993669),(1865,69826371084375),(1866,869287647956467848),(1867,139644487065687),(1868,139652338819167),(1869,138546988695614),(1870,572017629976780822),(1871,51683154124822),(1872,38386900045993434027507756),(1873,4027015221),(1874,124808865546388),(1875,824255500174696583),(1876,83019436843090),(1877,30829305680793252013326340),(1878,8486529194685113376822),(1879,191870819483724),(1880,37480021200333676290342940),(1881,7896165820435117408342),(1882,222853690697250030531020988462),(1883,391843407708102681),(1884,9224371956382669693085),(1885,8412679160296561352741),(1886,123705863905296),(1887,69825095983126),(1888,130855843766437),(1889,68723436593188),(1890,1475820599486753849348),(1891,17531416839961858464342022),(1892,100061396803607),(1893,572017632325853246),(1894,14905261978522136944672),(1895,4058752127205888016406),(1896,572013781216305199),(1897,999917878961954963),(1898,139103590547632),(1899,139103590686896),(1900,55528894382121),(1901,69820151992636554038665266),(1902,1013428127618572441),(1903,968389931113570457),(1904,3542180232303420735516),(1905,1067459227310989472),(1906,38388006841631757058891829),(1907,12684009508),(1908,609136019684333936175377432744),(1909,1783478785128718412),(1910,1648378493358686257),(1911,2213848004916915970054),(1912,14295441541),(1913,972894631460651141),(1914,391847256133115929),(1915,9371909829592087273534),(1916,3763541157889266212870),(1917,972865490711109768),(1918,463904850171043881),(1919,139101174472756),(1920,4685972946511357853718),(1921,1139531116745236676),(1922,7969952794534355206277),(1923,1013428677374386321),(1924,1148555359906750654),(1925,571987392802971689),(1926,3210048751038498021398),(1927,549493036447842323),(1928,14647264289761727758386),(1929,968391028141875336),(1930,7969961814378463568008),(1931,4685909891719199383577),(1932,117108257210502),(1933,572008833883758630),(1934,1139534415213011077),(1935,1107989974220185766),(1936,38387232159450402621153321),(1937,1139548161389895837),(1938,468429893160902701),(1939,1842007985816510510),(1940,29319587423463797267275822),(1941,968388282382753937),(1942,436884902143983641),(1943,1103503969194827933),(1944,1148555358832697527),(1945,1139534413736370329),(1946,14631444684),(1947,968378385771577497),(1948,1004372540053184550),(1949,69827377856572),(1950,1139540463600836772),(1951,314474553005990655442641436716),(1952,11073454133),(1953,7969714099905612619911),(1954,454896551270432809),(1955,17531453733450004876681220),(1956,549493033964593171),(1957,68916594074382001775902852),(1958,572024229798355023),(1959,3837377666631099293704),(1960,1139536063003795624),(1961,3837377684775725506565),(1962,819706815067103257),(1963,69826370871355),(1964,472933491916029989),(1965,472908201000771623),(1966,68726724976693),(1967,15839125671),(1968,13221158997),(1969,4685936901221664596009),(1970,1139516820409344160),(1971,30829748429675369062522886),(1972,139096274690133),(1973,1819524072808636460),(1974,140204712976577),(1975,125909249466501),(1976,1062975419496824969),(1977,9002984002601855688851),(1978,140204444647577),(1979,8523265057398753271955),(1980,2398315442904628437009),(1981,554003234286264358),(1982,14647106637931078631428),(1983,19647332235249081842475045),(1984,468430992672546863),(1985,7969952790685863182469),(1986,129756332138661),(1987,47831507476487),(1988,125355600846953),(1989,9334989356135016226992),(1990,1139544861982810300),(1991,9334921801040758481065),(1992,140203236565190),(1993,122103906101030099490308114),(1994,906210194384828244073138995238),(1995,572025878461669447),(1996,463901001746030614),(1997,572025877991931983),(1998,3689731665791421562884),(1999,314473646016437503046470606892),(2000,139101174464612),(2001,30226281806182569916547076),(2002,9335183040058936975532),(2003,14905752932454842638377),(2004,125348016988201),(2005,436900846203306001),(2006,4464598511229094764585),(2007,106114214838425),(2008,19647295310230786880356356),(2009,17113776228),(2010,4058752127206894723113),(2011,1099008066954502340),(2012,14905252968024146075666),(2013,54432134520902),(2014,7969817686545534091396),(2015,572024230267854903),(2016,626461740068109465145184551058),(2017,22541666271239),(2018,17531416866987303042596868),(2019,27203708975707367282163756),(2020,105011884302446),(2021,1148541614534787232),(2022,139100368904339),(2023,3763586205431351590988),(2024,35737685041193),(2025,3689691127350883926025),(2026,1139536611953852444),(2027,117270416639039205540323372),(2028,125908712800453),(2029,131404123218092),(2030,76775571258671361665515536),(2031,1139541010067259446),(2032,139104596902045),(2033,13892976815),(2034,140202363945136),(2035,1139544861982875836),(2036,4685936904520669257750),(2037,3763563682484472832006),(2038,9335115476716327764021),(2039,6752310062980900307046),(2040,122106193546838133239447581),(2041,972891882010124423),(2042,29140413915141),(2043,4095636594411230838790),(2044,4685909879624235933725),(2045,139103590449205),(2046,114362498449417),(2047,1139536062601142440),(2048,9334876759545986842760),(2049,123709555261636),(2050,1148557007496159284),(2051,123708347285657),(2052,1035953269896061033),(2053,8486511172590022500448),(2054,8486258962214796730392),(2055,9371981909726180876393),(2056,1148541615004565708),(2057,1139511323186667673),(2059,30240126869509),(2060,68726725025851),(2061,106113677393944),(2063,1319609671501783044),(2066,1139548160517775548),(2069,124807321936022),(2070,139104999710772),(2076,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x405611b82390739 0x38be1b1838d1c5d 0x198280ec49f0cc1 0x298c2c7836f063e) (w 0x385c38e849f19ca 0x208a18fc6a30cda 0xc7a810c8790672 0x2a4c30a86c11986)) (q (w 0x10b218fc6a30cda 0x18fc50745f98bf2 0x408e1328c109987 0x354a35fc32b0d7d) (w 0x1a941ef4d538cda 0xa0a1d2cce7074a 0x212442290278bba 0x266c18f5029906e))) (q (q (w 0x156c593502f8d06 0x40ce2788b8aa063 0xb2c6258b9b0399 0x394174503586be) (w 0x2e765ce8802a06f 0x40ee71b81670249 0xd7c3368b97012d 0x40ea04bc9750cae)) (q (w 0x40f641d8b9781fe 0x19b47399035173a 0x13d425e884c973b 0x156c73a503f81ca) (w 0x32e4820d033085a 0x12f281fd03f1036 0x3654216504389e2 0x32e458690330296)))) (q (q (q (w 0x52e7ff904301b2 0x52c44c86f31069 0x21326cacb0d01fe 0x197c5ad414b8296) (w 0x2d9468e4fff930e 0xad423a8f8a9a3b 0x2f0c6d3823c9f17 0x17b432a86a7075e)) (q (w 0x1a9e1c98d46875f 0x19b435283490d79 0x1d7e3af8c929a8f 0x324e11b82b50bcd) (w 0x5fc1e98a411099 0x32e4808417f9cea 0x39d40bf881b1b4f 0xdbc1b6883a82ff))) (q (q (w 0x244424f8d930642 0x32e42168a630cda 0x1854426436f909a 0x39cc3cf82a3165e) (w 0x34c385800ea067 0x15bc0e7849f096e 0x1f42385c4f11de2 0xd640cc47d18e66)) (q (w 0x1e6c15182b71306 0x39d42348463165e 0xe924c1c66d1c6e 0x13e46b843af875e) (w 0x187630e86a69ae3 0x2f3c56483750f5d 0x30c07746a781fe 0x13c423e857a8f5f))))) (q (q (q (q (w 0x410e0f58b649593 0x19b4360832b05b9 0xf7c2fc8d96a08b 0x150c26545f98cda) (w 0x265e2b089969b2f 0x1a9a823ce730f3d 0x3b1a353c0ff1b2e 0x412631f8d978f6a)) (q (w 0x208a04bc0e5012d 0x27d4766504b82da 0x413614583b09d9b 0x3fc2606cc0d1d99) (w 0x2072766c51d0f06 0x27d41d94ff182e6 0x4dc2508cdea09f 0x16c37d4cdf896e))) (q (q (w 0x148438884251806 0x15dc218851d0256 0x178451b47118a96 0x19b436088f90656) (w 0x2b2a51bc6a3034e 0x4014433505182ce 0x414e41b9027109a 0x415616b90051079)) (q (w 0x414e8299057909a 0x337e27c8ef119bd 0x200a52cc0ff14b1 0x296404bc839012e) (w 0x17742a584310aee 0x25c5868bee94b3 0x20f42ee8a591072 0x20ea04bc837204e)))) (q (q (q (w 0x19b441c8e73206a 0x25e04b8837204e 0x20f252ccef11a05 0x210c4229053012e) (w 0x177451b884c812f 0x31cc3054a37906e 0x1cec42387cf0b9e 0xdd41bb82911c2e)) (q (w 0xcac13183ad0766 0x5cc426891d208e 0x247641c8b0d103a 0x20da5f7c4f91fe5) (w 0x407438e491d923a 0x31ce81788648e3b 0x19b434182cb0e39 0x38fc4cd858f0d46))) (q (q (w 0x12fc5318c731076 0x28dc48e884d073e 0x814724471d812e 0x9bc2288ff6840b) (w 0x2a1417c8a0f0b7a 0xdf408188dd0db2 0x20da081c54b1c06 0x36ec474491da04e)) (q (w 0x257c19e850c91d3 0x201451bce391806 0x10c48238a5904c6 0x207c0b9851d0aee) (w 0x1c6c428884f161a 0x89c7a74d038a96 0x2f46158fc50346 0x23a443885890c82)))))) (q (q (q (q (q (w 0xe440e8b0d10ca 0x26bc50784c706fe 0x3b3475884970d3a 0x1abc2bb84311c72) (w 0x152c38d866d003a 0x40c48e8d030bba 0x208c52c880091d3 0x2c3441c48219042)) (q (w 0x5e40b9882114b3 0x1c74081891d11d2 0x28da04bc845012e 0x1c6c2bb84310a3a) (w 0x25c421471d8a96 0x20862908c66812f 0x288a474cbdf209d 0x1400081db01fa))) (q (q (w 0x1638d88e91042 0xde436882051701 0x8162c483b3075a 0x3934261820716a5) (w 0x1b0c2f081250256 0x153c2a882050656 0xdfc8264205800a 0x20e4603884c9043)) (q (w 0xf647fd48e9a0ae 0xd7c1b18c94923b 0x288e4ae85ed0cda 0x12ec317847b07bd) (w 0x202c3f880e50552 0x18a2154ca8302e2 0x379c154857708da 0x288c4338b0d208e)))) (q (q (q (w 0x1a9436985ff123a 0x339c4ae86570d2e 0x23a42a585ed0cda 0xa2431742a9812e) (w 0x11ee2bb83b308da 0x19b42d682e30975 0xa2414b8fdc8977 0x12ec1ef86170766)) (q (w 0x21dc8238fd502e6 0x17b42c886af122a 0x339c352865719ca 0x18ba1efc95d0656) (w 0x247441c44bb9c76 0x17fc7f8847a8b5b 0x16b4586854b0da6 0x1a5c195891d07be))) (q (q (w 0x17b400e8ce712ba 0x25e42180970552 0xaa6341899b1cd1 0x3a1efcde712a1) (w 0x3bc40c8847b9b62 0x1fac40184f91aae 0x123c75447f19076 0x40dc27c8b1e91d3)) (q (w 0xf6427c84b2922b 0x25460fc8dd8923b 0x3cb2511c1d91d9d 0x1c7638e837f17fe) (w 0x28de15d80f512f5 0x1e5c37b8d8d1899 0x26bc1bf81790ede 0x1e5e24b84c701f2))))) (q (q (q (q (w 0x337a29fceaf0a7d 0x23a627c84b711d2 0x15da541c05f1a2d 0x13e46ba4b1f9c72) (w 0x31be2848c6e98cf 0x1b4a64ac54b163d 0x182631b88dd0c12 0x131426380391df1)) (q (w 0x337e06f84b48c6f 0x337a474c0df11d1 0x337e41a83d909f2 0x3462681c69b0995) (w 0x25a68cc3e70986 0x184468e4d758ae2 0x36362bb846d0c62 0x21346ddc39f180d))) (q (q (w 0x3ebc14086309bcf 0x254a701c2b51a3a 0x2041168e39833e 0x35d408e82b51072) (w 0x39a60ab86c69c7f 0x380e2bb846d1c05 0xcac1ba8a8505b9 0x380c0b383c7078a)) (q (w 0x35d415a866d1bce 0x379e6ba811d1072 0x20d2701cc071131 0x1b0432b86a318ce) (w 0x380c363832b0672 0x1c045c64c678cda 0x411c27c80811de2 0x379c6ba8c671072)))) (q (q (q (w 0x1c04081883c8e03 0x1a0c18f47019bce 0xdd45c6c84d1076 0x15c425f8339075a) (w 0x20741cb8fe098cf 0x3aa6336883b171a 0x3b360b98eaf909a 0x301c154892110cd)) (q (w 0x21e465c8cf3085a 0x35d400e8899124e 0x379c3808c670553 0x15c425f8eaf05ae) (w 0x3b3416b8de70e02 0xaa42b884bf05ae 0x31ca490cde70e02 0x18c2531c87714c6))) (q (q (w 0x239a633c2a30c2a 0x222416589d309f2 0x19b4072879918ce 0x12fc2bb846d14c6) (w 0x25146fb49d38ae2 0x24844e9816702e6 0x379c6ba801d0552 0x99c75a42a98e02)) (q (w 0x147419c8b7d075a 0x1dbc6668c4c9243 0x1c4c37c873b0f2a 0x16dc54b470f8e1e) (w 0x41405e87a90c82 0x13141bf80390e1e 0x1a744d78e93098e 0x1c6c490853f092e))))))) (q (q (q (q (q (q (w 0x15dc58f811f107a 0x39480040bd8862 0x21e44338081020b 0xf9c2c48d028e1f) (w 0x2046eb841b10e2 0x80c437890f10ca 0x98c75a904e8e27 0x1ccc38980e50f32)) (q (w 0x2c7c28e87870f06 0x1c6c2bb846d0862 0x1abc00e80bd0e1e 0xaa46ba8de70e02) (w 0x208c07a89988e1f 0x2c343cc84c706ea 0x14fc41c8497135e 0x10c405e870f128a))) (q (q (w 0x35d400e86af163e 0x2f615487011bce 0x37dc6d88efb16fd 0xaa649388790102) (w 0x5cc387c8e91039 0x2f40b382a90e27 0x35d4336801d0e02 0x273c09d40bd9bce)) (q (w 0x38fc73488668e03 0x5cc05e8d7505ce 0x249c1ec8db885cf 0x36e23cac5ed1b02) (w 0x11b4437c3d909f2 0x2f4474cd750aee 0x337a173c2e7121f 0x20f4490c10319ca)))) (q (q (q (w 0xb9e05e82e71c7e 0x1fc2387c66d0e1d 0x5c400e82a9023e 0x1c4c0b3870f02ce) (w 0x2f4173890f02ce 0x20e205ecd750cda 0x11841d2411d823a 0x17b415a8d810c56)) (q (w 0x38c23d883a82e3 0x13e40408df71df6 0x4047be42a982ce 0xb9e08e883c8203) (w 0xe9641c80e50f31 0x20e41d282cb05e9 0x196c50842f59076 0x35d460382e6874b))) (q (q (w 0xaf4351904485cf 0x26ac04a8fe088c3 0xadc2458bed016a 0x37bc40e84f90102) (w 0x35d40b981670cda 0x204072820a812b 0x150c6ba839f1072 0x3a6423082e7017a)) (q (w 0xeb2105c0bd097e 0x3aa41ba82e78672 0x152c2b884bf171a 0x82c20f82d7073e) (w 0xaa417a80bd0a86 0x82c05e85431aea 0x2f625f80bd1d32 0x20f40b68d151039))))) (q (q (q (q (w 0x301c0a288eb1006 0x51636480bd0d5e 0x1e8c105c0bd1005 0x386441c4145828a) (w 0x107e2de897085eb 0x80c20f892d1099 0x107e07f84cb1aea 0x16f430487d103c9)) (q (w 0x80c426892d08a2 0x132c01d84c71aea 0x37cc6e9826b01fe 0x3a5c10580ff028a) (w 0x270c2f34145828a 0x19b40b882b51a3a 0x11461ec841682e3 0xb2c1b48b711401))) (q (q (w 0x171443343698d06 0x5146ba8c0710ca 0xad47f1875e88c3 0x21e458f87111a3a) (w 0x5c441e447b9112 0x118423d857708da 0x19b46ba81450416 0x11860a2883a82e3)) (q (w 0xcac6fd8375063d 0x15c433684bf1222 0xc7e341820b073e 0x4ac601805b1885) (w 0x3ac223dc3e90a3a 0x18ec24b89051882 0x5c418f84608b8b 0x1c647ef862c863f)))) (q (q (q (w 0xdfc2ff83b30512 0x3ac44d78e930f2e 0x10c44448c950e22 0x15dc09280fd08da) (w 0x1c622f3c6af003a 0x21144d7879706fe 0x6c4113470f909a 0x1c3c2bb42278256)) (q (w 0x8743278dc48e1f 0xf6422885a90b4a 0x11b4336870f0bda 0xf9c07e85e701ea) (w 0x49407c847b1d62 0x15dc2188d75028a 0x1abc00e83e90416 0x7435785c5098a))) (q (q (w 0x313223dc5770862 0x30ac3c98f250a1a 0x20e22e2c6410e7a 0x11ee0b8831f08f6) (w 0x179e4d78a051d25 0x142438887d51d62 0x11ec18f88cb192a 0x1abc0b885770862)) (q (w 0x2f405b820b003a 0x4c3e1869a82e3 0x49409584c31a2e 0x152477584250e66) (w 0x301c74c431f8a8a 0x51425f86af0146 0x28e0b8854b0a86 0x12fc18f852d1d51)))))) (q (q (q (q (q (w 0x5146ba82030ae2 0x28c1cf81710a96 0x5c425f8e990416 0x2f405b88471072) (w 0x310400d8aac8147 0x21142c48e4d0b36 0x23e42f082f50a3a 0x82c05182d719ca)) (q (w 0x5c61058431024a 0xd7c68e8a510a65 0xd7c4a68b0d0336 0x35d42b8866d10f2) (w 0x2f60518145017a 0xbd61af8f8f125d 0xc7e6ba80a3107a 0x171444040bd817a))) (q (q (w 0x2674262837f0b6e 0x125c28589af1d26 0x208c75880eb06d6 0x222464a871b0e3a) (w 0x3e42188577028a 0xb5c0b880bd024a 0x1abc00e8d750146 0xdcc6fd41458416)) (q (w 0x2d1436041718656 0x19b40b88a650372 0x2f409280f5028a 0x2f6051820b1aea) (w 0x29940dc8a6116f5 0x11840a2c2cb06d2 0x82c6ba80a30cda 0x2f625f80bd1d32)))) (q (q (q (w 0x232a0b8c3691221 0x3d43de882f0e3a 0x19b418f8171024a 0x118458680bd0416) (w 0x3a6205ecd750146 0x12fc23080bd028a 0x28c1058d750cda 0x5e4828883c8147)) (q (w 0x28e230820b0146 0x1cda05ecdbb2009 0x2044e884190502 0x3ab449b89b507b2) (w 0x27420a2c2b50b62 0x2d94040820b9ebe 0x35d44228fa10bda 0xc6218fc0a30bae))) (q (q (w 0x1abc18f8c2d07b2 0xc6605185d70b62 0x11d423f8f030859 0x249c448879507b2) (w 0x35d400e83191016 0x205218cc0a30bae 0x3634423431f816e 0x19b425f82b51d32)) (q (w 0xda618c80bd1aea 0x38b21b9c6c91c05 0x2043ea841b0c12 0x10c423689270e4a) (w 0x152c58f8c570aee 0x21e415e83731132 0xc6418f836910ce 0x374a18ccd75003a))))) (q (q (q (q (w 0x17fc7494369883e 0x1c44236853f0c62 0x152c58f85770862 0x1abc15a884d06e7) (w 0x2f418c8d75003a 0x220c4b888708633 0xc6618c883c883f 0x3394230c5d71089)) (q (w 0x38ec318447b8146 0xdd42a183b10512 0x211c3068e17164e 0x142623d86a30632) (w 0x16c462f81031d59 0x22246da8cde8a17 0xc6428588e90a96 0x40c43b450b8146))) (q (q (w 0x142e18c850b10ca 0x166e40481031035 0x142e28483190a16 0x40e44181031195) (w 0x171615e8edb1099 0x10b4007849f1ee5 0x3bc41e983fb07e6 0x15dc236841d0836)) (q (w 0x22242a584f90102 0x35d433681030b8a 0xc64285831f0a12 0xc7e1be8c548207) (w 0x40c432887710e2 0x40e28585090632 0x125c74985b3141d 0x325421887110a7e)))) (q (q (q (w 0x1abc3d188890a96 0x28c0818319003a 0x47c05b841f08f6 0x40e6ba82030206) (w 0xc660e083d90525 0x28c2eb8d75108a 0x22441af8fa0883f 0x28c2eb8d750632)) (q (w 0x107e20f81028633 0x200c23dc0e51451 0x40c6ba88470a13 0x18da081ca1b083e) (w 0x1c943ea86090bce 0x4942bb843101fa 0x3eba20fcc950a96 0x2242285c2b51eca))) (q (q (w 0xda22e2c8930bae 0x317c616854b01fe 0x36142e28dbb0a16 0x3cd21b4c0a31aea) (w 0x13e44378d711e06 0x122c59545e787b2 0x179c4058d811a9e 0x19b41ec85a50cb6)) (q (w 0x35d40b383690bda 0x353c24587e88bcf 0x5b40bb883d1b02 0x35d41b485ed0bce) (w 0xc64423436982ce 0x412a18cc10306d2 0x5142f688091a9e 0xc6443c88831d5a)))))))) (q (q (q (q (q (q (q (w 0x40c0518d75003a 0x2dc285883c828b 0x51408181671aea 0xc660a28d750a12) (w 0x41544268aa51075 0x51418c811f016e 0x106c0248466828b 0x13e4040848b1562)) (q (w 0x166a18ccc2d1c9e 0xc640b9892119ca 0x40c0b3817902f6 0x51425f8d750146) (w 0x5e415488088633 0x40c0a28d750632 0x51404a80b68553 0x37c204ac2a90206))) (q (q (w 0x514154809508f6 0x35c204ac1031aea 0x106422e842d074a 0x13e4040886f1e06) (w 0x18aa081c3d90cda 0x2d946e88f8b0c3e 0x274415a80bd03d6 0x35d405185c50102)) (q (w 0x40e6ba8103012a 0x2b2c62f816706e5 0x171461682b5017a 0x28c6ba801d0d5e) (w 0x369205ec103012a 0x40e56883052086 0x51624b8cd11d25 0x2c7c21887110a7d)))) (q (q (q (w 0x40c41e42a98a96 0xa342d2864f0cba 0x19b405e85ed07b2 0x3c6205ec0951aea) (w 0x48423d81038ba6 0xbd46eb88988633 0x2f40a18319016e 0x2da18ccd75012a)) (q (w 0xda65508a1d14de 0x2546ba80bd0632 0x39e415781ce817b 0x1c04069800f1d4e) (w 0x25404084f91de2 0x35d404081051aea 0x127c2164105812a 0x15c425f8ea88633))) (q (q (w 0x2f41cf809505e2 0x3d415243738d92 0x1a0c1b98339024a 0x30b46c28179012a) (w 0xa9605e80a3020a 0x3a4c0a2837f18dd 0x15dc21882a9135e 0xa9462f854b192a)) (q (w 0x30b40bc801d0d5e 0x51605e80a3020a 0x107a0b8c66d02e1 0x5c462f88450bae) (w 0x4146168179028a 0x2f404a80a31aea 0x19b477386c48147 0x16b405141058caa))))) (q (q (q (q (w 0x2f0c0f58224828b 0x70405d83571402 0x2546ba80a3028a 0x2dc09081028147) (w 0x40e6ba80950146 0x40041778fa518f5 0xfc567856d0456 0x50c343800f009a)) (q (w 0x7cc1658dd90f7a 0x321420484b88287 0x36480087990ed6 0x1a1c33681430942) (w 0x2f41cf81031706 0xda46ba80950146 0x25604a8d750146 0xb8416080fd17f5))) (q (q (w 0xce416e81250f52 0x2f66d9812a8147 0x2242051c3390146 0xc5c4d188530506) (w 0xa0c4034103929e 0x40e08188051026 0x202a0a1c3171079 0x40f40814145973a)) (q (w 0x15ba081c095012e 0x247c15386a51fc6 0xa0c422417192ea 0x4024141c8371072) (w 0x2fbc1fa856e854b 0x34dc3ee84bd093e 0x39d424384f101ca 0xbbe0a180968553)))) (q (q (q (w 0x5145cb8b9d10f1 0x25c804810305de 0x516048903e8207 0x3946be832b1076) (w 0x3652177c167023e 0x5161cf81450122 0x202441180050295 0xcac0a288511102)) (q (w 0x411c13182ef1752 0x39d42a18e3702ce 0x25c08182a5161a 0x40e0b383ac800b) (w 0x25c35e86571a3d 0x1633680050bda 0x3ffa04ac0951085 0x20f204bc0e509ea))) (q (q (w 0xf646ee4145a06a 0x39cc0a242ef8bda 0xbbc002866d054a 0x12fc04a84f1090e) (w 0x2114102881c800b 0x200c0a58821108e 0xa0c5868097106e 0x59c1779009000a)) (q (w 0x25427884871c6e 0x10c2094005897e 0x351c2b74043883a 0x12fc68e8da70502) (w 0x11a400282b50cda 0x25c0b89046812f 0x12fc15a8e75165e 0x25e41e8095000a)))))) (q (q (q (q (q (w 0x1e6a0a2c98302fd 0x1c2a0a5ce7519ba 0x52c15489c307ea 0x12fc2438e750f36) (w 0x200c36480050cda 0x25c1cf8005028a 0x3fa45e74145812a 0x365a0a5c0ff06fa)) (q (w 0x242436983eb0c72 0x5c61bf8379168e 0x132c2628e4b2091 0x1d84763417f8b7a) (w 0x1b445a3890907d6 0x2932102c37f06f2 0x180c3da8e4b01f2 0x1b6438d8a85138a))) (q (q (w 0xa960b582e68507 0xa0e5428e590505 0xaa60a28b970129 0x260c154903306dd) (w 0x1404b8095073e 0x12643da8d008553 0x1892173c4c711e6 0xfac17380f90dee)) (q (w 0x52c0b8817f0b86 0x5c61bf83790b12 0x5c40008963044d 0x52e2c4814b040a) (w 0x5c640e897f0fd5 0xb6432084c10249 0xcb43608b810d2e 0xec41d68c3b0656)))) (q (q (q (w 0x5d40b8417f8b12 0x150c2a8854f02fe 0x52c152866d0506 0x3b244cc879e8297) (w 0x121c4e1883901ea 0x2cba0b8c3752076 0x1b641d885ff0512 0x39d471b854302ce)) (q (w 0x254101814b02e2 0x25c0a282a9000a 0x132a04bc461108a 0x39da0a2c0fd07d6) (w 0x5ac051414b8932 0x5c61d78ce68147 0x164238097000a 0x2a4204bc2891b21))) (q (q (w 0xdf4325417f8716 0x28045aa879e840b 0xa962788ffe8507 0x3c7a081c32b0205) (w 0x1f72154c1f30d0e 0x2dc77887d313ba 0x275a16cc005012a 0x18c413b856d07f6)) (q (w 0x121c8238611054a 0x1404a82d90492 0xa6a04ac849000b 0x336c04a4249981e) (w 0x1a7c1c086d6854b 0xa8455c822285b3 0x61404481bf0e5a 0x44c72142a180f6))))) (q (q (q (q (w 0x2f8c51d85ca85cf 0x3c2432a86a90d56 0xbbe1c8860d16b2 0x2da21b4c0771f05) (w 0x3294007436f8c1e 0xe96009821286e7 0x3eea1d7c5e119a9 0x2d1a1f5cccb0896)) (q (w 0x13c0fd440983be 0x223220fc5cd0b96 0x20fa233c88b000a 0x5bc7bc447b800a) (w 0x14260ba87ea8983 0x13c186450b907a 0x166e1b18cf48a7f 0x21aa2d6c5591a71))) (q (q (w 0x324a2e9c869003a 0x190c3608b6519ce 0x46a2f3c6a512ea 0xc14169822b00de) (w 0xeec5b281eb1332 0x2a2a312c6c1076e 0x1c5234bc841003a 0x1a5a34fc8af1ed2)) (q (w 0x163c69e46978b5a 0x300442b46bd9a3e 0x59c380c7f5101e 0x16b40ca8625032e) (w 0x11ea312c6a50d2e 0x127c35e4697803a 0x2dc34b88a309e2 0x1a944ba8625003a)))) (q (q (q (w 0x40a2312cae5032a 0x1a5c43988a31a3e 0x179c3808975003a 0x1a9457286250ca2) (w 0x6540cb81670b5a 0x18962ad8f308bcf 0x2b422f3c5e71595 0xd944ea83c104ae)) (q (w 0x162c61f885684af 0x174c2f0801d1156 0x19ac791869f12ea 0x1a946a983650d82) (w 0x16b42f38d4f031e 0x40243e388548d7b 0x226c44f80b70b16 0x19ac34f82570d7a))) (q (q (w 0x354c36085e10ba6 0x3c8c1b28d4f031e 0x1a944ba85ad0bce 0xbd46498d1c84af) (w 0xa9441f45ad8cda 0x312c1af88d8854b 0x177410a45d39ea2 0x227c4348061034e)) (q (w 0x20343f988551146 0x7440ff89770bcf 0x4545038309046e 0x342e9868909ce) (w 0x409c45746bd85a6 0x215c4558cdb0e03 0xa9435e886b1136 0x179a35ec2b10ba6))))))) (q (q (q (q (q (q (w 0x226c08a830903a2 0x1af432186630cda 0xac42e982a505a6 0x179e1f884d28563) (w 0x137c78e80ef130d 0x1c0445546bd893a 0x380435e886b10ae 0xac4545883f19b6)) (q (w 0x17e2158c5d3054a 0x137c78e8b1b0aba 0x59c09544df893a 0x95c26f88408ba7) (w 0xac615282b1107e 0x16b415844df82e2 0x2a8c18244df89be 0xcac1db8b6503d6))) (q (q (w 0x162c34488691bda 0x3f0408a8a06876f 0x18c1db82cb1ca6 0xac426f889b0d12) (w 0x10f421642a5854a 0x3dec36a42b188ba 0x117600e8840876f 0x13942f342a5854a)) (q (w 0xeec36144df8aba 0x32bc76983728b5b 0x1574272847307e2 0x179e4c7842c86e7) (w 0xcac5d183c91fd9 0x2bfa35ec5ed0d86 0x2bf4216870189ca 0x17cc2d68e408e17)))) (q (q (q (w 0x95c1b9842d15fa 0x95e79982a509ca 0x1a14269865b0ba9 0xdce34089fc854b) (w 0x15646978ced1db9 0x15fe27481950afe 0x246a2d6cb310859 0x19340a0470f8ab2)) (q (w 0x1364287856a8283 0xff46ef450f89aa 0x295426246198c32 0xcfc1d947119966) (w 0xcc475047138522 0x252c1cd4715867e 0xc0c184827905a2 0x1a042af8ba684f3))) (q (q (w 0x1c7603e87ea8e33 0x13c6294725827e 0x91c10947379f22 0x1dae28d84248ebf) (w 0x4a401980350b85 0x3ac69047939c96 0x45406647958cea 0x21ea3cbc4a505a6)) (q (w 0x22323ccc87d003a 0xa14731479f8032 0x1ed611b81f70f66 0xf143e1c2d11759) (w 0x30c08d47d19a1e 0x1fc62a18cb28fbb 0x67c31c83af0b51 0xebe19d82e105ba))))) (q (q (q (q (w 0x7cc1148e790d61 0x1444e46b18242 0xcec16d4867803a 0x30f4122821285b7) (w 0x17b479e41a38346 0x21ae48b855290d3 0x257a437c6a31639 0xe042d04871889e)) (q (w 0x23665da83ec90e7 0x23a62e08cc10b7d 0x49a482c1751801 0x150c71d490f8066) (w 0x248619580ba922f 0x252e1e0898b078d 0x12ca4a6c6750965 0x13d425a494f89ee))) (q (q (w 0x260e2ae8d6892c7 0x377a4d1c5591ad1 0x195435486ab1466 0x3c1a355cb270c1a) (w 0x38c25c49b5891a 0x2d5c0258b128973 0x43c39749c38596 0x27160728d048e5f)) (q (w 0x274e2c48f81197d 0x23424eac17b1579 0x14bc41a49dd8a4e 0x28461fe836e940b) (w 0x344239ac02d0e69 0x31fc20e4a1d8cfa 0x281e5128a069453 0x32a2512c4db0859)))) (q (q (q (w 0x9141d94a338cea 0x16344764a3b849e 0x298e1a382e094ab 0xb6a519c4a11465) (w 0x2edc17d42db857a 0x2a2e5738bac94df 0x2a461a0816f0765 0x2312550c5591b59)) (q (w 0xf2417083af0b2e 0xcec4678019135a 0x2ab615a82248b2f 0x12e2558c3f72005) (w 0x37c4b144b987b6 0x128406c84b692c7 0x13ac4954ab98cea 0x12dc0118a9e9257))) (q (q (w 0x6244b18cff027e 0x2a7e2fb8bc892c7 0x12a42978945096d 0x2b3e06d8136957b) (w 0xec2572c00901dd 0x1612573c6d90aea 0xa9c30f4aff831a 0x10046934b0d8c52)) (q (w 0xf0e57083c29637 0x30d23e1c7c3077d 0x1a5258ec187172a 0x2c343194b1f89d6) (w 0x2cc62ff8cb2961b 0x2c5e6598b170989 0x21b25a2c47f19dd 0x2842436c2a716ca)))))) (q (q (q (q (q (w 0x17bc7db4a118d0a 0x2d563448cf0968f 0x3efa5b4cc39198d 0x308c20c48f191e2) (w 0x2dfe2138dc296e3 0x62a5c6c48b1ad9 0x15941b9418b8572 0x5e41d942b98c26)) (q (w 0x2e5e3408c64972b 0x2425cec4011a95 0x454184409182f2 0x11425d3c68905a6) (w 0x2daa5dac06f07ea 0x1a1426b40e381c6 0x2dae7c086d489af 0x40e44af833f0709))) (q (q (w 0x1a6436b8cb304e6 0x2b925dbc7830ed2 0x31428b4ae5801a 0x90c1d840c58966) (w 0x253e333894e9793 0x1b846fa828513f9 0x2fb633682858d46 0x35824b0c9610dcd)) (q (w 0x2b744bb4bfb86fa 0xfdc5b84c0187b6 0xfaa5b8c4ed1b3a 0x9542fd43eb8892) (w 0x11261118255863a 0x17ee323864317b1 0x301e095801312a5 0x1a6a1e7c015079d)))) (q (q (q (w 0x1a6e26584c50c76 0x14ea0c6c18d14cd 0x5f2210c5410842 0x27c229dc68707f6) (w 0xc7417444a7894e 0x32c5a445418596 0x31e33980c70a82 0xc9c60e80c31691)) (q (w 0x1a1c06386610646 0x31e33982cb0b1a 0x16340fb8d090479 0x3a02191c0c70ce6) (w 0xc9e34383230596 0x71c2d3825f05d9 0xc8c1938d9b0ce6 0xb2c2c68687018e))) (q (q (w 0x7e457588ec818f 0x3c165858d0d0e 0x31e2c68f6f018e 0x5f2191c6731a11) (w 0x28b20bec6870802 0x43c59b43278946 0x150608b8b368803 0xb2c53e8b7b1695)) (q (w 0x203400e880e91db 0x215400e885693e3 0x228c00e88ae945b 0x9e013844494cf) (w 0x16cc40a81f30e21 0x6424884c51966 0x115428389f88b67 0xeac36b86d504d2))))) (q (q (q (q (w 0xcec34c8cd50872 0x2d26168898a966f 0xda2548c2971521 0x10e44fb436989f2) (w 0x141c34c86b70182 0x27de5b688d708aa 0x20e2607c55f12fd 0x2fac52f47958f2a)) (q (w 0x91435b4a5f9dda 0x32ca60ec33f0756 0x7ea615c8d704e6 0x11ac343804704fe) (w 0x1a7a616c5cb0ada 0x19d44b4469f8cc6 0x30d62ad891a92d3 0x247261dc38f1331))) (q (q (w 0x13c4498491d8ce2 0x189635486249263 0x2ac24d1c4a31345 0x198c54e4ab189ca) (w 0x2a7612b884a8cc7 0x24520adc66b02b5 0x1a0c17749158cea 0x312e0878dc085df)) (q (w 0x22e2626c64d1f49 0x176c5fc48b9921a 0x68e2ec81a2921b 0x1e4a5fcc4ed0271) (w 0x118442347938bae 0x319e2438c4688c3 0x10d40938fd31bb5 0x30c44434c6f935a)))) (q (q (q (w 0x25c2639c01d1032 0xaf417e89530412 0xeba104c0ff0032 0x3d845884c7b9ec2) (w 0x1544612884a990b 0x743cd83e7098a 0x1a646b24c938922 0x324c40c8809100e)) (q (w 0x1d5a654c491003a 0x14c42828cbf8aa2 0x20641f9842d0b66 0x7465486b11bd6) (w 0x177c3e0878d0f76 0x32142d885910406 0x4042358c9ff0032 0x206c355c6ab1a82))) (q (q (w 0x16344ff86b103d2 0x222416d88988d63 0x484649887711a2 0x32fa090c01d062e) (w 0x206c65485b30a62 0x3a649c01d1032 0x14ec65447d38fa6 0x1f4e3e9881b001e)) (q (w 0x324c654854f0b65 0x1f4c09088191036 0x86c6294121803a 0x70c09085b3988e) (w 0x163424386b1033e 0x177c3e0878d0f76 0x16c42c880190406 0x8244444121990a))))))))) (q (q (q (q (q (q (q (q (w 0x3b24637420990ee 0x153c65f46b18b22 0x21d44328e5f0a62 0x2e400747d3803a) (w 0x4840fa81f30d62 0x154438846b18386 0x1f4c4a98887184a 0x29aa388c491003a)) (q (w 0x3f4627830d0c72 0x21d62488ddb01ea 0x20e246acad111a9 0x17fc16880b910ea) (w 0x14ec11e83e7001e 0x2f8c6f58687171e 0x1eec3e0858d0e22 0x642c882030bbe))) (q (q (w 0xb4446a453b8b62 0x165c5f18899047a 0x14ec43b88d10412 0x6f40e185b30d62) (w 0x121c00e868b033e 0x484642858d0b62 0x165c55688988a77 0x2e4c0f9887711a2)) (q (w 0x1aac10445b3803a 0x16342d8868b0b66 0x14ec4ff8121190a 0x208c15a8ae88413) (w 0x221c63d853510f2 0x32143e981ef003a 0x177c3e081210412 0x16c400c85910406)))) (q (q (q (w 0x321410487d312e2 0x164410185df0f82 0x14ee09085b10032 0x26b4298801b07a1) (w 0x14ec3888971110e 0x1dc43dd801d0fa6 0x164410185df0f82 0x48464285b10032)) (q (w 0x249432041218412 0x2db46ed837501ea 0x212a29dc4910d32 0x17fc29d85b3803a) (w 0x7cc3438b8f07ce 0x1e3410481211bd6 0x6410185df0f82 0x3f3a090c5b10b22))) (q (q (w 0x1544749853b0a62 0x744258491098a 0x29541f385b10b22 0x1a1c2c685cd0bfe) (w 0x17bc01389fe8413 0x15c40c08580804f 0x201c6138a088a77 0x1edc4d68c7b109e)) (q (w 0x15ec2c084fd02ce 0x1aae243853b0b22 0x3bb407a897316d9 0x3be410882bb1bb6) (w 0x6c00a85df0c82 0x1efc3c487cf0002 0x1d543c387571412 0x1a6429884910032))))) (q (q (q (q (w 0x2c5c2a78551135a 0x1a1c10481d10b66 0x16342d885910922 0x16c428f86368413) (w 0x1aaa108c4911f36 0x8442a1854f0a6a 0x12447cd85310242 0x150c29a853a8423)) (q (w 0x74108884a8d57 0x1ac61f98c2c8423 0x51a388c3d5168d 0xbc0078ca10c9a) (w 0x150c41283e71df2 0x124472f8205150e 0x14c440185050b62 0x26b23b8c4911f36))) (q (q (w 0x3023c6c0031412 0x1d04060cfb90626 0x1e243e786410f1a 0x1e1c3ac87570f06) (w 0x16c43b888790e83 0x14c47cd85050a6a 0x15f23acc4910d32 0x1d642bec4fd0f72)) (q (w 0x14d431b85430d56 0x16c424385710a0a 0x1d662488f9b0a62 0x1ac22bec5710af9) (w 0x18dc2a1842d0c1e 0x3e6c29885b1090e 0x16cc3ac851f0922 0xb5c3398f6f0e22)))) (q (q (q (w 0x16342c882090422 0x350442642098242 0x846104858d085a 0x18b42e68277083d) (w 0x1c4433980268d63 0x484243821107aa 0x4863549030804f 0x8240138211909a)) (q (w 0x82629a881c804f 0x20dc3acc5db108d 0x200c00c81e90ee3 0x176c61847b7804e) (w 0x2f4441d47bf9126 0x1ede2c887b70f83 0x31ba3dfc7bf0031 0x376c00c85b51d12))) (q (q (w 0x2a4441745b581fe 0x160c69487fb0312 0x1f4e2ed881509fa 0x214a427cac50761) (w 0x213c429c8930bb6 0x17c46928289055e 0x156c37083751336 0x213e34186250d52)) (q (w 0xb222bec5350af9 0x190463d878d0182 0x1aac3c487cf1126 0x10943c387570f06) (w 0x1a642988f9b0c6e 0x164424384911196 0x1edc1788505004e 0x2bb438a8fd68183)))))) (q (q (q (q (q (w 0x1e0c05386030eaa 0x70447285a8814f 0x178441b88390593 0x31ec053833f1e76) (w 0x14c400c85db0b22 0x3cea38ac4911f36 0x2ec164832b0bc2 0x1aac38a883c8593)) (q (w 0x1c5628280c1090e 0x1c543abccd11965 0x213406084910032 0x7454e88968183) (w 0x74060884a8e2b 0x121c00c87b7109e 0xb6c40540c1804e 0x21e23dbca8d100e))) (q (q (w 0xf9c3db886518f6 0xf5415a8221082e 0x8864ff81c1033e 0x3f943dbcc311111) (w 0x206a403cb450182 0x3045a288071fca 0x1efe3df8878900f 0x113c2ef87bb1849)) (q (w 0x6472f8a870b6a 0x261437145b58922 0x1fbc309856102ea 0x1edc3df85b5085a) (w 0x16442d980c1004e 0xad415b82211006 0x16cc24388070512 0x214461888048443)))) (q (q (q (w 0x2cc459742218442 0x16d624382b50d56 0x29a2efc5910f81 0x202c641837d183a) (w 0x202440a88050b6a 0x147c2988f9b0bbe 0x164424882210d32 0x2f42053c5b3004e)) (q (w 0x176c40a88830b22 0x29e0138019014e 0x10b2110c027108d 0x3494309825313fe) (w 0x16d624385f1146a 0x248443b45df853a 0x22640ba85970766 0x2e3414482b50ffe))) (q (q (w 0x1ede2d9868b165e 0x21dc05d8a750d65 0x1aca3ddc68b0b2e 0x16cc3dd889900c6) (w 0x185c5a2842c8d67 0x206c35987b70546 0x176c05380c110c6 0x2f0a30bc0190442)) (q (w 0x27fc5a2821b1c52 0x20dc2ef86830fb2 0x30430b85b51336 0x6411085db014e) (w 0xb2463d88388437 0x12442d9821b014e 0x31ec3a04221907a 0x1a6429885910a3e))))) (q (q (q (q (w 0x20da164c4911f36 0x88442982c90bb6 0x29c17880270032 0x18da053c5b30436) (w 0x3e6c05386ab0eae 0x6410d851f0a62 0x29e2d984870922 0x403c1ea8b8b0859)) (q (w 0x1d5c1f3879b200e 0x3040138491098a 0x6405384fd0b66 0x16cc243857c8437) (w 0x86e10d8543014e 0x1f4a110c1e9014d 0x29c08f80190a86 0x9c10d822110ba))) (q (q (w 0x111c31b42218b66 0x401c1ea842d0a62 0x147c11084c507ce 0x29c2d980c10922) (w 0xc5c44940c18436 0x9c053821b0182 0x211c2eb8845004f 0xf247fe40a78032)) (q (w 0x376c1f389ad024e 0x7a60f488028183 0x218210dc0271329 0x86a110c8c30bba) (w 0x2d6462341e983d2 0xad4623884c8437 0x359a164c0a7090e 0x31ca2bec4290ade)))) (q (q (q (w 0x7a408f85350e2a 0x2db444345b58406 0x155477183750c96 0x1fc4419455584be) (w 0x15542fe857d0a76 0x1b24013801d097e 0x29c63c84870c66 0x17fc1cf85b50302)) (q (w 0x15c40f482b5165e 0x14c435586368a77 0x14ec110851f1f36 0x121c248801d0032) (w 0x88605385b1004e 0x3cec66a83310ea5 0xb847c9453b8d32 0x1ad42f482450496))) (q (q (w 0x1f14320878d0a76 0x30943aa87830f12 0x1a64298889117a2 0x14ee248851f1f36) (w 0x30468b83cd1359 0x147c7cd8531084a 0x212c0f484870922 0x14ec46140c1803a)) (q (w 0x9c00e82210182 0x3060f480a70b62 0x195451f82770b99 0x266c7aa42218cfe) (w 0x8845938f090a86 0x7a4243860d188e 0x14ee060884d014e 0x222472f8e8b150d))))))) (q (q (q (q (q (q (w 0x147c0f484910ae2 0x7406088d10a62 0xb2606082c883d3 0x22642cb8e1b10ed) (w 0x7a415781f30592 0x743458e7b11a2 0x30405380270032 0x183451a40278a76)) (q (w 0x121c053853b004e 0x29e23b846a804f 0xd1479d824b1281 0x284456c8fd88183) (w 0x7444f41e99562 0x11de56883048593 0x225444580271119 0x155661982128a77))) (q (q (w 0xbea2bec3dd0b55 0xb92189c3130622 0x35c6c4459781c2 0x70420286b08b57) (w 0x342c2c686850b96 0x131a202c6731f6e 0x16d607f8a871fd6 0x22822efc48d1935)) (q (w 0x220a2f4c01d000a 0x113c7cb46178d12 0x11342258cb28d57 0x2664126823c8897) (w 0x93618382d12056 0x1a3a226c077159d 0x2d840ff468f92ae 0x1ace24f8d1e8d63)))) (q (q (q (w 0x389a38ac4ed193d 0x70c116474180f2 0x8ee11d8a508ea7 0x38e071865f15ed) (w 0x34da3abc3f71e55 0x31fc20a4789893e 0x4442768dae8f1b 0x1ede16589ca8f37)) (q (w 0x309c6068bbd0ded 0x16c14d47bb82d6 0x1bdc3a3829b8256 0x27945f589f50dea) (w 0xcbc19e80fb01ee 0xcbe0bc80911a66 0xcba19ecc071f61 0xcbe69980fb0f76))) (q (q (w 0x79439c87d71dd9 0xc547358f57085e 0x10bc52f47bb97ae 0xdf434c8b6d0662) (w 0xcf412187bb0486 0x27945f58d3301f6 0x5e4048837d1782 0x175c6244091865e)) (q (w 0x494541812a867b 0x1efe06f813e8f77 0x98613084430bf9 0x110e2f28f251e75) (w 0x25ba3e0c54b1855 0xf8425a47d38f36 0x1f6659f8d0e87c3 0x139a3f8c4651471))))) (q (q (q (q (w 0x1e41eb44e78cca 0x199651d8f3a87af 0x201e11e8a3f143d 0x1146245807f08a1) (w 0x1d4a059c08d0165 0x1a045f6475380f2 0x30bc63b82fe909f 0x21461be81d90bb6)) (q (w 0x3f22429cb8b2021 0x3c0474748638bfe 0x2bec1e2486581fe 0x21b454548758782) (w 0x21b615a835f0cde 0x155243bc95d1751 0x2bf47e5455583a6 0x10f461a842c91ab))) (q (q (w 0x23e427885851a5e 0x1b0c12a862e887b 0x2b8c41c48e58be6 0x18342c6841e91f3) (w 0x29cc41c441f8cfe 0x249670b88ac9243 0x86a4abc44f0b7d 0x15e4472421b890e)) (q (w 0x18344cb8b27085a 0x15e63518e170242 0xdf40ec8c910da9 0x25be002884a91cb) (w 0x10b24b9c0f71991 0xc8a4c1c9a31306 0x194447643238b1a 0x1416446498c92)))) (q (q (q (w 0x2d624680b48593 0x10624c2cf7f1281 0x4445ce49959802 0xdc61b88838932f) (w 0x19d4098812d01c5 0x4b61658dbc81c7 0x4c655c8d2d001d 0x18de2a58f9b0c6d)) (q (w 0xefc4cccae10335 0x210c74c8e9a935b 0xd7c43683c69397 0x2b8c4e5884c93eb) (w 0x13ac4fa887506ea 0x13ee41c869509f6 0x1e6243ac0e911fd 0x213446b884b0d8e))) (q (q (w 0xdd4568838d1d32 0x3a6436c48ff8656 0x21024e5c3750d92 0x149c44d49ff9436) (w 0xdd477a8bca9437 0x18ac2ff89cb1436 0x23fc1b1825f1096 0x13ac66d83c5078e)) (q (w 0x39c442048ff8d2a 0x209a1c5c3750716 0x212c4e5c5270a5e 0xf041a983511437) (w 0x336c47f8bad0716 0x212a1a8c69509d6 0xd4427d435388ba 0xe2e354842c86a3)))))) (q (q (q (q (q (w 0x30dc3a883511005 0xf06495845c86a3 0x2dc07f8e5d1141 0x1e6442a889b057a) (w 0x24ac1e08cdb05ae 0x149c41f43c18d1a 0x13ee29a818089d7 0x212c1a884eb107e)) (q (w 0xf0666d87510782 0x215629785351139 0x215441f85270301 0x18844e685fc90ab) (w 0x215247fc47f0822 0x269a42accdb15e2 0x2736004806f039e 0x287e420801d104d))) (q (q (w 0x18c42088f41134d 0x80452882810656 0xb5c1a485f5139a 0x1a3453f8695056a) (w 0x38f4208820a947f 0x28fa105c2b50c66 0x212c53f820b0bda 0x1a541a886c910aa)) (q (w 0x74453420b8782 0x215653b894312aa 0x2bc445385271179 0x250e66d88551096) (w 0x1bc100899918a1 0x105a4aacaf100fe 0x17f44e68cdd087e 0x25544d3825d18ca)))) (q (q (q (w 0x23fc1a486310502 0x19dc34a8b1f056a 0x26b221fc4cd1a26 0x27fa266c48b071a) (w 0x269c266825918a2 0x18cc31584110c2a 0x82c42a8943087e 0xad466d8b1f0d2a)) (q (w 0x59c3a883c115e2 0x1d4440182d706a2 0x212c29384fa8417 0x19344ba8cdb107e) (w 0x82c1a888391492 0x3ec71089528417 0x28547cc838101ee 0x39b413a435183b2))) (q (q (w 0xe0c136860303be 0x10fe6038baa8783 0x180c0ef8beb04e9 0x25b2136c38304da) (w 0x51e3548563028e 0xe1c13ac3350d8d 0xfa429587830ed2 0x3bd426384cb092e)) (q (w 0xaf407f82fd03be 0xc4c1358dca870f 0x257a189c2fd05f6 0x36b2266c26d1e9a) (w 0x9c227dc6810ac6 0x104a319c4fd01ca 0x4346a8476987ea 0x2043b3485581a2))))) (q (q (q (q (w 0x250e1608f0e91ff 0x1d4c1eb87410bf9 0x121c12b82b51a4a 0xc0c11d8a0687af) (w 0x8ee56886890f22 0x32923a0c7c31dd1 0x8ec2728487099e 0x34923a9c25700a2)) (q (w 0xfdc65247918776 0x25565c4861e8f87 0x25d61f8855d08d5 0x25d421685590af5) (w 0x2644aa862f0bee 0xee45688391071e 0x245298741032e 0xf5c24387c30d12))) (q (q (w 0x255431743b989ca 0x2b441c783b504be 0xeec3e843b5890e 0x1e441e245f7854e) (w 0x97c3a98d388c5f 0xed42fb862e8ea7 0x19643ec45f78d12 0xe442af8adf0dc6)) (q (w 0x1d4c2fb462f8d12 0x1f0c31786890e82 0x17de27283d7090e 0x18bc2fb83b50771) (w 0x121c27287c307ae 0xee61a38f3a876b 0x20fa2fbc3471039 0xacc54f462f804e)))) (q (q (q (w 0x1e4631788408ea7 0xe443128d490859 0x12d400f8aee8c4b 0x20e23e1c3db09e2) (w 0x9c45347d1962a 0x1f0c3c849559166 0x9c41343b5876a 0xfc18147c39052)) (q (w 0x11a473a49758082 0x33844ccc2b5165e 0x26b63c88e37085a 0x26b471b85712035) (w 0x7cc55649ad8f22 0x17f411b825d0c3e 0x95c15a8b2f1a4a 0x7e42e48b18939b))) (q (q (w 0x345328b9883f3 0x106c2e880830c8e 0xee440045c98d0e 0x3d409288191036) (w 0x2aa457784b1019a 0x3c041883905a6 0x17241fd85c71d0a 0x17842fe825d04be)) (q (w 0x16140b3849f19fa 0x1a1c73a85130a22 0x273412b8a3903f2 0xc5c4da842b0d66) (w 0x2eb2041c48709e2 0x20c69283bb02fe 0x121c27885850c4a 0x20e73a85130a22)))))))) (q (q (q (q (q (q (q (w 0x2c340fcc2370bf9 0x95c51c80830c3e 0x1acc2158625090e 0x20e1da8791135a) (w 0x45456d8aa11831 0x289212fc68909ca 0x1a2427281171346 0xee412f800e8773)) (q (w 0x8ea041c3b50106 0x95c031875315ba 0x1443a9823a80c7 0x9c2028cadd04ae) (w 0x9c450423b89e2 0x270c08d43b9915a 0x65406187af0ade 0x33f45648afd0476))) (q (q (w 0x1e44214842709e2 0x1d4c38f861e8777 0xad43668c3b165e 0xa04544442b884e) (w 0x31d4350893103fe 0x2b9416984a10856 0x15bc1c88b5701de 0x2b2457e823b032a)) (q (w 0xeec3c884f119fa 0x20c213842900a2 0x31b441c4051876a 0xed664388388107) (w 0xbd617a835f10ed 0x32ca1afc7650709 0xb821c2c54d0c0e 0xd1479d824b8496)))) (q (q (q (w 0x10ae636883e8777 0x12742708c090261 0x10ac40e41318cea 0x212c41c85270a5e) (w 0x3a215c0511086 0xbd421544b180d2 0x2f4c42042f59072 0x2d9467a8ad08857)) (q (w 0x69c41b438f871e 0x1b0c2f088451c9a 0x24bc34487408a23 0x17a445645c7871e) (w 0x17f600288408b93 0x22a2288c5110b91 0x171c288460790ce 0x36941c7892f05ea))) (q (q (w 0x20a4294889a8a23 0x189c65383e70996 0x181c77886c31d32 0x44c09789cf0852) (w 0x1ecc0bf814d01ea 0xefc1598bad1eee 0x5366d28acb030e 0x1b0c06e86230b95)) (q (w 0x3244a8811b07ee 0x2eb43d982d102fe 0x53434383bf0566 0x34fc3a9842c81bb) (w 0x37432a86a5189a 0xe3c02885110d0e 0x114245809a81bb 0x19741438631061a))))) (q (q (q (q (w 0x2f8c30881f718f2 0x30fc455409b8d0e 0x3eb440a414d90ae 0x3bba0bfc8051026) (w 0x5b4092812b0062 0xace45a885b105a 0x5b43c982270359 0x276442e881f0b12)) (q (w 0x6b44ec8858835b 0xd9419590090566 0x5320d6cb6504c6 0x18ac2b685e107ee) (w 0x6b430881f7016e 0x2d9415382d7023e 0x26e153809a829b 0x215c4558ebb1879))) (q (q (w 0x39340d38a2c835b 0x17240d680050592 0x1aec5518660835b 0x1a242c7832b0d72) (w 0xace4e08306844f 0x1a2476f8113044e 0x2d9404d817f035a 0x1a2408982b28137)) (q (w 0x20144ec881282ff 0x89e25d8606835b 0x3d12159c2c91155 0x22cc42b86d30c72) (w 0x7449688a68853 0xacc07a8429000a 0x89c2ff82810606 0x5fc0b386071d32)))) (q (q (q (w 0x26c2f081ad1596 0xcac1c78051029a 0xbd406e8b65054e 0x193c32e87d88137) (w 0x17b40ad8a5d0c56 0xbd416b809b0cd6 0x2d941538363071e 0x14cc0cd409b81ba)) (q (w 0x26c2c581eb1f5e 0x14406e836516ca 0x3762958f3e8137 0x3a8a0a6c73b06bd) (w 0x1dbc70a415b865a 0x129c216417f9042 0x89e5798806835b 0x1d12153c63919a9))) (q (q (w 0xa9c16e435f867e 0x13cc3338958854f 0x10a61cb8b0e871f 0x592003c0071071) (w 0x14bc41144a794ea 0x7e60fc862c8a23 0x1a52299ca47186d 0x2b7449444ef89de)) (q (w 0x171e00e874e8b17 0x3a7a039c0730961 0xf8421644b18a8a 0x15161bb8aba87c3) (w 0x3d430fc1d1192d 0x12da311caf91456 0x358c41c4625893e 0x1ae65fd87f28cc3)))))) (q (q (q (q (q (w 0x20a235dc0ff1081 0x21aa366c88d0682 0x74446471f88aa 0x7446f147659116) (w 0x6b616a81ac8f67 0xb566f28bab11ed 0x28ba3ecc7f10859 0xd7441c47f187b6)) (q (w 0x1c263848ef286bb 0x26423f9c0df04e1 0x138c09c480789c2 0x2e6c41c481f81be) (w 0x235c6f28bb690b3 0x21762a88ee090b7 0x36aa433c70f0859 0x165416f492987e2))) (q (q (w 0x3daa2cac63d0c76 0x32e45e646658cca 0x254634082b917da 0x20e2478c37d11e1) (w 0x362c36f495981d6 0x2dd441c49a38c2a 0xb3e1678838935b 0x99c3d48fc705b9)) (q (w 0x129a4dac3ad0766 0x6441f40eb81d6 0x23742de8a0e894f 0x5ac3d449c19d96) (w 0x33541208720939b 0x1c8619b8a3b0766 0x20e24ffc11112ed 0x6e441c436786ce)))) (q (q (q (w 0xbae17588388373 0x20e20e2c1c51071 0xba441c430b8616 0xd3e1a7883885d3) (w 0x20e21adc35b1071 0xbb441c40e581ca 0xb96172883885db 0x20e2077c2d701dd)) (q (w 0xb5c07940e781ce 0x35606a883881e7 0x20e2068c0d11071 0x38441c40d981b2) (w 0x3b6076883881c3 0x20e2337c66f1071 0x19cc41c46758cea 0x6fe0df88388ce7))) (q (q (w 0x20e2165c2cb1071 0xd5441c42cd859a 0xd5e1ab883886ab 0x20e20e0c1c11071) (w 0x72441c41c7838e 0x72e16b81ca8393 0x20e20e7c2d7039d 0xdac41c42e385c6)) (q (w 0x244e489883886d7 0x20e24cec99d1071 0x2dcc41c4a0794ca 0x289e5138838944b) (w 0x20e2516ca751071 0x2ddc41c4a0d941a 0x28e65ab8838945f 0x20e23b6c76d1071))))) (q (q (q (q (w 0x2b0c41c4a3b94fa 0x28065008838947f 0x20e2523cb4b1071 0x2d4441c4a499682) (w 0x29765a1883894a7 0x20e252fcb251071 0x2e1c41c4a659652 0x29ce622883894d7)) (q (w 0x20e253acb5d1071 0x247c41c49019202 0x275e4eb8838923f 0x20e253bccbb1071) (w 0x2e7c41c4a7d96c6 0x2a0e5ee883894ff 0x20e2544cb5b1071 0x361c41c4a8b9a6e))) (q (q (w 0x23ee47d8838951b 0x20e2548cda11071 0x33a441c4a9d9c16 0x239e47388389547) (w 0x353237ec6fd1071 0x327441c4aad85ae 0x2b0e70788389577 0x20e2562cdcd1071)) (q (w 0x25e441c4ac99b8e 0x2b2e742883892f3 0x20e2567ce611071 0x33dc41c4ad99d1a) (w 0x2b8e723883895bf 0x20e2574c2d71cf9 0x2cf441c4af39706 0x2bee809883895ef)))) (q (q (q (w 0x20e2586cd551071 0x1d9c41c45938b26 0x1c1e38388388ecf 0x20e23dec7bd1071) (w 0xc6c41c4b0f9622 0x2ee05d88388637 0x20e2536ca6d1071 0x23f441c47cb8f96)) (q (w 0x1cb6396883891fb 0x20e24b3c9671071 0x3dbc41c4b119f9a 0x27164e28838962b) (w 0xd2205bc2d7016d 0x194c41c434985ae 0xaa615488388ca7 0x20e2141c2831071))) (q (q (w 0x411c41c4915922a 0xa861508838962f 0x1eba334c6691071 0x2ae441c47af85ae) (w 0x25364a688389573 0x20e2397c72f1071 0x28cc41c4ad795ae 0x25a64b488389467)) (q (w 0x20e24e1c9c31071 0x23b441c40c7818e 0xb5e16b8ae491db 0x20e23c4c7891071) (w 0x1edc41c4405880a 0x165e2cb88388f6f 0x20e2572cb851071 0x27d441c412d825a))))))) (q (q (q (q (q (w 0x4c6098883893eb 0x20e2324c6491071 0x21b441c40e381c6 0x21de43b883890db) (w 0x20e242ac8551071 0x18cc41c48ff91fe 0xc8e19188388c67 0x20e2560cac11071)) (q (w 0x3ac41c4b1997ce 0xf344dc8e5881d7 0x540098a7a879b 0x228c29988a0802b) (w 0x2c9607d8fc29073 0x235a2bec58d0af9 0x1c7e34c86d50e3e 0xb82594cbab024d))) (q (q (w 0x141c4354b319666 0x2cce0d082e090d7 0xaf417e8f0b1e8d 0x2cfe1c08e20967b) (w 0x68450a83811679 0x744564b3d834a 0x1f2c15448399072 0x2d062728c7c8553)) (q (w 0xd56166835505d9 0xd7a4b1c4f512c5 0x34ec47a435f8662 0x133c10f82789687) (w 0x17fc20e84130c5a 0x10b441b86d307a6 0xcec79d85e113b2 0x87e34486990a86)))) (q (q (q (w 0x18c13cc9d910bd 0x116c1a380511182 0x12741e9894d129e 0x2332031c4e50016) (w 0x35cc031841380a2 0x18e24e83d3129e 0x201c03180511061 0x18e24e83d3129e)) (q (w 0x1440078d3b1061 0xe3c272849d1812 0x95c1c78412899f 0x23041eb82788827) (w 0x133c55d834708b6 0x3024028800f0826 0x9e61c784e5093a 0x18e13c806304bd))) (q (q (w 0x137c272821f1089 0x15642af849d0d12 0x35cc41e884d1096 0x3b4c12f855f08fa) (w 0x18c22d84e51572 0x97e6b9884a843f 0x9422285e1054d 0xf4c4a6833b001e)) (q (w 0x18c41e825f093a 0x302410f847d0476 0x219a012c4e5093a 0x1a2426f806389ca) (w 0x3432012c025093a 0x97e1fc821f995a 0x9e642585f70d8d 0x2d0c11d438f9076))))) (q (q (q (q (w 0x1274498864304be 0x97e272847d07a6 0x25346b98025071d 0x97c27283d3093a) (w 0x136c062842c84bf 0x190c3268d2d0f5e 0x31612f849d09ca 0x4645508c1909b1)) (q (w 0x16b208cc4e51306 0xe3e1fc84e509b6 0xf5e1c784d11ce9 0x4643218d2d001e) (w 0x97c012849d09ca 0x15640628dac8827 0x2ae406184db085a 0x104c12f84e5001a))) (q (q (w 0x3c088838e818b 0xe3e12f8ef101a6 0x34ec007825f07ad 0xe3c06280d709ca) (w 0xe3c06280d70232 0x9612f8025093a 0x190c4c187db0969 0x97c24e8025096e)) (q (w 0x32428b40c589ca 0x31421685591b5a 0x12dc321864509be 0x1274272825f004a) (w 0x31615a8d24804b 0x4666e98a810995 0x2f9212fc8651d9d 0x158c36e438f8c7a)))) (q (q (q (w 0x36921ebc6810d52 0x103c26944139dfe 0xfb41c7440f9ee2 0xe3e0ec8a8f05f2) (w 0x111652784310f0d 0x210c41d82571079 0x11f61bf83831096 0x1692267c7c31061)) (q (w 0x4da1eac3d50bde 0x134603684ed0222 0x254c15f8ba51b91 0x17402b8a031db2) (w 0x15e0d385dd0432 0x17ac1a587630f99 0x137e3a4895e80bb 0x16a202cc0590431))) (q (w 0x95431545ad8382 0x9cc50a45f79526 0x21bc455462d84de 0x1ebe16782e88ec7) (w 0x3d1a3a0c92f0e81 0x221a1a1c3330686 0x1f8a3e6c823068e 0x1f8e6ab88df09f2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,8412152194057900466201),(10,46732801024005),(12,66527433515093),(14,16979255381),(18,15101255893),(19,123703179010133),(33,118761216049287),(40,123708011634809),(43,299612016839578365799296213009),(44,3837138962656105013255),(46,307042075775552169938994429980),(49,123709488218316),(57,9799082121),(65,959372835784204340),(66,9187491944945446731924),(67,631406548532830796058300022920),(71,7564011842069356322970),(72,38387158345440414719606809),(73,136346421878869),(74,139104865656919),(75,797206957395509303),(77,1144053406526529657),(78,13825794191),(81,30226355516597670351446041),(83,8781663611061588770958),(89,62871706577752443885592718),(90,8301827554674377605256),(91,1139537709519003701),(93,1031427681043161140),(94,270245116848054277),(96,572025875844210733),(98,129757473153193),(99,127008962437172),(104,84122639949876),(106,86321663205428),(108,117107988783156),(110,38388006958739093681815596),(112,84122639835188),(113,7859002109165579575348),(114,117108257234996),(115,86321663090740),(117,7859096689706898915380),(118,117107988668468),(119,5756068780064155664437),(120,7822243731756700311687),(121,7822122130718134927413),(128,1787976884513071108),(129,103914653884478),(130,9335115475617956929572),(140,8522967770889374326806),(142,959372834844647476),(144,140203236532443),(150,959367336950964276),(152,118211795673140),(160,1130522268155822230),(161,15100747840),(162,463922444504342535),(163,9408825884121121398916),(165,51682885181459),(166,2361467000100808409132),(168,122608030015634),(170,100616052645952),(172,1148557009576845495),(173,4362559541),(184,139103590588585),(190,1040455773166428295),(191,14905541204447678767136),(192,106113677393948),(197,869299194304897169),(198,123709353599121),(209,463926289976598566),(214,74357940935334443680751763),(217,722988418740655753939327975428),(220,95119098552372),(223,92919806599220),(224,125905424130100),(226,95118292983860),(227,125905692565556),(228,125905155432500),(229,774711505958502453),(231,1026915284114505781),(237,4464575992130506661895),(241,468430992874053709),(243,1148548760823390391),(244,127008962781399),(252,76171108312835801694470319),(258,8522967767039607234585),(260,10470006869),(261,2040001),(264,127008694296702),(269,140203236532417),(271,609131789255725618004038811783),(272,9408970011955728621740),(275,631423173033967643205599420588),(279,68726724984883),(280,1819489987813892140),(282,220455974060076),(285,123709353992340),(292,2140043014223769698320),(293,59927410679853),(294,74357940948836445060407446),(296,572024227247915055),(298,12819341489),(299,139103321989303),(301,9408978988914521120918),(303,314468205850217692773788885014),(304,138554371768461),(310,572013781216280623),(312,118761551667348),(314,68723436609589),(316,138548934533173),(321,139099899207732),(322,1148557009711169758),(326,125907236135081),(329,139103590449316),(333,752682354924100121503320973317),(334,140202632208556),(336,6235706646177697013812),(338,71939609662750368669941926),(339,563009331411779637),(340,77077544220446314779017268),(344,130306759336135),(345,1139536064412590180),(348,140204712845519),(355,1139516819335446580),(356,1139536058171293783),(357,12282388532),(358,12550823988),(359,12013690932),(362,65965515379698897883999027741442908164),(363,702645114753835061),(364,69825297080375),(365,562985691240636452),(369,103914923008052),(370,103365100077108),(371,1040449725516931225),(372,1098981675118002228),(373,1098976176620339252),(374,9002857882567748780084),(375,140203236270263),(378,106115153993780),(385,104465886920854),(389,1107989974219931700),(393,307028474806638644704122732566),(395,15101075609),(396,117112150016204),(397,604172774658065048909860995124),(399,8522967772538641850423),(401,127008962355252),(403,76473634987712128990503090),(404,3557064723),(407,4685909879623900176409),(414,544994935452770372),(417,151045309478398148029513392132),(420,8744783608421733941301),(422,140204713083085),(423,106115557187636),(424,4685936895723972141081),(425,14362312789),(426,9002853371271070253108),(427,139100906020916),(428,139100905914525),(429,106115557072948),(430,106115556941876),(431,1842040971433844782),(432,9408866404422468894877),(435,103915459944500),(436,117108257243269),(437,139100905775156),(438,1148557005885464733),(439,1108012517295775942),(440,9408969986661927780404),(441,1148557009174118615),(450,572025878662996015),(451,20937876489857849469331680205572841497),(452,69827377356839),(453,140204578554060),(454,140200686117036),(455,54168150453875744470435608291942072345),(460,77078356160941473930887350),(466,3837138962656239099909),(468,88255274419400942389862404),(471,1031432075196506165),(474,1139548157161881652),(475,4685968447862754230310),(476,8486515701484524347494),(477,69827377405997),(480,4685941425712012869679),(481,7121298993149788815517),(486,55531041890309),(487,1459212463857246217),(490,134155788370125),(491,140203706245335),(495,1139514613868953628),(496,8043753310768690528389),(497,1031448573979041925),(501,468430991934496847),(511,8191327264457945718919),(512,1040432131183157383),(514,71939794170730649237241908),(515,9002970490152968298644),(516,4058752127208975163439),(519,4990057139416048119476405323202697),(521,139103590424628),(527,9408879935012090527912),(528,1567320846488993820),(530,224306412503116),(532,1148544910854865071),(533,16980295892),(535,572024229395554366),(536,53332622811168),(537,220698924347031577),(541,1139529467276435661),(542,1148557008301629600),(543,14646962521644095184919),(545,4686036001857030864941),(546,240188780698889948748083937284),(548,7047507509406495703176),(549,69827377635407),(550,7969714102104837243013),(552,1031441425945141393),(553,38387453479846891496267846),(557,15369691349),(558,16980295765),(560,126459139006569),(563,9335016377178527531072),(571,9076667379610442629286),(573,139096341798996),(574,572025328839942191),(589,14757823148216879308818),(595,116556353568855),(600,53332421566486),(602,118761551593620),(604,9002984002601855688837),(605,8781713125361339580448),(606,9408979012007151444116),(608,292763115588919313),(614,21103969142102152850809888762241630252),(615,9150598488138068492316),(616,968361891083747463),(618,999917878962077846),(619,8523395679932775022742),(621,123709488226454),(623,2576168106353119658521862110281760),(627,136904567431383),(629,14228103265),(631,16711868569),(637,1148538315999994006),(641,4685909891720541642777),(644,79169199546393),(645,105562780213273),(646,292766964148019217),(647,628947897159993720095716720790),(648,819740902477799478),(656,47830903496723),(665,2040039),(669,9150598488138068787264),(671,74356280566225577106915463),(672,1040449723704950919),(674,562985691509088288),(675,1783495277937418316),(682,3837170492802037260324),(683,1148544913472413864),(692,139653010940118),(694,130857387475110),(700,1148557008704381089),(702,1099005318040682629),(703,123709488111769),(705,1013431976445812881),(709,8523368657784919220356),(713,9408979010356273111092),(714,55531981676597),(715,846766900167876660),(717,16980123821),(719,69822218338743175975985174),(720,69826370846779),(724,129757741613220),(725,1098997070629675155),(726,1062975419295539252),(727,21103522817663573781386730943262277636),(729,8322211925),(730,252566972055261711015891640326),(738,8486529200182671515712),(739,6510272597),(740,1139537163924217958),(743,495452590638030889),(745,10804731912),(751,8301823051074750234764),(755,139102852333756),(756,1139537157682937943),(763,9408979023553500119229),(764,9335083945472965648590),(765,140204176105638),(766,139102583955577),(771,1139533865389334624),(772,13503588675189469765710),(779,1112515566226948150),(780,1148544913740849359),(782,1148541613930717359),(783,8523395679381877866535),(785,571995401465826033167269027893),(786,1098998720098902164),(790,61026586763311),(791,123709286195287),(793,1013427027905290292),(795,314474552673922236670552981580),(804,7785390790849267400756),(805,8522967767039405907993),(809,9113718510236822872116),(816,1121499673254854708),(817,139104933036245),(818,122106193817057960648998944),(820,1121520014555553844),(823,16980549684),(825,16443547700),(826,16443416628),(828,9002984003701568995476),(829,16711983319),(838,16980582583),(839,1121531561642000436),(840,4464575966839121977352),(841,562985690770677785),(842,2040024),(843,16979533911),(845,727940178971566247381821734952),(847,139104664338552),(848,9408695262138332397718),(851,77072858387118536547295257),(853,69827377619015),(856,569516497559938136007869923477),(857,125909182669013),(860,524930102672417253277450035241),(861,117651435364375),(862,139103589539893),(863,1139548161054703677),(865,16980476092),(867,4026982453),(869,4685909891720541560857),(870,7896071240446439505981),(881,140203706269886),(882,125355601207437),(883,9408965508355497320620),(884,213856219611140),(885,14351814601070975533060),(886,216055242866692),(887,1108012517094187174),(888,1787951593732325385),(889,35736074264598),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,959351393092788276),(896,123709488226464),(897,3318025),(898,139103590269085),(899,5608481308422950846488),(900,42374213577181126899407100561903894661),(901,1013429777423065248),(902,106113677860960),(903,123709756735703),(904,134155922612429),(905,562985690569449504),(906,1040453574142926998),(907,3350807),(908,1148557008301646014),(909,69825297129531),(910,10268778512),(911,38388006891177951707627582),(912,562985691106353184),(913,3318049),(914,972865490711117840),(916,3252517),(918,783716505653289012),(919,9408663729242681434164),(921,3252519),(922,118761551339653),(923,140203236565127),(924,3350823),(925,216057927548972),(926,14646976032994075500562),(927,217707194990636),(928,9076834018295018913975),(929,222105241501740),(930,224854020571180),(932,572024229395554336),(933,1035885095678410788),(935,16912228437),(936,2039961),(937,13758898349),(938,213861052039244),(939,1040449725382467729),(940,126451958226985),(942,5704925261),(943,3837197513300155637798),(944,55529699713069),(945,9408979005957957517398),(946,1139528367697559616),(947,1031430428882436148),(948,972891882614456455),(949,1837537373954097228),(950,139100100599860),(951,1819489987679658030),(952,126455112474729),(953,3252549),(954,29140078370845),(955,3318085),(958,3252551),(959,3318087),(961,222657145061452),(962,14647120165776485146642),(963,217709342736460),(964,1013430326977044532),(965,224307217989731),(966,981903479311728776),(968,123709421158521),(969,36573806527539157284364295),(970,1013428127953821748),(971,968374535534575763),(972,1139528367697477686),(973,118208238657671),(974,105015239254048),(975,7896071221203576725568),(977,436896996973273113),(978,3318109),(980,35737685041184),(983,1098981673104728116),(984,3318111),(985,140203236311079),(986,127005875363990),(987,968374536339898420),(988,88520954478620),(989,1842020079102066713),(990,1040432130579152948),(991,7969952794534623781000),(992,572025878663061551),(993,8301998720048258031644),(995,486445941139087401),(996,88520953921552),(997,77076068480920418014887988),(998,9297978754047796494389),(1000,103363288014900),(1001,7969961801733878521992),(1004,9298185953725382230215),(1005,117111210000518),(1006,963853893275656326),(1007,2213848004917117108228),(1008,2213848004917117394950),(1009,125908377272473),(1010,125909182619784),(1011,76775054254375360639983641),(1014,572025878663061566),(1016,69521204585168447445450885),(1017,972894631258988697),(1039,7933059306387204677782),(1040,571992889958408224),(1052,9335088446873300566118),(1063,1148557008100319445),(1064,4503229787092090940668270696914985),(1065,1148541615004647628),(1066,968366838886064180),(1068,1098981675117879348),(1069,314474552378742799696000426028),(1070,314465787703444086730242228252),(1073,131404458352765),(1074,4685972942113311342617),(1076,139103724937380),(1077,432397796801888332),(1078,139101174374452),(1079,140204712960188),(1080,28715308972093318854197292),(1081,69826370822199),(1082,9002984002601855721605),(1083,139100838756404),(1116,9408956458268443279384),(1129,463924093772251215),(1130,140202833805472),(1131,69827377741886),(1132,3320801285721727492102),(1133,6383316631413488566420),(1134,69825297276990),(1135,10268852361),(1136,6494042136800291659911),(1137,1148536666665402575),(1138,4685968447310448222249),(1139,604183655912778772712636186676),(1140,98531513050719486512644174),(1141,47832447057945),(1142,74357940782199408342237236),(1143,8043501078399339872396),(1144,572017630178107414),(1145,51682885394454),(1146,959353042293014660),(1147,34088551882774),(1148,140200685862964),(1149,84122639843380),(1150,135802303709236),(1151,1031430428882575412),(1152,972894631594336308),(1153,35737685082141),(1154,35736879570961),(1155,4095636601008636354566),(1156,495453140528439366),(1157,119305065365528),(1158,4464607518426269147177),(1159,21442154643463),(1160,140204713083068),(1161,972894631594500148),(1162,959374485387157556),(1163,122609573044256),(1164,7969682573058013659200),(1165,15101313240),(1166,125908377288857),(1167,140204712665140),(1168,106115557081140),(1169,119307280056404),(1170,9408979005958091751510),(1171,977386682524008512),(1172,7969961827575019020423),(1173,16980582615),(1174,572017632124526614),(1175,106115624304809),(1176,1099002018432434381),(1177,14563876960),(1178,1148557009576886460),(1179,977381184965869622),(1180,7121127828872801714200),(1181,8486529217774857560160),(1182,106113677860892),(1183,88521223381056),(1184,32989040255012),(1185,549493036447866899),(1186,689132662241525788),(1187,86321931657268),(1188,25993934493259411985842180),(1189,869298094659117216),(1190,972894631594852404),(1192,140204712845525),(1193,3691421732),(1194,9371959417022582866041),(1195,4058752127208774164559),(1196,117108525670452),(1197,9150274193224595308596),(1198,16980418748),(1199,3320765255823988736044),(1200,9408965499556988379308),(1201,9003024534994945253524),(1202,968374537145360519),(1203,1098981673708707892),(1204,117110606028852),(1205,122604070346814),(1206,118210855846020),(1207,117106310848599),(1208,3763527634444456624153),(1209,2089231806845254059076751081005060),(1210,104465886683271),(1211,127008023158934),(1212,118211795427380),(1213,1148522370866495638),(1214,572024227046481959),(1215,123709957578897),(1216,92368640671769),(1218,2398355985748178935849),(1219,1139529467276443796),(1220,8412688191692588777604),(1221,105015844151461),(1222,16980271292),(1223,16980222140),(1224,972894631258988691),(1225,1148518522239320087),(1226,69823436044575708527648904),(1227,8523368657784918974599),(1228,1013427028039835817),(1229,140200551833772),(1230,8449568155845040177204),(1231,17114800372),(1232,1134990675491332120),(1233,9408965512754483560623),(1234,7895931627206777421888),(1235,106114214822024),(1236,74355690162263947768733721),(1237,1139529467276009619),(1238,1121500773102043188),(1239,69825498669118),(1240,139104194699472),(1241,116010759012502),(1242,27203708975713964955967520),(1243,15033409621),(1244,5704810547),(1245,140204444647640),(1246,140204712829116),(1247,1148557009576845505),(1248,38387195238944507204976679),(1249,1148524020133584948),(1250,959370086669557812),(1251,118207768879236),(1252,84122774044758),(1253,116558702551137),(1254,292763115857354777),(1255,100615582834820),(1256,106114214838408),(1257,3837386693622905561120),(1258,436884902009708561),(1259,117107988676660),(1260,55529364168745),(1261,981903480318443668),(1262,1144052852273717333),(1263,117108257235078),(1264,7969714099905612644497),(1265,118760409800713),(1266,571992890495336480),(1267,571992890495352870),(1268,707149264137011332),(1269,86321931657350),(1270,7969714102104837128325),(1271,125909249728676),(1272,1139528367697231896),(1273,118761551667336),(1274,139101174235188),(1275,4686036000755103023164),(1276,4095636601008770613294),(1277,572008834085085206),(1278,1148557009711120606),(1279,1040449725718012039),(1280,139100905914420),(1281,3837377660034230853670),(1282,1144000075715813473),(1283,1098981675453677620),(1284,3689754181594427990020),(1285,563007134804353069),(1286,1121496923536261172),(1287,572010484829143110),(1288,127008962699471),(1289,76473634987712128386293907),(1290,34088551882790),(1291,62871706505693199774892168),(1292,463926291520200745),(1293,138552693456993),(1294,16711983287),(1295,1139528367697264668),(1296,108864805675144),(1297,4058752127205888040982),(1298,1121499673590530100),(1299,1139511321575858228),(1300,119861264547976),(1301,571992890495377446),(1302,103915527053364),(1303,16711606324),(1304,16712114228),(1305,972894630654926900),(1306,15973613741),(1307,1148522370865455127),(1308,1148524020133707828),(1309,1098976177224319028),(1310,16712122452),(1311,623995531359238160629116338228),(1312,140202833862860),(1313,4685909891719534927897),(1314,15973613617),(1315,628947897897755379057097343028),(1316,1148557005885464628),(1317,68723839262773),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1321,1148518521837371444),(1322,1040457421293019302),(1323,1135037963283333292),(1324,139102516387892),(1325,74357940935341591244529842),(1326,1107986125392363572),(1327,124807187562548),(1328,10133700633),(1329,68723033800733),(1330,124805576818740),(1331,1139547059529613432),(1332,127007553093807),(1333,9334876752947507666996),(1334,55314739577511497113436212),(1335,38083524775852071021019158),(1336,4058752127206357917734),(1337,1139516820878950452),(1338,972894628775878708),(1339,959364588843016244),(1340,139103590695076),(1341,46733808017444),(1342,1121500773101920308),(1343,68915708450498286615429172),(1345,118211795460148),(1346,69825297104947),(1347,391858252256043033),(1348,8301994197757738516532),(1349,1013427028240834612),(1350,968358592548855860),(1351,247720521641435143),(1352,1148557008569606196),(1354,819740900598652982),(1355,38387896237737305700835372),(1356,30240126844950),(1357,75318694191126),(1358,761199606491029556),(1359,13758759085),(1361,959382182505422900),(1362,8522967772538641768473),(1363,1031443076219117701),(1364,75566940623001156706558099),(1365,8523260544995784310824),(1366,8449559153043764707381),(1367,720660062952030231),(1368,127008694264004),(1369,4095636594410358423596),(1370,999917329071923353),(1371,1022374296796299300),(1372,118761551192116),(1373,118211795263540),(1374,604180029024783579569252474932),(1375,7084252354570109820981),(1376,136905708208180),(1377,959382179619577908),(1378,1031424931324395572),(1379,15973589168),(1380,1031424930988851252),(1381,959382182706593844),(1382,8302007719553615929480),(1383,139102919041076),(1384,106115691372716),(1385,117657945956485),(1386,9408879913571680878758),(1387,136904298913844),(1388,7969961801733610037300),(1389,972895730301067411),(1390,118209782145156),(1391,7969714099905276977204),(1392,106115557081245),(1393,17114800180),(1394,9002835359620735737908),(1395,4685968444011913396272),(1396,954848892909838389),(1397,1107994922022486151),(1398,38387490413869084560539692),(1399,123709555245192),(1400,2040033),(1401,959367337286344756),(1402,972869339471618183),(1403,1031424930250530868),(1404,571992890495377430),(1405,1139511321576022068),(1406,123709555318944),(1407,1013428677374091409),(1408,609136019573621941037767655577),(1409,7969817686545802666120),(1410,609136323133165828765366542398),(1411,105011884302430),(1412,1148557009711014095),(1413,972865490711134341),(1414,1148518521434718260),(1415,1040457421158686772),(1416,139098758209588),(1417,1148524020133937318),(1418,125909249073204),(1419,16979968052),(1420,9002984002601855721524),(1421,8523368657785120546951),(1422,1148524019664003225),(1423,2040023),(1424,9408911461310067622054),(1425,125908377288852),(1426,30239321432071),(1427,140204511650014),(1428,1787959290313637892),(1429,85771571437601),(1430,9408965512751396298927),(1431,15973753008),(1432,46733271146501),(1433,32988905971753),(1434,127008962699430),(1435,4686036000755103023157),(1436,9076694401208206639236),(1437,1144019871287713966),(1438,38385424153325907137044505),(1439,314455812589526081664652034054),(1440,1040455223410819208),(1441,972894628037697670),(1442,15369609392),(1444,860288146155643045),(1446,117659959222405),(1447,1035927981732978822),(1449,544992186539229222),(1450,8191327264458147291289),(1455,123709555261576),(1458,139101174472878),(1459,1148553160883159219),(1460,3837386691972967055367),(1461,38387896273771601955930159),(1462,69827377872958),(1463,1040455223477338247),(1464,8523364126693675565190),(1468,8412688191692588884104),(1469,1148518522240204950),(1470,292763116058705949),(1471,139653010940109),(1472,2109620692289712716710386317246500),(1477,140202833805519),(1480,1148544913740587177),(1482,436884902009765913),(1483,1148539965200146604),(1486,8523368657784918950023),(1488,9076766467046702309459),(1489,46733808074805),(1491,118209782268051),(1493,1787959290313760772),(1494,12953534641),(1495,1035953266741813289),(1496,4612068867280560570412),(1497,4575283464424686755886),(1498,8449568166842706763911),(1500,3173083187703512612868),(1501,125352446599209),(1502,30238717452307),(1503,20937105661722705870220209271324483606),(1504,34088551653395),(1506,15503843494),(1507,1148557008100319422),(1508,292768064733552672),(1509,106115690905654),(1510,1148540514956067020),(1511,391851654649405465),(1514,37479061866046405432672284),(1515,37478951172067865758367772),(1516,1148553160413692070),(1517,572025876515348512),(1519,1819489987478298665),(1520,571992890025566240),(1522,3837386691973973729321),(1524,1148524020133937302),(1525,69822679752751),(1527,959381083128012935),(1528,4648867771589467684908),(1529,4685864843627626668057),(1530,869298094457880751),(1531,140203236507838),(1532,968361891083763860),(1533,4685909879623900274705),(1534,69827176046639),(1535,69825296998447),(1536,1040449725718372535),(1537,405368501919383568),(1538,4648863265240792809516),(1539,247727118711201797),(1540,972895731106373767),(1541,68917073725761113961316528),(1543,1148541614467293329),(1544,2361444477154332344336),(1545,127008492937429),(1546,114362363207689),(1547,9408947493957323702462),(1548,119861197504711),(1549,3099395315889243996164),(1550,563017027993190445),(1551,140202162692231),(1552,2039832),(1553,108312969494662),(1555,22542136057861),(1556,103908211408928),(1557,69827377741871),(1559,38387232159441056772317225),(1560,391859900516728857),(1562,140202833830104),(1564,468430992672219143),(1566,486445391383175204),(1568,3837386691975785865248),(1569,31133160660864922755940356),(1571,140203236393136),(1572,486445941273698372),(1573,7969961814378463568007),(1577,140203236565158),(1578,8522967772538641825847),(1579,423386197420032007),(1580,130857387729111),(1581,140203236540631),(1582,468430992873545735),(1583,9371981942711529709673),(1584,314465183056012789434441646124),(1585,76774722528260949912895504),(1586,1148553159809441964),(1587,140203236532400),(1588,468430992873914404),(1589,3837377657284981891077),(1592,34088820334614),(1594,140203236368577),(1596,15503843504),(1598,1040450275608494216),(1600,139103590383803),(1601,572025878461554743),(1604,1824027674583752780),(1605,27203708975711765798461486),(1606,8523287566048020906046),(1607,34088820334630),(1610,572010484829118496),(1612,1135007168165748790),(1617,118760544542855),(1619,8412688191693260423366),(1621,3837386668332997222436),(1623,999917878961954951),(1624,8523395679932774531204),(1625,69827377872990),(1626,1148556458747240655),(1627,1148555360443285679),(1628,140204712829133),(1630,14631403599),(1633,572010484829044787),(1634,463906499438460975),(1636,2089231806845254059076751080964100),(1638,292766964148076561),(1639,88255274473445787856863236),(1641,1148538315999994054),(1642,563017030878896181),(1643,119859250946199),(1644,4021840609816753848364),(1645,2040021),(1646,1035950524204638342),(1649,76473782561643824523026564),(1650,17114833125),(1651,16980590821),(1653,7969961814378463568020),(1654,123709689569486),(1660,7969961822626344386713),(1661,30225285519868054475153412),(1662,123709353894045),(1663,972865490711117959),(1667,292768063793922065),(1670,9076770979996407218326),(1674,1148557007496159389),(1675,1842020078028251140),(1676,62871374171527409349951513),(1677,106115624304815),(1678,139104597057710),(1681,1035925232349929606),(1682,15839535280),(1685,123709958054048),(1688,53328260309014),(1689,53330676228118),(1690,140202632265903),(1692,15101313239),(1693,118761551274117),(1695,135255434215631),(1696,140203236540623),(1697,16980418724),(1698,123709689569484),(1700,140202833731774),(1707,125908376821907),(1708,1040455223477985413),(1709,9335065929424920166576),(1710,127008962683044),(1711,9076770979996205965462),(1712,436884902143926289),(1717,9076770979996205637767),(1719,4686035998007800373303),(1721,139102651064525),(1723,1139528917520195737),(1724,68723033915421),(1725,118761148940424),(1727,68723168157725),(1729,15089828479207433445385),(1735,7969714099905612644361),(1736,571992890830938160),(1737,1148541614736162970),(1740,130857387614374),(1742,127008022667411),(1743,15100780697),(1745,17114456240),(1746,139103590424764),(1748,1040450275138723976),(1754,35737819324445),(1755,1148524020133838998),(1759,972885831676248197),(1765,37479061866046405432614940),(1767,4612122903329531928601),(1769,423386197419933718),(1770,8301958157414907936913),(1772,1040435979809603750),(1776,140204511649982),(1777,140203236311206),(1778,38386715538020300621275180),(1780,727940178971584252433408524294),(1781,1040457421293019305),(1783,79171347292193),(1784,83569393803297),(1788,720660063086346385),(1789,436884902144081945),(1790,8302034750497363517593),(1791,391858251249369095),(1794,140204444647649),(1795,9408852905718818726041),(1796,391835709717291015),(1798,1139548161054195869),(1800,563017030409134125),(1801,140203236565207),(1803,140204712976574),(1806,436901396496179225),(1807,572025879535558743),(1809,1148557006959206557),(1810,17114800341),(1813,761196308224721044),(1815,1148557009710751933),(1816,999917878961823879),(1817,12839492371139302924316),(1818,123709354016928),(1820,11073413173),(1821,114905475432480),(1824,139103322087600),(1826,139101979811997),(1828,544996034964398118),(1829,544992186538844167),(1832,55529028624425),(1834,224306882322510),(1835,139103590703292),(1836,55528894382085),(1837,3837386660635610390535),(1842,123709554950289),(1843,47833453633555),(1844,30240126803997),(1845,33539064520742),(1847,47832447000584),(1850,15101313237),(1855,53329065615377),(1857,4649011904371877331020),(1859,1148538315932745878),(1860,47832447107091),(1863,423386197419933721),(1864,8301994206003068993669),(1866,869287647956467848),(1868,139652338819167),(1870,572017629976780822),(1872,38386900045993434027507756),(1873,4027015221),(1874,124808865546388),(1877,30829305680793252013326340),(1881,7896165820435117408342),(1883,391843407708102681),(1884,9224371956382669693085),(1886,123705863905296),(1887,69825095983126),(1888,130855843766437),(1889,68723436593188),(1890,1475820599486753849348),(1891,17531416839961858464342022),(1892,100061396803607),(1896,572013781216305199),(1898,139103590547632),(1899,139103590686896),(1900,55528894382121),(1903,968389931113570457),(1904,3542180232303420735516),(1906,38388006841631757058891829),(1910,1648378493358686257),(1911,2213848004916915970054),(1912,14295441541),(1914,391847256133115929),(1915,9371909829592087273534),(1918,463904850171043881),(1919,139101174472756),(1921,1139531116745236676),(1922,7969952794534355206277),(1924,1148555359906750654),(1925,571987392802971689),(1926,3210048751038498021398),(1928,14647264289761727758386),(1929,968391028141875336),(1930,7969961814378463568008),(1931,4685909891719199383577),(1932,117108257210502),(1933,572008833883758630),(1936,38387232159450402621153321),(1938,468429893160902701),(1939,1842007985816510510),(1940,29319587423463797267275822),(1942,436884902143983641),(1943,1103503969194827933),(1947,968378385771577497),(1948,1004372540053184550),(1949,69827377856572),(1953,7969714099905612619911),(1954,454896551270432809),(1956,549493033964593171),(1957,68916594074382001775902852),(1958,572024229798355023),(1961,3837377684775725506565),(1964,472933491916029989),(1965,472908201000771623),(1966,68726724976693),(1969,4685936901221664596009),(1971,30829748429675369062522886),(1973,1819524072808636460),(1974,140204712976577),(1978,140204444647577),(1981,554003234286264358),(1984,468430992672546863),(1985,7969952790685863182469),(1986,129756332138661),(1987,47831507476487),(1988,125355600846953),(1990,1139544861982810300),(1992,140203236565190),(1994,906210194384828244073138995238),(1996,463901001746030614),(1998,3689731665791421562884),(1999,314473646016437503046470606892),(2001,30226281806182569916547076),(2003,14905752932454842638377),(2004,125348016988201),(2005,436900846203306001),(2007,106114214838425),(2008,19647295310230786880356356),(2009,17113776228),(2010,4058752127206894723113),(2011,1099008066954502340),(2014,7969817686545534091396),(2015,572024230267854903),(2021,1148541614534787232),(2024,35737685041193),(2029,131404123218092),(2032,139104596902045),(2035,1139544861982875836),(2039,6752310062980900307046),(2040,85768417058849),(2042,29140413915141),(2044,4685909879624235933725),(2052,1035953269896061033),(2053,8486511172590022500448),(2054,8486258962214796730392),(2058,139650796011693),(2059,30240126869509),(2060,68726725025851),(2061,106113677393944),(2063,1319609671501783044),(2064,7084369465202650300469),(2065,2361444477154198085648),(2066,1139548160517775548),(2069,124807321936022),(2070,139104999710772),(2080,140202833780940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c42d282b10831 0x127c32d84f907b2 0x24743f18d5711be 0x20a429788b08563) (w 0x201e4f1812a8fc7 0x196c25083e301dd 0xf6433884b3096a 0x35ec21640ef8562)) (q (w 0x2ab400783d500de 0x2a9c2d5865b093e 0x3bc1ec86710966 0x3c23a8bb481df) (w 0xf64250842d155a 0x10b423a876887c7 0x3bc519800e8967 0x11fc02145ab87b2))) (q (q (w 0x196c48040438966 0x10c2d544b3962a 0x10e07784b307b2 0x12ce76486bb10f9) (w 0x3bc021849f1299 0x5dc3f5404387b2 0x3be24582b11006 0x122c07789811005)) (q (w 0x256441440ef8562 0xa42bb81cb0a96 0x16ae270852f1646 0xcac1e389531555) (w 0x67c34c8f3b19aa 0x2a9444347699aba 0x21f242fc8b11032 0x59c2bb854b12a6)))) (q (q (q (w 0x18842b6885f0ed2 0x21342f085ed0c4e 0x3e447db8deb033e 0xf643388b0f1aba) (w 0x102c23684e10562 0x102e07782030086 0x1fec3b4c3bb01b9 0x152c70f857702ee)) (q (w 0x387a42fcec31082 0x203c40a87698ed2 0x13841588ec310be 0x10c205848b08da) (w 0x102e07781c1033e 0x24ba42fc3d9075d 0xcac41e8867871a 0xf64146885f05c2))) (q (q (w 0x213407781c1033e 0x189c116440b8816 0x3bc208840b0b52 0x212a205c04307b2) (w 0x210c20580ef02e2 0x210a077c04309e2 0x31920b8c04309e2 0xfc186440b8a86)) (q (w 0x10b2208c4170082 0x189e32a86a907aa 0x16a229fc04d0a7d 0x27e248ec5f1038e) (w 0x290c49686ab0b7a 0xe0c295851b1d1e 0x24be07f854b0fda 0x1d7a4a7c5ed1096))))) (q (q (q (q (w 0x1d7e0ec8aed0486 0x84c05082431821 0x32540cf82f7042a 0x20544fc8d5d0232) (w 0x152c16c82b10ebe 0x2c8c16f89588143 0x18dc0cf82f3091e 0x40342ed8d5d0232)) (q (w 0x1f0446b8e1f0142 0x14ac28d88011e76 0x20644028d6f0a5e 0x17840b8854b129e) (w 0x2562050c2b10bda 0x111c18c8b2312a6 0x164475989f9033e 0x1d7a08cc04309c2))) (q (q (w 0x235c1c181190bb6 0xe3a179c2d91966 0x2a3c1f6890d0da2 0x194469f8318871f) (w 0x22b4759858d0b56 0x17c42f781710b22 0x10c27085ed1162 0x16ac2ed838e8b57)) (q (w 0x15342a385750efa 0x20a479d82f30ae6 0x215c297852b0a36 0xac4050880f1162) (w 0x17840b8804309c2 0x1332050c5ed0bde 0x1a6415e80c11eba 0x2672179c51b0a56)))) (q (q (q (w 0x301c16a438f92b2 0xb562a685470aea 0x216c65983850231 0xe3c06082f305aa) (w 0x146c4148f3b0656 0x203c458852f0a56 0x5c402184e10562 0x2842f685ef0bc2)) (q (w 0xac449788028143 0x232208cc1710142 0x3a3c521892d0b7a 0x46440c80ff154a) (w 0xac42f680a10a96 0x254c2d640a182e2 0xf6405085a9033e 0x28471c85a88233))) (q (q (w 0x30542e142d587b2 0x176c179c1d9042a 0x97a1c2c857115a 0x97e07f85db03b2) (w 0x12c449681d7120d 0x23246e9852b1486 0x20dc07f854b04be 0x256475241d7800a)) (q (w 0x75c40c852f1002 0x46416a8385000a 0x3edc2d48587033e 0xf6433880a10b4a) (w 0x3bc02184e10562 0xbcc42340a182e2 0x1dc441b80ef07b2 0x16d429588c88233)))))) (q (q (q (q (q (w 0x2a1c17e84b10b76 0x75e31d863d01fe 0x14ac28d8e6b1915 0x234c2aa86b70426) (w 0x2054806881903b2 0x16942f081d7100a 0x18d431d85871bfe 0xf6433881190c7a)) (q (w 0x46600282b102e2 0x105c0298a45042d 0x2f942e083e70bfe 0x201440a900d03b2) (w 0x2a1c2ba8d1883af 0x3fc74782fd0c7e 0x20dc0ec884684bf 0x27bc2c381d704be))) (q (q (w 0xac41ec8119033e 0x311a08cc17101de 0x213420f8c5304ee 0xbc405080ef0232) (w 0x75e3278c168233 0x10c27081191081 0x67c16d81c08233 0x10c270884085ab)) (q (w 0xbce35d880285b7 0x34cc41e80531d29 0x200c12f81d1024e 0x46416d80ef05e6) (w 0xac402184e102e2 0x102c1c3425f87b2 0x212c42382d5107a 0x200c0e0858d0c9e)))) (q (q (q (w 0x2840b882b104be 0x1408c83d9051a 0x284426425f85b6 0x127c1f140a184be) (w 0x27bc71c81c084bf 0x28641d80a10232 0x46666e861303ad 0xf642f88f850b51)) (q (w 0x14fc208428d81de 0xa1c024841685ab 0x185415181eb00de 0xb444f7823d0396) (w 0x3bc1ec82d50cba 0x284146899b0d06 0x19c412681ca8093 0x284146899b0d06))) (q (q (w 0x10c27080490fba 0x464201424d8562 0x93481589ee8233 0x138415880490fba) (w 0x284146899b0086 0x27bc08c84168093 0x1240048029003e 0x3bc02184e107b2)) (q (w 0x126050828d1336 0xa34024858d044d 0x10c25680a10ce2 0x46629788008093) (w 0x330c16f42279032 0xa1e3f183e7049b 0x14c595812b044d 0x35c143841708a2))))) (q (q (q (q (w 0x10c27080ef0562 0x12442685ed033e 0x16942f881cb02e2 0x19c44f7802907b2) (w 0x89e4f78029001e 0x22c442f89d11119 0x1bc20b83e7049a 0x17c40e5822703e2)) (q (w 0x67c014884d0bda 0xf6433889ef0b4a 0x124050817101de 0x3bda0e5c04309c2) (w 0x35c00782d506ea 0x28407787e31162 0x414014865d0c9e 0x13840248171109a))) (q (q (w 0x168c1ec819f0086 0x3d481540298396 0x152c36b88f306ea 0x28416f86390052) (w 0x124426819f0396 0xdd416a402982e2 0x200406b86d7001e 0x1a6432e864f0a5e)) (q (w 0x20640e580a101de 0x152c1ec80290526 0x5c402184e1101e 0x41615880491036) (w 0x206408280e90231 0xa414981710562 0x1da4417410587b2 0x4662978f5d106a)))) (q (q (q (w 0x5b428e81450889 0x234446488330a96 0x100c73384470232 0x3a420b87e307ce) (w 0x460048011003e 0xdd45688ef71131 0x35c08c87e2844f 0xebc11382d5001e)) (q (w 0x17c408280111096 0xa414985a90bc2 0x72c327865d0b1a 0x10c27083d90092) (w 0x46050817101de 0x109406e8fb50e89 0x176c28d852b068a 0x22b442b8f5d1e76))) (q (q (w 0x1b9c4268a0f1162 0x105c1f38cdd08ca 0x111c69f80090042 0x70c2f085ed0be2) (w 0x195c247831904be 0x27bc2d283d50ca2 0x19c40088ea51646 0x3bc02184e107b2)) (q (w 0x1ff2008c0a102e2 0x20644308897120a 0xf423585ff16da 0x105c426856900d2) (w 0xb541fa83751336 0x128418c85ed001e 0x16941ea8b150ca2 0x19c47528b23158a))))))) (q (q (q (q (q (q (w 0x247407784f10562 0x4416582f507b2 0xa602184e10142 0xa4c2d282e31fcd) (w 0x441ec86710bda 0x3bdc426403d8052 0x3182024c3751336 0x1f042a58f4d067e)) (q (w 0x14ac366882f104a 0x1a6479d851b0a5e 0x1a0c2d2884d0bc2 0xb544eb41058c9e) (w 0x3bc3388049020a 0x31c16583d9123a 0x5c4014895909c2 0x10c050801105ea))) (q (q (w 0x2124008c03d1096 0x1b7a014c04309ee 0x19941d6403d9336 0x9145ed84de8087) (w 0x9441d9852b0a36 0x1a6419d8cd502f2 0xee01d8ec68093 0x28604480e702c9)) (q (w 0x10b2077c2411281 0x67c53d41059f1a 0x4662d285a70792 0x23a20b8cbc90759) (w 0x1b5439d86350ef6 0x9947bd41c38b42 0x180c5b641cb97fa 0xe0c0ee8a14844f)))) (q (q (q (w 0x285401b88f683bb 0x263c4d18358806f 0x906216847f0be6 0x1dec3e7860b11d1) (w 0x9361478f2c848b 0x139412fc70f0e15 0x21342af857a84cb 0x233a143c4e5090e)) (q (w 0x229c00284f10d2a 0xa3614388b3003a 0x19442508709001d 0x10ec11d893105ae) (w 0x2d9461a861d085a 0x13c468a891f137e 0x1a7c3518a67137a 0x11ea16ac11f0416))) (q (q (w 0xa3416a884108ba 0x65446a4287850e 0x10f2146c80d09fa 0xa34002880f134a) (w 0xa361cf857108ba 0xb56272855f1235 0xb5e1468af1102d 0xb5c0ca8e051171)) (q (w 0x15c416a828d0d3e 0xa3418b881a851b 0x82c40b4287850e 0xc5c40789f1000a) (w 0xa3480d8264851b 0x2a6c20d428d8ae2 0x136c38080f502ce 0x17cc03183f108e6))))) (q (q (q (q (w 0x3bfa031c4e5051a 0x18c361832b0d8e 0x212216bc42b00c7 0x40b4357864d0d1e) (w 0x18c2fe82d709e2 0xad459742db85ae 0xbce4cc82d685c7 0xe1627886b30bf1)) (q (w 0x1b045b282810691 0xad4171856f0d4a 0xbcc1c28e75018a 0x19b403182870d92) (w 0x231a062c2db05ae 0x12cc00280b71f32 0x47c178820b1082 0xb6c16b8063051a))) (q (q (w 0x20fa031c0c5106e 0x3bfc17440c581ca 0x273c32442878cde 0x4b40728a8b0e6a) (w 0x39416588e6851b 0xe0c4be8a1485af 0x309c37b817e85b7 0x1a0c3e5830485c7)) (q (w 0x112418242f38596 0x18042a884528693 0x7c33c43858896 0xebe05d8836871f) (w 0x1baa1eac37d166d 0x326443d43d981ee 0xfc654a887a87c7 0x102e453801d1165)))) (q (q (q (w 0x21fc43d802710f9 0x107e72d82e28823 0x10ee031825710f9 0x10f6084800300c9) (w 0x10c1af8bfd17c1 0x14ac28d8783084a 0x3432021c69902f6 0x109600789c707f2)) (q (w 0xac43298a751202 0x210424e84e3023a 0x11261168836888b 0x20fc3e8835d0411) (w 0xb1c274813f1096 0x21040708843032a 0x2b640074209888a 0xb92163c4e9032a))) (q (q (w 0xb1c421444586ba 0x20da104c8410412 0x70441b42b5856a 0x824386879a8383) (w 0x25e427542099082 0x211a104c2091082 0x3a163c00f1b3a 0xb3c17544519b3a)) (q (w 0x3bfc43b445381a2 0x2622104c2091096 0x1d9c0df845d92da 0x21542768081134e) (w 0x4764208209023a 0x2972104c0d10f5d 0x6447a144658226 0x11ae14f88e08323)))))) (q (q (q (q (q (w 0x11ce322865905d1 0x177441b81b910cd 0x211408e883f0032 0x19cc4e282e508ff) (w 0x2cb41df449f85d2 0x2122256c38d047a 0xf2448a44cd95c6 0x402423f819f0e96)) (q (w 0x71c0dc88450c1a 0x127c23982cd095a 0x18ac17288fd099a 0x23f45d684ad04ba) (w 0x127c16682e508e6 0x286c44e41c7899a 0x18bc424447f8d5e 0x19844e2811d093f))) (q (q (w 0x13e432f8abc895b 0x149c41f8675138a 0x2b0c41f44db9086 0xe745288faf19c6) (w 0xa1c1df865f059a 0x16cc337886d14e6 0x11cc08e84db1096 0x12b20e3c1c705ca)) (q (w 0x71c0ca894b059a 0x9c42441c785ca 0x21245188f74850f 0x3c244e5900a873b) (w 0x295c2b388ff0d52 0xd7449086151a6a 0x47425f8eff1096 0x2eb41ad838d1b46)))) (q (q (q (w 0x474254839d0032 0xe7618b81c7069e 0x185452b802908fd 0x212c1ad835d1242) (w 0xe7418b81c71dfe 0xe760e3834f175a 0x281223fcb2b1085 0x212c08e88430fda)) (q (w 0xd7418b839d1dfe 0x2eb41e28375038e 0x24f21a7c1c7069e 0x210c77f884b0a5e) (w 0x71e0e38317069e 0x71c072862f0239 0x82c143895a869f 0xd3e1a781c7023a))) (q (q (w 0x16ca062c0c5038d 0x3944a388431396 0x4741a780c5038e 0x1ae0358836818b) (w 0x220208ec2cb0801 0x37c4b141c78562 0xe767898424869f 0x1dd421b8bb300ad)) (q (w 0x11ac41b8a190f8e 0x31411b8263039e 0xe74344883a80af 0x69c74a8836873b) (w 0x10964618953033e 0x109436383471279 0x19b43388d6b018a 0x44409e839d0c86))))) (q (q (q (q (w 0x8a61148836884b 0x1fac42280571a39 0x6443638333108e 0x1abc08880c50562) (w 0x6464e8883680af 0x15c36383471095 0x44409e80c5127a 0x109442482b108c2)) (q (w 0x15e1ce8751132e 0xe762768f13001e 0x159430c8655164d 0xf9c0e88f0c884b) (w 0x11ae07f85cb0b9a 0xbfc256c3e70f65 0x11ac0eb8375179e 0x75e33f860d01fe))) (q (q (w 0x11ae36f879d158d 0x366226dc3110b41 0xa443a244df8c22 0x3c9c1d683b306f2) (w 0x115455944f79042 0x18e45428fbf0a9b 0x273413387de8aab 0x4941d98031075a)) (q (w 0xd222b3c3390256 0x216400f8a0103d6 0x6fc165866f14d6 0xc140f58a2c803f) (w 0x14c438f43498596 0x212c01385698a3e 0x2b22b7c843109a 0x9fc007808900e2)))) (q (q (q (w 0x2c04182810f0216 0x266c52985738692 0x1a0c1658367145a 0x210427687248b0f) (w 0x19cc41f84610032 0xb2c2c382e9138a 0x15ca2c3c9470fd6 0x28ec4768a2d1336)) (q (w 0x161c4248a310cc2 0xb2c40e87eb128e 0x5cc0bd8df10d06 0x34ea2b9c39f02ce) (w 0x1214059458789e2 0x123450b842c8167 0x145437345a19a92 0x23bc520823704f6))) (q (q (w 0x2a424280eb02be 0x25fa054c959001a 0x2a4057808d1482 0x22c0b2408d816a) (w 0x6e411640a986ce 0x2b7a057c07b055a 0x1cbc0b3800f1266 0x15cc0578a530216)) (q (w 0xa8400740af9006 0x133c23f40b5903a 0x21c08983010692 0x1d42cb8135141a) (w 0xb2c07081bf15e6 0x38aa043c68302ce 0x21c007810b01a2 0x1faa043c72f02ce)))))))) (q (q (q (q (q (q (q (w 0x2bc04380eb82de 0x127c42040879006 0x381c27a84ff015f 0x2c340ff804f15ea) (w 0x20fa0afc68314ba 0x13fc2ec80938126 0x2bdc56f884509ea 0x43c0858841001e)) (q (w 0x211c3f5815f0226 0x15cc0b3816f1086 0x59604388371006 0x1fac0298297042d) (w 0x7444998adf027e 0x21144cd85d9060a 0x42c0078af7038a 0x20740af8947021e))) (q (q (w 0x1a0c1658843108e 0x200c0438165106e 0x2072043c1670ae6 0x10b20afc08702d6) (w 0x1b8c2ad85610166 0x348c1cb827f0502 0x1a0c0b3830903fe 0x21c165815f0a12)) (q (w 0x58c0a8897e8167 0x266c1ca83670116 0x3a1c2d04151801a 0x176c41f80191082) (w 0x1040238849011a 0x54418689ad0a7e 0x20dc28488470166 0x21c34181670596)))) (q (q (q (w 0x354007404782be 0x294c3e581f1038a 0x57c023830b0612 0x5e442186830596) (w 0x11e42c04047810e 0x37546c9842d0ac2 0x3c3ee80c90196 0x23404940b395a6)) (q (w 0x2cc022803f14fa 0x176c26640939082 0x262c51288488197 0x22c41f80ad004e) (w 0x266c1ca808d06ce 0x2cc0498045007e 0x211c41b80cb1082 0x22e5188e04808b))) (q (q (w 0x256453b81eb05e5 0x22c4248027107e 0x303c1658841008a 0x5e402388430a12) (w 0x20740b38087023e 0xf2022c08702d6 0x5742398cd70472 0x10a43968a2d0dca)) (q (w 0x31c34182cb128e 0x335c0478a40807b 0x266c1ca86dd06ce 0x1342ea8b210caa) (w 0x48401e811b0096 0x11434181670c1a 0x2ce454e8ae4807b 0xb2c5c88de30c8e))))) (q (q (q (q (w 0x11401e81f30d06 0x28b446d82e4807b 0x200a023c3971336 0x15842168dd50a16) (w 0x28b430d86e30ab6 0x42c064804702c2 0x59c1cf803d0186 0x5ac401403d808a)) (q (w 0x13d456f4047903a 0x5bc01387eb107e 0x20744248841001e 0x42c026c04702ce) (w 0xb2c01e80470802 0x1b8a01ec0450a66 0x266c0508a2d0c36 0x3c28480e70152))) (q (q (w 0x45408b80471006 0x59c01e81130abe 0x37c4421403d808a 0x29fa045c03d010f) (w 0x251c21482a9145a 0x31c0b382cb0116 0x3fc4421408b808a 0xf6045803d011b)) (q (w 0x20fa045c55f0aad 0x22c4208027031a 0x1ef429985091092 0x11c4018045007a) (w 0x37bc421408b810e 0x24e4a38a6c811f 0x294c3de8167011a 0x236022803d0116)))) (q (q (q (w 0x24e52987bd0125 0x4e406684e90099 0xb2c20085330c92 0xf4045808d0126) (w 0x1361cf8167008a 0x23ec0268121029d 0x294c11c808d0126 0x11401e808b0802)) (q (w 0x2ba01ec1670596 0x11627a84ff09d2 0x3c0b780710fd5 0x33fc09f810b103a) (w 0x133a026c1670272 0x1edc033867d01d6 0x3c457a813d0612 0x11402680e511f6))) (q (q (w 0x2ba022c1670596 0x21409c84e909ea 0x136022894702ce 0x21244e780e30f21) (w 0x13602681130cd2 0x13d409a81130f21 0x251c0b3804d027e 0x4fc27f8849008a)) (q (w 0x59c0228947009a 0x1362808848808b 0x123c0968c231545 0x3e2400c84c7107e) (w 0x21040b98e99016a 0x23c56f804d1086 0x43c085800f15ee 0xf40b380f50226)))))) (q (q (q (q (q (w 0x114421404d808a 0x1c64a38ff080cf 0x19c0388df9011d 0x116026804502ce) (w 0xa0a026c27f0bbd 0x10ac08b868914ba 0x29641b58a07001e 0x212c3378b11144e)) (q (w 0x11543018bb080cf 0x235c5b68c1d061e 0xc2c52e83750736 0xb2c2a08117108e) (w 0x1c64268699073e 0xdd435785710add 0x282042c03d00ce 0x3c044804d145a))) (q (q (w 0x2141858305022a 0xb2c013884100e2 0x200c033850902ce 0x2a22026c03d008a) (w 0x256416582e90692 0x1c6026883f0cea 0xdd446b854f10b9 0xcac79d843900e2)) (q (w 0x25643ca82e91082 0xb2c026883f0cea 0x2134033857102a6 0x13c425b403d807a) (w 0x2104013883f12b2 0xf432186510d12 0x21a01ec045010e 0x2bc4424404d808a)))) (q (q (q (w 0x11c01e804d00e3 0x10d419e403d808a 0x141c2a940458bc6 0x136012883e808f) (w 0x292449a825d140d 0x21633787191336 0x29745238c7d0d61 0x4ac07a80530f6e)) (q (w 0x121c2728025024a 0xf41cf8067010a 0x2104344866f023e 0x212c34688490d2e) (w 0xc3c4108bd680cf 0x213429483ad02e2 0x20fc67283750736 0x3d4008830b14ba))) (q (q (w 0x1a2401e839f024a 0x1a5c41b80071082 0x1a3442480671086 0x284c11e40119096) (w 0x281c05d81b90b1e 0x129452e87bd1402 0x259400f800f022a 0x1a5c42086890022)) (q (w 0x212c337868d1092 0x121c4d840118596 0x21f40028798803f 0x1d2428d8c6080cf) (w 0x2260628938810b 0xf82045c5c91071 0x13c457e408d81d2 0x28633a8b188127))))) (q (q (q (q (w 0x12e2054c4ed1251 0xe4c68d40ad89f2 0x2ce1c98cb6815f 0x11da05ac5310b65) (w 0xf7451440bb8596 0x3260128d5a8187 0x16ca065c6030811 0x9a40e540cd8a3e)) (q (w 0x38e19d82a681ab 0xa3202ec24f00b9 0xac416b40e7818a 0x3c634c825081d7) (w 0x1e4a08dc3e90709 0xaac41b41358b12 0x53e1578836827f 0x20da0a8c1bb106d))) (q (q (w 0xa7c41b415d8372 0x58615b883682bf 0x20da0b2c2a3106d 0x1fc41b407b80f6) (w 0x206040883680ff 0x20da03ac075106d 0x6fc41b406f80de 0x6360f5883682e3)) (q (w 0x20da0dcc1ed106d 0x7d441b41bb83de 0x7160f98836837f 0x20da0dec1bd106d) (w 0x87441b407980f2 0x7ae0f888368397 0x20da0f6c225106d 0x8ac41b41ef8446)))) (q (q (q (w 0x7ce10181fc83e3 0x7fa0fac20303f5 0x80c0e641fb8406 0x7f60e285d0839b) (w 0x13b40ffc0810831 0x87603f8a208407 0x222a111c60316d5 0x2132112c8910562)) (q (w 0x7ac007422b8d06 0x112211bc879045b 0xe443a041338266 0x1a0c5b383048473) (w 0x18b40ef85c0849f 0x94613e81f483bf 0x7f2134c2cb1389 0x19dc56041fd8d0e))) (q (q (w 0x18f435a859c84f7 0x408a140c2df05c2 0x86610c82151416 0x532141c2b50789) (w 0x38243f0428d8776 0x2ff4124429f8676 0xb0c13785548493 0x3efc70882fb05fe)) (q (w 0x2b32150c69906fa 0x4c16f42a389e2 0x2e9c00742a7824e 0xaa2010c0210553) (w 0x18fc7d142a980ea 0x12ac21a83d08557 0xabe04081f0855b 0x2d0215bc0810451))))))) (q (q (q (q (q (q (w 0x54456842d7890e 0x243a179c2291bb2 0x2f42b3430d9c96 0x112205ec16b0672) (w 0x59411e4349829e 0xc0da4367829e 0x1be437a81070e4e 0xb7c3b7832d066e)) (q (w 0xbe417d81e105ba 0x7ac67c41b5857a 0x44c09d89eb07f2 0x1fc20f0c08109da) (w 0x106a17cc00909f2 0x30245a142fb8102 0xe1624e84e1130e 0x11121c9c1c51625))) (q (q (w 0x16ec54c439b92b2 0xf8631d80ff150e 0x3a42200c0d30271 0x42c200440980ea) (w 0x2064002880c8803 0x2dc002808a8853 0x1974582408b897e 0x3d4181830906ea)) (q (w 0x111634381c50b3e 0x11ce7de806b001d 0x27a223cc3351d45 0x61c6758b0b1896) (w 0x1ac02b447f8226 0x17746358c1a80af 0x302447a84b4890b 0x49a247c49d09c2)))) (q (q (q (w 0x334a01ac0350072 0x276201ccd3b028e 0xe5c0fd41478676 0x36741698ba712f6) (w 0x1dc040806d001e 0x7ea24fc1130276 0x32bc0fd44b59c62 0x1e4037800e896f)) (q (w 0xfec0df856c80f3 0x13360b8812c8973 0x2c227fc0751f05 0x7c420e809d0882) (w 0x674240842702c2 0x43c0f58db6813b 0x43e1fb89948163 0x15e004849d00ad))) (q (q (w 0xbca20ec2b50891 0x57c0e7823d05a2 0x7140f88229027e 0x7ac4ef813a827f) (w 0xbce17c8191139e 0x26ca220c161011d 0x140608982e7038a 0x2142284c2bb1205)) (q (w 0x3c147de450b9e72 0x3840b882e48a2b 0x8e011838e8a67 0x7ea154c1c50551) (w 0x4545d3830704fa 0x1ac4ef411585a6 0x27aa13ec139027a 0xe3e09c813d00d6))))) (q (q (q (q (w 0x14fe2248b4f0451 0xc0c1848b4903e1 0xc0c0c6823c8aab 0xb465bd899b05a2) (w 0x2b22179c08105e5 0x7140f845578382 0x159e2ee8a028ac3 0x131a2b6c2d317d1)) (q (w 0x15b2264c4c9089e 0x8c4647456d8216 0x2952148c29117be 0x1554114456f838a) (w 0x16060f5806f0ae7 0x165e182825503d9 0x21c2113c37f044d 0x1b544848cb31f02))) (q (q (w 0x167634c858915da 0x38ba2cfc0291275 0x63405d45a18d02 0xd3205dc35b1242) (w 0x3cbc142434d8cde 0xa1634085630732 0x2804216861507ad 0x1b0a1ccc2b9069a)) (q (w 0xf5c21685f30bee 0x168e15c86810c1a 0x169641e85a1131d 0x10b42b1859b172d) (w 0x166e15c883d0b4a 0x3d2a2d2c15d0719 0x3a1c5cb803f0be2 0x244b6842d0ac6)))) (q (q (q (w 0x642006c621001a 0x12e22d3c06f03d6 0x57422444b98c1a 0x1060dc8041047a) (w 0x7ea2d5c3d70859 0x196405986df0c1a 0xe4479b811317d2 0x5740f640b38d02)) (q (w 0x18540c6824e83f7 0x4be09782d0849f 0xd8c2d6d015077d 0x204056839c86c7) (w 0x6ec37740ad893a 0x16d60ec8a70873b 0x2622ddc2970d21 0x160c1ff82a504fe))) (q (q (w 0x15741fe80a709d2 0x18c12b887a8133 0x395c53c40a79116 0xa960e085a884ff) (w 0x311c110ca350441 0x63c1e143fd8c1a 0x10602081ec831f 0xad46238ac71a89)) (q (w 0x11ca1e1c60d0242 0x13d40ca84010812 0x13c40498fca832b 0x3410081ec8127) (w 0x157c5cb875304ba 0x18546d18d250436 0x3624382b50c62 0x24c432886570dbd)))))) (q (q (q (q (q (w 0x3524371855b085a 0xffe03a800e84bb 0x544116440180d6 0xb4c20041518aaa) (w 0x42c06888ec8813 0x7ac08b87b688e7 0x15563cf888a822f 0x156e43d801910f9)) (q (w 0x25ca2c1c34d0859 0x301c66285cb8f52 0x2064464815b024a 0x26822eac2bd0a4e) (w 0x11222eac5d502f2 0xd540b2804107fe 0x19cc22989470e5a 0x9c42043558382))) (q (q (w 0x177e0e881ec87ff 0x11222d0c5a10471 0x20222fbc2d102a2 0x168634088190b42) (w 0xe4411c824f15c1 0x168429a88091002 0x61c4f6424f8d02 0xae414282408b43)) (q (w 0x149c44382418d46 0x1a0443f85291046 0x33c04e8c18850b 0x4cc0de815116f2) (w 0x127c16884fb029e 0x1a0414281131e2a 0x90204ec4ed0102 0x149c44b41338d02)))) (q (q (q (w 0xbc4099874e829f 0x20f46da881c82a3 0x276421809d02a2 0x1b0c2b185f50539) (w 0x388c1b682b9085a 0x906404881902a3 0x128c28b814912c1 0xae4216825b0ac6)) (q (w 0x20ec4258e230d46 0x149c120812501ea 0x21e2948087103a 0x20f20a4d01f199d) (w 0x21e04e8843010e 0x12ac292801b0291 0x200409985d48293 0xec2120cdb505e2))) (q (q (w 0x112437b82890462 0x67c029803101ee 0x254c09581250f52 0x9061208179180e) (w 0x20941788133029d 0x492120c2410a52 0x4cc45d425b887e 0x223c6da8a4b1056)) (q (w 0x27404382f10482 0x3364071408785aa 0x99c295809d88f2 0x5e43908b95075a) (w 0x21c41f41338676 0x90600c8840810f 0x212a142c5c71081 0xcac19d85b30ec6))))) (q (q (q (q (w 0x10fe29388c8853b 0x21c24fc2851085 0x6240408b028a2f 0xffc28b44fd89fa) (w 0x37a2043c83f010e 0x145e2c4813507da 0x158c2eac593064d 0x33941a6858f085a)) (q (w 0x212c340866f0572 0x5741a445f5810e 0x17d64db85f48693 0x9022fcc5291039) (w 0x133a305c2d50bea 0x28b2267c68b0a6a 0x7041d78597031a 0x182c120461b8596))) (q (q (w 0x187629388108c17 0x1122310c5271275 0xecc095828900a6 0x17d616a85f48c57) (w 0x2a44324c5d71155 0x1872326c01d0b92 0x1924456461d86aa 0x21fa328c93b0b8e)) (q (w 0x30c445446538a4e 0x194430e86530a4e 0x19460b284488c3b 0x1874341861b0c41) (w 0x182c043864d1096 0x339432440878bea 0x210a30dc01d0b92 0x182c043861b1436)))) (q (q (q (w 0x20fc2fa83ff0bea 0xc0412a81ee810f 0x8a4027853e8603 0x17d62948800809f) (w 0x182e16e8a370249 0x186e0928d830255 0x17c4224840f0b51 0x158c2518b97037a)) (q (w 0xad46d18b45085a 0x103474341bd8d02 0x3d421681f109f6 0x285447b8a9f03a2) (w 0xd841df8375071a 0x6f60de82b51b46 0xd860408e390891 0x6f41b085f51021))) (q (q (w 0x6f6043883b056a 0x14d44018b1d1039 0xad40de88410b66 0x1bc10041bd810e) (w 0xad4057844903da 0x1d3c1cf859a815f 0x1042100c0871086 0x80442085c71862)) (q (w 0x44c2fb41bd837a 0x93c34180810ada 0x7fa100c2f1056a 0x11246118259025e) (w 0xf142d380810ada 0x2042097c2b50722 0x2104201812f0b8e 0x8e42d38da30402))))))))) (q (q (q (q (q (q (q (q (w 0x21c0de82b50d06 0xf1419581670c16 0x6f434183910472 0x32097c087056a) (w 0x21c09783ff00a2 0x1694057400d907e 0x2be17a82b5077e 0x18c4597848b0335)) (q (w 0x31447c89210c2a 0xad4057812f86ba 0x1142006c087001a 0x6fc1fb820307ba) (w 0x3d640a44087966a 0x66e12d873e815f 0x7c4129899b15a9 0x6f60e28081056e))) (q (q (w 0x10b4563844108d5 0x212c35182b907ae 0x7fe006860d0cfe 0x194a100c5a3112d) (w 0x7140ff833b0d8e 0x7fe006860d1b32 0x7fc44785270401 0x33b20ffc49f001a)) (q (w 0x2c9c32a83fd0c32 0xffc100c1210abe 0x10b20ffc00d03fe 0x93e30683d7084a) (w 0x344218f6d0e9d 0x340ff83c303fe 0xae41a685aa83ff 0x18341b0c84b04b3)))) (q (q (q (w 0x340ff8527078b 0x5940dd81f08807 0x100e20188428377 0x3a206c42b1095) (w 0xe746a0823d035a 0x70433987110afa 0x12e433f858d0646 0x210c2018284835b)) (q (w 0x100e5848582873b 0x11ac0b38163099d 0xc9418e868b0a76 0x18a41b38de104c2) (w 0x10b42418ac707fa 0x100c42581ad196a 0x19fc30681210402 0xf0c1ce81ff001a))) (q (q (w 0x2aba006c00d073a 0x7440df8a9913d6 0x36006883e82c7 0xe544cd836703f5) (w 0x6b616581c51bb2 0x296a0dfc03d1075 0x125432041fb859a 0xb0c5f841ff858a)) (q (w 0x85a130c2ff05fa 0x40617b8101074a 0x212a17bc3d10955 0x385c46142fd924a) (w 0xc7600685dd175e 0xe5641d81511039 0x212a1cec8411096 0xf0e00383a599ca))))) (q (q (q (q (w 0x210c42585290729 0xff62d983959082 0x2202201ce131169 0x32207c8831c26) (w 0x31c45a44118eb2 0x10962ed85dd116e 0x11061778e131121 0x211a185c1130615)) (q (w 0x149c1fe44418882 0x385c42543fd9086 0x2f3224fc84708d7 0x133e5e382b9069a) (w 0x39447d944fb9096 0x13ec00683fd0afb 0x149c1ba85b31082 0x1adc2988cd887fb))) (q (q (w 0xff61fe88428b07 0x18346f0822118cd 0xb544204221890e 0xff61fe80270b37) (w 0x1b845d786450c4d 0x34340855f0402 0x8841dc45a39a92 0x88600685db0b46)) (q (w 0x210c1d881730739 0x6fe19d81be82e7 0xff41d883ab02e6 0x38bc11c41738032) (w 0x212c70b883b107a 0x5ce0b989b70d02 0x133c11ccefd108d 0x341fe884b1c2e)))) (q (q (q (w 0x127a0b9c173136e 0xe7627d800d1dfa 0x212c41d81511fe1 0x5461fe83b11086) (w 0xee63648bcb1079 0xeaa0a8c17302a2 0x5441dc83b1037e 0x211a0a8c17307fa)) (q (w 0xdcc59385ff0b6a 0x179a0dfc6a3001a 0x6fe15c81bf0ac6 0x946629873704a1) (w 0xeac19581bf0e9d 0x6fe421815107fa 0x212a11cc2390019 0x1a0411c860d13fa))) (q (q (w 0xdcc2ff85b48473 0x1b24044884b1126 0x8e41e2800d0786 0x366442340898032) (w 0x3477e8a1503a2 0x22604486db06c2 0x5440b983fd0a4e 0x644208843037e)) (q (w 0x5ce00c839482a3 0xe720dfc8430a4e 0x22600c88410112 0x166a11cc03d0761) (w 0xc720a8c1510032 0x1d640a8431d9c26 0x191c0ac4361801a 0x177470988c318b6)))))) (q (q (q (q (q (w 0x100c2938395801a 0x17742ed840f06c2 0xeaa1cec00d02a2 0x5442ee83fd053a) (w 0x8e441d429d801a 0x8e61fe839d053a 0x17742ed8441081d 0x171c45b429d801a)) (q (w 0xa74420800d0bb6 0x3784231838a873b 0x22045fb8c751f22 0x149c447438b90f2) (w 0xe2e2d9838b05de 0x20f21dcc2511101 0x17741c583b905de 0xe7414e8841001a))) (q (q (w 0x3211cc1510472 0x21bc3a7429d9776 0xff41d5832b053a 0x285214ec1511086) (w 0x340a883fd1eb6 0x17bc12742ef8472 0x204a127c60d080a 0x93c4488007018a)) (q (w 0x93e00685dd097e 0xa741b082ef050a 0x54411c82f11086 0xee424381e68473) (w 0x342ee83610c1a 0x79e11c81510442 0x804128c2511155 0x8840f382f106c2)))) (q (q (q (w 0x5442ee8239004e 0x1b6c2ea4151801a 0x19bc1a68259085a 0x79e42582b9099e) (w 0x1fec2458ed5087d 0x2ebc1ce88b7052e 0xa2400681bf0bb6 0xe6443741bf82a2)) (q (w 0x1bdc07b8d328403 0x79c7d4800c8443 0xe7c34083a50b1e 0x6fa0f3c1bf0482) (w 0xdd427d800d0afa 0x79c42081bf0112 0x10444db88430032 0x5663358158837f))) (q (q (w 0x26142f983a70975 0xf5c1ba8543085a 0xae470b825906e6 0x212c0f3c60d0512) (w 0x340b981bf02a2 0x11aa11cc0191082 0x6fc11c808906ea 0x210c293884302e6)) (q (w 0x5ce594873e8113 0x17742d88395081d 0x5644554239801a 0x177411c887d1096) (w 0x79c4614159801a 0x94417e41e79c26 0x285412742398b62 0x8e418e81e706ea))))) (q (q (q (q (w 0x6fc2d9815905e2 0x544044820d0bba 0x122c3ab400d801a 0x210c293800c8113) (w 0x9c42082d5001b 0xa7a006c83f001a 0x15247d541518516 0x1cfc08084b10f06)) (q (w 0x14ac198837b0462 0x1c4c14b89d51ac2 0x1c840a8410182f6 0x30220a8c179172a) (w 0x2ce1c880b31dbe 0xaf466285cb1a65 0x3c4c4b6415982f2 0x44c040836909b2))) (q (q (w 0x5620dfc4e1093a 0x5e460386c7065a 0x79e0e081ee82b3 0xe44b689911831) (w 0x2072106c4e11a76 0x212c118c8430a5e 0x1384269820d0473 0x34427849d0d02)) (q (w 0x93e5d58a988483 0x90600680250481 0x200a128c1471025 0x32e40064285818a) (w 0x15942b1842d1096 0x35cc40c429d8482 0xb5604089f2853f 0x158c216800d09c6)))) (q (q (q (w 0xbbe40182410aca 0x211217ec33b157d 0xa7400682b1028e 0xc742978824863b) (w 0x158c21684e30fe6 0xa7400682410aca 0xa7c0148250863b 0x9042b28563085a)) (q (w 0xbbc18e880b001a 0xc764ec884484a3 0xd1c3e68e511059 0xac43f980b3063a) (w 0x138c65c82ef053a 0x15942b1842d04a2 0x123a059c00d0482 0x20241a38801011a))) (q (q (w 0xa44098e5113b2 0xf4c270829f05de 0x15942b1842d0166 0x2532046c00d0482) (w 0x127404684e107a6 0x15942b1842d001a 0x201c2bb408d8482 0xf4c270808d0a86)) (q (w 0x9042b28563085a 0x120410f40b3801a 0xf4c10682711686 0x5dc40e87eb09c2) (w 0x158c216868102da 0x3404680b30aca 0x9042af88430482 0x1b1a059c84d011b))))))) (q (q (q (q (q (q (w 0x922106c9531b96 0x1b6210fcbdb0086 0xef2120c3830c5a 0xcac1ba8251856a) (w 0x136c5ea4271927a 0x45608a800e853b 0xb7416f81a10695 0x261401b8fb0853f)) (q (w 0x200a177cf0b06fa 0x30e4084431d8226 0xe45a189da86c3 0x12742708c1f11c6) (w 0x16342f681188073 0x17b4388810486d3 0xdce495884a820b 0x20ea1c5c9b91db1))) (q (q (w 0x2043e943919ec6 0x222c0a7888e872b 0xe664d0880c829f 0x229a1cec3451665) (w 0x57c5fa43a593ba 0x20f4105884882bf 0x7c412981ce874f 0xcd41a2873e84a7)) (q (w 0x390460c80c8866b 0x2621d5c4e50e1e 0x196c69f40998c1e 0x13b408982e70a1e) (w 0x329a173c3f70d0a 0xdbe213836f08ea 0xaf45e0815b1991 0x75406a82168773)))) (q (q (q (w 0xf0e19c8ff8877b 0x21221e2c0251085 0x30ac0a643d7963e 0x2efa1fec54f11ae) (w 0x4fa201c0ff057a 0x4fe1c982d300f2 0xb4e2c681c50b99 0x63a1c9c9431991)) (q (w 0x57c7f0418f94d2 0xdb4488415f86ca 0x103e0d3809c86db 0x1bdc39f8f6b1a0d) (w 0x15602a805b149e 0x173432d84071d49 0x18340e28de30bf6 0x2d3427f44078d06))) (q (q (w 0x1efa0e7c363039e 0x10242b9436389f2 0x102634381c50612 0x104609d858113bd) (w 0x22fa085c10b0801 0x1452213c8150562 0x310a03dc19300f6 0x3fc52182a70962)) (q (w 0x64e2a5814b057a 0x22f21ebc3d71081 0xf5a21fc8a70b8e 0xf5a220c3a717e6) (w 0x21241d38e250fce 0x110641d8441107e 0x13cc4dd8bf31099 0xe9c42483d70cce))))) (q (q (q (q (w 0xe9e41d8441107e 0x21241d3867d1479 0xe9c4db85b2874f 0xe9e4248af107ae) (w 0x23121ebc329083d 0x3c43f0441f8052 0x382429082e28883 0xe9c401446382f2)) (q (w 0x39aa1d3c8490ea2 0xd2c398823303ca 0xf6407b875b0dda 0x93a0f2c2470626) (w 0x3d9a119c73f1ece 0x1a1c169424f806e 0xd2e0ab8ba285a7 0x20a2235c5c91191))) (q (q (w 0x17f2240c833000a 0x185a247c3a7011a 0x10ec446449f8d0a 0x2be407b82ee8877) (w 0x5ce23c817285df 0xb82053c0a71149 0x1702258cea319f6 0xc1201dc5bf0076)) (q (w 0x10ec45844bb831a 0x18c12b88888877 0x8be11782dc84af 0x53446b854d16d9) (w 0x136e05983a689a7 0x2cc42044f39082 0x21f4046888889f7 0x5f432e854089ff)))) (q (q (q (w 0xad40c881ed0042 0x2344564021838a 0x19ac1b445219196 0x234404688b086d3) (w 0x22e045884a8a83 0x1e1424d84230c11 0xd142f28f3a8937 0x18c4431818e8abf)) (q (w 0xeec23c84d2831f 0x159602488428ac7 0x15f644c808d1119 0x1606454808d1179) (w 0x39ac0cf83670bbd 0x83416e8953061e 0x19b40af459b857a 0x11a0afc84b1076))) (q (q (w 0x2db446b87b10c02 0x3cb2023c14d0e86 0x25ca0a6c0d506fe 0x221a2d1c2bd198a) (w 0x119c44b45a580ce 0xd14125822e8b4f 0x1b1c1238952845f 0x5f60be800e848f)) (q (w 0x3be19b80ef1b21 0xe9c5fe83890acd 0x3164440424b8d32 0x1fe21c4c88310fa) (w 0x159e3fa87fb18b2 0xdc7558575180d 0xb641c08bc1142a 0x39641a186c68b53)))))) (q (q (q (q (q (w 0xb721a1c2bd1a62 0x4aa199c2bf0666 0x22a22d5c1250062 0x29c44e443b8876) (w 0x23412b88bc8b6b 0x10f212bc5410876 0x10f6092812b0b56 0x17061be824f1455)) (q (w 0xb4c45582d71169 0x1fc2b342d38712 0x56c0cd407f85a6 0xe8c1278a148337) (w 0x66e0ad86c70336 0x93e462808d1155 0x16ac6038bbd0b5d 0xaf40b683430666))) (q (q (w 0x16a410642d392a6 0x14b42a3420d85a6 0x2112169c16d04b6 0x77416981e50362) (w 0x67c434820d0482 0x77615e89530d8e 0x26c43e42d3908e 0x57c40e4343911a)) (q (w 0x25dc07a8d31107a 0xe9c36482d30686 0x57e425883f108e 0xb4e2a1861f1429) (w 0x9041c183f701ea 0x254c10688b10626 0xaf40ee85290d8e 0x20ec04d883c83bb)))) (q (q (q (w 0xe9c1a1c6c9041b 0x84443438383ba 0x7741c188b1112e 0x1fda0afc84702be) (w 0xd2c1e48ab1043a 0x9020b4c3f702d2 0x1cfc07a847d05a6 0x16d40b4825b024a)) (q (w 0x5a61fb8333078a 0x77644880631169 0xc4c07d81e5079a 0x16d4363895306d2) (w 0x211c15e8169078a 0x26c44141699096 0x21fa0f2c8c91126 0x302a010c88f0042))) (q (q (w 0x121c41e81e9056a 0xfdc01084e5004a 0x57c21d816903ca 0xe9c27d83a70d92) (w 0x257c6448faa82bf 0x29844bb41698ede 0x105c48b84dc83cb 0x12ac19583c9131a)) (q (w 0x2ee416080bf05ba 0x16ac029801501ea 0x79441f812b024a 0x210424f884b07ee) (w 0x2460bc8091108e 0x5843fa8d2b0fed 0x5d44a9819f03da 0x2fac2a183b102ce))))) (q (q (q (q (w 0x74419685c10482 0xaf41be8a2b05ba 0xb5c56d807883cb 0xfdc41d884309ca) (w 0x24442381e51082 0x934762409182be 0x66c2d58bbd06f6 0x66e0bc8c070256)) (q (w 0x19543238e0d1069 0x7140fe89a909be 0x1a141fb819b09fe 0x66e1d38521011a) (w 0xdd46fd832b1221 0x22cc0068e170cda 0x66e1d385210336 0xb5c13280530ba5))) (q (q (w 0x15e404941e59086 0x210c0f288b3001a 0x24429085410336 0x2ba048c3a702be) (w 0x2ee41608329017e 0x2112057c031002a 0x57e54c81d1166a 0x10b20cdc56f10f5)) (q (w 0x26c43d41e598f2 0x26c41d421d9116 0x227a120c3a7011a 0x2bc095419b8336) (w 0x20fc057c179024a 0x7442a18c8c849b 0xb4e1be8a2b0c46 0x22e1d3808b0121)))) (q (q (q (w 0x43c41d4091848e 0x3d4270812700a6 0x90443c410f92ee 0x197423b883c8483) (w 0x8fc12081c503fa 0x7f642383f70d0a 0x141c29e87730f41 0x17fc369843507a2)) (q (w 0x1fc31c81ab1746 0xb7417081790336 0x2f442387a90ec2 0x7f419b850d097e) (w 0x22c42383f7021e 0xe9c25f84fb0122 0x2dc420407f9096 0xe9c03f808b88d6))) (q (q (w 0xcac6d2407f9096 0x69417782dd1126 0x14847288953117e 0x2461d382bd097e) (w 0xbba05bc19f10d1 0x3d120cdc2bd1fea 0x34c40af82d917aa 0x304c1e280f50a86)) (q (w 0x57e78582bd12ee 0xccc69880f70b5d 0x2c9472882bd1fea 0x2e847ce41a592a6) (w 0x2f5407a80f705b2 0x69405b889f0626 0x39444a98b2505ba 0x3fd478583f70d0a)))))))) (q (q (q (q (q (q (w 0x7720afc15f057a 0x57c4a98e51016e 0x1fc0cd807f0122 0x832048c24709b6) (w 0x38ca05bc3a7011a 0x1b3c2bb843105ee 0x1e2c79686410d3a 0xca405f8ed9041e)) (q (w 0x4ac01882e30582 0x13dc61380bd024a 0x5e40bf87a50eee 0x19ac508810482bf) (w 0x1fc0af80b6820b 0x2ac2c2415f8122 0x13942448b5f0192 0x2ae1fb882b0fd2))) (q (q (w 0x1fac272848715fd 0x2f448280ab1086 0x1fc42380b702be 0x26c44c40ab8122) (w 0xe9c25f84ff011a 0x8c781878c8193 0x13843368c0115ba 0x93a011c3f712ee)) (q (w 0x1ed41ac81050716 0x2f441a8c630792 0x49409580f500a6 0x8c453890502f2) (w 0x12fc046852109fe 0x1cc5af4023874e 0x8c45e84e515b6 0xfdc06489050ffe)))) (q (q (q (w 0x1fc055852109fe 0x24425f83a7011a 0x220404d88908047 0x22c011884a80e7) (w 0x2932011c84b074e 0x91c07d80f7180e 0x1fe698816d0666 0x22e2be809b09fd)) (q (w 0xaf4136807f0b35 0x1fe1d384fb0046 0x46432a86bf05b9 0xcac59840918cd6) (w 0x10d428c8a090d8a 0x18e431f8f4d0956 0x17b408c86550122 0x2ae1d380730cd6))) (q (q (w 0x22aa03fc07f016d 0x1fc42040b78052 0x13ea03fc3a70d2e 0x3261d3800506a2) (w 0x3b6406a82bf1821 0x27642428f251cfe 0x396c1948c3d086e 0x1cc0d38a190b12)) (q (w 0x32425485db0052 0xe9c011807f091e 0x3241d380050116 0x1ce011807f091e) (w 0x1b1c3ad8311053d 0x3fd445383d90a52 0xaf477e8f9906a2 0x172064c3a7001a))))) (q (q (q (q (w 0x1f1c17083cb057e 0x2ac0d38a191db2 0x342ed821d0a52 0x1fc03980c9074e) (w 0x3425f808b0046 0x8c03f80730192 0x26c2d2405d874e 0x34064805d0aaa)) (q (w 0xe9c03f85db00e6 0xcb42d1405d8046 0xdf457c80ef075a 0x1624620851680e7) (w 0x16c1608ccf00ff 0x1ca4399843d0212 0x1cfc38186f90efe 0x49409585ab0e86))) (q (q (w 0x5e41d3815b0f52 0x12fc045c14d00b7 0x302444040ab82b2 0x34ec4d5845b001e) (w 0x32624e881d09c2 0xe9c05e80ab0bae 0x356011805d02b2 0x93401180ab00b9)) (q (w 0x1740ac84bf01aa 0x274c0a440ab8046 0x16c16080bf0652 0x5401880af1772) (w 0xe1445381250256 0x2ac27f80bd106a 0x8c25f808d02b2 0x16e02e8179074e)))) (q (q (q (w 0x22c0bc8c0700e5 0x2da039c3a7000a 0xe9c00280730bae 0x16c011805d0856) (w 0x12041b688b280e7 0x5642d280050cda 0x102a045c3a7017a 0x22e04580ab801a)) (q (w 0x8c1d3805b00e6 0x176c1eb405b80ba 0xaac0484073874e 0x21ec44085ed0b56) (w 0x40ac53c8844815f 0x3d410783b106ea 0x67c0bc81250256 0x69c06480af034e))) (q (q (w 0x5e461380bd00e6 0x16c02e80231ec6 0xf244dc8090815f 0xa414985ed1136) (w 0x1cc0cf81a70566 0x2bc1d3817908c6 0x16e02d805d0046 0x16c1d384db0115)) (q (w 0x96a02dc02300ba 0xccc39f86c702ae 0x1bb41e688b480bb 0x154c1d587ab04fe) (w 0xc3c16c83670a0e 0x372c07d80f70c02 0x67c02e8313053a 0x254c123826d0656)))))) (q (q (q (q (q (w 0x16d425f82bd0d8e 0xea416f405d878a 0x1741a140738556 0x2fc156405d874e) (w 0x1c9c39586e90eee 0xc345a9407380e6 0x29a045c3a7006a 0x181c21d8027000a)) (q (w 0x1761d3805d0123 0xe9c02e83510685 0x75423e83b680bb 0x15f2053c5db0c06) (w 0x24425f805d04ae 0xd84091405d874e 0x3dac12486f900aa 0xeb431c863d0582))) (q (q (w 0x2734481833316fa 0x15619c816b1b6a 0x70c36c863512ad 0x1082057c37d1f7e) (w 0x1b1c1e0876f0f4a 0xfb205bc05d057a 0xee01d8de90c02 0x408482a70c7a)) (q (w 0x1d0c3bf86f90006 0x60ad873b0e62 0xd461c890f0b85 0x18f416086f7017f) (w 0x1bd43938001199e 0x49a000c15b0e86 0x6ac05f8bb91d8a 0xb74170863d0582)))) (q (q (q (w 0x43d4833702ea 0x1d0c3bf803a8003 0x201dc73b0e62 0x17425f8055016e) (w 0x49c0198b52817f 0xd601d8c5d006a 0x17425f815b0ec2 0x2dc05f8589074e)) (q (w 0x16c02e84bf00aa 0x1df43d640b78046 0x16fc22788e90aa6 0x1b5436c86350d3a) (w 0x237205fc60306fe 0x1ec425584930aa6 0x2bc3a1801b0c02 0xdf407789530772))) (q (q (w 0xea00dc15b017e 0x1624045803b8ec2 0x2dc0ad801b0002 0x16c02e84bf017e) (w 0x2fcc42040b78046 0x16240ad803a8193 0xbc3f288ab0077 0x26ac2c38079001e)) (q (w 0x15444d882909e2 0x1741d386070192 0x2fa02ac3a708f6 0xe9c02e805508f6) (w 0x4045803a80ab 0x154013801b017e 0x1741d380b70c0e 0x172000c02300b6))))) (q (q (q (q (w 0x6e011805b017a 0x1c1201dc59f1139 0x227c1d5805582ca 0xec00d8025104e) (w 0x42eb805b0b62 0x1ca00dc023074e 0x49409580150062 0x59c13288428077)) (q (w 0x175c02d801b0076 0x6e01183a70002 0x28c3e180551dad 0x181c1598841000a) (w 0xe9c00085d70036 0x6011805b00ba 0x302441588750229 0x1384336849d0d12))) (q (q (w 0x16c444e887f017a 0x6e02e8f63009a 0x15600d86bd1089 0x3d4c04583290ded) (w 0x1d0c02a81a70b12 0x29c00d815b1fa2 0x6e1d3805d0bb6 0xe9c00d847b1081)) (q (w 0x400d860707fe 0x61d3802300b6 0x23445e8025114d 0x15ec65c8a408037) (w 0x1427888b3090e 0xe9c00d80ab0c0e 0xe9c2d984fa8037 0x212c02d80010036)))) (q (q (q (w 0x7547bd86d28003 0xcc54c401b8c06 0x11e411981731756 0x3c42011c6c7066a) (w 0x8c0018e590936 0xcd439d82350f9e 0x1b1c15e83bb08f2 0x4293869905b6)) (q (w 0x211c08788408067 0x4275803300ab 0x16e23c828c8067 0x25c42a587c111ae) (w 0x402480010066 0x20d404688288067 0xe9c01984fa80bb 0x20ec014813e80e7))) (q (w 0x211c4b8884d107a 0x229a045c03300e6 0x171c04580a3801a 0x22e1d3803300e6) (w 0x25c4053c4791809 0x373c5ca872104ce 0x1cc045833b02f2 0x19c0010066))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,83571205644313),(2,139102516093015),(3,8412152194057900466201),(6,17114497145),(8,824226905892225049),(10,46732801024005),(12,66527433515093),(13,4685941425714630090793),(14,16979255381),(15,139104194699489),(16,69823731192416557456605224),(17,2535553756849158602332224996188164),(18,15101255893),(19,123703179010133),(20,1876181),(25,5608269618899566526489),(26,11602018582973133514263975073832299501208532746265),(27,34088551882759),(28,140202162692253),(29,3689731649849979568153),(30,100609676443681),(32,6862981519123384008744),(33,4686035998007196393489),(34,563016480787832909),(35,21104029989330661426738261161429811244),(36,4686035998006323879961),(38,15101255764),(39,8486398590298805567528),(40,123708011634809),(42,959322801494736921),(43,65289927318514504312086568),(44,3837138962656105013255),(45,38388006747047918077124654),(46,702630819223224348),(49,139103321989175),(51,1139528365683712054),(53,84121834545192),(55,9195020328),(56,1843320),(58,84121834528808),(60,9799016488),(61,68010047306130069816221736),(63,3635421659530673657595164407163490558751801369),(64,10268778536),(65,959372835784204340),(66,21104030036372685446239567487525290016),(67,1040457422433624104),(68,127008022667409),(70,17114521721),(71,123154966519841),(72,9335016339795132284992),(73,140202833780896),(74,139104865656919),(75,797206957395509303),(76,1040455223410811033),(77,1144053406526529657),(78,37782621554081212985098284),(80,972894631594532916),(81,116556689252436),(83,38085775287635713286586412),(84,968387732492722311),(86,9002979499001087467560),(87,2576138397908276654106627203776556),(88,9408708772935536533544),(89,14429438073),(90,5839167565),(93,9076667382909312073768),(94,35737684910105),(96,572025875844210733),(97,1031444175931900037),(98,12953264180),(99,127008962437172),(101,4685941425715099918383),(102,6107619413),(104,84122639949876),(108,117107988783156),(110,38388006958739093681815596),(112,84122639835188),(113,68726725025845),(114,117108257234996),(115,8302007727799080788020),(117,73752444949299558396117044),(118,117107988668468),(119,571992890495377453),(120,572025876515356719),(121,7822122130718134927413),(128,309516445471715248288376889361),(129,103914653884478),(133,824242854582886440),(139,968374534258720808),(141,572025879065714767),(142,1040432129505288244),(144,140203236532443),(150,959367336950964276),(151,1148524020536574004),(152,118211795673140),(153,4612136431720801411097),(154,4464575992126815543303),(160,1130522268155822230),(161,15100747840),(162,463922444504342535),(163,563005483121025065),(165,51682885181459),(167,1135030265628328000),(168,309514329482496959272414683161),(170,100616052645952),(172,3800466164085841895449),(173,4362559541),(174,95118829191208),(176,11879456808),(177,4685650138779482936293456611811368),(178,11879702568),(180,1416229364620416470272166362690491355026948113),(184,90718635196456),(185,309501634506926831462938378244),(190,8523413693779380682884),(192,106113677393948),(197,869299194304897169),(198,100617059360808),(199,571996307901913836053288968317),(200,106114013265960),(201,314467903397401871777993760793),(202,8301994206005082398760),(209,463926289976598566),(214,1148544910853832744),(217,722988418740655753939327975428),(218,17115838899636491119977047892611629080),(220,96218475716648),(221,127005338173480),(222,1148544910854660136),(223,9076766475295254585384),(224,125905154768936),(226,127005875298344),(227,959366786456518710),(228,125905155432500),(229,91820295004200),(230,1026915284114505769),(231,23204159847269110079056048370477774417929766871080),(235,9408879931157423513625),(237,4464575992130506661895),(239,3837386691972967079983),(240,968374535735943208),(241,468430992874053709),(242,127008224411824),(243,8449401510561984184360),(244,127008962781399),(245,100616522227752),(246,96768164659240),(247,792724804889280552),(248,96768164429864),(249,1035927981531652137),(250,819750800901324841),(252,76171108312835801694470319),(253,74357940935341591244529716),(255,549493036313665555),(256,1148557008570081332),(257,968382784690397224),(258,8522967767039607234585),(260,1098981673440272436),(261,2040001),(264,127008694296702),(268,2535558722512368551832727704436744),(269,140203236532417),(271,21104030036372684855894208736691290144),(272,122407318197095717618630660),(273,4686022491058282971183),(274,864775247806234688),(275,572025879065534511),(276,91270472073256),(277,16577388670),(278,824250550828695592),(279,8389042221),(280,15033663613),(282,220455974060076),(283,58034601211620937035071528),(284,16913268892),(285,123709353992340),(290,970583075800442688314964295726),(291,3691421741),(293,4686036000204541780009),(295,1026889992394014806),(296,869299194304921640),(297,68914896780235048695013416),(298,12819341489),(300,1148557009174061108),(301,1787959292192882713),(302,9408938486757934670014),(303,123709555400864),(304,38083524748825525051768854),(308,959370087005102132),(310,572013781216280623),(312,7121132297833584853020),(314,68723436609589),(316,138548934533173),(317,140204444418100),(318,7969952794534355320872),(320,563007134804385828),(321,106115624075304),(322,12952436760),(323,136354542051413),(328,14905261975772955222054),(329,139103590449316),(333,752682354924100121503320973317),(336,38388006918205595376345110),(337,8301994208754733817992),(338,1062975419294580776),(339,238718269719232517),(340,69823399006939383589814312),(343,96768164569128),(344,15369674905),(346,12953460776),(347,91270472212520),(348,140204712845519),(355,968358041517850726),(356,1139536058171293783),(357,12282388532),(358,12550823988),(359,12013690932),(360,1148518521837371432),(361,69823399074479079516725301),(362,972894631258955816),(363,127008694263944),(364,69825297080375),(365,572024226576769071),(370,103365100077108),(371,9371986444118107021465),(372,1098981675118002228),(373,1098976176620339252),(374,9002857882567748780084),(377,569517707961699952812503539752),(378,106115153993780),(379,11953940566461274226692),(380,8486466161334908158085),(381,972891882010124328),(382,864776898751209525),(384,57733181580107307199561768),(385,104465886920854),(389,9076766462650870865972),(395,15101075609),(396,117112150016204),(397,604172774658065048909860995124),(398,118209782145048),(399,8522967772538641850423),(401,127008962355252),(403,76473634987712128990503090),(404,3557064723),(407,4685909879623900176409),(410,1783494176009527342),(414,544994935452770372),(420,95116883034152),(422,140204712763444),(423,1099002018432000153),(425,14362312789),(426,1031410636598706216),(427,139100906020916),(429,106115557072948),(430,106115556941876),(431,1842040971433844782),(433,959354692097482888),(435,12483698728),(437,139100905775156),(439,9076838534540506554566),(440,9408969986661927780404),(441,16711868540),(451,20937876489857849469331680205572841497),(454,140200686117036),(455,7969714102104837242920),(456,6715186856612164182057),(457,1360485669730347099899032106072221965416079364),(458,7969961801733878521896),(460,1135023664531251224),(461,959372834509135924),(462,68723033874473),(466,1144052858045317217),(467,983093),(471,1031427681042202664),(474,1139548157161881652),(477,69827377405997),(478,4685941425711475925000),(480,4685941425712012869679),(481,4685909879623900373021),(487,1459212463857246217),(490,4686036000755102965813),(495,1139514613868953628),(496,3800475183379724541977),(497,1135023666544517174),(501,468430991934496847),(504,954863187030450230),(510,314474552268048816757071593516),(512,84122438541352),(513,311987186397950438711348264985),(514,71939794170730649237241908),(515,9408879926216064401448),(516,1040432129505411112),(517,1144053407936053374),(518,14363033724),(519,309507981810233192333313384485),(520,609131789181803503480588009512),(521,139103590424628),(526,106113879048232),(527,139652271947876),(530,67706597951743497194602537),(531,1035945019129495576),(532,5608368711287790272536),(533,16980295892),(535,572024229395554366),(536,53332622811168),(537,220698924347031577),(543,1144037464882528343),(544,314474551308696521685982322694),(545,4686036001857030864941),(546,8523219990610918957096),(548,96768030212136),(549,69827377635407),(550,7969714102104837243013),(552,1040449721691324548),(553,1098968479300739124),(558,68916741679864183400759428),(560,126459139006569),(562,9076766458802043297844),(563,9335016377178527531072),(565,1035945570361876582),(569,74357940782199408543555636),(572,8389091381),(575,7969961819877565243545),(589,8113946876473259188664908760375314),(595,116556353568855),(598,140203235270695),(600,30225359338370646485041156),(601,117659958190103),(602,69521425955105633276846121),(603,569519521424225352752196542505),(604,140203235794984),(605,9076653868811560542248),(606,9408979012007151444116),(608,292763115588919313),(612,47834259382294),(614,7859137218253643218984),(615,1148557007630352436),(616,968361891083747463),(617,314474552673773600288448823340),(618,999917878962077846),(619,8523395679932775022742),(621,14429438005),(627,136904567431383),(629,14228103265),(631,16711868569),(633,8456421429),(637,8456708182),(638,1013410532009648168),(639,819724409534857270),(640,1040449723704746024),(641,4685909891720541642777),(644,98410653196317),(645,35893516918730857462395918892006711334),(647,628947897159993720095716720790),(648,819740902477799478),(650,7969952807179208827016),(656,1035897191648772182),(665,846760851511083048),(669,9150598488138068787264),(671,8486322019207656554536),(672,1134976383652405334),(674,562985691509088288),(675,1783495277937418316),(678,4095636603756207259692),(682,7896161332229927927872),(683,1031424929914322984),(685,7896161326732369788982),(687,572025878931218477),(688,1040432131048800296),(689,38388006918185253673017390),(690,8264713370898394423321),(692,4686035997457977614398),(694,1148524020133732499),(697,9076622334266440745000),(702,864760405808562240),(703,123709488111769),(704,1008875593884500054),(705,309521885748574968614087933996),(707,123709353599109),(709,8523368657784919220356),(713,9408979010356273111092),(714,55531981676597),(715,74355911599816155940028456),(718,2576175536109455283082613892792364),(720,7969862720892540354693),(722,963870384137904182),(723,7896071222853985009728),(726,9371815287538842992813),(729,8322211925),(733,36573806365385931802943496),(736,2576118579078961000194774382510120),(738,8486529200182671515712),(739,6510272597),(743,495452590638030889),(756,1139537157682937943),(762,702645111263764504),(764,10469777493),(781,1842020078498029585),(786,1098998720098902164),(789,6050824823140545462297),(791,123709286195287),(793,1013427027905290292),(795,314474552673922236670552981580),(805,8522967767039405907993),(808,96218274398248),(817,139104933036245),(823,16980549684),(825,16443547700),(826,16443416628),(829,16711983319),(838,16980582583),(841,562985690770677785),(842,2040024),(843,16979533911),(845,727940178971566247381821734952),(848,9408695262138332397718),(851,77072858387118536547295257),(853,69827377619015),(860,524930102672417253277450035241),(863,1139548161054703677),(867,4026982453),(869,4685909891720541560857),(888,1787951593732325385),(889,35736074264598),(890,213858904293420),(891,222652312633348),(893,224851335888900),(894,959351393092788276),(899,5608481308422950846488),(903,123709756735703),(905,562985690569449504),(906,1040453574142926998),(907,3350807),(909,69825297129531),(910,10268778512),(911,38388006891177951707627582),(912,562985691106353184),(913,3318049),(914,972865490711117840),(916,3252517),(921,3252519),(924,3350823),(925,216057927548972),(926,14646976032994075500562),(927,217707194990636),(929,222105241501740),(930,224854020571180),(932,572024229395554336),(935,16912228437),(936,2039961),(938,213861052039244),(940,126451958226985),(942,5704925261),(946,1139528367697559616),(949,1837537373954097228),(950,139100100599860),(951,1819489987679658030),(953,3252549),(959,3318087),(963,217709342736460),(964,1013430326977044532),(965,224307217989731),(968,123709421158521),(971,968374535534575763),(972,1139528367697477686),(973,118208238657671),(977,436896996973273113),(987,968374536339898420),(988,88520954478620),(989,1842020079102066713),(992,572025878663061551),(995,486445941139087401),(996,88520953921552),(1004,9298185953725382230215),(1005,117111210000518),(1007,2213848004917117108228),(1017,972894631258988697),(1039,7933059306387204677782),(1040,571992889958408224),(1064,4503229787092090940668270696914985),(1065,1148541615004647628),(1074,4685972942113311342617),(1076,139103724937380),(1077,432397796801888332),(1081,69826370822199),(1129,463924093772251215),(1131,69827377741886),(1132,3320801285721727492102),(1135,10268852361),(1138,4685968447310448222249),(1141,47832447057945),(1142,74357940782199408342237236),(1144,572017630178107414),(1147,34088551882774),(1149,84122639843380),(1157,119305065365528),(1161,972894631594500148),(1164,7969682573058013659200),(1168,106115557081140),(1169,119307280056404),(1171,977386682524008512),(1173,16980582615),(1175,4686035998007800291353),(1179,977381184965869622),(1182,106113677860892),(1183,88521223381056),(1186,689132662241525788),(1187,86321931657268),(1188,25993934493259411985842180),(1192,140204712845525),(1193,3691421732),(1194,9371959417022582866041),(1196,117108525670452),(1198,16980418748),(1199,3320765255823988736044),(1203,1098981673708707892),(1204,117110606028852),(1205,122604070346814),(1206,118210855846020),(1207,117106310848599),(1208,3763527634444456624153),(1210,104465886683271),(1211,127008023158934),(1212,118211795427380),(1220,8412688191692588777604),(1223,16980222140),(1224,972894631258988691),(1225,1148518522239320087),(1229,140200551833772),(1231,17114800372),(1237,1139529467276009619),(1239,69825498669118),(1242,27203708975713964955967520),(1248,38387195238944507204976679),(1249,1148524020133584948),(1250,959370086669557812),(1251,118207768879236),(1252,84122774044758),(1255,100615582834820),(1257,3837386693622905561120),(1258,436884902009708561),(1259,117107988676660),(1260,55529364168745),(1263,117108257235078),(1264,7969714099905612644497),(1266,571992890495336480),(1267,571992890495352870),(1273,118761551667336),(1274,139101174235188),(1275,4686036000755103023164),(1277,572008834085085206),(1279,1040449725718012039),(1280,139100905914420),(1282,1144000075715813473),(1283,1098981675453677620),(1288,127008962699471),(1293,138552693456993),(1294,16711983287),(1295,1139528367697264668),(1297,4058752127205888040982),(1301,571992890495377446),(1302,103915527053364),(1303,16711606324),(1304,16712114228),(1308,1148524020133707828),(1309,1098976177224319028),(1311,623995531359238160629116338228),(1317,68723839262773),(1319,218254266122244),(1323,1135037963283333292),(1327,124807187562548),(1328,10133700633),(1329,68723033800733),(1330,124805576818740),(1335,38083524775852071021019158),(1339,959364588843016244),(1340,139103590695076),(1345,118211795460148),(1350,968358592548855860),(1351,247720521641435143),(1355,38387896237737305700835372),(1356,30240126844950),(1364,75566940623001156706558099),(1370,999917329071923353),(1371,1022374296796299300),(1372,118761551192116),(1373,118211795263540),(1381,959382182706593844),(1383,139102919041076),(1385,117657945956485),(1387,136904298913844),(1389,972895730301067411),(1390,118209782145156),(1395,4685968444011913396272),(1396,954848892909838389),(1397,1107994922022486151),(1399,123709555245192),(1400,2040033),(1402,972869339471618183),(1403,1031424930250530868),(1404,571992890495377430),(1405,1139511321576022068),(1411,105011884302430),(1416,139098758209588),(1418,125909249073204),(1419,16979968052),(1421,8523368657785120546951),(1423,2040023),(1432,46733271146501),(1436,9076694401208206639236),(1437,1144019871287713966),(1438,38385424153325907137044505),(1439,314455812589526081664652034054),(1449,544992186539229222),(1450,8191327264458147291289),(1455,123709555261576),(1460,3837386691972967055367),(1462,69827377872958),(1463,1040455223477338247),(1464,8523364126693675565190),(1468,8412688191692588884104),(1471,139653010940109),(1472,2109620692289712716710386317246500),(1477,140202833805519),(1482,436884902009765913),(1486,8523368657784918950023),(1489,46733808074805),(1495,1035953266741813289),(1496,4612068867280560570412),(1500,3173083187703512612868),(1504,34088551653395),(1506,15503843494),(1509,106115690905654),(1511,391851654649405465),(1515,37478951172067865758367772),(1516,1148553160413692070),(1517,572025876515348512),(1519,1819489987478298665),(1525,69822679752751),(1527,959381083128012935),(1532,968361891083763860),(1533,4685909879623900274705),(1535,69825296998447),(1537,405368501919383568),(1539,247727118711201797),(1540,972895731106373767),(1550,563017027993190445),(1552,2039832),(1555,22542136057861),(1556,103908211408928),(1559,38387232159441056772317225),(1564,468430992672219143),(1566,486445391383175204),(1568,3837386691975785865248),(1572,486445941273698372),(1578,8522967772538641825847),(1579,423386197420032007),(1580,130857387729111),(1583,9371981942711529709673),(1587,140203236532400),(1588,468430992873914404),(1589,3837377657284981891077),(1592,34088820334614),(1600,139103590383803),(1601,572025878461554743),(1604,1824027674583752780),(1617,118760544542855),(1621,3837386668332997222436),(1623,999917878961954951),(1624,8523395679932774531204),(1625,69827377872990),(1626,1148556458747240655),(1630,14631403599),(1636,2089231806845254059076751080964100),(1638,292766964148076561),(1642,563017030878896181),(1644,4021840609816753848364),(1645,2040021),(1650,17114833125),(1651,16980590821),(1662,123709353894045),(1670,9076770979996407218326),(1675,1842020078028251140),(1685,123709958054048),(1692,15101313239),(1693,118761551274117),(1695,135255434215631),(1697,16980418724),(1708,1040455223477985413),(1711,9076770979996205965462),(1712,436884902143926289),(1719,4686035998007800373303),(1723,1139528917520195737),(1724,68723033915421),(1727,68723168157725),(1735,7969714099905612644361),(1742,127008022667411),(1743,15100780697),(1746,139103590424764),(1748,1040450275138723976),(1754,35737819324445),(1759,972885831676248197),(1767,4612122903329531928601),(1769,423386197419933718),(1772,1040435979809603750),(1777,140203236311206),(1778,38386715538020300621275180),(1780,727940178971584252433408524294),(1790,8302034750497363517593),(1796,391835709717291015),(1800,563017030409134125),(1806,436901396496179225),(1807,572025879535558743),(1810,17114800341),(1818,123709354016928),(1821,114905475432480),(1824,139103322087600),(1826,139101979811997),(1828,544996034964398118),(1832,55529028624425),(1834,224306882322510),(1836,55528894382085),(1837,3837386660635610390535),(1842,123709554950289),(1843,47833453633555),(1844,30240126803997),(1845,33539064520742),(1847,47832447000584),(1850,15101313237),(1855,53329065615377),(1857,4649011904371877331020),(1860,47832447107091),(1863,423386197419933721),(1868,139652338819167),(1870,572017629976780822),(1872,38386900045993434027507756),(1883,391843407708102681),(1884,9224371956382669693085),(1886,123705863905296),(1887,69825095983126),(1888,130855843766437),(1889,68723436593188),(1892,100061396803607),(1896,572013781216305199),(1899,139103590686896),(1904,3542180232303420735516),(1906,38388006841631757058891829),(1910,1648378493358686257),(1911,2213848004916915970054),(1912,14295441541),(1914,391847256133115929),(1918,463904850171043881),(1919,139101174472756),(1930,7969961814378463568008),(1931,4685909891719199383577),(1932,117108257210502),(1933,572008833883758630),(1936,38387232159450402621153321),(1940,29319587423463797267275822),(1942,436884902143983641),(1949,69827377856572),(1956,549493033964593171),(1958,572024229798355023),(1969,4685936901221664596009),(1971,30829748429675369062522886),(1984,468430992672546863),(1987,47831507476487),(1994,906210194384828244073138995238),(1996,463901001746030614),(1999,314473646016437503046470606892),(2003,14905752932454842638377),(2004,125348016988201),(2029,131404123218092),(2039,6752310062980900307046),(2044,4685909879624235933725),(2059,30240126869509),(2060,68726725025851),(2064,7084369465202650300469),(2066,1139548160517775548),(2070,139104999710772),(2080,140202833780940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753631 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39645b4806502e5 0xaf413685d70b12 0x20fa032c3a70182 0x19442280738052) (w 0x1bfc12d81770a4e 0xaf413686f50e7e 0x3322032c2750182 0x175c2c48e5903be)) (q (w 0x3dc420808d083e 0x1b1c123847914de 0x22e1d38065057a 0x194045800d0749) (w 0xd2032c3a70d5e 0x211423085890446 0xeec23c80290b62 0xcc34c8065074e))) (q (q (w 0x13ac00040358002 0xd61d384fb006a 0x1cc409985d700fd 0x11e43a1873b0efe) (w 0x2e54390815904ce 0xd419d81791b9e 0xd61d380330002 0x235c295819300b5)) (q (w 0x1263e0854b0092 0x16e0248e1d070d 0x15da032c52b0ed5 0x37a203fc54907d6) (w 0x15dc16f84c30c7a 0x345c3c784710026 0x1943aa87390c36 0x3f4095852b0a36)))) (q (q (q (w 0x2112045c07f024a 0x2de2eb80ab8052 0x171c02480a30116 0xa02045c3a700b6) (w 0x19437d80ab0362 0x16fc302873a817f 0x234c34d863b0e62 0x5140a580bf07d2)) (q (w 0x171c02480a30aea 0x8bc045847900b6 0x12405180b7074e 0xd400083a70b8e) (w 0x99c053405b8066 0x373c5ca872102b2 0x12402d833b02f2 0xce0008033006a))) (q (q (w 0x1a64011c2db0045 0x301c0114035845e 0x3d22011c22f0d32 0x542ca8bb90582) (w 0x8c02a883f0076 0x1a64092812b0062 0x561d384fb0002 0x32cc2a18d2b0041)) (q (w 0x10e4291871f04e6 0xd1c6bf8f3b0ac6 0xe9c420884709f6 0x115c22c8cb28047) (w 0x126c772844b014a 0x1d1c32081830532 0x5c3eb878b0e46 0x1bd411a80030026))))) (q (q (q (q (w 0x39643a287430e7e 0x1b1c4a982db006a 0x11e41178699057a 0x59c01183a709f6) (w 0x20f415a818e8007 0xc40e8021090e 0x59c42388410046 0xcc27d8001002a)) (q (w 0x1344214003874e 0xdd4128883c802b 0x14c412d871f02ce 0x1b1c39f832b0a3e) (w 0x11e411782bd04da 0x210a00bc841002a 0x392401d81671a56 0x2db4659826b0a86))) (q (q (w 0x5400b80470c06 0xe9c420822f08f2 0x400183a709f6 0x14441d40038066) (w 0x210c00bc83d002b 0xcc1d389710043 0xa9c1c940238006 0xf8476880c10702)) (q (w 0x1a6415e8ef501fe 0x1b1a010c3a70042 0x131a01ac22f0806 0x14dc4c984c91d06) (w 0x35e415d863f0a46 0xe9c00b88bd10fe 0x2f2c0c082828077 0xe9c01d8017111e)))) (q (q (q (w 0xc0118021006a 0x208a001c0330002 0xfba00bc05119fa 0x125c75f84c501fa) (w 0x1e9c29c84230a9e 0x56c11787450f02 0x3cec21c80f1004e 0x159405e83a70676)) (q (w 0x211c203884c8043 0x2dbc42340239076 0x3a406b8079001e 0x2f42788023103a) (w 0xe9c01380a312e2 0xcc00180211086 0x5143ef40218002 0x33640d8895f0a9e))) (q (q (w 0x89c0ad822f05c2 0xcec79d84390236 0x21344298e748047 0x3ae201ac23b09e2) (w 0x10b41b385430d5a 0xf9c1fa81ef098a 0x2bbc20d81eb095e 0x121c03c800f13e6)) (q (w 0x2074278858701ae 0x67c05e80351076 0x292c16e82e10c7e 0xe9c19d80270146) (w 0xcc01080231086 0x2102010c0010006 0x944204023809a 0x166407884b08077)))))) (q (q (q (q (q (w 0x8bc0718ba305c2 0x84011833b1662 0xcc42180010006 0x2132001c02109e6) (w 0x3c42074021801a 0xcec298822f05c2 0x14441e4023907e 0x8c41d83a70067)) (q (w 0x8e00080030076 0x254c0b982071679 0x8bc011901705b6 0x8e00080030d32) (w 0xca410c86f10669 0x69c2ee824b13b2 0xa44218e7f108a 0x11e1d384790aca))) (q (q (w 0x210a02ac0291f51 0x4001804709d6 0x178c2ce40238046 0x1f1c76184d307fa) (w 0x17740a3824b0abe 0x1102023c3a7034e 0x144448405b8676 0x272045c0291102)) (q (w 0x33540788439045e 0x1a64023808b0676 0x16a023ceb7074e 0xe9a02dcf87045e) (w 0xc01180470c5e 0x1242b140478002 0x3adc02d88430f82 0xc0008023008e)))) (q (q (q (w 0x11e1d384fb0047 0x28c20180171079 0x298c1a283a7004e 0x2ac0d3814713b2) (w 0x11c1d380270146 0x5e00080030046 0xa419d81511169 0x11c0018001028e)) (q (w 0x16e41e8049802e 0x62c4218e7f0fd5 0x100c40e805b1796 0x298c4ec832b068a) (w 0x8c0018001034e 0x21140248017008e 0x3421f40018052 0x11c00b8001074e))) (q (q (w 0x2ba000c8030046 0x2dbc3ed400381de 0x5e278807915de 0x24c0b089910331) (w 0x13c400b8cb5085a 0xa4090821b18ce 0x11e2d984288047 0x44420085a1001d)) (q (w 0xb5a024c38f021a 0xcac04b405b8102 0x2045c98f1c82 0x25e423884100b6) (w 0x210a04ec4ed0729 0x1240004097812e 0x44e784088093 0x210c00b800b1076))))) (q (q (q (q (w 0x25c4218027107e 0xf54425400b874e 0x5e04b83a7000a 0x210c00b81430001) (w 0x210c013883f0016 0x2132005c3a7012e 0x10b200bc001037a 0x2d7c16a83f30422)) (q (w 0x9c05184f50102 0x210c00583a70002 0x9f4000400b812e 0x37c6bf8824814b) (w 0xb5482040a78002 0x2c42340ab89ea 0x80c1ed84508017 0x4ea05bc3f713fe))) (q (q (w 0x20ec05ec1130552 0x277c05e40bf93be 0x20ea05ec4e31636 0x3bc44e74017802e) (w 0x20ec0e286870ae6 0x212a064c0010102 0x3241d380051496 0x135a06ac3a709f6)) (q (w 0x150c74c84e3093a 0xcb42e0826f0db2 0x3d407789e705ba 0x16c4005800111ee) (w 0x3241be86c9057a 0x25bc27940c981aa 0x32441e40d5874e 0x24f415a83c681af)))) (q (q (q (w 0x354363832b1afe 0xd8a06ac00101ae 0x35400b40e3830e 0x3d44938138802f) (w 0x20947b3893f1ba6 0x29c6bf87c10182 0x142548001112e 0x152c16c82bd18ae)) (q (w 0x1b1a053c3a70016 0x152c6bf88d704e2 0x29c42580d58002 0x16c400580170192) (w 0x21e2053c3a7000a 0x2c00b854b088a 0x3a606480a70b62 0x1582053c0a71075))) (q (q (w 0xad405384090216 0x2102053c0e90002 0x29c03a89c9103e 0x58c0f840e98002) (w 0x35c15a800101d2 0x406b893d103a 0x3a62d8800b0a5e 0x415a81cf0891)) (q (w 0xac405b80811162 0xbc407480d709f2 0x29c00b86c90002 0x223405e8878802f) (w 0x2f60538840816f 0x2f42718057017d 0x3240538017016e 0x149c45340178002))))))) (q (q (q (q (q (q (w 0x18da02bc3a7001a 0x223424880cd016a 0x15e02b83d51116 0x1704144826f15cd) (w 0x254c0cf815b03de 0xdf407789e703a2 0x15c42587650816 0x16c400580010102)) (q (w 0xe9c15e8017001a 0x29e1d380b300af 0x15c1fb82d31079 0x841d34057814e) (w 0x35400540a7802e 0x29c2d880571082 0x107205ac017081a 0xfdc1018989005a))) (q (q (w 0x2d427680870102 0xb600b800100ae 0xb4222852710f5 0x16c4005854b002e) (w 0x10ac42080a71096 0x140441d4017802e 0x5e000802d002e 0x20f2016ca4b1125)) (q (w 0xb446440579496 0x15c425402d802e 0x210a02bc3a7000a 0x38c13c40a7862e) (w 0x2041d3800500ae 0x29202bc8410002 0x29600085150216 0x26d205ac0571075)))) (q (q (q (w 0x1f2205bc33b0a56 0x2dc2a4857708de 0x2940b3852f0a36 0x213205bc00109f2) (w 0x20f405b88430156 0x1042055c001016a 0x20427c82f9139e 0x2d62d288d10d06)) (q (w 0x15c00b80010156 0x3c62055c3a7000a 0x281400080b10ada 0x38c41d81951086) (w 0x405580570102 0xe9c0008005016a 0x15e4208057002e 0x15442a78e691dc1))) (q (q (w 0x3cec46b83ad0872 0x372055c37d0676 0x387c01680c105b2 0x157c06e402d8a96) (w 0x220c43c81c70e36 0x42a58e1f005a 0xb61d38005002e 0xb425480ab1079)) (q (w 0x20ea016c83b00ae 0x15c01680a701aa 0xe9c002884b0002 0x14bc49f8824805b) (w 0x427c80a5016e 0x8dc12982b6814f 0xbe44e7813b01a6 0x20415884f905e2))))) (q (q (q (q (w 0x2ae0168001002e 0x178c2918ea11f3d 0x3cec147829506f2 0x211434c83b3075a) (w 0xbf4055881d0fd6 0x2c42184fd00f6 0xac40528167014e 0x4016805709f2)) (q (w 0x2c27c82f28017 0x212c000802d002e 0x2e42083a7000a 0x224a016c6971095) (w 0x210a02bc88307aa 0x270478d407b8c5e 0x29e2e388a0814b 0xe9c03d800b09d5))) (q (q (w 0x2104005840d0016 0x1ee1d380b30017 0x2ae41e8a4b1075 0x212c0008d771039) (w 0x2ac005883d1b6a 0x3ca436340ab9076 0x9b40018601107e 0x211c00584bf057a)) (q (w 0x13ec41d80170156 0x20f41d3800b097e 0x22746cf88268007 0xf2c21c833c8163) (w 0x1bdc0ff869d12be 0x56c0da876f1cb2 0x18042dc80b10d8e 0x3bc055811f015e)))) (q (q (q (w 0x25c15e83c11456 0x36d4001837d006e 0x400584bf074e 0x97a01bc83d1076) (w 0x36d4274805d0312 0xdc27f857d0b02 0x12fc00183a70002 0x9b40da40038016)) (q (w 0xe9c000811f0bae 0x2c25f837d057a 0x20ec0018017108e 0x2fe40004003907a) (w 0xe001807a802f 0x13b449e80491039 0x2b201bc00b0002 0x12600580010cda))) (q (q (w 0x12403dc529107d 0x126001884b006e 0xc024852f006d 0x42bf8842806f) (w 0xe00180370016 0x434481bf00f5 0xde40e800b0006 0xeb41ba8509060d)) (q (w 0xdc3dc89190672 0x20478a816703c2 0xc089868909da 0x2001c00b0002) (w 0x3d8c417400b89da 0xde0018823104a 0xce48108e510449 0x71a024c0030002)))))) (q (q (q (q (q (w 0x12436382e1034e 0x425480df006e 0x1ae444540498006 0x11b420d407b90f6) (w 0x25b426a85430aee 0x59c09d80cf01b6 0x222a04bc001027a 0xdc294887b0786)) (q (w 0x409d8049012e 0x1261d384bf09f6 0x3cc6df8e3b0829 0x4f40b3813b012e) (w 0x150c1fb8d9d12ee 0x12602480010e2a 0x13ec41e8af91075 0xe9c25f804901ea))) (q (q (w 0x15c1c8883c8093 0x367400189ab1096 0x27543f740578002 0x20f400183c30672) (w 0x46ce8057006e 0x20ec5fd87ea80af 0x33c00b893f0006 0xda00bc001021a)) (q (w 0x15c03d80170a52 0x3c6ce807d0006 0x4024807700da 0x15f42dd87fe802f) (w 0x367400b88cb09fe 0x1f403b806d001e 0x12fc000804900a6 0x210c1d38003011a)))) (q (q (q (w 0x25b200bc00109da 0x15ac2898ef10f2e 0x23460489df156a 0x12746af8d0d074e) (w 0x5c34480010226 0x12622f841a806f 0x1b465783f90a1e 0x44c34483a7011a)) (q (w 0xcdc0b440578002 0x1fac4ea843100f7 0x1f2203ec0031042 0x25e04f883f0a52) (w 0x1dc09b816700fa 0x14142898797001e 0x357c2a1856b0e36 0x44c344808d16aa))) (q (q (w 0xdc02b83a70002 0x78c422407d802e 0x27541bc80c300f6 0x211c3f585191ac2) (w 0x25c0018821107e 0x237c007813702ce 0x15c03e84a3094a 0xdc00b80010226)) (q (w 0x143c036804880af 0x36c4b6800f09aa 0xe9c0468001019e 0x1ee2fc883e8093) (w 0x44c34480570092 0xde01b80170002 0x41d3808d05cd 0x210c41e8017006e))))) (q (q (q (q (w 0x5e00084ed09b6 0xde00b8d9f0001 0x1faa024c4c10005 0x20740248ebd1cca) (w 0xdc000801709d2 0x1b40004017907a 0x143c3428846806f 0xfe426a841b08be)) (q (w 0xc1d385db011a 0x12601b80010222 0x47c24e8b9d084d 0xc1d385db0bba) (w 0x12202bc0010222 0x4ec02b8ae90312 0x44401b800b027a 0xf74422400b8002))) (q (q (w 0x211c1fb80378832 0xc1d385db0bba 0x1dc1634049802e 0xc1d385db0002) (w 0x1de03b845080af 0x15c423804908a1 0xc1d3800b0bb6 0x42768001002e)) (q (w 0x11e41ce80dc8017 0x369200bc0031966 0x2c00b884b06ca 0xfe408884d50a86) (w 0x286a00bc00109da 0x5c423404999ce 0xac40a080490166 0x13b41fc8111074e)))) (q (q (q (w 0x262200bc8430002 0x2c0c384d101be 0x13b41fc806d0012 0x212a024c0170002) (w 0x14bc77785e10d7e 0x220441181a7187a 0x34343218fa90006 0x5c0a0802f1086)) (q (w 0x13542a180030036 0x427683f90222 0x1b400480491312 0x5c00084ed07f2) (w 0x93c72884fe8037 0xe9c00184bf0036 0x395200bc847002e 0x20fc5b486351e9a))) (q (q (w 0xe040d08b3f0e8a 0xaf40ec8efd042a 0x363a00dc003077a 0x3c05c801b019e) (w 0x20ec7cc80f5089a 0xc276800b030e 0xac403d80010562 0x3ea4001401b8002)) (q (w 0x12fc27d801b1076 0x210c00b8847074e 0x2a462c83e4802f 0x32c42878b7f08d2) (w 0x13b4004811113fe 0x2ada004c3f70d0a 0x74442285d1034e 0xf241ee80f51532)))))))) (q (q (q (q (q (q (q (w 0xc1b784190a1e 0x3c77883f70d0a 0x13b400480771b3a 0x20ec00083a7011a) (w 0x40058317002e 0x11fc04d8238802f 0x5c000800b09da 0xe9a00dc3a7011a)) (q (w 0x5c00d800b00a2 0xe9c0018759002f 0x3c03b80368037 0x6c6ce83f70012) (w 0x177400084ed011a 0x15fc1d38003002e 0x2102005c00b0002 0x5e00583a712de))) (q (q (w 0x210200dcd6f1079 0xac4000400b8016 0x19fc5ec402f908a 0xa01bc84d108e) (w 0xac4422404980aa 0x126024883a80a3 0xe9c02484a70015 0xc0a3802e8093)) (q (w 0x24fc0aa402f802e 0x207401780490002 0xd1c4ec8050805f 0x4001802f002e) (w 0xe9c0058019107e 0x42ee8050802f 0x600b8003074e 0x20fa001c7c90e49)))) (q (q (q (w 0x5e00585c70002 0x5c421862f0015 0x2142000c3a70002 0x764285400b8a86) (w 0x13bc424401786fa 0x12600081fa805f 0x14600081c11a85 0x15600083571901)) (q (w 0xbaa02bc0010509 0x3cb2036c2cf01b2 0x5e460e842f043e 0xe6a03bc69906fa) (w 0x4036407b8002 0x8a412a897480db 0x28203ec1eb03da 0x14a438340978002))) (q (q (w 0x10400780d1101a 0x28041ab802b02ca 0x29e41528a5f14ca 0x40e080290bda) (w 0x328c0ce8af48057 0x20402782290a7e 0x41aa81c1010e 0x1d429f404189da)) (q (w 0xe7c0204087801e 0xac01483990ae2 0x2c46b402b9082 0x24007400b86fa) (w 0x42c68d9d162a 0x26e2ed8caa8083 0xfb408387170f01 0x18042db82c51872))))) (q (q (q (q (w 0x239461789e705fe 0x212204fc37d03b2 0x1d3c41f40a1801a 0x44426c40a98052) (w 0x196c1ee800f12da 0x114c53c82930c9e 0x2ae00084ed0ce6 0x122c068896d0835)) (q (w 0xa5c02987ff0276 0x5c04d8215138e 0x427685db03b2 0x2ac0cf81c9108e) (w 0xa400680410152 0x212441d80010ae2 0xae40188410056 0xa42b880c5029d))) (q (q (w 0x20f2020c8030002 0x202a04dc001018a 0x4020809b0826 0x31444a402b8056) (w 0x19445004041902e 0x29e40438a5f00d6 0x704339845310d2 0xa41aa8a1b0002)) (q (w 0x31542f4406b8002 0x2a61be8f21010f 0xdf405485db010d 0xf8a043cd6f1096) (w 0x12fc014808700ce 0x19c2e388a680cf 0xac014800d00d6 0x206c6b7804680cf)))) (q (q (q (w 0xa400680671012 0x53a033c8490056 0x12fc06287650ae2 0x11a035c0010052) (w 0x1ac014880d0a4e 0x19c02080670056 0x14c095402b8002 0x2f5c73581d103ce)) (q (w 0x2fac121852900ee 0xdf44f283ad0512 0x106000807302f2 0x29e41b586552049) (w 0x19e00081c10bda 0x104294805d074a 0x106014800d00e6 0xa41f8806707c5))) (q (q (w 0x229a020c02b0082 0xe9202ec00d1e2e 0x3402e801d0d96 0x21ec2818888803b) (w 0x3bb200ec00d003a 0xc5443981d90e92 0x27941d68bdf0522 0x13ec3ea817906fa)) (q (w 0x5e45478c270442 0xac014801d0082 0x1d3414d401d9076 0xb642a38c89149e) (w 0x90c293852517ae 0x14a45f580fb0002 0x279409283ad1782 0x2572015c17906fa)))))) (q (q (q (q (q (w 0x1cc294874f07be 0x8200ec001003a 0x7442440418052 0x233410088ae803b) (w 0x401488a30b66 0x19e610801c80bb 0x33944208f170815 0xa444588a50cf6)) (q (w 0xdcc420406b8416 0x1e62035c06b0b66 0xa403588871256 0x1ca00ec067003a) (w 0xbaa00ec01d0a4e 0x417440678002 0x1de000835a80d7 0xb92043c00105d9))) (q (q (w 0x44ac40a98002 0x2b600080d08157 0x382057c00101b1 0x407640b18002) (w 0x2de0008a30816b 0x19d205cc0010cdd 0x433940bd8002 0x30600082ca817f)) (q (w 0x6da061c0010599 0x477f40c98002 0x33e000836a819b 0x244a068c0011289) (w 0x450340d38002 0x35e0008a2c81ab 0x28ba06cc0011241 0x451c40db8002)))) (q (q (q (w 0x386000876c81bf 0x28fa071c0011475 0x450040e98002 0x3be000837081db) (w 0xed2078c0010e79 0x45eb40f38002 0x1e000800681ef 0x2a0a07dc00114ed)) (q (w 0x481640fd8002 0x41e0008a8c820b 0x2aea084c0010df9 0x44bc410b8002) (w 0x4460008aca821f 0x2bda08ac001159d 0x457d41198002 0x48e00085928243))) (q (q (w 0xc6a093c0010e0d 0x44b341338002 0x4f60008b108273 0x271209fc001162d) (w 0x455c41438002 0x51e0008ad6828b 0x270a0a4c00112d1 0x4476414d8002)) (q (w 0x54600081b2829f 0x31a0aac00113ad 0x420240c78002 0x56600087b682af) (w 0x27d2096c0010259 0x447d415b8002 0x4c6000813082bf 0x18ca0b0c00105e9))))) (q (q (q (q (w 0x419141638002 0x20e000808282d3 0x251a0b5c0010f11 0x4072416d8002) (w 0x5ce000835c81cb 0x3120bac0010381 0x400840c58002 0x5de00082088023)) (q (w 0x5c208ec0010239 0x401e41718002 0x39e00080e6807b 0x572075c00101d5) (w 0x413d415d8002 0x60e000846482ff 0xd320c3c00108a5 0x41d741898002))) (q (q (w 0x63e00085568317 0x14ca0c9c00104d1 0x409741958002 0x66e0008472825f) (w 0x45a0d0c0010691 0x405d41178002 0x69600084cc8177 0x9620d3c001099d)) (q (w 0x421241ab8002 0x6b600081ac8363 0x212a000c0010615 0x74421405180a2) (w 0x30741618bb08367 0xdf44f382270d56 0x176c34c81d9185e 0x124131823c836b)))) (q (q (q (w 0xcc419f854c8093 0x6de4fb88d716da 0x257a0dec4e71091 0x406421685310092) (w 0x17842f784550a3e 0x17fc0ab8c1d1906 0x163405f837d16da 0x1a14508869902d2)) (q (w 0x55e3ae886a8093 0x740148569107d 0x12fc028816986fa 0x144059884880a3) (w 0x20fa028c1b309ce 0x3c6c4f3863f02ae 0x7401488e50c02 0x55e0ec837d097e))) (q (q (w 0x7c76b80e11fb5 0x7a4464801f80aa 0x7c2a040e182ae 0x55c02e88ce82af) (w 0x17627384bf01c2 0x20fc02481b5108d 0x6cc028805d0052 0x212405981b3037a)) (q (w 0x10aa024c1b309ce 0x14c443540518052 0x20fc013816880bb 0x344aa80511096) (w 0x1c402481b30052 0x18c41e40498366 0x7c44b40519096 0x7c031884a803f))))))) (q (q (q (q (q (q (w 0x14d40c08584803f 0x20f4272848700c7 0x7400f8029107e 0x1e4200ec0490366) (w 0x6cc00e80710052 0x30c11e401d9076 0x12605188a2803f 0x1c6457800d1165)) (q (w 0x57a051c57d1129 0x5d4014880d00fa 0x2ce00e818f0316 0x16cc42086890b2d) (w 0x212c076818d0166 0x740c581750182 0x384008801c81c3 0x4640c3800e81c3))) (q (q (w 0x55e00e8175017e 0x1f40ab8535024d 0x63c0c581750166 0x18aa03ec0e1003a) (w 0xf40c5832b02ea 0x7b203ec07d003a 0x2ce15a80d9031a 0x62c0ba80291116)) (q (w 0x20f2070c07d003a 0x740c586890176 0x171c07040bb80fa 0x2cc44780bb111a) (w 0x1f400e81750316 0x2bc4059853a81c3 0x740c581750052 0xa607080bb00fa)))) (q (q (q (w 0x60c59c814101e5 0x4644e7819b09d2 0x7434480c1017e 0x328c0ce405580aa) (w 0x13b40078b390f36 0x2fc08c81210336 0x200c00e86890182 0x74008884b073e)) (q (w 0xe7c02a880280fb 0x1f400e884b0022 0x20ac0b6814e80ab 0xd0418e85271022) (w 0xe7c05f85910b06 0x2f6c38986990d12 0x7401e80731042 0x14c417b407d8052))) (q (q (w 0x396c059c6f7092a 0x31c2c888b70362 0x3242938029003a 0x1ca43b9807d184e) (w 0x2f6c410873f0e86 0x1cc01e85910e26 0x37f203ec029003a 0x1a2406081191672)) (q (w 0x66c1ba896b003a 0x7434480bf0002 0x1f603e839f1006 0x6da059c5910165) (w 0x2cc72d80590742 0x1ca406487730e86 0x16442c18c270e7e 0x20845ed87130d32))))) (q (q (q (q (w 0x7401e807300fa 0xa406387590052 0x212402a8041003a 0x210a014c8410cf6) (w 0xa403985c7050e 0x72014c01d143a 0x2124014883d02c2 0x200a00ec01d143a)) (q (w 0xa641f8841021e 0x20ec19780fd1039 0xa441e8841107e 0x4c441f40299086) (w 0x2d40b880668083 0x2bc0a74055817a 0x45c02a8add001e 0x2104020802880b3))) (q (q (w 0x2f406080588053 0x5dc22e40418d12 0x7404084ed032a 0x33c7fc881c80b3) (w 0x12a405c80590656 0x10c3e4809c80b3 0x1a64297842f103a 0xdf440180591096)) (q (w 0x1fac044884680b3 0xdf402c8d61013e 0x16601488031076 0x2de40478c290151) (w 0x241fb808916e2 0x11842ee84ed0102 0xdf400e8803108a 0x16401484a90d92)))) (q (q (q (w 0x25b45bc40099076 0x20409d80ad0162 0x210a02cc01d09da 0xac41d40098012) (w 0x24421801d000e 0x90c07b40098052 0x20f400488488057 0x235c5ff802a8013)) (q (w 0xec41d6871b0a52 0x30418e830706ea 0x4ea015c03d0d12 0x44c276808102be) (w 0x57411e4073822e 0x2b408380a9064a 0x200a03ec195001e 0x484401408980e6))) (q (q (w 0x2112047c5271096 0x12dc0ac409d803a 0x1a240c184ed0e2a 0x23c01585430bea) (w 0x42015c089063a 0x24014802b0a4e 0x1f2004c83d1086 0x2442040299676)) (q (w 0x25b40a081048013 0xae08580cd0292 0x3c015804b0321 0x52408584e100f2) (w 0xad41df402b819a 0x5c4054404b819a 0x1f60a48155001e 0x22603781b90321)))))) (q (q (q (q (q (w 0x20fc004802b1095 0x574044823c8057 0x3c055806b0186 0x5cc09c807b02e2) (w 0x1ae297881d017a 0x20fa03dc171001d 0x210c004802b00d6 0x1ae00380568057)) (q (w 0x210c00e802b0012 0x180446c8b528057 0x23e02b80088113 0x4d429280891c91) (w 0xdd40b381d1135e 0x1e4025815b0322 0x7442285f9027a 0x391408a81e48097))) (q (q (w 0x17e40258847056a 0x23c00485271096 0x58441d402b8056 0xae01588428097) (w 0x24421801d00d5 0x2c7c42488410056 0x35bc42540099082 0x7446088910592)) (q (w 0xc641fa800e8057 0x3bc417d80d3028a 0x22035c4f905aa 0xdf40524089812a) (w 0x242a584bf0eca 0x22044c84b0112 0x110c06e408f9ade 0x235c6598381013f)))) (q (q (q (w 0x242a588950b8a 0x23c00e85890b62 0xae004802b0112 0x3b411e80c30285) (w 0x231c04081bb0342 0x226004802b000a 0x12fc3b2831f1141 0x22440b408f8012)) (q (w 0x212c015808f000a 0x3ea015c0090b66 0x7e0dd81a1003e 0xac00dc01b0011) (w 0x12fc78b85a68057 0x3c5c44a40898b66 0x23c4978088811f 0x17aa015c0090056))) (q (q (w 0x5446348c49035e 0x1a6c1f384170792 0x11b439487330f8a 0x15dc04087870eaa) (w 0x162403f851d0862 0xb2401e854b0bae 0x142d28121143e 0x273a03fc01d097e)) (q (w 0x57c184806702e2 0x11ac08e81c50d0e 0x169423380c100fe 0x2e42d984bf008e) (w 0xac00488491096 0x6340b282ae808f 0x220403fc0c101f6 0xde404f4089803a))))) (q (q (q (q (w 0x175c2c488d71966 0x22444f408f8a96 0x23c41685271026 0x7a044c01d0a5e) (w 0x1fe03f88830102 0x3040e280e91bb1 0x39403f8823105e 0x1fe29786af017a)) (q (w 0x20ec2a58445014d 0x1fe044880300fe 0x2f40d289cf01d5 0x175c00c8555124e) (w 0x22600e8891097e 0x21e404484451125 0x1fe2a5807f1016 0x152c0c68b070605))) (q (q (w 0xc0c084822c8113 0x8f407d81330642 0x64c07189cf0112 0x30405e80e5034a) (w 0x2242e388a28113 0x11c03f8885102e 0x225a023c02b0012 0x16cc41f80050022)) (q (w 0xac42484bf0b4a 0x300a015c009008e 0x1d242bb80430a36 0x242a581790a56) (w 0xac023883d0d32 0x1a2c48586948057 0x2425f802b06a6 0x152c4fd883c8087)))) (q (q (q (w 0x10e021800901fe 0x21ea023ccdb0055 0x10c023884b0d1a 0xac00484bf06a6) (w 0x10e2e3883e8057 0xae015804709d5 0x11e00480951095 0x1fe00485b3107e)) (q (w 0x18943f98cbd152d 0x202449b808f1c22 0x12a434c854b1102 0x740558d6f017a) (w 0x1f0438980848113 0x2162a586990a56 0x21401e80890a21 0x22642480091ade))) (q (q (w 0x73200dc01b00fd 0x30409680e31de2 0x202c072801b10f2 0x2f403f802b0112) (w 0x214004401b803a 0x6c41e8179010b 0x156a00dc07f0056 0x21401e88810bba)) (q (w 0x7400484bf1ade 0x17742aa40859092 0x21400e8891112a 0x2425f807f0036) (w 0x38c0e6401b8056 0x10c66d801a8057 0x14bc418401b8012 0x24bc02b801a8087))))))))) (q (q (q (q (q (q (q (w 0x12c03fc0470012 0x20c02140858036 0x11c03f8085110a 0xb445140438036) (w 0x10e02180090b66 0x15c497804b1091 0x82c00d80090086 0x2e02004c8430036)) (q (w 0x6a46358641092e 0xfba00dc6f701e2 0x3e424c8e670992 0x22c21640439c12) (w 0x1a240c1813e808f 0x13c086807a8097 0xbec040805907f2 0x13e2748025090e))) (q (q (w 0x11a02cc00905e2 0x13a402c870f0132 0x16642588030012 0x120c4c781030b09) (w 0x1c3c4238099085a 0x24274801709d2 0x212c02c880306fa 0x12c41d40179082)) (q (w 0x212c42080171006 0xbc402d804e802f 0x1cc41d404b8012 0x2522025c8410096) (w 0x84c4f380130062 0xa8414581d3042e 0x5c1be800b036e 0x12d2005c09d0bba)))) (q (q (q (w 0x235c0db85430b62 0x40c1830906ea 0xf434481131042 0x20ec00484e90182) (w 0x5c00484e90016 0x2e40188410096 0x2c420802f1005 0x1dc2d6400b8136)) (q (w 0x2e00588028027 0x15742ac80471095 0x17200bc0091a72 0x235c22a80090ae2) (w 0x24026837d16da 0x4441d4017802e 0x22005c00b002e 0x147c2ce402f809a))) (q (q (w 0x196c0be40318a62 0x35641fb858b15b6 0xc4423404789ca 0x20ec01e8bdb008e) (w 0x1a647088009005e 0x2e0058017013a 0x2441d804708c1 0x2e00e80170016)) (q (w 0x18a00bc00900a2 0x139441e80090ae2 0x5c0178009090e 0x2c41e40178016) (w 0x2c00a80088017 0x1582005c841002e 0x4a41d880530512 0xdd418480f5007a))))) (q (q (q (q (w 0x30434381c5060a 0x2e0058848802b 0x210400581470011 0x40c180288017) (w 0x606281170d12 0x9c41f80bd069d 0x1c9200bc00b0012 0xd041d6816702de)) (q (w 0x207442584f501ca 0x9c1be8697107e 0x39a014c00b0012 0x20ec41f800909ea) (w 0x2c00480270052 0x200a00bc803002e 0x212400b80298136 0xa842de8bce805f))) (q (q (w 0xc6478837d10ca 0x2c764809d1076 0xb6005883d005a 0x2f3c2de820508d5) (w 0x3fc1be8e9d05fe 0xc2023c4bf0b4a 0xc604e800b01fe 0x11e0058011008d)) (q (w 0x125c0a580f10c81 0x46c4af8ea10e7e 0x211c2c48045044e 0xb401e801517b6) (w 0x1a647088031073e 0x11e023809d0016 0x12fc2b880911095 0x257c6f28c708097)))) (q (q (q (w 0x110c41d809d0196 0x3afc2c480450236 0xefa026c00b013a 0xdd40dd804f81b2) (w 0x211c737864b00a6 0x3b24026883b056a 0x13a026c02d0016 0x2db442383750c22)) (q (w 0x1342eb8a570bfe 0x1b2401682b50026 0x4e00e86af013a 0x4c026c0330011) (w 0x24023804b008e 0x4e424802f0016 0x2442580050c5d 0x52c00d402f8016))) (q (q (w 0x1624022811b1d42 0x2c34c809d0bba 0x293a00dc7430e7e 0x1e0400d8043184e) (w 0x2c70487450e7e 0x384401e882117b6 0xb4018809d0d32 0x4c0178017073e)) (q (w 0x8541e78c68802f 0x1d0c3bc86f70352 0x5c014401b8e8a 0x12340cb8e348053) (w 0x2473780610fd6 0x134005802d1076 0x9c00b8029107e 0x2124009800b0012)))))) (q (q (q (q (q (w 0x7401580668017 0x2c57880088027 0x58c3ec82fa8013 0x74278848702d6) (w 0x5e0b883008017 0x9e407808d1035 0xa60048f951c91 0x244208951119d)) (q (w 0x212c04a800909f6 0x9e00480268057 0x86004802b0041 0x1b6c2168123064d) (w 0x6ac0d382b90312 0x163c1cf86810172 0x2400e88cf0b62 0xac02483530042))) (q (q (w 0x13ea010c0091096 0x24122402d8012 0xc60168848805f 0x25c11d8b8b0631) (w 0xba021c4f10156 0x24426402f8e76 0x10b423a806a808f 0x2f427c87f30c4a)) (q (w 0xd7c666404b8156 0x14ac28d806512be 0x16242a289d31882 0x12c401404d8bae) (w 0x2742eb80190092 0x132025c0090062 0x34427c800302f6 0x175c00c852f1002)))) (q (q (q (w 0x200c357800a8007 0x8402580031086 0x175c01880190092 0xe41d8009013a) (w 0x1e8c05580351085 0x1bcc40e40218012 0xc41d80ff0042 0x2742eb80190092)) (q (w 0xe42480090062 0x38c45989cf05a1 0x2f402080e500aa 0x1c2010c0090182) (w 0x9c010800d0002 0x2aa2000c009073e 0x3e0aa800f01de 0x3944e7822b029d))) (q (q (w 0x30405e80551006 0x317c00c40218012 0x40108049001a 0x7400185b1073e) (w 0xe5c25d40018012 0x3a013c6830182 0xc22007c683017a 0x3ec00781eb14c2)) (q (w 0x1540238683004e 0x3042d8858f073e 0x740008003007a 0xe00c84fa8003) (w 0x4024800d18be 0x600e80090b62 0x266c0ae830101a9 0x7ac1848305007e))))) (q (q (q (q (w 0x2f402a80fb001e 0x3e01386830182 0x378a000c0011091 0x442340198222) (w 0x1b40e58018804f 0x7c25c80790942 0x20740068027017a 0x14bc0118842803f)) (q (w 0x212c00f8001102a 0x2a011c00d000a 0x14bc421400b800a 0x212c00f80230016) (w 0x11c016800d000a 0x3a3c25684ca8017 0x7e07f81d70a86 0xb40238001108e))) (q (q (w 0x2e424883b0016 0x2446580210019 0x1d400b81948043 0x3fbc6ec8803139e) (w 0x240608021038a 0x232c007800c802f 0x5400e80090b1e 0x2c1cf8001002e)) (q (w 0x233c0d688c6801b 0x24000800b001a 0x2dc4cf80468003 0x641e80010017) (w 0xefc03781a10719 0x415a812f00fa 0x60048049008e 0x402384a90141)))) (q (q (q (w 0x19dc33140018016 0x2e023802b1096 0x2402487511019 0xdec1bb802e801b) (w 0x1fd40c289e0801f 0x3c17f8d6101ea 0x17742c481d90346 0x9dc0fc400f8002)) (q (w 0x2f141f98bef03ea 0x11d4309800f0a42 0x18943f9842d088e 0x2f405188af09f2) (w 0x7401c80ab0d5e 0x982007c0090002 0x240ec82ff1f02 0x1c7409b40158002))) (q (q (w 0x54c3e484f90156 0xddc022801a802f 0x5c07a82ff06f6 0x3a240d1883d0202) (w 0x42ec81db03b2 0x3404e800f1092 0x20f40808000802f 0x211c38e8da88037)) (q (w 0x2f4312842d08ea 0x6c27c87f30156 0x4a00dc0010bba 0x10b469d8d3f0cba) (w 0x231c31287f30cfe 0x3c00b801b1216 0x34055809d017a 0x2c11888030002))))))) (q (q (q (q (q (w 0x15c4218047001a 0x242c0bf400b9076 0x2e023800b0d16 0x39405e8ef10025) (w 0x400580c1001a 0x12f465a400b9006 0x248c0b58163085a 0x11c005857101ca)) (q (w 0x197c009400b803a 0x2f405580970b0e 0x200a007c00109e2 0x1a005c00d0016) (w 0x3600e80010f46 0x16dc42281a30029 0x211c0ec86a71446 0x3fc006801f175e))) (q (q (w 0x5600e8001000e 0x20ea00bce7f0001 0x210c0058047002a 0x11c7128848802b) (w 0x3cb200ac0150037 0x74435083750866 0x407a81790182 0xa43dd87d6803f)) (q (w 0x17740bc89d3003e 0x740008007108a 0x196c1fd8018803f 0x2442380371bc6) (w 0x1bdc7d382128033 0x21c02f819f1d82 0x7440fb80d70256 0x7c423860d0032)))) (q (q (q (w 0x177400b87eb0916 0x382406080bd108a 0x3e402380ab02f2 0x74000800b000e) (w 0x1e0058179024a 0x4600a80110015 0x4429780071039 0x540b0883d002a)) (q (w 0x2b4a003c01b1086 0x5340aa80130216 0x2f4712889501be 0x221a008c0010182) (w 0x23ac411401391d6 0x21142e78036802b 0x7400480011076 0x163c2ff861503e6))) (q (q (w 0xa241ba8c6704ba 0x541a08693075a 0xec05e80050026 0x4007809302ce) (w 0x2c7128849003a 0x1faa002c007008e 0x4a4030883d032e 0x9404981670966)) (q (w 0x11c00580050002 0x8ec8204005800e 0x4e1e99040801f 0x1a40098aeb0545) (w 0x10c0cc800f02aa 0x304005811f0126 0x1c02380050d06 0xcc008400f873e))))) (q (q (w 0x2c08f8005001e 0x1641f8007008e 0x177400140078952 0x40028009118a) (w 0x28400488cf003a 0x3084001c0070003 0x140068842800b 0x20f400180db1076)) (q (w 0x145788002800b 0x1c10580008007 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h46 h58 h59 h64 h79 h92 h116 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3918,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z988 u81 81),Z1811,Z2823⟩,⟨⟨(R u100 Z187 100),Z4057,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1168 85),(R u100 Z2050 100),(R u121 Z3037 121)⟩,⟨Z528,Z1384,(R u100 Z2269 100),Z3352⟩,⟨(R Z800 u15 15),Z1566,(R (R Z2485 u110 110) u128 128),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z370,Z4117,Z370,Z370⟩,Z1214,(R u121 Z2100 121),(R Z3129 u53 53)⟩,⟨Z570,(R u85 Z1481 85),(R u46 Z2336 46),Z3471⟩,⟨Z894,Z1608,(R (R Z2567 u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3971 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4145,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u57 Z1245 57),Z2183,(R (R Z3207 u110 110) u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),Z1516,(R u46 Z2355 46),Z3522⟩,⟨Z924,(R (R Z1655 u92 92) u128 128),(R (R Z2616 u59 59) u179 179),Z3794⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z2945 121)⟩,⟨Z499,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u100 Z2251 100),(R Z3260 u128 128)⟩,⟨(R Z720 u110 110),Z1540,Z2416,Z3603⟩,⟨Z956,Z1756,Z2753,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,Z993,(R u100 Z1848 100),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z284,Z4064,Z284,Z284⟩,Z1182,(R u100 Z2055 100),(R u121 Z3041 121)⟩,⟨(R Z538 u15 15),(R Z1391 u92 92),(R u46 (R u37 Z2281 37) 46),Z3375⟩,⟨Z816,(R Z1579 u15 15),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1891 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z395,Z4124,Z395,Z395⟩,(R u120 Z1218 120),Z2117,(R u121 Z3143 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1496,(R u46 Z2342 46),Z3491⟩,⟨Z899,(R (R Z1627 u28 28) u160 160),(R Z2590 u116 116),Z3750⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3978 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨Z654,Z1521,Z2387,Z3546⟩,⟨Z929,Z1712,Z2639,Z3813⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2976 121)⟩,⟨Z503,(R Z1337 u92 92),Z2256,Z3317⟩,⟨Z788,Z1544,(R Z2431 u79 79),Z3611⟩,⟨(R Z962 u17 17),Z1782,(R (R Z2776 u53 53) u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1862 100),(R u120 Z2839 120)⟩,⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u57 Z2067 57),(R (R Z3102 u92 92) u116 116)⟩,⟨Z547,(R u21 Z1449 21),(R u101 Z2316 101),Z3425⟩,⟨Z820,Z1586,Z2541,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3958,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R u46 (R u37 Z1907 37) 46),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1222,Z2163,(R u46 Z3166 46)⟩,⟨Z600,Z1504,(R u46 Z2346 46),Z3500⟩,⟨Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3755⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,(R Z1102 u150 150),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,(R u121 Z1274 121),Z2215,Z3231⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,Z2399,Z3553⟩,⟨Z936,(R (R Z1735 u33 33) u36 36),(R Z2644 u116 116),Z3821⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,(R u21 Z1143 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2980 121)⟩,⟨Z507,Z1341,(R u100 Z2260 100),Z3321⟩,⟨Z792,Z1550,Z2435,Z3633⟩,⟨Z970,(R u100 Z1796 100),(R u120 Z2792 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3938,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R u100 Z1868 100) u116 116),Z2849⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4078,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R Z1204 u56 56),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨(R Z559 u79 79),(R u21 Z1461 21),(R u46 Z2330 46),Z3441⟩,⟨(R Z824 u79 79),(R Z1600 u79 79),Z2560,Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3964 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u46 (R u37 Z1913 37) 46),(R u57 Z2925 57)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u120 Z1228 120),Z2167,Z3193⟩,⟨(R Z614 u92 92),Z1512,(R u46 Z2351 46),Z3506⟩,⟨Z920,Z1640,Z2607,Z3769⟩⟩,⟨⟨⟨Z149,Z4025,Z149,Z149⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨Z495,Z1293,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u46 Z691 46),Z1536,Z2409,Z3561⟩,⟨Z945,(R u100 Z1752 100),Z2651,Z3854⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4050,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1157 85),Z2046,(R u121 Z3027 121)⟩,⟨Z516,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2264 100),Z3326⟩,⟨Z796,Z1557,Z2470,Z3641⟩,⟨Z982,(R u100 Z1800 100),Z2796,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3919 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R Z1817 u97 97),Z2824⟩,⟨⟨Z188,Z4058,Z188,Z188⟩,(R u85 Z1169 85),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨Z532,(R Z1388 u92 92),Z2272,Z3357⟩,⟨(R Z801 u15 15),Z1571,(R Z2486 u128 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨⟨(R Z375 u136 136),Z4121,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R u85 Z1482 85),(R u46 Z2339 46),Z3473⟩,⟨Z896,Z1609,Z2574,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3972 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),Z2188,(R (R Z3208 u110 110) u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),Z1517,Z2382,Z3524⟩,⟨Z925,(R Z1656 u128 128),(R (R Z2618 u59 59) u179 179),Z3795⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4033,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1129,(R u101 Z1995 101),(R u121 Z2973 121)⟩,⟨Z500,Z1331,Z2253,(R Z3261 u128 128)⟩,⟨(R Z721 u110 110),Z1541,Z2420,Z3604⟩,⟨(R Z957 u17 17),Z1758,Z2770,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u100 Z1849 100),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,Z1187,(R u120 (R u100 Z2056 100) 120),Z3052⟩,⟨Z541,(R Z1392 u92 92),(R u46 (R u37 Z2284 37) 46),Z3378⟩,⟨Z817,Z1580,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1895 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z396,Z4125,Z396,Z396⟩,Z1219,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1500,(R u46 Z2343 46),Z3495⟩,⟨Z900,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2591 u116 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3979 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨(R (R Z665 u69 69) u79 79),Z1524,Z2388,Z3547⟩,⟨(R Z930 u81 81),Z1729,(R Z2641 u116 116),Z3816⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u21 Z1140 21),Z2009,(R u121 Z2977 121)⟩,⟨Z504,(R Z1338 u92 92),(R u100 Z2257 100),Z3318⟩,⟨Z789,Z1545,(R Z2432 u79 79),Z3612⟩,⟨Z967,Z1785,(R (R Z2777 u53 53) u56 56),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1865 100) u116 116),(R u120 Z2840 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4072,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1194,(R u57 Z2070 57),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨Z548,(R u21 Z1452 21),(R u101 Z2317 101),Z3427⟩,⟨Z821,Z1588,Z2547,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,(R u120 Z1223 120),(R Z2164 u110 110),(R u46 Z3168 46)⟩,⟨Z602,Z1506,(R u46 Z2347 46),Z3501⟩,⟨(R Z904 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2600,Z3756⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨Z489,(R u121 Z1277 121),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1530,(R Z2404 u15 15),Z3557⟩,⟨Z941,(R u100 Z1749 100),(R Z2645 u116 116),Z3823⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4047,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R u121 Z2981 121)⟩,⟨Z510,Z1353,Z2261,Z3322⟩,⟨Z793,Z1551,(R u46 Z2437 46),Z3635⟩,⟨Z971,(R u100 Z1797 100),(R u120 Z2793 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R (R u100 Z1869 100) u116 116),Z2850⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4114,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1205 u56 56),(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨(R Z560 u79 79),(R Z1470 u157 157),(R u46 Z2332 46),Z3443⟩,⟨(R Z825 u79 79),(R Z1603 u79 79),(R (R Z2562 u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3965 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R Z2168 u110 110),Z3202⟩,⟨(R Z615 u92 92),Z1513,(R u46 Z2352 46),Z3517⟩,⟨Z921,Z1646,Z2610,Z3773⟩⟩,⟨⟨⟨Z152,Z4026,Z152,Z152⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R u121 Z2942 121)⟩,⟨Z496,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3257⟩,⟨(R (R Z692 u10 10) u142 142),Z1537,Z2411,Z3598⟩,⟨Z946,(R u100 Z1753 100),Z2656,Z3865⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u121 Z3028 121)⟩,⟨Z520,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2266 100),Z3327⟩,⟨Z797,Z1558,(R (R Z2482 u110 110) u128 128),Z3644⟩,⟨(R Z983 u81 81),(R u100 Z1801 100),Z2797,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u100 Z1845 100),Z2825⟩,⟨⟨(R Z270 u5 5),Z4062,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2052,(R u121 Z3039 121)⟩,⟨(R Z533 u15 15),(R Z1389 u92 92),Z2276,Z3359⟩,⟨Z814,(R Z1574 u15 15),(R (R Z2487 u110 110) u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1037 u92 92) u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2895 120)⟩,⟨⟨(R Z376 u136 136),Z4122,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1216,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u46 Z2340 46),Z3475⟩,⟨Z897,Z1614,(R Z2588 u116 116),Z3747⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3973 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R Z1957 u110 110),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u110 110)⟩,⟨(R (R Z644 u5 5) u15 15),Z1518,Z2383,Z3525⟩,⟨Z926,(R (R Z1657 u92 92) u128 128),(R (R Z2619 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4034,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z2974 121)⟩,⟨Z501,(R Z1335 u92 92),(R u100 Z2254 100),(R Z3262 u128 128)⟩,⟨(R Z723 u110 110),Z1542,Z2425,Z3608⟩,⟨(R Z959 u17 17),(R Z1763 u97 97),Z2771,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z996,(R u100 Z1853 100),(R u120 Z2837 120)⟩,⟨⟨Z288,Z4069,Z288,Z288⟩,Z1188,(R u120 Z2057 120),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨Z542,Z1393,(R u37 Z2287 37),Z3384⟩,⟨Z818,Z1583,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1041 u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,Z1220,Z2147,(R u121 Z3150 121)⟩,⟨Z596,Z1501,(R u46 Z2344 46),Z3496⟩,⟨Z901,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2592,Z3753⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3980 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1084 21),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u121 Z1268 121),Z2201,Z3226⟩,⟨(R (R Z666 u69 69) u79 79),Z1525,Z2390,Z3550⟩,⟨(R Z932 u81 81),Z1732,(R Z2642 u116 116),Z3817⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4041,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1141 21),Z2011,(R u121 Z2978 121)⟩,⟨Z505,Z1339,(R u100 Z2258 100),Z3319⟩,⟨Z790,Z1546,(R Z2433 u79 79),Z3613⟩,⟨Z968,(R (R Z1787 u33 33) u36 36),(R u120 Z2790 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1866 100),(R u120 Z2841 120)⟩,⟨⟨Z332,Z4076,Z332,Z332⟩,Z1196,(R u57 Z2074 57),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨Z554,(R u21 Z1456 21),(R u101 Z2322 101),Z3428⟩,⟨Z822,Z1592,Z2551,Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u46 (R u37 Z1910 37) 46),(R u57 Z2923 57)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R u120 Z1226 120),(R Z2165 u110 110),(R u46 Z3178 46)⟩,⟨(R Z612 u92 92),Z1507,(R u46 Z2348 46),Z3503⟩,⟨(R Z906 u17 17),Z1634,Z2604,Z3765⟩⟩,⟨⟨⟨Z146,Z4023,Z146,Z146⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨Z491,(R u121 Z1280 121),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u46 Z681 46),Z1532,(R Z2406 u15 15),Z3559⟩,⟨Z943,(R u100 Z1750 100),Z2646,Z3824⟩⟩,⟨⟨⟨Z181,Z4048,Z181,Z181⟩,(R Z1154 u151 151),(R u120 (R u100 Z2043 100) 120),(R u121 Z2982 121)⟩,⟨Z512,Z1355,Z2262,Z3323⟩,⟨Z794,Z1553,(R u46 Z2439 46),Z3637⟩,⟨Z972,(R u100 Z1798 100),(R u120 Z2794 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3940 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,(R (R u100 Z1870 100) u116 116),Z2852⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4115,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R Z564 u79 79),(R u85 Z1475 85),(R u46 Z2333 46),Z3445⟩,⟨(R Z827 u79 79),(R Z1605 u79 79),(R (R Z2563 u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3966 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1239 57),(R Z2169 u110 110),(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z616 u92 92),Z1514,(R u46 Z2353 46),Z3519⟩,⟨Z922,(R Z1653 u92 92),Z2613,Z3774⟩⟩,⟨⟨⟨Z153,Z4027,Z153,Z153⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z497,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2222,(R Z3258 u128 128)⟩,⟨Z718,Z1538,Z2413,Z3601⟩,⟨Z953,(R u100 Z1754 100),Z2662,Z3866⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4055,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1166 85),(R u100 Z2048 100),(R u121 Z3029 121)⟩,⟨Z521,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u100 Z2267 100),Z3328⟩,⟨(R Z798 u15 15),Z1560,(R Z2483 u110 110),Z3645⟩,⟨(R Z984 u81 81),Z1808,(R Z2804 u117 117),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z992,(R u100 Z1846 100),Z2826⟩,⟨⟨(R Z272 u5 5),Z4063,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1180,(R u120 (R u100 Z2054 100) 120),(R u121 Z3040 121)⟩,⟨(R Z534 u15 15),(R Z1390 u92 92),(R u46 (R u37 Z2278 37) 46),Z3372⟩,⟨Z815,(R Z1577 u15 15),Z2488,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1038 u116 116),(R u101 Z1889 101),(R u120 Z2901 120)⟩,⟨⟨(R Z377 u136 136),Z4123,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u46 Z2341 46),Z3488⟩,⟨Z898,Z1620,(R Z2589 u116 116),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3974 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z1958,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1254 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3210 u110 110) u128 128)⟩,⟨Z651,Z1519,Z2385,Z3545⟩,⟨Z927,(R (R Z1658 u92 92) u128 128),Z2632,Z3811⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2975 121)⟩,⟨Z502,(R Z1336 u92 92),Z2255,Z3263⟩,⟨Z777,Z1543,(R Z2430 u79 79),Z3610⟩,⟨(R Z960 u17 17),Z1765,(R (R Z2774 u53 53) u56 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1001,(R u100 Z1859 100),(R u120 Z2838 120)⟩,⟨⟨Z293,Z4070,Z293,Z293⟩,Z1190,Z2064,(R (R Z3101 u92 92) u128 128)⟩,⟨Z546,Z1447,(R u101 Z2313 101),Z3424⟩,⟨Z819,Z1584,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3689⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,(R u120 Z1221 120),Z2152,Z3158⟩,⟨Z598,Z1503,(R u46 Z2345 46),Z3498⟩,⟨Z902,(R (R Z1630 u64 64) u160 160),(R Z2593 u116 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R u121 Z1271 121),Z2214,Z3227⟩,⟨(R (R Z668 u69 69) u79 79),Z1527,Z2394,Z3551⟩,⟨(R Z934 u81 81),(R (R Z1734 u33 33) u36 36),(R Z2643 u116 116),Z3820⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1142 21),Z2020,(R u121 Z2979 121)⟩,⟨Z506,(R Z1340 u92 92),Z2259,Z3320⟩,⟨Z791,Z1547,(R Z2434 u79 79),Z3632⟩,⟨Z969,(R (R Z1788 u33 33) u36 36),(R u120 Z2791 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3937,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1014 u28 28) u148 148),(R (R u100 Z1867 100) u116 116),(R u120 Z2842 120)⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1199,(R u57 Z2076 57),Z3105⟩,⟨Z558,(R u21 Z1458 21),(R Z2325 u110 110),Z3430⟩,⟨Z823,Z1597,Z2557,Z3694⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3963 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u120 Z1227 120),(R Z2166 u110 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z613,Z1511,(R u46 Z2349 46),Z3505⟩,⟨(R Z908 u17 17),Z1635,Z2606,Z3767⟩⟩,⟨⟨⟨Z147,Z4024,Z147,Z147⟩,(R u85 Z1106 85),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨Z492,Z1288,Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u46 Z687 46),Z1533,(R Z2408 u15 15),Z3560⟩,⟨Z944,(R u100 Z1751 100),Z2649,Z3825⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4049,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u121 Z3026 121)⟩,⟨Z515,Z1358,(R u100 Z2263 100),Z3325⟩,⟨Z795,Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z980,(R u100 Z1799 100),(R u120 Z2795 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u37 Z1873 37),(R Z2858 u117 117)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,Z1213,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨Z565,(R u85 Z1478 85),(R u46 Z2335 46),Z3449⟩,⟨Z883,Z1606,(R (R Z2565 u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3970 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1242 57),Z2170,(R Z3206 u128 128)⟩,⟨(R Z617 u92 92),Z1515,(R u46 Z2354 46),Z3521⟩,⟨Z923,(R (R Z1654 u92 92) u128 128),(R (R Z2615 u59 59) u179 179),Z3793⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z498,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2250,(R Z3259 u128 128)⟩,⟨(R Z719 u110 110),Z1539,Z2414,Z3602⟩,⟨Z954,Z1755,(R (R Z2670 u36 36) u56 56),Z3868⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4056,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1167 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3036 121)⟩,⟨Z522,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2268,Z3351⟩,⟨(R Z799 u15 15),Z1562,(R (R Z2484 u110 110) u128 128),Z3649⟩,⟨(R Z985 u81 81),Z1809,Z2806,Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

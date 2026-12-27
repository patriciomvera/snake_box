import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s2720435 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738221977645) (lf 8855513644349823500462) (lf 15301640259)) (node (lf 12147925139) (lf 1613893) (lf 17249059008) (lf 12147925139)) (node (lf 100617059377319) (lf 5839151123) (lf 3342697) (lf 100617059377319)) (node (lf 62126769446957) (lf 1099008066820260004) (lf 1925283) (lf 62126769446957))) (node (node (lf 7231862348606289805445) (lf 69823350956091) (lf 811091) (lf 983124)) (node (lf 119859250946194) (lf 647245) (lf 3326229) (lf 119859250946194)) (node (lf 385059) (lf 4501428942933745877018) (lf 9664364560) (lf 385059)) (node (lf 3959873587) (lf 1108016365720846534) (lf 15436415078) (lf 3959873587))) (node (node (lf 1187977) (lf 140200686117039) (lf 17114783975) (lf 17046683744)) (node (lf 1297071879269613584) (lf 5167947789) (lf 3244331) (lf 1297071879269613584)) (node (lf 7315365933) (lf 6241755165) (lf 704540) (lf 7315365933)) (node (lf 103915996881045) (lf 1941739) (lf 131953475846196) (lf 103915996881045))) (node (node (lf 7674638256168252833928) (lf 141300197728433) (lf 8188035132) (lf 139654083887216)) (node (lf 10773132750418740527108) (lf 16040730831) (lf 3211591) (lf 10773132750418740527108)) (node (lf 3154436111) (lf 53332622934096) (lf 12886237248) (lf 3154436111)) (node (lf 1107989974220161190) (lf 1067481769849749676) (lf 12885590080) (lf 1107989974220161190)))) (node (node (node (lf 1204357) (lf 4362575917) (lf 62129722695729) (lf 1597547)) (node (lf 47832446984199) (lf 15369609413) (lf 3195139) (lf 47832446984199)) (node (lf 127005875314855) (lf 50583239802900) (lf 3342703) (lf 127005875314855)) (node (lf 132503030849705) (lf 1099008066820014244) (lf 1335416) (lf 132503030849705))) (node (node (lf 10134560903) (lf 69823216705591) (lf 2056437) (lf 15435874390)) (node (lf 3394471143134332092428) (lf 1925325) (lf 3293467) (lf 3394471143134332092428)) (node (lf 1925293) (lf 6241869909) (lf 15771762704) (lf 1925293)) (node (lf 12550840499) (lf 1108016365720617126) (lf 17047027838) (lf 12550840499))) (node (node (lf 24740957921293) (lf 17114325179) (lf 1040507) (lf 15301804132)) (node (lf 1335331) (lf 13758931085) (lf 3211569) (lf 1335331)) (node (lf 15906250925) (lf 53332690001999) (lf 876572) (lf 15906250925)) (node (lf 1098977826827436180) (lf 1941613) (lf 13087719478) (lf 1098977826827436180))) (node (node (lf 10403094675) (lf 1153027620231151792) (lf 69827176546398) (lf 10403094675)) (node (lf 125905692598437) (lf 62128917192783) (lf 3195211) (lf 125905692598437)) (node (lf 11879702695) (lf 1859683) (lf 1335380) (lf 11879702695)) (node (lf 4228358203) (lf 62129856897071) (lf 126456722931776) (lf 4228358203)))) (node (node (node (lf 1597587) (lf 4094009373) (lf 508966138500743216) (lf 17047249022)) (node (lf 1237127) (lf 56630687883271) (lf 3326211) (lf 1237127)) (node (lf 8486322024707295297670) (lf 52232641470487) (lf 9663905808) (lf 8486322024707295297670)) (node (lf 132504104607917) (lf 61029808365639) (lf 12215189558) (lf 132504104607917))) (node (node (lf 13356032135) (lf 11732696719070832541742) (lf 2056439) (lf 983126)) (node (lf 999903581619568782) (lf 1925339) (lf 3227941) (lf 999903581619568782)) (node (lf 1053944579064430754) (lf 6510321749) (lf 1335324) (lf 1053944579064430754)) (node (lf 12550824083) (lf 66528037642343) (lf 13087703092) (lf 12550824083))) (node (node (lf 112161729912964) (lf 17114325167) (lf 8523833403) (lf 131956831289446)) (node (lf 811043) (lf 7449747535) (lf 3277119) (lf 811043)) (node (lf 12684992653) (lf 69825364418639) (lf 17046683676) (lf 12684992653)) (node (lf 34638307680279) (lf 7584194637) (lf 125356540198966) (lf 34638307680279))) (node (node (lf 46731190509587) (lf 1153027620096835744) (lf 9445881521099734106334) (lf 46731190509587)) (node (lf 125906229502117) (lf 12396716465226540220432) (lf 3293521) (lf 125906229502117)) (node (lf 11745419407) (lf 1876069) (lf 1335392) (lf 11745419407)) (node (lf 12685107355) (lf 69826438291503) (lf 12885884992) (lf 12685107355)))) (node (node (node (lf 4630683653) (lf 105565801365676) (lf 1153054011597390000) (lf 15435874388)) (node (lf 1237129) (lf 1035941177349128326) (lf 3244301) (lf 1237129)) (node (lf 96768366002340) (lf 47834259308566) (lf 98965710602256) (lf 96768366002340)) (node (lf 8855301943827497320592) (lf 495453140528414758) (lf 1376340) (lf 8855301943827497320592))) (node (node (lf 11342520455) (lf 106115691372719) (lf 1859763) (lf 876640)) (node (lf 35736342732817) (lf 6241787981) (lf 3227943) (lf 35736342732817)) (node (lf 4094009381) (lf 6510321693) (lf 12885426204) (lf 4094009381)) (node (lf 32988906012692) (lf 893035) (lf 125356405981236) (lf 32988906012692))) (node (node (lf 927837190414786694) (lf 35738289143856) (lf 16846119099) (lf 983147)) (node (lf 1859747) (lf 7449862223) (lf 3178821) (lf 1859747)) (node (lf 3288719399) (lf 139652943790286) (lf 12080930868) (lf 3288719399)) (node (lf 30239925518358) (lf 110016382146554406048989228) (lf 12214796342) (lf 30239925518358))) (node (node (lf 46732801187861) (lf 811075) (lf 9445881518900173848766) (lf 46732801187861)) (node (lf 56628540203047) (lf 5839167571) (lf 3293535) (lf 56628540203047)) (node (lf 35737416622097) (lf 486445941139456068) (lf 15436374118) (lf 35737416622097)) (node (lf 35738222026781) (lf 132507192058031) (lf 704579) (lf 35738222026781))))) (node (node (node (node (lf 155655) (lf 35738221977629) (lf 1974385) (lf 15302418532)) (node (lf 12147925125) (lf 55531042086981) (lf 17248944320) (lf 12147925125)) (node (lf 96218610196615) (lf 14698569875) (lf 3309933) (lf 96218610196615)) (node (lf 62126769446929) (lf 1062975421309026468) (lf 16107044899) (lf 62126769446929))) (node (node (lf 2617434119) (lf 35738356211759) (lf 679987) (lf 17046683732)) (node (lf 33537319477275) (lf 745549) (lf 3211543) (lf 33537319477275)) (node (lf 483375) (lf 53332555817045) (lf 9664380944) (lf 483375)) (node (lf 3691405331) (lf 1108016365720846502) (lf 1925288) (lf 3691405331))) (node (node (lf 11342585993) (lf 17114341567) (lf 17114783927) (lf 126459138850916)) (node (lf 1319057) (lf 7315628109) (lf 3260715) (lf 1319057)) (node (lf 3984766962290204639244) (lf 1826911) (lf 786460) (lf 3984766962290204639244)) (node (lf 846776247694688404) (lf 1958123) (lf 12080578612) (lf 846776247694688404))) (node (node (lf 1543675923) (lf 141300197728417) (lf 7248511036) (lf 17046683768)) (node (lf 10773348923200854310916) (lf 13893165199) (lf 3227975) (lf 10773348923200854310916)) (node (lf 7449468967) (lf 53332622934048) (lf 548899) (lf 7449468967)) (node (lf 1107989974220161174) (lf 1957999) (lf 12885606464) (lf 1107989974220161174)))) (node (node (node (lf 1597573) (lf 4362575901) (lf 508967238281003088) (lf 1925315)) (node (lf 1252030384766599174) (lf 15369543813) (lf 3227907) (lf 1252030384766599174)) (node (lf 127004935774343) (lf 46734747664404) (lf 3252619) (lf 127004935774343)) (node (lf 132504104607919) (lf 1892455) (lf 17046683683) (lf 132504104607919))) (node (node (lf 11208302727) (lf 69823216672815) (lf 2007267) (lf 876630)) (node (lf 855771900466610318) (lf 1695939) (lf 3244321) (lf 855771900466610318)) (node (lf 1532079) (lf 51133398294557) (lf 9664659472) (lf 1532079)) (node (lf 12148170899) (lf 9076870067985174806694) (lf 100067638165556) (lf 12148170899))) (node (node (lf 9887652997286160605188) (lf 12819292335) (lf 1007707) (lf 139653278580836)) (node (lf 303139) (lf 15906480269) (lf 3309875) (lf 303139)) (node (lf 12684992677) (lf 69825498701911) (lf 1925148) (lf 12684992677)) (node (lf 9002857884217955877012) (lf 7584194661) (lf 12214501430) (lf 9002857884217955877012))) (node (node (lf 7748434236364146507923) (lf 1153027620231151776) (lf 69827176546366) (lf 7748434236364146507923)) (node (lf 99517145063557) (lf 62128917192781) (lf 3244363) (lf 99517145063557)) (node (lf 12819243183) (lf 6913040483) (lf 704547) (lf 12819243183)) (node (lf 8254890043) (lf 69826572574799) (lf 12885778496) (lf 8254890043)))) (node (node (node (lf 873787397950718084) (lf 95507501207548606221221916) (lf 1153054011731837104) (lf 704596)) (node (lf 1499287) (lf 12027736546106338197510) (lf 3350935) (lf 1499287)) (node (lf 97318121824421) (lf 52232641372183) (lf 9663963152) (lf 97318121824421)) (node (lf 106114751733905) (lf 56631493189671) (lf 12886278208) (lf 106114751733905))) (node (node (lf 145136138895364) (lf 106115691405495) (lf 2023651) (lf 17046683734)) (node (lf 999903581619536014) (lf 1053962173398220994) (lf 3309861) (lf 999903581619536014)) (node (lf 3288703013) (lf 53332555767837) (lf 1376284) (lf 3288703013)) (node (lf 1482805) (lf 66528037642341) (lf 12080283700) (lf 1482805))) (node (node (lf 9731956871) (lf 9371810785588751548590) (lf 8255135803) (lf 15436021862)) (node (lf 1351843) (lf 6375989319) (lf 3309887) (lf 1351843)) (node (lf 15906349229) (lf 12913288357932669026382) (lf 1376291) (lf 15906349229)) (node (lf 34638307581975) (lf 7584194605) (lf 126456051843126) (lf 34638307581975))) (node (node (lf 46732801122323) (lf 565315) (lf 9445881521099734106302) (lf 46732801122323)) (node (lf 125906229436549) (lf 16174948557) (lf 3342673) (lf 125906229436549)) (node (lf 16040452263) (lf 59930162520133) (lf 15301640227) (lf 16040452263)) (node (lf 12819325083) (lf 110620845065368920025317422) (lf 139650862661696) (lf 12819325083)))) (node (node (node (lf 4630814725) (lf 103916332548268) (lf 1007715) (lf 876628)) (node (lf 87970997764232) (lf 1630405) (lf 3178773) (lf 87970997764232)) (node (lf 92919873962120) (lf 51682885550102) (lf 100065222246416) (lf 92919873962120)) (node (lf 1466419) (lf 468430992672604198) (lf 1376342) (lf 1466419))) (node (node (lf 11342520453) (lf 12953575607) (lf 1728691) (lf 1925216)) (node (lf 53328528777233) (lf 7315529805) (lf 3309863) (lf 53328528777233)) (node (lf 3020201997) (lf 6241820749) (lf 548892) (lf 3020201997)) (node (lf 29140413874196) (lf 909419) (lf 126455917625396) (lf 29140413874196))) (node (node (lf 2951695233922430500872) (lf 35738289143840) (lf 8255283293) (lf 1925240)) (node (lf 1351717) (lf 7449731087) (lf 3227973) (lf 1351717)) (node (lf 4228259887) (lf 53332690051153) (lf 12214255651) (lf 4228259887)) (node (lf 34088551759894) (lf 132507057823949) (lf 139650191573046) (lf 34088551759894))) (node (node (lf 46732801122309) (lf 1614019) (lf 9408965512754617893054) (lf 46732801122309)) (node (lf 56628540137479) (lf 6107603027) (lf 3318163) (lf 56628540137479)) (node (lf 62126769446959) (lf 486445941139456036) (lf 876579) (lf 62126769446959)) (node (lf 4362575931) (lf 140203907735727) (lf 1597526) (lf 4362575931))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362575925) (lf 62129856946281) (lf 15436636262)) (node (lf 1237015) (lf 55531042021381) (lf 3162371) (lf 1237015)) (node (lf 127005338443943) (lf 51132995510293) (lf 3211631) (lf 127005338443943)) (node (lf 11216124826914795126800) (lf 1099004218327990436) (lf 16107462768) (lf 11216124826914795126800))) (node (node (lf 4764917767) (lf 69823350956087) (lf 67076786634802) (lf 786518)) (node (lf 33537319477269) (lf 12175328519692063703106) (lf 3227927) (lf 33537319477269)) (node (lf 10994736881380318609442) (lf 6510321755) (lf 9664462864) (lf 10994736881380318609442)) (node (lf 92484965266054652776169490) (lf 1071983720075411622) (lf 16107503728) (lf 92484965266054652776169490))) (node (node (lf 1384585) (lf 12819325111) (lf 16577781943) (lf 15772450916)) (node (lf 1581217) (lf 3984911095072614285324) (lf 3309867) (lf 1581217)) (node (lf 11879686309) (lf 53332690034775) (lf 15301640220) (lf 11879686309)) (node (lf 1098981675319574692) (lf 1925347) (lf 139650057355316) (lf 1098981675319574692))) (node (node (lf 3422724115) (lf 141300197630113) (lf 2089087) (lf 3422724115)) (node (lf 99517413531813) (lf 16040714383) (lf 3293511) (lf 99517413531813)) (node (lf 4228243471) (lf 53332622835744) (lf 1597475) (lf 4228243471)) (node (lf 1107986125593821334) (lf 69826572574823) (lf 12885688384) (lf 1107986125593821334)))) (node (node (node (lf 1204359) (lf 4094074925) (lf 508967238281003056) (lf 16107724912)) (node (lf 1237139) (lf 1630279) (lf 3252619) (lf 1237139)) (node (lf 6715398561535624495238) (lf 414377900465750036) (lf 3187075) (lf 6715398561535624495238)) (node (lf 106114751766697) (lf 61029942616135) (lf 17046986878) (lf 106114751766697))) (node (node (lf 11208351879) (lf 11732417495893935570990) (lf 2007251) (lf 1925206)) (node (lf 999887088542466190) (lf 1925327) (lf 3326241) (lf 999887088542466190)) (node (lf 1925295) (lf 6241869853) (lf 139647641436176) (lf 1925295)) (node (lf 12550856883) (lf 62129454243941) (lf 105565196386356) (lf 12550856883))) (node (node (lf 9887797112474236461060) (lf 140200551833775) (lf 1007675) (lf 15435915366)) (node (lf 319523) (lf 5436465223) (lf 3178813) (lf 319523)) (node (lf 11611185293) (lf 69825498701903) (lf 16107044892) (lf 11611185293)) (node (lf 1098981675319459988) (lf 62129722662989) (lf 12214517814) (lf 1098981675319459988))) (node (node (lf 1220629) (lf 9445602264933595480224) (lf 69827176415294) (lf 1220629)) (node (lf 125906229469349) (lf 53331750395921) (lf 3293515) (lf 125906229469349)) (node (lf 16040468655) (lf 106993846205060452603936802) (lf 1335382) (lf 16040468655)) (node (lf 4228341811) (lf 69826572574767) (lf 15772155968) (lf 4228341811)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 1085498367919390896) (lf 786516)) (node (lf 12282159239) (lf 15503843527) (lf 3178761) (lf 12282159239)) (node (lf 97318121808009) (lf 51682885648454) (lf 10939924496) (lf 97318121808009)) (node (lf 132504104607913) (lf 61029808136231) (lf 1376323) (lf 132504104607913))) (node (node (lf 11342520455) (lf 12953575611) (lf 2023603) (lf 15301640288)) (node (lf 999903581216882830) (lf 1679437) (lf 3326245) (lf 999903581216882830)) (node (lf 4094042157) (lf 6510321741) (lf 12080021532) (lf 4094042157)) (node (lf 33538661720085) (lf 1621357445551800420) (lf 12080300084) (lf 33538661720085))) (node (node (lf 11745239183) (lf 1581121) (lf 17114816731) (lf 139653412798566)) (node (lf 1368227) (lf 7449731143) (lf 3326271) (lf 1368227)) (node (lf 15906218125) (lf 17114587355) (lf 1376419) (lf 15906218125)) (node (lf 34088551858214) (lf 7315693645) (lf 15772074038) (lf 34088551858214))) (node (node (lf 29139004465157) (lf 581699) (lf 9445881521099733975230) (lf 29139004465157)) (node (lf 8412526040113556504708) (lf 14027432081) (lf 3211615) (lf 8412526040113556504708)) (node (lf 16040452239) (lf 59930430971973) (lf 15302156388) (lf 16040452239)) (node (lf 1548349) (lf 110621361578709332567638062) (lf 688195) (lf 1548349)))) (node (node (node (lf 13221601413) (lf 1564735) (lf 1007699) (lf 1925204)) (node (lf 1270046982634954770) (lf 1630345) (lf 3227925) (lf 1270046982634954770)) (node (lf 96768366002312) (lf 6376104027) (lf 105562780467216) (lf 96768366002312)) (node (lf 3691421747) (lf 495452590436827174) (lf 1376352) (lf 3691421747))) (node (node (lf 11342520453) (lf 140200686117047) (lf 9224480056518695862450) (lf 16107044960)) (node (lf 53330676293661) (lf 6241755205) (lf 3162411) (lf 53330676293661)) (node (lf 7315234853) (lf 51132995575837) (lf 1597468) (lf 7315234853)) (node (lf 270245118056103956) (lf 876643) (lf 12080472116) (lf 270245118056103956))) (node (node (lf 6493974569610265067656) (lf 35738289045536) (lf 8188166236) (lf 17047576702)) (node (lf 55528894341157) (lf 4058707078566841466894) (lf 3293509) (lf 55528894341157)) (node (lf 7449485359) (lf 53332690051105) (lf 12215148598) (lf 7449485359)) (node (lf 105015642742935) (lf 132507057823917) (lf 12885450816) (lf 105015642742935))) (node (node (lf 10182836931262867980292) (lf 1630403) (lf 141304358904001) (lf 10182836931262867980292)) (node (lf 10846928735012479320070) (lf 5704933395) (lf 3309923) (lf 10846928735012479320070)) (node (lf 62125695688721) (lf 468429893160960036) (lf 1925155) (lf 62125695688721)) (node (lf 4094124085) (lf 140203773452495) (lf 786499) (lf 4094124085))))) (node (node (node (node (lf 1106053) (lf 35738221912093) (lf 62129856946225) (lf 1925187)) (node (lf 47832446984211) (lf 11953940561512599404548) (lf 3187075) (lf 47832446984211)) (node (lf 100616656707719) (lf 50583239802948) (lf 3285391) (lf 100616656707719)) (node (lf 106114751783081) (lf 9003074083391570215076) (lf 983075) (lf 106114751783081))) (node (node (lf 4765048839) (lf 69823350956079) (lf 2023669) (lf 15301640278)) (node (lf 51129505521685) (lf 1679555) (lf 3326231) (lf 51129505521685)) (node (lf 1433773) (lf 53332555816989) (lf 125353990062096) (lf 1433773)) (node (lf 12282405043) (lf 1108012517094375590) (lf 1376376) (lf 12282405043))) (node (node (lf 15944059559941) (lf 140200551866551) (lf 2056315) (lf 131956697071716)) (node (lf 12953329809) (lf 15906513101) (lf 3326251) (lf 12953329809)) (node (lf 12685025453) (lf 69825498701915) (lf 15435874332) (lf 12685025453)) (node (lf 1098981675319574676) (lf 2056427) (lf 105565330604086) (lf 1098981675319574676))) (node (node (lf 3422740499) (lf 869299194305052832) (lf 69827243532351) (lf 3422740499)) (node (lf 95119098552453) (lf 1712209) (lf 3342663) (lf 95119098552453)) (node (lf 7449600047) (lf 53332488618016) (lf 688163) (lf 7449600047)) (node (lf 1107989974220062870) (lf 62129856897103) (lf 125357211287616) (lf 1107989974220062870)))) (node (node (node (lf 1597575) (lf 4094074909) (lf 508967238012370992) (lf 1597560)) (node (lf 12282159251) (lf 56630687948871) (lf 3293443) (lf 12282159251)) (node (lf 8486285992611741450374) (lf 50583239688212) (lf 3219847) (lf 8486285992611741450374)) (node (lf 132503030833321) (lf 57731273252903) (lf 12080971828) (lf 132503030833321))) (node (node (lf 11208417415) (lf 11732696719620923932718) (lf 2007219) (lf 16107044950)) (node (lf 999903581619568790) (lf 1794243) (lf 3178789) (lf 999903581619568790)) (node (lf 1925307) (lf 53332555767885) (lf 286748) (lf 1925307)) (node (lf 12282388627) (lf 66527500755045) (lf 12080144436) (lf 12282388627))) (node (node (lf 112161729937549) (lf 17114325175) (lf 8523833435) (lf 15772467302)) (node (lf 417827) (lf 6376005711) (lf 3211583) (lf 417827)) (node (lf 15906218149) (lf 69825364451415) (lf 983068) (lf 15906218149)) (node (lf 1499191) (lf 62129722662957) (lf 12214599734) (lf 1499191))) (node (node (lf 29139004465171) (lf 1153027620231053472) (lf 69826371108926) (lf 29139004465171)) (node (lf 125905424130181) (lf 62128917192721) (lf 3342667) (lf 125905424130181)) (node (lf 12819226791) (lf 15504023779) (lf 786467) (lf 12819226791)) (node (lf 12819341499) (lf 69826438291535) (lf 131954281152576) (lf 12819341499)))) (node (node (node (lf 2483200005) (lf 106115557138605) (lf 1153054011731607728) (lf 15301640276)) (node (lf 1237141) (lf 15503777927) (lf 3178765) (lf 1237141)) (node (lf 792726454291169416) (lf 51682885648406) (lf 11275468816) (lf 792726454291169416)) (node (lf 132503030800529) (lf 495453140528414790) (lf 1597608) (lf 132503030800529))) (node (node (lf 1122439) (lf 140200686117051) (lf 2056371) (lf 15435874400)) (node (lf 1318945) (lf 5436448837) (lf 3211559) (lf 1318945)) (node (lf 7315267629) (lf 53332555702301) (lf 12214255644) (lf 7315267629)) (node (lf 32988906012708) (lf 1925227) (lf 12080382004) (lf 32988906012708))) (node (node (lf 13892722831) (lf 35738356260897) (lf 17114816699) (lf 16108052592)) (node (lf 1466531) (lf 5302181903) (lf 3350935) (lf 1466531)) (node (lf 1433647) (lf 17114587343) (lf 12080021539) (lf 1433647)) (node (lf 34088551858198) (lf 7315693613) (lf 131953610063926) (lf 34088551858198))) (node (node (lf 46731190509573) (lf 680003) (lf 9445881521099197104318) (lf 46731190509573)) (node (lf 1368103) (lf 16174948497) (lf 3244383) (lf 1368103)) (node (lf 1450033) (lf 59930162274341) (lf 15435874339) (lf 1450033)) (node (lf 35738222026805) (lf 140203907735783) (lf 1597524) (lf 35738222026805)))) (node (node (node (lf 11074183301) (lf 35738356244535) (lf 1007667) (lf 16107044948)) (node (lf 14698373275) (lf 114362498449544) (lf 3293461) (lf 14698373275)) (node (lf 96768365985928) (lf 8255168603) (lf 13087408144) (lf 96768365985928)) (node (lf 3959857203) (lf 135805189808295) (lf 15302197348) (lf 3959857203))) (node (node (lf 11342585993) (lf 12953575599) (lf 16443547829) (lf 983136)) (node (lf 53330676293649) (lf 7315497029) (lf 3195179) (lf 53330676293649)) (node (lf 4094009357) (lf 6241820701) (lf 688156) (lf 4094009357)) (node (lf 32988905898004) (lf 1007723) (lf 15772057652) (lf 32988905898004))) (node (node (lf 7674638256168252850312) (lf 35738154827808) (lf 8188166204) (lf 16107110512)) (node (lf 55528894275589) (lf 14966989007) (lf 3342661) (lf 55528894275589)) (node (lf 4228243495) (lf 53332689952801) (lf 12885426211) (lf 4228243495)) (node (lf 855784546461073558) (lf 1080994218401956012) (lf 13087801408) (lf 855784546461073558))) (node (node (lf 10182981046450943836164) (lf 1859779) (lf 17249059056) (lf 10182981046450943836164)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 3342691) (lf 10847144907794593103878)) (node (lf 35737416605713) (lf 1099008066820260036) (lf 1335403) (lf 35737416605713)) (node (lf 4094124061) (lf 140203773452463) (lf 1597536) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199614783490629 0x77e0ef843503cd 0x70e0e1842f0399 0x11b20e6c1a703c5) (w 0xbe418b41e78892 0x117420e83068ccf 0x8dc12081308cd3 0x19ae20e846c846f)) (q (w 0xe0e1c1842b0711 0x121424384af01c5 0x5d402c4389800a 0x19b621c83a2895f) (w 0x107c0eb466f886a 0x19ce21183168ce3 0xc2233ac19d03ad 0x6b4050467785f2))) (q (q (w 0x8fc0984679835e 0xdac1cb4235846a 0x19ee28784e8847f 0xc5233ec2430155) (w 0xec4207467f85f2 0x1a0612781de881f 0x1a0e221824f03c5 0x11a2342c44908d1)) (q (w 0x1a2618a8687883a 0x47a33ec0c50cf9 0x4c2345c18d01ca 0x34c07280ed0c8a) (w 0x1a3e112846c8d1b 0xebc31a46918892 0x128e251808a8d27 0x6ea34ac18d0261)))) (q (q (q (w 0x5840ea4697833a 0x13ec276416182ca 0x59609282a5098a 0x1a661e183fb0261) (w 0xb5e16b82db0d11 0xb6e062824304dd 0x131e0928493098d 0x1292344c44303c5)) (q (w 0xf9423744a58a16 0x129e24984a68d37 0x514098469d8116 0x162430780128d3f) (w 0x1a861a583648c1f 0x47a351c2470261 0x35408d46a5832a 0x113c23646a781a6))) (q (q (w 0x1aae22181e48d53 0x492356c4230615 0x42c08e44c5898a 0x1ac60ca826e8d5f) (w 0x1182359c1950239 0x118235ac339041e 0x8940ea46b78892 0x116622c843c8d73)) (q (w 0x1416152867b0a09 0x107c347467b87e6 0x1304285848a8d77 0x53c1ef46bd800a) (w 0x6da35fc37f070a 0x142c27546c1833a 0x1b161a583148d87 0x752363c0bf06cd))))) (q (q (q (q (w 0x3b41c046c9833a 0x2b40f982528d97 0x124c24840ad8166 0xc1c21083788923) (w 0x9140a581308927 0x69c0e681c9038e 0x1b360d6843c8297 0x1b22367c44908b9)) (q (w 0x1e418446d1844a 0x93c23946d38666 0x1b5e22b81308dab 0x117a36cc20504bd) (w 0x1ad429f46db880e 0xb9c1b346dd8892 0xcc410284608dbf 0x122c00246e18892))) (q (q (w 0x1074184448b891a 0x1b8e198848d88ba 0x1172372c1f508c1 0x1b418746e7857e) (w 0x1bae0d381c48dd3 0x1172376c1050261 0x1af409246ef8796 0x130626081248d7b)) (q (w 0xde2378c41f08b9 0x13ac15246f38836 0x1bd610a813089d7 0xc1c37bc41d08c1) (w 0x1bee20f846c8df3 0x121624384850009 0x19fa243c33306c5 0x112437746fd8696)))) (q (q (q (w 0x1b5e1e386d68dff 0x14e2380c33106c5 0x6740ec47038666 0x1c1e127847a8e0b) (w 0x6e4384c41f08c1 0x1c3619c85328e17 0x11ea387c0850165 0x1e40dc47118492)) (q (w 0x1c562a08713841e 0x117a38bc33108c1 0x150238cc3d3041a 0x115c388471b817a) (w 0x1c760b880588e23 0x14d238fc41d0629 0x85c37a47218416 0x1c8e03c85508deb))) (q (q (w 0x1182392c33f0a85 0xcfc33b4727867e 0x104a395c0790e53 0x11a2163c417058e) (w 0xcfc184472d87ca 0x1cc61ff81308e5f 0x1c9a399c36b0731 0x36c0e147278892)) (q (w 0xfbc1f881648e6b 0x1cde0c5826e87e3 0xeaa39cc3cb08bd 0x5a4137473b851a) (w 0x110c11e81e08e7b 0x186417c86288e7f 0x1a7e0b5869e8e83 0x1d0e036872f0a9d)))))) (q (q (q (q (q (w 0x1d1621584390389 0x1d1e21584390391 0x1a8a248c4910009 0x3cc0e4424d849a) (w 0x5bc0f240f3887e 0x1cd2351c1a7039a 0x5a40ef473583ea 0x1d2e1b5839a8e93)) (q (w 0x7320a5c6a30295 0x11ca3a6c23d0886 0x1e4397474f8dae 0x8e43a4826e8ea3) (w 0x1d2611d81de8473 0x11e423a83fb0dad 0x1d5610585468ea7 0xa1c15286c309b5))) (q (q (w 0x1b0e1e583d109b7 0x1d5e0d380930d05 0x1d6610b819104e1 0x1b5c098824908e9) (w 0x11dc21884788eb7 0x11de17284ae8863 0xa6223cc02d0e39 0xf0c200429984fa)) (q (w 0x43606a810c8803 0x43a088c0d50221 0xf041ef410f81aa 0xf861e083e087bf) (w 0x1a7a07ac0d301e9 0xee41ec44af81a6 0x3f606680fc87b3 0x69207fc0cd01fd)))) (q (q (q (w 0x9cc14341a5819e 0xa4e13a8292850f 0xfd2070c0cb01c1 0xeec1f943f58776) (w 0xdb61de836c87e7 0x1aba071c0cb01c5 0xd4416b469f8072 0x1abe1dc86c285af)) (q (w 0xe221f8c3bb07e1 0x123c00243898196 0x162448004891f 0x492244c4bd0249) (w 0x130c09244bd897e 0x69626581a4824b 0xa9225fc4e90549 0x13bc15244c389da))) (q (q (w 0x132e27f836c854b 0x12221b6c4fd06d9 0x143c00244898a1a 0x12f628784bc800b) (w 0x127225fc50f097d 0x142c258449d8a16 0x12e628584b88963 0x492271c50b09c5)) (q (w 0x13ec24f41258a0e 0x12a627d84a8893f 0x139226ec4fb09b9 0x13ec27844e589f6) (w 0x13b627d84f889d3 0x130a247c4fb091d 0x135c26a44c389f6 0x12d626b84b489ab))))) (q (q (q (q (w 0x12b2250c4d70941 0x182c00944ad89ae 0xaae155801289af 0x4a13dc27b0025) (w 0x182400944ef8aca 0x9f613e801289e3 0x4a13fc27f0025 0xabc00942a7854e)) (q (w 0x13e62cb8012855f 0x4a27dc6030025 0x177c00944fd8bee 0x141e308801289ff) (w 0x4a285c60d0025 0x1724009450d8bf6 0x159630280128a1f 0x4a2cbc5ff0025))) (q (q (w 0x147c00945b18b62 0x4e29e80128a3f 0xaca008c0110565 0x3c159400b8016) (w 0xace2c084d6801f 0x13c226bc0c909dd 0x36413f44ef8afe 0x9fe06884ca81b3)) (q (w 0x13e21b6c0d106d9 0x15d427d44cb8aaa 0x13e62b484fc89e3 0x141a27dc56109fd) (w 0x161428544fd8b1a 0x141e2b6850c89ff 0x1592285c55d0a1d 0x15c42cb450d8af2)))) (q (q (q (w 0x14f62ac85b08a1f 0x4a28ac5150a3d 0x9cc35740138a62 0x25404784fa8a3f) (w 0x118c1e483868a63 0x3c008860e870f 0x97a2aec65b0016 0x11141d345618406)) (q (w 0x51407a45658212 0x15a6085869f0236 0x7222bac19d0371 0x1a222bcc0ed0356) (w 0x3ac0e4457f849a 0x17041d985b88b03 0x192c1d986608b1b 0x17441d985d68b2f))) (q (q (w 0xebc1d986508b63 0x177e10287208b93 0x12ba023c0470151 0x47408d81e1048e) (w 0x42422183f70cde 0x17de08483a2848f 0x11722fdc01f0389 0xdf22ffc37b0836)) (q (w 0x1b421081c301b6 0x6e2301c30f060e 0x87413346058d5a 0xd1e1a386a88c13) (w 0x182e17482eb0549 0x75a306c2bf061d 0xc8c18346118346 0x1aa61b984248ca3))))))) (q (q (q (q (q (q (w 0x13ea164c2c900a1 0x1ab6005800f0022 0xd9a136c24304d9 0xdec2b946af85d6) (w 0x102a361c0cb01a2 0xf2c1bc471d85b2 0xde613982790c02 0x1c861dc83bf08bd)) (q (w 0x84a3aec4490e71 0x7ac2448213899a 0xf2c19885fe83d7 0x1d7e225860a899b) (w 0x118c22e83bf03d5 0x1d861df845c83d7 0x7fc3b1c44d08c1 0x56c0ae846a8ecb))) (q (q (w 0x9dc13983068ecf 0x9b623e826c8ed3 0x1dae0ad815903b5 0x10923b0c3b90ec1) (w 0x4d4231476d86d6 0x124e14184928edf 0x7ec3b1477187aa 0x1dd6012839a8ee7)) (q (w 0x1dde16982d9072d 0x105a3bac0230ee9 0xeec234441787ee 0x11442364779877e) (w 0xdac3ba477b8442 0x1dfe17b829e8efb 0x2c008800f09e1 0x1e0e15f82a48f03)))) (q (q (q (w 0x120a3b7c1370edd 0x1e1623a847b07ee 0x19a2356c5ed0d59 0xfca3c3c2b70576) (w 0x82435e47898a12 0x1e2e1fb83a28d7b 0x44005800f0a0d 0x1344118478d8c5a)) (q (w 0x13460fa86b68463 0x75a3c7c2fb060d 0x8dc3a946bb8d76 0x8dc3a7475388fa) (w 0x62e23e81910316 0x1d3e183837508b9 0xd9a328c2fb0ca1 0xce41b142ed85da))) (q (q (w 0x1e4e21b81c88f23 0x1e5630181f50df1 0x1aea3cbc44b08b9 0x5cc08646bb844a) (w 0x71a1d3c3a70742 0x62409845fb8bf6 0x1e6620a8711031e 0x1e623bbc77706c9)) (q (w 0x1374281479987ee 0x641ecc3d9050e 0x118a281c3090282 0x3e40ea479b87aa) (w 0x3ec0ec479d8446 0xb4416683968f3f 0x3dc08e47778eee 0x1e8e1e484628f43))))) (q (q (q (q (w 0x47a3d2c44b08c1 0xfdc1d047a781d6 0x11ec1f183988f53 0x1eae23084470836) (w 0x121a3d6c20508bd 0xf9434247af817a 0x1ece20084728f63 0x62e22083f70315)) (q (w 0x14ca3dac1f10141 0xecc2d247b780f2 0x8dc13547b98b3e 0x11243a747bb8eb2) (w 0x1ef63a383848e9f 0xa1a3dfc2e7053d 0x11ea26cc48509b2 0x1114087447788ee))) (q (q (w 0xec42d2410f82e2 0x10dc23b41718b42 0xf74078838088ef 0xb7616b82dc81e3) (w 0x1686192834506c5 0x1f06104876f04bd 0x1f0e06680cf03a9 0xde630083b306f1)) (q (w 0x1da2300c20b0e4d 0xcfc18647c58662 0x9de29d827304ee 0x1092186c6db08d5) (w 0x1f142fe46db833a 0x1f2605e83628f8f 0x2ca3e5c34b0f5d 0x14ea3e6c43102ea)))) (q (q (q (w 0x17d213bc27700f2 0xa541d0453b8f8e 0x70a14ac44107fa 0xfdc23843fd81da) (w 0x11043cc44718882 0x1f1e10181b88f33 0x65416d47cf80f2 0x15d23e9c47d0fa3)) (q (w 0x111c21247d5841e 0x1f6625880e28faf 0x26a3edc0c504d5 0x2823eec0c3007e) (w 0xd2c34847df801a 0x1f8611a82668d23 0x97a3f1c0910135 0x5541ef47e58172))) (q (q (w 0x1f9e112825887bf 0xb7e16f82e10861 0xe0a170c205036d 0x2f42b047e981b6) (w 0x1fae085811a8ac3 0x7923f6c331060d 0x58c1fa47ef835e 0x1fce07b839a8fe3)) (q (w 0x7923fac23d03bd 0x10fc0e447f78212 0x2040e447f9834e 0x26a3fdc43f01da) (w 0x3b43fc47fd8126 0x19ce33981d88fff 0x2006040808309f1 0x200e07681a90389)))))) (q (q (q (q (q (w 0x1a52402c28f0df9 0x11140f04695830e 0x202617c8318900f 0xa92405c4410741) (w 0x1b32406c2c3063a 0x8ac0b246cd888a 0x1ec248480f8452 0xcc437c481180e6)) (q (w 0x20560f781309027 0x117c00b84911019 0x205e0db84610372 0x11e440cc09303bd) (w 0x207610684609037 0x1302020c0410135 0x4f423147d98fb2 0x5d41728400903f))) (q (q (w 0x83440f81b682eb 0x764013831885cb 0xb3414944018112 0x20861a58666903f) (w 0xd401d857909ad 0x154c3ff85728af3 0x1b433b4823875e 0x209e1e586c2904b)) (q (w 0x20a604a808f09ad 0x47408d8245095d 0x135c083803503be 0x9162be80810106) (w 0x2dc17386a10add 0xa34022809b053e 0x3341be839b0502 0x110c2c580d10196)))) (q (q (q (w 0x11142bb88230ad6 0x161c12287ff0ae6 0x20a40418580848b 0x9160d38427048a) (w 0x70c08f81471029 0x15f406480eb0076 0x51c022811e8b03 0x70c37a81ef0432)) (q (w 0x734351857d0192 0x1aa350c2450126 0x4c40f9814b085a 0x160426b86a101ca) (w 0x734351857d0192 0x69c04981e5020e 0x20c26b406b848a 0x41c03581cd8102))) (q (q (w 0x69c122809303ca 0x40412581de80d7 0x1ae035855283e7 0x1ae2122c687062d) (w 0x722125c0cf019a 0xbe421244d78876 0x11a22c0c0d1019e 0x19da343c4490696)) (q (w 0x1b42b386a18662 0xc443eb847a8d47 0xc4606880cf0686 0x14ba35cc5810acd) (w 0x15da3ebc3630672 0xc441f183f7073a 0x76406887d70626 0x92c2c580cf019a))))) (q (q (q (q (w 0x1ac2ad87c3043a 0xce4198853e8623 0x11d41a18363073b 0x162c12a83110906) (w 0x156c3e1821d0496 0xc4635c844700d6 0xc4618880bd0a5d 0x159c2978313090d)) (q (w 0x2fc2b983af0736 0x1f740e4851301da 0x33c0ec808501a2 0x15dc21a8427019a) (w 0x92c2c583110882 0x1ac2ad85870aa6 0x92e2b5856f0d46 0x209a188c1cd0af1))) (q (q (w 0x144e2c385730766 0x31402281cd0135 0x33434f81d9010a 0x654035855b019e) (w 0x14ba0e6c24b0abe 0x15be03685670e52 0xe9a0e6c1cd0aa5 0x26c14e8045006e)) (q (w 0x162c22080c50ade 0x16040ec8449010a 0x156c06780cd0ace 0x15ac125855f00d6) (w 0x7342c1851306de 0x1ae06287e0806f 0x73621f82151005 0x47c21f80350621)))) (q (q (q (w 0x32407681cd0d2a 0x154c125855f0afa 0x1bd411b87368193 0xfd2125c7bb0eb2) (w 0x484224844b0a0a 0xf2c1ea857b0ac6 0xe6c1cc82d50d86 0x3242b983af01a2)) (q (w 0x3342c380370aee 0x14ba01bc56b0d72 0x32601b8557041e 0x32c01b81b70aad) (w 0x1ac201bc0c9019e 0xd404d40c9847a 0x6b40f040cb812a 0x33e022809a819b))) (q (q (w 0xd8a068c32f0d5d 0x113c21241218696 0xc4613c836c853b 0xf7a13cc27904fd) (w 0xebc3a5427f8596 0xe6e1d7873286db 0x20321d3c3af0ef9 0x10fc40143df8772)) (q (w 0x1e003856887eb 0x11a125c47d0495 0x11043c2404780ee 0xe9421983a88a0b) (w 0xea60d587fa874b 0x1dc2003c039000d 0xcec3c344338676 0x169c021852a8a27)))))))) (q (q (q (q (q (q (q (w 0xe601c860e8087 0xc8e191832f0549 0x1e0226cc03709b1 0x41c08d452f8c8a) (w 0x13d41a94553806a 0x28405a44f5897e 0x21c0d181d88aaf 0xcec37383068347)) (q (w 0x118400c86bc8ab7 0x157e01b8309060e 0xdc242849b00f9 0x159e19c84628ac7) (w 0x143a081c103022d 0x2342874569811e 0x1cc22b7c0910ad7 0x4428a45738786))) (q (q (w 0x1456294800f0016 0x158a2bbc33106c1 0x11822bcc0870112 0x19c4235457b8412) (w 0x160627382928afb 0xdc1a7835102c9 0xd9415c83628b07 0xfc601b83f08573)) (q (w 0x12242c0370909 0xdc2484005806e 0x122e01b848a8923 0x1312247c037091d) (w 0xdc26344c5806e 0x130601b84c0898f 0x12f2244c0370911 0xdc09244bd806e)))) (q (q (q (w 0x7ae01b81ea824b 0x203a0b2c03702c9 0xdc40b4587806e 0x1a8e01b88108b17) (w 0x3fa01bc0370fb1 0x174a357c48f0976 0x131235cc5d1075e 0x5fc0b246bd891e)) (q (w 0x130425c80fc8d87 0x2c007850e81fb 0xa9225cc63b0022 0x2f43c847318922) (w 0x112c1ea81648e67 0x1cde2308463089a 0xe2206ac0d50dd9 0xe260db81b9002e))) (q (q (w 0xfac23482cf0815 0x128e00284a28ddb 0x13aa3a5c0630ac5 0x1c2a3acc349068a) (w 0x3ca3b8c33f00f2 0x11143fb477d8106 0x1e1608483aa8f03 0x1e1e32b81950b45)) (q (w 0x79a3c8c3310611 0x874121865d0696 0x1f0e107854a8f77 0xe84089829b0705) (w 0xf141e083c30746 0x44c14d83a48faf 0x1f5c213838106fe 0xa6e1e283c10786))))) (q (q (q (q (w 0x1eee31687bb0c75 0xe822fbc4450bed 0xf141e183a30062 0x1f66394854a8faf) (w 0xa4a3f0c1090b45 0x17ea271c4eb09c6 0x18722fdc427086a 0xaca3ecc06d0fb2)) (q (w 0x1e1a3fbc08f012a 0xccc1b347878762 0x1efe14687be8ff7 0x1044401c2ef0c75) (w 0x1e430e480d8796 0x2032407c54b0aea 0xab40c9851502ee 0x65432b82a90562))) (q (q (w 0x203632d87870b46 0x1b2e1e283c10d95 0x1042408c6670c39 0x12e41c482ef07a6) (w 0x21c04487db03ea 0x1b2c2df819d1022 0x110c1a1862d0baa 0xaa42398431084e)) (q (w 0x191430382b1055a 0x1872365c3c70786 0x12e41b088158662 0x205e15882a9055a) (w 0x2bc05987df00b1 0xac4156812f025a 0x16fc0fe81b68fbf 0xacc00a85fb01c6)))) (q (q (q (w 0x6843ef808d0122 0x1d6423d81650962 0xf9c40b8343068a 0x103c1e883d307d2) (w 0x196c30383b70822 0x12e417783c70786 0xaa415882ad0a2a 0x19f433c81e2802b)) (q (w 0x1754221881b0126 0xac4156862d002a 0x5dc365826104ca 0xac415681930a2a) (w 0x168c0ca86570552 0x20343dd865b0f0e 0xf94401840e802b 0x195c00a865d0cb6))) (q (q (w 0xab40c98515032a 0x5dc2d182a90562 0x11143f083a2802b 0x5432783c3078a) (w 0x10d421381c884cb 0x14562488580881f 0xa6e00a829b0c9d 0x26c04288090c39)) (q (w 0xa3407a801f018a 0x6cc09483a50236 0x7e1e1862d008a 0x2ac04d80690141) (w 0x6740ec8085018a 0x7c07b81090baa 0xa6c022800700b2 0x1eec097812d0326)))))) (q (q (q (q (q (w 0xab415880150c9e 0xc5a003c5a30366 0x19fc30e401f810e 0x11ec4058343051a) (w 0xf141e183c70882 0xd0c387831880d3 0x11e430e867f05f2 0x1f5c146810d0326)) (q (w 0x31409683a30742 0x9941e182ad078a 0x2ae3dd80150c9e 0x3d604080830565) (w 0x34017802d0aad 0x2c404087b4801b 0x44c23c840f038a 0x4b4006810d0326))) (q (q (w 0x1eec15882ad025e 0x31413280070b7e 0x1872006c435084e 0xe9414684b90dfa) (w 0xaa415682b1001a 0x193c034865d0786 0xd6405587bb002a 0xf0c1d184410c5a)) (q (w 0x193c1e282b1055a 0x2ac316400d802a 0x54327800d073e 0x1a604080a0801b) (w 0x1ca2050c1f50e4d 0x152c05081c700da 0x10d4220865d0c5a 0x1c2df83a1084e)))) (q (q (q (w 0x5432783c50786 0x1c1a003c61d001a 0x361e183c70686 0xe0200ac0bd0a95) (w 0x4bc09686450d1a 0x17da050c3c50782 0x752055c3c50786 0x82c2a540b18df6)) (q (w 0x44e101854a821b 0xf141e184450f09 0x99610e88188407 0xa6e003810d0bd9) (w 0x97a154c0eb0565 0x1c2f68177002a 0x69c0f040078c76 0x191421f80a083c3))) (q (q (w 0x1e14d80068143 0xa6e09c814106f5 0x10421bdc20504b1 0xd442c5435b86b6) (w 0xf1604981e4873f 0x4bc09482190389 0x38425884c0881f 0x112c194845c88f3)) (q (w 0x16061f481648aaf 0x117a00ac0150c75 0xc941f845f78892 0x17ee1a5836087e3) (w 0x19e60fa88150d6d 0x11a20cfc19f036d 0x132233ec34d07de 0x58c26344c9800a))))) (q (q (q (q (w 0x112c18e845c8d1b 0x11340fe845e8d97 0x193c14682028e0f 0xf0c1e386d48407) (w 0x3236ac65d0886 0x361a5865d0886 0x99a387c4bd096d 0x1c3c07f421b8436)) (q (w 0x89c11084c48e1f 0x156e17c855a8f0b 0x1f7404d803500b1 0x2bc03482ad025a) (w 0x4bc12982b1015a 0x21c1cf4059825a 0x1b440eb81e70046 0xedc1128449040a))) (q (q (w 0x14a2034c19d0c0e 0xb9c17b8365017e 0x19e430440ad8c76 0x2be31d800703ce) (w 0xf041e180ad0829 0x4b632b80ad800e 0x69c3c0864f0f62 0x19741a585a30126)) (q (w 0x1b0c29442538c76 0x30c16a82b904ba 0x1640b186c5016e 0x2c4335846f068e) (w 0x175435d8225010a 0xedc12a877b04a6 0xac415683590c0e 0x168c31d865d0696)))) (q (q (q (w 0x2bc05b870080b3 0x17b430e863b0696 0xe6202cc65d00b2 0x193c1f2872d0836) (w 0xd2c40c80ab01ee 0x80c36240af8c76 0x2bc10e866b0d36 0xd2c096863b0696)) (q (w 0x168c03485d50c76 0x1a602c85bf0cba 0x18ec003867904cd 0x203a057c0c50476) (w 0x80e003826703ea 0x80c10e87a10d91 0x17540628045000e 0x1642df865d015e))) (q (q (w 0x16603485ed0b46 0x120a034c5610c75 0x1b5400685ed015a 0x3631d805908ca) (w 0x8f43ab80c50435 0x1c0978129001a 0x1e9c159400d80b2 0xaa420740af8122)) (q (w 0x109c21a808d0122 0x87429484730fba 0xf1c12f825b0306 0x17b43ec80590786) (w 0x120c2d18015021a 0x4362f685bf0cae 0x1f74057c08d015d 0xbb2094c007007e))))))) (q (q (q (q (q (q (w 0x87c0b2412f866a 0x97c12d815b02fe 0x342ea8607076e 0x5e4111825c82ff) (w 0x5fc0fd8209098e 0xd241a2812f054a 0x540948529015a 0x17b408685a30fb2)) (q (w 0x175431d8607076e 0x147a00ac5bf001a 0x118c18b844b0692 0x7d4042865708c2) (w 0xb6c13380cf08fa 0xc1c0038243018a 0x18ec30e833105f2 0xcc433b83070032))) (q (q (w 0x1f642d1861d05f2 0x5602c863b002a 0x19cc056c0890915 0xcc403f410d8346) (w 0x1182094c63b0672 0x126c09483610ebe 0x19cc04484850922 0x18ec30383b70346)) (q (w 0x4be10f84c08253 0x342ea81d31021 0x182c26c865082ff 0x1a4208807f05d6) (w 0x60409e80dd0936 0x22426084850922 0x5fc0d18673021a 0x181c1db821f0446)))) (q (q (q (w 0x18ec0dc81b7002e 0x5400685d5033a 0xf3414182c480d3 0x114c27583230c16) (w 0xdac17c84250cca 0x131407f804b00fe 0x122c25b84970936 0x142428491091e)) (q (w 0x2f404480870712 0x75c0c0818302f6 0x1a412c825b0d92 0x6dc00b8607076e) (w 0x17540ce863b0372 0x44c0968015001a 0x11408b404b802a 0x168c003812901ee))) (q (q (w 0x6e40db801701b6 0x5400685d5033a 0x43600382da80d3 0x11f432b87c300d1) (w 0x16402585ed021a 0xd7c208404b802a 0x1a60c0813d04be 0xf0c10e84830861)) (q (w 0x436025834300b2 0x126c1e6849300fd 0x122c24283890eb2 0x2f41ae8089010e) (w 0x1a4086825b03ae 0x12c30383b70cae 0x6e40db80170bda 0x342ea819d0c76))))) (q (q (q (q (w 0x1cdc0714069802a 0x59426083350962 0x43631d8607076e 0x4cc172835d04bd) (w 0x67410f8223021a 0x13240c241298c76 0x4cc05f8089010e 0x96c36481d702b2)) (q (w 0x1a4201812904b2 0x181c0dc81b7002e 0x5400685d5033a 0x17b402583450692) (w 0x542f681130c76 0x38c25a83de80d3 0x181c39c845f08c2 0x57c0b383988227))) (q (q (w 0x44c20d844d021a 0x11f432b83450692 0x11ec220864f0862 0x5c1e183c70686) (w 0x99c0fa81b9036e 0x90c003804b018a 0x67431d806900b2 0x4a600a800d0baa)) (q (w 0x4f4099835b05c9 0x75407c810c825b 0x4b40898129089a 0x193c0dc81b7002e) (w 0x11f422081f50cae 0x314218847b04ce 0xd241a280690486 0x540ce804b0686)))) (q (q (q (w 0xf1c02c800d0baa 0x3631d80070786 0x563e784230da5 0x195a006c00d0c59) (w 0xb9c05084150766 0xccc00a83670b7e 0x1c1e083c3017a 0x168c31d865b001a)) (q (w 0x16603d848a8097 0x33a025c04b0a95 0x1a7c07a8069818a 0x1c05083af0c9e) (w 0x17b42d1800d0cb6 0x1b4c2df404b8096 0x12c31d82f90a96 0x1c057404b8c5a))) (q (q (w 0x1912050c5a30096 0x1fdc32780ef075e 0x36006865b0156 0x16fc00687050ba9) (w 0x47408f80f70142 0x168c0258085000e 0x1e30e85a3008a 0x962006c0250e95)) (q (w 0x1042025c25d014a 0x1a12050c51307a2 0xd4418a80ab85aa 0xb8c0298298815f) (w 0x14ca029c29f00be 0xca43d240f58e52 0x44e0f681a4821b 0x117a094c4cf045d)))))) (q (q (q (q (q (w 0x894235412d889a 0x61615b836682ff 0x19520e9c6830b89 0x80e0f284450886) (w 0xd44224855b0549 0x1354116421b869e 0xa4a117c167054a 0x1d5c2e742538eda)) (q (w 0xaa627283108533 0x78a156c1fb0259 0xcf439842b1847a 0x1aaa159c0770656) (w 0xef421242b9834e 0x113c15242c5877e 0xb8e237846d05aa 0x18c29d80770945))) (q (q (w 0x44c16a84c285db 0x1de420f86fb08d2 0x11440f4846c8227 0xac622182b08657) (w 0x13aa19ec4c30621 0x67a1a3c33b0652 0x64006419f83fa 0xbe43338307062a)) (q (w 0x8f423a400d8a76 0x1374259423d8886 0xb40874359850e 0xace03882b2821f) (w 0x18421adc7570be5 0xdbc1bf439f810e 0x8de0038236876f 0x8d2098c0070261)))) (q (q (q (w 0x1c0a54235800e 0xef600386be8297 0x12ba1e0c0070de9 0x1c12643c3800e) (w 0xf1e003875a849b 0x91a1e6c0070afd 0x1c0054247800e 0x3e003800e8017)) (q (w 0x1d4a008c0070021 0x1c3cc43d1800e 0x92e003824a87bf 0x1a520c5c0070315) (w 0x1c03543e5800e 0x1e00380d480d7 0x124405e81850549 0x35600c853b0ac6))) (q (q (w 0x128a0c2c7fd0bb5 0x136a207c53b00c6 0x108e00c84158a76 0x19021adc35b0b8d) (w 0x2ca14cc5b70532 0x8ec0ef81e3021e 0x1542087c1a70126 0x13120f1c5370eae)) (q (w 0x1cd4231423b8446 0x1aa224bc5ff0927 0x1224109445b88b6 0x118c09c80e08427) (w 0xf02070c3cb099a 0x93c40343fb87f6 0x12be23e863c8947 0x1dc03882910915))))) (q (q (q (q (w 0x10cc18484eb0632 0x6d4231443385f2 0x132625880e0896b 0xa0c12587590b4a) (w 0x15543f680c5050a 0x13560d9853b05f2 0x55c1eb844d098d 0x7d41e0846308c2)) (q (w 0x24427f80eb0386 0x161406280cf011a 0x1fb414182a50fa6 0x1d6226ec53b05f2) (w 0xc1c14282830992 0x14ec17c806d09ba 0x13541a283490366 0x92c31e44c98cee))) (q (q (w 0x125a26ac0c50ae2 0x209426a84978796 0x1edc2c744c98992 0x13760ce840089ab) (w 0x122c04d80930bae 0x1cc0628759008a 0x1fb42e082850506 0x1b429d82f908fa)) (q (w 0x170403c854c8a27 0x144c2a5c7d10a53 0x133425a80e08a27 0x1d6425880e18796) (w 0x144c18382850506 0x132429d82f909aa 0x12bc2a544b58cee 0x13d4167871c895f)))) (q (q (q (w 0xc1c14183cb0d96 0xbe426a84af0a76 0x1702257c4b50992 0x12bc33b44b58fa2) (w 0xa340448318895f 0xb9c038829f0916 0xbe405b83670a72 0x13262c980450a76)) (q (w 0x54417982f7009d 0x3ac010829f0386 0x24418c84fb051a 0x13240678085011a) (w 0x11403682f906b6 0x1e429c404f8b26 0x17bc02781518b5a 0xa0c3ac84b101c2))) (q (q (w 0x1fb43508281050a 0x12bc2f2853b05f2 0xbce26e86a2809f 0x65408f80eb0b8a) (w 0x234048866109fa 0x12c40c2809b01c2 0x1b43ac82a5008a 0x1fb435082850506)) (q (w 0x14ec17c8349068a 0x17cc32080c50b52 0xfec134404f809e 0x9cc06884da81c3) (w 0x57405281ea830b 0x284231840b0ede 0x6413984db0a3e 0x9a60c2835f03d7))))))))) (q (q (q (q (q (q (q (q (w 0xd6e076843f0f79 0xf7607483dd0701 0x31412582690b49 0x6cc2ce8349068a) (w 0xc2418380190aaa 0x28426d426985f2 0x1352050c0190a76 0xbe42d4830904d2)) (q (w 0xec27f4269809e 0x5cc06781170122 0x8dc23a847b04c6 0x85c1e08435086e) (w 0x10fc1fe83e50392 0x16141d481cd01da 0xc1a11bc3430c8e 0x6141af82f903d6))) (q (q (w 0xd241a283070032 0xe1a131c1b305f2 0x1d1c0fa83070502 0x18d4076843f07fa) (w 0x98e03682f904c6 0x1b413187d3046d 0x98e03c8542846f 0x1f4c29443fb8b6e)) (q (w 0x102e0278269046e 0x90c13381770141 0xc1c00c8185016e 0x5f406044af85f2) (w 0xa940b284ad02fb 0x118c3b7844d057e 0x61429d80a108c2 0x1e417c83070032)))) (q (q (q (w 0xd7c0f584af03ea 0xd141838019030a 0x102c02782f90692 0x9a4027823707f6) (w 0xd6c39185c48143 0x1b417c87ed0502 0x13c13486410c96 0x7d41c340a18142)) (q (w 0x28433b41eb8e8e 0x10fc0f581c28143 0x5460a881eb81da 0x93c341843708e9) (w 0x130211bc4430126 0x2ca0bec4ab02fa 0x93c34187dd08ee 0x32e22180cb0126))) (q (q (w 0xbe4183828102a1 0x2842c985e700da 0x9ba027c677009e 0x8cc1f240a187ca) (w 0x4c20a8c27104d6 0x1a6423d423384a2 0xbca134c4370352 0x2243b5426f85f2)) (q (w 0x88c1cf825d0916 0x1dcc3e084c485e7 0x1644179c2f3070f 0x118c1e483de87f7) (w 0x1f41d3820b0ba6 0xa3418c8063081e 0x174402286a7053e 0xf7e00c828105f2))))) (q (q (q (q (w 0xc64031808901a9 0xf7c022829f051a 0x1b417c83fb06b6 0x12740d980190502) (w 0x1d64261875707bf 0xd0c17382b706be 0x1da433b83450692 0x95424182f9060e)) (q (w 0x11de01f877e8817 0x118a256c2810a36 0x95c262842307ae 0x1f41cf8223043e) (w 0xd243ac84c3093a 0x127605e8019068a 0xa0414184770a4d 0x12743ab84ac88ef))) (q (q (w 0x21418c828d08ee 0x2fc299835b019e 0x102c1b380b7017a 0xa043b4806d0366) (w 0x120c33b82f9060e 0x38a205c04f04aa 0xb94258847786ee 0xafc20f8759036e)) (q (w 0x163c102846308c2 0x97c0ad825a895b 0x12be1028387870e 0x643b482f30b56) (w 0x132633b82f9060e 0x3dc08487ab0b75 0x24c12786810bbe 0x132425784d58886)))) (q (q (q (w 0xadc1af87590986 0x12b41a283490686 0xc1c3b486770032 0x9bc24e435f85f2) (w 0xd141a482a50a6e 0x2f417c83070ed2 0x13ee10284628993 0x95c33845138b56)) (q (w 0x15e428dc55b08c6 0xc1c15f80190ed2 0xafc28984fb05f2 0xbe418384c98992) (w 0xd9c05b80cb017a 0xd0c20584ad06be 0xc1c00c876900da 0x32e027867705f2))) (q (q (w 0x1d64261849d07f5 0xfee00c83450692 0x2f412b85790ce1 0xafc2ad836708c6) (w 0x8dc2c883fb056e 0xc1c00c87690686 0x32c027867705f2 0xfee24e82f284af)) (q (w 0xf7c2eb84970309 0x1da4036836705ce 0x19dc17c83070032 0x61405e81e2830b) (w 0xc64146829e830b 0x643b482f287bf 0x127433b82f9060e 0xd0c3ac84c3030a)))))) (q (q (q (q (q (w 0xc1c3b483450692 0x6cc027867705f2 0x102e0f585d0830b 0xbe418382bf0a35) (w 0x33c042840b093b 0xa0c15b8367016e 0xa0433b806d030a 0x95c17c804f060e)) (q (w 0x6da0c2c7570366 0x2f42644257883e 0x19dc0c2835f06ce 0x8dc02782f9060e) (w 0xfea065c0cb0686 0xd141a487590986 0x7ac32541858032 0x1b40d981850506))) (q (q (w 0xbe418382810ed2 0x1e0c27d41858b52 0x176c0c285c504de 0xbe418386770196) (w 0x13c1a483450ed2 0x10cc1d380d4830b 0x1e0432a855100e2 0x16a43ff80930c96)) (q (w 0x1b40d981a70196 0x1da417c83070cee 0x6140278349068a 0x1f7405f852c81ab) (w 0x32c2e28093095e 0x354256818500da 0xc1c3b486770032 0x13ea0c2c04f05f2)))) (q (q (q (w 0x6142e284c3057e 0xc1c3b480d50196 0x13c17c8349068a 0x35605b80ce8197) (w 0x82c24783870b3a 0x21403185790112 0x1b40d982d30632 0x19dc17c83070032)) (q (w 0x122411181da830b 0x1f42b1849b004e 0x8de263827883d7 0x109411183730726) (w 0x7ac032839f0346 0x15ec10585790632 0x13d418f86cb021a 0x13c3b985cf030a))) (q (q (w 0x640d9853b0196 0x61633b82f9060e 0x127427b84ed05e5 0x118c105857906a6) (w 0xafc15182a10032 0x102c0f5c2f9060e 0xa0403681b30a76 0x9e617c83070506)) (q (w 0x14ec13c81eb0b21 0x32c02781850366 0xe0c2e841858cee 0x107c0db80db06ee) (w 0x144c10283c908c2 0x61418382810b56 0xe220f5c2f9009e 0x81417281b706ee))))) (q (q (q (q (w 0x1cc26e819d09f6 0x16dc17c83070612 0x61429d80cb03d6 0x4cc12c4185809e) (w 0x3fa0f5c1b70712 0x82c29942798726 0x6143ab85a88543 0x18dc219854285e7)) (q (w 0x1da431e8045048e 0xbcc06582d30626 0x61433b806d092e 0x3dc1b68636848f) (w 0xc6404287810d56 0xbcc0d380cb048e 0x32c320818505f2 0x91c3ab864a848f))) (q (q (w 0x19dc03682f30ffe 0x82c0f14247830a 0x73c123831f08c2 0x6da0f1c04f030a) (w 0x95c23042478fd2 0x81418fc37705e7 0x91a1a9c5b709f6 0x91e1e48461083e)) (q (w 0x163c2cf84fb040a 0xc1c0f183530502 0xd7e02780cb05f2 0x78c1a184d50b89) (w 0x6160c2835f009e 0xb940db835901c5 0x81415f8461083e 0x78c1a9818509f6)))) (q (q (q (w 0xbe433b83070032 0x722027c0cb009e 0xdf2065c0d701a6 0x5d4059418586d6) (w 0x4c422082490862 0x9443e64175878e 0xd4e00a853683c7 0x5d21acc0790a6d)) (q (w 0x5dc08f417583c6 0x150c198804e83c7 0xdf6067859c86bf 0x13e027833f06bd) (w 0x16a1afc0851011 0x109209dc13b0266 0x3b4375427984f2 0x1ec2074387887e))) (q (q (w 0xc540128677074f 0x321e3c66705f2 0xbe41848363017a 0x1b406a836287f7) (w 0x2ec299440b8cee 0xd8c06280410a2e 0xbe4184806d0b26 0x10cc19985328867)) (q (w 0x10ce0278667010a 0x102e33380850815 0x13c219849d8662 0xd541ab86ac8867) (w 0x3740c08142895b 0x114c2608201079e 0x1e741b5804d084a 0xa940ce849905e2))))))) (q (q (q (q (q (q (w 0x122c26c84f30a2a 0x1a8c15b82cd078e 0x2f405f80630032 0x19dc1b0830707f6) (w 0xc54012853b06c6 0x4a026c66705f2 0x50e0058011001e 0x1321e3c3570f65)) (q (w 0x13602784330662 0xf3e2db87ff0c69 0x31433b806d019d 0x1c9433380850bca) (w 0xfee027804d0b3a 0xbb617c82ed0611 0x88c025815903a9 0x13641eb84c105da))) (q (q (w 0x118c23082bf083e 0x3403b820b0916 0xc24183877300c6 0xbe418a80250a76) (w 0x103a025c7250cce 0xfea0eac315004a 0x12e026804f0096 0x150a027c48b068d)) (q (w 0x3740db42ed8e56 0x13417643fb8402 0x941d3404b8096 0xe9e0d78780809b) (w 0x5ee111817b04b9 0x9763c084390ac9 0xcc438080bb0019 0x21406280410a2e)))) (q (q (q (w 0x1674036834b0cce 0x57c07f400d81ea 0x12c006859281eb 0x10ce2b2850c801b) (w 0x764233822b04f1 0xe44188427983ae 0x4b40f6845b084a 0x4b622484690656)) (q (w 0x7b6212839109c5 0x11a416a8273045d 0x7b2117c2f9062a 0x130c096822f03a2) (w 0x11a4139802505aa 0xcec194830b062a 0x11240f386770cce 0x150a0f6c04b05f2))) (q (q (w 0xdf2117c1f50e4e 0x3140e180eb0ade 0x1b4025834b045e 0xcee39485428623) (w 0xc46188804b0696 0x3b40e683e5023d 0xc46188800c86fb 0x1792229c0350fc5)) (q (w 0xc46025834b0622 0x12c22dc34b0b6d 0x8d2188c3110933 0x9c63ed8271031a) (w 0x8bc0e1811504cd 0x199c10e80850136 0x31424e804b03ce 0x7b208ac00d0622))))) (q (q (q (q (w 0x456188811500da 0x7b62f287030815 0x32117c3330815 0x45608a831103da) (w 0xc442db822f0a69 0xa4a006c115001a 0x45607f84bb09ca 0x76c1ca8163004e)) (q (w 0xd4417c83190afa 0x14ca0edc04b044a 0x7b6025800d0f96 0xb541ca81630229) (w 0x94112846f0162 0x12c33382f9062a 0x4560f6859c8163 0xdcc21280650349))) (q (q (w 0xc1426d87730d9e 0x69626184490032 0x6920f6c0d90865 0x696224855b05f2) (w 0x196001806504a5 0x400b81850525 0x173c1e7806500fa 0x12fc27084490632)) (q (w 0xd2c1a7853b06a2 0x22c000807c80cb 0xc1c19f806500c6 0xd3c08a82f9034a) (w 0x1284224855b06a2 0x3429d821b094e 0x12c1a5833b0096 0x4036833a8003)))) (q (q (q (w 0x150a000c04b0696 0x35412d406580ee 0xa0c31a83fd03ea 0x15e415282b3060e) (w 0x14ec17c80650922 0x18d2032c089010a 0xa94248828506b6 0x19dc1858281057a)) (q (w 0x4541a582f900ca 0x76c0448225073e 0xd4429d8001001a 0x1fca032c04b069e) (w 0xe1408d863706d2 0x18d421f80ed0fd6 0xa14140850f006a 0xc2c15e82a50922))) (q (q (w 0x1b404080830cee 0xe7c189808900ca 0x14ec000822503b6 0xbe41a5834f06a2) (w 0x608a804b001a 0x89c25283470abd 0x1dec22481e70116 0xbe418a802504ea)) (q (w 0xc8a032c04b0cce 0x18c032407d8d3a 0xb5433382f90616 0x12c17c83150d0a) (w 0x157a032c00d0002 0x44a045c063060a 0x138c1c8842500ce 0xb5404586770652)))))) (q (q (q (q (q (w 0x79c342855b044e 0x9413a877b0892 0x3433382f9062a 0x19400080678096) (w 0x600680010162 0x201403e40658932 0x16bc12e85bb0b6e 0xa3404285ab0b1e)) (q (w 0xc2c0318315004a 0xbe402583070cce 0x194033800100ca 0x19422d80b080cb) (w 0x6025800d0002 0x2006c76704b1 0x196025834b05da 0x6fc09e801b08ed))) (q (q (w 0x1032033c20508be 0x1ec027407d87da 0x13e185830700e6 0x133c09680670459) (w 0xd1c25f84c30962 0x11242ad83050652 0x1a1416a804f02ce 0xbe413b8315004a)) (q (w 0x1cc03d86bc809f 0x1adc184881d0656 0x1a140128167009e 0x79c13b8667062a) (w 0x402582f90892 0xe4c149404f80ca 0x12ec23384e5084a 0xc4c13c81d903ae)))) (q (q (q (w 0x6c398406786a2 0x22e18581bb057a 0x122c260822b05c5 0xcac00d81390922) (w 0x21c131808a81ab 0xd3c1a880670632 0xbe426e819d0696 0x13c000804b0a76)) (q (w 0x6e415e80d480cf 0x14ec0ce830b0376 0x4fc09a805a8117 0x35409d81b681ab) (w 0x8a41b284c10182 0xb8c16682d70456 0x14ec0ce832f0646 0xcc2a184ab0cfe))) (q (q (w 0x9bc2458485092a 0x21c045807900f6 0x19c33f80b10cce 0x12c29d82f909ba) (w 0xa72033c04f0002 0x207c14382a506d6 0x150c1b082cd056e 0x137c27380650cfe)) (q (w 0xc2403c807b04de 0x13740ce8067060e 0x4025853b05f2 0xcfc2a44001809e) (w 0x41df83b908ba 0x12e1a5863f0003 0x861c1827f0041 0x198a027c28b01de))))) (q (q (q (q (w 0x12c2e180010eae 0x2dc243404b8002 0x153c04980cf0c7e 0x12e036804b0002) (w 0x1960b381410425 0x19e00087290a9d 0x22e00086010a9d 0x482025c04b00cd)) (q (w 0x24430740678662 0x208431f40b1811a 0xe8a06ac001010a 0x1d0c067411387f2) (w 0x35404585f1018a 0x118a045c00105f2 0xcfc3ca40d58416 0xa0436f83de822b))) (q (q (w 0x2f419f82f9022a 0x42a7863f008a 0x122c1428114825b 0xcfc23183d50eb2) (w 0x18fc05e87010416 0x224043853b0a9e 0x12c00085d9025a 0xbd43d380508097)) (q (w 0x85c02a805d00be 0x10c0c982670782 0x162405b80bb0a56 0x10c2021c2430a9e) (w 0x14623e819501c2 0x99c02f80550781 0xb9c177852b0326 0x1141b380558b12)))) (q (q (q (w 0xd0c028865f018a 0xcfc2c4804306c6 0x90c000863f0a9e 0x22c331804b0be2) (w 0x40c30740438002 0x26c04080830382 0x20404180388097 0x157201cc0cf0096)) (q (w 0x5b408b404b86aa 0x183c23d803b02e6 0xe02028c45304a2 0x6a410c805d82a6) (w 0x3b421f81c90e8e 0x26c01d860e80bf 0x17c0e1408b88a6 0xbe412a874301da))) (q (q (w 0x17e00080430c92 0xd0c01d80550aed 0x33c028865f0162 0x18fc2c480c50496) (w 0x3cc21a84370482 0xf0401c80b10106 0x198c062824304ce 0x3b41d4863f1042)) (q (w 0x19242c481cd07ca 0x402f85f10086 0x183c01a837c8073 0x3141d4808b0106) (w 0x17c2f88039010a 0x402186490b12 0x10e37986ee8073 0x1452028c76700f9)))))))) (q (q (q (q (q (q (q (w 0x55c0984055804e 0xfa407c839880bf 0x22e03686a080fb 0x170a067c08d0a79) (w 0x11aa01cc0390002 0xa241c140e182c6 0xd5c02540f387b6 0x36113800c8097)) (q (w 0xe417c87510a9d 0xf8c1d240f98002 0x45600d86048207 0x13f2096c2050ae9) (w 0xbc209ac091011a 0xb4c02a4139817e 0xbe418c866703b2 0x19fc40f836080ab))) (q (q (w 0x5a4088413b8eb2 0x4fe107854e8223 0x54e148828f0e61 0x40a07dc0fb0d79) (w 0x15cc3374103851a 0x8ea0abc807035a 0x8d40504163843e 0x6163e385428143)) (q (w 0x4720d2c0450d15 0x18d20ddc6a707ca 0x1a9a0edc63d0766 0x1c0dd4213808a) (w 0x84c2aa41bb808a 0x191c1d886428427 0x86e17c83068433 0x8ca081c0f70205)))) (q (q (q (w 0xf9c2c042278492 0x7600e82c8845f 0x1362119c1a70ef9 0x14ec3a5423584e6) (w 0x90613a85148477 0x13a064c47d0191 0x32c0a5403d807a 0x32e13a84e2809f)) (q (w 0x9c20a5c43504d1 0x9d40a94249818a 0x8be1dd822e82a7 0x1dc202ac53b00a9) (w 0x35c0a54251841e 0x43e062810e81af 0x151a0a5c3b3092d 0xebc32a425380f2))) (q (q (w 0xebc2dd425d8c96 0x1a4c31b42638b72 0x9c61c6831484d3 0x862139c3af0a89) (w 0x24406742198b92 0x9d61d8854c819f 0x8c202bc0570165 0x5ac09840b3824a)) (q (w 0x36413e8564824b 0x7e410384c482d7 0xbfc227832083f3 0x10e44034207869e) (w 0xa341f1821d0756 0xc5c18d82450cd6 0x1cec18a4231888a 0x9e6237866b07c6))))) (q (q (q (q (w 0xc6a081c1030489 0x91604481d9004e 0x1fa13fc2ff062d 0xa1e29d84850936) (w 0xc5a00fc301003d 0xa46143840f0602 0x1e2214ec08f074d 0x11435942b3898e)) (q (w 0xb2611484c4856f 0xa1a16ac33706cd 0x24c3a442d7803e 0x96c0c0816285c7) (w 0xbac16a418184be 0x11a40b383f285ab 0xc5c01280ca85db 0xc9c1b140cb862a))) (q (q (w 0x5ec0fc42f1868a 0x1f720bdc4c30302 0x60629b85110126 0x1c3a056c0870159) (w 0x19d40ec8223043e 0xb5616a817a83f3 0x179a17fc4e50975 0x151a180c5e9075e)) (q (w 0xec42f4427584ea 0xecc2f3430b8bde 0x11140f043118bde 0x18c14341e18212) (w 0xc4e01a850e850f 0xc86228822908d9 0x37c25e81f7036d 0xfec07f86af096e)))) (q (q (q (w 0x1b241cf81d70112 0x1eb42f540df833a 0x5bc39e40ff8b7a 0xf4c1e5838882df) (w 0xa4616b829083ef 0x5aa16bc0010bc5 0x42408d85530076 0xec189416b853a)) (q (w 0x1660398058853b 0xbf603982fd0611 0x1042189c6f70611 0xc943cb43238796) (w 0x89418687e6864f 0xcc437f430d8892 0xecc1de852e865f 0x10fc29743378806))) (q (q (w 0x95a19bc3b3066e 0xd1e38c820d01ba 0x142c0ce87130285 0x183c07c83b103da) (w 0x13e4265827d09de 0xaac15382af0f1a 0xe427c40f98426 0x13bc06c860f066e)) (q (w 0xaac157878d04f6 0x3e429e8213054e 0x1440b240f98996 0xd0419681ff0422) (w 0x50e17a829e80a3 0x69c3a6802f0e7d 0x1bb4028873883db 0x1461e584490d9e)))))) (q (q (q (q (q (w 0x7fe04780950a0d 0xa9e01a803b0a0d 0x97a0dec7090379 0x118a0a0c141026e) (w 0xb82155c21107a6 0x53400e42af833a 0x53610587e4803b 0xd9a17ac3db076d)) (q (w 0x9411d432d8176 0x9618a86670032 0x11c211dc0010b69 0xce429a431588fa) (w 0x1e7a1a0c5b7066f 0x9c07e435b8eea 0xbb6176846c81fb 0x7a422e80650d09))) (q (q (w 0x19622481e70d6e 0xcac0b282090459 0x1124236868502ce 0x7da0b3c4c309a6) (w 0x1184231841b06b6 0x6741d8857500de 0x51c09241e9841e 0x109c3c5412583de)) (q (w 0xc0c22c41ef8856 0x1784105853e83ef 0x3c621f80f0845b 0x16d2181c0f909fd) (w 0x1662195c6130e2a 0x170a1adc59b0002 0x19ea11dc5b30476 0x57420382d9063a)))) (q (q (q (w 0x1c8412c846d08d6 0x1adc22487ad0586 0x6b41e142c3840a 0x1e040ef811d05b3) (w 0x5ae084816b008a 0x118c0ad82bb02c9 0x1f043b9825f04b6 0xa4c17f80f482b7)) (q (w 0xdb43f8823e82cb 0x75c07a81d885ff 0x96409b845e81eb 0x31422941378412) (w 0x9e01381648413 0x5d20b2c3bb0565 0xecc02841758426 0x59e3bc816680a3))) (q (q (w 0x56a159c0bd05a9 0xafc11a415b8ec2 0xc1412384fa85ab 0x108a123c2050502) (w 0xc1618383090ec2 0xbd207fc3b901fd 0x140c3c742f58512 0xa8c194810d0aae)) (q (w 0x9c4342410d85f2 0x33612680cc84e3 0x1e3a151c2130499 0xca42ab810d06ea) (w 0x1d3c182410d8002 0x27604e82068653 0xb16162833d0849 0x8342fb813d0d81))))) (q (q (q (q (w 0x112c18e8460827b 0xce419f8614863b 0xd961458384867b 0x2aa02ac38f00a9) (w 0xb3c34240ab85a6 0xf7409842d185a2 0x462169c439035a 0xda607681cd07ca)) (q (w 0xe7c404838f004d 0x9e00080870346 0x105a043c2890285 0x10a43c9414388fa) (w 0xa2621684d68347 0x5560aa82cb07c1 0xa6e1eb829b0bed 0xd8c35b80a300c9))) (q (q (w 0x1961a58325040e 0x86a051c68d0a11 0x1ccc29a42078662 0xb2e21782d28437) (w 0x24c2c7855902d5 0x4c436b86cc82d7 0xc961d8823a85a7 0xdce0b585bb0b86)) (q (w 0x18408f801d00a5 0x11406182f7032e 0x74c03385b4803b 0x7428c80bf0596) (w 0x98c2c781f30b6e 0x24c1b985c10476 0x16cc0b585c30ab2 0x14e0ad8366803b)))) (q (q (q (w 0x11720adc3390416 0x74e19a83610576 0x3262c780c90b89 0x7ce00e80c50b59) (w 0x64422386e504d9 0x110c23e83d1047a 0x15641a1834b0b8a 0xcdc0f9801d0b5a)) (q (w 0x118403281668323 0x16f4168844903a6 0xd8400e81cf0b5e 0x16b419b81910192) (w 0x17042da81f3003a 0x5ac2dd85c3064a 0x88c244401d8b6e 0x10943a782a880cb))) (q (q (w 0x79c04481d10526 0x1bf41388317015e 0x16ac00082f90696 0xcc422485c3003a) (w 0x3262da85b70b66 0x12d20b5c47d0d61 0x1714201819188fa 0xd820e8c58f0192)) (q (w 0x17040f9c2e90692 0x16dc0e883370b6e 0x16dc1a4821a83a3 0x14620e8c1d10b5a) (w 0x86e17382f70d8e 0xc642bc80bd02b5 0x6410d829f051a 0x43418483070502))))))) (q (q (q (q (q (q (w 0x16ac2d785b305f2 0x7442db85c3003a 0x163c02284030682 0x86c0c885ac8437) (w 0x100c06485c50b1e 0x118422582b28193 0x16bc2de85df0a6a 0xd040e8801d0b56)) (q (w 0x762db80c90b82 0xd0404d88250b65 0xf20c8c58f008a 0xbe4184858d00da) (w 0x170c2c785b30476 0x64406780c90682 0x16d400e85ad018a 0xf62b68248803b))) (q (q (w 0xf04062816f056d 0x1aa01ec56d007a 0x15b4022868b09a2 0xcc423e8633032a) (w 0xf601e86250c26 0x72064c3c10039 0xaf437340cf839a 0x3c61b780f082df)) (q (w 0x1fc1cf8223025d 0x38c25984b1093e 0x91414840e3802e 0xd2c05780ca825f) (w 0x64604683028197 0x15320e6c1fd0ec5 0xafc1ec41d1841e 0xbcc23183770437)))) (q (q (q (w 0x107403d830705ca 0x67419887170e16 0xf6211ec61f0477 0x1234187801b06ee) (w 0x74411e42458d2e 0x7640af80fa83a3 0x18f207dc19d0cea 0x8240c8415f83a2)) (q (w 0x6460e180eb00d2 0x8640dd82150116 0x1694022837d0d16 0x18f40af801d0426) (w 0x187c32f862f0002 0x746167836682bf 0x169211ec04506f9 0x11fc11c83c102a2))) (q (q (w 0x15320a8c74d0426 0x54400e861f04a2 0x20a8c0c50126 0x5442eb417182e2) (w 0x9442a0415182be 0xa40ef415f8c26 0x2ac0b240298056 0x8e619a83f08057)) (q (w 0x1eb20fbc1f70021 0x9442cc4249883e 0x9b6399853684c7 0x3d2146c2e70bf5) (w 0xc740ad40f5810a 0x9fe1a2827e82b7 0x37a021c3cb0085 0x124c26640df82b2))))) (q (q (q (q (w 0x204a148c3310796 0xa4e198860303ea 0x1502150c2a10b25 0x6c40fb42a98416) (w 0x7de12885428363 0x9c2159c2510a71 0x87c032427185f2 0xe241ea84ea80cb)) (q (w 0x1bc03a84010916 0x15d4231841d0896 0x67410782e508c2 0x1184166871e80df) (w 0x8d210fc20f00de 0xf2415a86f10802 0xdbc21f837f077a 0x1ee403880770766))) (q (q (w 0x92c35085a502e2 0xc1c00e8281018a 0x166c00082f904a2 0x166419985a70aaa) (w 0xdd418240778b52 0x5c617c855b08ba 0x5c420f805503b1 0x1a8401388090032)) (q (w 0x9e1988001040e 0x7202ac0770a65 0xc5a03bc10f04c6 0x6e420e807503aa) (w 0xac4107819b08c2 0xd0c3ab8093003a 0x166c386859100ee 0x15e1ab805680eb)))) (q (q (q (w 0x16a402a80750a65 0x43419440558b3a 0x2ac19884490ab6 0x166c00086fd05f2) (w 0x1542d3859d0806 0x79c2c3816680eb 0x2ae19c870a80ef 0x1c2a087c1530631)) (q (w 0x6ac00e4153840a 0x1eb4099825682e3 0x4ce100814104be 0x72054c33f0151) (w 0x71400e40e581ca 0x6ae0e4801c8283 0x720e2c1c70039 0x85c00e41c7842a))) (q (q (w 0x72e0e5801c8393 0x720e1c1c30039 0x20c00e40818102 0x75621f801c8107) (w 0x72075c0eb0039 0x6a400e41a7834e 0x3b6076801c8353 0x720e0c1c10039)) (q (w 0x13c00e41d98d16 0x8063a6801c809f 0x7210ac7570039 0x1d1c00e42178e8a) (w 0x95e400801c8497 0x72131c7f90039 0xea400e42b587ea 0x8ce119801c8577)))))) (q (q (q (q (q (w 0x7215cc2b90039 0x35c00e414b8296 0xaf61c3801c81af 0x720f0c1e10039) (w 0x6cc07f41ed83da 0x6ce0d9832a81ff 0x72165c3690039 0xa2400e41a38346)) (q (w 0x6460c8801c8513 0x7201ec03d0039 0x8f400e41a5834a 0x3c6078801c847b) (w 0x72148c2910039 0xdbc1b2401d8526 0xb360ce81b28527 0x45603d8115037d))) (q (q (w 0xd82037c33900dd 0xefc0378349043e 0x83c29d833908c2 0x115c0d4843c80df) (w 0x87e109827a837f 0xc6a13dc1510bdd 0x11e2081c6730206 0x17fc02187650036)) (q (w 0x10d40d540438796 0x183412242e9884e 0xf43174245891a 0xcc4312403d8b36) (w 0x7fe0ff820085e7 0x54c10282471025 0x1e430942018662 0x7d406485750a82)))) (q (q (q (w 0xc8c31340c98ada 0x148c17782cd056a 0x5dc0c983e50c4a 0x5ac31780c904ce) (w 0x326319856d0486 0x189c0a5806d0625 0x15b411e839d0c26 0x91e31281f50c62)) (q (w 0x1ec172844d01f5 0x214179871700e6 0x15d4036809b0c26 0x1143148247033a) (w 0x7d42fc862b0376 0xf2c01b40fb8c4a 0x11841728463089a 0x61c07d8266806f))) (q (q (w 0x18bc06481270256 0x326319824302d6 0xecc31382cd0479 0x15b40b5862f0192) (w 0x166c31982430c62 0x97c05e86248193 0x3b4154854103c6 0x3ee2cd82bb054e)) (q (w 0x178c2b6823d0b35 0x5ac2cd40fb81f6 0x18bc2f180c50486 0x1860aa80608257) (w 0x14cc1b1834902b5 0x5562cd859d0542 0x2aa0adc20f0a6d 0xce42a040ab841e))))) (q (q (q (w 0x61e3d1838282d7 0x5520b3c1d302cd 0x164c29980bd0b2a 0x6ee19c81558b3a) (w 0x11a20f1c0750b25 0x167419886cf080a 0x1542d2844906b6 0x1d62cc85a700ea)) (q (w 0x80410380250f21 0x166c17c859d0376 0x9603a85930b32 0xd2c198805502a9) (w 0x16642cd80250b3a 0x1b240118674804b 0x15637481ca8047 0x1d617c855b0609))) (q (q (w 0x81427d831f1025 0x1ee42d341bb8662 0xd240134025804a 0x9e35085790cce) (w 0x166419f825502a9 0x5562cc81e30a66 0x554012835b0b4d 0xc03181f8804b)) (q (w 0x3843644003833a 0x78401240638456 0xfbc1a882dc81c3 0x3a4012415585a2) (w 0x1d3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,262474118335225248024327528467),(2,1769950938648330244),(3,1040433780048076967),(5,119860593524869),(6,572024227247915055),(7,119860593524871),(8,119860593524883),(9,80273342496796),(10,436895897461628957),(14,3837377684225969913908),(15,51682885427219),(16,72543998668459206308331653),(17,34088551882759),(18,168),(19,20106541052833911133890032682597056516),(20,104465886683271),(21,314470623997072390003337052204),(27,2292174756308474957667905302732804),(28,6235476935654773530676),(30,106110388977716),(32,87970997764241),(33,2292174759936765225167321989218333),(35,27808430067862573416587269),(37,140202699489400),(38,3136266277794537988117),(39,9076897063189559279668),(40,38387859393795352796086301),(41,240188176235980160128348815392),(42,604171565252566992884712636468),(43,9408771827179080302737),(44,14647097636781151133702),(46,9003042556542427963556),(47,102266125434927),(48,71637267464309880411791496),(49,572024226576769071),(50,14352044306644888641580),(51,572010484829167648),(52,106114214707348),(53,869298093988085922),(55,436896996302168093),(58,36875927261441581319364686),(59,2576128491365168170659189658984492),(62,4169432591651031146543),(64,10000425012),(65,10000310324),(67,1031437027898433672),(69,81920126541909),(78,698236568946338024480699547666),(80,77378373736312819101745312),(81,13540410107939457957927),(84,3136216726102398369804),(85,53329870954516),(86,14647106643980540108804),(87,69824827506767),(88,10134519928),(89,38085074311363111413989420),(100,869282697469149239),(101,314468810276279067181973127244),(102,77078097640790622163222690),(103,1031430430090666036),(104,508960089911697440),(106,59379802447901),(107,77077913330979720786182196),(108,124804368744580),(111,144296673280162957671179105701973771821095),(112,127006345191476),(113,17614299400537457159210365072445767701),(114,95119098552372),(116,15369347237),(117,92919806599220),(118,125905424130100),(120,1085494519158644788),(121,132506520756388),(122,10847365614963733708806),(124,80273342496881),(125,15368634420),(126,32039153918684608174850087),(127,105561304424501),(129,8522967770889374326806),(134,544997133670604885),(135,2150190460839210897409972111556612),(136,1035927981732978822),(137,9076883578784056729766),(138,46733271146501),(144,572010485164728352),(146,105016045478050),(148,14462814842529937571886),(149,140195249438784),(150,35737819324436),(151,232759024621528839717965176836),(152,102266259734690),(153,35737685041184),(154,139648111247486),(155,67074571878445),(156,831929559901757939104627564577),(157,539061437393782748522743209248337298997254),(158,69822679785517),(159,8053563445),(160,1098981675118133300),(161,9408924972109620846768),(165,5460781243502124826676),(166,35737349365777),(168,16107708528),(169,50581897388052),(170,572013783364001862),(171,77077544251979209758785698),(173,100059652210741),(175,704565),(176,30239925592079),(177,14905446628856175190060),(178,33854018585804027250196524),(179,2576168106353267295535843028475958),(181,6510321750),(183,8187912261),(184,12013690932),(186,77380661375799826956157078),(189,18777495598732707710884520402922766365),(190,8032114009533835648090066039087132),(191,572024230267854903),(192,761189704510177296),(194,432381301912649748),(195,1031432077813973052),(197,9408924972108614082722),(200,8855306453474102902836),(207,3959857188),(209,137999716352052),(210,106114483298356),(211,12282388532),(212,12550823988),(213,1098976176620339252),(216,74357940935334443680751763),(217,5771796530),(221,454916894383153205),(222,414364154623983636),(223,77078097897519442973646900),(224,103914923008052),(225,103365100077108),(226,1098981675118002228),(227,106115557187636),(228,106115557072948),(230,6174498869),(232,436901396831920160),(233,67076719624269),(234,16443547700),(236,869289847180820532),(237,1080989263015518304),(239,104465886920854),(243,8523595838),(244,299615645461909786437234368541),(245,2028404388097684947838993942331398),(246,1148524020133584948),(247,1148552611329007782),(249,508960090381541455),(251,6443147317),(255,9408708772934126846004),(256,1031377646686576693),(257,6752310062980900307046),(259,53332153114692),(260,106114214690951),(265,163),(266,17114259508),(267,124807187562548),(268,1080990369707925609),(269,4132561619850535206916),(271,108311694327940),(275,140200551743650),(278,12885590077),(279,279808000370424893023302664236),(280,69822218338743175975985174),(281,125906363392052),(282,3689691126247949647876),(283,32040297805993102333558828),(284,314470321470447075263718572076),(285,4132507568408065663029),(286,1031430428882649140),(287,495453140528439366),(288,3763487110841554223108),(290,33853317532955387902656532),(292,59377990410291),(293,124805576818740),(294,1148522920622260386),(296,5704687645),(297,1035883995092918293),(299,81922609545268),(302,9371981942711529709673),(305,1031424930988851252),(306,12282282047),(308,1035953266741813344),(310,819708464804143158),(311,123615875171906914477318165),(312,4685945929314257789013),(313,1026887242541228060),(314,1080990362527146012),(315,5704802357),(316,609136323133165828765366542398),(317,16107044928),(318,896305396087570564),(319,53332421566486),(323,3099179117818564100100),(324,116009483796532),(326,941322147619110999),(328,44734424758331830916784180),(329,1099005318040682629),(330,140203236540623),(332,69275675443252),(333,572014334059495469),(334,92918531563616),(337,140200551833772),(338,15053020595190753755202),(341,62128581353501),(342,7248289851),(343,35737819324452),(344,1148524020133937302),(345,105558821044277),(347,132504104542374),(348,1148518521434718260),(350,1031427681043161140),(353,4685932398172464201781),(354,2474706541639984282934696663859250),(355,1153054011731583152),(356,122106193731488467680346156),(357,8449478073406931091508),(358,5771812917),(361,5172618633494152180603390147264674),(362,4021840605965778468868),(363,864757655888633920),(364,860288146155643045),(365,140754602696880),(367,1153061706366836926),(368,35737685082148),(369,12953510054),(370,50581092057133),(372,135800693096500),(374,110621398517234025747955790),(376,436899197472735261),(377,6241828949),(378,1099010815733571789),(382,50583239565331),(383,7423673912400549873440004898406470),(384,8486529200182671515712),(385,131951194325124),(389,8855473088856117289024),(390,572019279445590071),(392,8855464081656862548032),(394,9408965510005369061569),(398,6376087612),(400,69825297080375),(403,7248552027),(406,436899746758762513),(407,572019281861812309),(413,52782397300756),(414,761885),(419,62129185398829),(425,6715051738727738425397),(428,819701865049923605),(431,83018967064646),(438,544992186539229222),(444,125352446664771),(445,35738289086512),(449,129757741613220),(452,247607957346947703477347958790),(461,544996034964398118),(462,794717),(463,47832917008403),(466,130857387475110),(482,135252212596902),(483,5192928283521803777459652774052014),(486,9408663734191759048854),(512,391858251249369095),(522,32040223973969267557703684),(578,1751936540138848260),(581,1787965337157812228),(583,1823994134176776196),(593,1148544910854865062),(596,3318043),(598,1148540514217754688),(604,119860593524832),(606,1769972931565568044),(608,1783483730447679532),(609,14942340130748496445506),(610,1819512527466643500),(611,1842030525603495980),(614,4169432590551452655652),(622,391858251249393671),(628,3318097),(629,14610298737421724516418),(632,1026900988382969956),(636,80273342496852),(637,59379802447925),(638,1143994578694602878),(642,9408965504507206697150),(643,80273342496854),(646,1035908187637710950),(647,80273342496864),(664,864791743903596608),(669,67),(685,67076048461901),(691,59380137951261),(692,824241753930367072),(693,83022121566304),(695,10134519904),(700,215421516141055859897210675204),(705,2576128491667288936085707345477676),(709,20272877106370138091793196425368715270),(715,9372026978707803414633),(720,53332421566496),(728,8855464076159304409142),(763,8523710524),(768,69824693149725),(775,80273342496888),(818,463924093772251215),(819,51682885672982),(820,59379802611780),(822,1108016365720461478),(826,34088551882774),(829,2271904730338006202848682145497134),(830,572024229798355023),(831,51682885673030),(833,140200014921878),(834,8523726942),(835,69826371133527),(836,1148522370866495638),(839,572024229194113079),(840,572010484829003831),(843,30240126828564),(847,127005405552775),(848,53332153114644),(850,1085473624411111560),(858,67076719288349),(859,8523579452),(860,8486529194685113376822),(868,34088551882790),(871,8523710556),(875,1148555905367113890),(876,35737685065760),(877,549493036112338997),(878,69825498611765),(880,572010484694786101),(881,59380138156052),(886,4686022496006420889679),(887,67077793423452),(891,6174695484),(892,50583239688252),(894,572010484829167686),(895,69826572492892),(896,53332622876704),(898,30240126844950),(899,7248240693),(904,1148553160883421371),(907,67076719550524),(909,53332085841953),(913,1143983580289343509),(914,6443212885),(919,46734747344916),(921,53332622712861),(927,1148524020133937318),(928,15435874387),(929,81921670029394),(938,126450682830909),(942,69826572492860),(944,876636),(949,30239858483222),(953,6174548027),(955,3837386691975785865248),(956,8523702366),(962,14905541226988472623148),(968,53332018872340),(973,55531511849020),(974,463906499438460975),(980,9408947495606859612358),(983,436900846606229533),(986,119859452272786),(991,107761266991175),(992,50581897322528),(994,6510256195),(996,436900847075991581),(1002,30240126771220),(1015,1107986124788383891),(1018,1148524020133838998),(1021,436895898468089885),(1027,1040435979809603750),(1036,12752183462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720435,get4 s2720435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x920e5c2bd0049 0x1c16541098212 0x8941614007819e 0x8ac09e82c8819f) (w 0x78e177832c83c3 0xfc01241f98a42 0x8ae00a8540807f 0x148c17787fb0c25)) (q (w 0x2dc31280c70a82 0x91e2f186330256 0x7fc041816b0295 0x4ac06485cd0c4a) (w 0x3ec313863108ca 0x1bfc01e412b8bc6 0xf607d862705e6 0x4ae31982470255))) (q (q (w 0x954095803d0c25 0x4ae0758024807b 0x920b5c11f0049 0xd401241ff81ca) (w 0x97e0858024848f 0x6aa076c0ed0049 0x920b8c08102e2 0x4140124117822e)) (q (w 0x22e045803c820b 0x3940c8819500d5 0x34e01281c301a6 0x72401282130141) (w 0x28606280d3038e 0x34c0fa839d0d6d 0x3ae075811e81cb 0x23604680990606)))) (q (q (q (w 0xe600086590071 0x34c05082610119 0x3aa046c0690412 0x23423e81350076) (w 0x34c050826100d2 0x3aa046c0e5004a 0x9840048025053a 0x8242b580688013)) (q (w 0x2840468009004a 0x704035400981a6 0x6940ca86a500d3 0x114004825504f6) (w 0x2046c213004a 0xe401e40998762 0x2841d686488143 0x9411e803d0132))) (q (q (w 0x172a050c08d0426 0xaac0f6804300fa 0xdac31080510c46 0x186c30b839d075a) (w 0x3e4050853f0c2a 0x14ec012823d011a 0x84c00480810106 0x1c39785448087)) (q (w 0x76417c800900da 0x1e01e8025006a 0x94003823d0c85 0x84c18181510766) (w 0x10c00480810106 0x9408582b6800f 0x114034811e806b 0x941098195034a))))) (q (q (q (q (w 0x18fa003c009000e 0x1e00380090116 0xf400380390049 0x1a7c0c981f8800f) (w 0x95c29f839d004a 0x1c30a80430c32 0xd430f40398012 0x1c12b86190072)) (q (w 0x159a003c0430012 0x46c0124009841e 0x50c16f84b8806b 0x11542b8818b058e) (w 0xfdc220824308e6 0x37c364403988fa 0x8c00b8286807b 0x93c07040438cea))) (q (q (w 0x150c300861480d3 0x150203ec2150c82 0x2f429f806d0d42 0x73c0c080248117) (w 0x1f404580bf017a 0x22e083802480fb 0x19ea046c3bf01fd 0x1d0c31040a18776)) (q (w 0x34e1d782fe817f 0x552006c4490019 0x63401240df851e 0x3960c7802481c3) (w 0x92073c0e70049 0x65c01240eb832a 0x3fe0c4802481f3 0x92022c0450049)))) (q (q (q (w 0x404012403b8076 0x3be07780248203 0x92083c1190049 0x1de403b4025823a) (w 0x754076838480ef 0x42c12880128217 0x4e27c80d9043e 0x1ea2085c24905c1)) (q (w 0x428341198882 0x13e400984f1075e 0x36413e81190a1a 0xa3427e40138606) (w 0x87c0228013053e 0x84c283833104fa 0x4e307850f09f2 0xfdc109827d0741))) (q (q (w 0x110427e80d90606 0xb3c18e805281b3 0x4661b1805386ce 0xd206cc0d909f9) (w 0x22c009411b808a 0x39407f8130823b 0x4d619884fa823f 0x86077828b0041)) (q (w 0x9e20aac1090e7d 0x77c0f2821d0872 0x11140848231010a 0x39e07381168303) (w 0x2540c4c08f0025 0xa5c12f83a48317 0x25404587f4831b 0x6160368184812b)))))) (q (q (q (q (q (w 0x63e041812b0385 0x4460b581110069 0x77c0f282d90049 0x77c08081308323) (w 0x4061e6824d035a 0x1852072c0e502d5 0x65631f81938002 0x43406f872500e9)) (q (w 0x18541d883af0892 0x98a03ac63f032a 0x3bc01a40df81da 0x17f413282c2832f) (w 0xf120d2c6370212 0x18dc0848445034e 0x42417141ab80ea 0x6942f28637035b))) (q (q (w 0x1fba0d2c0750356 0x91c01d8013011e 0x7f41cf858a8357 0x67422483210452) (w 0x71e10585428383 0xa940d084c7001a 0x1a3c09b834f058a 0x17f400385e5044a)) (q (w 0x156c03a83710c72 0x185417c80af0892 0x8da0d0c1a50b9e 0x18c26e86db0382) (w 0xbe405781a1027a 0x18e42fe83710c2a 0x6942e780750892 0xf2c2c182ec8343)))) (q (q (q (w 0x131c284844907aa 0x17dc10785428383 0x68431a86390382 0x17f42248063027a) (w 0x7060d285cf00ea 0x70405782f90c29 0xe7c011858a815f 0xc8411481fd06a2)) (q (w 0x18e42fe819d015e 0x2be0d285cf0892 0xab418683d50141 0x11240bf812303f6) (w 0xc3400681648143 0x894224813702fe 0xd3c1a880a1038e 0x2bc00385e50d1e))) (q (q (w 0x6942e781a10c6a 0x362fe844900ea 0x9a40ed810903dd 0x71430a81d50002) (w 0x34320863f034e 0x1494042804080eb 0x96405b80b90ed6 0x150c10580a184b6)) (q (w 0x1d603a85cf0446 0x2be036833b0c29 0x2e600681cf0531 0x2e42e782230141) (w 0x2bc03a81f50a86 0x1e7401e81ea80eb 0x6740118259073e 0x42401240238446))))) (q (q (q (q (w 0x22c2b48100807b 0x5ac01280e901de 0xf431b839b0c6a 0x5640bc8525007e) (w 0xf62b8817702ba 0x614009803b0135 0x1a0c045819b035e 0x2dc10e809303be)) (q (w 0x81401e86d904b2 0x1d410280230b9e 0x18fc31c85fd0bca 0x6f2011c00d0c82) (w 0x7dc003403d867e 0x83c03c803c80eb 0x8a01ec0db0a86 0xac2011c61500ea))) (q (q (w 0xec0734075835e 0x6bc169801301c2 0x42421784390876 0xd2050c155012a) (w 0x26c036869701b6 0x6c00c86968173 0x21406280b88037 0x4a2073c045000e)) (q (w 0xf2c1a38707097a 0x48c0cb86348247 0x18e406280b90ade 0x190401c863d04aa) (w 0x8c07381d7000e 0x114003800d033a 0x1b43ea85428173 0x1c1404280c50136)))) (q (q (q (w 0x1c02280b901ee 0x4241ff866c810b 0x28622080a102aa 0x19042b880850b9e) (w 0xf40b54085801a 0xec431e80eb0c2a 0x21431b80070c7e 0xf631f8193008a)) (q (w 0x40203ac08f00e9 0x5ac07480ef0312 0x4240458269008a 0x6ac01240858ae2) (w 0x18fc2218195010a 0x118a042c00d0c82 0x417c830706ea 0x150c1058615067a))) (q (q (w 0x36c15780ed0c6a 0xf42f2863f02d6 0x29c2a140b9808a 0x21405c85ce814f) (w 0x17940a68542810b 0x2e60bb8525007a 0x2e2066c4430199 0xdea042c08501f2)) (q (w 0xf4c0cf82af0166 0x10240ca40b38216 0x3431c810b0166 0x1794042863d0046) (w 0x5dc0b540b3807a 0x18f40c18525007e 0x36c01e85e5010a 0x29c01b403f8166))))))) (q (q (q (q (q (q (w 0x18e40ce812d002e 0x18f405982050046 0x179401f86d9010a 0xf1c23a4023807a) (w 0x77c09384370212 0x110c04981010d12 0xdec10e80230b9e 0x343208571007e)) (q (w 0xf404284830bca 0x92c0ea805c8047 0x41a01bc0ed0386 0x4c4239816d02e6) (w 0x92c0df8037044e 0x3b414482e90346 0x120c00686410ae2 0x75401e80af010a))) (q (q (w 0x64a006c6350046 0x21431e800d0766 0x64401a400d8c7e 0xde1fb818c8047) (w 0x34a01ec1050225 0xfe1b6823f0146 0x2c008800f0025 0x5240a7816a8017)) (q (w 0x23c040804e801f 0xae4041811c8023 0x462218011009e 0x1892027c2d70bc1) (w 0x42e6405d801a 0x25c00840818b96 0x462008c1d501be 0x20e2fa839d045a)))) (q (q (q (w 0x17d429f839d03d1 0x6741728244810b 0x28e000822a811f 0x18f2053c0010c4a) (w 0x80431b40af8402 0x29c10c80af0762 0x199415f8414815f 0x4341038135011a)) (q (w 0x100c00a854105f2 0x561d78205022a 0x540dd82010c85 0xacc05780a700ba) (w 0x14fc05e8082802b 0xd7417240838bc2 0x20c30a40a78266 0x1f2200ac015015f))) (q (q (w 0x29c09740b38686 0xabc00b819d01c6 0x7fc07240a7825a 0x34e03686e28173) (w 0x3ec31382910796 0x38e00a80010c4a 0x1f0414087bf007d 0xcc400e877306ce)) (q (w 0x189c1b5871b0eee 0x54232804501f6 0x13c312862b0c52 0x15200ec00101c6) (w 0xe0c1c082810872 0x1eba01fc3c903aa 0x156198820b00a6 0x38e19886f70f21))))) (q (q (q (q (w 0x39637c8281030d 0x9d419f80e78416 0x7400a821901da 0x44e1d786268217) (w 0x81c3508019004d 0x44c3144115821a 0x14ec13486b9022a 0x5040fa80e48227)) (q (w 0x5ac1ce811f0352 0x3b4109804500ba 0x2f408c40e583aa 0x44c08cc39d0416) (w 0x100c29d80e504d2 0x82c139875481cb 0xe743e2870100a6 0x39403e801104d2))) (q (q (w 0x4600e80150216 0x2d406b81f10281 0xbc113802d023e 0x12b405c803502d6) (w 0xbe10980450222 0x37c0fa806d01c5 0x754079802f0396 0x1794180830b01da)) (q (w 0x2bc00e80150022 0x5605e82f08023 0x760ee8125022d 0xbe01a80310221) (w 0x1504291833303c5 0x17404080c9018e 0x54423283b10132 0x2ac2a340318022)))) (q (q (q (w 0xc6018863704a6 0x14e31b80990c49 0x3f407480cd00bd 0xe641cb838301ee) (w 0x5bc22e822f0792 0xa0420e842105f6 0xc3c3c881fd041a 0x1b419881cf01c6)) (q (w 0x1d404a80130042 0x9dc0188213008a 0x18ac008815100a6 0xc2202fc0010c52) (w 0x1334231841d036a 0x417986ef0796 0x14c000805f0c4e 0x402029c01102a2))) (q (q (w 0x840b5809701c2 0x254286802181de 0x864109804500ea 0x440a880530762) (w 0x7d401f40318062 0x440188006807f 0x172c04286148063 0x440a880310c32)) (q (w 0x254010801280a7 0x14c109804500ea 0xf2c00440218022 0x185c00881510a7e) (w 0x1c01886150042 0x3ac16d40098022 0x26008800908fa 0xa4a005c3550015)))))) (q (q (q (q (q (w 0x80402e401181de 0x1cc03d82d48043 0x81c09a84dd0063 0x6ec31382f90d42) (w 0x17401080a30b62 0x51415181568043 0x424022811b004a 0x84c004802100a7)) (q (w 0x3040be805a8043 0xbac160803302c2 0x12540fe84c501a2 0xe2424782350956) (w 0x1a840398059090a 0x137418382e50036 0x14c2e3819d00de 0xcc417c85eb0bba))) (q (q (w 0x179402785e30766 0x2410980210bde 0x8ec02983528043 0x24109820500ba) (w 0x171a019c0210806 0x24019821300a6 0xed4141813a80a7 0x9bc02c84e70a02)) (q (w 0x14c26e8307011e 0x13c2f182f90662 0xcc2ee85eb0bca 0x8420180090716) (w 0xd640ad80e28043 0x2410980a100ba 0xd7c04d40338042 0x31403680730482)))) (q (q (q (w 0x81c35081f30036 0x54416682f90802 0x67402e8331008a 0x84004838b0066) (w 0x111c1a183148037 0xf24198845d06c2 0xe40a1841305ce 0x6c075847d07ee)) (q (w 0x19a200dc0210012 0xe041c283c90502 0x861b780ed03aa 0xccc3d781d102f5) (w 0x92019c0d10a76 0x202012c0ff020a 0x42425140398b62 0xe6010803880a7))) (q (q (w 0x1662bc827f004d 0x16405e80150065 0x191c10386a10032 0x34c0a540158c4e) (w 0x15200cc3310796 0x18bc019c115017a 0x843b080150032 0x8418840158662)) (q (w 0x14ec01c8015009e 0x6c004833100d2 0x6c406c401580ba 0xa4c01e82950262) (w 0x3c407681d505ea 0xdc220846506de 0x1c441a1826c8033 0x11405c80250262))))) (q (q (q (q (w 0x84c03483f70882 0x8600a801b0012 0xd8c01bc3430e21 0xcc41fb84410e36) (w 0xce29d80328073 0x2e401280390261 0x84c0108033008a 0x2400a84030036)) (q (w 0xd8c05285388043 0x81c350837508c6 0xfdc01b85e70662 0x2e401281310882) (w 0x178c0278019008a 0x6c00482130042 0x6c003805d002a 0x661098018802b))) (q (q (w 0x1fc02180650935 0x29c06e8003002e 0x6e00a80ae8007 0x172c309806f0a7d) (w 0x185400482130142 0x4b200dc01b002a 0xe03782af0006 0x5430a82550105)) (q (w 0x8400385e08043 0x130200ac0150036 0x9dc17e848b039a 0x15c00581748037) (w 0xb9410d81348017 0xce074816a8043 0xde2f083310bc9 0x188a01cc3310c31)))) (q (q (q (w 0x84c36b403d8662 0x156109806a8087 0x49202bc213044d 0x84c00e40598426) (w 0x16e109811e803b 0x153c310807901c5 0x6ec010405f827e 0x54c03d82050df2)) (q (w 0x17c31f40218662 0xd8c09c836080bf 0xfac1a6846880cb 0xeec343863880d3) (w 0x1ce00a862280d7 0x206203ac2710001 0xb0c2e6821d0212 0x1e6314853b019e))) (q (q (w 0x172011c0930045 0x5c09740038006 0x5e0ce81b9036e 0x99c13580eb08fd) (w 0x5c062821d03ea 0xd2c232806f03ce 0x1fe0d685cc80df 0x5431180210be5)) (q (w 0x32a010c05f033a 0x178c17c810d0ab6 0x8422480cf0bc2 0x20e02f808d0a76) (w 0x18cc00082010b2d 0x17c00a86230be6 0x137403d8240810b 0xbe437e86a105fa)))))))) (q (q (q (q (q (q (w 0x1a42f080370bc6 0x100c0428449019e 0xe2c02e853b0106 0xc84015867e80d3) (w 0x1741a5868700de 0xae2248063027a 0x1404d84b701e9 0xbf4062806d00f6)) (q (w 0xbe419886a109ba 0x5429d86230c66 0xe2c02e8069033a 0x6a002c04500be) (w 0x224350833100f6 0x1ac1a5806f0206 0x1124031813d00d2 0x6740d9800500ba))) (q (q (w 0x171c37085ca800b 0x1741a580050302 0x18e03c85e28037 0x176c08484450045) (w 0x11402f8005002a 0xe2c031801b0047 0x134333401b8046 0x13637e834b0d42)) (q (w 0x1402e81ad0b96 0x6c03f80230036 0x19340014005800a 0x272001c0050bd2) (w 0x19f411c80770952 0x7c00b832103c2 0x1a1c29d8003027a 0xe1a5844908da)))) (q (q (q (w 0x3ac0fa803300a9 0x97433080210476 0x176c000809900ba 0x1400486230caa) (w 0x17a200bc04500be 0x6e29d85d3019e 0x6c03a80030b95 0xd2c35a808d03a6)) (q (w 0x5c224805f000a 0xc4367400380ba 0xcbc35084dd060e 0xac30c87410072) (w 0xc00b80050ba6 0x17c03a806e8037 0x9c4040401f8696 0xd2c00d801f0b96))) (q (q (w 0x17400b800300be 0x154410781bc8007 0x3ac0b580db0e46 0x198401e82010be6) (w 0x26402e804504ba 0x2431186550002 0x1862004c05f000a 0x73c002805d009a)) (q (w 0x22001c0090006 0x17c1a580750dba 0x57c02e80030012 0x1608c85408007) (w 0xe02004c00301f5 0x1640144017842e 0x6e0458107006a 0x44200fc03f0d9d))))) (q (q (q (q (w 0x1542010c0130076 0x7c38b402381ce 0xc22485e1006e 0xa600385f0803f) (w 0xae1a5869104d9 0xe7401580230c45 0xc004801501da 0x50404f87b48047)) (q (w 0x16c01680d7016a 0xd4025809100ae 0x3cc01080b902d6 0x7540b88019008a) (w 0x1a44331800301da 0x6601180090bb2 0x754008825f0025 0x3c00b40118006))) (q (q (w 0x3b40b581d5028e 0x21c005400f8006 0x3c02b81990186 0x44010802f0122) (w 0x1140b5803502d2 0xc07681d502e2 0x120c2ec86910cc6 0x24011801904aa)) (q (w 0x17cc076801e8013 0x240018007002a 0x2600180090052 0x69a005c00303a9) (w 0xc10a400f8006 0x5e00182328023 0x1a00cc00301d9 0xc01340078006)))) (q (q (q (w 0x86001812a803f 0x5c2011c00300f9 0xc0e540278006 0xb6001818e8053) (w 0x172001c0030171 0x1cc31040098012 0xc600a8640805f 0x2c00b80270025)) (q (w 0x6400d80090032 0x12004c0090052 0x14429c40058bf2 0x1600286248017) (w 0x2a2009c0070bc6 0x179a00bc2110092 0x106200cc0090d22 0x147407c82f700c2))) (q (q (w 0x14e409080b70176 0x4c3488037008a 0x6e23284810012 0x4c00d86910bdd) (w 0x8e427480648037 0xfbc14d81d30f0a 0x79c34282210776 0x11241a583af06d6)) (q (w 0xd2c399853b0a8a 0x1c0430c40278012 0x8408d40298696 0x8c0c080288067) (w 0x9e013802b0696 0x242f383af009d 0x79401985308053 0xa42f48109088a)))))) (q (q (q (q (w 0x9e01385c7001e 0x176401180670c41 0x6c00980270be2 0x17c4399854e8037) (w 0x6e003801a8047 0x14ec34885eb0015 0x4c1a580190046 0xc9c0b3400b8036)) (q (w 0x661d986ed0eba 0xd2c2f387330a89 0xde400c40278012 0x241e584490696) (w 0xd2c00580270046 0x34003801b0026 0xecc000400b8026 0x6600385f0801b))) (q (q (w 0x192a00dc0210039 0x2c0048649002a 0x8e06a854e803b 0x741d78001005d) (w 0x442013c00b000a 0x8604880b10042 0x1cca014c2f9017d 0x5c0b1402b8692)) (q (w 0x43c105807104b6 0x1e6c26184eb015a 0x168419882f9008e 0x5e015820b017a) (w 0x14ac06180210081 0x1742a78029002e 0x19641c5801d0a76 0xbc01380450bb2)))) (q (q (q (w 0x2002c00b000a 0x4c017801504ba 0x600580090716 0x400580110cc5) (w 0x2c3194001800a 0x46005802e800b 0x4341838285003d 0xc400683310232)) (q (w 0x24005864b05f2 0x14ec2ed80050022 0x1412002c0150016 0x10c02b854f0166) (w 0x95402280250006 0x432986210662 0xe00580050cc6 0xc32f83cb0045))) (q (q (w 0x1432486210662 0xe002863f0012 0x1600580150ca9 0x62c01d801b0059) (w 0x140848203100e 0xc000800b001e 0x198c0298652800b 0x4001800f000a)) (w 0x1c2f940018016 0x62001c00b0002 0x8003002a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720435 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1511,Z2855,Z4087⟩,⟨(R u76 Z488 76),Z1712,(R (R (R Z3313 u112 112) u124 124) u126 126),(R u76 Z488 76)⟩,⟨Z967,(R u57 Z2080 57),Z3800,Z967⟩,⟨Z1197,(R Z2589 u116 116),Z4008,Z1197⟩⟩,⟨⟨Z87,Z1557,(R u57 Z2926 57),(R (R Z4121 u106 106) u124 124)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1873 37),Z3420,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1049 21),(R Z2299 u173 173),(R Z3907 u106 106),(R u21 Z1049 21)⟩,⟨(R u57 Z1248 57),(R Z2641 u116 116),(R Z4027 u20 20),(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1588,(R u121 Z3036 121),(R Z4140 u112 112)⟩,⟨(R (R Z798 u12 12) u15 15),(R u37 Z1912 37),Z3521,(R (R Z798 u12 12) u15 15)⟩,⟨(R u21 Z1085 21),(R u62 Z2349 62),(R (R Z3951 u78 78) u107 107),(R u21 Z1085 21)⟩,⟨Z1331,(R u101 (R u85 Z2736 85) 101),Z4046,Z1331⟩⟩,⟨⟨Z405,Z1647,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4164⟩,⟨(R Z904 u20 20),(R u101 Z1987 101),Z3644,(R Z904 u20 20)⟩,⟨(R u21 Z1141 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3988,(R u21 Z1141 21)⟩,⟨(R Z1389 u92 92),(R Z2804 u126 126),(R Z4068 u106 106),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u62 Z1515 62),Z2872,Z4093⟩,⟨Z532,(R u100 Z1750 100),Z3319,Z532⟩,⟨Z971,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3825,Z971⟩,⟨Z1215,(R Z2593 u116 116),(R Z4012 u124 124),Z1215⟩⟩,⟨⟨(R u65 Z116 65),Z1566,(R u121 Z2931 121),(R Z4126 u107 107)⟩,⟨(R Z697 u142 142),(R u101 Z1892 101),Z3447,(R Z697 u142 142)⟩,⟨(R u85 Z1064 85),(R u62 Z2335 62),Z3913,(R u85 Z1064 85)⟩,⟨(R u121 Z1268 121),(R Z2645 u116 116),(R Z4033 u20 20),(R u121 Z1268 121)⟩⟩,⟨⟨Z261,(R u79 Z1595 79),(R u62 (R u57 Z3106 57) 62),(R Z4145 u124 124)⟩,⟨Z830,(R u101 Z1938 101),Z3546,Z830⟩,⟨(R u85 Z1106 85),Z2387,(R Z3955 u78 78),(R u85 Z1106 85)⟩,⟨(R Z1338 u92 92),Z2753,Z4052,(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1654 u92 92),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z437 65)⟩,⟨Z922,Z2019,Z3663,Z922⟩,⟨(R u85 Z1156 85),Z2488,(R Z3996 u106 106),(R u85 Z1156 85)⟩,⟨(R u21 Z1449 21),Z2813,Z4072,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z1520 62),(R (R Z2885 u64 64) u184 184),Z4102⟩,⟨(R u79 (R u76 Z543 76) 79),Z1785,Z3327,(R u79 (R u76 Z543 76) 79)⟩,⟨Z988,Z2183,(R Z3896 u78 78),Z988⟩,⟨Z1223,Z2606,(R Z4018 u20 20),Z1223⟩⟩,⟨⟨(R u65 Z130 65),(R Z1579 u15 15),(R u121 Z2935 121),(R (R Z4130 u107 107) u124 124)⟩,⟨(R u79 Z774 79),(R u101 Z1901 101),Z3491,(R u79 Z774 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u62 Z2341 62),(R Z3942 u78 78),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z1280 121),Z2652,Z4037,(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u79 Z1599 79),(R u57 Z3118 57),Z4150⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),Z3610,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1110 85),Z2399,(R Z3960 u78 78),(R u85 Z1110 85)⟩,⟨Z1353,(R u62 Z2767 62),Z4057,Z1353⟩⟩,⟨⟨Z466,(R Z1658 u92 92),Z3258,Z466⟩,⟨Z927,(R Z2034 u36 36),Z3694,Z927⟩,⟨(R u85 Z1167 85),Z2541,(R Z4000 u112 112),(R u85 Z1167 85)⟩,⟨(R u85 Z1481 85),Z2824,(R Z4076 u124 124),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1550 u78 78) u126 126),(R Z2911 u116 116),(R Z4117 u106 106)⟩,⟨(R u108 (R u76 Z600 76) 108),(R Z1817 u107 107),Z3375,(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3901,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1232,(R (R Z2616 u59 59) u179 179),(R (R Z4023 u20 20) u106 106),Z1232⟩⟩,⟨⟨(R u100 Z177 100),Z1584,(R u121 Z2943 121),(R Z4135 u112 112)⟩,⟨Z791,(R u37 Z1907 37),Z3501,Z791⟩,⟨(R u21 Z1081 21),(R u62 Z2345 62),(R Z3946 u78 78),(R u21 Z1081 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 (R u21 Z2710 21) 37),Z4042,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3150 121),(R Z4156 u124 124)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z3632,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),(R (R Z2429 u107 107) u112 112),Z3984,(R u21 Z1130 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2776,(R Z4062 u124 124),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z478,(R u37 (R u1 Z1678 1) 37),Z3262,Z478⟩,⟨Z954,(R u57 Z2067 57),Z3755,Z954⟩,⟨Z1190,(R (R Z2562 u58 58) u178 178),Z4004,Z1190⟩,⟨Z1503,Z2839,(R Z4083 u107 107),Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1512,Z2859,Z4088⟩,⟨(R u76 Z499 76),Z1729,(R (R (R Z3316 u112 112) u124 124) u126 126),(R u76 Z499 76)⟩,⟨Z968,(R u121 Z2109 121),Z3816,Z968⟩,⟨Z1202,(R Z2590 u116 116),Z4009,Z1202⟩⟩,⟨⟨(R u1 Z102 1),Z1558,(R u57 Z2928 57),(R Z4123 u106 106)⟩,⟨Z674,(R u37 Z1875 37),Z3424,Z674⟩,⟨(R u21 Z1050 21),Z2330,(R Z3908 u107 107),(R u21 Z1050 21)⟩,⟨(R u57 Z1251 57),(R Z2642 u116 116),(R Z4029 u20 20),(R u57 Z1251 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u79 Z1589 79),(R u121 Z3038 121),Z4141⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1913 37),Z3522,(R u79 (R u76 Z808 76) 79)⟩,⟨(R Z1102 u150 150),Z2382,(R (R Z3952 u78 78) u112 112),(R Z1102 u150 150)⟩,⟨(R Z1335 u92 92),(R u101 (R u85 Z2742 85) 101),(R Z4047 u124 124),(R Z1335 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z1648,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z4166 u124 124)⟩,⟨(R Z906 u20 20),(R u101 Z1997 101),Z3645,(R Z906 u20 20)⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3989,(R u21 Z1142 21)⟩,⟨(R Z1390 u92 92),Z2806,(R Z4069 u107 107),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 Z1516 62),(R (R Z2880 u64 64) u184 184),Z4094⟩,⟨(R (R Z533 u12 12) u15 15),(R u100 Z1754 100),Z3321,(R (R Z533 u12 12) u15 15)⟩,⟨Z972,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3854,Z972⟩,⟨Z1217,Z2594,Z4015,Z1217⟩⟩,⟨⟨(R u65 Z117 65),Z1571,(R u121 Z2932 121),(R Z4127 u107 107)⟩,⟨(R u79 Z771 79),(R u101 Z1894 101),Z3471,(R u79 Z771 79)⟩,⟨(R u85 Z1066 85),Z2336,(R Z3915 u124 124),(R u85 Z1066 85)⟩,⟨(R u121 Z1271 121),Z2646,Z4034,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z268 u5 5),(R u79 Z1596 79),(R u62 (R u57 Z3111 57) 62),Z4147⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z3560,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),Z2388,(R Z3956 u78 78),(R u85 Z1107 85)⟩,⟨Z1339,(R u62 Z2764 62),(R Z4054 u106 106),Z1339⟩⟩,⟨⟨Z455,(R Z1655 u92 92),(R (R (R Z3233 u59 59) u64 64) u191 191),Z455⟩,⟨Z923,Z2025,Z3665,Z923⟩,⟨(R u85 Z1157 85),(R u57 Z2490 57),(R Z3997 u107 107),(R u85 Z1157 85)⟩,⟨(R u21 Z1456 21),Z2814,Z4073,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1521,(R Z2907 u116 116),(R (R Z4114 u106 106) u107 107)⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1788 u36 36),Z3328,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1016,Z2188,Z3898,Z1016⟩,⟨Z1225,Z2610,(R Z4019 u20 20),Z1225⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z1580,(R u121 Z2936 121),(R Z4132 u107 107)⟩,⟨(R u79 Z775 79),(R u101 (R Z1904 u69 69) 101),Z3495,(R u79 Z775 79)⟩,⟨(R u21 Z1077 21),Z2342,(R (R Z3943 u20 20) u78 78),(R u21 Z1077 21)⟩,⟨Z1288,Z2658,(R Z4039 u106 106),Z1288⟩⟩,⟨⟨(R u79 Z331 79),Z1601,(R u57 Z3124 57),(R Z4151 u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3611,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R Z2406 u15 15),(R Z3981 u20 20),(R u85 Z1111 85)⟩,⟨Z1358,(R u62 Z2768 62),Z4058,Z1358⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1666 1) 37),Z3259,Z469⟩,⟨Z929,(R u100 Z2049 100),Z3696,Z929⟩,⟨(R u85 Z1168 85),Z2547,Z4001,(R u85 Z1168 85)⟩,⟨(R u85 Z1487 85),Z2829,Z4078,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1551 u78 78) u126 126),(R u57 Z2923 57),(R Z4118 u106 106)⟩,⟨(R (R u76 Z612 76) u92 92),(R u108 (R u100 Z1846 100) 108),Z3412,(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3902,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1235,(R (R Z2618 u59 59) u179 179),(R (R Z4024 u20 20) u107 107),Z1235⟩⟩,⟨⟨(R u76 Z181 76),(R u79 Z1585 79),(R u121 Z2944 121),(R Z4136 u112 112)⟩,⟨Z792,(R u37 Z1908 37),Z3505,Z792⟩,⟨(R u21 Z1082 21),(R u62 Z2346 62),(R Z3947 u78 78),(R u21 Z1082 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 (R u21 Z2716 21) 37),Z4043,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u62 Z3166 62),(R Z4157 u124 124)⟩,⟨Z883,(R u37 Z1974 37),Z3635,Z883⟩,⟨(R u21 Z1131 21),Z2437,Z3985,(R u21 Z1131 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2791,Z4064,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z479,(R u101 (R u65 Z1692 65) 101),Z3263,Z479⟩,⟨Z956,(R u57 Z2070 57),Z3756,Z956⟩,⟨Z1191,(R (R Z2563 u58 58) u178 178),Z4005,Z1191⟩,⟨(R u62 Z1504 62),Z2841,(R Z4084 u107 107),(R u62 Z1504 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 Z1513 62),Z2860,Z4090⟩,⟨Z512,Z1732,Z3317,Z512⟩,⟨Z969,Z2135,Z3820,Z969⟩,⟨(R Z1205 u20 20),(R Z2591 u116 116),Z4010,(R Z1205 u20 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1560,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4124 u107 107) u112 112)⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z3425,Z683⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u62 Z2332 62),(R Z3909 u112 112),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1256,(R Z2643 u116 116),(R Z4030 u20 20),Z1256⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u79 Z1591 79),(R u121 Z3040 121),Z4143⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1931 u166 166),Z3524,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1103 85),Z2383,(R Z3953 u78 78),(R u85 Z1103 85)⟩,⟨(R Z1336 u92 92),(R u101 (R u85 Z2745 85) 101),Z4049,(R Z1336 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),Z1652,Z3211,(R u1 Z414 1)⟩,⟨Z920,(R u101 Z2000 101),Z3649,Z920⟩,⟨(R u21 Z1143 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3990,(R u21 Z1143 21)⟩,⟨(R Z1391 u92 92),Z2811,(R Z4070 u112 112),(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 Z1518 62),(R (R Z2881 u64 64) u184 184),Z4096⟩,⟨(R u79 (R u76 Z539 76) 79),Z1765,Z3322,(R u79 (R u76 Z539 76) 79)⟩,⟨Z983,(R (R Z2142 u58 58) u170 170),Z3866,Z983⟩,⟨Z1219,Z2600,Z4016,Z1219⟩⟩,⟨⟨(R u65 Z126 65),(R Z1574 u15 15),(R u121 Z2933 121),(R Z4128 u107 107)⟩,⟨(R u79 Z772 79),(R u101 Z1896 101),Z3475,(R u79 Z772 79)⟩,⟨(R u85 Z1068 85),(R u62 Z2339 62),Z3917,(R u85 Z1068 85)⟩,⟨(R u121 Z1274 121),Z2648,Z4035,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z269 u5 5),Z1597,(R u62 (R u57 Z3112 57) 62),Z4148⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z3598,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),Z2390,(R Z3957 u78 78),(R u85 Z1108 85)⟩,⟨(R Z1340 u92 92),Z2765,(R Z4055 u107 107),(R Z1340 u92 92)⟩⟩,⟨⟨Z459,Z1656,(R (R (R Z3234 u59 59) u64 64) u191 191),Z459⟩,⟨Z924,Z2026,Z3668,Z924⟩,⟨(R u85 Z1159 85),Z2511,(R Z3998 u107 107),(R u85 Z1159 85)⟩,⟨(R u21 Z1458 21),Z2815,Z4074,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R Z2908 u116 116),(R (R Z4115 u106 106) u112 112)⟩,⟨(R u76 Z546 76),(R u100 Z1797 100),Z3351,(R u76 Z546 76)⟩,⟨Z1027,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3899,Z1027⟩,⟨Z1226,Z2613,(R Z4020 u20 20),Z1226⟩⟩,⟨⟨(R u76 Z175 76),(R u79 Z1582 79),(R u121 Z2938 121),(R Z4133 u112 112)⟩,⟨(R u79 Z776 79),Z1905,Z3496,(R u79 Z776 79)⟩,⟨(R u21 Z1078 21),(R u62 Z2343 62),(R Z3944 u78 78),(R u21 Z1078 21)⟩,⟨Z1305,(R (R Z2670 u20 20) u36 36),(R Z4040 u107 107),Z1305⟩⟩,⟨⟨(R u79 Z334 79),Z1606,(R u121 Z3143 121),Z4153⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z3612,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R u79 Z2424 79),(R Z3982 u20 20),(R u85 Z1112 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2770 62),Z4060,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z476,(R u37 (R u1 Z1672 1) 37),Z3260,Z476⟩,⟨Z934,(R u100 Z2050 100),Z3752,Z934⟩,⟨(R u85 Z1171 85),Z2553,Z4002,(R u85 Z1171 85)⟩,⟨Z1500,Z2830,(R Z4081 u106 106),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1553,(R u57 Z2924 57),(R Z4119 u106 106)⟩,⟨(R (R Z639 u5 5) u15 15),(R u108 (R u100 Z1853 100) 108),Z3415,(R (R Z639 u5 5) u15 15)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z2278 37),Z3903,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u57 Z1239 57),(R (R Z2620 u59 59) u179 179),(R (R Z4025 u20 20) u112 112),(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z183 100),Z1586,(R u121 Z2945 121),(R Z4137 u112 112)⟩,⟨Z793,(R u37 Z1910 37),Z3517,Z793⟩,⟨(R u21 Z1083 21),Z2347,(R Z3948 u78 78),(R u21 Z1083 21)⟩,⟨(R (R Z1313 u58 58) u154 154),(R u37 (R u21 Z2719 21) 37),Z4044,(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z400,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4161⟩,⟨Z901,(R Z1983 u167 167),Z3639,Z901⟩,⟨(R u21 Z1133 21),Z2439,Z3986,(R u21 Z1133 21)⟩,⟨Z1384,Z2792,Z4065,Z1384⟩⟩,⟨⟨(R Z480 u12 12),(R u101 (R u65 Z1698 65) 101),Z3299,(R Z480 u12 12)⟩,⟨(R Z957 u20 20),(R u57 Z2074 57),Z3773,(R Z957 u20 20)⟩,⟨Z1192,(R (R Z2565 u58 58) u178 178),Z4006,Z1192⟩,⟨(R u62 Z1507 62),Z2849,(R Z4085 u112 112),(R u62 Z1507 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1514,Z2863,Z4092⟩,⟨Z528,(R Z1735 u36 36),Z3318,Z528⟩,⟨Z970,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3823,Z970⟩,⟨Z1213,Z2592,(R Z4011 u124 124),Z1213⟩⟩,⟨⟨(R u1 Z104 1),Z1562,(R u121 Z2930 121),(R Z4125 u107 107)⟩,⟨Z684,(R u101 Z1890 101),Z3430,Z684⟩,⟨(R u85 Z1060 85),Z2333,Z3910,(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),(R Z2644 u116 116),(R (R Z4031 u20 20) u124 124),(R u121 Z1265 121)⟩⟩,⟨⟨Z258,Z1592,Z3105,Z4144⟩,⟨(R u76 Z820 76),(R u101 Z1934 101),Z3525,(R u76 Z820 76)⟩,⟨(R u85 Z1104 85),Z2385,(R Z3954 u78 78),(R u85 Z1104 85)⟩,⟨(R Z1337 u92 92),(R u101 (R u85 Z2746 85) 101),Z4050,(R Z1337 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1653 u92 92),Z3227,(R u1 Z420 1)⟩,⟨Z921,Z2011,Z3651,Z921⟩,⟨(R u21 Z1144 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3995 u106 106),(R u21 Z1144 21)⟩,⟨(R Z1392 u92 92),Z2812,Z4071,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u62 Z1519 62),(R (R Z2884 u64 64) u184 184),(R Z4098 u124 124)⟩,⟨(R u76 Z541 76),Z1782,Z3325,(R u76 Z541 76)⟩,⟨Z985,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3868,Z985⟩,⟨Z1221,Z2604,(R Z4017 u20 20),Z1221⟩⟩,⟨⟨(R u65 Z128 65),(R Z1577 u15 15),(R u121 Z2934 121),(R Z4129 u107 107)⟩,⟨(R u79 Z773 79),(R u101 Z1898 101),Z3488,(R u79 Z773 79)⟩,⟨(R u85 Z1073 85),Z2340,(R Z3941 u78 78),(R u85 Z1073 85)⟩,⟨(R u121 Z1277 121),Z2649,Z4036,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u79 Z1598 79),(R u57 Z3117 57),Z4149⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z3608,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),Z2394,(R (R Z3958 u78 78) u124 124),(R u85 Z1109 85)⟩,⟨Z1341,Z2766,(R Z4056 u112 112),Z1341⟩⟩,⟨⟨Z465,(R Z1657 u92 92),(R (R (R Z3236 u59 59) u64 64) u191 191),Z465⟩,⟨Z925,Z2031,Z3670,Z925⟩,⟨(R u85 Z1166 85),(R u121 Z2516 121),(R Z3999 u112 112),(R u85 Z1166 85)⟩,⟨(R u85 Z1475 85),Z2823,Z4075,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1537,(R Z2910 u116 116),(R Z4116 u106 106)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u100 Z1801 100),Z3372,(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1036 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3900 u20 20),(R Z1036 u92 92)⟩,⟨Z1227,(R (R Z2615 u59 59) u179 179),(R Z4021 u20 20),Z1227⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1583,(R u121 Z2941 121),(R Z4134 u112 112)⟩,⟨Z777,(R u37 Z1906 37),Z3500,Z777⟩,⟨(R u21 Z1080 21),Z2344,(R Z3945 u78 78),(R u21 Z1080 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2700,(R Z4041 u112 112),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),Z1609,(R u121 Z3144 121),Z4155⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3613,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1129,(R u79 Z2428 79),Z3983,Z1129⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2771 62),Z4061,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z477,(R u37 (R u1 Z1677 1) 37),Z3261,Z477⟩,⟨Z936,(R u100 Z2056 100),Z3753,Z936⟩,⟨Z1182,Z2560,Z4003,Z1182⟩,⟨Z1501,Z2837,(R Z4082 u106 106),Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1554,(R u57 Z2925 57),(R Z4120 u106 106)⟩,⟨(R u79 Z660 79),(R (R u100 Z1867 100) u116 116),Z3418,(R u79 Z660 79)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z2290 37),Z3905,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u57 Z1242 57),Z2640,(R Z4026 u20 20),(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1587 79),(R u121 Z2981 121),(R (R Z4138 u112 112) u124 124)⟩,⟨Z797,(R u37 Z1911 37),Z3519,Z797⟩,⟨(R u21 Z1084 21),(R u62 Z2348 62),(R (R Z3950 u78 78) u106 106),(R u21 Z1084 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),Z4045,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z404,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z4162 u124 124)⟩,⟨Z903,(R u101 Z1986 101),Z3641,Z903⟩,⟨(R u21 Z1140 21),Z2444,Z3987,(R u21 Z1140 21)⟩,⟨(R Z1388 u92 92),(R Z2803 u126 126),Z4066,(R Z1388 u92 92)⟩⟩,⟨⟨(R Z481 u12 12),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z481 u12 12)⟩,⟨(R Z959 u20 20),(R u57 Z2076 57),Z3774,(R Z959 u20 20)⟩,⟨Z1196,(R Z2588 u116 116),Z4007,Z1196⟩,⟨(R u62 Z1510 62),Z2850,(R Z4086 u112 112),(R u62 Z1510 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

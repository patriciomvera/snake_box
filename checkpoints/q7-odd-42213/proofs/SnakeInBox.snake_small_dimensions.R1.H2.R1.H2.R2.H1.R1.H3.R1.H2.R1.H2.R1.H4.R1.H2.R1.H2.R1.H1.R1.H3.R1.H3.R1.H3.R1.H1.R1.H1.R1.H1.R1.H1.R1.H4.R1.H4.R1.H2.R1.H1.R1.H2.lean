import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2710907 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (lf 11879686285) (lf 876623) (lf 1876137)) (node (node (lf 13758505101) (lf 1597475) (lf 13758505101) (lf 13758505101)) (lf 12550840499) (lf 16174948559) (lf 62129655382064)) (node (node (lf 1761431) (lf 15772074038) (lf 1761431) (lf 1761431)) (lf 9224227824150620029082) (lf 16711885015) (lf 17114816699)) (node (node (lf 10773132750418740527108) (lf 136354475212896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738289045536) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 6241787981) (lf 62129722662989)) (node (node (lf 936845489248256140) (lf 1925283) (lf 936845489248256140) (lf 936845489248256140)) (lf 9002857885867424759956) (lf 6107619411) (lf 2007251)) (node (node (lf 14564139157) (lf 138551351017536) (lf 14564139157) (lf 14564139157)) (lf 139100906021045) (lf 8255168603) (lf 9445872513899808129212)) (node (node (lf 56628540137479) (lf 16107044971) (lf 56628540137479) (lf 56628540137479)) (lf 680003) (lf 53332689952801) (lf 3211543))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 14832738445) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 15302197348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076626847213796245654) (lf 46734747664404) (lf 16980549861)) (node (node (lf 12684845197) (lf 16107044931) (lf 12684845197) (lf 12684845197)) (lf 35738356211759) (lf 12839492372788973043788) (lf 9445881521099733975230)) (node (lf 97318121808009) (lf 15369543813) (lf 1876069) (lf 3211559))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (lf 132503030833297) (lf 14966972615) (lf 110621361574202983892762670)) (node (node (lf 14295408773) (lf 126455917625396) (lf 14295408773) (lf 14295408773)) (lf 12953526441) (lf 47834259308566) (lf 2039929)) (node (node (lf 53330676293649) (lf 138552693194836) (lf 53330676293649) (lf 53330676293649)) (lf 17114341567) (lf 16980353229) (lf 141304224686305)) (node (lf 1925295) (lf 127007486173319) (lf 60480052543558) (lf 3211583)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (lf 15906218149) (lf 1695949) (lf 1117024664420122792)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 15101206733) (lf 17248952497)) (node (node (lf 12282159251) (lf 139650191573046) (lf 12282159251) (lf 12282159251)) (lf 68723570860085) (lf 16711885013) (lf 68727731888189)) (node (node (lf 95119098552453) (lf 15301697636) (lf 95119098552453) (lf 95119098552453)) (lf 106115691389105) (lf 17114603743) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 5167947789) (lf 62129722466349)) (node (node (lf 1543675923) (lf 16912449571) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 14698586323) (lf 2023603)) (node (node (lf 118759605059732) (lf 14362001475) (lf 118759605059732) (lf 118759605059732)) (lf 139101174472885) (lf 14967070875) (lf 69827243663455)) (node (node (lf 96218610196615) (lf 16912449643) (lf 96218610196615) (lf 96218610196615)) (lf 1728707) (lf 53332622835744) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 1243022085866012676) (lf 16107503728) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 101717107974313) (lf 121510330671253) (lf 16443547829)) (node (node (lf 120958896783508) (lf 16912449603) (lf 120958896783508) (lf 120958896783508)) (lf 69823216672815) (lf 139103053766869) (lf 141304359002361)) (node (lf 11879653513) (lf 125908377182341) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 9731907717) (lf 136349106503696) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 14966972559) (lf 140203773452495)) (node (node (lf 14295670933) (lf 136351522422836) (lf 14295670933) (lf 14295670933)) (lf 1531963) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 303139) (lf 126458199326806) (lf 303139) (lf 303139)) (lf 12819292335) (lf 69825498701915) (lf 141303956119745)) (node (lf 1417261) (lf 1712327) (lf 495452590436827174) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1695939) (lf 876643)) (node (node (lf 11745222791) (lf 15033720928) (lf 11745222791) (lf 11745222791)) (lf 33538661720085) (lf 132505178579089) (lf 1007667)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 68723570810925) (lf 1843417) (lf 68726725247036)) (node (node (lf 99517413499013) (lf 138553766936676) (lf 99517413499013) (lf 99517413499013)) (lf 9445602264933595545776) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 12080971828) (lf 3422740499) (lf 3422740499)) (lf 34088551858214) (lf 14698569875) (lf 1859795)) (node (node (lf 155035032051730) (lf 15301640259) (lf 155035032051730) (lf 155035032051730)) (lf 12685058221) (lf 68725987057755) (lf 69827176546398)) (node (node (lf 127005338427527) (lf 136355548954736) (lf 127005338427527) (lf 127005338427527)) (lf 55531042021381) (lf 1013431976714764496) (lf 3211553))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 7449731143) (lf 62129856897071)) (node (node (lf 14295408787) (lf 100067638165556) (lf 14295408787) (lf 14295408787)) (lf 136902151184567) (lf 9003002018649834406036) (lf 16712130775)) (node (node (lf 14966841499) (lf 117661971955796) (lf 14966841499) (lf 14966841499)) (lf 106115691405495) (lf 139103322218709) (lf 141304358969585)) (node (lf 876591) (lf 56630687883271) (lf 59380406452260) (lf 3260715))) (node (node (node (lf 1187977) (lf 1376419) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 4228341811) (lf 123709622509781) (lf 8523833435)) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (lf 9371810785588751548590) (lf 69825364451415) (lf 9482770506747171569856)) (node (lf 4094009381) (lf 14564237449) (lf 15504023721) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 1925339) (lf 1925347)) (node (node (lf 2951695233922430500872) (lf 15436374118) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988905898004) (lf 1728595) (lf 67076786634802)) (node (node (lf 14563860629) (lf 12885778496) (lf 14563860629) (lf 14563860629)) (lf 106115557187765) (lf 6376104027) (lf 139104127525053)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1153027620096901296) (lf 9371954918371161194702) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 14832738501) (lf 139104396091597)) (node (node (lf 14161191059) (lf 1597608) (lf 14161191059) (lf 14161191059)) (lf 279253416822489110) (lf 46734814781461) (lf 16980582645)) (node (node (lf 1794203) (lf 876611) (lf 1794203) (lf 1794203)) (lf 9298023808194401697964) (lf 68725987057741) (lf 572024230268092478)) (node (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (lf 15369609413) (lf 1153045214430691536) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 14027448519) (lf 69826438291503)) (node (node (lf 1220741) (lf 116560312827956) (lf 1220741) (lf 1220741)) (lf 12953526453) (lf 1761367) (lf 17114783927)) (node (node (lf 122056126677134) (lf 14227955796) (lf 122056126677134) (lf 122056126677134)) (lf 12953575607) (lf 16980386013) (lf 141304358904001)) (node (lf 1532077) (lf 13893165191) (lf 61029808365639) (lf 3309875))) (node (node (node (lf 1207006482650996740) (lf 12215148598) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3959873587) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 12282159251) (lf 123157516910646) (lf 12282159251) (lf 12282159251)) (lf 12685107355) (lf 15101272279) (lf 17114833147)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 123710025195735) (lf 3162371)) (node (lf 7315365933) (lf 745549) (lf 1892521) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (lf 15906250925) (lf 745539) (lf 2040049)) (node (node (lf 11610988677) (lf 1335363) (lf 11610988677) (lf 11610988677)) (lf 12148170899) (lf 14027448465) (lf 132507192107217)) (node (node (lf 12282159239) (lf 131953610063926) (lf 12282159239) (lf 12282159239)) (lf 1548349) (lf 15101272277) (lf 9372081034554964132026)) (node (node (lf 10773348923200854310916) (lf 138553498501216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738154827808) (lf 15101321431) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 4058562945784431820814) (lf 7315529805) (lf 62129722662957)) (node (node (lf 936845489248256136) (lf 16107044899) (lf 936845489248256136) (lf 936845489248256136)) (lf 9002839869819446395028) (lf 5839151123) (lf 2007219)) (node (node (lf 14564139145) (lf 139650862661696) (lf 14564139145) (lf 14564139145)) (lf 16980091067) (lf 4501428942933745877018) (lf 9335178535360133824700)) (node (node (lf 10846928735012479320070) (lf 16108052592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 811075) (lf 53332555735073) (lf 3227927))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 15906480269) (lf 130307497500845)) (node (node (lf 1220629) (lf 15436415078) (lf 1220629) (lf 1220629)) (lf 9076653869361651826838) (lf 414377900465750036) (lf 16980549845)) (node (node (lf 14832607387) (lf 16107724912) (lf 14832607387) (lf 14832607387)) (lf 69823350956087) (lf 123709890978005) (lf 9445881521099197104318)) (node (lf 11879653541) (lf 125908377247941) (lf 59930162520133) (lf 3227943))) (node (node (node (lf 11342520455) (lf 125353990062096) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 16040714439) (lf 140203907735783)) (node (node (lf 14295670933) (lf 12080472116) (lf 14295670933) (lf 14295670933)) (lf 16711688377) (lf 51682885550102) (lf 17249018073)) (node (node (lf 158333969637392) (lf 139652204838996) (lf 158333969637392) (lf 158333969637392)) (lf 12819325111) (lf 9298167940976811344076) (lf 141304224686273)) (node (lf 1532067) (lf 127008023044231) (lf 60480052543526) (lf 3277119)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 12684992653) (lf 1679555) (lf 1925227)) (node (node (lf 9731956871) (lf 14362001443) (lf 9731956871) (lf 9731956871)) (lf 1482805) (lf 16174948557) (lf 9445818464107209818288)) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 1777877) (lf 68727664902236)) (node (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744817) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 7315628109) (lf 68726792429645)) (node (node (lf 1812111379) (lf 16912769148) (lf 1812111379) (lf 1812111379)) (lf 34638307680279) (lf 14295916691) (lf 2056419)) (node (node (lf 972878684649324680) (lf 14362894422) (lf 972878684649324680) (lf 972878684649324680)) (lf 12953559213) (lf 9224371956933029675162) (lf 69827243663423)) (node (node (lf 100616656707719) (lf 16913358972) (lf 100616656707719) (lf 100616656707719)) (lf 1859779) (lf 53332488618016) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3277179) (lf 11208302727) (lf 11208302727)) (lf 11215908654132681342992) (lf 6376005711) (lf 1957999)) (node (node (lf 1243039678052057092) (lf 16644374648) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12416639157) (lf 134705007206549) (lf 16443416757)) (node (node (lf 120958896783500) (lf 16913031292) (lf 120958896783500) (lf 120958896783500)) (lf 11732417495893935570990) (lf 14832853205) (lf 141304359002353)) (node (lf 6789194545579406164104) (lf 1630279) (lf 59380406698052) (lf 3162411))) (node (node (node (lf 11342520453) (lf 138548129792016) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320616) (lf 16040714383) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 138550545711156) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 9076770979996205891734) (lf 8523849851)) (node (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 140200551833775) (lf 53332690001999) (lf 141303419248833)) (node (lf 3288703013) (lf 14027382921) (lf 131407143297191) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 1794255) (lf 1007723)) (node (node (lf 13892968591) (lf 15301640227) (lf 13892968591) (lf 13892968591)) (lf 32988906012708) (lf 16175079633) (lf 811091)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (lf 11658630518499585720364) (lf 16711950553) (lf 141304224653501)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231151800) (lf 14967038159) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 14832771277) (lf 110016824881924623630434348)) (node (node (lf 3025491222364862709779) (lf 12215189558) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551858198) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 155037179789339) (lf 15302418532) (lf 155037179789339) (lf 155037179789339)) (lf 139100905971885) (lf 68725718605909) (lf 69827176546366)) (node (node (lf 127005875298439) (lf 138554572243056) (lf 127005875298439) (lf 127005875298439)) (lf 11953868503918561476612) (lf 1153045214564942040) (lf 3244321))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 5302181903) (lf 69826572574799)) (node (node (lf 12147925139) (lf 105565196386356) (lf 12147925139) (lf 12147925139)) (lf 12416639145) (lf 9002984002601856041108) (lf 16712130743)) (node (node (lf 14966841495) (lf 123159530176596) (lf 14966841495) (lf 14966841495)) (lf 12953575611) (lf 15101305045) (lf 141304358969569)) (node (lf 483363) (lf 12027664488512300269574) (lf 15906676933) (lf 3309867))) (node (node (node (lf 1384585) (lf 12080021539) (lf 1384585) (lf 1384585)) (lf 3691421747) (lf 53331750412305) (lf 9372022478413690945710)) (node (node (lf 1252030384766599174) (lf 13087719478) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 4228341787) (lf 14564384981) (lf 8523833403)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 1581121) (lf 69825364418639) (lf 9482770506746634698944)) (node (lf 3020201997) (lf 1777873) (lf 1974503) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 2951695242168969052172) (lf 876579) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 103915996881045) (lf 5839167571) (lf 2023669)) (node (node (lf 12416376969) (lf 15772155968) (lf 12416376969) (lf 12416376969)) (lf 12953559227) (lf 6241869907) (lf 9445872513900345131228)) (node (node (lf 8412490009117514285188) (lf 136354877866086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 1843297) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 15906480325) (lf 139104396091565)) (node (node (lf 10403111059) (lf 14228455508) (lf 10403111059) (lf 10403111059)) (lf 7010591510958326464662) (lf 51132995510293) (lf 16712114405)) (node (node (lf 14698111123) (lf 1925187) (lf 14698111123) (lf 14698111123)) (lf 1564735) (lf 68725718556749) (lf 141304358756543)) (node (node (lf 11879653543) (lf 139654889193596) (lf 11879653543) (lf 11879653543)) (lf 13758931077) (lf 6913040483) (lf 3260709))) (node (node (node (lf 145136138895364) (lf 9664225296) (lf 145136138895364) (lf 145136138895364)) (lf 97318390276241) (lf 14966989007) (lf 69826438094895)) (node (node (lf 1482901) (lf 117659824472116) (lf 1482901) (lf 1482901)) (lf 12416622761) (lf 52232641372183) (lf 16577781975)) (node (node (lf 122058542629014) (lf 15772319828) (lf 122058542629014) (lf 122058542629014)) (lf 140200686117047) (lf 139103053717709) (lf 141304358772929)) (node (lf 1925293) (lf 15503909063) (lf 61029808365607) (lf 3178813))) (node (node (node (lf 9731940485) (lf 12885426211) (lf 9731940485) (lf 9731940485)) (lf 3691405331) (lf 12396644407632502292496) (lf 62129789829200)) (node (node (lf 14429642899) (lf 125356540198966) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 15101272279) (lf 16980599003)) (node (node (lf 29140078338053) (lf 15033262176) (lf 29140078338053) (lf 29140078338053)) (lf 35738221944865) (lf 140202833862875) (lf 3187075)) (node (lf 3984766962290204639244) (lf 876621) (lf 1974501) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 12684992677) (lf 876635) (lf 1974441)) (node (node (lf 13758472325) (lf 1597603) (lf 13758472325) (lf 13758472325)) (lf 12550856883) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 14429642887) (lf 136351656640566) (lf 14429642887) (lf 14429642887)) (lf 35738222026805) (lf 136904298930389) (lf 2072701)) (node (node (lf 10773348927598900822020) (lf 139653010145376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 106115691421873) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3244383) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 6241755205) (lf 68727060930637)) (node (node (lf 936845489248239752) (lf 16107462768) (lf 936845489248239752) (lf 936845489248239752)) (lf 9002857884217955877012) (lf 102157552558725185994768402) (lf 2056439)) (node (node (lf 101165137297544) (lf 14227767363) (lf 101165137297544) (lf 101165137297544)) (lf 106115557138605) (lf 14967087323) (lf 9445872510601273245884)) (node (node (lf 10847144907794593103878) (lf 16643981419) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1614019) (lf 53332622934096) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3162491) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 1376363) (lf 46732801122323) (lf 46732801122323)) (lf 9076653868811560468630) (lf 50583239688212) (lf 16980549813)) (node (node (lf 103364428988556) (lf 16643981379) (lf 103364428988556) (lf 103364428988556)) (lf 69823350956079) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 11342749833) (lf 117111747289221) (lf 59930162520101) (lf 3260711))) (node (node (node (lf 1122439) (lf 15771762704) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 13893165199) (lf 140203907735759)) (node (node (lf 12147925125) (lf 15772057652) (lf 12147925125) (lf 12147925125)) (lf 16711622825) (lf 9076798002144061571270) (lf 17249018041)) (node (node (lf 158336117121040) (lf 123159664394326) (lf 158336117121040) (lf 158336117121040)) (lf 140200551866551) (lf 1826911) (lf 141304224555201)) (node (lf 1925307) (lf 8486466157489704943750) (lf 56631426072614) (lf 3309887)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 15906349229) (lf 1794253) (lf 893035)) (node (node (lf 11745239183) (lf 14362632278) (lf 11745239183) (lf 11745239183)) (lf 33538661834773) (lf 14027432081) (lf 1007715)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311925) (lf 16711885013) (lf 68727664902204)) (node (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 141300197728433) (lf 14967070935) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 6241755149) (lf 68726792429613)) (node (node (lf 3422724115) (lf 17046683683) (lf 3422724115) (lf 3422724115)) (lf 30239992635415) (lf 14698602707) (lf 2056403)) (node (node (lf 118759605059720) (lf 15033172035) (lf 118759605059720) (lf 118759605059720)) (lf 139101174472877) (lf 1810525) (lf 69827243532351)) (node (node (lf 127005875314855) (lf 17046683755) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 123709890961617) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3309947) (lf 13355786375) (lf 13355786375)) (lf 11216124826914795126800) (lf 7449747535) (lf 69826572574823)) (node (node (lf 1220755) (lf 16912810108) (lf 1220755) (lf 1220755)) (lf 106115288719529) (lf 9003002018649834406084) (lf 9298276040562678857908)) (node (node (lf 120958896734348) (lf 17046683715) (lf 120958896734348) (lf 120958896734348)) (lf 11732696719620923932718) (lf 16980353243) (lf 141304359002337)) (node (lf 385069) (lf 56630687948871) (lf 59380406698020) (lf 3195179))) (node (node (node (lf 1122437) (lf 139647641436176) (lf 1122437) (lf 1122437)) (lf 8855234388183685070992) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 17114325175) (lf 69825498701911) (lf 9482770506747171700960)) (node (lf 4094042157) (lf 14027366537) (lf 9076870067985174806694) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1925327) (lf 1941739)) (node (node (lf 927837190414786694) (lf 15302156388) (lf 927837190414786694) (lf 927837190414786694)) (lf 32988906012692) (lf 15101206673) (lf 811059)) (node (node (lf 118209782145159) (lf 125357211287616) (lf 118209782145159) (lf 118209782145159)) (lf 11658900736126696767532) (lf 2040025) (lf 141304224522429)) (node (node (lf 125905692565637) (lf 15435915366) (lf 125905692565637) (lf 125905692565637)) (lf 1153027620231151792) (lf 17114587351) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 10134659219) (lf 12886278208) (lf 10134659219) (lf 10134659219)) (lf 30239925518358) (lf 1744981) (lf 1728691)) (node (node (lf 1269907) (lf 15435874371) (lf 1269907) (lf 1269907)) (lf 16980091061) (lf 53332555767885) (lf 69827176415294)) (node (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953940561512599404548) (lf 1153045214564942032) (lf 3326241))) (node (node (node (lf 13355901063) (lf 11275468816) (lf 13355901063) (lf 13355901063)) (lf 132504104607919) (lf 7449862223) (lf 69826572574767)) (node (node (lf 14295408787) (lf 12080144436) (lf 14295408787) (lf 14295408787)) (lf 16711622839) (lf 9003002017000365523092) (lf 17114783975)) (node (node (lf 14966841487) (lf 125358553464916) (lf 14966841487) (lf 14966841487)) (lf 140200686117051) (lf 139103322218701) (lf 141304358969537)) (node (lf 10994736881380318609442) (lf 12027736546106338197510) (lf 9003074083391570215076) (lf 3326251))) (node (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 62128917192781) (lf 1974385)) (node (node (lf 1252047976952643590) (lf 116560447045686) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 8254906427) (lf 136903762043093) (lf 8255135803)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (lf 35738356260913) (lf 12913153249393756520526) (lf 9482770504547611443392)) (node (lf 7315234853) (lf 972891882010476680) (lf 16175128745) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 1679437) (lf 1941613)) (node (node (lf 792713258540826760) (lf 1925155) (lf 792713258540826760) (lf 792713258540826760)) (lf 6936804533563976614036) (lf 6107603027) (lf 2056437)) (node (node (lf 12416360585) (lf 131954281152576) (lf 12416360585) (lf 12416360585)) (lf 139101174472891) (lf 8255152219) (lf 9445872513900345131196)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 565315) (lf 53332690051153) (lf 3326229))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 13758931085) (lf 132507057627309)) (node (node (lf 12013723795) (lf 14362673238) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651925158) (lf 50583239802948) (lf 16712114389)) (node (node (lf 10403094669) (lf 1597547) (lf 10403094669) (lf 10403094669)) (lf 35738356244535) (lf 12839366271999406669900) (lf 9445881521099734106334)) (node (lf 12416524455) (lf 15369674949) (lf 106993846205060452603936802) (lf 3309861))) (node (node (node (lf 9731907719) (lf 13087408144) (lf 9731907719) (lf 9731907719)) (lf 106114751766673) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 1745045) (lf 123157382692916) (lf 1745045) (lf 1745045)) (lf 136901614280873) (lf 51682885648454) (lf 16577781943)) (node (node (lf 122058542629006) (lf 131955623329876) (lf 122058542629006) (lf 122058542629006)) (lf 12953575599) (lf 14832804045) (lf 141304224751841)) (node (lf 1433763) (lf 14430036103) (lf 56631493189671) (lf 3277117))) (node (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (lf 92484965266054652776169490) (lf 12396716465226540220432) (lf 62129789829168)) (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 12819325083) (lf 16711885015) (lf 16980598971)) (node (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 35738289143856) (lf 15101321435) (lf 3195139)) (node (lf 11879686309) (lf 647235) (lf 16175112361) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (lf 11611185293) (lf 12175328519692063703106) (lf 2039977)) (node (node (lf 918828891648401540) (lf 14227767331) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388627) (lf 132505178595473) (lf 16175194289)) (node (node (lf 14429905047) (lf 138550679928886) (lf 14429905047) (lf 14429905047)) (lf 68723839311931) (lf 15101272277) (lf 68727732019293)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744829) (lf 15101321423) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3293535) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 7315497029) (lf 68727060930605)) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (lf 9002857885867424645268) (lf 14430150867) (lf 2023635)) (node (node (lf 118757323341960) (lf 14228676692) (lf 118757323341960) (lf 118757323341960)) (lf 12953559221) (lf 14832853147) (lf 2089087)) (node (node (lf 100617059377319) (lf 16644923512) (lf 100617059377319) (lf 100617059377319)) (lf 1630403) (lf 53332622934048) (lf 3293463))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 62125695672337) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 46732801122309) (lf 1925288) (lf 46732801122309) (lf 46732801122309)) (lf 106115288719541) (lf 121510330785941) (lf 16443547861)) (node (node (lf 120956615032972) (lf 16644595832) (lf 120956615032972) (lf 120956615032972)) (lf 69823216705591) (lf 15101305051) (lf 9408965512754617893054)) (node (lf 12416589993) (lf 125907840311429) (lf 55531981545509) (lf 3309863))) (node (node (node (lf 9731907717) (lf 131951059927056) (lf 9731907717) (lf 9731907717)) (lf 132503030800529) (lf 16040845519) (lf 140203907735727)) (node (node (lf 14295408773) (lf 131953475846196) (lf 14295408773) (lf 14295408773)) (lf 9150449853405433594024) (lf 8191327264458147414166) (lf 9445854497302812229816)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 53332690034775) (lf 141303956250849)) (node (lf 1053944579064430754) (lf 14027382981) (lf 60480052314150) (lf 3326271)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 1925325) (lf 909419)) (node (node (lf 13892722831) (lf 15033172003) (lf 13892722831) (lf 13892722831)) (lf 29140480991253) (lf 132506252353741) (lf 1007699)) (node (node (lf 12282159239) (lf 116561118134336) (lf 12282159239) (lf 12282159239)) (lf 68723839311917) (lf 16711950553) (lf 68727664771132)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 869299194305118384) (lf 17114587355) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 3984911095072614285324) (lf 68726792233005)) (node (node (lf 5570207763) (lf 17046986878) (lf 5570207763) (lf 5570207763)) (lf 34638307581975) (lf 14430134419) (lf 2056371)) (node (node (lf 118759605043336) (lf 15033983072) (lf 118759605043336) (lf 118759605043336)) (lf 16980123837) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 127005875364007) (lf 17047576702) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 9445746397716005191888) (lf 3178785))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 6375989319) (lf 62129856897103)) (node (node (lf 12147925139) (lf 17047027838) (lf 12147925139) (lf 12147925139)) (lf 12953526455) (lf 8117540287063797563540) (lf 17114800375)) (node (node (lf 10403111055) (lf 17047249022) (lf 10403111055) (lf 10403111055)) (lf 11732696719070832541742) (lf 123709890928845) (lf 141304359002305)) (node (lf 385059) (lf 56630151012359) (lf 55531914428452) (lf 3244331))) (node (node (node (lf 11342585993) (lf 1376291) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320592) (lf 1712209) (lf 140203773255855)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 8254890043) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 811043) (lf 131955757547606) (lf 811043) (lf 811043)) (lf 17114325167) (lf 69825498701903) (lf 9482770506747171700928)) (node (lf 7315267629) (lf 1777861) (lf 1892581) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 1794243) (lf 1958123)) (node (node (lf 1187857) (lf 15435874339) (lf 1187857) (lf 1187857)) (lf 29140413874196) (lf 16174948497) (lf 679987)) (node (node (lf 12416376981) (lf 126456722931776) (lf 12416376981) (lf 12416376981)) (lf 11658900734477227950124) (lf 1794139) (lf 139104664395965)) (node (node (lf 125906229436549) (lf 15772467302) (lf 125906229436549) (lf 125906229436549)) (lf 1153027620231119024) (lf 17114587343) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 14027432077) (lf 139104396091621)) (node (node (lf 10403094675) (lf 1376323) (lf 10403094675) (lf 10403094675)) (lf 34088551759894) (lf 51132995624981) (lf 9224480056518695862450)) (node (node (lf 1532059) (lf 15436636262) (lf 1532059) (lf 1532059)) (lf 16980091053) (lf 68725987057749) (lf 69826371108926)) (node (node (lf 11342766245) (lf 138555109113976) (lf 11342766245) (lf 11342766245)) (lf 14295867589) (lf 1153045214564909264) (lf 3178789))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 7449731087) (lf 69826438291535)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 9003002018649834291348) (lf 17114783959)) (node (node (lf 104463940632718) (lf 126458065109076) (lf 104463940632718) (lf 104463940632718)) (lf 106115691372719) (lf 15101305037) (lf 141304358904033)) (node (lf 1433773) (lf 14430101703) (lf 1892455) (lf 3211569))) (node (node (node (lf 1206988890464952324) (lf 12214255651) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 3557187603) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 1237139) (lf 117659958689846) (lf 1237139) (lf 1237139)) (lf 12819341499) (lf 14564384981) (lf 114248139091603012690067514)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 35738356260897) (lf 12913288357932669026382) (lf 9482761497348356702400)) (node (lf 4094009357) (lf 647245) (lf 2040039) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 5436448837) (lf 68727060930661)) (node (node (lf 936828446616682632) (lf 1335403) (lf 936828446616682632) (lf 936828446616682632)) (lf 9002857885867424759972) (lf 5704933395) (lf 2007267)) (node (node (lf 14563844233) (lf 136352327729216) (lf 14563844233) (lf 14563844233)) (lf 12685107381) (lf 6376087635) (lf 9445872513900345000124)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 581699) (lf 53332690051105) (lf 3162391))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 15906611405) (lf 139104127590605)) (node (node (lf 12013756563) (lf 15033761888) (lf 12013756563) (lf 12013756563)) (lf 9076653869361651925142) (lf 50583239802900) (lf 16712114357)) (node (node (lf 12684845205) (lf 1925315) (lf 12684845205) (lf 12684845205)) (lf 69823350956091) (lf 12839492374438441861196) (lf 9445881521099734106302)) (node (lf 101716705222821) (lf 14295801989) (lf 8634112179769926238370) (lf 3326245))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 14027448463) (lf 110621361578709332567638062)) (node (node (lf 12147925125) (lf 125356405981236) (lf 12147925125) (lf 12147925125)) (lf 16711622837) (lf 51682885648406) (lf 16577650871)) (node (node (lf 122058542596238) (lf 136353669906516) (lf 122058542596238) (lf 122058542596238)) (lf 140200686117039) (lf 16980353237) (lf 141304224751809)) (node (lf 1532079) (lf 118211393151111) (lf 61029808136231) (lf 3326269))) (node (node (node (lf 11611021453) (lf 548899) (lf 11611021453) (lf 11611021453)) (lf 12282405043) (lf 15101206735) (lf 62129789599792)) (node (node (lf 1499287) (lf 12214689846) (lf 1499287) (lf 1499287)) (lf 12550824091) (lf 1777879) (lf 17114816731)) (node (node (lf 55528894275589) (lf 131956428636256) (lf 55528894275589) (lf 55528894275589)) (lf 35738289143840) (lf 123710025162959) (lf 3227907)) (node (lf 12685025453) (lf 745551) (lf 2040037) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x137237bc6130ded 0xb0a4dec3cd0ad6 0xa9a15dc2bb0d52 0xcc414ec29d0d46) (w 0xafa161c0e50322 0x63414e49bf84fe 0x1bac39a49c181ca 0x271624d84de9387)) (q (w 0x271e385868f0979 0xd561aa835f03cd 0x21a4e4c68f0e69 0x1a7439049cb887a) (w 0xb6415047218e4a 0x13924e6c3270e4b 0xb124e7c6d70b22 0x79c1b5873f0462))) (q (q (w 0x27463908323066e 0x1de43bd87b70305 0x8dc04a49d3801e 0x275e326873293ab) (w 0x276635386ad0e79 0x1cd44edc6910565 0x161c2be841a93bb 0x278634b84de93bf)) (q (w 0x133e26b86a1099d 0x1c6c26bc6ad09a1 0x9cc15949e38d86 0x279e37c871a93cb) (w 0x13a24f4c49b097d 0x27b608089eb8dae 0x27be09a80d30289 0x27c607b80fd003d)))) (q (q (q (w 0x139e27386a709d9 0x134a4f9c57f07ae 0x27de07589f5877e 0x22d23e2c83d0f89) (w 0x17824fcc91f05ca 0x279a4fdc4dd0d26 0x1c6a4f3c6b90e92 0xb6445a49fd8d4a)) (q (w 0xd740f349ff85b6 0x16ec2f0435386a6 0x1454285895e86bb 0x145428889809403) (w 0x281628588d89407 0x281e37c874f0e3d 0x1372504c0e309a1 0xb8c4fc4a0b8936))) (q (q (w 0x1d543a48920941b 0x26ec3af89228eab 0x212440047558eaa 0x283417088ca941f) (w 0xd840ab49f993f2 0x284637c871e941b 0x284e19486c5140d 0x162450ac75b0b65)) (q (w 0x286630388e8942f 0xb7c4654a1b9162 0xccc38f4a1d85b6 0x79a50fc74d0df2) (w 0x142c4a94a2186de 0x13fc4b24a238a22 0xf7402c4a258a22 0x26e43a7891e944f))))) (q (q (q (q (w 0x24223aac755136e 0xaea514c36106b2 0xdb415f4a2b86da 0x180448a4a2d8db2) (w 0xb4c4774a2f916a 0xb844594a31916a 0xafa518ca31059e 0xf6c2754a338dbe)) (q (w 0x28de3758730946b 0x1b9a51cc273052d 0x160c2744a3b8d72 0x28fe3478730947b) (w 0xedc2664a4189ba 0x291624d84c09487 0x2612523c5111225 0x1bac3994a498a22))) (q (q (w 0x22c417288e89497 0x1be438e4a4d943a 0x16541ee84ec949f 0x1b2c50444ed8dae) (w 0x63c4c581e694a3 0x139a529c171030e 0xd0c39a4a5587ba 0x295252cc6eb14af)) (q (w 0x1d345084a5b8b02 0x297e3d080f294bb 0x492530c6a90541 0x9640f34a6381b6) (w 0x87c10d82b094cb 0x87e1db84ce8437 0x16e2533c2650731 0x18743914a698926)))) (q (q (q (w 0x1e1c3d34a6b8a5a 0x1e9e0ce82b08f0f 0x29b635c86c312bd 0x27fc46982e11161) (w 0x29c6326867e94df 0x101c3e98829100d 0x6ac1604a7383aa 0x29de14182a094eb)) (q (w 0x115c5204a7981ae 0xf7400f445788a6 0x29ee0c3829c9483 0x1f5253ec361072d) (w 0x49a3eac1d50f16 0x1a842754a7f81ba 0x2a0e36c82be9503 0xd64542c1ab0575))) (q (q (w 0x2a261b0815e950f 0xca40c383550721 0x2a3614382be9517 0x2a3e19a86c50e3d) (w 0x27b2548c6fd03cd 0xb6c46d49ed8b2a 0x210c3d14a93917a 0x36c06e88d88f47)) (q (w 0x2a5e3268736952b 0x2a6645882d311a1 0x2a6416d82cb1165 0x1ea63c587a89533) (w 0x7a54dc1fd03cd 0x23fa4a3c8a7128e 0x241254ec8c505a6 0x1c7a172c2d305ca)))))) (q (q (q (q (q (w 0x2a862758a9f8d42 0x2a8e2b086390e41 0x302552c3dd09d5 0x2aa61438aa7826a) (w 0xaea555c3350541 0xd940f34aad834e 0x2abe1ac82be86cb 0x4b2520c3a71481)) (q (w 0x1ad42754ab181da 0x2ad62bc8a549567 0x139a55bca95024d 0x2aee1ee8ab98b06) (w 0xb0255ec6f10e69 0x229255fc6a70d6a 0x1b641604ac18c0a 0x2b1634b84c09587))) (q (q (w 0x16da3e9c7d303a9 0x15645474ac78b12 0x2744351871a9593 0x12c409d852a93a3) (w 0x16ec32685e08277 0x2b2e13283968963 0x27c2544c5891511 0x2b36080888d1256)) (q (w 0x27c6493888913e1 0x5d443c86df0581 0x1b145554acf82e6 0x3e400f4aab84fe) (w 0x2b464a789090206 0x1c42569c32f0731 0x157410f4ad58c3e 0x2b66038812695af)))) (q (q (q (w 0x295a56dc6eb0e1d 0xd0c1584add8aca 0x2b8606c812e95bf 0x1f2a571c13d0139) (w 0x32c0ea8795108e 0x101c507883895cb 0x1cf2574c65d15cf 0x210c3bf4aeb8df2)) (q (w 0x2bbe00787cf15db 0xc86190833303cd 0x101c0078aed1005 0x2bc6139829295db) (w 0x1732579c8431005 0x15b426e4af58d1a 0x4e42a6852a95ef 0x2bee34a82b095f3))) (q (q (w 0x79a57ec2730561 0x534191c323066e 0x56417e837095ff 0x1e2c3c44b0182be) (w 0x1e2e14180c08f13 0x2c0e25e86930b95 0xa841b1820503cd 0x2c1613f89bf0546)) (q (w 0x2aaa53bc0d314ed 0x1ba439a4b0781a6 0xa140f34b098676 0x2c360728aaa9617) (w 0x1c2a055c0ab0261 0xd0c57e4b0f8dd6 0x2c4e0bc82969623 0x79a58ac36d0e7d))))) (q (q (q (q (w 0xc341c14b178e02 0xe5c19583529633 0x11e42d44b1b8732 0x1e043bf800e963b) (w 0x1e0609b815a8eff 0x210258fc3030e1d 0x109c3854b218faa 0x2c9611d83809647)) (q (w 0x52a593c27f053d 0x2bbc0ea4b29826e 0x2cae348829495df 0x1c2a3e7c7cf03a9) (w 0x172a596c4bf0d1e 0x200c2034b2f8d1a 0x2cc618c81e69007 0xc7e198831f03cd))) (q (q (w 0xcc625e868f0e1d 0x1bfc2c781390a55 0x2cd610282a09667 0x295a05fc0bf0511) (w 0x1ec0a642898d22 0x2ce609b8300966f 0x12f259dc6910e69 0x1de40074b3d8a6a)) (q (w 0x4d40ad47798ef6 0x2cfe181838e8ef7 0x15b45054b418476 0x2c5e30d8b169687) (w 0x1cfa5a2c2850601 0x1d7c45a4b478df2 0x2d2e30f870a9693 0x5225a6c36d0e8d)))) (q (q (q (w 0x96c0524b4f826a 0x1fc0504b5180fe 0xa54348870e96a7 0x2d5e1e484ce96ab) (w 0x2d6645e856d119d 0x27a553c0d5154d 0x3b40924b5b80ce 0x2d7e2af84d096bb)) (q (w 0x4b25b0c1390291 0x30c25f4b6380e2 0x2d9e25384e896cb 0x2da631383110e19) (w 0x283e2038a0f1045 0xce25adc07b16b5 0x51c0ff82f985f2 0x2db6117809496d7))) (q (q (w 0x13825b7c073025d 0xc945984b7181da 0x2dce2c185b09663 0x2dd616a80ff057d) (w 0x1ce62f0868d0e71 0x1c7435781fd053d 0x24c0ae4b778406 0x2dee04680a296f3)) (q (w 0x1b9a5bec64d0e61 0x5325bfc6bd0a0a 0x19ac0f34b8180fe 0x12b42bc84e49707) (w 0x43425784ea970b 0x7f414e4b878dbe 0x26ac5984b898732 0x30c1504b8b8652))))))) (q (q (q (q (q (q (w 0xc6c19581e6971b 0x2e462c48740971f 0x1fb25c9c5bb0bc5 0x66c14f47ed9092) (w 0xb020ecc1d90502 0xa725cac05500ae 0x19645394b9782f2 0x1a4c2f24b998cae)) (q (w 0x2e7611681b49737 0x2e725cfc04b0259 0x13ac16082bf172a 0xb41514b95820e) (w 0xe5a5cec0df025e 0xd5c5c74ba184aa 0x17825d1c3970732 0x12242dc4ba58d1a))) (q (q (w 0x277a5d4c555174f 0x17524efc8d711ca 0x97c1a94bab8536 0x16da5d6c3930732) (w 0x41c5674baf8b06 0x2b825cacb95159f 0x187c3864bb180da 0x2ed61e585ec9767)) (q (w 0x2ede096802b0251 0xa725dcc52d099d 0x8941cb4bbb81b6 0xd5c12f81e6977b) (w 0x2efe1c9839906a2 0x13820d7c1af0579 0x156438f4b9b9736 0x1b641ad82bc9783)))) (q (q (q (w 0x2d9e2788b669787 0x26aa5e2c6370e39 0x19344ab4bc78e3a 0x89c54d4bc992ba) (w 0xa8415382811537 0x2440af42a78732 0x2f3607184d29797 0x1a7e34f86b30545)) (q (w 0x2f3e36584a71799 0xd541cb822b0e7d 0x2f4e21a85b897a3 0xaf23c4c789001d) (w 0xb025eac357177a 0x2340af4bd78366 0xd961b5836497b3 0x2f6e36481970545))) (q (q (w 0xb025eec2310579 0x2f7e13f89bf045a 0x27aa59acb350545 0xcec15d4be18b02) (w 0x2f9639b8be3833a 0x2e5a5f3c64d0cf9 0x192c3a34b978606 0x8bc0af4be98676)) (q (w 0xaea117c3690576 0x16ec2f24beb844a 0x2c165ef8b0497db 0x2f7e1ad86d9137d) (w 0x1cfa236c08f08d9 0xef40cd4bef962e 0xe5a5f8c2a309a6 0xaa45674bf386a6))))) (q (q (q (q (w 0x2fde2a884d097eb 0x2fe6196831d03cd 0x2fee5fc822b168d 0x2fae1ab8beb072d) (w 0xaea5fec02f09a5 0x3fc0944bff86b2 0x1d043338b169803 0x2bcc3f74c038e8a)) (q (w 0x1894579c3b5080e 0x3fc5164c058c3e 0x97c1cc4c0784fe 0xd9c3a04c09864a) (w 0x1c72605cb1703ce 0xa8415386af0c2a 0x1d12153c3290726 0x66a3a1c7430d4a))) (q (q (w 0x27523a2c033040e 0xd44e549d588d6 0x2db60278b6c9397 0x1c0a3a2c1710e89) (w 0x185c33947038c36 0xf961d383e48ce7 0x16fa338c6170ce1 0xea425943ab8756)) (q (w 0x16fe27c89f28967 0x191a0dac1730369 0x185432446478c2a 0x66e0b8819a8c93) (w 0x2fa0ccc1710331 0xb1c5ef40bf85fe 0x27ce1658c0685ff 0x2a6a5e7c4f7179d)))) (q (q (q (w 0x36c4e64a9b82e2 0x18d63068634939b 0x18c2319c60d0c65 0x5ac0d146318c1a) (w 0x6960b581a48347 0x129213ec16d04f9 0xe741da44a58742 0xf4e1cf83d2876b)) (q (w 0x6021eac39f07a9 0x183c32f418182d2 0xece1ce83b28cbf 0x1972330c60f0cc1) (w 0x18442de465d8c1e 0x60e0b481828b7b 0x287a0c2c1690309 0x13e452d4a1f8d8a))) (q (q (w 0x2a1e0878a8694b7 0x2b42276c11109d9 0x1b4c5ba4ad1915e 0x2f363658bcc96eb) (w 0x7625bbc33316ed 0x15cc22b41d983c6 0xe361c68bfa88af 0x2e625efc60d1809)) (q (w 0x5c45454b998c1e 0x2e561548b949517 0x274a4e8c6f913a1 0x1e1400749d382d2) (w 0x1df63be800e8f0b 0x752007c783001d 0x1f340ea47838f96 0x7563e881d48f97)))))) (q (q (q (q (q (w 0x101a13ec7d904f9 0x200420347cd8ffe 0x1f6640284068fa3 0x101a3ffc807080d) (w 0x205425244079012 0x129640984a49003 0x16f2402c8310b79 0x20b42de4807905e)) (q (w 0x202642586f68b7b 0x1bda409c84f0ded 0x211437b4815909a 0x1e7e423879e8def) (w 0x1e0a410c8471041 0x211c3e64783908e 0x129642384a48f9b 0x1bda2dec8470b79))) (q (q (w 0x21243be46f7908e 0x1f2e42487ca8efb 0x1e5a3e8c8490fa1 0x210c3dc47979086) (w 0x1f0e42187c28f73 0x1fe23f7c8430fdd 0x20f43dd47f99086 0x20b641e883a8f77)) (q (w 0x3a3f8c83d0fe1 0x20f40ea400f907a 0x1f6641e87d883ab 0x1eaa3cdc8290f35) (w 0x20a43f947ab9052 0x1fee41487fa8fe7 0x2072407c829101d 0x20a4413481d9052)))) (q (q (q (w 0x1e164148784904f 0x1f9a3ffc8290ffd 0x1fa43df47e78fd2 0x1eb63f487ac8f7f) (w 0x1e723e4c7e90f91 0x1fa43ef479d8fd2 0x1ed63f487b48fbf 0x7a3f4c93f003d)) (q (w 0xea400f44118822 0xe961d2801e8753 0x7a414c881003d 0xe6c00f482f927a) (w 0xe9e1d3801e8737 0x7a205c40b003d 0x22e400f4417882e 0x20ee499801e9063))) (q (q (w 0x7a41ec927003d 0x252c00f4843921a 0x211e4a7801e908b 0x7a424c943003d) (w 0x23cc00f484b9256 0x213e49b801e909b 0x7a440c92f003d 0x217400f48b991ae)) (q (w 0x7600e841a803f 0x106a42ec8850835 0x6420d4015802a 0x106e450885c8033) (w 0xeaa3f4c8a10fd1 0x5d405f417782ee 0xeae0b38828817f 0xe6a414c89f105d))))) (q (q (q (q (w 0xb34543439b9106 0x20160b78804905f 0x16f2403c16f100d 0x21c441845bd82de) (w 0x20ee44a883a9063 0x210a41ec8891079 0x22ac422484390fa 0x211e4578846908b)) (q (w 0x212a424c8a51091 0x21e4426484b911a 0x213e44c884e909b 0x22e242ec8911101) (w 0x214c00f488190ea 0x214e3628b76803f 0x2f7a1c6c3850719 0xb5c5454885873a))) (q (q (w 0x235e36f8b949173 0x1752479c6d913a1 0x1ac4486c7110c3a 0x1b1c26784d30a5a) (w 0x12ac1df83a8924f 0x1b0c2a884d1099e 0x9dc13a8aee9257 0x6400e8946925f)) (q (w 0xe92499c9a7002a 0x6249bc10301f2 0x2e4a49ec57b0b0a 0x1c7a49fc64d17ca) (w 0x1ab44a1c647041a 0x1b0c26884cf0876 0xa524a5c55113c6 0xd94541494f84e6)))) (q (q (q (w 0x3440708830934f 0x239c32688e093a3 0x2a1e124838093c7 0xea2545c18d0545) (w 0x1c6a5bbcabf0356 0x12142d749439286 0x12ac1d24b958b0a 0x20c25efc4cf14a2)) (q (w 0x22025f2c10301f2 0xe5a5fdc10301f2 0xd7e5fc838d06be 0xe4a1c6c357072d) (w 0x8cc04e435f86be 0xdc14f4c05844e 0x7660ec8281006f 0x532603c7eb0765))) (q (q (w 0x1c2a3a2c29d0e8a 0x2bb2606c5cd0d1a 0x191a576c49f093a 0x2b1414a4c0f8412) (w 0x1c7c1018a90958b 0x1be43a04a918e42 0xa040ec82a09823 0x97412981e683b3)) (q (w 0x304e19d838e84bb 0x101a55ec5691579 0x19ea60ac47108ea 0x1ab42754c178c42) (w 0x16ac53586809833 0x306e1408b3894d7 0x3076306860f0cf9 0x1bec2c684ad15f1)))))))) (q (q (q (q (q (q (q (w 0x12bc08580c095f3 0x34c09a8283183f 0x1ffc41a86349843 0x309613d82b29847) (w 0x9fc1638113155d 0x30c2604aaf8dbe 0x30a629784bc984f 0x30ae36b85951821)) (q (w 0x191a616c6d71821 0x170c34c4c2f887e 0xc5c0ea87dc9863 0x16541b08c2c9867) (w 0x13cc2684c2d8e9e 0x277261bc0e9186b 0x1394275856501da 0x30e621f871e93bb))) (q (q (w 0x210a521c55b1485 0x30ee00a8019003a 0x29261ec6910561 0x304261fc07b00d2) (w 0x14b425f4c418e9e 0xe52622c7231887 0xb1c1c74c4786c2 0x5424180a49893)) (q (w 0x272625c07b00d2 0xafa626c08b00fe 0xd646244c4f858e 0x314623a85aa9893) (w 0x5a40b785cd1125 0x315622a867a98a7 0x172a62bc11114a9 0x24c44a48c598c3e)))) (q (q (q (w 0x26a262dc39d0746 0x317630686130e1a 0xc4a62fc6eb1765 0xbbc3c183138fb6) (w 0x187c29b8c0c8fb7 0x318e3768c1498c3 0x1f8a632c7cd0625 0x319e175834d03aa)) (q (w 0x1c4438586130fb5 0x31a6309870a8fb7 0x1a62635c1111549 0x164c2734c6d84f2) (w 0x31c6377870e98df 0x30fa4fbc6cb13ed 0x85c3994497892e 0xe7425e4c73842a))) (q (q (w 0x85c39b4c758742 0x20cc3194c77842a 0x31ca63cc60d0f9a 0x30f610a8213187a) (w 0x202a623c759188d 0xf6c2724c7b8f9a 0xb1c1504c7d8db6 0x13cc2744c7f84fe)) (q (w 0x1d2c5754c81894e 0x32161b68c109907 0xc82643c6110b99 0x32260b986170462) (w 0x322e10a8213056d 0x1a62634c60d18d1 0x7b43884c8d8b76 0x2c0e1d78b02991f))))) (q (q (q (q (w 0xc1c6384c918c56 0x325602185e49927 0x2bb264bc5bb0b99 0x31d425f84c5075e) (w 0x113c22a85e095db 0x32560208c949933 0x172a64dc41f0765 0xca45934c9d8b76)) (q (w 0x240a64fc2c70d8a 0x328648388ef0ec6 0x328e212842b0ba1 0x12dc28d80af0949) (w 0x30d62538c34894b 0x3296309860f0e61 0x329e19f86f30e69 0x26a448c8a131359))) (q (q (w 0x1d2c3a7891c9953 0x248c3b189b49957 0x1d644dd4cab9956 0x32ae65589b31242) (w 0x1d0a656c42b0b95 0x1b2c4b04caf8cc6 0x32ce2dd8c949963 0x1c32643c60d190d)) (q (w 0x30da65ac62d03da 0x1a6261bc6cb094e 0x32e63838cb78b8a 0x313a65dcb2f0e19) (w 0xec1d24c4f84fe 0x7400c883a8077 0x109c2034cbd802a 0x323e0f78c8e997f)))) (q (q (q (w 0x28d2660c6630e8d 0x32c2661c4a709e6 0x1b7c6274cb18d8a 0xca44558b8a998b) (w 0x331e07484d49717 0xb1201dc1710075 0x15942734cc98226 0x30ee48d8c3a9997)) (q (w 0x172a665c3cb1995 0x1cca666c60d0c22 0x32044924ccf8de6 0xccc31d8a4e99a3) (w 0x121c0504cd38d8a 0x1d2c5084cd5811e 0xb1266bc6c51423 0x741d34cd9833a))) (q (q (w 0x107c21189c699b7 0x300c12f8394938f 0x18c266ec75906c2 0x197266fc7ff106a) (w 0xc3c577465d9082 0x334e3a58cd299c3 0x7400a80191095 0xd641c84ce392da)) (q (w 0x2cd45f84ce5858e 0x27dc365828301ae 0xf7408a84ea81af 0x329c5394bf18dbe) (w 0x15842a6893299cf 0xa2614482b299d3 0x33ae3ac83551805 0x97c12a835517dd)))))) (q (q (q (q (q (w 0x3a463f4bef8eb2 0x31f263fc6cb064e 0x76263ec4f3094e 0x1bf438e42fb85f6) (w 0x15bc2b487fe99db 0x15bc2b4880299df 0x30a624e8c2899e3 0x293a679c5951299)) (q (w 0x14dc2d34cf58e92 0x33e623b85aa99ef 0x33ee12f825503cd 0x33f630d873d135d) (w 0x33fe0ba8171053d 0xa8a67ec61719f9 0xc9c14e4d018d5e 0x34161938cfe9a07))) (q (q (w 0x336e1eb83dd19b5 0x268c00e80191091 0x342625389f69a0f 0xe0a685c6ed0e15) (w 0x164c2724d0d861e 0xd0c1444d0f87ae 0x5de30c81768513 0x53201bc0370541)) (q (w 0x8d43384d118ac2 0x30e661c8cf49a27 0x1a41dd848d07e9 0x345e37589d69a2b) (w 0x28268cc4af0751 0x1cfa68dc257011a 0x6ba68ec66706de 0xc7c15041af86d2)))) (q (q (q (w 0x22c04e4d1f81d2 0x230416488fa9a43 0x67c590865e9a47 0x349663a89249643) (w 0x16a2693c5950e8d 0x1141e94c999932 0xed43f988349a53 0x18143bb4d2b8c62)) (q (w 0xd040cf82b09a5b 0x34c60d082b49a5f 0x34ce22684490bc1 0x90c1c14c999932) (w 0xf3c0d085e49a6b 0x34e630288b49a6f 0x1b9a69dc30d0e19 0xa8269ec6d10a02))) (q (q (w 0x1e940794d3f8652 0x3b415d4d41801e 0x351606d82a09a87 0x161c6a3c47f0b6d) (w 0x352e3268a369a93 0x28ea6a6c6710e7d 0x1c40974a3b8eba 0x354630f867c9a9f)) (q (w 0x33c6a9c0651061 0x354a6aac129025a 0x2f94094812d019a 0x37c0974d579762) (w 0xc945c44d5980da 0xa9a5c4c75b06aa 0x1b645a342a78d8a 0x3dc07e88309ab7))))) (q (q (q (q (w 0x357e3b0871a9abb 0x1372259c4b30d6d 0x15442674d618aca 0x359631b871a9ac7) (w 0xd7e1ad86d906bd 0xc745fc8cfb0719 0x4d44184bbf977e 0x2f5e36e8bd69acf)) (q (w 0x2fba6b4c61f1975 0x28f25f7c6d50cc6 0x35a251ec4fb0202 0xc3456a4d69861a) (w 0x35b608384e89ad7 0x6d21afc74f06bd 0x35be02b82310bd6 0x2efa6b8c74f168d))) (q (q (w 0x19c0974bbf8ec6 0x35d604681569ae7 0x1d7e35c875f0dcd 0x35de04180d90299) (w 0x35e60838abf09d5 0x2e3a6bdc4790d01 0xea25e8c32b17a2 0x11e42d54d7d80ca)) (q (w 0x360614188309aff 0x20c26c1c6cf119d 0x3dc07e8d8580ce 0x362607e812c9b0f) (w 0x3dc4184d8b80ba 0x363e2b28c569b1b 0x364660483550725 0x4ba6c9c6c90541)))) (q (q (q (w 0x29f26cac1290092 0x1fac1da4d978eb2 0x27543a34d998ef2 0x1b2c1504d9b8d5e) (w 0x367e195838e9b3b 0x368606680d91061 0x4926d1c36f0e81 0x2f726d2c0d900ce)) (q (w 0x14c0da4bdd846a 0xcbc2af8a069b4f 0x36ae32987309b53 0xe4c3a1822b171d) (w 0x2c5a6d6cb1b06c2 0xd943a1874117ba 0x36be5578b5897bb 0x36c628183bd0999))) (q (q (w 0x57a6d9c2250369 0x92433f4db5809e 0xc3c64783829b6f 0x36ee24985b69b73) (w 0x5b41584dbd89f2 0xb5c5334dbf82d6 0x2534375894894cf 0x37062d9875b0eca)) (q (w 0x370e266803909a1 0x31d2570c06b15c1 0x181c45b4dc58a6e 0x372605b839a9b8f) (w 0xe7c57b8da31299 0x37144924da38742 0x373613986989b97 0x1d0a6e7c3a30742))))))) (q (q (q (q (q (q (w 0x8dc0af4dd18cce 0x3846e44dd38e86 0xe741d084c09b93 0x375e17088b69bab) (w 0x192c33185e11269 0x1a64375894d0e7a 0xe841cf8c5b1282 0x1a626ecc7050746)) (q (w 0x37061d183a11b82 0x133a6edc5110b65 0x13426eec0e7077e 0x7544044ddf8a16) (w 0x378e6e48dde9bc3 0x37961d1839d0b95 0x37926f3c4950b61 0xb6c45b4de98c3e))) (q (q (w 0x24d436a8cc09bd7 0xe7c4a0865f0bd2 0x17a64a683a307fa 0x11e4093807110b5) (w 0x1f5442085e90a16 0x24e443f85ab1b72 0xcf41a183410676 0x19c28581269983)) (q (w 0x3306660816110b6 0x90c0f3808d10b5 0x90e49d888303d2 0x17a462d850b16ad) (w 0xe0c12187d51082 0x3304296859f0e12 0x4dc09a815f0736 0xabc2b286990dd2)))) (q (q (q (w 0x138426e80ed0556 0x21fc1d0839f0e0a 0xd0419d83a31272 0x90e6e4833d0686) (w 0x220c03d808d15fd 0x1a9c6ef4aff9276 0x330636186f90e8e 0x57a6efcaff13a9)) (q (w 0xe6c6608ddf16e2 0xe841cf81350abe 0xd0c4a68dc90676 0xe841cf8b709983) (w 0x378e3618de29bbf 0x24941218cc11291 0xcd459b839a8487 0x58442d81350abe))) (q (q (w 0xe7c6b082429983 0xc2c1c142438742 0x75406485e9048a 0x1bdc4048795105a) (w 0x159415582af0d32 0x349450584e10b3e 0x371452289490df2 0xcf44a68243096a)) (q (w 0xe7c19d83410686 0xc49c887f0742 0x100c1d1839d001a 0xdbc049815e8487) (w 0x20c04281e7002a 0x4d4181839b029a 0x1594076837f026e 0x1384296859f129a))))) (q (q (q (q (w 0x30c6928af71416 0x220c1cf8925148a 0x90c1ce83a11276 0x142c5ab89308bd3) (w 0x12ac1d4861d1bca 0x1b0c4418de30e46 0xdfc181855f0df2 0x63c14e482d9b92)) (q (w 0x198c39e4b5785b6 0xe7c57b4d618daa 0x20b42f44de38742 0x37b61218de3129a) (w 0x53417382510645 0x2bfc03d8125013a 0x27941cd80ed00ce 0x216c46a81350abe))) (q (q (w 0x220c6f681611982 0x372412186e11276 0x23c409c890b0bd2 0x323c1098ae495ff) (w 0xdf414a86ef0b3e 0xc3457e869906fe 0x24e443f83a104e6 0xe1d1800d0006)) (q (w 0xe6c0338deb0249 0x37240b0885b026a 0x22dc16d89c095cb 0xdfc18181350736) (w 0x3b400188d515ca 0x2bfc4a484e109ba 0xe7c12185e9096a 0x242c47881390742)))) (q (q (q (w 0x22dc5ab89308487 0x1b14391861d1bca 0x84c6f045e98df2 0x9cc57e83050d32) (w 0x14b406185e911aa 0x20b44928d250982 0x24e443f83a10e4e 0xc0c20183a3073a)) (q (w 0x25241c0837f03da 0x3d43d187ce8807 0x24e443f89e5060a 0x30ca004c00d0012) (w 0x30f4004893910fe 0x361bf838103da 0xe842f4c2ef18d9 0xec15247a38746))) (q (q (w 0x1b2c5e78c2104e2 0x23544928a950d32 0x340048dc50dd6 0x24a41d183a1187a) (w 0x1e8c1c081ed0606 0x13dc4f6400d86fe 0x2b96492882d894e 0x344a684031b8a)) (q (w 0x13fc093400d9252 0xe6c06c80670807 0x4040b0885b026a 0xea4036812695ff) (w 0x13044f680c3095e 0xe844418cd109fe 0x33cc36b8101073a 0x2bfc0068343129a)))))) (q (q (q (q (q (w 0x90c494890b125a 0x16c2006c8f1125a 0x122400a424388de 0x4042c185bf0b62) (w 0x11fc2d84aff89f6 0x2bfc1cd4c6d8afe 0x1cc45b4aff9276 0x2dc05d81271983)) (q (w 0x138257fc4fb15fe 0x2492668c3a1073e 0x49c06180e1148a 0x37961ce851100da) (w 0x37926f5c06b116d 0x2bfc4948cd101da 0xe6a57fc139001a 0x1d0a57fcaff026a))) (q (q (w 0xe6a6f2c6650b0a 0x2b1a6f6c01d002a 0x154c57f4def8eae 0x14b463a400d801a) (w 0x2bfc0068df1924a 0x2bfe1de84d2801b 0x37ce05d850b0251 0xe7c5b88deb0249)) (q (w 0x37246f9839b0742 0x37ac0974b719be2 0xe6c5b8892909ee 0x2dc66f88dc91be6) (w 0x249a6f9c6eb0d31 0x375c5b84df5877a 0xcbc3904b71801a 0x15943a78dac9bef)))) (q (q (q (w 0x2bdc26e8949129a 0x13fc49689291b8a 0x24ec441839f0a22 0x9945694df98742) (w 0xb846fc89249bf7 0x99453e4df9916e 0x37e26ffc7591bfb 0xb840944df98a16)) (q (w 0x380e039812a9c03 0xe6c05d8e01116d 0x37e46e484cf077e 0x2ec6f5839a9b93) (w 0x28d26f5c129025e 0x375c6f54a358db6 0x2494613800d1bf2 0x341ce83a11b92))) (q (q (w 0xb5c14e400d96e2 0x181445b4b71831e 0x24d26ebc9411b93 0x16243a14deb97da) (w 0x19942cb87429c0b 0x1b0c2af87229c0f 0x382e3dc81829c13 0x2b22706c4930b61)) (q (w 0x1b0c5fb4ac98df2 0x384631f87229c1f 0x3640a68029024d 0x385637c8d1c9c27) (w 0x385e274846109d5 0x134a70cc06f0249 0x251270dc4d10872 0xdfa006c00d1b8e))))) (q (q (q (q (w 0x33040954e1d861a 0x388652c894c9c3f 0x16c2711c5650b12 0x389e2378e258a5a) (w 0x13a2714c5831251 0x139a715c4e500aa 0x161c2d74e2d87be 0x38c607e815e9c5f)) (q (w 0x344e39e8d130e81 0x249a719c56d14b1 0xa4c14a81790186 0x38d60618294924f) (w 0x142c66880ed14fd 0x1946e289251c6f 0x378c4a6874f1292 0x22c42d4e399216))) (q (q (w 0xe0c19d824902be 0x28840af4e3b86fe 0x24ec441808b00fe 0xcec044815e9443) (w 0x216c12483810136 0xc0c0a680751442 0x1d2c09b89411c76 0x16742cf89490186)) (q (w 0x34946e284c10a5a 0x3b42b28e37124a 0xe841cf8cd109ba 0x38e46f1894d073a) (w 0x1d60068065001a 0x62044c6c715fd 0x1b0c521409b8b26 0x290e25384f31443)))) (q (q (q (w 0x1e8c0f680091865 0x21fc1c0837f187a 0x2d7a004c3431272 0x13dc3d1c6c301ba) (w 0x1c140044aff894e 0x130406184028013 0x216c02e8aff124a 0xdcc3b8800902c2)) (q (w 0x4142cd839d0742 0x49a004c94d1252 0x100e1ce83a1184e 0x41427f877180ca) (w 0x139c294809a96bf 0x13dc04dc3dd1486 0x41449d8b5f124a 0x13dc07181288a53))) (q (q (w 0xd4c1c74b5f85b2 0x23545af8dca9867 0x14a44a486eb1b9e 0x24a408280091216) (w 0x41404d4009929a 0x13fc67984e68137 0x24393810507ba 0x371c00680751252)) (q (w 0x134550400991e2 0x30c6fc8127065e 0x1be463a84c10a5a 0xe741d08dc51292) (w 0x1d657286d7020a 0x373c375809b1291 0x24ec27b8b5f11aa 0x1d603a894d020a))))))))) (q (q (q (q (q (q (q (q (w 0x37e404dc065024d 0x1d449284c10186 0x1d6082839d0742 0xf7c70d85270031) (w 0x139c07186cb14a2 0x29646e7856511aa 0x129c082893b0dd6 0x2bfc4a443df89ee)) (q (w 0x20b44a643df87be 0xf7e03a890b07be 0x4a4294c06305cd 0x30c00683350806) (w 0xe841ce8dc70982 0x1b042e589308807 0x2532550c3a3073a 0x1ba437c8e2b15ba))) (q (q (w 0x1874550871f0d4a 0x1ab454f4aa18e42 0x3408284031542 0x23c44858c750a5a) (w 0x24946e2894909fe 0x23c4006807507be 0x37444a040758012 0xdfc71d83230676)) (q (w 0x137407685650b3e 0x378c4a68c7519a2 0xe8449d8883073e 0x37e448543df8606) (w 0x83c0f343df87be 0x159409b8da3029a 0x1be438f84dd0d36 0x378c522894d0186)))) (q (q (q (w 0x220c1cf83df0e42 0x37c41ce83a11276 0x37144a443df896a 0x1dc21efc92907be) (w 0x24a41ef8cd101da 0x100e03188b687bf 0x100c49280fd14fd 0x1d41ef89250a16)) (q (w 0x315a004c009001a 0x1b046b240758b26 0x100e3b285b287bf 0x1dc627d81051575) (w 0x30c52280dd1249 0x1dc4494839d153f 0x2aee07e81269543 0x24b403285111542))) (q (q (w 0x24a2004c00d0012 0x3f4092400d99a2 0x2b7624485b09543 0x2b9624483b907e9) (w 0x2d7e29685531a49 0x2522679c18f0545 0x1d843ab890b1c42 0x16c42dc85650ed6)) (q (w 0xef42674d658926 0x3026e3c0e31b47 0x3ec0678283095e 0x16fc55a80189b97) (w 0x378e25584d0956b 0x33b26f6c0191bd9 0x24ec6f64ced8c6e 0x37c6113868a9bdb))))) (q (q (q (q (w 0x2ad26fcc1051c59 0x19408283dd15ca 0x2b9630088b6956b 0x222710c0c3024d) (w 0x161c2d84e2d8956 0xedc00c8e3788fe 0x25242a88d631256 0x24ec44184a91bd2)) (q (w 0x252271cc9311282 0x250471c8bf71bd2 0x144407186cb1262 0x24925fbcdc915ca) (w 0x2fde0618bf71baa 0x25242ac83350291 0x2b944988bf71bd2 0x2fde6e489410012))) (q (q (w 0x3608080ed0019 0x309a5e2c6c11789 0x309e492839d0742 0x1444692852d1ac9) (w 0x15e44944d6591e2 0x10dc22d84dd1bda 0xe7c2d985b90aca 0x340934dc98742)) (q (w 0x37b2006c0870052 0x137449485790afe 0x3424a85b10aca 0xdf2006c3a1073e) (w 0x9244a68dd58686 0x2042d8885b0b12 0x82c181800d086e 0x349429681470292)))) (q (q (q (w 0x23c42888c270012 0x372221bcd651282 0x373c375894d0eb6 0x5240a3832f1292) (w 0x2fdc61388d50012 0x10dc48588f10a22 0x1b0c6d4443796be 0x159426e8e2890b7)) (q (w 0xe841cf8dc116bf 0x32613c55304e6 0x5240a38337087a 0x154c00480dd099e) (w 0x272a006c511086e 0x133c0a481470416 0xa542d880c3092a 0x344a4830d1c46))) (q (q (w 0x14440048c271216 0x2fdc46a88f104e6 0x1d0a006c4370aa6 0x2d7a21bc45b08ba) (w 0x37ca21ec3a1073e 0x1c6a5afc3a30742 0x10c421a84cd0d5a 0x1b41fa4bf78d86)) (q (w 0x34962ab85b0984f 0x359613983430565 0xe6a6d4c4ad1c55 0xc341494dc181a2) (w 0x37ce2578a349b93 0xaca6e0c0e11b81 0xcd45e24e2381da 0x1d2c70a4bc58df2)))))) (q (q (q (q (q (w 0x38a657289309c2b 0x38e608280fb0735 0x13ac06083dd0735 0x2c8271dc0091c72) (w 0x1bbc5f685e102fa 0xe7c5af86990b9e 0x24e443f83a107fa 0x9cc6f483a3073a)) (q (w 0xc48543fd91e2 0x1d1c3ac833b0007 0x3449685651bb2 0x1b542e086e904e6) (w 0x25041fe89350cc6 0x373c375894d1bd2 0x20b44944b2191e2 0xe841cf8b2109ba))) (q (q (w 0x373c375894d096a 0x2c862af894911e2 0x24b419d83610005 0x38a2001c8f1001a) (w 0x4040934b219642 0xbc032839a96bf 0x13dc6e58bcf16be 0xe841cf84dd1252)) (q (w 0xe6a6ecc0e30012 0x372c4fb8e3914aa 0x37642b28009094e 0xe6c255878a94ab) (w 0x564093804700da 0x29544948cd101da 0x37642b280e30012 0x11e59088d50a16)))) (q (q (q (w 0x14b402384bd1249 0x371a023c39d0742 0x2956023878b8a16 0x24b2590c5370979) (w 0x29426e3c00d1b8a 0xb6c15186b50a16 0x5e436580e3008e 0x24c41ce83a30b9e)) (q (w 0x22dc6e3892514aa 0x1a8c71d4a519292 0x11c26784d1077e 0x142c4924a55894e) (w 0x3449689491b8a 0x38e4552839a9b8f 0x371c52a80e101a2 0x25246e28925094e))) (q (q (w 0x24c252ac00d125a 0x133449a83bd07fa 0x129c52a869b0db6 0x23546e28925008e) (w 0x34496894914a2 0xc0ad43fd9b8e 0x334426e80ed0aca 0x24a46e786eb129a)) (q (w 0x294446a8dc507fa 0x241d0839f1292 0xe478800d125a 0xdbc1918a9f0291) (w 0xe7449d888302b6 0x253400180470012 0x159466880ed15ee 0x34496839f09ba))))) (q (q (q (q (w 0x13fc5af40098742 0x249426080c300e6 0xe741d088b715fe 0xe00489290006) (w 0x26256858d09d1 0x22da006c4ad09d1 0xff6001804785a6 0x4b2478c0d11c59)) (q (w 0x2946081893580ca 0x1c6a52ac6df0589 0x1b0437c86370e96 0x2a7e36c8b4c8c6f) (w 0x2a9635c87490dcd 0x37aa5a6c36d0579 0x22dc5afc19d035a 0x13844a680ed1456))) (q (q (w 0xc1d0839f15ee 0xc0238ae51262 0x1a8c03988d695cb 0x28d46e084d30256) (w 0xff4001810717e2 0x2b9449484a709ee 0x13040618e1e99a3 0xc083839d0742)) (q (w 0x334427f892507fa 0x4b21fecae51252 0x1ad415f4ae580e6 0xb4c5db8b7699a3) (w 0x12bc0018883116e 0x24b451e8003020e 0x370600186df07fa 0x13326e2c0470259)))) (q (q (q (w 0x37126e3c5510d86 0x24a46ef80031982 0xff449685111b82 0x33060d682c087fb) (w 0x370607186cb0545 0x1b7c025804d1af1 0x373e1de83fc9b97 0x373e6e7870518b5)) (q (w 0x2d7e001839f16bd 0x375a6ecc23b06f9 0x9c414a4dcf9b9e 0x16c41f68dc49baf) (w 0x154428583fd0006 0x10f66e78949087a 0x22dc1698b5f0575 0xff400183bd1262))) (q (q (w 0x37b2498c00306da 0x13a42c68593076e 0x2bdc49486df094e 0xe841cf8931129a) (w 0x10f449683fd0006 0xefc49b443d8a16 0xff44418003087a 0x24c636482a2887b)) (q (w 0xfc40924b5f84fe 0xff61fe83f18252 0x3b408384e11251 0xe7c26080c307fa) (w 0x2494001839d0742 0x33c15143fd887a 0x2b9221ec6c9031e 0x3fc0924dc58a22))))))) (q (q (q (q (q (q (w 0x377e2c0873c9b9f 0xff2103c2070331 0xb12023c003008e 0x2d7a1fec6d906da) (w 0xfd25afc2c9031e 0x278415a406980d2 0x5400e883c9bd3 0x306a6f5c95b0032)) (q (w 0x2c5c18f8c1b86ce 0x37b6130825703ce 0x139c27483e31a31 0x36441e43e38db6) (w 0x2a45774d19819a 0xac469782b5067a 0x63c140829e95df 0x29961278a64853f))) (q (q (w 0x138270fc6dd0579 0x14642034e298936 0x1b6c6614e2d8856 0xd1c1a48a729987) (w 0x11b6241846c9c73 0x38ee06280c70f11 0x2e42198c5370661 0x38f635686a70e9a)) (q (w 0x38fe23f84890031 0x1a843568bab0e45 0xd946ad4bab8d62 0x390617b81e69ab7) (w 0x390e38f871b041a 0x341e4d180151a0d 0x1c3401187891c59 0x3916149870f052a)))) (q (q (q (w 0x72a723c0ff0575 0xa52014c0330052 0xc44387492f925e 0x1cc285812e9c93) (w 0x393603881249c97 0x9cc13b80271a81 0x350625d82950532 0x1f3a321c6430ba9)) (q (w 0x14844094e0b9c16 0xa544e28e3b1c9f 0x394624d85dd0d32 0x14ec729c1f50e21) (w 0x38ec3c284070fa6 0xa5414980c7018a 0x1a64290844f1ca2 0x271424d8e290bba))) (q (q (w 0xc2c1868de09ca3 0x177434c85211ca2 0x37864e28e290936 0x394611b846b0ce1) (w 0x394e1888e530525 0x2e3c5e886af17a9 0xb3c1ad875b0726 0x77c19c4bd18db2)) (q (w 0x1142704bd583ae 0xf5272ac0f1056a 0x5b46e44e578892 0x1ffc40a4e5982d2) (w 0x3976303886e9cb7 0x27a272fc3cb09c5 0x18144374e618186 0x399632685e29cc7))))) (q (q (q (q (w 0x3ac5454e67912e 0x45453a4a8b8d96 0x6dc1b282bc94eb 0x22740b382a3166a) (w 0x6de16486d904fe 0x314a684c4f31a11 0x224c4518e698c3e 0x21bc30086051cd7)) (q (w 0x5ac2fc8e669cdb 0x39be4568e6782de 0xb02733ce671145 0x37c1d581ab0206) (w 0x9fc36c81b7019e 0xb2473688a90d8a 0x21bc30288a31cde 0x6be36e81ae836f))) (q (q (w 0x27da737c3690575 0x159426f4e718a16 0x28fc26f4e738e8e 0x39d616d886e947f) (w 0xad273bc6b50545 0xad273cc16d02d6 0x5ac43780731562 0x2ac60db887702da)) (q (w 0x39ee2aa86470e39 0x5400c801d0755 0x144473a8ab09cfb 0xe4c42983529563) (w 0xca444e81670732 0x198c36a8b469cff 0x5b40b58ade9d03 0x3a0c73f887a9d07)))) (q (q (q (w 0x39d673a81b710ee 0x173430e8335149d 0x22b4362816f02d2 0x27a44434e7f9cea) (w 0x1c7c06180e30a5a 0x30ac445833516ae 0x1be4437833b0d8a 0x21dc6df8e75115a)) (q (w 0x30ae73f8893036e 0x39d630e83030e45 0x16ac34083830a5a 0x39fe124847902c2) (w 0x39e407680db1c31 0x21dc73f885110de 0x21ec3a588a3036e 0x223c61586f90e9e))) (q (q (w 0x21bc16d86c51562 0x1d8c73288a290a3 0x21ea558c16f02d6 0x2002558cab11d06) (w 0x17e44374e798fb2 0x22b455888971d0b 0x30ac0db887710a2 0x1afc16f8d3c836f)) (q (w 0x1d1c35684ee8d7f 0x5b424d869890a3 0x5ac7324ab182de 0x15b43984c2b82de) (w 0x14dc4f44d3d8dd6 0x3a1e16d8e189ccb 0x3b4744c0730249 0x13a2746c2b51d17)))))) (q (q (q (q (q (w 0x39a44494e8f89f2 0x35e25580d69cd3 0xb5c3648319053d 0x3a46300886e853f) (w 0x302459883551741 0x127434c4ba19b22 0xf4c3fb87d10dda 0x5b426c8bcf110e)) (q (w 0x18ac44d887f000e 0x5a42e783ad18a6 0x178c22881b71152 0x3a44449816f0bca) (w 0x2f3e0b58e85112e 0x1bac3768ae70cbd 0x18ac44d887f039e 0x6dc4548c530c3e))) (q (q (w 0x5bc2f285e308a2 0x3a1444b8e911126 0x142c5e641b782d6 0x1a645588499110e) (w 0xeb45e7888b036e 0x5b474888930b9e 0x392a0dbc16f02d2 0xd6c56541cf85c2)) (q (w 0x40c03181248bcb 0x2ac6170886e9127 0x21ca565c64b0cf5 0x1352573c1b71cb2) (w 0x29925e6c6c7077a 0x144453447018e02 0x28fa5e7c76114d3 0x1f34329857301e6)))) (q (q (q (w 0x14fc40b879f0dee 0x130451c851d084a 0x5a40058007097e 0x166c44d887f03a6) (w 0x1a642ac8bcf1146 0x6dc439816f02da 0x1e73688a90936 0x2e221820f0c8d)) (q (w 0x1c7c390814d0d82 0x5a40b682930606 0x2dba37bc1b710e6 0x21bc169879f8a22) (w 0x21ec4568b1110ee 0x30c37b87650e9a 0x5ac2ac8bcf000e 0x1a643748e6d1152))) (q (q (w 0x6dc439816f02da 0x1cc6e740078936 0x1bdc74688768def 0x2dbe437816d02d6) (w 0x147429a84711cb5 0x21fc0e985a70b52 0x14d46284c539136 0x159c40487d918a3)) (q (w 0x21fc0e98c530ad6 0x181445141d39136 0x36fc588837703a6 0xb4c170887710f6) (w 0x5ac5b7829310de 0x5b434c8e6d02d2 0x21cc003888f02de 0xa5a003c49b036e))))) (q (q (q (q (w 0x6dc439816902da 0x1c43fc0c303a7 0x226e1708392800f 0x2dea5b7c5890b65) (w 0x1cc0934b7b84a2 0x30c437850b18a7 0x5ac15a80ed03a6 0x3646003888702da)) (q (w 0x221a72cc45b0b71 0x74c06180071c96 0x1e6c8887705a6 0x1a62443c56d0b4d) (w 0x1c4374d918de2 0x17c46158896800f 0x124c28185b89cdb 0x10ac21086809d1b))) (q (q (w 0xb8e171875e9d23 0x21bc1698e8310ed 0x1d7c4f688ac8ebf 0x4a23afc0071116) (w 0x1c445875f0202 0x5b414b86a10186 0x1d7e0db887302d2 0x4ba558cab10251)) (q (w 0x21bc741c2e100d6 0x2ac408280fb0756 0x1d7c43d80071116 0x5a40b682970186) (w 0x39f21d5c1b710e6 0x3ec6f9475f913a 0x41c15a88769563 0x222c0b6816b01da)))) (q (q (q (w 0x129c4fa4df3800e 0x28d627f8a349cfb 0x10fc2c585910ebd 0x192c38f8a4f0e7a) (w 0x5ac14985e30606 0x21cc0b7816902da 0x1c44586d7036e 0xcec6084e938df2)) (q (w 0x30ac74988ac9d2b 0x3a164518e85112e 0x222c74284ff0755 0xeae4548e63000e) (w 0xeaa731c32f1545 0x36fc43b4e8595ce 0xe541cc833b059a 0x21bc742887b04ca))) (q (q (w 0x21cc0b482930606 0x1cfa742c16d036e 0x22b41ad83910e02 0x225c2f18c2b0c96) (w 0x5ac36f82cd0be2 0x222c0b7889d02ce 0x21ec734886f000e 0x228c149830315ce)) (q (w 0x21cc0b483ab1d0a 0x226a0b7c16d036e 0x5bc43b8dbf0676 0x2b9c149887b0606) (w 0x21cc0b4816d10de 0x222a0b7c3ab036e 0x399a1d5c00709fe 0x1db2380c16f0ec6)))))))) (q (q (q (q (q (q (q (w 0x1c9c0b7859b0c0a 0x39aa44bc7011cba 0x22a4736816f0ed6 0x223c3b588a30e02) (w 0x380a380c16f112e 0x37cc56f887705a6 0x21ec1d5816d02d6 0x5ae0e980c30e02)) (q (w 0x5b6035887f0255 0x59c08382d316ee 0x1c44584af0756 0x6ac0b6840a83a7) (w 0x2a0c15d875f050e 0x27ac39d858b0b22 0x59c0e9810705a6 0xeac0b780071116))) (q (q (w 0x314a003c16b115a 0x5a451c8df30186 0x21dc0db88730756 0x201a003c86f000e) (w 0xe8c40241678746 0x5ae1d185bc82d3 0x3a020b6c6b919e9 0x1b3c552416f8e96)) (q (w 0x74e28588f0836f 0x398a1d1c4ff1561 0x1d5c5ca43ab8ec6 0x1c063638db08b7b) (w 0x31b23afc43317ed 0x1b04676480589f2 0x21be36f8a74900f 0x38b2439c74b1789)))) (q (q (q (w 0xb6c21e48778c1a 0x21ee1698892887b 0x35a43fc5031255 0x14ec64840d78036) (w 0x223e36f8d789117 0x2ad2449c6f91871 0x1d3c45c489789fe 0x228e0718bde913b)) (q (w 0x347a454c60d1845 0x1d645d048ad8d96 0x23c61228d0c9173 0x10f2495c6d917b9) (w 0x1d24449443d8506 0x271e29d89c69127 0x29d62978535080d 0x2a0e390800b0299))) (q (q (w 0x3662552c17f052d 0x1d345754ab1800e 0x2b7e21d8720956b 0xac2573c6d91909) (w 0x178a5bbc2eb05da 0x2bee10b821515f6 0x16ba5cac98b1979 0x37da5d0c4930a06)) (q (w 0x27cc4dd4bc58e9e 0x35125eec8eb120e 0x154c2dc4bdf85b6 0x2fde3b584930a06) (w 0x15da611c4350c8d 0xad2615c7d11046 0x12f261cc0ef04f6 0x3382591c53b1646))))) (q (q (q (q (w 0x12fc25e870f004a 0x8743304c6d800e 0x1de43ca80c8990b 0xb6c7444c91800e) (w 0x338606f8d72997b 0x33b607d80cf0251 0x1d1a67ac507025d 0x2bd45d94d0d8cd6)) (q (w 0x3dc42e4af58c3e 0x7140974d1f81fa 0xb640718d02838b 0xb64071850b038a) (w 0x17b430b8b82838b 0x7400f4b838daa 0x35164328019002a 0x16926b9ce590b65))) (q (q (w 0x3c46484d798a6e 0x15643914d9981de 0xd6416682ba9b63 0x84c10e867e9b7f) (w 0x36ae3478daa9be7 0x16d26e3c4f11b8d 0x2e42716c47f0b0a 0x7bc4544b9186c2)) (q (w 0x1c3a72cc67b0cfe 0xdbc5bc4e5d861e 0x8cc1058e4096f3 0x56c0ac81470292) (w 0xac402080f48417 0x15c27342338566 0x1342734e4180a6 0x188c539404d8092)))) (q (q (q (w 0x1c2e785cd084e 0x1b6c1ed8b849cc7 0x1a61df8068970b 0x399e37885710e61) (w 0xf52734c9db0e65 0x310c2d84e6b8ffa 0x15c42b98a729cdb 0x1d345734e81800e)) (q (w 0x16a421085a69d0b 0x2e660038b989d27 0x3a3bcc0070ef1 0x1c3be400f800e) (w 0x1e2600387888efb 0x1e123bfc0070efd 0x1c3e94785800e 0x1f5600387d48fa7))) (q (q (w 0x1e0a3e7c0070f9d 0x1c3e54783800e 0x75600381d48f97 0x1f6a576c00715d9) (w 0x1c67347db800e 0x29ce0038a7299cf 0x3782633c00718cd 0x1c5774de1800e)) (q (w 0x38e60038e3895df 0x24ba6a0c0071a81 0x1c722492f800e 0x38ee0038e3a9c8b) (w 0x20c2003c0071c15 0xc3456d4e0b81aa 0x33406c89469d2f 0x1e143e381a49d33)))))) (q (q (q (q (q (w 0x3a7616989069d37 0x1f4a74fc7d91035 0x1edc0c14ea18f0a 0x3a9671d84069d47) (w 0x3a9e3e787c30345 0x396a754c5730e6d 0x396e34c8aed0a3a 0x4b2755c56d0e6d)) (q (w 0x6442e4ead80c6 0x3abe4be801d002a 0x178a758c789080d 0x13a2759c2b50d2a) (w 0x3ad625786df021a 0x29ca56fc43915bd 0x1c4437786ed0c56 0x8340a64eb78e1e))) (q (q (w 0x1345134eb9841e 0xafa513c1051c82 0x1ad43538107059e 0x1f3440b853c9c83) (w 0xa5401189d29d77 0x87457e4ebd8526 0x14cc71c8a731496 0x3afe18883090a76)) (q (w 0x194c398844b0cf5 0x297e3be8a5e9d83 0x3242761c2c9164d 0x159c4014ec58152) (w 0x69c5854ec78ad6 0x2f6a585c2bb134e 0x1d1a764c0df0596 0x1b746604ecb86ca)))) (q (q (q (w 0x3b3628584ce9983 0xfd2767c3bf01c2 0x3b461df84cf0056 0x231a769c1ad0bd9) (w 0xd844d74ed58bf2 0x3b6613188c69daf 0x185430d86c10e39 0x3b7629b84be9db7)) (q (w 0x14b429b87211355 0x15b44e14edf8c2a 0x3b8619d8361135e 0x185430d86c30e39) (w 0x3b960dd88c69dc7 0x3b9e40187f907a9 0x33f2774c21d0349 0x3abc4e285650ada))) (q (q (w 0x106420a840f0a22 0xa740c688c699fb 0x1b1438e4eeb81be 0x231a776c6150c36) (w 0x1bac34c85bb14a6 0x126c76b81e503c2 0x36c1508271053a 0x25b476a89970712)) (q (w 0xe2c77689ab09fe 0x142c4ad4a53870a 0x7045ae4a5394a6 0x36c14e819b19fa) (w 0x1a6c36586c912b6 0x76c27f896d14a6 0xe2c1c283891dd6 0x4bc0e0819a94a7))))) (q (q (q (q (w 0x3bac0ed80db053a 0x66e1c4838514a6 0x4a415080bd0fd1 0x66c36480db1b2a) (w 0xe241c28a531dd6 0x4b403188c6817b 0x4b405a812e8337 0x294e0e488c68383)) (q (w 0x7045aec0fd0fd1 0x294e1c48a53025a 0x33f607c81030fd1 0x2edc076833b0565) (w 0x23941398a530712 0xe261ac8901017a 0x26ac4b68ee11d5d 0x103c77184f70a0e))) (q (q (w 0x3a92529c419082a 0x3b5c5a18abd07a2 0x12f44de8b95075e 0x3b844f489ab1db6) (w 0x126c19d893b0c16 0x103c20a8eaf1dbe 0x294c4ad85110832 0x294c27f8ce294a7)) (q (w 0xe2c20c8415081e 0x239476a8997070a 0x354205ec389017a 0x31ec23d43858c9a) (w 0x399c2b685730846 0x19345f38a3f0cfe 0x29ca1c4c93b0c16 0x369c15e438b8c4e)))) (q (q (q (w 0x33d2529c27f189e 0x231a5cac06d01c2 0x1d6c7024c4f838e 0x187c340847912fa) (w 0xcbc38e4c7b8c2e 0x33d63a78d710d36 0x33d26a8ce4b12b5 0x186c30b80bd0c2a)) (q (w 0x33d463d89aa99eb 0x10541318d450476 0x9944d1840f0832 0x3bb263dc0bd118e) (w 0x7844d58b8b0e9e 0x369e300898a99eb 0x19fa63dcc7b118e 0x3b563b28eaf08f2))) (q (q (w 0x14441c987170b71 0x19fc237847912fa 0x3b5e070812e8e2f 0x4b44a780ff1201) (w 0x14443cf80730186 0x239433f847912fa 0x1c5c38e83031716 0x18540f0861b0476)) (q (w 0x10541318d45017a 0x1934627840f0832 0x231c13289a31356 0x8ec76a8c7b135e) (w 0x106420a82631a8a 0x31ec4d7864d081e 0x26ac46382651346 0x2f9c30f8da6817b))))))) (q (q (q (q (q (q (w 0x1c5e071879e881f 0x268c63d840f135d 0x2f411d88c704ca 0x17e42f9826c817b) (w 0x265c76c81e103b6 0x1e2473540bd817a 0x103e70489aa84db 0x49263dc4a30d31)) (q (w 0x33f45464d4581b2 0x3bc26f4a8d8fd2 0x33c06f87e89b4f 0x154028815e9c13) (w 0x36d60298db480a3 0x9aa5cfc053173d 0x7840ed85f30bf2 0x2dc1d34e6b817a))) (q (q (w 0x3341d340398072 0x16d276ac12701b2 0x2cec1584ed98aa6 0x26bc36a87469db7) (w 0x185c30d833b0686 0x371e2538dc69dbf 0x154436184a71b85 0x2afe55f84e89dc3)) (q (w 0x186430b86dd1da5 0x3b8e07f812c9da7 0xe22775c0730a22 0x1cdc34685e109b6) (w 0x99c4d1864d13ae 0x39ac4cb823b10ca 0x391e1698e469ddf 0x39ac4cb823b0711)))) (q (q (q (w 0xc0c186840e8713 0x3ada207c6150c36 0x148440485770b3e 0x138426f8699079a) (w 0xad40d0877f0946 0x7543e785bb1276 0x3bc630587cb1046 0x3bc407882af15dd)) (q (w 0xa5419e817d02fe 0x182c1be83830526 0x9cc697823b1276 0x2f448d8e6b132e) (w 0x94062877e95df 0x14b472a89e9097a 0x26ac4ad87230936 0xc34182840f0f9e))) (q (q (w 0x186c57783030616 0x34bc49d86150c16 0x246c735899704e6 0x349c4d74aef817a) (w 0x16043a34ef18686 0x3a3a779c6170c36 0x391c4804e8f8d6a 0xcec05e891b0686)) (q (w 0x3bde2c487469deb 0x186c19d8ef5135e 0x25c7774ef58c2e 0x1d343b089af04de) (w 0xc344d585590e42 0x76c77a837d0606 0x246c11d861503c2 0x31c5524ef5817a))))) (q (q (q (q (w 0x1f3c77dc77f1df3 0x32cc07782731a5e 0x186c7238e731202 0x246c49d860b0c2e) (w 0x126c7358997017a 0x1f3c0778efa9dfb 0x9cc69782b31caa 0x126c77e836d1202)) (q (w 0x103c777895b135e 0xdf40b0830b060a 0x8ec49d860b0702 0x2f448d8e6b132e) (w 0x1fa277dcef512fa 0x36c7444efd831a 0xcec7784eff85b6 0x1732778c6170c36))) (q (q (w 0x492780c1f103f2 0x3c0e16d80db0202 0x3bc41a186d7135d 0x186c36b8dde9de3) (w 0x16743404ddf8c2e 0xc1418587d49e0b 0x522784ca751e0f 0xa8a018c14b0062)) (q (w 0x1a8c15e4f0b81b6 0xf440788b9a9e1b 0x3bec06d88e49737 0x16540a9896d1c32) (w 0x71c30b861b0e7a 0x7840ed860504de 0xcec46386011316 0x2bbc4724efb817a)))) (q (q (q (w 0x1aa436b8f0b12da 0xdb44808efb0d36 0x262c0e381c30e4e 0x239277dc8c70c02) (w 0x25b44808aef1e16 0x1a6c35486d70db2 0x18044c58efb0e7e 0x70c39386170c36)) (q (w 0x1fa2577c8c7038e 0x2b843f44efb819a 0x38626c5c1c11b16 0x562787c0cd01ee) (w 0x49409e81570e76 0x3c4604580fd013e 0x51c0a287150eed 0x36470c814f0dc6))) (q (q (w 0x3c443f48b5b00f6 0x166c6c583f31e1e 0x9bc13581c9038e 0x78405e8aef0d12) (w 0x14cc38546e383b6 0x1f4464d87158dda 0x34cc23d880d0fda 0x172c3408027083e)) (q (w 0x8ec49d860b0b9a 0x187c73589970b76 0x26ac04b86011316 0x1d344d1826f04d6) (w 0x2f40f081db0d12 0x3812344c6e312fa 0x38823f6c6170676 0x126c4e284bf01da)))))) (q (q (q (q (q (w 0xc345dd88e4901b 0x1fb411d837d0606 0x71c0e180bd1236 0x1b8c4be8689118e) (w 0x1a6c77a88e48387 0xdf4181871d1dda 0x1fb411d86150c36 0x25b446380bd1236)) (q (w 0x1b8c4be86891bbe 0x231a0e1c1c31356 0x40427346898c0e 0x72427f812c8dc7) (w 0x7266278101118e 0x186c181830d178d 0x3bbc4b647ed8c2a 0x9bc04b826b0392))) (q (q (w 0x26bc05e81db03c2 0x1814463426b8386 0xe246a1890095df 0x9ac04b833b0686) (w 0x76c57789a304de 0x26bc05e891b03c2 0x71c0e4896d0386 0x6e40da40bd918e)) (q (w 0x3b9405e41b98096 0x70e3288a72817b 0x29ca0e4c6eb0e19 0xd0c39b426b8432) (w 0xe261a18d1684df 0xa625e3c5311731 0xcec68b4c4f82f2 0x34ce2b685a49937)))) (q (q (q (w 0x362a6a1c06f10c9 0x362e0b0886500de 0x29ca702c2710561 0xf8a710c6230c42) (w 0x2ee2735c101176e 0xd641cb4ee5875a 0x3bbe0bc85d49ddb 0x294a77ac3030529)) (q (w 0x9d41494a53858e 0x15bc32b87309e23 0x160c27885b09e27 0x3c5e65987849e2b) (w 0x20ca78ac5531e29 0x42455348338f06 0x30d2553c4ab050e 0x1df43eb4c358d86))) (q (q (w 0x3c6e30289a29e33 0x2dca78ec33f199d 0x36ac26e4b7389f2 0xcd46d84dab8892) (w 0x3c7e30a861b0d8a 0xcbc3914f2191ca 0x3bde1b68ef69e47 0x1c2a779c6d71de5)) (q (w 0x3052792c6ed0a32 0x3c9e2d385a90a62 0x3ca637783090e19 0x1934795c5f9132d) (w 0x265c1e58ed29e5b 0x3c861858f209da7 0x1cda164c2c9137d 0x1d346ef4f2d9e5a))))) (q (q (q (q (w 0x3cc60f68a729e5f 0x1b6430b861b1ded 0x3cce0f7867a9def 0x186c58a4f358cfe) (w 0x2c564d786d90c2e 0x3cde3ec881b0a7d 0x140c2d84f398ae6 0x3cf62128f369e77)) (q (w 0x3122776c2cd1dd9 0xbcc0994c49864e 0x3cfe3e587c085e7 0x3d061b0875b072d) (w 0x189438584210cf5 0x3d1630f867a9e87 0x6925b3c11316cd 0x3d1e32a8f3f9e7e))) (q (q (w 0x1f4a5b3c6df16cd 0x4a27a4c345067e 0xb2c2888a511c12 0x275a7a6c0ff1e97) (w 0x3c7c4d54f4f974a 0x382474381b49e3f 0x57c36e8db516da 0x10540f089bf0576)) (q (w 0x38a26dac0ff0596 0x126c5914e099966 0x49403180949ea3 0xb6c20a81e11d0e) (w 0x7860f08b0101b6 0x674035818d0395 0x3dc07e82b70fd2 0x231c16d81e101da)))) (q (q (q (w 0x15941a18727017a 0x246c7a6890114b2 0x3b244c54b019e3e 0xc0c67e89a31766) (w 0xe5c1c78f4b0ed6 0xb6437580bd06b2 0xc9c1c74cfd84fe 0x3b2616c80bd0676)) (q (w 0xb647a5c5110251 0x2e5c5d94f4d81b6 0x3d4e49d860b1cc6 0x1dac7aac4930d15) (w 0x2f6c4c58f531346 0x9c434a8279043a 0x3f415982b70fd2 0x36c7a680ed01ee))) (q (q (w 0x270c39984550ae2 0x2f430a86171d92 0x33f448082d90dd6 0x1fa25edcf1f1602) (w 0x33f60968bb7009a 0x13ec67685830202 0x2c0416c8bdb12da 0x2f6e16988c69603)) (q (w 0x14445db8efb0251 0x3c7e3b08f549d93 0x26ac05e86150c2e 0x3b24288819a9e9b) (w 0x66e4be8bdb01fe 0x2d3a764c51112f9 0x3d4e1818559019a 0x30c1248d43024d)))))))))) (q (q (q (q (q (w 0xacc076894f1baa 0x14fa6a1c2730686 0x109440b86990de2 0x27a452287790b8e) (w 0x262c0618aa51472 0x1fa436080631576 0x126c2ac8e131b62 0xc0c2078f5312b6)) (q (w 0x185430d8ec91a86 0x3d344d189ab1276 0xacc07780f101da 0x2c0447282730686) (w 0x66c48088c712fa 0x2e451e4f4d9236 0x2edc0948dcb0fd2 0x1b7c27d8bdb025a))) (q (q (w 0x3d1c39b40b9820e 0x262c1e585650962 0x1a8436089dd09d2 0x3c841828db10d36) (w 0x182c30d8d430606 0x10407684fb0c2a 0x2c4413983430566 0x246c4638b0111ca)) (q (w 0x268a05cc0b91202 0x3d344b680b91e3e 0x2f430a86171356 0x21c0a640b992fa) (w 0x2f6e01784ce93bb 0x21dc0208e3b1d75 0xacc39984550a32 0xd0c5888a59129e)))) (q (q (q (w 0x10ac0cd890104e6 0x1bac186870d15b6 0x24ec305891b0172 0x2e64be8b0111ca) (w 0x66e3b285591bed 0x2e7c77d4d438c2a 0x3fc15d8bb70252 0x2e7e16783590a22)) (q (w 0x4bc07b806b0fd1 0x231c1708e011b2a 0x23944a780c30a22 0x36c65cf89011602) (w 0x1fa46e5c05d1575 0x53409a80351396 0x154c06e84cf0292 0x87474049cb83b6))) (q (q (w 0xcec4e18afd0e66 0x3d4446382e1071e 0xc2428889cb12b6 0x182c6d883030622) (w 0x26ac37580bd1276 0x240458088e51a86 0x33467e4b01973e 0x40446382e10252)) (q (w 0x2c044b684fb0b06 0x68a05cc97d0172 0x6742f34b018f92 0x350e16d879e973f) (w 0x36c64be80db118e 0xdfc4d1824902c9 0x1cf419d875706fa 0x162430b861b0e8e))))) (q (q (q (q (w 0x15645b74f1f92fa 0x1a027a3c74d1e43 0x7d472981eb1c4e 0x1f3c3778bb29c4f) (w 0x24ec3058e271d7a 0x34bc78d8e278526 0x1ecc78f86d5132e 0x126c0628e550efe)) (q (w 0x253c14980231276 0xc341398589118e 0x246c4808f471356 0x36c47648ef711ca) (w 0x3bde4be80b9135e 0x84c020877f1c4d 0x24ec1be8afd0566 0x253c13982930046))) (q (q (w 0x272c4ad4e27861a 0x76c7a383391dee 0x2e44d7897d03ca 0x29f24e5cec91b62) (w 0x1d6c4638db185c2 0x26bc4be80bd1396 0xb6c46349cb8172 0x4044f684af19fa)) (q (w 0x33f2764c58109f6 0x16040838eb505a6 0x389a67ec4fb118e 0x33f4480894f018a) (w 0x160476488e5061a 0x3bcc19d8f2f1356 0x256c3ab89a31236 0x13ec6ef875b105a)))) (w 0x2e44d789cb12da 0xb992fa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,32040223829836485148057604),(4,1108005919353659542),(5,131957302001805),(6,9076798003793396162710),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(20,6789194545579405975685),(24,120958896783493),(27,9002857885867424759941),(28,7342691439533838475398),(29,108312969494662),(35,67),(38,999917878961578119),(40,122059146903687),(52,7969952820925654245509),(58,118761685901447),(68,1031443076219551892),(77,118757323341959),(85,155035032051733),(92,1925216),(94,1925297),(95,100067639189659),(107,7969952807730374049939),(157,1126021967399051411),(179,222108194734179),(180,224307217989731),(181,213861857525859),(182,1148557009912430780),(183,1148557009375518910),(187,15436906723),(192,1315079681447600132),(193,1315106069726666756),(194,1315106070263537668),(204,810742502202318980),(205,139104060448961),(209,1324087980348203014),(210,1324114368627269638),(215,1040432681274720431),(218,1035923583082487942),(219,1148557009912266936),(220,1035925232752582793),(224,118759605035144),(225,18777597050402363529304283675741339692),(226,117110941851817),(228,69827377856572),(231,117110941753492),(233,15369674899),(234,1806001728584532012),(236,73752887558569537844977832),(240,628944572540094699035971362966),(259,810740302977540228),(261,70730351792705522560581780),(269,30239925592079),(271,990910679573176468),(279,999900284628361366),(281,10256777048639016419346),(289,1013431976714764369),(302,8633945523490613641361),(309,2150158270771006118244577152696359),(310,30830486412040401280090116),(311,572017632124346423),(318,14905230450026009223186),(324,572008834085085206),(334,846777897163456660),(335,1031430430090764457),(339,77380587377133459514605716),(349,855785096552431766),(353,101167217877125),(356,9076653868811761819798),(369,1139547611432943809),(370,101716167950390),(377,155037179830299),(380,9298023808193998979227),(381,75869098218849482701185192),(383,1148524020133961878),(393,14314961665113761153068),(399,1053946228801650850),(400,9335106447525834768546),(401,1139539361270186146),(408,563003285440069692),(425,1053948428495978658),(426,9408893426020367302818),(430,60480052568134),(431,77078356106882334946943138),(434,9408893424920318804130),(450,4686036006804967432240),(452,4686036006804967137335),(453,20771479616327491572077834781940203566),(454,9445602261634725052591),(461,80273342496835),(465,15503909011),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,139104395829441),(473,1459212463857246212),(474,1459221259950268420),(489,1468220762757849094),(490,1468229558850871302),(495,9445872513900143747292),(497,69823657410009289765077124),(498,1035945575865442438),(504,108314244595860),(510,1148518522240155798),(513,9335065933273747882177),(515,15053020595190753755202),(517,923326993851793540),(519,1058463014783000629),(520,932334193106534532),(523,986377388634980484),(525,119860593524899),(539,1153061706366836926),(542,125906229469331),(555,69824827482127),(566,1071978770998018193),(587,132502963495045),(594,1751951388109856789),(600,572019281996062790),(601,5071211541165059919798140304507026),(615,990910679573102740),(619,9261364524272049627284),(627,999917878962077846),(630,140202229817479),(660,74960485199097312001990791),(734,9408924968811891458255),(735,123709488226454),(754,77380661380287484470419625),(756,441397847553171511),(792,13429734148748914294828),(793,13429788193594314162220),(794,13429788191944442740780),(795,1148557009375502556),(801,73752924623204367514050724),(803,1080994217999302828),(804,1135039063399170220),(814,15053047628335000698926),(815,13503584177088541343790),(816,13503584176538181550126),(824,1080995317645164718),(825,1144045712428351662),(836,2040043),(847,1022418282630906004),(863,140754200223925),(881,122060287959238),(891,101167352062100),(896,1031448024491663570),(897,1144052860663316666),(906,68726725238869),(907,1013427026496233641),(912,1153060608667254972),(914,9002880406064584867988),(924,4685968447312394502206),(929,1153061708313116862),(930,68916889132204192324452500),(938,1157494381789249600),(943,9445872495206566863053),(952,15101255815),(956,1751936540138848260),(957,122058542596243),(958,1769950938648330244),(959,1787965337157812228),(960,122058542899350),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(964,1842008532686258180),(965,125908847075509),(971,3252501),(973,3318037),(974,3350805),(975,123707407540372),(977,139102718173394),(979,91813382119474),(980,3350807),(981,3318043),(982,3350811),(986,3350817),(988,3252517),(989,3285285),(991,3350821),(993,3252519),(994,3285287),(996,3350823),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14794766178158820032578),(1005,37782916774043436552929324),(1007,3350845),(1011,3350847),(1012,129202415255684),(1014,9445831973245347668021),(1015,3252549),(1016,3285317),(1017,3318085),(1020,3252551),(1021,3318087),(1023,14942340130748496445506),(1024,14757800630218742456338),(1025,14610298737421724516418),(1026,123709823836367),(1027,9445872508951535780027),(1028,14757962780698666025018),(1030,7969605981075069919317),(1031,3318097),(1033,15053110685878018850874),(1034,14905536733288342437946),(1038,3318109),(1040,3187039),(1043,3318111),(1044,80273342496875),(1046,17114521813),(1047,106115154387079),(1048,92368775725188),(1049,1643872141999194156),(1053,1026900988382969956),(1054,954843394345042004),(1057,864771401797632064),(1058,1134987379439861884),(1059,1143994578694602878),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,631423777755100336306609701014),(1065,9445872477612233072813),(1069,140204712829121),(1070,1008886589873487968),(1079,7932928714643804070023),(1081,1148557009375502517),(1083,15053034108739421585474),(1085,100616656552071),(1087,9335065928322052685958),(1088,810728206269186100),(1090,37783101318059662709923844),(1091,572010485164728352),(1093,68726255427661),(1095,7969961822626411634854),(1097,9408979025203169960124),(1099,1053968221987332231),(1101,1153027620231151785),(1102,631425893227580086235621040293),(1105,66498890031610684440100996),(1108,307042076661112988414421516332),(1110,70730019589193056174588066),(1116,77077913385024565917687970),(1131,569517707998579925213238411432),(1144,563012080190726176),(1145,5192928284428129180262052457103510),(1158,604183958513249628683049336892),(1171,567041827846159105529970335794),(1173,5192928278685214803058177340702882),(1175,2150098844208105591415719610859524),(1176,8449437547608159846548),(1177,1117012568181407864),(1178,118759605059719),(1179,887309742778802308),(1182,9408893443614701092999),(1183,455617248347862551842482069598),(1185,633901773896676373164203933900),(1187,1116972980930379896),(1189,633901773527669425848832401556),(1191,32989040254996),(1235,631420148985217471730276384918),(1246,463924093772251215),(1247,9076653869361651949718),(1248,846777897163497605),(1249,69827377741886),(1250,51682885672982),(1251,68725181653069),(1252,69825297276990),(1254,134153372082354),(1255,9408812373322977894598),(1256,117109263868038),(1257,30225580658762184805892100),(1258,131401304367238),(1259,572024230469492798),(1260,1153061708313116883),(1261,67624126308374),(1262,66498447197157975984832644),(1263,1013432525396541492),(1264,51682885394454),(1265,8855473082259450224692),(1266,34088551882774),(1267,1148557009912430812),(1268,50583374045204),(1269,9408839395470833500310),(1270,140202229817554),(1271,103366240919692),(1272,116558367064148),(1273,17114259637),(1274,9002984002601855647877),(1275,972894631594729605),(1276,12416122944),(1277,495452590168531014),(1278,9445872512251077689564),(1279,12416622656),(1280,14563606612),(1281,14563606624),(1282,119309091897396),(1283,9408979022452780179644),(1284,9003002018649834406069),(1285,51682885673030),(1286,1148524018187550862),(1287,12950091770787864870978),(1288,9408979022454189686972),(1289,1148557007965921461),(1290,9408852909568586088641),(1291,1148541614803321025),(1292,98967388880948),(1293,12080578612),(1294,12416622712),(1295,9408979012007419617453),(1296,1139529467276443853),(1297,14563410004),(1298,14563410006),(1299,999917878961619079),(1300,106115690905654),(1301,1148519072331514006),(1302,1148519072331612310),(1303,12885721152),(1304,12415664182),(1305,7932955736791659724950),(1306,127008023134358),(1307,69827377872990),(1308,30240126828564),(1309,9335174032859279851704),(1310,135255031472338),(1311,572017632124526614),(1312,968383332164452484),(1313,139102651064525),(1314,47834460618772),(1315,119309897302080),(1316,139652540383328),(1317,69827377872958),(1318,12416122932),(1319,9445881522748867313852),(1320,118759605330055),(1321,609136019684333933426464112808),(1322,7932955736241568268438),(1323,572024229194113079),(1324,572025878461554743),(1325,1148541614467235975),(1326,9408979022453115945148),(1327,2435213424755130548228),(1328,9113790554088039424148),(1329,101167217688712),(1330,8633945523490613698722),(1331,9445818439364976746665),(1332,140753663434972),(1333,5132068673494926788620288161873952),(1334,139104663568468),(1335,12415664180),(1336,572019281995890736),(1337,262470492037476332793191841836),(1338,123314344747336099095494722),(1339,1098981675520925843),(1340,9002970478057333629075),(1341,6936804533563641110676),(1342,1153061705292906672),(1343,118761551216776),(1344,9076901584935490994326),(1345,77380587588826833874288788),(1346,7010591510957722353799),(1347,508942496181780497),(1348,1148541612990840974),(1349,7859141737249454235781),(1350,74357608731799434285858948),(1351,1153060609606779061),(1352,5192923329947815094563755007525026),(1353,117660160016436),(1354,9999908916),(1355,572019281996005438),(1356,12415582260),(1357,1053947328648847525),(1358,12416016438),(1359,1148555359906676919),(1360,101165002981511),(1361,1153060609002676412),(1362,454892702778163205),(1363,14295687315),(1364,945856537129287827),(1365,1139511873076895892),(1366,7010591510958125162646),(1367,118210453495989),(1368,30225949706249592599789572),(1369,9076770979995400429718),(1370,9408979023553500029150),(1371,972859992011604020),(1372,1013428677844189334),(1373,118757189025927),(1374,69825498669118),(1375,609133602681357522099328303254),(1376,11342733424),(1377,9408668240540568174742),(1378,382843355748802580),(1379,1153061707440652496),(1380,1153061709319774389),(1381,131399223705680),(1382,10134519894),(1383,968375087236669494),(1384,1143997327339405366),(1385,1153060605781278896),(1386,563012082607030332),(1387,118761551667348),(1388,118757323341969),(1389,69827377725500),(1390,1013431976714764493),(1391,1153060606586691772),(1392,118759605215365),(1393,6493952053811352813704),(1394,118759605215382),(1395,1153061709319749815),(1396,2271904730338006202848682145497134),(1397,9445881522749001547998),(1398,262473817100029646078455365636),(1399,1974507),(1400,32989040255012),(1401,262473514794756239832709087236),(1402,563012082606768164),(1403,572010484829143110),(1404,16980336855),(1405,463901001477644326),(1406,34088551882790),(1407,16980304085),(1408,1842001937495810054),(1409,486444291267928141),(1410,4990076947966431863398354908266644),(1411,1139511873076895891),(1412,138001528119390),(1413,5172593862300327173842513933123734),(1414,1139511873076895877),(1415,69827377856604),(1416,571992890495377446),(1417,90713266470932),(1418,140753260437630),(1419,1148555905367113890),(1420,562985691106377760),(1421,9445786914167316676770),(1422,508960090515308561),(1423,103912238432348),(1424,563003285440184388),(1425,563017029335531597),(1426,97311141642272),(1427,9002857885867559002276),(1428,120958897053836),(1429,67623992074260),(1430,563009333223923732),(1431,67627213692996),(1432,8633945525140149616802),(1433,140202498285778),(1434,9002839869819446468756),(1435,990895282047819909),(1436,1126004373065261234),(1437,69825297104947),(1438,436895898602676292),(1439,869299194036617277),(1440,869299194035675185),(1441,572010484829167686),(1442,9224227824150620070042),(1443,9445881522749001547966),(1444,1157564209166614592),(1445,563017031214735452),(1446,9408947464267556602022),(1447,120958896734355),(1448,936843841591451784),(1449,936845491127328910),(1450,563000534983155732),(1451,1031427680908943508),(1452,1144031964371361887),(1453,114358941237381),(1454,129202750898308),(1455,1031424932129874068),(1456,120960977436820),(1457,118759605059729),(1458,81919790981202),(1459,1013431976379195575),(1460,563017031214342189),(1461,623988277804311466755734274188),(1462,113260906021007),(1463,1153061707440685272),(1464,8449478083853298245780),(1465,123709823836368),(1466,136901949841586),(1467,33539064520742),(1468,1148539964663128218),(1469,936844941103079560),(1470,572024230469492830),(1471,9445854497301537136824),(1472,990895283725566097),(1473,631419243840446821342454792354),(1474,1040455223679320279),(1475,972895730301067411),(1476,5172593872878760172899240877768852),(1477,869298644079460476),(1478,9002857885867424759829),(1479,1053948428361777314),(1480,9445881521099733999809),(1481,60480052568102),(1482,123709353820293),(1483,828761847171096613),(1484,314470321470415540720478142508),(1485,463918594066268167),(1486,9002983986656991133829),(1487,91816603738182),(1488,9445818456959444811989),(1489,77379886400858658685976738),(1490,67627347927110),(1491,1153045214430691533),(1492,1153060607929024717),(1493,626468994951359375908892221589),(1494,77380144839928223479824546),(1495,1153045214162247888),(1496,14497022085),(1497,563017031214735420),(1498,9076870067985174544455),(1499,118759605059717),(1500,972894630654935133),(1501,103366442524836),(1502,9445602264933327036583),(1503,76473450475217251330351266),(1504,9445872513900345041084),(1505,9408708773487305965734),(1506,1148557009039884481),(1507,21104030009139818081447655068085469228),(1508,8855473099851636269140),(1509,999903582626168967),(1510,1031445275242807444),(1511,139104395993308),(1512,9408893443612687655074),(1513,9445800442560801079501),(1514,1135012671898681519),(1515,8523224525002509566087),(1516,999903582626168977),(1517,8117540287059636330629),(1518,1134976383651856436),(1519,1098981675319574697),(1520,9408852906269715611798),(1521,828762946816958503),(1522,100616589467780),(1523,572019282331623472),(1524,9408965512753543241791),(1525,9445602261634725044374),(1526,56631627399206),(1527,77077913385045457242562722),(1528,972895731106373767),(1529,77379886400858658216181922),(1530,118209849516195),(1531,132506252386497),(1532,9335106449725394895010),(1533,824257697989820468),(1534,73752444949314401467441285),(1535,869295895434543254),(1536,118759605330068),(1537,633902378211998707192077582498),(1538,860283745827127432),(1539,1747442840008957956),(1540,9445818439364708311213),(1541,633902378211967181993612247202),(1542,563009333827960868),(1543,1080994217999302821),(1544,9445881522749001416894),(1545,869298094524989503),(1546,123314603042287727034376258),(1547,508967237811044429),(1548,9261373529272213880982),(1549,1148555356550946997),(1550,7584178224),(1551,968371786755506323),(1552,14429888659),(1553,1080994217999343788),(1554,34088551628819),(1555,972891882010476677),(1556,53332421550148),(1557,311992929976338370547801489474),(1558,140204712845505),(1559,1080994217999442092),(1560,4501496501875354673202),(1561,70729281737446155435212962),(1562,1139531666433941652),(1563,120960709206197),(1564,47832447107091),(1565,981897982156210240),(1566,69822679752751),(1567,114361021636741),(1568,9408979023552426025150),(1569,121501739794452),(1570,626473226745202394264494555156),(1571,1148550409084174512),(1572,106115154485424),(1573,8634058123376835305605),(1574,792728651904909447),(1575,90713736257556),(1576,508960089911697440),(1577,118758598426772),(1578,508966137896763471),(1579,122060287959175),(1580,563012082607079492),(1581,138553766846531),(1582,16912310332),(1583,572025879736918076),(1584,4612194980717128228900),(1585,1010196855527141268650463993922),(1586,17614096554156082120664081284723015724),(1587,38085074315869460290191404),(1588,8389484636),(1589,1108004270019068039),(1590,1393962650317358500624415881583126218140696582),(1591,972895730905170070),(1592,68725651243067),(1593,69827176046639),(1594,6174711875),(1595,69825296998447),(1596,307042983687519092713074475052),(1597,549493036447842323),(1598,127008492937429),(1599,117110941868213),(1600,1108007568553975958),(1601,9408979023553701462238),(1602,13503584176538181550119),(1603,7181475876),(1604,1139542110049312935),(1605,30239858483222),(1606,549495786166698034),(1607,68725651152941),(1608,2435204416456364179460),(1609,68725651284027),(1610,56631425687559),(1611,59380540940324),(1612,463924644199129120),(1613,860257356205662311),(1614,59380540940356),(1615,1139516820879220900),(1616,9482446177196128600118),(1617,55531578957860),(1618,8523702366),(1619,69825297129531),(1620,8117382613242311696448),(1621,1157494381789184064),(1622,454917444675936324),(1623,9445881516150925017278),(1624,134702322122836),(1625,56631627014151),(1626,563017030409003053),(1627,4501496501875354517541),(1628,37782953708079925550268453),(1629,563009333827764284),(1630,99517144940692),(1631,123314455468331288261861442),(1632,8523224525002509721750),(1633,127008023158934),(1634,7932969250889076744342),(1635,9003002017000365523125),(1636,9076766462650871070886),(1637,972895727079120967),(1638,7181475908),(1639,69826370846779),(1640,9076748448252428738710),(1641,1148557009375109293),(1642,1085481321462112396),(1643,9408979020803512697013),(1644,9076653868811560337447),(1645,70730204196258027511496836),(1646,77078097884006443927437474),(1647,2271899778577775274351287710793772),(1648,972878686729674885),(1649,981902380337037398),(1650,9445602263833748349104),(1651,21103644601263457654040081686669410348),(1652,1139547059999326328),(1653,631423777865834847792350462114),(1654,972895729361526931),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1657,73752924434039987816964244),(1658,1148547110549233788),(1659,563003286044188704),(1660,436899746557460497),(1661,8892384591956164354210),(1663,1098981675520925859),(1664,9261364504478491115668),(1665,869295895300309140),(1666,1098984424299995299),(1667,1080983771162443888),(1668,118211795656837),(1669,68726725247067),(1670,77078245480481981489201327),(1671,1108004270019068111),(1672,1139523418284261516),(1673,633902378359595187678180262094),(1674,972890232742617221),(1675,572025879736934462),(1676,116558232862804),(1677,1085481871150817420),(1678,9445881521099734130863),(1679,123155436830816),(1680,792713258406576263),(1681,1026922432013566006),(1682,1013431976446263501),(1683,9408965512754617835710),(1684,1468220762757849127),(1685,33853944789819434383802372),(1686,9482761497347282698409),(1687,463906499438460975),(1688,463901001544548359),(1689,572010485164728400),(1690,292766964148076561),(1691,463924642990972935),(1692,16174809152),(1693,563017030878896181),(1694,572025879535558743),(1695,76473560971029160861778068),(1696,230282539526695494737429979142),(1697,123707206213780),(1698,101165137199237),(1699,1153045214564909263),(1700,140752589619407),(1701,572025879736934494),(1702,5192928283521803777459651633201326),(1703,118759605043345),(1704,1058447078844432468),(1705,92368775749764),(1706,7969822201691040301188),(1707,118759605330088),(1708,118759605313669),(1709,633902378470239620021729198242),(1710,11275526276),(1711,76473782561672966145056988),(1712,9445881521099398504670),(1713,9335065929974743072916),(1714,571992890495377430),(1715,92369379704964),(1716,4612194980715181908021),(1717,4612194980716792520757),(1718,9076798002144061571255),(1719,131404995559591),(1720,9408979023553499766974),(1721,1153045214430691535),(1722,855780146803818641),(1723,120958896939141),(1724,563003286044188752),(1725,508966138030718993),(1726,950348591616041092),(1727,508960090381090833),(1728,815249950120132740),(1729,136905774923902),(1730,756685011478978694),(1731,92369111359625),(1732,118759604945031),(1733,71032361724554553219096609),(1734,92369111269508),(1735,118761685311583),(1736,572011034853392434),(1737,8449455563656138211476),(1738,118759605043335),(1739,1148550409084141744),(1740,26296571794562482562048004),(1741,631423777164660390964994629766),(1742,7859159753297432559764),(1743,869299194036617389),(1744,11275509894),(1745,1031445275444158612),(1746,101165137272965),(1747,423386199232012307),(1748,9076798003793396162695),(1749,4685981953163004616783),(1750,77380661348778230601416866),(1751,76773910812999653366964319),(1752,1153061705292841129),(1753,1035925232349929606),(1754,1058467970974933173),(1755,508967236401635345),(1756,563000535318634528),(1757,1153054010859307224),(1758,1153054010859307223),(1759,869295344739205270),(1760,959367887847833764),(1761,9003002018649834406021),(1762,123707407540374),(1763,1139534415213011140),(1764,562985691106394148),(1765,118757189099655),(1766,549493036112338997),(1767,101167351890056),(1768,9445881516150320775343),(1769,9445881505702812704918),(1770,571992890830938160),(1771,98410317651988),(1772,97311141642300),(1773,140752589668572),(1774,120960776315013),(1776,94294077224445336403391048912892987858681093609930758),(1777,9003002018649833898131),(1778,9445881516150522241214),(1779,1013431976714764433),(1780,423386197419933718),(1781,981901280825409620),(1782,77077913385017968378003601),(1783,1148550411231887568),(1784,77380144857966262831538351),(1785,62127776063527),(1786,69218973125734253294755900),(1787,1153060608667254977),(1788,999917878962151559),(1789,9445872508949119828137),(1790,9445881516148374569129),(1791,1148550409084141737),(1792,972883633726734484),(1793,972878685924409492),(1794,98410451886118),(1795,1153061708514320574),(1796,3800484190580992688135),(1797,959359089606967428),(1798,1085491220154384600),(1799,9335065929974743187604),(1800,76473782561666368001384636),(1801,990910677895004293),(1802,1148557009711145135),(1803,9076770979996205965462),(1804,828755250236260497),(1805,9002984002601856114836),(1806,562985691710398496),(1807,8523251547150365376678),(1808,2292182188181463838263381710028846),(1809,83017289097266),(1810,1013431976446263389),(1812,47834460635158),(1813,9076798002144061571207),(1814,1153061707440685263),(1815,9445746396616225063119),(1816,122058542530695),(1817,4686035998007800373303),(1818,81917643235378),(1819,123709823844559),(1820,2576128490155799620174094440783916),(1821,15089819494550180372486),(1822,1148557008301613246),(1823,1053966022494265479),(1824,968389931314954423),(1825,5192923331761572821935160869372066),(1826,170161456337575601869779096912309474443270),(1827,104465886945446),(1828,563017029805056045),(1829,117110337773716),(1830,101165137297553),(1831,15053110685878018891834),(1832,131957436235919),(1833,563000534513369133),(1834,391858251249369095),(1835,1468229559052197894),(1836,2515298598550835422096582739853378),(1837,772470550095933517331647990608296416822087462681416089604),(1838,563017029805154349),(1839,109407715909654),(1840,81919790997589),(1841,18777495625973433720823837405930176548),(1842,563003285574426644),(1843,69826371084375),(1844,572017629976780822),(1845,8523395679932774809762),(1846,68010268680583492544380948),(1847,828762948495523990),(1848,117112082702469),(1849,631424986976139899957829845014),(1850,9335178535359059173437),(1851,9002961468658854166676),(1852,2150158273189152981948456065581074),(1853,42540427933790804778689814218281549996),(1854,9002984003701568602245),(1855,76473782561602588071436305),(1856,2576128491667288936085707345477676),(1857,972883633726718085),(1858,1148557008301703351),(1859,815244451354149009),(1860,101166412382356),(1861,101166412365847),(1862,1153054010859290837),(1863,9076811516241478312086),(1864,62128648724528),(1865,53332622811168),(1866,9445881522749001416767),(1867,572025878327337013),(1868,136349442162808),(1869,30830043577577798159613956),(1870,1135008822265348150),(1871,12876304794493026664514),(1872,262463237744553761983627837444),(1873,1747451633954234372),(1874,2150158272886700134584118252052486),(1875,32038674285319895036256262),(1876,572017631654699070),(1877,572017632325853246),(1878,972878685924409479),(1879,1008926177124515936),(1880,262470492037476332790507159556),(1881,495452587550883862),(1883,2535563674273558801107693089439788),(1884,130306893258900),(1885,262472305979671137239970709570),(1886,247607957346947703477347958790),(1887,21104029996757394931255398484823957557),(1888,572024230469533775),(1889,9002857885317668872356),(1890,2435204417556077133828),(1891,119687567288493311217205314),(1893,5172633493308538258687149508755618),(1894,120960574849172),(1895,14765695109),(1896,8117540287063663362181),(1897,1058446529088241735),(1898,7969889745238882320518),(1899,972894629849530501),(1900,1153045214564884688),(1901,572008833883758630),(1902,563003285440184340),(1903,8671010168207565119543),(1904,9335065929974877429893),(1905,118759605330056),(1906,972894627433259077),(1907,262474119257666047147430658054),(1908,1324119320187691014),(1909,123707407655081),(1910,1153027619761291433),(1911,9003074083391570214949),(1912,1058464114294644791),(1914,103907406004244),(1916,454910295165779973),(1917,129202616582276),(1918,8670784959095850025094),(1919,12148088982),(1920,55531914371117),(1921,118209648074888),(1922,4169450602750804729904),(1923,15089914069593136472110),(1924,17614238568164229386743457245607403566),(1925,1098979476296319140),(1926,9076901570639759335590),(1927,101166412357777),(1928,32989308690468),(1929,572024229798355023),(1930,123709488275664),(1931,122407539720160235898421252),(1932,1373634171439726596),(1933,15771967600),(1934,69826370871355),(1936,1153061709319774424),(1937,9335178535360133824705),(1938,68726725271643),(1939,1010196855158174857030877593632),(1940,68726724976693),(1941,15771967590),(1942,8670730892807087308862),(1944,2150158270771006118243477641109550),(1945,508967236401504301),(1946,62129789599789),(1947,307041169819187842248950251586),(1948,21104009714348698342952134173939826754),(1949,1013431976714739920),(1950,307041169819187842248950194242),(1951,32040297616812779986280454),(1952,1148541612991119536),(1953,563017031214809165),(1954,563012083211083856),(1956,14905541226988472623148),(1957,123707407384724),(1959,4685981961960171290686),(1960,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710907,get4 s2710907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c6c54b833b1b69 0x9fc07f8cc1132e 0x106420a859b0b32 0x2e44d7856d09b2) (w 0x7824bec8c705b6 0x25f4480828901da 0x10542cd859906e6 0x26bc2b684d90832)) (q (w 0x3bfa0f0c8c70172 0x10664e2841581da 0x78448d81c512b6 0x2e44d7856d118e) (w 0x166634685e283c3 0x265c4bec64d16fa 0x15b472385f9033a 0x3b4c57b49cb8172))) (q (q (w 0x272c19d89c9152e 0x272e78d80b90ada 0x1df4185817b0525 0x177c0d287c10f96) (w 0x272439b8af7043a 0x2c441a180ef01e2 0x24ec30582730512 0x5ee05c856d194e)) (q (w 0x231c0bd89cb1201 0x5ee0f088e5135e 0xe3c1cb832f0ed9 0x1a2405c859b017a) (w 0xcec79641e185c2 0x3c6c4d7867503c2 0x231c05c89af0ada 0x38620bdc17b1236)))) (q (q (q (w 0x2a3473f886501b2 0x391c51681ab0d46 0x1b6430d836d01fe 0x268c48d88c705a6) (w 0x2e43938b150e96 0x1a244638d2d02f6 0x166c0bd8727162a 0x1ac6a241e18172)) (q (w 0x231c4178a8d135f 0x784167835b01fe 0x2e0a0f0c17b0db2 0x76c0ce82af1cbe) (w 0x76e30c81e51142 0xcd478789c116b9 0x219416d80db1d0e 0x186c3628e7f118e))) (q (q (w 0x2920f2c0b911ca 0x3f43f4807b07e6 0x2194787806f1d0e 0x2e405e81611b16) (w 0x3bf4785461985b6 0x1a6c35480f701fa 0xcec432873f1d0e 0x186c1c1837f0492)) (q (w 0x246c06d817b0c2e 0x31846a848a185b6 0x2d5c14e898b02f2 0xb6c30c88a10606) (w 0x26ac3bb80db118e 0x23942cd89a303ca 0x79605c86891236 0x79230cc53919f1))))) (q (q (q (q (w 0x88433f41e595de 0x1bb42b588849143 0x268c387871109be 0x32f43ac830301da) (w 0x2f41b08a7d071e 0x14dc24d84bd05b2 0x2e467a81c512b6 0x14dc4f484bd004a)) (q (w 0x231c0e2895b0936 0x23940f28cf501b6 0x1dfa0f2c17b0172 0x30e46f489cb81e2) (w 0x2e429b80ca951b 0x1694631870e95df 0x1de43c4879515de 0x182c61c8de901e2))) (q (q (w 0x1f3a577c0b91276 0x1a6c38e4b15867a 0x1f4a5aec74b0e7a 0x18043c2898b02fa) (w 0x138c4cb84a307a2 0x182c15781db09be 0x8c463817b1276 0x240413982950526)) (q (w 0x30a20edc1e503c2 0x32c23a8c151562 0x7d40be87950d02 0x1f3c3bc8789048a) (w 0x30e46f48a8d01e2 0x182c19e834103b6 0xa5414980231276 0x78448082730172)))) (q (q (q (w 0xebc21741db83ca 0x200c53a8c150c42 0x126c34c89bd0dea 0x69403b80cb0b76) (w 0x1f043c887950fa6 0x1de43c487850efe 0x3c40778ebd0efa 0xacc1228249047e)) (q (w 0x182c0ed837d15fa 0xa5414980231276 0x78448082730172 0x1de4638f1b03ca) (w 0x29d43c280c7097d 0x34bc4de87d50fa6 0x9cc05c893b0c16 0x76e0778f2b0936))) (q (q (w 0x256c24d89c51caa 0x1dc207830b060a 0x7940f0890104e6 0x1d3c53e4077918e) (w 0x10be05e8aef1356 0x10bc0ce80730395 0x246c170817b017a 0x8c0bc88c700ee)) (q (w 0x240413982950526 0x29f2217c1e503c2 0x2cfc2174791817a 0xb843c887591346) (w 0x2f403b891b06c2 0x60a03bc8c702f6 0x1ee440484a3191a 0x1f4c3e781d50f0a)))))) (q (q (q (q (q (w 0x1a02217c93b0c16 0x9140fa83830b42 0x262e0d08b9a8f23 0x265c3bb8705085e) (w 0xcf41a08edf0e86 0x1c9c2cd86170676 0x8c2b3856502f6 0xa4c4d18791052a)) (q (w 0x79403b891b04e6 0x2e40f089010d12 0x188458180ca885f 0x1de475e8ec70f2a) (w 0x167c07880ef0efe 0x1e44217837f0566 0x1dc49d860b1346 0xa5414980231236))) (q (q (w 0x78448082730172 0x3adc0c1442f83ca 0x29cc3e785390f72 0x1e4605c893b0c16) (w 0x7ac729859f0705 0x1d0c3a589ab0f22 0x185c19d833d0682 0x2a3605c856504e6)) (q (w 0x3c40778f190499 0xacc10981eb02c2 0x2a341be837f15fa 0xa4c011842f0cea) (w 0x9cc0bd893b052a 0x15ac0f281e11202 0x2e448d80770ace 0xddc6288a72849b)))) (q (q (q (w 0x2e449d860b0682 0x10bc0ed82b2885f 0x2e42b3856b04e6 0x103c4ad83050616) (w 0x76c5ae89a283b7 0x26ac4ad849b1caa 0x934181830d081e 0x185430b861b1236)) (q (w 0x784480827302f6 0x1dc2b288c703ca 0x60c3df887683b7 0x24ec5d9870d0e1e) (w 0x86411085e2849b 0x93434686ef0f22 0x1d644d185670ad6 0x265c3a1874f1356))) (q (q (w 0x186c2b287470daa 0xa5414980230c2e 0x2f403b838f0606 0x76c170817b06c2) (w 0x240413980b9118e 0x394a217c1e503c2 0x182e0fa81eb1e0a 0x1bbc158819f0f21)) (q (w 0x8c305824d085e 0x26ac4cb82950526 0x1d3c36a83031346 0x1d0c3a3838f0eb2) (w 0x159c0ed836105c2 0x231c03b85650ad6 0x78448081e504e6 0x2f430b861b02f6))))) (q (q (q (q (w 0x38409540778172 0x8cc00787a482f7 0x104054802303b7 0x253c4f28afd0526) (w 0x1bc78188e504e6 0x24ec1bf816110ca 0x1dc4b68ef10172 0x79627f8e0283c3)) (q (w 0x186c35084991889 0x18143ba424d8c2a 0x1a6c36b87ed085f 0x166c27f83dd09d6) (w 0x2e605c86891236 0x21bc0e582711625 0x18c05e82d30356 0x93405c87e8817b))) (q (q (w 0x25b406180d9019a 0xc344d5830300ee 0x2e648d840f12b6 0x2aa2126c4ff18a5) (w 0x1ac092440f895e 0x185627f8ae48c17 0x231c03b82e112da 0x186e06c8efa8c2f)) (q (w 0x792344c53715b5 0x25b43c8c2db01b6 0x186a3f4c8c700ee 0xb4c0f280c3017a) (w 0x2f6463807712da 0x24040f080b90499 0x25b43f488e5017a 0x185c48d88c700ee)))) (q (q (q (w 0x1de03b896d0202 0x19fa05cc0c70efd 0x215205ec4550896 0x10c76241e18116) (w 0x186e2c48e848c2f 0x1a023f4c3d109c1 0x2f023f6c9c70c4a 0x12f2432c761066a)) (q (w 0x1a62437c3af195a 0xf4470448c78a3a 0x198c36a8aea91cb 0xffe1ff853e8cc7) (w 0x1c3a480c5f31185 0x200a48dc5330dda 0x3a4c2d384490a5e 0x24ee24d85a909ba))) (q (q (w 0x12f24adc62d0e19 0x29d44b6c407075e 0x9f6178827c932f 0x1c324d1c7e10699) (w 0x176c34c49ab8dde 0x2bbe33d89a0951b 0x1d1a581c3430e65 0x10945584acb9596)) (q (w 0x2cfe2f788c29627 0xd0c73485df056d 0x1df413688230aee 0x9243404b5d889e) (w 0x237430d88ec9707 0x1f725cdc8d111d6 0x300a3eec31503aa 0x101a5e0ccdd0656))))))) (q (q (q (q (q (q (w 0x15c42b986eb1ea2 0x2cf61d78b3c9807 0x3116185817d0531 0x88420387e70695) (w 0x256e187895a98c7 0x1d12564c74d1591 0x1d1616c80db064e 0x2aae06d82cb1555)) (q (w 0xf7a656c2cb1585 0x144456c4cc18df2 0xca43b2839899bb 0x33d47a089ba99eb) (w 0x2aac4844cf985b2 0x1ea400080f299fb 0x10940238a7515e6 0xd6c15f4d518a5e))) (q (q (w 0x2f8c54b4d8b859e 0x2c241c94be392fa 0x184434c4b098e3e 0xdbc5ec4db58c26) (w 0x1124228867a97b3 0x382616c8cf49bbf 0x1cd422886f1080d 0x114479b4e278e6e)) (q (w 0x397e39a87370de2 0x1f3a742c3590725 0x3a4e4e183110692 0x1ffa75ac08b00b1) (w 0x2cec398827d08a2 0x1cd213ecca50d22 0x362a59dc6f305d6 0x1fc41da4eb78db2)))) (q (q (q (w 0x1fc6212853f1036 0x2bcc3f583cd02d5 0x1fc43848699076a 0x59c34c416b884a) (w 0x1fc619788ee8fd7 0x18d2764c2cf0251 0x14cc4014ed38856 0x15644894edf8a76)) (q (w 0x3bce1848f109de3 0x13021ffc3f707fd 0x204a589c4bf1626 0x1a6228ec51d05de) (w 0x238a77bc2b105ea 0x18dc4734ca99952 0x3bee47688df11d6 0x12f426e80250c2d))) (q (q (w 0x185e023849b138a 0x304277ec2d90539 0x240c32086d906ca 0x1be41ef871b114a) (w 0x25fa781c0770d82 0x2b9a782c74d0e96 0x3c2e47d898d0e96 0x19ac68383231c21)) (q (w 0x1d1c09c846b1ca2 0x1b641b6815b02be 0x3c0c3a588a51206 0x1dc37c8f0b0d82) (w 0x1d2c07f89029c23 0x38467858e111e06 0x36ea627c303189d 0x15645344f038a22))))) (q (q (q (q (w 0x3c4657388f89e17 0x244a78cc7611e05 0x1a0278dc7610ec6 0x3a4479b4f1f884e) (w 0x3c4678889849d23 0xce2ea8033040d 0x81e05e85191d21 0x3a4660a8f1f080d)) (q (w 0x16ca78fc7651309 0x5cc15e4f2b8ab2 0x1d344894f2d82ea 0x3c7c4914f2f8e9e) (w 0x3bc0594f1f9e5e 0x3cbe78189128167 0x3d0636c835b0e81 0x1e9422780f309c1))) (q (q (w 0x126c71d800f080e 0x3ce06280c7008e 0x1faa3d2c2cf1785 0x1ef23f5c7290c9a) (w 0x240a7a3c3b50fe6 0x30927a6c8f90ec2 0x941364c2581de 0xb645c483929ea7)) (q (w 0x1dc1aa4f5580ee 0x79e03b81e686ab 0xd4a479c07711e5 0x1dc44e435380ee) (w 0x2c1603b8b04913b 0xc8a58dc0771635 0x1dc18f432380ee 0x2cc603b8b30863f)))) (q (q (q (w 0x2e8a5c7c077171d 0x1dc5d64ba380ee 0x2a6e03b8a9a975b 0x2fca1b2c07706c9) (w 0x1dc5fc4bf380ee 0xc8603b832097f3 0x269a605c0771815 0x1dc00a49a780ee)) (q (w 0x2a4603b8a90802b 0x6212ec07704b9 0x1dc00e401980ee 0x24f603b893c803b) (w 0x33aa625c0771895 0x1dc4564ceb80ee 0x2e2603b8b88915b 0x22e267dc07719f5))) (q (q (w 0x1dc5f748b980ee 0x2efe03b8bbe97df 0x336a1afc07706bd 0x1dc4954cdb80ee) (w 0x225e03b88969257 0x2f426d6c0771b59 0x1dc7214bd180ee 0x356e03b8d5a9c87)) (q (w 0x37b2532c07714c9 0x1dc71f4ded80ee 0x82e03b820a9c7f 0x3b2a619c0771865) (w 0x1dc5854ecb80ee 0x2c2e13c8ef680ef 0x3bde01280471921 0x297a6e7cdcf1211)))))) (q (q (q (q (q (w 0x21127abc0470152 0x8ac5984f5981ee 0x1d6c16c8f55072e 0x940238af29eab) (w 0x3d567aa87429eb7 0x36b27aec23b071d 0x544404f5f8eb6 0x3d8e36489cc9ec3)) (q (w 0xe0a7b2c44f1855 0xd043e94f6782ca 0x3dae3d2884c9ed3 0x2e5e6068b970e21) (w 0xc4a383c7071861 0x3cbc48e43138f06 0x110c75c86469863 0x3cbe0a68cd70e46))) (q (q (w 0x191a18bc1f9062d 0x16bc38d84930912 0x1b143a686f9143e 0x5400e884c9edb) (w 0x32b408c85b29edf 0x24ac0b881730546 0x9fc362874d143e 0x1b1479741198596)) (q (w 0x3caa495c3350df2 0x644274cad8a22 0x26d2797c015003a 0x36c4954f719e32) (w 0x1c440f881809ee7 0x3bb27bac61f18c2 0x93c5c54eed84ca 0xc645324b8b8726)))) (q (q (q (w 0xd843ad83970726 0x1d6c3ac897e8633 0x3de6302891c9eef 0x187c7bdc2910e21) (w 0x1ee47ba4f7d98c2 0x3a9672a8ea49eff 0x22e47638f7f1191 0x233459083b1075e)) (q (w 0xa2c023849b10e2 0x18b437787d49eff 0x2cc4388870f0422 0x21240c6829d0606) (w 0x229465e80f701fa 0x2c841d784071bfe 0x26ca7c0c0470936 0x27fc7c08cab1bfa))) (q (q (w 0x21140c68d029f03 0x3dd465e80f701fa 0xec41d78ec70f72 0x126c0618f81097a) (w 0x159c2b5828b008e 0x340e4f489ff1efe 0x2e265c4875b1ea9 0x25fa7bfc871117e)) (q (w 0x3d527c0c8911172 0x3e046fe88a506c2 0x187c5cb4f559eee 0xd843ad8b8a972f) (w 0x3d545cb898319f2 0x27fc6818e611efe 0x3df44644b8b8aca 0x23344588dad0eb2))))) (q (q (q (q (w 0x9cc72a4cf990e2 0x49407f89031a07 0x31476380730efe 0x2c8447383b1075e) (w 0x11c24d8cab0eb2 0x22946d64f558186 0x3d547becdfd1b5b 0x3dec7ba4f558aca)) (q (w 0x241a7bac61f18c2 0x1cc09280ff1a06 0x1ee47ba88eb1c76 0xec41d78ec7080e) (w 0x126c67c8f55097a 0x15ac5c580470aca 0x3a925c5c0c30ace 0x28c446682731116))) (q (q (w 0x126c5c582e114de 0x27a42b3856b008e 0x21c47af88be9717 0x3a967bb8f7c99f3) (w 0x3c94615844b18a9 0x1e7c4c14c558c3e 0x12f41d78c551eab 0x126c67c8ea5008e)) (q (w 0x33e60618b8b0aca 0x1d6c62a8f031191 0xb8446688bf1116 0x239a752c0470aca) (w 0x33e44f44dfd9bfa 0x24725c5cb8b1d4a 0x1ee47ba8cf99a72 0x39941d883af1d8e)))) (q (q (q (w 0x2484023849b1642 0x24743ab8c309a73 0x11c2b2888b18aa 0x2e2c4908d391226) (w 0x30c66818e3a9717 0x3dd469cc6051369 0xec41d78ec70f72 0x11c24d8b211cca)) (q (w 0x30245f94ea5919e 0x1e7a604c76b04ca 0x27a446782e10186 0x26ec4918ea5130a) (w 0x2d947bf4b8b9716 0xc941aa4ea58936 0xe4a781c3970732 0x93c12c8b3106aa))) (q (q (w 0x31445794f039e06 0x85c3ed4f75873a 0x22143f6867b191e 0x1f6e012839d15e6) (w 0x26d27bdcf750b42 0x109c1c54f7d8bfa 0x1c3c38882110dde 0x1f4a7bfc303171e)) (q (w 0x1ecc18481630482 0x7400c8f609f03 0xc0c48d8f7e9f07 0xe6412c83549eff) (w 0x3dec4644f858726 0x3a942b585671172 0x21c42b2828b13fe 0x126c25f84bd004a)))))))) (q (q (q (q (q (q (q (w 0x2e3c3438c469d4b 0x1d641b087430cce 0x2bca343c8710aca 0x3dee01280470fda) (w 0x1dfc3c28f811d79 0xe3c51882731a06 0xd847bd823b191e 0x15ac2b38f7f1eea)) (q (w 0x12f40128871008e 0x3dfe24d84bf018a 0xe5411d87ed1561 0x394c75e83610606) (w 0x2f4445982731a06 0x23247bf88bf0eb6 0x3a9445880c50d0e 0x233425f84bd004a))) (q (q (w 0x2e2c24d8871119e 0x1ac42447ed808e 0x8c465e81cb01fa 0x1aa435783550e8e) (w 0x299415183251662 0xa7c0c786c916e2 0x15944c688a5087a 0x24c444a432585c2)) (q (w 0x264221ec17502e2 0x24c624d84bd0fb6 0x1aa4357861d1595 0x1a7c15185d5070e) (w 0x24c40c786c916e2 0x947ba85a11e06 0x15ac2b384bd075a 0x10f414585650936)))) (q (q (q (w 0x24321c3c2e10186 0x1a7c18184bd075a 0x260c0c786c916e2 0x2e2424d838712ee) (w 0x159417080c3087a 0xe1c6ff8324870f 0x39ca192c0c305c2 0x3b407e86a913aa)) (q (w 0x4dc0ad815d0602 0x98c12c8a65162e 0xd84170838f049e 0x1c442138af28603) (w 0x159c59083010606 0x11c2b2849b0ad6 0x36b21c3c9b3114a 0x239c06383871eee))) (q (q (w 0x36c21c3c2e10aca 0xc941c3875904ca 0x23aa1c3cb8b0fda 0x126c180443d8fb6) (w 0x24c612081628fb7 0x109c2038a730f6a 0x1c3c3888c8f0dde 0x947ba80471ef6)) (q (w 0x1da3dac49b097a 0x7ac7484acb81fe 0x340c1498e3b1d7a 0x2dc6062849b04e6) (w 0x2dc41b08acb120d 0x1f6c18187b50656 0x126c25e82e1008e 0x1ed41b08b408fb7))))) (q (q (q (q (w 0x4c00b88451ef6 0x168421e87db0036 0x159c25e80251eea 0xb842b2849b0ad6) (w 0xe1c5c587ed064a 0x10f63cf88dc870f 0x3a2c27047b585c2 0x14842138c2b089e)) (q (w 0x11c25e870f0e22 0x1594180830305c2 0x3d7c4c147db8936 0xe1c17085650fb6) (w 0xe4a3edc7ed0186 0x3af41818acb86c2 0x21341398d031ca6 0x224442287a50eb6))) (q (q (w 0x5d4009801702e6 0x1ed406287db0036 0x2e2c24d8325070e 0x30c3f682e1008e) (w 0xe1e7be8992864b 0x1db47bd823b1635 0x1b842cd856b0ace 0x12f433a88af05c2)) (q (w 0x2e2c3f689bb070e 0x24321c3c49b064a 0x26123d2c69f0606 0x30c19283870f3e) (w 0x3daa192c7ed05c2 0x5d4009801702e6 0xc944f443878036 0x1b243d2829c864b)))) (q (q (q (w 0x2e2c1928a2e8f4b 0x1e960c787a4864b 0x1d023dac36d00ed 0x3fc1b68a2d0d5e) (w 0x24c43e747db8db2 0x366c0af47ed8f66 0x3fc1b68a2d1c32 0x15da486c6d910f6)) (q (w 0xe4a498c3f707f2 0x25b23f8ca290fe2 0xa9a4b6cd031c76 0xe3a5a0c6c51a0a) (w 0x2e2e1a98b8994ca 0x38ec4588a6f1681 0xd741d783d1080e 0x1b5432584bd1186))) (q (q (w 0x126c1b08c410e86 0x15ac3a780470aca 0x29925a0c0c30ace 0xa74150889d0502) (w 0xa06362832919fe 0x29f47c2831d14c9 0xb843a78875113b 0x31044b687f09883)) (q (w 0x30c5a082e10502 0x1be47a080470936 0x15ac2b283250e9e 0x20c23f8c9e90ace) (w 0x38fc4b6c015003a 0x16dc2a2847f1683 0x22fc28884031752 0xd5453283969b37)))))) (q (q (q (q (q (w 0x22763a7889c86ab 0x30c44e879f1121 0x1fc46cd84bf05c2 0x1594192874f0936) (w 0xa9e4ff82a68fe3 0x3b1c60a84270cf5 0x1a1c3bf87891192 0xa9c45880c51a06)) (q (w 0x12fc25e80c3004a 0x22cc1b087430c96 0x3d04023849b10e2 0x159c2b2874f0df2) (w 0xcbc1b0889a854f 0xc9415386878e9e 0xcbc2ac8a06854f 0x230445f8d9b8d82))) (q (q (w 0x22446cd88949b5b 0xa9c6d682e1113a 0x211a153c3250fe2 0xa7414180fd031a) (w 0x39843f8c2a1197a 0x233c17086c50652 0x373c681877e9b37 0x12f41d780731d8e)) (q (w 0x31c06180470936 0x18044c94dad818a 0x233c1708dad1b63 0x366e4f48d9b11da) (w 0xe4c0a482fd14c9 0x30c197855915a6 0x261478f82e1115e 0xa7c37e8e7a85fb)))) (q (q (q (w 0x93c4298a651522 0x1b141948cf514ce 0xe4c1a88a64853f 0x29941c648538732) (w 0xe36429831d17f2 0x233c6cd82fd097d 0xa9e192849b054e 0x374217ecd1d1815)) (q (w 0x33d61908a6786de 0x334c17e86a90542 0x72a17ec6c50df2 0xdbc739822b1912) (w 0xa7415183210d52 0x3f4421806b031a 0x1b1465e80ed01ee 0x322649186f910fa))) (q (q (w 0x12f420383af145d 0x24344778d031c76 0x126c0618c8911a6 0x27a449188b51216) (w 0x2ddc2ed85e89913 0x7b412086610fda 0x2dc4748867b02c6 0x21043bf8cab0b56)) (q (w 0x31c06287790f5e 0x101c213841f075e 0x12f468184bf1c76 0xdbc0f345e98936) (w 0x1d0c32082e919a7 0x7b43258a4f0fda 0x3a447ba867b0606 0x17a42fd891d16e2))))) (q (q (q (q (w 0x107c21389150d82 0x38ec3bf8407075e 0x12fc25e80c7018a 0x32245378a311a06) (w 0x159424d856b0ace 0x21f448583250e0a 0x302a2f4c2a71246 0x61c21f86471c2a)) (q (w 0xa74527871f0d52 0x1b1437c8b570542 0x2ad43418a829217 0x1c7c390869b0d82) (w 0x1c6a341c5b50df2 0x2ccc34d8c3b086a 0xdbc71e8c11086e 0x16d434183230df2))) (q (q (w 0x244c25f80c31de2 0x21f449185e91e3e 0x159424d8325054e 0xc9634d8a60854f) (w 0x322a2f4c49b1861 0x30941c0877f01e2 0x36e43e94a4f8682 0x2ad61b98d2c94c3)) (q (w 0x293c530cc9314c1 0x322646688b31863 0x27cc68ec0250c0a 0x107c2d08ec70ffe) (w 0x31d44f485670ad6 0x1b843bb849b097a 0x20c2696c3730b36 0x37b407b80fd092e)))) (q (q (q (w 0x366e43888551c9a 0x1a6440a862d0e21 0x6942ee87d31eb6 0x30e41a0833d06ee) (w 0x324002827b184a 0x3b1c3ff87970f86 0x36b601285670ad6 0x373e0c6807b0079)) (q (w 0x16ac0b086051b35 0x1ddc4f480c31a5a 0xa9c1b9859b0dc2 0x366e2e481829a5b) (w 0x3b1c1498e530f72 0x1c4438784270d22 0x374646688b1061a 0x29841c1821506fd))) (q (q (w 0x23444838dff861a 0x293c53088ea9c2b 0x9463a8e150bd2 0x29864f4849b097a) (w 0x3b1c20387ff121a 0x15ac2b2841f0b42 0x946e880c30ace 0x126c25e8c7513d2)) (q (w 0xfc24b884c9c2b 0x216471d8f0f04ce 0x36b4270449791a2 0x39ce2f48e3d9b32) (w 0x159c2b58407092e 0x126c25e802518ea 0xc34388449782c2 0x3a2e46889071cf7))))))) (q (q (q (q (q (q (w 0x3d44388837713b5 0x31d44758d991d4b 0x126c25e8427004a 0x39ec2fe89909de3) (w 0x109c781ce8b1de2 0x1b843bb8497075e 0x946e883730b36 0x243424d84bd18ea)) (q (w 0x34b46e88e150b56 0x9463a80c30aca 0xa9c4f4849b097a 0x1ffc71e8c889a5b) (w 0x942b3856b1d8e 0xddc6cc89da9913 0x109c7a885ab0e22 0x2334644cc89083e))) (q (q (w 0xa2c16d82cb1532 0x126c25e802518ea 0xa4c2e486309e1f 0xc3438786911ca6) (w 0xb4c54c8e9d1d16 0x1ffc41a8a611ce6 0x159c2b58ec7080e 0x947878dd105a6)) (q (w 0x126c25e8c7513d2 0x3c0c2d54f1f854e 0x3c7c1d7841f084e 0x34b47878dd105a6) (w 0xdcc37087770cea 0x12f40128c750b36 0x34b615389e90936 0x23343ed8c891165)))) (q (q (q (w 0x12f40128c750aca 0x34b415389e90936 0x3c0e71e8c309913 0x34744818b971ee9) (w 0x12f40128c750186 0x3d7e48389e90936 0x3f40378dcf1099 0x58465e885901ee)) (q (w 0xeb44f480c31ebe 0x21127afc49b097a 0x3a1c07b80fd1b9e 0x26cc23c886b00de) (w 0x30c2d58c311a3a 0x12f401283ad18ea 0x3d7c71e89e90936 0x159c2b58ec70ffe))) (q (q (w 0x126c25e802518ea 0xa2c64482a713d2 0x241c3d288fa9a3b 0x12f42138ea49b9f) (w 0x18044c84e3d8936 0x3b46e78e3d1d0f 0xebc20f85ab197a 0xeb44f480c31a3a)) (q (w 0x322424d82a7097a 0xa4a644c9f30516 0x1c3c0c18d1d8d22 0x240c186861f0c4e) (w 0x39cc46889071d16 0x101c24b87b91ce7 0x37442b3856b1d8e 0x126c25e8c75004a))))) (q (q (q (q (w 0xd0419e8de0892f 0x13844f282b51ea6 0x21ac70c80ed1bc3 0x31468182731cf6) (w 0x125c2138e8b1de2 0x15ac70a85ab02c2 0x946448dd10186 0x126c25e8c7513d2)) (q (w 0x34b42b287db054e 0xa9c78789e8892f 0x298433a8e7290d7 0x101c3ff8f1f0f72) (w 0x31d42b3856b1d8e 0x27a424d84bd004a 0x3782530c2a710d6 0x322613980c50936))) (q (q (w 0x17a4748837b16e1 0x3bc473d8e8696e3 0x107c21385ab1d16 0x21ac6e88a61075e) (w 0x126c25e802518ea 0x21ae24b82a713d2 0x15ac76387ff1e05 0x264a530c0250ace)) (q (w 0x3c3c53083af0f4a 0xeb463a80c30516 0x26ec467849b097a 0x17a465f8e7a8f4b) (w 0x26ec48487a511da 0x126c25e89e910d6 0xa9c2b5856718ea 0x21ae07f8cbc8f4b)))) (q (q (q (w 0x30c1658497119e 0x21b2530c7a513d2 0x37fc70c886d82c2 0x125c4dd88ed01fe) (w 0x29846e887a50186 0x12f463a89e9004a 0x39ea65fc2a70936 0x26ec47687ff084e)) (q (w 0x37441698497197e 0x31d401287a514c2 0x15ac2b389e9097a 0x240a24bc2a70936) (w 0x373c5cb87a58c0a 0xeb44f480c31166 0x22fa530c49b097a 0x36642704cbf9e96))) (q (q (w 0x941458d2d889e 0x37464f4849b097a 0x1143c18341056d 0x37860648c910f2a) (w 0x170c2ee87d502d1 0x309461c86990682 0x36642708de1015a 0x30ac2908f251cba)) (q (w 0x324c5308dd102d3 0xa2c0018497054e 0x27a424d84bd004a 0x29847aa88cc94c3) (w 0x29864f480c3092e 0x38f441288271861 0xfdc0128d990aee 0x209624d84bd07f2)))))) (q (q (q (q (q (w 0xa2c0018dcf1d0e 0x12f41d783ad0186 0x209445948278936 0xa2c0018827119a) (w 0x27a424b82a714c2 0x12f40128d2c904f 0x5a60b489e90936 0xa2c00184971532)) (q (w 0x27a424d84bd004a 0x29861538c93104e 0x30c647d86011165 0xa9c53083af104a) (w 0x27a41458003092e 0x2332530c49b097a 0x29844138d2d85b6 0x17842f888fc904f))) (q (q (w 0x30ac47d844f08aa 0x1a4434682930b92 0x3a2c186870f1236 0xc24b88b311a2) (w 0x126c1538827097a 0xa4c2e48ebc94c3 0x9cc73d830d1ca6 0x12f425f80c51a06)) (q (w 0x29840b48dcf8936 0x12f40128003092e 0xa9c649849b097e 0x3a2c73d882482d3) (w 0xc24b8169084e 0xa9c41384bd097e 0x144462941698936 0x3af40f5837c904b)))) (q (q (q (w 0x3b44124a618526 0x30ac2278c5389c2 0x24c44c188cd0936 0x17740d24dd19056) (w 0xacc15a83411bff 0xc2c3e94e1589b6 0x38546294e19860a 0x1f1c6e885210d32)) (q (w 0x17a468182730f0a 0x241c4758983018a 0xc24b8169119a 0x12fc25e80250186) (w 0x5a624d82a7104e 0x5a4413c9f3119d 0x1e7c302897e9ba3 0xb2c5cb8dd1092e))) (q (q (w 0x38f60b489e90186 0x2d7c71e89f31325 0x5a44f480c31ba2 0x2d7e68e870e93e7) (w 0x39ec1868dd18b92 0x10f272ec8b11c7b 0x10f672e82d31c7a 0x113c22a85e1167d)) (q (w 0x1c3c48d868d1856 0x230473d830d084e 0x27cc21e8c751162 0x27a4061849b097a) (w 0x31d6153849702d2 0x27cc2b2890d11d9 0x31d416989e90186 0x3d1c0c14c7582d2))))) (q (q (q (q (w 0x1c3c3488e530526 0x31d473d830d084e 0x12f401289f3087a 0xa9c24d89e90186) (w 0x270221ec169092e 0x4240d38845063e 0x28b479682bd021e 0x125e13f86d906da)) (q (w 0x30c4f9ce9d1219 0x10f446689bb097e 0x159424d81690552 0x10f62fc899e82d3) (w 0x1a6263ac60112ed 0x138470a833d102a 0x366400280ad184a 0x22cc056c0470192))) (q (q (w 0x9414581690e0a 0x159c2b587ff13d2 0xebc76387c30f2e 0x11c24d82a7097a) (w 0x38f607e884c902b 0xcd405389c1197a 0xb6c061828b0192 0x39762fc88fc814f)) (q (w 0x27a425e8025014d 0x1c1405640a78936 0x27a401281690516 0x1e5c2b3856b0ffe) (w 0x12f41d78ec70f86 0x29c023849b054e 0xebc7638797102a 0x126c25e804702d2)))) (q (q (q (w 0xadc0228ef6814f 0x109c3408379184a 0x23247ba85a11b5a 0x5a46cc887309c2) (w 0x159c2b580470516 0x27a424d84bd004a 0x22cc46088cf054e 0xcd45ab4815814e)) (q (w 0x26326d6c8fb10e7 0xde4340860510e6 0x2bcc20f84270b56 0x9402380c3184a) (w 0x39ce24d89e9097a 0x16ac181837903f5 0x10a40c282a11bc2 0x9e415b841f084e))) (q (q (w 0x11457987bb04e2 0x32477b87991caa 0xa2c6cc84e11ce6 0x9406180470d8a) (w 0xb6c4f4849b097a 0x30c05388151b5a 0xa9c2b5856713d2 0x35245a040a782d2)) (q (w 0x15142aa8511158e 0x1d342888f6d0193 0x5a42b288cf117e 0x29245724185814e) (w 0xa0c07e885c8f33 0xcd45ef89c1197a 0x1eee06182db0d8a 0x20560ba81710545))))))))) (q (q (q (q (q (q (q (q (w 0x30c16d879f0f75 0x17040c280a702d2 0x16ec2e7418593d2 0x1aa41b78c108f77) (w 0x20545ab82a30642 0x57a5a0c18f0d8a 0xd9c3a18d999ca2 0x302e60581e70daa)) (q (w 0x22fa6d6c36f1ba5 0x1752564c8cf1592 0x2d5c5a0869f0e26 0x1a7e16d86c5031e) (w 0xb6c34f879f12ed 0x30c2b28ac91b62 0x61425f84bd075a 0x29e0b4849b014e))) (q (q (w 0x209c0d383691c8d 0x30c15088150642 0xb2c13f86c513d2 0x191a053c169014e) (w 0x534391807f0102 0x1b541b78d0c830b 0x6c009884c8d3f 0x79c041884c904f)) (q (w 0x5340a48137026a 0x239472e4083904e 0x22cc2b383af01e6 0x6424180a2904f) (w 0x1a04426823b0116 0x1ec30e81350272 0x53439181490886 0x23444138c309593)))) (q (q (q (w 0x209e24d84bd097e 0x1e5c3e185e90159 0x126c76387ff080e 0x26323cbc5670ad6) (w 0x237c2d58b710c0a 0x1e5c1d7841f1182 0x12f401280030e0a 0x159c2b5849b097e)) (q (w 0xa9c0b480a7104e 0x2dc62fc88e09683 0x393468180ed1911 0x126c17388b110aa) (w 0x30c00183730dc2 0x107c2d5860102c2 0x9400187050f2e 0x15ac24d84bf097a))) (q (q (w 0xa9c0b480a7104e 0x1d3465648279682 0x5a42b288f91683 0x2d0446e4c31904e) (w 0x2d065a088be9913 0x20944bf866312f1 0x13841ae866381da 0x3c142b2844f08aa)) (q (w 0x16ec33184e0995b 0x30ac29086991c2a 0x198e2b28f05195a 0x170c0d28b0b0f9d) (w 0x19ec1ae823f048a 0x113c2258455017a 0x2bf410e867c995b 0xc2c3e78341047e))))) (q (q (q (q (w 0x170c2e38293060a 0x32b461585210d32 0x2d043318cad84e6 0x1dfc06181690aca) (w 0x1f1c2f4882b1262 0x12f40128d030f0a 0x126c25f80c50006 0x209c1538c3104e6)) (q (w 0x1fd44158931076a 0xc2b28c890bd2 0x29c25f84bd004a 0x30c441381690936) (w 0x302e6d68c0a8cc7 0x3dc2618c6011161 0x1f1c3bf8565195a 0x31425e80250f0a))) (q (q (w 0x24c45588985097e 0x340c062882b104e 0x198c48488ed0bd2 0xc25f84bd004a) (w 0x29c0b482a70936 0x198e169890c854f 0x209e573874b1192 0xaa44588a991219)) (q (w 0x5403d8d109263 0xb4c43888310646 0x11ac11b89d51c9a 0x6420e80f2846f) (w 0x4d409c8237007e 0x11ac07f80c30552 0xdb40ad815f0e8e 0x1b6437c856501fe)))) (q (q (q (w 0x30c4988c898ace 0x1a0a498c56513d2 0xf4407946838646 0x159433188be81e7) (w 0x24c44f4861b0186 0x29e15380a702d2 0x30c0b4c2d30ded 0xa9c05388cf097e)) (q (w 0x2b449040a78936 0x211401089c1064e 0xb6c65e80f701fa 0xa9e06188cd120e) (w 0xcd445a8b571ee5 0xdbc71849319426 0x840f3808d1062 0x2b409b813510aa))) (q (q (w 0x232443888b31cfe 0x1c8c0a48b570c82 0x1be419a892b19ae 0x159406189310d8a) (w 0x14dc296849b054e 0x1f2429a85190ffe 0x29c0018a750f3a 0x2db401440ad8ad6)) (q (w 0xdbc5bc815d0452 0xf418f814100f6 0x4c035818d1382 0x32f407b80fd108a) (w 0xa646682db01b6 0x8e20a0c0db1261 0x23413c833d0f4e 0x21543ea864b06de)))))) (q (q (q (q (q (w 0x19ec0f3823b047e 0x4dc5358e7f048a 0x2d5c43888b31192 0x524495861d1d72) (w 0xcd406d8cd70e46 0x396a153c6c50df2 0x33d466b4641867a 0xa9c0a0479d8e96)) (q (w 0x2b426083ad0052 0x159424d800314ea 0x167429b856b0a5a 0xaf2014c0a70b3e) (w 0x191c1b2840b0356 0x1c8c67f8187031e 0x2c1c5868cd71d86 0x1be436c827f066a))) (q (q (w 0x63e24b80ad8d8a 0xa41548aab17b9 0x2f2a014c0a70a6e 0x1e7a153c1e706de) (w 0x350c4c1449781b6 0x21cc49547a7919a 0x130406187a71682 0x126c615853b084a)) (q (w 0x29c28c852d0aca 0x22fa3d3c0290006 0x1b44184873997a 0x16c40938e3f1263) (w 0x4d409c8a138a22 0x15944388a6b8416 0x113c71480ed0a5a 0x3b406d88731a86)))) (q (q (q (w 0x29c3d3844f1c52 0x287c60547a78052 0x21c4466879d0e9a 0x2c36288812c960f) (w 0x2de64228b4180c6 0x17425e5c30706fd 0x179c4bc45d18c3e 0x115415e819d035a)) (q (w 0x1b64615836d089e 0x29c28c853b125a 0x22fc3d382cb04fe 0x2b44c14bdd8052) (w 0xb2c053852d17ba 0x2b601488bf0f4e 0x14446ac8be50251 0x38a25eec2cb01b6))) (q (q (w 0x27041cd8c2b089e 0x3b408481a7063e 0x28b40878f2d057a 0x14ec36c851906da) (w 0x9fc16580a717ba 0xd9418f8a7a857b 0xa415e436b86d6 0x2332014c7a7015a)) (q (w 0xb2c0c741198232 0x14b405680290232 0xa63d38565014e 0x3e1418d832b06a9) (w 0x138208cc75b015b 0x1e7c458418f9eca 0xaf6053853711ba 0x36406680fd1101))))) (q (q (q (q (w 0x3644408063161a 0x22c415e831b819a 0xa4053853711ba 0x126c076818e857b) (w 0x14dc29d88d50a32 0x2094458418f814e 0x29c29b88dd0657 0x5621aac029031e)) (q (w 0x92442b808b15c6 0x159461580bd038e 0x16cc3ab88e711aa 0x364090811d1102) (w 0x29bc0c78355019a 0x14dc29d88dd057a 0x29c28c852d0aca 0xc5a0c7c0291162))) (q (q (w 0x2a1c1c18681067a 0x94404e41c78492 0x5340a78323057b 0x30920a7c07b028e) (w 0x1dfc18bc27b0c82 0x23841e88b930bba 0x239c32f874b1ac2 0x2bcc0a78857038e)) (q (w 0x1ac3cb8a4f0982 0x3f427088810042 0x159424d80ed01ee 0x167437c88750a5a) (w 0x29d43ef88030b3e 0x14d42b587ff107e 0x310446988d50a32 0x23740c788eb1162)))) (q (q (q (w 0x22c474480a70052 0x16ec18b43558052 0x35841d888e10efe 0x23544738efb0e96) (w 0x126c26088eb0df2 0xcec592809c862f 0x22c0ac815f027a 0x3f418b81c710ae)) (q (w 0x364440803f00c6 0x14b42b280c3019a 0x14d4401859f0b3a 0x15ac53a87df0a32) (w 0x22c462088d311aa 0x29c014818f11d6 0x358447288e08c83 0x3bec32fc3170e96))) (q (q (w 0x1e5c42b81c711ce 0x3f44408021029e 0x14b42b2811b01ee 0x167c2ce86f910ea) (w 0x1f7c28c85351006 0x234c46a856b14ea 0x63c47588b11882 0x23743208355014e)) (q (w 0x197c473411b8052 0x27232fc8eb0df2 0xf419181bf011a 0x71c42b807b029a) (w 0x13041d68af30cbe 0x126c010806b0f2e 0x167443a852d0aca 0x146429a88030b3e))))))) (q (q (q (q (q (q (w 0x23542b58a750fbe 0x23ac4588c4111a6 0x19041aa80a7031e 0x23820dfc02911ba) (w 0x12ec3cb80230f76 0x3bec18b874b1ac2 0x15ac40186f911ce 0x234c28c853511aa)) (q (w 0x63c47588b11882 0x4d40df8881007e 0x14b42b2811b0416 0x237405388750c82) (w 0x2e040f343178052 0x22c0af836f0646 0x220418b81c710ae 0x82c09b8135037e))) (q (q (w 0x1f7c46986410236 0x16742cf8a751882 0x14b42b288dd0ad6 0x21d445888d5014e) (w 0x46e014818f11d6 0x376a0dfc74d0d05 0x23ac08d81c78e9a 0x29c2968565031e)) (q (w 0x6b4728411b8052 0x3fc723815f062f 0xdb437c874b0e8e 0x159429b88eb15ce) (w 0x234436c88b1014e 0x4621aac0290236 0x2d044404641859a 0x33406c8bfb0cbf)))) (q (q (q (w 0x63c5cd468385a6 0xa6014811b06aa 0x217208dc1031509 0x30aa0c7c0cd01b2) (w 0x14dc28c853b125a 0x182c42e4355814e 0x2e3c09a813f0122 0x3b41b0815b02be)) (q (w 0xd5422784e10602 0x22fc2b2849b05c2 0x4fe05385371122 0x35a405e82450305) (w 0x1de43db860512fe 0x253c6a08293018e 0x24b4681827301de 0x138429b830d117e))) (q (q (w 0x63a180c49b089e 0xb4c331836d0236 0x244c1aa830111f2 0x159429b88bf027e) (w 0x2ca09fc029014e 0x9c3bf8c2505e6 0x9cc2f482970982 0xbce3d6849b1a06)) (q (w 0x23943a58d6111f9 0xc0637c8e111206 0x20e43c83230105 0x3b473f8bd910b1) (w 0xf4447d84e10d82 0x20c34f88fd11ca 0x1be434388ef0602 0xfc24d89071166))))) (q (q (q (q (w 0xc0648688cc8107 0x22d21aac38706bd 0x28c41808355121a 0xbac110834e8603) (w 0x92454383830cfe 0x1e5e4f988cc8c17 0x30c71d80831912 0x29d429a880305e6)) (q (w 0x4fc28c80470ad6 0x1594053852d0052 0x1eb61828e5a8f4f 0x9dc47e82950b76) (w 0xec43a5877f1ac2 0x13040238e111206 0xa5241fc9070df2 0x16ec3bf82770f5a))) (q (q (w 0xd3a3d6c4c10762 0xc0c1bf829504ea 0x23ec32886c11592 0x14b424d87ad1cb2) (w 0x29c28c80471006 0xd3e459806f120e 0x52403f813703cd 0x1a7c472c323029a)) (q (w 0x1be443c834f11fa 0x1e9c41f860b10b2 0x23bc24d85650a5a 0x4fc48388b30d0e) (w 0xbcc2ce859f0fce 0x15ac53a85351006 0x29c28c8029008e 0x79c12d809c869f)))) (q (q (q (w 0x57c09b813d06de 0x213407e808b02b2 0x1bc1a780cd01b2 0x126c41f860b10b2) (w 0x167c2ce852d0aca 0x23bc43c87a70fce 0x4fc48388b30d0e 0x29d429a880305e6)) (q (w 0x29c28c80470ad6 0x364426434f8052 0xd3c01f8083019a 0xbcc09f852d0aca) (w 0x15ac53a85351006 0x29c28c8029008e 0x248441788448107 0xdb408d434f919a))) (q (q (w 0xd3c1aa88b51086 0x28c418080cd01b2 0xa1c06c88448603 0xdb451687970236) (w 0xd3e4668e9d01fe 0x4d409c81e1046d 0x82c0af87470c16 0x21c407f836d104e)) (q (w 0x14b433186f90db2 0xc043f3859f0b3a 0x200c1798083069e 0x11c2b58a750a6a) (w 0x4fc05385190052 0x182c42a41e18aca 0x1d2c0af88c90116 0x20c45f28ae706da)))))) (q (q (q (q (q (w 0x57c18b8746846f 0x3fc1b6874b1456 0x1be436c8ae7062f 0x33406c823705a6) (w 0x167c2ce834f03c2 0xbcc04183010fce 0x15ac53a85351006 0x4fc0538519008e)) (q (w 0x3c42041c0290aca 0xb4c36c86f9062e 0x22fc2b281e191f2 0x8de09f80831306) (w 0x10944158e3b0981 0xc0628c8c2b0aee 0xffc40f82f31031 0x126c68185190602))) (q (q (w 0xc5e170889c8603 0x20c11b80470601 0x20e01480a7027e 0x1b641668f2d0c81) (w 0x464477413f86b6 0x22d211bc8791166 0x210a1aac87117a2 0x198c08d80cd01b2)) (q (w 0x8dc1aa813f06da 0x28c411b413f9462 0x182e5238ae4846f 0x4fe0418565027d) (w 0x23ea320c0c31049 0x17842e488fd0bde 0xa6434886950e1a 0x3b432084c1052a)))) (q (q (q (w 0x30ac227845509c2 0x11c2cd85190936 0x29c29d88b30106 0x1e5e09f8029061a) (w 0x15943cb81c7120d 0x71e05380830a5a 0x14b42b280c31425 0x20c406c8a128f2f)) (q (w 0x1e5c2608d41007e 0xdb40ad81350272 0x3b4023852d0aca 0x159406186628f2f) (w 0xa541388a2c8cc7 0x3b43cb82d30cc6 0x126c615844f09c2 0x20c023859b0a32))) (q (q (w 0xc34053853b038e 0x379a09fc13f0052 0x186c1a746638a22 0x20c2b281c7027e) (w 0x71e0618dd6827f 0xd3e466861b1165 0x21e4477889d120d 0x22d43ad8dda8c37)) (q (w 0x20c2b280a70a5a 0x9c62a8ab08f2f 0x1d5c51c84c1123a 0x4b42d980c305c2) (w 0x15940398511104a 0x3bc15480030b36 0x30ac22784e101da 0x340c2cd85190a5a))))) (q (q (q (q (w 0xaa4001853b0936 0x20c0538029027e 0xb9c65f47978f2e 0x32ea3d3c2a90dc2) (w 0x7ac04c47e79972 0x20943d3481983e6 0x13844a780ed0186 0x1e5c2278373061a)) (q (w 0x29c28c853b1856 0x126c041859b0516 0xa409f82a90006 0x1e9e6ff86988f2f) (w 0x166c05387970601 0x4fc15480030106 0xd8c0f340298052 0x2b44096408386d2))) (q (q (w 0xb4c5248ae100e6 0x14dc467813f9212 0x1e621b4c029014e 0x113c270879781da) (w 0x126c49182e11856 0x14dc29d88cf0a32 0x209e014894d014e 0x261446782db092d)) (q (w 0x20ae01480a70a6e 0x253c22780c318a5 0x20ac476830d1856 0x14ec4c28369104e) (w 0x29c28c849b0a6e 0xda6014894d119e 0x2e221c6c2cd0719 0x3fc0ad832f026e)))) (q (q (q (w 0xb4c45785651452 0x34e2413c9231212 0xc141858a73047e 0x46c19d837f0702) (w 0x5a406c80cd108e 0x167c29a8cfd11da 0xb4c4a685190ad6 0xda44dd88271212)) (q (w 0x4fc0538029119e 0x1fc209fc029119e 0xb6c362833501b6 0x29d476382f311da) (w 0x29c28c856b0a6a 0xda44dd894d119e 0x21a0b4c13f0052 0x21940c287230886))) (q (q (w 0x53414e86af030e 0x36c4e08bdf16ae 0x261436282db066a 0x26ec0b480a70a5a) (w 0x61601488cf06d2 0x5a40c2830111d9 0xa44a68369027e 0x3b44e24029814e)) (q (w 0x4fe0218a5e814f 0xd6c03b82591b3d 0x5a60638f5680ef 0x126c26e80431cca) (w 0x5a44f44185938a 0x271424d84dd0086 0x126c30b84be85e7 0x165c337846c8603)))))))) (q (q (q (q (q (w 0x494025893086d3 0xaec14384bf0186 0x22d436c835b1b16 0x11b6518849b1166) (w 0x1fc64f480c31d11 0x28c44e280ed08da 0x22d41af88cc88db 0xd7e51888711166)) (q (w 0x22741c38077120d 0x28c41c389c501da 0x18ec479407786be 0x82410181ca870f) (w 0x6ac16086a30e46 0x49406c80cd1086 0x3b43da8073066e 0x1b6437c887d138a))) (q (q (w 0xd7c03b892111de 0x28c4236852d0a6e 0x11a4114809480ef 0x1d64506815b14fa) (w 0x20c423c88c9026a 0x3934032806d10aa 0x252101c361024a 0x28340ad84690032)) (q (w 0xe5412a8cfb026e 0x32ac464832f0756 0x1bb404b8479119a 0x29bc139869902c6) (w 0x9b428b85bb0406 0x112420f8803076a 0x137443885a70b4a 0x1ecc06188b506c2)))) (q (q (q (w 0x943c487f50efe 0x11c24d84bf097a 0x1a1433e88c88407 0x8ec34d8d710c96) (w 0x2f141ca8a070c3a 0x14dc466874f065e 0x3c41b082030a5a 0x22d44e280ed01de)) (q (w 0x1fc2101c02900ee 0xb84104c9c501da 0x171c28e8698866f 0x9c589846d8f12) (w 0x18ee51c894f0982 0x11c03981250186 0x1a1c77f88eb04e6 0x271407680ef01e2))) (q (q (w 0xcdc29b82e10936 0xcde01480770406 0x1ecc48e847902c5 0x169c2d2877f0c0a) (w 0x3bc0788a6f018e 0x11c4e289e90412 0x1a1e09c820a8d0b 0x80c014868500ed)) (q (w 0x17141494685866e 0x3b4c0d28b771616 0x58c12382410fda 0x1ecc3e0867f0cf6) (w 0x1df44de84510b52 0x20dc53a8c150efe 0x14bc02385e9018e 0x3bc1398d030a6e))))) (q (q (q (q (w 0x90624d84dd138a 0x3de2123c2730c75 0x3bc10182470482 0x234c24d8d03138a) (w 0x14b429b89210282 0x11c342802900ee 0x2a942364077866e 0x5062608297052a)) (q (w 0x188c0be824503f5 0x1a6437a87cf0616 0x11f469785bb00f2 0x9b420382730f26) (w 0xbcc3bf8ab11022 0x9471d841f0892 0x12f418081610152 0x11c2d389e90b4a))) (q (q (w 0x271424d84dd0086 0x36c1b582c880f3 0x22ac48388eb0db2 0x22c20fdca99119a) (w 0xe1a101c8b31556 0x6ac51542418e96 0x3a2406c80cd1102 0x80c0768eff11a2)) (q (w 0x7ee0768a9903f6 0x3b44668eff11d5 0x57c2cb80188593 0x215403d808d1062) (w 0x4e40f38e7f06de 0x3ae44648137026a 0x1d2c0a4814d0c7e 0xcd406d8f730e46)))) (w 0x21c445886c5151e 0x2f38df2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,32040223829836485148057604),(4,1108005919353659542),(5,131957302001805),(6,9076798003793396162710),(7,1805979735667294212),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,4649124500410211164245),(24,120958896783493),(25,604186074244249544311061151885),(27,9002857885867424759941),(28,7342691439533838475398),(29,108312969494662),(35,67),(38,999917878961578119),(40,122059146903687),(52,7969952820925654245509),(58,118761685901447),(59,631387505663451301747922477120),(60,32040113311526921129599041),(65,105015642783906),(68,1031443076219551892),(77,118757323341959),(83,83019436843093),(85,155035032051733),(86,9445881489759491399842),(89,26297162090371741957390355),(92,119989023840511190087385094),(94,62128782958640),(95,100067639189659),(100,9445881522747592122536),(107,7969952807730374049939),(121,144296839311975407151587394214764686516245),(140,9408852893623251181730),(141,855785096552456327),(157,1126021967399051411),(159,2619734925730520383492),(160,1405115744344811964746922678767806792295661574),(167,5131994374424251488502492041379973),(179,222108194734179),(180,3136189716049103593478),(181,9683563515261041362980149100702408300282771816452),(182,1148557009912430780),(183,1148557009375518910),(187,15436906723),(189,7969952807728293412997),(192,1315079681447600132),(193,1315106069726666756),(194,37782510954693660795912245),(199,123155302629472),(204,810742502202318980),(205,139104060448961),(209,1324087980348203014),(210,1324114368627269638),(215,1040432681274720431),(218,1035923583082487942),(219,1148557009912266936),(220,1035925232752582793),(223,631425892895669318738385322132),(224,118759605035144),(225,18777597050402363529304283675741339692),(226,117110941851817),(227,98416290398261),(228,69827377856572),(231,117110941753492),(233,15369674899),(234,1806001728584532012),(236,73752887558569537844977832),(237,212945636320753039272520499204),(240,631425892858775802550197944374),(242,968375086297038996),(243,102266259734690),(253,1148486078324703255),(257,139099495645236),(259,307043285808320562872864751664),(260,6789162979145361842261),(261,8191345249715840270484),(269,30239925592079),(271,990910679573176468),(279,999900284628361366),(281,10256777048639016419346),(283,1148541612251938870),(288,631425893485956101556804010134),(289,1013431976714764369),(291,171522917848562219513269195273618392760326),(294,118208842612884),(302,869296994543485073),(309,2150158270771006118244577152696359),(310,30830486412040401280090116),(311,572017632124346423),(318,21103401202440462021043841292199944210),(320,77078355922229802220986516),(324,572008834085085206),(334,846777897163456660),(335,633901772974109455108250345634),(339,77077212192565436492202119),(349,855785096552431766),(350,6457121613859492298888),(353,101167217877125),(356,138546787024919),(369,1139547611432943809),(370,101716167950390),(377,631425892710958645133336649780),(380,9298023808193998979227),(381,75869098218849482701185192),(382,5192928284428313593639802680656020),(383,1148524020133961878),(384,423388948346871860),(393,32038895677780574549164076),(395,1148557006153785506),(396,77077322904561674486096034),(397,8301863594468123516980),(399,103915996954786),(400,1139514621721690274),(401,139100905914530),(402,1112492474403037332),(405,1013408882272403508),(408,563003285440069692),(423,1148541611312906294),(425,106115691282594),(426,1148541612319899712),(430,60480052568134),(431,1148510272278233142),(434,1148522920622260386),(436,1148531717721940113),(450,4686036006804967432240),(452,4686036006804967137335),(453,20771479616327491572077834781940203566),(454,9445872482560169549986),(461,80273342496835),(465,15503909011),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,139104395829441),(473,1459212463857246212),(474,1459221259950268420),(489,1468220762757849094),(490,1468229558850871302),(495,9445872513900143747292),(497,69823657410009289765077124),(498,1035945575865442438),(504,108314244595860),(510,1148518522240155798),(511,1567320846489067599),(513,9335065933273747882177),(515,15053020595190753755202),(517,923326993851793540),(519,968374535266140307),(520,932334193106534532),(522,12148088855),(523,986377388634980484),(524,815244447595552853),(525,119860593524899),(535,9482770504546537439401),(539,1153061706366836926),(542,139649319157862),(555,69824827482127),(587,123707407638697),(594,1751951388109856789),(600,572019281996062790),(601,5071211541165059919798140304507026),(615,990910679573102740),(619,9261364524272049627284),(627,999917878962077846),(630,140202229817479),(654,15053110685878018875453),(660,74960485199097312001990791),(716,67627347927078),(734,9408924968811891458255),(735,123709488226454),(744,563012082606833700),(754,77380661380287484470419625),(756,123615875171906914477318165),(773,7084378479554703654976),(778,118209849401494),(779,3468402264857574277141),(780,563003284902903825),(781,77075810221999784238514230),(792,13429734148748914294828),(793,13429788193594314162220),(794,13429788191944442740780),(795,1148557009375502556),(800,123706400751637),(801,73752924623204367514050724),(803,1080994217999302828),(804,1135039063399170220),(814,15053047628335000698926),(815,557128634907712453992277639220),(816,13503584176538181550126),(817,123709958094993),(824,1080995317645164718),(825,1144045712428351662),(833,8301859090868496146484),(835,8191345281052458533012),(836,572025878663045180),(847,1148555359436914863),(863,140754200223925),(881,122060287959238),(891,101167352062100),(896,1031448024491663570),(897,1144052860663316666),(899,37782953708079925550424114),(906,68726725238869),(907,1013427026496233641),(912,1153060608667254972),(914,9002880406064584867988),(924,4685968447312394502206),(929,1153061708313116862),(930,1026941674273022120),(938,1157494381789249600),(943,9445872495206566863053),(952,15101255815),(956,1751936540138848260),(957,122058542596243),(958,1769950938648330244),(959,1787965337157812228),(960,122058542899350),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(964,1842008532686258180),(965,125908847075509),(968,118209648074902),(971,9371774744693077442583),(972,9371774744694688301152),(973,3318037),(974,77078356138423477673042082),(975,123707407540372),(977,139102718173394),(978,100066900443190),(979,727945618362887658983301373958),(980,3350807),(981,3318043),(982,2433697214616478767305252373416971586554587619451274952710),(986,77075810226505036154028182),(988,3252517),(989,56631627382820),(991,3350821),(993,3252519),(994,3285287),(996,3350823),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14794766178158820032578),(1005,1153061707239063735),(1006,37480611406061045989883948),(1007,3350845),(1011,309515538629754068378285654053),(1012,463918595878076423),(1013,1000293939306824141793743487026),(1015,3252549),(1016,6789163009931687419989),(1017,3318085),(1020,3252551),(1021,3318087),(1023,14942340130748496445506),(1024,14757800630218742456338),(1025,14610298737421724516418),(1026,123709823836367),(1027,9445872508951535780027),(1028,14757962780698666025018),(1030,7969605981075069919317),(1031,3318097),(1033,15053110685878018850874),(1034,1098979476296196244),(1036,2951681734118866010120),(1038,3318109),(1040,3187039),(1042,123706400751764),(1044,80273342496875),(1046,17114521813),(1047,106115154387079),(1048,92368775725188),(1049,1643872141999194156),(1053,1026900988382969956),(1054,954843394345042004),(1057,864771401797632064),(1058,1134987379439861884),(1059,1143994578694602878),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,631423777755100336306609701014),(1065,77378373745326616365834402),(1069,140204712829121),(1070,1008886589873487968),(1077,100617462030484),(1078,9371594577066536214561),(1079,454917444139106381),(1081,1008905832400846944),(1083,15053034108739421585474),(1085,100616656552071),(1087,9335065928322052685958),(1088,810728206269186100),(1090,37783101318059662709923844),(1091,572010485164728352),(1093,68726255427661),(1095,7969961822626411634854),(1097,9408979025203169960124),(1099,125909182636167),(1101,1153027620231151785),(1102,9408978994412817555618),(1104,508950742586228783),(1105,66498890031610684440100996),(1108,307042076661112988414421516332),(1110,7859141737249454276770),(1116,9408924951217289207970),(1123,441403896880578610),(1131,569517707998579925213238411432),(1138,9335043388883439091857),(1144,563012080190726176),(1152,16174612582),(1157,42540468506031001307075497059574628500),(1165,68725584339004),(1171,567041827846159105529970335794),(1173,9408979013656687059092),(1175,2150098844208105591415719610859524),(1177,1117012568181407864),(1178,118759605059719),(1179,887309742778802308),(1181,980480551227332701892322541600),(1182,1148541615004549255),(1183,455617248347862551842482069598),(1185,633901773896676373164203933900),(1187,1116972980930379896),(1189,633901773527669425848832401556),(1191,32989040254996),(1197,563017030409134125),(1206,981897982156013702),(1214,572019281996005414),(1221,56630687752199),(1227,8275485592107166052579144664465474),(1233,14462814842529937571886),(1235,77075810226508334890238102),(1237,68726724984891),(1239,101166412382341),(1246,463924093772251215),(1247,9076653869361651949718),(1248,846777897163497605),(1249,69827377741886),(1250,51682885672982),(1251,68725181653069),(1252,69825297276990),(1253,119989097627488584571437060),(1254,134153372082354),(1255,9408812373322977894598),(1256,117109263868038),(1257,30225580658762184805892100),(1258,131401304367238),(1259,572024230469492798),(1260,1153061708313116883),(1261,67624126308374),(1262,66498447197157975984832644),(1263,1013432525396541492),(1264,51682885394454),(1265,8855473082259450224692),(1266,34088551882774),(1267,1148557009912430812),(1268,50583374045204),(1269,9408839395470833500310),(1270,140202229817554),(1271,103366240919692),(1272,116558367064148),(1274,9002984002601855647877),(1275,972894631594729605),(1276,12416122944),(1277,495452590168531014),(1278,9445872512251077689564),(1279,12416622656),(1280,14563606612),(1281,14563606624),(1282,119309091897396),(1284,9003002018649834406069),(1285,51682885673030),(1287,12950091770787864870978),(1288,9408979022454189686972),(1290,9408852909568586088641),(1291,1148541614803321025),(1292,98967388880948),(1293,12080578612),(1294,12416622712),(1295,9408979012007419617453),(1296,1139529467276443853),(1297,14563410004),(1298,14563410006),(1299,999917878961619079),(1301,1148519072331514006),(1302,1148519072331612310),(1303,12885721152),(1304,12415664182),(1305,7932955736791659724950),(1306,127008023134358),(1307,69827377872990),(1308,30240126828564),(1309,9335174032859279851704),(1310,135255031472338),(1311,572017632124526614),(1312,968383332164452484),(1313,139102651064525),(1314,47834460618772),(1317,69827377872958),(1318,12416122932),(1320,118759605330055),(1321,609136019684333933426464112808),(1322,7932955736241568268438),(1323,572024229194113079),(1324,572025878461554743),(1325,1148541614467235975),(1326,9408979022453115945148),(1328,2028404388097684947838993942331398),(1329,101167217688712),(1330,869296994543542434),(1331,1153061708514443439),(1332,140753663434972),(1333,68010268698575905989247124),(1334,139104663568468),(1335,12415664180),(1336,572019281995890736),(1337,262470492037476332793191841836),(1338,123314344747336099095494722),(1339,1098981675520925843),(1340,9002970478057333629075),(1341,6936804533563641110676),(1343,118761551216776),(1344,9076901584935490994326),(1345,77380587588826833874288788),(1347,508942496181780497),(1348,1148541612990840974),(1349,7859141737249454235781),(1350,4501505510174120886311),(1352,633901773675207329297907171490),(1353,117660160016436),(1354,9999908916),(1355,572019281996005438),(1356,12415582260),(1357,105015844151461),(1358,12416016438),(1359,1148555359906676919),(1360,101165002981511),(1361,1153060609002676412),(1362,454892702778163205),(1363,14295687315),(1364,945856537129287827),(1366,7010591510958125162646),(1367,118210453495989),(1368,30225949706249592599789572),(1369,9076770979995400429718),(1370,9482761497347282509889),(1371,972859992011604020),(1372,1013428677844189334),(1373,118757189025927),(1374,69825498669118),(1375,609133602681357522099328303254),(1376,11342733424),(1377,9408668240540568174742),(1378,382843355748802580),(1379,1153061707440652496),(1381,1153061705292939448),(1382,10134519894),(1383,968375087236669494),(1385,1153060605781278896),(1386,563012082607030332),(1387,118761551667348),(1388,118757323341969),(1389,69827377725500),(1390,1013431976714764493),(1391,1153060606586691772),(1392,118759605215365),(1394,118759605215382),(1395,1153061709319749815),(1396,2271904730338006202848682145497134),(1397,9445881522749001547998),(1398,262473817100029646078455365636),(1399,1080924390957080656),(1400,32989040255012),(1401,262473514794756239832709087236),(1402,563012082606768164),(1403,572010484829143110),(1404,16980336855),(1405,463901001477644326),(1406,34088551882790),(1407,16980304085),(1408,1842001937495810054),(1409,572024230267854903),(1410,609140250592629665003625169044),(1411,631417430304242523251770835068),(1412,5192923329947298464132501670453342),(1414,123707407384712),(1415,69827377856604),(1416,571992890495377446),(1417,247613700556306142509884555268),(1418,119687567144360528807575596),(1419,1148555905367113890),(1420,562985691106377760),(1421,1153027619828400290),(1422,508960090515308561),(1423,103912238432348),(1424,563003285440184388),(1425,563017029335531597),(1427,9002857885867559002276),(1428,120958897053836),(1429,67623992074260),(1430,563009333223923732),(1431,67627213692996),(1432,869298644079460514),(1433,140202498285778),(1434,9002839869819446468756),(1435,990895282047819909),(1436,1126004373065261234),(1437,69825297096763),(1438,454916894383292493),(1439,15369306214),(1441,572010484829167686),(1442,9224227824150620070042),(1443,9445881522749001547966),(1444,1157564209166614592),(1445,563017031214735452),(1446,9408947464267556602022),(1447,120958896734355),(1448,936843841591451784),(1449,936845491127328910),(1450,563000534983155732),(1452,1144031964371361887),(1453,114358941237381),(1454,130684215305682987609829792197967079325700),(1455,563000534983155748),(1456,120960977436820),(1457,118759605059729),(1458,81919790981202),(1459,1013431976379195575),(1460,563017031214342189),(1461,623988277804311466755734274188),(1462,113260906021007),(1463,1153061707440685272),(1464,98967388733492),(1465,123709823836368),(1466,136901949841586),(1467,33539064520742),(1468,623989788666347991375547498620),(1469,936844941103079560),(1470,572024230469492830),(1471,9445854497301537136824),(1472,990895283725566097),(1473,508966136890007569),(1474,1040455223679320279),(1475,972895730301067411),(1477,58337607609948269775757474),(1478,9002857885867424759829),(1479,106115557081250),(1480,9445881521099733999809),(1481,60480052568102),(1482,123709353820293),(1483,55617266090229096805867612),(1484,314470321470415540720478142508),(1486,9002983986656991133829),(1487,91816603738182),(1488,9445818456959444811989),(1489,9445602261634725052578),(1490,67627347927110),(1491,1153045214430691533),(1492,1153060607929024717),(1493,626468994951359375908892221589),(1494,9445818439364976771234),(1495,1153045214162247888),(1496,14497022085),(1497,563017031214735420),(1498,9076870067985174544455),(1499,118759605059717),(1500,972894630654935133),(1501,103366442524836),(1502,9445602264933327036583),(1503,9335137974922451017890),(1504,633902378211998707192279056546),(1505,9408708773487305965734),(1507,21104030009139818081447655068085469228),(1508,8855473099851636269140),(1509,562985691710447648),(1510,1031445275242807444),(1511,139104395993308),(1513,9445800442560801079501),(1514,1135012671898681519),(1515,8523224525002509566087),(1517,8117540287059636330629),(1520,9408852906269715611798),(1521,55617339886213690410459230),(1523,572019282331623472),(1524,9408965512753543241791),(1525,9445602261634725044374),(1526,56631627399206),(1527,9408924972108614082722),(1528,972895731106373767),(1529,9445602261634255257762),(1530,118209849516195),(1531,132506252386497),(1532,1139516821281816738),(1534,73752444949314401467441285),(1535,869295895434543254),(1536,118759605330068),(1537,1010197460063806521014512951362),(1538,860283745827127432),(1539,1747442840008957956),(1540,72846082535910472374624418),(1541,77380661375799826956173462),(1542,563009333827960868),(1543,1080994217999302821),(1544,9445881522749001416894),(1545,869298094524989503),(1546,123314603042287727034376258),(1547,508967237811044429),(1548,9261373529272213880982),(1549,1148555356550946997),(1550,7584178224),(1551,968371786755506323),(1552,14429888659),(1553,1080994217999343788),(1554,47832917008403),(1555,972891882010476677),(1556,53332421550148),(1558,140204712845505),(1559,1080994217999442092),(1560,15369404468),(1561,7121289990348714901666),(1562,1139531666433941652),(1563,120960709206197),(1564,47832447107091),(1565,981897982156210240),(1566,69822679752751),(1567,114361021636741),(1569,121501739794452),(1570,454899300049461268),(1571,1148550409084174512),(1572,106115154485424),(1573,981896880765149317),(1574,792728651904909447),(1575,103914922221588),(1576,508960089911697440),(1579,122060287959175),(1580,563012082607079492),(1581,138553766846531),(1582,16912310332),(1583,572025879736918076),(1584,4612194980717128228900),(1585,18445188599786478742658568088633950262),(1586,17614096554156082120664081284723015724),(1587,38085074315869460290191404),(1588,8389484636),(1589,1108004270019068039),(1590,1393962650317358500624415881583126218140696582),(1591,972895730905170070),(1592,68725651243067),(1593,69827176046639),(1594,123156644528224),(1595,69825296998447),(1596,307042983687519092713074475052),(1597,549493036447842323),(1598,127008492937429),(1599,117110941868213),(1600,1108007568553975958),(1601,9408979023553701462238),(1602,13503584176538181550119),(1603,7181475876),(1605,30239858483222),(1606,549495786166698034),(1607,68725651152941),(1608,2435204416456364179460),(1609,68725651284027),(1610,56631425687559),(1611,59380540940324),(1612,463924644199129120),(1613,860257356205662311),(1614,59380540940356),(1615,1139516820879220900),(1616,9482446177196128600118),(1617,55531578957860),(1618,8523702366),(1619,69825297129531),(1620,8117134914162153488436),(1623,9445881516150925017278),(1624,134702322122836),(1625,56631627014151),(1626,563017030409003053),(1627,4501496501875354517541),(1628,37782953708079925550268453),(1629,563009333827764284),(1630,99517144940692),(1632,9445881522748665929948),(1633,127008023158934),(1634,7932969250889076744342),(1635,9003002017000365523125),(1636,9076766462650871070886),(1637,972895727079120967),(1638,7181475908),(1639,69826370846779),(1640,9076748448252428738710),(1641,1148522920823586978),(1642,1085481321462112396),(1644,9076653868811560337447),(1645,8043748802220791185540),(1646,123705125666961),(1647,2271899778577775274351287710793772),(1648,972878686729674885),(1649,981902380337037398),(1650,9445602263833748349104),(1651,21103644601263457654040081686669410348),(1652,1139547059999326328),(1653,77078097884006443927306402),(1654,972895729361526931),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1657,73752924434039987816964244),(1659,563003286044188704),(1660,12885819456),(1661,1085473625552068770),(1663,1098981675520925859),(1664,9261364504478491115668),(1665,391858251249393671),(1666,1098984424299995299),(1667,1080983771162443888),(1668,118211795656837),(1669,68726725247067),(1671,1108004270019068111),(1673,633902378359595187678180262094),(1674,972890232742617221),(1675,572025879736934462),(1676,116558232862804),(1677,1085481871150817420),(1678,67623992074276),(1679,123155436830816),(1680,792713258406576263),(1681,1026922432013566006),(1682,1013431976446263501),(1683,9408965512754617835710),(1684,1468220762757849127),(1685,33853944789819434383802372),(1686,138550881722492),(1687,463906499438460975),(1688,463901001544548359),(1689,572010485164728400),(1690,292766964148076561),(1691,463924642990972935),(1693,563017030878896181),(1694,572025879535558743),(1695,76473560971029160861778068),(1696,230282539526695494737429979142),(1698,101165137199237),(1699,1153045214564909263),(1700,140752589619407),(1701,572025879736934494),(1702,5192928283521803777459651633201326),(1703,118759605043345),(1704,17614299425298978765985462970919084038),(1705,92368775749764),(1706,7969822201691040301188),(1707,118759605330088),(1708,118759605313669),(1709,77380661434355418943291554),(1710,11275526276),(1711,76473782561672966145056988),(1712,9445881521099398504670),(1713,9335065929974743072916),(1714,571992890495377430),(1715,92369379704964),(1716,4612194980715181908021),(1717,4612194980716792520757),(1718,9076798002144061571255),(1719,131404995559591),(1721,1153045214430691535),(1722,855780146803818641),(1723,120958896939141),(1724,563003286044188752),(1725,508966138030718993),(1726,950348591616041092),(1727,508960090381090833),(1728,815249950120132740),(1729,136905774923902),(1730,756685011478978694),(1731,92369111359625),(1732,118759604945031),(1734,92369111269508),(1735,118761685311583),(1736,572011034853392434),(1737,8449455563656138211476),(1738,118759605043335),(1739,1148550409084141744),(1740,8855513642150263242902),(1741,10773389469341865779204),(1742,7859159753297432559764),(1744,11275509894),(1745,1031445275444158612),(1746,101165137272965),(1747,423386199232012307),(1748,9076798003793396162695),(1749,4685981953163004616783),(1750,1153061707238989974),(1751,76773910812999653366964319),(1753,1035925232349929606),(1754,7181320242),(1755,508967236401635345),(1756,563000535318634528),(1757,1153054010859307224),(1758,1153054010859307223),(1759,869295344739205270),(1760,959367887847833764),(1761,9003002018649834406021),(1762,123707407540374),(1763,1139534415213011140),(1764,562985691106394148),(1765,118757189099655),(1766,549493036112338997),(1767,309512818325312516277834014773),(1768,37782953708079374922121269),(1770,571992890830938160),(1772,97311141642300),(1773,140752589668572),(1774,120960776315013),(1775,62129655373895),(1777,9003002018649833898131),(1778,9445881516150522241214),(1779,1013431976714764433),(1780,423386197419933718),(1781,981901280825409620),(1782,9408924944619749523601),(1783,1148550411231887568),(1784,77380144857966262831538351),(1785,62127776063527),(1786,69218973125734253294755900),(1787,1153060608667254977),(1788,999917878962151559),(1789,9445872508949119828137),(1790,633902376256387107108951031860),(1792,972883633726734484),(1793,972878685924409492),(1794,98410451886118),(1795,1153061708514320574),(1796,1139534413736353968),(1797,959359089606967428),(1798,1085491220154384600),(1799,9335065929974743187604),(1801,990910677895004293),(1803,9076770979996205965462),(1804,14905446628856040955950),(1805,9002984002601856114836),(1806,562985691710398496),(1807,8523251547150365376678),(1808,2292182188181463838263381710028846),(1809,83017289097266),(1810,1013431976446263389),(1811,1010197459362776192571587182654),(1813,9076798002144061571207),(1814,1153061707440685263),(1815,9445746396616225063119),(1817,4686035998007800373303),(1818,81917643235378),(1819,123709823844559),(1820,2576128490155799620174094440783916),(1821,15089819494550180372486),(1822,819738155108302902),(1823,123709689569415),(1824,968389931314954423),(1825,633901773896676362166604251298),(1826,170161456337575601869779096912309474443270),(1827,104465886945446),(1828,563017029805056045),(1829,117110337773716),(1830,101165137297553),(1831,15053110685878018891834),(1832,131957436235919),(1833,563000534513369133),(1835,1468229559052197894),(1836,2515298598550835422096582739853378),(1838,100066900361270),(1839,21104009714348698306058638328865505342),(1840,81919790997589),(1841,18777495625973433720823837405930176548),(1842,563003285574426644),(1843,69826371084375),(1844,572017629976780822),(1845,8523395679932774809762),(1846,68010268680583492544380948),(1847,828762948495523990),(1848,117112082702469),(1850,9335178535359059173437),(1851,9002961468658854166676),(1852,2150158273189152981948456065581074),(1853,563009333223759925),(1854,9002984003701568602245),(1855,76473782561602588071436305),(1856,2576128491667288936085707345477676),(1857,972883633726718085),(1858,1153027620096901303),(1860,101166412382356),(1862,1153054010859290837),(1863,9076811516241478312086),(1865,8032148677598882970545627991564341),(1866,9445881522749001416767),(1867,572025878327337013),(1868,136349442162808),(1869,30830043577577798159613956),(1870,1135008822265348150),(1871,12876304794493026664514),(1872,262463237744553761983627837444),(1873,1747451633954234372),(1875,32038674285319895036256262),(1876,572017631654699070),(1877,572017632325853246),(1878,972878685924409479),(1879,1008926177124515936),(1880,262470492037476332790507159556),(1881,495452587550883862),(1882,7305658333200229924999),(1883,1148524020133937302),(1884,130306893258900),(1885,262472305979671137239970709570),(1886,247607957346947703477347958790),(1887,21104029996757394931255398484823957557),(1888,572024230469533775),(1889,9002857885317668872356),(1890,2435204417556077133828),(1891,119687567288493311217205314),(1892,972883634666258580),(1893,631424986976139917556459077794),(1894,120960574849172),(1895,14765695109),(1896,8117540287063663362181),(1898,7969889745238882320518),(1899,972894629849530501),(1900,1153045214564884688),(1901,572008833883758630),(1902,563003285440184340),(1903,119688268305299409180672066),(1904,9335065929974877429893),(1905,118759605330056),(1906,972894627433259077),(1907,262474119257666047147430658054),(1908,1324119320187691014),(1909,123707407655081),(1910,1153054008711504041),(1911,9003074083391570214949),(1913,68723436593188),(1914,103907406004244),(1916,454910295165779973),(1918,869298094323564692),(1919,12148088982),(1920,55531914371117),(1922,1157565308946219104),(1923,15089914069593136472110),(1924,17614238568164229386743457245607403566),(1925,140754468872417),(1926,9076901570639759335590),(1929,572024229798355023),(1930,123709488275664),(1931,122407539720160235898421252),(1932,139104395993310),(1933,1157564208629153856),(1934,69826370871355),(1936,1153061709319774424),(1937,9335178535360133824705),(1938,68726725271643),(1939,1010196855158174857030877593632),(1940,68726724976693),(1941,1153060607929073880),(1942,1107989974287311011),(1943,1035947774888738918),(1944,2150158270771006118243477641109550),(1945,508967236401504301),(1946,62129789599789),(1947,307041169819187842248950251586),(1948,21104009714348698342952134173939826754),(1949,1013431976714739920),(1950,307041169819187842248950194242),(1951,32040297616812779986280454),(1952,9445881521098123124919),(1953,563017031214809165),(1954,563012083211083856),(1956,14905541226988472623148),(1957,123707407384724),(1958,9482765964655509372982),(1959,4685981961960171290686),(1960,563017029469773901),(1963,243207025671061508),(1964,1134990128218931324),(1965,32040223973969267557703701),(1966,869299194305118257),(1968,65894058146388948185825332),(1969,125907034874034),(1971,10625756967759084126224),(1972,122105418783589787358388268),(1975,8043708269823003770934),(1980,105564458582080),(1985,981897982156111924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710907 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc47089bd1005 0x126c1d883378bf2 0xe1e30088de86d7 0x30c260846d86d6) (w 0x137402180471d12 0x3bc29a852f0936 0x3b416482f31dfe 0x1e4296853703f6)) (q (w 0x17160148077138a 0x3bfc31dc60511cd 0x14b429b82c905e6 0xa44e280ed00f2) (w 0x16ec5b8468580ee 0x1cec6ba47938b9e 0x1cee0a4820b0646 0x2460d4809100b1))) (q (q (w 0xc8c0f38eb90e45 0x4dc09a88810122 0xdbc6ba41a990ea 0x215c0d481490646) (w 0x1e4c46f86c11cfe 0x3244011802100e6 0xf2c02380c30976 0x3bc24d84dd0086)) (q (w 0xbcc77f88750df2 0x14dc0fd80ed0592 0x1e4e4e280790a5a 0x3bc29a8043066d) (w 0x11c24d84dd0a5e 0x7ec16482f31dfe 0x3b403c852d0a6e 0x1cec42b4337938a)))) (q (q (q (w 0x237c3608e7f0352 0xf2c19b80210762 0x130403988750df2 0x3bfc24d84dd0f26) (w 0x14b429b82c905e6 0xcde4e280ed00f2 0x1640b0808b10ad 0x220423781bd0b52)) (q (w 0x48406c80cd07ea 0x840d4405980e6 0xc8c046836f02ae 0x1b0473f871f10ae) (w 0xcdc1b588df1626 0x13041d6807300b2 0x21d42e286850f26 0x10c1e580471dfe))) (q (q (w 0x14d4297849b09ba 0xb2417986f901de 0x1e4296853703f6 0x1dc01489c501da) (w 0x6a630289b280b3 0x1abc0d685971a99 0xdb45168a2b0fb6 0x19d43bb81fb8db2)) (q (w 0x3a743da81d70352 0xdcc2cd86e1120e 0x69457e41a99156 0xb2633f823f06f2) (w 0x26f4179c5f91339 0x3bc1238e3b14ea 0x14dc07688cd0352 0x126c26e89c50086))))) (q (q (q (q (w 0xa403b807900b2 0xa1466c41a9808e 0x199c46181e71726 0xd946ad816f0c96) (w 0x1d2c66082411182 0x2c720b7c6d910e2 0xda400c433782c2 0x20403d883103ce)) (q (w 0x4dc09a813900fe 0xda64388149029a 0x165c04f848d0031 0x55c0af858f027a) (w 0x36406688310116 0x13046a0830306d2 0x3b4023836d02d2 0x215403888b30a5a))) (q (q (w 0x22cc0b788c9066e 0x137402183cb01da 0x1e429689c50936 0x21540b0893a82df) (w 0x30c0638e4d0efe 0xaa4077824705ce 0x3b41b986e102de 0x2714021828b0a6e)) (q (w 0x1e402c849b09ba 0x6a4023802900ee 0xda6021816882df 0x171624d836b89ba) (w 0x3341b6811b1091 0x1ed41208e8901b2 0x3b43d282d31582 0x53412883228483)))) (q (q (q (w 0x1a162468081014a 0x1a14683858f0d0d 0x1cc07688a510ce 0x24ec22381610c0a) (w 0x31c71d877f14ea 0x90407782470186 0x271402185370a5a 0x1e402c849b09ba)) (q (w 0x6a4023802900ee 0x1eb447d41a982de 0x24ec2248ee70c02 0x90624d84dd0b52) (w 0x1a1e40187ad1aa1 0xdec33f84511dce 0x10c02385a31a82 0x130429a85370a5e))) (q (q (w 0x22545a887b486f7 0x904169860110c6 0x3b9c3d6846f00e6 0x13742d484491276) (w 0x17141bd849b008e 0x14d429b852f01da 0x126c26e89c50086 0xcdc0b7807900b2)) (q (w 0x5be01480770352 0x1f044de84510591 0x1df453a8c151276 0x91c0638e3b0efe) (w 0x14bc0d4816f01de 0x13744e280430a6e 0x1dc03c80590936 0x271202cc0470052)))))) (q (q (q (q (q (w 0x5e42e640778052 0x6a609a820a82df 0x5d40b98ac310f1 0x91e2288f448483) (w 0x91a164c6ed0a45 0xec43bf8edf0892 0xdee77f88be848f 0x168e07680db1e95)) (q (w 0x21c406d858914d5 0x3b41bd85a305b6 0x168e180852d138a 0x2a6446886831d11) (w 0x4d444045c59162 0x494105806b00c6 0x36432f420b90ea 0xe1a105c20b019a))) (q (q (w 0x16cc3ab88e7048e 0xcac06181210982 0x171407785890416 0x14b42d188b111ba) (w 0x3b426e80430602 0x486023849b138a 0x82e4e280ed06f5 0x1d342c480c9160d)) (q (w 0xccc60540c9919a 0x20543a685891216 0x162417e82db0d8a 0x91e362874d102a) (w 0x12fc0618cbd0191 0x126c10589c501da 0x32601480590242 0x27140768641097d)))) (q (q (q (w 0x126c06488b111ba 0x302a064c02900b2 0x1d3450f85890f3a 0x32f417ec871119a) (w 0x2de2180c52d01da 0xb6c18080cf01be 0xc0629680ed05fa 0x242123c2db048d)) (q (w 0x2294424832100c6 0x1804611409181da 0xcae039851107ea 0x5cc340823b0395) (w 0x16d4605811f08de 0x181404885890b66 0x91c06780df0536 0x287c38d8a5d0c3a))) (q (q (w 0xc0437c86c50e9a 0x13741e582fd05b6 0x126c10589c501da 0x14b401480590242) (w 0x16246ed40918192 0x24446e88eb0e9a 0xa409080c90a5a 0x9c589409180b2)) (q (w 0x3a22064c2970282 0x46c170811f831e 0x22fc48982e106b6 0x171c0b54121814e) (w 0x9c38485330d32 0xa5425f84c109ba 0x260c061816b9472 0x23e4139889d1d12))))) (q (q (q (q (w 0x244c17080a70242 0x224445f892d0936 0x1c342e48b128243 0x13043488277004e) (w 0x82e24d82950532 0x7cc0f580991ecd 0x11242298ebd00b6 0xa4c6a08edf0fce)) (q (w 0x1ec40b482731b9e 0x31c3be877f0f1e 0x126c186820b0152 0x91e021892d03e7) (w 0x1a8c75786450e45 0x28b42c785970606 0x1be449681e11a82 0xb4c07688910f6a))) (q (q (w 0x12fa0f0c52d11f2 0x1302064c4c10192 0x260c0b484bf03c2 0x126c26e8043048e) (w 0x16409089c5117e 0x1f4a0f0c0290122 0x34bc20386990dea 0x1f4a14dc3cd0b76)) (q (w 0x8fc34c829305de 0x377c33f85c30b92 0xa6c1368e5708a2 0xbf63fe878504e6) (w 0xc06185817d0525 0x25e42f982fd12fd 0x126c1d783010536 0x31c3c28e3b04e6)))) (q (q (q (w 0xbf645f8c75125a 0xc042dd886f0535 0xf7a14dc2730936 0xdee37c897f1e0a) (w 0xe1e75e83050fa5 0x10842ec88c70a7d 0xa4c0fa86810cfa 0xdec1c3830b048a)) (q (w 0x9b4697829b12ee 0xbf425e852d07fe 0x1e1413989830936 0x24b471d881f018e) (w 0x78413980ef0192 0x271426e8043048e 0xa424d892d0242 0x6fa090c09100b2))) (q (q (w 0x620dfc5591b5a 0x80404a814d0aae 0x4e41ca81e704ba 0x1d0c2358b8f026e) (w 0xd845448dad02b6 0x21c445a875b0b12 0xa44e280ed104a 0xe5a0f0c1210186)) (q (w 0x182c3ad835b04b2 0x80605382410f6a 0xa4518823706aa 0x5aa11bc12100b2) (w 0xa424d823704e6 0x784023809100b2 0xd7c100861a82d7 0x5044e942019462))))))) (q (q (q (q (q (q (w 0x12fc260802703e2 0x8de0778a39052a 0x8041398d03138a 0xa424d81e102d6) (w 0x11c090809100b2 0x59604c816482d7 0x786021804703e5 0x23343a68589037d)) (q (w 0xd0457e41bf90e2 0x6fa0f9c661190a 0x78407680c3104a 0xa44e2849b09ba) (w 0x164048812102d6 0x80600c896c837f 0x126c26e81e1069d 0x4840b58029138a))) (q (q (w 0x3712120c0590122 0x647b742479d3a 0x2ea42bd82d304db 0x144471685b3025a) (w 0x3b4123874d00e6 0x90424d84bf0a5a 0xa44e284dd03c2 0x126c0df80590242)) (q (w 0x274a090c09102d6 0xa540a080270616 0x48413980ef1472 0x7840df84bf0982) (w 0x5ac4e284dd0086 0x126c02c8091008e 0xd440f340598052 0x4860dd838e8123)))) (q (q (q (w 0x1da0a0c5370411 0x23b403bc8cf082a 0x1e5c4e2416b80b2 0x20bc42341bb8b36) (w 0x3b474480d9019a 0x233c1708029138a 0x8da0dfc0591246 0x6fc48482731a06)) (q (w 0x27140768e890186 0xa424d89850282 0x248c46782e1129a 0xb840dd816b00b2) (w 0x16446780291246 0x1de02c80768283 0x1e453a89bd0879 0x3b44678825130a))) (q (q (w 0x13740218e3b0186 0x5044e2894d0936 0x16403b88ed0052 0xd0411f838082d7) (w 0x25341e686868377 0x14bc26084250086 0x5ac0c2849b097e 0x126c26e85f9133e)) (q (w 0x50403b88ed138a 0x1e6402c88cf0052 0x3b4467890905a6 0x61602c8029138a) (w 0x3bc14a830d0191 0x10c4a6818504e6 0x23b44e2849b09ba 0xa40a0805900ee))))) (q (q (q (q (w 0x14dc30b402982d6 0x23343628d3e80b3 0x194418828300b2 0x2714076812500da) (w 0x16606188b10ada 0x4a46ac8d951b19 0x22fc064c51100ef 0x22c406180590283)) (q (w 0x1b40328d8080b3 0x1b1406d8125139a 0x39944e288cd01da 0x64c043416b8ada) (w 0xc9c3a2829d029a 0x39b4331848901b6 0x356424d84bf0a5a 0x3b46aa41858a22))) (q (q (w 0x35640c28565138a 0x1640b588bf0a22 0x8640d240599162 0x61661c8c2502d7) (w 0xa445a8a6f00b1 0x6fe09b8b8a80b3 0x21400a42378292 0x110413180868483)) (q (w 0xd4c11b8145071e 0x1d9414f4087837e 0x1cb41a487a6837f 0x59a11bc2b3056a) (w 0xbc438386990bb2 0x1bac3988b3b1356 0x1a642ec8ee682cf 0x11441ce8c62848f)))) (q (q (q (w 0xa0e24d84dd0e62 0x59c14182ab048d 0xe7402184510ffe 0x14cc26084dd0e62) (w 0x270c4f489c50a76 0x91e014849b0dd6 0x21ca141c7650719 0xa740c6879f1a3e)) (q (w 0x36c014856d064e 0x2a8214dca6f00b2 0x3dc0d4429f80c6 0x15b43cf89128353) (w 0x3f430542ab8052 0xaac06780df1086 0x15b453780590536 0x29bc3cf429b8052))) (q (q (w 0xa42b6805911ba 0x9641a942ab8536 0x2fca17ec89b0732 0xbf4196831d14ca) (w 0xaaa18ec76505fb 0x15b414d88dd0636 0xa6e53780590052 0x162048c3570121)) (q (w 0x3a22155c29b0832 0x16414d8a6f014e 0xcec54b88e0814f 0x2efc08d85f911ce) (w 0x3bc236431b90ea 0x130401f831b11a2 0x14bc06c80cd1102 0x237410489c50a6a)))))) (q (q (q (q (q (w 0x234c0238a6f0936 0x91c475802900b2 0xaac14d80a70186 0x30c12388eb063a) (w 0xaac43a88d3014e 0x16602c8a6f0536 0x29e014856d0281 0x24d20a0c51114a1)) (q (w 0x37c41880fd0a22 0x15b445f80a7019e 0x1fec1ea40a78052 0x114123c1a50f8e) (w 0x39a415b85df043a 0xd0c2b9849b09c2 0x14b40d4429b8052 0xc6e43889e90557))) (q (q (w 0xc6c01282ab0979 0x26a155c8710936 0xc6e418809b8a22 0x300c3c480210556) (w 0x15b445f8565116e 0x15640d442ab8052 0x26c093806d1062 0x2334438831d8a22)) (q (w 0x15b445f85650556 0x3b407880db0052 0x2a641a18c250536 0x29e0148059014e) (w 0x177c10e87c90349 0xd0c39b8edb1c4e 0x14d429b88cd0406 0x137402188b700f2)))) (q (q (q (w 0xa402c89c50936 0x32654c80c880f3 0x11442ef821d048d 0x10c1a187371db6) (w 0xa44e2849b09ba 0x37c0a08830848f 0x2a6445980c9019e 0x29c03c88bf048e)) (q (w 0x1e7c47c407980b2 0x32616d886b014f 0x3220d4c01b0351 0x32603c80290ada) (w 0x322155cdc510b9 0x3b465e40c981b6 0x16414d8079069f 0x2c3463a43558192))) (q (q (w 0xec416d82ab00c6 0x130421284070f12 0x30c06780df13d2 0x309407680f106aa) (w 0x11c06483430536 0x126c2b685710ae6 0x32603c802900b2 0x32403c834f1389)) (q (w 0x16ec437407981b6 0x2a425d8c6c8193 0x1a64058827c8557 0x27a42998ee70bb2) (w 0x3d441a284510556 0x329c37589c3146e 0x126c26e8043073e 0x2c60148059138a))))) (q (q (q (q (w 0xf345be86f11e6d 0x30c54c86f684fb 0x2344458849b0982 0x2a6477542ab80f2) (w 0x15b446e88d11162 0x8221a7c0790052 0x3962104c8b10976 0xfd449f8e6708de)) (q (w 0x181428888e713c6 0x17e4470807311aa 0x238449f863a86ab 0x2a644e280ed0bf2) (w 0x1e41a788b111a2 0xd5446e8d510052 0xf3410489e9084a 0x3b454c85f911c2))) (q (q (w 0xeb44e280430796 0xa424d84dd0162 0xaac03c88b111a2 0x1c1429f40b1869e) (w 0x16cc3ec876f1036 0x39b429684250926 0x209406189e90982 0xa6c46e80ed0a22)) (q (w 0x15942b685710ae6 0x235445880b1048e 0x126c02c837300f2 0x16601487270dc2) (w 0x130403cc0c30249 0xb4c24d807301fe 0x8260fa82928163 0x3d24399867906f9)))) (q (q (q (w 0x1bac186870d16d2 0x92438282068537 0x29c1708a310ede 0x124c48184c10186) (w 0x198c2d885b310b2 0xc2b286e10a5a 0x1c9c25e88f90a22 0xa42b6849b0162)) (q (w 0x30c2968a6a8163 0x22fc07f84c1097a 0x126c05888711166 0x2c6014856d0aca) (w 0x81e041878103cd 0x2482155c33b0235 0x3baa1a7c76b0ec2 0xc34105435585a6))) (q (q (w 0x63c01f882f1226 0xe7402c8e890186 0xd5407f82d30162 0x3cf20c7c0290ada) (w 0x15b41ce85730ae2 0x63c3f8820b8052 0x63e05882d301fe 0x371405a80d91c79)) (q (w 0xa42b688f9014e 0x7d431840b5831e 0xa6c38682990b92 0x12ec05a8a31061a) (w 0x3d443ff883500b2 0xa42b885730dd6 0x29a05ac0b1073a 0x27a418680c31462)))))))) (q (q (q (q (q (q (q (w 0x63c02c80b515b6 0x3ce2053c0290ada 0xe742b880a7084a 0x29e014856d0162) (w 0xebc27080f311f9 0x209447d80ed0bf2 0x29c4f480c30c02 0x16424d818f11f2)) (q (w 0x2c401485710ada 0x7d40138d9a814f 0x2d6186870d0532 0x79a079c6550cf9) (w 0x4dc09a88311aee 0xaec0af815b009e 0x22d41178359171e 0x14b425d80b51462))) (q (q (w 0x13e45980ff10e2 0x31c34c85c315e5 0x2b6c58784bf051a 0x3d4460187bf009e) (w 0x159402c849b0dd6 0x2c41ce85730ae2 0xc72027c0a70052 0x233410584bf0186)) (q (w 0x22cc45f80ff009e 0x15b405880a710e2 0x13e014849b0aca 0x314063877f1dbd) (w 0xd2a053c4c1097a 0x1ee43f08167016a 0x14cc76f87d10ffe 0x8843758f510976)))) (q (q (q (w 0x10c51b8451014e 0x2c624d804709ba 0x2cec06280c71d41 0x2c456d84bf1c92) (w 0x137451b80430442 0x1bac4e18047138a 0x13c02c80290936 0x314063813e8163)) (q (w 0x11c4e284c109ba 0x2d602780590936 0x271407682d31b89 0xffc1ea413f809e) (w 0x26cc1a78eec82cf 0x1f2c3f0834a831f 0xa6e2d48978851b 0xc767a48b990e6d))) (q (q (w 0x1ffc18e830b1a81 0x47a18ec425073a 0x14bc72f833b0236 0xf3418e411f85a6) (w 0x6b414d431d8086 0xcec14a82bb06ee 0x114439887370d22 0x47c18e8ee70892)) (q (w 0x109425d839d194e 0x47e02180ed05a6 0x364066882f1091 0x3de416986051d12) (w 0xaac427429b81da 0x114406c80cd0e6e 0x25e42978ee71d12 0xa6c5f182d30bf2))))) (q (q (q (q (w 0x3b426e8043023e 0x164014849b138a 0x10941ce80b1009e 0x47e169813f016a) (w 0x16a439b83771a81 0xc74773844908a2 0x68c3e18802827f 0x17e413e88fc8347)) (q (w 0x166c302890309ba 0x2c402780290936 0x47c05a8425073a 0xe74653813e8537) (w 0x4fe021852f084a 0x241c6508dfb1205 0x86458042ab91de 0xf3454b897d14ea))) (q (q (w 0x4fc51882ab1cba 0x23e44e284dd0086 0x164014849b0536 0x2d41ce80b1009e) (w 0xdac4e240b1823e 0x2c424d84bf009e 0x5a426040b180b2 0x1fec40e8166823f)) (q (w 0xc2c4648f4904fa 0x109472f8d41179e 0xa40f088cd023e 0x137402188b700b2) (w 0x166c02789c50936 0x20c208fc0b10a5a 0x5040948bb7019a 0x22cc288811f1462)))) (q (q (q (w 0x13c05889c501da 0x5060b484be823f 0x13740218059023e 0x47e02789c50936) (w 0x1cdc33f833b1eb9 0x2f8c773844908a2 0x28c41978bbf1192 0x2d4466813f116a)) (q (w 0xa429b85350a5e 0x3b44598871116e 0x13c4e284dd0086 0x16424d811f117e) (w 0x10c02c81410162 0x13c4e2849b09ba 0x1a642ee83d4809f 0xacc3e3872d0ff6))) (q (q (w 0x15cc26d8237056a 0x86c0b283808163 0xe1a05ac343187a 0x32408fca610616) (w 0x1f0402d80b5034a 0x108421687b30f1a 0x1dfc3bc877d0f0a 0x130405380c71e6e)) (q (w 0xd0c58882a90006 0x3afc6a0413f84e6 0xaa4001813f0416 0x138407785730ae2) (w 0xa41398d030162 0x4fe027849b00b2 0x9cc3758ebf1c89 0x3ac20a0c2a90006)))))) (q (q (q (q (q (w 0x130414b8425004e 0x3b4077864102cb 0x15c42b980b109c2 0xc24d8d0304e6) (w 0x13c02c80290552 0x2bf4774873682cf 0x69632084c082d3 0x1dfc3e783491c4d)) (q (w 0x2cec01381f10f12 0x10946a0829703c3 0x3b407781a50976 0x9cc0b38a0b138a) (w 0xaa4001849b1a06 0x59e02780590052 0x29e51b8451014d 0x1cc170807902c9))) (q (q (w 0x4fc07680ef1226 0x15c42b980b109c2 0x126c68182730ada 0x16401482a90006) (w 0x78203cc167009e 0x130414b8295084a 0x596154800304e6 0x244c0d2c2e11d11)) (q (w 0x7dc0f6809883c3 0x26440c82928133 0xd1c2d487cf02c6 0x389c22484570692) (w 0xc139853514ea 0x2663d98a0b0552 0x1de43c6805b03c2 0x30c06385e90efe)))) (q (q (q (w 0x271407680ef02ca 0x59c03c8a0b048e 0xaa4001849b1a06 0x1e602780590052) (w 0x9cc1a180b5023d 0x19ea05ac2a90006 0x20940f0411f8fd6 0x138407680b502cf)) (q (w 0x16c1d78429083e 0x15c42b984070162 0x12f401482730ada 0x1ecc3c285e90186) (w 0x31c3bc878d0efe 0x31415480031a06 0x13c24d8079097e 0xd1c74940b580b2))) (q (q (w 0x59a0f0c9c315b6 0x16ec6c841678186 0x107c72b83b5080e 0x59c0f6c5a50892) (w 0x282c12389c501da 0x17a43fa87fd016a 0x1e425e84bf018e 0xc24d8d0304e6)) (q (w 0x13c02c80290552 0x3bc0a088cc80f3 0x22d428884e10806 0x9cc296813f0162) (w 0x164027849b1a06 0x15b445f85730aca 0x2322058c0790052 0x107c2138f19023e))))) (q (q (q (q (w 0x300c20388cd075e 0x31406385e90f0a 0x22fc05884bd097e 0x15942b685710ae6) (w 0xc24d8d0304e6 0x13c02c80290552 0x384c41840b180f2 0x22fc09a85110136)) (q (w 0x16c19780990292 0x1de4053878d119a 0x31c2f484bb0efe 0x340c29681650186) (w 0x3bc0768a0b0936 0x2c412388b5138a 0x16401482a90006 0x277202dc079009e))) (q (q (w 0x15645d48e131d72 0x144466e819b0eca 0x7b445f4099865e 0x1ff40f088cd0132) (w 0x31c2f4877f0fea 0x16c25e84bf0186 0x271445a80ed01de 0x1e40588a0b048e)) (q (w 0xc24d8d0304e6 0x13c02c80290552 0x13e67d83948053 0x26841818f5d1839) (w 0xb5c0df8c0918ba 0xcec1a1897b1232 0x227c39887330ada 0xa4462860f0c26)))) (q (q (q (w 0x15b4775897a80b3 0x231430786130e62 0x238c02c88ff0596 0x178c4ca40598052) (w 0x1844307819d035a 0x1b644628b4d00b7 0xb2c13f8059135a 0x1e601488e311fe)) (q (w 0x2714076805b0581 0x364a04cc029118a 0x333426089890186 0xec430089888137) (w 0x9ec49c840516ba 0x138430886130d32 0x14dc181809b0936 0x2314306870b0e1a))) (q (q (w 0x1a64138807911c6 0xa4308849b0c26 0x26240618cf28137 0x2ac2053cccd0982) (w 0x30c01282a302de 0x15dc410880a8163 0x19ec124859d08f6 0x18343ce89a1183a)) (q (w 0x10141fd8401113e 0x14b42b289ad0c1e 0x29c05889e9016b 0x183404d89a90d8a) (w 0x238c462893907f6 0x1a6413d827100b2 0x1e401486110c26 0x1b244c4409b8936))))))) (q (q (q (q (q (q (w 0x2092053cccd014e 0x1c2c29b897b01b6 0x12fa08fc6130c1a 0x26a436280b50162) (w 0x183404d80ed023e 0x9ec02c893907f6 0x1a6413880a700f2 0x126c46286110c26)) (q (w 0x268204dc02911c6 0x1c341ba8c1d0c0a 0xa446286130c1a 0x12fc1908b8c814f) (w 0x1be436280b50d3e 0x265415b80a71352 0x3c427083d1008a 0x1644d6889f0136))) (q (q (w 0x1a64138856500f2 0x238c24d86110c26 0xc644bd409b8052 0x227c306870b0a6e) (w 0x2d9414040a78c26 0x29c65489a90a5a 0x231424d809b1232 0xa402c89ad11c6)) (q (w 0x231416d88e280b3 0x265202cc02900b2 0x1a6415685e30bf2 0x183c309849b138a) (w 0x231403c80590c22 0x3bac47f40598052 0x1b645a64079918a 0x25ea04dc56d135a)))) (q (q (q (w 0x231402d809b00f2 0x1a64138827311fe 0x126c02c86110c26 0x1b644d6405b8052) (w 0x183c02d87310132 0x1a6413988ff04e2 0x164308849b0c26 0x1a641398a9d0052)) (q (w 0x164308849b0c26 0x93c5c740298052 0x36d202cc8531746 0x4244a3405b84e6) (w 0x144c0944079821e 0x26e0148a188133 0x884053c1f90625 0x2d629b88868163))) (q (q (w 0x263a08fce5102b9 0x3f44a3413f8c02 0x15b44e2414181ee 0x270453d808682cb) (w 0x2c5c60d4087864e 0x2b544d8416783ce 0x5044e083030c0a 0x3bfc01489810a6e)) (q (w 0x18144d8416f892e 0x7861d78f36837f 0xcd477f89c10281 0x28e12d80a283db) (w 0x163c49941f783ce 0x5bc0f689b68417 0x5be014813f0052 0x2e9202fc05f1899))))) (q (q (q (q (w 0xcd45dd41ed8c9a 0x91e5978b4a846f 0x211a0b3c31f02cd 0x262c3c4427d80c6) (w 0x2112140c9bd080e 0xa7214dc06b00c6 0x5ba155c0db063e 0x2f4c38d416f8c0e)) (q (w 0x191c0b642ad9286 0x31cc07943199126 0x17e12d805e81e7 0x194418ec19f0bc5) (w 0xd7e312838a869f 0x721b5c0f71101 0x26a1bdc5470aae 0xec4260409b82de))) (q (q (w 0xe1e3758b4a82df 0x266a1c5c1391265 0x293404d43df8bf2 0x19bc3a3409b8052) (w 0xf342b984dc87f7 0x82e2cb820a87ff 0x4b2147c28f0b9d 0x280c0398ae10282)) (q (w 0xa420ac59b080b 0x39ec25d82948833 0x9cc30f830d1ad2 0x10a6014809b05ca) (w 0x10b61868b2b1a75 0x18144d884290831 0x106601489b7131e 0x106221ec0fd1eb1)))) (q (q (q (w 0x18c41d44198c0e 0x57c72887468893 0x1066300841888a3 0x2b12229c30d129d) (w 0x58423e4457804e 0x106620c8ab488db 0x106223dc1611afd 0x280c57044198c0e)) (q (w 0x3714014814108fb 0x125e01489f91302 0x3f407b8ae11085 0x2172289c7690a26) (w 0x144c07e80f708fa 0x106424b802913f2 0x11f45018ae488fb 0x11f620c802913f2))) (q (q (w 0x29ca24bc46507e9 0x3182289c53b0a66 0x187c29b87110522 0x26c29b849b097e) (w 0x26c44db853f827e 0x5944dc87590052 0x11f420c891f01da 0xa429f45778052)) (q (w 0x14dc3f8453f9362 0x11f42bb89f9136e 0x18c220cc0290832 0x181c20c447d9066) (w 0x26c4214813e8833 0x26dc48f84150c0a 0x1e0220ac0291302 0x75c0fd442986ce)))))) (q (q (q (q (q (w 0x14fa0fdc2d30f6a 0x105401489b70c0a 0x27e44538b1a882b 0xa4132853f86e6) (w 0xdcc4fc84048aef 0x21a423c8d78880b 0x26e42b6853f04c6 0x14fc45380ac8a7f)) (q (w 0x27e42bb89b1080a 0xdcc01489b70832 0x123c2dc40ad882a 0x1661668058880b) (w 0x36ea056c6070159 0x280c2d944158a1e 0x14fe0d08ea08833 0x9cc1a18e231b89))) (q (q (w 0x1d9448f8eeb120a 0x15de056809b0052 0x10ba2d1c5351731 0x10be2bb872706e6) (w 0x36fc5568bf90241 0xa445380ff06b2 0xa4056842f123e 0x170e2b68a968243)) (q (w 0x5942e182af1725 0xa42fc899b0c9a 0x48448280291302 0x10bc48f87631362) (w 0x4fc05680290aee 0x38ec14a41218052 0x1f6440483050fd2 0x126c0648699080e)))) (q (q (q (w 0x26c13980ad0e0a 0x30fc43440c98b76 0x322217c23b0492 0x25144e2856b0ace) (w 0x266c07f890501da 0x312a2bbc0290bf2 0x21a4246814f0a9a 0x229c11d8249085e)) (q (w 0xd0459e8a72829f 0x9cc18089e5067a 0x251424d856b0ace 0x4fa217c09b0052) (w 0x251a2bbc0290aee 0x28b408d8287135e 0x26042bb89b906da 0xa43aa89b90e9a))) (q (q (w 0x171609080ad0e0a 0xae22e3c161150d 0x1f540778341033e 0x12fc182851d0f12) (w 0x1a641808295154a 0x9cc05687050936 0x17e44cd85bb0136 0x3344a3803f0573)) (q (w 0x251474489af0186 0x26042e289050aee 0x4843aa89b90e9a 0x4fc01480ad0e0a) (w 0xc2c0c141218052 0x522bbc295052e 0x11fc244830316c2 0x15640a785b11baa))))) (q (q (q (q (w 0x1cc06186410282 0x13040f084be829f 0x15c42b989450936 0x1c142b2814f027e) (w 0x53e0148981015a 0xd0c0148a9707bd 0x1d844dc89b1029e 0x2b44c08a030e9a)) (q (w 0xa409082e513f2 0x251406483de829f 0x27e421782e48193 0x786014814f0242) (w 0xf7e71d816f0f11 0x78407880ef132e 0xb944a2809b0936 0x53c2b3856b0242))) (q (q (w 0x9440f341e18052 0x78409f425184b6 0x126c25e41e18052 0x5a61ff8168885f) (w 0xd0c24d842f14ea 0x3c43be87c11c76 0x26c06280c702ca 0x126c0b4840687ff)) (q (w 0xa40df41698136 0x1cec342838a837f 0xe2e6748073114e 0x23c2148b7b03ed) (w 0x21a41c585970906 0x229c4e280ed0b8e 0xc043e741f780e6 0xd044e280f10efe)))) (q (q (q (w 0x19d43ba81f7067a 0xb844a280ad037e 0xb940a7859b04e6 0x784014812113f2) (w 0x26c06380c50186 0xae20fbc029027e 0x25144e282b981e2 0x7dc0f089f905ca)) (q (w 0xb8430287750e4e 0x53c2cd80290242 0x1062090c029027e 0x159409080ad0ab2) (w 0x3220a7c0291302 0x2b9c48285670ad6 0x484056856d1372 0x2272064c0290aca))) (q (q (w 0x786453891f13f2 0x3bc1ef8945132d 0x24140f080c901e2 0x15ac2b389b915ce) (w 0x126c2b2814f0ada 0x4844a280ad0136 0x53e4e280c98052 0x7864c08a031751)) (q (w 0x3cac6a4857d1265 0x2b44c08a0303c2 0x5a20f0c0290242 0xd0c1ff83af157a) (w 0x31c3c287c71c76 0x1a120b4c09b018a 0x3c40b441f78ac2 0x25140618e8905ca))))))))) (q (q (q (q (q (q (q (q (w 0x5a601489b901da 0x266c08d833b152d 0x3a2406689470bf2 0x18144d889b9135e) (w 0xd0c2e1438b8052 0x26c41c5890507bf 0x26e42fc899b0c0a 0x194c754438b8052)) (q (w 0x1e241a18a7507ff 0xec430289b1097e 0xb9452280f101de 0xa44dc89450936) (w 0x5a6076838b02d2 0xe2e24d89bd14e9 0xec60788e3b085e 0x302c04784830145))) (q (q (w 0x229c0fb820b1266 0x7de19e8f688147 0x145c051847b10d1 0xe2c1d883af0502) (w 0x3b409080ad0936 0x19d406380c50186 0x25140788e3b037e 0x2d1a051c0290136)) (q (w 0xa0636a866b06de 0x82c499866915d5 0xc8c54185610a9a 0x28c4cd86d50502) (w 0x2b403981bf0cea 0x5a42e08121114e 0x30c0768e8905ca 0x18140fd40a38052)))) (q (q (q (w 0x48401488a7120a 0x3b401489450572 0x28e05181690e4e 0x28c48f89f905f9) (w 0x2b406481e1029e 0x4fc0148121114e 0x7c43ee40a38052 0x32630380a2815b)) (q (w 0x210a090cb990e71 0x3020a7c0f701fa 0x29d425f41698d52 0x3c424d816f0f12) (w 0x1c7a0b7c16501de 0x4d425941bf8646 0x8a40ab40bf817e 0x19441880b717f2))) (q (q (w 0x2edc0948393072e 0x170c076833b025a 0x180c464887102ca 0x156415641e18a2a) (w 0x1a9445f86030bfe 0x1b840f08a030dce 0x3c43f441e18d72 0x78630381e083f7)) (q (w 0x230a114c2271521 0x27e430381e10bee 0x78630388b50dc2 0xa0626f80ed17c5) (w 0x181c6c1851505c5 0x119c60841e183c2 0x22d215cc6f90e7e 0x181c5a4860703c2))))) (q (q (q (q (w 0xb8e0368d4483c3 0xa4172c0a31195 0xcb41a942fd83c2 0x15342b08200865b) (w 0xbf401489a48717 0x118c1fa41e183c2 0x8ae115867085fb 0x2d121d8c0ff17d5)) (q (w 0x3cb220cc1370dfa 0x201c67d442f86b2 0x12ce30188ca88cf 0x1cd4398833f1731) (w 0xd9e1b38cd28b87 0x1b9a2e2c6fb0401 0x5122ecc6d305aa 0xc640b680bf041e))) (q (q (w 0x5b635c86f90d9e 0x55a18cc49b1885 0x2d1c0a38e51022e 0x110c206836f017e) (w 0x1c7c38d89430646 0x14542ec86e70632 0x12d446786f90d9e 0x5dc43886b909b2)) (q (w 0xf7c45943198bee 0x230c18c85150bb2 0x23240f086b90bee 0x35cc2be82008633) (w 0x143c2ac8f2b1752 0xae218cc319117e 0x5b4100832306de 0x1b3c438854d0ac2)))) (q (q (q (w 0x103405f814682db 0x5b438d89430886 0x2fe35c86f90d9e 0x233c5ac8343152d) (w 0x78426c84b5017e 0x250a05fc8c91166 0x15645d48d730b8a 0x230c0bb80bf117e)) (q (w 0x30c28a85d90bee 0x2fe35c84b30632 0x355a0b6c2d51801 0x5ba18cc51505aa) (w 0xc64459834307fe 0x232445b88c503c2 0x5be46788bf1182 0xb5419b8d4f10a9))) (q (q (w 0x3b456c88548633 0x22cc1a181650b8e 0x5bc06185150632 0x232445f88cf16b2) (w 0x136405f875d0e92 0x80205fc1e10966 0x17fc05f416f8b1e 0x1c6c21a8942817f)) (q (w 0xffe397867e8633 0x20c0f3828516e9 0x70e32781c28887 0xdb407f8d99153d) (w 0x123404084448b8b 0xee631f83b90ac2 0x2b122f4c0d9166d 0x8940dc460b875a)))))) (q (q (q (q (q (w 0x89606e8d188373 0x3b8230bc4f91709 0x1c2428e461b89e2 0x19063ad8b908a3b) (w 0x3c2a322c4ff144d 0x1d9c20a46518ec2 0x197e1ce8ab0882b 0x3b2a330c2db0e2d)) (q (w 0x1b7c55f46698db2 0x1a0e0238ec48cd7 0x1792059c27b0165 0x205458245e58eb2) (w 0x1a1e2c18e6a8d0b 0x63a34fc39f1dcd 0x1814195418f86e6 0x21e16b80868657))) (q (q (w 0x38821afc60d06bd 0x183c0e146d58c1a 0x1bd60cf8afa8387 0x37f237bc3611781) (w 0x140c246fd85c2 0x1c1e1a38cce830b 0x36aa1cfc39f1c4d 0x321c73147098896)) (q (w 0x1b1419a8a768e2f 0x83430186468e73 0x133421d85d30e3e 0x154438d85050d4e) (w 0x1d7435c8b7f0d4a 0x2ce25180b28c8f 0x1a1a2f2c2cd0bc9 0x3340d4468789f6)))) (q (q (q (w 0x1bde3ac86f68353 0xc921cfcca5073d 0x6da39dc33501b6 0x2fc46782df0a2a) (w 0x15f42a285ae836f 0x1ae439d86e68e8b 0x2d8c42a46e785be 0x22fc0b285c701da)) (q (w 0x180c46486e70eba 0x145416f82030686 0x6dc05f828b03c2 0x151415640bf8c0e) (w 0x1abc16241658df6 0x269417241b78d4a 0x4fc46540bf817e 0x78630088ca827f))) (q (q (w 0x2efa101c13902b5 0x16146a342df859e 0x165c1b783fa85cb 0x1b9e033812687f7) (w 0x15ec49e801d1ec1 0x15142be85b28eab 0x1dfe1a188b28ed3 0x373205fc029017d)) (q (w 0x3f41b5451d8a3a 0x1e060768d6486d7 0x311414c817f125d 0x15242ad82008f13) (w 0xae61ad82b88ab7 0x5323c6c2d10c8d 0x57a3c7c07b01ce 0x15546f54793811e))))) (q (q (q (q (w 0x8a41cc47978a8a 0x89c0f342298726 0x1e6670c8788844f 0x15c425086f10a45) (w 0x28843568d5e8a47 0x9d414a479d8c72 0x17b43598e1e8f4b 0x27241e5864b0676)) (q (w 0x1b7426f84e3147e 0x192c5da84dc8f4f 0x220226ec7371392 0x3545a7464b81aa) (w 0xad402284e28f5b 0x157c0df47b181e2 0x11742f641bf8d86 0x1ed62818da28f67))) (q (q (w 0x106c00c801d0749 0x22c21e1c3c90786 0x181c45847bf8bf2 0x1f0e2fc88be8f83) (w 0x3a6a3edc13b0039 0x375458880f1047e 0x6f42f6423f9aca 0x1fa625084de8fcf)) (q (w 0x1de43f5c7950195 0x8c1494779808e 0x128c6d347ed8ef2 0x3d5c25184de8fe3) (w 0xb4c60047f58ef2 0x202e1248854900f 0x3fc4038ecf0635 0x37470784ab0aa2)))) (q (q (q (w 0xc6e3e180bf1446 0x21723e1c2cf0259 0x2a62403c0d101c2 0x22c04f48118552) (w 0xdcc2fc82e6813f 0x37409448158636 0x205628388151033 0x210c40dc2e11061)) (q (w 0x642f78164903b 0x1d942dc8d730ebe 0x1b0c40e85f905ce 0x38406885070aa2) (w 0xc0c2b28b08903b 0x210c4a787650806 0x8a240fc84d108e 0x253c18188b50eca))) (q (q (w 0x5c09680631166 0xc6c361881d103e 0x30c40a85070aa2 0xf0a114c0e101a2) (w 0x210c3b2894b1ae6 0x358c2a88127005e 0x141c70784a90956 0xf0e283812700ca)) (q (w 0x2a52114c8150452 0x220240ac229017e 0xf0c01783730a52 0x358c25581270252) (w 0xc6c11488151c1e 0x359442342298a0e 0x1f9c17343c3909a 0xbc00a812f08ba))))))) (q (q (q (q (q (q (w 0xf2c2d884310786 0xdcc26f84e10aca 0x1a9c6b180ed0aa2 0x12a425586b10932) (w 0x3f428380dd1c1e 0xe4a017c2290636 0x100c13981531dea 0x3f4421884d0eca)) (q (w 0x30c06880e1022e 0x1eca08bc5070aa2 0x9cc15a8015033a 0x16c4477814f0862) (w 0x13842b283cb0806 0x358c2a880ed09be 0x12a435884990d4e 0xbc08b85071c1e))) (q (q (w 0x2202017c2290636 0x154407b80fd1d9e 0x8fa017c229005e 0x9cc4a782930046) (w 0x135208bcd6501de 0x1c8454186ad0ba6 0x157c08b83030e3e 0x175c1b9877501ba)) (q (w 0x26144bf86c3008e 0x22fc1708eac822f 0x53e40380fd1446 0x22fa0a9c0bf1445) (w 0x54c05f814f1c02 0x217474188be8453 0x53c0a9822901ee 0xa7a0a9c0bf1226)))) (q (q (q (w 0x54c45f822985c2 0x23e408b8913029e 0xc6c05f802f11ba 0x1d842a88a68805f) (w 0x1972017c02f022f 0x6d415d414f8faa 0x8fe36c82b882a7 0x1b0c2a484a90999)) (q (w 0xae607f8a2a853f 0xe4218dc0d11091 0x1c9216bc26505ae 0xd8470343c381c6) (w 0x641d284cc89ab 0x384068875f0836 0x252c2dc81650d5a 0x15443618507055a))) (q (q (w 0x14a62838d7282cb 0x19b40d883e10bd9 0xc642838ac68363 0xc662a886c30df2) (w 0x5962a8852902c9 0x1c7c26883031c69 0x19cc34543e18d86 0x17b62428e2e8ba7)) (q (w 0x16da32ec41b0751 0x2fe2336c4850b0e 0xd1c3e9467384aa 0x5be2cb816e8d17) (w 0x35f2392c21d14e5 0x3b3c26881270956 0x3dc1d2475f8a16 0x142c3af84cf01fa))))) (q (q (q (q (w 0x1b0c06e87b39d9e 0x1eca3f3c55f10e2 0x1b0c40ac0dd0abe 0x1d7a40fc895103b) (w 0x95c0f3482181ba 0x20ae3378742904f 0x1de21d8c2cf0761 0x3fc5ff482f8fe2)) (q (w 0x2df43478280906b 0xef428584cc8503 0x214e1678e84907f 0x21d20d8c1b10031) (w 0x142c044486399fe 0xdfc12281f68113 0x3a7c2a048658706 0xd72433cca30a83))) (q (q (w 0x133a435c64f079a 0x1d8c464486f81ba 0x120c1004873916a 0x229440a4887891a) (w 0xef443748158d86 0x17ec46448938a16 0x231e1de8ecc9137 0x399a479c6050fcd)) (q (w 0x38418d490b8c9a 0xc0c3f6894e8637 0x9cc36180bf0e3e 0x392a3f6c55f0df2) (w 0x21e440e490d952a 0x3fc2858ae4925b 0x2072496c92d05a6 0x24dc095487d90fa)))) (q (q (q (w 0x12643d1492f899e 0x1cc09380ed09be 0x1e8e06e87e70a16 0x380a498c7750e41) (w 0x3bc4e549378a16 0xd0419e8f3e9273 0x2bba49dc9e5056a 0x6fa49ec60d0c1e)) (q (w 0x1d2c6b08a671132 0x216c43e41bf8df2 0xdfc3538e94927f 0x2844285830307c2) (w 0x9cc37c86c30e96 0x1df43e4818487c3 0x340c0f988391082 0x172c0bf86930b76))) (q (q (w 0x1504212842b10ce 0x1504215867b103e 0x1c141f0893d102a 0x15b42b28047017e) (w 0x24fc3d185670ad6 0x1f9c30085ab0a5a 0x1ffc70c8864830b 0x7cc44f881c83e7)) (q (w 0x11c40a84750376 0x159c2b5818511e6 0x207a0c2c93f0f46 0x1a6440481d50602) (w 0x16c270833d0bba 0x128c0778c39184a 0x159c2b687050fda 0x1d2c0df8d2f1316)))))) (q (q (q (q (q (w 0x24fc13987a30aca 0x1a0202dc7e70c02 0xde41a0833d0daa 0x1e64552878481df) (w 0x3b407881270186 0x2bf41598c251be6 0x142c039881f01de 0x205449e8273008e)) (q (w 0x6142d0805b0c02 0x1e8c2b3856b0fce 0x21d440e405b927e 0x2fc54a8e4b05b6) (w 0x207202dc05b0fce 0x15b402d80ef915e 0x16e3f3892d0f46 0x1f1a078c0e9010d))) (q (q (w 0x541d441858ff6 0x6fe02d88be8377 0x1cca0eac50b10dd 0x1e720f9c3450cb2) (w 0xde628185510d86 0x1d842f687450401 0x1544281849306f2 0x1d3415641bf837e)) (q (w 0xab62a886c30df2 0xde60df86e10c11 0x17543918c4f1161 0x30c35886ad1756) (w 0x18fc71b820087c3 0x1c043da829f07c2 0x15442818379077a 0xde602d86c3117e)))) (q (q (q (w 0x201a1f0c4a91665 0xb84212c12f1b12 0x142c039805b1226 0x3c6c74644a386f2) (w 0x1506251855100b6 0x128c43e876502c9 0x18840d141658a82 0x68e121867b1be6)) (q (w 0x2072121c4db1cd1 0x34c2251c05b1122 0x7dc3e787851272 0x3744124541867a) (w 0x3be0778d6501da 0x90e2588243152d 0xd0c2eec66111d9 0x239c4f182428bdb))) (q (q (w 0x3bc2f685dd0cc2 0x5941bc8117055a 0x1782077c4a30a0e 0x1ccc39b868d09b6) (w 0x264c32683431cd2 0x3bc08b82ad131a 0x3be0b284a30a0e 0x9f2121c1170945)) (q (w 0x30045db812d01a2 0x2424169850701fe 0x128c1bc8507055a 0x2f9a13ec24301de) (w 0x1b5438b8ea703d6 0x21ac5c98e6707a2 0x240c47f864d0962 0xcfc1a283550b76))))) (q (q (q (q (w 0xf442b281a2855b 0x2a5c4358b931cce 0x240c47f864d0962 0x154428382ad06aa) (w 0x4b406884488347 0xb4c07f8c01176e 0x9f428381a311f6 0x5941bc80ef0486)) (q (w 0xde430084a3008e 0xc2c1048be681df 0x1d3418c4165848a 0x3bc44c881c8347) (w 0xba104c5f901df 0x16c37081170346 0xa92017c4a301de 0xc8202dc723181e))) (q (q (w 0xedc02d887f0362 0x1ab435a86b10952 0x1b0c7078d630d4e 0x3a443885030aa2) (w 0x128c01780ef037e 0x174690402f8412 0x45e054877880b7 0x68e0cb83c90ba9)) (q (w 0xbe07785ef005d 0x4a2077c77f119d 0xd1c39a41b185aa 0x118c33841bf8de6) (w 0x6dc27782310bd6 0x1b643a087430d5a 0x8262938562836f 0x2312118c1071469)))) (q (q (q (w 0x5ea121c9950bf2 0x14dc387417b80da 0xf4c58087fc84fb 0x10042f085e3008a) (w 0x90c308860f03a2 0x238c69d891883a3 0xab666884e88487 0x139a18cc76b0b69)) (q (w 0x1a8427243218226 0xab608982ac86f3 0xf462be85430b61 0x2ce2200c76b1dd9) (w 0x2ef2224c6a50d52 0x15142d9422d845a 0x243c01789108947 0x17ae36b86408bbb))) (q (q (w 0x15e43b284f90945 0x236405f88da8bdb 0x190634d8f0c8c23 0x2fc330c02f1175) (w 0x1d162bd8f408e03 0x1dfe01780bf1079 0x1d94446838d1179 0xe3446545ed8bda)) (q (w 0xe3445d4799914e 0x28ec282842f0f3b 0x1d943cc86d305a2 0x10be2f680bf05a3) (w 0xbc444838d0e01 0x1d942f680bf085e 0x10be3b2879c871b 0xb46217802f05a1)))))))) (q (q (q (q (q (q (w 0x2224017878d114d 0xf5c27242d185a2 0x2b7c6b9841a885f 0x13c46e38551065e) (w 0x17b63b2888d1112 0x2fc466d8b870749 0x13c46e3861b1486 0x22ec45e838d094e)) (q (w 0x13c61c682d10bda 0x16230dc88d0505 0xb441c687650bda 0x2b3c141405989e2) (w 0x2fc30d82cd0552 0x2fc45e428380b2 0x166141805905a3 0x10be2bf84f9085d))) (q (q (w 0x13c627c857f1a8d 0x1d942f6cba90402 0x16427c8283071a 0xa0e16888ba80b3) (w 0x128a168c69b13f9 0x1a6c1bc438d8af2 0x1cc12781ca86f3 0xe345d4822d0402)) (q (w 0x72e3b284f109f6 0x1d9427d838d0bd9 0x964195819a845b 0x336c5fc8399045a) (w 0x6400e841b074a 0x13ec1c68ba9002a 0x2b4a116c76509e2 0xe4a195c765049e)))) (q (q (q (w 0x66470483291536 0x75c0ef81cb0656 0x13c41c68015045a 0x66627d87651752) (w 0x2ea40cc82e10401 0x1d9427884fb071a 0x72e3528c188333 0x72c1688a810e35)) (q (w 0x15bc329873683af 0xb462a583e0845b 0xcae313861f1d79 0x1c8439186f90ee9) (w 0x1b407b801e871b 0x4bc0948d9500e2 0xf861ac8a328733 0x13922f6c82f0fe9))) (q (q (w 0x139230dc6a90d6a 0x23d2369c3a70752 0x2442380c8f7017e 0x20dc31a471b8052) (w 0x11d460b46358faa 0x43c084883c8e43 0x2fc01789528213 0x1ac47778298821f)) (q (w 0x1874463883f0186 0x1b1c387870d0a5a 0xbc308478d877a 0x2b34096461191b6) (w 0x20c430388a68f33 0x1e7600d8013002e 0x20c23d1c2cb17e9 0x1f1e00b80130036))))) (q (q (q (q (w 0xa923e4c2d317e9 0xc3443a8a950d96 0x20f40b881750606 0x1fb600b801b0026) (w 0x15d23fac82d108d 0xb6c41847fb941e 0x201e1a18e688ffb 0x20c23e4c7c91061)) (q (w 0x5c009801b0bf2 0x14b438848099132 0x18144244815899e 0x1e3441d8bb310e2) (w 0x38c44082950d22 0x5c009801b0186 0x207e30288308f1b 0x5c40ba87fd1b81))) (q (q (w 0x4c00d8017104b 0x35a47728710905f 0x21c430288a50c3e 0x20bc4408df51076) (w 0x20f43f6850b0f1a 0x1dfc45581710052 0x5c009801b1086 0x172440a478d8f3a)) (q (w 0x34dc3ec4815875a 0x146c0578801001e 0x16ec44f88831972 0x3c56d87f4801f) (w 0x5fc40a8cbb0c56 0x20f427b827315e2 0x6c009884b0fda 0x1f24426400f802e)))) (q (q (q (w 0x4c425800f0a37 0x146a007c0170036 0x5c009801b129e 0x146c061800e8a37) (w 0x6c009884b0fda 0x2bfc455400f802e 0x20f44218809001e 0x5c00d80131096)) (q (w 0x146e3008830801f 0x4c00d800f112a 0x209443a400f802e 0x4c00d883d001e) (w 0x1ff4151400f802e 0x4c43a817102ea 0x21d20bac01b002e 0x27b442347d981b6))) (q (q (w 0x14dc70688908fdb 0x2b6c2b288490a5a 0x6c1a18a591a2e 0x13fc3f680170026) (w 0xc0c00b80130036 0x20244558171053a 0x5c009801b1086 0x5d435086c50ffa)) (q (w 0x6c425884d0fb2 0x1e3400780170026 0x212c43a87a310ea 0x5c00d80130f1a) (w 0x1e8e31f85d482eb 0x1f662c585910835 0x212a344c30d0d11 0x5c009801b0f92)))))) (q (q (q (q (w 0x1fb62ab8adc8f93 0x1f544098c8d0769 0xc2c013852f0fe6 0x12fc70c830d060a) (w 0x28e4697894f0982 0x93406187ed1122 0x9cc44f89eb0932 0x76a3fac727083a)) (q (w 0x76e13980c5018e 0x3c40484ff0fe9 0x165408087c7109a 0x5d43e481e306e2) (w 0x210c3c6884b03ba 0x78e00b80130036 0x33bc1cf8abd0241 0x1d8445788910686))) (q (q (w 0x227c4418aa30e96 0x113c5394121883a 0x2a5c34686f10bc2 0x220c1a189d70c9a) (w 0x1be46934371913e 0x19c41b888470dae 0x38643ea8121114a 0xc34182830b1156)) (q (w 0x227c0ee894f0606 0x34bc20e84090bae 0x5c009884d04e6 0x2b3412641218036) (w 0x5c00d80131096 0x78c09080c30f8e 0x1e3442581750f92 0x4c00d88431012)))) (q (w 0x11ac4284121802e 0x320eec6d708ca 0x1f6436b841b09fe 0x7760ee815e83c7) (w 0xd0c42387d903c6 0x5c009801b0676 0x1e3427f884a83c7 0xdc600b80130036))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(3,32040223829836485148057604),(4,1108005919353659542),(5,131957302001805),(6,9076798003793396162710),(7,105564055715924),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,8120885333),(23,139102516093015),(24,120958896783493),(25,604186074244249544311061151885),(27,9002857885867424759941),(28,7342691439533838475398),(29,108312969494662),(35,67),(38,999917878961578119),(39,77380144655278989490208930),(40,122059146903687),(44,139103321989303),(45,96766755176583),(47,95119098388615),(52,7969952820925654245509),(58,118761685901447),(59,972878686729863316),(60,1116993323036344440),(65,105015642783906),(67,869294245227544724),(68,125908377288852),(72,869299743725289634),(76,1121520014622638228),(77,92914571714612),(79,936828446482432135),(81,1116985623434682453),(83,32947139582506186584784942),(85,155035032051733),(86,37480611406061045989883941),(88,274855635860936928313903366196),(89,391843405895991315),(90,4686035998007800537120),(92,119989023840511190087385094),(94,62128782958640),(95,16979255381),(100,92915846799445),(107,7969952807730374049939),(119,1144014372185055295),(120,959372835650085026),(121,572024230469533743),(132,954863736451006548),(135,1139533859148005463),(139,378315014492176388),(140,9408852893623251181730),(141,855785096552456327),(143,8855513642150263242906),(144,13758890147),(157,1126021967399051411),(159,16643981412),(160,136349576364152),(167,277332120402588641210264829996),(169,569509848836932694865106616454),(178,38387564200831633959829549),(179,1148517422460141730),(180,9113637413006729183379),(181,1324114369768120326),(182,136903694672020),(183,140202699489448),(186,12886237236),(187,15436906723),(189,972894629849645189),(192,1315079681447600132),(193,1315106069726666756),(194,2679079),(199,76170628539850152043577456),(204,139103322169537),(205,139104060448961),(209,73753182891143744342892677),(210,106114214707348),(212,14899970195),(215,1040432681274720431),(216,1121515066753204372),(218,1035923583082487942),(219,633902377990552206066352316566),(220,126455716831369),(221,65894242622850079749456006),(223,69825297080375),(224,118759605035144),(225,279808000370424893023302664236),(226,117110941851817),(227,98416290398261),(228,69827377856572),(229,1130522268155822230),(231,117110941753492),(232,7181353014),(233,15369674899),(234,14765695172),(235,633901773380059439514267467926),(236,73752887558569537844977832),(237,212951378866001689299296362502),(238,9408839394920540651670),(240,16644874360),(241,64987289810037598633582647),(242,968375086297038996),(243,102266259734690),(246,572024780225306694),(249,572024229798092847),(251,14905446628856175190060),(253,463918595878346759),(256,119860593524904),(257,122060489080982),(259,8191178623127905386646),(260,9298167940976408625307),(261,1148554259388268664),(269,30239925592079),(271,990910679573176468),(274,10000318548),(275,860289795288826018),(276,106114214690951),(277,1080995317645164721),(278,572019281593229374),(279,999900284628361366),(280,127008023134391),(281,10256777048639016419346),(283,139100570427556),(287,9445881522746383933623),(288,119860593008773),(289,7084360440965059412075),(291,4612194984565687418948),(294,118208842612884),(296,837766848812695697),(302,869296994543485073),(309,2150158270771006118244577152696359),(310,981897982156128310),(311,572017632124346423),(318,563017030140862524),(320,55617339782623201728381015),(321,139102583947432),(324,572008834085085206),(326,32038895686787773938122796),(327,3726683693039764267029),(333,1135000024628928636),(334,846777897163456660),(335,1139531116745236676),(339,77077212192565436492202119),(341,828761848916770978),(342,74357129233564151049552055),(348,140200082071718),(349,855785096552431766),(350,6457121613859492298888),(353,101167217877125),(356,4612109407376003186714),(360,17114554581),(363,77380144655278989490167977),(367,1139543209829392546),(369,12349259909),(370,1153061707440652495),(377,138549807513702),(380,9298023808193998979227),(381,75869098218849482701185192),(382,8818516559115780128904),(383,1148524020133961878),(384,454899300049502253),(393,32038895677780574549164076),(395,1148557006153785506),(396,8892344075504718577857),(397,1080981018557595760),(398,495452590436704303),(399,103915996954786),(400,999917878962077879),(401,139100905914530),(402,1112492474403037332),(405,2535581007851001123897026340339718),(406,1139516821416157346),(408,563003285440069692),(411,508960090515578897),(423,508963389318815791),(425,106115691282594),(426,15100993705),(430,60480052568134),(431,309519165997544756919495245870),(434,1148522920622260386),(435,140200551743650),(436,3136266277794537988117),(437,98966181019700),(440,14564196515),(444,1103503968993730758),(445,123709890871443),(450,4686036006804967432240),(451,572025879736918108),(452,4686036006804967137335),(453,139103053660328),(454,5132063721736688662495436910100668),(460,118759605043216),(461,80273342496835),(465,15503909011),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,139104395829441),(472,140750441865391),(473,1459212463857246212),(474,1459221259950268420),(476,139103590523025),(481,9002970480806381134002),(488,1013430327178862800),(489,1468220762757849094),(490,1468229558850871302),(495,38387564200849228427698231),(496,7932969247590541836438),(497,69823657410009289765077124),(498,1035945575865442438),(504,108314244595860),(509,1148555360443424943),(510,1148518522240155798),(511,4685981953712290521136),(512,1085491218207924393),(513,9335065933273747882177),(514,9445818456959310561485),(515,15053020595190753755202),(517,923326993851793540),(519,968374535266140307),(520,932334193106534532),(522,136905372737758),(523,986377388634980484),(524,1139515171947372727),(525,119860593524899),(530,8265114239651728654432),(532,140202632241302),(534,563009331411722260),(535,1108009217821393103),(539,1153061706366836926),(542,138548599619708),(545,1121496924207546530),(548,135802438254779),(552,631424986976148929156377723030),(553,562985691240636436),(555,3136216737647807332357),(563,633901773564567400001813487778),(566,831929559901757939104627564577),(573,508960090381361169),(574,277331515939669825596911108140),(587,7969930302377627345032),(593,9445872500154973249752),(594,1751951388109856789),(600,572019281996062790),(601,16174612600),(615,990910679573102740),(618,1153061708514320577),(619,9261364524272049627284),(622,609136323133165828765366542398),(627,999917878962077846),(630,140202229817479),(632,140752589611215),(649,2535563671855448907461402672087084),(653,125903880372356),(654,1010197156836168883433177014325),(657,572007736318550042),(660,1153045214430666959),(671,17614360195764928077432756408097587204),(672,1182079706313987707294388824990926874981056516),(685,1139532216055480488),(699,88255274473445787856699396),(716,67627347927078),(721,21103746035596512793178755023663218732),(734,9408924968811891458255),(735,123709488226454),(737,2576168108166656024956687278940204),(738,9408965509455546138807),(739,508960088569397265),(744,563012082606833700),(745,5192925804921273132636621099106478),(748,1153058410180837559),(750,9335016377178527531072),(754,1148550409084133545),(756,120958896709765),(757,1148555359034204353),(758,3468379745205874638852),(773,887255859863134228),(776,1139528365549494324),(778,118209849401494),(779,127008694296791),(780,563003284902903825),(781,999917878962077875),(792,13429734148748914294828),(793,13429788193594314162220),(794,307042076882518952194490089516),(795,1148557009375502556),(797,98967388815412),(800,1103486374659940518),(801,73752924623204367514050724),(802,122060220252295),(803,1139547610023633080),(804,1135039063399170220),(805,7859123705255805616180),(808,16980517089),(814,65894242622850078675615876),(815,3689691126247949647876),(816,1139503072822354004),(817,123709958094993),(820,77078245444448234050519202),(821,67103352950426848959185046),(822,1153054010859258063),(825,9335137974922786513058),(833,234199826416320516),(834,74357940746170613403664532),(835,1040455223410622626),(836,4686035998007666155573),(837,122106193731488467680346156),(847,32040297760945562395926534),(863,140754200223925),(873,609133602681357510002217107588),(874,279807395833728110513388732462),(881,122060287959238),(883,972859992817410181),(890,56628540219439),(891,9408947495606255362210),(894,77380661164107554523840564),(896,1139528367697477686),(897,1144052860663316666),(899,69826370822199),(900,572019280922157135),(906,68726725238869),(907,2292162378722577750530310229311524),(909,963875881494421568),(912,508967237811183693),(914,2251609936497372893390938084573223),(924,139100570427539),(925,139104798310581),(929,1153061708313116862),(930,77380661420837475651690679),(938,77077323039681759478710324),(943,9003002016997143920788),(948,1153060607929049304),(952,15101255815),(956,378313914779222020),(957,122058542596243),(958,1769950938648330244),(959,9334710100518767632471),(960,680113367083835445),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(964,2150185501824687082370019671310342),(965,125908847075509),(966,12886237271),(967,990909028627521669),(968,118209648074902),(969,999912929481638033),(971,9335065932723455115348),(972,972878683709669462),(973,3318037),(974,1335416),(975,123707407540372),(977,76473561133181838802059428),(978,32989308690452),(979,571983915489803958286568579094),(980,3350807),(981,3318043),(982,120960574783635),(984,423386197420032007),(985,1098999269652971668),(986,1031448024491663508),(988,3252517),(989,56631627382820),(991,15503622196),(992,16711581748),(993,972883634666258568),(994,3285287),(996,12282257494),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1005,9224371956932157210771),(1006,37480611406061045989883948),(1007,3350845),(1011,16980287656),(1012,51683154124822),(1013,1747442836317552644),(1014,123709958062285),(1015,3252549),(1016,51682885427219),(1017,3318085),(1020,3252551),(1021,262472306053458114634320543810),(1023,14942340130748496445506),(1025,14610298737421724516418),(1026,123709823836367),(1027,572017630178107414),(1028,1335398),(1029,756683909819277361),(1030,7969605981075069919317),(1031,3318097),(1032,12416639028),(1034,534854477731978009061391564837),(1036,118761551495318),(1037,869296442707067012),(1038,16980287650),(1039,132500950139012),(1040,1098999269652971670),(1043,8892168410377017901201),(1044,80273342496875),(1045,9445881505703953678511),(1046,17114521813),(1048,92368775725188),(1049,1643872141999194156),(1050,106115221610662),(1053,1026900988382969956),(1054,954843394345042004),(1057,864771401797632064),(1058,1134987379439861884),(1059,1143994578694602878),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1065,140750441906359),(1069,140204712829121),(1070,1008886589873487968),(1073,1098981675520778292),(1074,122105677222655503660146720),(1077,508963389520404559),(1078,9371594577066536214561),(1081,1157564203730337856),(1083,15053034108739421585474),(1085,100616656552071),(1088,810728206269186100),(1090,37783101318059662709923844),(1091,119860794556561),(1093,68726255427661),(1095,7969961822626411634854),(1097,15369732309),(1099,125909182636167),(1101,15369306224),(1102,9408978994412817555618),(1104,508950742586228783),(1105,66498890031610684440100996),(1108,307042076661112988414421516332),(1110,7859141737249454276770),(1116,9408924951217289207970),(1123,125908847075476),(1131,569517707998579925213238411432),(1138,9335043388883439091857),(1144,563012080190726176),(1152,16174612582),(1157,572019281995980887),(1158,959367887041757236),(1165,68725584339004),(1171,567041827846159105529970335794),(1173,9408979013656687059092),(1175,4462664967282427898093082556563588),(1176,5152358511949659006336762327335100),(1177,1117012568181407864),(1178,118759605059719),(1179,959367887042298004),(1180,14647106643980540108804),(1181,2150187977402165231818591191613446),(1185,633901773896676373164203933900),(1187,1116972980930379896),(1191,32989040254996),(1197,563017030409134125),(1214,572019281996005414),(1221,56630687752199),(1233,14462814842529937571886),(1235,77075810226508334890238102),(1237,68726724984891),(1239,101166412382341),(1247,9076653869361651949718),(1249,69827377741886),(1250,51682885672982),(1251,68725181653069),(1252,69825297276990),(1254,134153372082354),(1255,9408812373322977894598),(1256,117109263868038),(1258,131401304367238),(1259,572024230469492798),(1260,1153061708313116883),(1261,67624126308374),(1263,1013432525396541492),(1264,51682885394454),(1265,8855473082259450224692),(1266,34088551882774),(1267,1148557009912430812),(1270,140202229817554),(1271,103366240919692),(1272,116558367064148),(1274,9002984002601855647877),(1275,972894631594729605),(1276,12416122944),(1277,495452590168531014),(1279,12416622656),(1280,14563606612),(1281,14563606624),(1282,119309091897396),(1284,9003002018649834406069),(1290,9408852909568586088641),(1291,1148541614803321025),(1293,12080578612),(1294,12416622712),(1296,1139529467276443853),(1297,14563410004),(1298,14563410006),(1301,1148519072331514006),(1302,1148519072331612310),(1303,12885721152),(1304,12415664182),(1306,127008023134358),(1307,69827377872990),(1308,30240126828564),(1310,135255031472338),(1311,572017632124526614),(1312,968383332164452484),(1313,139102651064525),(1317,69827377872958),(1318,12416122932),(1320,118759605330055),(1321,609136019684333933426464112808),(1322,7932955736241568268438),(1323,572024229194113079),(1324,572025878461554743),(1325,1148541614467235975),(1329,101167217688712),(1332,140753663434972),(1334,139104663568468),(1335,12415664180),(1336,572019281995890736),(1337,262470492037476332793191841836),(1338,123314344747336099095494722),(1340,9002970478057333629075),(1343,118761551216776),(1349,7859141737249454235781),(1350,4501505510174120886311),(1353,117660160016436),(1354,9999908916),(1355,572019281996005438),(1356,12415582260),(1359,1148555359906676919),(1361,1153060609002676412),(1362,454892702778163205),(1363,14295687315),(1364,945856537129287827),(1367,118210453495989),(1369,9076770979995400429718),(1371,972859992011604020),(1372,1013428677844189334),(1373,118757189025927),(1374,69825498669118),(1381,1153061705292939448),(1382,10134519894),(1386,563012082607030332),(1387,118761551667348),(1388,118757323341969),(1389,69827377725500),(1396,2271904730338006202848682145497134),(1397,9445881522749001547998),(1398,262473817100029646078455365636),(1400,32989040255012),(1402,563012082606768164),(1403,572010484829143110),(1404,16980336855),(1406,34088551882790),(1407,16980304085),(1409,572024230267854903),(1415,69827377856604),(1416,571992890495377446),(1418,119687567144360528807575596),(1419,1148555905367113890),(1420,562985691106377760),(1421,1153027619828400290),(1422,508960090515308561),(1423,103912238432348),(1424,563003285440184388),(1425,563017029335531597),(1427,9002857885867559002276),(1428,120958897053836),(1429,67623992074260),(1430,563009333223923732),(1432,869298644079460514),(1434,9002839869819446468756),(1436,1126004373065261234),(1437,69825297096763),(1439,15369306214),(1441,572010484829167686),(1445,563017031214735452),(1449,936845491127328910),(1450,563000534983155732),(1452,1144031964371361887),(1453,114358941237381),(1455,563000534983155748),(1456,120960977436820),(1458,81919790981202),(1459,1013431976379195575),(1460,563017031214342189),(1461,623988277804311466755734274188),(1462,113260906021007),(1463,1153061707440685272),(1465,123709823836368),(1467,33539064520742),(1470,572024230469492830),(1472,990895283725566097),(1473,508966136890007569),(1475,972895730301067411),(1479,106115557081250),(1481,60480052568102),(1482,123709353820293),(1483,55617266090229096805867612),(1484,314470321470415540720478142508),(1486,9002983986656991133829),(1487,91816603738182),(1488,9445818456959444811989),(1491,1153045214430691533),(1492,1153060607929024717),(1494,9445818439364976771234),(1495,1153045214162247888),(1496,14497022085),(1497,563017031214735420),(1499,118759605059717),(1500,972894630654935133),(1505,9408708773487305965734),(1507,21104030009139818081447655068085469228),(1508,8855473099851636269140),(1509,562985691710447648),(1510,1031445275242807444),(1511,139104395993308),(1514,1135012671898681519),(1515,8523224525002509566087),(1517,8117540287059636330629),(1520,9408852906269715611798),(1521,55617339886213690410459230),(1523,572019282331623472),(1524,9408965512753543241791),(1526,56631627399206),(1527,9408924972108614082722),(1528,972895731106373767),(1531,132506252386497),(1532,1139516821281816738),(1534,73752444949314401467441285),(1536,118759605330068),(1538,860283745827127432),(1539,1747442840008957956),(1541,77380661375799826956173462),(1542,563009333827960868),(1545,869298094524989503),(1546,123314603042287727034376258),(1551,968371786755506323),(1552,14429888659),(1554,47832917008403),(1555,972891882010476677),(1556,53332421550148),(1558,140204712845505),(1559,1080994217999442092),(1560,15369404468),(1561,7121289990348714901666),(1562,1139531666433941652),(1563,120960709206197),(1565,981897982156210240),(1571,1148550409084174512),(1572,106115154485424),(1576,508960089911697440),(1579,122060287959175),(1580,563012082607079492),(1581,138553766846531),(1582,16912310332),(1583,572025879736918076),(1584,4612194980717128228900),(1586,17614096554156082120664081284723015724),(1587,38085074315869460290191404),(1588,8389484636),(1589,1108004270019068039),(1591,972895730905170070),(1592,68725651243067),(1593,69827176046639),(1595,69825296998447),(1596,307042983687519092713074475052),(1597,549493036447842323),(1598,127008492937429),(1599,117110941868213),(1600,1108007568553975958),(1601,9408979023553701462238),(1605,30239858483222),(1607,68725651152941),(1609,68725651284027),(1610,56631425687559),(1611,59380540940324),(1612,463924644199129120),(1613,860257356205662311),(1614,59380540940356),(1615,1139516820879220900),(1618,8523702366),(1619,69825297129531),(1623,9445881516150925017278),(1624,134702322122836),(1625,56631627014151),(1626,563017030409003053),(1627,4501496501875354517541),(1628,37782953708079925550268453),(1629,563009333827764284),(1633,127008023158934),(1634,7932969250889076744342),(1635,9003002017000365523125),(1636,9076766462650871070886),(1637,972895727079120967),(1639,69826370846779),(1642,1085481321462112396),(1645,8043748802220791185540),(1647,2271899778577775274351287710793772),(1648,972878686729674885),(1649,981902380337037398),(1650,9445602263833748349104),(1651,21103644601263457654040081686669410348),(1652,1139547059999326328),(1653,77078097884006443927306402),(1654,972895729361526931),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1659,563003286044188704),(1660,12885819456),(1661,1085473625552068770),(1664,9261364504478491115668),(1666,1098984424299995299),(1667,1080983771162443888),(1668,118211795656837),(1669,68726725247067),(1671,1108004270019068111),(1673,633902378359595187678180262094),(1674,972890232742617221),(1675,572025879736934462),(1677,1085481871150817420),(1678,67623992074276),(1680,792713258406576263),(1681,1026922432013566006),(1682,1013431976446263501),(1684,1468220762757849127),(1685,33853944789819434383802372),(1686,138550881722492),(1687,463906499438460975),(1688,463901001544548359),(1689,572010485164728400),(1690,292766964148076561),(1693,563017030878896181),(1694,572025879535558743),(1698,101165137199237),(1700,140752589619407),(1701,572025879736934494),(1705,92368775749764),(1708,118759605313669),(1710,11275526276),(1714,571992890495377430),(1715,92369379704964),(1716,4612194980715181908021),(1717,4612194980716792520757),(1718,9076798002144061571255),(1719,131404995559591),(1721,1153045214430691535),(1725,508966138030718993),(1726,950348591616041092),(1730,756685011478978694),(1731,92369111359625),(1732,118759604945031),(1735,118761685311583),(1738,118759605043335),(1739,1148550409084141744),(1742,7859159753297432559764),(1744,11275509894),(1746,101165137272965),(1748,9076798003793396162695),(1750,1153061707238989974),(1751,76773910812999653366964319),(1753,1035925232349929606),(1755,508967236401635345),(1756,563000535318634528),(1758,1153054010859307223),(1759,869295344739205270),(1761,9003002018649834406021),(1764,562985691106394148),(1765,118757189099655),(1766,549493036112338997),(1768,37782953708079374922121269),(1770,571992890830938160),(1772,97311141642300),(1774,120960776315013),(1775,62129655373895),(1777,9003002018649833898131),(1778,9445881516150522241214),(1779,1013431976714764433),(1780,423386197419933718),(1781,981901280825409620),(1782,9408924944619749523601),(1783,1148550411231887568),(1784,77380144857966262831538351),(1785,62127776063527),(1787,1153060608667254977),(1788,999917878962151559),(1792,972883633726734484),(1794,98410451886118),(1795,1153061708514320574),(1797,959359089606967428),(1803,9076770979996205965462),(1804,14905446628856040955950),(1805,9002984002601856114836),(1806,562985691710398496),(1807,8523251547150365376678),(1809,83017289097266),(1810,1013431976446263389),(1813,9076798002144061571207),(1817,4686035998007800373303),(1819,123709823844559),(1820,2576128490155799620174094440783916),(1823,123709689569415),(1824,968389931314954423),(1825,633901773896676362166604251298),(1827,104465886945446),(1829,117110337773716),(1830,101165137297553),(1831,15053110685878018891834),(1833,563000534513369133),(1840,81919790997589),(1842,563003285574426644),(1843,69826371084375),(1844,572017629976780822),(1847,828762948495523990),(1848,117112082702469),(1850,9335178535359059173437),(1851,9002961468658854166676),(1852,2150158273189152981948456065581074),(1853,563009333223759925),(1854,9002984003701568602245),(1855,76473782561602588071436305),(1856,2576128491667288936085707345477676),(1862,1153054010859290837),(1863,9076811516241478312086),(1867,572025878327337013),(1868,136349442162808),(1873,1747451633954234372),(1875,32038674285319895036256262),(1877,572017632325853246),(1879,1008926177124515936),(1881,495452587550883862),(1882,7305658333200229924999),(1883,1148524020133937302),(1885,262472305979671137239970709570),(1888,572024230469533775),(1889,9002857885317668872356),(1891,119687567288493311217205314),(1892,972883634666258580),(1895,14765695109),(1896,8117540287063663362181),(1898,7969889745238882320518),(1899,972894629849530501),(1900,1153045214564884688),(1901,572008833883758630),(1902,563003285440184340),(1905,118759605330056),(1913,68723436593188),(1916,454910295165779973),(1918,869298094323564692),(1920,55531914371117),(1923,15089914069593136472110),(1924,17614238568164229386743457245607403566),(1929,572024229798355023),(1930,123709488275664),(1931,122407539720160235898421252),(1934,69826370871355),(1936,1153061709319774424),(1937,9335178535360133824705),(1938,68726725271643),(1939,1010196855158174857030877593632),(1940,68726724976693),(1942,1107989974287311011),(1943,1035947774888738918),(1944,2150158270771006118243477641109550),(1945,508967236401504301),(1946,62129789599789),(1949,1013431976714739920),(1951,32040297616812779986280454),(1952,9445881521098123124919),(1953,563017031214809165),(1956,14905541226988472623148),(1958,9482765964655509372982),(1959,4685981961960171290686),(1965,32040223973969267557703701),(1969,125907034874034),(1985,981897982156111924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710907 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7e094824d05cd 0xdc41cf80c3129d 0xa2c42586e1159a 0x1e340ba87c9109a) (w 0x5c009801b0f3a 0x106e57c841a86e3 0x2e2232c559100a 0x106c45540b9818a)) (q (w 0x4840ba8371061a 0x6c421878d1096 0x15da20dc0170026 0x8cc0ed800115da) (w 0x38643c38afd0342 0x220c53a87cf0f72 0x106c223889f0faa 0x202442682731a5e))) (q (q (w 0xc3445584651122 0xdc4182830b0f92 0x3c425812102ea 0x4c00d88430f1a) (w 0x2b340f1400f802e 0x1f244268121001e 0x6c421878d1096 0x12fa007c0170026)) (q (w 0x5d60628121893e 0x18520f1c4ff09cd 0x212c438837185c2 0x5c0098acd001e) (w 0x5c112441b8036 0x1194725887088cb 0x4c00d881b096a 0x1e72232c00f002e)))) (q (q (q (w 0x106c23288890052 0x11962a78ba68837 0x21d419486c510c5 0x19c62ae81d488d7) (w 0x5c00d80130a35 0x178c69485e08027 0x6e2988d0a802f 0x16ca28dc553099d)) (q (w 0x12ec38847618a86 0x1e3624a8b728977 0x1e7627d81011571 0x13aa3e3c41b074e) (w 0xea41d387c989fe 0x76c34147d98836 0x325425f84bd004a 0x39a42cf868d0d1e))) (q (q (w 0x2bfc41e8a9713ae 0x211c3268a4b108a 0x1b6c36b884d109e 0x3abc56687d90dbe) (w 0x104420b839b0f8e 0x1a0e26c841b0816 0x1b5c4268343108d 0x44c3e447c78dbe)) (q (w 0xe9c4238343109a 0x1a0c3e3841b0752 0x1fd62ca84ee8fb3 0x1f6426c87fd959a) (w 0xea41d386830f8e 0x2b3427746838836 0xea41d387fc8fb3 0x1ff620d86d709b2))))) (q (q (q (q (w 0xea41d3810109d5 0x213a400c4ff0836 0x159440086db152e 0x2132400c7fd108e) (w 0x139c36f80ed0512 0xea41d384ff09ca 0x20043fe88470836 0x13ec6288eae8513)) (q (w 0x9142738a73107a 0xe04076844f15fe 0x148469782b30bc2 0x275c66786910d1a) (w 0x20a43268a4b108a 0x102c34183a70736 0x200420d84170822 0x9163fe88470512))) (q (q (w 0x13641d483a70fb1 0x2134122884e8513 0x200414486df0db6 0x2b343e442458836) (w 0xea41d382450f8e 0x2b32122c4d90836 0xdc4418428989b2 0x105c20882451876)) (q (w 0x916144841b0816 0x109c00b86930979 0xdc629b83868513 0x2ee21cdc07f0289) (w 0x15ac53946838186 0x34723e3c5390a62 0x1f265b4831102fa 0x1f6620d83a503a9)))) (q (q (q (w 0x187c73d81cf1875 0x1b0c265883b108a 0x102c20884170d8e 0x1f6429688310836) (w 0xe9406e84d28997 0x142c20d84cb0752 0x338c41480c88997 0x102c2088417048a)) (q (w 0x132c41e88310836 0x1b2c2968cc68997 0x1edc1a787828fb3 0xc0c7618181109a) (w 0x5e437780271e02 0x2d2c64e85bb0e22 0x20ec427861f181a 0xea43ec86010bf2))) (q (q (w 0x26c41e86cb108a 0xe9430389470efe 0x102c208824519c6 0x2204414841b082e) (w 0x8bc0da41818996 0x6060c08830845f 0x38aa122c5070a35 0x15e471544cb8afe)) (q (w 0x1dfe34784e08a37 0xb1c17f80531785 0x38c6ce405384fe 0x18c035884a85ff) (w 0x20063a98b6e8ffb 0x201668380150301 0x20262448e3f003a 0x16cc6b985b90af6)))))) (q (q (q (q (q (w 0x27a2bdc50f0ea6 0xcf43e3481380c2 0xdfc2d585a9042a 0x14dc4dd47c78706) (w 0x209629c85aa9037 0x52414c6911765 0x792417c55d0a96 0x181446741e585b6)) (q (w 0x10162a784049073 0x20ee0fc81ef0705 0x53241fc2731b91 0x3217cc14705f2) (w 0x152c26848418af2 0x91606e8244909f 0x2332428c5531e75 0x271c2d5429b8536))) (q (q (w 0x19444048638a6e 0x21be07d84ea90cf 0x21f666d83d70029 0x149422d84331f05) (w 0x220e04d88b090ff 0x49a44ac6b51479 0x220c46c489981b2 0x229603988b09107)) (q (w 0x1b4241849716b5 0x33c43788b7c892f 0x1fe63fb87f90fa2 0x6741e58ab30589) (w 0x13aa162c5e30bc2 0x290c640858d10fa 0x346a2f1c113094e 0x1b4a453c0810922)))) (q (q (q (w 0xf8e1f181110216 0x4a403280cd0301 0x2382369c12d176e 0x22be1e583db0962) (w 0x8ae39f822b0721 0xab62b283590559 0x572479c7f9002d 0x9545c748ff8272)) (q (w 0x119a496cb1b175a 0x22c2233c25517f2 0xa446c493d8be2 0x24fe27d850711b6) (w 0x35b21f6c3ed099d 0x44c0ad49458dbe 0x253627f89449297 0x3e0a4b6c1610b55))) (q (q (w 0x3e0a30bc47f0c2e 0x404006497b88fe 0x13fc1f486e29313 0x47c3a3499790fe) (w 0x26964ec89ce823f 0xdac537850b1761 0x3e0c22f836102be 0x2364219887f0a96)) (q (w 0x234c4cb88db0052 0xb442418f8288bf 0x10cc237896d10ae 0x265c46d802911b2) (w 0x237222fc45f0a5a 0x236422f887f8aa6 0x117e4cb88db0052 0x117c4768d3310fd))))) (q (q (q (q (w 0x265c46d802911b2 0x117e50d852d08de 0x21fe22e84591349 0x25b636885011311) (w 0x237c42b861f1705 0x19347a74989892a 0x18cc32d8832932f 0x195436a463398f2)) (q (w 0x173c0fa8633045a 0x1814458422d8b96 0x18ce64a8d308b9f 0x196e2c685931f05) (w 0x119a419c10b1101 0x17bc4f144678ec6 0x404537812c934b 0x26f60808ad8935b))) (q (q (w 0x18424e0c06507e9 0xc863e088e90642 0x3b4190880711a1 0x1f04474861109ce) (w 0x23a430884ff0643 0x184445785650f82 0x1f044748c3111be 0x237c4578610900f)) (q (w 0x22be3e088e91862 0x6cc42b8d150301 0x238435a8cc9066e 0xb1427588dd0cb6) (w 0x13fc3ce8321170e 0x1cc4346833b0dbe 0x201c45787370226 0x6ce3e088e90c22)))) (q (q (q (w 0x201c0d9826f11a1 0x6cc3df89e28367 0x40430841b38cea 0x35f2137c7c111d2) (w 0xf7476a82c580da 0x21d427484e7095e 0x9bc30884ff0dae 0x1f0447481b311da)) (q (w 0x6cc2ca88ec84df 0x1f04474861104de 0x22c453786148367 0x1f0447486110202) (w 0xb3445841b38366 0xc8636b8c8284df 0x79c1b182851991 0x1b7c43a825704c2))) (q (q (w 0x6cc2e788e684af 0x139c62b88328367 0x19942c88320850b 0x1c2c0588a368643) (w 0x1bac4e18adb05d6 0xcde48688d88163 0x26c46d81050c29 0x16ca1b1c2e1066e)) (q (w 0x39e2332c5b708be 0x133228fc51f015e 0x196c403c3b70aba 0xf7427584e70d36) (w 0x13ae08884a709e6 0x2f6a457c0e117f9 0x1d6c332490d81c2 0x272e0d988ea938f))))))) (q (q (q (q (q (q (w 0x40445284b5156d 0x39c32548a589ee 0x274e2ae865a939f 0x196a088c1111065) (w 0x5a2419c9d3043e 0x44443e84e90a4e 0x13ac1df8881050a 0x5a641984a710ea)) (q (w 0x1a6c27483bf0221 0x20cc253816909a2 0xa1652c80b082d3 0xacc15b82790e49) (w 0xa142b48e391496 0x44c46882850ade 0x2c3c07681f90c56 0x13a447588df15b6))) (q (q (w 0x1a6c36186c70a5a 0x23740b484d3099e 0x20cc25388e311aa 0x2ec20b41698aa6) (w 0x129c43e83bf0a56 0x1a741bc84e91c56 0x5a426884cf0d36 0x5a641984a710ea)) (q (w 0x13a426783c50221 0x5a470d88330d36 0x4460b4855d094e 0xd2a0b4c4eb139d) (w 0x88459d8a73061e 0x1f943758735146e 0x1dac20242798ffe 0x133401c852a850b)))) (q (q (q (w 0x4460b481108073 0x22040f381890079 0x274218808b011a 0x51c09b8251014a) (w 0x2ca20b4c08110ea 0x626129825d171e 0x344a088c4f30221 0x1d6465742538dfe)) (q (w 0x390c11a8aea84bb 0x4b211ac6f90e82 0x7fc11342b78202 0x1234409422785ee) (w 0x10165b681568697 0x3322019c0330889 0x139c35a83cb173e 0x111220bc11309d2))) (q (q (w 0x249203ec3c500fa 0x21221e2c949005e 0xf1c3d144458302 0x12363648197002a) (w 0x1752275c0e50079 0x1c963648197078e 0x64e36481930c85 0x2f5a321c02f1179)) (q (w 0xa445d47a38206 0x23a2419c8bd0fcb 0xa446d4849927e 0x25c249fc8d911d2) (w 0xb224a4c95f017e 0x2ba2164c49d0a66 0x85c33c84550a32 0x31741be87350e66))))) (q (q (q (q (w 0x1bac69d842b0e0a 0x104210bc30d15b6 0x8021bec0d101c2 0x5ea33cc5430a9e) (w 0x108c539417b8a16 0xe0c1bf8711042a 0x29a4e9cdb91926 0x6140b540a785d6)) (q (w 0xa4446418587aa 0xacc0b582b487ab 0x270c1108a3682d7 0x276609b815c93af) (w 0x8fa3e1c0ff0f85 0x1d6426a423f8e9e 0x1e5e2a8879689ab 0x2d9a4eec6cb14f1))) (q (q (w 0x16344b649e98b06 0x273e07489ce92db 0xf0a4f5c5111a91 0x1b240d143c38d96) (w 0x1d1637f87448347 0x146a1f0c11307c1 0x12bc437451b895a 0xbee34e82fa90df)) (q (w 0x332243fc59110fd 0x141c53f49f38dbe 0x21263e0884893fb 0x7720c7c059031d) (w 0x183431a41dd8b2e 0xf8e36d83e28c6b 0x185a4a5c3591295 0x183405346178912)))) (q (q (q (w 0x6160228184814f 0x302a0a7c60f029d 0x13fc1cf4a078836 0x76e02381da873f) (w 0x274a13ccca504f1 0x3f422249d398d2 0x12fc6348f5a9417 0x18341214a0d897a)) (q (w 0x151c2be85b48487 0xd840078364941f 0x4e409a880486cb 0x4c609885229423) (w 0xc440e481f515e1 0xd7c29e8b0e8a47 0x2c3a29ec7cd102e 0x146438748179d76))) (q (q (w 0x2fc4aa46ed8dda 0x534102803c9427 0x2866219843105f2 0x247c38dc71b121d) (w 0xbb417582b29437 0xefc1dd8208943f 0x1ec275814d028a 0x2041a5420981ca)) (q (w 0x154c28288008697 0x16c4242876e8777 0x3546f144859ae6 0x2fc01789569003) (w 0x28a623f8f2e944f 0x289c4cd86071185 0x28ee2c18a3392d2 0x156457c8a290b61)))))) (q (q (q (q (q (w 0x15e47974a299466 0x28a65198a290afe 0x28a65148a3b0fd9 0x28a651484f91465) (w 0x1136226844b146d 0x287c0fc862518c9 0x2332519c70f0e16 0x35bc1fe46618cc2)) (q (w 0x1ab435a84e7153e 0x165407f894d09fe 0x28ee2c7820287fb 0x23323b0c57d0ec1) (w 0x26a40644a458c0e 0x291e4b080c9919a 0x2262524c9e9120d 0x1abc5164a4f80da))) (q (q (w 0x297e2a98ddc94bb 0x14aa530c7ed10f9 0x393a532c1390a8e 0x13fc4de4a6785ea) (w 0x9941708396937b 0x1506697854094d7 0x47e37f8139023d 0x1d0637f858f0e81)) (q (w 0x10f454586b513ed 0x3244b0850b126e 0x2e7221ec8cd05b6 0x2112457c8af0d6a) (w 0xa6a422c10501f6 0x38c095893701ae 0x40421e897281af 0x1b2c45740e381c6)))) (q (q (q (w 0x34b407180d68537 0x4040f240d78a16 0x35c4b080c912e6 0x37c422879081c7) (w 0x35c4b080c912e6 0x1a7468040d781c6 0x7963508e7681c7 0x10f608284ff1269)) (q (w 0x1e6206bc0d71199 0x19448882d9144a 0x33e06780df1096 0x101c71c87a90465) (w 0x37e34b849d093e 0x159c2038c151049 0x237a3c8cf270ad6 0xdac55b45fd8bfa))) (q (q (w 0x23642968ecf0f33 0x37ba3d4c8b100e6 0x37409748258926 0x18b478081c8908b) (w 0x15b429880b09097 0x27de2b689d6926b 0x271e46e89c711a5 0x2e8253bcc3111bd)) (q (w 0x1f346034a798eae 0x70402a84448f9b 0x209a02ac12d1762 0x11040a2426184c2) (w 0x1c476a44418292 0x29ee273882787ba 0x29f620484130ac5 0x1bac58780a70e1d))))) (q (q (q (q (w 0x2a063b58e8c94ff 0x41c53dc4ff14f5 0x2a1619d84169507 0x171447689e3132e) (w 0x160c3ce86ad0796 0x238433a84fb147a 0x22c2543c6df0f7e 0x23842f3819d1c8e)) (q (w 0x2a263df867513c6 0xaa42b28a9917c5 0x2a2e3df88e101fe 0x3fc25a81e3127d) (w 0x2a220f1ca8b0f82 0x78c1e589970676 0x1dda0f1c7bf11c2 0xdb42ca81b70366))) (q (q (w 0x24fc54381e311da 0x12d41b987c10cea 0x2fb42fe41e381fe 0x22c4169866b033a) (w 0x239c07f84e70796 0x238425a893f03c6 0x24fc27f87c10f7e 0x1b9a2fec7c1096a)) (q (w 0x209c437466b81b2 0x1b9e43a866b1102 0x5842d385371395 0x99c6d98256904f) (w 0x1bc0a942578f7e 0x28405281550246 0x346c40986e704ae 0x209c42b84910102)))) (q (q (q (w 0x15942c1865b11ba 0x1efc49f86df0bfa 0x239c07f87c1096a 0x278c69e412383c6) (w 0x2adc527886682a7 0x236455388d90a16 0x297a091c12302ab 0x3fc09141e38a06)) (q (w 0xefc22f83f48247 0x108c38542579d9e 0x192a133c5390b4a 0x23b22fec93702f6) (w 0x13a2f2c8b10bca 0x3fc0aa404f8ec6 0x6cc475853702ab 0x196e36c86f68c97))) (q (q (w 0x97c3748b1f188d 0x1b643ac8ceb1e82 0x21d42b2856d11da 0x6cc475812311a6) (w 0x21d432d46e78c96 0x9e232dc12311a6 0x1bac133870f126a 0xaa446a88e3089a)) (q (w 0x16940d988eb0246 0x234c32586e70bca 0x165432d45e58246 0x1c3c32c80a68c97) (w 0x1bac51b89c3161e 0x1efc470864b11da 0x236c45288d90a6e 0x6cc47581230bca)))))))) (q (q (q (q (q (q (q (w 0x192e720894c814f 0x179446d80a70aca 0x48c469835911ce 0x24fc28586d2814f) (w 0x3adc35785c50b2a 0x1efc3e080a70cea 0x3fc09188d3059e 0x1b7c27f82ac8bcb)) (q (w 0x23b40a98d4b11b6 0x29c33a82cf0bca 0x1efc47081b311d6 0x234a053c12311a6) (w 0xab645881230802 0x4b41cb81b90575 0xd64167850701fe 0x29c15688dc8373))) (q (q (w 0x48c13788d2855b 0x278c5428d1684df 0x234c02c88eb11c2 0x1efc15688e70246) (w 0x29c46e84f90dbe 0x46447642cf8aca 0x9bc43a82cf0bcb 0x29c46e84b5127e)) (q (w 0x22c43e0812311a6 0xb3c6a585e4859f 0x23ac47088751162 0x239c09188d300b2) (w 0x23743df82ad04de 0x1e0a053c155014e 0x941da41238682 0x173c2fc815282ab)))) (q (q (q (w 0x236c46e81b311d6 0x29fa0a9c8b10222 0x234429b83430692 0x13fc4d6426f814e) (w 0xe1c4d288de855b 0xb3e0d988eb0cea 0x14dc1378a4b0c76 0x6cc475815311b2)) (q (w 0x2a320a9c8dd1162 0x1d64535426f81be 0x19d43ac86fc8bcb 0x18ee458815311da) (w 0x239c238856b0b49 0x14dc19b465b91ba 0x22c4170863b0cb6 0x23a426c861111d6))) (q (q (w 0x51a19bc8dd0f82 0x1bc0408169026a 0x58416888571f06 0x14dc2d488d9152a) (w 0x239c32d84710a5a 0x111c0a988ed1162 0x15ac26c861111d6 0x23a419b88d311ba)) (q (w 0x1ea20b4c5cf0f82 0x23ac46e8537140a 0x1f0447484d90c22 0x1c2c1a0835e866f) (w 0x1a5c34784a10566 0x95c3cc463b9926 0x235431d84e10796 0x23a426c861111d6))))) (q (q (q (q (w 0x236405388d10f82 0x3b455b4257940a 0x1cc0148a0504ae 0x239c19b81691162) (w 0x5a63e088e90b9e 0x17f40928e6111b1 0x234c1b18a6f066e 0x95e458807302d2)) (q (w 0xdac44180e11c95 0x22c40b48a6f04ae 0x12645b2824c82d3 0x23b445889ed0202) (w 0x23ac29b84ff02a6 0x229446c88dd0366 0x7720a9c16911b6 0x54a0b4c10106c2))) (q (q (w 0x1bfc2f541b39092 0x2854294875483bb 0x262212bc1530eb6 0x23ac25484d10d8e) (w 0x11bc2e788e70c22 0x236c01488d908be 0x25ec0a987c111d2 0x133c218825711a6)) (q (w 0x54c46d802911b2 0x2a5422f87c111d2 0x1f0447488db0052 0x154c2c485b084af) (w 0x54c46d802911b2 0x140c12b87c111d2 0x23a446d802911b2 0x95e47681530f82)))) (q (q (q (w 0xf8c173806b1131 0x54a19bc6870202 0x54a1b1c2570c2e 0x62c2ea436b892a) (w 0x114421883671162 0x1ab435086b11f06 0x28f446f8459001a 0x187430f879d0202)) (q (w 0xdac42b82490d02 0x166c43a81b3138e 0x95c36b81530b02 0x239c1b1846f11da) (w 0x104c129418b8b9e 0x95c0c58b7284a7 0x21f43ce418b82a6 0x62c43a85570a8e))) (q (q (w 0x62e4e5825702a6 0xb3a12bc4f914c1 0x54c27c86171c4a 0x160c0c585cf11ce) (w 0x2a5470042cf82a6 0x6ce07681b31162 0x107429e84a109be 0x238c2b289df037e)) (q (w 0x194c32a859b11aa 0x29c46881530052 0x1f0447482cf11b6 0x62c4e585cf11ce) (w 0xa428188d886c7 0xdae3e088e902a6 0x32d418981b3143d 0xdac2d8846f0d02)))))) (q (q (q (q (q (w 0x317c30f8b4b0a5a 0x238c1b1893d11be 0x272c37580a711a2 0x239c0c5865511a6) (w 0xb3c46d80290b9e 0x6ce0a987c111d2 0x14b41c385ef11bd 0x62c0a9861716e6)) (q (w 0x24fc4e585cf11ce 0x205a1b1c7c1096a 0x3a0473385730c4e 0x44646c811111b6) (w 0xd1c1a48a3706c6 0x238c0d98a4b1e86 0x166c05388d111aa 0x1bac2e788e702a6))) (q (q (w 0x4420d9c18b1396 0x54c2cd88d511c6 0xd241a386eb1e86 0x278c4738a371496) (w 0x29c468818b0b9e 0x12d43ce893e8223 0x1f040a981b30222 0x278c52541119396)) (q (w 0x4441a189cb0b9e 0x6ce0c580a711a2 0x159449f85030cc9 0x6cc52589c3059e) (w 0x4441b983430ede 0x29c46889cb0e0a 0x1f040c5872702a6 0x12c453b40a78b9e)))) (q (q (q (w 0x1efc47080a70796 0x29e0c585cf11ce 0x33a088c537172d 0x33ea067c59b06e6) (w 0xca4362846703b2 0x22bc451415384ca 0x2ea43b48ce28317 0x76622785e08367)) (q (w 0x22f2167c88d171d 0x22ac07843478c0e 0x132c00c40f1805e 0x1f5453343638a36) (w 0x1a1217ac2f50e5a 0xb2e35086a70596 0x32c61283411629 0x60c3de87b90f36))) (q (q (w 0x1ec42f6436b8046 0x117e0178a128863 0x117e22f8e331321 0x2df2233c54b16c1) (w 0x181c46441ed83da 0x1946c444958c06 0x14a607b84448997 0x27d229eca4712e5)) (q (w 0x11dc31845cf81ce 0x1e0c41b87af02c6 0x1dc422241638faa 0x17ae2be8a6488ef) (w 0x1aa460f45fd8d3a 0x42c06a81351902 0x1a6c687882e8c23 0x184422285cf1bba))))) (q (q (q (q (w 0x173e27984a718ae 0x88a308c49f0d31 0x86c32c819f0dea 0x2fc4ae419f8692) (w 0xc24638421b805e 0x185e2fc88c88447 0x2322313c02912b9 0xb8449b424d849a)) (q (w 0x109c69546319192 0x394c5af87110b92 0x2d5434780c7097a 0x18ee139853704fa) (w 0x73e06e81cf1191 0x4bc27f80a312dd 0x268446482e100e6 0x28e24a81cf12ba))) (q (q (w 0x9c2e4803f0cbd 0x1314222849f084e 0x36451c8edd165a 0x28c29b80c3019a) (w 0x28e4d981cf12ba 0xe8c1ed89c10889 0x3c4c13741cf89fe 0x2b41778b770e0e)) (q (w 0x23220f8c1f1033e 0x185c4cc426f862e 0xad410c853e85df 0x232218bc27313ca) (w 0x13141d7898d0c02 0xa444a081f10a6a 0x7c617789a104e6 0x293c09380650889)))) (q (q (q (w 0x28e40f8894e85df 0x1c14080824d0186 0x9ba0f8c21b12de 0xdcc0f889b50836) (w 0xc6c73e844483e3 0x93627f810501f6 0x39d44a7426f8c62 0xef4264898d193a)) (q (w 0x30c4cc86c3075a 0xfd422d8d068a6b 0x139c0e58535053e 0x9bc18d806507ba) (w 0x1b0c521824d1986 0x25bc27f81f112ba 0x162c00641f18436 0x7c4051400d8dae))) (q (q (w 0x2322051c4951362 0x16c41f5805505c2 0x15628885790a8e 0x15443e85830fd9) (w 0x1564bf85110836 0x38dc1f383d11a0d 0x3742a9824515ae 0x25bc014895d0a22)) (q (w 0x282a02ac97f00aa 0x1a74093852b0176 0x106c06e87b307da 0x150c2d88ecf0952) (w 0x25ba05dc57d0a22 0x25740f8c0290f3a 0x1540f840bb8176 0x154c71b41f192fe))))))) (q (q (q (q (q (q (w 0xc6a126c511048b 0xedc1fa84cf00ca 0x93468384890a9e 0x15405d81f112ba) (w 0x26c4051897f0a22 0x153c10f4055892a 0x33b421e84448147 0x42c2df40bb9ab2)) (q (w 0x694114852883e3 0x25ba0d2cefd031a 0x87e24a89b10052 0x29c20d80871191) (w 0x15405380e900aa 0x2ea10fc21f12ba 0x8a605382d909fe 0x232202ac21f00aa))) (q (q (w 0x12bc46b421f859a 0x2edc22282870746 0x41c27f843d0c2a 0x294418d8ec8849b) (w 0x3fc4b786270a16 0x178a126c9b1049a 0x934481426f89e6 0x56c2348156849b)) (q (w 0x125410f824c853f 0x31ea02ac0551206 0x12c1fa421f84ee 0x434222405780ae) (w 0x1dac5d7424d822a 0x22f213bc4f90926 0x1814419431b8052 0x2a021f3c27707a3)))) (q (q (q (w 0xf9e1f383ed8a9e 0x150c76885f307c9 0x140c0088493002a 0x11a63b585031a92) (w 0x25d4294c02912c5 0xf9c23483d08a6b 0x81a1f3c05504ee 0xe5412a825f0212)) (q (w 0xc64296870f0606 0x283c1ac8deb0b0e 0x1004375831b0ed6 0x124c02c853d0a6a) (w 0x4241ea88888213 0x338c0148dea8213 0x4241ad87451bca 0x1dac0dc41098ed6))) (q (q (w 0x12415d41b98be6 0x6e408442078096 0x21f2084c3e700aa 0x13e40868b871082) (w 0x16fc00c41b98dbe 0x1b7c27c81150a36 0x97c0dc881e84bf 0x97e30288708373)) (q (w 0xf9c02a81090372 0x15c21c85b88213 0x454249876b14aa 0x15e27c8bf10d6a) (w 0xd5c67d863d0ba5 0x15c048c3510122 0x124c3b5811514b6 0x102404840578812))))) (q (q (q (q (w 0x1adc5fb86cc8123 0x77c2fd870302ee 0x29542068059036a 0x13e45f08091198a) (w 0x4343b58493095e 0x175c02b840b050e 0xafc16686df04be 0x4342578be10122)) (q (w 0x175c02b840b050e 0x1b7c27c84930ed6 0x1814480405784be 0x140c051405780ae) (w 0x25a401489568123 0x15c1f683d08147 0x15424a83e70212 0x4267948a7280af))) (q (q (w 0xc440e481f50531 0x6e616388b882ef 0x31220efc7271b5d 0x77e02a81df04ca) (w 0x95467d844914a5 0x7d61ac83271892 0x9562f786c91a0a 0x7d218cc0a7058e)) (q (w 0xdcc05380b1113e 0x33ec17d8b388163 0xd6413f82c71892 0x6bc7968b3103eb) (w 0xd6418c80b10dba 0xb1c02a81df0c0a 0x7d2058c0a704fe 0x15463f83271112)))) (q (q (q (w 0x9540588537014e 0x1540538605058e 0x14f407888cc8163 0x29c0588aaf12e6) (w 0x2c430288be8163 0x36ca02bc05700aa 0x2c61c882d717de 0x69c46781730371)) (q (w 0x20e2078c1731662 0x3c413f82c71786 0x5ce41c805481e3 0x14c5e18f2d0161) (w 0x5cc36c835b0eb2 0xb1c02a805701e2 0x3392029c0a704fe 0x11ac3b1832902a6))) (q (q (w 0x15405382c700a6 0xae015841080a7 0x259202bca2712d1 0x1b7c13740b1821e) (w 0x15420c804e81e3 0x15412f832f06b2 0x54e29c8bc6809f 0x15b44fb828d1385)) (q (w 0x6e61e3801482e7 0x77e6ee88010301 0x1f520fac03f0f11 0x4344184255861e) (w 0x2fc73280c8821b 0xa362b387e884df 0x1e42123c61f048d 0xcf45e542c78faa)))))) (q (q (q (q (q (w 0xbee181886485af 0x422187c59507c5 0x1040ed410996d2 0x76e13982b30562) (w 0x57c008866b13a9 0x31ba008c101061e 0x12a4427430f8202 0x32ec40a8af48633)) (q (w 0x1d2411a43298c3e 0x2341b7815c846b 0x59c18f839a86a3 0xd5e069813506a2) (w 0xd440a2807f02cd 0x11fc71f81ba8723 0x5432e41bb8912 0xf1e00c88048737))) (q (q (w 0xdee2ab837b0a8e 0x24421e3c01d078d 0xe6a1e8c90f017e 0x15841e3439b8032) (w 0x2dc1d243d58a9a 0x2de2668dc30a56 0x1d4c2bd82e506f5 0xb7405342e58a1e)) (q (w 0x32ec25d829485bb 0x1a0421081c286f7 0x1d7425143a58cfa 0xf9e2a9880087c7) (w 0xdee30f882906f5 0x325a1f6c52d1c6d 0x2c82200c62302fa 0xcf4091440d8936)))) (q (q (q (w 0x14dc44988ba8247 0x157c6ee44198a5a 0x12242bc82008843 0x13c427c85b90b66) (w 0x1b0c01c84d088d3 0x125201cc6fb0a92 0xc9c053446b8cea 0xa143368200892b)) (q (w 0x14b46fb42858ec2 0x133628a8bb08977 0x4a406684cb0301 0x232426685151aba) (w 0xdcc37089f908d6 0x13362ca88ce8303 0x146e42d8c2d0505 0x232436b88710ded))) (q (q (w 0x14fe06e8ad68a57 0x1dea295c5950a55 0x15261b085950216 0x1f64053457b9062) (w 0x114427f80108ba7 0x19d436b88710e8e 0x16541b081010a56 0x8446334011919e)) (q (w 0x65451c81e703b6 0x20c40dc85d502f2 0x1440fc88c10c3a 0x9f45a5870b014e) (w 0x1abc37489cd09de 0x4434e86ab0d5a 0x22ec10184290a6e 0x16540b481010a92))))) (q (q (q (q (w 0x21c44628361105a 0x136428d88cd06e6 0x46467852b0dae 0x135410083b703a9) (w 0x3a45e6405185a2 0xcac5d980a71182 0x1c3c29680511192 0x5a645b8a1f1356)) (q (w 0x1f443e283cd02d5 0x5a41a687e10fc6 0x864347849904ce 0x278426f88bb008a) (w 0x271414684e31bd2 0x1fc41b988c5116e 0x146c4668011117a 0x4d414f4169919e))) (q (q (w 0x293c03282011062 0x374285812715ae 0x3b451d87e502d7 0x27840b482b28373) (w 0xd840c088cb0372 0x5a64678011117a 0xacc13883c31175 0xa44f280a7064e)) (q (w 0x2322138c1811196 0x323c100867d09aa 0x1f2c20e85390c5e 0xd342ef87e10fa2) (w 0x1dfc15a8219030a 0x9c41b986910dde 0x159c01488bb05a2 0x146c46681690ad6)))) (q (q (q (w 0x22dc46281811196 0x6164678011117a 0x230c519825d1191 0x88415a8eb304e6) (w 0x1c2c0fc8c670432 0xdcc46288b70e1e 0x228212ec8cf06c2 0x106446042b59916)) (q (w 0xad41a68a1f1766 0xad402888c8856b 0x14e42ce87d10fc2 0x15941b9825d0a5a) (w 0x159c01488bb04e2 0x4445e81690ad6 0x232c467851b119a 0x61445b88c50302))) (q (q (w 0xd840c088cb0372 0x464678011117a 0xf743fa835b1c81 0x432028c57b0db2) (w 0x2eda028c051022a 0xdcc518810709fe 0x14645980511166 0x29a086c5910401)) (q (w 0xa1c6a94037806e 0x3fc75b812505c6 0x9bc0618a3102d3 0x14445e88b306e6) (w 0x28c406e816880a3 0x14445d88b306e6 0x5a62cb879280a3 0x46467801100a1))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c2c084f90b6d 0x1464678011117e 0x4445f8589119d 0x22ec467875b1db2) (w 0x22fc02888bd0052 0x1460c088cb0022 0x10cc43f81dd0401 0x22f4028875b0b5a)) (q (w 0x232c00888bf0052 0x22f423488cf0302 0x1d6c0c088cb0052 0x6164678011117e) (w 0x22ec0088503117d 0x19e450b41b9830a 0x22fc3ad8361086e 0x22ec0dc80510022))) (q (q (w 0xa12008c8cf030a 0x22f401488bb0a06 0x9dc0c088cb0ed6 0xf5c27f830e80a3) (w 0x232c01488bd030b 0xf5c18741b98302 0x24d42508dcc83bb 0x53c53981730b76)) (q (w 0x1bac58782670c5a 0x2b6c59d89f71a7a 0x169c4fb8b3b02c6 0x2b6c58781f91a66) (w 0x3b3c6ae816a829f 0x270c19d814f0a5a 0x77445e8b590cc2 0x22dc0dc88bb0a16)))) (q (q (q (w 0x19d43938373118a 0x6044658051117e 0x53e22384130022 0x315c273810b1061) (w 0x802085c4f31a12 0x12ec31c816395f2 0x5ce33a837310e6 0x76c53784ff0251)) (q (w 0x3b40b984bf0186 0x233402788b313b6 0xdcc4e187351392 0x1364008814f0cea) (w 0xe5c3398392809f 0x58e1d5816282e7 0x127416480ab1db9 0x7e43e98a730f56))) (q (q (w 0x2c3c13e82671676 0x1cac0b188cd0a6e 0x53c46288b7009e 0x196432b8051117e) (w 0xbb45cc404f8022 0xe3a055cb230d32 0xc2467d80a713fe 0x21c445b8b9905d2)) (q (w 0x7e4181856906e6 0x14dc587872904fa 0x388c45941b98022 0x80409c894b02b6) (w 0x1cbc2b281b9083a 0x17ec46041b98022 0x22cc06f888b04bb 0x53c46281b906b2))))) (q (q (q (q (w 0x2ac34b865709b2 0x9f429b8b0f03f2 0x13c2b487290bb6 0x22dc0088051117e) (w 0x2ac0b188cc8157 0x107410040ab829e 0x252c184813914e6 0x232c46288b700a6)) (q (w 0x2ddc18940538302 0x7e402988b315fa 0x233429b8b0f04fa 0x1cbc39480ab02c6) (w 0x196402785650ad2 0x19d41b988c50cae 0x4402888bf029e 0x359c0ad404f9202))) (q (q (w 0x13fc0808a4f18ae 0x28dc52585650676 0x53c0278163119a 0x604465831b0022) (w 0x99c59d8a72809f 0x22dc45e8b5913ee 0x1c3c0fc8727118a 0x14e00886eb0e16)) (q (w 0x2ae4e18e3904f1 0x119c3658e1b0401 0x2e6418480a7139e 0x315c46185bb002e) (w 0x1fdc055856518fa 0x231445b8cdf0fa2 0xc0c0a780110cea 0x13cc25384d903f2)))) (q (q (q (w 0x9720b1c04f1176 0x1c3c02981630c56 0x1bac02888bf0e16 0xedc33840538022) (w 0x22ec0a785170402 0x15bc2d24163809e 0x22fc0b18053089a 0x20c2029c01100a2)) (q (w 0x1a8c03281390182 0x1d7c09382010d42 0x75406e8d5d076e 0x306438850b1d9e) (w 0x22ec0a780530a5a 0x315c05b4053809e 0x30d410086fb0b1a 0x22f425384f31486))) (q (q (w 0x2334330855b0d86 0x14c05bc8bb10e2 0x604465814f009e 0x8042a580c080a7) (w 0x53e28580dd15ae 0x278445987b10d3d 0x3b407f828d09c6 0x270c133833b02d6)) (q (w 0x77445e8b591a96 0x23140a78413088e 0x1bac02988c90e4e 0x13420a7c50b0022) (w 0x19e410084a90bfa 0x22fc4e880910a06 0x22fc2818245029e 0xfb41234163829e)))))) (q (q (q (q (q (w 0xfd41d683bd1182 0x14c464847f07b2 0x1940a788bf0a06 0x19e4060416382c6) (w 0x53e0a788bf02c6 0x60446584b5016e 0x22f42798074816f 0x604465814f0cc2)) (q (w 0x232405b81df096a 0x13cc46686c300a6 0x232c0a78661117a 0x23342af84b50302) (w 0x53e45d80b7829e 0x12dc2d241638972 0x58c2e58677029e 0x327c45f80a7052a))) (q (q (w 0xbc4466869900b2 0x1bcc59d873518be 0x22cc14981790022 0x1b5471c8b3b04ea) (w 0x194c33b85a50a5e 0x22dc39a87310caa 0x188c3108011118a 0x1bc4395822c82c7)) (q (w 0x21441841b98de6 0x1e1401f8a11026a 0x31dc53987d3088e 0x5340a481b90cfe) (w 0x17240bf80c3018a 0x231445b8293052a 0x1a4431186210cea 0x58c19786f30de2)))) (q (q (q (w 0x442d2852d119a 0x195463b867e810b 0xdcc46280850fba 0x440b186f30c46) (w 0xa5406189bc810b 0x305442a87df062a 0x1bc4379808508f2 0x231445b81630d22)) (q (w 0xa0c311801106e6 0x22fa042c8cd096a 0x187446680850336 0x2832042c61f029e) (w 0x20c20a4c5371e86 0x274a0a7c78f0f5a 0xa433041638dda 0xa428a88ca8337))) (q (q (w 0x29a0dcc50b1176 0x22d418680e981d2 0x8b666a820083bf 0x9163338df10e7d) (w 0x2d5445980c30361 0x29c080830d0712 0x230c39387730d7e 0x166c0c088b50bee)) (q (w 0x6c646685371192 0x4042768bb71061 0xbba12ec9ed095e 0x29341868b550186) (w 0x4044f684af04ba 0x22d437081b1119e 0x13f445d85370302 0x201a0d8c8cd0c06))))) (q (q (q (q (w 0x6c427a86bd094e 0x3742848ad68363 0x9c66ae8ad884bb 0x17dc6e583e51a2a) (w 0x22d40b088550812 0xad628a81b10302 0x2154301847b1191 0x1b8452680768593)) (q (w 0x7ec05c42e9814e 0x169c45981fb9d8e 0x126c46288b701fe 0x126c0fd8cf685db) (w 0xb54176812883f7 0xc345aa81fb1166 0x22d446288b705d2 0x17dc461841d0302))) (q (q (w 0x97445d88cd0a6e 0xad615a81b1117a 0xfc16a822f1455 0x7ec17680b91166) (w 0x231445b830d16aa 0x60445a85f71186 0x145415a403f8a6e 0x8be13788bc83f7)) (q (w 0x8ba06dc0db014d 0xc345aa422f8186 0x22ec11781fa856b 0x9ba0d8c1b104ba) (w 0x37445d41fb8186 0x180c464422f83f6 0x385c2c6820084bb 0x129c4e88e2b020a)))) (q (q (q (w 0x77410042e99176 0xbc6280896d05db 0xba429b82b501b5 0x8bc45e86d10a02) (w 0x6c40c088b5119a 0x21f4637422f8186 0x2643880090402 0xbc2174c6250e21)) (q (w 0x164c10042f18362 0x22d403482c8861f 0x2152034c5090302 0x20c4464806108f6) (w 0x134c1fa84ab0c06 0x142435e8181116a 0x180c12388c880c3 0x1841d685ff1182))) (q (q (w 0x14b411788cd00d2 0x1494100845b08c2 0x62c09740618362 0x21c4526850d1b2a) (w 0x1a605386bd0dc2 0x62e35e88711041 0x62a164c5310b4d 0x12642b284df01da)) (q (w 0x142445e86bd09a2 0x186178822f00c2 0x22cc0b082d50731 0x5bc4678e33016a) (w 0x22ec28a8181116a 0x8bc0d888cd00c2 0x972030c2f1117a 0x133c1de88c10652))))))) (q (q (q (q (q (q (w 0x22ec296822f0a12 0x1a205ac8cd0a6e 0x14b40c088b5061a 0x8bc05a85371176) (w 0x2dac04e40b5919a 0xa2c418890d006a 0x1a40d484cf029e 0x2154030850d1b96)) (q (w 0x8bc0c088b502c2 0x5646c3809c806b 0x1a603f814303fe 0x20c40a1c88716b5) (w 0x1fc0348145026a 0x23c01a8dcb0826 0x2154117850d00c2 0xd60c088b502c2))) (q (q (w 0xd9c0b481431ab9 0xc3456d88cf006a 0x23c20980b510e2 0x22d40b08855119a) (w 0x33846ae40358302 0xd40538a4d0252 0x215411786e10a1a 0xd60c088b502c2)) (q (w 0x215441885151b95 0x50c0c088b502c2 0x23c01a8a7d0352 0x8bc030859b0826) (w 0x60445a816110aa 0x574113809c806b 0x1d043a8811e80d3 0xbdc71988cf0d9e)))) (q (q (q (w 0x21c422181e71166 0x50e0c088b50bee 0x81401e83ad0819 0x514034808d0286) (w 0x2154438806700f6 0x49a034c8bd0272 0x1a46ae80710a2a 0x8040b088551176)) (q (w 0xc6209cc181116a 0x4e40a1c6bd0a1a 0x6c446680350402 0xd603082f1045e) (w 0x22ec04b806904e1 0xcec08f40698286 0x233c46486cf0b8e 0x5b44598e330c06))) (q (q (w 0x22d42fb806910aa 0x80428a88bd0302 0x287428a807680d3 0xb2440140778dc2) (w 0xc34174803f1d8e 0x180c4648077014e 0x60445a88c5116e 0x2d642d3403f888e)) (q (w 0xd403488bd007e 0x8bc1788061016a 0xe6201fc8cd0362 0xba423d830d149a) (w 0x22d437086031192 0x1de45d850d0302 0x4bc094829b1ab9 0x381a04bc0a7149a))))) (q (q (q (q (w 0x7dc47888c90ea2 0x159c3ff8e1d0676 0x22dc2d38b5900ee 0x22f40c088b5118a) (w 0x25c0b688b3088e 0xfc37088bb0a1a 0xbc403081b100d2 0xd405a88cd045e)) (q (w 0x17fc1c288c0806b 0x22c418403f9186 0x7fc1068b5300fa 0x4d409b8b8f0672) (w 0x21c40a3814d11ca 0x89c0ab40618102 0x12413081370296 0x20c4045809f0142))) (q (q (w 0x346c03080e701aa 0x19fa024c08110e2 0xe02034c65518e6 0xbc4ac407787fe) (w 0x27ac3cb407d9352 0x27e16c80a6812f 0x3aac4e485df15ed 0x34ec0f58d1c8143)) (q (w 0x2d6185883b0706 0x29a073c191014d 0xa8c0534139830e 0x51616180a68287) (w 0x29a0a7c9bf014d 0xa94053415d8542 0x61e14e80a682db 0x29a0c5c9ef014d)))) (q (q (q (w 0x34c05340e581ca 0x3ae07580a681a7 0x29a0c8c6c5014d 0x1b2405341b18d96) (w 0x83616d80a6840b 0x29a0c6c18d014d 0x65c053422784fe 0x8be14582e6832f)) (q (w 0x29a138c335014d 0x2c9c053427f8666 0xa7634280a68537 0x29a150c31f014d) (w 0x308405342a3966a 0xb0e65880a6854b 0x29a164c8ad014d 0x30dc05342d59a46))) (q (q (w 0xb6e3c580a685b3 0x29a173c28b17a9 0x39c405342e99a12 0xc4e6f680a685ef) (w 0x29a0e2c1c5014d 0x3d8c0534315972e 0x59e0b380a6863f 0x29a193c92b014d)) (q (w 0x21c0534325864a 0xaae15580a6810f 0x29a11bc237014d 0x1ce4053432b8e76) (w 0x68e0d180a68667 0xe7a19acefd014d 0x298c05343398516 0xbfe17f80a6869b)))))) (q (q (q (q (q (w 0x29a17cc28b05f1 0xa2c121438393ba 0xe1627580a68487 0x29a1ccc725014d) (w 0x123405341938326 0xce1458032873f 0x29a1d5c28b1431 0x79405340e381c6)) (q (w 0x82610480a683cb 0x29a0d2c1a5014d 0x35c05340cf819e 0x2ee05d80a681af) (w 0x29a19bc28b066d 0x44405342cb8596 0xd5e1ab80a68223 0x29a1c8c391014d))) (q (q (w 0x42c05343b79412 0x1861458060814f 0x1faa024c28b0091 0x142085c4a5015e) (w 0x161c2da40518c0a 0x14440d9428b88fe 0x6ce3b285590516 0x3b0438a80f30211)) (q (w 0x1e7a079c6eb0c3e 0x259a067c2e1019e 0x222c07941098c02 0x14f4494896b0212) (w 0x33c08c853512a2 0x33e170888d0366 0x33c4b7876b1259 0x1fea067c88d05c2)))) (q (q (q (w 0x1bac39989c308aa 0x33e06788bc81e7 0x46606384570531 0xa2e2a5855d078d) (w 0x3c941758c731e61 0x292c0e48ec10cfa 0xa663758f43146e 0x5b21e1c47f1011)) (q (w 0xebc12343e58606 0x187c38a851314e6 0xa845c0816687db 0xdee186837a87ff) (w 0x952206c56d12f9 0x309c0e74255860e 0x165437141cf87b6 0xe441a882a0860f))) (q (q (w 0xe462448f1486a3 0x106622284931e29 0x35427c8ddd0ee2 0x1f6c2bc801c81ab) (w 0x1a7426783bf0832 0x134434d8363085e 0x13e41c884a701aa 0x150c0f8801c81ab)) (q (w 0xaa0f8c0d50a9e 0xae26483f5009a 0x11da026c0551239 0xde401584d3077e) (w 0xf1c1e1887d0afe 0x150c25384f90836 0xd8e0f880d50a9e 0x129c01589f50821))))) (q (q (q (q (w 0x1dc412f83d706f2 0x3540f884930afe 0x19e2015c36309f2 0x3541b1802b0c0a) (w 0x15142aa887c8057 0x257430288ba81ab 0x23d41aa88ba83e3 0x159448789c30686)) (q (w 0x29a42d889610ed6 0x97e2888493179e 0x329c54b8e6704d5 0x9ae200897d10d6) (w 0x352c29e8765121e 0x16c45b9856512a2 0xf1c1e1841d0b72 0x144471b892512b2))) (q (q (w 0x175c12f8bc912ba 0x217c6db890e84bf 0x16c4331840308de 0x25742eb8bc90a22) (w 0x327420f867a86c7 0x2544487826b0c42 0x25646a481dd0eca 0x175c5e48511124a)) (q (w 0x9ae4ae8d4b12c2 0x1e5c12f857d06c5 0x25746a5896104d6 0x18241aa870084bf) (w 0x243c1ae84db1aca 0x7743ae876512a2 0x14441b187971a92 0x97c2b285d71792)))) (q (q (q (w 0xe1c4ae426b92aa 0x16c4237867a86ab 0x258430f83550a5a 0x255412f856504d6) (w 0x175c5e4895d0a22 0x9ae3dd895484bf 0xbc38080590bb9 0x25ca087c4d9021e)) (q (w 0xd564b089831492 0x16448789e90bb9 0x23d401588f686bb 0x3c447c435d86ba) (w 0xd74448896512a6 0xd5633080f186aa 0x108c4548b9305e5 0x399c33e867f0e12))) (q (q (w 0x3c408783c506aa 0xbcc0c7866085e7 0x43c48389211306 0x2fc06440f181e2) (w 0xb3474783e08193 0x23342c181130dbe 0x14f44c18921120e 0x164459410f896a)) (q (w 0x2e4c4bb418f917e 0x36fc0d689790c02 0xbce4b288f90226 0x13c45d484a3078d) (w 0xe54132835589f2 0x1d9443c858317f2 0x63c17981b300b2 0x166078810f0192)))))))) (q (q (q (q (q (q (w 0x295415f81bd0369 0x139c27483db0d6a 0x1b7c08984f90ee2 0x23bc1e889130b06) (w 0x3c425a810f00b2 0xd2410a82190442 0xcec10881cd068a 0x17dc2c1833680b3)) (q (w 0x1aa40a140f189f6 0x40419c410f8d36 0x22f4302896e8227 0x13fc0828126831f) (w 0x334205406580ca 0x109c06f41b381b2 0x259206fc4bf098a 0x6d625a8537019e))) (q (q (w 0x6f648881c51179 0x1d8c0b9832d1759 0x7161a3897082e7 0x76c57881231d45) (w 0x88457e41cd818e 0x187c084421d843a 0x21844b9896f1af6 0x1d6c11d826312ca)) (q (w 0x17941678393071e 0x25d4446889d06c2 0x394c37783168213 0x6d413e80c5018e) (w 0x392c092895101da 0x1254139894f0186 0x25ac2fc807312d2 0x259418181c51252)))) (q (q (q (w 0x1bbc30f80068443 0x1e3878e530e22 0xe5c1c7875b0441 0x22744b98109049e) (w 0x22f44ba8361111a 0x88638c86488213 0x22f2167c0db025d 0x37404442f38c02)) (q (w 0xcb6117812e8113 0x83c01e433786c2 0xcda01ec1950baa 0x2da0cac7470cd2) (w 0x190c465420f8c02 0xdf4107832c866f 0xef41fa85ff07b2 0x142c0e982c50c02))) (q (q (w 0x3a5c0cd420f8026 0x14b445e88b5119e 0xf40ca88c71196 0xdf41d386c70d62) (w 0x17fc23183d908c2 0xb1430083bd07ea 0x1a9c35684a703a6 0x83c3e180130a16)) (q (w 0x74c00982c50a16 0x68c110816c832b 0x231c01e8195032e 0x10241ec837d074e) (w 0xfd435886b50d8e 0x4c162850b0bf6 0xe6a0cac3bd03a6 0x74c25481950aba))))) (q (q (q (q (w 0x232a0cac3bd03aa 0x2dc51741a38bfe 0x23340bc8b5f061a 0x170401e86490baa) (w 0x4c263852d058a 0x120436383bd0d62 0x74c25484330736 0x2aec1d4403d832a)) (q (w 0xb1428584c7007a 0xef40ea81d30026 0x17fc2538336807b 0x248a01ec601007a) (w 0x22fc2d58d3310da 0x22f4296846f063e 0xdcc3218776841f 0xbc18f87768443))) (q (q (w 0x83c39e8221037a 0x1174241845b1196 0x10cc2ff839b0902 0x6ec300803d05b6) (w 0x1ad425484a7032a 0x74c00986a70d5a 0x30c0bb40138112 0x12ac254839a807b)) (q (w 0x5de13382788113 0x15ac32783cd13f5 0x15b43268a3e832b 0x74e05b88b4837b) (w 0xa12107c49310a1 0x161c24242218ed6 0xf0c2d842798e4e 0x9e446785850b7a)))) (q (q (q (w 0xbc3708553016e 0x9e6209802b117a 0x30c0ef81f501d1 0x297c04888c11062) (w 0x275c4598aa70bf6 0x123c692856514ae 0x9e445b88c50402 0xac45e819b0dd6)) (q (w 0x83a0fac221116a 0x29e20fac1f50afa 0x19e40fa88cf0b12 0x35a40d841f584f2) (w 0x2241d688c109a2 0x19e404884cf0f6a 0x9e406e80b7116a 0x22f40cd81f51192))) (q (q (w 0x1b1c46040b78056 0x2de28180b683eb 0x233c56d83f10ba5 0xbfc18182cb134e) (w 0x66c07481b10546 0x22cc54c822710e2 0x8b2107c8b301fe 0xc4c1ff807f0aba)) (q (w 0x886438816705a2 0x5842d3852d0f65 0x74c07481b110e2 0x802116c0b7117e) (w 0x37a40768169114e 0x199c0468239033a 0x21c4189822106de 0x15743d9423985a2)))))) (q (q (q (q (q (w 0x9e607481b110e2 0x9e41e3816f1055 0x8e43bb82d106de 0x38cc467822d10aa) (w 0x22fc074820f0336 0x2dc37081d306e6 0x204c4184285805e 0x1694047846f16b6)) (q (w 0x1fc0c5852d0516 0xa140b382a107fe 0x21c411688550472 0x66c71988cf01d2) (w 0x2dc45f820f03a6 0x5b40ce8e048317 0x116419d81fd1d6a 0x1744098169013a))) (q (q (w 0x7f604788311aba 0x7f403380e70411 0x3a40d8835700fe 0x233c0b3818b0aca) (w 0xa84107819b1c66 0x2dc45f81d310e2 0xcf416340e7805e 0x7f62e381610682)) (q (w 0x21541ff80e70515 0x23140b381e903fa 0x233c07488b710e2 0x83c0e9819b1c66) (w 0x39e46480b7117e 0x3574337882f1d9d 0x39c1b78dad0e86 0x38cc46786e10eee)))) (q (q (q (w 0x74c01783730336 0x159405b88bf041e 0x1ec66a40e78316 0x95469a41fd8626) (w 0x186416b84070faa 0x35740fe885502c2 0x9e4100809302be 0x21c4462821106de)) (q (w 0x15ac2b282d1116e 0x8f412a40938ace 0x101c0fb837f0702 0x21540b086190ffe) (w 0x24c0b3822103d2 0x62c2b5856701ce 0x83c0e98e33119e 0x22dc43888c501d2))) (q (q (w 0x24e05b88bf0336 0x1f3c3ff89390519 0xcf40fb802308e6 0x186441f894f0f8e) (w 0x5841bf8b19042a 0x3fc0b540e7861a 0xdfc19d80e71166 0x22dc4628161016a)) (q (w 0xc3416880b7117e 0x24c3938011116a 0x124402440e78336 0x9845a940498aba) (w 0x35740b4842906ce 0x5bc047848716b6 0x39c42a80490402 0x126168809310e2))))) (q (q (q (q (w 0x281c19d8dd916a5 0x22d45ad8d5d02d2 0x120c04787270022 0x22d418683c702de) (w 0x21540cd87270022 0x20403383aa811f 0x39c02d883081cf 0xb9c0ff813500c2)) (q (w 0x2040a6814705f2 0x24c42a808f0aba 0x1243bb82d101ba 0x2dc37087270022) (w 0x58458c405b805e 0x124464805b0492 0x66c3938011116a 0x12604980b7117e))) (q (q (w 0x339c4ad88c71181 0x14c42968267118a 0x24c375830d15b6 0x66c05b88bf13ee) (w 0x111c060405b916e 0xc3456d852d00b6 0x1244678b5903a6 0x2dc45f819b09b2)) (q (w 0x22f2024c0dd0126 0x16e4678049105a 0x7d2030c58d061d 0x8c08584d11972) (w 0x3bcc38782950a5a 0x12d418489ab04ea 0x22f427b86eb094e 0x23e02d80dd0092)))) (q (q (w 0xa4c0bf810b1971 0x24c34a828e8127 0x230426783ad096a 0x129c29684d10d8e) (w 0x12445e84f701ba 0x2e6411888c28127 0x22cc4a28565146e 0x7243168093129e)) (q (w 0x14c429c808f116e 0x14b426886c71182 0x22fc02d80dd094e 0x12445e84f7016e) (w 0x11f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491011),(3,20771479608895618989079653222183116804),(4,9076770979995802992790),(5,131957302001805),(6,1148538315999994006),(7,1573027),(8,12953387134),(9,1876181),(10,119860593524869),(11,12027772588649064611918),(12,119860593524871),(13,68726725288027),(14,119860593524883),(15,657604719426961424),(20,8120885333),(21,15101255893),(23,139102516093015),(24,120958896783493),(25,40546241087151246336802813209816137781),(26,138555176583265),(27,9002857885867223064628),(28,5131999341297973902823682334802054),(29,108312969494662),(30,671106171855609901),(31,75264118529959137295343664),(35,67),(36,117109263638615),(38,16107044928),(39,132504104534101),(40,16175079617),(41,16174817448),(42,16107708528),(43,1139537163924217958),(44,4686031507602916499503),(45,117109263679609),(47,95119098388615),(48,122609976574120),(50,14429618311),(52,572024230469304367),(58,118761685901447),(59,38387564164811084083363872),(60,1116993323036344440),(62,558512881428783188),(65,105015642783906),(66,477895634218035709086056300597),(67,869287647687901236),(68,117112150016204),(71,64381498563504250078855221),(72,123709353992340),(75,1153060607929065556),(76,1121520014622638228),(77,92914571714612),(79,12953526324),(80,38387195238944507204976679),(81,1035945576267456614),(83,8191322759758202863668),(85,21104029996757697347177748377106882604),(86,37480611406061045989883941),(88,1139533865389334624),(89,391843405895991315),(90,562985691106353184),(92,14647097636781151133702),(93,1080982672254631988),(94,62128782958640),(95,16979255381),(100,8322211925),(103,8301998720050741059670),(105,10000425012),(106,9335065932723656384674),(107,16912449588),(109,1220660),(111,172881555277442533867509609379641036210196),(113,1130504672546816052),(114,10000310324),(116,14295408692),(117,117107988668468),(119,1144014372185055295),(120,69823768085957489353572405),(121,2576175536713659888931101622157374),(132,7896075759439296774199),(134,9408843900169972449448),(135,1112490274037334068),(136,455606669324540663159470071860),(137,9150553440045153550389),(139,378315014492176388),(140,46733271146501),(141,855785096552456327),(143,77078097879507244292989118),(144,50583239294995),(145,14352044306644888641580),(152,85233956170207278378991634),(156,95119098552372),(157,1126021967399051411),(159,16643981412),(160,136349576364152),(161,9002839868169239298100),(162,101166680678452),(164,20771662167918654046234764700537208910),(167,9076653869361651695668),(169,2576175538225075449395465035399212),(170,1459221259950268437),(174,9002857885867223187508),(177,2535536436872205600239108391141408),(178,38387564200831633959829549),(179,1148513574035144756),(182,9002857882567748780084),(185,1139543209829400738),(186,50583239565331),(187,21104030036372685446302625030476374070),(189,117110337618053),(192,16711688360),(193,1315106069726666756),(194,1761487),(195,846777896022474804),(196,8117436684477937098892),(198,92919806599220),(199,14362214486),(200,16980549684),(201,8449626711987856973876),(202,508963389251969103),(203,125905155432500),(204,139103322169537),(207,572013781216280623),(209,15369306232),(210,8855306453474102902836),(212,14899970195),(215,1040432681274720431),(216,16443416628),(217,112710814703750),(218,64684652355611592850325589),(219,633902377990552206066352316566),(220,14563999831),(221,8302016733900568805522),(222,4685981958111478079510),(223,69825297080375),(224,118759605035144),(225,279808000370424893023302664236),(226,14362280022),(227,98416290398261),(228,69827377856572),(229,1130522268155822230),(230,17614299398061879312117032226465873941),(231,8855477605656193269956),(232,7181353014),(233,14295564352),(234,14765695172),(235,633901773380059439514267467926),(236,495452590437032015),(237,3173222820734921252885),(238,14497276111),(239,7859177758897701101629),(240,16644874360),(241,15101239429),(242,950360687451996212),(243,102266259734690),(246,572019281996005446),(248,14227996756),(249,572024229798092847),(251,14905446628856175190060),(253,81920126541909),(256,119860593524904),(257,122060489080982),(258,16443547700),(259,855785096552194183),(261,1148554259388268664),(262,12416524340),(267,38388006918186353922916405),(269,1139542655241158743),(270,61026586763311),(271,549493036447866899),(273,68725651234869),(274,10000318548),(275,12282388532),(276,131955825319988),(277,348491517940618170736226026941536013877432),(279,9150449853405433495605),(281,10256777048639016419346),(282,631425893781221133864861925538),(283,139100570288180),(287,1148557007093506231),(288,119860593008773),(289,864759856120029237),(290,633902378359595188228338614447),(291,563012082607030340),(294,1080982120351064196),(296,837766848812695697),(297,77380661402831324217852123),(299,8302034752147771941026),(302,16711483504),(303,594280135930690231930739916853),(304,1085469776657268881),(307,563017030140936269),(309,8412670117363044614180),(310,981897982156128310),(311,53332153114644),(312,16980090932),(315,132506252402881),(318,563017030140862524),(319,139100905906228),(320,55617339782623201728381015),(321,139102583947432),(324,6612337910546116370023561327919181),(326,53332421566486),(332,38388006967750141965844546),(333,9002857885867558862900),(334,74357940746170611323273268),(335,113812205420694),(336,103915527094324),(337,9002839868169843277876),(338,14429610036),(339,77077212192565436492202119),(341,828757999954968628),(342,118206627315764),(346,563000535318700052),(347,118761685713032),(348,140200082071718),(349,855785096552431766),(350,6457121613859492298888),(353,134698496589876),(354,116009349562505),(356,7859141735599918301236),(357,950360136756658228),(359,118759604944948),(360,17114554581),(362,1026922426577371188),(364,120960709206068),(366,136901614182452),(367,1139543209829392546),(369,12349259909),(370,140204444614881),(371,1135012671898640437),(372,118211795263540),(374,981903480452645032),(375,1080982667892261010),(376,1135044009724805217),(377,15369683030),(378,37481238784529428497416236),(379,117112082309172),(381,122108481159302445227499552),(382,8818516559115780128904),(384,454899300049502253),(387,140202229817542),(394,55616048501530842670792756),(395,17614360195764928077464281604348329988),(396,1098998720098902164),(397,117659019452501),(398,495452590436704303),(400,1148557009375387855),(401,139100905914530),(402,1112492474402766900),(403,9408979013656686788660),(404,65289853238766847614820412),(405,139104798310452),(408,563003285440069692),(409,139100570148916),(410,869298093182582836),(412,74961333780849898019782709),(421,13758505095),(422,101165137199156),(423,508963389318815791),(424,77077212084469148891095092),(425,106115691282594),(426,9445872508401511809239),(431,309519165997544756919495245870),(434,140200551833772),(436,3136266277794537988117),(437,2150183032292170063380171517632533),(440,4686036006804833181781),(444,1103503968993730758),(445,4612194980716322758709),(449,959370087072161844),(450,7231862344207974834228),(451,572025879736918108),(452,4686036006804967137335),(453,139103053660328),(454,5132063721736688662495436910100668),(460,8707894651364148551732),(463,76473007717344430653481012),(465,15503909011),(466,2292179711394395754880083071205420),(468,950348591616016516),(472,140750441865391),(473,1459212463857246212),(474,1459221259950268420),(475,9003002018649834405940),(476,139103590523025),(477,140204444491989),(481,131956496613585),(483,131956026753228),(488,1139528367697559616),(489,1468220762757849094),(490,139104328851662),(495,38387564200849228427698231),(497,9335174021314206458072),(498,9002812838873819226164),(499,1099002018633785491),(502,20771479608898339994623588610886451244),(509,1148555360443424943),(510,140202162446504),(514,7600914334117092573328),(518,4685981958111478079526),(519,968374535266140307),(520,932334193106534532),(522,136905372737758),(523,609133602681357525397862727783),(525,163),(528,139102718173317),(530,8265114239651728654432),(532,140202632241302),(534,563009331411722260),(536,28412966872745219692077060),(539,1153061706366836926),(542,14429913223),(544,112712559575188),(546,131951194325124),(548,135802438254779),(553,562985691240636436),(559,564539045773468648962899058743),(562,1153045214162231501),(565,2040049),(566,831929559901757939104627564577),(574,277331515939669825596911108140),(586,12953559092),(587,972891332120027269),(600,572019281996062790),(601,16174612600),(613,14497022087),(614,122609976279166),(619,9261364524272049627284),(622,609136323133165828765366542398),(627,999917878962077846),(630,140202229817479),(632,140752589611215),(654,1010197156836168883433177014325),(655,2150170652589545835751205056823317),(657,572025875844210733),(660,1144030862041358423),(670,138552828133500),(671,14497259725),(672,144296839149656702550584573363150118862852),(699,88255274473445787856699396),(716,67627347927078),(721,21103746035596512793178755023663218732),(735,123709488226454),(737,2576168108166656024956687278940204),(738,9408965509455546138807),(739,508960088569397265),(743,131956295262421),(744,563012082606833700),(748,1153058410180837559),(756,120958896709765),(757,137454054760658),(758,3468379745205874638852),(773,887255859863134228),(776,549493036313624595),(781,999917878962077875),(793,463924641380319239),(794,37480722248663321169739820),(795,1148557009375502556),(797,37783064370525569775231029),(800,1103486374659940518),(802,122060220252295),(803,1139547610023633080),(805,999917327729803447),(808,16980517089),(815,3689691126247949647876),(817,123709958094993),(821,118757323317381),(833,972894630654484501),(835,1040455223410622626),(836,4686035998007666155573),(837,122106193731488467680346156),(896,1139528367697477686),(899,69826370822199),(907,2292162378722577750530310229311524),(909,963886881375723584),(912,508967237811183693),(929,1153061708313116862),(944,1153045214363582677),(948,1153060607929049304),(952,15101255815),(956,378313914779222020),(958,1769950938648330244),(960,680113367083835445),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(966,123709823836305),(974,15101255878),(977,1040432681274720391),(978,32989308690452),(979,571983915489803958286568579094),(981,3318043),(985,1098999269652971668),(988,3252517),(993,118760209309832),(996,563012082606710829),(997,1769972931565568044),(998,262470492258846274375257702404),(999,1783483730447679532),(1001,1819512527466643500),(1002,1842030525603495980),(1011,16980287656),(1014,123709958062285),(1015,3252549),(1016,51682885427219),(1017,3318085),(1020,6632662411320140293001569326694466),(1021,262472306053458114634320543810),(1022,963863238788849750),(1023,14942340130748496445506),(1024,1098999269854716051),(1029,756683909819277361),(1030,7969605981075069919317),(1031,3318097),(1032,12416639028),(1033,114358941220999),(1036,118761551495318),(1037,9372080965826292457557),(1038,16980287650),(1042,140203907621080),(1048,92368775725188),(1049,117661972627577),(1050,106115221610662),(1054,954843394345042004),(1055,562985691240636452),(1056,9076811514592278274198),(1057,864771401797632064),(1058,118761551495304),(1059,1143994578694602878),(1061,572025878931587117),(1062,819735405523927094),(1065,140750441906359),(1070,1008886589873487968),(1073,563003285440143392),(1079,1108004270018969747),(1083,15053034108739421585474),(1085,100616656552071),(1086,981902929958592674),(1090,37783101318059662709923844),(1091,119860794556561),(1095,7969961822626411634854),(1098,135255031472307),(1099,125909182636167),(1101,15369306224),(1108,307042076661112988414421516332),(1138,9335043388883439091857),(1145,172882219972604732199567167914137377931330),(1151,122060489080974),(1157,572019281995980887),(1165,68725584339004),(1171,567041827846159105529970335794),(1175,4462664967282427898093082556563588),(1176,5152358511949659006336762327335100),(1177,1117012568181407864),(1180,14647106643980540108804),(1181,2150187977402165231818591191613446),(1185,633901773896676373164203933900),(1187,1116972980930379896),(1188,1139547059529613432),(1191,32989040254996),(1214,572019281996005414),(1221,56630687752199),(1227,572019281995808830),(1233,14462814842529937571886),(1239,101166412382341),(1246,14429618321),(1249,69827377741886),(1250,51682885672982),(1258,131401304367238),(1260,122058542899342),(1266,34088551882774),(1267,1148557009912430812),(1270,140202229817554),(1272,116558367064148),(1273,968378385771675814),(1276,12416122944),(1278,123709353541768),(1280,14563606612),(1281,14563606624),(1286,309515236361441714717917298764),(1288,1080977173958058118),(1293,1117010369560707136),(1296,1139529467276443853),(1297,14563410004),(1298,14563410006),(1300,139103657795686),(1302,1148519072331612310),(1304,12415664182),(1306,127008023134358),(1307,69827377872990),(1308,30240126828564),(1312,968383332164452484),(1314,16913473660),(1317,69827377872958),(1318,12416122932),(1319,14496743557),(1324,572025878461554743),(1326,1148555906038292630),(1331,15053110685878018891839),(1332,140753663434972),(1334,139104663568468),(1336,572019281995890736),(1337,262470492037476332793191841836),(1338,123314344747336099095494722),(1341,999917325649100945),(1342,1135030266232471759),(1345,999917327058485393),(1353,117660160016436),(1354,9999908916),(1355,572019281996005438),(1361,1153060609002676412),(1362,454892702778163205),(1363,14295687315),(1364,945856537129287827),(1373,118757189025927),(1374,69825498669118),(1381,1153061705292939448),(1382,10134519894),(1386,563012082607030332),(1389,69827377725500),(1398,262473817100029646078455365636),(1400,32989040255012),(1404,16980336855),(1406,34088551882790),(1409,572024230267854903),(1415,69827377856604),(1416,571992890495377446),(1419,1148555905367113890),(1421,1153027619828400290),(1422,508960090515308561),(1429,67623992074260),(1430,563009333223923732),(1437,69825297096763),(1439,15369306214),(1441,572010484829167686),(1445,563017031214735452),(1465,123709823836368),(1470,572024230469492830),(1479,106115557081250),(1482,123709353820293),(1484,314470321470415540720478142508),(1488,9445818456959444811989),(1496,14497022085),(1497,563017031214735420),(1508,8855473099851636269140),(1523,572019282331623472),(1524,9408965512753543241791),(1532,1139516821281816738),(1536,118759605330068),(1538,860283745827127432),(1542,563009333827960868),(1545,869298094524989503),(1555,972891882010476677),(1556,53332421550148),(1559,1080994217999442092),(1561,7121289990348714901666),(1562,1139531666433941652),(1576,508960089911697440),(1579,122060287959175),(1580,563012082607079492),(1581,138553766846531),(1583,572025879736918076),(1584,4612194980717128228900),(1589,1108004270019068039),(1593,69827176046639),(1609,68725651284027),(1611,59380540940324),(1612,463924644199129120),(1613,860257356205662311),(1614,59380540940356),(1618,8523702366),(1619,69825297129531),(1625,56631627014151),(1627,4501496501875354517541),(1637,972895727079120967),(1639,69826370846779),(1652,1139547059999326328),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1659,563003286044188704),(1660,12885819456),(1661,1085473625552068770),(1671,1108004270019068111),(1673,633902378359595187678180262094),(1675,572025879736934462),(1680,792713258406576263),(1682,1013431976446263501),(1687,463906499438460975),(1694,572025879535558743),(1698,101165137199237),(1701,572025879736934494),(1714,571992890495377430),(1717,4612194980716792520757),(1730,756685011478978694),(1735,118761685311583),(1739,1148550409084141744),(1744,11275509894),(1746,101165137272965),(1748,9076798003793396162695),(1758,1153054010859307223),(1761,9003002018649834406021),(1768,37782953708079374922121269),(1770,571992890830938160),(1775,62129655373895),(1779,1013431976714764433),(1781,981901280825409620),(1785,62127776063527),(1788,999917878962151559),(1797,959359089606967428),(1804,14905446628856040955950),(1806,562985691710398496),(1807,8523251547150365376678),(1817,4686035998007800373303),(1819,123709823844559),(1830,101165137297553),(1833,563000534513369133),(1847,828762948495523990),(1853,563009333223759925),(1855,76473782561602588071436305),(1868,136349442162808),(1875,32038674285319895036256262),(1883,1148524020133937302),(1885,262472305979671137239970709570),(1888,572024230469533775),(1899,972894629849530501),(1901,572008833883758630),(1905,118759605330056),(1916,454910295165779973),(1923,15089914069593136472110),(1924,17614238568164229386743457245607403566),(1929,572024229798355023),(1931,122407539720160235898421252),(1934,69826370871355),(1936,1153061709319774424),(1937,9335178535360133824705),(1940,68726724976693),(1943,1035947774888738918),(1945,508967236401504301),(1946,62129789599789),(1951,32040297616812779986280454),(1953,563017031214809165),(1956,14905541226988472623148),(1958,9482765964655509372982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2710907 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c049c30d03a5 0x23c049870e811f 0xb6202dc05b0dd6 0x23e02488bd0aba) (w 0x23c030887d014d 0x16c02488bd10e2 0x23c2a582d8811f 0x16e02d8049117a)) (q (w 0x23e02d855f1199 0x370c0308c571c15 0x13cc510808f186a 0x129c02d88cd0d86) (w 0x1392024c049117a 0x31ac03083c70072 0x21c43018a211a1e 0x232c36884f5094e))) (q (q (w 0xac45f40398092 0x124465803905e2 0xd141af870c8057 0x3c74399890b0ae6) (w 0x60445a88b716fa 0x1934375802b117a 0x12446585f71186 0x232c3b38ba08057)) (q (w 0x12425940398092 0x16c2015c02b1192 0x154c40083b70376 0xac0ef830d0632) (w 0x60445a86bd10e2 0xae02488cb0a0a 0x12446583bb119d 0xf0c2d7402b8056)))) (q (q (q (w 0x1d742a883e30072 0x232c282802b148a 0x1f9c01a402b8092 0x124465802b117e) (w 0xe636782348057 0xd445f85890055 0x16e3f380491196 0x16c4678d4b04b9)) (q (w 0xac2b285f71186 0x12446587e7119a 0x11d43fc83d28057 0x126326867b1bbe) (w 0x22fc024861d1e45 0x7b437480450332 0x22dc462897d16fa 0x5941134049917a))) (q (q (w 0xd0c02289f31d4e 0x864348833b01de 0x2df439b81ed033a 0x1c9c462897d194e) (w 0x22d445e80458c9a 0x32446686c10092 0x1266a5802b1176 0x226a02dc3050f49)) (q (w 0x361405240498092 0xa9c41840619026 0x984030807b00fe 0x165408081a90852) (w 0x58442a831b10e2 0x14dc2d285a708de 0x22d44678637119a 0xac45d80490022))))) (q (q (q (q (w 0x23e0808a7a80c3 0x21c40b088550b2a 0x22f400888b50127 0x233c01588bb0052) (w 0x40400440a78092 0x3408640b789fe 0x30627f887114f6 0x20c445982fb0bd1)) (q (w 0x30408280fb020e 0x23343ff88550772 0x14dc297847108f2 0x29c62885a70b52) (w 0x22d446788b7118a 0x22f446480490022 0xac45d80610052 0x162c31f820080c3))) (q (q (w 0xe414189e70b22 0x18446586bb006a 0x124467802b10e2 0x160427c87ec80c3) (w 0x1244678061117e 0x12446786d7016e 0x18601481a28093 0xac45d8049117a)) (q (w 0x29e0f58af08093 0x1662024c049167d 0x1a632680691be6 0x17ac35283e909c9) (w 0x1fb45b98201095a 0x1242b284f9088e 0x14ec28c88bf0ff6 0x12445b88c50a6e)))) (q (q (q (w 0x30601588bb09b2 0x22d4073c64b1165 0x42e19d83450692 0x2dcc1e181010405) (w 0x22fc19d86750aca 0xbac08587d319de 0x23143268f431a2e 0x1c3c0fc8565116e)) (q (w 0x2152085cb0f0dd6 0x13140b080c3137a 0x109c411857510c6 0x11f43e583f707f2) (w 0x22d464984d9118a 0xac45d88c900a6 0x232402988b503e6 0x1c3c58781f90216))) (q (q (w 0x1242e086eb0182 0x5a060c5ef1186 0x1ccc3e5868d0fee 0x84c2cc4017999e) (w 0x21dc144410b98e6 0x1f2c3ea86350fee 0x39e38380e6821b 0x11e40b2cb73117d)) (q (w 0x2f9c33d824b08de 0x39c3e5810d0fae 0xcec2b288b7116a 0xac45d864d002e) (w 0x33ba0b4c8c509b2 0x19ec27c88bf08ea 0x3d2408686df082e 0xcec0b48f1d01de)))))) (q (q (q (q (q (w 0x159445b88c5002e 0xac45d872709b2 0xcec073410d8c9a 0x18d44058733116a) (w 0x178433d878d0d1a 0x113c22580bd117e 0x159408683f70ade 0x3ccc05e40e78c9a)) (q (w 0x55425f40bd8896 0x23cc3f78693097a 0x436326859d19e2 0x7bc33f846f02ca) (w 0x136445b88c50c52 0xac45d864d017a 0x22fc23a810c82ab 0x55433d846f16e6))) (q (q (w 0x136445b88c5017a 0x2f6326802b1176 0x43429080590e65 0x112c5f384231152) (w 0x2f407380690216 0x136445b88c50c9a 0x215202cc02b1176 0x1a64388161011e)) (q (w 0x1242e080591135 0x68c06085ef1186 0x19fc5f4838080b3 0x215440588bf02c2) (w 0x232423788870786 0x18fc019839e811f 0xcc69287768067 0x1ac41eb887d1a26)))) (q (q (q (w 0x21c42fd808f0782 0x1ab425686a10bfe 0x233c36b8011116a 0x1242b285ef00b2) (w 0xf042fd808f184e 0x233c36b80490aca 0x12b43568011116a 0x315c1d4403380b2)) (q (w 0x159443884af0066 0x16446789ed0092 0x68c015883309fe 0x2154124803e8067) (w 0x143c20a8de71192 0xfe0c088b50bee 0x6da024c19702d9 0x279202cc365049a))) (q (q (w 0x732020cafd0082 0xc3415a82731ca6 0x36c408829c811f 0x233456d830d040a) (w 0x13fc36f80090ac2 0x20cc07f80330a5a 0x2601585ff1196 0x20c205ece330191)) (q (w 0x293c06d82a500ca 0x2332060c10109fe 0x77406086890716 0x2f445e84ff0066) (w 0xac45d80091166 0x37e402488308013 0x21f4100886f0c36 0x158413886d709fe))))) (q (q (q (q (w 0xac43882830a9a 0x12606d82050066 0x22f424d85671419 0x12446688630182) (w 0x17042b2844b0b42 0x2446780330a5a 0x203205ec02b1176 0x1c406088bd0372)) (q (w 0x2f42d3816110aa 0xac45d80330a5a 0x158c20e8a0c80e3 0x149c24d856b0ace) (w 0x36c1a888bd119a 0x159442a80690092 0x1c42d585a502c2 0xcc29685c110e2))) (q (q (w 0x22ec00488cf0b36 0xac41940718056 0x139c2b0887c817b 0x13fc08088cd001a) (w 0x170443888c5011e 0x2446780330a5a 0x1c401588bb1166 0x1c62b280bd09b2)) (q (w 0x2f403880930b4d 0x2446780330a5a 0x23e00484cc80e3 0x24e225830d02c5) (w 0x232423c8a8310a9 0x15342b082010642 0x22dc4388093119a 0x14b42d585a700e2)))) (q (q (q (w 0x233c04780690066 0x64c02c40698012 0x1aac21f84390732 0x1ddc1298d130ac6) (w 0x29f42f786d90dc2 0x23c03480490bf6 0x233c1b9859b0066 0x20cc038802b0012)) (q (w 0xf52004c1a30056 0xcc27f804983ba 0x22f401588bb009e 0x52202cc009116a) (w 0x3c4c47985690d26 0x17bc461864d1a96 0x23343758b0f0c4a 0x170445b88c500b2))) (q (q (w 0x13c46480330a5a 0x22ec00488b50022 0x60446580290056 0xac45d8009116a) (w 0xac03088ba8013 0x155c2a38200809f 0x16600488bf0066 0x3ec41883c1184d)) (q (w 0x16443e847f0b7e 0x13e444b85570a8e 0x2445f804f117a 0x2b6a004c8710066) (w 0x1d5c11788cf07ca 0xec12388c900a6 0x2ec41fa86e5075a 0x186c6d0883100da))))))) (q (q (q (q (q (q (w 0x13c41bc80fb020e 0x11fc2df857f1bf2 0x151c466820110fa 0x21c429685590aae) (w 0xce27f80091182 0x49c3ce83eb16e5 0xcc27f8da10202 0x10d479140338ee2)) (q (w 0xeb473f81cf116a 0x30c1a584c110aa 0xbbc41886a10932 0x2dc5278a350396) (w 0xf6c36d84ff0202 0xcc45f88c90746 0x233201dc02b1176 0x2324460803b06e2))) (q (q (w 0x22ec01988bf0012 0x41c117403b8056 0x3645d88a4f064e 0xc1c467404f89fe) (w 0x17cc1ed84ff0076 0xc0c061860a8077 0xb14391812707ea 0x13fc0e586a1095e)) (q (w 0xce421e81b280b3 0x1646354061845e 0x16608084ff07ba 0x1646d0840f1061) (w 0x122c31c80610dbe 0x293c4668af90402 0x30408081dd0d12 0x13fc4388053116a)))) (q (q (q (w 0xac45d8033117e 0x22d4042822880b3 0x23cc2b78ddf008a 0x232432684b10e42) (w 0x136445b88c500b2 0xec46188c10b76 0x11601988bf0012 0xee01d80090c11)) (q (w 0xc3473d8dd10661 0x4ec41840598a6e 0x18636b858b1b52 0x18e455182450645) (w 0x13c03082010916 0x23343a586f90642 0x22d401d80c100b2 0x11446780110dae))) (q (q (w 0x230401588bb10e2 0xcc45f84ff0012 0x21c42ca80388077 0xa5201cc0350d72) (w 0x22cc077827303b6 0x1ae418187130bb2 0x22ec0c088b5006a 0x1b9438f40458056)) (q (w 0xf74082843d0396 0x2c022814d1b42 0x1ae427f84d90012 0xec01c80350c06) (w 0x10f2005c033117e 0x13fc43788310dca 0xf2c25840458da2 0x75a027c0091182))))) (q (q (q (q (w 0x404527804f008a 0x17dc46184ff0016 0x233c01a86031192 0xcc45f803b0072) (w 0x2c52680ba8017 0x13fc01d86e10c06 0xf546b588cc8017 0x2446080c103ba)) (q (w 0x2324005852d09fe 0xe1c02488cc8073 0x232401c88b50022 0x14b427f80091182) (w 0x158417640118016 0xe600584ff0a9a 0x2b6c45983fd119d 0x2334060830d0c76))) (q (q (w 0x19d402988b50072 0x22fc005852d0022 0x2e01588bb0066 0xac45d80290965) (w 0xfa008c00b117a 0x233c375870b0a5a 0xa4465856505ca 0x230400888c90c3e)) (q (w 0x2c45e80c90012 0x322004c02b1176 0xb9446740339a96 0x17dc46180090066) (w 0xac45d80291196 0x44464800b117a 0xd441988ca8013 0x2c1418009117e)))) (q (q (q (w 0xf6c3ce40098056 0x12d405f80ce8017 0xf0a008c0bf038a 0x1d9453485b90ed2) (w 0x443b280970a22 0x93c00440118332 0xce17080088057 0x24ea01ac0411e7d)) (q (w 0x1613980050152 0xe638e8c2f0e3d 0x2201dc1ad0011 0x14dc596403f8bea) (w 0xd24291868a808b 0x23d401488f68093 0x14e14f8404809f 0x18642f80bf10c1))) (q (q (w 0x22034c6070011 0x23415e40718be2 0x2363028008810b 0x223406d80870011) (w 0x23e0c68008810f 0x22049c1390011 0x10d41fa406380c6 0x30140f340978876)) (q (w 0xdcc03982ac8153 0x4aa043c0870012 0x22036c0e500da 0x99461940b78c02) (w 0x5c404f8139034a 0x57205ec009066a 0x2f2060c69d0d5e 0x181402640bd892a)))))) (q (q (q (q (q (w 0x21a026c00906e6 0x2f454a80090136 0x26e11387a2810f 0x23ea05ec5f90011) (w 0x13fc15b40e78026 0x42e302844481df 0x104086c023022d 0xa442f411793ca)) (q (w 0x20f209cc86110d2 0x1ff44d7802910f6 0x13ec283834d0012 0xb2c55488111802) (w 0xa8a09dc0ff01b6 0x12c04182c10d36 0x53a025c227040e 0x5140168083021e))) (q (q (w 0x4ec0258947005b 0x2641a682cb1552 0xdcc007881101fe 0xb4092409981b6) (w 0xdcc007881101ca 0x2aa442e402d81fe 0x36c09282cb0096 0x2641b9800f1022)) (q (w 0x393204cc02d01fe 0x2aa400f413b9022 0x494165813b0096 0x204404c816101b6) (w 0xb407f8373001e 0x7e0d58008801f 0xa6a016c11b0011 0xbc380404b8126)))) (q (q (q (w 0x174602409991ee 0x52c0a383230366 0x2208dc08102a2 0x2740ab813704a2) (w 0x204080805d0116 0x2be42c9826d0236 0x214117409d90f2 0x17a4033850104e2)) (q (w 0x19e0808da50cd6 0x51c03381351099 0x21e404e81b311ca 0x2be42c9826d0102) (w 0x6cc08e8d2080cf 0xcbc0c4814d071e 0x9b4040811b00ce 0x19e57c88790b26))) (q (q (w 0x17c09b813d0151 0x19c004815902be 0x3f443c80dd0e02 0x191202fc08b00ba) (w 0x2412040c08b00ce 0x20438080990a1a 0x17602e805f1576 0x17e43c881d0e01)) (q (w 0x36403d808511c9 0x6a4004884d00de 0x21e402e805f00ce 0x15842a6826c80bb) (w 0x19e085800880bf 0x1f2037c2dd0011 0x124c1e1407b8192 0x2063968a6680fb))))) (q (q (q (q (w 0x90a042c8110135 0x1444412408b8c26 0x27630982f48137 0xeda054c50308c9) (w 0x33dc064410b8362 0x2ee27f80ba8237 0xd5208ec3710191 0xe8428f413b9b7a)) (q (w 0x5161ce87cc827b 0x2208fc58f023d 0x96c004414784b2 0x52e13180088293) (w 0x220a6c2650011 0x1cc0044151859a 0x1ae035800880e7 0x220aac2d30011))) (q (q (w 0x8340044157834e 0x2ae65280aa8013 0x56648a8013121d 0x576477801f1085) (w 0x57e222846b128d 0xc72057c0af0ef1 0x3fc0bd4163843a 0x7c033416582aa)) (q (w 0x5ae05e899a82d3 0x3d43db80010305 0xc1418587870f06 0x68414a82971c32) (w 0x9cc15881db0566 0xf7400f888e8003 0x13fc083812b1d32 0x49a07ac15500e6)))) (q (q (q (w 0x40c033416d80e6 0x19a0b7c1c1025a 0x1acc26e417180c6 0x3b415d82c10676) (w 0xee36e803b0f4e 0x45600f81150575 0x60607e80f700cd 0xe320c1c009030d)) (q (w 0x2cac074418987aa 0x62e1948bb30186 0x6364a780c30651 0x64e54b8ccb132d) (w 0x61a0b7ced702dd 0x29020cbc0e5011e 0x3e40af419b895e 0x1cc21241038206))) (q (q (w 0x260401489531446 0x1f0a0afc03300d2 0x254a0ceca2300e6 0x1a44c080290026) (w 0x6961438eb68347 0x9e01380251471 0x3ca40d3c7cb1345 0x1e920d4c61f0f92)) (q (w 0x113c26f41ab8612 0x3e40d241ad89c2 0x68e0d18976834b 0xa44a98a230315) (w 0x260c046897f0346 0x1a44c084d90162 0xeb429681d48317 0x60c0bc85d1181a)))))))) (q (q (q (q (q (q (q (w 0x62c181830d01b6 0x68c30f802912a6 0x57c489808d12fe 0x260426c80b11306) (w 0x5f42e6415f80d2 0x54408a41838c5a 0x1cc077411586b6 0x7403340ef8066)) (q (w 0x243a00ac0150032 0xa1c0ae40198022 0x1d842c38014803b 0x16cc2a1807c82bb) (w 0x19a0c5c5030b6e 0xa72031c06300d6 0x12a035c0f901a6 0x12e0c8881104fe))) (q (q (w 0xaaa07cc15f12c9 0x17c02e41a38126 0x22c4d4405d90b2 0x6de78b831680bf) (w 0x16242e280ff14b9 0xf3c2f041b982aa 0x70607e89d48377 0x68e00481a302cd)) (q (w 0x1d3c019832f1595 0x19c0318d44838b 0xcc08a81a5020e 0x8fc197822a822b) (w 0x72e1ad874f0df2 0xe3c0a3802b02cd 0x27e1b0809f092a 0x5b400681b3078d)))) (q (q (q (w 0x106c0c284ed0202 0x73e046800d89fe 0x18cc64c8a7515d9 0xc13985770b76) (w 0x147409040038552 0x411985bb093e 0x74e06183388243 0x3fc51681c70249)) (q (w 0x7dc0db81cc838f 0x76c19e80c5008e 0x73605b8966836f 0x9cc4a781b70602) (w 0x6de08c802912d6 0x6dc47b8155038d 0x5a20dbc02900e6 0x49415d82e3019a))) (q (q (w 0x1cc0aa836d01fe 0x30a41d284c482d3 0xc0bf80270c6a 0x1f3c3dc80471472) (w 0x71e62882731a5e 0xed42f38c290385 0xc5c65981a10086 0x11c06280c70172)) (q (w 0x5fc1ba80008087 0x10c51c8003038e 0x3c1c186802918a2 0x1f3c3dc8e190fe6) (w 0xc1418582731a5e 0xddc0ed81208007 0x386478387870006 0x5a402782731a5e))))) (q (q (q (q (w 0x6dc014896b0e4e 0xa44b2896f12d2 0x3b8a001c1cf011a 0x732021c07302aa) (w 0x144402140b98052 0x1d342888f208087 0x2e41bd853d0243 0xc046802912de)) (q (w 0xe0e7871b039e 0x89205cc0b712a9 0xdb409282bb003e 0x1cc0b4c15501fe) (w 0x27410f417f91ea 0x8c08b85ed0ef2 0x4ca04ec94f15e2 0x1e1449c80b3051a))) (q (q (w 0x2ce3d58273154a 0x9ac1fc80250765 0x1fcc05982910e2e 0x2741828e190f9e) (w 0x16ec2e0892512b2 0xc044c58d2f032a 0x7c44a9817f04e6 0x394a012c9570172)) (q (w 0x39ea04ec0b50b3e 0x29cc1b585390c56 0xcf414681ad013a 0x45c08680af0bda) (w 0x114c697898b0046 0x23d413980af907e 0x2564039802502d2 0x243c4a88957124a)))) (q (q (q (w 0x960018953039e 0x2572059c6750371 0x2ce28880b3104a 0x19fc340864f06bd) (w 0x1f409c85170492 0xcf42d8866308de 0x3b400389e50a5a 0x162404d816d12ba)) (q (w 0x114c69780230186 0x2cc47a8273107e 0x14440908961061a 0x255c49289590dc2) (w 0x940e78003121e 0xdac04e84308007 0x114c41f802304e6 0x27b4036819a800f))) (q (q (w 0x2427f8101060e 0x26ca012c41b0006 0xfec0c4406d811a 0x24c64b81670c3a) (w 0x64437c86e102f2 0x2411b832b04e2 0x259c33a888d0137 0x11204ec02905e6)) (q (w 0x14f4088861f0186 0x241798967013a 0x25a4001802912ca 0x940c780250052) (w 0x2416740458052 0x11404ec51100e6 0x840a240458006 0x31644f885310a72)))))) (q (q (q (q (q (w 0x26c4b08125062a 0x254c4ae89591112 0x6542dd80db0012 0xc03980b712aa) (w 0x254c4ab895d12a2 0xc04e8025008a 0x960778003811a 0xa40128109009d)) (q (w 0x9600180330e4e 0x6ea022c02912c9 0x2214346865f0c9e 0x246c388870f0c4a) (w 0xe3a04dc5370662 0x454001409d8296 0xa4425f40b3804a 0x187c63087110d1e))) (q (q (w 0x2d601481b51696 0x259c05a81cb0a79 0x54436c8029016e 0x1540598045004a) (w 0xa406740258006 0x9600180b3004a 0x94022c41b013d 0x6a415940258006)) (q (w 0x9c79487cf1272 0x258462c861f0f92 0x1c9c07781c512a2 0x9cc492895906e6) (w 0x2dc4aa85bb069e 0x944ab800300aa 0xc022802502fe 0x9605e8003811a)))) (q (q (q (w 0x11609780f700c5 0x15603f81490149 0x32c08b81230f29 0x1c0be80050046) (w 0x1842002c83f08a6 0x173c012400784f6 0x211a03fc595011a 0x253a04fc0cd01b2)) (q (w 0x5ca052ca39015a 0x742056c41b0066 0x2ce309860f1606 0x1cda05ac13500c5) (w 0x56a05cc349043a 0x9c3be40b5816a 0x8cc0ed87a1098a 0x5d413980470082))) (q (q (w 0x14e09b8052804f 0x19a065c033071d 0x25e2032c065149e 0x1e040c940f79452) (w 0x1a942f541098686 0x1f4088c4ad1082 0x1f62c181010b62 0x5208ac81b12c5)) (q (w 0x24ca08bc55d0a96 0x48627c85bf0222 0xd4a091c41b03cd 0x106c58d41338836) (w 0x4e620d8b16826b 0xa820a2c41b0645 0x106c5c741498836 0x56e20d8bf882a3))))) (q (q (q (q (w 0xb220b3c41b0821 0x106c67d41698836 0x5e620d868682e7 0xb7a041c41b0105) (w 0x106c40e417d8836 0x62620d87b282ff 0x95a0c8c41b125d 0x106c06a41938836)) (q (w 0x65620d81b281ab 0x2902078c41b01e1 0x106c0d1419b8836 0x68e2f580148343) (w 0xada068c0d100c5 0x13fc4fc81a980e6 0x6ce0aa8178835b 0x18a099c1330725))) (q (q (w 0x6de0968129019a 0x3340cd809703ad 0x49c5278ce91266 0x13fc080818515f2) (w 0x3d44828389136e 0x6b41b9877500e6 0x266c00689b11372 0x1fb4090400d811a)) (q (w 0x3427d81010b06 0x51c099400d817a 0x1d40b340f5826a 0x36034800c80eb) (w 0x502090c69d09ad 0x386096812f01c2 0x2524285807313f2 0x542097c00d136e)))) (q (q (q (w 0x3d609a80f50056 0x263a099c50b01c1 0x257c29b80b715aa 0x27e44d880730266) (w 0x28040704135825e 0x15b44e280e192be 0x21120b3cd971372 0x1cc0b3419b8a16)) (q (w 0x25c44fc8135029a 0x54209ac91f001a 0x4920a8c8530762 0x7ec092416780c6) (w 0x344b8813312be 0x4d44fc807301da 0x9a402981728267 0xd6407f82bb071e))) (q (q (w 0x1d1c0e089d880a7 0x4e409184490852 0xe3c0a5802b028e 0x247c1b0830313f2) (w 0x1db44fc80f4826b 0x4bc382891f0b36 0x4dc06184408273 0x126c29b8123097e)) (q (w 0x384105802b028e 0x27e403981350196 0x4bc00689710606 0x247c09c83610266) (w 0x4844a1402b811a 0x7842af80dd0a7e 0xdcc2cd87750a16 0x26dc53689490056))))))) (q (q (q (q (q (q (w 0x23400689710192 0x25c44dc802b1c66 0x55401d40cb801a 0x3fc553816681c3) (w 0x2802091c0dd02aa 0x49409680c304de 0x554006897101fe 0x32e03980cb120a)) (q (w 0x157c06e84210321 0x1d0c21b82fc825b 0x50470e83bf0676 0x26dc3bb820b1266) (w 0x5fc29f82d102da 0xdcc2cd807301ba 0x234285802b0196 0x5041df8496825f))) (q (q (w 0x14fc168816d1266 0x4bc0b0886901ba 0x32e065802b0a16 0x257c0648059027d) (w 0xac00689710196 0x6dc5d881408057 0x32e0158a0313f2 0x27f2097c52d1cf5)) (q (w 0x2d409341338282 0x257c0f18132816b 0x114a099c02b1302 0x1444482816d0186) (w 0x25209ac02b1302 0x284447f803105ce 0x1fb471b8de71266 0x4bc01589810a22)))) (q (q (q (w 0x3f405f82b30676 0x317c4dc85890282 0xdcc30f813501da 0x32418680b7131e) (w 0x344b880730266 0x241413980cb1362 0x36046802b1302 0x55460080d102dd)) (q (w 0x1cc77140318a0e 0x3205fc511012b 0x3601589810086 0xae4db8011123d) (w 0x2a5a006c0690019 0x32e0de840d055e 0x6da068c0131321 0x11b42d24045808a))) (q (q (w 0x15c4ce40fd8b4e 0x6ac341822280af 0x460088910825f 0x25ca00cc01912c1) (w 0x1fc4b440118022 0x1fc4844133933e 0x1fc4b9413591ee 0x18b40e441379376)) (q (w 0xfc4bc41398622 0x248c03f8910827f 0x259403f8984828f 0x26604c890682cf) (w 0x37520b7c34303b5 0x432053c30b014e 0x114c578804102de 0x5be18683431aca))))) (q (q (q (q (w 0xa4a07bc0f71339 0x444b24173996e 0x6600c89528023 0x92458e847900ed) (w 0xd0c01a8b1080ef 0x264c03f8966806b 0x25bc03f89b48323 0x6b6046821a8357)) (q (w 0x76203dc07b12d5 0x2c0c00b87370d1a 0x57200bc3430166 0x2a6281818b0152) (w 0x2a6054808d0edd 0x258a0aec42b1939 0x2f44bc418b804a 0x48404481a28373))) (q (q (w 0x154c28180911c6e 0x24608881928113 0x5a067c0cf1221 0x30c2164111814e) (w 0x486186861f0652 0x5e648e803302f1 0x64e4b7803f12d1 0x5e41b981b301e1)) (q (w 0xafa078c193007e 0x1b7c083833b112a 0x41c10b80f6820f 0x3da083c04702aa) (w 0x4cc08388fd02de 0x9dc48b40f7801a 0x64c078899901ee 0x3c409f897e81e3)))) (q (q (q (w 0x41e05e896881e3 0x4fe083800b01ed 0x41a0bcc0330351 0x2e5403341938016) (w 0x6dc5e480fb020a 0xc24188865507da 0x11c0e482991d82 0xcc4ca84fb0cea)) (q (w 0x6644ce861f0dd6 0x4fc0c98987122e 0x4ca078c10701e2 0x3408380f10016) (w 0x1c44b4400b8372 0x1c400540f18016 0x3dc0bc891680e3 0x1c607884fb00e2))) (q (q (w 0x2c03885ef12f1 0x26409088fa8017 0x2062038c00d09b2 0xc405140f18302) (w 0x2c26c80bd02be 0x6344cc4031801a 0x141c01888fd011a 0x15c186815f0146)) (q (w 0x261c006800b09b2 0xf9c03140f7817a 0x30c1e48181024e 0x23f41398453124e) (w 0xc3407b86c70062 0x2f4051850700ae 0x2c0af84d9001a 0xcc5ca80f08063)))))) (q (q (q (q (q (w 0x28c2838031122e 0x2c26c815f017a 0x160028031801a 0x28e149810d0529) (w 0xa5414980230861 0x5343b6402384e6 0xcec181838f0726 0x166c37089c30046)) (q (w 0xcc006856d0e4e 0x142c039884481e3 0x2b3207dc03301ef 0x1160db804501b2) (w 0x15b413783691389 0x11c05740d99686 0x265400240af84e6 0x1605e899d122e))) (q (q (w 0x27941df812f034d 0x142c0b680ed0302 0x16ec0b1818301ba 0xbc02f84b502b2) (w 0x1402f80af001a 0x2be25a800d005e 0x3e4044c0dd0111 0x20410f40af815e)) (q (w 0xcf42a087d50fe2 0x3b40c089e50042 0x5b41398d2f008e 0x248413983010b76) (w 0x1ec068802181ba 0x142c25a8005015e 0x66a040c00d005e 0x1cc04080af8066)))) (q (q (q (w 0x48404681aa8103 0x4c0c889110a16 0x25ca082c00d0102 0x2bc040810502fe) (w 0x5ec00e408180e6 0x28c407f82b9145a 0x76040892311de 0x1c4082c08d1205)) (q (w 0x74009850b0102 0x4b200ec0fb0246 0x484038c9730a16 0x1cc0c8808d0356) (w 0x34488850b0026 0x20400e88f702aa 0x694031819a820f 0x25d447b8155020e))) (q (q (w 0x3aea00ec081003a 0x183421585730ae2 0x11c0e48adb1386 0x4c2031c343061a) (w 0x3c4c0a980ab0f56 0x1fc401181bf0092 0x34f402380050a46 0x162b686eb0e6a)) (q (w 0x329c09c815315b5 0x23f447780e7061a 0x17c69e8267000a 0x12d405e80470ada) (w 0x8e00686eb005e 0xbc39386e10151 0x7401180f9001a 0x82011c073015e))))) (q (q (q (q (w 0x264068807b0a16 0x15c057800d005e 0x3405e80730046 0xa0402640218246) (w 0x5cc22a813c8047 0x253c4e18a4b0c56 0xd0c00989670392 0x1bac4b584b504e6)) (q (w 0x48c47b4013861a 0x4e010801d0026 0x8400980fb1221 0x5c326818e8027) (w 0x126139819f014e 0x2f40108969003a 0x740578910803b 0x1c200ec02100e6))) (q (q (w 0x7404c815500e6 0x4e010800d0026 0x2f400980030a51 0x1447a401d801a) (w 0x15b404582670052 0x1bac382800d0026 0x18c50d4005803a 0x1b84002804f0052)) (q (w 0x16006801d0026 0xd0c2b680a11db5 0x2a5c26d89968043 0xd0c6b2865112ba) (w 0xf4400680210162 0x14f402b80c90132 0x4c00680bd000a 0xa40784005803a)))) (q (q (q (w 0x34027800d0e0a 0x8600e80050026 0xa402880b704bd 0x34010803101f2) (w 0x86002801d0026 0x15b405680cb12b9 0x15c06480990032 0x141b980210a7a)) (q (w 0x4c05e800d003a 0x8606c8956800b 0x492027c71b0019 0x14c407f85c3007a) (w 0x13c1868adb0a72 0x11c2b6802100e6 0x5541548013017a 0xf600e86eb000a))) (q (q (w 0x55401e80bf01f1 0xa040d6403d800a 0x7400281550ada 0xf429e80bd00ae) (w 0x2c2027c00d0026 0xf429e804f017e 0x140aa8013001a 0x2f40108030807b)) (q (w 0x7400282a90026 0x5542b680228043 0xf4010801d000a 0xf40ce8004803b) (w 0x16006801d0052 0x1c3c29d853301e5 0xc3434486eb008e 0xc4ba896b0686))))))))) (q (q (q (q (q (q (q (w 0x4c4a8800d017a 0x534609401d800a 0xc0c07a876d004e 0x3e401981b504fa) (w 0x1b8400e80cf1222 0x25d4375870512a2 0x2f40098003000a 0x10c47b401d801a)) (q (w 0xc3413e8965003a 0xc4ba86eb12a2 0x1400680bd0026 0x544029876c8043) (w 0x25d43708adb0606 0x244400681b50e0a 0x23dc0aa8021019e 0x25440068003003a))) (q (q (w 0x7605e80050026 0xc4ba804912d1 0x4c002800d017a 0x25bc2e380608043) (w 0x20c1f9808d00aa 0x19c00f82bb0676 0x1cc1718125019a 0x14f400280ff008a)) (q (w 0x8404c81550026 0x252011c00d003a 0x5540028023144a 0x3400e80210132) (w 0x18423c8f348043 0xcec076809d062e 0x31406381db024a 0x11c052832f0186)))) (q (q (q (w 0xcc008896b12a2 0x1c1c0398273033e 0xf44056896f0c9a 0x25d44b4801d0a7a) (w 0x1401080bd0006 0x182011c00d0026 0x8ec0a5867f08f2 0x25bc0ad864d071e)) (q (w 0x20d40be835902ae 0x444b4800312ea 0x26429e83d10066 0x8405e801d0046) (w 0xe0068013000a 0x3437080dd0225 0x16c2d140058006 0x76c013819f0222))) (q (q (w 0x13640238961133a 0xd0c55e80a704e6 0x2e62008c0bd0006 0xc140c28deb083a) (w 0x4e02380a315f2 0x76c0138f09129d 0x67c08886570026 0x136413980b3008e)) (q (w 0x2af40208d65014e 0x2e2009c0030686 0x3cbc01a81951b1e 0x61457c805b0672) (w 0x44009895703b6 0xd0c0538d6501da 0x2cc00284ff0dc2 0x3400184d9017a))))) (q (q (q (q (w 0x58403b81048023 0x44483818500ba 0x23449840118006 0x253c1ee8303012e) (w 0x54061809f0ac2 0x4040c28af90672 0x1b840088135026e 0x13fc2cd807f09b2)) (q (w 0x46006800300e6 0x4e344816f11e9 0x18ec08c81750135 0x267c09a811500b2) (w 0x1c14186801312c6 0x2f403f84d90022 0x4600680050006 0x29462b85651675))) (q (q (w 0x540618195129e 0x13fc3708af90672 0x248c139819f1232 0x2f403f88ef122e) (w 0x440c281011242 0x37a009c00d0006 0x2c3c789810103a6 0x4c29b86eb0a46)) (q (w 0x245c48c892311de 0x11c3708011121e 0x2f4001807f09b2 0x2572008c005001a) (w 0x130a009c9530ca2 0x1bc453983af02ba 0x3be43c2849f000e 0x253c02d80011c32)))) (q (q (q (w 0x195c2ed806d0026 0xce400b81090186 0x1402386e109fe 0x67c58880a70166) (w 0xd0c020800b04e6 0x340088d6501da 0x29c2000c00309b2 0x21647a6846f0492)) (q (w 0x354331813b0b62 0x1364005879d0b06 0x241c00188f909f6 0x2dca000c0110002) (w 0x1e3ce80d507d2 0x4400089131242 0x1c0b340018006 0x440068001026e))) (q (q (w 0x1f2000c00309b2 0x23e456d84fb0a5a 0xc26c816f061a 0x4042c18090800f) (w 0x1c48984fb0f3a 0x1e00180010022 0x4042c1833b0169 0x114c27d80c303b6)) (q (w 0x258c09a814702ce 0x140088001000e 0x34001807f09b2 0x407780028003) (w 0x40aa81a88003 0x600184ff0006 0x1d408b4003810e 0x4253810b054a)))))) (q (q (q (q (q (w 0x36c1528064800b 0x1e000810109fe 0x53a005c0010285 0x40c3400d8002) (w 0x4e00080e88023 0x3aa00ac00101a5 0x40d840178002 0x860008226803b)) (q (w 0x2a4a011c00104e1 0x40a440278002 0xd600082c28063 0xb5201ec00102d1) (w 0x401b40418002 0x10e00082e8806f 0xc52022c00105ed 0x419240498002))) (q (q (w 0x1460008236809f 0xe0a029c0010665 0x41c240558002 0x16e00080e280b3) (w 0x35a02ec00103c9 0x405d405f8002 0x18e00080da80c3 0x43a032c00101c9)) (q (w 0x4037406d8002 0x26000800880df 0x212038c0010181 0x404740758002) (w 0x3e000800e80ef 0x65a03dc0010125 0x40d0407d8002 0x1ae000806a80ff)))) (q (q (q (w 0x4a2000c0010095 0x2ec40c08067002a 0x194033404b8996 0x20652289b680cb) (w 0x25d2042c18b12bd 0x12012c971004a 0x492002c04309e6 0x140f8404382e2)) (q (w 0xdc0334005831e 0x2a01bc01d00aa 0x7400b800b80ee 0x7c0a28036810f) (w 0x404182bb02ae 0x18201bc1550042 0x1600286750012 0x254428580270095))) (q (q (w 0x1ec01c4005800a 0x18c004805100e2 0x10a013c0b70046 0x8c029807d159a) (w 0x492011c0630012 0xc0c039807d159a 0x8c29e86eb04fa 0x259400484b500c6)) (q (w 0x42002c007000a 0x154033801700ee 0x5600a8064802f 0x2dc48a8a591321) (w 0xe6719805e8047 0x2dc4c7845f1229 0x247410d80388087 0xe6002808d1362))))) (q (q (q (q (w 0xda028c1ad00bd 0x257c48281650206 0x1402f80c900a2 0x203c07e40518072) (w 0x212c1338f4902a6 0x28dc19f860f0cae 0x1bac2b685bb1386 0x14c046898c80a7)) (q (w 0x19a023c0b7008e 0x1d436e816500d6 0x15601f88fc80a7 0x2344cc80531205) (w 0x255a029c009003a 0x3c01f856d0236 0x384481400f80aa 0x15b4029800f1332))) (q (q (w 0x140288cf9008e 0x55c737400f8072 0x554016403982aa 0xee01d8056805b) (w 0x55c00f8145002d 0x20c70f401782aa 0x1a4007401f9336 0x247c0178920801f)) (q (w 0x11e04c8904807f 0x5aa007c04d001d 0xbc007803f07be 0x14f201fc00500be) (w 0x1dd426c803f004e 0xd4393800f0cea 0xea013c0050192 0x13644db80358502)))) (q (q (q (w 0x15b4140403b82aa 0x5c000801f02aa 0x15b40aa803b005e 0x9c0238021001e) (w 0xd2000c00509b2 0x44af84d902aa 0x13640648027008e 0x600780050ada)) (q (w 0x74024852d0311 0x1402180090026 0x5da00bc001001e 0x6e7608c5f0036) (w 0xa0401e81af130d 0x15b447d80410042 0x316c00d401d816e 0x187c37587050ada))) (q (q (w 0x5c00e801b816e 0x5e000800f000a 0x8a00ece33121d 0x1c142b6801d023a) (w 0x263c0148954803b 0x5c00e801b016e 0x1a400780050002 0x57c00240018006)) (q (w 0x1bc32340018002 0x166c512804a8007 0x12a002c0090002 0x224000400f9446) (w 0x21c03c8036802f 0x3403b80788037 0xb400a804f0022 0x1e4320800a801b))))))) (q (q (q (q (w 0x54018803902ae 0x2e010802d001a 0x26c4014808912b9 0x1a404680050002) (w 0x166c004800e801b 0x3e00280010052 0x2040b583890019 0x1426c8949120a)) (q (w 0x460348017001e 0x20401580030031 0x14000859b0192 0x2f9c0064001801e) (w 0x8ec64d838e8007 0x247c01983030006 0x4006898f0c3e 0x317c05b800f0022))) (q (q (w 0x4007898f001a 0x3c0b580b70022 0x55400d400180d2 0x257c04080010042) (w 0xe002800f0192 0x340018c9b0015 0x5ac007800102aa 0x3da000c069001e)) (q (w 0x17402240038012 0x142c0958acd00ee 0x16004801300e6 0x400280070049) (w 0xa40018084800b 0x162001c001000a 0xfbc1fd811f0482 0x1dc02d806d011a)))) (q (w 0x12c092836f0282 0x244dc806300fe 0xc2eb800100e6 0x34800302d6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h14 h20 h28 h44 h58 h59 h64 h76 h78 h79 h80 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2710907 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R u37 Z1880 37),(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨(R u78 Z288 78),Z3990,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1268 121),(R u100 Z2043 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4060,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1496,(R u76 Z2259 76),(R u121 Z3144 121)⟩,⟨⟨(R Z904 u20 20),Z4138,(R Z904 u20 20),(R Z904 u20 20)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3322⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,(R u21 Z1144 21),(R u37 Z1907 37),Z2765⟩,⟨⟨(R Z403 u80 80),Z4008,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1337,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z607 76),Z4077,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1533,(R u37 Z2290 37),Z3208⟩,⟨⟨Z956,Z4154,Z956,Z956⟩,(R u37 (R u1 Z1677 1) 37),Z2444,Z3424⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,(R u101 Z1940 101),Z2797⟩,⟨⟨Z455,(R Z4026 u20 20),Z455,Z455⟩,Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨⟨(R u78 Z705 78),Z4095,(R u78 Z705 78),(R u78 Z705 78)⟩,Z1558,(R Z2354 u14 14),Z3260⟩,⟨Z1027,(R u100 Z1754 100),Z2541,Z3500⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3908,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1224,(R u101 Z1995 101),Z2832⟩,⟨⟨(R u76 Z500 76),Z4043,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u76 Z1437 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,(R u79 Z1589 79),(R u78 Z2375 78),Z3304⟩,⟨(R u85 Z1068 85),Z1810,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u116 Z2695 116)⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,Z1282,(R u100 Z2048 100),(R u116 Z2903 116)⟩,⟨⟨(R u79 Z550 79),Z4064,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1507,(R u100 Z2263 100),Z3168⟩,⟨⟨Z921,Z4142,Z921,Z921⟩,Z1637,(R u79 Z2418 79),Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u37 Z1912 37),Z2769⟩,⟨⟨(R u1 Z408 1),Z4013,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4083,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z1539,(R u101 Z2317 101),Z3225⟩,⟨⟨Z968,Z4158,Z968,Z968⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,(R u37 Z1959 37),Z2803⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4030 u20 20),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,Z1422,Z2161,(R u121 Z2981 121)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4099,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1571,Z2361,Z3291⟩,⟨(R u116 Z1034 116),Z1758,Z2560,Z3506⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3915,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1228,(R u101 Z1999 101),Z2849⟩,⟨⟨(R u78 Z504 78),Z4047,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1447,Z2219,Z3105⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1596 79),Z2385,Z3309⟩,⟨Z1076,(R u116 (R u100 Z1850 100) 116),(R (R Z2620 u59 59) u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z343 79),Z4000,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1305,Z2053,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z556 79),Z4069,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1518,(R u100 (R u76 Z2267 76) 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,Z1654,Z2425,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R u101 Z1932 101),Z2776⟩,⟨⟨(R u1 Z420 1),(R Z4017 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4087,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u78 Z1543 78),Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z981,Z4162,Z981,Z981⟩,Z1732,(R Z2483 u80 80),Z3470⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3898,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R u37 Z1970 37),Z2813⟩,⟨⟨(R u76 Z489 76),Z4034,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1427,Z2166,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z766 79),Z4114,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1580,Z2367,Z3295⟩,⟨(R u21 Z1052 21),Z1785,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z3982 u20 20),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1235,Z2019,Z2855⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,(R u21 Z1458 21),Z2250,(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4130,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1601,Z2394,Z3313⟩,⟨(R u21 Z1081 21),(R u100 Z1859 100),(R u116 Z2677 116),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z376 u136 136),Z4004,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z595 76),Z4073,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1527,(R u37 Z2278 37),Z3204⟩,⟨⟨Z930,Z4150,Z930,Z930⟩,(R Z1658 u80 80),Z2429,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u101 Z1936 101),Z2793⟩,⟨⟨(R u65 Z441 65),(R Z4021 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1367 u59 59) u155 155),Z2126,(R u121 Z2973 121)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4091,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1548,Z2343,(R (R Z3237 u59 59) u191 191)⟩,⟨⟨Z1021,Z4166,Z1021,Z1021⟩,(R u100 Z1750 100),(R Z2487 u80 80),Z3491⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,Z1219,(R u101 Z1985 101),Z2824⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4039,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,(R u76 Z1432 76),Z2170,(R u121 Z3038 121)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4118,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R u79 Z1585 79),(R u78 Z2371 78),Z3299⟩,⟨(R u85 Z1062 85),(R u100 Z1798 100),Z2606,Z3560⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3986,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u57 Z1248 57),Z2031,Z2863⟩,⟨⟨(R u76 Z541 76),Z4056,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1481 85),(R u100 Z2254 100),(R u121 Z3132 121)⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,Z1614,Z2409,Z3317⟩,⟨(R u21 Z1085 21),(R u37 Z1875 37),(R u116 (R u100 Z2683 100) 116),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u37 Z1882 37),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R u78 Z290 78),Z3991,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u121 Z1271 121),(R u100 Z2044 100),Z2888⟩,⟨⟨(R u76 Z546 76),Z4061,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1500,(R u100 Z2260 100),Z3155⟩,⟨⟨(R Z906 u20 20),Z4139,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1154 u151 151),(R u37 Z1908 37),Z2766⟩,⟨⟨(R Z404 u80 80),Z4009,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1338,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z611 76),Z4078,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u78 Z1536 78),(R Z2299 u173 173),Z3209⟩,⟨⟨(R Z957 u20 20),Z4155,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u37 (R u1 Z1678 1) 37),Z2450,Z3425⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,(R u101 Z1941 101),Z2798⟩,⟨⟨Z459,(R Z4027 u20 20),Z459,Z459⟩,Z1392,(R (R Z2142 u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨(R u78 Z707 78),Z4096,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1560,Z2356,Z3261⟩,⟨(R u116 Z1028 116),Z1755,Z2547,Z3501⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3910,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1225,(R u101 Z1996 101),Z2837⟩,⟨⟨(R u76 Z501 76),Z4044,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1439 76),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u116 Z3095 116)⟩,⟨⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z4123,(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,(R u79 Z1591 79),Z2376,Z3305⟩,⟨(R u85 Z1069 85),Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1110 85),(R u101 Z1890 101),Z2700⟩,⟨⟨(R u79 Z331 79),Z3997,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1288,(R u100 Z2049 100),Z2909⟩,⟨⟨(R u79 Z551 79),Z4065,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1511,(R u100 (R u76 Z2264 76) 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z922,Z4143,Z922,Z922⟩,Z1641,Z2420,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u37 Z1913 37),Z2770⟩,⟨⟨(R u1 Z411 1),Z4014,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1353,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z615 76),Z4084,(R u76 Z615 76),(R u76 Z615 76)⟩,(R u78 Z1540 78),Z2325,Z3226⟩,⟨⟨Z970,Z4159,Z970,Z970⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3870,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1203 u20 20),(R u37 Z1960 37),Z2806⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4031 u20 20),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u76 Z1423 76),Z2162,(R u121 Z2982 121)⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4100,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R Z1574 u15 15),(R u78 Z2362 78),Z3292⟩,⟨Z1036,Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3916,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1230,(R u101 Z2000 101),Z2850⟩,⟨⟨Z505,Z4048,Z505,Z505⟩,(R u21 Z1449 21),Z2220,(R u57 Z3106 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1597,Z2387,Z3310⟩,⟨(R u21 Z1077 21),(R u100 Z1851 100),Z2639,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z346 79),Z4001,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2054 100),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z557 79),Z4070,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1521 u14 14),(R u76 Z2268 76),Z3199⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,(R Z1655 u80 80),(R u79 Z2426 79),Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R u101 Z1933 101),Z2777⟩,⟨⟨(R Z429 u137 137),(R Z4018 u20 20),(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2112,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4088,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1544,Z2335,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z982,Z4163,Z982,Z982⟩,(R Z1734 u36 36),(R Z2484 u80 80),Z3471⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R u37 Z1971 37),Z2814⟩,⟨⟨(R u78 Z491 78),Z4035,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u76 Z1428 76),Z2167,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z769 79),Z4115,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u79 Z1582 79),(R u78 Z2368 78),Z3296⟩,⟨(R u21 Z1053 21),(R Z1787 u36 36),(R u116 Z2579 116),Z3524⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3983,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1239 57),Z2020,Z2858⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4052,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u21 Z1461 21),(R u100 Z2251 100),(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1606,Z2399,Z3314⟩,⟨(R u21 Z1082 21),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z2679 100) 116),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z377 u136 136),Z4005,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1331,(R u57 Z2067 57),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z599 76),Z4074,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u78 Z1529 78),(R u37 Z2281 37),Z3205⟩,⟨⟨Z932,Z4151,Z932,Z932⟩,Z1659,Z2435,Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u101 Z1937 101),Z2794⟩,⟨⟨(R u65 Z443 65),(R Z4023 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1388,Z2135,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z651 78),Z4092,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1553,Z2346,Z3247⟩,⟨⟨(R u116 Z1022 116),Z4167,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u100 Z1751 100),(R u57 Z2490 57),Z3493⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3904,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1220,(R u101 Z1986 101),Z2826⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4040,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,(R u76 Z1434 76),Z2188,(R u121 Z3039 121)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4119,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1586,Z2372,Z3300⟩,⟨(R u85 Z1064 85),(R u100 Z1799 100),Z2607,Z3598⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3987,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1251 57),(R Z2033 u36 36),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z542 76),Z4057,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1482 85),(R u76 Z2256 76),(R u121 Z3137 121)⟩,⟨⟨Z900,Z4135,Z900,Z900⟩,Z1620,Z2411,Z3318⟩,⟨(R Z1102 u150 150),(R u37 Z1876 37),(R u116 (R u100 Z2685 100) 116),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1885 37),(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨(R u78 Z291 78),Z3992,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1274 121),Z2045,Z2889⟩,⟨⟨(R u76 Z547 76),Z4062,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1501,Z2261,Z3158⟩,⟨⟨(R Z907 u20 20),Z4140,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1634,Z2416,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2767⟩,⟨⟨(R Z405 u80 80),Z4010,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1339,Z2086,(R u121 Z2935 121)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4081,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1537,(R u101 Z2304 101),Z3210⟩,⟨⟨(R Z959 u20 20),Z4156,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3865,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,Z1957,Z2799⟩,⟨⟨Z469,(R Z4028 u20 20),Z469,Z469⟩,Z1393,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4097,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,Z1562,Z2358,Z3262⟩,⟨(R u116 Z1031 116),Z1756,Z2548,Z3503⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3913,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1226,(R u101 Z1997 101),Z2840⟩,⟨⟨(R u78 Z502 78),Z4045,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u76 Z1440 76),Z2217,(R u116 Z3096 116)⟩,⟨⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z4124,(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,Z1592,Z2382,Z3306⟩,⟨(R u85 Z1073 85),Z1817,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1294,(R u100 Z2050 100),(R u57 Z2923 57)⟩,⟨⟨Z554,Z4066,Z554,Z554⟩,Z1513,(R u76 Z2265 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z923,Z4144,Z923,Z923⟩,Z1647,(R u79 Z2421 79),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u37 Z1914 37),Z2771⟩,⟨⟨(R u1 Z414 1),Z4015,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1355,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4085,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z1541,Z2329,Z3227⟩,⟨⟨Z971,Z4160,Z971,Z971⟩,Z1712,Z2472,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3871,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u20 20),(R u37 Z1961 37),Z2811⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4032 u20 20),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,Z1425,Z2164,Z2998⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4101,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(R Z1577 u15 15),(R u78 Z2365 78),Z3293⟩,⟨(R u21 Z1044 21),Z1782,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3917,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1231,Z2009,Z2851⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,(R u21 Z1452 21),Z2221,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u79 Z1598 79),Z2388,Z3311⟩,⟨(R u21 Z1078 21),(R u100 Z1857 100),Z2646,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4002,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨⟨Z558,Z4071,Z558,Z558⟩,(R Z1524 u14 14),(R u100 (R u76 Z2269 76) 100),Z3200⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,(R Z1656 u80 80),(R u79 Z2427 79),Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u101 Z1934 101),Z2778⟩,⟨⟨(R u65 Z434 65),(R Z4019 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4089,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u78 Z1545 78),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z985,Z4164,Z985,Z985⟩,(R Z1735 u36 36),(R Z2485 u80 80),Z3475⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3900 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1217,(R u37 Z1972 37),Z2815⟩,⟨⟨(R u78 Z492 78),Z4036,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u76 Z1430 76),Z2168,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z770 79),Z4116,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1583,Z2369,Z3297⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1788 u36 36),Z2592,Z3525⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,(R u57 Z1242 57),Z2025,Z2859⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4054,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u21 Z1462 21),Z2252,(R u57 Z3124 57)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4132,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1608,(R Z2404 u15 15),Z3315⟩,⟨(R u21 Z1083 21),(R u100 Z1866 100),(R u116 Z2680 116),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),Z1905,Z2753⟩,⟨⟨(R Z400 u80 80),Z4006,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1335,(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z605 76),Z4075,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1530,(R u37 Z2284 37),Z3206⟩,⟨⟨Z936,Z4152,Z936,Z936⟩,(R u37 (R u1 Z1666 1) 37),Z2437,Z3420⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,Z1190,(R u101 Z1938 101),Z2795⟩,⟨⟨(R u65 Z446 65),(R Z4024 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨⟨(R u78 Z702 78),Z4093,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1554,(R Z2351 u14 14),Z3258⟩,⟨(R u116 Z1024 116),(R u100 Z1752 100),Z2511,Z3495⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3905,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1222,(R u101 Z1987 101),Z2829⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4041,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,Z1435,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4120,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u79 Z1587 79),(R u78 Z2373 78),Z3302⟩,⟨(R u85 Z1065 85),(R u100 Z1800 100),Z2610,Z3602⟩⟩,⟨⟨⟨Z286,Z3988,Z286,Z286⟩,Z1256,(R Z2034 u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4058,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u85 Z1487 85),(R u100 Z2257 100),(R u121 Z3138 121)⟩,⟨⟨Z901,Z4136,Z901,Z901⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3319⟩,⟨(R u85 Z1103 85),(R u37 Z1878 37),(R u116 Z2686 116),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1277 121),Z2047,(R u116 Z2892 116)⟩,⟨⟨(R u76 Z548 76),Z4063,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1504,(R u76 Z2262 76),Z3166⟩,⟨⟨Z920,Z4141,Z920,Z920⟩,Z1636,(R u79 Z2417 79),Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3755,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u37 Z1911 37),Z2768⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,Z1340,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4082,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R u78 Z1538 78),(R u101 Z2311 101),Z3211⟩,⟨⟨Z967,Z4157,Z967,Z967⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1198,Z1958,Z2802⟩,⟨⟨Z479,(R Z4029 u20 20),Z479,Z479⟩,Z1421,Z2150,(R u121 Z2980 121)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4098,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1566,(R u78 Z2359 78),Z3263⟩,⟨(R u116 Z1033 116),Z1757,Z2551,Z3505⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3914,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1227,(R u101 Z1998 101),Z2841⟩,⟨⟨(R u78 Z503 78),Z4046,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1442,Z2218,Z3101⟩,⟨⟨Z830,Z4125,Z830,Z830⟩,(R u79 Z1595 79),Z2383,Z3307⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z1845 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3612⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3694,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z335 79),Z3999,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1296,Z2051,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z555 79),Z4068,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1515,(R u100 Z2266 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z924,Z4145,Z924,Z924⟩,(R Z1653 u80 80),(R u79 Z2424 79),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R Z1931 u166 166),Z2773⟩,⟨⟨(R u1 Z415 1),Z4016,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1358,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4086,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,(R u78 Z1542 78),Z2330,Z3231⟩,⟨⟨Z980,Z4161,Z980,Z980⟩,Z1729,Z2482,Z3469⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u37 Z1969 37),Z2812⟩,⟨⟨(R u76 Z488 76),(R Z4033 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u76 Z1426 76),Z2165,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z761 79),Z4102,(R u79 Z761 79),(R u79 Z761 79)⟩,(R Z1579 u15 15),Z2366,Z3294⟩,⟨(R u21 Z1049 21),Z1784,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3981 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1232,Z2011,Z2852⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,(R u21 Z1456 21),Z2222,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4129,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u79 Z1599 79),Z2390,Z3312⟩,⟨(R u21 Z1080 21),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z2676 100) 116),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z4003,Z353,Z353⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2056 100),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z594 76),Z4072,(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1525 u14 14),Z2276,Z3203⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,(R Z1657 u80 80),(R u79 Z2428 79),Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u101 Z1935 101),Z2790⟩,⟨⟨(R u65 Z437 65),(R Z4020 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2124,(R u121 Z2945 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4090,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u78 Z1546 78),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u116 Z1019 116),Z4165,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u100 Z1749 100),(R Z2486 u80 80),Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R u37 Z1974 37),Z2823⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,Z1431,Z2169,(R u121 Z3037 121)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4117,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1584,(R u78 Z2370 78),Z3298⟩,⟨(R u85 Z1060 85),(R u100 Z1796 100),Z2594,Z3546⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z3985,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u57 Z1245 57),Z2026,Z2862⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4055,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u85 Z1475 85),(R u76 Z2253 76),Z3129⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1609,(R Z2406 u15 15),Z3316⟩,⟨(R u21 Z1084 21),(R u37 Z1873 37),(R u116 (R u100 Z2681 100) 116),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),(R u37 Z1906 37),Z2764⟩,⟨⟨(R Z401 u80 80),Z4007,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1336,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z606 76),Z4076,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u78 Z1532 78),(R u37 Z2287 37),Z3207⟩,⟨⟨Z954,Z4153,Z954,Z954⟩,(R u37 (R u1 Z1672 1) 37),Z2439,Z3422⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,Z1191,(R u101 Z1939 101),Z2796⟩,⟨⟨(R u65 Z449 65),(R Z4025 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨⟨(R u78 Z703 78),Z4094,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1557,(R Z2353 u14 14),Z3259⟩,⟨Z1026,(R u100 Z1753 100),Z2537,Z3496⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,Z1223,(R u101 Z1988 101),Z2830⟩,⟨⟨(R u76 Z499 76),Z4042,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u76 Z1436 76),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4121,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1588,(R u78 Z2374 78),Z3303⟩,⟨(R u85 Z1066 85),Z1809,Z2613,Z3604⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3989,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1265 121),(R u100 Z2042 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4059,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u85 Z1490 85),(R u100 (R u76 Z2258 76) 100),(R u121 Z3143 121)⟩,⟨⟨Z903,Z4137,Z903,Z903⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2413,Z3321⟩,⟨(R u85 Z1104 85),(R u37 Z1879 37),(R u116 (R u100 Z2687 100) 116),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

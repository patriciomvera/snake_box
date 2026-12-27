import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 15637995717) (lf 876643)) (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 4058562945784431820814) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 15772336214) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 8255152219) (lf 69827243532351)) (node (lf 15100813457) (lf 69823216705591) (lf 53332555735073) (lf 3260715))) (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 876621) (lf 110016824881924623630434348)) (node (node (lf 6493974569610265067656) (lf 100067638165556) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672337) (lf 14027448465) (lf 1859763)) (node (node (lf 6107144219) (lf 131956697071716) (lf 6107144219) (lf 6107144219)) (lf 101717107974313) (lf 68725718605853) (lf 2089185)) (node (lf 55528088969221) (lf 1564857) (lf 59930162274341) (lf 3326269))) (node (node (node (lf 13221666949) (lf 15771861020) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 5436448837) (lf 69826572574799)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 1761491) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 17046683755) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107355) (lf 16980353229) (lf 3260675)) (node (lf 8412526040113757855906) (lf 1614019) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 12147990677) (lf 876611) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 51682885648406) (lf 68726792364093)) (node (lf 423372451980984342) (lf 12685107381) (lf 8523604059) (lf 3277077)) (node (lf 100617059377319) (lf 1630279) (lf 16175145191) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 26391030824968) (lf 15637995657) (lf 1925347)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 117659959222418) (lf 139652339056726) (lf 117659959222418) (lf 117659959222418)) (lf 34088551759894) (lf 14967087323) (lf 69827176415294)) (node (lf 319523) (lf 8523341879) (lf 436900847076114464) (lf 3211569))) (node (node (node (lf 2483101701) (lf 10469269532) (lf 2483101701) (lf 2483101701)) (lf 876589) (lf 12175328519692063703106) (lf 132507057823917)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 16174948557) (lf 16712130791)) (node (node (lf 102265051635858) (lf 15435915366) (lf 102265051635858) (lf 102265051635858)) (lf 136901614297257) (lf 68725718491165) (lf 2072817)) (node (lf 88255274378863047984037892) (lf 12685025441) (lf 59380406452260) (lf 3350935))) (node (node (node (lf 1006706695) (lf 139648446742556) (lf 1006706695) (lf 1006706695)) (lf 1053944579064430754) (lf 7315497029) (lf 69826438291503)) (node (node (lf 1946329107) (lf 131953610063926) (lf 1946329107) (lf 1946329107)) (lf 3691405331) (lf 14430134419) (lf 8523833403)) (node (node (lf 8117414155484147122316) (lf 139654083887216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845856923) (lf 1826911) (lf 3350935)) (node (lf 1368103) (lf 1613893) (lf 60480052314150) (lf 3293515))) (node (node (node (lf 13355901063) (lf 15302156388) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 6376005711) (lf 62129856946225)) (node (node (lf 188435) (lf 16107044931) (lf 188435) (lf 188435)) (lf 32988905898004) (lf 118211661586583) (lf 563017030879117372)) (node (lf 270365) (lf 139100906021021) (lf 8523604047) (lf 3178789)) (node (lf 127005875314855) (lf 12027664488512300269574) (lf 15638257833) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 127557309087940) (lf 62129722662989)) (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 62128917192781) (lf 2056439)) (node (node (lf 2214780937) (lf 15772418144) (lf 2214780937) (lf 2214780937)) (lf 135801968320663) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 1368227) (lf 17114325179) (lf 1013431976714698912) (lf 3326257))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 1925325) (lf 9298240007368016167084)) (node (node (lf 5570224147) (lf 15772057652) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 16175079633) (lf 17114783959)) (node (node (lf 119859250946194) (lf 138553901154406) (lf 119859250946194) (lf 119859250946194)) (lf 16711622825) (lf 12839492374438441746460) (lf 2040033)) (node (lf 125905692598437) (lf 1515681) (lf 1062977070778040516) (lf 3260741))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 14027432133) (lf 140203907735783)) (node (node (lf 3557007381) (lf 14362001475) (lf 3557007381) (lf 3557007381)) (lf 12148170899) (lf 14765670596) (lf 17114816731)) (node (lf 4228128791) (lf 68723570860085) (lf 53332690001999) (lf 3260685)) (node (lf 56628540153895) (lf 15369609413) (lf 8781695141208057757862) (lf 3244369))) (node (node (node (lf 2751537159) (lf 1925155) (lf 2751537159) (lf 2751537159)) (lf 3288719375) (lf 7449731143) (lf 62129789829168)) (node (node (lf 450583) (lf 16912449603) (lf 450583) (lf 450583)) (lf 103915996881045) (lf 999917328870719638) (lf 16980484317)) (node (lf 6509830161) (lf 12684992669) (lf 140202699612375) (lf 3211559)) (node (lf 127005875298439) (lf 13893165191) (lf 136904835899561) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 127557309087880) (lf 68726792429645)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 2147663892) (lf 139653010145376) (lf 2147663892) (lf 2147663892)) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 2089213)) (node (lf 29140078370853) (lf 140200551866551) (lf 15504023779) (lf 3178813))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 1794243) (lf 1957999)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 1728595) (lf 16577650871)) (node (node (lf 51131384602653) (lf 16643981419) (lf 51131384602653) (lf 51131384602653)) (lf 8254890043) (lf 15101305037) (lf 3187075)) (node (lf 99517413499013) (lf 565315) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 14832738501) (lf 140203773452463)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 6863008549520194945170) (lf 14765555860) (lf 2072701)) (node (lf 6375858203) (lf 68723570810909) (lf 6510338127) (lf 3260687)) (node (lf 88858040197222780681601030) (lf 15369543813) (lf 132506789404901) (lf 3342675))) (node (node (node (lf 9740061023700435124228) (lf 16107462768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 4058707078566841466894) (lf 16175194345)) (node (node (lf 5838921751) (lf 123159664394326) (lf 5838921751) (lf 5838921751)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (lf 6509830161) (lf 139100905971869) (lf 1144036915530088654) (lf 3326247)) (node (lf 1384489) (lf 127008023109831) (lf 9150666052579048063144) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 26391030841380) (lf 13356277897) (lf 1007723)) (node (node (lf 11342585993) (lf 17046986878) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 16040714439) (lf 1007715)) (node (node (lf 118209782145159) (lf 131955757547606) (lf 118209782145159) (lf 118209782145159)) (lf 34088551858214) (lf 6241869851) (lf 69826438225983)) (node (lf 123156108116112) (lf 8523341883) (lf 53332622934096) (lf 3309867))) (node (node (node (lf 873787397950718084) (lf 136349106503696) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 745551) (lf 110016824868412175078228012)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 132506252353743) (lf 1728691)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614297269) (lf 68725987057741) (lf 16980582641)) (node (lf 55528894341157) (lf 1564849) (lf 59380406698052) (lf 3211583))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 6241787981) (lf 69826572574767)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 1794259) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 17047576702) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845873339) (lf 14832738461) (lf 3285391)) (node (lf 8412490009117514285188) (lf 1630403) (lf 60480052543558) (lf 3195211))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 12147925125) (lf 1925187) (lf 12147925125) (lf 12147925125)) (lf 32988906012708) (lf 47834259308566) (lf 68727664902236)) (node (lf 423372451980984334) (lf 12685107357) (lf 69825364418639) (lf 3277083)) (node (lf 96218610196615) (lf 56630687948871) (lf 132506789404841) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 10939924496) (lf 286727) (lf 286727)) (lf 97318121824421) (lf 15638077637) (lf 2056427)) (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 1712209) (lf 811059)) (node (node (lf 117659959222406) (lf 125359358771296) (lf 117659959222406) (lf 117659959222406)) (lf 101717107859607) (lf 14832853203) (lf 69826371108926)) (node (lf 417827) (lf 8523341871) (lf 53332622835744) (lf 3244337))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 1695949) (lf 139104127590605)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14027432081) (lf 16712130775)) (node (node (lf 119857237680274) (lf 15772467302) (lf 119857237680274) (lf 119857237680274)) (lf 12416622761) (lf 12839366271999406604316) (lf 2072801)) (node (lf 88255274414894044026257412) (lf 1548465) (lf 128108474425509) (lf 3178821))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 3556941843) (lf 136351656640566) (lf 3556941843) (lf 3556941843)) (lf 92484965266054652776169490) (lf 14698569875) (lf 17114833147)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150620029082) (lf 53332690034775) (lf 3178761)) (node (lf 30239724216359) (lf 55530505150469) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 7449747535) (lf 62129856716849)) (node (node (lf 3691175955) (lf 16107724912) (lf 3691175955) (lf 3691175955)) (lf 101716973740197) (lf 122609976533143) (lf 68726725247036)) (node (lf 6509830173) (lf 12685058221) (lf 123710025195735) (lf 3227941)) (node (lf 127004935774343) (lf 12027736546106338197510) (lf 16175145189) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 114362498449544) (lf 62129722662957)) (node (node (lf 5301739535) (lf 126455112319016) (lf 5301739535) (lf 5301739535)) (lf 16040452239) (lf 53331750395921) (lf 2023651)) (node (node (lf 2214764553) (lf 131956428636256) (lf 2214764553) (lf 2214764553)) (lf 7010591510958326464662) (lf 14967070875) (lf 17114833145)) (node (lf 1466531) (lf 12819292335) (lf 1859683) (lf 3162419))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 4630814725) (lf 4630814725)) (lf 876603) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 3025491222364862709779) (lf 131953475846196) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686289) (lf 15101206673) (lf 17114783927)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 1116994424628740264) (lf 15101305051) (lf 1974497)) (node (lf 99517145063557) (lf 1450145) (lf 1062977070778040484) (lf 3293509))) (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 14832771277) (lf 132507192058063)) (node (node (lf 3556941829) (lf 14362894422) (lf 3556941829) (lf 3556941829)) (lf 12550856883) (lf 14765670548) (lf 17114816699)) (node (lf 6375612439) (lf 68723570860061) (lf 69825498701911) (lf 3162383)) (node (lf 56627600613383) (lf 13758931077) (lf 9076843046387410583718) (lf 3342673))) (node (node (node (lf 1140924421) (lf 1335403) (lf 1140924421) (lf 1140924421)) (lf 7449485359) (lf 5302181903) (lf 62129789599792)) (node (node (lf 712727) (lf 16913031292) (lf 712727) (lf 712727)) (lf 846777897163571364) (lf 1108007568553951382) (lf 16980484285)) (node (lf 2214830097) (lf 16980091037) (lf 140202699579599) (lf 3227943)) (node (lf 6715398561535624495238) (lf 15503909063) (lf 15638241449) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 127557309071496) (lf 68726792429613)) (node (node (lf 44531361898505) (lf 136350717116456) (lf 44531361898505) (lf 44531361898505)) (lf 62125695688745) (lf 12396716465226540220432) (lf 2056403)) (node (node (lf 1476558856) (lf 126459138850916) (lf 1476558856) (lf 1476558856)) (lf 9076653869361651826838) (lf 1810525) (lf 17114800353)) (node (lf 55528357437477) (lf 140200551833775) (lf 8634112179769926238370) (lf 3244349))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 1925339) (lf 69826572574823)) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (lf 16174686377) (lf 6107619411) (lf 2039929)) (node (node (lf 51131384569877) (lf 16644923512) (lf 51131384569877) (lf 51131384569877)) (lf 4228341811) (lf 16980386013) (lf 3195139)) (node (lf 125906229502117) (lf 581699) (lf 1892455) (lf 3227975))) (node (node (node (lf 2582715319200744800263) (lf 1335363) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11879686309) (lf 15906480325) (lf 9372026984762366017742)) (node (node (lf 12147925139) (lf 15302418532) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 1761367) (lf 68727732019293)) (node (lf 6375858199) (lf 68723570745373) (lf 8523620447) (lf 3326223)) (node (lf 88859811120685952419553314) (lf 15369609413) (lf 136904835916005) (lf 3178845))) (node (node (node (lf 9731907719) (lf 16644333688) (lf 9731907719) (lf 9731907719)) (lf 4228243471) (lf 14027448519) (lf 16175177937)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 1794139) (lf 2089087)) (node (lf 10805813393) (lf 139100905906333) (lf 1843297) (lf 3162411)) (node (lf 26940786663461) (lf 118211393151111) (lf 1925227) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 22542538801160) (lf 15638077639) (lf 1941739)) (node (node (lf 42333143932933) (lf 98967321215016) (lf 42333143932933) (lf 42333143932933)) (lf 12819243183) (lf 16040845519) (lf 1007699)) (node (node (lf 100065692762246) (lf 136353804124246) (lf 100065692762246) (lf 100065692762246)) (lf 34088551858198) (lf 6376087635) (lf 69827176546398)) (node (lf 1335331) (lf 4228309039) (lf 436900847076114464) (lf 3326251))) (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 368675) (lf 876623) (lf 139104396091621)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 123709085573265) (lf 1126035161941164210)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 53332555702301) (lf 16980582625)) (node (lf 55528894275589) (lf 1564833) (lf 59380406698020) (lf 3244351))) (node (node (node (lf 7231862348606289805445) (lf 136349911810076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 7315529805) (lf 62129856700463)) (node (node (lf 7748434236364146507923) (lf 12214689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 1728659) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845889723) (lf 16980353181) (lf 3293443)) (node (lf 8412526037914533249156) (lf 1728707) (lf 60480052543526) (lf 3244363))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 1695823) (lf 1974385)) (node (node (lf 810733704834072708) (lf 1597547) (lf 810733704834072708) (lf 810733704834072708)) (lf 32988906012692) (lf 51682885550102) (lf 68727664902204)) (node (lf 423372451980951566) (lf 103916399665309) (lf 6376054863) (lf 3293467)) (node (lf 127005338443943) (lf 56630687883271) (lf 16712016103) (lf 3195235)))) (node (node (node (node (lf 548871) (lf 92368640737296) (lf 548871) (lf 548871)) (lf 92919941079177) (lf 14027366537) (lf 1941613)) (node (node (lf 112710479126669) (lf 117659019165736) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 62128917192783) (lf 679987)) (node (node (lf 2214780949) (lf 126458870415456) (lf 2214780949) (lf 2214780949)) (lf 105015642742935) (lf 16846135515) (lf 17114816735)) (node (lf 811043) (lf 11732696719070832541742) (lf 53332488618016) (lf 3260721))) (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1409392645) (lf 1409392645)) (lf 483375) (lf 1679555) (lf 139104127590573)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 11879702673) (lf 123709085556881) (lf 16712130743)) (node (node (lf 119859250954395) (lf 131956831289446) (lf 119859250954395) (lf 119859250954395)) (lf 16711622837) (lf 12839492374438441861148) (lf 16712081633)) (node (lf 99517413531813) (lf 1548449) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 2617319431) (lf 11275624488) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 6241755149) (lf 110621361578709332567638062)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 14161584277) (lf 16980599003)) (node (node (lf 4228128795) (lf 139654620758136) (lf 4228128795) (lf 4228128795)) (lf 1548349) (lf 69825498701915) (lf 3211529)) (node (lf 56628003282983) (lf 1459208065340948484) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 5436465167) (lf 62129722499121)) (node (node (lf 5838659603) (lf 16643981379) (lf 5838659603) (lf 5838659603)) (lf 99517816152213) (lf 135804653068439) (lf 16980599021)) (node (lf 270353) (lf 12685058205) (lf 123710025162959) (lf 3309861)) (node (lf 100617059360903) (lf 14430101703) (lf 132506789388457) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 1044949476048404616) (lf 68727060930637)) (node (node (lf 9961593105863934074886) (lf 11275165736) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 62127843418129) (lf 2023635)) (node (node (lf 17593662603272) (lf 136354475212896) (lf 17593662603272) (lf 17593662603272)) (lf 9076653869361651925158) (lf 14698569883) (lf 17114833137)) (node (lf 1859747) (lf 17114325175) (lf 6913040483) (lf 3227955))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 16174948497) (lf 16577781975)) (node (node (lf 51129237069845) (lf 16107044971) (lf 51129237069845) (lf 51129237069845)) (lf 4228358203) (lf 16980353243) (lf 1144052860462170336)) (node (lf 125906229469349) (lf 855787295642878112) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 15906513101) (lf 132507192058031)) (node (node (lf 10182836931262867980292) (lf 15033172035) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388627) (lf 14094467220) (lf 16846119099)) (node (lf 6375612431) (lf 33538661785629) (lf 6510338135) (lf 3211535)) (node (lf 56628540203047) (lf 1876165) (lf 9076870068535266164902) (lf 3162451))) (node (node (node (lf 2751537157) (lf 1925283) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 7449862223) (lf 62129655382064)) (node (node (lf 3691175943) (lf 17046683715) (lf 3691175943) (lf 3691175943)) (lf 846777897163571348) (lf 1108003719927611542) (lf 16980353213)) (node (lf 6509830173) (lf 103915996946589) (lf 1008928926708973774) (lf 3260711)) (node (lf 8486285992611741450374) (lf 14430036103) (lf 16175145129) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 647245) (lf 68726792233005)) (node (node (lf 26940249612297) (lf 138549740404776) (lf 26940249612297) (lf 26940249612297)) (lf 62125695688721) (lf 15101206735) (lf 2056371)) (node (node (lf 2147663880) (lf 15301697636) (lf 2147663880) (lf 2147663880)) (lf 9076653868811560468630) (lf 68725987057755) (lf 2089209)) (node (lf 29139809902597) (lf 12819341473) (lf 1876069) (lf 3277117))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 16174686353) (lf 5839151123) (lf 136905708339384)) (node (node (lf 3394471143134332141580) (lf 16912449643) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 8254906427) (lf 15101304989) (lf 3227907)) (node (lf 125906229436549) (lf 680003) (lf 61029808365607) (lf 3293511))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 13758931085) (lf 9372026984762366017710)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834789) (lf 52232641470535) (lf 68727732019261)) (node (lf 279240770828025870) (lf 11658617006051033448476) (lf 69825364451415) (lf 3178773)) (node (lf 88859811084653856798556166) (lf 13758931077) (lf 15638257893) (lf 3277149))) (node (node (node (lf 11342520455) (lf 16912449571) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 14966989007) (lf 132507057660081)) (node (node (lf 5838921751) (lf 126458199326806) (lf 5838921751) (lf 5838921751)) (lf 1499191) (lf 6376104027) (lf 69827243663455)) (node (lf 123705863938193) (lf 1564735) (lf 53332690051153) (lf 3195179)) (node (lf 22542605918217) (lf 127008023044231) (lf 893035) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 85771570872336) (lf 548869) (lf 548869)) (lf 26391030841352) (lf 14027382921) (lf 1958123)) (node (node (lf 9887797121271134789636) (lf 100066832859176) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 16040714383) (lf 1007667)) (node (node (lf 117657878806662) (lf 138552827412566) (lf 117657878806662) (lf 117657878806662)) (lf 30239925518358) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 303139) (lf 69823216672815) (lf 53332622934048) (lf 3178801))) (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 876635) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 15101206733) (lf 17114800375)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 16711622839) (lf 68725987057693) (lf 2072825)) (node (lf 88253503491431971867082756) (lf 1548473) (lf 55531914428452) (lf 3277119))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 6241755205) (lf 69826438291535)) (node (node (lf 1220629) (lf 15772074038) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 14698602707) (lf 8523833435)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 9298167940976811278492) (lf 3326211)) (node (lf 8412526040113556504708) (lf 1859779) (lf 56631426072614) (lf 3260747))) (node (node (node (lf 11208417415) (lf 15301640227) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 5436465223) (lf 62129856946257)) (node (node (lf 1237015) (lf 1925315) (lf 1237015) (lf 1237015)) (lf 29140413874196) (lf 423386199232135190) (lf 68727664771132)) (node (lf 1318945) (lf 139100906021045) (lf 8523604055) (lf 3326235)) (node (lf 100616656707719) (lf 12027736550504854511682) (lf 136904835915945) (lf 3228003)))) (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 15637979273) (lf 68727060930661)) (node (node (lf 918828891648401540) (lf 123156577386536) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 1543675913) (lf 15033262176) (lf 1543675913) (lf 1543675913)) (lf 135802505322647) (lf 14832853147) (lf 140204578824383)) (node (lf 1351843) (lf 12819325111) (lf 123710025212113) (lf 3309873))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (lf 876591) (lf 1794253) (lf 130307497500845)) (node (node (lf 5570207763) (lf 12080472116) (lf 5570207763) (lf 5570207763)) (lf 16174686383) (lf 132505178579089) (lf 17114783975)) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 12839492372788972978204) (lf 2040049)) (node (lf 95119098552453) (lf 1515697) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 3984911095072614285324) (lf 110621361574202983892762670)) (node (node (lf 1946329093) (lf 139650191573046) (lf 1946329093) (lf 1946329093)) (lf 12550840499) (lf 14832672917) (lf 16980598971)) (node (node (lf 6375612443) (lf 139654889193596) (lf 6375612443) (lf 6375612443)) (lf 33539064504349) (lf 6510338139) (lf 3293449)) (node (lf 30239321546759) (lf 1679557) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 1140924423) (lf 876579) (lf 1140924423) (lf 1140924423)) (lf 4228259887) (lf 6375989319) (lf 62129789829200)) (node (node (lf 188423) (lf 16644595832) (lf 188423) (lf 188423)) (lf 101716973625493) (lf 1108007568553951430) (lf 16980599005)) (node (lf 794657) (lf 16980091061) (lf 140202833862871) (lf 3326245)) (node (lf 127005875364007) (lf 15503843527) (lf 16712016101) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 127556637982856) (lf 68727060930605)) (node (node (lf 113261375774854) (lf 15771959336) (lf 113261375774854) (lf 113261375774854)) (lf 1450033) (lf 62128917192721) (lf 2023603)) (node (node (lf 17593662603272) (lf 138553498501216) (lf 17593662603272) (lf 17593662603272)) (lf 9076653869361651925142) (lf 16846119067) (lf 17114833121)) (node (lf 1351717) (lf 17114325167) (lf 106993846205060452603936802) (lf 3309875))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 8855446076609906966672) (lf 16577781943)) (node (node (lf 51129505521685) (lf 16108052592) (lf 51129505521685) (lf 51129505521685)) (lf 4094124083) (lf 14832853149) (lf 3162371)) (node (lf 125905424130181) (lf 1597507) (lf 1062975421309026468) (lf 3162439))) (node (node (node (lf 4764917767) (lf 548899) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 14027432077) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 120960373522580) (lf 9372081034554964132026)) (node (lf 6375858209) (lf 68723570810925) (lf 69825498701903) (lf 3244303)) (node (lf 56628540137479) (lf 1613957) (lf 9076870067985174806694) (lf 3277139))) (node (node (node (lf 2751602697) (lf 16107044899) (lf 2751602697) (lf 2751602697)) (lf 3154436111) (lf 7449731087) (lf 132507192107217)) (node (node (lf 5838659591) (lf 17047249022) (lf 5838659591) (lf 5838659591)) (lf 828761849185206420) (lf 1108007568553853078) (lf 139104127525053)) (node (lf 53328528777233) (lf 139100905971885) (lf 1144037465621479630) (lf 3309863)) (node (lf 8486322024707295297670) (lf 15503777927) (lf 16712016041) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 745549) (lf 110016382146554406048989228)) (node (node (lf 2951623176328392572936) (lf 139649252048936) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62125695672361) (lf 16174948559) (lf 1859795)) (node (node (lf 2147647496) (lf 15772450916) (lf 2147647496) (lf 2147647496)) (lf 12416639157) (lf 53332555816989) (lf 2089201)) (node (lf 55528894308389) (lf 1564861) (lf 59930162520101) (lf 3309885))) (node (node (node (lf 11074183301) (lf 10469859356) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 1679437) (lf 62129856897071)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 12470404365078690807826) (lf 2056315)) (node (node (lf 88521223397525) (lf 16913358972) (lf 88521223397525) (lf 88521223397525)) (lf 12819341499) (lf 123709890863261) (lf 3252619)) (node (lf 6641602578041397330052) (lf 811075) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 10537312389) (lf 15436636262) (lf 10537312389) (lf 10537312389)) (lf 33538661834773) (lf 51682885648454) (lf 68727731888189)) (node (lf 423355958903881742) (lf 11658900734477227884572) (lf 6376087639) (lf 3227925)) (node (lf 88859811120685952352403462) (lf 15369543813) (lf 128108608659625) (lf 3293533))) (node (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (lf 7449468943) (lf 16040730831) (lf 16175145137)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 6241869907) (lf 69827243663423)) (node (lf 15100813469) (lf 4228341815) (lf 53332690051105) (lf 3244331)) (node (lf 26940786663433) (lf 8486466157489704943750) (lf 909419) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25461f1855109bd 0xc4e18986970635 0xbea18dc2cd062d 0x1c224a9c0dd0366) (w 0x255e1c489558d82 0x256613082630281 0xe461c883970491 0x23a4adc6850e11)) (q (w 0x1554272408f88ba 0x1ac42b984ee88bb 0x257e2ad895692bb 0xc0a4b0c5230b0d) (w 0x6a411a83870396 0x1ce439f87690efe 0x258e00787370e7a 0x259634b86a10b9d))) (q (q (w 0x4c24b3c63b0e0d 0x50e0a1814b0682 0x1c244b4c6870609 0x25b634684e092d7) (w 0x134c02080d90045 0x1a6c269496f89a2 0x25ce160830492e3 0x1ac4279497581fa)) (q (w 0x25e636086e692ef 0x25ee17c821505e9 0x13da4bec0fd09c5 0xfb4278c4f10d2a) (w 0xf5c26a44f78ada 0x1a6c4c0c0e312ff 0x2616079845c9307 0x22aa3bac7fb0ee9)))) (q (q (q (w 0x261e45988b50c4a 0x1c9c4c4c731122d 0x26362ca85c29317 0x1c744c7c727129d) (w 0x264e40287c29323 0x26444a587191299 0x265e2f985b0932b 0x13d24ccc3f30ba5)) (q (w 0x1a14382499b87e6 0x13424cfc4df133b 0xfd427849a1879e 0x1d0e3a187589347) (w 0xbd23acc56f1345 0xac412449a58d2e 0x9ec13b8302934f 0x9ee1e784d884ef))) (q (q (w 0x1be24d4c2c105cd 0x26b628d89ab8c1a 0x26be35386ab1211 0x17dc4d8c6ad0d79) (w 0x1e0c3f187c89367 0xc624dac2350852 0xb4417a49b783ce 0x8a4ddc0db1373)) (q (w 0x11dc4cf49bd81b6 0xfd4011447388e6 0x267e1be831688ef 0x1e1611a87490f09) (w 0xc5a4dfc4c109a5 0xb5418b49c18d66 0x271634585a69387 0x10f24e3c54509a5))))) (q (q (q (q (w 0x10624e4c5370a86 0x9224e5c41708a2 0x23bc01149cd84b6 0xfd427a48ef90f6) (w 0x274606c84d8939f 0xbd24e9c3cf0a86 0xc4a4eac0e106f2 0xe6412449d783c2)) (q (w 0x11de1e184768733 0x27660c781910439 0x1c224edc56b1345 0x1a8c18c49dd8d8e) (w 0x1b3428c49df8d2a 0x278e359831893c3 0x1c2a3c1c7830469 0x7ac10f49e58c76))) (q (q (w 0x120c33149e78bd2 0x132c092851893d3 0xac40d6822093d7 0x27be4ad84e093db) (w 0x21544f8c6b90631 0x87a4f9c1910326 0xc1a4fac5f50576 0xd6437349f7857e)) (q (w 0x27244b749f98a4e 0x272616082e492df 0x26f24fdc19f05d1 0x149c37349bd81c6) (w 0x27fe28686a493fb 0x150c1e780df09b1 0x130c262843d0046 0x150c13d496f92de)))) (q (q (q (w 0x5de0bb85889403 0x1626245806d0835 0x13ca501c51b0dcd 0x1c3436b4a058982) (w 0x281e12182410a22 0xb8a504c6bf0dcd 0xf542da4a0b833e 0x283e34386e6941b)) (q (w 0xc0a508c32d0d79 0x154c26f4a1386fa 0x10a44c987f6942b 0xc0a50bc64b1327) (w 0x200439e4a198582 0x2876007877f1437 0x16c42da82650c69 0x97c1328220943f))) (q (q (w 0xddc1244a218c6a 0x28960cf82029447 0x288a513c51b09ad 0x286c3e2436786ce) (w 0xb8a50dc429001e 0x20043e24a238582 0x28ae34185a49453 0x16c2516c2cd05ed)) (q (w 0x234051462b8c56 0xda41bd82488147 0xdee0cf85a686d3 0x1d1a517c55b0b15) (w 0xb4406247478e92 0x28c616986a48e93 0x92206bc0d71371 0x183c46449b985a6)))))) (q (q (q (q (q (w 0x1b4c1244a339182 0x28de07c84e4946b 0x28da51cc2c1060d 0x3cc08e4a378aa6) (w 0x28f624b858a9477 0x163251fc0970149 0x1cf40074a418916 0x1dc08e473d8e7e)) (q (w 0x290e07381188e7f 0xc5a522c4490dc5 0x291e0c881ef1372 0x922524c2cd05e5) (w 0xae41da4a4b83ca 0x287650e8234949b 0x1632527c3231459 0xb5c3524a5182f2))) (q (q (w 0x1dfc11a42d78da6 0x294e34583028eff 0x10a252ac6830b45 0xd8412447c58f8a) (w 0xdd41b2824894af 0xdd630786ea86cb 0x47a52cc69d05f1 0xfc17a4a5b80da)) (q (w 0x297e13082f494bb 0xc6a530c3231491 0x3c41844a638646 0x299e343870894cb) (w 0x1cde39c8737001d 0x161a39cc38914c9 0x39c2724a6982ea 0x28d63058a3494d7)))) (q (q (q (w 0x812536c0f50239 0xb4c1a54a6f833a 0x29ce063811894e3 0xc9c45e4a7581ce) (w 0x29e6069811e94ef 0x29ee063851b09a5 0x284253ec66b0b15 0xc1a53fc5cb0d52)) (q (w 0x3e4540c4e30d1a 0x2a161ef85b49507 0x812543c5270dc5 0x28dc4664a89833e) (w 0xf0c4b74a8b920e 0x2a2a4b7c06b0322 0xf8439383f312be 0x2a361f089849517))) (q (q (w 0x2a2e1f98a8b117a 0x233a547ca0f05c9 0x2a4e5458a918e3a 0xb9254aca831211) (w 0xb0454bc0d106b2 0x25bc1fc8a949533 0x7241f08a991092 0x2a4c38e89911286)) (q (w 0x1b044fc496f9516 0x2a2e068811e93f3 0x2552549c3df09b1 0x31c26b4a958ab6) (w 0x154c44f4a9b85ca 0xb543524a9d911a 0x3e422e4a9f898a 0xf844b788a71142))))) (q (q (q (q (w 0x1af419383f314fe 0x271a22ec5cb0d52 0x183c371496f898a 0xd241a386a494ff) (w 0x185c1ab86e4868f 0x295e1b58a568693 0x2a8e0f78aa185ea 0x16ca552c6430e09)) (q (w 0x1362553c5b508b6 0xdc20d4aa98792 0x2ab626084d49557 0xb9c557c68b0b49) (w 0x7c00d81069563 0x138c34485c29567 0x2ade31d8704956b 0x2ae60098011020d))) (q (q (w 0xbd416882cd0211 0x2acc0e281c304c2 0x19641244abb9572 0x2afe2b684ee957b) (w 0x29761668a5d14c1 0x2986263856b09dd 0x404560c4c909e9 0x130427a4ac38d72)) (q (w 0x2b1e08088ee958b 0x295a564c0e7022d 0xbd2565c36f127e 0xdc41244acd818e) (w 0x16542e24acf86c6 0x1eb640287ac95a3 0xbca569c5ef0d79 0x2b5611d82cf0386)))) (q (q (q (w 0x2b5e034806b0631 0x198256cc19705f5 0x19244da4adb8906 0xdb41da4add8c8e) (w 0x2b8634485c695bf 0x173a4dec3c31379 0xa240fa4ae38b32 0x2b9635189df062e)) (q (w 0x18ec573c1d10b91 0x2bae31d8ad095d3 0x255a576c63b0b89 0x1b043824aef8ace) (w 0x2bce30786e495e3 0x253a57ac3e10bad 0x2be64838af78ace 0x72457dc0e70631))) (q (q (w 0x2bfe28d84d895fb 0x2c0635485db0d79 0x138a581c1ef0629 0xe5418a4ae195c2) (w 0x2d417a4b058d66 0xc3403381f2960f 0x159c4aa4b098512 0x273614289cc9617)) (q (w 0x2bc2586c0610ba5 0xe42da4b0f8c76 0x2c4e35082f29623 0xbda58ac6af0ba5) (w 0x1ad42eb4b178d42 0x1d1e3a3800e9633 0x13c258dc6af0b9d 0x1b043714b1d8ad6))))))) (q (q (q (q (q (q (w 0x2c860f88318963f 0x2c8e4a482a3104d 0xbda1ccc39b0731 0x6f417b4b25832e) (w 0x2ca61468314964f 0xb3418d82890631 0x1a4436782491657 0x2cbe31d8672965b)) (q (w 0x1062581c6b71605 0x297c17b4b3187ee 0x7241be831294bf 0x2cd634a84d29667) (w 0x2b6259bc63b0ce1 0xec0a54ad9869a 0x2cee2ca85c69673 0xc6a59ec6bf0df1))) (q (q (w 0x70a59fc3950d66 0x2d0617b84d507aa 0x42608580190211 0x134a085c0670629) (w 0xf442d84b438a76 0x16642e64b458c4e 0x2d263608706968f 0x1eba5a5c3e10825)) (q (w 0x70a514c4291452 0x23a5a6c03b04c6 0x644584408f807a 0x2d360c78b4c9613) (w 0x1b5a16cc19305b1 0x181c33146d78c16 0x196e303865a8cc7 0x197a1ffc3c307fd)))) (q (q (q (w 0x181c32e465f8c0e 0x166e1e3859a8cbb 0x7da0f9c19103e5 0x6440fa41f78322) (w 0x1986303866083eb 0x18d2319c6050c65 0x181431846358c0a 0x18de30286368c63)) (q (w 0x6fa0e1c18f0385 0x63c0e241bf831e 0x71e0c781c6838b 0x27a20e0c18f0381) (w 0x1ab453149e98c0e 0x2d3e35586bc94c7 0x273259fc31f167d 0x181c56d49cd831e))) (q (q (w 0x188e2fe862295b7 0x187a310c5fd0c41 0x6240ec461f8bfa 0x77e0c481de83b3) (w 0x7720edc18903b5 0x62c16541dd8312 0x12fe1de84be8597 0xf9a1f4c3bb07d1)) (q (w 0xeec1f543e78776 0x69e0c381a687d7 0xf32326c5ff0c99 0x17fc32743cd8772) (w 0x192e2ff864a8c9f 0x6a22cbc6010b2d 0x61c0d541a9830e 0x279e03e89e68357))))) (q (q (q (q (w 0x29724f6c32b13d9 0xca44d94a5d8646 0x291e35b8a469367 0x2b52510c6051441) (w 0x1a545724ad5848a 0x11ce2b1847295cb 0x2b725a8c52714d1 0x61c4b14add8bfe)) (q (w 0x1d163a2800e92c7 0x3a39dc73b001d 0x1dec11a400f8e82 0x1dee3be82348e83) (w 0xb2a11ac7810469 0x1e5c165477d8f2a 0xb2e3c982ca8f03 0x10a23c9c7c10851))) (q (q (w 0x1f1c21447958f86 0x1f063e484288f2f 0x12fa214c7cb0851 0x1f6425f47c38fae) (w 0x12fe3ea84be8f8f 0x165a3e4c7e70b2d 0x1f942cb47cb8fd6 0x165e3f485968fab)) (q (w 0x1eda3a9c8030ea5 0x200c3fa47b79006 0x1d0640187408faf 0x1e4a165c8030595) (w 0x200c25f47939006 0x1f6640287ee897f 0x1dea39dc8050e75 0x20143ca477b900a)))) (q (q (q (w 0x1f5640287d48f2b 0x1daa3afc8010ebd 0x20043b9476b9002 0x1ebe40087ae8ee7) (w 0x1df23ddc8010f75 0x20043e4477d9002 0x1ec63fd87b08f93 0x1e323a8c7fb0ea1)) (q (w 0x1fec007478d8ff6 0x8d63fd8234801f 0x1d3a3cbc7fb0f2d 0x1f8c3b2474f8fc6) (w 0x1ece3f187b28ecb 0x1f7a3dec7e30f79 0x1f8c3a247df8fc6 0x1f063f187c08e8b))) (q (q (w 0x1dba3adc7a90eb5 0x1ea43b3476f8f52 0x1de63d487788ecf 0x1e423d0c7a90f41) (w 0x239c01147918f52 0x10ce21980228f53 0x8a1e2c3c50045 0x216401143c18782)) (q (w 0x1f9647280228fc7 0x8a1dbc3b70045 0xf1c01143c38786 0x10b62168022878f) (w 0x8a21cc4390045 0x236c01147e79116 0x1fae47980228fd3 0x8a3f7c8f70045)))))) (q (q (q (q (q (w 0x234c01147f591d6 0x200645d80228ff7 0x8a401c8df0045 0x2294011480591ae) (w 0x204e409802290b3 0x10f2011c8350045 0x217421e40218042 0x5e00b843c906b)) (q (w 0x20d200ec01d0879 0x21d43d4443d90ea 0x166e0ca859a8f53 0x1f923f1c1850fc5) (w 0x216c1db47e590e6 0xf1e0ca83c6876f 0x165a3e5c18d0f95 0x6343ea4597831a))) (q (q (w 0x1f260c687c88fab 0x1fa23f3c84d0fcd 0x21fc3f547e990d2 0x1fbe44187ee8fd7) (w 0x1fea3fac8790fe9 0x215440047fb90c2 0x200e43688029003 0x2162402c8651009)) (q (w 0x202c409483590a2 0x8e41580229017 0xb9a409ca470625 0x67c55848598d16) (w 0x222e0cf85a890bb 0x22960cf89c505c5 0x22ee16282c31439 0x234e17482e5033a)))) (q (q (q (w 0x12c42f583d50835 0x7401088ee91af 0x174a46dc93b002e 0x23960f488df8d6e) (w 0x279c10e825b038d 0x2702473c1eb0bd2 0x17d420c48eb8732 0x11244da48f38962)) (q (w 0x16942d385fd04a6 0x22cc31d88ac91ef 0x291e0d982f6938b 0x2ac64ef81e70789) (w 0x8225a9c1e90b9d 0x135a5aac2a300ee 0x1a1c5054b578792 0x39c27a4b5995e6))) (q (q (w 0xa1414780a096b7 0x2d7e01f82f296bb 0xf3256acad5059e 0x168c3c981a10f56) (w 0x1a0c3714b618b4a 0x12442c64b638b4a 0x7340e98a1c96cb 0x65c0e4820296cf)) (q (w 0x2da61668a49062a 0x2b561678ad505e9 0xab615982ad0491 0x2d34104806d014d) (w 0x1cf25b5c1f9032e 0xdf41da4b6d81d6 0x18ec0e885c496df 0xfcc2eb4b718b2a))))) (q (q (q (q (w 0x80c0cd878296e7 0x2dd61c383010702 0x10a24eec54d13b9 0x10a25bbc48d0922) (w 0x162c33a85570c22 0x1d145ba89dd16ee 0x1d403880eb0e8e 0x1c125bac11f0232)) (q (w 0x1a7437c4b798d8e 0x22c04682f90c66 0x19ba5bdc14b169a 0x1a6c27a4b7d8c22) (w 0x2e060ff830896ff 0x15345bc4b838236 0x1e125bcc66b16ee 0x19ac5bb87070d92))) (q (q (w 0x33c08f4b8593ba 0x2e260e88ad0970f 0x26b62c689ad0ce9 0x147c5c5c54f0b0d) (w 0x4741808206971b 0x2e460758a1a971f 0x2e4e1c480f112d5 0x7ec2d2859316e5)) (q (w 0x1ad431c86690392 0x19cc381858a96e7 0x17f42ff8670972b 0x6240c38202972f) (w 0x20440bd88309733 0x1ae418f8b689737 0x1f043f8862296d3 0x1d40388746973b)))) (q (q (q (w 0xb1c0758304973f 0x73c0e587850e8e 0x82410381a10336 0x2e8e16483049743) (w 0x2e7c5d04ba581d6 0x11d42144b9f974a 0x2e9e2a685869743 0x2bf61018afd0231)) (q (w 0x236a5d4c31f1491 0x1a341824bab8ae2 0x2ebe3098670975b 0x135c5bd8269011d) (w 0x151407086f90296 0x52c5a682f89763 0x2dea5d9c54501c2 0x205441b854501c2))) (q (q (w 0x2ecc34e8bb096f7 0x2ece00787609763 0x2e9401780d501ea 0x2e3c08f811d0412) (w 0x2ede07084d2976b 0x1e125dcc4c10a8a 0xe1c1c08703175e 0x12342a68429173e)) (q (w 0x146c2c68b650b0e 0x20ec5ba80c709a6 0x2ebe2608bb91092 0x2ddc5d3c51f174d) (w 0x1d45ba80c90e8e 0x2e2c5bb4b7580e2 0x32426987470a36 0x13040788119018e)))))))) (q (q (q (q (q (q (q (w 0x2e3c5dcc07100ea 0xfd406d83c09777 0x13bc26984d11306 0x220c34886ef0a92) (w 0x2eec5ca89ad0b16 0x161a377cbaf0982 0x156c08c8161026a 0x3c408e413581e2)) (q (w 0x1d1a5dccbb91307 0x80c10481cf00ea 0x10a45cf8b9d04ae 0x162c28f852508ea) (w 0x2ee433a86730b1a 0x2ebc36c86ef174a 0x66c1e685a88ddf 0x1cdc3c187ab0c26))) (q (q (w 0xe1408c80c90e8a 0xe2449380f106fe 0x12445c7807500e2 0x2e7c5c68b76973b) (w 0x4d65ce8135124e 0x2b5452482ad16d5 0x21044158b8d863e 0x2e760fc88071062)) (q (w 0x13445d7c3c90b51 0x1e1428d86130336 0x156c1c583830b0e 0x233c5dccba716ee) (w 0x13041be8b691182 0x29241d18b6a9777 0xf325b4c31f16d2 0x2dae2d185a50342)))) (q (q (q (w 0x2dac4348b8d1181 0x1afc34186f90c0a 0x1c2c384851b0cce 0x122c0fc855b0b0e) (w 0x199c5154b8d8922 0x29243858709032e 0x204440c831f0ab6 0x2e9c3e287af171a)) (q (w 0x2e36248848d092e 0x2e344138b69119d 0x122c24b8b9d1776 0x7e433284c11762) (w 0x13ba5b4c16f0dde 0x31c57e4b8d87e6 0xc7c52482f5032e 0x1a742ad88cf15fb))) (q (q (w 0x2e764d6858b0d22 0x2bf635c82cd15f9 0x1c24333868316d5 0x1f145dc87af0e16) (w 0x233c5cd8ba70ab6 0x12342488b691182 0x2e643778b9d092e 0x5bc57e84c1172e)) (q (w 0x32408c46ef8e32 0x7442e34b6981d6 0x2d6e5ad81189737 0x18ec27783f311b9) (w 0x162c33986910a92 0x156c3854b9d935a 0x2e743338bb18712 0x1c6447a4b9d8982))))) (q (q (q (q (w 0x168c57e88b9173a 0x2e761dc83bf11b2 0x2ee606d80e3076d 0x1bba4e7c0e7139d) (w 0x2e7a377c16f173a 0x2e9c5ba8429171e 0x125c246849116f6 0x2e5c5cc866503f2)) (q (w 0x10a25bac8fb11a2 0x112c23a84fd173e 0x162c33a8673172a 0x2dee5cb8b990b1a) (w 0x20540bd8135106d 0x24245bd849716ea 0x23445cb8b9902de 0x106a09ac71911f6))) (q (q (w 0x1be42fc848b099e 0xc6434886b7135a 0x4640e4806d01ce 0x31c101820904ca) (w 0xbd40cb803f0386 0x5bc33281f91492 0x1bbc09a88bd059a 0x2dd61f88412935b)) (q (w 0x4d445e831f1359 0xfb44ae41358dde 0x25762a089a08ddf 0x13bc05b80e308ed) (w 0x14d42b8851909a6 0x21ec377895d11b6 0x26b635886cb0982 0x1d125bdc0e309a5)))) (q (q (q (w 0x18ec2e14b8f8192 0x4d25cec595172b 0x1a1c181413586de 0xc1c0888204973f) (w 0x2eee0c4818b030e 0x1fba5dec1cf060d 0x2efe4a18017003a 0x2f06044807f014d)) (q (w 0x5c5e1c4a1014d 0x1c225e2c08900fe 0x3bc08e4bc78706 0x17fc3374bc980e2) (w 0x16944334bcb8bfa 0x29a5e6c187031a 0x3d45b64bcf969a 0x46a5e8c30716db))) (q (q (w 0x2f4417f82c901aa 0xbfe3af82050342 0x2f343c283831709 0xa6c517866d16f2) (w 0x65c5244bd1853e 0x247447b8bd3863e 0x8cc2138601118a 0xa6c5e8842510de)) (q (w 0x22e45e985a697a3 0x2f441dc83bf11b2 0x1c1419e878497a3 0x162c3358b79170a) (w 0x289e0638a2696f3 0x268a5c2c3f31079 0x38c08c83c101ce 0x134c26880c701b6)))))) (q (q (q (q (q (w 0x146c2a487191106 0x2f4e260858d0b16 0x1b2c2cd82d10d49 0xfd4499892b020a) (w 0x130427784f307e6 0x2e065c0811c97ab 0x2f5e17e8b8917a9 0x2f5e5eb8719124d)) (q (w 0x134c1f980c716b5 0x1c644938b891266 0x2f5c2a485870a36 0x2e244994b5b8982) (w 0x2d6c35886b5124e 0x13ca5adcbd30cd6 0x146c2a484d314ea 0x29d6260858d0b16))) (q (q (w 0x2ec25bcc55b16f1 0x29f65e8855b14fa 0x36c5c4c1030fdd 0xbcc17a84f3007e) (w 0x233c35c82cd063e 0x2eba5e8c7190982 0xc7c17984d1032e 0x1c6449388cf059a)) (q (w 0x2f442a485870a36 0x29f42608bd30cda 0xc1253eca7d16b6 0x1c644844b5b81e2) (w 0x234447f8b79175f 0xa6c0b78a7d10be 0x4d61b78135053e 0x23c453ec60f0b45)))) (q (q (q (w 0x2de61dc83bf11b2 0x17f430186e51279 0x2f4e3608af297a3 0x1d045ebc79906b9) (w 0x1e145bb4bd98672 0x1b8c2c686c30672 0xe5439a43398dd6 0xe543884bdb876a)) (q (w 0x19cc23a858a97bb 0x2f7e5cb8b770852 0x2d8634186c316c1 0x24c25f0c59503bd) (w 0x2f8e1f083f3131a 0x253c4668b711261 0x2f9635886b90d6a 0x39c2c38a7b0231))) (q (q (w 0x2f8c27784f50a92 0x5bc5f28a750cd6 0x2f6253dc4c1124a 0x2f6637586e30c06) (w 0x134c06380f11705 0x180c3714b838982 0x193a19cc33917cf 0x1fdc5b58595145e)) (q (w 0x11d43c987950f56 0xa6c2c5866f0bfe 0x13045db4be98c1e 0x1a9438684ee97d7) (w 0x21245c286b9059a 0x164c2ca8beb1062 0x2bcc19a8b6b12aa 0x1e4c5b087850f56))))) (q (q (q (q (w 0xa7c14d84c116ee 0x20fa386c48d0c1e 0x2de43868bed97d6 0x2fa42be860f179a) (w 0x146c293851d0a46 0x29ec3078bcd0672 0x5bc5bc829b053e 0x2fac5b9883c8e1b)) (q (w 0xb1c19a85950606 0x1eac3c18af316d6 0x11d43c987c116c2 0x148c2c5866f0bfe) (w 0xce428d85270a3a 0xa6c14f860f179a 0x2bcc19a8b8296e7 0xa6c5bb8b610f0a))) (q (q (w 0x2fb4246860f053e 0x1474293870d16e6 0x5bc19c851b0a46 0xa6c5bc860f179a) (w 0x1632386ca7b053e 0x20ea5b9c3390cda 0x146c29384d301c2 0x219c0b78b731707)) (q (w 0xa6c14f8a7b0e1a 0x1c36260813516f2 0x16542e381fd0b49 0x39c4988667023a) (w 0x13cc1f083f317c6 0x1faa53dcbe509de 0x36c0718119139e 0x161c28d84d3018e)))) (q (q (q (w 0x5bc53a8a7b0a92 0x273e260892517ca 0x8242d480750799 0x1e1419a895494eb) (w 0x8b41ae4a7b8c9e 0x165453a819b14f6 0x1e843d587f716d6 0x15f45ef87930f2a)) (q (w 0x1b8c28e85270b02 0x12342488b6115e6 0x2e6430786750ce2 0xdfc5d247a1972e) (w 0x1d403887850e8e 0x23042a78bb517be 0x2e6416d836d15fa 0x16342488587172e))) (q (q (w 0x153c5ef4a7b9076 0xe141844b618f0a 0x2bf446080f10396 0x21a448f826b06ca) (w 0x1b9a53dc83b14f6 0x2f7e1a98bb58d8a 0x161c5cb8b9916c1 0x2f7c2c686170922)) (q (w 0x6ac3a2876c96c3 0x80c103807500e2 0x2da65cc8b690396 0x17e403683d70835) (w 0x40c1f9811d0fd2 0x13cc27780e70202 0x29ea5f1c4c10d72 0x2e640b7833916c2))))))) (q (q (q (q (q (q (w 0x1c4219cc2db0f42 0x249c1c88b618d62 0x1b8c31c86bf0d82 0x21a412586170ce2) (w 0x2da419c4be5923e 0x2f8c4608be514f6 0x161c2c685490916 0x1e840b7866503f2)) (q (w 0x4d45bc870d139e 0x273c3d08b8305b6 0x2de416d84c10e1a 0x5d45ec4339826a) (w 0x1a8c269470d96e6 0x52c5a682f9139f 0x20dc070836d02f6 0x2054386851b0a4e))) (q (q (w 0xb6c151829b053e 0x23ec307885f03f2 0xce447d89070f42 0x4d609a82db16f2) (w 0x171219cc0c709a9 0x2b1a0e6c63f039a 0x9cc383470d8206 0x9cc38547a184de)) (q (w 0x8bc1534a7b84de 0x3bc50d4ac78452 0x2da6063811e9437 0x1c408e80550409) (w 0x18843ec878896e7 0x94c2228b83854e 0x1e4c3f6862097c7 0x2fa603a820497cb)))) (q (q (q (w 0x94c5f2c5fd17c9 0x9b45cf87a097db 0x192c3824b9f84de 0x2fc6341859517df) (w 0x2fce15387410f0d 0x1f325fac0310b51 0x2fe624d8bf78f26 0x2daa5fdc93511d2)) (q (w 0x1f3c3d68795077e 0x1e445634bfd8936 0x2b1e24d8bfd0fa6 0x18825c6c6b51719) (w 0x153c5634bfd84a6 0x126c3e787d917fa 0xb345ea47d988d2 0x47c06382f90d2e))) (q (q (w 0x16a42ca81970402 0x1f6422084450b46 0x1f661b785490ab6 0xfd41f680210781) (w 0x134c26a84f10a6a 0x2154260898112ba 0x1d1c3da4ac7918e 0x2f561dc8031079a)) (q (w 0x2ffe166831f05e9 0x39c5ff80f1158d 0x1dc08f811d018e 0x161c2a4836f0fb2) (w 0x7fc18347d98b1a 0xc408f4ac7823a 0x5bc09a87d89803 0x300e30085a48fb3))))) (q (q (q (q (w 0x1df619d877d0efd 0x1faa602c64b0e0d 0x253a603c1030202 0x251c2ad8c098e3e) (w 0x4d40b785870fb2 0x9bc13683088fb3 0x2f9e2fe8be69817 0x303632585950d1d)) (q (w 0x303e0c481870409 0x23a4608c71f11e9 0x2f9c2a78bf89827 0x30562c68c1308d2) (w 0x18642208a550dc5 0x5bc2c68c15182f 0x30662cf868e982b 0x169a5d9cbb301a9))) (q (q (w 0x1ddc0d0820517c2 0x2f8660787c11436 0x306e47a8b3f1171 0x3c40778bd517c2) (w 0x303c07380ab0a9e 0x1dc14c811f023a 0x11a42ad8c17182a 0x2f9c09a816f0b1a)) (q (w 0x5bc2c347d98fb2 0x171a3ecc7d917c3 0x9b45684c1580ae 0x16542d24c1d84e6) (w 0x27cc56582fa983f 0x11d42e14c21863e 0x1ed41e64c2388de 0x300603a8c00984b)))) (q (q (q (w 0x47c08e80ab0e8d 0x211a613c2010342 0x2ffa614c36f06da 0x15460a4c2b86de) (w 0x1a2c5f185a4982b 0x4745638c0b0402 0x30be22083cc985b 0x2f32618c44517f9)) (q (w 0x168a115c22b17c6 0x48c0b14c338b2a 0x2fd60d08bf4986b 0x1fcc39b8c2717d1) (w 0xdbc5244be98fda 0x30e649e8c37863e 0x47c07380c71841 0x11b404a4c21823a))) (q (q (w 0xa9c113838d02ca 0x1d5e3d287570f16 0x1e9c15382270719 0x2543a987430f0e) (w 0x2b40b0815f08da 0x46403a87570e7a 0x23220b0cbc9023a 0x1d0e466846d8e52)) (q (w 0x1694113844b17c9 0x112c2d4422791ee 0x3242974753888e 0x1f143cb873d0fba) (w 0x23c439488e88eaf 0x13fc05784be8f4b 0x2f2618f831a91ef 0xc525c1c2531705)))))) (q (q (q (q (q (w 0x1eb41e64c3b863e 0x1df42358c0c987b 0x1f5c47b87090e0a 0x47c3c386c90156) (w 0x30e41538bf3023a 0xb6c0cb824d0402 0x1eb46174c0d94f6 0x1c14235864b0fee)) (q (w 0x16942d486831802 0x2f8c1158c0d183e 0x2caa3d6c58b14f6 0x39c35c8c21063e) (w 0x89a606c077023a 0xdf44ee87090d06 0x65c10281c9063a 0x47460780e7181a))) (q (q (w 0x162c3d68077091e 0xb342ad8a7b02de 0x1e943ec87430d72 0x3ac39d4227826a) (w 0x4743c487ad81ea 0x93410081a1054e 0x2e445634a7b830e 0x16a434586011802)) (q (w 0x1d4c5f68bcd0b4a 0xbfc1844b9196e6 0xa9c3c581fb0402 0xa9c3c487ad049a) (w 0x1fda17fc24d0342 0xf323d6c64b187a 0x108c29787dd0f62 0x7fc08d8bf50f5a)))) (q (q (q (w 0xc0410247ad860e 0x1c2438287ad0222 0x16942d4868b0d06 0xbfc3a98b83183e) (w 0x2e7c0ba81791776 0x1fe4235864a85ff 0x1a0c600873d0e0a 0x16942d48b7301d6)) (q (w 0x8ac53d8c2d183e 0x2daa115cb9f17c6 0x1ed43ff8c3117e2 0x110c0fd8c2717d2) (w 0x2e4418089dc8f5b 0x3d407587ad040a 0x1dc247811d181e 0x156c17f858b0456))) (q (q (w 0xb6c3d28227173e 0x1fca113c7d9026a 0x8ae2fe8bfd0f0a 0xbfe30185ff0e09) (w 0x1eb638c87291291 0x1eb63d68c09128d 0x46453dc0c7137d 0xb245ea85a696d7)) (q (w 0x2dcc56381190d16 0x1eb25c1c0f10ea6 0x2202113c135044e 0xfcc2e64b918e32) (w 0x2eee32885e1173f 0x135a5f1c5951829 0x12d420a4be98982 0x23dc058811a97db))))) (q (q (q (q (w 0x1b942cf868f097e 0x1e1c5f9833b066a 0x15fc153895505fe 0x1b043d0851d02f2) (w 0x123c5f740b1849a 0x21c153809f0afa 0x1d843eb87510f1a 0x3540288be30eba)) (q (w 0x47408f80ab1766 0x93410081a10162 0x1b043d085270a46 0x155c1c189548163) (w 0x77c3b887950ef6 0x169c2fe82530b2a 0x2ac5d98c0117ea 0x1e84102811d023e))) (q (q (w 0x16a219dcb730d82 0x1eac15383cd0c36 0x11ac38247d78f0e 0x300a47bc5570b16) (w 0x93c3724bef8bfa 0xc046024bf18c36 0x81408e833b03a2 0x1e1c3fb82a700ee)) (q (w 0x5bc47b87930f2a 0x148c16d80b117de 0x2fc43d085270a3a 0x2fac41940b18d82) (w 0x13040708b568677 0x61c0c688290b4e 0x250459f88c496af 0x2fd604f848f0f26)))) (q (q (q (w 0x1b9236dc6db1831 0xf3436d8bfd94aa 0xa9c11682cb06ba 0x1e343cd808717ea) (w 0x14425f87b10ea2 0x1d743b0875f01ea 0x39c05580d51766 0xb6c0b7811d023e)) (q (w 0x2d5c058851d0a46 0x93428d85270676 0xf02043c1a10402 0x9c461a40d58086) (w 0x1f5c2ac822d04de 0x1d1c39b87630852 0x2fbc5ab80e9001e 0xa9c3b9878a8597))) (q (q (w 0x9b42ca825303be 0x300410285a70b52 0x27a153c2cb00ea 0x1dc43ca848f0126) (w 0x30042d3859503be 0x47c0558bb3005a 0xa9c03b8299040a 0xb65f78b5705b6)) (q (w 0x1e4c2ac81610b15 0x1dc03a8bef0fae 0x9c40ae4093823a 0x2b4049816184de) (w 0x47408c80751766 0xb6c0b78b73005a 0x2d5c5c1402d96ae 0x2fc2049c51b0a4e))))))))) (q (q (q (q (q (q (q (q (w 0x24a056c61b1456 0x2c4043802d02de 0x1474293833b16ae 0x1f6428d82270a46) (w 0x2fac41d402d826a 0x146c0168527010f 0x2c60f7831c8127 0xbe2113c0f116d5)) (q (w 0x1c45364271818e 0x24c39489248533 0x24e09a802d1242 0x40c08089810fd1) (w 0xbc10242a78982 0x2cfc2ad89268597 0xa9e46082a70b0e 0x94412781590279))) (q (q (w 0x7fc5d98bf30612 0xb1c164807500ee 0x302c563811d0232 0xb6c14c858701e2) (w 0xa9c46c8867123a 0x8400e87e8827b 0x5bc09e4159802e 0xb601681350126)) (q (w 0x24e0d080750411 0x20c209ec1fd060d 0x31c592425197d6 0x39c0e481190406) (w 0xc7c1668bc9062a 0x2a545f58848854f 0x1ae4153837d072a 0x94628d852704a2)))) (q (q (q (w 0x1d0c153c6b91791 0x123e07187ea8677 0xcee19d80e716d5 0x12fe1b7887f1595) (w 0x146c19d839315fa 0x156c384433b84a2 0x94419d87428db7 0x1752128c02d026a)) (q (w 0x255219dc6b10ca2 0x3c408c47438a92 0x146c11382508ea3 0x130407084d6844f) (w 0x89e0b7822684a3 0x3523aec37d0e11 0x152427840d5831e 0x1ae4502475f81ce))) (q (q (w 0x1f3c60887948ec3 0x1e2e03b849b17f6 0x3a40788c1b1435 0x153c3c5811d01ce) (w 0x2e645f38c170ab6 0x16342c384690126 0x17f430085a28f17 0x1e6e36487068f1b)) (q (w 0x1eb23d8c0f1060d 0x4d42c3878b0ab6 0x151a016c227005a 0xb2113c4d508b2) (w 0x841e1402d82de 0x1f5e2ad85868f17 0x187a043c0870a4e 0x11143ecc7c10fe2))))) (q (q (q (q (w 0x25e4371854d04b2 0x21c28d858d0b0e 0x236448e86c111ee 0x21e490871f124e) (w 0x24823f8c7ff0c95 0x21e04389250e52 0x21a50dc7bb0f89 0xb609a802d02de)) (q (w 0x21e32a81ef0b9d 0x8400b801d0ff5 0x1c7c4814a6d9202 0x2ffc4af88bc952b) (w 0x149c41b836d01c2 0x24243eb8a951212 0x2b1e0168135152a 0x240c5638729120d))) (q (q (w 0xb60b7802d026a 0x194427c869f0b99 0x1b8a09ac5e107e6 0x1a643884ac78c32) (w 0xcec09a85cd1612 0x4d61f986b50ca2 0xcee35c870d09e5 0xb4406d8a5f1681)) (q (w 0x40c27a4acb9302 0x104a57ec6b907ea 0x236c2548b09879e 0x13bc27a857100ba) (w 0xfd426086b10dde 0x2d0636786f8964b 0x2ffa5abc5950b4d 0x236a5b5c36d01c2)))) (q (q (q (w 0x178409a4b738a82 0x2e0e2608b8c826b 0x2525c6c6390e09 0xf84278475b8eb6) (w 0x17841f9841897e3 0x147c2928bf897eb 0x300e2ad894e9803 0x13cc27780690209)) (q (w 0x302628d8586980b 0x161a606c01d01a9 0x15343e04c118a4e 0x15343e24c198aae) (w 0x845df4c1b8aae 0x15242c54bbf9286 0x309e249858c9843 0xabe15a82af0491))) (q (q (w 0xad60c9818f05e5 0x8a616c36d1055 0x1e2a618c0e101c6 0x24923c5c3ed07ea) (w 0x743fa4c3592ae 0x260261cc9370042 0x1b0c3714c3d8982 0x310603d8418987f)) (q (w 0x7ca618c0db1861 0x310e2e985cd051a 0x10422cdc6090b35 0x1ce2622c4190072) (w 0x36c26a4c4783a2 0x2d7e5af82f49893 0xf0a625c1d10405 0x13041fa84011892)))))) (q (q (q (q (q (w 0x1742094c4d987a 0x313400f8104989f 0x130450284ef00d2 0x2bf456587f498a3) (w 0x30f426088c910f2 0x2bf456587ee98a7 0x30f426088cf1106 0x315e28686d698ab)) (q (w 0x100462684d1048a 0x9142194c598982 0x13bc28885770dae 0x2bf43528c591586) (w 0x316661e84c1059a 0x169456881fb0ce1 0x1b042ad870498b7 0x230c4668c5d8c76))) (q (q (w 0x15ec6298c5518b2 0xf12629c59b03f2 0x2b5436b4c558992 0x182c503851114ae) (w 0x1c9c3978c52940f 0xcb435e85e50e3a 0x1ec256ac02d0d56 0x13bc50386a5057e)) (q (w 0x220c4998c4d03a2 0x281e260859b03f2 0x311c2a489571261 0x1c9c50382fd18a2) (w 0xcb435e85e50e3a 0x281e0168ad50d56 0xbd256ac3c916ad 0x26c2623c0e106ca)))) (q (q (q (w 0x1cbc01649b18646 0x2dac5438836989b 0x316a543c6c10c1e 0x2422628c5950c76) (w 0x3134481871d150e 0x2a1e0168a0711f6 0x2a1c629c727120d 0x2cd2543ca07005a)) (q (w 0x149c41b86bd01c2 0x1b0430786e30a36 0x23f4016832d0bca 0x240c54388bd16e2) (w 0x242450388fb189a 0x314c503802d0e3a 0xc1a503c02d140e 0xbe2543c1890316))) (q (q (w 0x308c2c54b3581c2 0x308e02c83e896e3 0x2db4626c1d7060d 0x31663c1877f0e8a) (w 0x316e23584670b85 0xefc2d14b7196e2 0xafc3474c5f8772 0x318e2ac858a98c3)) (q (w 0x13ba632c1e10629 0x95c0d34c678ae2 0x2eee3588bba98d3 0x1a0c38886390b89) (w 0x1b9a635c6e70d7e 0x2f40984c6d8d0a 0x31c62aa858698df 0x70a30fc7ed0c3d))))) (q (q (q (q (w 0x18c04b4c7387aa 0x31d63078670812f 0x136263bc54909bd 0x1adc5904c798a76) (w 0x31ee28d89789643 0x2c3263ec60f17f9 0x156c5a84b0d80be 0x32064ef84f498ff)) (q (w 0x70a641c4970b19 0x31ca642c0430b5a 0x122c20a4c7387ae 0xbdc52f81c2990f) (w 0x322e26184d69913 0x2c7a1b8c3710769 0x11742e74c8d8c1e 0x15542c5445d8b9a))) (q (q (w 0x2ca61488b28991f 0x1f9a648cc7309b1 0x298a649c0e301b6 0x325616686ad0216) (w 0x11e264bc06703e9 0x165453e447388e6 0x3266031810688f3 0x134264dc5e50d79)) (q (w 0xf542684c9d8982 0x328664882f6993f 0x328e524838f1399 0x161a652c1031589) (w 0x13da653c51d0a96 0x14e400e849d189e 0x32a61fa8533099e 0x15b424e83b10b21)))) (q (q (q (w 0x6240c583029957 0xef41dd897c995b 0x23d436088f0995f 0x1a92658c7210e56) (w 0x1042694cb38b32 0x5d42c64cb589a2 0xbd416880d4996f 0x34408c4cb985f6)) (q (w 0x234265ec1751977 0x159c2734cbf995e 0x33060b88a3c89cf 0x1a3a661c55514d1) (w 0x32c61df83bd1962 0x134405b804101c9 0x3316287851509a6 0x37c663c3d709b1))) (q (q (w 0xedc06f84d29993 0x33142878515024a 0x2ee42694cc585b6 0x3314451850f0a2a) (w 0x33164be88d08a2b 0x1732665c60f18bd 0x1abc32b8ccd87de 0x33462d388d8999f)) (q (w 0x334e1de83bb1429 0x33562b6849d0b21 0x139a66bc6b5173d 0x139e07e83bd0776) (w 0x33661de83bb09c5 0xeda66dc20b0b9d 0x4ba66ec021002e 0x2d5a097c34106da))))))) (q (q (q (q (q (q (w 0x1ad427a4cdf833e 0xefc1dc837a99c3 0x338e13281be86f7 0x2e6a4cdc6b51335) (w 0xbea672c3bf0776 0x2372673c1b50656 0xf6467285b50bba 0x281a674c8891172)) (q (w 0x1cac46a8ce912fa 0x1a841688889076e 0xeec17d82f90656 0x33a61b788b9077a) (w 0x65c1df83b90b4d 0xf5426a4ceb91b2 0xfcc2ee8c4299db 0x339446e85990d6a))) (q (q (w 0x339c4448caf11a2 0x22e41b78ce919d6 0x33a663984d499cf 0x6ec0da83b70186) (w 0x332c4744ceb837a 0x33ac6684cef8e66 0x33461df83b9032e 0x23541f984b11889)) (q (w 0x234450388dd0bc2 0x2de44be8ce511d2 0x4bc17d832b1112 0x33ae1de83bb076e) (w 0xaec19585f50431 0x23a444481c919e3 0xeec5bc8ce51676 0x266c46e4cf391b2)))) (q (q (q (w 0x2f465f8cf319eb 0xbe2061cceb0186 0x33b435184c9025e 0x14546738cd10186) (w 0x2ee445c8cbf1172 0x2e740738cf48187 0x235447a81750232 0x1b6439587190f4a)) (q (w 0x234426088d90776 0x27241ac88f1195e 0x151437c412f81a2 0x2de43608c128a2b) (w 0x1afc28a8c1391e2 0x23641dc85a30c1a 0x33461de83bf0d1e 0x20cc66883731825))) (q (q (w 0xefc1de868f025e 0x30c45188b90582 0xef435f868e825f 0x2e5446e4c13877e) (w 0x5d408c80e71336 0x34439587a511aa 0x13041df83bb1066 0x234438c88f50db2)) (q (w 0x37c1db4b95995e 0x15142698cd1816e 0x32bc46884c1172a 0x339e2608cec972b) (w 0x334665788d119a2 0x23c46688a971065 0x228c160812f172a 0x2832061c8b90186))))) (q (q (q (q (w 0xf542dc412f8b32 0x13cc24084f4972b 0x33ae35584f299a3 0x26fa679c2c116b5) (w 0x116426a4cf58a8a 0x89c269445989a6 0x23746728888844f 0x33de31c85c299cb)) (q (w 0x136267cc38919e5 0x13042774cfb8a72 0x13bc03484f299fb 0x3406289813099ff) (w 0x13c2681c45b0c65 0x130467f43fb87f6 0xcbc5a74d058d56 0x1b7636e85a29a0f))) (q (q (w 0x13c423e84c70039 0x1aac20c89cb09ea 0x13d24e5c05f00ce 0x18bc0df4d0980ce) (w 0xef41dd84de8c5f 0x34361ea85b09a17 0x74377855b11e9 0x134c28d850f0b0e)) (q (w 0x343e26088e308b2 0x23d2688c4c112b9 0x106a689c71f12be 0x343c4684d15893e) (w 0x5bc08c8caf018e 0x122c2c14d0f81e2 0x346615f86a49a2f 0x343e45c8d0f0185)))) (q (q (q (w 0x139e38b84e711e9 0x1c5e348869b19fd 0x346e687872b11a9 0x236268ec53d09a5) (w 0x13042878c9f19de 0x23c400c81090256 0x30c68788d51a36 0x276e4ed8cbe99df)) (q (w 0x235400c8cef0256 0x32fe45c80c31a1e 0x33e429f8beb1145 0x1d6427b88f5003a) (w 0x238c4ed8caf11a2 0x228c67c88f48a7f 0x42429e8beb0e42 0x343c46a8cbf0a7e))) (q (q (w 0x1362061c0c31172 0x1314269453f87aa 0x276e260899a8eb3 0x337265fcb8311b9) (w 0x339266ec8e3003a 0x18d2672c5dd0be6 0x13146764cef84d2 0x346e2cc85b49a1f)) (q (w 0x33142608ca909a1 0xef447183bb1772 0x1a7c6728a1e9953 0x13646768c790a72) (w 0x22e447183d51952 0x139c4784cc58e66 0x23a426088d11996 0x332c47844e791b2)))))) (q (q (q (q (q (w 0x236447484e71686 0x27862b589e089cf 0x2e0c47a8b9d11b9 0x278400e856d0dde) (w 0x32bc66588d111e2 0x32a41e784cf099a 0x238c1dd84e71772 0x331446c88b90186)) (q (w 0x32c2061c73311d2 0x30c45188b90582 0xd3460986f88187 0x1752273c2c11392) (w 0x18d24f0c6b507e6 0x131c67f4c1384ce 0x32c62f386bc9953 0x18ec1df83bb0b85))) (q (q (w 0x332e66988d4998b 0x174a669c5551a15 0xfcc3558c431396 0x341a4e5c5990bca) (w 0x2340534d078bee 0x34860ba87d69a3f 0x22e468986650f49 0x16323d2c0c311aa)) (q (w 0x5bc2c4c11f0b12 0x33b426880c70a36 0x339446883d50982 0x30c46a88b9195e) (w 0x13c424b8c2099cb 0x47c3a780e700f2 0xfd40ba876d0232 0x281c5dc8833034e)))) (q (q (q (w 0x31c27388a317d6 0x184c306800d000e 0x2de465788d118be 0x22e406188d50b4e) (w 0x1e9447483b9077e 0x2342003cce511b2 0x1c45c8caf137e 0x2e742a48cbe800f)) (q (w 0x1bbc0ba88f50b0e 0x14d42a28cdd1066 0x1c28d8d110982 0x23646578b7911a2) (w 0xeec3d288e919ca 0x1e45c80c311aa 0x127c2f583d50821 0xfbc20c40c387da))) (q (q (w 0x1e9623e841289cf 0x2e0c5fa85491a2d 0x2ee61ea8c9c9173 0x16c2610c4c709e5) (w 0x338c2d84cbf8d3e 0x106a66ec69f0b6a 0x7a410e4ce38962 0x344e0e485c699cb)) (q (w 0x193268bc6b90639 0x1a8c18b4d2384f2 0x349e29d84d09a4b 0x15da694c1e90631) (w 0x98c0df4d2b885e 0x132c09280c49a5b 0xc840da8a2c9a5f 0x17a4040821c945b))))) (q (q (q (q (w 0x34ce03f84129a63 0x315269ac96d060d 0x1ad427884f307fa 0x34de143866098ab) (w 0x6d469cc2cf05e5 0x269e15489a69a77 0xaae0f282ab043d 0x173269ec6b70629)) (q (w 0x13f42144d3f8d5e 0x1adc5184d418896 0x350e02181be9463 0x170c2e3827903b1) (w 0x351e2cc88e49a8b 0xda612483691681 0x2d0626280db0e91 0x352624e84a70039))) (q (q (w 0x3e46a5c96d0609 0x3442a288429a9b 0x24dc00b8c389a9f 0x35460b48cba9873) (w 0x354e2a185371871 0x319a45dc8bb05c9 0x1b9a633c6b1098e 0x177c6a34d5586ae)) (q (w 0x268629c89a09a8f 0x197a6abc2570dd5 0xb8a149c293090e 0x138a243c3571aae) (w 0x355e07f830700b2 0x16926acc46707d5 0x2a8c18a4d5b8c1e 0x21c40c2831f059a)))) (q (q (q (w 0x2bac43b4aa38d6e 0x218c38d872d1102 0x6cc433884b140e 0x40c08087e3164e) (w 0xb34527818910be 0x2d43f1471b8646 0x357652e872d85ea 0x357e02e85f7043d)) (q (w 0x1f8a6b0c0db0fc5 0x359605a8d6381c6 0x19c19182131abd 0x293c1918aba9abf) (w 0x17bc4d84a4f89b6 0x21ac0fc871b149e 0x6144388a5703de 0x19c6ae80671aca))) (q (q (w 0x218a38dc323059a 0x2c2c42f49b18e62 0xbd405a87e30206 0xe4c4408a5714ba) (w 0x1c6c18a8b0506fa 0x1ab41668871030a 0x1c6e393887d0646 0x19c6af8ca3043d)) (q (w 0x2d43f18c9500ba 0x21c452e82f505e6 0x3192527c323059a 0x293c52b8a5d8726) (w 0x21c40c2871b1096 0x1c6e19186ad059a 0x26c2527c60f1799 0x2204360837d0db6)))))))) (q (q (q (q (q (q (q (w 0x298c393887d167e 0x293c433471b8e36 0x6340c48aec9363 0x21dc576886a949f) (w 0x6340c485eb0bba 0x2aee63d84d694c7 0x191c3c984bb07d1 0x1edc43585c50b8e)) (q (w 0xf3443b87ab0bc2 0x2f342d386190c1e 0x624531868f10ce 0x61c00580050316) (w 0x1b044378857031a 0x291e0718a4698f7 0xc524dbc103136d 0xbdc52f820f0732))) (q (q (w 0x1acc1668871030a 0x79c5824c958642 0xc8464a80db0fc6 0x357663d8881059a) (w 0x357e5828067167d 0x28243524d65859a 0x70c26b85ab0a36 0xbdc52f834d190a)) (q (w 0x1f8c06d84c505ea 0x220435982cd1aca 0x16ae18f8d5d18f6 0x1c6c551871f0bf1) (w 0x297c1cc8b27192a 0x21c40c282cd01c6 0x16ac18f8c7b1102 0x1cb65af872c8b57)))) (q (q (q (w 0x1234504ca29185d 0x169c5d3858b0c22 0x20a40ba855b179a 0x6340c3800513aa) (w 0x6d4433886f10ae 0x30dc1078b051102 0xb3419085ab10fa 0x83c3948876841f)) (q (w 0x21f2107c5ab10fa 0x21f24eac5ab0e32 0x146c59e4a298e52 0x19b433485830e0a) (w 0x18341b78a2910ee 0xb45cc85a50aa6 0x27544408a6310ce 0x6340c3820f1096))) (q (q (w 0xb62d5887d0e36 0x21f4016872b10c5 0x1cac43e402d8b56 0x16ae52387e2841f) (w 0xb3418c81e701b6 0xd410e471b8642 0xbc465149d58366 0x1f8c02e821d043e)) (q (w 0xb4438830d13aa 0x2d8a186c0b50642 0x19c2d54a298c1e 0x1c6c05a830d062a) (w 0x21da186c321059a 0x17410f82bb15da 0x2d418889d50fc6 0xc84016818d0312))))) (q (q (q (q (w 0x1adc43586b31102 0x5e42c545ab861a 0x12c440488630aa6 0xaec340848b096a) (w 0x183431c863b10ee 0x6340c48bcd0b8a 0x220401681b50e37 0x21ac35c885f0d66)) (q (w 0x275a186c30d0d6e 0xc341798a570726 0xc841668871030a 0x6cc10c430d8b56) (w 0xc5408082850fc6 0x26dc01681e11656 0x16ae16686b90642 0xc844eac2cd148d))) (q (q (w 0x21c40c28aa094c7 0x2a861868321059a 0x217c435871b1101 0x7842d58d3d160a) (w 0xc345168aa10726 0xc3601682cd0642 0x25e428d8c7309ad 0xd341868c2b10fa)) (q (w 0xbd434a82370b57 0x1acc44082cd05ee 0x22042b389ee8e37 0x13821cdc37d0736) (w 0x1a02550c7110a92 0x183430788770962 0x7bc141886b183e 0x30ac1c9887d062a)))) (q (q (q (w 0x219c594802d030e 0x1f8c5938a0710c6 0x2cac42f81030202 0xc3442582cd0e36) (w 0x2b8e0f78ae29547 0x1bac38f866910ed 0x2bb639088630a4e 0x1b042d584b90d1d)) (q (w 0x21f44148aed1102 0xbdc1a68c2b06da 0xb3411b818b05ea 0x212c0c685c51732) (w 0xc522d5c189061a 0x16ac435439b8736 0x39c166839b03de 0xe6e551871b1656))) (q (q (w 0x1adc0f783930629 0x358a38dc2cd0b57 0xb341c9831503da 0x2a8e1cd8b2b016a) (w 0xa5c31c8c990529 0xc3c05a8b990b8a 0x21ac1cd818d0312 0x1ae4186884b0e36)) (q (w 0xe4c189471b9546 0x38c6b0471b8e36 0xe6e1cd871b03da 0xe6a38dc60d0b49) (w 0x5a4414439b863e 0x2ffc0638119188e 0x295c18f80e7059a 0x2a8e0c2839b10e2)))))) (q (q (q (q (q (w 0x219a4cec99d09c1 0x106c1e483d50b4e 0x2bb6259818d030e 0x161c4148ab71801) (w 0x5ec4358b710b16 0xc6c1da86b702ce 0x215c0c6870906fa 0x20245cc829710de)) (q (w 0x61c0c4820500ee 0x295c18f830d1096 0x22040c2839b10e2 0x302437c431b967e) (w 0x1b04270887d0222 0x154c18d86bf0d0a 0x2cfc4408aed10c6 0x21c40c28aa314ae))) (q (q (w 0x2024036839b005a 0x61c0c4820500ee 0x162a595c30d1096 0xf8408885af190e) (w 0x2f3450a84e11752 0x218c2a9831b0d0a 0x2a8c59f888115da 0xb4438818514ae)) (q (w 0x1dc404806d0736 0x212c0c38189040a 0xc6e595860d061a 0xe3c5e481030e59) (w 0x295c5d481bb0492 0xb344388185063e 0x106a0c2c6b90736 0x169c43183c90966)))) (q (q (q (w 0x217c0c28867140e 0x1b403b88090636 0x6340c38189040a 0xb6186884b005a) (w 0x1f8a0c2c077023d 0xc3600b801d0042 0x2a1a18dc5491705 0xb6016885301e2)) (q (w 0x2e7a1cdc69f1419 0xe24656472d8b32 0x1e5c3e14a8790a6 0x2bb62f789b09547) (w 0x2cae3608553156d 0x2cf636085530e09 0x34ea565c4c51595 0x47a5ccc32b06c2))) (q (q (w 0x18641e64b9f82e6 0x61c00285a70b4a 0x5e42c34005831a 0x311e25c8cec9803) (w 0x21c42a185370619 0x1eac3c9846509b2 0x169c30c80050792 0x215c6238867179a)) (q (w 0x63434784bb10de 0xb9c0688829018e 0xb442781870316 0x215e1ea84d6861b) (w 0x218a437c16f18e1 0x3cc27087210aaa 0xc3436088810d0a 0x21c622a85b0861b))))) (q (q (q (q (w 0xc52623c0f91a69 0xca435e4c7b85a6 0x9a43194c958d5a 0x62c1734c9988c2) (w 0x328e016884f030e 0x161a656c0c71551 0x1b1c3474d3b8aa6 0x35760c6818b0976)) (q (w 0x83a6b0c4430a5d 0x154c5f0420f861a 0x162a6b1c20f10c6 0x1f7c6b08d6582de) (w 0x8c4112835f0f3e 0x213c0688553061a 0x1a1450a4225805a 0xb8a118c8f708ce))) (q (q (w 0x62c6518d5d044a 0x358c016884f030e 0x2b8e35b8ae2844b 0x83e112820f10c5) (w 0x8962a4848b0b15 0xc3443e820f1721 0x1514576887c841f 0x31c06884d31052)) (q (w 0x1cbc43b802d109e 0xb9c107885f0982 0x218c4af8880861b 0x1c9c398871d10fa) (w 0x2d3a576c32710a6 0x61c0c58aed061a 0xb4427820f10be 0x21dc67689b0861b)))) (q (q (q (w 0x1ede3db87aa9363 0x2cec002847107d2 0x83c005818915a2 0x27d404087e2800b) (w 0x21ac4ed81e90202 0x33b457e8867000a 0x83c42f84c1064a 0x2bb628d8cb48017)) (q (w 0x2e65180c70015 0x21f40058d1d0e69 0x83c42f84c10df6 0x328c06380d11052) (w 0x271c186802d109e 0x328c06380d11052 0x217c016884f0982 0x217a005ca87041e))) (q (q (w 0x26c2186c20f0982 0x20a44e3887d0e3e 0x220465180c701a2 0xb4427830d0016) (w 0x5f42598bc08017 0x40440488290fc6 0x214c03b80d10206 0x83c42f80e7060e)) (q (w 0xa5c0c582e7181e 0xb442781890406 0xc360c3800b1096 0xf842e383f310d5) (w 0x217c0c6818909ea 0x21da0c4c30d041e 0x1ad44358a4f0e66 0x217c39088810312))))))) (q (q (q (q (q (q (w 0x83c42f84c1041e 0x21ac45c88768313 0x21f4002860f0dc2 0x33b44e38867179a) (w 0x31c06888290982 0x303c17182e700da 0x83c42f81870316 0xb4427800b1096)) (q (w 0x165a002c18910c6 0xefc3e4400b877e 0x61e1df87ca805b 0x33ba0c4c3bf0fa9) (w 0x1304675418b88c2 0x83e354845c831b 0x26da186c6b91949 0x178c15543bf8d72))) (q (q (w 0x11762fe8d408557 0x239a2cbc01f1595 0x110c56347c98022 0x2b612680ac8f97) (w 0x17523eaca5f1941 0x1f222e8c5d10d26 0x110c60b45d580fa 0x226c04188228f93)) (q (w 0x226c03e88ee8fc7 0x20a605a8ac09013 0x2ac2425c19f1351 0x2b0c35c84f513e6) (w 0x214e0d68c36909f 0x217e00280cf171d 0x52a431c0211819 0x305450e48679932)))) (q (q (q (w 0xb8c13783350156 0x2864183820305ce 0x21ae00281d10582 0x21ac101824f05c5) (w 0xf32435c1d10582 0x21f63e288778f5e 0xb9a440c1870d1d 0x1c410248b9834a)) (q (w 0x74418348e783a6 0x26de0e88d349363 0x27ce25e80ed09c5 0xc140ea833518b1) (w 0xc0a50ec005060e 0x1712527c335066e 0x9be139826f14a6 0x562529c0f90235))) (q (q (w 0x2ac5ea4159923e 0x2a1e002811f023a 0x12ec558c0ed09c1 0x1eac3c987370a96) (w 0x2462560c005079a 0x26f42694ac78e66 0x3ec16483069597 0x156c2aa8908971f)) (q (w 0x2f3629386ea9723 0x307a606c68909c1 0x2e442c34c0f8c1e 0x159c1c489ee982f) (w 0x28ac5794c9981fa 0x183c2d44a2b8c1e 0x5ac0b888069943 0x175c3038abc82d7))))) (q (q (q (q (w 0x844054abd8d5e 0x328e40f801d002e 0x329613682790ce5 0x13c2675c5050f85) (w 0x26d2677c05d00c2 0x169c2d284490c26 0xfcc5304d1d800a 0x3f41844d418d6a)) (q (w 0xf5c6994d5d8712 0x1b1c2ae87049a67 0x3cc2b3899c9ac7 0x3cc2af84e09acf) (w 0x25a64b487069ad3 0x26d26b5c7bf07d5 0x35b6002855d0ac6 0x161a6b7c69f09ad))) (q (q (w 0x2b726b8c58b0886 0x144694add800a 0x2d9e0028b6691a7 0x3a39bc0050e6d) (w 0x1439d400f800a 0x1d1e00287468e77 0x1d1239ec0050e79 0x143c14745800a)) (q (w 0x1e1600287848f07 0x1d023bfc0050efd 0x143bd4741800a 0x8d600282348ef7) (w 0x26d25ecc00517b1 0x143be49b5800a 0x2fce0028bf28efb 0x1d5a5eac00517a9)))) (q (q (q (w 0x145d94757800a 0x8ae002822a9767 0x31625b6c00516d9 0x1445d4c59800a) (w 0x22ee2848574800b 0x325435e86a91185 0x1d143bb81dc992b 0x35d63cb87dc9ae7)) (q (w 0x14242bb4d779ac2 0x23ec09788fc9af3 0x1cb62ee872c825f 0x1e0a6bdc5f7169d) (w 0x1cf43fc4d7d8e8a 0x7a42ef85ce8ff3 0x96c3404d7f8b32 0x1cdc3a54d8184ca))) (q (q (w 0x1d143b6474b80f2 0x1dcc0ec4d838352 0x1aa449947738efe 0x744024d858d4e) (w 0x361e4888021002e 0x17126c4c7470851 0x28626c5c3070d16 0x13ca6c6c1d5070e)) (q (w 0x363e26486b90202 0x292a6c8c19f05cd 0x1f6c2954a4b8322 0xbc6c14d938f26) (w 0x22da6c1c2e305ca 0x1b9c34386c105ca 0x1c14234866e9b2b 0xb842d44d978c82)))))) (q (q (q (q (q (w 0x366e1908a489b33 0x1ad40f583fd0ba5 0x15442a587c49b3b 0x23ac0f089b89b3f) (w 0x11542c849b98626 0x1adc6944da188be 0x136401a84129a53 0x1b044b34da387ae)) (q (w 0x369607984e092cf 0xd444da4da78ace 0x35fe35b8d7e9b53 0x182430285dd1a19) (w 0x36b607389da9b57 0x30bc13c87410f55 0x16a433a86710056 0xd5c1a88a250412))) (q (q (w 0x36be0cf860f16b2 0x336a5a9c6b716a5 0x336e30486070426 0x36c62e7806b0b99) (w 0x135406a8cdb190a 0xbd434b86a305a2 0x1824303823d05f6 0x18243038db0990b)) (q (w 0x1f143dd83ea99b7 0x36ce34b8b5e9b63 0xb9c2d9819f02b1 0x10ec21b8431057e) (w 0x29926dac6090c0a 0x156c6c34a6583a2 0x18243028d0c9b6f 0x36e631d8c749a1b)))) (q (q (q (w 0x2b726ddc1d1040d 0x5b408e4dbd8ac2 0x37062f585b09b7f 0x370e1ea86090c0a) (w 0x7240e88315118d 0x371e1ea85b69b8b 0x18141018dc9832e 0x373644b8dcb8c12)) (q (w 0x24046e7c63b1acd 0x371458286b91286 0x231c11e81bf059a 0x37460e4889703a2) (w 0xc4a5fbcbf70931 0x3441734dd39572 0x37140a082bf1082 0x22c46e986b918de))) (q (q (w 0x374401f81bd0076 0x231c189843b048e 0x16dc0e4889703a2 0x182430281fd07aa) (w 0x822637c897126e 0xa5c6e68c6f1b92 0x370c1d186090c0a 0xebc1d58897123e)) (q (w 0x1aac56943b38766 0x370e5f885c898df 0x372630486051b8d 0x361a625cc4b118d) (w 0x185c4da4dcd98ba 0x374e0e88a389ba3 0x7446234dd581f2 0x67c17988b09baf))))) (q (q (q (q (w 0x231c0e88203032e 0x15d26ecc6970d66 0x1c846ec871109b6 0xeac14b843b086e) (w 0x182c30383a3112e 0x22c450383af0766 0x183c2ce8c1f033e 0x1c7c49b8719127e)) (q (w 0x10c421b87211b0e 0x376644b83b30876 0x2f526edc3890611 0x17e46da8ddd8196) (w 0x207c35c82bd1b8a 0x21ac2248077118e 0x239c2d282090406 0x70466f819f0126))) (q (q (w 0x8f414b8a071162 0x16ec1d188e30bf6 0x29b444b85950b3a 0x1aec21884370876) (w 0xf845ce486b8766 0x24dc2fc84191b6b 0x1dc40f82bd0966 0x167444b85bb00da)) (q (w 0x377e6ec89430766 0x371635c82cd1b89 0x22c46e28dbb118d 0x37861048207033e) (w 0x37846efc6bb1bbd 0xe8c14b886b1222 0x10dc21d8a6d112e 0x22c2435c3b30862)))) (q (q (q (w 0x824463819f063e 0x225c14b8ddf1b76 0xf846434ddf8766 0x17e431d8b9d0ce6) (w 0x1dc40f82bd126e 0x337c1e4820900da 0x361c50388b1033e 0x16742dd82971bbe)) (q (w 0x10ec6ec8943112e 0xecc35d8431086e 0x744512486b90d6 0xcb446388b1190f) (w 0x225c1d98297064e 0xc5464b83169bbf 0x1cc46e6893e9bc3 0x207c15e89370e4e))) (q (q (w 0xa5c0cf820900ee 0x37644a188970766 0x24ec21884370876 0x37144634dcd90d6) (w 0x2bac49b4dc583a2 0x10ec5368dc50e5e 0x22c26e2c431086e 0x225c1d18dc51b9a)) (q (w 0x377c6ec89430766 0x81a435c86b1276 0x325c18a493b80ee 0x70a64bc2cd1792) (w 0x1c0c1844dc59b66 0x1b9b 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(5,222108194734179),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(22,218259904036963),(67,74357830281905344559374511),(71,108313439240333),(73,55528558764037),(75,113261375840399),(81,62871706505693199774892168),(86,68726255132717),(88,74357461157846294518423702),(97,132506520838351),(106,108312969494662),(107,846777897163399315),(132,14362787991),(133,74355948497810652570771591),(151,8560253110688288637014),(154,9408924972110560551080),(158,2029367050631890780169),(161,66498963579883003948712076),(172,1026940575633997924),(176,220702222412103702),(181,85771571437601),(187,3579091739247529664529),(194,22542136016913),(195,224307217989731),(196,216060880781411),(197,138554573168781),(198,136904097587350),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(223,810742502202318980),(224,1026919682631073957),(225,1026915284316102788),(226,1026919682362613892),(227,1026919682631049348),(230,508963389318750249),(236,10846928735012546469894),(237,10847144912193109426215),(238,10847144907794660253702),(239,10847144912193109417990),(249,819750800968704134),(250,1035923583082487942),(251,1035927981531652230),(263,9187550532977523703905),(274,122609573044256),(275,9298167939327006572692),(277,307042983687456031321362907180),(280,4685909891720273322016),(282,1806001728584532012),(296,990910128676315293),(311,463901001477644326),(312,846776247694688277),(315,30239925592079),(317,14765629588),(329,131957436235919),(332,30239321489415),(339,968378385771700374),(341,8892371076208741654664),(342,1053944579265675409),(343,1085496165540438178),(346,103366442524835),(357,184668476852469765),(363,9408947487359112798355),(364,837769598330101906),(383,8523702366),(390,118210789040263),(393,855785096552431766),(397,15503908959),(412,14094467093),(413,74961592138865116760277112),(419,1108009767241474203),(420,563017031214342189),(434,8633927506343123763357),(435,9335106447525834768546),(436,626468995135826796303411855517),(440,7010591507109700173981),(442,563012082607030332),(445,55529833930793),(456,1148546560659128482),(460,9408893424920318804130),(461,127558718480548),(473,1058443230486257764),(475,80273342496835),(479,7932928714643804070023),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(486,178125984538628),(499,1468229559387799623),(500,1468220762757849094),(501,1468229558850871302),(509,999917328668999815),(511,1035945575865442438),(532,15053020595190753755202),(534,923326993851793540),(537,932334193106534532),(540,986377388634980484),(542,119860593524899),(556,14094540948),(558,15053034108739421585474),(566,139100435644470),(569,38387453479846891496267846),(571,968383332164452484),(572,563012082741321796),(579,563000534513369133),(583,9297974246605583335548),(607,103915996954748),(627,1044962121103302792),(632,122060220711062),(635,123709488226454),(650,1139548160517439645),(671,15369732244),(708,8560172009060684791828),(715,101167217836179),(717,15436906723),(725,1040432681274720431),(744,1071984270166769830),(746,8523422683936004055175),(783,14315177864286972772396),(784,13429788193594314162220),(785,13429788191944442740780),(789,9335097462319832735940),(791,71637304344289428509073540),(792,1135039063399366828),(793,1080994217999302828),(794,1135039063399170220),(795,1135037413527748780),(805,13503521126143398363182),(806,13503584177088541343790),(807,13503584176538181550126),(813,1144046262788341966),(814,1144046262788341934),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(875,1144052860663316666),(877,69827176439870),(878,4612240016713468903485),(887,140202162667727),(902,9150553435095270719608),(907,138003609215111),(909,130298906689572),(918,1108016365720871127),(923,1751936540138848260),(924,8523276326),(925,1769950938648330244),(926,1787965337157812228),(927,22542136033297),(928,1751958533056086060),(929,122604070346814),(930,1823994134176776196),(931,1842008532686258180),(932,7748447747163028619411),(933,19948751844240868136501252),(935,3318025),(936,3691249684),(937,55531578957860),(939,20605184100368234123130393486312914948),(940,14765162643),(941,15089787958355189424134),(942,105011884277854),(943,118210788319255),(944,122060220588182),(946,3318043),(947,3350811),(949,3252517),(951,3350821),(953,262460819745340580137078677510),(954,3285287),(956,3350823),(957,1769972931565568044),(958,262462330902642123870004674578),(959,1783483730447679532),(960,14905230450026009223186),(961,1819512527466643500),(962,1842030525603495980),(965,70730204196258027511496836),(966,7181475908),(968,3350833),(969,14352044320389790793794),(970,14499618272979467206722),(971,14794766178158820032578),(973,69826370846779),(976,69827176046639),(978,1004416529646256264),(980,129202415255684),(982,8456732784),(983,3252549),(984,3691397158),(985,3318085),(987,2679109),(989,3252551),(990,3318087),(992,14942340130748496445506),(993,1801489334743490578),(994,14610298737421724516418),(995,1837518131762454546),(996,68726255394893),(997,563017030409265229),(1002,8117396154281387950228),(1003,69825498677280),(1004,2271899778577775274351287710793772),(1007,3318109),(1009,1116968032187777040),(1010,80273342496875),(1011,756685010740740136),(1012,1026900988382969956),(1013,1134987379439861884),(1015,1143994578694602878),(1016,15053047628335000698926),(1018,1080944183911415920),(1020,1652857348336697348),(1021,963850593599782998),(1024,819735405523927094),(1025,1035908187637710950),(1026,1008886589873487968),(1028,9150242661430939549736),(1029,657604719426961424),(1033,70730683699002957085638806),(1044,1108003719121903763),(1050,810728206269186100),(1061,454893802491289620),(1063,532374065510010513126495125558),(1065,1139511323186798761),(1067,125908847050900),(1068,54429382639636),(1070,486444288650321940),(1071,1823994134915096582),(1073,8634058124478226407589),(1075,594282856124500891624589729940),(1077,1058443230486257750),(1079,6510313559),(1080,8560320698774741164228),(1083,218258158952452),(1086,32039854985043497856811012),(1088,15053092659383337893938),(1093,486444289657053225),(1106,454900949786730537),(1116,454892702778163205),(1117,1008928926910300366),(1129,2150098844208105591415721020260358),(1131,132506520920200),(1133,1117012568181407864),(1135,8560329705973257527462),(1138,8560329705973257527465),(1139,56627600588807),(1141,631420148985217471730276384918),(1143,1116972980930379896),(1145,1085491218543353992),(1147,572024229395554336),(1181,26391030841361),(1192,463924093772251215),(1193,6936804533563372576901),(1194,69827377741886),(1195,69827377741879),(1196,6383316631413488566420),(1197,69825297276990),(1198,16980263117),(1199,69827377766455),(1200,563003286044123168),(1201,1416241616446957777358985134688689933623803908),(1202,1071984270166614182),(1203,572025879736934462),(1204,572017629976780822),(1205,572008833883758614),(1206,51682885394454),(1207,139098758217875),(1208,16846127252),(1209,34088551882774),(1210,47832917008437),(1211,1148539965200285846),(1212,69827377725500),(1213,6936791021115222950025),(1214,47834259308599),(1215,14094073989),(1216,14094344325),(1217,3691249672),(1218,6510272582),(1219,8744567407048492089396),(1220,138555176222816),(1221,16711123040),(1222,60480052568134),(1223,139654687867004),(1224,16711139452),(1225,13540387581146570522690),(1226,8456732792),(1227,1062975421309026473),(1228,9076843046387410722982),(1229,127008023134358),(1230,572017632124526614),(1231,9076626847213796114495),(1232,15101214925),(1233,122060220317831),(1234,1112492474403037332),(1235,1053944579265732770),(1236,30240126828564),(1237,1139548159443697773),(1238,9408979024651467792504),(1239,136905774579798),(1240,463901001544704022),(1241,16711606441),(1242,262470492037476332793191841836),(1243,3800452665381587591190),(1244,5172593862300327173842513933123734),(1245,103366442524819),(1246,896315842521899142),(1247,14765711508),(1248,9408695262688423854230),(1249,9076653869361651695763),(1250,8855473082259450224692),(1251,139102315061396),(1252,32989040254996),(1253,75264266387694584629477544),(1254,1053947328648847525),(1255,14765416596),(1256,120959433678995),(1257,13758603411),(1258,828762948898201733),(1259,7010591510958125162646),(1260,1044936279962443912),(1261,15503909014),(1262,69825498669118),(1263,950360688727212182),(1264,1071984270166909094),(1265,9408668240540568174742),(1266,572019281996005438),(1267,1040432680804884615),(1268,1144045712428294318),(1269,9224371956933029240979),(1270,1044934630963486856),(1271,572008835561537558),(1272,7932928714643804045462),(1273,5839044627),(1274,1085468676608802952),(1275,98409981984790),(1276,572025878662783005),(1277,454896551270359060),(1278,563017030140657693),(1279,9076816019291618558130),(1280,13758603412),(1281,121504424476732),(1282,135254830145686),(1283,1026920227353051177),(1284,262470492148165809933000392708),(1285,454896551270432809),(1286,127558718603428),(1287,68725651243059),(1288,136905708339381),(1289,105007051849766),(1290,572010484829143110),(1291,2271904730338006202848682145497134),(1292,34088551882790),(1293,12064648055249806393410),(1294,17614360195765834771815481777347248132),(1295,623994323983129723818510745796),(1296,623994324093810174514053849224),(1297,32989040255012),(1298,454892702644117542),(1299,115461875015701),(1300,563012082607030308),(1301,563012082606768164),(1302,1031424932129874068),(1303,69825498578976),(1304,9224412492627606724791),(1305,8855464076159572877366),(1306,1148555905367113890),(1307,572010484829044791),(1308,30240126844950),(1309,5838733320),(1310,508960090515308561),(1311,515045322516465976012119801990),(1312,114905475416096),(1313,10133700628),(1314,563017029805252677),(1315,828761849185247365),(1316,846777897297813668),(1317,8634116660276118233255),(1318,7010609525905987731601),(1319,33539064520742),(1320,53332488618001),(1321,47832446959624),(1322,67627213692996),(1323,1053946228801650850),(1324,1130506872711053460),(1325,9194176532),(1326,9076626847213796319401),(1327,828761849185280148),(1328,1108009218089869510),(1329,100617462030469),(1330,56629010030633),(1331,69825297104947),(1332,53332622934045),(1333,83019436843078),(1334,981902380337037398),(1335,238713322789208069),(1336,9224227824150620070042),(1337,9999482902),(1338,97926976340410231442186276),(1339,1121513967375269942),(1340,29139205685253),(1341,14765711381),(1342,563012082607079492),(1343,563017031214735452),(1344,391851654179504150),(1345,47833453879334),(1346,1044961022799282309),(1347,342311506978865158),(1348,454892702174330888),(1349,29139205857288),(1350,13355458647),(1351,563000534983155732),(1352,136901412503606),(1353,125908846542981),(1354,140202094755926),(1355,68723033915421),(1356,68723168157725),(1357,8117513256110117003314),(1358,9371909852130196578344),(1359,1126035161940942995),(1360,631424986976139899957829845014),(1361,262470492332655769768214151186),(1362,572024230469419055),(1363,1044961022799618212),(1364,14765162565),(1365,1044949475913932933),(1366,14430011540),(1367,59380406312996),(1368,51682885648403),(1369,14362632343),(1370,495452589698629654),(1371,572024230469492830),(1372,14362534021),(1373,7748515297857360601148),(1374,631419243840446821342454792354),(1375,9076811512392852299974),(1376,2150175604651713039716931566878724),(1377,118210789040275),(1378,135254360244374),(1379,139654150996064),(1380,83015275544584),(1381,8117513257767505510534),(1382,846777897163571221),(1383,1053946228331790493),(1384,60480052568102),(1385,136905708314808),(1386,108308808376356),(1387,9076694401758298259591),(1388,828761847171096613),(1389,1144046262788087982),(1390,314470321470415540720478142508),(1391,7010591509858680570013),(1392,463918595072901142),(1393,8781695141208258961583),(1394,569516195697485668369336287366),(1395,495452588557656105),(1396,4685981958109665878057),(1397,572019281996062758),(1398,14093951069),(1399,69827377684535),(1400,69827377872990),(1401,563017031214735420),(1402,9076870067985174544455),(1403,1144052852139483223),(1404,1144052858179518559),(1405,9076626847213796245527),(1406,118211594346631),(1407,13154549853),(1408,136904701681848),(1409,8523251547150365376687),(1410,1148519072331612326),(1411,6936804533563976507539),(1412,114362968227976),(1413,69827377684542),(1414,9076843046387410083975),(1415,572025879736934494),(1416,8560320698771720708229),(1417,1022420481855627428),(1418,9408884439714182512806),(1419,1022418282630906004),(1420,8781690634858913120422),(1421,9408911461862038323366),(1422,1013430327111630998),(1423,69827377856604),(1424,8523224525002509566087),(1425,9372026932528314458153),(1426,9408956502805039865976),(1427,8449437547608159715461),(1428,9076874545743393079471),(1429,4686036006804967399511),(1430,5132071146352543551689834926194838),(1431,572019281995890736),(1432,1044962121102721159),(1433,828762946816958503),(1434,846776247694688413),(1435,572019282331623472),(1436,66497856797758229383905413),(1437,56631627399206),(1438,572025879535558743),(1439,140200014946454),(1440,99516138307731),(1441,139103322128532),(1442,1085495068914893005),(1443,9076870068535266418886),(1444,69827377872958),(1445,114362363740231),(1446,125355601207437),(1447,136904768676024),(1448,68725987065885),(1449,8781695141208057634985),(1450,62125158727697),(1451,56631627382820),(1452,4612194980714644938793),(1453,4161200178),(1454,7047444454062500708488),(1455,846777897163571333),(1456,9408965508355497582782),(1457,563009333827960868),(1458,508960090381459488),(1459,2150190453584585897409895756611588),(1460,9999482888),(1461,12282405021),(1462,1787965339640979460),(1463,846777896827879487),(1464,463924644199129120),(1465,9335169515515287289976),(1466,936862535100989575),(1467,123314603042287727034376258),(1468,138553766846531),(1469,120960373399685),(1470,508967237811044429),(1471,1130538760830238870),(1472,2287643990060276383766),(1473,15503966423),(1474,968383331761438748),(1475,17594132267013),(1476,76774722469722402436710526),(1477,53332488708128),(1478,131400163344478),(1479,47832447107091),(1480,139652338819167),(1481,8523595831),(1482,129757943210148),(1483,7584178224),(1484,125906632220841),(1485,463924642386993193),(1486,572019281996062790),(1487,15944260919304),(1488,123314529255310332684501058),(1489,34088551628819),(1490,4161200147),(1491,572010485097168925),(1492,103366375415972),(1493,77078171589914098054824056),(1494,45633893752854),(1495,139102583242838),(1496,69826371133495),(1497,19949194611137382822494212),(1498,68725651243067),(1499,120960373399709),(1500,15369732311),(1501,1148550411634622679),(1502,247725470047715335),(1503,1144034165945630846),(1504,7674638256169058181253),(1505,7637744768020833730696),(1506,579421832369791269522193391749),(1507,69827176415291),(1508,1107989974220185750),(1509,7584178256),(1510,563009333559263261),(1511,564563528550763975474693677192),(1512,16912310332),(1513,572025879736918076),(1514,342311506240749574),(1515,14314948152665208881180),(1516,37782916774036839080493084),(1517,5111781310923520660451726948958368),(1518,9408965512754617893047),(1519,68725651234845),(1520,6510329948),(1521,56631627014151),(1522,307042983687519092713074475052),(1523,8389484636),(1524,120960709066900),(1525,120960708944029),(1526,8892375587506359509128),(1527,7181475876),(1528,122060220317767),(1529,33853833920188962826453008),(1530,1085494518219407496),(1531,262472305868950137102397882384),(1532,277330608654923736974124138512),(1533,72539681652918763341316112),(1534,563009333827764284),(1535,103366375415956),(1536,53332622934033),(1537,1144052852139499615),(1538,9076798001593969983634),(1539,9298127387684947132540),(1540,121502545199136),(1541,30239858483222),(1542,54432134520854),(1543,563012082741321764),(1544,563003286043754525),(1545,1135039063399170237),(1546,56631425687559),(1547,1144031959606591520),(1548,122408425186410819356295234),(1549,119688342092277903713206338),(1550,56631627227183),(1551,59380540940324),(1552,1108007568822427798),(1553,1468220762757849127),(1554,224305472905220),(1555,436899746557460497),(1556,103915996545052),(1557,139100503318676),(1558,103915996864540),(1559,178126320082948),(1560,99515802632220),(1561,59380540940356),(1562,9298185903690354507831),(1563,139100503318692),(1564,1080983771162443888),(1565,9076653868811761893542),(1566,14429888645),(1567,68726725247067),(1568,1044949476047986823),(1569,609136625549358428175966994566),(1570,127557309087877),(1571,51682885427238),(1572,115461875736723),(1573,8670789426403741081636),(1574,463901001544548359),(1575,936857587298787463),(1576,4685981960860659916841),(1577,136903559970902),(1578,8523395679379461947524),(1579,1144052860663341242),(1580,17614360195764928077450771906454241284),(1581,56631426162767),(1582,572025879736934497),(1583,7248584771),(1584,98414478770258),(1585,53331683303456),(1586,74355948497810652570968233),(1587,140202431144134),(1588,10773389459995748507652),(1589,5172623582532897679568312717508646),(1590,68725651431484),(1591,136904567349432),(1592,53332488675360),(1593,108313439436965),(1594,563012083211083824),(1595,122601385640006),(1596,139103322013844),(1597,9076653871010986516646),(1598,563012082606833724),(1599,69827377766429),(1600,74356870898065282923020438),(1601,508960090381090833),(1602,71032915144899414990397588),(1603,3800484172986658979881),(1604,68915560935102388437680260),(1605,120960977502356),(1606,572025879736918108),(1607,53332153073696),(1608,990886487297138836),(1609,815243901531111464),(1610,9187523484987318648886),(1611,609136019573626447386442580136),(1612,8523538487),(1613,136905708331192),(1614,14765711556),(1615,15369732306),(1616,563012082606833700),(1617,981897982155816976),(1618,62127776063527),(1619,563003285842878496),(1620,1108007568822427783),(1621,1013430876867518649),(1622,14764515349),(1623,5839020087),(1624,1121531562649125033),(1625,9224480049372071608498),(1626,14765670533),(1627,53332488618013),(1628,7268863942938726662278),(1629,29139205857302),(1630,53329870954518),(1631,1062977070777917636),(1632,62128917299217),(1633,53332488675357),(1634,69826572509251),(1635,14765162629),(1636,14765236357),(1637,123153825849411),(1638,9076870068535266394319),(1639,1148545463832297679),(1640,1108003719927685270),(1641,6510272579),(1642,1013430876867518624),(1643,1071984270166999255),(1644,5839020054),(1645,1108014716520554631),(1646,70126147096801536703266948),(1647,463926291520200745),(1648,1040449725517054102),(1649,1085495068646211720),(1650,70126220762173494038659208),(1651,15369691284),(1652,945850491023433876),(1653,1801492083522560018),(1654,15369650324),(1655,122060220211335),(1656,1085467027341361316),(1657,4161200181),(1658,139102650605716),(1659,131398552535110),(1660,8523276341),(1661,123708817047700),(1662,135254830145734),(1663,1108007568553951367),(1664,122608030015634),(1665,1080994217999245484),(1666,136904097587335),(1667,136903627546793),(1668,9076766473646993891463),(1669,6308945987),(1670,15772483813),(1671,15369142419),(1672,16980304077),(1673,91816133935174),(1674,1085495067438252168),(1675,7932955736241568268438),(1676,1126035161941164083),(1677,1044962122512498852),(1678,18777495625973433720823837405930176548),(1679,62871706577752443885592712),(1680,69825498677277),(1681,13503584177088541343783),(1682,9076748448252428738710),(1683,139103322128580),(1684,8523224525002509721750),(1685,1144037465621381325),(1686,810740302977540228),(1687,8080475631340185878675),(1688,8523224517305122979973),(1689,114362498031749),(1690,423386197419933718),(1691,1144046262788145329),(1692,846779546632364196),(1693,572010485164728352),(1694,8523251547150365376678),(1695,9408911461862038323398),(1696,127008694296791),(1697,887308094182588581),(1698,88859848212345678522023942),(1699,1040457421293019305),(1700,1053966022494265479),(1701,423386197889835030),(1702,51682885484599),(1703,9335133486711153532949),(1704,3557007382),(1705,1080985420429500528),(1706,563017029805056045),(1707,391858251249369095),(1708,1468229559052197894),(1709,563012082607079460),(1710,69824827285542),(1711,9408668240540769599623),(1712,12839492372788973019164),(1713,69826371084375),(1714,6510329936),(1715,8523726935),(1716,6107619410),(1717,1837524728295251974),(1718,2576128491667288936085707345477676),(1719,124809335308436),(1720,53332622811168),(1721,252559716987521837668862312452),(1722,12876304794493026664514),(1723,2515281262251981717995589676318748),(1724,1144037465621504206),(1725,136903627571369),(1726,262463237744553761983627837444),(1727,1071983720276615337),(1728,8892402627796626940069),(1729,2028404386586195586886435954900998),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1733,495452587550883862),(1734,572013781216305199),(1735,122060220588179),(1736,454892702778335252),(1737,262472305979671133941301526556),(1738,9371756706103030153236),(1739,572024230469533775),(1740,3984951620871116988437),(1741,846777347407683748),(1742,8560329705974398263431),(1743,119687567288493311217205314),(1744,1067476821644779680),(1745,120960239321221),(1746,6308946002),(1747,8523538514),(1748,20771337592410081520240228794185924652),(1749,15772475621),(1750,15503908887),(1751,37783101304554909463871529),(1752,262474119257666047147430658054),(1753,1112492474403037317),(1754,896286152419237989),(1755,8265123243004034801759),(1756,4686036006804967432240),(1757,463901001410486280),(1758,314470321470438058718614994988),(1759,1476534280),(1760,1085497267938148548),(1761,8191322725117680476198),(1762,611611295115500423226699612325),(1763,129757741858980),(1764,15772459172),(1765,1058471809735008294),(1766,4685972946511357853718),(1767,69826572509271),(1768,20771479616327491572077834781940203566),(1769,463901001746030614),(1770,463918594066391081),(1771,463922444504588329),(1772,1148547109475385447),(1773,69822679662614),(1774,342311508388257798),(1776,609136019573626447386241253544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c6aec1d11ab9 0x225c463886b1bb2 0x12fc57689789bbf 0x1a541218db3069a) (w 0x70c1d582f295db 0x377c1668c9715da 0x16ec1d18243047a 0x37644a183b30b3a)) (q (w 0xb9c25e8bd495db 0x39c2b3896d09c2 0x80c0e481d30626 0xa5c66f8c1f0892) (w 0x21ac6ec89430746 0x22c444b83b3033e 0x2cac6c3486b95da 0x10c43978731126e))) (q (q (w 0x312a6d9c43b086e 0x2bb4458819f10d6 0xebc44b83b3052e 0x21ae1bf89748767) (w 0x19d424b87211221 0x3444204aed8c1e 0x1c6449f4c4b85ca 0x328c14b8aed1bb3)) (q (w 0x10c421d84370572 0x2bb61d982bb126e 0x247c6efc5f31a19 0x37962ba87109bc7) (w 0xeca6f3c8c70d66 0x19ca576caed1bc6 0xa5c3958d87092e 0x10ec21b82b91946)))) (q (q (q (w 0x2bb44a1863b0862 0x24fc1d982bb126e 0x2cdc3078de29947 0x130435c86a49bc7) (w 0xb346f4c6090c16 0x2bb46f189429bd7 0xa5c1d982bb126e 0x146c65643b39946)) (q (w 0x328e1f085d095db 0x24fa6b5c7471ad5 0x378e28d853b163e 0x29ae18e83e114d5) (w 0x22c26f6c6b70bae 0x17a44954def944a 0xce41734df18766 0x17742008159033e))) (q (q (w 0xb344588df1112e 0x175c69e82bf0d46 0xe8c1d786090c0e 0x1adc21884370876) (w 0x22c2200c3b31256 0x5645128df19492 0x225c10181970bba 0xa5c20081c90422)) (q (w 0xecc49583af0756 0x84621884370876 0xfdc2eb81c90f61 0xafc05c80e30f52) (w 0x22c417d82f30d2e 0x18243038197033e 0x10dc218843b02b2 0xbcc34b85d68803))))) (q (q (q (q (w 0x38c3d481c307ee 0x1824303823d01b6 0x21023d4c5dd190a 0x36bc068893f0a2a) (w 0xa5c3d488b11096 0x225c30285fb0c16 0x10c421d85dd02b2 0x100410181c9086e)) (q (w 0xebc1d582970bba 0x231c1d9892b126e 0x17a433f88970422 0x24da108c3b31256) (w 0x1ccc381893f18ea 0x1a3448883050e56 0x56427284e30aa6 0x231c4a180f91a1a))) (q (q (w 0x174435b86af07c2 0x335c48082970b9e 0x24ac30386090422 0x10c421b843b0766) (w 0x70c1798dee8803 0x10ec11e829702b2 0xebc1d58431086e 0x7cc00886970392)) (q (w 0x90c1d9892b0d6e 0x24ac6d588970802 0x67c6f8467f8766 0x36ac0ac8203032e) (w 0x72433f8cdb03e6 0x90c14b88970802 0x24ac10883af0756 0x10c421b843b0766)))) (q (q (q (w 0xf8454188c68803 0x173c2e681c903d2 0x181c3048cd71202 0x1abc64c89428863) (w 0x100421886b7118e 0x18241088cd71202 0x8461d9892b0c0e 0x16c21d9cdab123d)) (q (w 0x181411e85b31a86 0x12f434744018c12 0x1ea61ef85b68cff 0xf0a642c0fb09c1) (w 0x2d4a020c041016e 0x25f25a9c6090c0e 0x349a5d6c0f9175a 0x130465a4cd78982))) (q (q (w 0x277c2794d0d8a76 0x182c2b7871093bf 0xb3418a4dab8c0e 0x37c601781a69bdf) (w 0x37ce12a82590b49 0x37d616182c516cd 0x37de1f487470f7d 0x2b861f280ff15c1)) (q (w 0x34226fcc69705e5 0x1e143ff4d0980d6 0x37f631f89b49bf7 0x7ca6ffcb4f1201) (w 0x336e35485cf19b6 0x336a700c19f183d 0x336e30482430c0e 0x247c701c60f1c01)))))) (q (q (q (q (q (w 0x225c66d892b0802 0x100619683311162 0x24fa66dc6c10dc9 0x1c744a187271656) (w 0x1824303820f1256 0x1cc4488872f126e 0xc9c2004dff9bfe 0x1c9c49f872f126e)) (q (w 0xcc56044019bfe 0x37fe3a287769583 0x1002702cb770ce9 0x36cc4a14e078bca) (w 0x38044584db38e3a 0x36cc2fb8897140e 0x24ac39789370c1e 0x24fc2ce84011c0e))) (q (q (w 0x1cc44884db38e4e 0x17bc48f4db39b66 0x1c22200c4011b66 0xed43c1837d1832) (w 0x2ada6d9c34d06a2 0x149c4204e078ab6 0x382e36189b49c13 0x26d2706c55b1285)) (q (w 0x2d8a707c6130c22 0x183c173888b15da 0xdcc6254aed833e 0x32c62c4c4b869a) (w 0x16da709c0d31c23 0x2db43bf4e15832e 0x1d0e1be87429c2f 0x160a70cc03f037d)))) (q (q (q (w 0x17ec60d87c50a3a 0x5e45174e1b91c6 0x1a0424584b5103e 0x250c30286070422) (w 0x24dc39989110e3e 0x169c63485a29c3b 0xdb4704897898d3 0xb0c1714e09869a)) (q (w 0x155c32387049c3f 0xb9c06983cc9c43 0x38963d08bf29c47 0x1d453c809302f2) (w 0x388c16182c50e7a 0x250c47185fb0f5e 0x388e0cf89370e3e 0x1f1424d851d1801))) (q (q (w 0x388c3e88e1b1836 0x307c47386190c36 0x238c2fd819f19be 0x1c7c4a186c11c42) (w 0x37146fc4c01926e 0x231c1be831f192e 0x281c2a98dd712aa 0x24ac60088b11c12)) (q (w 0x17d42f0891f112e 0x244449f8e1d0bd6 0x1c7c4a187330e52 0x24de49b8243047a) (w 0x74e0e983e51675 0x36ba600cc33123d 0x325e49b88970bf6 0x22c45b58957118d))))) (q (q (q (q (w 0x2bcc09c8841192e 0x24fc30786c10dc6 0x371649b89110e56 0x1f246e284fd1b25) (w 0x365c47185fb0cea 0x183c3718af30272 0x2444395893f0d82 0xc41e64dc5926e)) (q (w 0x67c445885d0ea6 0x1d043d9879906ba 0x17ec4aa83350f06 0x183c3718af30272) (w 0x2444395893f0d82 0x225c6e2829f0536 0x17ec6c94e09926e 0x2dac4634e1b91c6))) (q (q (w 0x7ec34588b10606 0x111c3a98a7d1116 0x365c33787031c36 0x13f457981391082) (w 0x24fc360860f0dc6 0xc0e49b89110e56 0x19ac4da83351691 0x382427e83030f92)) (q (w 0x17ec6e2829b053e 0x1b8c6cb8af311c6 0x1cac49f86c10c1e 0xc0e44b89371222) (w 0x7ee56881fb183d 0xc0e49583030765 0xc0c55b815712cd 0x2444395893f0d82)))) (q (q (q (w 0x1ad43964303926e 0x181c2b189010e5b 0x382603b84989b8b 0x386e23486410ce5) (w 0x387649b860f0765 0x14843cc8c9706b9 0x238c2fd89b50e82 0xf2407084d8992f)) (q (w 0xd6c2d488b11082 0x225c64b819b06ae 0x378c19a84430766 0x387437186e50cea) (w 0x1c1449586430c82 0x24fc3608955156e 0x24aa64bc9370e56 0x387649b863b1c3a))) (q (q (w 0x82401780d10355 0x1dbc3e78e09023e 0x13f422e87951b26 0x26d20d5c8e30bf6) (w 0x238c2fd8e098ac2 0x37260cb8dc89c47 0xcd471182751b95 0x2d2433981ab12f2)) (q (w 0x185c30a891f1c3a 0x386c395893f0c1e 0x225c4888303192e 0xd6c4da41ab926e) (w 0x190c2218d9306a6 0x1b94338867509fa 0x325c70d81ab0dc6 0x24fc36088e30bf6))))))) (q (q (q (q (q (q (w 0x6ae49b89110e56 0x25e427e83831369 0xa7c14d88e30bf6 0x19a43828b490c2a) (w 0x1cac49f86c10356 0x325e49b88971222 0x17ec64b83351c11 0x185414f829b11c6)) (q (w 0x19a45a486c10e0a 0x2444395893f0356 0x2da264bc897126e 0x13042e48ced03fe) (w 0x11bc6e289011256 0x247c3828c970ac6 0x24fc360860f0cd2 0x6ac49b89110e56))) (q (q (w 0x2bb2181c8970606 0x37a216fc85d05be 0x240416f802d18c2 0xd7416d83331ad2) (w 0x1dfc37184ff0a42 0x1b9419a87410f32 0x1004395893f0d82 0xb62fd8897126e)) (q (w 0x111c1ae888b0765 0x1e6401687c10a52 0x24ac1da87830e82 0x255455b837d066a) (w 0xa6c10888e30bf6 0xa8c40f8181053e 0x1b941a686e31b2e 0x24dc395893f0d82)))) (q (q (q (w 0x12cc2c8402d912e 0x378c016854905bf 0xa8c40f81810606 0x244449b88970356) (w 0x1dfc0e7873c805b 0x6ae1b985148303 0x181430581751082 0x2a940cc87848607)) (q (w 0x1a1c1618b7705d2 0x21046258ba701a2 0xd3425f83731162 0x161c2c5851b0df2) (w 0x18142fd82430c16 0x24fc181893711c6 0xcce44b802d0ab6 0x15ec37d86d90e69))) (q (q (w 0xd7620089370cca 0xcca1d9cb831255 0x36aa016c02d06ba 0x1c844a143338d62) (w 0x1816488802d06bb 0x19a636184fd0dc5 0xb43ccc7191285 0x162c28e8b7695db)) (q (w 0x2af44954c4b8b0e 0x34d41f081c903a2 0x21d411e80f909ca 0x136c6f38609048e) (w 0x10ec21b86070c16 0x225c2bd802d1286 0x247a630c37d0c0a 0x2fac5dc88b11b5e))))) (q (q (q (q (w 0x161c28d85271082 0x24fc630890102de 0x181444b85fb15da 0x33cc4634aed926e) (w 0x325e6ec894298c3 0x3dc3a34dab805a 0xe546f24dc581da 0x136c6a688c70d66)) (q (w 0x10ec21b86070c16 0x18142bd802d1286 0x2ee448f4dcb95da 0x22c42c3851b1b5e) (w 0x36ac2fd8deb02de 0x240444b8605126e 0x34645ad4daf9b96 0x1ac4304860b0982))) (q (q (w 0x379603a873c9bc7 0x36bc6f3cde3118d 0x250c5768dcb1202 0x95c3c14aed805a) (w 0x2ddc2e2867504fa 0x1d143a3868b058e 0x1c41018b8f060e 0x3e46dd81d100ea)) (q (w 0x2404463892b0a96 0x1c4435886b30d5e 0x17ec303860b06fa 0x225c016894311c6) (w 0x2bb42a489370c0a 0xafc56688b09b5f 0x2d6c67980f10232 0xe841cf88c702de)))) (q (q (q (w 0x24043588711072a 0x2bb42a48daf0aaa 0xb44a186070c16 0xcd43724aed8c0a) (w 0x123433689b5067a 0x161c2c58d710a3a 0x17ec38c893f02de 0x1814016894311c6)) (q (w 0x225c576829f0536 0x11c46d44daf926e 0x238c2fd866f0dca 0x247c6e482e29b53) (w 0x1a146d4860f0dc2 0xa6c27084e512da 0x160c291851d053e 0x24dc44b8aed1b56))) (q (q (w 0x77c5374da98c0a 0x26d43b8873d0c7a 0xd44337877b0efe 0x44408688d30dc2) (w 0x148c6d480ed01ee 0x238c2fd85830a3a 0x2dac458829f0536 0x2bb46d581751082)) (q (w 0x225c6d78d4d118e 0x382a537c9370c0a 0x19b42c086e30d8a 0x17ec5378491091a) (w 0xa7c14d860511c6 0x24dc44b8aed1b56 0x1b941a888b094df 0x26d442086c516d6)))))) (q (q (q (q (q (w 0x1474293848d0cda 0x29bc2c3858b1ae2 0x238c2fd8d4d118e 0x36ac14f829b0c0a) (w 0x24dc44b8aed1b5e 0x1b141a886e494df 0x19b46d4c9b51a9b 0x162c6b8851d091a)) (q (w 0x37ac458816f0b0e 0xa6c30288e30bf6 0x225c5768dab053e 0x379c5378901126e) (w 0x250c6d78a6f1202 0x3c45c0466d805a 0xdf41ca88c702de 0x155448086b10e22))) (q (q (w 0x1814576866d0a92 0x182c44b802d1286 0x1cac488402d8c0e 0x93c4da4605927e) (w 0x225e2f48b528cdb 0x225c4958b0f06b9 0x24dc3028911005a 0x24ac2f485d094df)) (q (w 0xb449b8607156e 0x2872576c6850392 0x1694338824f0066 0x247c3078af314fa) (w 0x2af44958ddf0b82 0x1a2425e8aed1286 0x25b40e483e10d0a 0x3e469a84e509c2)))) (q (q (q (w 0x21d411e8a6f118e 0x238c30485fb048e 0x287649b8605005a 0x29bc46389570c09) (w 0x24441be83331286 0x10c25a9ca1d1202 0x346418244318bd2 0x182c2608a0501ce)) (q (w 0x15bc3588b818c12 0x181448889551286 0x29bc4638a1d1202 0x225c0164a1d96a6) (w 0x225c6e7892a912f 0x10c40164a6f926e 0x19cc129866e96a7 0x1dcc0ec877916ee))) (q (q (w 0x17142e1827500b2 0x18ec34186c70d92 0x1ae45a9892b156e 0x238c2fd8a6f1202) (w 0x287417e802d03f2 0x16456041d9926e 0x165456885a30b86 0x2b0647185fb183e)) (q (w 0x76649f81d90f31 0x12ec24680270ead 0x162c6b88119023a 0x139427080590b0e) (w 0x238c2fd8d350606 0x3e449f8a1d126e 0x1c641c489428607 0x76649f81d9118e))))) (q (q (q (q (w 0x225c49589e50f31 0x24fc4808303118e 0x10c2181c93703b2 0x24fe49587998d6a) (w 0x325c49b802d13ca 0x24020ecc1d90606 0x2c3c537892b0f32 0xc0e49b81d9005a)) (q (w 0x1c4421d84370ae9 0x182c4a186b306fa 0x10ee50e857b0c0e 0x20c0bd8afd147d) (w 0x122c24b8841103e 0x13040b7858b1822 0x90c181843b0aeb 0x7640168211086e))) (q (q (w 0x2a82181c937143a 0x1a1c34282e5021a 0xd345b586e51162 0x59c0ba8bdb1082) (w 0x199410886070c16 0x1b6450e89370af6 0xc9420086b303b2 0x2822200c395005a)) (q (w 0x162c6b88b710a3a 0x29f401984010b0e 0x247c3078595183e 0x240444b892b1bbe) (w 0x250c01688e30bf6 0x24dc50e830312aa 0x10dc121857503b2 0x28740ec802d0422)))) (q (q (q (w 0x148c5604211926e 0xf8c48f860f0dc6 0x2af44958ddf0b82 0xf843428aed1286) (w 0x34d427284e10392 0x91c43a823d01f2 0x28740ec802d0c12 0x8f610888c7126e)) (q (w 0x7640168b0f127d 0x90e11e8901126e 0x2ee46178c011255 0x9c3d786170862) (w 0x147424687c5136a 0x35c408c811d0a36 0x3c41bf85870b16 0x250c358816f070a))) (q (q (w 0xb447185fb0486 0x231c49b8a1d03b2 0xb611e89010422 0xb44aa8de31285) (w 0x844463823d1202 0x112c337402d83b2 0x13454041d98886 0x8f607c8211809e)) (q (w 0x3832121c5550059 0x91e302802d1bb2 0x462181c77b0ee1 0x10c6063840181e6) (w 0x24441ae85670059 0x110c33744379202 0x24aa21dc6150dc6 0xe244b38b810d6a)))))))) (q (q (q (q (q (q (q (w 0xb42a48deb118e 0x15d621b8937048e 0x231a302cdeb086d 0xccc1be86051702) (w 0x15242ba89430d62 0xcce21b8911005a 0x26d2181c30303b9 0x1c0c1c583830876)) (q (w 0x1b0449b88e30bf6 0xb42b08569048e 0x15d44b383b28aeb 0x91c49b802d0a92) (w 0x24dc12386c10692 0xd7419988b1086e 0x156c01642479222 0x91a1aec2470667))) (q (q (w 0xafc56642438486 0x231c0788b5b0232 0xdf41d0816f072a 0x24043588711073e) (w 0x182c1ae89430486 0x91c01685490c0e 0x1ac42aa89008487 0xdf419989430e22)) (q (w 0xb42a486070c16 0x1acc5ee4247848e 0x250c63086070c16 0x90c458824706ba) (w 0x2a4a016c02d0a92 0x100c2dc424381be 0x72418442478812 0xf601e814a8667)))) (q (q (q (w 0x2adc1aec6830b89 0x148c61343b38c76 0x15d60eb8ae0886f 0x17ee13a827d0b89) (w 0x46a302c48b0825 0x81a303c07101ee 0x18261f5804f00b2 0x182e23a84690ce5)) (q (w 0x138a3ccc2550f05 0x207e6e2874707ca 0x2bc2280c5010d1d 0x158c26f884188e2) (w 0x225e038811a90eb 0x1b92458c0590409 0x19bc49a48c78d8a 0x1adc359893291c7))) (q (q (w 0x8d43ce49018632 0x1d143c0423586be 0x1e7625884108f03 0x178420849118bc2) (w 0x17742cc8b14923f 0x24de2dd85f89257 0x24ae490892b1259 0x24fe1d98b3313c9)) (q (w 0x250e4a78b3f1199 0x174a504c02d1659 0x6441244a1d83e2 0xc5c18c838f0726) (w 0x9c1654a3f805a 0x180c300868e8597 0x2a063c6891c94df 0x2a4e23384710cdd))))) (q (q (q (q (w 0x2a862fe8b1f1279 0x258a55ec6c9178d 0x258e0cf82c10332 0x2b0636483350e11) (w 0x34fa566c4670b15 0x2b862ec86510b32 0x1dfa005c00b0d1d 0x387a576c29f0536)) (q (w 0xcf43474b1586a2 0x2cce34386e2965b 0x812458c04f1161 0x22c427180550096) (w 0x2e0601d8d2c96a7 0x1cac48c4bc78b6e 0xba2600c71917bb 0x2202613c19906aa))) (q (q (w 0xc1c18281d10e02 0x1bf431d800a9103 0x1bf638c88b68017 0x2e8a617c5d90b61) (w 0x18b40df40fb81f6 0x31860e883ea9747 0x30ba64bc60d1c29 0x261c4598c2f8b32)) (q (w 0xe424c3c8ab115a 0xb41244391805a 0x204e01688128493 0x287a1b2c02d06c9) (w 0xb452b4a1f805a 0x2b3e0168ace94af 0xe624e6c02d1399 0xb41b34399805a)))) (q (q (q (w 0x23ae01688ea86cf 0xab200bc02d002d 0xb400e42ad805a 0x860168020803b) (w 0xaba5e2c02d1789 0xb43c542af805a 0x269e01689a68f17 0x35224e5c02d1395)) (q (w 0xb41b44d19805a 0x218e016886286d3 0x26e2525c02d1495 0x2f9c49e402d805a) (w 0x193c14d86749373 0xdb45ff4d2d8cde 0xed269fc8bf1072 0x5c41a4d49852e))) (q (q (w 0x2d8c56c86ea9b57 0x9e413a8b4895b3 0x2f5e3a08bd69b5f 0x36ee00b80211001) (w 0x5c6e4c0210fd5 0x372e253849d1a32 0x3766253849d177d 0x5c010801d1005)) (q (w 0x378e04184129bbf 0x1c846f3c71f1225 0x2b663078ad89bd3 0x36ae010801d1b55) (w 0x37ae0d886290b65 0x382600b80210fcd 0x346a705c68705c5 0x746e44d1b8bbe)))))) (q (q (q (q (q (w 0x382c3734dc9802e 0x64c0c782f69c1b 0x22c04686329c2b 0x319270dc14b0df2) (w 0x2acc18c4c658732 0x1bc08e4ab38322 0x387e0798d509c3b 0x3cc711c1690231)) (q (w 0x366e0da8d9a9c4f 0xdc2714c5951a89 0x1812016c02d0562 0x47c2c5837180da) (w 0x8400e80229c57 0x28b44854e2d802e 0x39c59f4a2d9152 0x6444f188549c5f))) (q (q (w 0x115420a49e38326 0x38ce36185069c63 0x36ea704c01d1c11 0xe3c1244dbb803a) (w 0x38de31f86729c6b 0x34f271cc27503b9 0x2d441a4e3b83d2 0x22fc61589169c7b)) (q (w 0x63c61b887e9c7f 0x17cc4d382209c83 0x38d25ccc1b51732 0x190c3834e358726) (w 0x28b651688be9c87 0xb8a722c5930bad 0x190c3384e4784ae 0x35261be8d489c93)))) (q (q (q (w 0x7240f485c51251 0x173a725c6010bfe 0x2e4448c4e4d95b6 0x16e40c580449c9f) (w 0x129c1e984129ca3 0xb3452f8a3e87a7 0x9f412c8bd69ca7 0x395e52e8a569cab)) (q (w 0x2c2a72cc1ad0731 0x397618a8e5b86fa 0x395a72fce3513ad 0x3e408c4e57859a) (w 0x398e0bd83b49cc3 0x367a52aca5514fd 0x1e847244e658e7a 0x32c63548cb09c93))) (q (q (w 0x922733c6870e0d 0xbd417d82cf035a 0x13921b2c3651cd3 0x1c744994e6b87c6) (w 0x39be0ea85c49cdb 0x18546e84e718c7e 0x19d423586709ba3 0x39d60268d729ce7)) (q (w 0x16e273bc42d0c65 0x174273cc62707a2 0x158c7354e7b8c72 0x6dc1ec85b89cd7) (w 0x1a4c2da4e7d8be6 0x7de14181f69cff 0x1af2141c5df19c9 0xd345b74ce58be2))))) (q (q (q (q (w 0x320e0bc8c8296df 0xe8e4d383a318f5 0x3a060c781910431 0x3a0e1f283e31b11) (w 0x39ea742c1d71af9 0x1a0c3844e7b87c2 0xcd412a82349d0f 0x3dc1f28ab49d13)) (q (w 0x258e0ce89629d17 0x3a3627080e7127d 0x1cfa747c73d15d9 0x5e40c24e9182f2) (w 0xcb419388a09d27 0x3a5e25084149d2b 0x174274cc48d0ead 0x2e8c2da4e9b8ca6))) (q (q (w 0x6f42da4ba38b62 0x19c2e94e9d87b2 0x3a861698d3c9d3f 0x27664ec89a7043d) (w 0x346a751c6590b9d 0x2b8a68dc3d9036e 0x39342e94287850e 0x214c71a8d3c9c9b)) (q (w 0x3a9619582cd03d2 0x2e7a753c03f0389 0x214c71a4ea980ee 0x3a6e1f78e9a9d57) (w 0x1abc1248a4b1d45 0x18ae1e8862a9497 0x3a8e3288653177d 0x39ea666c6531999)))) (q (q (q (w 0x1c408e4e7b8392 0x37fe6ff81de9d5b 0x37f2757c65915c5 0x6641714dfd8c7a) (w 0x39e62f58e789d63 0x2f5274dc5e11d35 0x1adc0434eb3888e 0x33362f08ccc810f)) (q (w 0x35a2115c2530455 0x1ae44ef4d698976 0x261e36c898693bf 0x2aca6b5c3bb1ad5) (w 0xcac72b4ab38326 0x2e661958b989caf 0x33021b2ce1506c9 0xad47344e158ab6))) (q (q (w 0x213e17e884e9cd3 0xe8a6d8c3bb1b61 0x17f46e843a3875e 0x383e2fe8e0e9ba3) (w 0x37f2741c3bb1d05 0x7541374dfd8bfe 0x34765f78d1c84df 0x3842a289cf05e9)) (q (w 0x18ec6b54eb586f2 0x9643384eb78c82 0x3aee0e78db09d73 0xb9a3ccc7450f31) (w 0x367c2c34ebd833a 0x23c0a54ebf8e7a 0xc741be870a811f 0x174c2e886a10c72))))))) (q (q (q (q (q (q (w 0x285427083e101ce 0x2c6a760c5530d6e 0x6440ca88830ca2 0x8400b83c69637) (w 0xb4c5254ec3803a 0x7a41cc8d3d0d42 0x3b1e6c889229d8b 0x462764c2c505cd)) (q (w 0x3dc2704ecb81da 0x25be06c896e9d9b 0x2ce2767c16f0801 0xf545068ba3007e) (w 0x2e8e2cc85450bba 0x2a14768c03f09b1 0x1cac48a4ed387be 0x12ec3a38b769dab))) (q (q (w 0x12346b58a15077a 0x3b5e2a982ff0b16 0x3afa76cc4bb1429 0x250447a87ad0922) (w 0x3afe2c3858d0aa6 0x35aa76dc2310b15 0x3adc4ce4edd88e2 0x1e6276fc55309ca)) (q (w 0x9223ccc3350052 0x37c0a54ee183de 0x11bc6b540898112 0x1a34162896d09c6) (w 0x16642ee8a0c9dc7 0x65c0cf890b1dcb 0x46c03a8ee305ce 0x22a407986070b76)))) (q (q (q (w 0x19d2771cecf111e 0x3b8a773c257049a 0x14d45b94ee38e56 0x34de69b821a96e7) (w 0x3022142c2850491 0x6dc5424ee98aa6 0x25945354eeb8b32 0x1c141be86390ba2)) (q (w 0x154c760868512b6 0x120c69b4a6b8d6e 0x259417388e5032e 0x34de0f482bf0d42) (w 0x239458680810785 0x64c35082d51a6e 0xd543c148e58d6e 0x2bec08d4355869e))) (q (q (w 0xe8c10f806d11ca 0x7a435b87290e32 0x29ac45b48e5864a 0x1cac0f488e51152) (w 0xc9455985e90e32 0x239677184db0d6e 0x1e62559c02b0b4d 0x13c17282e704fa)) (q (w 0x25b44ce84bd12b6 0x233c2a984e109ca 0x2314003811b0e32 0x228439588bf01e6) (w 0xb0c172479991ca 0x175c3508d3c91cb 0x256c1f0863906fa 0x1adc27084e5133a))))) (q (q (q (q (w 0x137a69bc56715f7 0x1c2c4ad863915ea 0x18e46518bac92b7 0x3e419980f912d2) (w 0x12f4537877a8667 0xcd40ee8d730ee2 0x9d4014823d04aa 0x25d41838a531392)) (q (w 0xbf400382c11352 0x39ec4ce496981f2 0x328e51b8d3515eb 0x25a273dc0d91069) (w 0x3e416089a9027a 0x4f464c86fc827b 0x4f63cc85bb14a6 0x328a3ccc0d911dd))) (q (q (w 0x462651c55301f2 0x1642724ec182de 0x37b2771c0ff060e 0x1a6434e86bf171a) (w 0xf023aec6bf0eba 0xf6c21e801d0042 0x11143384b8d87be 0x3bb60278d6a9bdb)) (q (w 0x43c272899d08e2 0x3bbe2a980cb01a6 0x1f846ac8ed91ac1 0x3cc69b4d618f7e) (w 0x2bea69bc1e9064a 0x154c0f4832501e6 0x8140cf883a9db3 0x3b7c25c805910ae)))) (q (q (q (w 0x3bc62a984e109ca 0x34c07b810d1dad 0x5bc08e4ef38196 0x3bde28d886e9deb) (w 0x1c402c8a891215 0x12e426b8eb707aa 0x159c6b384e109ca 0x151469b888f01e6)) (q (w 0x31c45f88391226 0x4f406580d301a2 0x160a544c7290e56 0x16428d82070cd6) (w 0x3b7c272899d1de2 0x3b644168ef31dde 0x31c2dd88311086 0x154c06580d301a2))) (q (q (w 0x138425c89c68cd7 0x154c06385bb1de6 0x3b6625c8da49d6f 0x371475f8d610b15) (w 0x3bbc77a80f7021a 0x16ec36c8eb711d2 0x32c06980d10df6 0x1ca433585530e52)) (q (w 0x3b72335c13d1512 0x474272899d00e2 0x358607b8eac9513 0x267423884bb17f1) (w 0x154c2728e9109c2 0x2a2407b8ed69d6f 0x1cac454855502ea 0x3240678d37110a)))))) (q (q (q (q (q (w 0x22cc450813d0b76 0x5bc4544a898cd6 0x1d7276bc72b1d7f 0x219c70d836903de) (w 0x5ec0a58ba30116 0x155476b8a3d101e 0x151469b872b1152 0x22cc544882f06e6)) (q (w 0x2284428813d018e 0xda664c87290cd6 0x12346d8466b9802 0x162c6b8811d009e) (w 0x2e440798d69130a 0x25042dd84db02de 0x1d7633583691292 0x138427185511dd9))) (q (q (w 0x1d7638c875c947b 0x162c6b8804f1d31 0x26146b4886f023a 0x2a26079816f0aaa) (w 0x13c5d1c4670ead 0x21bc08e858b1ae2 0x3cc0b789851ad2 0x136c4a088f51722)) (q (w 0x34c1b486d90e2a 0x4f63ae866b027a 0x1bf2335c5411b55 0x19aa1b4c13d06d2) (w 0x12ec270466b8a6a 0x32123aec55d0dfb 0x72c50c4c85897a 0x11fc00e4d37870e)))) (q (q (q (w 0x3fc5de445188a2 0x229465682e881ff 0x1e143f84bbd833e 0x204e71a88128fe3) (w 0x33b2656c2c11415 0x18941ea85eb197e 0x14d426184d0997f 0x3a660688e609c37)) (q (w 0x32f276bce1f1085 0x7443d84edf81e6 0x3cc4b64eed8582 0x3bc61e48c329ddf) (w 0xc52779c5e11635 0x137a77ac6950d46 0x20c10f4ef98d12 0x398277dc1e10306))) (q (q (w 0x6b41794efd82ea 0xf244454eff8656 0x3c0e70f88389e03 0x29ca218c1690861) (w 0x326445f4f0582ce 0x14d42a08d869e0f 0xc942fa8e809e13 0xcac1794e818576)) (q (w 0x3c2e0c7819306de 0x1342541c1d11505 0x387c4594f0d8782 0x3c4605a80e49e1f) (w 0xf12789c5451071 0xf246344f15887a 0x3c660ba8b689e2f 0x36c278dc5250b19))))) (q (q (q (q (w 0x33c6e24f1d9ae2 0x16545b84f1f9d26 0x31c2791cbf91e43 0x15245344f258a36) (w 0x387c6b48d769e4f 0x2adc3428e8c9e53 0x10040678a889d1b 0x2a260f88d3c8803)) (q (w 0x362a795c1d10765 0x1adc2e64f2d83a2 0x3cc61f884169e5f 0x1742799c63b1e59) (w 0x13940e483e10bba 0xcca79ac0f91a6a 0x18e479a87030bba 0x3ccc486860d0ce2))) (q (q (w 0x296428a4f3581f2 0xec40a58867169a 0x3c6a28aceb501c2 0x35d429748678922) (w 0x3adc78f8bf894b3 0x35c42c582310852 0x8c62a98175174e 0x35d626d87191721)) (q (w 0x3712118c2310f59 0x24d41184eb780ea 0x47403887568463 0x2e1a78fcdc50232) (w 0x3c7e78f8b8780ea 0x1d1a79bc07514f1 0x46408e80c900e2 0x219c2148b871b8a)))) (q (q (q (w 0x1c6447a894102ea 0x152c79cc6d90f5a 0x263279dc5530aa2 0x145279ec63d07c6) (w 0x250228ac3730a8a 0x1b642004f3f85fe 0x1ca444c88951112 0x221c5b583688803)) (q (w 0x138455b80f91126 0x162c6bb84bb0d8e 0x222436c8edb0b0e 0x1c6454e889f112a) (w 0x20b4394889909b6 0x1c6454e8d710802 0x9f4325440189b6 0x15c6d8464b8e0a))) (q (q (w 0x25027a0c4df09c2 0x147c79c4f438e32 0x3c7c2144f398b0e 0x147c2468f3905fe) (w 0x342c2c3858b0462 0x207c6b542318db2 0x46408e80c900e2 0x3c7e5c38dc509c6)) (q (w 0x3692118cf3b0461 0x12346d2cd770976 0x342c36c87ad1e86 0xbfc76d8da49e73) (w 0x342c2c3858b1e72 0x100439482310db2 0x35d46b842319aea 0x1ca444c42318462))))))))) (q (q (q (q (q (q (q (q (w 0x12ac2508bbe8803 0x369634f85b69aeb 0x8c279cc5dd0b61 0x7c42e8423182de) (w 0x1a9417688569e77 0x16642ee8f2e85db 0x42c5044f2f87c2 0x2dda085c2cd0d22)) (q (w 0x3d162c585870a3e 0x1c2a7a3c63b1ac5 0x17fc4714f498716 0x32c3a348e38bfa) (w 0x147c3ab4f4b81a6 0x161c6b884e508ce 0x124c78d4f4d8b16 0x1d3403c8f4d1b3e))) (q (q (w 0x9c064873d0e76 0x35c425d8ba28e9b 0x1394270858b0b0e 0x8f40138b911e7e) (w 0x1b6407c8119023a 0x1c6417e800709b6 0x3c6e3de87769747 0x10525d1c16f1745)) (q (w 0xd9a7a6c5f307aa 0xb34190837718ca 0xf8c6bb43678d66 0x35c470f8d69130a) (w 0x342c79f858b0b0e 0x22ca632c7190db2 0x22dc19287291d1a 0x8c438c8c651142)))) (q (q (q (w 0x3b6c7944c659746 0x161c6b887191266 0x24a445688dd0b16 0x31961b486d918ca) (w 0x3ca603e80810fe9 0x13c3a684bd1765 0x46427084e5004e 0x2aca3a6cd0b023a)) (q (w 0x3192685ca79034a 0x3cc3a64c658aaa 0x7e463282db0e9b 0x29227a7c6d90462) (w 0xc8416683151cb2 0x231472583670d66 0x2e8c1188f4f10e6 0x2e8c236436798ca))) (q (q (w 0x42c38d86f888db 0x65c49087f50b2a 0x3aac61b8d9b01b6 0x1ca41b78c2b10a6) (w 0x298c19085870a36 0x1b642368e410462 0x373c467410b98ca 0x11b61b3810b1746)) (q (w 0x249c0278ab30e95 0x12f4746811709ca 0x1c6e24b84e10d12 0xc4c37c81e71ced) (w 0x65c38d80e71412 0x30dc6cd80c701b6 0xdbc61588531d56 0xc84332836703f2))))) (q (q (q (q (w 0x162c1188c6514c6 0x390408585870a36 0x42e63286d908da 0x42a1b3c5f31419) (w 0x16a2085ccd30aaa 0x1d32236c0290056 0x1b640fc82db118a 0x15545d1823118ca)) (q (w 0x13946b48f1c8e37 0x200c0238edb01e6 0x24a44998c2b01b6 0x3194085871914c6) (w 0x1b647208ea50462 0x155438d8c650462 0x5c1e2410b82de 0x27641c78ea08463))) (q (q (w 0x3b940da83688e37 0x42c6e78c008e9b 0x214e394810b1226 0x214a504ce271091) (w 0x18420848538e56 0x1cac4864ab38836 0x214e08588531747 0x3b2a632c24d166d)) (q (w 0x12a400b4e418196 0xf942724e4b893e 0x12f45584e5981ee 0x5f60be82de9563) (w 0x47216fccc511d1 0x3a860798e7782d2 0x326471380c71c7d 0x30041b485151072)))) (q (q (q (w 0x42c42986d90e52 0x29c61c78a708a2b 0x3a9445f8c991801 0x2194429851506d2) (w 0xda442945158216 0x77e13c81de9c7f 0x37ba28ac72b0a29 0x37be0f483210d6e)) (q (w 0x1ea22d7c5af05f1 0xfdc74b47a9837a 0x130c1e28b0d1b0e 0xcca74bc695098a) (w 0x244c6008f351a92 0x39840b386f30c4a 0x31c17786b7117e 0x205c74b885705da))) (q (q (w 0x244c37886ed16aa 0x65c0c7810b111e 0x16c4312862b0e9a 0x6f42cc85dd07aa) (w 0x14544298ee51c7e 0x34641fb84108217 0x327c70d80db078a 0x6f4085853b1922)) (q (w 0x16c43a6862d1c7e 0x3b941ea85dd031e 0x42e42985150b32 0x34d2176c7410f0d) (w 0x5d42c545158a92 0x1b241c087088c5b 0x1e341e484108ddb 0x1bce28d8bb88de3)))))) (q (q (q (q (q (w 0x24747a1874d9372 0x238c24583f30de2 0x281c45746f191fe 0x225448e85a5033e) (w 0x1c842f485dd121e 0x24a430085fd0de2 0x1bc64a0871f1282 0x1e1e48e819f17dd)) (q (w 0x2c9a429c56f1409 0x40c3f28c9181c6 0x170a6a4c2cd0202 0x13bc1f086010bfe) (w 0x2314260856f0d72 0xf840e48c809c7f 0x18042ff85c30b8a 0x146c4dc4c818d72))) (q (q (w 0x20fc12184c1138e 0x5bc08c8d51018e 0x3a5c6a488ae9d2f 0x40408187e501ce) (w 0x281c52388949a93 0x40408187e5059a 0x13c5ea4a4791fe 0x32c08e878d131a)) (q (w 0x247452388af0232 0x3204073816f1a92 0x17fc2108e3f121e 0x1bc44a088ff118a) (w 0x67c1928894948f 0x1e341e48251115e 0x24723c6c5fd183e 0x149c41f878d0e9a)))) (q (q (q (w 0x231449e89b90a36 0x1c6437888ff148e 0x38fc487474d9282 0x1bc44a088ff0e9a) (w 0x1d3669284f28de3 0x277c1be85490e15 0x17fc2e2478d8626 0x194c5a349df8c02)) (q (w 0x31c29e8cc6948f 0x2d1e6a88119107e 0x22bc5a3815705fd 0x17fc5a44b47863e) (w 0x33fc07387e5168e 0x24f435c84c1140a 0xf426c4b479b1e 0xd6441f80df02fe))) (q (q (w 0x1f941a68b7b115e 0x1d3428d810309d2 0x1b94550870706fa 0x1ae42ff86030bfa) (w 0x33f45a38d8f127a 0x56c08c403d8d72 0xf4378415b82ae 0x1f9201ec8c511fe)) (q (w 0x1d8408181011a1a 0xf601e88c511fe 0x1bc401e854905fd 0x1bec2ad8f3e807b) (w 0xf6378803d121e 0x24920c0c1cb0301 0x3be2274c91711ae 0x287a378cc5b08d2))))) (q (q (q (q (w 0x914094474d8d26 0x3a407787468ec3 0xc944eb4aa18852 0x64c0ca86a4968f) (w 0x1d8600f876098b7 0x922640c06b0639 0x13ba058ce350162 0x3945a14cc787da)) (q (w 0x331a692c4c11a1a 0x6447704cc78ada 0x390a6a4c5990bae 0x1dc6df4e3f8716) (w 0xf043c589109b7f 0x8400b8c391bbe 0x1a445bf4ddf803a 0x3a5e008810496ff))) (q (q (w 0x3a962ab86410e15 0x20a450285090f15 0x40c08083c09db7 0x185c3078d829dc3) (w 0x47401381189b07 0x12d415b80a6804f 0x2e5e5cb8934856f 0x136426a850b0a8d)) (q (w 0x2e3429c84d09df3 0x3ac61ab8eb09e3b 0x3cd60de8b171509 0x80c22182551369) (w 0x14a45eb4f3f8cea 0x3cfe79f829f136a 0x474026804f0b8d 0x4040624f4397c6)))) (q (q (q (w 0x13ba7a7c4c905aa 0x8a7a8c6970d46 0x3d4e28d852704a2 0x3d560638efd1861) (w 0x188e3c287f30c45 0x16d23f9c49116f9 0x1b0c6e84b7d8bb6 0x6bc10b4f578d8a)) (q (w 0x3d6e05a81069eb3 0x3d761958a571cd1 0xfcc0c881950ba5 0x36aa7afc8610d6a) (w 0x229a7b0c5730ae2 0x1eec3bf4f638216 0x2cdc549824d07d2 0x94c1014f65983e))) (q (q (w 0x2c627b3c19b183e 0x316a58cc1950322 0x1b2e3658f698982 0x1baa58cc3f31631) (w 0xf242d084d90a36 0x1b2e35886ca9ed7 0x6540c785eb1419 0x3dbe1c489669edb)) (q (w 0x3dc64288c3105f1 0x18d40ca818f154d 0x6540c782390b66 0x3dce1ac8b58954f) (w 0xa9259ac36d1669 0x3dd613982ed85da 0x148c4da8d4d1ee1 0x1b94371834d0a4e))))))) (q (q (q (q (q (q (w 0x216c0c7801b0326 0xe043cd4f7190e6 0x2c642428b829eef 0x9d43638e0e9ef3) (w 0x168c38289e5157a 0x1fa41e485950766 0x161c28d8bb909a2 0x130442d854902de)) (q (w 0x3de4401863b08ca 0x3de600d8015003e 0x13bc27886b90209 0x220c26083ed1ef2) (w 0x5408587fb0d96 0x20d2365c01b003e 0x20041a684bf1392 0x31c31986b90df2))) (q (q (w 0x1b344df8bb91ed2 0x3444365843d0a6a 0x1b6411f82390cca 0x7c00a810b0ff6) (w 0x286c1f446cb8036 0x171461185c29437 0x149c61682f89847 0x3da60c781930dd6)) (q (w 0x1b2c43f860f018e 0x3de41a682f89ef3 0x31c0c7819310a2 0x16a428d8aa89ef3) (w 0x3dac5fe4aa996c6 0x183c7bc8aa905c2 0x2aa606386cb10fe 0x10a461fc51d187d)))) (q (q (q (w 0x215c25c8951103e 0x183431a843f08be 0xf5443088030b6e 0x34c0658ce71dca) (w 0x6c00a801f0472 0x21cc42d8195031e 0x30b24a8c0c710fe 0x16dc30686eb0a4e)) (q (w 0xd3443f819507aa 0x30b60c7819305f2 0x2aa4434895110a2 0x25463658665018e) (w 0x12345bb8f1f10c1 0x163434286c31772 0x149c0ba86e308be 0x16dc618860d0c6a))) (q (q (w 0x17cc3f383d5185a 0x63c11c8665154e 0x21fc439885b032a 0x6c00f80150d96) (w 0x1a1c36f82e4954f 0x123414d8f708dbf 0xd246fe866f0ce2 0x2184437851d0dbe)) (q (w 0x10fc22f8bb91a9a 0x1f9c2db860d0c6a 0x3b941b383d51006 0x6540c782390cca) (w 0x2544365887f10b6 0x7c00a8aa7106a 0x3da211cc8690036 0x63c0c982f9069a))))) (q (q (q (q (w 0xc7c5828882954f 0x3d542938801163e 0x6440c98aa71862 0x6c00f8015140e) (w 0x16743f3885d10a2 0x21fc4a882390c1e 0x6c00f80150d96 0xd447388782954f)) (q (w 0x26a44e485950346 0x17a441a88011006 0x85c10d832b064a 0x202c03c82b90e9e) (w 0x21fc4398191031e 0x5411c89510d96 0x2a9c0fc801b003e 0x5e408c407980da))) (q (q (w 0x2544074800900f2 0x264a880e90236 0x86c59d85e910d9 0x1d2c15c804d009e) (w 0x46c0bc806d1016 0x6c00a801f0232 0x7e442d8191031e 0x19bc28e8ba08e9f)) (q (w 0x125c21b8c830b16 0x12c088874700f2 0x243a7887310b6 0x1b2c43f860f154e) (w 0x47a004c9510472 0x2544004807982de 0x2423680788013 0x21fc4a882390c1e)))) (q (q (q (w 0x2abc45c40098d96 0x32c6be4079834a 0x14f426c423981a6 0x1b2e29e80e488db) (w 0x21923a7c56d19f9 0x21a24a8c0090e56 0x1b9c28d8af31772 0x2aa643f86bf154f)) (q (w 0x1ac444186c1154d 0x2a9e4a8887f069a 0x13045538aa918b5 0x371a4a8c951069a) (w 0x2bcc37288690c1a 0x31c713802290d3 0x63c0c983a705ee 0x6c00a895110c2))) (q (q (w 0x10c417c4aa7803e 0x8c0c78193154e 0x2a9e00d801f002a 0x7c00a81690045) (w 0x64c1384aa98036 0x1d444004271831e 0x9c415a8aa9063e 0x5455387fb12a2)) (q (w 0x2faa138c01b003e 0x64c59a42b58a7a 0x3b32138c271031e 0x14ac3a284bb0aba) (w 0x1f7c06980d10196 0x6540c788688fbf 0x42c43f88830d82 0x1adc083831c90d3)))))) (q (q (q (q (q (w 0x136c0c881931cb6 0x7c085887f1106 0x2bbc43f49518036 0x220c4a888010216) (w 0x21b400a801f0036 0x19cc245859092a3 0x10ec2a48d6d0f42 0x14f44a8863b161e)) (q (w 0xd641a8882b02fe 0x220c360886906ae 0x24432887310b6 0x42c43f8271106a) (w 0x1c8400d801f002a 0x219242dc00910ca 0x220a434c0090e42 0x9c441a886919f2))) (q (q (w 0x254600d801f002a 0x1b5c553c533193d 0x21a412284c118b6 0x24432872b0d72) (w 0x216c3fd89511002 0x254600a801f0036 0x2b441c580591ec9 0x200c31d8967173a)) (q (w 0x8fc66a86611632 0x146c3078d4d10e6 0xd64415817f14fe 0x1fec4a887e915e6) (w 0x21a444186c110b6 0x21fc13888350cca 0x7c00d80150e56 0x104a004c00910ca)))) (q (q (q (w 0x13d2112c4ef044a 0x9c600483c50786 0x200242dc4b31bc5 0x11bc70748698712) (w 0x122c3f4866f173a 0xedc20b84130be6 0x18ec00483c30782 0x1b419c811a90e7)) (q (w 0xf0479987e710e6 0x13c40738009078a 0xce62a480090786 0x308c3f3868b1101) (w 0x1e142d887bd0be6 0x183430b81590f06 0x349c3f586e314fe 0x14142a684fd1b0e))) (q (q (w 0x13c407383390846 0x1f941e385490e02 0x136c1e283c30782 0x2421684390866) (w 0x1ae440083870702 0x56635a88030c76 0x19cc0bc87890549 0x184c2468b710ef6)) (q (w 0x18344cb87e91c1e 0xf041db87e5078e 0x286a19cc7e70012 0xce43378a930922) (w 0x1b1c39585c31b0e 0x2adc0eb87eb0d06 0x1f941d98f2b161e 0xe1c1c084db076e))))) (q (q (q (q (w 0x200c31d86b91002 0x10cc21c81590d6a 0x1faa0acc009085a 0xa3433043399a4e) (w 0x3792211c5d30b9a 0xb141618aed00e2 0x67c6c88a25040a 0x14841288e2c89fb)) (q (w 0x2bcc6cb851b1e7e 0x1fac360860f14fe 0x361c1c1838b1a4e 0xedc3f28835140e) (w 0x10e426d83c50782 0x7a43f381c9085a 0x108c2ee87e910d2 0xf0c21986fb02b2))) (q (q (w 0x94633283c70012 0x1364209858f0aed 0x814063806d1706 0x1f94128819f09fa) (w 0x1fa41e08439076e 0x1bec0ac84230bba 0xf1c00483c30866 0x7a43f381c90cca)) (q (w 0xce42bb425190d2 0xf04277854915e2 0x175c31c8439078a 0x10cc37d815904a2) (w 0x9461e380090786 0x33f2211c7bb1845 0x241e18af10a92 0x944401863b02b2)))) (q (q (q (w 0x13f439587ea89fb 0x10b42198db70b1f 0x1d5a309c0090872 0x161c6b88b71004e) (w 0x170c02c816f0232 0xecc55b86830d8e 0x1f9427c80e70c26 0x5641e283c3076e)) (q (w 0x13f412888030c76 0x10b4219858f1b0e 0x163c2bb80090872 0x1bec00484330872) (w 0xc1407384f082b3 0x1ae440087070d0e 0x18ec4f285490786 0x56435a88030012))) (q (q (w 0x15dc66b87ea84a3 0x10cc1e0854912aa 0x240ac86fb0872 0xf141e1825109de) (w 0x1b411241598012 0x9c4128c0e7023a 0x1ac41e283c30782 0x1fbc2b78d8702de)) (q (w 0x10b4219843902b2 0x94427a42718012 0xf0c13884ee84a3 0x1fbc3588009078a) (w 0x31c57f415982b2 0x14f40728cec84e3 0xece00483c5193e 0xf0442e80c708d9)))))))) (q (q (q (q (q (q (q (w 0x2d641ac8e2d0c1e 0x10b416d83b30fd2 0xece00484330872 0xce227cc53d09a1) (w 0x241e283c10766 0xece307885c8673 0x13f600483c51e19 0x361c0ac8a6d1dee)) (q (w 0x10e421684330672 0x296c20a43398012 0x163e40584b702f2 0x19bc33a80ad1ee9) (w 0x26404184150916 0xf043f286650b1e 0x35346c387e70786 0x29b408587eb0c1e))) (q (q (w 0x10e4216843302b2 0x3b43a5458f8012 0x165408f81191e86 0x361c1db809902de) (w 0x163c2f4880300f2 0x1fac30783390fce 0x10cc0ac8a6d0216 0x1e60048439085a)) (q (w 0xa7415085511369 0x10dc33a858b0a3a 0xa860bc84971906 0xd241ab81a31c15) (w 0xa8403c880a8b1f 0x35341db87e51b0e 0x10cc0ac8a6d0c1e 0x1e60048439085a)))) (q (q (q (w 0x104420b8083096d 0x17cc03c87e88543 0x1994150810b0fd6 0x56453683c30782) (w 0x2421684330872 0x1b2c06383390fce 0xb6c1e283c109aa 0x30c203cc00909fa)) (q (w 0xf0426a80c71c4e 0x29b403c8835078a 0x10e4216843302b2 0xd146f040798012) (w 0x34454741598482 0x39244da42a186b2 0x14a4290835306b6 0x12ec33484de8673))) (q (q (w 0x13f62b68cfe868b 0x138a309c56b19fd 0x145c01046cb8d0a 0x1c062cc83f90d4a) (w 0x1d5e166831f164d 0x21a65a084c5068d 0x287a439cc991299 0x2206208887190e2)) (q (w 0x11540df80370829 0x254650f85b104ca 0x1e146e8835b0dc9 0xb3418f8d5e932f) (w 0x365c19c8af29437 0xce630786c1163e 0x2eca536c0cb0e75 0xbf400380fb12ea))))) (q (q (q (q (w 0x30e400b807881f7 0x129c68c80211553 0x2bfe5078a0a955f 0x135258ccd5b1291) (w 0x1cbc58c4b2795aa 0x24cc0cb89910b2a 0x6d4493832f1962 0x2cd606381169633)) (q (w 0x2c664a68b19116d 0x24225d0c6a91935 0x1364260851b10de 0x1cc4639891909aa) (w 0xbc64a6826105e2 0x291a616c5230b19 0xcb445b4a4787f2 0x3a8c24f8d8098b7))) (q (q (w 0x12d44134c9b90c6 0x3e45394cb18836 0x349c4fb82f49a4f 0x27de45b80f903a2) (w 0x25344fb8ba11265 0x31bc50349f7913e 0x149c4374d279212 0x38442489951ab7)) (q (w 0x27dc46782cd05ea 0xbc462d889f1a4e 0x27de4a688b71632 0xab4205840f179d) (w 0x1a8c16784d519da 0x3844d282f50d7a 0x5e44248827065a 0x220c4fb816702ea)))) (q (q (q (w 0x253445b8b1905e2 0x103e607894e85e3 0x253417887311231 0x10c2d681c485e3) (w 0x27de1ea81c48b5b 0x2c66068835905d1 0x96c413817b1789 0x17bc0e081c516aa)) (q (w 0x1cbc4a4889f032e 0x2d545e28826979f 0x227c0cb859d038a 0x303e06382e6978b) (w 0xf5450f869f19da 0x233c1608bc5124e 0x65c19383b1075e 0x2f3c39789490db2))) (q (q (w 0xf5450f4bc585b6 0x1a4c6c28e03124e 0x25245e78bc50d7a 0x1b6444f82db0e5e) (w 0x2c6442485370a86 0x2f164a68991032e 0x27de2688cb513ed 0x16b42f78ea709b1)) (q (w 0x2f3e0218ed08b5b 0x16b462dc3d519b9 0x16b65e781c513ee 0x27de4a682db178a) (w 0x33b25e1c17b1785 0x65c4d44bc598b6 0x349e0658d7298b7 0x10c6afc03f09a9)))))) (q (q (q (q (q (w 0x134a6dbc4c11afb 0x161c28d8c0f981e 0x1ab45c888cf0582 0x371e0b786950d56) (w 0x323a6f0c5f70d79 0x371c6f04de382de 0x65c19887311232 0xbc617889f7129a)) (q (w 0x249a4fbc0d11351 0x371e4a789491456 0x4126f2c7a509e1 0x104c05a86b900ba) (w 0x2efc6ec84f7198e 0x220c4d085330f16 0x1d7c08c4dd98982 0x253a3afc1751c56))) (q (q (w 0x3b6c424854106b2 0x2bf43f780b501b2 0xba44d488cf0d72 0x382e06384c11106) (w 0x21243f783f50ebd 0x382c45b80e101b6 0xf540cb8dd91232 0x339c01f80c71772)) (q (w 0x14242408b8c9bb3 0x1ad42608c5509ea 0x173424284ee9c17 0x5bc48c4e2b8d6a) (w 0x2e260808b889c5b 0x712621ce9f1885 0x130426d8a071afa 0x14dc00b4d7d913e)))) (q (q (q (w 0xfe455f4e5b8a86 0x14cc00b4abf8d6a 0x268274fcbcf0a72 0x35045df4ea38982) (w 0x35f448c8abf1d46 0x2b542684d7d8982 0x2c9a56ac9270982 0x14f4424816914e6)) (q (w 0x249c260819715aa 0x2b566be893301ce 0x2efc7488bc3104d 0xd6442485430a6e) (w 0x2c9e28d80e71c1a 0x253c2a28cbd1091 0x22dc0e0825b164e 0x39c5a6889f032e))) (q (q (w 0x70601b8ad51232 0x2f3a593c4db140d 0x246444f8b270382 0x281c0e241c195aa) (w 0x2b5448c81c1164f 0x24ca0e0c89f09b6 0x136c5934ad596ae 0x2ab2593cdd9113e)) (q (w 0x36dc5934d7d8086 0x357e2608d5e964f 0x2efc3f7856d07f5 0x135429c853301b6) (w 0x13046af81c509a2 0x220c62a8ad4838b 0x15ac4d0886287f7 0x13040cb83fb0ada))))) (q (q (q (q (w 0x71402183c9124e 0x37640e08b271232 0x1a5c06287ee8383 0x143c27884f307ea) (w 0x15dc27941c58a12 0x2b521fdc42b085e 0x2c9e49385091706 0x3156493819715a9)) (q (w 0x121420c820d0ba1 0x31545c185e908fa 0x134c593878b10c6 0x13040cb8883079e) (w 0x34a2106c0430792 0x21244fb88cf064a 0x26f406c80b9116e 0x1ad427a83fd0fde))) (q (q (w 0x10c26081971106 0x249c0cb8ad5041a 0x218e6ec81c10792 0x8324fbcad5124d) (w 0x384424816914e6 0x3b844678c5b116e 0x834063886301ce 0x7046ec88830086)) (q (w 0x31c0e284d8841b 0x5e408e811f01ce 0x12c42548bbf1232 0x7162608411093e) (w 0x218e11b89e91b01 0x101c4318c49038d 0x209c3f781c507e6 0x1b401b808300fa)))) (q (q (q (w 0x16320e2c5f50982 0x5e44d481d71d66 0x96c10f8325119e 0x2a462488b7038e) (w 0x246449981970fde 0xd5442444078392 0x146c29b87b31c1a 0x6cc5e783cd116e)) (q (w 0x112413c8407004a 0x169c2d285c7131a 0x2efc2ca8e1b129e 0x12d42548933104e) (w 0xfb41f983f50916 0x105c20d8ce307c2 0x65c4a085f5038a 0x70410689270982))) (q (q (w 0x20a426a41c59bb2 0x17a420b807d0fde 0xd5626086b507e6 0x2122203c40f1291) (w 0x24643c585450ebe 0x335c70d895d09a2 0x24cc26a80c7080e 0x220c0e28d5f06aa)) (q (w 0x83449384c1032e 0x1fba0e0cdd90382 0xc540e2c9bb03ce 0x83616688831cae) (w 0x101c08e806d13e9 0x834499831102d2 0x6cc4938e351bde 0x65c44181b5035a))))))) (w 0x212418f80e70216 0x20d96d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(4,1335409),(5,1000293939306824141793743487026),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,2147663877),(22,5172484921763444374412338683682966),(30,7181353014),(32,7342691439533838475398),(60,80273342496881),(67,8892375605650314944687),(68,8117414157133615865989),(71,544753163818933820264635596944),(73,55528558764037),(75,113261375840399),(81,62871706505693199774892168),(86,68726255132717),(88,609136321657502892105049325718),(97,132506520838351),(106,108312969494662),(107,846777897163399315),(125,26296424220596698611761156),(127,391843407506776071),(132,14362787991),(133,2072663),(151,8560253110688288637014),(154,9408924972110560551080),(158,1139537711398051893),(161,66498963579883003948712076),(172,621520257145511745897668952232),(173,6375858196),(176,220702222412103702),(181,85771571437601),(187,3579091739247529664529),(190,1013431976714281105),(192,2150098843603716459575852614696964),(194,22542136016913),(195,224307217989731),(196,216060880781411),(197,138554573168781),(198,136904097587350),(211,10773132750418941878276),(212,10773348923201055662084),(213,139105000063133),(223,810742502202318980),(224,139652406485118),(225,1026915284316102788),(226,5152197560399635616514336124600446),(227,1026919682631049348),(230,508963389318750249),(233,463926292795170823),(236,62129789706317),(237,10847144912193109426215),(238,10847144907794660253702),(239,10847185470978571689990),(249,819750800968704134),(250,1035923583082487942),(251,1035927981732978822),(253,4058770141607484596265),(262,628928854991703102673224974423),(263,9187550532977523703905),(264,391843405627465735),(274,609131486839735713014007734304),(275,9298167939327006572692),(277,37480832969660160073408558),(280,65894242622850079749456006),(282,37480611392548597035008028),(284,262463237744585288282276012038),(286,47832446869511),(289,125908846616709),(291,1062975419496824969),(292,102266259734690),(296,74356870952116175904710688),(311,56628540219439),(312,13154099221),(315,30239925592079),(317,14765629588),(321,69823915520293541906776200),(322,860289795288826018),(323,8560329707621518287023),(329,131957436235919),(332,30239321489415),(336,68725651185693),(339,968378385771700374),(341,8892371076208741654664),(342,102266460979345),(343,132503634845858),(346,123709488013469),(347,8892109854234201129096),(357,22542538678277),(363,9408947487359112798355),(364,837769598330101906),(367,131949919002691),(374,32038674262801896899411984),(376,139649050722424),(383,8523702366),(385,262474118076930293647676858374),(390,118210789040263),(393,855785096552431766),(397,15503908959),(409,8560329651539981877303),(412,38388006967747942472499229),(413,74961592138865116760277112),(418,563009333156831302),(419,1108009767241474203),(420,563017031214342189),(430,67627347927078),(434,6789217066326523355284),(435,125909249368228),(436,139103724535895),(440,108864805150729),(442,563012082607030332),(445,55529833930793),(456,140200551743650),(460,1148522920622260386),(461,127558718480548),(465,9076622340315030012066),(473,4612194980714175078420),(475,80273342496835),(479,7932928714643804070023),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(486,178125984538628),(489,1013422629388877957),(499,1468229559387799623),(500,1468220762757849094),(501,1468229558850871302),(509,76775866352537745818755222),(511,1035945575865442438),(512,139099496120360),(515,76776087785475288922365988),(529,14647210247115820941390),(532,15053020595190753755202),(534,923326993851793540),(536,9999933469),(537,932334193106534532),(539,563003284902903825),(540,986377388634980484),(541,563017031214809165),(542,119860593524899),(552,1076480171736342663),(556,14094540948),(558,15053034108739421585474),(566,123708212748436),(569,38387453479846891496267846),(571,968383332164452484),(572,563012082741321796),(579,563000534513369133),(583,9297974246605583335548),(607,103915996954748),(627,1044962121103302792),(628,9298244455434923311200),(632,122060220711062),(635,123709488226454),(636,123709152592029),(638,9076811512392852299911),(640,441403896880578610),(650,1004350549350727702),(671,15369732244),(698,56630687752199),(708,8560172009060684791828),(711,563012082606710829),(715,101167217836179),(717,15436906723),(725,1040432681274720431),(726,1121517265575280805),(727,71637304308265030409142420),(744,1071984270166769830),(746,8523422683936004055175),(765,56631426015279),(770,108864805601361),(771,47831507435527),(772,12027736546106338050089),(773,62128782958640),(777,9076811514592211124359),(783,14315177864286972772396),(784,13429788193594314162220),(785,307042076882518952194490089516),(789,1139538264443338957),(790,53332622835741),(791,71637304344289428509073540),(792,1135039063399366828),(793,1080994217999302828),(794,1135039063399170220),(795,1135037413527748780),(805,906210496653181138927253831743),(806,13503584177088541343790),(807,13503584176538181550126),(813,1144046262788341966),(814,1144046262788341934),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(820,68726725271643),(821,1139532215585505332),(822,2150158270771006118243477641109550),(831,549493036447842323),(869,67625804152854),(875,1144052860663316666),(877,69827176439870),(878,4612240016713468903485),(879,563017579627978772),(886,69825297080375),(887,140202162667727),(888,463918595811434566),(889,15369691229),(894,51683154124822),(896,40878446674046132131719805835955888275),(902,9150553435095270719608),(907,138003609215111),(909,70126220762173494038675592),(918,130857387729111),(923,1751936540138848260),(924,8523276326),(925,1769950938648330244),(926,1787965337157812228),(927,22542136033297),(928,1751958533056086060),(929,122608365330557),(930,1823994134176776196),(931,1842008532686258180),(932,7748447747163028619411),(933,19948751844240868136501252),(934,76171440408285519812329668),(935,1108009217821368518),(936,3691249684),(937,55531578957860),(939,1031424932129702021),(940,14765162643),(941,15089787958355189424134),(942,69825095983126),(943,7932991772179975872532),(944,10940022939),(946,3318043),(947,3350811),(949,3252517),(951,3350821),(953,262460819745340580137078677510),(954,3285287),(956,3350823),(957,1769972931565568044),(958,262462330902642123870004674578),(959,1783483730447679532),(960,163425616602537183589726994436),(961,1819512527466643500),(962,1842030525603495980),(963,125351506649129),(965,8043748802220791185540),(966,64986552030355444596727918),(968,3350833),(969,14352044320389790793794),(970,14499618272979467206722),(971,14794766178158820032578),(972,9150292207624044707960),(973,69826370846779),(974,1085495068646228164),(976,69827176046639),(978,1004416529646256264),(980,1062975421308903557),(982,8456732784),(983,3252549),(984,3691397158),(987,2679109),(989,3252551),(990,3318087),(992,14942340130748496445506),(993,1801489334743490578),(994,14610298737421724516418),(995,1837518131762454546),(996,68726255394893),(997,563017030409265229),(1002,8117396154281387950228),(1003,69825498677280),(1004,2271899778577775274351287710793772),(1007,8214690355266556165292224770646037),(1009,1116968032187777040),(1010,80273342496875),(1011,756685010740740136),(1012,1026900988382969956),(1013,1134987379439861884),(1015,1143994578694602878),(1016,277332120402588641210264829996),(1017,508967237811183693),(1018,1080944183911415920),(1020,1652857348336697348),(1021,963850593599782998),(1024,819735405523927094),(1025,1035908187637710950),(1026,1008886589873487968),(1028,9150242661430939549736),(1029,657604719426961424),(1033,8523224525002107011222),(1039,123616465476733269268643844),(1050,810728206269186100),(1056,572025878461669447),(1061,454893802491289620),(1063,64987068543702455215636612),(1065,1148553160010948758),(1067,125908847050900),(1068,54429382639636),(1069,1013418780964233361),(1070,486444288650321940),(1071,1823994134915096582),(1075,508960089374457885),(1076,9076816000597370257555),(1077,47832715681845),(1079,6510313559),(1080,76171182117838041390915780),(1081,1144050652847726647),(1082,572025877991931983),(1083,218258158952452),(1086,32039854985043497856811012),(1088,76171182117838041390825668),(1093,486444289657053225),(1099,22541464928263),(1106,454900949786730537),(1112,39035414544391),(1116,454892702778163205),(1117,1008928926910300366),(1123,68726724984891),(1129,2150098844208105591415721020260358),(1131,132506520920200),(1133,1117012568181407864),(1135,8560329705973257527462),(1137,16107003984),(1138,32989308690452),(1139,56627600588807),(1141,77075810226508334890238102),(1143,1116972980930379896),(1145,1085491218543353992),(1147,572024229395554336),(1152,55617340012335922936791142),(1160,1085494518890414276),(1167,1085494517749563588),(1173,77077876329391983673786468),(1179,9150666052578913353831),(1181,26391030841361),(1183,55617339886213690410459230),(1185,9297974247153996890166),(1192,41875550220003123967781196619742249125),(1193,6936804533563372576901),(1194,69827377741886),(1195,69827377741879),(1196,6383316631413488566420),(1197,609136323133165828765366542398),(1198,16980263117),(1199,69827377766455),(1200,563003286044123168),(1201,21103644531929143198848045331077283846),(1202,1071984270166614182),(1203,572025879736934462),(1204,3763527634444456624148),(1205,572008833883758614),(1206,51682885394454),(1207,16979828883),(1208,16846127252),(1209,34088551882774),(1210,47832917008437),(1211,1148539965200285846),(1212,69827377725500),(1213,6936791021115222950025),(1214,47834259308599),(1215,14094073989),(1216,14094344325),(1217,3691249672),(1218,6510272582),(1219,76471790025011701868167220),(1220,138555176222816),(1221,16711123040),(1222,60480052568134),(1223,139654687867004),(1224,16711139452),(1225,13540387581146570522690),(1226,8456732792),(1227,556722723944823243670832252445381093605405),(1228,9076843046387410722982),(1229,127008023134358),(1230,572017632124526614),(1231,9076626847213796114495),(1232,15101214925),(1233,122060220317831),(1234,1112492474403037332),(1235,102266461036706),(1236,30240126828564),(1237,1139548159443697773),(1238,9408979024651467792504),(1239,136905774579798),(1240,463901001544704022),(1241,16711606441),(1242,262470492037476332793191841836),(1243,3800452665381587591190),(1244,16912310364),(1245,103366442524819),(1246,896315842521899142),(1247,14765711508),(1248,9408695262688423854230),(1249,9076653869361651695763),(1250,8855473082259450224692),(1251,139102315061396),(1252,32989040254996),(1253,9187519006129790566568),(1254,105015844151461),(1255,14765416596),(1256,120959433678995),(1257,13758603411),(1258,828762948898201733),(1259,7010591510958125162646),(1260,8560127020898335375496),(1261,15503909014),(1262,69825498669118),(1263,7181492262),(1264,1071984270166909094),(1265,1148519070989205558),(1266,572019281996005438),(1267,1040432680804884615),(1269,9224371956933029240979),(1270,1044934630963486856),(1271,572008835561537558),(1272,7932928714643804045462),(1273,5839044627),(1274,1085468676608802952),(1275,9371981942711529275428),(1276,572025878662783005),(1277,454896551270359060),(1278,563017030140657693),(1279,9076816019291618558130),(1280,13758603412),(1281,121504424476732),(1282,135254830145686),(1283,1026920227353051177),(1284,1144000075715502100),(1285,454896551270432809),(1286,127558718603428),(1287,68725651243059),(1288,136905708339381),(1289,105007051849766),(1290,572010484829143110),(1291,2271904730338006202848682145497134),(1292,34088551882790),(1293,140200014946439),(1294,74357498236005667501957255),(1295,76171182117838041390874820),(1296,623994324093810174514053849224),(1297,32989040255012),(1298,454892702644117542),(1299,115461875015701),(1300,563012082607030308),(1301,563012082606768164),(1302,67706081564503874487107636),(1303,69825498578976),(1304,9224412492627606724791),(1305,8855464076159572877366),(1306,1148555905367113890),(1307,572010484829044791),(1308,30240126844950),(1309,5838733320),(1310,252569087675446006927650267140),(1311,9076626847213796294806),(1312,114905475416096),(1313,10133700628),(1314,563017029805252677),(1315,74357830281905344760963279),(1316,846777897297813668),(1317,631419546256495266526410383522),(1318,7010609525905987731601),(1319,33539064520742),(1320,53332488618001),(1321,47832446959624),(1322,4612194984565687418948),(1323,103915996954786),(1324,307041169708493860410606764060),(1325,9194176532),(1326,9076626847213796319401),(1327,828761849185280148),(1328,1108009218089869510),(1329,100617462030469),(1330,56629010030633),(1331,69825297104947),(1332,53332622934045),(1333,70126220757660545743331415),(1334,14499438108649581494276),(1335,7181320242),(1336,1126003273486491802),(1337,9999482902),(1338,97926976340410231442186276),(1339,1121513967375269942),(1340,29139205685253),(1341,14765711381),(1342,563012082607079492),(1343,563017031214735452),(1344,15301697604),(1345,463918595073040425),(1346,1044961022799282309),(1347,342311506978865158),(1348,8523251547150365376647),(1349,29139205857288),(1350,13355458647),(1351,563000534983155732),(1352,136901412503606),(1353,62129655373895),(1354,140202094755926),(1355,68723033915421),(1356,68723168157725),(1357,8117513256110117003314),(1358,9371909852130196578344),(1359,1126035161940942995),(1360,32039854985043497655132164),(1361,262470492332655769768214151186),(1362,572024230469419055),(1363,125909182669010),(1364,8855419053362740609158),(1365,1044949475913932933),(1366,14430011540),(1367,1080987620258488526),(1368,6308945939),(1369,127557309071495),(1370,495452589698629654),(1371,572024230469492830),(1372,14362534021),(1373,7748515297857360601148),(1374,8523595835),(1375,1040455223410835663),(1376,69825297096763),(1377,118210789040275),(1378,135254360244374),(1379,139654150996064),(1380,83015275544584),(1381,8117513257767505510534),(1382,436900846203625504),(1383,103915527094429),(1384,60480052568102),(1385,136905708314808),(1387,9076694401758298259591),(1388,55617266090229096805867612),(1389,1144046262788087982),(1390,314470321470415540720478142508),(1391,7010591509858680570013),(1392,1148550411634647238),(1393,8781695141208258961583),(1394,569516195697485668369336287366),(1395,495452588557656105),(1396,4685981958109665878057),(1397,572019281996062758),(1398,14610330271413866733609),(1399,69827377684535),(1400,69827377872990),(1401,563017031214735420),(1402,574473998380395573308752715798),(1403,1144052852139483223),(1404,1144052858179518559),(1405,571983915489803958286568579094),(1406,118211594346631),(1407,4612140932571314167849),(1408,136904701681848),(1409,8523251547150365376687),(1410,1148519072331612326),(1411,6936804533563976507539),(1412,114362968227976),(1413,69827377684542),(1414,9076843046387410083975),(1415,572025879736934494),(1416,8560320698771720708229),(1417,1022420481855627428),(1418,68723436593188),(1419,1022418282630906004),(1420,68723033800733),(1421,1085495069048594558),(1422,1013430327111630998),(1423,69827377856604),(1424,8523224525002509566087),(1425,9372026932528314458153),(1426,9408956502805039865976),(1428,9076874545743393079471),(1429,4686036006804967399511),(1430,441397847687389234),(1431,572019281995890736),(1432,1044962121102721159),(1433,68726725247027),(1434,81915763933192),(1435,572019282331623472),(1436,66497856797758229383905413),(1437,56631627399206),(1438,572025879535558743),(1439,140200014946454),(1440,99516138307731),(1441,139103322128532),(1442,1085495068914893005),(1443,855784546259771542),(1444,69827377872958),(1445,114362363740231),(1446,125355601207437),(1447,136904768676024),(1448,68725987065885),(1449,391858250309730311),(1450,62125158727697),(1451,56631627382820),(1452,4612194980714644938793),(1453,4161200178),(1454,7047444454062500708488),(1455,846777897163571333),(1456,9408965508355497582782),(1457,563009333827960868),(1458,508960090381459488),(1459,2150190453584585897409895756611588),(1460,9999482888),(1461,12282405021),(1462,1787965339640979460),(1463,828759099197349949),(1464,463924644199129120),(1465,1139547059999326328),(1466,936862535100989575),(1467,123314603042287727034376258),(1468,138553766846531),(1469,120960373399685),(1470,9187519006130528878756),(1471,138003139313814),(1472,98967322140813),(1473,15503966423),(1474,968383331761438748),(1475,22542136090629),(1476,9371914363979785339006),(1477,53332488708128),(1478,125908712800453),(1479,47832447107091),(1480,139652338819167),(1481,8523595831),(1482,129757943210148),(1483,16107003952),(1484,1031423831812882568),(1485,463924642386993193),(1486,572019281996062790),(1487,15944260919304),(1488,16711999672),(1489,139103656788064),(1490,4161200147),(1491,572010485097168925),(1492,103366375415972),(1493,77078171589914098054824056),(1494,47833453936695),(1495,139102583242838),(1496,69826371133495),(1497,19949194611137382822494212),(1498,68725651243067),(1499,120960373399709),(1500,15369732311),(1501,1148550411634622679),(1502,990847447385677865),(1503,1144034165945630846),(1504,7674638256169058181253),(1505,7637744766371566289032),(1506,8560320673483221794948),(1507,71335072983970160288530573),(1508,1107989974220185750),(1509,7584178256),(1510,563009333559263261),(1511,14765301893),(1512,16912310332),(1513,572025879736918076),(1514,342311506240749574),(1515,32038784983802034472189980),(1516,37782916774036839080493084),(1517,5111781310923520660451726948958368),(1518,139654956302432),(1519,68725651234845),(1520,6510329948),(1521,56631627014151),(1522,307042983687519092713074475052),(1523,8389484636),(1524,120960709066900),(1525,120960708944029),(1526,8892375587506359509128),(1527,7181475876),(1528,122060220317767),(1529,33853833920188962826453008),(1530,1085494518219407496),(1531,262472305868950137102397882384),(1532,277330608654923736974124138512),(1533,72539681652918763341316112),(1534,563009333827764284),(1535,103366375415956),(1536,16979574880),(1537,1144052852139499615),(1538,9076798001593969983634),(1539,9298127387684947132540),(1540,121502545199136),(1541,30239858483222),(1542,54432134520854),(1543,990907370299605028),(1544,563003286043754525),(1545,1135039063399170237),(1546,56631425687559),(1547,1144031959606591520),(1548,122408425186410819356295234),(1549,119688342092277903713206338),(1550,56631627227183),(1551,59380540940324),(1552,1108007568822427798),(1553,12027772588649064611918),(1554,224305472905220),(1555,238715522013962260),(1556,103915996545052),(1557,139100503318676),(1558,563003285104599072),(1559,1085497268072390852),(1560,99515802632220),(1561,59380540940356),(1562,9298185903690354507831),(1563,139100503318692),(1564,1080983771162443888),(1565,9076653868811761893542),(1566,14429888645),(1567,68726725288027),(1568,1044949476047986823),(1569,609136625549358428175966994583),(1570,127557309087877),(1571,51682885427238),(1572,115461875736723),(1573,1010196855158174857030877593632),(1574,463901001544548359),(1575,936857587298787463),(1576,4685981960860659916841),(1577,136903559970902),(1579,1144052860663341242),(1580,17614360195764928077450771906454241284),(1582,572025879736934497),(1583,7248584771),(1584,98530332310453589293457414),(1585,53331683303456),(1586,4685981960860659458085),(1587,140202431144134),(1588,88255311515560969450618884),(1589,5172623582532897679568312717508646),(1590,68725651431484),(1591,136904567349432),(1592,53332488675360),(1593,108313439436965),(1594,563012083211083824),(1595,122601385640006),(1596,139103322013844),(1597,9076653871010986516646),(1598,563012082606833724),(1599,69827377766429),(1600,74356280566225577106915463),(1601,62128917282833),(1602,51682885427219),(1603,3800484172986658979881),(1604,68915560935102388437680260),(1605,120960977502356),(1606,572025879736918108),(1607,53332153073696),(1608,1031425481885761669),(1609,815243901531111464),(1610,9187523484987318648886),(1611,1031448572636012581),(1612,8523538487),(1613,4888635188481790770622450447458430),(1614,14765711556),(1615,15369732306),(1616,563012082606833700),(1617,8560329651540653170743),(1618,62127776063527),(1619,563003285842878496),(1620,1108007568822427783),(1621,1013430876867518649),(1622,454896551404675113),(1623,5839020087),(1624,76775681921115355415035920),(1625,9224480049372071608498),(1626,14765670533),(1627,53332488618013),(1628,7268863942938726662278),(1629,29139205857302),(1630,53329870954518),(1631,139104396026004),(1632,62128917299217),(1633,53332488675357),(1634,69826572509251),(1635,1108009217821393103),(1636,14765236357),(1637,123153825849411),(1638,1108018014988288207),(1639,1148545463832297679),(1640,1108003719927685270),(1641,6510272579),(1642,1013430876867518624),(1644,5839020054),(1645,69827377856572),(1646,70126147096801536703266948),(1647,463926291520200745),(1648,1040449725517054102),(1649,1085495068646211720),(1650,1121531562514907305),(1651,15369691284),(1652,945850491023433876),(1653,1801492083522560018),(1654,15369650324),(1655,122060220211335),(1656,1085467027341361316),(1657,4161200181),(1658,139102650605716),(1659,131398552535110),(1660,8523276341),(1661,123708817047700),(1662,135254830145734),(1663,1108007568553951367),(1664,122608030015634),(1665,1080994217999245484),(1666,136904097587335),(1667,136903627546793),(1668,1108003719927357575),(1669,454917441991213061),(1670,139103322169477),(1671,15369142419),(1672,16980304077),(1673,91816133935174),(1674,1085495067438252168),(1675,7932955736241568268438),(1676,123709689569415),(1677,127008962322565),(1678,2292162378722577750530310229311524),(1679,62871706577752443885592712),(1680,69825498677277),(1681,13503584177088541343783),(1682,9335065929422772338834),(1683,2068969203677620443952951140073476),(1685,1144037465621381325),(1686,906210194089666827543739220009),(1687,8080475631340185878675),(1688,8523224517305122979973),(1689,114362498031749),(1690,423386197419933718),(1691,571987392802971689),(1692,846779546632364196),(1693,572010485164728352),(1694,8523251547150365376678),(1695,8264956577924736532508),(1696,127008694296791),(1697,887308094182588581),(1698,88859848212345678522023942),(1699,1040457421293019305),(1700,609138438938101360918879723692),(1701,423386197889835030),(1702,68726724976693),(1703,9335133486711153532949),(1704,3557007382),(1705,1080985420429500528),(1706,563017029805056045),(1707,391858251249369095),(1708,1468229559052197894),(1709,68725987008541),(1710,572013783363805225),(1712,47831507533831),(1713,69826371084375),(1714,6510329936),(1715,8523726935),(1716,745559),(1717,3763487110841554223108),(1718,2576128491667288936085707345477676),(1719,124809335308436),(1720,53332622811168),(1721,252559716987521837668862312452),(1722,1144034166146474110),(1723,2515281262251981717995589676318748),(1724,1144037465621504206),(1725,136903627571369),(1726,118208574161029),(1727,1071983720276615337),(1729,20771479616315401206964439781539463174),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1733,495452587550883862),(1734,572013781216305199),(1735,122060220588179),(1736,454892702778335252),(1737,262472305979671133941301526556),(1738,9371756706103030153236),(1739,572024230469533775),(1740,3984951620871116988437),(1741,1031427681043259561),(1742,8560329705974398263431),(1743,119687567288493311217205314),(1744,1067476821644779680),(1745,120960239321221),(1746,1062975420302393508),(1747,8523538514),(1748,20771378196846996932004104412875571244),(1749,981897982156111924),(1750,15503908887),(1751,69827377356839),(1752,32040297760945562395926534),(1753,137701224551912842146740819899555927683756802554839084),(1754,896286152419237989),(1755,14429757573),(1756,4686036006804967432240),(1757,981897982156128310),(1758,314470321470438058718614994988),(1759,2751643665),(1760,1085497267938148548),(1761,8191322725117680476198),(1762,1842020080779714564),(1763,76776087785531365558550564),(1764,1135026966690889852),(1765,1135030815786934396),(1766,4685972946511357853718),(1767,69826572509271),(1768,309519165997544756919495245870),(1769,463901001746030614),(1770,463918594066391081),(1771,463922444504588329),(1773,69822679662614),(1774,342311508388257798),(1775,557138912068617926374031491174),(1776,136905707946153),(1777,6510272592),(1778,7933032305682778603656),(1779,140202765844576),(1780,17113677920),(1781,8892375604550803234985),(1782,508967236468842544),(1784,10773132750418941878293),(1785,55531914371117),(1786,2150190453584401461496005454520324),(1787,25994783133581884581265412),(1788,1112492474403037348),(1789,1652879341253935148),(1790,279808000370424893023302664236),(1791,252559717282696764445979361284),(1792,486445391383273513),(1793,4612194981816908029993),(1794,1010193228196248572405989523504),(1795,572024230469492833),(1796,981897982156013608),(1797,571997517307447887335921991812),(1798,563000534983155748),(1799,279807395833728110513388732462),(1800,144296838723706290810587421937615167987716),(1801,17614360195764928077464284904494039061),(1802,69826572460049),(1803,262463237744594295481530769412),(1804,810742502202318997),(1805,16980336836),(1806,17593662578695),(1807,5838905373),(1808,572024229798355023),(1809,1946337300),(1810,314473646348532921974772826128),(1811,5838708756),(1812,88859848225856477404135430),(1813,70126220951342273326080198),(1814,139653010145313),(1815,140200014946327),(1816,8744801638765108428936),(1817,4612109407376003186714),(1818,105015642783906),(1819,508963388110798895),(1820,10847144917140509089798),(1821,8523251547150365376681),(1822,6641507992001781465140),(1823,69827176570927),(1824,47832312840211),(1825,572024230469156911),(1826,9076870067983295496291),(1827,490925348289396781),(1828,572024230469533743),(1829,132505782591621),(1830,628947897750361596845895303334),(1831,1144037465016746079),(1832,5111761501465224958596606862622853),(1833,9076626847213997441172),(1834,274855635860932423614562992156),(1835,9076649365212134449314),(1836,56631157776391),(1837,121509860581509),(1838,609122116668419431171762397271),(1839,55617339998828423864926358),(1840,47832447057940),(1841,7010609525906457469073),(1842,2150175607069896720337864199553028),(1843,69826370846771),(1844,6936804533563708219540),(1845,572013783364001814),(1846,136904633729126),(1847,495452590436704303),(1848,508963389318815791),(1849,62129655373872),(1850,252559716987521837668862337028),(1851,1946337288),(1852,132506520756388),(1853,6641535013599545688116),(1854,129757741392005),(1855,1112516666678870180),(1856,132503433453731),(1857,262474421489161483201370275844),(1858,17614360195764928077432756408097587204),(1859,69825632911422),(1860,37480611401557445557133340),(1861,60480052453383),(1862,55617339782623201728381015),(1863,2292174748450383325177172637827076),(1864,53329065590801),(1865,53329065574417),(1866,136901613240372),(1867,100065692762245),(1868,391843407708028957),(1869,132506654990502),(1870,1044961022799421573),(1871,123708883902597),(1872,5838708744),(1873,15101255885),(1874,572019281593229374),(1876,22541934690321),(1877,9334912789443322912930),(1878,22542136033287),(1879,9408884439714383716527),(1880,562979093835259945),(1881,418872699906048006),(1882,139100570427549),(1883,15089828501748629823497),(1884,508967235126427693),(1885,2150187984958800258231751212867623),(1886,238718270792957957),(1887,123157382332449),(1888,6509740052),(1889,124809201172684),(1890,631419546256306113692793381026),(1891,74961813071865716085694484),(1892,29139474219027),(1893,47830903455763),(1895,6510272532),(1897,1044961022799741061),(1898,139104864895072),(1899,1080949679992791093),(1900,14160740439),(1902,4095636590559383044100),(1903,53332152852509),(1904,7932987261437885997188),(1905,423386197420032007),(1906,15504023716),(1907,62127776047141),(1908,995365343147515936),(1909,1044962122512277637),(1910,56628540252201),(1911,6308945971),(1912,108309143937125),(1913,132506654630014),(1914,950363987329343654),(1916,9298167931629485654164),(1917,4706073680802127392052589865738396),(1918,436896996301971476),(1919,846776247694762153),(1920,887268506998317097),(1921,1008892084881121333),(1922,10805747734),(1923,1008906380612730967),(1924,1139533865859792992),(1925,139100369002659),(1927,1080962874132324381),(1928,810733704968315012),(1929,1139533865858891804),(1930,65894242622850078675615876),(1931,88258853303950413241057284),(1932,81920126066696),(1933,2679079),(1934,8449622215535994978509),(1936,463926293466570784),(1937,152464114740862864150737404476458273079312),(1938,121502545141792),(1939,122602056810525),(1940,1080956829100482672),(1941,4685981958111276490793),(1942,495452587550908438),(1943,1071983720276615239),(1944,1044948926157881479),(1945,4685981958108659130390),(1946,8560320675683117465733),(1947,29139809861637),(1948,1062976521022226628),(1949,8781695141206178586759),(1950,508963389520404559),(1952,262474119405294048980687765580),(1953,463926293533294599),(1954,1010193228122421062063626649629),(1955,572019281995980887),(1956,69826371108911),(1957,1842008535035191302),(1958,1031438677166071944),(1959,968374535534575763),(1960,122060220711091),(1961,4361203391989789400602839052197981),(1963,37783470270965980770877486),(1964,55617081735402543207481477),(1965,117657878831238),(1966,815247201408401556),(1967,127558852304982),(1968,9408843898519966613556),(1969,139102583685172),(1971,463926289976598566),(1973,5460799251301416796197),(1974,16175112355),(1975,572025879736934455),(1977,4612194980714175078429),(1979,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5671380c71911 0x212418f82cd1572 0x704484820d16d6 0xc5434a8cec841b) (w 0x31c68787ef00ce 0x6ec0de8e351c4e 0xc7c1668883041a 0x7044848b6b1092)) (q (w 0x103e2cc88de841b 0x1a471d80bf0fdd 0x6c41928d471c6a 0x2f40a047b39106) (w 0x18c0504141816a 0x5ec0a087ef00ba 0x36fc12d8263104e 0x21243d9889f037e))) (q (q (w 0x20a645b80e71c3e 0x98c0508bc3012d 0x293204bc23704b6 0x25c71a81bf064a) (w 0x1b455c816d104e 0x220c08c811b02ce 0x22dc58c884901ce 0x65c484810b129e)) (q (w 0x14f404784d6812f 0xaec1d187350d2a 0x38d41da82b90416 0x3a0c4c2408f864a) (w 0x5ec48c8827086e 0x24cc047816702fe 0x220c0e381bf1052 0x2c6442486bb1282)))) (q (q (q (w 0x35a40cb810b129e 0x119c3e240a1916e 0x10dc4c2873d0b16 0x2464413806f1722) (w 0x59c0bf817b023a 0x24246b488f51282 0x52c28781308747 0x98c1d189590282)) (q (w 0x212407380a10476 0x2424085894f1632 0x34c06580c7032e 0x25e55c88b7012e) (w 0x27dc70683e51d65 0x6dc1928e3b1266 0xb8c16282bf05d2 0x117437240a1832e))) (q (q (w 0x2d4c3a381319c1a 0x138c23780a1113e 0x1a1c34682c512da 0x253c0cb88f505c6) (w 0x22dc07389090216 0x25c1308e35069a 0x9444182f1041a 0x11bc09840a18382)) (q (w 0x25b406984e3103e 0xba4343868d058a 0x1ecc499813185c6 0x98405081c7037e) (w 0x83445b8097069a 0x253c0cb88f501ce 0xbc40e089090216 0x9c7418932812f))))) (q (q (q (q (w 0x26145588d7103d2 0x2e4418980f31ad2 0x24244a08167074a 0x26c5fc40a1864a) (w 0x162c6b8816508ce 0x15540b78985023a 0xed41be80f31ad2 0xaec39989190142)) (q (w 0x242447a89410cca 0x15ec39a40a1864a 0x52c131808e8283 0x6c42038926811f) (w 0x79c18989011c6a 0x36417387ef057e 0x5fc04780c7007e 0x2840a089190a7a))) (q (q (w 0x2c6442486bb1106 0x2424085894f116e 0x2b3a047c325032e 0xc9404782611cbe) (w 0x22dc58c88491106 0x65c484810b129e 0x8140878130811f 0xc7405881c91266)) (q (w 0xafc06384d70d2a 0xba471a8d430a36 0x9841b18e0d05c6 0x212447a8883069a) (w 0x42c4a788b71632 0x36fa050c89f032e 0x2c60bd882701e6 0x146c29e886f1231)))) (q (q (q (w 0x6fc01f81418296 0x2c40a0420d9702 0x42c4a78b191092 0x5b408f4141832e) (w 0x29a130c89f00ee 0x2e4403689190966 0x209c079896d0236 0x50406382e704c2)) (q (w 0x284058820d04b6 0x2124047889f1702 0x253c0cb88b71632 0x33a2047c9090216) (w 0x31c7298a5f0d2a 0xb3407981690232 0x24245b58849063e 0x295c0e240a1811e))) (q (q (w 0x6cc71a89d70626 0x23c18f80a1035a 0x7041788883012e 0xed47828e68811f) (w 0x25e195820b03c6 0xed407082a91cd1 0x46471381671092 0x393c55840a18656)) (q (w 0x23d44248bb302fe 0x101a058c1c11212 0x2c40648d7313ea 0x59c08e802700da) (w 0x9ac1548307076a 0x31c17a8e69057e 0x65c47a80970142 0x70448480f90216)))))) (q (q (q (q (q (w 0xb6c0fc808f119e 0x1fbc02381b5124e 0x25e0d9832b1376 0xbd406380e11411) (w 0xdf407c8305057e 0x233c0e08909012e 0x2f5204bc32b011e 0x27dc60f80a18892)) (q (w 0x1b411e82ab1266 0x65c08c811d0192 0x704484892701f2 0x2c40b78ac68163) (w 0x21241a6832b1b8e 0x25c4418a5706da 0x42c04788cf036a 0x25e0cb81c11212))) (q (q (w 0x1392058c4c51891 0x8f402c811d02ae 0x31640abcd730283 0x32c069835706a2) (w 0xc1c4d48a2304ea 0x25c45b82c112ea 0x65c47a894103f2 0x242407c810b129e)) (q (w 0x25e04788cf0382 0x32c06983510301 0xc1c4d48a231d62 0x250445b81818582) (w 0x42c4a7819711ea 0x10520e2c89f01f2 0x343a105c3f700f6 0x1fe4326420d81b6)))) (q (q (q (w 0x8146c58c0b00ea 0x7441f18b8f0406 0x82a12dc0f91506 0x3a4448c4261896a) (w 0x24cc13088270e66 0x8343f7804704b6 0x23d40de85eb07aa 0x199448480f9032e)) (q (w 0x3a444888918841b 0xfdc2f08261104e 0xaae2378db084c3 0x13ec1b1c4e109c6) (w 0x16a464d86890c32 0x9841e483cf0b4e 0x250400880470386 0x16ec493889f032e))) (q (q (w 0x3fc1b142618bc2 0x1a2c344861909f6 0xf3c2d385a91936 0x16ec0cb83c918e6) (w 0x2c43f743638bc2 0x338c48c41b98372 0x70c01b8cb11d22 0x178413083630372)) (q (w 0x3e4085894f1282 0x24240e2820d124e 0x74c12d41b9913e 0x83449381b91266) (w 0x71444f819711ea 0x2d320dcc6651212 0xdb40b3814b0a7e 0x83629e8e2c83a7))))) (q (q (q (q (w 0x1e0a12dc84903a6 0x96c42f813717be 0x31c605829f039e 0x4745298209040a) (w 0x3e44a788f51282 0x71444f89490216 0x185c3754137832e 0x3840e9425b86b6)) (q (w 0x7140b48849041a 0x18546cf849883a7 0x1f4432786710ce6 0x18243de87bb0ffa) (w 0x138c0e881ff08de 0x2ac425e8b8f04ea 0x1c407c8bb301f6 0x169c49340fb80ea))) (q (q (w 0x1a2426a8ced0792 0xf5449b41ff8972 0x11bc20984191ad6 0x7fc27084e307c2) (w 0x356c48c41ff8966 0x31c07d80c903fe 0x1c403a81d30232 0x2d54413813700da)) (q (w 0x71416d81b91292 0x233c07c8097113e 0x65c47a8941011e 0x2424085894f0d76) (w 0x126a047c2f10382 0x25e2c6858708d2 0x308207dcb911821 0x16645be41378ad6)))) (q (q (q (w 0xcac15d82188373 0x71629b84d28383 0x16420e9c6830db9 0x129c51041ff8a7a) (w 0x8361ec8e7d0836 0x98626280db09a5 0xba2178c36f1825 0xf0a126c24f049a)) (q (w 0x3c621b1c03f0172 0x10d42a343a380da 0xfb400b44078856 0xf6c67d445d8f16) (w 0x143e2998daa89c7 0x129625684a51b55 0x36aa256caef1141 0x22b2304c56d0a72))) (q (q (w 0x21bc454464f973a 0x1e2e3638ab68dbb 0x1ee43dd87951836 0x1fe600880e48f67) (w 0x207e08181011069 0x20a645b854912ad 0x3142431c0f91b7d 0x18e457849018c1e)) (q (w 0x374429586e29223 0x1f741c58383132e 0x1b043cbc4290f2e 0xf841f9864e8fbb) (w 0x24de151893a8c9f 0x25524acc7b31845 0x3c746d549d78aa6 0x27de28886a493d3))))))) (q (q (q (q (q (q (w 0x2e605a80b909e6 0x143470580bf0d49 0x130405c84d309aa 0x291a05fc5990d6a) (w 0x189c6174a098d6a 0x291e0bc811c9443 0x149c26b80d9105d 0x183436086e30a36)) (q (w 0x29364c385b1116a 0x38f216bc2d71495 0x4dc30984d3196a 0x130455f89e90a66) (w 0x4c05f4ac78d6a 0x198412082d895ab 0x3d842eb830d0d4a 0x342467f83fd0a22))) (q (q (w 0xb6621786b50982 0x20d465a85091705 0x13044288ad505b2 0x117c79c42d98b32) (w 0xb646d58b8d09a2 0x38aa16cc5990982 0x130416c83f90bba 0x156c4b542d98b32)) (q (w 0x2932186c0f10712 0x2b1c05f88a9171a 0x282433285bb0b3a 0x130435a82d7116e) (w 0x37ac6ce8eeb106a 0x21442cc82d90bb2 0x16645dd88b685af 0x146c01f84d68a23)))) (q (q (q (w 0x18343148b1f037e 0x261c61785b5116a 0x19942cc85bb0b3a 0x144426083d50bb2) (w 0x1c4216bc2d905ae 0xe245a442d999ee 0x128429b8daa8a23 0x320c0ba880f105e)) (q (w 0x114c28d848b0b1a 0x1274287496b9166 0x143e229896b1152 0x12c44078a511151) (w 0x146c245850f096a 0x25ae3558cfc8a1f 0x25aa4c3c629185d 0x31c556447b88f6))) (q (q (w 0x5de24b81769413 0x2ee2526cc151899 0x1042563cf630a1e 0x2b5668883d508ba) (w 0x151420983a3105d 0x22a45dc8ce707aa 0x2b1c7b183ed0e56 0x3d8c3358bb88747)) (q (w 0x156c6b243a38746 0x2b1e1f085c28cd7 0x16642ee828d0ba5 0x196c33086b507e6) (w 0x196e2608f62851b 0x1fc0b783d70449 0x1ae457e8ac300f2 0x2e4c70a88a1101e))))) (q (q (q (q (w 0xe8c4558f630c9e 0x1c6445b855b0cb6 0x104a1d1c72b1152 0x10ac695464f87ae) (w 0xe8c39488b28cb7 0x2bbe0e48b3a8747 0x1c22593c30d1141 0x3954578464b8c96)) (q (w 0x25544bc83350dc6 0x2bc5514b4d8d82 0x1c7c33145058a0a 0xff467046638d02) (w 0xb5408083189547 0xfc47a64b538d72 0xf544e84b7d80fa 0x130457e8b2693a3))) (q (q (w 0x13c435888289703 0xfd41d188b509ea 0x20a62608afd1142 0x27144798a651109) (w 0xe245c08b491152 0x1ac435a88b7115a 0x22841fa83a3116a 0x20a402e84c115fa)) (q (w 0xe8c4ab88b491e7 0x33fc2a48afd1142 0x13425c0c4c111e6 0x3d841e784130a1e) (w 0x23cc67f8b81116e 0x13041fa882900ba 0x20a606f8e7a8a1f 0x34140c680b50785)))) (q (q (q (w 0x15245f0418d92d6 0x22a25c0c51b11e7 0x18262848b810c12 0x134a2d4c2550b51) (w 0x2c9a304c4c10c12 0x143c1eb88351b1e 0x2d32304c8a90c12 0x156c5f04b4d82ea)) (q (w 0x13645e1c51b1703 0x1c1a304c8a90c12 0x186456e89b50bf6 0x228c67388ab0b2a) (w 0x2d0c45a86c1115e 0x1ccc4e24be18982 0x2c7c5f0856115e2 0x22d44bc835306b6))) (q (q (w 0x22b4232882f1686 0x14cc6d584c1157e 0x134c304851b0a7a 0x182626084590982) (w 0xfea5a1cb4d0b0d 0x130418688a10d72 0x13044d088a90df6 0x2d36287882887f7)) (q (w 0x12940514be1905e 0x4640b3816d101e 0x31c414805d00c6 0x22ca051c0e7085e) (w 0x228c19c84a58e66 0x22d441788ab115e 0x10ac4f480a31a4a 0xfec05a842f0982)))))) (q (q (q (q (q (w 0x149c5a140a38c12 0x28c76088a893d3 0x182406383fb01ce 0xfee5a686088147) (w 0x2c9a3fcc0190ff1 0x39c26084f30d72 0x5d430480c70232 0x1462593c3fb105e)) (q (w 0x22d2020c4d10082 0x15244f483a38746 0x22bc1fd882f164e 0x15ac2b68daa87f7) (w 0x281435c88a0964f 0x5a408c80e701e2 0x22a45938609018e 0x18245f080a307f6))) (q (q (w 0xdce1b987348147 0x22da1fdcacf0769 0x2c9e05186098e42 0x149c1d14b4d9d7e) (w 0x20a42694be1905e 0x2fa2605c4c10a1e 0x302c5f04be987be 0x2f8628d8b271152)) (q (w 0x130465a818d137d 0x19861488660831b 0x302e1eb8ee113b5 0x360a536c0d314d9) (w 0x1b9c3758683149a 0xd6416089c9019a 0x1bc623386f0819b 0x97619f825d0509)))) (q (q (q (w 0x29e406980291351 0xcfe5e38462850b 0x37ea53cc0d1106d 0x25543258ac104fa) (w 0x2f1e360855d1ac6 0x251a015c02b0799 0x3bc39e4c1589d2 0xb043d840e981d2)) (q (w 0x14c420f852c9837 0x14c608588f08a5b 0x30be35b83f71439 0x1d22265c4cb13fd) (w 0xc2e16682f50616 0x7bc57182910639 0x2d1401047498d6e 0x237c2e7848315b6))) (q (q (w 0x13143528a350daa 0x7c35b8599059a 0xc2a4ffc23b0482 0xd1c1a189ff01b6) (w 0x166435b84c50d4a 0x36c17c430b859a 0x6ec2d982670687 0xb342cc81ef0492)) (q (w 0x19820f7c30b003e 0xbbc38785b30c52 0xc7418c86a50492 0xb3405a80bb0e92) (w 0x237c241830b003e 0x1adc2cc81ef0b9e 0x16cc13382f8868f 0x1b3401042678376))))) (q (q (q (q (w 0x315c56546298c56 0x1d2406086a50c52 0xd1c13382491d5e 0x7bc46f85cf0906) (w 0x1adc00c801f0616 0x21e20f7c2cd0b32 0xf02185c0091eda 0x6f41a3c5b5150a)) (q (w 0x173c2e681f10786 0x1adc18581ef0b32 0x18ae03c87f48c53 0x16d21a3c347037a) (w 0x1a940dd8267099a 0xc7456d870f0732 0x7c446f80690e92 0x7bc1668599068e))) (q (q (w 0x99e31486b70616 0xf0c2d886770821 0x99c6178e9d07aa 0x7bc2cc830b0c52) (w 0x1adc1fe8a1c83df 0x18a6004887884cf 0xc7c56b81070631 0x295a330c2cd0d6e)) (q (w 0x19844dd8d3d0726 0x18a42e582cd063e 0x5a2e5c1ef0bb2 0x2fa43d4850d08be) (w 0x135c2a1812c8cc3 0x21a4380851707b6 0x19841e181011682 0xfe426089bd0d4a)))) (q (q (q (w 0x166435b85cb07fa 0x7bc2ec8629059a 0x295c5948d48825b 0xc7c5ff8a5f06c2) (w 0x176431482cd0d6e 0xf6e06d812d03de 0x38d452b81bb1751 0x176431482910a2f)) (q (w 0x166435b81f10bae 0xb3461d81ef025a 0x1d5a096c6b703e2 0x1764096862b01c6) (w 0x2c82096c3db03de 0x2e342d841ef8206 0x134429b87f88523 0x6e21edc4c309aa))) (q (q (w 0x16645c682910c5e 0x90436b41b98bb6 0x14e470445cb95b6 0xb4c4e645d98a66) (w 0x19861ea89868c5f 0x19de1f58f1b1c71 0x22ac4598a7d1169 0x1c3e0688b9e8e03)) (q (w 0x1d265c38d610e79 0x1a6634c86d31495 0x6f417a82d100f1 0x33c4426475785f6) (w 0x63c4b98a6510a2 0x3c400488790322 0x6545dd886d0f53 0x2eb23fac00910f2)))))))) (q (q (q (q (q (q (q (w 0x1abc32885d707c2 0x6540c887a910da 0x21e20cac00910f2 0x2182004c0091de6) (w 0x21541be87f5032a 0x26320cac3950722 0x214a1c8cb3b1a46 0xc9452e45d78d62)) (q (w 0x1afc34182d88f53 0x255413e8af085b3 0x14cc29c88da8d7f 0x19414581f28feb) (w 0x17342e884890d6e 0x7ce58d862880cb 0xd8a145c53b1e11 0x3844144363831e))) (q (q (w 0x214e1c98b469053 0x3bfa430cf0b1d55 0x38c79a486986d6 0x131e263861290f3) (w 0x188a28bc3930a2d 0xfe471546138bfa 0x566169815887f3 0x19da23dc47d08f5)) (q (w 0x17fc3f8462380b2 0x1fc621e8dde8cef 0x35da46fc0cb1d91 0x20410649878886) (w 0x9ee06c827a841b 0x273671a83251c75 0x27fe15d83250431 0x1b54567812714e1)))) (q (q (q (w 0x28761e88a20824f 0x31ea510c2d51a5d 0x29bc21443998732 0x3b407c8dc50f02) (w 0x128c24440f781ee 0x265c2958b1e8947 0x1f6c21486c11ba2 0x337c486452b8f26)) (q (w 0x38d418a47819216 0xcd418247db863e 0x17744cc4337866e 0x33fa4cbc6b50b32) (w 0x1d624ccc6b10ade 0xaac270475981b2 0x2102155c0f912fa 0x147424c446f88de))) (q (q (w 0x2bc2221c4430852 0x323a420c46b08d2 0x2eca525c49702e2 0x9c08c8a5d990a) (w 0x15540b7811d0422 0x42c44e42118a4e 0x9d413e85c894e3 0x2c6e2bd898a95c7)) (q (w 0x337a590c53d1991 0x2cb45d24b298792 0x1d0439b82c7015e 0xbc12b8c690ed2) (w 0x1da62ca8b571866 0x253a553c4c3154d 0x13943818b2d8e42 0xf845a2cbad156a))))) (q (q (q (q (w 0x2d125a3c90701f2 0x383c3374b4581f2 0x253c31d8381173f 0x2e7a5d6c8f10e42) (w 0xc1418482c70b82 0x39c427d88f1175a 0x372c2588595128e 0xf8c49280f90916)) (q (w 0x7e43b44b9f968a 0x104c20c83c90bf2 0x46408e8cbb00da 0x211c0b48bad8b76) (w 0x3e4478893d0a7a 0x251c7388b9f0aea 0x2c6c49285950e66 0x2eb40bf88469777))) (q (q (w 0x39c45dd859102ce 0x23c449e8733128e 0x15d4492859501f2 0x3bc25ddcb9f1636) (w 0x1b474184130c22 0x294a5f4c11d004e 0x18447418029005e 0x30ee2ca85a70b46)) (q (w 0x5cc063846d108d 0x216c036882514a6 0x2fa461d83c90826 0x32145cf8b45127a) (w 0x227407c84e10976 0x24945dd85491bae 0x11b4399894688db 0x251c7998b2c88db)))) (q (q (q (w 0x10442f985eb113a 0x11b41ea8aa71b96 0x11b648380f9168e 0x20c08e81791049) (w 0x215c492485b80da 0x124c2c2851b0ea6 0x9c063874b1d06 0x12ec0b78119023a)) (q (w 0x321427084e50972 0x3e4478893d0aaa 0x216c4fa44938aea 0xc4c0738733122e) (w 0x154c4db4585864a 0xc8c35e49b781f2 0x2cb664c894e8647 0x32cc3578a37129d))) (q (q (w 0x23343f5850d05a2 0x4b474e89bd1916 0xf841ea859910fe 0x130c6594b458986) (w 0x9246e482d30daa 0x21fc35b8087199a 0x21e50e86610b32 0xfcc2cc89db1886)) (q (w 0x72428a46d58d6a 0x3a6c24f865300ca 0x2a9c651891680cb 0x287407c80651b92) (w 0x21c46686d5120e 0x1962cc8ae1129e 0xfc423853710ad 0x2d1445a81bf197a)))))) (q (q (q (q (q (w 0x3e455384c3122e 0x21c50e88cd1b92 0xfdc4838ee50cc2 0x19603283f307de) (w 0x21e42b8acb1c31 0x13143f5803f0a7d 0x287c132845f010e 0xfdc77283d50b62)) (q (w 0x21e032859910fe 0x166477283d512a1 0xf4471885b08a2b 0x21c1ea88808ca7) (w 0x3d12032c59900ca 0x1cf43a380879b3e 0xb344f846619766 0x22061c48b5a8dab))) (q (q (w 0x3d6238dc1e90e35 0x25461c78e35134e 0x27c608c8eb7023d 0x10a4570cb771859) (w 0x2d1662585510a96 0x9a613484610c6d 0x118630d8df319b5 0x143e287882919cd)) (q (w 0x1f043fe83910fb1 0x3c4401f85b68c6f 0x143c67383d50b26 0x29fc33388ab1846) (w 0x11143e287bb0c6e 0x1b9c37182590c1a 0x28c26d88a3115e 0xe545ad88a08a1f)))) (q (q (q (w 0x143c34382d906fa 0x13bc45683e10a9e 0x16342348b83140a 0x13045f088f30b0e) (w 0x2d3405188b70d62 0xfdc79d42d98746 0x22a2234c639138a 0x21f40e9450f85b2)) (q (w 0x29fc37581a10d86 0x31022c9c60f16c6 0x191463a463787ee 0x1eac3d7874115da) (w 0x68436281d3079a 0x2d8c53f86eb0336 0x182a0e9c41d0c1e 0x169426f8a870402))) (q (q (w 0x167434186850e02 0x2a4c20e86d90cca 0x19161d18d610c1e 0x80408f813b1765) (w 0x1ed401546678342 0x35845ea8a8713e2 0x199c30584de8f6b 0x1ed42d18ca10d12)) (q (w 0x35844f9864515e6 0x2a4c0e98be1114e 0x183c45188af083a 0x199c5e941d38746) (w 0x1f2433a8d2d163e 0xd143a387ff0852 0x183c45188af13e6 0x10761d18d610342))))) (q (q (q (q (w 0x8043ca87c90ce9 0x3b4558811d0cd2 0x10741f58d6b0f72 0x183c45188af1ac2) (w 0x8060d081d30746 0xb6445b856f1151 0x36c220ec0a31706 0x1ed44f98ab10cd2)) (q (w 0x8045b18ca10ea6 0x228c45781d31ac2 0x107445383a30c1e 0x2c9c45441d3915a) (w 0x5bc0e9420185b2 0x1b1407b84e0883b 0x77a07bc6850d86 0x3e43a282070eee))) (q (q (w 0xd1427080570222 0x2bcc09c8d9309fe 0x1f24235859301ee 0x22bc0498c750cea) (w 0x2ac420e860f1146 0x74c10088a70746 0xce45608bd681ef 0xa7c39088b717a6)) (q (w 0x228c45780f70536 0x3de20e88a90746 0xce441784b303fd 0x152445488a3115e) (w 0x1824151880f0746 0x107445481d302ce 0x5cc6c9411181ee 0x1e4c3e685930932)))) (q (q (q (w 0x44433a860b0f92 0x74c20e80f70cd2 0xe8c30788a3115e 0x4461e48ca081ef) (w 0x4e630781fb18e9 0x2f620e9c4410ce9 0x1104291858d02ea 0x183c61f887c83bf)) (q (w 0x183c45188af03be 0x7ee39088a883bf 0x66c0d0863d03be 0x22dc60f81cd0272) (w 0x16543078c331202 0x229a09cc3a301ee 0xf7426c41a18146 0xd1601a8aac83bf))) (q (q (w 0xe6e26885ad0735 0x1a7c66e80371419 0x197c51a871087bb 0x137e0d78d30883b) (w 0x48c0af80531ab1 0x10a43e287670f76 0x2ac44c288f70cd6 0x16ec1c180f30aa6)) (q (w 0x147445788a30d82 0xda445a85270a46 0xda445a855312aa 0x22dc0b785530b0e) (w 0x129625288a880a7 0x10ac4d08e9f19b9 0x3b941ea85dd143e 0x221407b88ab0b32))))))) (q (q (q (q (q (q (w 0x20d207bc6650b76 0x2a9c61785cb153e 0x16646bf8d1b1a8e 0x359a2c9c5e90d6e) (w 0x22a407b85e908d2 0xda402984a50cca 0x159c6064469916e 0xf2438085ad81e6)) (q (w 0x14f4234882909b2 0x164c4558339105e 0x22a4252866501ee 0x22bc1b488b500a6) (w 0x22dc0d088b71146 0xa0c12f824680a7 0x177c76281b10432 0x2c120d0c1e91a8e))) (q (q (w 0x3b1426f883505aa 0x21440d085e90baa 0x68619281e900a6 0x1a6c25c8c770e21) (w 0x4e438f88b2848f 0xa0e0d0888500a6 0x3dc1f089851151 0x229c4598f630a2a)) (q (w 0xa0c45580530e3e 0x149c65b40f78342 0x22ac2ee80f686d3 0x28d451840f78506) (w 0x12a462242838492 0x4d42f083f31ec2 0xb5c45581391166 0x3dc0d08053110a)))) (q (q (q (w 0x207c2eb850e826b 0x14e02980f7026a 0x1b8a07bc0271d05 0x4d62918583088a) (w 0x26140798ab101ed 0x147409cc55502de 0x22b4457886f0a46 0x136c7b188b500a6)) (q (w 0x68416c88a68343 0x68439988a88343 0x27146b388a685af 0x3cc27240a38146) (w 0x6860d081fa85b3 0xb5c0d080a3116d 0x177428a405380a6 0x3e410886dc8147))) (q (q (w 0x22d402988a11146 0x68645484db1ec6 0x1c840d0850f114d 0x94c17641a1916e) (w 0x311a0fdc66f0ce6 0x12b216bc0f91b9a 0x229c0d083a300a6 0x10f422e40538402)) (q (w 0x29422b80908343 0xdac12e828f16ba 0x17ec3a0409194ae 0x18845f287ed13ba) (w 0x2d6a100c595183e 0xdfc708428f86fa 0x115e52b80528747 0x2912234c36f00a5))))) (q (q (q (q (w 0x1ac20b44a5888e 0x3d744dd848e895b 0x137e195887f14ae 0x20c08e81731049) (w 0x143e2f489d900da 0xaa44d38a571a71 0x124c42d8197042e 0x136c07c846d122e)) (q (w 0xcac085887f03f2 0x21a471a85848927 0x251a28ac87f059a 0x253c57c85151d1a) (w 0x124c46682cd160a 0x42c498832b09b6 0x14562aa89168927 0x137a2c1c10b15ed))) (q (q (w 0x211a0f2c1eb03ca 0x21fc7ae80e10862 0x21a44e645858216 0x389c4234593859a) (w 0xed42878c288b97 0x1646b9802702ce 0x13946238c8506fa 0xcac0fc88f11a96)) (q (w 0x1a62287c0f90b76 0xe5c32c87110bd2 0x143c2a485830d5e 0x8dc120826b0552) (w 0x7942c988cd0b0a 0x14520f2c10b10fe 0x24c426d8c4708da 0x794249810b0392)))) (q (q (q (w 0x7840f384de872f 0x7942498397119a 0x285460a41e58216 0x171c2e486890c76) (w 0x2a9c6e58412872f 0x124e5b585ca88db 0x21fc52b843117fd 0x10c64668b6b108e)) (q (w 0x2d5a249c4931199 0x307c47380a18142 0x2f0c42b450f924a 0x4744a3806d09d2) (w 0x5a42b3859d1d1a 0x32417b81970a1e 0x1a540738493018e 0x2c143ed8313129e))) (q (q (w 0x211c166831f10fe 0x41a249c8cd16d6 0x7b44a184db0b2e 0xe4c58189310926) (w 0xc7c1668431046e 0x245a274c89d119a 0x131423684d71dd2 0x32441cb87eb07c2)) (q (w 0x31cc274850f0b3a 0x65c102806d0226 0x211c06380c905ee 0x124c0f681c916d6) (w 0xc7c1668b031262 0x227411b88cd0726 0x36c24742378862 0x211c11b8e26872f)))))) (q (q (q (q (q (w 0xbda11bc8cd16d6 0x40c60383971afa 0xe5a218c907059a 0x10c418c8e531a12) (w 0x8dc48384c10d72 0x8de466831f059a 0x211c218c0f11c45 0x242236c0c701c2)) (q (w 0x20940368b5d0076 0xdb443f8dbf023a 0x5a4078839d097e 0x227417a82f71852) (w 0xee11b846d046e 0xa3a048c0c70861 0xee11b803b057e 0x1a8c16889810fd5))) (q (q (w 0x114c6e58546851f 0x241c4be83e10826 0xe7625c84c10a16 0x169c2d284490f69) (w 0x10c1ce84d48863 0xbdc17a836d006e 0x1382021c397051e 0x11b607c839d8aaa)) (q (w 0x11b2032c5dd00c9 0x1faa236cc4709ba 0x10e11b80430b2e 0x10c1cb828f0fa9) (w 0x131c27e801c8087 0x31c46b8c88851f 0x260c711894700da 0x4407881691e66)))) (q (q (q (w 0x26644a782b5108e 0x1ad449886970982 0x123e0218237113a 0x123c147809108b1) (w 0x10c11b82b5108e 0xf543af40918982 0x31c070884707ea 0x339c26d8917140e)) (q (w 0x136c0488917140e 0x2a0a048c043113a 0x245c236c1d108da 0xc1c0fe8430891f) (w 0x322451e82bf0d12 0x46403a80c70192 0x24c40328925023a 0x23c448b8175091e))) (q (q (w 0x2cb2032c0f9113a 0x24448380650e42 0x10e11b80430022 0xab44a38b551049) (w 0x19643f83b5055e 0x59c0bd873f1049 0xbec167819700ca 0x30a442380e105ea)) (q (w 0x24448380f90086 0xee11b889d0076 0x21f2021c2cb1765 0x339c50340318062) (w 0x19608c80c709b6 0x105a048c5731755 0xe1473a42ad9816 0x10c629c81de8597))))) (q (q (q (q (w 0x123e2a988751e81 0xa5c12986191b65 0x321c7008cad1b1a 0xdf436d42978d82) (w 0x1b0439889131792 0x25243568727128e 0x305a249c72f0e3a 0x18ac0ba85270206)) (q (w 0x36c07080e31086 0x131e4fe8842897f 0x12fc5ff834d06da 0x251c48986c10926) (w 0x1c9c39787311292 0x281c44c44938e3a 0x12fe26d8d0718de 0x252425f8c991205))) (q (q (w 0x244a25fc32d0e3a 0x232425f84dd8e62 0x14c249c4930e5e 0x13a603b8bf2897f) (w 0x3e416089b11131 0x364458a823889fb 0x24b44e58921033e 0x24d40e881cf0396)) (q (w 0x23241608eb111d2 0x326448187391132 0x1c744a483271192 0x2f520e5c727128e) (w 0x36431541cf894a 0x1d6421c423981be 0x56462b86d71992 0x37c1eb8aac82b3)))) (q (q (q (w 0x2bf40ac8a9f0c56 0x2b4c2cd86290982 0x25fa0accba10d5a 0x2ca426a450b81be) (w 0x31c7778d908a1f 0x24845d0892d0a1e 0x154c44c86ad15a6 0x3b644a481591206)) (q (w 0x25240ac89030aa6 0xe6c2a1874c8a1f 0x24842f78ad307aa 0xb6c28788c9052e) (w 0x251c4a488e9126a 0x24b438e87271132 0x1cc448981cb1742 0x244c63f8843097e))) (q (q (w 0x1c9c4a3871d1292 0x32644a441cb8e62 0x240a25fc71d052f 0xcc446484bf169e) (w 0x72e0e589b30bee 0x94c69b8a4f09d1 0x321c65682050bfa 0x94e0e8819f1c02)) (q (w 0x260a0e5c72f0395 0x67c58c451582de 0x304428788428b07 0x1c744a389490aa6) (w 0x72c0b38de10e4e 0xc9c24980530e5e 0x137639784dd0d5a 0x1c740ac8b191085))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c4a38899033e 0x37841938c6f1242 0xc9c35684dd1206 0x56624980530e5e) (w 0x240a26ec3311af5 0x24b225fc4dd097e 0x1376029813d09fa 0x1a4c3a6845f0b61)) (q (w 0x17bc56983d50736 0x24b44a482531242 0x226426e8ba10e3a 0x14c0ac88c9097e) (w 0x72c1d8872f0926 0x17941d886bc8737 0x3bb449644dd8d56 0x22641cd890309ba))) (q (q (w 0x14c0ac88c9097e 0x5660e5872f0926 0x258c4d4810f0409 0x374c1c080eb01ea) (w 0x25220e5c1d11432 0x9bc140439b99f2 0xe1c13b864903aa 0x9de1428b6c84df)) (q (w 0x26fa140c175197a 0x942249c0c71a9e 0x18ac1fa825182de 0x332435883cf04f6) (w 0x12fe26086ef1aa6 0x1b442b889eb08ed 0x12fc61c8c6709bb 0x2a5c4218d531992)))) (q (q (q (w 0x18a426086ef1bd2 0x13f638c82c1128e 0x1a1425d81350271 0x2ed2287c0f909c2) (w 0x1554287458586a2 0x251c27e89031bd2 0x24d4496839b0e32 0x35cc2aa8ee289fb)) (q (w 0x25a406580d30a1f 0xb0407c830704ea 0x3b94490459392ea 0x164c0c08197033e) (w 0x16ec474893501f2 0x67c0c04593928e 0x172e2b88c388303 0x174432b8b83097e))) (q (q (w 0x24ac0c088990bd2 0x23a449a83070392 0xb0454b88430b76 0x240c6d683f3128e) (w 0x3c476041818b26 0x4f448184930b27 0x37a427e82db0302 0x146c57f41818736)) (q (w 0x1b8478084d88737 0x9d474244fd8a36 0x17ee1608973060e 0x182635885711841) (w 0x182e496898d1241 0xbe44be80371695 0x252436086e7069a 0x30e46f4851b093a))))) (q (q (q (q (w 0x1a8c25c84c309b2 0x38c4c083d70862 0x10c608589470af6 0x1a2c3448d570555) (w 0x18645ab85a7178e 0xd6c17c8b1f032e 0x119436086e7069a 0x37a461c88431292)) (q (w 0x14e429e83c91242 0x2c4687851b0a66 0x18ac06d82d104c2 0x24d408589470862) (w 0xaae0c0857b00a6 0x1c1c3848bdf1b79 0x30cc30d86190712 0x2afc4a4892d0d82))) (q (q (w 0xf244908c391bd2 0x251c421851b0a66 0x9840588d0f1342 0x23a439582b501b6) (w 0x18aa1adc4c90af6 0x240c1ad8431987a 0xaae0c080530556 0x376c0ea81d10ed1)) (q (w 0x339c55689210792 0x3c44748935018e 0x214227435b925a 0x14a425286190f96) (w 0x11843c18add0e8a 0x1b42b08b991242 0x7542de82c71132 0x299408a89570e0e)))) (q (q (q (w 0x18a439c8ba5060a 0x5a407888e9126a 0x24b41ad86c10712 0xa3a042c04700a6) (w 0x252404289a10d6a 0xad442184c11332 0x216029872b128e 0xa5c1adc57b1bd1)) (q (w 0x60415580851206 0xa5e1f88410810b 0x21ba155c0c91cc9 0x60447480f90422) (w 0x244c481810b128e 0xdc42c64211810a 0x25221b8c3f5023e 0x2fac6a986ef061a))) (q (q (w 0x32e4556444f8982 0x1cf421b87c48993 0x161c03780730ab2 0x151c4a384fb023a) (w 0x11641b780a90a36 0x1304264862b09a6 0x3c44748935187a 0x1326489844f02e2)) (q (w 0x2764496840b1759 0x78c49083f513ce 0x1324120826b0552 0x1bc7ae8aad19da) (w 0x1304063889900da 0x18a408c8dbf023a 0x5c407888e9126a 0x5c6489844f1086)))))) (q (q (q (q (q (w 0x5c41958e911131 0x339a0b8c0f11226 0x5bc0788119018e 0x21448982110483) (w 0xdb434384c68817 0x7241da87b1069a 0xcac4f6821f032a 0x113e18689490f5a)) (q (w 0x3241be8adf1085 0x16547a1874b174a 0x9c22785e9125a 0xcac15c80830232) (w 0x24845038899023a 0x5c40b788210816 0x14c0ac88e901e2 0x136c04289130302))) (q (q (w 0x3d0c3a541718422 0x24b406780c90b2a 0x23a42f4811d0232 0x1f2c5fd440b83f2) (w 0x153c3d8858d0d0e 0x251c29385870ab2 0x102c10f87190392 0x3c4490830d1292)) (q (w 0x5ec04188431732 0x21448986290132 0x14c195817102ce 0x28d41a5440b8302) (w 0x3d72227c249032a 0x18ac10f81e301c2 0xdb44a980d71e52 0x21419586290306)))) (q (q (q (w 0x102c0c0805302e2 0x1da41e48224898f 0xd9417a826b0d46 0x18ac06386b107ea) (w 0x46406b806f1292 0x474186836d12a6 0x23a449a818301e2 0xcac0fc81671226)) (q (w 0x260a06bc82100a6 0x248449680d700da 0x102c26385f30bd2 0x59c10880850302) (w 0x4fc22740d782e2 0x60c1868f5d1292 0x269c15882b9059e 0x18a406b83a90552))) (q (q (w 0x214489818100a6 0x3c403240d782e2 0x5c406b81671132 0x14c04289130422) (w 0x40421840658302 0x18a428b82a70206 0x2dac5a88842810b 0x240c0858555128e)) (q (w 0xea477d4085810a 0x35e18f836d14ae 0x14a0b8c31f1375 0x84603288c914c6) (w 0x251c4f48b6b1085 0x240c5c889490216 0xc7c49a83bf1436 0x18aa112c053059a))))) (q (q (q (q (w 0x232448982250422 0x1acc07d421180ca 0x395c4a388430d72 0x8440b8836f06da) (w 0x244c0b380530c52 0x2eca07dc0651192 0x1c403a84bd16a2 0x28ec4a384e11d82)) (q (w 0x281c085855501e6 0x14c04280fb1132 0x244c03288c911d2 0x149c50740fb82ce) (w 0x18aa0b8ca9706b2 0x11ac305421185aa 0x146c28f8bf91772 0xf842c38d710b16))) (q (q (w 0x276c50284f50a92 0x232435c88e9126a 0x26452184c100ca 0x59c09980d10306) (w 0x142c31540999226 0x2804092845c844b 0x89406c8f4f1586 0x130457e80991086)) (q (w 0x3ec03288c90c52 0x13c09c8d6a8133 0x3ee2c58d7108ce 0x47401384e51562) (w 0x15540798947194e 0x59c04c89030216 0x261204cc913126a 0x4742aa8ca701f6)))) (q (q (q (w 0x182207dc16f004e 0x30e466484d91dc2 0x12fc26086ef1aa6 0x31c06580fb1206) (w 0x5bc49a86290232 0x4964a381711086 0xe5409280e70059 0x232431483250e6a)) (q (w 0x5c4421809900ca 0xb60ac8913128e 0x281425f85730b95 0x24842ca8460844b) (w 0x2af428e8bb915ba 0x161c6b88d5315e2 0x24b42a48cd11292 0x276c50284c1044a))) (q (q (w 0x39c07989030d72 0x8964a3816f11d2 0x2e04335846b0885 0x25243e7855b15e2) (w 0x32c038873b0e8e 0x46408e8027024a 0xb444c82251b7e 0x23a449a81711086)) (q (w 0x251c0b780651192 0x2e4315402d9226 0x26fc65a85770b36 0x276c5028cd11772) (w 0x4642c380e70a36 0x2bf438c89490ab6 0x240c35c84930982 0x23240b7802d0216))))))) (q (q (q (q (q (q (w 0x2f6a016c91300ca 0x395c1c78861134e 0x281c35c82a71132 0xc7c48986291206) (w 0x4940858734824b 0x2164898b3f010a 0x240c092cd5b128d 0x210c06d81011856)) (q (w 0x42c092422596d6 0x240c0818430824b 0x2dac4218225024a 0x14c04280651192) (w 0x23240ac8099005a 0x187a016c91300ca 0x336c0cf87370896 0x2c643038d95184e))) (q (q (w 0x21602980d106b2 0x17e452b8e351605 0x38c6488b5f14be 0x27cc042831f059a) (w 0x106c1ad83e11292 0x18a4259807f1a66 0x7e4395894711d2 0x2c8442183d7004a)) (q (w 0x26618f8052810b 0x21441080771d41 0x19fa042cb211086 0xf2c39e4125858a) (w 0x2b744908e5919be 0x3ac464f86770efe 0x25b435f84b908de 0x2af455884e109ca)))) (q (q (q (w 0x3cc2b38d691ace 0x210c29e835b1292 0x23a449a80531e1e 0xd52112c72b128e) (w 0xb3418f81f90b3a 0x104a1aacb6b1086 0x104a1adc06b00be 0xc4c02e836580d2)) (q (w 0xf5468c836f86b6 0xd544908517154e 0x18a418f85970c56 0x2324042822503f2) (w 0x345c5778920810b 0x255429c837d1772 0xf8422e8949125a 0x175c4cd81370a92))) (q (q (w 0xb540808d8f1586 0x130435c89470c52 0xd562fc841a844b 0x14c4a385831241) (w 0xea65908843187a 0xea455389a11871 0x331c57e82250c56 0x89635c872b0982)) (q (w 0xea608181010c55 0x232404282251205 0x363c3a18316810b 0x213c1fa862b05aa) (w 0x1c8435c83a91292 0x896192872b128e 0xdf41ca8b0b1291 0x354442143cb928e))))) (q (q (q (q (w 0x31402980d90817 0x14a062c4c51682 0x134c7ae853d0816 0x131407980c5016e) (w 0xc4c0f3862b05aa 0xf2c192862910a6 0x31639582251206 0x3c5a205c53d0eb1)) (q (w 0x9c42f80b10eda 0x5a471380531e86 0x165420588431c3e 0x38ec676892d1242) (w 0x23a416a80c1016a 0x89448183cb064a 0x226406280e70e56 0x16543b68c688863))) (q (q (w 0x389c49680cf10be 0x346420c85e91c3e 0x135449085330792 0x22644748ced09a6) (w 0x14f44214443808e 0x3a0a221c4d30886 0x2ac42728619034a 0x24b46198b571ad2)) (q (w 0x24842ea83c90ace 0x14c64f84d11292 0x24d45b5853d0e42 0x3bd406280e7128e) (w 0x89448183cb03ce 0x210a227c3250e56 0x110c063844f1c4e 0x3ca40f380691dea)))) (q (q (q (w 0xf2c19284310c56 0x31439582251206 0x3a7c10b40c59132 0x254418a82d3134e) (w 0xf841f68b3b0392 0x1ae404083250c52 0xf4c3a78c38844b 0xf2e35c808114c2)) (q (w 0xf2a106c5f30419 0x834490892d044a 0x1c6a106c72b064a 0x3b5a112c3250bd2) (w 0x240c4ea80531642 0x3140408225041a 0x23240428899064a 0xb60ac8065005a))) (q (q (w 0x1962f083f31889 0x2161f6856d0911 0xc4a062c35919b5 0x1042106c05f00ba) (w 0x40c0808ee10786 0x2b0c09b845c844b 0x3d7a1e5c6b90202 0x1ccc01643d38bc2)) (q (w 0x148423089b48863 0x110e73583830a52 0x14a062c60d0189 0xe2c4da444f96d6) (w 0x30c426944678706 0xf12235c4c115fa 0xbdc2698261179e 0x149c166831f1862)))))) (q (q (q (q (q (w 0x27d40e144898a36 0xc4c77a805d10ae 0xbdc71a8a5703da 0xb3418f8a5f05ea) (w 0x3b2c07d44938022 0x124c06380f302de 0x20ac23588370912 0x146c2938b6b107e)) (q (w 0x11ae029802d1702 0xee48381e50075 0xb341df87a909bd 0x8dc18f803b0d72) (w 0x796029846b05fa 0x8de4aa8b6f12f1 0x395c0e18a0310ad 0x2d44dd82f7069a))) (q (q (w 0x19c18f88050182 0x30616688650fb6 0x1654735887d0b4d 0x65c48685290a42) (w 0xbdc4858b0312f2 0x38c648834d14ae 0x20e4060802516be 0x243c46a831f16d6)) (q (w 0x219471a80e70d82 0x30f440240c1859a 0x19c06088f90202 0x30643282cd0fb6) (w 0xefe166831f160d 0x40c0338e5d11f1 0x2d7c166831f100a 0xc7c060836b077e)))) (q (q (q (w 0x2dac41c40c1859a 0xc7c4d280c71c4e 0xa521dfc6b911f2 0x215a235c0631222) (w 0x122664489790a36 0x165411b844312a9 0x12242fa8a2d01ae 0x159c2358805016a)) (q (w 0x2354166831f05fa 0xabc48680e7121e 0x219452b826b06c2 0xd34029836d1072) (w 0xf5c0718aba81af 0x23e41df834d01ae 0x1ae435b830f0622 0x30602980c10d2a))) (q (q (w 0x2dec24480db1009 0xc4c0f686e70a36 0x28fc71a88530d2a 0xc7c1a6836b14ae) (w 0x35e3608865059a 0x15242b38a0511f1 0xefc5e4837d12aa 0x79448b80c101ae)) (q (w 0x3060298431005a 0x1dea06bcde91231 0x19343fb87950c3a 0x1b0c2e285c708e2) (w 0x1bac3738bdf0d06 0x253c42489330a4e 0x2c0c38f894111ea 0x64452b8e3504d6))))) (q (q (q (q (w 0x35c166831f0392 0x7961b5836d069a 0x149c35c8cc31211 0x220c4a788490fb6) (w 0xdb41b581e5160a 0x79606b82cd063e 0x10c40f2808f1751 0xb4060871f005a)) (q (w 0x306016872900a6 0x10ca0f2c7290059 0x35c452c41ed806a 0xabe08588fc846f) (w 0x3772187c10b11f1 0x112401543118892 0x2f021dfcc1f16ae 0x110e15e84b502f6))) (q (q (w 0x11ae41e881b1006 0x2860cf80a1183d 0x20ec3f484431031 0x3a44038846b0142) (w 0x146c664446b8196 0x20b43f38b810913 0x46408e846b113e 0x205a235c16f197a)) (q (w 0x35446df88390886 0x404235888f100a 0x282221c0e70206 0x286065819f11ce) (w 0x364406384fd1701 0x2bf43f4446b9416 0x5c4235883b0a16 0x2860508d9088d7)))) (q (q (q (w 0x24ca249c931124a 0x124c23589270142 0x2af42308adc8143 0x148c28e8af108d7) (w 0x22445c0855b0b2a 0x227c44e88891126 0x2bc0e740a18142 0x1a3c4738d910f02)) (q (w 0x2434360819f0b2a 0x245c48c888f1216 0xafc35182d50142 0x2c543d084e88143) (w 0x67c7b38a25040a 0x223c485890d0d82 0x3892057c9171232 0x73e58a80ad0d82))) (q (q (w 0x112c55e8f210401 0x300c0b78f67183e 0xf40e789311702 0x81403b8a2506f6) (w 0x30745f941cf833e 0x253c4998b15015a 0x28941028077039e 0x8120e7c03d033e)) (q (w 0x2fe456e80770332 0x148c28e8af1157a 0x2e042ad866b1c42 0x2494493891b0d82) (w 0xf405781cf11b2 0x148c28e846a839f 0x2e042ad859515a2 0x227444488931122)))))))) (q (q (q (q (q (q (w 0xf405781cf113e 0x110c050831d0392 0x3040f28431005a 0x28617e84db0d72) (w 0x233a057c3311601 0x18e4466871d167a 0x22fc2ed8599041e 0x2a8a0e7c731117a)) (q (w 0x6e2100c3fd1886 0x2fc6dd8b8d0162 0x8041fc88551002 0x16642ed80af0982) (w 0x36dc54240af8d52 0x73c2ed8599015e 0xc9c5d040af8e4e 0xcc464a40af815e))) (q (q (w 0x13f205fc5e70b76 0x67c5b1885d018e 0x73e55289b48373 0x806664875900f1) (w 0x221c107c1b916b1 0x3a5405788c10c1e 0x2332057c8c9017e 0x2be5d080af0e4e)) (q (w 0x2ef205fc60f041d 0x1a1c372420f8736 0x1d1c5a2439b85ca 0xff64f88b4487f3) (w 0x2be5d08327015d 0x562221ca0700a5 0x2be057846b8cca 0x1af2112c2251335)))) (q (q (q (w 0x124e35485e50662 0x134c02980c71095 0x2efa25fc4c504c2 0x14dc2a18d7509ce) (w 0x2d541ac88271092 0x26540298b59033e 0x1af435d832d02b2 0x3b9449386a90bca)) (q (w 0x131e249889f011e 0x1aa42f283a70d79 0xd0e16883428993 0x67c0ac8a291329) (w 0x146c264834300a6 0x249c05786bb097e 0x124c44f808f1dca 0x1fc03d87ee897f))) (q (q (w 0x35d42618c0e8993 0x132426382010c6e 0x2d541ac88271092 0x14c5ac82c1033e) (w 0x1aec1968159132a 0x1aa42f286bd015e 0x227c0478ee5124e 0x1bf2249c4bf0926)) (q (w 0xd645e644bf8a96 0x13263078a54898f 0x77e00b8e5b03bd 0x105c2e884510831) (w 0x137e1a48da888a3 0x28aa0e2c4c30389 0x139e3078bfd1ed6 0x8c2274cb0d1661))))) (q (q (q (q (w 0x8c6253849d1a32 0x12da253c0171e29 0x104420b845300f6 0x1740338450896f) (w 0x13f607c811488a3 0x14c35485e51421 0x1a8c26685ae8a97 0xcb61968052899b)) (q (w 0x153e010801d1551 0x34ea2c1ca2b1215 0x16be41d81750a4e 0x129a070c0e100a5) (w 0x19046e844a7803a 0x14d42a0854e8b7b 0x1c7467c84928b97 0xf02057c0af0a96))) (q (q (w 0x134465a8519016e 0xd5c72386e4816f 0xcbe19780528927 0x327c20d84c50461) (w 0x30ca2a5c3d5154e 0x175646188c11466 0x3884646852312b1 0x175e31d86c10b2a)) (q (w 0x1b3429a804109a5 0xdb61b680528bb7 0x14a009c0131d2d 0x2e3426845e599f2) (w 0xe244f245e78bb2 0x6ec1b582f28c17 0x187e246866e8c3b 0x22640578c5d1125)))) (q (q (q (w 0x227c398888f08d6 0x18ec5d846218e3a 0x1884393889c8c6f 0x22742938f268c43) (w 0x324c22c8ef88c8b 0x22441ba88988c9b 0x195e0b8805286eb 0xe7e1d0839f1971)) (q (w 0x122c5c182930149 0x1b4641858d101a 0xebc1d88175023a 0x412052c8990a4e) (w 0xe7c38880a50b2e 0x193411384d30a1a 0x4cc17e857b1926 0x39c67f8719113a))) (q (q (w 0x1c7c26086b109e6 0x191438c889d0cae 0x2232052c89f0e32 0x1c6444e80a51ab6) (w 0x1c7c44c40a5913e 0x5ec15e8d1e8527 0x4640638a00873f 0x2ee431884628743)) (q (w 0x29c1598543079e 0x2034046c17b011a 0xa4c332848b092e 0x227c052882d0e32) (w 0x236332808c8567 0xf3c5dc8b8306a9 0x5e428d858b0a92 0x1994046880d1906)))))) (q (w 0x33fc3f3408d8c42 0x15242608cc904f6 0x12ac40681790b16 0x1ac4159808d08a6) (w 0x29441687190526 0x8d913e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(4,15503483006),(5,1000293939306824141793743487026),(7,1805979735667294212),(9,12215050373),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,2147663877),(21,178125984538633),(22,1966192),(24,32039854985043497856811029),(29,1135024766191050876),(30,7181353014),(32,5071152112789361013403091452731526),(33,163423802734129352690551111686),(41,1474612),(50,1085494518219407493),(60,80273342496881),(66,8781663607213365256334),(67,67798659899040244571357978239244173341),(68,8117414157133615865989),(70,532376180539687335543301398568),(71,17047003262),(72,9408956492909435781240),(73,55528558764037),(75,101553901355201108105232400),(76,12416639028),(80,628943061604284696823627841648),(81,76171182113334439884259496),(82,6198673515649463287837),(86,68726255132717),(87,2040039),(88,13154820243),(91,619037123143232545578948927622),(92,74357276821027540949966995),(95,563012082606710825),(96,12281839668),(97,132506520838351),(98,1067422939064213533),(102,2535581006038571652189612952322077),(106,108312969494662),(107,123153758945376),(112,10537312308),(116,218257487486980),(123,2150190460839210870385626239385618),(125,4612163453320041775122),(127,391843407506776071),(132,14362787991),(133,2072663),(136,887277853652852772),(146,549493036447866899),(147,8080516178032094101661),(150,127008962437301),(151,8560253110688288637014),(152,309516142871230884815804071958),(154,563017030140936269),(155,1108009218089869462),(156,3911173667720398561356),(158,1139537711398051893),(160,3210017225841173512199),(161,66498963579883003948712076),(171,138849662396992084963562174950457332613124),(172,2039920),(173,6375858196),(176,220702222412103702),(181,85771571437601),(184,68725986730013),(187,4169401061505434361873),(190,1013431976714281105),(192,131948911976501),(194,22542136016913),(195,224307217989731),(196,216060880781411),(197,138554573168781),(198,1121518367771648162),(202,17114325164),(208,981902930092851399),(211,10773132750418941878276),(212,10773348923201055662084),(213,139105000063133),(220,4612172462716575195177),(223,810742502202318980),(224,8892375578158698905764),(225,1026915284316102788),(226,14698127508),(227,1026919682631049348),(229,38387305946415151916163113),(230,508963389318750249),(231,172883715414947216320500868356935667630124),(233,508966136688713776),(236,62129789706317),(237,10847144912193109426215),(238,10847144907794660253702),(239,981897979001733253),(242,2072688),(246,7637681711578803675270),(247,8523364137141049639047),(249,127558852305022),(250,1035923583082487942),(251,1035927981732978822),(253,279807698249605407915045617680),(255,1013431975908999325),(256,120956816244849),(261,8560329696077518348423),(262,855785096552194183),(263,563005482785480745),(264,1080964527896445060),(274,574474001627545014366379458692),(275,9298167939327006572692),(277,37480832969660160073408558),(280,8302016733900568805522),(282,37480611392548597035008028),(283,20605184110272963916698429520840228892),(284,131951932645510),(286,47832446869511),(288,125908510580791),(289,125908846616709),(291,77078097870489597529219142),(292,102266259734690),(294,29140346839060),(296,9076766473646994128993),(297,38387527307363277884268585),(301,563012082002665501),(302,105016045478050),(304,14765432979),(307,8560329705974398378119),(308,138554371768461),(311,572013781216280623),(312,13154099221),(315,14647012062340917231639),(320,14647151679976814059549),(321,631419243840500862888850063522),(322,30240126795781),(323,8560329707621518287023),(325,139103053660256),(326,9372026984762030350542),(327,9076811512392852275335),(328,8707908163813708087502),(331,1044949476652384391),(332,30239321489415),(336,68725651185693),(339,968378385771700374),(341,17614238573116593933007789571059007492),(342,70126220901793329763860616),(343,139103657705574),(346,123709488013469),(347,8892109854234201129096),(357,2068969206700267034382850647465988),(363,572018181410316326),(364,6308945990),(367,131949919002691),(374,32038674262801896899411984),(376,1080994216388567221),(383,8523702366),(385,262474118076930293647676858374),(389,1876131),(390,8523620407),(391,139103255052384),(392,490930296091484166),(393,855785096552431766),(397,15503908959),(401,1121531562716225717),(406,16711622708),(407,136901614182452),(409,8560329651539981877303),(411,33539064520726),(412,38388006967747942472499229),(413,74961592138865116760277112),(415,4787215711312213236697871265726632),(417,103366241058963),(418,118210654445701),(419,594281345004146879235148103814),(420,563017031214342189),(429,114362363994247),(430,67627347927078),(433,896314743211597958),(434,936856484767137927),(435,125909249368228),(436,68725986951197),(438,12684861492),(439,7674728344656092258439),(440,64986994536002494467932180),(441,9372063014108469371037),(442,72543961648848825087393832),(445,55529833930793),(456,110621361578704934185582662),(459,1135006621899997308),(460,631423775873361286408464285858),(461,563009331076177940),(462,53332153090070),(463,8892267504960976068744),(464,112710478200854),(465,144296838723718670210980275740364159229956),(468,1080982120351064196),(473,4612194980714175078420),(475,80273342496835),(479,1459222910895161353),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,8302003219251651166355),(486,178125984538628),(489,132506654629974),(493,120409678053511),(494,70126147096801536703266953),(499,1468229559387799623),(500,1468220762757849094),(501,1468229558850871302),(508,20771479608897131142536888386639151108),(509,57430765626243213715308701),(510,2535581006945450578922960612229140),(511,1035945575865442438),(512,139099496120360),(515,1135030266232430748),(517,15100780691),(519,8560329707622524969126),(526,42374132432687432042625728914939805858),(529,14647210247115820941390),(532,15053020595190753755202),(534,923326993851793540),(536,1843312),(537,932334193106534532),(539,563003284902903825),(540,986377388634980484),(541,563017031214809165),(542,119860593524899),(545,1026874047126208553),(551,12282208308),(552,8560329701575210754183),(555,103915527094324),(556,14094540948),(558,981902929958592674),(560,572025878931587117),(563,314468809833471633322033012780),(564,16980090932),(565,2040049),(566,463924093772029993),(567,69827377619015),(569,38387453479846891496267846),(571,968383332164452484),(572,563012082741321796),(573,136903627776207),(579,563000534513369133),(580,10537181277),(583,2576175536713881281387383289954380),(585,563017027187785773),(593,72846562295392469364818062),(594,68727664648261),(595,981900731069595794),(598,1044942876897771655),(603,594281344819656934246227411079),(607,53332421566486),(611,563009333559205917),(612,563012082607030340),(613,9076816019291618295955),(614,8744788131264694026421),(622,631415919036265032420110344324),(623,170161456479584663999728471862468642512942),(625,125909182554260),(627,666601471911698492),(628,9076843046387410665607),(632,122060220711062),(635,123709488226454),(636,123709152592029),(638,391843406298644488),(640,441403896880578610),(642,262472003489930288054682533909),(645,14094147717),(647,138851324357924845425471696868562692096004),(648,69827377872951),(650,6510010376),(651,1031429330310701218),(661,172884213875445636268416117091897860112430),(662,1567320846489067548),(664,8322211907),(671,15369732244),(677,8560320698225723195528),(679,131956026753228),(698,56630687752199),(705,68917036422390967108599844),(706,68725651234869),(708,8560172009060684791828),(711,563012082606710829),(713,6510010388),(717,15436906723),(724,486444289657118765),(725,1040432681274720431),(726,8523636823),(727,68914527674210739202826327),(734,2576175538829833561149505236582446),(741,139104328851662),(744,1071984270166769830),(746,72544035706072435863879734),(747,2576175538829649066693219771400258),(748,1013431426019033128),(749,76472749431397802812129414),(754,12080635959),(755,69219305189670870863642664),(765,17614360195764928077464281604348329988),(770,108864805601361),(771,47831507435527),(772,140202431144086),(773,572019281996005431),(777,37480722248663321169739820),(782,1031425481885761709),(783,508967238280945743),(785,3763487110844574400551),(788,1966243),(789,131951194325124),(790,53332622835741),(791,860288146155643045),(793,1080994217999302828),(794,1135039063399170220),(795,572019281996030007),(805,110621398517234025747955790),(807,114362497958021),(809,8560320698774472671368),(813,139653010940109),(814,1144046262788341934),(816,1260136399559208892119734373530681077569470468),(817,596758434119235748101247860910),(820,68726725271643),(821,8523620432),(822,2150158270771006118243477641109550),(827,33854018585804027250196524),(869,67625804152854),(874,7932928714644005372054),(879,563017579627978772),(886,69825297080375),(887,140202162667727),(888,56630687965263),(889,15369691229),(902,9150553435095270719608),(903,29139004432392),(907,138003609215111),(918,130857387729111),(924,8523276326),(925,1769950938648330244),(926,1787965337157812228),(930,1823994134176776196),(931,1842008532686258180),(932,119989097627480888594112530),(933,19948751844240868136501252),(934,76171440408285519812329668),(936,3691249684),(937,55531578957860),(939,69217939977471082215030897),(940,14765236371),(941,15089787958355189424134),(942,69825095983126),(944,10940022939),(946,3318043),(948,144296839433615389063801394304991000436742),(949,3252517),(951,3350821),(953,262460819745340580137078677510),(954,3285287),(956,3350823),(957,1769972931565568044),(958,262462330902642123870004674578),(959,1783483730447679532),(961,1819512527466643500),(962,1842030525603495980),(963,125351506649129),(965,572019281996005467),(966,64986552030355444596727918),(968,3350833),(969,14352044320389790793794),(970,14499618272979467206722),(971,172884214058004656884367110241024872038463),(972,9150292207624044707960),(973,69826370846779),(974,1085495068646228164),(976,69827176046639),(978,1004416529646256264),(982,8456732784),(983,3252549),(984,3691397158),(985,6632662411320140293001569326694466),(987,2679109),(989,3252551),(990,3318087),(992,14942340130748496445506),(993,1801489334743490578),(994,14610298737421724516418),(995,1837518131762454546),(996,68726255394893),(1003,69825498677280),(1005,74355690229880072573337762),(1006,21104030014092484896046889293444563007),(1007,8214690355266556165292224770646037),(1009,1116968032187777040),(1010,80273342496875),(1011,756685010740740136),(1012,1026900988382969956),(1013,1134987379439861884),(1015,1143994578694602878),(1016,68010121102126211715170406),(1017,508967237811183693),(1018,1117016417478754424),(1020,98966516703367),(1021,963850593599782998),(1024,819735405523927094),(1025,1035908187637710950),(1026,1008886589873487968),(1028,9150242661430939549736),(1029,657604719426961424),(1033,8523224525002107011222),(1056,69827377635407),(1061,454893802491289620),(1067,125908847050900),(1068,54429382639636),(1073,47832447131665),(1075,508960089374457885),(1077,47832715681845),(1079,6510313559),(1080,76171182117838041390915780),(1081,1144050652847726647),(1082,572025877991931983),(1083,218258158952452),(1084,1044961019980849285),(1086,32039854985043497856811012),(1088,8523276338),(1093,486444289657053225),(1099,22541464928263),(1106,454900949786730537),(1112,39035414544391),(1116,454892702778163205),(1117,1008928926910300366),(1123,68726724984891),(1129,2150098844208105591415721020260358),(1131,132506520920200),(1133,1117012568181407864),(1135,3557064723),(1137,16107003984),(1138,32989308690452),(1139,56627600588807),(1141,77075810226508334890238102),(1143,1116972980930379896),(1167,1085494517749563588),(1179,62125158744081),(1181,26391030841361),(1183,55617339886213690410459230),(1194,69827377741886),(1197,609136323133165828765366542398),(1198,16980263117),(1199,69827377766455),(1200,563003286044123168),(1202,1071984270166614182),(1203,572025879736934462),(1204,3763527634444456624148),(1205,136904097587398),(1206,51682885394454),(1207,16979828883),(1208,16846127252),(1209,34088551882774),(1210,47832917008437),(1211,1148539965200285846),(1213,6936791021115222950025),(1214,47834259308599),(1216,14094344325),(1218,6510272582),(1219,307041169708493862060008423452),(1220,138555176222816),(1221,16711123040),(1222,60480052568134),(1223,139654687867004),(1224,16711139452),(1225,13540387581146570522690),(1226,8456732792),(1227,127008962699430),(1228,1148541614467727495),(1229,127008023134358),(1230,572017632124526614),(1231,9076626847213796114495),(1232,15101214925),(1233,122060220317831),(1234,1112492474403037332),(1236,30240126828564),(1237,1139548159443697773),(1238,9408979024651467792504),(1239,136905774579798),(1242,262470492037476332793191841836),(1243,4685936918815998140457),(1244,16912310364),(1245,103366442524819),(1246,896315842521899142),(1247,14765711508),(1248,9408695262688423854230),(1249,9076653869361651695763),(1251,139102315061396),(1252,32989040254996),(1255,14765416596),(1256,125908846616723),(1257,13758603411),(1259,572025878663061566),(1261,15503909014),(1262,69825498669118),(1263,7181492262),(1264,1071984270166909094),(1265,1148519070989205558),(1266,572019281996005438),(1268,38388006936217796808704029),(1269,9224371956933029240979),(1271,572008835561537558),(1272,15089828501748629897236),(1273,5839044627),(1274,1085468676608802952),(1275,9076816020391130185906),(1276,572025878662783005),(1277,454896551270359060),(1279,8892375579258210533540),(1280,13758603412),(1282,135254830145686),(1284,14430011413),(1286,127558718603428),(1289,105007051849766),(1291,2271904730338006202848682145497134),(1292,34088551882790),(1293,140200014946439),(1294,132506655170765),(1295,76171182117838041390874820),(1296,8080498149338322731155),(1297,32989040255012),(1298,454892702644117542),(1299,115461875015701),(1301,563012082606768164),(1303,69825498578976),(1307,572010484829044791),(1308,30240126844950),(1311,9076626847213796294806),(1312,114905475416096),(1315,53327790481416),(1316,846777897297813668),(1317,62128917241873),(1318,463924641380319239),(1320,53332488618001),(1321,47832446959624),(1324,307041169708493860410606764060),(1325,9194176532),(1326,1906761924259398075710938697220100),(1328,1108009218089869510),(1330,56629010030633),(1331,69825297104947),(1332,53332622934045),(1333,70126220757660545743331415),(1334,1769950940997263366),(1335,7181320242),(1336,92367298945064),(1337,9999482902),(1338,97926976340410231442186276),(1339,1121513967375269942),(1340,963856087936049173),(1341,14765711381),(1342,563012082607079492),(1343,563017031214735452),(1344,15301697604),(1345,463918595073040425),(1346,1044961022799282309),(1347,342311506978865158),(1348,8523251547150365376647),(1349,29139205857288),(1350,13355458647),(1351,563000534983155732),(1352,136901412503606),(1353,62129655373895),(1354,140202094755926),(1356,68723168157725),(1357,8117513256110117003314),(1358,9371909852130196578344),(1359,1126035161940942995),(1360,32039854985043497655132164),(1363,15369773275),(1365,1044949475913932933),(1366,14430011540),(1367,1080987620258488526),(1368,6308945939),(1369,127557309071495),(1370,495452589698629654),(1371,572024230469492830),(1372,14362534021),(1374,8523595835),(1375,1040455223410835663),(1376,69825297096763),(1377,118210789040275),(1378,135254360244374),(1379,109408789782626),(1380,83015275544584),(1381,8117513257767505510534),(1382,436900846203625504),(1383,103915527094429),(1385,136905708314808),(1386,76473118411319672397496482),(1387,9076694401758298259591),(1388,55617266090229096805867612),(1389,1144046262788087982),(1390,314470321470415540720478142508),(1392,8275532637455768428794750962253856),(1393,56629546967087),(1394,569516195697485668369336287366),(1395,495452588557656105),(1396,4685981958109665878057),(1397,572019281996062758),(1398,14610330271413866733609),(1400,69827377872990),(1402,574473998380395573308752715798),(1404,1144052858179518559),(1405,571983915489803958286568579094),(1406,118211594346631),(1409,8523251547150365376687),(1410,1148519072331612326),(1412,114362968227976),(1413,69827377684542),(1414,9076843046387410083975),(1415,572025879736934494),(1416,8560320698771720708229),(1417,1022420481855627428),(1418,68723436593188),(1419,1022418282630906004),(1420,68723033800733),(1421,16711950460),(1422,1013430327111630998),(1423,69827377856604),(1424,15100780677),(1425,9372026932528314458153),(1426,9408956502805039865976),(1428,887265758219247657),(1429,4686036006804967399511),(1431,572019281995890736),(1433,68726725247027),(1434,81915763933192),(1435,572019282331623472),(1436,66497856797758229383905413),(1437,56631627399206),(1438,572025879535558743),(1439,140200014946454),(1441,38388006936217796809031732),(1442,1010196855158174857030407831584),(1444,69827377872958),(1448,68725987065885),(1449,968375087236694163),(1450,62125158727697),(1451,56631627382820),(1452,4612194980714644938793),(1453,4161200178),(1455,846777897163571333),(1456,9408965508355497582782),(1457,563009333827960868),(1458,508960090381459488),(1459,2150190453584585897409895756611588),(1460,9999482888),(1464,463924644199129120),(1465,1139547059999326328),(1466,936862535100989575),(1467,123314603042287727034376258),(1468,138553766846531),(1470,1031438677770051719),(1471,138003139313814),(1472,8523620444),(1473,15503966423),(1474,968383331761438748),(1475,22542136090629),(1476,9371914363979785339006),(1477,53332488708128),(1479,47832447107091),(1480,139652338819167),(1481,8523595831),(1482,129757943210148),(1483,16107003952),(1484,1031423831812882568),(1485,463924642386993193),(1486,572019281996062790),(1489,139103656788064),(1490,4161200147),(1491,572010485097168925),(1492,103366375415972),(1495,139102583242838),(1496,69826371133495),(1499,120960373399709),(1500,15369732311),(1505,14832099425),(1506,8560320673483221794948),(1507,21104030011616605038841566175724806188),(1508,1107989974220185750),(1509,7584178256),(1512,16912310332),(1513,572025879736918076),(1514,342311506240749574),(1515,32038784983802034472189980),(1516,37782916774036839080493084),(1518,139654956302432),(1521,56631627014151),(1523,8389484636),(1525,120960708944029),(1526,8892375587506359509128),(1527,7181475876),(1528,122060220317767),(1530,1085494518219407496),(1531,262472305868950137102397882384),(1532,277330608654923736974124138512),(1536,16979574880),(1537,1144052852139499615),(1538,9076798001593969983634),(1539,9298127387684947132540),(1540,121502545199136),(1541,1040449724644516002),(1544,563003286043754525),(1545,1135039063399170237),(1547,1144031959606591520),(1548,122408425186410819356295234),(1549,3691421734),(1551,59380540940324),(1552,1108007568822427798),(1553,12027772588649064611918),(1554,224305472905220),(1555,238715522013962260),(1557,139100503318676),(1559,1044962122311065735),(1560,99515802632220),(1561,59380540940356),(1562,9298185903690354507831),(1563,139100503318692),(1566,14429888645),(1567,68726725288027),(1570,127557309087877),(1571,51682885427238),(1575,936857587298787463),(1576,4685981960860659916841),(1577,136903559970902),(1580,17614360195764928077450771906454241284),(1582,572025879736934497),(1583,7248584771),(1584,98530332310453589293457414),(1585,53331683303456),(1586,4685981960860659458085),(1587,140202431144134),(1588,88255311515560969450618884),(1589,5172623582532897679568312717508646),(1590,68725651431484),(1591,136904567349432),(1592,53332488675360),(1594,563012083211083824),(1596,139103322013844),(1598,563012082606833724),(1599,69827377766429),(1600,74356280566225577106915463),(1601,62128917282833),(1602,51682885427219),(1606,572025879736918108),(1608,1031425481885761669),(1609,815243901531111464),(1611,1031448572636012581),(1612,8523538487),(1614,14765711556),(1615,15369732306),(1616,563012082606833700),(1617,8560329651540653170743),(1618,62127776063527),(1619,563003285842878496),(1620,1108007568822427783),(1621,1013430876867518649),(1623,5839020087),(1625,9224480049372071608498),(1626,14765670533),(1627,53332488618013),(1629,29139205857302),(1630,53329870954518),(1631,139104396026004),(1632,62128917299217),(1634,69826572509251),(1635,1108009217821393103),(1636,14765236357),(1637,123153825849411),(1639,1148545463832297679),(1640,1108003719927685270),(1641,6510272579),(1642,1013430876867518624),(1644,5839020054),(1645,69827377856572),(1646,70126147096801536703266948),(1647,463926291520200745),(1650,1121531562514907305),(1651,15369691284),(1653,1801492083522560018),(1654,15369650324),(1655,122060220211335),(1657,4161200181),(1658,139102650605716),(1660,8523276341),(1662,135254830145734),(1663,1108007568553951367),(1664,122608030015634),(1665,1080994217999245484),(1668,1108003719927357575),(1669,454917441991213061),(1670,139103322169477),(1672,16980304077),(1673,91816133935174),(1674,1085495067438252168),(1676,123709689569415),(1678,2292162378722577750530310229311524),(1680,69825498677277),(1683,2068969203677620443952951140073476),(1689,114362498031749),(1690,423386197419933718),(1691,571987392802971689),(1693,572010485164728352),(1694,8523251547150365376678),(1695,8264956577924736532508),(1696,127008694296791),(1698,88859848212345678522023942),(1702,68726724976693),(1704,3557007382),(1706,563017029805056045),(1710,572013783363805225),(1712,47831507533831),(1713,69826371084375),(1715,8523726935),(1716,745559),(1717,3763487110841554223108),(1718,2576128491667288936085707345477676),(1719,124809335308436),(1720,53332622811168),(1722,1144034166146474110),(1724,1144037465621504206),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1736,454892702778335252),(1737,262472305979671133941301526556),(1739,572024230469533775),(1740,3984951620871116988437),(1741,1031427681043259561),(1743,119687567288493311217205314),(1744,1067476821644779680),(1745,120960239321221),(1746,1062975420302393508),(1747,8523538514),(1751,69827377356839),(1752,32040297760945562395926534),(1754,896286152419237989),(1756,4686036006804967432240),(1759,2751643665),(1760,1085497267938148548),(1761,8191322725117680476198),(1767,69826572509271),(1768,309519165997544756919495245870),(1769,463901001746030614),(1770,463918594066391081),(1777,6510272592),(1778,7933032305682778603656),(1779,140202765844576),(1780,17113677920),(1782,508967236468842544),(1784,10773132750418941878293),(1786,2150190453584401461496005454520324),(1787,25994783133581884581265412),(1788,1112492474403037348),(1790,279808000370424893023302664236),(1791,252559717282696764445979361284),(1793,4612194981816908029993),(1794,1010193228196248572405989523504),(1795,572024230469492833),(1796,981897982156013608),(1798,563000534983155748),(1799,279807395833728110513388732462),(1801,17614360195764928077464284904494039061),(1803,262463237744594295481530769412),(1805,16980336836),(1806,17593662578695),(1807,5838905373),(1808,572024229798355023),(1811,5838708756),(1812,88859848225856477404135430),(1815,140200014946327),(1817,4612109407376003186714),(1818,105015642783906),(1819,508963388110798895),(1823,69827176570927),(1824,47832312840211),(1825,572024230469156911),(1826,9076870067983295496291),(1828,572024230469533743),(1829,132505782591621),(1830,628947897750361596845895303334),(1832,5111761501465224958596606862622853),(1836,56631157776391),(1837,121509860581509),(1840,47832447057940),(1841,7010609525906457469073),(1843,69826370846771),(1845,572013783364001814),(1846,136904633729126),(1847,495452590436704303),(1849,62129655373872),(1851,1946337288),(1852,132506520756388),(1855,1112516666678870180),(1856,132503433453731),(1857,262474421489161483201370275844),(1859,69825632911422),(1860,37480611401557445557133340),(1861,60480052453383),(1862,55617339782623201728381015),(1863,2292174748450383325177172637827076),(1864,53329065590801),(1865,53329065574417),(1868,391843407708028957),(1869,132506654990502),(1870,1044961022799421573),(1872,5838708744),(1873,15101255885),(1874,572019281593229374),(1876,22541934690321),(1878,22542136033287),(1879,9408884439714383716527),(1880,562979093835259945),(1881,418872699906048006),(1882,139100570427549),(1884,508967235126427693),(1885,2150187984958800258231751212867623),(1886,238718270792957957),(1888,6509740052),(1889,124809201172684),(1891,74961813071865716085694484),(1893,47830903455763),(1895,6510272532),(1897,1044961022799741061),(1898,139104864895072),(1902,4095636590559383044100),(1903,53332152852509),(1904,7932987261437885997188),(1906,15504023716),(1907,62127776047141),(1910,56628540252201),(1914,950363987329343654),(1918,436896996301971476),(1921,1008892084881121333),(1923,1008906380612730967),(1928,810733704968315012),(1929,1139533865858891804),(1937,152464114740862864150737404476458273079312),(1938,121502545141792),(1941,4685981958111276490793),(1942,495452587550908438),(1943,1071983720276615239),(1944,1044948926157881479),(1945,4685981958108659130390),(1947,29139809861637),(1950,508963389520404559),(1953,463926293533294599),(1954,1010193228122421062063626649629),(1955,572019281995980887),(1956,69826371108911),(1957,1842008535035191302),(1959,968374535534575763),(1960,122060220711091),(1961,4361203391989789400602839052197981),(1963,37783470270965980770877486),(1965,117657878831238),(1967,127558852304982),(1975,572025879736934455),(1977,4612194980714175078429),(1979,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236046806d0a29 0x15cc426845d19f9 0x41213dc6b11c12 0x14dc50289eb1952) (w 0x1b4441686b105fa 0x294046827b0ae2 0x321407d408d913e 0x227444a855501fa)) (q (w 0x227c046888d0e32 0x2ac407980fa811b 0x281466483a8814b 0x227444a80a481f7) (w 0x117207ec5550e32 0x40456189d30c12 0x130457e8cc90fce 0x20b407e888d04f7))) (q (q (w 0x146c38c889d0a4e 0x9ea07ec887109a 0x382213dc887109a 0x13042a185370dde) (w 0x1c7c1ba427b84f6 0x1f9c5af8c91069a 0xa9c50d82cd0202 0xe540b88053063e)) (q (w 0x9ec4168719113a 0x14a13dc0fd110e 0x21bc446429396be 0x227c04680fd04f6) (w 0x234390888e811b 0x1994218408d913e 0x2554200889c81fb 0x89213dc08d0cca)))) (q (q (q (w 0x122c05085e100ca 0xc34335837d110e 0x199437d884d04f6 0x23407e888f0ab6) (w 0x19628d8bb90982 0x23407e8b81111d 0x294538406580ca 0x156c44a8065111a)) (q (w 0x19604680fd111e 0x234050c30d110d 0xfcc605825081fb 0x89635c84c1109a) (w 0x22641128e071125 0x292112c08d00ca 0x2254112888d153a 0x3f404686c10df6))) (q (q (w 0x29f464f889081fb 0x1a2458f84a50a36 0x13846e8852b0972 0x35a43218641157a) (w 0x22246b3856701e6 0x1b040328899112a 0xf2a112c08d01fa 0x20b459087e713a6)) (q (w 0x17645dc88910672 0x130435c8afd198e 0x22544448225111a 0x2340328899109a) (w 0x1792128c0fd111e 0x183c58f851b04c2 0x9ee04688991122 0x102c0588f1109ed))))) (q (q (q (q (w 0x2a9c1ea8ce70bce 0x223c03287e704f6 0x1304128888701fa 0x14c54c882c84f7) (w 0x223c13d8c3d1642 0x9ee128888701fa 0x226404689671125 0x382402e8b088567)) (q (w 0x350455f89db1a32 0x2341fa83890566 0x221c07e888f00ca 0x3f613d84c104a2) (w 0x3f607e82251119 0x10ec2b183870a55 0x358c5788b491eee 0x1cac44e42258d82))) (q (q (w 0x1ae454f425181fa 0xc344ed88870b36 0x223c04687e7016a 0x130465a8bb904a2) (w 0x344470486cd137e 0x3f444e8a71111a 0x28657e80a084f7 0x94444784c104f6)) (q (w 0x23407e8a71111a 0x1304050808c84f7 0x223c07e8a71111a 0xa043e240a184a2) (w 0x5d44438867174e 0x324c4168ac300a6 0xfb405082010fce 0x32d44df827b08ca)))) (q (q (q (w 0x19444c88951112 0x29c444684c1011a 0x196128888f01fa 0x9444478b810119) (w 0x222032c0650a36 0x3a46a840898a86 0x2862aa80a4811b 0x2a3a052c2b500a5)) (q (w 0xb4402940fd8a4e 0x9ee28e858684a3 0xa0632187a10ce5 0x2cda159c10b1279) (w 0xbbc10f42b584ae 0x6b402942d18436 0xbce1798052835b 0x14a17bc2f700a5))) (q (q (w 0xd8402942f585ea 0xd561b58052863f 0x14a17cc2f900a5 0xb6c07242fb85f6) (w 0x37606e805281cb 0x14a06dc0db00a5 0xbbc02940e381c6 0xcae195805285df)) (q (w 0x14a0d9c1b300a5 0xc84029436192f6 0xb3616680528643 0x14a175c2eb00a5) (w 0x6d402942cf859e 0x6ee0dd8052836b 0x6fa0dec1bd00a5 0xb6c0e341bf85b6)))))) (q (q (q (q (q (w 0xdae1bc8052838f 0x14a1bac37700a5 0x2cfc02943779492 0xebe589805286f3) (w 0x14a200cb1700a5 0x2f240294463935a 0xa9e15380528a2b 0x14a2cbcc2b00a5)) (q (w 0x2ea402945d9986e 0x179e4c080528bcb 0x14a310cc3100a5 0xb6c66e463197d6) (w 0x193661e80528c8b 0x14a32bcacb00a5 0x37e4029465f937a 0x19fe56c80528ccf))) (q (q (w 0x14a34ccb9900a5 0x366c02946a99c5e 0x1b1669f80528d7f 0x14a36bc9a500a5) (w 0x3a7402946db9d6a 0x4f616d813c8dbb 0x14a371c87900a5 0xb6c78846fd9ea6)) (q (w 0x98613080528e03 0x14a178c2f100a5 0x2c402941c18382 0x1c6e4dd80528163) (w 0x14a39aca1b00a5 0x145c029412d825a 0xd1e1a380528a2f 0xf6a19fc2db067d)))) (q (q (q (w 0xb6c3fc43db85b6 0x1cfe3ab80528e6f 0x14a3a0cc9100a5 0x1b5402947438fb6) (w 0x28e16d80a28dab 0x14a1eec2db07b9 0xec02943238646 0xd0e1a180528077)) (q (w 0x2f121cbc39700a5 0x133402942db85b6 0x1d3e5db8052899b 0x14a30ec61d00a5) (w 0x3d444b405385a2 0x165431d8c2285a3 0x15a42b084668eaf 0x14dc2a1854e88cf))) (q (q (w 0xc1c69b8e168ebf 0x306c19647678582 0xcc44468a7703a2 0x3af23c0c0af11fa) (w 0xe043b347a981a6 0x1d9e0ce81991432 0x19a419a87a10cd9 0x2d2466d8d970ce2)) (q (w 0x19a6360843b15e2 0x19b62b085690fb9 0x1ed603d8d3311dd 0x1a923e5c19716a9) (w 0x2aba369c6d3059e 0xd3451547cd893a 0x10441fb83468f9f 0x1f5605885990bba))))) (q (q (q (q (w 0x197c1a3869f19d9 0x2c4208841b00c2 0x13540c58da4868f 0x23bc0de80e3008a) (w 0x10042da40458162 0x94437a83608803 0x226c2fa84191012 0x1bd60bb87e286c3)) (q (w 0x10642f489e5125d 0x226c1b089450dea 0x33e41c4851b0886 0x117423e84d507ae) (w 0x21ec32d8d790a8e 0x1bec28485490982 0x241467388450af6 0x17ac0bb894486c3))) (q (q (w 0x20243da84431046 0x23bc1fa84130822 0x252c54c80db0c9a 0x15244828d1108a6) (w 0x4520bbc4cf0a36 0x11f4209806d01e2 0x133c0bb88db08ba 0x1424482887b018e)) (q (w 0x1164048417782ea 0x13040bb8361129a 0x236a048c845120a 0x1e621b0c50908a6) (w 0x130437746f59992 0x1cdc01a83c28f33 0x14fc26282310822 0x2a9c64f83d50a96)))) (q (q (q (w 0x10c465a80788463 0xf2a3ecc4c115fa 0x1f663ec801f1d46 0x1f6e3f886650a9d) (w 0xe243eec7211265 0x308432b80e712e6 0x21b4260828f14c2 0x1f646a088c30ad6)) (q (w 0x168c2b48e0e8fc7 0x1a2c1638a671c86 0x246c49683050d0e 0x13c407387330712) (w 0x24cc1e480b707ea 0x1a4435884d109a6 0x15ac461886d0fc6 0x2ee426084fb1a82))) (q (q (w 0x24c205bc7d9000e 0xe2431c8b490e56 0x2d44018063010a 0x24cc6d188c309a6) (w 0x13dc24e8abf07da 0xc163ec84c10f32 0x268418280b70fb5 0x313c56240b78982)) (q (w 0x281405a8104860b 0x7c0208020893b 0x1c0407284f709e2 0x3a8c2608691196a) (w 0x1e543dc87568083 0x158461985fd0c22 0x11e44a744fb8ad2 0x24923edc4fb0c23))))))) (q (q (q (q (q (q (w 0xb43ed89271ede 0x1f6e00384db0e56 0x233c46084fb1191 0x1ccc31589990fb6) (w 0x193426882610792 0x1c5dc84c109b6 0x12723edc0b70fb2 0x15243ed87370082)) (q (w 0x68427a449d8fb2 0x331c1478105026e 0x10f42b58518826f 0x4141e084f70ec2) (w 0x720d0c1370d22 0xa3e1fa84f7163a 0x249a21ec60b0c21 0x233221ec43d186a))) (q (q (w 0xb42dd843d0baa 0xe24466443d8792 0x10f22ddcb0f0e16 0x8ec1a08d030df2) (w 0x16ec04741298252 0xb465583ad05e6 0x335404286390e56 0x4a428c854f0f9a)) (q (w 0xa3c27680630e66 0x32d426880e50342 0x4dc34886970d62 0x2dc3ec8bb90982) (w 0x3082094c49d1d46 0x13dc010856b0082 0x3a8c00c8261016a 0x1cac46640418252)))) (q (q (q (w 0x4a646088c908f2 0x252430889ab1865 0x272467c834d124e 0xf2434880c70252) (w 0x29435884c109a2 0x2ee43ec80b70082 0x1464251801c814b 0x164420c813f0cf2)) (q (w 0x17403180a50962 0x13041fa828f09da 0x29634880411d46 0x29405bc7330c55) (w 0x4dc02080d91992 0x1f64260804101b2 0x10626084d31d46 0x2d5a052c359151d))) (q (q (w 0x4a61e48343032e 0x24cc48d8c8d1259 0x13240c041379262 0x1b9c1a683c90252) (w 0x3dbc49041298d82 0x13ec4f241298252 0x249409fc9470712 0x4a61e480070252)) (q (w 0x60649386111291 0x2332094c3c90252 0x68646088c908f2 0x1ccc09b83c90252) (w 0x2afc05a8ce709aa 0xf2c010879909ee 0x146c26084db003e 0x10429c85330a76))))) (q (q (q (q (w 0x104c67781ec8253 0x13041ea8ced03db 0x7b626781ec8477 0xb2130c5111249) (w 0x98409f8c330c1e 0x1e6426d81a10302 0xf24314823b000e 0x18e409b84c109aa)) (q (w 0xf5c3158063010a 0x1ae411d81ed09aa 0x13dc2b68abf198e 0x153c3e6845d0f32) (w 0x14ec28d84c10c52 0x4a402085390a66 0x2bd427240418e66 0xccc38180859a6a))) (q (q (w 0x2cf4112412981f2 0x4fe1d28710826f 0x43439e8d710f89 0x122c699410d81a6) (w 0x686146872c8303 0x37020f6c69705ed 0x16e2112c3d10c4e 0x241a11dc5f3036a)) (q (w 0x106a130c90913f2 0xbda147c5eb1c96 0x1c644834341857e 0x9e413e8a18874b) (w 0x26a41888b56875b 0x23e2188c5950b4a 0x2ba446543cb861a 0x114c2a343d1925e)))) (q (q (q (w 0x127634581cc887b 0x3f2251c29b1c6d 0xa8c59740fd86b2 0x12845ba44ed9046) (w 0x13ee0b5858c89ef 0x151c76186250521 0x144652888068523 0x205a28cc70f1049)) (q (w 0x1462299c8390e1e 0x14cc288806d02e2 0x12d424f82910a6a 0x1b424584530962) (w 0x17ac1ea84170822 0x3f441845118a36 0x32cc35b89a9119a 0x143467680c706c6))) (q (q (w 0x28740cb85470986 0x42c20383ff1dca 0xd8e2bd851109b6 0x14365e1871f1091) (w 0xf546888e1b0521 0x1622061c0c30bd6 0x31c286851982ea 0x146c2f583d519ce)) (q (w 0x29e428c88368a1b 0x17ac1ea83630a1a 0x14ec18743638a36 0x14660cb8b188a1b) (w 0x20e420383ff1dca 0xd8c2868511122e 0xf74676450d8e66 0xf761ea8081006a)))))) (q (q (q (q (q (w 0x1a4c48c80c50b61 0x13041ea8a0512ee 0x146473c40c58082 0x1c0406285090a8e) (w 0x245c67385eb07ba 0x143402088390186 0x2d4062451186c6 0x19ec2dc40c599ce)) (q (w 0x14240628439007e 0x20e4288841b087a 0x339c02080c3122e 0xf5418583630a1a) (w 0x235c2a3403f8bd6 0xb6c34f807d044a 0x1cdc1ed8ced197e 0x17ac1ea803f0022))) (q (q (w 0x131476980e48023 0x4426884d90d3e 0x72008c5eb07aa 0xf14112807d1a2a) (w 0x1d6434f84c30c8a 0xf5418584d10486 0x2df201fc0110bd6 0x129c32283c5093e)) (q (w 0x17ac1ea830b098a 0x7424f82968187 0x202c0bc8588818b 0xf0c4028411096a) (w 0x30c67680c701b2 0x31429e851b0616 0x4401f85430a6e 0xa3a061c3d50bd6)))) (q (q (q (w 0xfc29b80c307ba 0x462f583d50022 0x129c06286dd0865 0x280467681c50d3e) (w 0x2c42f5830b01c2 0xa4201fc3d50022 0xf1420884d10962 0xc2c1e1842d0866)) (q (w 0xf5400880b10bd6 0x12a455940c3807e 0x1a7c2f340c5818a 0x31406142258dba) (w 0x17ac008822507aa 0x31677e88ca8187 0x20e440b8ea9111d 0x2a9c01f848b09f6))) (q (q (w 0x12d428d8ced018e 0x17ac11284391566 0x4426880b10616 0x90e06184c307aa) (w 0xa3e4228cb71229 0x90c11d867d00a5 0x10e4559806100d6 0x33b4058830b044a)) (q (w 0x17ac00880c30986 0x5ac40b406187aa 0x1b408f816b82da 0x2a9c01f8061082e) (w 0x12d42618ced018e 0x89406184391566 0x17ac00880b10616 0x130c253401187aa))))) (q (q (q (q (w 0x1f434c403f898a 0x17c02e831c80c3 0x1a464040c3882a 0x90e33280c0844b) (w 0x2422148c2510d49 0x23140504297952a 0x30e11280c285b7 0x24ba112c5551209)) (q (w 0x25342ee86c1156e 0x152447787211566 0xf540ff8b210816 0x2a9c3e68167128a) (w 0x3b544a58011122a 0xc740b48844863b 0xd8e03d84f6863b 0x245218ec16f0639))) (q (q (w 0x146c29e890518e2 0x18ac06c89d119ce 0xc74008807f00f6 0x1fe638890480f7) (w 0x146c18e80d919ce 0x24121e2c53d122a 0x245428d8ce710de 0x3a4c40443db8a7a)) (q (w 0xf141ed80c701be 0xf16411853d122a 0x3cc036831d1669 0x1ec1e28bb9120a) (w 0x1ec1ea83c509b2 0x1b418e8a8a80f7 0x19821e2c07b108a 0x24e447688671ac2)))) (q (q (q (w 0xf140088945063a 0x1ec42280cf0192 0xf6e036831d023e 0xcac47780db0801) (w 0x17cc0308081036a 0xc2c1e283db00ca 0x27e44a5406187aa 0x25dc1f6894d16e6)) (q (w 0x2414260817709e2 0x3f607e894a82ef 0x232c35c8cd116e6 0xf5405880b502ee) (w 0x13045dc807b108a 0x1844828ce7018e 0x33bc04888ca82ef 0xd40bb862b15fa))) (q (q (w 0x24146738bb90982 0x18603d801100c2 0x5de28b80990625 0x17402f84fd1196) (w 0x31c01a80e50c56 0x1ec036831d0616 0x245402089050022 0x183459b403580c2)) (q (w 0x208c15187cb0b6e 0x1024497889b0f6a 0x1a7c50f85dd0be6 0x31e43908ced129a) (w 0x25141ea803509c6 0x24540088aa70f9a 0xf14058403580c2 0x252a01ac3d5006a)))))))) (q (q (q (q (q (q (q (w 0x1862aa85971822 0x3a3203dc3a9054d 0x1cac02242a38aa6 0x245455387cd06b6) (w 0x5dc475894d0546 0x4b430e892f07aa 0xb343a0807b120a 0x444a280350a2e)) (q (w 0xd9402241778616 0xf5455387cd0e56 0x182151c0350022 0x39c151891514e6) (w 0x1d0403d890502ee 0x113c1668517108a 0x186185831d0022 0x5de03084db0211))) (q (q (w 0x13bc35886371299 0x384048892f0547 0x339c5dc84c1132e 0x1a40338177120a) (w 0x1844658011128a 0x193406d862a80d3 0x4240bbc01119ce 0xbc2034c06100d2)) (q (w 0x1c6c06d885708be 0x2532084c011098a 0x194c50f87191946 0x16c408488ef07ee) (w 0xf542cc85dd0dba 0x4401a80611196 0x424236892e8213 0x1a6444d80611196)))) (q (q (q (w 0x268a084c0350616 0x2ee40bb80e10122 0x1a4084890519ce 0x112034c0611196) (w 0x104c29d87f507e2 0xf540088aa70f9a 0xf444a64045806a 0x1f541f081098e42)) (q (w 0x245455387cd0826 0x1a6444d806100d2 0x444a283d50616 0x219c0434061806a) (w 0x38c25688ee80d3 0x97c17c834300a6 0x14e22f86351826 0xd0c0718f3111dd))) (q (q (w 0x21e37b8b7305f2 0x8ec1b386a100a6 0x441ea85f3036a 0x122c1474053806a) (w 0x304c17c80e1068e 0x441ea830b010e 0x117c022851b006a 0x146c18e8a40810f)) (q (w 0x232a11dc045122a 0x24bc12fca830132 0x8ec20a83e107de 0x18d46738b73120a) (w 0xf5404381bb05de 0x226c03080350022 0x2832043c45f00a6 0x97a0ddc6a105d6))))) (q (q (q (q (w 0x290420a423b87c2 0x241448a851b0476 0x1664177892f19ce 0x6ec04385b10b72) (w 0x18401a831d07aa 0x14e029889b008a 0x27c2043cf251229 0x21a0ddc7490192)) (q (w 0xa8a043c045063a 0x2bf407088cb0122 0x339c260817707ea 0x17744978087120a) (w 0x2514022891500a6 0x1d2403440458022 0x226c08c89f101da 0x38442280c50642))) (q (q (w 0xc7449c88ed018e 0x1145dc890500c2 0xe72029c011128a 0x215c5dc89050972) (w 0x2414079804500a6 0x422029c0451772 0x17cc1f0889b0132 0x1f342a584130faa)) (q (w 0x1140298915154e 0x25141ea830b00c2 0x3682022c0350022 0x1cdc0bf87210af2) (w 0x14e215833f07fe 0x2534030ccf91195 0xec409f8ab915ca 0x18ac2c8869b0d2a)))) (q (q (q (w 0xfc1f884810906 0x14fc34f84c500a6 0x104022830b193e 0x106c2f985dd0826) (w 0x4448a8aa70f9a 0x252a01fc3d5006a 0x14f429d88450542 0x11448a803f0a36)) (q (w 0x1140b8894a807f 0x1e6403f4053807e 0xc7402988450ebe 0x14e28d803f0022) (w 0x1a64f88d611e95 0x28a03fcd690271 0x24ba043c01107de 0x1144a2808718ba))) (q (q (w 0x14c4a6894b007e 0x105a043c0110ebe 0xf5469d890507da 0x146c01f8035063a) (w 0x443af8053129a 0x2442f980868123 0x21c4fc8844810f 0xfc0228053129a)) (q (w 0x2a3432940539296 0xf542cc85dd143e 0x2ee44828011006a 0xfe2043c03f00a6) (w 0x23b4048ce59004e 0xc7407985551272 0x241400889451296 0x24bc01f80531772)))))) (q (q (q (q (q (w 0x11418e8e41010e 0x14e0298bb9120a 0x462043c5551ae1 0x3cc022831d01a6) (w 0xfb43808de48147 0x339c5dc8b730a8a 0xf5401280a3120a 0x28e0298045006a)) (q (w 0x128449784ed1135 0x104c2ee85f30916 0x1e641f6894d082e 0x25141ea8bb916e6) (w 0xd602980350022 0x2672062c5531339 0x378a076c5530c76 0x26145588e830922))) (q (q (w 0x28c49c84bf0aaa 0x24bc0088945007e 0xd44828053027a 0xd448280f3008a) (w 0x7f46fa82e6806b 0x28e2a6827a807f 0xc8a084c55b1579 0x1643b941398d5a)) (q (w 0xa04652835c80b3 0x15a4214413f8c76 0x9b41ae423b8ac2 0x1544b9425f8f42) (w 0x1a1c24340559432 0xa0612c85a884f7 0x11ca147c7471849 0xa8e42086470ac6)))) (q (q (q (w 0x11f41eb83450825 0xbae35f8064854f 0x104a178c1d71b11 0x884032431d9c96) (w 0xc8e1b682fa8443 0x1ea19fc46905e9 0x6d4032407b8a2e 0xd0e12882f6836b)) (q (w 0x44628d811109ad 0x13821adcce500c9 0x31b47ab835d8aca 0x24621b2c6e70dd6) (w 0xe7639883678e3a 0x19210ec21d00c9 0xcd43cd43c593ea 0x169c3458d90866b))) (q (q (w 0x135441c83c901a2 0xf460cf84c1138e 0x130468885db08b9 0x42c41b43db87ea) (w 0x18642528c3287bb 0x249c23c893287df 0x24621f8c94f1292 0x42c45e43f98082)) (q (w 0x15c42b9854e87ff 0x367c0dd84288813 0x1bac2c384450aa2 0x1942c686e70d86) (w 0x110a0ddc52702ea 0xc2c1e0444599be 0x11ce394862a88db 0x18aa240c3c110fe))))) (q (q (q (q (w 0x1d1a1e9c3c107a6 0x47c21480eb005e 0x1fbc051c0a3023a 0x198c0bc871f08ca) (w 0x20c2068a4d1016 0x200410d82c100da 0x1f940e089ff0576 0x8fc0c880d5076e)) (q (w 0x17d405b88051006 0x183430c83c10c56 0x2d5c2228c3300ca 0x12041e988030b2a) (w 0x1fa405b88050792 0x123c43a8bc68383 0x96430c86890012 0x229444585a710da))) (q (q (w 0x1882004c19f19be 0x8a11fc0c71dfa 0xbe41a6836d0376 0x240608801047e) (w 0x1f9403c810b0fd6 0x64c06a83c9076e 0x2dc40287e90782 0x202a004c1f90382)) (q (w 0x1b404180f9148e 0x17d4740821b1002 0x64406a862b0576 0x70400480650782) (w 0x2623680b7100a 0x1faa011c32b00c9 0x1e40ac40d588e6 0x64e2fa806482b3)))) (q (q (q (w 0x39b20ddc4b10f99 0x11f41b041c1815e 0x49e1228126847f 0xe7a06fc0df03bd) (w 0x14f40be41df895e 0x916166874282fb 0x2e212cc0090df9 0xc2c56a40b98176)) (q (w 0xc2e1de85048177 0x21f2195c5ff142d 0xee401843618772 0x3ee35c80fa8063) (w 0x16f212fc27304bd 0x5c44f442738c86 0x91e34a8246873f 0xa8a043c16f010d))) (q (q (w 0x16547a142a387c6 0x6e60dc820e8773 0xf0617e89e311d5 0x192158c2b100c9) (w 0x6b403241af835e 0xaa61548064835b 0x19215cc2b900c9 0x17c403242bb8576)) (q (w 0x10362fb806487a7 0x192222c5ed00c9 0x17cc032446d8bbe 0x12062f1806488e7) (w 0x192241c5e900c9 0xcc403243298652 0xc9619280648663 0x192109c21300c9))))))) (q (q (q (q (q (q (w 0x1f403240838106 0x6ce0d9806480fb 0x192190c32100c9 0x78c03241e183c2) (w 0x7ae0f5806483c7 0x1920f4c1e900c9 0x6dc03241b18362 0x2060408064836f)) (q (w 0x19210ac21500c9 0xcbc03241e783ce 0x86610c8064865f 0x19210bc21700c9) (w 0x86c032421f843e 0x7d60fc81f480cb 0x6fa0e1c1f90385 0x7e42fc41bf83f2))) (q (q (w 0x86e28b851483f3 0x123e55684f901c9 0x1042253c51d1715 0x6d42da44118376) (w 0x16d413281be895b 0xaec10f41bf8b62 0x12be0f485d284cb 0x12c60048b691559)) (q (w 0x130e0c9808317d9 0x5e420b806d0961 0x10446c384c31016 0xf0c31580090326) (w 0x10462198439085a 0x39ba1fdce3507f5 0x289c17443ad875a 0x1a1c54d442d9c1a)))) (q (q (q (w 0x183437586e50a36 0x10b621681970b6e 0x1732219c6b7095d 0x18ac32881f30786) (w 0x25a0f9c7ef078e 0x2a1c3d780770fa2 0x200c66f88e7079a 0x1b842c385491706)) (q (w 0x83c0dc819f0c32 0x1e479b80110fd2 0xe4204bc0d50c56 0x1ee43fb80a307d2) (w 0x29b421b8b710622 0x47c08e880b01ea 0x1b404185951002 0x8640328803064a))) (q (q (w 0x63c0c88f5f0fd2 0xedc20880110326 0x35426d80790fca 0x25e31580970576) (w 0x25a051c1e1159d 0x12040f9409782de 0x1304247418f8c56 0x25e04b88050012)) (q (w 0x1fec06a87e50141 0x25e05b8805012e 0x23ba05bc6af031d 0x1c7c3f7418f82b2) (w 0x201412c862b1702 0x64606a80970082 0x1fea05bc0b70fdd 0x20020f9c1911932))))) (q (q (q (q (w 0x1e40f982598182 0x31a20f9c0b7012e 0x294c12c43c386c2 0x1e46f88029078f) (w 0x10e60c887fb012e 0x2d5c1df8031078d 0x1db43d583c30872 0x1f941db87c10f26)) (q (w 0x1654230809700f2 0x200c15186c107de 0x6443fd80d503e6 0x2ac407c877c8547) (w 0x1a3c32484e112aa 0xa8c25d8d630aba 0x25c3f286c108c2 0x3540f988030b2a))) (q (q (w 0x1fea151c1910ff6 0x3da1dfc1911ad2 0x1e74402817907de 0x25f41f084c31016) (w 0x1f94343868d0592 0xefc31581930012 0x3e406a81f31006 0x1da207bc1910ff6)) (q (w 0x5e473084370062 0x130c3ce880b100a 0x1f941db83e107c6 0x18ac0c980970012) (w 0xc1c0ea8575077e 0x7cc40180f901ee 0x260c887fb01aa 0x11d41f789930721)))) (q (q (q (w 0x2455a86cb09ca 0x1e43f283b701f2 0x7cc40182a3077e 0x9640c887fb01aa) (w 0x302004c09700f2 0x1e6400809700f2 0xcca07bc71f0c55 0x3574401862b0bc2)) (q (w 0x6443fd80f70fde 0x178409441f38012 0x200c0c887fb0c56 0x14a41408bd68253) (w 0x18642528b1f19b6 0x1eac53a42598d82 0x1e4c30d80ad0336 0x2bc42b182591ada))) (q (q (w 0xe1c1c081291ac6 0x3dc3f78d5d03e6 0x1f941db800900f2 0x6443fd80d5012e) (w 0x2631580110fd2 0xb9a03cc0230075 0x2b6069811b0052 0xdc10a8b530321)) (q (w 0x3561928264806f 0x87469e81af1c69 0x34040be40f7864a 0x14f40a5814701b2) (w 0x245c71a808b071e 0xd3415c83b502de 0x21fc192884702ce 0x4a40b688248253)))))) (q (q (q (q (q (w 0x6dc1ec8e508253 0x271c57e86f4828f 0x2c120bec4c10a8a 0xc520c8c1e9064a) (w 0x384191419b864a 0x25f42df8a38835f 0xfea0f9c68901f2 0x85c05381e10116)) (q (w 0x35bc2db42158572 0xdf4350895a84b3 0x2bec07383130632 0x6a2132c6b703d2) (w 0x36400442a3805e 0xe2401e866c8647 0x18ec4b38b0f0876 0x2b1c27843338d82))) (q (q (w 0x1c1c07385490d06 0x18ec1c4897313ca 0x79c0818312871f 0xede0738d508723) (w 0x1ae41dfc83919a2 0x32d445f85450516 0x13ca1e1c4c11a1a 0x2adc45f85490d72)) (q (w 0x13044ed890d071e 0x13a46228008871f 0x17742cc828d08fe 0xa361f986b50e5a) (w 0x1a1c1c783c30751 0x245c1e880c71b22 0xe3e48988bf017e 0x39243a987df0f05)))) (q (q (q (w 0x32345e983510766 0x245c360860f0b1e 0x23541c788f9061e 0xc3e489819f121e) (w 0x1362049c093051d 0xa3e2608afd0646 0x15e02780570235 0x2012191cc671b0d)) (q (w 0x11721c7c64d0162 0x2b142cd82d513ee 0x3b8460584f3100a 0x1ae443283d7079e) (w 0x33221e1c4c115fa 0x7146c343c79cb6 0x13720e2c0e11402 0x1e641e38c670a6e))) (q (q (w 0x242c63e891287a3 0xfbe0cb87ce87b3 0x11746c3857309e1 0x245a1fdc60910ca) (w 0x2d8221bc3590e32 0x2e6c31c868b1426 0x174221cc1d115ce 0x139a0f5c3f703d6)) (q (w 0x2a121fbc9c9018e 0x11d62368599036e 0xab624183f30559 0x171c31e804f1bed) (w 0x72408a80250b8a 0x270458280e70752 0xb9415f868b058a 0xe540b482ad121a))))) (q (q (q (q (w 0x10dc4e488bf064a 0x20e443288d501a2 0x104a23fc66509b6 0x34441e784d1087a) (w 0x1e642608c671b0e 0xfcc2cd84ca891f 0x5dc1458251044e 0xfd432b84770cbe)) (q (w 0x1ac443285e7091e 0x11fc145c7990982 0x100c191448f9bd2 0x242a191c799079e) (w 0x2d64201c51b1772 0x344448b84af8542 0x2b241fdc43707f6 0x12c6068806d02d2))) (q (q (w 0x244c00889fb1215 0x34421b84b109bb 0xfd402e8ac48963 0x12c4271c38f00bb) (w 0x1372258c6b10646 0xfee21b80d107f6 0xf6c48b8437095d 0x137443283fb09d6)) (q (w 0x242a1fdc43701a2 0x114c4898bb916b2 0x2c2468889170952 0x10dc1fd8c671b0e) (w 0x20e43cc84b10516 0x10de65a870087f7 0x1ac4145832309c5 0xd1c34988708517)))) (q (q (q (w 0xc8e1ea85ef15a6 0x2d6a1efc3df1559 0xe3a229c3891cce 0xcc435e438f8786) (w 0x7246e144a9881a 0x18ec49f878d0a92 0x92416980f6895f 0x87415882a9038e)) (q (w 0x3de24181e9043e 0xe3a169c40d0d79 0xe3e2608afd02ee 0x6fa194c32905a5) (w 0xe41a244b18d3e 0xc5c14481f48073 0x7d616a810116a6 0x872144c6ad0651))) (q (q (w 0x87a0fbc22103ee 0xc4e18983190c5e 0xc5e0f48481043d 0xa6c63a82791449) (w 0xca61a888e484f3 0x103a1a2c6b30731 0x8721ccc1e908da 0x97410c43138626)) (q (w 0x12c4268425d862a 0x1692258c5ef07aa 0x1ba226ec61b0346 0x1a2434285a505c2) (w 0x115c0f0824489c7 0x65c10b41e186aa 0xe541928390848b 0x64c0f380d486ab))))))))) (q (q (q (q (q (q (q (q (w 0x6b411044e980fa 0x78e0f1805f0492 0x20f2275c0230c39 0x862276c9311532) (w 0x5c00441e383c6 0x85a00bc021003a 0x6b41bb401d841a 0x79c08186d48043)) (q (w 0xdd401041038642 0x13fc28040218642 0xdd60b9811c841b 0x85a1bbc48d18c5) (w 0x9dc08c44f78392 0x351213bc2fd000e 0xa601483e910b2 0x51a27cce1d0e79))) (q (q (w 0xfa46a2414788e6 0x7da27dc5950772 0x398a035c21d00d6 0x28c10f41f78572) (w 0xc9415c808303ee 0xae404182208147 0x1ec41bb82f0843b 0x1f1407484f8843f)) (q (w 0x34c065817906ee 0x8340ec8d9285e3 0x13e630784c683b3 0xb045ad83a30b25) (w 0x13f66b8807e8747 0x10ca27fc17510cd 0x2da280c1910d42 0xb2a05bc07d0102)))) (q (q (q (w 0x1ec4013811d0196 0x5bc2c98cf301e2 0xf8421c42cb8582 0x1ac427984f10d36) (w 0x126221ccdd301ce 0x1bec60045059ce6 0x37459c82f88a1b 0xb3c1288d0081bb)) (q (w 0x1456038873c8a23 0x1cf43a38ae10f89 0x47408c80710196 0x146625383771e6e) (w 0x1462299c52316c9 0x3cdc1bb84a71542 0xc1a28cc16f0a66 0x2332055c2c90156))) (q (q (w 0xf6c27742c9872a 0x13043588d110812 0x1f420943db8c52 0x1d7c21e84770c56) (w 0x130432684d10162 0x14e62a783cf0c52 0x2229dc535002d 0x5600f80150036)) (q (w 0xac415481950839 0x5c4418401b802a 0x14cc10f401f917e 0x5bc05680cb094e) (w 0x87e16080f10b26 0x160a0ecc5c103b1 0xbdc1a68197036a 0x107606d82510e36))))) (q (q (q (q (w 0x1b412581c7042d 0xa1408e8c5919da 0x4c0b780a9016a 0x24f400384c1020a) (w 0x28e413a81c90582 0x2334073897306fe 0xe9c3af81448027 0x2f465e88470762)) (q (w 0x24c40098105016a 0x6c2608cff07b6 0x1ac450280e70f32 0x4144e9854e8027) (w 0x6e00a879907a2 0x7c276883f043d 0x39c1ed8013197a 0x33fc00d8007005a))) (q (q (w 0x1ac450280410982 0x3341fb84028027 0x22fc48b883906b2 0xf6c00d8013121a) (w 0x13043588cff140a 0x4e0038041005a 0x20ea00dccbd108d 0xddc676836108f2)) (q (w 0x3b0406384a70a66 0x6c0b88b8502de 0x130427780e707b6 0x9426d82fd007a) (w 0x104016808108fe 0x281400983a9078e 0xa42009c7990d62 0x5dc23b86d10b36)))) (q (q (q (w 0x13bc009864d0a72 0x1043cc83db19fe 0x4e00a84c10d62 0x20423981b70441) (w 0x364c24389b48153 0x3360368216816b 0x1172009cb830025 0xf1c1e8847713a6)) (q (w 0x4a082c0150f32 0x132c11340138e3e 0x6e00d8916843f 0x6c00f843909d9) (w 0x281427780e7020a 0x4c26086b107b6 0x41400d401f9706 0xf6c50284ef01ce))) (q (q (w 0x210a00dc4c10d62 0x4140b888330a32 0x4c26086b109de 0x136c00f82fd007a) (w 0x1d7c07d401b8036 0x7c00d879907f6 0x110a00dc71f0026 0x1ac426d8cff02ee)) (q (w 0x4e00d80130982 0x195c128859b043d 0x11dc0bb81050cbe 0x2e0c3268cff09de) (w 0x7e00a84c10d62 0x39da009c0130a19 0x4c00f40fb81e2 0x25a009c0410036)))))) (q (q (q (q (q (w 0x43200dc3a91386 0x47c08e80cb01de 0x19943d6401f82de 0xfcc48f40978df6) (w 0x12ac0828412821b 0x1de47a2421f8106 0x249442385931c52 0x4c2a4893d1262)) (q (w 0xd246fe898c8523 0x1b7c1948b851076 0x2de414881710a3a 0xf840828193005a) (w 0x1b44ed84f50836 0x46408f80e70096 0x122c5dc84d9018e 0x1ac42c3858b0a36))) (q (q (w 0x344421f85490982 0x15cc2b88017079e 0x3c8c41d42918026 0x1474419883f170a) (w 0x7e4332809702e2 0x276c27a841b020a 0x47c74980e700da 0x2ee426c80c70232)) (q (w 0x161c2c5851b0916 0x152426086b10d76 0x5c1e78291087e 0x25e00985730ae2) (w 0x10f423b83050011 0x116426880b101c2 0x25c3268d11079e 0x15bc26086b102de)))) (q (q (q (w 0x4c2b98571002e 0x1d4445f4097802a 0x280406f828f018e 0x15c400b83cf0a86) (w 0x4c2b780970ae6 0x123c0688a5a83f3 0x15bc04b81f91072 0x150c1fd41f98026)) (q (w 0x2fc6f3428f9772 0x344448b828f1216 0x25c2b98571002e 0x205a147c0130ade) (w 0x5a40b68839043e 0x5c14781f9079e 0x15bc04b85730ae2 0x71414541f98026))) (q (q (w 0x15bc2b9809703f2 0x6c411040138026 0x71619a8234812f 0x7e635c81f50fdd) (w 0x87e56e8f491369 0xa2e1728e8905cd 0x2e600b859b0171 0x3946688d111772)) (q (w 0x236a147c4c10e02 0x1bbc1e886f51402 0xa4600a84c1164a 0x1f12182c46d0b65) (w 0xcd61bb801f0a2a 0xe9e493884b119d 0x1aac057801903e9 0x2ee41e780b88033))))) (q (q (q (q (w 0x32d438080e519a2 0x2bc2608c9d137e 0x2c4403240b98d56 0x39340c78287036e) (w 0x1ae4236859904ce 0x10dc269406583d2 0x6de58788cc81cb 0x8e20faccf91185)) (q (w 0x130428d89bf15fa 0x248412988c8850f 0x2ec40db4253925a 0x212c46141b78c76) (w 0x1bcc12981b71236 0x6342a480af050e 0x146c05c89bf018e 0x6de2358727002a))) (q (q (w 0x24344c48b0f1225 0x152439380af036e 0x5428d846b031a 0x19ca0dbc6ab0952) (w 0x1b644ca4253853a 0xe9c1e78408850f 0x56457e846b1772 0x32d405c8759018e)) (q (w 0x13040c68c9d137e 0xfc205cc0150a36 0x1c741e4872f06b6 0xcc435580af193a) (w 0x6dc143851b0172 0x32d4605828e8173 0x164a0c6c9bf09a2 0x13040c641b781a2)))) (q (q (q (w 0x3b1a0c6c0150d72 0x182143c2c1006a 0x7a45a9406182fa 0x634465406580ca) (w 0x18428d8cf9051f 0x1c541ed40618172 0x18605c8061129a 0x3dc5a980811011)) (q (w 0x211214ec01503d2 0xd6e4a585270912 0x1ae41ad870d1409 0x18448a8cf91196) (w 0x288422e435b8172 0x13d457e86f508ee 0xd6c32d8cc90e1a 0x146c67c88cb0d72))) (q (q (w 0x1bec2608527108a 0x2e448a80611296 0x3d2c08c435b802a 0x149c6648844874f) (w 0x2e448a80611296 0xe5400d43a98a36 0x6e358832506aa 0x1e641e883a111b5)) (q (w 0x6c46580f102de 0x21141ad894d0752 0x2454030894b0a4e 0x10a21aac0150172) (w 0xa4442243a1874e 0x2454030894b0a4e 0xd6c4a683550a36 0x2fc49143558172))))))) (q (q (q (q (q (q (w 0x252c4a28053074f 0x149c42283550522 0x1844a5835b129a 0x10405c851b122a) (w 0x13cc28988da80c3 0x3944cd40b999a2 0x19414e40e58982 0x251431b899480cb)) (q (w 0xa3c14ec6d9125e 0x6a072c0e5122a 0x13044fc894d196a 0x3944a58a991196) (w 0x193a072c845122a 0x13bc386823f0102 0x232c35c845d19a2 0x14d42e58541053a))) (q (q (w 0x39448a80150982 0x232c192806481cb 0x24540728719036e 0x13e44914065908a) (w 0x2114032894b006a 0x1632032c945122a 0xf3c4e988090c0a 0x4141e883c711b6)) (q (w 0x5426080610dde 0x253448a806502de 0xf4406f40e599f2 0x1f5c4a6801b0f32) (w 0x232c00a816f00c2 0x6e48a806501ca 0x5a032c71f1299 0x1dfa06fc5430a6e)))) (q (q (q (w 0x5a072c35106ae 0xa443cc83d10a86 0x1843eb4105802a 0x6de38f894d02de) (w 0x10ac32d83c70675 0xfb418e423f8982 0xf1c04083d7086a 0x24540db801a851f)) (q (w 0x13bc153870c8037 0x14d42e5845d19a2 0xa1c46586b9031a 0x248c7b9894b1a22) (w 0x6c42280d1006a 0x6de00a84c1128a 0x271c46580c7050d 0x252a0bec4c102fa))) (q (q (w 0xd4491817d017e 0x5f64a2801b036e 0x1ae40c68cd116e5 0x130407380f11196) (w 0x3344699870c836f 0x63429a8b7308ba 0x24bc6e988cb0d72 0x1dc41184b517ea)) (q (w 0x6c0db811500da 0x34448a81750982 0x540be88451a22 0x245442280d101fa) (w 0x1bd47a7818e81fb 0x334405c8d79078e 0x2bf411f86b9140a 0x1b408a40b98982))))) (q (q (q (q (w 0xf5c1f6849f0826 0x2e4073870d078e 0x25340b78cf91196 0x3f40be8915020a) (w 0x2c545b38204822b 0x1b4497859509ba 0xfb424f831d021a 0x1c341e383d7086a)) (q (w 0x67c67c88cb0172 0x1ca4491894d1296 0x23b449c8035020a 0x3f408a80cb01a6) (w 0x51a00dc17d0036 0x5412440b98102 0x41600a845681fb 0x1172086c015159d))) (q (q (w 0x5471a4115802a 0x5f600a8812828f 0x145a0c7c0151dc1 0x5460541b7802a) (w 0x92600a8282847f 0xd1a118c0150461 0x5423b4283802a 0x86e00a821a850f)) (q (w 0x28a03dc01500f5 0x5410a40a3802a 0xa4600a8322842b 0x3da14ec0150559) (w 0x540f140f7802a 0xa9e00a841083c7 0x9720f0c01503c1 0x541a2425d802a)))) (q (q (q (w 0x6e020801a802b 0x299a04bc473012d 0x3f2156c2bf133e 0x29fc491431d8cb2) (w 0xcee646891a8647 0x23021a2c6ab0951 0xd1e01e80070bae 0x2ec08a847d12d5)) (q (w 0xf545dc8e1b0b96 0x6a05dc4c112ba 0x33e44994345868a 0xd1400d8eed015e) (w 0x8e423d8ab286ab 0x3d41f4435b8ebe 0x24c4637833a81eb 0x24cc4618727064e))) (q (q (w 0xc9c466433b815e 0x31bc2f780bb0753 0xec639389248177 0x10f4202850912d5) (w 0xf1c6da8412878f 0x32d401c850b07ae 0x2bf435e801902b2 0x1aac39388cd064e)) (q (w 0xec4260857b005a 0x263c016833b0176 0x339c2f7835a8073 0x20c205dcbb907aa) (w 0x31bc19380bb13f2 0x142c052883a8177 0x29fc193801902b2 0x662608afd0d82)))))) (q (q (q (q (q (w 0x2b1416a84cb0229 0x11641eb818f0c56 0x640638aad137e 0x2ec2cd834715fa) (w 0xcec26d86ab015e 0x2122052c4c1005a 0x7e4493850b1ee6 0x233c1938afd18de)) (q (w 0xb405784c1014a 0x2964c580398072 0x22fa05dc0411219 0xc9c63741598e62) (w 0x641e18a08831f 0xb40ac818f0082 0xd5401c80a507f2 0x1c741a2801b00c2))) (q (q (w 0x6600d846b0036 0x154c28e8523039d 0xc94746401b8d82 0x154c0ba8e991196) (w 0x168a01cc019120a 0x29642258061888e 0x24147a3894c814b 0xe405241598032)) (q (w 0x1cac48a893911da 0x2e7201cc5951296 0x56401c418f87c6 0x64482894d031e) (w 0x1f1201cc0351246 0x3442928ecb0e92 0xe47a380a502ea 0x24544918595031e)))) (q (q (q (w 0x4f4395892f006a 0x253449c88ed1296 0x14a01ac019120a 0x9b46dc40398db2) (w 0x183c36084df15d6 0x1654030893911da 0x63c7a3894d0c1e 0x6448280391246)) (q (w 0xd645e94061929a 0x8020acc923014b 0x232c19280f700fa 0x25144a6851b19f2) (w 0x253401c8159108a 0x251401a8061125e 0x2c0c054821080c3 0x30bc72683930552))) (q (q (w 0x1adc0f484830b32 0x56645883ea8153 0x63e320856315e1 0xd40308039074d) (w 0x21bc48a4035928a 0x24144a580350e56 0x181c46940398032 0x1b64029832280c3)) (q (w 0x251401a894d0d82 0xcc1b040358072 0x73e00c82248073 0x7e66d8804f0239) (w 0x7e4108c4710c3d 0x329c272816f01f2 0x183c0e7816f010e 0x251449c80531246))))) (q (q (q (q (w 0x241446580f91296 0x1c8448a40878032 0x4f401a808703f3 0x21e00c8905125e) (w 0x3da112c4830a01 0xb5405bc325016e 0x8220c8c6fb0322 0x36c44da80710536)) (q (w 0x148c07984e50422 0x183c49c88ed0a3a 0xd5c1a8819f039e 0x14c0c8892316b2) (w 0x252c4a28035010e 0x64482892f027a 0x183c0c8819f16c6 0x252c01a80531246))) (q (q (w 0x2414043892f027a 0xd40fc89450032 0x21e38c894a80a7 0x3e42a8857f0741) (w 0x73e2ba85230a3a 0x242108c6fb1329 0x1554048c1190196 0x24e447680f302de)) (q (w 0x14c1088945120a 0xd40fc8019006a 0x14e2cc8304806b 0x173a0fcc5230061) (w 0x8462cc81e908da 0x3f2124c1b10491 0x5e470e4127824e 0x2414043887284db)))) (q (q (q (w 0x186427140878032 0x155403f84e10a46 0x21c0b780f30232 0xd449c80111246) (w 0x1fe00c8905125e 0x2112043c7291295 0x2414182c55516a2 0xc8e01a8019010e)) (q (w 0x71c0bd8263056d 0x1b403982211046 0x3a0c01280d3022e 0x35a4558832312c2) (w 0x5bc0798939130a 0x24bc15d81930aaa 0x232c0438325120a 0xd4008801900fe))) (q (q (w 0x232c67c8064804b 0x98c0a44065806a 0x37c0868147017a 0x16ac69e831901b2) (w 0x202463f82d5108a 0x3a6c10c894d0102 0x1adc0f4871f062e 0x4f44a58065064a)) (q (w 0xd40c982bb004a 0x10a2012c019120a 0x329c4a68e6b12c2 0x1ca44a580690e3e) (w 0xd449c88ed125e 0x24142aa816f01e6 0x49a039c0250032 0x22c13486810caa)))))))) (q (q (q (q (q (q (w 0x77c23280a711b6 0x10a425a82bd02f6 0x36fc034806d1046 0x21140088961023a) (w 0x1c7c4a68c7f194e 0x4f42f0894b00ca 0x5bc2aa802500e6 0x3cc01a893911da)) (q (w 0xd2012c019120a 0x9601289150e66 0x19d4321809d05d9 0xd60d185a10cde) (w 0x208a032c2b101f9 0xc7438840739496 0x157c0908e3280ff 0x16cc1588634810f))) (q (q (w 0x33e445f409d8442 0x2f678188f8814f 0x9400c872704c1 0x43676f80250e3a) (w 0x212208bc727108d 0x2bc41e871d1656 0x20dc0128843022e 0x6405e810d0032)) (q (w 0x2f43988024817b 0x2bc3938930817b 0x264431b88cc821b 0x434144898b0e4e) (w 0x386c1b18016822f 0x45e08b80248243 0x92086c10d0049 0xea474641278e4e)))) (q (q (q (w 0x253c4db8553119a 0x434093871d1312 0x640128c53022e 0x128400b410d805a) (w 0x45e66484b0802f 0x23ea093c2370b0d 0x23fc46883d50bae 0x175c3a688fa8293)) (q (w 0x234436c84d10a86 0x5240e3c69511fe 0x1e0420682d3135e 0x2bc00c88f911fa) (w 0x77e012810d017a 0x7d614480af03e9 0x7d45958289014d 0x29e0ef8025021a))) (q (q (w 0x320a0facd850951 0x23c10e8827039e 0xcc438e88cf1282 0x73e1448007081a) (w 0x206040807d0011 0x87441381790121 0x233c4a0808f01f2 0x1c20683310e3a)) (q (w 0x29c0fa81cf0512 0x2460ef8025021a 0x246419886a705a5 0xb401280a70122) (w 0x17bc0e38ad28123 0x1c7448480af11fa 0x2fc47d40a78f02 0x43405e8149014e))))) (q (q (q (q (w 0x1c7448480af11fa 0x702053c019004a 0x302408b41498aa6 0x2bc05f891b0292) (w 0x2b4c493411782de 0x2a4435683270e3a 0x154c0a4cdd51c06 0x2f408680a7022e)) (q (w 0x2c3c08b41c1804a 0x29c08b81c10292 0x9405e810d0122 0x29e2b3839c8123) (w 0x29c0578b0f1219 0x6404888f9073a 0x1cc40168025021a 0xb843754019804a))) (q (q (w 0x44493409196c6 0x942358018814f 0x9664c88cc8033 0x2f62698f13122d) (w 0x32c62c825718c9 0xb0451182e5005e 0x3ae2017c2fd000e 0x155c382410d849e)) (q (w 0x1adc10841178c82 0x20f441d88310293 0xa943c887be8383 0x65c066811e838f) (w 0xabc49840cd85ce 0x77e1ee8846839f 0x7d619482710b09 0xba2108c72b120d)))) (q (q (q (w 0x1712126c24d056a 0xb0c02cc5c300b2 0x93e0e282e50d16 0x234a126c10d0499) (w 0x18ec1264257838a 0x986085894e849b 0x2552032c2a900c9 0x47c08d815102a6)) (q (w 0x22f400988ce82a3 0x99c35081ee82a7 0xc9406a8219006e 0xde0f484810576) (w 0x356499801311f9 0x7be4a78013120d 0x1474420827d0655 0x19ac09a8af112aa))) (q (q (w 0x99e360855b1702 0x9a62ff8b3d121d 0x9c647c80131231 0xa2649480a11219) (w 0x2d22157c2c11c25 0x250215ac6490716 0x23d215bc8ff0026 0x245a15ec8d10026)) (q (w 0xffc46642e78216 0x7444ef81ca85db 0xc66675868e862f 0x9564e482551351) (w 0x148411d8add15e1 0x1b0466d86e70c32 0xb5451f423b86b2 0x1372080c6b90202)))))) (q (q (q (q (q (w 0x36bc512431d8b2a 0x14ea191c6c10f42 0xa8c4e443278a82 0x1cb446042a39446) (w 0x2062194c8c3117a 0xcae40a881b0e5a 0xca4192837303ed 0x1aec0b78ba70382)) (q (w 0x7061be857b0df6 0xa8c1068a690469 0x277419581c10582 0x19d43388b770c72) (w 0x184c60c8cc1054a 0x61c3c180190cca 0x1dac3bd87890f0a 0x124433541c18efe))) (q (q (w 0x19d20e0c1090382 0x7ea195c6130a0a 0x1f1c34786ff1bda 0xc0c50c832b083e) (w 0x5cc0018001054a 0x3444d482770352 0x1f4c16082a3046a 0x1dec3c48785030e)) (q (w 0x2492000c77f0ed6 0x24c2001c90b0e56 0xc0a481739746 0x1cac45f41498652) (w 0x2a40b94187919a 0x19940c383250006 0x60e080010df6 0x1dc43ba81890631)))) (q (q (q (w 0x2e9450c805503ba 0x1b2416186ed0702 0x18e41c1879a80ab 0x70400080550292) (w 0x190c2ad8f488003 0xa0c4c00100ab 0x197456d81870732 0x9ac0c48cf90292)) (q (w 0x637d86650002 0xb92001ce0f1c09 0x3d120a4c2c3069e 0x5243c287831832) (w 0x626068817509fe 0x5bc0d4c0ef0231 0x8d417481a5000a 0x408480058312))) (q (q (w 0x1134028809e8383 0x5e4641806f04da 0x26d45bb8003054a 0xe3bd87890f0a) (w 0x474281804902bd 0x15340b78b8101de 0xe3c187450006 0x70406980cb0212)) (q (w 0x12028c0010c82 0x19c2002c2e50586 0x1a3c64182a50b3e 0x30641858a590f1e) (w 0x1b2417187050a9a 0x34c3f980030586 0x6240e280050196 0x330419e81fa8007))))) (q (q (q (q (w 0x155c2468ea5022e 0xe00080510006 0x34465d804b023d 0x342c34588b8800b) (w 0x5243bf8169011a 0x8d4174404b81a2 0x14645c81a50586 0x110408c80350235)) (q (w 0x26d470785a301d2 0x1a2c53385610efe 0x190411a82e505d2 0xac4066403580a2) (w 0x61c19281e902fa 0x2782046c11901ce 0x4a439588f90906 0xb94046818703d2))) (q (q (w 0x12c31c80350586 0x383c0e985a2806b 0x14b4283408d936a 0x5340b682a5011a) (w 0x1cf43f087890352 0xb143c2877b0efe 0xa2c345868d0586 0x14401a87030dfe)) (q (w 0x47201ac6410096 0x126074815d0092 0xa940aa8e870119 0x124089816d00b6) (w 0x1dfc025812301d2 0x34c3c187450eca 0x1263bd87890196 0x12436385610e11)))) (q (q (q (w 0xc5424189648093 0x61c19281e90d6e 0xf9c0ed804906fa 0x1e143bd87bf0ee2) (w 0x19040b980350c72 0xd6001800119f2 0x2af2024c21111f1 0x1240b980350636)) (q (w 0x56c38240358006 0x71417286870e0e 0x130405e404b8096 0x12c06380d10082) (w 0x40018049006a 0xe24b82528003 0x1a1c3cf835f05c9 0x3a9472189dd0f82))) (w 0x2e0c0b94035845a 0xe2c024870b0a92 0x6000864300aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,21104009731682881465719373233584963624),(1,508967237542338577),(2,29139205857287),(3,1491011),(4,9798992004),(5,1000293939306824141793743487026),(7,1805979735667294212),(8,1974501),(9,17114521721),(10,9408681751889541693606),(11,119860794851473),(12,983093),(13,172884213875445636570758292993493569060908),(14,470472832268447833186288853032),(15,262472608248019525745343111176),(16,1139511322648936488),(17,12415565864),(18,1135007170179334231),(19,2147663877),(20,3635421656539545521795029496892145221761024005),(21,178125984538633),(22,1966192),(23,2576145826152975159098152583602222),(24,3911115110478942609429),(26,11602052046341594898666777584726766217451417075732),(27,1085494518219202600),(28,3911115110478942609445),(29,1135024766190583860),(30,7181353014),(31,17614360195763416514307347751828004868),(32,1843415),(33,163423802734129352690551111686),(34,136354810757172),(36,117656066457686),(41,1062976521021718568),(42,69826572460079),(43,4764893191),(44,2231327530823467925406092865404968),(46,135254359744647),(48,2150150839503402592752539583979540),(50,12483698728),(52,15089828501749435277344),(53,574473698805677192465142054952),(57,9150233644884560715863),(60,1135024762163462184),(61,8855468597905034608692),(62,9195020328),(63,631424986976108392359537361068),(64,9799016488),(65,9731907624),(66,70126220505419381507285014),(67,4612100399626724196381),(68,7564011834922329317509),(71,17047003262),(72,4612172462718655569941),(73,250086860072167439622297763846),(75,8449437544859045003304),(76,12416639028),(78,41875550220003123967808211619362701352),(80,68726591070295),(81,8560145034746283565096),(82,4686036006804832821277),(83,139654150996068),(84,76775645023141753532112936),(85,30239120072723),(86,29140413759493),(87,2040039),(88,13154541620),(90,1393940870584299983679428142381370126870364188),(91,69823878622281451008598056),(92,9298240002964197515304),(93,126458266435680),(95,563012082606710825),(96,12281839668),(97,609136624700673088398527185031),(98,572017632325853206),(106,1035897191648772182),(107,123153758945376),(109,10000425012),(110,66497856856305024539598900),(111,14832746653),(112,10537312308),(113,10000310324),(114,14610384314609596538926),(116,218257487486980),(118,4685981958111478079510),(122,12027664488512300179479),(123,69823878626805392272171048),(125,3691225096),(126,12483674284),(127,391843407506776071),(128,968375087236743315),(129,968374534258720808),(130,12685000756),(132,8523620411),(133,2072663),(134,62129789444141),(136,63474066329025932306391076),(138,119861197504711),(144,1139522869065293959),(146,549493036447866899),(147,2515281263461055152095204502405148),(150,127008962437172),(151,8560253110688288637014),(152,309516142871230884815804071958),(154,563017030140936269),(155,314474553079809161883411824695),(156,136904768413748),(158,139103723774005),(159,572019281995890735),(160,3210017225841173512199),(161,66498963579883003948712076),(163,12819292332),(164,32439150026772),(168,69827377135624),(169,819724409534857270),(171,138849662396992084963562174950457332613124),(172,12027736546106337992740),(173,6375858196),(176,220702222412103702),(181,123155772473377),(184,68725986730013),(187,125908510883892),(192,108861383024721),(194,22542136016913),(196,2576145826152753825188116450082845),(197,138554573168781),(198,9335043411424836812853),(199,572025879736803407),(200,9408879934462400831528),(201,16175145000),(202,17114325164),(205,9076653868811560468520),(208,9372026980363983839438),(211,10773132750418941878276),(212,2147647495),(213,139105000063133),(214,95118829191208),(215,101166076895284),(216,125905692565544),(217,90718635196456),(218,125905154768936),(219,125906900672564),(220,563009333827641385),(221,15101280465),(222,125905155432500),(223,70126147164355527891656745),(225,1026915284114505769),(226,314474250737655754643588087836),(227,12064391325879508467728),(229,38387305946415151916163113),(230,508963389318750249),(231,126458199507046),(236,1260136400556353044989824226687166494961623068),(239,117658214170652),(240,1107989424463314984),(241,574460400068223070638363279400),(242,2072688),(243,100616522227752),(244,127005875298344),(245,1071984270166253608),(246,1112490274037334068),(247,1134976383652405334),(249,463925193283657781),(250,107760528613429),(251,7010609525905182302248),(252,309517049934652090946167545877),(255,1013431975908999325),(256,120956816244849),(261,8560329696077518348423),(262,53882311630898),(263,563005482785480745),(264,123709420437590),(265,128104984256552),(266,4219196814808411968209914394902568),(267,6789194543930004275240),(268,8560118009300832780328),(269,1108011414696673332),(270,1044936279626752040),(271,21103644623547587729727411729937678380),(272,8560118009300698333224),(274,1148544911861538856),(275,9298167939327006572692),(277,37480832969660160073408558),(280,8560320698225723146293),(282,37480611392548597035008028),(283,20605184110272963916698429520840228892),(284,131951932645510),(285,555361926844968332790063405526468075552797),(286,47832446869511),(287,127008023027895),(288,125908510580791),(289,16174735412),(290,6789194543928124440613),(291,9408911450314413629510),(292,5172586446448667850908928182624296),(294,4685981958108524945428),(295,1416266118439722487457946820525938311243726868),(296,12013690932),(298,30240126902292),(299,1416266118439722395850081423689468430153580550),(300,8707894648065009942676),(301,563012082002665501),(302,4990047223805073543605530114949160),(303,69825900978223),(304,139646433460311),(306,69822255308792517060386856),(307,4686036006255144476738),(308,1008876143908839511),(311,572013781216280623),(312,1008875593884500054),(313,314474553079813667132507963450),(315,1787959292192882708),(316,4612194980714175127593),(317,563017579560869933),(320,55529901105197),(321,8855482116402176360500),(322,30240126795781),(323,118210855846020),(324,1035951067986968663),(326,9372026980363983839378),(327,1085485718233456680),(328,9298280541413594038324),(329,846777896961876020),(331,117656200806486),(332,30239321489415),(334,1040449723704606760),(336,68725651185693),(339,968354193227153448),(340,11879702568),(341,17614238573116593933007789571059007492),(342,74355727132360023063904307),(343,2150190453584585946956089197428757),(344,11879686184),(345,8322375767),(346,69827377815599),(347,69277353599062),(348,11879456808),(349,16174686248),(350,69277353427011),(356,1148556456263385142),(357,3763572676488178606120),(358,12282388532),(359,12550823988),(360,30239321391111),(361,136905707946024),(363,572018181410316326),(364,6308945990),(365,819723858168438838),(367,131949919002691),(371,123153624596567),(373,1031427681042202664),(374,117659959001142),(375,101715899752500),(376,2292174757820739140422202336387089),(377,846777896962129972),(378,846777896961998900),(379,828760198978109492),(380,846774597487591476),(381,846777896022474804),(383,8523702366),(386,9150287690829337993303),(390,8523620407),(391,594278923388808862250136150057),(392,3800484172986658881542),(393,609136623815170812868958421032),(395,4685936901771420409897),(397,15503908959),(398,563006585048571949),(399,12685107252),(400,101717106917416),(401,4686036000204541780009),(402,12416639016),(403,16980353230),(406,16711622708),(407,136901613223976),(408,16711622696),(409,38388006967746292869677122),(410,1260136399559350903652303866366753630538842116),(411,33539064520726),(412,38388006967747942472499229),(415,1139511872741081140),(416,828752501322186803),(417,828752501322965044),(420,563017031214342189),(430,47834259382294),(432,3911115110478942609412),(434,309519165370341941017015861270),(435,136904231075936),(436,68725986951197),(437,139100905775156),(438,12684861492),(439,7674728344656092258439),(440,64986994536002494467932180),(442,15944395137032),(443,62128917176352),(444,140200014692404),(445,55529833930793),(455,1008924526312685620),(456,7932955736791659372584),(459,1134989028707237940),(461,563009331076177940),(463,4686036002956274024477),(465,2150190462954056196874644654227460),(466,140202094854230),(470,463924641380343855),(471,1022420481855488052),(473,4612194980714175078420),(475,10133872669),(476,56631627087879),(479,609134207107351335910930907189),(480,9408668240540568223894),(481,8412724222138808459360),(482,1085468676407230504),(485,1008923972798693431),(486,178125984538628),(489,136904835899432),(492,72543961901050404488642620),(495,125908510998661),(500,1468220762757849094),(503,851271047671849061),(508,139652406165600),(510,2535581006945450578922960612229140),(512,70126147029240944149037108),(515,1135030266232430748),(517,15100780691),(518,16712015912),(519,8560329707622524969126),(526,554652753611458405849723469864),(529,14647210247115820941390),(532,15053020595190753755202),(534,69219342047122519245684789),(536,1843312),(537,8560329705973257527336),(541,563017031214809165),(545,1026874047126208553),(546,132506789388328),(551,12282208308),(552,8560329701575210754183),(553,8523726903),(560,572025878931587117),(561,9408979024651467292724),(563,38387305910391853193617452),(564,16980090932),(566,128108608659496),(567,69827377619015),(569,15638241320),(570,127008962027560),(572,563012082741321796),(577,15638257704),(579,563000534513369133),(585,563017027187785773),(590,508963386164633641),(593,508963388110790697),(594,68727664648261),(595,68725987041312),(598,8560320698773867495464),(599,64986552030346646960087143),(603,594281344819656934246227411079),(607,53332421566486),(609,1085476375001964584),(611,563009333559205917),(612,563012082607030340),(613,9076816019291618295955),(614,8744788131264694026292),(627,666601471911698492),(628,132503433175080),(629,1031422182812975144),(632,122060220711062),(635,6789194542828612812839),(637,6612793470667110846540487713947680),(638,3911173667720666996768),(639,62128917159965),(645,14094147717),(647,138851324357924845425471696868562692096004),(648,122607560253492),(652,37783101304552711313072169),(661,172884213875445636268416117091897860112430),(664,8322211907),(665,563012082338471968),(671,15369732244),(698,56630687752199),(706,68725651234869),(713,6510010388),(715,139100503048244),(717,15436906723),(726,8523636823),(727,68914527674210739202826327),(748,139100503179316),(754,103366375276596),(765,17614360195764928077464281604348329988),(771,47831507435527),(782,1031425481684394036),(785,3763487110844574400551),(790,53332622835741),(792,120960708747316),(793,1080994217999302828),(794,1135039063399170220),(805,110621398517234025747955790),(806,14429495348),(816,1260136399559208892119734373530681077569470468),(819,1112492474402897972),(820,38388006967750141965844546),(821,8523620432),(827,33854018585804027250196524),(831,55616048501530842670792756),(852,140200013889559),(866,8264807930546912395292),(869,67625804152854),(873,9408947487359112798260),(875,1112492474402766900),(877,139100570230836),(881,1044961019980455988),(886,69825297080375),(888,56630687965263),(907,138003609215111),(909,103366442246196),(922,140200014569524),(924,8523276326),(925,1769950938648330244),(926,1787965337157812228),(927,69217939977452939333476404),(928,1031425481684066356),(930,1823994134176776196),(931,1842008532686258180),(933,19948751844240868136501252),(935,120960373202996),(936,3691249684),(939,98532140280550389485060174),(941,15089787958355189424134),(942,69825095983126),(943,131956228079773),(947,314468808947924322346483367973),(951,3350821),(953,262460819745340580137078677510),(957,1769972931565568044),(959,1783483730447679532),(961,1819512527466643500),(962,1842030525603495980),(963,125351506649129),(965,572019281996005467),(970,14499618272979467206722),(971,172884214058004656884367110241024872038463),(972,17114521807),(978,1004416529646256264),(980,29140413915141),(983,3252549),(984,3691397158),(985,6632662411320140293001569326694466),(987,2679109),(989,3252551),(990,3318087),(992,14942340130748496445506),(993,1801489334743490578),(994,14610298737421724516418),(996,68726255394893),(1006,126458937720934),(1056,69827377635407),(1061,454893802491289620),(1067,125908847050900),(1073,47832447131665),(1077,47832715681845),(1079,6510313559),(1080,76171182117838041390915780),(1083,218258158952452),(1088,8523276338),(1117,1008928926910300366),(1123,68726724984891),(1135,3557064723),(1137,16107003984),(1139,56627600588807),(1179,62125158744081),(1181,26391030841361),(1183,55617339886213690410459230),(1194,69827377741886),(1199,69827377766455),(1203,572025879736934462),(1204,3763527634444456624148),(1206,51682885394454),(1207,16979828883),(1208,16846127252),(1210,47832917008437),(1218,6510272582),(1219,307041169708493862060008423452),(1224,16711139452),(1226,8456732792),(1227,127008962699430),(1229,127008023134358),(1236,30240126828564),(1242,262470492037476332793191841836),(1243,4685936918815998140457),(1244,16912310364),(1251,139102315061396),(1255,14765416596),(1256,125908846616723),(1257,13758603411),(1259,572025878663061566),(1261,15503909014),(1262,69825498669118),(1263,7181492262),(1271,572008835561537558),(1273,5839044627),(1280,13758603412),(1284,14430011413),(1286,127558718603428),(1295,76171182117838041390874820),(1296,8080498149338322731155),(1297,32989040255012),(1303,69825498578976),(1307,572010484829044791),(1308,30240126844950),(1318,463924641380319239),(1321,47832446959624),(1324,307041169708493860410606764060),(1326,1906761924259398075710938697220100),(1330,56629010030633),(1333,70126220757660545743331415),(1334,1769950940997263366),(1335,7181320242),(1341,14765711381),(1342,563012082607079492),(1343,563017031214735452),(1344,15301697604),(1345,463918595073040425),(1348,8523251547150365376647),(1353,62129655373895),(1363,15369773275),(1365,1044949475913932933),(1366,14430011540),(1368,6308945939),(1371,572024230469492830),(1374,8523595835),(1376,69825297096763),(1377,118210789040275),(1378,135254360244374),(1382,436900846203625504),(1387,9076694401758298259591),(1393,56629546967087),(1395,495452588557656105),(1398,14610330271413866733609),(1400,69827377872990),(1404,1144052858179518559),(1406,118211594346631),(1410,1148519072331612326),(1413,69827377684542),(1414,9076843046387410083975),(1415,572025879736934494),(1418,68723436593188),(1421,16711950460),(1423,69827377856604),(1424,15100780677),(1425,9372026932528314458153),(1428,887265758219247657),(1433,68726725247027),(1437,56631627399206),(1441,38388006936217796809031732),(1442,1010196855158174857030407831584),(1448,68725987065885),(1449,968375087236694163),(1450,62125158727697),(1452,4612194980714644938793),(1453,4161200178),(1457,563009333827960868),(1459,2150190453584585897409895756611588),(1464,463924644199129120),(1467,123314603042287727034376258),(1468,138553766846531),(1471,138003139313814),(1472,8523620444),(1473,15503966423),(1475,22542136090629),(1476,9371914363979785339006),(1479,47832447107091),(1480,139652338819167),(1481,8523595831),(1482,129757943210148),(1483,16107003952),(1495,139102583242838),(1500,15369732311),(1505,14832099425),(1509,7584178256),(1512,16912310332),(1513,572025879736918076),(1514,342311506240749574),(1515,32038784983802034472189980),(1516,37782916774036839080493084),(1518,139654956302432),(1521,56631627014151),(1523,8389484636),(1527,7181475876),(1528,122060220317767),(1531,262472305868950137102397882384),(1532,277330608654923736974124138512),(1537,1144052852139499615),(1538,9076798001593969983634),(1539,9298127387684947132540),(1545,1135039063399170237),(1547,1144031959606591520),(1551,59380540940324),(1553,12027772588649064611918),(1555,238715522013962260),(1559,1044962122311065735),(1561,59380540940356),(1567,68726725288027),(1571,51682885427238),(1576,4685981960860659916841),(1577,136903559970902),(1583,7248584771),(1584,98530332310453589293457414),(1587,140202431144134),(1589,5172623582532897679568312717508646),(1599,69827377766429),(1606,572025879736918108),(1611,1031448572636012581),(1612,8523538487),(1615,15369732306),(1616,563012082606833700),(1623,5839020087),(1626,14765670533),(1630,53329870954518),(1632,62128917299217),(1634,69826572509251),(1636,14765236357),(1637,123153825849411),(1639,1148545463832297679),(1640,1108003719927685270),(1641,6510272579),(1644,5839020054),(1645,69827377856572),(1647,463926291520200745),(1651,15369691284),(1654,15369650324),(1658,139102650605716),(1660,8523276341),(1668,1108003719927357575),(1672,16980304077),(1673,91816133935174),(1678,2292162378722577750530310229311524),(1680,69825498677277),(1683,2068969203677620443952951140073476),(1691,571987392802971689),(1698,88859848212345678522023942),(1702,68726724976693),(1704,3557007382),(1706,563017029805056045),(1710,572013783363805225),(1712,47831507533831),(1715,8523726935),(1716,745559),(1717,3763487110841554223108),(1719,124809335308436),(1720,53332622811168),(1722,1144034166146474110),(1732,262470492037476332790507159556),(1736,454892702778335252),(1739,572024230469533775),(1740,3984951620871116988437),(1747,8523538514),(1759,2751643665),(1767,69826572509271),(1768,309519165997544756919495245870),(1770,463918594066391081),(1791,252559717282696764445979361284),(1805,16980336836),(1807,5838905373),(1808,572024229798355023),(1811,5838708756),(1823,69827176570927),(1826,9076870067983295496291),(1828,572024230469533743),(1840,47832447057940),(1849,62129655373872),(1855,1112516666678870180),(1857,262474421489161483201370275844),(1861,60480052453383),(1863,2292174748450383325177172637827076),(1864,53329065590801),(1865,53329065574417),(1872,5838708744),(1874,572019281593229374),(1878,22542136033287),(1879,9408884439714383716527),(1880,562979093835259945),(1881,418872699906048006),(1885,2150187984958800258231751212867623),(1888,6509740052),(1895,6510272532),(1902,4095636590559383044100),(1906,15504023716),(1907,62127776047141),(1910,56628540252201),(1914,950363987329343654),(1918,436896996301971476),(1923,1008906380612730967),(1929,1139533865858891804),(1941,4685981958111276490793),(1942,495452587550908438),(1943,1071983720276615239),(1945,4685981958108659130390),(1947,29139809861637),(1950,508963389520404559),(1954,1010193228122421062063626649629),(1957,1842008535035191302),(1960,122060220711091),(1965,117657878831238),(1979,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a44848997124d 0xb2c0a9404b8e32 0x7bc06a804b00a3 0x16e5a980b68097) (w 0xc9438c81e91212 0x242467a8848811b 0x1240098bdc813f 0x6402580bd83de)) (q (w 0x167404680508097 0x2f40f780d50096 0x23ea000c0010032 0x22025c9270026) (w 0x24c2046c47513a2 0x29ea066c02d0e52 0x40f240ef8a36 0x15245c988cc822f))) (q (q (w 0x45c4838b83006e 0x33600080cd005a 0xa5c01b80510179 0x6401680cd01aa) (w 0x3bc2c340018002 0x2e0c07385490232 0x4c4a4403793b6 0xc6c38240519206)) (q (w 0x17fc49488ff056e 0x600c80010c06 0xfcc56180810539 0x33600388dd11a2) (w 0x3be07b8b530101 0x23208bcac30519 0x2046c599185e 0x2be41324001819a)))) (q (q (q (w 0x1bec64c82ed064a 0x55a094c4db039e 0x34c0658a3904ea 0x14c44b480f912ea) (w 0x924772414d8002 0x64477a85991d5e 0xbb416481e9064a 0x4a44a78483029a)) (q (w 0x408584db039e 0x234667875e8003 0x23624180110b32 0x31c0688cf51079) (w 0x13045e18cb4829b 0xe4408082a702ab 0x1cac0a38325121a 0x136c06a88c31262))) (q (q (w 0x24c40a682550032 0x33e404f41018496 0x136c12a80c701a2 0x57600080190026) (w 0x1b414e816f117d 0x39c02081190236 0x8fc418415f93b6 0x31c0688aad138e)) (q (w 0x66a0afc4c102be 0x57c0804173828e 0x7ba0aec15d0002 0x57e00c84db19f2) (w 0x7a421986a102e5 0x120c1f9815f119a 0x92c08086b502ba 0xe9448441018002))))) (q (q (q (q (w 0x4040e7813d19f2 0xb5404080f682bb 0xc940b986650152 0x22f435b81e903ca) (w 0x2ebc09e824b0df6 0x73c000813d02ba 0x55c51c40f78202 0x3e44ba80d30196)) (q (w 0x241c478822312d2 0x5475780fc82af 0x7a424183250322 0x253c0ab82ed002b) (w 0x73c07b89070252 0x6000824b0202 0x277437687c30015 0x8d412b8745001e))) (q (q (w 0x5d40758301005a 0x47c08d8729121a 0xb4417281fd0e56 0x26a40ce8d370ece) (w 0x24a406a814d1096 0x1c00c82c109b6 0x5bc01b400b85fa 0x6426d80bd006f)) (q (w 0x2e000800b19f2 0x26a406380d1013d 0x4005819919f2 0x2e00c801309b6) (w 0x2e044b7851b0319 0x13040aa8afd0012 0x2c461872b121a 0x40602a818881ef)))) (q (q (q (w 0x38fc3bf4129807a 0x13420a6c0e90d8e 0x22fc11f8d511e26 0x276c02080e7006e) (w 0x12ac00b40378982 0x1d140748eac802f 0x1b1c71f87830efe 0x2c01b80f682ab)) (q (w 0x3dc01b80d481ef 0x2e00584db0032 0x237c03a80711bfd 0x88c14f82090406) (w 0x60441240378332 0x301c48b8e910cd6 0xfcc4ed804101ce 0x233400c84db03de))) (q (q (w 0x4005893102be 0x35c40a68a588017 0x4241bb81191e6e 0x4a45c8816f1702) (w 0x3de37d88ff11a2 0xddc6b8815514b1 0x2e440b78b810212 0x3dc06980d10196)) (q (w 0x79401b804911fe 0x73c09e88d10df6 0xde0008cf90016 0x73c01b813d175d) (w 0x3b7406240378016 0x3fc07c8a370f52 0x3de2a98ab10582 0x8da07fcecf120d)))))) (q (q (q (q (q (w 0x5bc60b8d6906ee 0x4f6483893d11e2 0x161c6b887e10a5d 0x43c0898f4b0eba) (w 0x7240cf820500e2 0x17840088a6b124a 0x3fc068813d128e 0x42a980f705da)) (q (w 0x2c48388f1039e 0x8c207bc0370df6 0x1ea46b5410f8bba 0xb64558896d0c82) (w 0x181c57c80f31ace 0xb9c00084310df6 0xdc005890701ee 0x19043448d1c827b))) (q (q (w 0x2af40cf89ef04fa 0x35a40798d671b4e 0x14f429f8af9124a 0x4f406380d103be) (w 0x407b82e70862 0x2c01b890711e2 0x35c419a40f78df6 0x32c0b78d690aaa)) (q (w 0x23c400080ff01a6 0x2c01b8907127a 0x438f89468003 0x601b80f7129e) (w 0x241c000872105cd 0xdc07b894f0016 0x4340c481c48003 0x9bc31d8f77005e)))) (q (q (q (w 0x18fc001400b8582 0x3ac142874b0efe 0x52412a811f04ee 0x34465e8175000a) (w 0x164a001c2fd000e 0x2c001809f018e 0x6417e80070026 0x308c24b81c68007)) (q (w 0x17fc30088e3172e 0xc2128229045e 0xeb41d140038cca 0xee42ca83110346) (w 0x33e40b780a7050a 0x308a002c2fd000e 0x30cc0d283cd0f6e 0x17fc300891d183e))) (q (q (w 0x142fe84250842 0x4c001802d0022 0x93408040038032 0x2f0c0c6400581a2) (w 0x154127402f9062 0xbc4e380c7049a 0xf4260863b000a 0xde0f280010006)) (q (w 0xdc02accc503c9 0x334419340378002 0x4cc65e818d01ce 0x80204fc6b90982) (w 0x2bf404f88490a8a 0xdc04fc15303ca 0x4c00084c10006 0x93412740038032))))) (q (q (q (q (w 0x15c1f440378c76 0x123401a87b315c6 0x93401b813f0922 0x261a01ac03d000a) (w 0x156c33583770f16 0x1401bc16f1702 0x447f88d103ca 0x42c0018baf0006)) (q (w 0x34461381288007 0x2bf459488c0814f 0x151411c8bb909a2 0x3314053802f138e) (w 0x40018eed0cca 0x27c0f284c10216 0x3bb400c810b0982 0xbe00080030e32))) (q (q (w 0x24240f280a7006d 0x3bb401e802f11a2 0xc000810b0e32 0x2bf44b782a68007) (w 0x23fa017c4c10a16 0xedc41c40378566 0xc940f2802f095e 0xbe0208cf9117e)) (q (w 0xbc04fc10b0091 0x15141df8326805f 0x1994187890b1772 0x72c45f86b903ca) (w 0x27c2608041121e 0x136c05e8055005e 0xfa2017c019013e 0x1ef402c8d450c8e)))) (q (q (q (w 0x1563bd87710f06 0x15c08d804d1675 0x16602088d0809b 0xba075c01307f1) (w 0xd2001c0010006 0x339c01680c70016 0x136c49e88f10022 0xf8468983128017)) (q (w 0x251c27a806d0326 0x5d400280e7023e 0x24f447880d1197a 0x301c15640058d72) (w 0x49c28d820d1992 0x5bc5b88c031702 0xc9435c8005108e 0x24942ca830d119a))) (q (q (w 0x1bec49e88f10016 0x1600184c10002 0xb411c80a7108d 0x136c478801119ce) (w 0x2e26088cd15fa 0x388411587b30ead 0x97c6c886870586 0x307c224809317aa)) (q (w 0x67c66f88e711be 0x1418b800b124a 0x449e88f109b6 0x5bc27e40058006) (w 0x241c2a9800b927a 0x160008003000a 0x241c3998dcf0059 0x1400089170082))))))) (q (q (q (q (q (q (w 0x155400540058006 0xc00281ef0017 0x245a000c0190002 0x144a780010e42) (w 0x129c4da40018006 0x38fc01e83490a66 0x99c0b7810906ee 0x436080cd19f2)) (q (w 0x1613480a08007 0xe000857b0006 0xbe4248013106d 0x16a01ac0cd0595) (w 0x16e19281e9132e 0x16c484808d0321 0xbc06a803502a6 0x6400081710006))) (q (q (w 0x28e413a850e806b 0x25d407c80d30196 0x16e1608969195e 0x540c881b11dc9) (w 0x25041f08224802b 0x2841448985118a 0xd4000857b00b6 0x29343a340038006)) (q (w 0x124c773868316ee 0xd617e80070582 0xb202dc4731729 0xd4025808d8022) (w 0x32c1ab8a230346 0xa1408c81d5055e 0x1ec45ad837f094e 0x1c160816f01e2)))) (q (q (q (w 0x644af82b705fa 0x24e5108114806b 0x3446c87731675 0x1a02006c21f0776) (w 0xd5c66d860d0576 0x18e40c98011001a 0x2c3c578848b005a 0x19ac08484a70a46)) (q (w 0x5bc5c082b50ab6 0x1b047108035007a 0x3a2006c0010006 0x46408f81a90052) (w 0x20541ca80a28053 0x31c1788ce71212 0x13ec02584730052 0x1e543e287770f72))) (q (q (w 0xaf41bb85330f82 0x129c0a98171005e 0xa600c803d02de 0x274c06c80931585) (w 0x13a414782a71712 0xa414b802d0026 0xd4006802f02a6 0x64001800102e2)) (q (w 0xa62bd8004801b 0x31c5ea88571501 0x3984558851b0972 0x1554437842114de) (w 0x28e40eb80a102de 0x2b201ac2c101f2 0x9ec6aa409392da 0x1e8c1c68164814f))))) (q (q (q (q (w 0x162c3a58a6d0136 0x9c08c83e51562 0x1554119822f023a 0x3cc0b7898519a6) (w 0x3401480350142 0x2a2001c0010006 0x3645e88fb064a 0x243448c8015117d)) (q (w 0xa602088fe802b 0x7a4192840f01dd 0x23e445f848307e6 0x3447e409b921a) (w 0x7ac100400d8082 0x10447e88370906 0x19a458f86390a36 0x1bec006860f014a))) (q (q (w 0x25c0a3400d8cca 0x11cc15c80830146 0xc9441e891b1036 0x33e4006809a8107) (w 0x3606680030002 0x26a04bc0411179 0xc0068cf90862 0xb7c2338ab6801b)) (q (w 0x18ec4b3843b0692 0x45204dc6c10cca 0x280426c84c30a6e 0x5b441c80c7102e) (w 0x2f8c1dc823b009a 0x165418e80550f0a 0x441e1890b03ea 0x22fc15a88f911aa)))) (q (q (q (w 0x10c404d802d19f2 0xc000800d0136 0x1363908908801b 0x64138805581d6) (w 0x243a006c00d0006 0x36001800d0052 0x20a014cced1181 0x5b4014832504ca)) (q (w 0x192c063811d14fa 0xf9402b804f094a 0x11bc3ff8745136a 0x24c24987850f06) (w 0xe0c1c582ff05b2 0x12e41de8689097a 0x2c2c2b38c990d1a 0x387c07986c11b4e))) (q (q (w 0x1c8446740299ad2 0x212420580b6809f 0x1f7419287210152 0xf246cc4057809e) (w 0x183c06384d909ce 0x199402b80148107 0x14fc0418926802b 0x1c8406388490a7a)) (q (w 0x23c259821480af 0x1b439088271092 0x46408d816702da 0x387c0278057064a) (w 0x21c4061408381e6 0x27446b786a30012 0x19ca052c3d509ae 0x10a40b0863f092a)))))) (q (q (q (q (q (w 0x29c23281230f06 0x29428d875f0b0a 0x3d2c00787450ec6 0x205c0b6811d00de) (w 0x1b6423980b90146 0x31c41c890f0cca 0xc2037c0cb01a6 0x183c23c8091088e)) (q (w 0x387c037890b1e7a 0x243c0798cd91ad2 0x242c307839a8063 0x28c0fb8473069a) (w 0xc408c816d102e 0x22fc3598395064a 0x5404189191072 0x560148e1f01e6))) (q (q (w 0x25a2018c0f30281 0x1d2a037ccaf1a4e 0x294c0ad816d1562 0x2a4c0ec40839cc2) (w 0xd2430b84870d96 0x32c02b890f0bf6 0xc403781f30106 0x21ac3d880ad070a)) (q (w 0x541608caf12ea 0x560148e1f01e6 0xa400a843101ad 0xe0018001001a) (w 0x23ec47e851b021d 0x10c405f809b0542 0xc02088ff0266 0x17740df400d8002)))) (q (q (q (w 0x23ec47e83d50b32 0x2c8401680bf0136 0x23fc00688370e66 0x3600180010082) (w 0x96200ac3f3022d 0x353428d81970c1a 0x169a014c585162a 0x36440a8868b0056)) (q (w 0x18643d78a09033e 0xc8c10781b901ca 0x22fc008890b0786 0x54486402b99f2) (w 0xb4187809b1216 0x1bec47c88bf0056 0x99a015ccf9007a 0x7a018c37b19be))) (q (q (w 0x236400fcbf900ee 0x156c01680110062 0x5bc79b851d06c2 0x19ac4208b810a46) (w 0x234400a8b788063 0x26c28c88dd000e 0xf401580310cca 0x5637d86d919f2)) (q (w 0x148c28e8841003d 0x2e042ad866b0a32 0x3400a8002803f 0x2aac0df400d8002) (w 0x237477285990bba 0x2a9c47481bb198a 0xdec46c801107aa 0x5641708cda802b))))) (q (q (q (q (w 0xf94303864b04e6 0x11bc3de87450ffe 0xb6475887830f0a 0x12f41c1838b05fe) (w 0x35a46b3809312da 0x3cc6d38b0b0ace 0xc00086c1002a 0x337c4854015801a)) (q (w 0x2d40088677094a 0xe0c1c58eb108de 0x359c016896d09ca 0x159c70f801f1ad2) (w 0x9a436080f31616 0xa24797890a803f 0x3c1c18784e50c72 0x159c28c8d670136))) (q (q (w 0x7c3328c9901e6 0x3400a8ccb04d2 0x132006c0030002 0x3a4200ac00d0082) (w 0x15643e28bf901d2 0x1b8430c85870b1a 0x3cdc253820f0372 0xaf415b80110096)) (q (w 0x7e0b7801900a2 0x244069844710ed 0x183c1d98ca101ca 0xae5ac819f04f2) (w 0x6415e82b70a31 0x3ac434383488063 0x9c4018801e807b 0xc0008019002a)))) (q (q (q (w 0x325c1cd4015801a 0x1c84493401985d2 0xc63908848803f 0x4642a4816703fd) (w 0x14fc25c80c709c2 0x6ec018853d193e 0x3cc70f801f154e 0x540018001017e)) (q (w 0x35a026c431001a 0x13400680010142 0x1f4c24d4051802a 0x15540b7858b00d2) (w 0x109421088e1121e 0xc0798dbf00a2 0x50a028c04d002a 0x117c21784c5018e))) (q (q (w 0x287c21680190316 0x1b642ee85990b62 0x1274030401987aa 0x10ec24c405785ca) (w 0x128c31f86830de2 0x1f4c3bf8061839a 0xf46b080690e7a 0x135c31c824680d3)) (q (w 0x1cf428d83e51d16 0x81c14d8aed06ca 0xa45b380690226 0xe5402b80c70196) (w 0x375409888bf033a 0xf43328019121a 0xac48583d519b2 0x3cc6df881702f6)))))))) (q (q (q (q (q (q (q (w 0x660508e1f1072 0x166450f8089037d 0x80a014c3d50bba 0x39202bc8df1d1e) (w 0x1d1c39e87d300c2 0x2ac40a780b280c3 0x15c16e8061097a 0x46408d8075007e)) (q (w 0x36fc050803d0c0e 0xf61a880f319b2 0x32c17088e700c1 0xa4486803d01a6) (w 0x205c0bd8019069a 0x336441c89191216 0x3cc70f80a11b7e 0x13400086d90056))) (q (q (w 0x144332800d002a 0xe340b140198006 0x24a40918095006a 0xa43b187a70eaa) (w 0x3cdc0bd800f0e76 0x160441f881d1ac2 0x4942be834d092e 0x2f445e58787098e)) (q (w 0x1804470890f17ce 0x1094119822f084e 0x1b6400c85fd0c06 0x3400a804d0002) (w 0x600180510cca 0xf542ee88710505 0x22001c0010b32 0x88402f83970686)))) (q (q (q (w 0x111415d86e30432 0x360008023036a 0x251c0f7863b08a5 0x2c34004400f801a) (w 0x116c609809d0e36 0x11b40298475095a 0x8c0da86b50b32 0x78417540158002)) (q (w 0x24c400788cd0d72 0x4483800d002a 0x39c2a48bf0801f 0x18ec7998f2b15ce) (w 0x3842034015928e 0x1046738bb90342 0x4400a89310002 0x3c483801303de))) (q (q (w 0x2643a08c06801f 0x233435c82cd0436 0x3e0008907001e 0x23346ae8003039d) (w 0x1e4008803b0132 0x56000800f09b6 0x253c390800b05cd 0x82c26280088017)) (q (w 0x2d5422f882510ae 0x6f42d88871143e 0x3b942ee819705de 0x5400581cf0b32) (w 0x444a3803b07aa 0x400784db00f2 0xfd403e84168017 0x41ea817708e6))))) (q (q (q (q (w 0x11a401183ae801f 0x2c0da8473141a 0x39fc12e40158002 0xb340da83d508e6) (w 0x6600082eb0642 0x48440b816b0309 0xf540bb80c701c2 0x40208ce71a22)) (q (w 0x5400582410053 0xa474988108057 0x5dc0638afd0242 0x13046738d1107aa) (w 0x54005802b0002 0xa6394800a802b 0x4640738b91127d 0x264063883702ea))) (q (q (w 0x4b40e78597089e 0x42c00a80291206 0xa600086fb0016 0x54014830d05d9) (w 0x54005810b175e 0x2c08580150092 0x17bc02e84168017 0x1aac1ea817707ea)) (q (w 0x56005894b0002 0x112014c0e307bd 0x1c9c005c0010016 0x133426c4015802a) (w 0x3841b589c70356 0x3844b880010a8a 0xa42015c0010a8a 0x4005832f001a)))) (q (q (q (w 0xe5c20384b6801b 0x135426883e101c2 0x21c4466869f1506 0xf542f782830272) (w 0x24c400a8c531636 0x4006800b015e 0x39fc169400d8022 0xf4c19781b507aa)) (q (w 0xf600580358002 0xac245862d1061 0x4e400083d50506 0x17bc00089b70aa6) (w 0x3e4748881a8057 0x4e470d88c3002e 0xac1ea85ef0506 0x205a015c001015e))) (q (q (w 0x22fc00b81d1126e 0x17bc14181391c36 0xac489890d07aa 0x1c8c0008725015e) (w 0x2c00a8c53007a 0x24ec4134015801a 0x386c3898d751646 0x41ea85ef0506)) (q (w 0x5e01a801103a2 0x17bc09c8713119d 0x1c4c499402b8002 0x54057802b002e) (w 0xa0a005c00b001a 0xf542398aa70376 0x1484043400d8002 0x3c48140158976)))))) (q (q (q (q (q (w 0x23fc33440178022 0x18ec02d800f0c1a 0x6d417e80070016 0x11cc097402b8002) (w 0x6d42ce802b001e 0xbda007c001002e 0x5bc3a880c70046 0x11cc50686a10002)) (q (w 0x40da800f04e2 0x94406d82f6801f 0x401181ae802f 0xc1c06383408057) (w 0x86403681c914a6 0x6d422282bb0442 0xd6000802301f2 0x275c51b8623188d))) (q (q (w 0x3e40c7855301da 0x31c0bc8e60807b 0x11cc10e8401100e 0x6d4015802307aa) (w 0x8f4330403f8002 0x33c08e89b90192 0x5d429384ff1dfa 0x3e417e80070db2)) (q (w 0x2c01f804d8002 0x1052007c08d001e 0x18d4040845500d6 0x1a8401184eb083a) (w 0x11cc02d8ee5141a 0xbf400586d907aa 0x3c0008665036a 0x104481400f811a)))) (q (q (q (w 0xa2028c011007f 0x14400740298002 0x14401a800c80a3 0x13dc3d84035801e) (w 0xbdc08282bf0552 0x1d4403680c705f6 0x4011816901f6 0xd4332800c80a3)) (q (w 0x400b400d801e 0x40068044801f 0x27cc1ae8c60801b 0x1eec39e84bd171e) (w 0x5e07c82fd000e 0xbf400383330175 0xc1c3dc80f4806b 0x185c237868b0ef6))) (q (q (w 0xe1c33485c90b8a 0x7444b3863b0702 0xbf400388ff11fa 0x14c186803480a7) (w 0xdc201ac00b011a 0x2ee40bb80c70a36 0x41ea80eb19ce 0x9c0558d8880a7)) (q (w 0x3c476084a706ee 0xa6429982fd000e 0x15e00581d1056e 0x242402b872104e1) (w 0x384424405780a6 0x4c0758ce702ea 0x5bc138405b8002 0x15c02d89090e42))))) (q (q (q (q (w 0xd6046803501aa 0x23433286d90005 0xd600680350016 0x9a416b81351d75) (w 0x15ec0628a370aa6 0x2c7a02bc6c101f2 0xd202dc6150a52 0x9c52e405d9932)) (q (w 0x5bc2aa8ec10532 0x407c82fd000e 0xd4026800d00bf 0x10a030c08d0016) (w 0x2e3c184815b0002 0x1c0e88575188e 0x2432021c0f905fa 0x1a600189330e42))) (q (q (w 0x199400586d90086 0x3a0c2948b3280d7 0x5a46b48b871ba2 0xc1c31f82c707c6) (w 0x2a0c79689df171e 0x3e417e800703a2 0x199436c806880df 0x184005806b00de)) (q (w 0x34046805d006a 0x113a006c001008a 0x2f0c5dc40358002 0x3445f88bd02a6) (w 0x358415583fc80bb 0x5d45a884ff170e 0x17416d800a80c3 0x25a02ec00d117e)))) (q (q (q (w 0x2322034c05d001a 0x4400188c31b9e 0x34027800b0db2 0x62001c06900ba) (w 0x1d04007800903ce 0x40da82cd0642 0x6601a8002801b 0x4014c02900f5)) (q (w 0x13c19988fc809f 0xfc02c812d0016 0x4121403f8002 0x40148836809f) (w 0x16663f800a8053 0x72438d834d18d5 0x1acc39a8b05020e 0x26430e89090782))) (q (q (w 0x16406a8053036e 0x5d429382cd025a 0x40058b510a92 0xe3a014c04f0052) (w 0x22029c0010082 0x26405887350e82 0x14c47c803f1212 0xa400082cd07aa)) (q (w 0xa60018019009e 0x2c01fc83f0141 0x336435488f480b3 0x2d444dc855300c2) (w 0x3436c80590a4e 0x4027802d0016 0x4b46e7890c801b 0x64006804f005a))))))) (q (q (q (q (q (q (w 0x16600080030052 0x1b0458580150f2d 0xdbc004401580b6 0xb340db80990e82) (w 0x6ec00083d50162 0x164001805b954e 0x101c45d8c6a80b3 0x131442b834d0a36)) (q (w 0x41c7ad873f0392 0x1acc1bc8735160a 0x243448c81b70132 0xb34096800b0db2) (w 0x16426d805b0002 0x64027802d001a 0x402280290006 0xeac18f81e28007))) (q (q (w 0x419786bd0cce 0x429e874e801b 0x1b6419682908033 0x4400080030016) (w 0x2e00082f28007 0xbd2008c00105ed 0x419640298002 0x13e0008098808b)) (q (w 0xbea02cc00105f1 0x4070405b8002 0x1a600080da80bb 0x942035c00101c5) (w 0x40d3406f8002 0x1ee00082cc80eb 0x11a2041c001059d 0x408240878002)))) (q (q (q (w 0x23600084628113 0x1792048c0010bb1 0x422140938002 0x25e0008292812b) (w 0x193204cc0010c61 0x4333409b8002 0x28e000867e813b 0x1b5a052c0010d89)) (q (w 0x45eb40a78002 0x2ae0008bd88153 0x1cd2056c0010e35 0x45a140af8002) (w 0x2ce00086608163 0x30201dc0010075 0x436d40b58002 0x2e6000836c816f))) (q (q (w 0x7b205dc0010da5 0x401140bf8002 0x306000833e8047 0x6b2061c0010365) (w 0x403c40c58002 0x32e00081ae80f3 0x40a010c0010041 0x40f040cd8002)) (q (w 0x34e00080dc81a3 0xa2000c0010a21 0x9c448a40d58172 0x36618688cc81af) (w 0x25e05680970011 0x1a6034806b0011 0x36e03580c30021 0x21c37c87290c65))))) (q (q (q (q (w 0x1e9419340dd8006 0x27406280dd099e 0x2b142788b7f014e 0x21c05682870102) (w 0xf1204ec09b0046 0xaa414a40e18046 0x1c5c2bb80fd090a 0x37606e86cd0d9e)) (q (w 0x8c15880c5042d 0xaa40c183b481c7 0xd2c26780fd0242 0x30147a88717014e) (w 0x19c07182870982 0x20404d8009013a 0x21c05685350256 0xa5407e40a78046))) (q (q (w 0x30402d80830426 0x121420c8413099e 0x37419380a708fa 0x19c0718063050e) (w 0x20404d8009013a 0x18e0118087015a 0x25a02dc0c300b5 0x1ec35c80cd01a2)) (q (w 0x9fc3ad40a78046 0x1c2c7528cc11e8a 0x20c40b7855b02ca 0x384016830d118a) (w 0x11c073806706fa 0x204004809d00c6 0x1c37d809b1a22 0x21c05680b7014e)))) (q (q (q (w 0x11e05380d90046 0x16e004806b00b5 0xc344188bc30131 0x156c1cf4063814e) (w 0x29c031830d118a 0x31c0604047808e 0x5a44408119057e 0x8c05b883901e2)) (q (w 0x352031c0a7117e 0x1b4070406780ba 0x20e419c80fb1226 0x1ce415f81c900ce) (w 0x243c46a80231102 0x16a035c0031216 0x1ac48b405b815a 0x11c05388bf00c6))) (q (q (w 0x18e0018095008f 0x29942a48b831219 0x11c03183891726 0x11c02988be808f) (w 0x14e1e5804780c6 0x23fc37d8b91073d 0x147c21187c480c7 0x28bc690848d0922)) (q (w 0x23f448185950c76 0x16c0a38a890e52 0x18c48380870042 0x234401a883702ea) (w 0x25401188fb11fe 0x14c45e800300f6 0x1e2010c04711f2 0x11e01084db0e52)))))) (q (q (q (q (q (w 0x14e0858d5d1261 0x3e402985e10109 0x2d417640538aa6 0x136c016804700a6) (w 0x326401040478042 0x84002804680a7 0x230401a85ae800b 0x16b423040478006)) (q (w 0x30fc5608135136a 0x2bc413e85ff17a6 0x154c5bc8d9712aa 0xc30786c10db2) (w 0x13c085803a80c7 0x8426d805305da 0x84002803d00d7 0x14743208056807b))) (q (q (w 0x154c48e80b1026e 0xc4db82fd000e 0x1a24230801a80af 0x138458f8d970bfe) (w 0x183c360855315e2 0xf44eb838100ae 0x1ac17e80f9000e 0x11a00dc021000a)) (q (w 0x14010801b00c6 0x9c00b400580d6 0x22fa00bc0f90532 0x6e0028053016a) (w 0x20e402e80530149 0x6c48788d50672 0xc002890b00d6 0x23ec00dc041000b)))) (q (q (q (w 0x12010cc990006 0x27c01d40278862 0x359a01ec4db0af6 0x13c01240418bfe) (w 0x136c2bd803d013e 0x98c0e14025800a 0x1740a580d300b2 0x6c10840478006)) (q (w 0x120c0f54053800a 0x6202bc02300b6 0x5fc02b80470d46 0x18ec19c88fd106e) (w 0x19a428d834d0c72 0x23440028b1f19b6 0x6c47d860f11fe 0x660018053004e))) (q (q (w 0x84460401b804a 0x129414040218006 0x15ec19c852b0152 0x1b047248d97000a) (w 0x96013801b0c1e 0x92029c0410031 0x336c07c875d066e 0x6400d80270c1e)) (q (w 0x9402b88c2804b 0x14c33486390c76 0x843078cdb069a 0x15e003801b004e) (w 0x8400380410049 0x273c02340258032 0x20c4020c05d02fe 0x146c01288c50672))))) (q (q (q (q (w 0x845e98c8d069a 0x9c002800700ae 0x63c00a40218036 0x236448e80351076) (w 0x6400280270af6 0x1600180210036 0x17441e86b702e5 0x2c01481e7018a)) (q (w 0x18ec192807b012e 0xd3402983390cd2 0x143078c5f19b6 0x2e010801b004e) (w 0x7c456b8e450b49 0x24c35b8097032e 0x1ec01a883d009e 0x8419c86690c72))) (q (q (w 0x183c62886d916f2 0x2c0028bd3069a 0x2e00180270036 0x2c5f781970125) (w 0x840028bd3069a 0x102002c01b004e 0x16a005c0b90a7a 0x324059401581a2)) (q (w 0x6e06f80988033 0x134c113806f0995 0x22fa010c0690012 0x1e6400d40258142) (w 0xac02888488037 0x9e00288cf011e 0x79c15483930039 0x24c00780090112)))) (q (q (q (w 0x1ec011808f01b6 0x1c7c004c005004e 0x1c6401d400f805a 0x7601180090026) (w 0x164c1bb81f91941 0x1740cb80a302de 0x30fc15b80230056 0xc002804b0c1e)) (q (w 0x2d8c2468038804f 0x13fc29383690992 0x183c61f8027005e 0x12c0a982b7003a) (w 0x760018005001e 0x9e001891d0141 0x1a8c0cb81110145 0x8c033802b00ba))) (q (q (w 0xbe026803e8053 0x2d8c3b7803300e9 0x149c5a284c904b6 0xbc462883102ea) (w 0x1e4013860f0052 0x24009801d0216 0x91200ec00f000e 0x307c032807d1a12)) (q (w 0x166c49780bb0042 0x1ac400d84c10046 0x2344a5860f0136 0x8600189230012) (w 0x319c113845100d1 0x1304241899b07e6 0x2404680210036 0x144ca401b8af6))))))))) (q (q (q (q (q (w 0x6540fb80728043 0x2405c802b018a 0x241401083050046 0x6e007801d0036) (w 0x1c8403c80291215 0xc00480130e32 0x3acc09d83d88027 0x8f406380c90146)) (q (w 0x3e4332811d0232 0xc13882e71216 0x22fc41c8169000a 0x6c00780130046) (w 0x4e01e8048801f 0x3a00ec6c314fd 0x231a007c0090e42 0x148400e402186a6))) (q (q (w 0x24543908008803b 0x52007c00f0036 0x3c19286b3015e 0x3403440098012) (w 0xcc404782d3017e 0x14004840d0e3a 0x42c050894e8013 0x2400280951282)) (q (w 0x1ccc4a4400d8006 0x140068919000a 0x26145668126801b 0x3e49e816f0aaa) (w 0x36016871f0019 0xc002809501ad 0x1c00740158012 0x136c17680f9097e)))) (q (q (q (w 0x13fc6b08018801f 0x3c0ba8efd170e 0x3401b810b05ce 0x5426d82ed000e) (w 0x2bc04b400f8012 0xec0488087011e 0x1ec00a84db009e 0x2462007c005001e)) (q (w 0x1400a89410142 0x2474050890a8033 0x2200dc003002a 0x218c004402380be) (w 0x19d43e48bf6804f 0x1fa014c60f1ce6 0x1a740418001032a 0x5140a580470116))) (q (q (w 0xa7c14d80ab0a36 0x205c0bd8d690052 0x2e448686af004e 0x243c41c804300ba) (w 0x183c00a80070046 0x3c00680190036 0x1dc1ba40018012 0x2bb401440198012)) (q (w 0x840b4801d002e 0x2407c80190c1e 0x4026890f002f 0x3c00680070036) (w 0x23140124001802a 0x600a800f0002 0x20ea00cc0610011 0x4200dc003006a))))) (q (q (q (q (w 0x46034809707de 0x13c01a8849015e 0x3400d800500f6 0x149c4dc80608037) (w 0x1b640068b790036 0x42011c0030012 0x246448580af009e 0x1ec007800d0046)) (q (w 0x1400180150002 0x2f439082608003 0x3e00280010af6 0x14000857b00a9) (w 0xc00f80008023 0x2c0184015800a 0x2e00480050002 0x15ec4a08017119d))) (q (q (w 0x4400580070002 0x14007800d002a 0x4a003c0010e42 0x3a3a005c57b009e) (w 0xa406780c900e2 0x747138dbf1d42 0x8436c8b7901e6 0x3e00180090c1e)) (q (w 0x4e0028003003d 0x6c0098941001d 0x3ac0058011001a 0x1400080070af6) (w 0x2532003c0010e42 0x1400380010e42 0x404a83668003 0x1cc400280030012)))) (q (q (w 0x264400040038002 0x25040068019000a 0x2124001891911ea 0x4022808f0196) (w 0x1c740004003800a 0x143988002800b 0x2 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h108 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R u100 Z1847 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z183 100),Z4015,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1154 u151 151),(R u101 Z1995 101),Z2908⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,Z1358,(R u37 Z2284 37),Z3227⟩,⟨(R u96 Z823 96),Z1566,Z2450,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u37 Z1876 37),Z2777⟩,⟨⟨Z400,Z4034,Z400,Z400⟩,Z1198,(R u100 Z2044 100),(R u121 Z2943 121)⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1422,Z2339,(R u128 (R u96 Z3300 96) 128)⟩,⟨Z899,(R u128 (R u96 Z1639 96) 128),Z2560,Z3604⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2814⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),(R u57 Z3106 57)⟩,⟨⟨Z718,Z4160,Z718,Z718⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3323⟩,⟨Z931,(R u101 (R u65 Z1692 65) 101),Z2613,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2856⟩,⟨⟨(R u106 Z504 106),Z4091,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨(R (R u15 Z747 15) u143 143),(R u96 Z1527 96),(R u15 Z2398 15),Z3417⟩,⟨Z967,Z1765,(R u100 Z2679 100),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1854 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,(R u85 Z1166 85),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4132,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1572 15),(R (R Z2459 u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3941,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),Z2792⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u96 Z1213 96),(R u100 Z2049 100),(R u121 Z3027 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4148,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1429,Z2349,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z906,(R u96 Z1646 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3960,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z2824⟩,⟨⟨(R u12 Z460 12),Z4061,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨Z722,Z4164,Z722,Z722⟩,(R u85 Z1493 85),Z2382,Z3328⟩,⟨Z936,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u37 Z1960 37),Z2863⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4095,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2211,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1536,(R u15 Z2402 15),Z3488⟩,⟨Z971,(R Z1787 u36 36),(R u100 Z2683 100),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R (R u100 Z1865 100) u108 108),Z2765⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),Z2025,(R u121 Z2935 121)⟩,⟨⟨(R u12 Z570 12),Z4136,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1387,(R u101 Z2316 101),Z3263⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1583 96),(R Z2483 u108 108),Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3945,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),(R u101 Z1892 101),Z2801⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1219 96),(R u100 Z2054 100),(R u121 Z3037 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4152,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u96 Z1438 96),(R Z2355 u42 42),(R u128 (R u96 Z3309 96) 128)⟩,⟨Z922,(R u128 (R u96 Z1651 96) 128),(R Z2588 u122 122),Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1079 21),(R u101 Z1932 101),Z2837⟩,⟨⟨(R u12 Z471 12),Z4083,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1271 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨(R u15 Z730 15),Z1507,Z2387,Z3376⟩,⟨Z945,(R u100 Z1750 100),Z2643,Z3691⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4006,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4099,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1331,(R Z2218 u108 108),(R u128 Z3198 128)⟩,⟨(R u15 Z786 15),(R u96 Z1540 96),Z2420,Z3500⟩,⟨Z982,(R u100 Z1798 100),Z2688,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R (R u100 Z1869 100) u108 108),Z2770⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,Z1188,(R Z2033 u36 36),(R u121 Z2939 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4140,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1391,Z2325,(R u128 (R u96 Z3294 96) 128)⟩,⟨Z894,Z1592,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u101 Z1898 101),Z2806⟩,⟨⟨(R u65 Z440 65),Z4051,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1225 96),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z687,Z4156,Z687,Z687⟩,(R u21 Z1456 21),(R u106 Z2366 106),Z3318⟩,⟨Z926,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2850⟩,⟨⟨(R u106 Z492 106),Z4087,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1282,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3158⟩,⟨(R u15 Z740 15),Z1519,(R u15 Z2391 15),Z3386⟩,⟨Z957,(R u100 Z1754 100),Z2674,Z3706⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4010,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1142 21),(R Z1983 u167 167),(R u128 Z2890 128)⟩,⟨⟨(R u12 Z522 12),Z4124,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1339 u122 122),Z2222,(R Z3209 u122 122)⟩,⟨(R u12 Z795 12),Z1545,(R Z2434 u79 79),Z3506⟩,⟨Z989,Z1808,Z2695,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1848 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4016,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z558,Z4129,Z558,Z558⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3231⟩,⟨(R (R Z825 u76 76) u79 79),(R u15 Z1569 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u37 Z1879 37),Z2778⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,Z1201,Z2045,(R u121 Z2944 121)⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1424,Z2343,(R u128 Z3301 128)⟩,⟨Z901,(R u128 (R u96 Z1641 96) 128),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R u37 Z1907 37),Z2815⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,(R u85 Z1482 85),(R u106 Z2373 106),Z3324⟩,⟨Z932,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),Z1957,Z2858⟩,⟨⟨(R u106 Z505 106),Z4092,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z748 15) u143 143),(R u96 Z1529 96),Z2399,Z3446⟩,⟨Z968,Z1782,Z2680,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3899,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1016,(R u100 Z1856 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z4021,Z287,Z287⟩,(R u85 Z1167 85),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4133,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1375,(R u101 Z2307 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1573 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3942,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u101 Z1889 101),Z2796⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u100 Z2050 100),(R u121 Z3028 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4149,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u96 Z1431 96),(R Z2351 u42 42),(R u128 (R u96 Z3306 96) 128)⟩,⟨Z908,(R u128 (R u96 Z1647 96) 128),Z2571,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u37 Z1913 37),Z2829⟩,⟨⟨(R u12 Z462 12),Z4062,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1256,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,Z1496,Z2383,Z3351⟩,⟨Z941,Z1731,Z2630,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1961 37),Z2869⟩,⟨⟨(R u12 Z515 12),Z4096,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1316,Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z781 15),(R u96 Z1537 96),Z2409,Z3491⟩,⟨Z972,(R Z1788 u36 36),(R u100 Z2685 100),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R (R u100 Z1866 100) u108 108),Z2766⟩,⟨⟨(R u15 Z309 15),Z4027,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1171 85),Z2026,(R u121 Z2936 121)⟩,⟨⟨(R u12 Z576 12),Z4137,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1388,(R u101 Z2317 101),(R u128 Z3291 128)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1584 96),Z2488,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1057 21),(R u101 Z1894 101),Z2802⟩,⟨⟨(R Z429 u137 137),Z4046,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 Z1222 96),(R u100 Z2055 100),(R u121 Z3038 121)⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,(R Z1444 u76 76),(R u106 Z2356 106),(R u128 (R u96 Z3310 96) 128)⟩,⟨Z923,(R u128 (R u96 Z1652 96) 128),(R Z2589 u122 122),Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z2838⟩,⟨⟨(R u12 Z473 12),Z4084,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1274 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R u15 Z731 15),Z1510,Z2388,Z3382⟩,⟨Z946,(R u100 Z1751 100),Z2644,Z3696⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4007,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4100,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R Z1336 u122 122),(R Z2219 u108 108),(R u128 Z3199 128)⟩,⟨(R u12 Z788 12),(R u96 Z1542 96),Z2425,Z3501⟩,⟨Z983,(R u100 Z1799 100),(R u100 Z2689 100),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R (R u100 Z1870 100) u108 108),Z2771⟩,⟨⟨Z360,Z4031,Z360,Z360⟩,Z1189,(R Z2034 u36 36),(R u121 Z2940 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4141,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1392,Z2329,(R u128 Z3296 128)⟩,⟨Z896,Z1597,Z2537,Z3601⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),Z2811⟩,⟨⟨(R u65 Z441 65),Z4052,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1226 96),(R u57 Z2076 57),Z3052⟩,⟨⟨Z690,Z4157,Z690,Z690⟩,(R u21 Z1458 21),(R u106 Z2367 106),Z3319⟩,⟨Z927,(R u37 (R u1 Z1672 1) 37),Z2594,Z3645⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3991,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2853⟩,⟨⟨(R u106 Z495 106),Z4088,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1288,Z2170,Z3166⟩,⟨(R u15 Z743 15),Z1520,(R u15 Z2392 15),Z3390⟩,⟨Z958,(R u106 Z1755 106),Z2675,Z3742⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4012,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u128 Z2899 128)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R Z1340 u122 122),Z2276,Z3211⟩,⟨(R u96 Z817 96),Z1546,Z2435,Z3517⟩,⟨Z990,Z1809,Z2700,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1850 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z265,Z4017,Z265,Z265⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4130,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z830,(R u15 Z1570 15),(R (R Z2457 u44 44) u176 176),Z3525⟩⟩,⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R u21 Z1045 21),(R u37 Z1880 37),Z2790⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R Z1203 u32 32),Z2046,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R u96 Z1425 96),Z2344,(R u128 Z3302 128)⟩,⟨Z903,(R u128 (R u96 Z1642 96) 128),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨Z87,Z3958,Z87,Z87⟩,(R u85 Z1069 85),(R u37 Z1908 37),Z2816⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),(R u57 Z3112 57)⟩,⟨⟨Z720,Z4162,Z720,Z720⟩,(R u85 Z1488 85),(R u106 Z2374 106),Z3325⟩,⟨Z933,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z1958,Z2859⟩,⟨⟨(R Z506 u76 76),Z4093,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z749 15) u143 143),Z1532,(R u15 Z2400 15),Z3447⟩,⟨Z969,Z1785,(R u100 Z2681 100),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3900,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1018,(R u100 Z1857 100),Z2753⟩,⟨⟨Z288,Z4024,Z288,Z288⟩,(R u85 Z1168 85),Z2019,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z566 12),Z4134,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1384,(R u101 Z2310 101),(R u128 Z3240 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1575 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3943,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1050 21),(R u101 Z1890 101),Z2797⟩,⟨⟨(R u1 Z411 1),Z4043,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1216 96),Z2052,(R u121 Z3029 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4150,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u96 Z1433 96),(R Z2352 u42 42),(R u128 Z3307 128)⟩,⟨Z920,(R u128 (R u96 Z1648 96) 128),Z2583,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1914 37),Z2830⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u121 Z1265 121),(R u106 Z2152 106),(R u121 Z3137 121)⟩,⟨⟨(R u15 Z727 15),Z4166,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1500,Z2385,Z3352⟩,⟨Z943,(R (R Z1734 u36 36) u42 42),Z2641,Z3689⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u21 Z1130 21),(R u37 Z1962 37),Z2875⟩,⟨⟨(R u12 Z516 12),Z4097,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1322,Z2215,(R u128 Z3186 128)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u96 Z1538 96),Z2413,Z3495⟩,⟨Z979,(R u100 Z1796 100),Z2686,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1029,(R u100 Z1867 100),Z2767⟩,⟨⟨(R Z323 u5 5),Z4028,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,Z2027,(R u121 Z2937 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4138,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1389,(R u101 Z2320 101),(R u128 Z3292 128)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1586 96),(R u57 Z2490 57),Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2803⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1223 96),(R u100 Z2056 100),(R u121 Z3039 121)⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,(R u21 Z1449 21),(R u106 Z2361 106),(R u128 Z3311 128)⟩,⟨Z924,(R u96 Z1653 96),(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2839⟩,⟨⟨(R Z484 u42 42),Z4085,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1277 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨(R u15 Z733 15),Z1517,(R u15 Z2389 15),Z3384⟩,⟨Z954,(R u106 (R u100 Z1752 100) 106),Z2645,Z3697⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4008,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z520 12),Z4101,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1337 u122 122),(R Z2220 u108 108),(R u128 Z3200 128)⟩,⟨(R u12 Z790 12),Z1543,(R Z2430 u79 79),Z3503⟩,⟨Z985,(R u100 Z1800 100),(R u100 Z2692 100),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u37 Z1873 37),Z2773⟩,⟨⟨Z370,Z4032,Z370,Z370⟩,Z1192,(R u100 Z2042 100),(R u121 Z2941 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4142,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1393,Z2332,(R u128 (R u96 Z3297 96) 128)⟩,⟨Z897,(R u96 Z1635 96),Z2541,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1228 96),(R u57 Z2080 57),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z695 u142 142),Z4158,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u21 Z1462 21),(R u106 Z2368 106),Z3321⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),Z2607,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2854⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,Z1293,Z2181,Z3167⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1521 u32 32),Z2394,Z3412⟩,⟨Z959,(R u106 Z1756 106),(R u100 Z2676 100),Z3746⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4013,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2901⟩,⟨⟨(R u15 Z531 15),Z4126,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1341,(R u37 Z2278 37),Z3225⟩,⟨Z818,Z1553,Z2437,Z3519⟩,⟨Z992,Z1811,(R u37 (R u21 Z2710 21) 37),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1851 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4018,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4131,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1571,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u37 Z1885 37),Z2791⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R Z1206 u32 32),(R u100 Z2048 100),(R u121 Z3026 121)⟩,⟨⟨Z654,Z4147,Z654,Z654⟩,(R u96 Z1427 96),Z2345,(R u128 (R u96 Z3303 96) 128)⟩,⟨Z904,(R u128 (R u96 Z1645 96) 128),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u85 Z1073 85),(R u37 Z1910 37),Z2823⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨Z721,Z4163,Z721,Z721⟩,(R u85 Z1490 85),Z2379,Z3327⟩,⟨Z934,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u37 Z1959 37),Z2862⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1533,(R u15 Z2401 15),Z3449⟩,⟨Z970,(R Z1786 u36 36),Z2682,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u100 Z1860 100),Z2764⟩,⟨⟨(R Z296 u69 69),Z4025,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z567 12),Z4135,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1386,(R u101 Z2311 101),Z3252⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1580 96),Z2463,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3944,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1052 21),(R u101 Z1891 101),Z2798⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1217 96),Z2053,(R u121 Z3036 121)⟩,⟨⟨(R Z669 u69 69),Z4151,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1435,(R Z2354 u42 42),(R u128 (R u96 Z3308 96) 128)⟩,⟨Z921,(R u128 (R u96 Z1650 96) 128),Z2586,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R Z1931 u166 166),Z2832⟩,⟨⟨(R u12 Z470 12),Z4064,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u121 Z1268 121),(R u106 Z2161 106),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z728 15),Z4167,(R u15 Z728 15),(R u15 Z728 15)⟩,Z1506,(R u15 Z2386 15),Z3357⟩,⟨Z944,(R u106 (R u100 Z1749 100) 106),Z2642,Z3690⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4005,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4098,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1328,(R Z2217 u108 108),(R u128 Z3187 128)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u96 Z1539 96),Z2414,Z3496⟩,⟨Z980,(R u100 Z1797 100),(R u100 Z2687 100),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,(R (R u100 Z1868 100) u108 108),Z2768⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4029,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1182,Z2031,(R u121 Z2938 121)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4139,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1390,(R u101 Z2322 101),(R u128 Z3293 128)⟩,⟨Z883,(R u96 Z1588 96),Z2511,Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2804⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2061,(R u121 Z3040 121)⟩,⟨⟨Z684,Z4155,Z684,Z684⟩,(R u21 Z1452 21),(R u106 Z2362 106),Z3317⟩,⟨Z925,Z1659,(R Z2592 u122 122),Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u101 Z1935 101),Z2849⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,(R u121 Z1280 121),(R (R u106 Z2168 106) u122 122),Z3155⟩,⟨(R u15 Z734 15),Z1518,Z2390,Z3385⟩,⟨Z956,(R u106 (R u100 Z1753 100) 106),Z2646,Z3703⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4009,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1141 21),(R u37 Z1974 37),Z2888⟩,⟨⟨(R u12 Z521 12),Z4102,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1338 u122 122),(R Z2221 u108 108),Z3204⟩,⟨Z792,Z1544,(R Z2432 u79 79),Z3505⟩,⟨Z988,(R u100 Z1801 100),(R u100 Z2693 100),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u37 Z1875 37),Z2776⟩,⟨⟨(R Z375 u136 136),Z4033,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1195,(R u100 Z2043 100),(R u121 Z2942 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4143,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u96 Z1421 96),Z2333,(R u128 (R u96 Z3299 96) 128)⟩,⟨Z898,(R u128 (R u96 Z1636 96) 128),Z2548,Z3603⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),Z1905,Z2813⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R Z2086 u42 42),Z3105⟩,⟨⟨Z698,Z4159,Z698,Z698⟩,(R u85 Z1475 85),Z2370,Z3322⟩,⟨Z930,(R u37 (R u1 Z1678 1) 37),Z2610,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2855⟩,⟨⟨(R u106 Z503 106),Z4090,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1294,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3168⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1524 u32 32),(R u15 Z2395 15),Z3415⟩,⟨Z962,(R u106 Z1758 106),Z2677,Z3747⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4014,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1145 21),(R u101 Z1987 101),(R u128 Z2903 128)⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1353,(R u37 Z2281 37),Z3226⟩,⟨(R u96 Z819 96),(R u15 Z1565 15),Z2439,Z3521⟩,⟨Z995,Z1817,(R u37 (R u21 Z2716 21) 37),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

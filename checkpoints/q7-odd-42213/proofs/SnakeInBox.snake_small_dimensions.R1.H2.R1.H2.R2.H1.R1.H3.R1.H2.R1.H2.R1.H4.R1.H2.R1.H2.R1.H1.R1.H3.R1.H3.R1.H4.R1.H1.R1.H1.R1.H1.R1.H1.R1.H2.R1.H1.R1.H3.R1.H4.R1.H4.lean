import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2742546 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 3514795) (lf 141838207991812)) (node (lf 1543675923) (lf 6778626117) (lf 3359063) (lf 1543675923)) (node (lf 10805813401) (lf 1810581) (lf 10805813401) (lf 10805813401)) (node (lf 15906349229) (lf 132507057823949) (lf 15906349229) (lf 15906349229))) (node (node (lf 7231862348606289805445) (lf 68723839311901) (lf 3440925) (lf 7231862348606289805445)) (node (lf 10537312403) (lf 1695949) (lf 3375461) (lf 10537312403)) (node (lf 55528894308389) (lf 12839366271999406604316) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737416622097) (lf 131957436039342) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 92918464454791) (lf 139101174472861) (lf 3424565) (lf 92918464454791)) (node (lf 10268893331) (lf 15906611405) (lf 3441009) (lf 10268893331)) (node (lf 335911) (lf 192420978049102) (lf 335911) (lf 335911)) (node (lf 106114751766673) (lf 1711436586065690716) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 918828892453707908) (lf 1564847) (lf 3227973) (lf 918828892453707908)) (node (lf 1286173) (lf 7584096337) (lf 1245208) (lf 1286173)) (node (lf 8560118009301034107016) (lf 24025874530) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 103366442524820) (lf 17248821441) (lf 103366442524820) (lf 103366442524820)))) (node (node (node (lf 1089541) (lf 1548349) (lf 3522833) (lf 1089541)) (node (lf 15944596496403) (lf 15369609413) (lf 3178845) (lf 15944596496403)) (node (lf 10805780625) (lf 1835160) (lf 10805780625) (lf 10805780625)) (node (lf 3288719399) (lf 139104127590605) (lf 3288719399) (lf 3288719399))) (node (node (lf 11208302727) (lf 68723570745373) (lf 3309861) (lf 11208302727)) (node (lf 10537345173) (lf 1679437) (lf 3506533) (lf 10537345173)) (node (lf 10773348927599102173188) (lf 14832853149) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 62126769446957) (lf 1657386792527724592) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 92919001325701) (lf 139100905906333) (lf 3359031) (lf 92919001325701)) (node (lf 153933305790484) (lf 663631) (lf 3252619) (lf 153933305790484)) (node (lf 11678310534) (lf 15101206689) (lf 11678310534) (lf 11678310534)) (node (lf 132504104607913) (lf 1711436585126035516) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 13892722831) (lf 175926223028272) (lf 3408201) (lf 13892722831)) (node (lf 10478164998020038606860) (lf 132506252353743) (lf 1474612) (lf 10478164998020038606860)) (node (lf 1532079) (lf 132506789388457) (lf 1532079) (lf 1532079)) (node (lf 4228177943) (lf 141303419248833) (lf 4228177943) (lf 4228177943)))) (node (node (node (lf 2483134469) (lf 33539064504349) (lf 3293461) (lf 2483134469)) (node (lf 29139004497941) (lf 1630342) (lf 3318163) (lf 29139004497941)) (node (lf 15101075617) (lf 14765744282) (lf 15101075617) (lf 15101075617)) (node (lf 7449468967) (lf 1135039063399170220) (lf 7449468967) (lf 7449468967))) (node (node (lf 1677795335) (lf 103916399665309) (lf 3522857) (lf 1677795335)) (node (lf 12147990677) (lf 7315497029) (lf 3457383) (lf 12147990677)) (node (lf 99517145063557) (lf 123709890863261) (lf 99517145063557) (lf 99517145063557)) (node (lf 62126769446929) (lf 1007699) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 24740957888517) (lf 1564735) (lf 3277119) (lf 24740957888517)) (node (lf 1269787) (lf 14027448463) (lf 3375485) (lf 1269787)) (node (lf 1333088032240467976) (lf 59930162274341) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 417811) (lf 139104060407996) (lf 417811) (lf 417811))) (node (node (lf 10035389090457605750792) (lf 141300197728417) (lf 3539273) (lf 10035389090457605750792)) (node (lf 8117288054694580748428) (lf 123709085556881) (lf 1966192) (lf 8117288054694580748428)) (node (lf 4094042157) (lf 68727060930661) (lf 4094042157) (lf 4094042157)) (node (lf 106115288703145) (lf 3195139) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 9463472261) (lf 35738221977629) (lf 3473689) (lf 9463472261)) (node (lf 10182836931262867980292) (lf 22012362760) (lf 3473761) (lf 10182836931262867980292)) (node (lf 123708011454609) (lf 68725987057741) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226767) (lf 1648379043718479918) (lf 12819226767) (lf 12819226767))) (node (node (lf 1677860873) (lf 106115557138589) (lf 3309867) (lf 1677860873)) (node (lf 1677910023) (lf 15906513101) (lf 3309933) (lf 1677910023)) (node (lf 125906229436549) (lf 16980353181) (lf 125906229436549) (lf 125906229436549)) (node (lf 132504104607919) (lf 679987) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 95118293082253) (lf 12953575611) (lf 3473729) (lf 95118293082253)) (node (lf 12550627475) (lf 7583965263) (lf 3473789) (lf 12550627475)) (node (lf 128105521160357) (lf 129757943210148) (lf 128105521160357) (lf 128105521160357)) (node (lf 1387141674136125460) (lf 17249050849) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 3260747) (lf 7674638256168252850316)) (node (lf 87971266216078) (lf 1080987069898670224) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685025453) (lf 68726792233005) (lf 12685025453) (lf 12685025453)) (node (lf 105565532881064) (lf 3293443) (lf 105565532881064) (lf 105565532881064))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 3547567) (lf 1106053)) (node (lf 10403111059) (lf 5167947781) (lf 3408215) (lf 10403111059)) (node (lf 10805813393) (lf 14765555860) (lf 10805813393) (lf 10805813393)) (node (lf 15906218125) (lf 132507057823917) (lf 15906218125) (lf 15906218125))) (node (node (lf 1105927) (lf 33538661785629) (lf 3490077) (lf 1105927)) (node (lf 12147925139) (lf 1794253) (lf 3391845) (lf 12147925139)) (node (lf 55528894341157) (lf 12839492372788972978204) (lf 55528894341157) (lf 55528894341157)) (node (lf 62126769446959) (lf 1974385) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 92919001325703) (lf 103915996946589) (lf 3473717) (lf 92919001325703)) (node (lf 10268893319) (lf 15906480269) (lf 3457393) (lf 10268893319)) (node (lf 385063) (lf 1843297) (lf 385063) (lf 385063)) (node (lf 132504104607917) (lf 1711436586065690684) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1171471) (lf 1581121) (lf 3293509) (lf 1171471)) (node (lf 51129237020685) (lf 6510223377) (lf 98966515908636) (lf 51129237020685)) (node (lf 163831125229612) (lf 196819964149798) (lf 163831125229612) (lf 163831125229612)) (node (lf 101167217803412) (lf 141304224686305) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 1409359877) (lf 35738222026805) (lf 3178773) (lf 1409359877)) (node (lf 29138736029715) (lf 13758931077) (lf 3277149) (lf 29138736029715)) (node (lf 12953329817) (lf 1794139) (lf 12953329817) (lf 12953329817)) (node (lf 4228259887) (lf 139104127590573) (lf 4228259887) (lf 4228259887))) (node (node (lf 7305658333200028598407) (lf 106115557187765) (lf 3375401) (lf 7305658333200028598407)) (node (lf 10268876933) (lf 5436448837) (lf 3539301) (lf 10268876933)) (node (lf 10773348927599370608644) (lf 15101305037) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35737416572945) (lf 141303419314353) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 92919001391241) (lf 9298023808194401697948) (lf 3408183) (lf 92919001391241)) (node (lf 153933305790472) (lf 909391) (lf 3449251) (lf 153933305790472)) (node (lf 1384489) (lf 1153045214430625952) (lf 1384489) (lf 1384489)) (node (lf 132503030800529) (lf 140754468831452) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11745222791) (lf 175926223011888) (lf 3424585) (lf 11745222791)) (node (lf 10478164998020038557708) (lf 123709085573265) (lf 1572928) (lf 10478164998020038557708)) (node (lf 12483674284) (lf 16108036324) (lf 12483674284) (lf 12483674284)) (node (lf 170428463464486) (lf 1157563658807279808) (lf 170428463464486) (lf 170428463464486)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 3375385) (lf 2483200005)) (node (lf 29138736029701) (lf 22012362820) (lf 3375457) (lf 29138736029701)) (node (lf 88521223381137) (lf 1810525) (lf 88521223381137) (lf 88521223381137)) (node (lf 11879702695) (lf 1957999) (lf 11879702695) (lf 11879702695))) (node (node (lf 2751537159) (lf 139100906021045) (lf 3162411) (lf 2751537159)) (node (lf 12147925125) (lf 7315628109) (lf 3506535) (lf 12147925125)) (node (lf 125906229469349) (lf 139103322218653) (lf 125906229469349) (lf 125906229469349)) (node (lf 106114751783081) (lf 1007667) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 86321394720901) (lf 4362592315) (lf 3375425) (lf 86321394720901)) (node (lf 10537361555) (lf 16040714383) (lf 3391869) (lf 10537361555)) (node (lf 1333091880732508168) (lf 1603340847750594628) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1482805) (lf 1153060608667254972) (lf 1482805) (lf 1482805))) (node (node (lf 10035389090457605734408) (lf 7121298999747529801888) (lf 3162443) (lf 10035389090457605734408)) (node (lf 8117414157133615939732) (lf 132505178579089) (lf 2064508) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 68727060930637) (lf 7315267629) (lf 7315267629)) (node (lf 106115288703129) (lf 3227907) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 13221568645) (lf 68723839311925) (lf 3490073) (lf 13221568645)) (node (lf 86321931657363) (lf 647245) (lf 3490145) (lf 86321931657363)) (node (lf 1351717) (lf 53332555702301) (lf 1351717) (lf 1351717)) (node (lf 16040452239) (lf 16175194319) (lf 16040452239) (lf 16040452239))) (node (node (lf 2751602697) (lf 139101174472885) (lf 3391789) (lf 2751602697)) (node (lf 204823) (lf 14027432077) (lf 3211631) (lf 204823)) (node (lf 1368103) (lf 139103053652125) (lf 1368103) (lf 1368103)) (node (lf 132503030849681) (lf 8389615707) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 112710479126669) (lf 12953575599) (lf 3506497) (lf 112710479126669)) (node (lf 14698111123) (lf 6510223437) (lf 3539325) (lf 14698111123)) (node (lf 6789194545579406164104) (lf 127558718357668) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 17249050817) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 7674638256168252850312) (lf 9445602264933327044768) (lf 3293515) (lf 7674638256168252850312)) (node (lf 104464343318678) (lf 1080987069898653840) (lf 104464343318678) (lf 104464343318678)) (node (lf 15906250925) (lf 13429734148748914294828) (lf 15906250925) (lf 15906250925)) (node (lf 105565532782744) (lf 3326211) (lf 105565532782744) (lf 105565532782744))))) (node (node (node (node (lf 1204359) (lf 12819325083) (lf 3211529) (lf 1204359)) (node (lf 84672462880915) (lf 6778560517) (lf 3473751) (lf 84672462880915)) (node (lf 12953329821) (lf 22951903254) (lf 12953329821) (lf 12953329821)) (node (lf 8707709976289488437388) (lf 139104396091597) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 2617319431) (lf 68723570810925) (lf 3178789) (lf 2617319431)) (node (lf 86321931657349) (lf 1794255) (lf 3424613) (lf 86321931657349)) (node (lf 10773132750418941878276) (lf 15101305051) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 35737416605737) (lf 1657386792662171728) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 84122371432581) (lf 139100905971885) (lf 3506485) (lf 84122371432581)) (node (lf 83573018345606) (lf 8707854109071898083468) (lf 3482023) (lf 83573018345606)) (node (lf 319495) (lf 193520556802128) (lf 319495) (lf 319495)) (node (lf 132503030833297) (lf 1711436586065559612) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 9731956871) (lf 1441187619047702576) (lf 3342661) (lf 9731956871)) (node (lf 10478020865789331144716) (lf 7583965201) (lf 1277980) (lf 10478020865789331144716)) (node (lf 1433773) (lf 24025776166) (lf 1433773) (lf 1433773)) (node (lf 103366241058964) (lf 141304224686273) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 2483101701) (lf 35738222026781) (lf 3227925) (lf 2483101701)) (node (lf 29139004465171) (lf 15369543813) (lf 3211615) (lf 29139004465171)) (node (lf 12953329809) (lf 761947) (lf 12953329809) (lf 12953329809)) (node (lf 7449485359) (lf 130307497500845) (lf 7449485359) (lf 7449485359))) (node (node (lf 1122313) (lf 106115557187741) (lf 3424553) (lf 1122313)) (node (lf 12147957909) (lf 7315529805) (lf 3359079) (lf 12147957909)) (node (lf 95119098552453) (lf 16980386013) (lf 95119098552453) (lf 95119098552453)) (node (lf 62126769446953) (lf 9445818463007429755056) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1155085) (lf 9298010295745849426076) (lf 3506487) (lf 1155085)) (node (lf 153933305774088) (lf 14027448519) (lf 3187075) (lf 153933305774088)) (node (lf 26940786663461) (lf 827491) (lf 26940786663461) (lf 26940786663461)) (node (lf 434227) (lf 140754468831420) (lf 434227) (lf 434227))) (node (node (lf 13892706439) (lf 106115691421881) (lf 3457353) (lf 13892706439)) (node (lf 103914386186381) (lf 132505178595473) (lf 1835104) (lf 103914386186381)) (node (lf 1417261) (lf 16108036264) (lf 1417261) (lf 1417261)) (node (lf 170428463464470) (lf 3162371) (lf 170428463464470) (lf 170428463464470)))) (node (node (node (lf 4630683653) (lf 68723570860061) (lf 3408153) (lf 4630683653)) (node (lf 29139004465157) (lf 180325276221448) (lf 3408225) (lf 29139004465157)) (node (lf 106113677893785) (lf 53332555816989) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819243183) (lf 7584211023) (lf 12819243183) (lf 12819243183))) (node (node (lf 1677795333) (lf 139100906021021) (lf 3244331) (lf 1677795333)) (node (lf 1237015) (lf 100344827939109294114897932) (lf 3539303) (lf 1237015)) (node (lf 125905424130181) (lf 16980353229) (lf 125905424130181) (lf 125905424130181)) (node (lf 97318524493969) (lf 811091) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 95117487743109) (lf 4362592303) (lf 3408193) (lf 95117487743109)) (node (lf 12550643867) (lf 1071971074416623758) (lf 3416479) (lf 12550643867)) (node (lf 1333091880732491784) (lf 1603340847750594596) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 11363464594523139899412) (lf 17181819070) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 6493974569610265067656) (lf 9445602264933595545776) (lf 3195211) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 132506252353681) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7315234853) (lf 68727060930605) (lf 7315234853) (lf 7315234853)) (node (lf 101716973658265) (lf 3252619) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 11074117765) (lf 35738221912093) (lf 3522841) (lf 11074117765)) (node (lf 10268876947) (lf 745549) (lf 3514795) (lf 10268876947)) (node (lf 29140078370853) (lf 68725987057693) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450033) (lf 16175194287) (lf 1450033) (lf 1450033))) (node (node (lf 79790579942186610048679940) (lf 106115557073053) (lf 3375413) (lf 79790579942186610048679940)) (node (lf 188435) (lf 15906480325) (lf 3285391) (lf 188435)) (node (lf 3154452519) (lf 794715) (lf 3154452519) (lf 3154452519)) (node (lf 106114751766697) (lf 8389615675) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 112711552868493) (lf 1581247) (lf 3522881) (lf 112711552868493)) (node (lf 14698373275) (lf 5436448785) (lf 3383707) (lf 14698373275)) (node (lf 8560118009301034123428) (lf 129757741613220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11363464594523139899412) (lf 17248952545) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 7674638256168252833928) (lf 9445602263833815416992) (lf 3342667) (lf 7674638256168252833928)) (node (lf 104464343318670) (lf 745555) (lf 104464343318670) (lf 104464343318670)) (node (lf 15906218149) (lf 13429788191944442740780) (lf 15906218149) (lf 15906218149)) (node (lf 4228358203) (lf 3350935) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 9798992004) (lf 104466222637210) (lf 3457297) (lf 9798992004)) (node (lf 1220629) (lf 1459221259950268420) (lf 3490135) (lf 1220629)) (node (lf 15100813469) (lf 1843353) (lf 15100813469) (lf 15100813469)) (node (lf 1433647) (lf 139104396091565) (lf 1433647) (lf 1433647))) (node (node (lf 2617434119) (lf 68723570810909) (lf 3227941) (lf 2617434119)) (node (lf 99516339658901) (lf 14631420108) (lf 3457381) (lf 99516339658901)) (node (lf 10773348923201055662084) (lf 16980353243) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 35737416605713) (lf 1657386792661942320) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 92918464454789) (lf 139100905971869) (lf 3522869) (lf 92918464454789)) (node (lf 1253401) (lf 1695823) (lf 3539313) (lf 1253401)) (node (lf 11678318759) (lf 17248821457) (lf 11678318759) (lf 11678318759)) (node (lf 106114751733905) (lf 14020088513050138345532) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11745239183) (lf 175926223028284) (lf 3375433) (lf 11745239183)) (node (lf 10478164998020038606868) (lf 62128917192721) (lf 1376296) (lf 10478164998020038606868)) (node (lf 1532077) (lf 24025874470) (lf 1532077) (lf 1532077)) (node (lf 846777897163456660) (lf 141304224555201) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 4630585349) (lf 68723839311931) (lf 3277077) (lf 4630585349)) (node (lf 15944596496389) (lf 125358017388676) (lf 3293535) (lf 15944596496389)) (node (lf 15100813457) (lf 745555) (lf 15100813457) (lf 15100813457)) (node (lf 4228243495) (lf 1080994217999302828) (lf 4228243495) (lf 4228243495))) (node (node (lf 1140924423) (lf 139101174472891) (lf 3506473) (lf 1140924423)) (node (lf 10537312389) (lf 6241755205) (lf 3408231) (lf 10537312389)) (node (lf 125905692598437) (lf 15101304989) (lf 125905692598437) (lf 125905692598437)) (node (lf 62125695639569) (lf 1007715) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 42333143965709) (lf 9298023808193998979228) (lf 3522871) (lf 42333143965709)) (node (lf 6789122479188201341064) (lf 16040730831) (lf 3219847) (lf 6789122479188201341064)) (node (lf 1333091880732508196) (lf 1876069) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 483379) (lf 140754468700348) (lf 483379) (lf 483379))) (node (node (lf 13892968591) (lf 106115557171361) (lf 3490121) (lf 13892968591)) (node (lf 6936696433977169445004) (lf 132506252353741) (lf 1867876) (lf 6936696433977169445004)) (node (lf 3288703013) (lf 1941613) (lf 3288703013) (lf 3288703013)) (node (lf 170427658059798) (lf 3187075) (lf 170427658059798) (lf 170427658059798)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 3424537) (lf 4630814725)) (node (lf 10182728842672787832836) (lf 22012264456) (lf 3440993) (lf 10182728842672787832836)) (node (lf 123705863938193) (lf 68725718605853) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040468655) (lf 7584210991) (lf 16040468655) (lf 16040468655))) (node (node (lf 2751537157) (lf 106115557138605) (lf 3260715) (lf 2751537157)) (node (lf 1677910035) (lf 14027432133) (lf 3178861) (lf 1677910035)) (node (lf 125906229502117) (lf 14832738461) (lf 125906229502117) (lf 125906229502117)) (node (lf 106114751783057) (lf 811059) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 112709673787525) (lf 1432179870104240174) (lf 3440961) (lf 112709673787525)) (node (lf 14698127515) (lf 1712209) (lf 3441021) (lf 14698127515)) (node (lf 128104984289445) (lf 129757943210180) (lf 128104984289445) (lf 128104984289445)) (node (lf 1387141674136125476) (lf 17249050865) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 7674566190327676371080) (lf 9445602264933595545760) (lf 3244363) (lf 7674566190327676371080)) (node (lf 10403111055) (lf 1080987069898670284) (lf 10403111055) (lf 10403111055)) (node (lf 90673421238059478307602444) (lf 68726792429645) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 106115288604825) (lf 3260675) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13221601413) (lf 68723839311917) (lf 3391773) (lf 13221601413)) (node (lf 99516339626131) (lf 181425459019852) (lf 3539297) (lf 99516339626131)) (node (lf 29139809902597) (lf 68725718491165) (lf 29139809902597) (lf 29139809902597)) (node (lf 35737416622121) (lf 16040714415) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 84122371432583) (lf 139101174472877) (lf 3391797) (lf 84122371432583)) (node (lf 188423) (lf 13758931085) (lf 3375473) (lf 188423)) (node (lf 2751782919) (lf 794703) (lf 2751782919) (lf 2751782919)) (node (lf 97318390276241) (lf 2072701) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 918828891648401540) (lf 1564859) (lf 3547567) (lf 918828891648401540)) (node (lf 981886983818403986) (lf 62128917192781) (lf 1179664) (lf 981886983818403986)) (node (lf 8560118005452542083208) (lf 1062977070777794724) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1387141674136010772) (lf 17248952513) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1204243) (lf 1613893) (lf 3391821) (lf 1204243)) (node (lf 104464343285902) (lf 679955) (lf 104464343285902) (lf 104464343285902)) (node (lf 12684992653) (lf 139104396091621) (lf 12684992653) (lf 12684992653)) (node (lf 4228341787) (lf 3416479) (lf 4228341787) (lf 4228341787))))))
set_option maxRecDepth 65536 in
private def p2742546 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8641e8833909c9 0x132c24b44f58412 0x96c0b544f7882e 0x1354251425984b2) (w 0x128e0f981e084b7 0x1122240c4dd0901 0x1354269444989ba 0x104a27dc49509f3)) (q (w 0x2440ec44fd8902 0xd8227fc3b90432 0x135420f4501869a 0xf3a282c4950a07) (w 0x444275450787b6 0x132c210450989da 0x88c0ea80eb0882 0x75626a845481d7))) (q (q (w 0x7dc273441f883e 0x8ec28341f789d6 0x7d60fa84e68843 0x13aa220c4cb0881) (w 0x1436279850b87b6 0x121625884c50909 0x116c24dc49d0935 0x143e0ea843e8963)) (q (w 0xf3a0fac1f509d1 0x1124229451187b2 0x138e05684e28a27 0x3e228ac1bd02d5) (w 0x137425f45178202 0x2b42744519895a 0x100620084228a37 0xa7c21c849108f5)))) (q (q (q (w 0x97413d442382c6 0x97407f451d8216 0x148612383ce8a3f 0x10fa271c0a909c5) (w 0x1274222452389aa 0x149e287826a8a4b 0x58a294c4dd0959 0xcb428844398872)) (q (w 0x148619985208a23 0x99a28fc1110a3d 0x110426b45138a26 0x14ae26584d68883) (w 0x762220c4410789 0x754269452d8a1e 0x9aa297c26703ab 0x11040eb45318a5a))) (q (q (w 0x14d6265846a8a67 0x5aa29bc299092e 0x132c2164539848a 0x8ce1198538885b) (w 0x14e61a284fb0789 0xd5229dc1cd03ad 0x7340f5453d875e 0x8d4124816a8a7f)) (q (w 0x9261fe83fa846b 0x11341fdc49d090d 0x121e090814e87fb 0xf122a0c4fb0689) (w 0x143c133452f8a5e 0xd122a2c1d90a87 0xff40f7454785c2 0x152e1ba83c28a93))))) (q (q (q (q (w 0x10bc237c49d08dd 0x1072217c1530532 0xfcc000441d8806 0x100c21843f387ea) (w 0x10c6201844e87eb 0x111a227c2e10531 0x10d40b144478806 0x15361d78352886b)) (q (w 0x5aa23bc477053d 0x8c40b5422b8456 0x7541e442318486 0x90e26284c283ab) (w 0x130e1a283a90932 0x105206bc0d70621 0x11a22a7c43f09aa 0x6b4243455184b6))) (q (q (w 0xea420184c68aa7 0x1314236440388ba 0x3d2263c41908db 0xfb4000455580a6) (w 0x152418243ed87de 0x105e265841687df 0xd6a2a4c0350199 0xee41824557851a)) (q (w 0x54609081508ab3 0x3ca289c5130a7d 0xecc1e2455b81a6 0xffc21f84d303b2) (w 0x10fe10d851287ff 0x134e20d852503b1 0x1e2263c4c70195 0x34c0424513838a)))) (q (q (q (w 0x14962588344810b 0x10aa2aec04500ed 0x12c03d442b89ba 0x150e2a181d689bb) (w 0x15722afc3710781 0x6ac135456180a6 0x8ae11b822a8ac7 0x93a26ec1cb09b9)) (q (w 0x9aa0b3c24b02ce 0xedc1aa424b8442 0xc141da8360849f 0x9dc0db822a8acb) (w 0x70412c41b784f6 0xa620e0c27704fa 0x19c03d456785ca 0x15ae02c80f48ad3))) (q (q (w 0x5aa295c52b0949 0xd92116c22d047a 0x132c260423d876a 0x15be0dc827a8adb) (w 0xf32252c4cb0949 0x10ac25644cb86de 0x12b61b883c28857 0x782253c4c5094d)) (q (w 0x15b42354571815a 0x8f611e830488d7 0x3ca2b6c0d5040d 0xdfc1e6457381aa) (w 0x92612480008aeb 0x11722bbc13903c5 0xd341b2445d88be 0x44412c827a8af3)))))) (q (q (q (q (q (w 0x8fc117816a84f7 0x5940b4824c8af7 0x8dc0e1827c82cb 0x936089856082d3) (w 0x21fcc3f90001 0xfdc00043f187e2 0xfde21981628003 0x5da0b1c43702c5)) (q (w 0x11cc14f41778876 0x10de23a829e8867 0xa7a21dc479053d 0x11f414f447388f6) (w 0xad623f82b4853f 0xad20bbc4d502ed 0x131420342b589aa 0x106e24e841a880f))) (q (q (w 0xfda204c45f0811 0x133421943f7899a 0xfc626783f08867 0x103221bc4cf086d) (w 0x1324213440d8992 0x117e2648460884f 0x58a000c4bd0001 0x12f421d4163897a)) (q (w 0x104624884108877 0x123a230c49108c5 0x12441fc44638922 0x11ce248847287f3) (w 0x111c252824f03ad 0xdc41e184db09ae 0x6041e7424f8242 0xad223cc38f08eb)))) (q (q (q (w 0xc7c140804f05ba 0x11e41e5404f86ee 0x110c2538354856b 0x48412781d7075e) (w 0x149c0eb42dd86e2 0x93c1d982dc863f 0xd541d783c0849f 0xe3a16ec25b09f2)) (q (w 0x9aa0bec2c102fa 0x12e41be4479835a 0x7440f6437d88e6 0x11f603280fe88f7) (w 0x182000c001081d 0x5041b242bf857e 0x11fe16083ce881f 0xf3c1608327054d))) (q (q (w 0x2241fc42c1879a 0x124609f81ee891f 0xd1224ec25d04f1 0x58c22844b985be) (w 0xf120b1c1fd04ae 0x85610a81fd877a 0x127212bc3db0799 0x62c0f5445187be)) (q (w 0x12f60b883c8893b 0x2620fec20f03f9 0x41422840018002 0x13162a683c28133) (w 0xf3225ec1730979 0x133612284c9870e 0x133e03482ed00f1 0x10e226ac3d7079d))))) (q (q (q (q (w 0x1332293c19f034a 0x884272456187ae 0x14de29b83448afb 0x54a2bfc49b0689) (w 0xebc1e345818856 0x5cc0b7817106aa 0xa9a0b8c4f904b6 0x10c425a4173866a)) (q (w 0xc74110852e878f 0x5042c083648a5f 0xdc41d44581869a 0xb3616682f68b07) (w 0x70e0e181b902d5 0x7b2266c4cd04b1 0x9aa2c2c4530892 0x75610f837503aa))) (q (q (w 0x3d2265c2090995 0xcd41e5458780b6 0x19403a4335870a 0x162601880ca870b) (w 0x162e140837706a5 0x1e22c6c4bb0731 0xf0a2c7c07b0032 0x6403045918436)) (q (w 0xf2a00cc07900f6 0xb9c1d4406186fe 0xd861ca83608b27 0x16560b4825904ed) (w 0x1472295c52b0791 0x15041e4459787be 0x166602c807c8a83 0xd622cdc51906cd)))) (q (q (q (w 0x141a09bc383026e 0xd921acc2410672 0x14a42b24383890a 0xd341aa45658902) (w 0x151c27d83c88b3b 0x9aa27dc31906e6 0xc1225ec21f097a 0x244064459f8176)) (q (w 0xe761ce83d48b43 0x168e1ea819b01fd 0xf5217ac2f50695 0x9041e9439b8736) (w 0x169619c83d08483 0x169e1c5823f0799 0x13f618284fd0191 0xe3a2d4c58504cd))) (q (q (w 0x7340ec42bd857a 0x94403180fe8b57 0xe460c1839080c7 0x152a167c2cf07a9) (w 0x14d422b454b843e 0xbcc02d807c8b5b 0xdfc1eb83ca8b5f 0x16ce1ec83ca8b63)) (q (w 0x15b22dac21b04cd 0x16de0b5823104be 0x14522dcc1c50376 0xc3414f45158366) (w 0x81406f42b38566 0x816100816a81bf 0x16ee1e783cb0302 0xf0c00982490565))))))) (q (q (q (q (q (q (w 0xace0eb83c503b2 0x49a06fc0df01f1 0xfe421380bf0922 0xf222dec439086a) (w 0xb4c1d0417582ea 0x5d40eb419b8336 0x5d627c8523044a 0xf52169c109019d)) (q (w 0xb841d345bf8726 0x170e18e83448b83 0x15ba2e2c2e30689 0x16540b4822b04b2) (w 0xb0c0c1838e82d3 0x16560da85688adf 0x169a1c8c2c30721 0xf7c0b445a787b6))) (q (q (w 0x13361ef84cc82d3 0xbe20eac1a903a9 0x123a17cc2fb0542 0xce41e742fb811e) (w 0x15bc07a448f848e 0x171e1a6840e8adf 0xc1217ac3dd05e9 0x150205bc2ff016e)) (q (w 0xd022e4c2e106e2 0x7ba2e5c437091a 0x4aa0e8c0bd03a2 0x304003412b884a) (w 0x14f425645cd8186 0x14ae295859c8b9f 0xcc617783310695 0x6260c48191074d)))) (q (q (q (w 0x8121d3c58504c9 0x3c4079819902fe 0x122a078c0fb0a2e 0xfe421c41998876) (w 0x49c1fc8428840b 0x9ac12985268877 0x4840ed448b84ce 0x60c0c080f483b7)) (q (w 0x10cc24483208307 0x764009843a8643 0x5ec13c443383ae 0xb241d2417b8302) (w 0xcfc19e84768303 0x73405d81ec8877 0x145e10984228913 0x108a293c1410a7d))) (q (q (w 0x2a4067458586ea 0x7bc1dc859e8ba3 0x14c14680208ba7 0x175e146835c8bab) (w 0x10d211ec0bf0479 0x108a092c125084e 0x154414945d9872e 0x4840eb435386a6)) (q (w 0x10d409f83f28aa3 0xeec18683c0827f 0x2ec01285d28bb7 0x174e1288266804b) (w 0xd8a2eec3e107a9 0x2fc1f94363875e 0x178612984348bbf 0x102e1f6840b012d))))) (q (q (q (q (w 0x75a11ec1450479 0x111c132853f029a 0xea20a6c45d0862 0x19401542658362) (w 0x14fe05e83048057 0x11ea2f1c14106cd 0x6b41d4447b817a 0x179612a84388753)) (q (w 0xf441618183071d 0x17a607a84d50bcf 0x17a22f3c5e701e9 0x29c08085e9848e) (w 0x17ae11b8258814f 0x9dc13e81bd04b1 0xa6c14e834084fb 0xa76130839c8537))) (q (q (w 0x17be0f085ed8466 0x3fa2f8c26102d5 0x1b6061806d01be 0x75a06fc21b0791) (w 0x85c21c45f38766 0x17cc1e2420b8416 0x17be1eb85ee8be7 0x97c1ea819b01fd)) (q (w 0x9842d145f582d6 0x13522fac5f50b47 0x1d22f6c3d70bda 0x3540b545f780ce) (w 0x8d407a80f300b2 0x1096212812681e7 0x3c22fcc11b06a9 0x15cc0b540f181a6)))) (q (q (q (w 0x30407845fb846a 0x8bc28a827a81e3 0xba41a5422f847e 0x1216242830485d3) (w 0xa9a28ac03909bd 0x12fa175c2eb05e2 0xe0c2cf42f18aca 0x17f605d80c88707)) (q (w 0xad41e582b90695 0xa400342b587b2 0x15362a6855e8053 0x9a21b9c3730b09) (w 0x11b414c455f8346 0x129625285f888db 0x12c61a284b104d5 0x58a0a4c1930291))) (q (q (w 0x12240f78163831e 0x64e1738344831f 0x5aa0b1c22502c5 0x812173c1bf036a) (w 0x164a102c25304aa 0x94c2f245858362 0x3600681de8b27 0x8be088822f04f9)) (q (w 0x128413ec5290b8d 0xd561a6812106aa 0x5aa250c03b089d 0x97c0b5406b80d6) (w 0x6ee0dd85688bcb 0xf3a2f8c25f0be1 0xcce19985f9846a 0x75a2ecc3950bb1)))))) (q (q (q (q (q (w 0x2942aa45ff823a 0x155601f8006814b 0xbd215fc01f057d 0x1403642f5821e) (w 0x91c05881e0800b 0x16152800480db 0x8ba04dc09b01e1 0xe406640f187ce)) (q (w 0xa961cf82a6845f 0xd92300c29d0bf1 0x11fc1e64365878e 0xe0c1db83ee878f) (w 0x9406543838176 0x115c2248481082e 0x13dc064402588a6 0x90619c8240879b))) (q (q (w 0x3d223ac4750795 0x3fa23fc053015e 0xc9c0b944f780d2 0x6560ca816a82e7) (w 0xe4172846d0831 0x87421c422f845e 0x88c21c4327841a 0xadc14742118422)) (q (w 0x286050855a8447 0x85c0ef816f04d5 0xa3e04884e4842f 0x35a15bc289054d) (w 0x4742de44198672 0x1da236c1cd0242 0x3ca00dc01f0036 0xc6c211401f8206)))) (q (q (q (w 0x156e18384ec81e7 0x124203bc06500ed 0x2541fc4491817e 0x16aa108c211011a) (w 0x3222a7c0c90a9e 0x2ec04884d389a6 0x97c1cd45bd839a 0x17b414e817302d6)) (q (w 0x132c2a8425f8ac2 0x542265c1cd06aa 0xa620a8c5790856 0xed41b2442b898e) (w 0xee41b2c3ef03de 0x2b425143838706 0xfbe2bd83ce815b 0x153a251c25d0735))) (q (q (w 0xa4416a44c78176 0xb5605d83828523 0x9442df43838282 0x111c26545bf8aca) (w 0xa742f244cb896a 0xb6c21b45e58736 0x1816193848a8c07 0xb6c303c31b0689)) (q (w 0x9540cf82688c13 0x5fc00c419f8c0a 0x5ec1c7401980f2 0x22604483f280f3) (w 0x9ac13381a90b25 0x5fe16f860682f7 0xe3e19c80b10bd1 0x179a0ccc1990645))))) (q (q (q (q (w 0xe5428043238672 0x8740d2826a8bcf 0x157e12a855e834b 0x11cc2f4c17b064e) (w 0x177e05e85de8c0b 0x15e421b81910b19 0xc9c0bd41918a02 0xa4c0078286886f)) (q (w 0xbfc29f45018532 0x3c01e840507e2 0x3e11e82930532 0xf6239820b02f5) (w 0x16820bfc17f0c09 0xf5c300420b8176 0xc9e17d8326880b 0x10da00ac015052d))) (q (q (w 0xd9a21bc0c905f6 0x7a6294856503d2 0xfc41418035052d 0xb2c1a085cb091a) (w 0x8f42cf856505fa 0x120405b85290176 0xbec2a483f8847b 0x20420542838872)) (q (w 0xb2e09c85d68103 0xd06277835509d1 0x139a1aac3e509d5 0x62c10843418682) (w 0x149c24381db0aa2 0x10c41fa84470066 0x90425a815109ca 0x13ac2e38141039a)))) (q (q (q (w 0x54627784e709d2 0x542120c4cb0b8d 0x546285834106de 0x76e0ed82110aa1) (w 0x13bc273824109d1 0xfd42a984f08423 0x171c0a084b507ae 0x84427784e709d2)) (q (w 0xc1c270415182a2 0x90612f81508423 0xfe2056c23b0159 0x1174218819f03a2) (w 0x160425a80370066 0x13ac0d681410b8e 0x13c427384ef015a 0x1382019c48f09ca))) (q (q (w 0x139c01980ad8706 0xf5c019c1510482 0xa4c1a883a882a3 0xfd423784bf029e) (w 0x171c25a84b30a52 0x13c417081ad0282 0x142c27684ef09ce 0x1812019c1510066)) (q (w 0x104c21b415188b6 0xc1c05641d188a6 0xce01984e7015b 0x864135850f0aa1) (w 0x4fe09e813e8483 0xdea120c1ad0481 0xc742e4425f8562 0xe1c11f83d28683)))))))) (q (q (q (q (q (q (q (w 0x35e19480d6847f 0x3221a8c2270b79 0xb52005c0cb0016 0x164c1d34145828a) (w 0xdee11285fe86cf 0xdca1c3c1390aad 0xc7410a83c50776 0xea62cd85c0874f)) (q (w 0x162c182830f0321 0xb2412d84810a52 0x32c21584150826 0x89428b42c9869a) (w 0x120427f8304861f 0x32420a84130a46 0xf5c2ba43d38122 0xf441c4856e87f3))) (q (q (w 0x170a19dc33b09aa 0x6341d2440b85c2 0x121e13e843c831b 0xd2a247c1b104d5) (w 0x16a2088c3e10222 0x3ba265c1cd0436 0xec418240ef80b2 0xfc604583f089ff)) (q (w 0x623d84890001 0x142e29184f90be5 0xd12287c3af0789 0x1d228bc2db0632) (w 0x53a168c07d05a2 0x86c2a14527835a 0xb8c29285628a7f 0xd960a083648a4b)))) (q (q (q (w 0xf022a1c1a70b25 0xecc25643c189fe 0x1526109813e895b 0x8a611483750791) (w 0xa1a04dc1010135 0x12b40ee42878556 0x12ac253844709b2 0x15420eec3710b3a)) (q (w 0x12a2155c1cd090e 0x38427144878936 0xf361e683448953 0x12ae01a803107e5) (w 0xfba19ac3d70669 0xe421543ef87ca 0x96c27c84c4895b 0xfc604983f0898b))) (q (q (w 0x5e610081790329 0x1a0cac2b706ad 0x108a100c09d0156 0x99c1e4818b055a) (w 0x62e25e81fd04d6 0xa9a0fec2850525 0x128a142c3250656 0x44c05242ad87be)) (q (w 0xc961eb84c8814b 0xf12057c0af0ba9 0x53a251c3bb061a 0x8d42d2414f893a) (w 0xa641438296846b 0x82408d852a850f 0xa5e1b881e103c6 0x73e10781cf0b51))))) (q (q (q (q (w 0x7b2012c0bb0049 0x7b622484810ab2 0xd02107c2e50855 0xc7425843418442) (w 0x1214207449d8442 0xee61b283b70772 0xd12242c0590a25 0x62e18e82210316)) (q (w 0xd5c1ae813506d9 0xfde12a83f68963 0x177c12482ff0609 0xaec00282f6897b) (w 0x19401f807b00ea 0x10c41fa814e800b 0x8ac274414f827a 0x132611d84e88457))) (q (q (w 0x25c23d82550bc1 0x49c21484270822 0x5f40f341278026 0x5f611d82570842) (w 0x6e40e1822d0ae5 0x28400341b9820a 0x13e42e740a188fe 0x15320f3c37104b6)) (q (w 0x8ee1b8825b09f2 0x762208c5930b51 0x111424481ef02c6 0x58e0e680bb089a) (w 0x73a0f7c21b0b55 0x7340a641cf84a6 0x53c24881da829b 0x4840e68431088e)))) (q (q (q (w 0x53e11285488243 0x6de0e085eb036d 0x10c40a684910409 0x14f42c841c1839a) (w 0x19c13080fc83b7 0x16dc11880ee840b 0x27e04f80d3040a 0x115420a8589086d)) (q (w 0x109e25284d681df 0x174a058c0b109d1 0x136c0ed447b88ba 0x75c2218447094e) (w 0x50429341d78436 0xfde12983f683b7 0x26211cc23909d1 0xa5c27441c38386))) (q (q (w 0x3f40bc8074852f 0x99c0f6845282f3 0x14bc1d985448887 0xf9411f43b38432) (w 0x7ce0f984e8847f 0x13a20f1c1e309d1 0x7942744237846e 0x28e05184e883cb)) (q (w 0x13a2059c0b309d1 0x4c427441f183e2 0x4ce09984e88263 0x7e209cc13909d1) (w 0x74c0b341f983a6 0x91e12384e882cf 0x13a2122c24509d1 0x8cc27442318462)))))) (q (q (q (q (q (w 0x11fe2bb84e88467 0x13a20b2c1d302c9 0x108427441d38ac2 0x122629084e88843) (w 0x13a20b4c16909d1 0x16e427444a5899a 0x13362f684e8894f 0x13a2271c5ef09d1)) (q (w 0x29c27445138b6e 0x1b603684e8814f 0x13a21c7c38f09d1 0xe1c27442cb8596) (w 0x14862b884e8870f 0x13a209bc13709d1 0x5f427441e183c2 0x6de0db84e882fb))) (q (q (w 0x1f204fc09f09d1 0x47c0a744e985e6 0xca419b82a6829f 0x8c42b585128653) (w 0x1c403182688a4f 0xc42af843680c7 0x127c22e841d0196 0x3a038c0bb0a8e)) (q (w 0xed420782b10b0a 0xb8430283050526 0xcf4294848109e2 0x117424984ed067e) (w 0x90c24b8535093e 0x1c417083450932 0x3e276831309e2 0x103a038c1070661)))) (q (q (q (w 0x7ae29481eb076e 0x8ec10a80170249 0x4961b884f905ba 0x3ca10ac3f70849) (w 0x141407340f3862a 0x39400881de81cf 0xe6a008c5030a46 0x14c267423b87ba)) (q (w 0xcdc2c342dd894e 0x6260c483628663 0xe7219bc2db0525 0x8fc1f783e704b2) (w 0xbc41d2423f865a 0xd2c1ea82d70726 0x2ec278826f04da 0x13841c184e701e2))) (q (q (w 0xcb41e783cb06de 0x3c6183823f07ce 0x8fe278832d0999 0x115c11ec5350479) (w 0xad2136c34308a6 0x9b424784df021e 0x138411f83a3065a 0x3c427585110412)) (q (w 0x41c15a423f860e 0xf8c14e426d865a 0x9b41f1826f8bf2 0x138405d83d309ca) (w 0x13ac11f832d060e 0x8642a2423f81e2 0x864296426d839a 0xc4c07542b5839a))))) (q (q (q (q (w 0x12f4028816f0b62 0x10ec14f842309e2 0x111424d860902fe 0x73419f833d03b2) (w 0x9ac136825304aa 0x1462408219056a 0x182419f833d0845 0x14421e8493042e)) (q (w 0x9b412a8253056a 0x16084800480a3 0x13c40ce81b109be 0x8c043805081d7) (w 0x146c055809d000e 0xc1c27680a909ca 0xa9c18581908047 0xe8c1eb839b066a))) (q (q (w 0x182419f826b01d6 0x148c294849b08aa 0x764128843d088a 0x13b401184ef0a8a) (w 0x1c04381cd060e 0x139410c80ab013a 0xc0a011c51b0152 0x165403a80530446)) (q (w 0x19c019804b036a 0xc0a00fc339003e 0x8c19c801f051a 0xd7200fc1090b9a) (w 0x1574019801d06fe 0x1a417684dd0036 0x4241838173001e 0x15415f8302801f)))) (q (q (q (w 0xdfc1d583568037 0x72c0198061051a 0xbcc18882a680a3 0x1d403e84cf01ee) (w 0x1732028c0510036 0x80c0bc401b8036 0xb9c0df82bd07a2 0x1d4181828d0066)) (q (w 0x186022810900d2 0xbdc2ae80f70621 0x424181828b054e 0x3c028801b00c2) (w 0x114183801f09ca 0x173405a80230212 0x6e0258032801f 0x13da00fc2e504c9))) (q (q (w 0x58427340238212 0x14609984e68067 0x6ec25385990a25 0x1c2e6847c80c3) (w 0x4ce0f981e081d7 0xe9a0b0c1f30a39 0x5be18e83c9067e 0x8ac0b0819707a9)) (q (w 0x586099823704b2 0x113c23484f902dd 0x11fc2e680cf005a 0x13ba0bcc4e5030e) (w 0xc741048179052e 0x13cc11c81f309ca 0x13c411582710992 0x13b40b0813307be))))))) (q (q (q (q (q (q (w 0x10c2734133860e 0x4ce28d81328087 0xf220b0c141085d 0x139a0bcc227063a) (w 0x4c040415f82be 0x5fe05880f48103 0x2820cbc3dd05d1 0x25400840a18206)) (q (w 0x6ee08185268023 0xd9a0ecc11f08d9 0x6f427341e1839a 0x6fe0df84e6837b) (w 0x139a096c12d09cd 0x71c27341b38366 0x7260e484e6838f 0x139a0f9c36909cd))) (q (q (w 0x72c27341f183e2 0x6d60da84e68397 0x139a0abc15709cd 0x124273404b8096) (w 0x11e02384e68093 0x139a020c04109cd 0x56427341318262 0x4be09784e682b3)) (q (w 0x139a09ac13509cd 0x56c273415d82ba 0x51e0a5814682b7 0xdb20fdc14b03f5) (w 0x52c0fc42178296 0x6fc023807c8297 0x72c27441f980aa 0x1394048854e8457)))) (q (q (q (w 0x9d211bc21b09c2 0xa241af426583e2 0x7cc1d6426d8702 0x159a138c1c907d2) (w 0x65213ac4df0a2a 0xa5e16182a30542 0x5640ab812f04f5 0xa5c161828906ba)) (q (w 0xae4088415787c2 0xe4c05a856482b3 0xb141a383d50bea 0xd0c284825902b2) (w 0xd7212cc3a304c6 0x119c12c838d025e 0xe04138412f84ea 0x55c162425985de))) (q (q (w 0x4ba0abc2890656 0xa8c0ab82eb0576 0xcac144830709c2 0xcac0ac825909e2) (w 0x4be18384e10706 0xa841c081f30329 0xa0a0abc0ad0546 0x2e40d481a303fe)) (q (w 0x324072826b04ce 0x100422a84e5016e 0x148c02d84810836 0x77c26f843d088a) (w 0x2e602684e1045e 0x137c13a85ad091d 0x244272805b01cb 0x46c028821b0172))))) (q (q (q (q (w 0x13ac183835d09c2 0xa240ab84f1015a 0x18a02dc4f3025e 0x11c405a845d0812) (w 0x145413a81b10856 0xb5c1a482eb09be 0xb142d9805a80c7 0x13ac0ab84f100c6)) (q (w 0xa2418384e1025e 0x135a02dc2a30656 0x13aa031c4d1047a 0x11ac280409184a6) (w 0x176416c8461074a 0x68c04884230872 0xd3c12582670352 0x13cc27584e50442))) (q (q (w 0x2b61ca81808123 0x12ac066808f050d 0x2dc056847708be 0x120429a84170486) (w 0x244229845708b2 0xf2418b84e5069e 0x13ac272822100c6 0x2c4181406389e6)) (q (w 0x167a048c3bb0b22 0xbf404884d10902 0xa1a048c30709c2 0x117c25580cd002a) (w 0x90c05b80ad08ee 0x136420e84810a6a 0x5626d84d109ae 0x11dc23282d90a01)))) (q (q (q (w 0xd401884ab0492 0x37c104817e8063 0xb6419080358792 0x9d408b80310532) (w 0xd2018c0e10686 0x2b426f8321022e 0x7e0708343003e 0x120429a80b70061)) (q (w 0x5400f84bf0982 0xd3c1a180630122 0x13cc275830709c2 0x16c1b783890722) (w 0xa240ab84f10552 0x78200ac12f0656 0x103a00fc4730bbe 0x111c29484db0a1e))) (q (q (w 0x5240af4031887a 0x1ac00340358066 0x3ec07f80d301aa 0x18e020838480b7) (w 0x6da035c0b70955 0x12400340918232 0x4c10a40438086 0x2de2d782a68093)) (q (w 0xa9a05cc36106e5 0x6cc28940cd80d2 0x9740828273037a 0x16ca06ac23903e2) (w 0xf6424440df8712 0x45e18c84b8820b 0xdea08cc3f70255 0x86c299412b839a)))))) (q (q (q (q (q (w 0xb7402280b6825f 0x52610d814c816f 0x1060208047000d 0x11e19081750845) (w 0x1ea089c1130b5d 0x1ee08185af019a 0xa9a066c04b0396 0x16bc03d814d85da)) (q (w 0x17c402d407b8396 0x1ea029c05300b2 0x33426f40598206 0x115203dc2d705c6) (w 0x1c415340118022 0x1c6083819707ba 0x108a066c1b50bed 0x90c1b085d90312))) (q (q (w 0xeec1de83750a52 0x15042498499075e 0xb842a384fb0a72 0x55e22085aa820f) (w 0x99a0acc1c702b5 0x11741ff850b0092 0x7541a2849f092a 0xd0c18440498436)) (q (w 0x141c10485bc82b7 0x57e1ac84e50626 0x151c24f841d0415 0x3c427284ed02be) (w 0x13ac27884f306b2 0x12ac215415f89c2 0xb8421d84c70116 0x7340c741758176)))) (q (q (q (w 0xc3c0ba417f8176 0x5d619f833d0632 0x55c0b183fb09fd 0xfec1e041578176) (w 0xdcc225844d09f2 0x41c109822502fe 0x2ec19e833f02ea 0x592083c2d50286)) (q (w 0x9e413a806301da 0x6cc2338083018a 0xe842b2851f01fa 0xf5416783930336) (w 0xefc284825d0222 0xe0c05d84f102be 0x13ac27683e109c2 0x57c08383130107))) (q (q (w 0xa3a062c4e109e2 0x13b40418157065e 0x1384278815f020e 0xcbc04140c5818a) (w 0x13b4062822709ca 0x13c4270815f020e 0x28611680a08107 0x75426d81c10429)) (q (w 0xeec18684a3025e 0x5415382c70b96 0x86c0e684ed09de 0x13e42ed8046802b) (w 0x32c215841505b2 0x75c09184350956 0x24c0e7801506e2 0x73410d84d30116))))) (q (q (q (q (w 0x5605d84cb04aa 0x118c1f8802502f5 0xa6c00a4025891a 0x73405d84d3004a) (w 0x35c07084f10436 0xa9200ac23709e6 0x139419980df01ae 0xf5405d83d3047e)) (q (w 0xf6419684750be2 0x13cc05d8014804b 0x13b404184e1004a 0x100c135401582b6) (w 0x11e0788308804b 0xd44270408389d6 0x24e14e822c8117 0x72404584e50132))) (q (q (w 0x541ef84e10706 0x20e275808309e6 0x20c27080bb07a5 0x22c13784e48117) (w 0x5418483e3065a 0x16f4272408b89e6 0x20c045821b09c2 0xcbc06b80708107)) (q (w 0x20c184801500e3 0x20e19c8404802b 0x9740d9857b04ed 0x22e1ed851d0216) (w 0x13cc275801503ee 0x3160e683648133 0xe4425840df8132 0x3b609a828d0042)))) (q (q (q (w 0xd3401a842702f1 0x3b4277836b06e2 0xefc00a80030156 0x64a055c4e509e2) (w 0x1c03284df01ce 0x3fc043809d01a2 0x2ac2e680cf01f6 0x13c400a84e5063a)) (q (w 0xc1417f8096813b 0x10ec241840d012f 0x46c14081e703ba 0xdc41a6803506a6) (w 0x2407684ef06d6 0x2a406785cd0186 0x54063809d01c2 0x2627882e1077e))) (q (q (w 0x34c1cb816f09c9 0x119c07d84f90aca 0x10c14c80c108d2 0x241708015005a) (w 0x7dc12e810b09e2 0x2627580df002a 0x5401ac1c90b2d 0x13ac00a81f70012)) (q (w 0x22c2794009818a 0x1410080ce8117 0xb429b40ab8096 0x42c272831d013a) (w 0x13c412e82e1002a 0x34c02185d0813b 0x5408580fb013a 0x540fb809904ba))))))))) (q (q (q (q (q (q (q (w 0xd400484eb016a 0xd6275801503ee 0x17e1c4838b00bd 0x2661ed85a70be9) (w 0x13bc09084b50b8d 0x2d41ac84e50132 0x13ac004810b006a 0xfba04ec4f3002a)) (q (w 0xd541568173053a 0x27627984eb013a 0xacc09e83bd03b1 0x111c27c815302aa) (w 0x11c4234843107ea 0x2f40e6833f0942 0x13c40d7803b017e 0x1c06d82b68183))) (q (q (w 0x14ec08d855706b6 0x93c27782170062 0x30e032831d09e2 0x30c27283290141) (w 0x3ec07f806500ce 0x97406084df09ee 0xd400a810b016a 0x28604e84eb0012)) (q (w 0x2a40dc809308a1 0x42c189831d09ca 0x97c19b409387be 0x9241e484b7053e) (w 0x47c27c846f07da 0x4ac29d84af0966 0xaac1c980310bc6 0x2f419e833f07aa)))) (q (q (q (w 0x9741ef83a3017e 0xd405080150126 0x2604e84eb0012 0x312018c5cd00b5) (w 0x97403c8099016a 0x7dc01ac0150216 0x143412b83c7002a 0x13ac27980090412)) (q (w 0x16c01a808a80b7 0x143412b83c7002a 0x13ac27980090412 0x13cc28682c1055a) (w 0xd6004820909d6 0x6cc0de856d02d5 0x454104825d04e6 0x2401a822709ca))) (q (q (w 0x16e00a81f709d6 0x1e604d80a501d5 0x552045c0c500b5 0x11c41fa8153029e) (w 0x24e01d81af0942 0x137c03c84f70651 0x22c05a80bd0126 0x89c27281150412)) (q (w 0x16c2788009006a 0x16e275825d002a 0x16c12e856d0385 0x13ac01a822709ca) (w 0x1552004c0090412 0x6c42984035808a 0x11600481cd0432 0x5ac15382030621))))) (q (q (q (q (w 0x13542dd84750736 0x16e1eb829d066a 0x17141cd847b093d 0xf5c02d831302e6) (w 0x1cc01783f28117 0x64c30480e30876 0x116422d84070936 0x114135808d012a)) (q (w 0x86404584f10362 0x852017c2e30012 0x142c02785b5012a 0xef4211845d07fe) (w 0x69c0d0849f092a 0xc7424e85c50a72 0x2410c802f09e6 0xbe171833f067a))) (q (q (w 0x1407f81bf0be1 0x5aa002c10900ca 0xa9c17b80dd03f2 0x3ec03383030516) (w 0x116084802301fe 0xb44010828b05ed 0x6fc0fc8055025a 0x8c0b980448043)) (q (w 0x12c08480210be2 0x137c00780050402 0x241a180e1005e 0x17403e4021802a) (w 0xa9c15b8223037e 0x36406d830302d6 0x3fc07d817300ce 0x11602581090046)))) (q (q (q (w 0x9fc04a800d0529 0xc4c21d830307e6 0x14d424d83450c12 0x115422b845b0a46) (w 0x9442d48267017e 0x84003807f008a 0x13c417080050402 0x73410c80e10686)) (q (w 0xbc26f8015001e 0x6419240058012 0x17941768069001b 0xf5c19a805b02e6) (w 0x42407080050396 0x1600a802f09be 0xc7417083410091 0x8602b822a8033))) (q (q (w 0xb5c0c2836f0a81 0x1160fc8055025a 0xa9c03380dd02d5 0x42401180ff01f6) (w 0xd1428280e88093 0x163c03a82d7009a 0x5aa027c0d101ee 0x1240278205040e)) (q (w 0x42401080450be2 0x72c279831d0096 0x3a420f82668043 0x3e4026825101a2) (w 0x116032806301fe 0x5ac153805d0455 0x3ec03380d901b6 0x12c084802301fe)))))) (q (q (q (q (q (w 0x10ec2c584328093 0x2541f9852304b6 0x5b41d780bf08aa 0x14bc2d482670766) (w 0x1fc02482510be2 0x842e68045000e 0xc7400c84f10396 0x42400284f302ce)) (q (w 0x98c00a802f09be 0x240e6821901c2 0xdf408e81da800b 0x94216849b0c12) (w 0x6b422b845b093a 0x86417084790482 0x7140064019839a 0x4242f282ed00d2))) (q (q (w 0x22c02d84df02e6 0x67a006c3d7066a 0x10ec23985df0022 0xd406d82a70552) (w 0x1940688201019e 0x86401180ff01f6 0x42419f833d0012 0x4fa008c0b5002a)) (q (w 0x10fc0b683bd023e 0x9442f8852f0a7e 0x137c06280bd0022 0x34279831d0a4a) (w 0xcf419f801909e2 0x73410c80e1002a 0x2413180050296 0xa9c00784f6800b)))) (q (q (q (w 0x11cc0d882a909be 0x36080817b04d6 0xd140cc82af0525 0x115c22d85350936) (w 0xcfc19e84f105c2 0x1bc1cf82908023 0xa9c17c85fb0006 0xcec03c818300be)) (q (w 0x82427a80f50646 0x4041a18011001a 0xce41df833f067a 0x2a427880090832) (w 0xe00a800509ca 0x17c413081830469 0x40419c80a90006 0xe00a800509ca))) (q (q (w 0x114c24981170079 0x2d42d4856504aa 0x4040e6819b01fe 0x5400284e509e2) (w 0x2410d833f067a 0xd0c1f583d50726 0x3600484f304c6 0x132c2a280270101)) (q (w 0x34128843f0a7e 0x31c00184f30436 0x240e68005002a 0x16d42a1826a8007) (w 0x177c04b400d8436 0x148c0f7853b0026 0x3422984550902 0x86c21d8473081a))))) (q (q (q (q (w 0x142a006c33f067a 0xde421883ff024e 0x150424f849506ee 0x4610d83190a2e) (w 0x137a009c04b00b1 0x1ec0088013001a 0x139400a80c701ae 0x360048003000a)) (q (w 0x47408f801f0875 0x6ac292831f0632 0xcfc19e821b039a 0x14ec04084108023) (w 0x148c248812b03de 0x122c22984550892 0xc2009c21b039a 0x524126848504a2))) (q (q (w 0xa9c24f82ed00d2 0x137c23982a90a2e 0x40419e833f0022 0x13cc006801301ae) (w 0x1427280030106 0xe00a80c70012 0xe001855b0029 0x162f385190159)) (q (w 0xf22004c5bf03d9 0xb6c18c82930562 0x460da8568801b 0x8ca009c04b05a5) (w 0x561eb83f9053a 0x146c02881f503c5 0xc00a40198006 0x3d40078052802b)))) (q (q (q (w 0x42428d8339048e 0x834079400f8006 0x7e01284c3043a 0x19c07f82cb0b99) (w 0xf4412282330be2 0x76a010c0030212 0xfd413481a50232 0xc4c1a2849f08ba)) (q (w 0x139400f836f0042 0xe541cb84df001e 0x5841d480370076 0xb840d6834f0282) (w 0xc00a84f10032 0x4cc27984eb0ab6 0xc6c0a8400f8006 0x2ec2fe83cd0836))) (q (q (w 0x7e007815a802b 0x2ec0a2800903a1 0x8cc27284f1030e 0x14441ec81050b62) (w 0x138400f84ed065a 0xc27584f3001e 0x2600784f3008e 0x3e0018139015d)) (q (w 0xfc03081130299 0x2dc2e68085000e 0x35c080851b094e 0x6ac0b0401f8006) (w 0x7aa010c2e30076 0x50413384530892 0x12ec30185388047 0x7a42078399075e))))))) (q (q (q (q (q (q (w 0x108a012c33d0a52 0x134423381a5001a 0x954129802508a6 0xc7419e833f0046) (w 0x137c00f84e50442 0xe8c09984eb0042 0x13b4004800d8006 0xcc4166802a803f)) (q (w 0x14c118814700ee 0x21400380030b46 0x137c016800f0b9a 0xfac28d802102c2) (w 0x12742728101077e 0x6b400484ed05c2 0xc09984eb09e2 0x1e00c8307003e))) (q (q (w 0x27c0dd80410021 0xc08780b1065e 0x10d41dd854a801f 0x1c270401188ee) (w 0x6605181e2800f 0xc22007c2eb001d 0x86003801f818e 0x57200cc0030031)) (q (w 0x7241c380330052 0x1440f8801903e6 0x4dc0b540198006 0xa14153831101ba) (w 0x9441ee823b053a 0x15f422140238006 0x1c00480bb00e2 0x7cc028826d0046)))) (q (q (q (w 0x1aa011c0030042 0x32421a800107fa 0x104c10f80cb0016 0x2ec0e781ed0886) (w 0xc05881e48003 0x82400780e48017 0x14427280d70016 0x8c27880070042)) (q (w 0x2e41e1400b8006 0xec41da82fd0a52 0x73c2fe84fd0826 0x5da012c2210176) (w 0x6a4114837501c6 0xbec21484390252 0x3bc27c8025011e 0xb540a1800b0442))) (q (q (w 0x73c278834f028a 0x1c05d80090046 0xb40ac40098006 0x104c23380cb04ea) (w 0x1772005c00303e2 0x7b42b282510726 0x2ec16a813b0016 0x24275801909e2)) (q (w 0xc00380510042 0x2e063815a8013 0x1e0048383000d 0x2600183e10121) (w 0x2ca00cc00303c5 0xc26440218006 0x9e001851a8047 0x74a014c0030465))))) (q (q (q (q (w 0xc210402b8006 0xbe0018168805b 0x138a018c0030949 0xc05340358006) (w 0xee001838e806f 0x5f201ec0030a41 0xc036403f8006 0x11600184a88083)) (q (w 0x4ca023c0030249 0xc0fa40498006 0x13600181f08097 0x992027c0030261) (w 0xc06a40518006 0x8402780188007 0x8602180ce8033 0x8c0e483e500a1))) (q (q (w 0x162c24385168047 0x13e00384ee8087 0x1382028c04b09c1 0xc9c2fe40498092) (w 0x110c0a284130286 0x14e05d81ed05aa 0xf2024c04909d5 0x742e6403d8096)) (q (w 0x6c05580cd0066 0x6740d884df0212 0x9c01a8041060e 0xc0a00dc0070096) (w 0xa4c1a2827f0626 0x115c22d85350936 0x6c135801d85c2 0xdac01e82090052)))) (q (q (q (w 0xc1c276803509e2 0x13cc270804b004e 0x5cc02d401b800e 0xa61eb802b0bca) (w 0x181417d82df0029 0x40c01d402b8bd2 0x21c00e4033800e 0xcc272802b002a)) (q (w 0xb8419e84ad09be 0x13b419f802909e2 0x13cc05d823f028a 0x8200ac0070036) (w 0x6e0808045010a 0x138400d80190b99 0x126c0c5401980a2 0x12bc259845d09f2))) (q (q (w 0xcf40218191096a 0x6e1a6833f0682 0x13fc26f80b50025 0xfec24d83c50b8a) (w 0x64425784b309f2 0xcfc1a0833d0086 0xf42728209063a 0x14400a834d0032)) (q (w 0x156c2708027009e 0x14c000401389c2 0x616a8143028a 0x6601c820f0591) (w 0x13b2005c00b0025 0x137c06b800b001e 0x5400980bb0032 0x8ec142400b809e)))))) (q (q (q (q (w 0x5c044400f85ea 0x13142c58011004a 0x1412d84f903ce 0x3c278837101de) (w 0x1394110801b09da 0x73c00082510016 0xb540a18145069a 0x4c05d801909be)) (q (w 0x1812000c04f002a 0x1618a831b067e 0xcfc14f81fd0491 0xc5400284570a6a) (w 0x2f405f82e10636 0x400184ea800b 0x2e01880228007 0x13bc05d85150591))) (q (q (w 0x2c279810d000e 0x13ac278804d005e 0xb2005c0010092 0x13ac279803f0602) (w 0x634023400f800e 0x125424c81710486 0xdc4205831d0986 0xb8400184e5001e)) (q (w 0x13ac02683a309de 0xe00580070002 0x2ec26f8039041d 0x13ac276804d0012) (w 0x4001800b0092 0x13cc00684ec8003 0x7c27080010052 0x261c180008007)))) (q (q (w 0x24108800309e1 0x1c19c80368007 0x12cc002857e8017 0x417085c70772) (w 0x13c005800589ca 0x13cc00184ed09c2 0x13cc02080048017 0x98c0fd84ed09de)) (q (w 0x2c0038001018e 0x9f425f40058006 0x140d684ef0b06 0x400184ed05c2) (w 0x41c18211000e 0x90092 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2742546 : (runProg 5 (evenMask 217) (s2742546,get4 s2742546 0) p2742546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h106 h108 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2742546 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),Z3337,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z408 1),(R u36 Z1724 36),Z3716,(R u1 Z408 1)⟩,⟨(R u79 Z804 79),(R u108 (R u106 Z2156 106) 108),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u85 Z1111 85),Z2791,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z87,Z1516,Z3454,Z87⟩,⟨(R u106 Z492 106),(R u101 Z1889 101),Z3775,(R u106 Z492 106)⟩,⟨Z898,(R Z2351 u42 42),Z898,Z898⟩,⟨Z1190,(R (R Z2855 u115 115) u117 117),Z1190,Z1190⟩⟩,⟨⟨Z173,Z1542,Z3566,Z173⟩,⟨(R u79 Z539 79),(R u101 Z1939 101),Z3828,(R u79 Z539 79)⟩,⟨(R u51 (R u27 Z945 27) 51),(R (R u47 (R Z2406 u15 15) 47) u63 63),(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨Z1222,(R (R Z3179 u58 58) u64 64),Z1222,Z1222⟩⟩,⟨⟨(R Z298 u69 69),(R u127 (R u79 Z1599 79) 127),Z3635,(R Z298 u69 69)⟩,⟨Z671,(R u36 Z2028 36),(R (R Z3937 u60 60) u124 124),Z671⟩,⟨Z1041,(R (R (R u51 (R Z2615 u35 35) 51) u52 52) u59 59),Z1041,Z1041⟩,⟨(R (R Z1337 u89 89) u122 122),(R u127 Z3300 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1500,Z3399,Z35⟩,⟨Z460,(R u106 Z1755 106),Z3742,Z460⟩,⟨(R u79 Z808 79),(R (R u108 (R (R Z2274 u100 100) u107 107) 108) u124 124),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u21 Z1130 21),Z2796,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1520,Z3495,(R u65 Z117 65)⟩,⟨(R u106 Z498 106),Z1905,Z3782,(R u106 Z498 106)⟩,⟨(R Z907 u17 17),(R u106 Z2362 106),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1197,(R (R Z2885 u52 52) u64 64),Z1197,Z1197⟩⟩,⟨⟨Z181,Z1546,Z3572,Z181⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u47 (R u37 Z1960 37) 47),Z3854,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u108 Z2479 108),(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1226,(R (R Z3184 u58 58) u64 64),Z1226,Z1226⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1631 u16 16) u28 28) u64 64),Z3653,(R u79 Z335 79)⟩,⟨(R Z695 u16 16),Z2045,(R (R Z4047 u60 60) u124 124),(R Z695 u16 16)⟩,⟨(R u85 Z1066 85),Z2686,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u27 Z1358 27),Z3310,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1506,Z3418,(R u1 Z41 1)⟩,⟨Z471,(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),Z3756,Z471⟩,⟨(R u79 Z813 79),(R (R (R Z2325 u105 105) u111 111) u125 125),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u21 Z1142 21),(R Z2803 u117 117),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1532,Z3515,(R u36 Z150 36)⟩,⟨(R u106 Z504 106),(R u37 Z1911 37),Z3789,(R u106 Z504 106)⟩,⟨Z923,Z2370,Z923,Z923⟩,⟨Z1202,(R u57 Z2924 57),Z1202,Z1202⟩⟩,⟨⟨Z264,Z1553,Z3610,Z264⟩,⟨Z618,(R u101 Z1988 101),Z3873,Z618⟩,⟨(R (R Z1013 u28 28) u52 52),Z2560,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z3209 u122 122) u125 125),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R Z378 u16 16),Z1648,Z3660,(R Z378 u16 16)⟩,⟨Z719,Z2052,(R (R Z4162 u60 60) u124 124),Z719⟩,⟨(R u21 Z1078 21),Z2764,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1431,Z3319,Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1512,Z3436,(R u65 Z62 65)⟩,⟨(R Z484 u42 42),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),Z3761,(R Z484 u42 42)⟩,⟨Z823,Z2343,Z823,Z823⟩,⟨(R u85 Z1169 85),(R (R Z2830 u53 53) u63 63),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1538,Z3524,(R u36 Z159 36)⟩,⟨(R u43 Z521 43),(R u101 Z1934 101),Z3816,(R u43 Z521 43)⟩,⟨Z929,(R u106 Z2374 106),Z929,Z929⟩,⟨Z1217,(R u57 Z2928 57),Z1217,Z1217⟩⟩,⟨⟨Z287,(R u127 Z1583 127),Z3617,Z287⟩,⟨(R u79 Z656 79),(R u36 Z2017 36),Z3877,(R u79 Z656 79)⟩,⟨Z1030,(R (R Z2589 u113 113) u122 122),Z1030,Z1030⟩,⟨(R (R Z1311 u28 28) u58 58),(R u127 Z3293 127),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z403,Z1656,Z3666,Z403⟩,⟨(R (R u79 Z772 79) u111 111),(R Z2062 u100 100),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u85 Z1104 85),Z2773,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1442 u91 91) u124 124),Z3325,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z3339,(R u65 Z19 65)⟩,⟨(R u65 Z443 65),(R u36 Z1725 36),Z3718,(R u65 Z443 65)⟩,⟨(R u79 Z805 79),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u85 Z1112 85),Z2792,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z88,Z1517,Z3456,Z88⟩,⟨(R u106 Z495 106),(R u101 Z1891 101),Z3776,(R u106 Z495 106)⟩,⟨Z901,(R Z2354 u42 42),Z901,Z901⟩,⟨Z1191,Z2859,Z1191,Z1191⟩⟩,⟨⟨Z175,Z1543,Z3568,Z175⟩,⟨(R u79 Z543 79),(R u101 Z1941 101),Z3829,(R u79 Z543 79)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2435,(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨Z1223,(R (R Z3180 u58 58) u64 64),Z1223,Z1223⟩⟩,⟨⟨Z300,Z1606,Z3639,Z300⟩,⟨Z689,(R u36 Z2029 36),Z3944,Z689⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u51 Z2616 51) u52 52) u59 59),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3304,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1501,Z3412,(R u1 Z37 1)⟩,⟨Z462,(R u106 Z1756 106),Z3746,Z462⟩,⟨(R u79 Z809 79),Z2276,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u21 Z1131 21),Z2797,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z139,Z1527,Z3508,Z139⟩,⟨(R u106 Z500 106),(R u37 Z1906 37),Z3783,(R u106 Z500 106)⟩,⟨(R Z908 u17 17),(R u106 Z2366 106),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1199,Z2903,Z1199,Z1199⟩⟩,⟨⟨Z184,Z1549,Z3574,Z184⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u47 (R u37 Z1972 37) 47),Z3861,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z989,(R Z2485 u111 111),Z989,Z989⟩,⟨Z1227,(R (R Z3205 u122 122) u125 125),Z1227,Z1227⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1632 u16 16) u28 28) u64 64),Z3654,(R u79 Z343 79)⟩,⟨(R Z697 u16 16),Z2046,(R (R Z4076 u60 60) u124 124),(R Z697 u16 16)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2694 u100 100) u115 115) u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z3316 u124 124),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,Z3432,(R u1 Z43 1)⟩,⟨Z473,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52),Z3758,Z473⟩,⟨Z814,Z2329,Z814,Z814⟩,⟨(R u85 Z1156 85),Z2806,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1533,Z3517,(R u36 Z151 36)⟩,⟨(R u106 Z505 106),(R u37 Z1913 37),Z3791,(R u106 Z505 106)⟩,⟨Z924,Z2371,Z924,Z924⟩,⟨Z1213,(R u57 Z2925 57),Z1213,Z1213⟩⟩,⟨⟨Z284,(R u27 Z1554 27),Z3614,Z284⟩,⟨(R u79 Z645 79),(R u101 Z2000 101),Z3874,(R u79 Z645 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2562 u52 52) u58 58),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1288,(R Z3210 u122 122),Z1288,Z1288⟩⟩,⟨⟨(R Z379 u16 16),Z1653,Z3661,(R Z379 u16 16)⟩,⟨Z720,Z2053,(R (R Z4165 u60 60) u124 124),Z720⟩,⟨(R u21 Z1080 21),Z2767,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1432,Z3321,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1513,Z3437,(R u65 Z65 65)⟩,⟨Z486,(R u37 Z1873 37),Z3762,Z486⟩,⟨Z883,Z2344,Z883,Z883⟩,⟨(R u85 Z1171 85),(R u127 Z2840 127),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1539,Z3528,(R u36 Z160 36)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u101 Z1935 101),Z3820,(R u43 (R u27 Z522 27) 43)⟩,⟨Z936,Z2375,Z936,Z936⟩,⟨Z1218,(R u57 Z3111 57),Z1218,Z1218⟩⟩,⟨⟨Z288,(R u127 Z1588 127),Z3618,Z288⟩,⟨(R u79 Z657 79),(R u36 Z2022 36),Z3879,(R u79 Z657 79)⟩,⟨Z1036,(R (R Z2591 u113 113) u122 122),Z1036,Z1036⟩,⟨(R (R Z1312 u28 28) u58 58),(R u127 Z3294 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1657,Z3668,Z404⟩,⟨(R (R u79 Z773 79) u111 111),(R Z2063 u100 100),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u85 Z1106 85),(R Z2776 u53 53),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1445 u91 91) u124 124),Z3327,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1487 85),Z3352,(R u65 Z25 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R u36 Z1728 36),Z3721,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z806 79),(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1128,Z2793,Z1128,Z1128⟩⟩,⟨⟨(R u1 Z91 1),Z1518,Z3488,(R u1 Z91 1)⟩,⟨Z496,(R u101 Z1895 101),Z3778,Z496⟩,⟨(R Z904 u17 17),(R u106 Z2356 106),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1193,(R (R Z2880 u52 52) u64 64),Z1193,Z1193⟩⟩,⟨⟨Z178,Z1544,Z3569,Z178⟩,⟨(R (R Z562 u91 91) u107 107),Z1957,Z3830,(R (R Z562 u91 91) u107 107)⟩,⟨(R u51 (R u27 Z956 27) 51),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩,⟨Z1224,(R (R Z3181 u58 58) u64 64),Z1224,Z1224⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1628 u28 28) u64 64),Z3641,(R u79 Z331 79)⟩,⟨(R Z692 u16 16),(R u36 Z2030 36),(R (R Z3958 u60 60) u124 124),(R Z692 u16 16)⟩,⟨(R u85 Z1060 85),(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3305,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1503,Z3415,(R u1 Z38 1)⟩,⟨Z465,(R u106 Z1758 106),Z3752,Z465⟩,⟨(R u79 Z811 79),(R u47 (R u37 Z2278 37) 47),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u21 Z1133 21),Z2798,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z141,Z1529,Z3510,Z141⟩,⟨(R u106 Z501 106),(R u37 Z1908 37),Z3784,(R u106 Z501 106)⟩,⟨Z921,(R u106 Z2367 106),Z921,Z921⟩,⟨Z1200,Z2911,Z1200,Z1200⟩⟩,⟨⟨Z247,Z1551,Z3578,Z247⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1985 101),Z3866,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z990,(R u57 (R u51 Z2490 51) 57),Z990,Z990⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z3206 u122 122) u125 125),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u79 Z344 79),Z1633,Z3656,(R u79 Z344 79)⟩,⟨Z705,Z2047,(R (R Z4138 u60 60) u124 124),Z705⟩,⟨Z1076,(R (R (R Z2698 u100 100) u115 115) u124 124),Z1076,Z1076⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3317,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1510,Z3433,(R u1 Z44 1)⟩,⟨Z476,(R (R u36 (R Z1840 u35 35) 36) u44 44),Z3759,Z476⟩,⟨Z815,Z2333,Z815,Z815⟩,⟨(R u85 Z1157 85),(R u51 Z2812 51),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1536,Z3521,(R u36 Z156 36)⟩,⟨Z512,Z1931,Z3792,Z512⟩,⟨Z925,(R u106 Z2372 106),Z925,Z925⟩,⟨Z1214,(R u57 Z2926 57),Z1214,Z1214⟩⟩,⟨⟨Z285,(R u27 Z1558 27),Z3615,Z285⟩,⟨(R u79 Z647 79),(R Z2009 u111 111),Z3875,(R u79 Z647 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2563 u52 52) u58 58),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1309 u28 28),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨Z400,Z1654,Z3663,Z400⟩,⟨Z723,Z2057,Z723,Z723⟩,⟨(R u21 Z1083 21),Z2768,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1434,Z3322,Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1514,Z3439,(R u65 Z67 65)⟩,⟨(R u106 Z489 106),(R u37 Z1875 37),Z3763,(R u106 Z489 106)⟩,⟨Z894,Z2345,Z894,Z894⟩,⟨Z1182,(R u127 Z2841 127),Z1182,Z1182⟩⟩,⟨⟨Z162,Z1540,Z3563,Z162⟩,⟨(R u43 (R u27 Z528 27) 43),(R u101 Z1937 101),Z3823,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z941 27),(R u47 (R u43 Z2383 43) 47),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1219,(R u57 Z3112 57),Z1219,Z1219⟩⟩,⟨⟨Z289,(R u127 (R u79 Z1589 79) 127),Z3619,Z289⟩,⟨(R u79 Z660 79),(R u36 Z2024 36),Z3881,(R u79 Z660 79)⟩,⟨Z1037,(R (R Z2592 u113 113) u122 122),Z1037,Z1037⟩,⟨(R Z1313 u58 58),(R u127 Z3298 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z405,Z1658,Z3670,Z405⟩,⟨(R (R u79 Z774 79) u111 111),(R u57 (R u43 Z2076 43) 57),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u85 Z1109 85),(R Z2778 u53 53),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z3328,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1496 u89 89) u125 125),Z3395,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,(R (R Z1737 u33 33) u42 42),Z3722,Z459⟩,⟨(R u79 Z807 79),(R u108 (R u106 Z2262 106) 108),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1129,Z2794,Z1129,Z1129⟩⟩,⟨⟨(R u1 Z102 1),Z1519,Z3491,(R u1 Z102 1)⟩,⟨Z497,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3780,Z497⟩,⟨(R Z906 u17 17),(R u106 Z2361 106),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1196,(R (R Z2884 u52 52) u64 64),Z1196,Z1196⟩⟩,⟨⟨Z179,Z1545,Z3570,Z179⟩,⟨Z565,Z1958,Z3832,Z565⟩,⟨(R (R (R Z984 u81 81) u91 91) u115 115),(R u108 Z2478 108),(R (R (R Z984 u81 81) u91 91) u115 115),(R (R (R Z984 u81 81) u91 91) u115 115)⟩,⟨Z1225,(R Z3183 u58 58),Z1225,Z1225⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3652,(R u79 Z334 79)⟩,⟨(R Z694 u16 16),Z2031,(R (R Z4031 u60 60) u124 124),(R Z694 u16 16)⟩,⟨(R u85 Z1062 85),(R (R (R u51 (R Z2619 u35 35) 51) u52 52) u59 59),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1340 u122 122),Z3306,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1504,Z3417,(R u1 Z39 1)⟩,⟨Z470,(R (R Z1761 u97 97) u100 100),Z3755,Z470⟩,⟨(R u79 Z812 79),(R u47 (R u37 Z2287 37) 47),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u21 Z1140 21),(R Z2802 u117 117),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1530,Z3514,(R u36 Z148 36)⟩,⟨(R u106 Z503 106),(R u37 Z1910 37),Z3786,(R u106 Z503 106)⟩,⟨Z922,(R u106 Z2368 106),Z922,Z922⟩,⟨Z1201,(R u57 Z2923 57),Z1201,Z1201⟩⟩,⟨⟨Z262,Z1552,Z3579,Z262⟩,⟨Z612,(R u101 Z1987 101),Z3868,Z612⟩,⟨(R (R Z1011 u28 28) u52 52),Z2541,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z3207 u122 122) u125 125),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u79 Z346 79),Z1644,Z3658,(R u79 Z346 79)⟩,⟨Z718,Z2051,(R (R Z4145 u60 60) u124 124),Z718⟩,⟨(R u21 Z1077 21),Z2753,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3318,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,Z3434,(R u1 Z45 1)⟩,⟨(R Z481 u42 42),(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52),Z3760,(R Z481 u42 42)⟩,⟨Z818,Z2339,Z818,Z818⟩,⟨(R u85 Z1159 85),(R u51 Z2813 51),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1537,Z3522,(R u36 Z157 36)⟩,⟨(R u43 Z516 43),(R u101 Z1932 101),Z3810,(R u43 Z516 43)⟩,⟨Z927,(R u106 Z2373 106),Z927,Z927⟩,⟨Z1216,(R u57 Z2927 57),Z1216,Z1216⟩⟩,⟨⟨Z286,(R (R Z1577 u15 15) u63 63),Z3616,Z286⟩,⟨(R u79 Z648 79),Z2011,Z3876,(R u79 Z648 79)⟩,⟨Z1028,(R (R Z2588 u113 113) u122 122),Z1028,Z1028⟩,⟨(R (R Z1310 u28 28) u58 58),(R u127 Z3292 127),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z401,Z1655,Z3665,Z401⟩,⟨(R u79 Z761 79),(R Z2058 u100 100),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1102,Z2770,Z1102,Z1102⟩,⟨Z1437,Z3323,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1515,Z3452,(R u65 Z68 65)⟩,⟨Z491,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3764,Z491⟩,⟨Z897,Z2349,Z897,Z897⟩,⟨Z1187,(R u127 Z2852 127),Z1187,Z1187⟩⟩,⟨⟨Z172,Z1541,Z3564,Z172⟩,⟨(R u43 (R u27 Z532 27) 43),(R u101 Z1938 101),Z3826,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z944 27),(R u47 (R u43 Z2387 43) 47),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1220,Z3158,Z1220,Z1220⟩⟩,⟨⟨(R Z296 u69 69),(R u127 (R u79 Z1595 79) 127),Z3620,(R Z296 u69 69)⟩,⟨(R Z669 u69 69),Z2025,(R (R Z3915 u60 60) u124 124),(R Z669 u69 69)⟩,⟨Z1039,(R Z2593 u122 122),Z1039,Z1039⟩,⟨(R (R Z1314 u28 28) u58 58),(R u127 Z3299 127),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z406,Z1712,Z3672,Z406⟩,⟨(R (R u79 Z775 79) u111 111),(R u57 (R u43 Z2080 43) 57),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u85 Z1110 85),Z2790,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u21 Z1461 21),Z3331,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2742546 ok2742546)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925295) (lf 6376104027) (lf 10469269532)) (node (lf 10268844169) (lf 32988906012692) (lf 495453140528414790) (lf 12885934144)) (node (lf 1677910023) (lf 69823350956091) (lf 563017030879117372) (lf 1677910023)) (node (lf 10805813393) (lf 876635) (lf 3342661) (lf 10805813393))) (node (node (lf 4630585349) (lf 15906349229) (lf 12839492372788972978204) (lf 12080021539)) (node (lf 792721505079361672) (lf 4228341811) (lf 1007723) (lf 14227914836)) (node (lf 88520954912905) (lf 35738154827808) (lf 3260675) (lf 88520954912905)) (node (lf 55528894341157) (lf 7315497029) (lf 3277149) (lf 55528894341157))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 6376087639) (lf 13087604776)) (node (lf 29139004497941) (lf 68723839311925) (lf 69826438291535) (lf 15301804132)) (node (lf 51129237069845) (lf 1614019) (lf 3326235) (lf 51129237069845)) (node (lf 56628003282983) (lf 5302181903) (lf 3252619) (lf 56628003282983))) (node (node (lf 22541666164743) (lf 106114751766673) (lf 59930162520101) (lf 12080431156)) (node (lf 86321931657349) (lf 139100906021021) (lf 679987) (lf 86321931657349)) (node (lf 423372451980984334) (lf 56630687883271) (lf 3309867) (lf 423372451980984334)) (node (lf 97318121808009) (lf 51132995510293) (lf 9664708624) (lf 97318121808009)))) (node (node (node (lf 286739) (lf 7315267629) (lf 8255168603) (lf 10469531676)) (node (lf 42333143965709) (lf 103915996881045) (lf 1908841) (lf 1597526)) (node (lf 5838659591) (lf 8523341883) (lf 16980345020) (lf 5838659591)) (node (lf 12953329809) (lf 1794253) (lf 3293511) (lf 12953329809))) (node (node (lf 4630814725) (lf 7449485359) (lf 121510733455517) (lf 14227767331)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 68726792429645) (lf 138552693194836)) (node (lf 84122707067016) (lf 106115557105825) (lf 3178761) (lf 84122707067016)) (node (lf 99517413531813) (lf 3984911095072614285324) (lf 3162467) (lf 99517413531813))) (node (node (lf 4764917767) (lf 35737416622097) (lf 8523604055) (lf 11275124776)) (node (lf 46732801155093) (lf 33538661785629) (lf 16040714415) (lf 1925222)) (node (lf 51129237020685) (lf 55531042021381) (lf 3260709) (lf 51129237020685)) (node (lf 11745435815) (lf 14966972615) (lf 3342715) (lf 11745435815))) (node (node (lf 9739988966106397196292) (lf 11879653521) (lf 486445941139456068) (lf 138550545711156)) (node (lf 117108257235077) (lf 106115557073053) (lf 8389615675) (lf 117108257235077)) (node (lf 4362346525) (lf 113263053914246) (lf 3277107) (lf 4362346525)) (node (lf 1044931881915957384) (lf 50583239688212) (lf 98966247473176) (lf 1044931881915957384)))) (node (node (node (lf 1204357) (lf 3984766962290204639244) (lf 1810525) (lf 125354795368476)) (node (lf 3154255887) (lf 12148048020) (lf 66527500738601) (lf 1597547)) (node (lf 1253401) (lf 1581121) (lf 69827176546366) (lf 1253401)) (node (lf 417827) (lf 1925327) (lf 3244363) (lf 417827))) (node (node (lf 13221568645) (lf 7449600047) (lf 16980353229) (lf 876579)) (node (lf 84672462880915) (lf 1548349) (lf 16980484325) (lf 876630)) (node (lf 3959660571) (lf 869299194305052832) (lf 3326221) (lf 3959660571)) (node (lf 125905424130181) (lf 15906480269) (lf 3195245) (lf 125905424130181))) (node (node (lf 11208302727) (lf 35737416572945) (lf 14899970208) (lf 138549740404776)) (node (lf 83417800140907063963435012) (lf 95507501207548606221221916) (lf 15973843120) (lf 1925240)) (node (lf 8117288054694580748428) (lf 15369609413) (lf 3211559) (lf 8117288054694580748428)) (node (lf 1384489) (lf 16040714383) (lf 105562780467216) (lf 1384489))) (node (node (lf 10268778631) (lf 3959840787) (lf 129757943210180) (lf 116561118134336)) (node (lf 117110136348821) (lf 139100905971885) (lf 2072701) (lf 117110136348821)) (node (lf 18143888220177) (lf 127556637982856) (lf 3195197) (lf 18143888220177)) (node (lf 483375) (lf 14295793812) (lf 10201251864) (lf 483375)))) (node (node (node (lf 1597587) (lf 12684992677) (lf 68725718556749) (lf 10469965852)) (node (lf 113261375774854) (lf 4228358203) (lf 1908905) (lf 1032259)) (node (lf 17593863946260) (lf 35738289143856) (lf 3187075) (lf 17593863946260)) (node (lf 55528357437477) (lf 1679437) (lf 3178833) (lf 55528357437477))) (node (node (lf 13221798021) (lf 16040468655) (lf 139103053717661) (lf 1032227)) (node (lf 46730922074131) (lf 68723570860085) (lf 16980484269) (lf 1032278)) (node (lf 119859250954395) (lf 565315) (lf 3178773) (lf 119859250954395)) (node (lf 1026915284316102788) (lf 6376005711) (lf 3244399) (lf 1026915284316102788))) (node (node (lf 13355901063) (lf 106114751783057) (lf 6913040483) (lf 13087703092)) (node (lf 117108257235091) (lf 106115557187741) (lf 1007699) (lf 1925246)) (node (lf 6375612439) (lf 15369543813) (lf 3162411) (lf 6375612439)) (node (lf 468400752277372964) (lf 5704933395) (lf 125353990062096) (lf 468400752277372964))) (node (node (lf 92919001325701) (lf 33538661834773) (lf 61029942616135) (lf 12885778496)) (node (lf 7822230220957683957892) (lf 9298023808194401697964) (lf 68726792364093) (lf 7822230220957683957892)) (node (lf 10625612834976674545680) (lf 647245) (lf 3178821) (lf 10625612834976674545680)) (node (lf 1433773) (lf 51682885648406) (lf 15771828248) (lf 1433773))))) (node (node (node (node (lf 155653) (lf 128655344124076) (lf 8255152219) (lf 92369446043676)) (node (lf 11342585993) (lf 29140413874196) (lf 495453140528414758) (lf 14227767363)) (node (lf 5838675991) (lf 4362592303) (lf 68726725247036) (lf 5838675991)) (node (lf 12953329821) (lf 12175328519692063703106) (lf 3162439) (lf 12953329821))) (node (node (lf 4630618117) (lf 15906218125) (lf 14832853205) (lf 12885426211)) (node (lf 1543675923) (lf 8254906427) (lf 1941739) (lf 14227955796)) (node (lf 720660063086346376) (lf 106115691421873) (lf 3293443) (lf 720660063086346376)) (node (lf 88253503491431971867082756) (lf 5167947789) (lf 3293533) (lf 88253503491431971867082756))) (node (node (lf 4764803079) (lf 1450033) (lf 8523604059) (lf 116559507521576)) (node (lf 46731190542357) (lf 35738221912093) (lf 69826438291503) (lf 138553766936676)) (node (lf 33537319477269) (lf 1630403) (lf 3326241) (lf 33537319477269)) (node (lf 56627600613383) (lf 7449862223) (lf 3187075) (lf 56627600613383))) (node (node (lf 13745036271621) (lf 12953460909) (lf 55531981545509) (lf 12080472116)) (node (lf 99516339658901) (lf 106115557138605) (lf 67076786634802) (lf 99516339658901)) (node (lf 1318945) (lf 12027664488512300269574) (lf 3326251) (lf 1318945)) (node (lf 792726454291169416) (lf 50583239802948) (lf 85772107743256) (lf 792726454291169416)))) (node (node (node (lf 548883) (lf 4094009381) (lf 4501428942933745877018) (lf 13087506460)) (node (lf 9887797121271134789636) (lf 103366241058964) (lf 66527500755045) (lf 15302418532)) (node (lf 10268893331) (lf 8523341871) (lf 139104060407996) (lf 10268893331)) (node (lf 864779649611399312) (lf 1925325) (lf 3342663) (lf 864779649611399312))) (node (node (lf 9463472261) (lf 4228243495) (lf 14832804045) (lf 704547)) (node (lf 10134659219) (lf 12685107355) (lf 68726792429613) (lf 14228111444)) (node (lf 87971199107208) (lf 869299194305052832) (lf 3211529) (lf 87971199107208)) (node (lf 95119098552453) (lf 14832738501) (lf 3228003) (lf 95119098552453))) (node (node (lf 4765048839) (lf 35737416605737) (lf 8523604047) (lf 11275165736)) (node (lf 46731190509573) (lf 68723570810925) (lf 131407344681134) (lf 983142)) (node (lf 51131384569877) (lf 11953868503918561476612) (lf 3309861) (lf 51131384569877)) (node (lf 11342766215) (lf 16040714439) (lf 83572547584016) (lf 11342766215))) (node (node (lf 9740061023700435124228) (lf 12953460881) (lf 486445941139456036) (lf 12080627764)) (node (lf 117110136316053) (lf 139101174472877) (lf 8523833435) (lf 117110136316053)) (node (lf 2214797329) (lf 15637995657) (lf 3309875) (lf 2214797329)) (node (lf 1044931881915941000) (lf 121510330671253) (lf 105563317338136) (lf 1044931881915941000)))) (node (node (node (lf 1597573) (lf 11879686309) (lf 68725718605909) (lf 10469818396)) (node (lf 3154239495) (lf 12819161239) (lf 1908965) (lf 1597560)) (node (lf 18143619768341) (lf 35738356260913) (lf 69827176415294) (lf 18143619768341)) (node (lf 811043) (lf 1794243) (lf 3260747) (lf 811043))) (node (node (lf 11074117765) (lf 7449468943) (lf 14832738461) (lf 1925155)) (node (lf 1220629) (lf 35738222026805) (lf 15906676941) (lf 1925206)) (node (lf 6107144219) (lf 106115624206496) (lf 3244303) (lf 6107144219)) (node (lf 125906229436549) (lf 1062970472097415308) (lf 3309933) (lf 125906229436549))) (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 14899970208) (lf 11275321384)) (node (lf 83418980732527781374738436) (lf 95509714830349899919622172) (lf 15973810352) (lf 16912449643)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 3227943) (lf 8117414157133615890572)) (node (lf 26940786663461) (lf 184723389923404) (lf 9664225296) (lf 26940786663461))) (node (node (lf 11342520455) (lf 11289668610479358230546) (lf 129757943210148) (lf 12885606464)) (node (lf 117110136283269) (lf 139100905971869) (lf 68727732019293) (lf 117110136283269)) (node (lf 35736342732825) (lf 127556637982856) (lf 3277117) (lf 35736342732825)) (node (lf 876591) (lf 120960574849172) (lf 125354526933016) (lf 876591)))) (node (node (node (lf 106662426886276) (lf 11611185293) (lf 51132995575837) (lf 138548935098396)) (node (lf 2951695242168969052172) (lf 4094124083) (lf 893035) (lf 1597566)) (node (lf 13745371906056) (lf 35738289143840) (lf 3195139) (lf 13745371906056)) (node (lf 29139809902597) (lf 5436448837) (lf 3178845) (lf 29139809902597))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 9298154428528259072156) (lf 98967321215016)) (node (lf 46731190509587) (lf 68723570860061) (lf 15906480301) (lf 15301656676)) (node (lf 119859250946194) (lf 581699) (lf 3227925) (lf 119859250946194)) (node (lf 1026919682631049348) (lf 7449747535) (lf 3285391) (lf 1026919682631049348))) (node (node (lf 13356032135) (lf 12953460911) (lf 106993846205060452603936802) (lf 116560312827956)) (node (lf 99516339626131) (lf 139101174472891) (lf 1007667) (lf 16912449656)) (node (lf 6375858209) (lf 8412670172895966150788) (lf 3195179) (lf 6375858209)) (node (lf 468396903785332744) (lf 6107619411) (lf 9664512016) (lf 468396903785332744))) (node (node (lf 10268778629) (lf 29140480991253) (lf 61029808365639) (lf 15772155968)) (node (lf 1237015) (lf 9298023808194401632412) (lf 68727664902236) (lf 1237015)) (node (lf 106113677893785) (lf 745549) (lf 3227973) (lf 106113677893785)) (node (lf 1532077) (lf 47834259308566) (lf 10201530392) (lf 1532077))))) (node (node (node (node (lf 286725) (lf 3288703013) (lf 6241869851) (lf 98966515908636)) (node (lf 11342651529) (lf 270245118056103956) (lf 468430992672604198) (lf 14228676692)) (node (lf 47830433718279) (lf 69823350956079) (lf 16980476124) (lf 47830433718279)) (node (lf 10805780625) (lf 1695949) (lf 3211591) (lf 10805780625))) (node (node (lf 2483200005) (lf 3288719399) (lf 16980353243) (lf 548899)) (node (lf 3422724115) (lf 3959840795) (lf 1958123) (lf 15772319828)) (node (lf 720660063086346376) (lf 106115691421857) (lf 3326211) (lf 720660063086346376)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 3342685) (lf 88255274378863047984037892))) (node (node (lf 4764852231) (lf 35737416622121) (lf 69825364418639) (lf 11274993704)) (node (lf 29138736029701) (lf 68723839311917) (lf 13503516619794991923246) (lf 15301853284)) (node (lf 51129505521685) (lf 1613893) (lf 3178789) (lf 51129505521685)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 3219847) (lf 10846892702916925472774))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 57731139018789) (lf 15772057652)) (node (lf 117108525703317) (lf 106115557138589) (lf 8523849851) (lf 117108525703317)) (node (lf 2214830105) (lf 12027736546106338197510) (lf 3211569) (lf 2214830105)) (node (lf 1044931881915957412) (lf 50583239802900) (lf 10200834072) (lf 1044931881915957412)))) (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 14967087323) (lf 116558702215196)) (node (lf 112710479126669) (lf 12617949348) (lf 57731273498665) (lf 1597542)) (node (lf 10268893319) (lf 12953575611) (lf 139104060407996) (lf 10268893319)) (node (lf 303139) (lf 1695939) (lf 3162443) (lf 303139))) (node (node (lf 10000343173) (lf 3154436111) (lf 16980353237) (lf 15301640227)) (node (lf 10403094675) (lf 12819325083) (lf 13429720636300764741676) (lf 15301640278)) (node (lf 87971199090824) (lf 106115624304816) (lf 3227913) (lf 87971199090824)) (node (lf 99517145063557) (lf 15906480325) (lf 3309923) (lf 99517145063557))) (node (node (lf 9597689991) (lf 26941055115281) (lf 14967062734) (lf 15771959336)) (node (lf 46732801187861) (lf 68723570810909) (lf 15973843176) (lf 16912449638)) (node (lf 2213753419977885646860) (lf 11953940561512599404548) (lf 3326245) (lf 2213753419977885646860)) (node (lf 11745419399) (lf 16040845519) (lf 85771570872336) (lf 11745419399))) (node (node (lf 84122371432583) (lf 3959857203) (lf 468429893160960036) (lf 12885450816)) (node (lf 99516339626117) (lf 139101174472861) (lf 8523833403) (lf 99516339626117)) (node (lf 4362346521) (lf 15570878660) (lf 3326259) (lf 4362346521)) (node (lf 385069) (lf 14765695172) (lf 13087473688) (lf 385069)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 51133398294557) (lf 10469859356)) (node (lf 9961593105863934074886) (lf 1368215) (lf 15638241449) (lf 16912449603)) (node (lf 13745439023113) (lf 35738221944865) (lf 69826371108926) (lf 13745439023113)) (node (lf 1351717) (lf 1925339) (lf 3293515) (lf 1351717))) (node (node (lf 11074183301) (lf 11879702695) (lf 16980353181) (lf 983075)) (node (lf 15944596496403) (lf 35738222026781) (lf 15906676909) (lf 983126)) (node (lf 10404369013426366930962) (lf 106115489988768) (lf 3293455) (lf 10404369013426366930962)) (node (lf 810742502202318980) (lf 1695823) (lf 3342701) (lf 810742502202318980))) (node (node (lf 10134610055) (lf 106114751783081) (lf 1818784) (lf 105565196386356)) (node (lf 83418980840616371454885892) (lf 95509714816837451367415836) (lf 15839592624) (lf 16913358972)) (node (lf 2214813719) (lf 15369674949) (lf 3309863) (lf 2214813719)) (node (lf 22542605918217) (lf 5839167571) (lf 116557896908816) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 1482805) (lf 1062977070777794724) (lf 125357211287616)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 68727732019261) (lf 6641530511650192507012)) (node (lf 35736342732817) (lf 15570878600) (lf 3326269) (lf 35736342732817)) (node (lf 876603) (lf 52232641372183) (lf 10201382936) (lf 876603)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 68725718556701) (lf 10470015004)) (node (lf 792721505079378060) (lf 4094124059) (lf 909419) (lf 14227783764)) (node (lf 17593863946248) (lf 292768064666468384) (lf 3227907) (lf 17593863946248)) (node (lf 55528894308389) (lf 6241787981) (lf 3195229) (lf 55528894308389))) (node (node (lf 1105927) (lf 12819226767) (lf 1826911) (lf 105564391079976)) (node (lf 46732801122323) (lf 35738221977645) (lf 9298226494919463764140) (lf 15301697636)) (node (lf 1286173) (lf 680003) (lf 3277077) (lf 1286173)) (node (lf 1368103) (lf 6375989319) (lf 3309935) (lf 1368103))) (node (node (lf 1122313) (lf 106114751766697) (lf 1876069) (lf 12080300084)) (node (lf 117108525670547) (lf 103916399665309) (lf 811091) (lf 1032312)) (node (lf 4228079639) (lf 1630279) (lf 3244331) (lf 4228079639)) (node (lf 468400752277372936) (lf 5839151123) (lf 9664659472) (lf 468400752277372936))) (node (node (lf 11342520453) (lf 33538661720085) (lf 56631493189671) (lf 12885884992)) (node (lf 1677910035) (lf 1564735) (lf 68727664902204) (lf 1677910035)) (node (lf 10805813401) (lf 876621) (lf 3260741) (lf 10805813401)) (node (lf 1925293) (lf 51682885550102) (lf 138548666662936) (lf 1925293))))) (node (node (node (node (lf 155655) (lf 4094042157) (lf 6376087635) (lf 105563585773596)) (node (lf 6198790635083801870468) (lf 32988905898004) (lf 495453140528185382) (lf 704579)) (node (lf 5838659603) (lf 8523358271) (lf 16980476092) (lf 5838659603)) (node (lf 12953329817) (lf 1679555) (lf 3227975) (lf 12953329817))) (node (node (lf 4630683653) (lf 4228259887) (lf 14832853149) (lf 1597475)) (node (lf 3422740499) (lf 4501284810151336230938) (lf 1941613) (lf 14228062292)) (node (lf 87971199107220) (lf 106115691323553) (lf 3350935) (lf 87971199107220)) (node (lf 88255274414894044026257412) (lf 6241755149) (lf 3318163) (lf 88255274414894044026257412))) (node (node (lf 2617434119) (lf 26941189333009) (lf 6376054863) (lf 125355600674856)) (node (lf 46730922074117) (lf 68723839311901) (lf 13503584176538449985582) (lf 876646)) (node (lf 51131384602653) (lf 55531042086981) (lf 3227941) (lf 51131384602653)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 3309947) (lf 10847144907794593103878))) (node (node (lf 22541666230281) (lf 12953460905) (lf 59930162274341) (lf 12080578612)) (node (lf 99516071190661) (lf 139101174472885) (lf 8389615707) (lf 99516071190661)) (node (lf 2214830097) (lf 13893165191) (lf 3227955) (lf 2214830097)) (node (lf 1044928033423917192) (lf 46734747664404) (lf 92369177608216) (lf 1044928033423917192)))) (node (node (node (lf 1106053) (lf 7315365933) (lf 14832853147) (lf 10469687324)) (node (lf 918828892453707908) (lf 12617949332) (lf 66527500754985) (lf 876611)) (node (lf 83573018345606) (lf 12953575599) (lf 69827176546398) (lf 83573018345606)) (node (lf 319523) (lf 1794255) (lf 3195211) (lf 319523))) (node (node (lf 11074084997) (lf 7449468967) (lf 14832803997) (lf 835619)) (node (lf 10403111059) (lf 104466222637210) (lf 13429788191944845393964) (lf 835670)) (node (lf 1946378259) (lf 106115624304800) (lf 3326217) (lf 1946378259)) (node (lf 125906229469349) (lf 15906611405) (lf 3178861) (lf 125906229469349))) (node (node (lf 10134560903) (lf 35737416605713) (lf 1818844) (lf 11275272232)) (node (lf 46732801122309) (lf 68723570745373) (lf 130857723297968) (lf 1032294)) (node (lf 6936696433977169445004) (lf 14295867589) (lf 3162407) (lf 6936696433977169445004)) (node (lf 95668787273862) (lf 14966972559) (lf 98965710602256) (lf 95668787273862))) (node (node (lf 92919001325703) (lf 3557187603) (lf 486445941139210276) (lf 13087801408)) (node (lf 117108525670533) (lf 103915996946589) (lf 114248139091603012690067514) (lf 117108525670533)) (node (lf 4362346513) (lf 13289160840) (lf 3178813) (lf 4362346513)) (node (lf 876589) (lf 14765695124) (lf 116558433779736) (lf 876589)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 68725718605853) (lf 15771861020)) (node (lf 113811198697607) (lf 12752044182) (lf 15638241449) (lf 16913031292)) (node (lf 18143619751945) (lf 292768064666468384) (lf 3162371) (lf 18143619751945)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 3342667) (lf 29140078370853))) (node (node (lf 13221666949) (lf 12819243183) (lf 121510330736797) (lf 16912449571)) (node (lf 29138736029715) (lf 68723839311931) (lf 16980484301) (lf 16912449622)) (node (lf 119857237680274) (lf 1597507) (lf 3326223) (lf 119857237680274)) (node (lf 1026919682631073957) (lf 5436465223) (lf 3211631) (lf 1026919682631073957))) (node (node (lf 11208417415) (lf 11879702697) (lf 1802400) (lf 12080144436)) (node (lf 99516071190675) (lf 106115557187765) (lf 1007715) (lf 1032299)) (node (lf 6375612443) (lf 14295801989) (lf 3326247) (lf 6375612443)) (node (lf 26940786647049) (lf 6107603027) (lf 9664380944) (lf 26940786647049))) (node (node (lf 9731907717) (lf 33538661834789) (lf 127558718357668) (lf 12885737536)) (node (lf 7822122132367603810436) (lf 7084401006900703232156) (lf 68727731888189) (lf 7822122132367603810436)) (node (lf 35736342700049) (lf 15570862216) (lf 3350935) (lf 35736342700049)) (node (lf 10994736881380318609442) (lf 51682885648454) (lf 10201423896) (lf 10994736881380318609442)))) (node (node (node (lf 2483101701) (lf 12684992653) (lf 68725718491165) (lf 11274616867)) (node (lf 792721505079378056) (lf 8254890043) (lf 876643) (lf 125358553464916)) (node (lf 17593863929864) (lf 35738289045536) (lf 3252619) (lf 17593863929864)) (node (lf 55528088969221) (lf 6241755205) (lf 3244381) (lf 55528088969221))) (node (node (lf 1543577607) (lf 16040452239) (lf 69825364451415) (lf 11274838056)) (node (lf 15944596496389) (lf 35738221977629) (lf 1957999) (lf 15772450916)) (node (lf 33537051025429) (lf 811075) (lf 3293461) (lf 33537051025429)) (node (lf 25841275035655) (lf 7449731143) (lf 3342703) (lf 25841275035655))) (node (node (lf 13745036271623) (lf 11879686313) (lf 59930162520133) (lf 125356405981236)) (node (lf 117110136283283) (lf 139100906021045) (lf 811059) (lf 16912466044)) (node (lf 279240770828025870) (lf 56630687948871) (lf 3260715) (lf 279240770828025870)) (node (lf 468400752277356552) (lf 1744981) (lf 138548129792016) (lf 468400752277356552))) (node (node (lf 92919001391241) (lf 32988906012708) (lf 61029808136231) (lf 138551351017536)) (node (lf 47830433718291) (lf 4362592315) (lf 68727664771132) (lf 47830433718291)) (node (lf 106113677893777) (lf 745551) (lf 3293509) (lf 106113677893777)) (node (lf 1532079) (lf 1794139) (lf 10201579544) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2a277c4a109dd 0x144a370c0ed035a 0xf541fc46e389ca 0x86410d814e8dcb) (w 0x1ba626c85128dcf 0xfe2375c0c90501 0xf541f246ed89c2 0x1bc627284fe8ddf)) (q (w 0x1bce079835707e1 0x163a37ac0eb07dd 0x125c33a46f78b8a 0x136428746f98c7a) (w 0xfb237dc3f709b3 0x974101434f869e 0x1bf6133833484bb 0x1aaa37fc4b10a19))) (q (q (w 0x1652380c66b01d6 0x7dc1c185610b4e 0x1c1606f828e8e07 0xf161e083c50df5) (w 0x142237dc2670659 0x149c2b1470785ce 0x16c0f3456383ee 0x1c2e0e582968e13)) (q (w 0x1422386c4df08d9 0x10e41f7470f85e6 0x1c4e10982028e23 0xa3a349c6930035) (w 0x72414b471585e6 0x1c660c386548e2f 0xf9a38dc4a70a19 0x5f4092471d87aa)))) (q (q (q (w 0x1c8625884cc8e3f 0x1c3a2b0c56103ed 0xf2c265470f886a 0x1c961d684cc8e47) (w 0xf2420683ab072d 0x1352393c45508ae 0x1cae25c872984be 0x6a374c6e907f1)) (q (w 0x7a2396c10d0216 0x1cb2397c49904ce 0xb3427f472d8d36 0x1cce04081248e63) (w 0x16da070c0e10259 0x131437bc3830dee 0x1cde183831e8e6b 0x157439cc5c10a39))) (q (q (w 0xbc4101473b801a 0x1ce42c8473d85be 0x164239cc383001a 0x135c235473f8b82) (w 0x1d0e158828e8e83 0xb8617082f50405 0x14923a2c19d08d9 0x137423445258a4e)) (q (w 0xb0427f452787c6 0x1d26186832e8e8f 0x12f426982170999 0x129c27e474b899a) (w 0x1d3e06186048e9b 0x147628f851d0019 0x147e14184e107c9 0x4623a8c0670239))))) (q (q (q (q (w 0xe8427d475381f6 0x996132832a8eab 0x7da39dc73b03ed 0x135c234455d8aba) (w 0x16462c883828eaf 0x80a3acc2d70405 0xa3a16ec2ef05ba 0x86414742ef806a)) (q (w 0x1d7606482828eb7 0x144a3a7c0c90e9d 0x145c006475f89b6 0x32408f45178a32) (w 0x1d8608181188a33 0x1d723b1c0c307c9 0x4623aec18d0322 0x58c3b047658166))) (q (q (w 0x1d36160874c8ecf 0xa043b4c4db09fd 0x1db60ce82868ed7 0xa023b7c0b3024d) (w 0x2cc1f24771819a 0x1dd6160827e8ee7 0x4b217cc2ab05f1 0x3ec1fd4777810a)) (q (w 0x1d6617187588ef3 0x114a3bdc21905f5 0xd141f9477d82c6 0xb1c0b983208eff) (w 0x112418385128f03 0x1e1620e84fe8f07 0x1e1e14184df08d5 0x3343c4c41d0ddd)))) (q (q (q (w 0x1e3606187888f17 0xcca10bc2170a0d 0x10741f2478f84b6 0x4c409987028f23) (w 0x44007810e8267 0x43e177828c8023 0xbbe17386d50eb1 0xb6616c82e90405)) (q (w 0x1e123c9c2630405 0x6e4146478589ca 0x130c381479583f6 0xbc14847978982) (w 0xb623ccc0e7025a 0x1e6e1998335061e 0x96c10182d90e91 0x1d623a4c79b04c6))) (q (q (w 0x12ac280479d84b6 0x1ec070479f859e 0x4ac016812681c3 0xa3c154877a8f43) (w 0x38c145477b8522 0xf8c20885088f47 0xc3418787928f4b 0x80a3c9c32f066a)) (q (w 0xbc14547a7861a 0x12c428347a9805a 0x1eb628386d48f57 0x1c4a3d7c4490dc5) (w 0x11243724713846e 0x1ece24984d28f63 0x1d62292c5250019 0x1ed619a8333061e)))))) (q (q (q (q (q (w 0xdba3dbc1b30521 0x116424147b986ba 0x1d6e3ad82908f77 0xa5a3dec2c70f09) (w 0x116424247bf846a 0x1f0e27287828f83 0xfc43e2c3550371 0x10b41f747c78522)) (q (w 0x80c187878e8f93 0x80a3c7c2eb05b6 0x1e423e5c2eb05b6 0x1efc19947cd819a) (w 0xc41f847bf861e 0x1f4627285108f9f 0xd341c1873f0af5 0x1ed43ce87928e7f))) (q (q (w 0x1ed6173828e8f3b 0x1f4e019821b0371 0xda2265c4a50995 0xd041ad43698686) (w 0x12f625184bc86b7 0x12ba391c4a50e45 0x126c25644af8936 0x7160c781c4895b)) (q (w 0x9ca0e3c18f038d 0xce41a642738322 0xd8e19d8362869b 0x68a1b2c33b06c9) (w 0x127426341a3831a 0xd2e19c834a898f 0x116a262c49d0989 0x6340d2445b893e)))) (q (q (q (w 0x69e0c681a6834b 0x1c9a10bc2f1042d 0x11141e247278682 0x1e5e24e8796878b) (w 0x32291c5230019 0x1484006451b8a36 0x14862ac81f6801b 0x7da2acc55b03ed)) (q (w 0x159c13941f78abe 0x157e2b482728ab7 0x9ca2b3c56b04e5 0x16341c142738ada) (w 0x15ae2c783828ad3 0xe0a2b6c5930705 0x165c1c1458d8b2a 0x163e2d5845a8707))) (q (q (w 0x116a2c9c5ad08b5 0x1724277445b8b52 0x13be2e384ee8b2b 0x160a2a7c5c30a9d) (w 0x170c29045838b86 0x15a62e185688a43 0x15c222dc5c308b5 0x17142ce45718b8a)) (q (w 0x16762e285b08b2f 0x156228dc5c50a35 0x17142b545598b8a 0x14b62e0852c8ad7) (w 0x151a29dc5c10a75 0x17042a945478b82 0x15ee2e0857a8aa7 0x156a2c3c5c10b0d))))) (q (q (q (q (w 0x17042c7455b8b82 0x15262dd85488b1f 0x322bec5bb0af9 0x16ec0fb400d8b76) (w 0x15b62dd856c83ef 0x14fa29ac5a70a69 0x169c2bf453f8b4e 0x16262d385888aff)) (q (w 0x148a2d1c5a70b45 0x169c2c645238b4e 0x14de2bb85368b1b 0x15022a6c5770a99) (w 0x15dc2ab45418aee 0x14be2bb852e8aaf 0x14c22bac5770ae9 0x15dc2a145318aee))) (q (q (w 0x9ce2bb82728a87 0x6a1c6c38d0035 0x189c00d43418682 0x169e348801a8aef) (w 0x6a19bc3370035 0xe1c00d43438686 0xe4e1c9801a870f 0x6a2d4c6410035)) (q (w 0x1a1400d45ab8d16 0x16c6337801a8b5b 0x6a2ddc6970035 0x1a2400d45c18d36) (w 0x1716346801a8b87 0x6a2e3c5ed0035 0x182c00d45c98cb2 0x6600c83968037)))) (q (q (q (w 0xe5a009c013072d 0x64c2c94017802e 0x116e0c9845a872f 0x1e1a2c7c1930b1d) (w 0x6742374593833a 0x674386827e8bdb 0x9bc136873a8c17 0x189e14382810336)) (q (w 0x124c320c35506ed 0x1d6c01781b88cb3 0x64349466f8522 0x1a163688013002e) (w 0x1a26249835906ed 0x1a2e086810b0681 0x1a36086810b0d25 0xc6a282c4b10a09))) (q (q (w 0x12641ba4691860e 0x1a6e15f86908d2f 0x126c10483a10e05 0x1632386c46b08da) (w 0xdca3c3c4470882 0x42c086868b0686 0x1f5e0d682908fab 0x1f6616082c70c09)) (q (w 0x1f6e086810b0b51 0x1f76086810b0b91 0xcbc12c82610f4d 0xc3c1994261866a) (w 0x9843e582590f4f 0x98625f851084b3 0x80c3ca80350519 0xcd41978217046e))))))) (q (q (q (q (q (q (w 0x15e41a547958f6a 0x54a3efc569033e 0x1ce23f0c28b0fa6 0x1cea1ecc3d907ae) (w 0x1e523f1c1c10386 0xbf4195479585ce 0x1f9e3a085108fcb 0x1fa60c7818d03b1)) (q (w 0x4623f5c4110e35 0x138a07ec0b901fa 0x7dc2b947ed88be 0x3429e457385aa) (w 0x1fc607883ee8fdf 0x17023f9c0b50a45 0x1fd636c8013002e 0x144a3fbc41107c9))) (q (q (w 0x40408e47f98612 0x11ac316410180c2 0x1b4a3fdc18d0326 0x1ff624d84a109fa) (w 0xd2a3ffc4a109f5 0x13a427f480180ca 0x144215dc2bb1007 0xf8a402c2270452)) (q (w 0x1452403c33d0672 0x12ba404c2270452 0x202e24d85690b5e 0x12ba406c02708dd) (w 0x14942c0480f8412 0x204619c80270696 0x1ffa409c49f08d5 0x81c28147ff8936)))) (q (q (q (w 0x12a41a38526902b 0x200e15b88028a4f 0x352230c46109c5 0x12424240d58fde) (w 0x8a411287ba8fdf 0x194063811e902f 0x206e22c846a9033 0xf941f4834707b1)) (q (w 0xf0c24043e9900e 0xb9c172861a903b 0x1fbe02387ee903f 0x2032410c45908d1) (w 0xb9c146480d833e 0xe7c1d2846e9047 0x203c2b185b488df 0x127428748258936))) (q (q (w 0x13b428948278942 0x207c14548298602 0x20b61d284689057 0x532417c4590fdd) (w 0x126c4094831856a 0x12ac10384fc9027 0x20d6180831a9067 0x13f2230c4f308c1)) (q (w 0x28c06a47578eae 0x20e622c84e2906f 0x20ee15b82ff0635 0x1d0625587411065) (w 0x77a40ac2091029 0xc7a419c19f00ca 0x3cc2dd483d8606 0x126c24f8468907f))))) (q (q (q (q (w 0x210e27685109083 0x1642422c5bf0989 0xb1439d48478b0e 0x212627384fe8e77) (w 0x158241ac2b71069 0xa3a425c2450496 0x213e172884d81e2 0x6400980170b85)) (q (w 0x1d6c3e348518d66 0xc6a379c6f301be 0xf5c1f147c7856a 0x214e25484fa87af) (w 0x40407e88190a39 0x1b6400c87f48203 0x21560e9846c8feb 0x215e131825b0405))) (q (q (w 0xd0a42cc26b0669 0xd4c1bb485b81be 0xdd4018836c90bb 0x218606f83f090bf) (w 0x143a431c35306dd 0xed4428486589ca 0x926124883c90cf 0xc7a41ec2c50641)) (q (w 0x12c1b14869902e 0xd342bf85b290d7 0xf941078027095a 0x21be26387ba90db) (w 0x13f2434c30310d1 0x16bc25648718582 0x27c015808e90e7 0xf241b4402b813a)))) (q (q (q (w 0x35c03885a8811f 0x1e4a43ac1270256 0x1044378478f8f1e 0x21e625984d490ef) (w 0x4b243dc0750259 0x1f1243ec127009e 0x15e41a647c586ae 0x1d6c0dc487f8a2e)) (q (w 0x36c2d448818522 0xf161e283c68b53 0x73a1e3c35507d9 0x9620e7c297046a) (w 0x3b42d442358312 0xb1440a832081db 0x100420383e484b3 0x16a617387a4880f))) (q (q (w 0xcd419782ad0e25 0x1c4e27284e2855b 0x1e961f6803707dd 0xfca40ac0c10231) (w 0x1a22077c0ef06ae 0xcec1fd468980f6 0xbb42864883867a 0x221e0428128910b)) (q (w 0xa2a444c2ed0a11 0xd541f842ad855a 0x22360c381269117 0x114a447c251063d) (w 0x5b408e48918306 0x225613484d29127 0x1bfa44bc16d0635 0xcf4389489985ce)))))) (q (q (q (q (q (w 0x2143374713867e 0x226e17986fe8cdf 0x2276249835506d9 0x11a244fc19508e9) (w 0x228619f83390916 0xcec1fb84490d31 0x222a451c33d0d0e 0x1c409548a581b2)) (q (w 0x5f409348a7821a 0x22ae07582909153 0xc601880370251 0xc5a456c1690d35) (w 0x35c14848af84a2 0x21409548b1835e 0x19be33781289167 0x6d245ac43d089d))) (q (q (w 0x40c1fd48b78436 0x22ee0d782909173 0x22f619e833b1171 0xdba45fc2e50c11) (w 0xeb41ad407780ee 0x16b21d6c36d10be 0x1a9400b80130032 0x35c07385ac9183)) (q (w 0x10cc04681509187 0x23160d7828c811b 0xfea12ec25504b9 0x14c1b448c787aa) (w 0x23261b683770796 0xde01b83eb06b5 0xfae1d284010705 0x181a465c0390369)))) (q (q (q (w 0x8bc0e248cd85e6 0x1492467c481090a 0x171a468c0bd019e 0x17e400980170032) (w 0x235606f80b091a7 0x13fa46bc1651029 0x40c1fc48d98596 0xd3a46ec3d511b7)) (q (w 0x6443ba434f8856 0x1ba246fc621031a 0x18b2374c449060e 0x123c245861f1176) (w 0x1ede07387b691c3 0x462471c2c70635 0x12fc26848e582d2 0x1fec31784a70906))) (q (q (w 0x63c3f482430926 0x187a473c4890326 0x1f5a473c8e70932 0x42c2bb48e981ce) (w 0x129c3fd48eb821a 0x1bbc31b84110a16 0x6bc316848b0f5e 0xa5c0f382fd0512)) (q (w 0x18a42bb81cb00de 0x2cc07580d701ce 0x18ac31c88e70c6a 0x2141b848ed8c5e) (w 0x11b4242834506ba 0x239c0c9818d031e 0x22ec316862f11c2 0x23aa470c63511da))))) (q (q (q (q (w 0x79a470c8e111d2 0x188a475c1ad005a 0x13c0f486e904ce 0x2ac14a88eb0aee) (w 0x18ac31c88e701f6 0x12fc13384ce91d7 0x63c3fd8483094e 0x133e316848b0326)) (q (w 0x18bc4738635035e 0x23be187871691db 0x18cc476828d0eb2 0x40c37448eb91d6) (w 0x18ac47586230dd3 0x23ae47085e50c72 0x23842f286e90c71 0x133c31748e18c56))) (q (q (w 0x23ac45d88e10c46 0x1a42267c8e70c6a 0x129c23548e182da 0x90c25f84d291d7) (w 0x64c0c787e90906 0x187c247862e831f 0xfe23f4c635099e 0x63c31744d989b2)) (q (w 0x133c30f87e911ce 0x133e033811e831f 0x4c00b80190aed 0x1fa625684fc8aef) (w 0x180216bc2d71189 0x2cc0728285059a 0x63c310818d0322 0x11ac254834a850b)))) (q (q (q (w 0x64c0c6800508da 0x23b6246862e91cf 0x239c47687770c3d 0xa0c069853d0afa) (w 0xb34311860102f6 0x2400281910582 0x4440c78621031a 0x18b413f8629050a)) (q (w 0x18840c681911116 0x163148285031e 0x15da004c18f11bd 0xfcc31984370852) (w 0xd142bc8569076a 0x1fec23684a911ce 0x18c4312888b0c5a 0x2cc0c984e307b6))) (q (q (w 0x64414180c10c02 0x18a40c78621031a 0x18ba069c0050bca 0xfcc1aa862d0916) (w 0x180405980d3085e 0x6340c882830182 0x18a431a818f0c42 0x18e2002c0050bca)) (q (w 0x7aa002c00509ca 0xd743bc40d38356 0xbf43d786388327 0xac4300817b065e) (w 0xa0c13f8623019a 0x18840c681910012 0xcaa004c005031e 0x1d74310428584ce)))))))) (q (q (q (q (q (q (q (w 0x242f2832b831e 0xafc13f4005800a 0x61c0be86230c02 0x63c310818d0322) (w 0x334300400988ae 0x1884208843507ca 0xac438d4429831e 0x18dc2148008886f)) (q (w 0xcac2f283d5000a 0xcae04281228013 0x1dfa214c58506c9 0x61c22b45778166) (w 0x180415f86230c3f 0x63c31087c901ca 0x6340c8827f085a 0x2431480050c6e))) (q (q (w 0x262f2818f0c42 0x18cc3c7418d8dd2 0x1802002c0050c6e 0x40c002818311ae) (w 0x16004818f0c42 0x18e4002818d0c45 0x2603c812c800b 0x18aa0c6c2b10fd5)) (q (w 0x1740ed4005800a 0x64625b84d4831f 0x115a25bc18508a9 0xcfc1cb45e5885e) (w 0x163e19f858e872f 0xda22dc33f08b5 0x3ac46140378756 0x180624587c08757)))) (q (q (q (w 0x232310c48b105d 0x126c1f5408d8302 0x188e245881a87d7 0x214a124c16f0491) (w 0x8143a0439d873a 0x149e20c85268c4b 0x18a624784910d75 0x18ae2ec848b0bb5)) (q (w 0x1d12316c1a91045 0x2fc3f9462f88b2 0x10d444d40bf800a 0x18ce245862e8c63) (w 0x18d60e1806103b5 0x143231bc00510fd 0xfe2178c4b905e2 0x60c22b463981fe))) (q (q (w 0x72c0f346bb885e 0x1244329471b80de 0x5400780f88e83 0x3fc1af8738802b) (w 0x3e600286e507ee 0xf8a39cc0f310b5 0x1cea3a2c4190eaa 0xf941f184ff004e)) (q (w 0x14e4068473b800a 0x69a3aec0050a2e 0x39c43d4779840a 0x1f060c3812c8eff) (w 0x1da219c43308a5 0x10fc287407786ae 0x112426c47f389d6 0x11041fc44d98206))))) (q (q (q (q (w 0x162c1b247fb8206 0x214e3fb8450905f 0x1421f84450e05 0x1bae13686ea90b7) (w 0x4ca43dc1031125 0x143cb4133800a 0x189e00286268f2f 0x1c323f1c0050fc5)) (q (w 0x1428b470d800a 0x36002800c8a2f 0xf6228dc0050a35 0x1429243d9800a) (w 0x1476002851c8a4b 0x1582291c0050a45 0x142b14561800a 0x1576002855c8ac7))) (q (q (w 0x1562290c0050a41 0x140fb4559800a 0xfa600283e883ef 0x212a381c0050e05) (w 0x142b9484b800a 0x40600281008ae7 0x20da06ac00501a9 0x144084837800a)) (q (w 0x209600288249023 0x1ab2002c00511a1 0x148c2b0487f86aa 0x226e04a81609127) (w 0x230e356819d0c89 0x152a468c5170a51 0x71246fc1a50a46 0x14520e2c55d0aa6)))) (q (q (q (w 0x14941c148e7888a 0x23c625884d491db 0x23ce0f4802f03c9 0x237a47ac0c10c19) (w 0x237e13f8281004a 0xbda47bc16d0ec1 0x1d720ffc1f903fe 0x8a426242f78146)) (q (w 0x1074066876a91f3 0x1dc615f877091f7 0x23f61ab80e907e5 0xd5c1f9802d06dd) (w 0x236e22488da91ff 0x1332480c41108ad 0x141a481c4a3094a 0x14842bc49058946))) (q (q (w 0x2426075828e920f 0xd92485c43d08a9 0x1b52486c5910b0e 0x1acc22486e3120a) (w 0xc8e19182fd0db2 0x241609580ab0259 0x240a487c16b0239 0x32408d49038926)) (q (w 0x1afe48186be9223 0xe2c1c8839510a1 0x10743d286a48717 0xb9437886170822) (w 0x80408782b105de 0xca448086f08403 0x208c14686d50562 0x11740fe82010372)))))) (q (q (q (q (q (w 0x20420fec6d90d7e 0x1bb41fc828307ba 0xa5c07d84490dca 0xe840ec81bd0386) (w 0xc8c12186330c46 0x6741c586d9091a 0x7f4332864d0d7e 0x80607487c083fb)) (q (w 0x4b20fec1fd0da1 0x99c0fe432381d2 0xe2e0c4845683fb 0x13ea1c8c525105d) (w 0x158c422439589ca 0x7f60fe86c88c9b 0x1afe23988cb08e1 0xc62364c1690e6d))) (q (q (w 0x5b439b46d1860e 0x1e9608385248dab 0x11aa417c16d063d 0x23da422c20b041e) (w 0x234403448cb8192 0x240e105832091a3 0x244e0d185470ab9 0x2456273841309f5)) (q (w 0x128c15882c10f59 0x1a940a386ee8f5b 0x2cc07180eb0c2e 0xc7c18c82b1051e) (w 0x1acc0fe867b0486 0x19ec37485f88c2f 0x17e635986d903fa 0x19ec2fc83070c2d)))) (q (q (q (w 0x7622fcc6d903fa 0x1eb436846178fc6 0x19ec2fc86650486 0xc820fec6d903fa) (w 0x3241f245f982de 0x19ee27284fc8ccb 0x20da352c19d04fd 0xb0447046b3804e)) (q (w 0x1eb629085ae8db3 0x77a41bc47f03b5 0x46a48bc1990496 0x11b248cc0ff0172) (w 0x18020cfc19f0692 0xe0a48dc1c306c2 0x1294268491d888a 0x1f420fec1fd0946))) (q (q (w 0x100427d44a38532 0x41429244a589ce 0x119c13f44e781fe 0xc14180856089f7) (w 0x247e1ea87448603 0x2212490c3bf0705 0x21434b4885886a 0x249626b84829247)) (q (w 0x249e11582310905 0x772494c4950375 0xd94021892b8096 0xc841618300925b) (w 0xfdc02482f6925f 0x24c645183d50dca 0x24ce18f81430631 0x8ac14c820b0ac1))))) (q (q (q (q (w 0xc840ee81df0a46 0x44c08a8105063e 0x45c48181a68227 0xfea08bc1dd03b2) (w 0x82e273852506c2 0xd840ee803f118d 0xa6c18c41c38386 0x11a2481c5670542)) (q (w 0x16441a383e307d6 0x1b941fd83bd0812 0x2e406383d50226 0x147448184e30942) (w 0x31c1ea820b0a46 0x228c22c81c30172 0xd1c41683e28387 0x157e2af84e2905b))) (q (q (w 0x131a49ac4a103ea 0x74c3dd8601077e 0x16d42df880f0c46 0xbcc2864937902e) (w 0x182434a8411094e 0x20a2179c8071142 0x13042b08383087e 0x188c0e987bb093a)) (q (w 0x148c2da8937101e 0x246c122824b0416 0x2e406380c305e6 0xbce1ea8459105a) (w 0x3e40e983c30f75 0xf84209846d0b22 0x92c1ea85611006 0x14742918459048a)))) (q (q (q (w 0x3449a80b9018e 0x116405c80c707aa 0xce442a8600901f 0x20b4179880f0676) (w 0x9d41ea84591236 0x3e41af881c85e7 0x20761df8864901f 0x164242ac44507ee)) (q (w 0x3428e8935101e 0x1684210480f87aa 0xdfc21048a18ada 0x10841bf83649273) (w 0x139c0b9858b0b4a 0x17408d811f020a 0x23da49dc35d06e2 0x23dc17982750386))) (q (q (w 0xfec030892a8387 0xd92179c4e70a4a 0x24b2495c3fb077a 0x1b9449ec3fb077a) (w 0x7cc089493f87aa 0x77428d8551038e 0x162c49f8115020a 0x2e406383d505e6)) (q (w 0x127c49a4113917a 0x2374081892a83e7 0x31c1ea85250b16 0x18443d48bd8172) (w 0x104c42448bd917a 0x60421e84509093 0x18242e983f70822 0x94445e833b100e))))))) (q (q (q (q (q (q (w 0x70c06183d50226 0x1fec1c1411391ee 0x20b408183fb06be 0x18fc1ea84590416) (w 0x1ba432941c38c96 0x174e25584fc88a3 0xef41c8804310f5 0x70c08186e507f6)) (q (w 0x18fc05c80c707aa 0xe42089c11311ee 0x70e05c80c7077a 0x159a304c2e71199) (w 0x8940e348bd8542 0x214a466c1db03be 0x4640b1885387aa 0x9d4203880f01fe))) (q (q (w 0x67c48d88dd087a 0x24ae1ea8459105a 0x24ac05c87fb101d 0x116448d819f105a) (w 0x46a495c27507aa 0x24fe273852500c2 0x16141fd800706c9 0xe0c2b584e7127e)) (q (w 0xe7c1a486c7088e 0xf541f283e7080e 0x250602581da927f 0x250e082806107f6) (w 0xfec2a881151199 0xf544a181c30a36 0x13f208ac0b9018e 0x210c45e829908c2)))) (q (q (q (w 0x13944028561098a 0x44c33b41c38332 0x70c21049459256 0x1634179859b0b6e) (w 0x11141c185690ad6 0xf541f08841087e 0x45405c80c70186 0xf8c23383948387)) (q (w 0x149c08a83d50386 0xa2c172861c8387 0x65441581c3032a 0x24fc06181150166) (w 0x2374495894504ea 0x65445f828a822b 0xf9c23680b30186 0x45419c833f0cda))) (q (q (w 0x1aa08ac11307aa 0xef41c1852f02d6 0x3fc48c83fb0232 0x1f84076803d101e) (w 0x117413a82e50306 0x104420381130c7a 0xf9c1a483e5073e 0x18fc46e864b07aa)) (q (w 0xfea0e1c459022a 0x40c2b5803d0852 0x70c3f0844701da 0x1e2430182e50306) (w 0x10441cf87070ca2 0xf541f283e7080e 0x18f4325863f08ba 0x3b646e8113022a))))) (q (q (q (q (w 0x1f4c0c182ad029d 0x7f422e82e50516 0x3b405980c30c06 0x3b608a81130c7a) (w 0x23c2089c59b0841 0x18c436241158926 0xab627487e88387 0x104c2b487030b5e)) (q (w 0x16de27484fc8853 0x69c0ee81ed038d 0x2332318c8cd0ef2 0x11fc1df83830aae) (w 0xce431b466d893a 0x15a42148112901f 0x1af424983709057 0xef402e80650e7e))) (q (q (w 0x40c1fd811b06ba 0x101c1a28339073e 0x3b41ea83e507ce 0xadc156484191ba) (w 0x14943bc8942855b 0x250a179c54d05e6 0x7cc2a4800d034e 0xa6c27141ef83de)) (q (w 0xc6c14e815e917f 0x914425809505fe 0x11f427784e2853b 0xc7c08b89030532) (w 0xe442a5829d0642 0x18403385330a46 0x1a040b6887b0202 0xfec0f783830832)))) (q (q (q (w 0x31c05c888305e6 0x100422483d504ea 0x40c46e83fb077a 0x7be1ea80ed1082) (w 0x70e36f81c30c39 0x1f8c27182590b29 0x45c481829908fa 0x1fec14e8321063e)) (q (w 0x5b4080853300ce 0x16041f1834d06fa 0xe44291854b05e6 0x31c1ea83fb00c2) (w 0x21ec13a88830172 0x3b40f784490d02 0x40c1fd83bd1082 0x77208bc8dd07aa))) (q (q (w 0xa3a0f7c1db0ef2 0x112430e829d85ca 0x210408b80c30166 0x8431b411791ba) (w 0xef4010873e85e7 0x47a277c3fb0236 0x101c27745338042 0xf941f3839f0dca)) (q (w 0x192c31f810307aa 0x18f2076c11701da 0x180a228c11708a2 0x3b405980c3053a) (w 0x19e2076c11708a2 0x45e24d84a110e2 0x20a4425892f063d 0x13be23f851488a3)))))) (q (q (q (q (q (w 0x1656143820f095d 0x1c0a1c0c3810841 0xcec4328827077e 0x21061af87028c97) (w 0x10f4081877d0231 0x23741ea83e50822 0x246629185668efb 0x24ae06484490cd5)) (q (w 0x1114272891f0705 0x24ac46e492f887e 0x2332076c77d01da 0x15641e185510902) (w 0x76c0ef82250e06 0xaf40d082868efb 0x145420189208343 0x248629183010a26))) (q (q (w 0x219437182310c95 0x24ae3c185ea8c97 0x5f407186090fc1 0x1954304c6070cfe) (w 0x1054209892b0f06 0x117420880ed0806 0xc6448b83009257 0x11440ba814700d2)) (q (w 0xe0c2c6852f1096 0x174a0a3c8291146 0xd7c33b45d3858a 0xe0c1ea83f7122f) (w 0x12445181070a4a 0x24fe1a483d507ee 0x228c2b481470225 0xefc18388e68227)))) (q (q (q (w 0xe7c076893f0226 0x1b941ea83f70092 0x20e41b241138692 0x16442928587014e) (w 0x219427283bf0706 0x24ac08981478092 0xfdc1f2839f1146 0xf541f383490dca)) (q (w 0x149449b89028227 0x116427180a70a46 0x8ac16a83189073 0x7640e381f103da) (w 0x118c466806904a2 0x138c2b885570a5e 0xd9405385850b16 0x12445188390722))) (q (q (w 0x1044304839f07ee 0x115a16ac5ff08ba 0xb54302857182fa 0x100c20a84130bfe) (w 0x1b9407683d506fe 0xe0a16ac3490822 0xe7c45186098f4a 0xf9c1a4804907ca)) (q (w 0xd7c36747a587aa 0xf941f382d50f4a 0xf541fb86e50226 0x17a438385fc8227) (w 0x35c03885ba85ab 0x1c1c3cc81270256 0x1e9637280fb030e 0x1e9441cc71908ad))))) (q (q (q (q (w 0xb5618880ed05aa 0x187407182e50fc1 0x51c2ff866b030e 0x44c16a87890826) (w 0xfdc37280ed1146 0x11741f2839f0822 0x44e1ea83e70692 0x138c053800d1269)) (q (w 0xd2408984a1093e 0xfdc02483e71146 0x138a089c6e507aa 0x100c3f9836508f6) (w 0x5d4034414786fe 0x10841af84510c62 0x14bc2cf81470e7e 0x15ec2a785830a9a))) (q (q (w 0x29c2bc85810afe 0xe7c4518637069a 0x1b941ea83f70092 0x14be24984d485ab) (w 0xa40ef82430229 0x17cc2fe82d50042 0x76423f81c685ab 0x13f41c1820d0aae)) (q (w 0x7b412582c5077e 0x104c325886509ca 0xe7c451882905aa 0x1b941ea83f70092) (w 0xb56083863683db 0xf941f381ed0bfd 0x20dc48641ed87aa 0x1cfc01080290af7)))) (q (q (q (w 0x17f42098865077e 0xe7c20888a31132 0x1b941ea83f70092 0x17ac2ff85f30bd2) (w 0xf541f283e703da 0x167e071871483db 0xe7c16a47a58c0e 0x1f8645182d58092)) (q (w 0x22661ea83f70dca 0xa5c17e84ef0ced 0xfdc07d88e7837a 0x51c420490387aa) (w 0x15442ae855b038e 0x92c42585890ab2 0x76c11289031052 0xc010802903be))) (q (q (w 0x1241cf88a31132 0x51e37283d507ee 0x582420c4150385 0x2540b4813305fe) (w 0x1c0c2cd85370842 0x25645185690706 0x5a417f813102c1 0x15442cb85590842)) (q (w 0x2541e0835f119a 0x76c11280491082 0x19ac0ef824b04a2 0x1f8401080290d02) (w 0xf541fb839f0dca 0xadc4154095828e 0x16da098c4130e06 0xab42ac4537856e))))))))) (q (q (q (q (q (q (q (q (w 0xd7c46685510b3a 0x76c112824b0262 0xe7c010802903be 0x1e24024868105aa) (w 0xf9c4518147012a 0x1b941ea83f707ca 0x11f40f740958226 0x100c2c084e30a9a)) (q (w 0x18dc39f834d014e 0xbba0a3c049073e 0x20e40c383350f7e 0xab601481df0486) (w 0x1b9420880fb028e 0xf541fb835f0622 0x138c23d87f2828f 0xbcc39f80a70806))) (q (q (w 0xe7c1af81470042 0x1b941ea83f70092 0x153c2a68630828f 0xab41a685790b02) (w 0xe7c20880fb0622 0x41c17942ad8092 0x1241cf8147055a 0x51e37283d507ee)) (q (w 0xab633587070dbd 0x51e45181470822 0x161c014883706c9 0x21941df85910e7e) (w 0x1b941ea83f70092 0x1874071829c85ab 0x228c16a82ef8cd6 0xb560a38413073e)))) (q (q (q (w 0x1cfc1df886505dd 0x1e2420982d50042 0x228c0f68095028e 0xf941f3839f01da) (w 0x25608983d507ee 0x1b5a089c0e30e85 0x25604a8147904e 0x19fa0f6c5251241)) (q (w 0x70438142d58f4a 0x167c30e454d86be 0xb5616a85ea8a9f 0x32c20a841b11d9) (w 0x7401281de8b2f 0xb5448b85968b3b 0x28c27886791146 0xf541fb8049012a))) (q (q (w 0x15ea16ac0ed0dca 0x24c41df801d004a 0x107420c841310ca 0x228c33c82d50cfe) (w 0xfdc024809501da 0x13ba16ac6e507aa 0x15742a988cd060e 0x16740ed82450496)) (q (w 0x13be024801d004a 0xbdc0a2814b0d21 0xb54413882909de 0x12404a80ed1146) (w 0x52e37283d507ee 0x4c216ac54f0bfd 0xd7c23e86d7033e 0xb5436f84190d9e))))) (q (q (q (q (w 0x16740ed82450496 0x228c498801d004a 0x1a22a7c3d507ee 0x71c42581dd0136) (w 0xd7c0b0830305fe 0x7cc2cb83b70782 0x148c006852b0aa2 0x5140a481410a36)) (q (w 0x28c451854f0196 0x1b941ea83f70092 0x128424f84e28293 0x52c0a48680876f) (w 0xa3a0a5c09501da 0x19b4432449f903e 0x228c24f84190826 0x940ed80490166))) (q (q (w 0x9d404a8931003a 0x3b437283d507ee 0x16a224fc2750296 0x17f2295c3d507c2) (w 0x1074295854f911a 0x1b940a580fb093e 0x9d404a80b301da 0x11460b484508297)) (q (w 0x63a24fc5f70bd6 0xa440ca812911ce 0x3ec13a81f308a2 0xfdc024800d0a46) (w 0x148c24f80b31146 0xf8c01382f70146 0xfdc02488a30296 0x9d404a86e507aa)))) (q (q (q (w 0x8c42ae418f81da 0x219437182bb059e 0x91c2ae449f8f0a 0x25405987b48a57) (w 0x17f22bdc18f04ea 0x223224fc5f7093e 0x12428e849f01f6 0x228c37283d507ee)) (q (w 0x126c1ca86d2893f 0x63c2bd849e8b53 0xfdc013804905ee 0xf5437280a307c6) (w 0x25405980ed1146 0xa1a0a5c14b04ea 0x1d7a0c7c197057a 0xa0c14381df0626))) (q (q (w 0x17ca24fc0210052 0x6742bdc2b10dfe 0x7b413782830502 0xf9c1cf818f093e) (w 0xf541fb80491146 0x10442f485f70dca 0x764117855c8c63 0xc6428a827d057a)) (q (w 0x1474291884b060e 0x19b645180cf017a 0x124336863107c9 0x17dc37283d507ee) (w 0x7b2318c8290bd2 0xf9c0c7839f093e 0x3b431885ea83db 0x148c228449f8296)))))) (q (q (q (q (q (w 0x12445184ef05ee 0x198c32a88290146 0xfdc0a580ed012a 0xa1a228c6e507aa) (w 0x1fe2277c197040e 0x20242ae463189da 0x13ac1c1478589de 0x1e9628a8513077e)) (q (w 0x77c26f884505e5 0x15740cb8283050e 0x18c43c287a50616 0x14741f283e7073e) (w 0xf541fb80490a4a 0x209c3c2c8a30dca 0x1f8637f86748f7f 0x145427583bf1141))) (q (q (w 0x15fc1a647f98a26 0xc063b887f90602 0x6740cb82b10fc2 0x1efc13782830502) (w 0x209c27883f71146 0xf941f3839f0822 0xac437f477187aa 0xd240f682870cea)) (q (w 0x10443b880030336 0x12445183e507ce 0x209c37283d507ee 0x5f421a84568ee3) (w 0x1f8606686070f7f 0x209c3f088290cd9 0x1b941ea83f70092 0x127e24f84510ee2)))) (q (q (q (w 0x2cc2f480fb024d 0x124c1b647718dca 0x17a438c87708fc3 0xc440a580ed012a) (w 0x16542c94771893e 0x16d41a68595833a 0x12445185250b02 0xe7c27886e507ee)) (q (w 0x20261ea83e507ce 0x66c1a4857b050d 0xf9c37281071012 0x15ee1ea83e50822) (w 0x17cc0ce86230be9 0x129c21a82ed0dfe 0x15ec06685e3110a 0x7f43c9457b81da))) (q (q (w 0x17b40c6860a8dff 0x7f43c7418d87c6 0x15ec3c9c1870f1f 0x1dba24fc771093e) (w 0x2542f48451030e 0x1b9407d814b01da 0xfdc180867e8297 0xf541f283e7073e)) (q (w 0xae43254301904e 0x9bc14083010826 0x66c0ce81970f0a 0xf9c1cf83f71146) (w 0xc0641383d507ca 0x19fc20982cb0c95 0xa1c137826d03da 0x228c41383010506))))) (q (q (q (q (w 0xe7c37283f70092 0x7b61ea83e507ce 0x1b4a180c1070dc9 0xb4a228c49d10ca) (w 0x11fc2a68865082a 0x14842a9856f119a 0x9b411284ef0aba 0xa0c14381db03be)) (q (w 0xfdc024819b0042 0xf941f3839f0dca 0xc043c2447f87aa 0x228c0f6831108fe) (w 0x104c20541ed88a2 0x1d140ae83bf0b22 0x57627286e310ca 0x1144318866d0cfe))) (q (q (w 0x12406780bd0a3a 0x5742a743019146 0x33c05e851d0602 0x3ec45181ed0166) (w 0x1b941ea83f70092 0x3b424f814b08a2 0x5763da85e88297 0x143c45e83bf0b19)) (q (w 0x7b641384db0ebe 0x15742a685531199 0xa64289430183b6 0x67431b445189da) (w 0x11fe1cf88a30336 0x23440ef449f8092 0x148c2ae884b0492 0x153e02488a30a3a)))) (q (q (q (w 0x14d41bf84051135 0x94418983150602 0x76c0ef82251096 0xa1c136854f0042) (w 0x228c0c7849f0506 0x12ba189c049073e 0x18dc2c9884509f2 0xf9c1cf85250b6a)) (q (w 0xf541fb804907ca 0xa0c26f82870dca 0x105420982d286ff 0x89429083010ade) (w 0x840ed81df09de 0xa0c143826d06fe 0xe7c451831308fe 0xfdc02483e507ce))) (q (q (w 0xd32169c6e507aa 0xe7c21085a10afa 0x15e41af845a8627 0x13dc271834d0e7e) (w 0xb4a189c39f0626 0x25436b86e5020e 0xc5a04ac14b01da 0x77418188d102de)) (q (w 0x148c28e884b0aba 0xbfc15342d39146 0x138c1cb847d05a6 0x148c1ea8403080a) (w 0x67406788a3017a 0xdfe13e827b032e 0xb4e45187e305a5 0x1a021c0c37d0701))))))) (q (q (q (q (q (q (w 0x164222dc5ff111a 0x14aa23fc4190826 0x124c23a449f849a 0x84416944ef8962) (w 0x148c13682791096 0x23440ed42119146 0x14742ae849f044a 0xc0c2ae449f9146)) (q (w 0x23440ee42ff85fe 0x15740b08091045a 0x5a418b82b5027e 0x246451851d05fe) (w 0x5042cb83c102c1 0x1f8433a4141828a 0xc6418181c682c3 0x9b413c884b03b2))) (q (q (w 0x131c49282a6856b 0x212c0aa83910607 0xc6c1bc81d3048a 0xdfc17f84210632) (w 0x14740cb827b04fa 0x16fc05180cf0a46 0x228c00285a50702 0x24e218bc0cd0092)) (q (w 0x9e4190437f86f2 0x234423e816f09c6 0xf0645181df03b2 0xbfc159826d054d) (w 0x10141e0824b1096 0x228c291851d0806 0xacc42586168807 0xe94108827f057a)))) (q (q (q (w 0x148c2018421074e 0x228c1bf83910702 0x169406683d5062e 0x28c02480cf000a) (w 0x16dc42543179146 0x1ff417f84ad0632 0xad413f438189e2 0xe0c1af8381032e)) (q (w 0xb0442484190ffa 0x148c28e831709e2 0x146c2a880050b6a 0x228c0518049019e) (w 0xb0415e84ae862f 0x6742f6860b08de 0x142da83e1062e 0xc0a18bc8a30092))) (q (q (w 0xc6c0f881d302aa 0x9f417f82d30632 0x28c28e819704f6 0xacc2a741559146) (w 0x84413f82d3857a 0xe841d1839102aa 0x33c31b837906fa 0x228c00285bf0146)) (q (w 0x212c1e041558092 0x9fc26d826d056a 0x5540ce881305a6 0x148c1ea831707c6) (w 0x124067851b0aa2 0x7620aac8a30146 0x84645187e3093e 0xad605980fb08b5))))) (q (q (q (q (w 0x1b941fb814b02aa 0x5561ea80ed012a 0x24417f87c71095 0x5a445185230a3a) (w 0x92c16183208123 0x5a40f9809105a7 0x28c4518931001a 0x1b941ea83f70092)) (q (w 0x173c0c28732801b 0xf8c12881490bd2 0x3b400680270b3a 0x25407d80b30296) (w 0x360aa86e507aa 0x17fa048c2b50dc9 0x3b4048414985de 0x3600680950296))) (q (q (w 0x19d2048c3a10a05 0x16d42ca40958f1e 0x52e1a4826f0a4a 0x17fc30e817b0e91) (w 0x1414362415583fa 0xf541f284110dbe 0xad60be845283e7 0x186c21e817d08a9)) (q (w 0xad2177c5fd019a 0x17fc36f861d086a 0x10f407681f3019a 0x168c1bf41f3801a) (w 0x12bc40582bf0b66 0x101c0c7828708de 0x6741ea83e50b26 0xfec0218940856b)))) (q (q (q (w 0xe0c00283038212 0xc5e1ea84470882 0x6340ce88a3068e 0xbbc0ce881307aa) (w 0x228c00682b5031b 0x320f9c1f301da 0x19d20f9c1f30892 0x14142f98095030e)) (q (w 0xad60c38454812b 0x104404a867f0bfa 0x25621e83d507ca 0x25406681550d01) (w 0x11bc0a540958892 0x6741f283e70506 0x2540ce8303031a 0x3b4451800d03e6))) (q (q (w 0xcc45b409587aa 0x65c16482868297 0xfac137852482ab 0xf9c2c982830692) (w 0xf54223819d07ca 0x10fc48e418d9146 0x63c28b887283e7 0xa0413782870336)) (q (w 0x16bc12285208593 0xfc02384ad03ba 0xb2439f83bd07f6 0x66c26d826d09fa) (w 0x63c14382810ffa 0x1b5a164c4f10582 0x111c1c142ef8892 0x9bc29282ef06fb)))))) (q (q (q (q (q (w 0x111c30443819146 0xedc140831307f6 0xf9420c87cd0702 0xf5445183e7080e) (w 0x15fc2d987e88703 0x65c26d8277069a 0x15fc1cb42778606 0xf0c0238487069a)) (q (w 0xc4c39f84e307f6 0x9dc1db828109ee 0xf9420c87cd0702 0xf5445183e7080e) (w 0x61c3f287d084ef 0x12742fb86790dae 0xc4c180877c8627 0xac41658243044a))) (q (q (w 0x76c0ef84df04da 0x66c0108283050e 0x106416482770002 0x228c1f283e7080e) (w 0xe8418b427787aa 0x136c1f085010936 0xb26451827b04f2 0xc0620c88a3062d)) (q (w 0x9e416483e30ffa 0x9dc1ea84f104f6 0x9ee13e850284f3 0xfec11681590135) (w 0x23341b281d900d2 0xb2c2b08211093e 0x148c13d827f0572 0x146c2a885170a52)))) (q (q (q (w 0xe6c1d083a31146 0x16042c5834d06f2 0x2f406788a3000a 0xf841ea8279076e) (w 0x33c39f415984ee 0x16cc25685028423 0xf84067834d0afe 0xf54181827d032e)) (q (w 0x564181827d0122 0x25413b83d507c2 0xdf20acc0ed001a 0x10a2116c8a3000a) (w 0xc8213dc419048a 0x9ec0adc31902b6 0xedc451844704f7 0x5e40af42c987aa))) (q (q (w 0x1c0c09a8247044e 0x7742c784e309d2 0x10c0258361008a 0x150c2a0810907f6) (w 0x11fc1db88a30706 0x10041ea83b71146 0x8b416484470832 0x1064180819704fa)) (q (w 0xedc0ac83e30802 0x3b413b80bd04f2 0xf5404a87cd001a 0xc0c18b818c808b) (w 0x1140ce85271026 0x25400688a307aa 0x256223847e808b 0x4d622482ad0d01))))) (q (q (q (q (w 0x1044210814d02d2 0xa6c451856d0b42 0xc0118567054a 0x16342b48579069a) (w 0xf9c1cf84071146 0x3422383d507ca 0xbbc006414d808a 0x41c054414d829a)) (q (w 0x4cc418412f825e 0x77c0e0824b1096 0x8401188cd03b6 0x5a409785250052) (w 0x16341c188a10aaa 0x8e4518447073e 0x77a097c1750641 0xedc0114159841a))) (q (q (w 0xf9c0068407029a 0x152a011c3d507ca 0x11c0f7834d0afe 0x41de83fb007e) (w 0x4d20bcc0010e7e 0xe7c0bc80230822 0xedc1f3840707ca 0x228c0068045029a)) (q (w 0xd84496402387aa 0xc0c084877907f6 0x161405d80cb0b2e 0x16342b588a10a96) (w 0x70c20d82ef07aa 0x19ac22384011146 0x42c08685ba826b 0x111c013873e829b)))) (q (q (q (w 0xf2c26641798882 0x12c424987e10fea 0x5e41cc86c5084a 0x1b7c45186d7116a) (w 0xf5409a83e3068a 0x6360ca8302826b 0xedc05289190522 0x65e05988a303ea)) (q (w 0x11400684490269 0x7f410140238046 0x70e0fe8726826b 0xb720fac1fd05c1) (w 0x7f43ac420383fa 0x91e0fe82d8845b 0x1e6a13bc1fd0e95 0x7f43ce427983fa))) (q (q (w 0xa960fe87ca84fb 0x4a156c1fd0e79 0x7f43ca401383fa 0x5e0fe80168593) (w 0x215a00cc1fd0031 0x7f43a442d983fa 0x8d60fe823485bb 0x8a0fec1fd04b9)) (q (w 0x198a12ec1d109e2 0xfc0f74197832e 0x57a023c3fb008e 0x11a09fc13f0286) (w 0x14f42b48549077a 0x406881970a72 0x1cfa023c8a3000e 0x57e01381439146)))))))) (q (q (q (q (q (q (q (w 0x116c0c387990e59 0x11520f7c6810bfe 0x1140f785e90e32 0x744006843d01da) (w 0x74400684490166 0x34224868083df 0x1e240a442e183a2 0xb840e8804501da)) (q (w 0x4c2e4414983de 0x7440a4802283df 0x5260e8800d0892 0xf8c28183a102f1) (w 0x32c20e82c7032e 0x228c022800d07aa 0x2420cbc14903a2 0x228c14781790562))) (q (q (w 0x42417b40918166 0x1f8432f41799146 0x5e41fd835d0122 0x65c0768045001a) (w 0x7441f18027068a 0x92c0ad409187aa 0x11f41cb415b84f6 0x212c0d384e303b2)) (q (w 0x56c15b82c509ee 0xef423f858d0a8e 0x1d7417b80a507f6 0x3b4451804507aa) (w 0x74400684010292 0x111c098415b8832 0x1674098c2450496 0x100420c804702b6)))) (q (q (q (w 0x11400683d50122 0x5240e880ed1146 0x1d0c3fe4047832e 0x97402280470cc6) (w 0x1cfa023c0b303a2 0x101c1f388a3088e 0x11c1f28419001a 0x77a048c1d107aa)) (q (w 0x1e2401480210262 0x11c1f2841907ce 0x744451800d0292 0x1852048c09107aa) (w 0x17dc33187fd0226 0x97402280ed0122 0x8c0e880470f12 0xfc1fd402383a2))) (q (q (w 0x89c496403f83ba 0x246c084813f07f6 0x1c0c2c3851d0126 0x246427140478b22) (w 0x1294233845f0606 0x11c28140918812 0x1474181819908ce 0x24422382bb0b22)) (q (w 0x74400688a3008a 0x8c29380cb0176 0x11e15d83d507c6 0x762048c84505a1) (w 0x15343818093902e 0x24e2a680928227 0xfec1de81131219 0x119c255830305ee))))) (q (q (q (q (w 0x212427f850309d2 0x3b44518045001a 0xf8c1a4852703a2 0x242089c02307aa) (w 0x243422c84e309d2 0xfec0688007014a 0xe0c0bc853b0aea 0x1d72098c8a30b22)) (q (w 0x117c18184e3014a 0x228c20484a508ce 0x4fc2238130827f 0x3402280ed0226) (w 0xd24293804703a2 0xf9401183d507c6 0x1164486404787aa 0x34400380a509c6))) (q (q (w 0x16440bc853b07f6 0x111c27984011146 0x23343c385548263 0x74012819f08b2) (w 0xf543ab81310002 0x107420c800d1146 0x74407680450046 0x2432098c04707c2)) (q (w 0x1c05183fb077a 0x3420088a307aa 0x13e423484590832 0x8c0e8804707c2) (w 0x14e422385688293 0x13e4406814901a2 0x3420088a30262 0x114011841d0832)))) (q (q (q (w 0x4c602381d101da 0x764117822b0fa1 0x23320a4c4e5100a 0x74012819f08b2) (w 0x1582000c0d10002 0x12ac27182710126 0x9622c846b09e6 0xf4c05481570135)) (q (w 0x13f4034823309b6 0x70404881dd0f76 0x116400381f1102e 0x13a445f85b68127) (w 0x119c04580930e06 0x243422c80250332 0x15d4298859907f6 0x16342b481070a5a))) (q (q (w 0x100445185910706 0x13cc3f6408b800e 0x34223808a8127 0x4c41f383490832) (w 0x114023841d07aa 0x22e01181d101da 0x164428e891b0d9d 0x111c01183491146)) (q (w 0x106400684010116 0x11c1ea813107ce 0x119c012408b83a2 0x29c04883fb09fa) (w 0x24622c84e304e2 0x189447c84a30ac1 0x118c0a481c703b2 0x29c04984e309fa)))))) (q (q (q (q (q (w 0x1c048890d07f6 0x228c2c685bd09ca 0x13f414d82728123 0xc0c231846709c6) (w 0x155c2ba80910a4a 0x22c22284e5125e 0x106409883e70692 0xf540238401083a)) (q (w 0x7444518045001a 0x65440940478046 0x22e07182e50516 0x185420e85a90dad) (w 0x17dc33186790116 0x74402280ed008e 0x772023c4f10046 0x14b4425824900d2))) (q (q (w 0x15342c8858d0e06 0xfec1de8069921a 0x22e45180070146 0x212c1de81bf007d) (w 0x14e429f85690a42 0x22c45180d10eba 0x44c1a482c5027e 0xf5437783e31006)) (q (w 0x149c022800d01da 0x1a201fc1d10046 0x66423385371146 0x41c1fd890d004a) (w 0x1c20088a30b1a 0x3407683d5088e 0x11c01f81d10a4e 0x212a034c0230692)))) (q (q (q (w 0xfec233892d0a6e 0x1474084891b0606 0x111c2c8858d0b0e 0x228c1ea834900d2) (w 0xfc20080230a4e 0x1a60e8800d008e 0x1164012846108d1 0xfec1de858d121a)) (q (w 0x100400380a3014a 0x14ec2a98000800f 0x1a41f38007012a 0x3b4451804507aa) (w 0x11c01f80230a4e 0x1572000c1d1001a 0x147449981d90456 0x119c2558303093e))) (q (q (w 0xf8c28180bb0196 0x107416382bb0f12 0x3b445183d50002 0x60e880470046) (w 0x107415887a30c29 0x204c3ff87fd032a 0x3b400085f70cc6 0x13c401181d1008a)) (q (w 0x1e26d84fc8003 0x1472000c0010dbd 0xb5405d8291031a 0x228c22384410b22) (w 0xf94059800d01da 0x7441f183470692 0x19ac000802307aa 0x3422481d1008a))))) (q (q (q (q (w 0x104445a400183a2 0x74400680010047 0x6400b85c48003 0x1b5c00040258026) (w 0x60e8800d0892 0x3600080ed0bcd 0xfe17281830df9 0xf5401f87630c39)) (q (w 0xfe00686810bfe 0x11633586650bfd 0x112023c255048d 0x1dda01fc3d5007e) (w 0xf9400086530166 0x1a601f83d5030e 0x22e042849906ed 0x2561f18091868a))) (q (q (w 0x21434b81930251 0x18f41ea80948137 0xfe01f80690002 0x1a600c801703dd) (w 0x26a04ac0010ca5 0x2241d4409b87aa 0xa940fe87a68113 0x1582054c6fd05b6)) (q (w 0x69205dc80304b2 0x89c18d40cb88ce 0x140a05dc0bb0642 0x10c1fd40d18582) (w 0x136c13f40ed8a4a 0x17f43a385e88213 0x40c076887a8227 0xc62076c3d50172)))) (q (q (q (w 0x4c613f88df040a 0x4fe15982bd0ac1 0x111c076c0ed0705 0x9c403803f0293) (w 0x56e37783d507c6 0x17fc0ad83470d89 0x1bbc059800d1176 0x180a0adc3d507c6)) (q (w 0x58c0be80bb058e 0x10f4000878708aa 0x56c04d803f100e 0x1dda05dc6ef0166) (w 0x1d0c281415b82fa 0x1bbc05980bb0742 0x2ee22083d507c6 0x136c06882c109f5))) (q (q (w 0xd1c0a481130bd2 0x1bbc1f18027100e 0x5261ea80bb007e 0xef41e184810be9) (w 0x44c2f484d70422 0xfc1f188070dde 0x44e0a480bb07aa 0xef41fd81050c6d)) (q (w 0x201c08980b901da 0x1bbc1ea83e3004e 0x1aa076c149007e 0x21ec2ae85290492) (w 0x19841b0851d0a2e 0xb1445c85e90172 0xe8406885030bd2 0x200c403800101da))))))) (q (q (q (q (q (w 0x1bbc1ea83e3004e 0x1ae22080bb007e 0x119c076c10909fd 0x26c31d80d10582) (w 0xf0c24086488137 0x212426b8211077a 0x34416083a109fe 0x1ac04d88070c76)) (q (w 0x2cc1ea83e30176 0x44e000803f0dde 0x140c3bb817d0fb1 0x111c220815f0742) (w 0xf541f180bb0136 0x401f86ef0166 0xfe36f806b0226 0x1ae24a84b108e9))) (q (q (w 0x2cc06187150c39 0xfc1ea85ff07ca 0x26e22c846c807f 0x1cb43b988bb0cdd) (w 0xf5401f809511d2 0x178c06685e8807f 0x3242f940958e9e 0x126426a40bb8cbe)) (q (w 0x3340ad861c8227 0x11433583e50166 0x41ea803f0ca6 0x1160b28118807f) (w 0x49a0a4c0b311ed 0x248a0c6c7990fb6 0x17c08e419386ba 0x69e086870a832f)))) (q (q (q (w 0x6fe12b825f0269 0x1120e3c10311ad 0x5f430340458206 0x8c01f41ef830e) (w 0x60c17686fc807f 0x846059888683e3 0x19da117c0fb0dc9 0xf5437c834901f2)) (q (w 0x6400b801a81f3 0x40c2f542338026 0x96640b831c84ab 0x17a212ec1030bf9) (w 0x3ec443425f91ba 0x9ee24c84d284e7 0xa6e46f82b30ac1 0xbfa117c22f1165))) (q (q (w 0x5bc190831b049e 0xf9a09fc249027e 0x4d2124c3d50122 0x23742ff424f861a) (w 0x1e3430e42d1807e 0xb860c3827c85ab 0xfda177c34911d9 0x194a0c9c3d50326)) (q (w 0xd7416880011246 0xfe01f83d507ee 0x18ec00681870319 0x214a168c0b30002) (w 0x21d217bc00d030e 0xbdc21e86e501f6 0x3416881870f32 0xfa168c0010c76))))) (q (q (q (q (w 0xb4431e42f78892 0x5742fe42d18002 0x654475415d8bd6 0x1264464827a85ff) (w 0x8b4147430184ce 0x2cc14b81c90627 0x1b9407d86e305fa 0x23740ae4317807e)) (q (w 0xb4417b83170166 0x138c23d839682bb 0x11442db82a10126 0x2432049c4e50a1e) (w 0x41c0f684e308f6 0x143c1df83390092 0x104c1f383d507ee 0x139437786e50832))) (q (q (w 0x23aa18bc03f07aa 0x17cc2fa850708b2 0xb9c41188c5032a 0xc5c16888dd0bfa) (w 0x17ca0aec2f702ba 0x23742f542ef85de 0xbdc12f82f702ba 0x93e187824e82bb)) (q (w 0x1ee212fc2730dc9 0xf541f383f7068a 0xb4412f80b30242 0xb4411782f702ba) (w 0x7a2090c2f702ba 0x1a420aec1e31252 0xac40c6822f82c6 0xb0c3cb418d851e)))) (q (q (q (w 0x145418d83bf121a 0x10541cf830702d2 0x38c37783e70c06 0xfdc024818d0166) (w 0x3417b88290dca 0x48400083d50c7e 0x31c292418d807e 0x1c54308425f8172)) (q (w 0x6bc27742738d86 0x14941c183470be6 0x78a161c345004e 0xfa168c2ad046e) (w 0x8c426243178f86 0xbdc0c9818c863b 0x1fe422c882c869b 0xc1c0a085f50be6))) (q (w 0xcec0c688bb0dd2 0xf8c1a683f70092 0xf541f380a30166 0xbdc18b803f0dca) (w 0x1418242 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,15089819494550180372486),(3,68726724984883),(4,761196308224704645),(6,6198790622437203173461),(8,10201784453),(9,119860593524869),(10,954862087519248519),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,778333),(18,119860593524838),(21,61661710828967140980301966),(24,108312164221061),(27,125359158239381),(31,4649124500410815144021),(34,47830702170132),(35,869298643810984093),(52,981897982156111924),(53,1139536612960837796),(59,117111277101189),(68,32644391690834856225513489),(69,13154721945),(70,923324245609709713),(71,14966907014),(72,11342651461),(73,67128589962671338353355842272172171323),(74,810733705034899477),(77,468430992873914404),(84,139101174309024),(93,8412526029114077519893),(95,14942159953224739758086),(101,88255606532848564664836100),(104,563009333223759925),(105,8560081978854747472005),(106,207993875794555023565875363844),(112,87971467567237),(118,563000534983155748),(119,120960574529669),(124,174368838528742822012710262073969672341859965069369350),(126,46731391868947),(128,14647097636780345917465),(132,67623992074276),(135,12617949317),(137,15839133865),(138,16980418736),(139,105561505751093),(144,36573917221508354666922036),(151,292766964349378577),(152,16616688747296235092697038377055305734),(153,262466865186185465618499870747),(154,12483674284),(159,14906752695288235204625),(160,448170868138529167868149923892),(161,32040223973969267557703684),(163,876638),(164,81919455272985),(165,98967322140813),(166,1134991228871409788),(170,238715522013962260),(172,4021858608821228085256),(173,92919269892244),(174,54408155911284314405404804),(175,32040223973969267557703701),(176,891820491244601408),(188,26296055164115835592810500),(198,448185073570320978517477204020),(199,292763115857453076),(200,139103791849648),(201,761192455974084693),(203,144128933447737351),(207,3837377684775725506565),(208,454899300049461268),(209,10773132750418941878276),(210,10773348923201055662084),(211,104464947290247),(223,12483698857),(225,13356277920),(226,32038674249289998237229062),(227,47832312815641),(231,855781247254970502),(246,2576098779594782961553203148513298),(247,88520954216476),(248,139101174309021),(249,123315119551120691188826178),(250,139100905914525),(251,1806001728584532012),(254,106115355779241),(255,864795044384989340),(256,959372833770766469),(257,103915996954781),(261,1012666085185398941849200246788),(264,92919001432085),(267,139100369068205),(278,106115557138606),(279,88519209394236),(281,981897982155915292),(282,16980123793),(291,106115557081245),(292,761192455504306196),(295,12953575596),(298,864774697177841687),(300,257522661737749244834262409248),(302,1134990677303287831),(303,15089819494548301324294),(304,131400163344446),(306,7121298999746523037841),(313,8412530530516292370460),(315,1135037963552194764),(316,106114684551325),(317,15973351593),(318,12953493664),(322,869299194304995488),(333,4504894826443449099792238202545015585224409094),(334,106115020071060),(338,139101174472878),(342,139100905971886),(346,14899749017),(349,68725651234845),(353,189333611215188024820716855208807710244579543913480198),(356,9335079428127093751968),(360,626455393059973521956687609992),(361,292758717542432797),(362,5755951673275744690201),(363,1031430430090764457),(364,12953534641),(366,12953321629),(368,12953493657),(375,2542491861925675540208705117369846393477414918),(376,139102986346669),(377,30225949706249592599814150),(379,4464589504579193462869),(380,9298023808193998979227),(383,1067443828376248418),(384,13154918569),(385,3837314625581896466439),(393,106115020210324),(398,1648378493358686271),(401,959354691828908165),(405,761196308224721044),(411,80273342496835),(416,108311694327940),(417,109411205955716),(421,1459212463857246212),(422,448180540098497423658072055860),(423,1745101),(429,1026937276964839556),(433,1468220762757849094),(434,1468229558850871302),(436,13826056326),(447,1567320846287626268),(449,15053020595190753755202),(451,112709740839044),(453,14765531281),(454,113809252466820),(456,30830486412040401280090116),(457,120406322233476),(458,69827377856604),(462,563017030409265229),(469,815235655193903188),(470,1067480670338187462),(475,7181320242),(482,38387453479846891496267846),(483,15369732309),(491,50583642480708),(492,262468981064678267941168398340),(500,262473817100029646078455365636),(501,15053034108739421585474),(537,122059549311133),(539,139102985756733),(552,69825297096763),(557,675621316422271000),(575,119688268305299409180672066),(598,1639370194458083372),(603,14899421329),(606,1135037413527748780),(610,1648378493358686254),(613,16040706222),(615,184665178586120209),(620,69826371051545),(627,15089828501747556081668),(642,16980418780),(651,1751936540138848260),(652,382835107532316680),(653,1769950938648330244),(654,1787965337157812228),(655,414377898519330836),(656,1751958533056086060),(657,1823994134176776196),(658,1842008532686258180),(663,15839568048),(665,310765968152494085),(675,3252517),(684,1769972931565568044),(685,1787960941393371154),(686,1783483730447679532),(687,120897083408414749952999442),(688,1819512527466643500),(689,1842030525603495980),(696,14765236377),(697,307041168527758110209454997532),(699,120960573808661),(703,3318085),(705,3187015),(708,3318087),(710,14942340130748496445506),(712,14610298737421724516418),(713,3984965149811403989012),(719,139100368904345),(723,80273342496875),(725,1026900988382969956),(726,954843394345042004),(728,864771401797632064),(733,1134987379439861884),(736,80273342496894),(737,80273342496854),(738,80273342496870),(739,684627416702812184),(745,563017030409134125),(754,14295498909),(764,35738154827793),(768,544992186539229222),(773,3837377668281373466665),(783,14765531289),(784,544992186538844167),(785,544994935452770340),(786,563007134804353069),(787,2150098844208105591415721020260358),(788,125352446599209),(789,1026899887998705680),(790,1139516820744937641),(791,3837386693623106936873),(792,8523595835),(793,4464575992129231691817),(794,3837386660635610390535),(795,30225949706249592599789572),(796,423386199231766547),(800,127558718496904),(806,33551602663459632861003820),(812,15369674888),(818,414377900465627161),(829,69827377856572),(834,119860593524856),(836,15369183365),(837,108312164229252),(838,84122774044792),(840,69823350931488),(841,80273342496888),(845,571992890360987677),(850,454896551270432809),(857,207994783005536658841307095046),(861,14295769245),(863,8707908163810620702888),(868,69823350833181),(872,69823350931504),(874,69823350833177),(876,572025876515299353),(880,846776247090651269),(881,69827377741886),(882,51682885672982),(883,6383316631413488566420),(884,69824827367449),(885,382838957635182617),(886,51682885394454),(887,50583374045204),(888,69827377725500),(889,117110136438931),(890,120960574726297),(891,13540387581146570522690),(893,106115624304809),(894,106115489931424),(895,12953551008),(896,689132665060360244),(897,262470492037476332793191841836),(898,117110606307475),(899,139102986444981),(900,8560185559446818193543),(902,17282012711237326575327518455906025508),(903,16980025501),(904,139102516387988),(905,69827377520690),(906,139100368904340),(907,104465350074518),(908,810736453880905780),(909,1044928033289609351),(910,47834460618772),(911,707149264204234888),(912,139104194724069),(913,16040648878),(914,130857454641349),(916,129757942751401),(917,139103791587497),(918,84122774044798),(919,106114214838408),(920,563017029805056029),(921,720660063086346385),(922,274854729019115366590001463342),(923,69823350833184),(924,959376134184804486),(925,1393962650317358500624415881583126218140696582),(928,756674014751826021),(934,1067421839351357493),(935,810733700538114069),(936,184665178586136593),(937,83015275585556),(938,563017029805252677),(941,12148121748),(944,47830903496724),(946,81915763957782),(947,88516524711956),(948,68725651243059),(949,563000534983155732),(950,454896551270359060),(954,562985691106394148),(957,9298023809293577584788),(959,815239503753126021),(960,562985690770677785),(961,69827176357953),(963,14942340133497879494722),(965,562997787881807901),(966,562997787881611289),(967,16980123808),(968,562996688168656916),(969,16980123801),(971,314470321470415540720478142508),(972,99516540985477),(975,4612235513113438691357),(976,87971199107205),(978,1010197459362776192571587182654),(980,103366240837765),(981,16980418748),(982,1643872141999194156),(983,69827377684542),(984,69824827531286),(985,15973785776),(986,139101174407316),(987,125906229338245),(990,572025877857574941),(991,16979828889),(992,106113140949128),(993,69827377684545),(994,959375034069352613),(996,16980287636),(998,562996688168853533),(999,117107921592453),(1000,69827377872958),(1001,125355601207437),(1002,1044919236324032644),(1003,99517144924293),(1006,810732055700734004),(1007,17614319690374701526303005923556532261),(1008,15369552068),(1009,2150190453584585897409895756611588),(1011,38387453542906633537437732),(1013,139100838273117),(1015,468430992672219143),(1016,120960574726301),(1017,69826371084375),(1018,119860593524862),(1019,121501739794452),(1020,21104009714348093806178778924079104028),(1021,50033618206745),(1022,16912310332),(1023,8389484636),(1024,97926090784100853938855945),(1025,68725651284027),(1026,69827176046639),(1031,3689691126247949647876),(1032,3099395315889445421062),(1034,238708374383042582),(1035,468430992873758767),(1036,382828510462550021),(1037,486445941273698340),(1038,572025878461669447),(1040,486445941273698372),(1041,139101174407332),(1042,37480722140567033904218156),(1043,8523702366),(1044,69825297129531),(1046,3837377684775725842509),(1047,35738289045529),(1049,3837377657284981891077),(1050,572025876515348512),(1053,68723839295520),(1054,562985690770808864),(1055,76170185763930494244798588),(1057,69826370846779),(1058,468429893160902701),(1059,12064648055249806393410),(1060,68725584339004),(1061,14905446628855839596585),(1062,117110606307485),(1063,117110941851805),(1064,119860593524822),(1066,572025877991931983),(1068,106115489857681),(1069,2576128491667288936085707345477676),(1070,127557107253381),(1071,15570878597),(1072,117111143178387),(1073,112713230516357),(1074,69827377872990),(1075,119860458340431),(1076,3837386693622905561120),(1077,1468220762757849127),(1078,269901155104287026273338302525),(1079,906210193757602915668940144678),(1080,563017030878896181),(1083,121504558719036),(1084,127558718431408),(1085,47833118089224),(1086,87971199090823),(1087,117111209623638),(1088,1026920232118288516),(1089,5839020054),(1091,92919001432212),(1092,139102986444957),(1093,15369674900),(1094,106113140965524),(1095,292768063391268881),(1096,122060556214429),(1097,262463237744553761983627837444),(1098,130857454346385),(1099,35738289143833),(1102,15369674950),(1103,1062977070777794597),(1104,307041169708493860410606764060),(1105,67),(1106,125908376821907),(1107,10738671751),(1108,86321931665556),(1109,117110136406169),(1110,69823350874141),(1111,2398355985747239239697),(1112,1031423831812808851),(1113,92919471218838),(1117,125906229469332),(1119,549493036112388155),(1120,981901280825409620),(1121,1026913079789002789),(1122,125906699329705),(1123,47834460635158),(1124,16040919236),(1125,391859901187923993),(1127,88859885128367218314510342),(1128,19948161548430509430849540),(1129,981897982155882520),(1130,959366236768223379),(1131,29139004497942),(1132,563017029805056045),(1133,69824827506713),(1134,51682885672985),(1136,69823350931481),(1137,562985691710226461),(1138,292749920375586836),(1140,99517144965253),(1143,106114617516182),(1144,139103792046256),(1145,1044931881915957381),(1146,7822122094977765023765),(1147,47833118089236),(1148,1648378493358686257),(1149,562996686692458525),(1150,120960574496901),(1151,120960574865541),(1152,1310813),(1154,87971199082632),(1155,1463728156904374316),(1156,117110606307481),(1157,1310815),(1158,262474119257666047147430658054),(1159,13745371881480),(1160,382835107062530056),(1161,262460819671553603842240454660),(1162,68726725238869),(1164,19949416080169151068422148),(1167,563017029469773901),(1169,13288939673),(1170,554003234286264358),(1171,468430992672546863),(1181,21193959383124551851232553808641465355273320431620),(1182,6612323053149729590709282486427670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5e05183e10e75 0x11ec27180a703d9 0xc5c3778413121a 0x219448f8305077e) (w 0xcec41484e50dc6 0x1b941ea83f70092 0xb0a053c03f0242 0x17f42fa84eb06be)) (q (w 0xcec01f86e90f06 0xfdc024818d0146 0xd3409086e507aa 0x28e17b8141014e) (w 0x14941a485050be5 0x1ba418385fd0f4a 0xf541fb80490676 0xbdc053834d0dca))) (q (q (w 0x28c377839f0822 0x41c0a0803f0242 0x17a2051c2f70dca 0x64c31d40a78dd2) (w 0x29c17b80a30002 0x28e051803f0242 0xc62053c20d04fd 0xc62090c51111f2)) (q (w 0xa40654141900a 0xb0427e8287041a 0x33c28e847e8053 0x32e1f383e3017a) (w 0x1bfa0c6c1871165 0x178c38b8183048e 0x13f42558161031a 0xa42b082cb0206)))) (q (q (q (w 0x11fc2c685470126 0x3ec17e83e10826 0xd743e684e5123e 0xefc06583450462) (w 0x228c1fb804910ca 0x33c449402987aa 0xf9446c8451017a 0x12411880290de2)) (q (w 0x228c37283f710ca 0x41ea84e50dc6 0xa617b80a3007e 0x1b9407d821107cd) (w 0xa6a049c2f707aa 0x4c41b282bd0986 0x135c28a87a5105a 0xdfc3c1830709b6))) (q (q (w 0x7c42c2859b0bd6 0x146c28b85230a4a 0x33c04a80490bfa 0xfdc06480bd019a) (w 0xf5445186e507ce 0x28c13a803f0002 0x24e049802905ee 0x2542fe81f10bd5)) (q (w 0x1fe2065c2750192 0xe7c19c88ad060e 0x58617b81928263 0xfdc0518131007d) (w 0x178a098c2f707aa 0x95412e81f10206 0x5c42e8418d8dca 0xdc402e8083023e))))) (q (q (q (q (w 0xce41a285eb01f2 0x3e61ea83f706ba 0x41c258835f05dd 0x99c24c84d50bea) (w 0x40c02483390bfa 0xf541fb804901f2 0x1b94098818d082a 0xf8401482f70002)) (q (w 0x24e0b08093073e 0x3e647981bb03c9 0x20c05d849706e1 0x4fc3d285cb068e) (w 0x228c13a80cb060e 0x1474291835d068a 0xf8c1fb8049000a 0x1b9437780bd019e))) (q (q (w 0x228c01482f7007e 0xf5405180930cca 0x5f4195400582c2 0x22b42b886028053) (w 0x104400680a3007e 0x18f201fc0050002 0x34208803f0c3e 0x180a01fc001000a)) (q (w 0xf9405980cd1152 0x3ec00680a3007e 0x400286e507aa 0x1124287400185ee) (w 0x1b5c000849d0942 0x60c16e40018002 0x1bf40238278800b 0x17ea01fc17b001b)))) (q (q (q (w 0x1b72023c6190186 0x28e22480938002 0x1c5405dc7c30db5 0x1a3205ec0010166) (w 0x32e000888711d2 0x2cc00080bd008e 0x24e04980010cce 0x19f414e82e1008d)) (q (w 0x60c00640bd8166 0x1f72067c655001b 0x25444681870012 0x2cc05e8655019e) (w 0x2282049c0010126 0x1c3c36d40bd873e 0x2372067c0010f86 0x4c62fd81078892))) (q (q (w 0xb42065c0010196 0x244236413f8512 0xa34360819508b2 0x1ef436d813f118a) (w 0x1b2c03781a70396 0x407380d70d26 0x33c30c80cb0262 0x1e4436d40918002)) (q (w 0x404886dc8197 0x33e07380108123 0x2ac007810d01ed 0x3ec3d886dc81ef) (w 0x6a412741318002 0x1a4c0e58297051a 0x1b84098828f01b6 0x244000867d05ca)))))) (q (q (q (q (q (w 0x32e3da80ca81b7 0x2ac07b80cf0d25 0x19f430c80cb07be 0x1c5a067c3d50002) (w 0x3de171822d049e 0x72c15780ad0d25 0x93c38b8297026a 0x3dc087828d0352)) (q (w 0x19f430c80cb019e 0x24406d800107aa 0x24600086670126 0x11ca049c36906e1) (w 0x1c22056c4b1092a 0x32e04289230932 0xf24067c3890899 0x22c491844f06b6))) (q (q (w 0x36c218835a81b7 0x1bc2e040db8116 0x4c60c0845281ef 0x4fe1af844507ed) (w 0x586259835108e9 0x5c6212843100d1 0x11d20a0c3050281 0x5ee24b81b106b2)) (q (w 0x2cc06680290c31 0x6363d684ac8053 0x19f436e80010175 0x70c04541938002) (w 0xfc30c41c39246 0x24400085fb0f16 0xfe0c980010db6 0xfc00081070db9)))) (q (q (q (w 0x64e3e185ea807f 0xa0414182bd0349 0xf9c05e83e483db 0x28e05186e4817b) (w 0x17ec05180fb0051 0x17ea014c0010122 0xa601480010492 0xa1a051c0911196)) (q (w 0x1d9c05441f1803e 0xa4064803f048f 0x4051867d0122 0x12e4127832c8053) (w 0xac4143403f84ce 0x28e06180448123 0x164a0aac1550c4d 0x186212ac287086e))) (q (q (w 0x1e4c2fd425d8f7e 0xa26038869284f3 0x6ce1ac81b308ed 0x17d214dc1870669) (w 0x7f40f4429d8f26 0xb463a086c48587 0x191a16ec7ab0be5 0x99c14d42e18f56)) (q (w 0x123c24582dd05c2 0xa6e14e82790002 0x179c2f981fd11e1 0x191a16ec0010912) (w 0x8ec13d42e191e2 0xb6417080850586 0xb6c15280010912 0x123c14d82db05ba))))) (q (q (q (q (w 0xa7413c80010916 0x164a13cc1070477 0x1b7214dc3e50fd6 0x18b4127427984f2) (w 0x1b3a161c32d053b 0xb76000848f020e 0xb9638e85330c6d 0xf54172841b07c9)) (q (w 0x1984064824685cb 0x1b12123c0010916 0x99c16182470f56 0x41407f82e4848f) (w 0xb0e38e83390232 0x9e408382dd0ca5 0x41c12342e58476 0x41e172823b04f2))) (q (q (w 0x3e2123c48b0c91 0x91c0fe80f98392 0xb96000848908ba 0x424482d905c1) (w 0xf543fb850485c3 0x122407c874f05df 0xb9417081fd0002 0xbb416d82eb054a)) (q (w 0x9e408382dd05ce 0x123c33b41078476 0x424586768477 0x9e43d5867484f3) (w 0x19f216dc1070cfa 0x57213cc10704f2 0x7d417a82570392 0x248c39184cc82bb)))) (q (q (q (w 0x12c40bd815d03fe 0x9e433a82db0912 0x8ec31e85eb010a 0x576083867d0002) (w 0x19d40ae80c905dd 0x576083865504f2 0x8ec31e81af08e5 0x122413c86750962)) (q (w 0x574083867d0002 0x1864066829a820f 0x23dc083415d8f7e 0x8ee03d828883ff) (w 0x1db213cc48d1035 0x232c08342898562 0xa6c0ae85fa8537 0xa0a0aec48d07aa))) (q (q (w 0x9742fd429b84de 0x57212ec0c9019a 0x199c36086cb0512 0x11ca0aec66704ba) (w 0x12c408a86bf0426 0x576327815d0926 0x142212ec0610239 0xb6e21a828983ea)) (q (w 0x18ba0b0c49302c1 0xcf41ec42dd891a 0xb96104882485c3 0x2342175c3db0ff5) (w 0xcec1c842ef9146 0xbce19d82f285eb 0x24320bcc10302f1 0x10c17942f78676))))))) (q (q (q (q (q (q (w 0xc5e16688fa85e7 0x17ea195c4c909a5 0x57412481ff83fe 0xd36208850a866b) (w 0x17721adc16d0bf5 0xd960c282b1115e 0x1bbc20884570a12 0x5a4124864f020e)) (q (w 0x7fc2cf8619060e 0x7fe19a86dd020e 0x133411c82ad0f55 0x92608a84b10926) (w 0x193c08783650f31 0xc414a81e6866b 0x126404580db0072 0x1741b84031810a))) (q (q (w 0x5721bcc11d06cb 0xcd40dc437d8e1e 0x5a418382910eb6 0x1864023815d0166) (w 0x1b7408381ff06fa 0x184a0aec15d0492 0x11a124c5f50186 0xcd60ff80b30e2a)) (q (w 0xab40df81c903d1 0xcd4042828f05be 0xa424481ff0166 0x56c30c402982ba) (w 0x17ec059815d019a 0xa433381ff0192 0x18a412386468053 0xf541a683e482b7)))) (q (q (q (w 0x6fe24786ce82bb 0x56c00041ff8ca6 0x7fc00042478052 0x90c36843358052) (w 0xcd43d582b1022a 0x1b3a123c107048e 0x198219ac6c50916 0x21a6c65f0916)) (q (w 0xdfe014837d866a 0x231c1fb84e703e5 0xd141cf83491276 0xf54064871d07ca) (w 0x7ce45180010912 0x1b1c0f980310be9 0x41ef84f10916 0x7ce0148107048e))) (q (q (w 0x7cc37480310be5 0x41ef837f069a 0xc61238029020e 0x18142f480950585) (w 0xa1c0ca806a812b 0x5741f382b1068a 0x1ae258824707aa 0x4520aec47907ed)) (q (w 0x178c21a828904ae 0x2143ea888683e7 0x12c424481f302f6 0x1ac06680c90166) (w 0xc412380290002 0xf2c491809480d7 0x1414302817102ea 0x9a412b85cf05b6))))) (q (q (q (q (w 0x12c40358115099a 0x4244803108ba 0xc61238029020e 0x1ae2f9848b0be9) (w 0x924061848b04e5 0x142204ac0b300d6 0x1c3c01540cd855a 0x3ec3158297047a)) (q (w 0x47c08d816302ee 0x95c0c881e900ba 0xbc424480cd0392 0x252066c3e50822) (w 0x1ac06680b30e2a 0xc400083d509e2 0xa60148107048e 0xf7c01488e901b5))) (q (q (w 0x2b2014c031048e 0x91c0188029035e 0x22cc0be80148053 0xb92018c369110e) (w 0x67412a40958566 0x33606e8710815b 0x115a06dc03507e5 0x8740dd40dd885a)) (q (w 0x4d2083c1e511e6 0x13ac2054171846e 0xa020bdc43f07b6 0x10b41e3419184da) (w 0xa1c102832083e7 0xe140674237857a 0x8f6082825c819f 0x1422123c4391111)))) (q (q (q (w 0x95634882498562 0x15dc305425d82c6 0x15dc1434273815a 0x2042144c19d0c16) (w 0x1af2156c28704de 0x40c40a42c38916 0xd360d4828c85cb 0x9ca1bfc18701b9)) (q (w 0x9ce2168249085a 0x179c44481c70c05 0x9ca1c0c37f085a 0x71c30843918922) (w 0xbb41bf83910be6 0x242176c42d0a12 0x67430c85090182 0xbb436085fb1112))) (q (q (w 0x2461bf842d0702 0xb9c411810f0371 0xbb60598760821f 0xe463da838182ca) (w 0x115c3e481630ec9 0x10b437a4397885a 0x1f221cdc5ff0733 0x14221d1c6810292)) (q (w 0x126407c43a7854a 0xda207cc1f904ce 0x23f439581bb0e36 0x10b42ff84991246) (w 0xfbc0a485fe8753 0xf0621686810dea 0xfbc06c80cb0685 0x32e49188fd0376)))))) (q (q (q (q (q (w 0x9a428481f50315 0xf2413d892304ae 0x10b422b844f079a 0x70e0c381c28317) (w 0xc7a0fac1650239 0x182a134c305048a 0xab60ce86a5055a 0xbda182c31d0a1d)) (q (w 0xc761fb83f90092 0xde61ae83f506f1 0x14521d3c0f9074d 0xa7437d43d38616) (w 0x122c33a429d85ce 0x5743f943d98cee 0x1a3c29043f587b6 0x4140d285450a2e))) (q (q (w 0xa1c113826d04de 0xc6c1408119046e 0x69615f80c10642 0x3040d281f1023d) (w 0x9cc33a41a5857e 0x3741bf87190c7a 0x17cc13985e883e3 0x7c60f882378bce)) (q (w 0x7c415fc103072d 0x173c13985d883e3 0x7c60ad81f084e7 0xe6408782bf0bd5) (w 0x7cc21681f105e2 0x115c12e8652821f 0x92419041f1885a 0x10b40c2827304a2)))) (q (q (q (w 0xafc11b425d82c6 0x10b422b81f104ba 0x10b412a839a83e3 0x8dc37483a2846f) (w 0x56c087831103e2 0x10b422b816303e6 0xddc029836c821f 0x7c638085fe80a7)) (q (w 0x12641cc872b0195 0x10b41d340cb885a 0x32c2f58237853a 0xea2065c2bf021e) (w 0x9520c5c3c10316 0x32c06e8163085a 0x32c188810f0316 0x4ac06c80f68197))) (q (q (w 0xafc06540f78f42 0x43e1ee86388197 0x32a0c5c1730349 0x40c0fa40cb83e6) (w 0x7d618682ae834b 0x95635486590d85 0x97633880cb0ce5 0x1972139c1c70c19)) (q (w 0x3e214ec65b0052 0x1c1c28482a50a0a 0x30426740f9884a 0x183c2eb85f10c8a) (w 0x9cc2f742af8cba 0x9ce01480cb053a 0x199c35383c70121 0x61c383802904e6))))) (q (q (q (q (w 0x109438380f9055e 0x1e3c0c3818902c6 0x199a048c4251112 0xb9407cc65b0196) (w 0x58c2fd81830c32 0x10b438380cb0f1e 0x18341c885ee84e7 0xabe139878f0306)) (q (w 0x58c157881501f1 0x1e3c08181830c1a 0x1eaa07cc2730bde 0x10b434e427385ce) (w 0x1a72157c0f90e0e 0x91c30742bf81f2 0x222430742478182 0x91c216811f02ca))) (q (q (w 0x175a123c65d0be2 0x191412380670716 0xabc15f842d0be2 0x1a740f9823701f2) (w 0x1c5c15240f981f2 0x249428841f3864a 0x10c443383e8846f 0x17c01f850d0822)) (q (w 0x1ac4048811f00c6 0x8d42eb80a902c6 0xa4006860f0186 0xfc3d586ac807f) (w 0xfe07c80290be2 0x30c01f875303e5 0x34054860f02c6 0xfe07c80290be2)))) (q (q (q (w 0x2cc06487b50cb9 0x58c267405f8052 0x9cc11a82c90bae 0x17c402f803f0c8a) (w 0x23c2048c0f90052 0x122424886ad04d6 0x175c13581148153 0x17c402f811f00ce)) (q (w 0x3e4014803f0c8a 0x17c208851e83e7 0xfc0f988c30be2 0x3e401480910cba) (w 0x2a40f986ad015a 0x1ad408f80670bae 0x17c402f803f0c8a 0x3e401480910cba))) (q (q (w 0x8d40b585d6807f 0x3e401485f1007e 0x5ac46b85cc807f 0x19c487405f8232) (w 0x2a624985f28123 0x1ab201fc793007d 0x2b632286b50922 0x3e642880291181)) (q (w 0x7608e801d0231 0xde20f9c24b1079 0x27a11ac3550926 0xaac17d409f8312) (w 0x1040218484848f 0x19ca139c621023a 0x97612e82a58002 0xaae06082cd050d)))))))) (q (q (q (q (q (q (q (w 0x65426d874d08e9 0xabe16082870502 0xa7632e80cb0539 0x120215fc2b110ed) (w 0xd2a164c48310d6 0x10bc1f942e78b02 0xbee253839485e3 0x2312186c0410235)) (q (w 0x1acc08f437f8562 0x56427e4391823a 0xfc20acc2cf049a 0x39c2e1424d81d2) (w 0x4342e140e781ae 0x38c38f42cf8216 0x1bc03c85c2872f 0x116449382588733))) (q (q (w 0x75c102891284b3 0xc8418d82a30e1a 0x1164001800b04b2 0x68c0ea886e83af) (w 0x148427285bf0a8a 0xa7c00185730ac6 0x68c27a846a8347 0xa7c42288690ae6)) (q (w 0x138c1db840903ae 0x47408c80b7014a 0x1da435241a388b2 0x75e12885f883ab) (w 0x12140ee836105dd 0x1b5c32981ff0fc6 0x36a12cc6cf0d32 0x5fc05040398072)))) (q (q (q (w 0xe420880ec81b7 0xcd404d417f832a 0x12f408942a38d9e 0xa8e15186c485df) (w 0x83e10782090641 0x170207bc0f7024d 0x1cba1cdc7050396 0xa540b2811d00ba)) (q (w 0xa56427861d01f6 0x4402280b31101 0xa54427861d0222 0x222a14ac6ab0d72) (w 0x187414a80450166 0xa5635586b9109e 0x53e05580af029d 0x36a1d1c1110021))) (q (q (w 0x6d206dc2130436 0x178406d824f04ca 0x58c02e83a302d6 0x187407d81190236) (w 0x32c36f866b0556 0xa1206dc1950d72 0x18740da8183049e 0x65406586df0556)) (q (w 0x103c09d42658cd6 0x60c373814f02a6 0x187413281fb0436 0x1ae406586df0556) (w 0x19ac06d80b3032a 0x13f206dc1110022 0x82c1de80ed07d6 0x9bc37680c507f6))))) (q (q (q (q (w 0x9fc14384db09c2 0x19ac06d82b10d9e 0x65434c80fb052a 0x1aac35c80cb0dbe) (w 0x1430e40db8dba 0x32c36f866b0556 0x24209dc1950d72 0x1f141f8414f8206)) (q (w 0x59408c80b30eb6 0x1ae4427861d0206 0x8b41cd420b8276 0x6b41278717052e) (w 0x36c09d820b0352 0xfc206dc6dd0d56 0xddc1b680730e72 0x4ee1a2866b0932))) (q (q (w 0x65419a84df08da 0x65c129420b88ba 0x15642918565020a 0xc8418d82270ac2) (w 0xa1c062816d032f 0x82c160826f04da 0x65434c86d70ca6 0x1a0435c80cb0dbe)) (q (w 0x124416082ac8417 0x8ac15089068437 0x76418c88330696 0x1484138851684cb) (w 0x47a138c34b0af2 0x9c4032802702da 0x1ae418186990dae 0x138406d8681032a)))) (q (q (q (w 0x11b436b8265048a 0x36c340849109be 0x2002132c1950dba 0xc5442583910afe) (w 0x43c2c1893c84ff 0x24642bc81c101fe 0x764419834b04e2 0x99415b82c704fe)) (q (w 0x124423683030436 0x1b5c25584a90416 0x32c36f81950d32 0x36c34086b90d56) (w 0x82e27084df0dba 0x158429180a511ed 0x19441782a10456 0x1b5c18181df03b2))) (q (q (w 0x29627081950d32 0x148415b82a1112d 0x1b7c36b84ad0b5e 0x1a0435c86ab0196) (w 0x76610586dd01b6 0x3fc087837907f5 0xc542ad83550926 0x200c27f855d0582)) (q (w 0x29412281d9074a 0x1ae406586df0dae 0x138426d80db0d02 0x1b7410586c5037e) (w 0x17432c40a58d56 0x6fc052824b03be 0x36c34086ab032a 0x29610586c50dba)))))) (q (q (q (q (q (w 0x148c08287870dd9 0xc8418d82270ac2 0x3141d2816d041e 0x9bc136828701da) (w 0x194c0d7866b0582 0x1b5c10586c5014a 0x32c36f81950d32 0x36c34086b90d56)) (q (w 0x213430e40a58dba 0x6fe15882c70cd6 0x136c05284fd10e2 0x1ae435580cb0dbe) (w 0x29636e80db0d02 0x1b7c0ca8775037d 0x36c34080a50196 0x6fe35586dd0d72))) (q (q (w 0x1a040df816d0641 0xbac17b41bf81b6 0xef436281a30952 0x43c1ee83fb046a) (w 0x194081811901aa 0x7440ff887b00c2 0x2943ba86990dae 0x1aac06586df032a)) (q (w 0x36c34086dd0d72 0x4ec1514119827a 0x19ac08c8653035e 0x1b7c0ca80a50eea) (w 0x36c34086ab0196 0x1a040b686dd0d72 0x10bc098411981b6 0x19406a810f087a)))) (q (q (q (w 0x178443d88f700c2 0x1dd434c865304a2 0x32c36f8195014a 0x1ae406d86810d56) (w 0x19609e81bf0dba 0x6bc36286230d9d 0x1dd4335811900ca 0x32c36f8195014a)) (q (w 0x1ae406d86810d56 0x18940cb40658dba 0x7440d786c5066a 0x35636f86990dae) (w 0x194c03080bf1095 0x23dc00e80b501aa 0x1b5c081887b1076 0x1b7c16381730d32))) (q (q (w 0x18612388d4803b 0x6fc032801d0c39 0x1a0405287750cd6 0x32c36f819501b6) (w 0x7636e86ab0d72 0x1c0c3c3835f07ed 0x8241d284170ac2 0x138427e84ff0d9e)) (q (w 0x19634c86d709b6 0x242439680610b81 0x1dd433581a9035a 0x6540d3883b00ca) (w 0x4f4188801d0bfe 0xc8418d822705fa 0x1aac06586df058e 0x7c2030c6dd0d72))))) (q (q (q (q (w 0x740ca80b3050e 0x29603885c080cb 0x35645286890cb2 0x17840c280810141) (w 0x1f4c190824304a2 0x1b7c163865301aa 0x742ff80610196 0x18636e86ab0d72)) (q (w 0x77c16888a50149 0x29602e865304a2 0xbc04085e1010a 0x1cb409240d5832a) (w 0x10bc01c40db81ca 0x3540be80db0233 0x742ff80610c3a 0x36a030c6dd0d56))) (q (q (w 0x36e08c80d582c6 0x36c05280810bc1 0x742ff81950232 0x20603086dd0d56) (w 0x204052c1690c39 0x354052408180c2 0x54417c815281ab 0x35401981ad0356)) (q (w 0x3940b183110196 0xce052842f014a 0xcc03f816f0bc1 0x1b7435580610102) (w 0xce00e85ff0d72 0x3da004c0350011 0x1aac0c380090e5a 0x742ff80330d02)))) (q (q (q (w 0x170445281b88013 0x1f0443e8219005e 0x2433581f11212 0xcc34081870d56) (w 0x49a004c01d0bfe 0x1860c380358e5a 0x10bc30e82cd02fd 0x32c36f80610072)) (q (w 0xb3403240398d72 0x2401c80e50c3a 0x742ff80330d02 0x1b7435c80cb0dbe) (w 0x61c45340098d56 0xd435580d90b82 0xb1c097401d830e 0xe616381d68067))) (q (q (w 0x5f40c2861d0bc2 0x18606586df0ca6 0x94406580330dbd 0x18401a40338ca6) (w 0xd6355801d0d02 0x9b4137824504b1 0xcc0aa819b09be 0x18741438281007a)) (q (w 0x3940c782c10b82 0xd405981f101b2 0x32c36f801d0d02 0x44435586990dae) (w 0x1b1200ec6b90ca6 0xd1414382af08ca 0x1b74000871d0912 0x932019c2c10192))))))) (q (q (q (q (q (q (w 0x394178403586ae 0x81c102828680c3 0x1fe21783ee80cb 0x1352040c16f111d) (w 0x125426a40a58976 0x8fc04c40d58966 0x17a40a785ce8133 0x219206dc1870312)) (q (w 0x12fc14e86691216 0x24041ca40f7899a 0x18ec06d80f7094e 0x3de333829d0cd2) (w 0x99c13d84bf10c9 0xa7433480f70892 0x96c26540f78cce 0x26208cc4d5099a))) (q (q (w 0x126444a409987a2 0x4be14e8666824b 0x1342098c3050a25 0x3a43e7413b84d6) (w 0x1a62158068829f 0x1a20a8c207063d 0x9cc44940698846 0x16b20a9c459102e)) (q (w 0x5c20aac10d0216 0x221a0b8c2a9042a 0x179200ac059002a 0x32c34140598302) (w 0xa42f8417f8d2a 0x432e41818bde 0x1ad20cdc65b0cce 0xeca0d1c6a70052)))) (q (q (q (w 0x11e42fa414b8296 0x41ea83f710ca 0xf0c20087348353 0xc6428985110452) (w 0x21c41d284f10ffa 0x6ae16086f109ca 0x3a606c80e90719 0x13f409083a50ded)) (q (w 0x13fc20084e50de2 0x1f4437183c309ca 0xc6410484fc8243 0x8c443241b9858a) (w 0xb8c1a641bf8dc6 0x75e215844e83a3 0x19320ecc49310f1 0x2dc14d41f1893a))) (q (q (w 0x8262458272840f 0x1b0a0a9c48b02a5 0xd0a105c6cd0916 0x1edc45881af0e36) (w 0xbcc46342159246 0xf541f2839f0236 0xef40a142198e3a 0x231c10c86e50006)) (q (w 0x17f406486688007 0x3b4253889e8287 0xb041a283e101a2 0x12cc0a5816081a3) (w 0xf943ff815e81db 0x51c18e414b87c6 0xf5a0afc449028f 0x104c424891510da))))) (q (q (q (q (w 0x115a10cc3d506f6 0x61c15a821b881a 0x247c42a814a8457 0x17f42f184e5083a) (w 0x184a118c3d50052 0x11542ed817d0072 0xe624785f5096e 0x8d633b848f0c79)) (q (w 0x854491868b0061 0x123c34486510116 0xc624486cd0bfa 0x854491801506d1) (w 0x5411885fe802b 0xe3c22e848907be 0x17fa00ac00107fe 0x8c60be81830326))) (q (q (w 0x6a62ff84490351 0xd640d4868b1165 0xe3c01880150462 0x6a6000802907be) (w 0x22c2ff80050325 0xe3c01880150352 0x561ef80010052 0x180c00287c30469)) (q (w 0x247c42a814b083a 0x123c00a81ff09ca 0xc41ea83ff08ba 0xf7c0008029071e) (w 0x247c42a815e802b 0x540afc6cf09ca 0xa400083df0062 0x561ff838f07aa)))) (q (q (q (w 0xc61ff83d502bd 0x11240aec15d10c9 0xc601883d50002 0xf941f384190005) (w 0xcc33588bb0166 0x1b9421e88910d02 0x1e3430e84270206 0x541ff845d07aa)) (q (w 0xc436b800103fe 0x34051861a8007 0x203a018c0290cfe 0x3fc082839f0042) (w 0x23941f283e7023e 0x861ea80c302e6 0x123c32886e90061 0xa400186df0d9a))) (q (q (w 0x186a001c0150002 0x1f5445688b302fa 0x70c04286690cfe 0xfd200ac689042a) (w 0x22ec0a140ff887e 0x4fc05e41058166 0xc401080ff020a 0xf5436f80150bfa)) (q (w 0x1a54369845d0912 0x4366848f0ca2 0xdfc33540158052 0x1a040bb80330642) (w 0x49412182670bc2 0xb52010c01504f6 0xcc33588c50406 0x19ac3e6861c8063)))))) (q (q (q (q (q (w 0xc434082d7001a 0xc600a83d5026a 0x95c26481d90fe9 0x2f625a87288067) (w 0x17fc01880330041 0xc2448653017a 0x8600086cf091e 0x2154224815d028d)) (q (w 0x842728219123e 0x5422e83d50002 0xd741a287e08043 0x10f420883f707c6) (w 0xf540c382b508ae 0xd7449181fe8063 0x541ea83f702ba 0x5e2019c0010042))) (q (q (w 0x52c1d08503058e 0x3444638369076a 0xddc11a835d00e2 0xd14013808b0fc2) (w 0xcc01183e507c6 0x12241ea82190062 0x4010801508ba 0x1c7407d82108047)) (q (w 0x22c1ae8345118e 0xce01080279246 0x444000843d0071 0x8c01986490042) (w 0xed418e4033802a 0xd441f180250832 0xfdc1ae87e1068a 0x11741ea82190066)))) (q (q (q (w 0x8c36380150006 0xc01886768007 0x184a001c0210046 0xa4105878d001a) (w 0x40ad81c300d6 0x1e3410540158006 0x56c0e1806b0052 0x1842010c0010006)) (q (w 0x542458021001a 0x56001800102b6 0x1c7408d834506c9 0x231c1ae80010912) (w 0x5dc041862a8043 0x56c244837906e2 0xb0c1c1402386ba 0x474021825f05ea))) (q (q (w 0xf8c209841902da 0x31c05c8023068a 0x1b9419d83bd0042 0x541ec83d5118e) (w 0x401480030416 0x9c03540158206 0x4001815b002a 0x5639282768007)) (q (w 0x99c13d84bf09b1 0x194c16e86c48043 0xa434f40238d9e 0x19c40018672804b) (w 0x32c35040278cfa 0x1abc36580318052 0xe61de881c8067 0x20e1dd83b910c9))))) (q (q (q (q (w 0x190a00ec01d0bfd 0x3ba045c6510196 0x108c1e340b9885e 0xb5c0fe81e4817b) (w 0x1f406940c7835e 0x34e00186da81a3 0x532077c1b103d5 0x1d6c12340ff8fae)) (q (w 0x16ea082c0b10e0a 0x4143eb877b034e 0x223406986a901fe 0x53c0a640ff81fe) (w 0x1b32082c127025a 0x412092c651091e 0xc1c040410581d6 0x61c0c2867f0bbe))) (q (q (w 0x41632886df020a 0x10bc08280ff0d6d 0x1ada07fc0eb0dea 0x3fc082c6a901a6) (w 0x4fe0e6824081ff 0x12f20a1c48b1041 0x5ea0a3c2230762 0x1e7c25487970266)) (q (w 0x13941ca8865037e 0x10f415d83b50cd6 0x1154302841100d2 0x66c06d86bb08ae) (w 0x19a432b86630cba 0x126431d8489025e 0x211433d40698cc2 0x40c1fe40db8956)))) (q (q (q (w 0x52e03e885c825f 0x56e13481010ab9 0xa7433487c30cb9 0x3ba0aec66b0cce) (w 0x124c32f40ef80fa 0x195433580f700d2 0x8b4034c65d02ba 0x57624586ae81ef)) (q (w 0x57e212843110a1 0x20fa0b9c39f0ea9 0x5de11683130e0a 0x99c063834f05dd) (w 0x31e06581d10932 0x5da0bcc0450c35 0x32c06381c90396 0x5de4278178818f))) (q (q (w 0x186c1168381051d 0x5e607f85fd109e 0x5de07f81770bf9 0x18d404d83a11021) (w 0x9520bdc6c30c46 0x11741ef811d00ba 0xa440ca817b02ca 0x3ec0bb80b3016a)) (q (w 0x213c30d83df052e 0x9520b2c0ff0bfa 0x76c02e817b08ba 0x2cc05a8291032a) (w 0x17f4427861b07be 0x1b340b281bd01fe 0x5e43288125061e 0x186c07f85fd008a))))))))) (q (q (q (q (q (q (q (q (w 0x2d635b86db109e 0x1db2012c0cb0049 0xf6c2054125859a 0x16c028836e82cb) (w 0x52c06884bc80b7 0x99c24c84d501de 0xebc25e40d1807e 0x52e166867a81df)) (q (w 0x5de034874f11e9 0x5dc28f82ab0c19 0x98c052417984ea 0x3b42088178814b) (w 0x65413a80a5036e 0x49434f40a586a6 0x5dc001860d0c86 0xc5c30740ed84ea))) (q (q (w 0x2940b041258d3a 0x29609280ed0926 0x3c24c807d0125 0x292049c353070a) (w 0xfc0828093000a 0x17bc00185f0814b 0x1ec1b4886282c3 0x17520bcc385001e)) (q (w 0xc08186430122 0x175c06184ce82f7 0x5ec34e86450c1e 0x140b181890187) (w 0x294034827d0337 0x24e0bc809302c2 0x24c052c44d03ad 0x23fa049c3850712)))) (q (q (q (w 0x3c009842306d2 0x5e619381ce8027 0x1ae202fc10300bd 0x17fa0d3c6b7072a) (w 0x69c02f85fd072a 0xec05980f300d2 0x129c0a384bd043a 0x134c26887b306d6)) (q (w 0x624208801102f2 0xf2c15a8455089e 0xfc05c800f011e 0x3e1ab801301a2) (w 0x12a4381813302c9 0xe543cf83090616 0x116c22484e50dc6 0x17dc2f885e30be6))) (q (q (w 0x173201dc8a30bfa 0x40c0d2811d02d6 0xb343d4806880bf 0x17a047c6f10562) (w 0x23c35c411d80ba 0xea047c6b70c1e 0xb41888011023a 0x104403d803f011e)) (q (w 0x23fc03b836f0926 0x4c1da800f10be 0x1152007c0b906ae 0x5840cd80118436) (w 0x30c0b040138456 0x58c0c381830312 0x230c064851e805b 0x1421d403b8d3a))))) (q (q (q (q (w 0x344009802d08ae 0xc3554013807e 0x840bd40778d72 0x19c28c80688043) (w 0x1a74016864504fa 0x3c009408f82d6 0x10ec22b400f8126 0x61c002822b0027)) (q (w 0xc3064093807e 0x11434e40c38c1e 0x1160348177062e 0x1a74089841d05f5) (w 0x624016802104ce 0x1dc061804504fa 0x14ba010c03f020a 0xee1ca803b094e))) (q (q (w 0x4ec3d982e90979 0x11617e84bf0662 0x114c21e851310ca 0x175c135803b0822) (w 0x41403b84e5011e 0x9f4034800d007e 0x24c0b080210306 0x1ebc02284d88077)) (q (w 0x3401d817b04d6 0x41403b80210306 0x360498161007e 0xee42880031181) (w 0xad2022c1c700d1 0x694469408f889a 0xd0c1b7805d011e 0x5c00c82330682)))) (q (q (q (w 0x129c09d40178d76 0x17e30e805f072a 0x17a049c27d00d1 0x11430d405f834a) (w 0xc0402e805f016a 0x104435d803f06de 0x18cc034404588ae 0x2d432886cd0d86)) (q (w 0x180c319861080bf 0x236414c82cd03e2 0x1b8c43286f1037e 0x17c049802309ca) (w 0xd141aa80150932 0x10f41e683c9008a 0xfc22b84550822 0x180a00ac3b50d76))) (q (q (w 0x3042e681030122 0x1d84059888100d2 0x8e0b184990926 0x180c2e681030ea1) (w 0x13c14b404582c6 0x93c32c805180a2 0x1bcc3ad8881071a 0x17c172806880bf)) (q (w 0x6240b1804505da 0xa4c05840458d76 0xe340838139065a 0x1cc18981fb0442) (w 0xd541ba8037097a 0xf3446483cb089e 0x99c13d81130656 0x1aec01f8023008a)))))) (q (q (q (q (q (w 0x5c00a8189002e 0x12ac0544015801a 0x105c25f8703099a 0xc2427f8865083e) (w 0x19ec37184a70616 0xde27285f71146 0xcb409b81f505b1 0xac416680690de6)) (q (w 0x1124371803705fa 0xfc0c385fd0bc6 0xcba01bc3b50d76 0x1b8c17e84ff0562) (w 0x3a4093404589ca 0x1142fe814d114e 0x115c22a8411087a 0xf7c01f801d006e))) (q (q (w 0xd540a185f2803b 0x232425385f5068a 0x12640e1827b0226 0x5c00a801d04ce) (w 0x7e42654015801a 0x99c13d8113097a 0x7e425e4017807e 0xfc13b84cb0232)) (q (w 0x22200ec0bd071e 0x107c0b984a9073a 0x36c43280378f2e 0x139437184590612) (w 0x178c2f985cb0bea 0x8c45185fd0bfe 0xe2c21e801d0912 0x108c05e8011089e)))) (q (q (q (w 0xfc00a83ff0456 0x1aba008c00d0d76 0xc240ac8865006e 0x191405680670dc6) (w 0x5c272843d0bae 0x1ae4227838b0d5a 0x8ac21180bd0be2 0x183c343838f07fe)) (q (w 0x5601f86b70d76 0x208420f84170fbd 0x1f4200bc39504f2 0xa5c26882fd097e) (w 0xdbc0ef804f0486 0x175c1b3805b00ce 0x9f437981890b86 0xd1423382ab00d2))) (q (q (w 0x1aec307803f0d6e 0x4fa00ec4a70c8a 0x8b419484c9012e 0x1bcc14685c3064a) (w 0x26c034819504fa 0x49a011c64505ba 0x61c45380e9059e 0x10443988068806f)) (q (w 0x1aec307845704fa 0xfc35b86b909ca 0x57443f88c8808b 0x1aba02dc26704f6) (w 0x16e02d8645091e 0xf2c043865904ed 0x8c357405f86ce 0xdb41a283550d5a))))) (q (q (q (q (w 0x17e01b803f00be 0x129c22784110729 0x99c13d8113079a 0xfc35b805b00be) (w 0x11602281890d72 0x1abc011801d002d 0x126424986450d5a 0xf7c35c80450912)) (q (w 0x1aec30786870d62 0x17c41da803f0d6e 0x4400a8851006e 0xdb2006c00f001a) (w 0xd041b640118686 0x1abc00186a0802b 0xb42198020802f 0x191404885d6803b))) (q (q (w 0x9ac04f402182f6 0x8c39780208047 0x15c02a804f02c2 0x492011c0fb021a) (w 0x9f40ec806901da 0x840c4826b011a 0x44a010c03f020a 0x99c24c80d5075a)) (q (w 0x2bc05581610042 0x8c1c383690216 0x861a780fb070a 0x99c47784cb04f5) (w 0x113400e4023870a 0x840118389070a 0x740478160803b 0xe240528389070a)))) (q (q (q (w 0x36007800d070a 0x2d2007c20d050d 0x7635b8105018e 0x1aba010c0ff0bf9) (w 0x9435640238062 0xb615986ea804b 0xc614084db10e1 0xde144841103a9)) (q (w 0x183a022c3bf03e1 0x19ca027c673058e 0x13f202ac6710052 0x158202bc2cb014e) (w 0x34327405b817e 0x19e078806880bf 0x1daa043c0e300d1 0x32c35140898582))) (q (q (w 0x814084408d8da6 0xaf4107832110e2 0x25e1488068811f 0x1a204dc28f00d1) (w 0x3ac034409f85c6 0x29e1458068814b 0x1a2054c27501e9 0x37c03440ab81ae)) (q (w 0x2be0798068815b 0x1a2058c1ad00d1 0x6bc03440b585be 0x31e13a81b4817f) (w 0x1a2068c2750375 0xa3403440d58dea 0x37e10b806881af 0x1a2071c3ab00d1))))))) (q (q (q (q (q (q (w 0x22c403440e99176 0x3b63bf806881d7 0x1a2078c7b700d1 0x6cc03440f3918a) (w 0x3ee484806881eb 0x1a207fc39700d1 0x1c14034410790c2 0x46645580688213)) (q (w 0x1a2010c02100d1 0x7403440e781ce 0x1a63f88068803b 0x34a08ec00d0d69) (w 0x30c30c40d38052 0x4ce0c38092824b 0x4e1c2838f0025 0xb3a09bc11d0ce5))) (q (q (w 0x1eac35b40f181e2 0xc4404d8087009e 0x21c307404f8562 0x26e0b181690246) (w 0x13c04d86910d71 0x25a04dc0eb0732 0x2fc04d810d01ce 0x3ae0b4860e8137)) (q (w 0x6f407f805d03b9 0xbf40ba82970c1e 0x3fe12883190642 0x175c03680e70e65) (w 0x3c4357848f01fe 0x1ad4027809b0c8a 0x175c0c280f10256 0x3c4357848f01fe)))) (q (q (q (w 0x1ad4027809b0c8a 0x1b60068672809f 0xd0a027c6b5009e 0x124c1bb836d00e2) (w 0xd61aa88a5006a 0x640f083cb09a5 0xbc10e80a9018e 0xd5423b84711116)) (q (w 0x10ac05e8493006a 0xd541f6889d0cb2 0x6421783c68033 0x41c24980108033) (w 0xd5402983550032 0x46249801901ea 0x22a017c2c10061 0x1e0c31e403181a6))) (q (q (w 0x191401884e500be 0x712018c64f0ca6 0xacc0c8404b8096 0x17e0a8831a80a7) (w 0x1c6221844b0705 0x22e40282251249 0xb9a04dc0dd0345 0x64c2fe40bd8a4a)) (q (w 0x130422283c4818f 0x31c2ff40838106 0x31c0658180818f 0x3cc01840c78be2) (w 0x1aac01486b881bb 0x141421a80ea8053 0x19ca073c03f0ce6 0xac435c803f0d22))))) (q (q (q (q (w 0x98426840e781ce 0x39e07387aa81d7 0x1b242f887bf0c1d 0xfc33982430daa) (w 0x3ce245802281e3 0x54c170829f117d 0x3f447086d50412 0x116434386b102da)) (q (w 0x1efc1e7802a81eb 0x3d42f8818508aa 0xc404081990bae 0x50c1a483470932) (w 0xe1425384b908d6 0x3c40798307076a 0x8c22c803f0ce6 0xae07386ad0d6a))) (q (q (w 0x19cc04084b70bad 0x1b542f84081807e 0xc42c480811096 0xf3427681130592) (w 0xac26880eb097e 0x3cc18383b50d62 0x116401f867301e2 0x39c35686b50046)) (q (w 0xb241a388468057 0x129c288814309d6 0xac26984d5097e 0x3c4079802308b2) (w 0x19cc34386b1060e 0x39c35686b5007e 0x8bc22b402b876a 0x2060af82490d72)))) (q (q (q (w 0x1a74216869b01a9 0x1ae4040802b02d2 0xc2015c7bf0c1e 0x99c018408183d6) (w 0x2fe05f803081d7 0x1772055c0ab012d 0x123c00040ed81da 0x1be037803081e3)) (q (w 0xc203fc0e500fd 0xf0c0f840e583ce 0x3b6076869281e7 0x6c345806102a9) (w 0x49207ac10b021a 0x1d42e640ff82d2 0x42c0b4816f0036 0x58c093887d025a))) (q (q (w 0x41c05280fe820f 0x177400185d481ff 0x49a083c16f0bae 0x44e07f808702c6) (w 0x3b60b1816f01d9 0x3d6167800301e9 0x3d403a814f020d 0x44c086810b01da)) (q (w 0x58c09680ff027a 0x31a03ac0ff010e 0xd6c03a831102da 0x5cc0a1407580ea) (w 0x124c39040878952 0x3a60748030818f 0xe4c1c680cb0d09 0x3e42e185bb070e)))))) (q (q (q (q (q (w 0x16ec1c683870726 0x3d624c803081db 0x23207cc0d302fd 0x126c0c6408d81a6) (w 0x22e114808a81ff 0x20a083c4e50281 0x1164104408386be 0x48e24a80308227)) (q (w 0xc2096c2570061 0x1e40184085810a 0x1ce039803080f3 0xc2058c0b10061) (w 0x1f401841398392 0x4f60e5803080fb 0xc209fc1e50061 0x7a4018414183c6))) (q (q (w 0x520a1c0eb0063 0xdb200ac4930686 0x51e1a1834101ea 0x53633a80350ce1) (w 0xdca0a7c13d0b61 0x16aa0a8c08501ea 0xd0c0a841538022 0x12440a941518682)) (q (w 0x442d58151006e 0xd04030801b059a 0x2941f8406181da 0xea030c34100c2) (w 0xee1c38393071a 0x170a030c69300c2 0x6c03085c7038e 0x104404440a58d76)))) (q (q (q (w 0x2a400d83f30182 0x1842e3834101da 0xfca00dc0a50b62 0x16c400d842f0292) (w 0x1842e38341014a 0x6e349803b0b86 0x216c1ed810f0abd 0x116404180870b1a)) (q (w 0x17140fb856109ca 0x1d413488350ba6 0x169c19b800d0b62 0x170c03085c70036) (w 0x3b427281470d26 0x5600a85ab0b82 0x31408d801f0505 0xee1ab8376803f))) (q (q (w 0x2442030c08501c9 0x272020c6210082 0x49a026c0a1009a 0x1e4100408981b2) (w 0x4ac08680148143 0x42c04440a5920a 0x17f406585ee8113 0x29403780148153)) (q (w 0x3b618381aa8183 0x2f624888330179 0x10e02180490235 0x12624882c1006d) (w 0x642086c3230149 0x4f40a1410f8572 0x19c208dc07301ea 0x2840604143807e))))) (q (q (q (q (w 0x6a050c1870112 0x19c200dc06f00f2 0x3fc017406f854a 0x384052402f821e) (w 0x19fa03cc17d010a 0x3433840a5801a 0x90c02e81408183 0x1e5c1e9870281c3)) (q (w 0xc410980d0821f 0x27404c813a8063 0x93c10f8221009a 0x1360c488590666) (w 0x13204cc0d90035 0x71c35a404d84d6 0x1433e409d8bf6 0x27604e861901a3))) (q (q (w 0x4ee0d1842d089d 0x1ad42fd88f70139 0x2ec3e486a68283 0x2cc04e86b50dba) (w 0x2762fd81410192 0x506044823b0219 0x19f200dc10b0035 0x136026810b8f86)) (q (w 0x19f20a3c42d0345 0x1ad415a813b0176 0xfc34d867c8177 0x177430c81670dba) (w 0x11340a080128277 0x1f0c33e81870456 0x27405d813b0db6 0x342009c6b50dba)))) (q (q (q (w 0x4c3df86db0f86 0x4e35a86dd013a 0x26c36d804d0d69 0x1b7404e8013030a) (w 0x1f403980148027 0x8e01186cc809b 0x1ce30d80cb0c1d 0xa9a03ec03f0ce5)) (q (w 0x9b4318830902ae 0x1aa204dc4e50572 0x12c241409d8286 0x1f435b404b8902) (w 0x1dc06586de80fb 0x1e00382808177 0x1a068c0e70049 0x3b2003c2cb001e))) (q (q (w 0xcc366400f9146 0x1ba405280128067 0x3b60b6815a814b 0x1ac209dc00d0ce9) (w 0x104300408d811a 0x10600980c90086 0x1f400180cb0139 0x70418582368283)) (q (w 0x4a0a1c48f0986 0x94c36a41498282 0xd8a031c11f00c6 0x12e02588cf0982) (w 0x15642b2816d00c5 0x1212031c6b100a6 0x148c02187ef061a 0x18c0f684df04de)))))))) (q (q (q (q (q (q (q (w 0x1ac42b085210a8a 0x19436a404380a6 0x162402540438086 0x12e2ac85510ac2) (w 0x12a031c08b0da9 0x1164020804b8342 0x1902021c02d0086 0x14c02540658246)) (q (w 0x2cc3e4404b88b2 0xf403286ad0096 0x33405c804d002a 0x234456869d0c1e) (w 0x52437481490026 0x10a01ec14900c6 0xf400180c900c6 0xcc0a48013011a))) (q (q (w 0x45409682da807b 0x39c065818b0186 0x4c01e848b004a 0x1a1a01ec0330292) (w 0x148a021c01301f2 0x11640cf8041040e 0x1ba40734041833a 0x4c0a480250097)) (q (w 0xab404a80bc809b 0x18d410382790742 0x524026819d05ba 0x4c24781430086) (w 0x158402080d0809b 0xc064802d031e 0x123c0a1808d009a 0xcc0218149007a)))) (q (q (q (w 0x32c35c402d8026 0xa601680130052 0x1b7c01480a50d6d 0x1bb400f40298052) (w 0xb60068676803f 0x1a02019c06d0025 0xd84098403d801a 0x158401c85bf0a46)) (q (w 0x4bc00f80570ac6 0xf74184830b104e 0x1ebc22484e1067a 0x7e08184e511b6) (w 0xcc00f803d0025 0x220c0cb401f8052 0x5b441d8103011e 0x31418881170582))) (q (q (w 0x23dc014801f016e 0x1b640144033803e 0xe635c801f803e 0x1c01740338066) (w 0x174402c8606800f 0xaac0818091001a 0xc355819d0092 0x1642ec402f8026)) (q (w 0x71c04880110c22 0x4c00186ab0206 0xe40198029005e 0x342f5401f803e) (w 0xbe00f85f08053 0xc054800d0325 0xbc2ff8013003e 0x34c054401f803e))))) (q (q (q (q (w 0x1adc015807c805f 0x49c04c812a8057 0x240404033803e 0xf6015801e8073) (w 0x7c086801b0065 0xf7c07a80388037 0xb041908243010a 0x7c340801b02c6)) (q (w 0x28400980cb0dbe 0x182019c6b9003e 0x4a406c814f0062 0xd407a803b0faa) (w 0xcc3e1801f010a 0x186a018c01f0142 0x7c33f8079115a 0x4c06580310066))) (q (q (w 0x6a018c01f0142 0x4dc01982c1045e 0xc400f802b0062 0xc600980770037) (w 0xc400d87c3004d 0x1e445680c28067 0x4c019810500aa 0x34018801f0036)) (q (w 0x6e42b140318026 0xc1c34880710136 0xce16084e51146 0x7c18b80790c1d) (w 0xf4018801b0d3a 0xcc371401b8062 0x21c437883a5060e 0x1832018c4e50582)))) (q (q (q (w 0xd436240338f7e 0xe603f801e806b 0xf416081070061 0xc609b86b90d62) (w 0xe6009803900e5 0x12400c87c30d89 0xe400d80130062 0x229c03d80148073)) (q (w 0xe40f78089021a 0x22b405d4039803e 0xe401880cb0cfe 0x3fa01dc013001a) (w 0x1c0a282d3106a 0x52c3788107083e 0x53401a82cd0036 0xb3401b8001001a))) (q (q (w 0x6c01880390076 0xca003c01f0026 0x1c355801f115a 0x1aa400980310002) (w 0x4c0188001000e 0x400386ab0f86 0x1c06080130062 0x1e01880130002)) (q (w 0x4c00380190c51 0x123c01140198036 0x7e00380130036 0x34013800f00ed) (w 0x4c2478019003e 0x1eaa003c0070036 0x17c2007c007016a 0x142009c007009e)))))) (q (q (q (q (q (w 0x4f409f80e502e2 0x1e04070811e8033 0x6200dc00700ea 0x20ec02d40198246) (w 0x10bc034401f91ee 0x4cc3394031800e 0x25a019c0070be2 0x1c04f4035800e)) (q (w 0xe600380a6806f 0x2b201dc00700cd 0x1c057403d800e 0x10e00380d48083) (w 0x3da024c00701ad 0x1c049404d800e 0x14600380de809f 0x422029c0070ab5))) (q (q (w 0x1c08c4055800e 0x86003802080af 0x38a00ec0070039 0x1c05f4059800e) (w 0x186003813280b7 0x1d2031c0070161 0x1c0554065800e 0x1a600380dc80cf)) (q (w 0x3ea036c00701d1 0xb140794007800e 0x48437187d1056e 0x14411c813480e3) (w 0x3e00780c7022a 0x5b40dc883b01d9 0x412028c4e5060e 0x11c3c840738346)))) (q (q (q (w 0xf540398111024a 0x6402c40478d6a 0x1a402d80110bde 0x19c00a405980da) (w 0x4a033c05b0d12 0x6403340738006 0x1cc034805b0bf6 0x48c040401980b2)) (q (w 0xc84121811f00ba 0x2cc03482b100b6 0x6600c806500da 0x3ac0268139027d) (w 0x16c0088123004e 0x1c4a00cc01900d2 0x4a005c00b00a6 0x3c436e404d8f86))) (q (q (w 0x4435580190d9e 0x44007810480a7 0x443e186aa801f 0x13436e40598026) (w 0x4c00780590006 0x440258104801f 0x1ac4028404b801e 0x1a72026c019001e)) (q (w 0x1a1c02640518dd2 0x1f0c008800f00a2 0x14c35c400f8096 0x3c42fd400f801e) (w 0x17ba025c0190bea 0x3c008867100c2 0x19f4247806e809b 0x4402580610cee))))) (q (q (q (q (w 0x4c026800f0032 0x6618488428027 0x343538005008d 0x4c0078011004e) (w 0xf40208014801f 0xc1c02f80ec8023 0x180201ec8290027 0x14940e9858b06c6)) (q (w 0xd1c22c811308da 0x16e42c88019098a 0x404009844b0886 0x9a440c86d501fa) (w 0x10403180388027 0x19fa00ac055002a 0x1b6a00cc67d0196 0x94361401d803a))) (q (q (w 0x1ab2012c00f0d82 0x1f0c0124039801e 0x1b04007813b0072 0xac2f84025801e) (w 0x1c404387028057 0x1b8c40283c30886 0x20d418387370fa2 0xe601284e50ba6)) (q (w 0x1ac401588a300ca 0x141a015c0330d6a 0x4c01e4033894e 0xcc234401382da) (w 0x4c19c833f0d2a 0x1572009c8e10562 0x20ec01c88050016 0x13942e9816d0daa)))) (q (q (q (w 0x1f9a005c02b004a 0x12425384bf032a 0x90c15884d509a6 0x3d418386d511c2) (w 0xac421685088067 0x1ac400988e10d3a 0x8a009c0330d6e 0x9401580130916)) (q (w 0x4c358800a8027 0x2e35a811d0ce6 0x10c00382bf0041 0x122009c0cb000f) (w 0x135c158850705fe 0x1f0c3c18691020a 0x2c01280650026 0x4c3e1802e8027))) (q (q (w 0x1c01340138016 0x4c014806104ba 0x4e3e18020800f 0x1aa00bc0170196) (w 0x5c1ec4021801e 0x1c245802100c2 0x1e007800b004a 0x19f400981470085)) (q (w 0x42a009c5fb00c2 0x2c06985fb00c2 0x1c00580130d4e 0x4e374800a800f) (w 0x2740a0801d0031 0x18c408740038006 0x5e005844905d6 0x136200cc33d11b5))))))) (q (q (q (w 0x36c00b401d893a 0x139422c80870106 0x2c012801d0032 0x18c40df8044802f) (w 0x2c22484d9025e 0x6426e80da8033 0x94005801711b6 0x5c245802c802f)) (q (w 0x4c0018013004a 0x19f2001c0070016 0x1b6c01f80138dd2 0x2c3748006802f) (w 0x12f4067844e8033 0x3c07a84d501de 0x7401b8014803b 0x28c35380eb0236))) (w 0x6433e80050c32 0x1c001801709e2 0x58016 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1040505),(2,1040424),(3,1040408),(4,11073994836),(5,1040470),(6,1581177),(7,229),(8,14295408774),(9,864760955497275417),(13,411045663613329225458018099220),(15,170158797496146445116626143607613471006726),(24,1745053),(26,1343636),(29,14295474325),(39,1581216),(43,14295531673),(50,532513),(72,22541666271249),(93,69277555040343),(101,139102516093015),(158,11208286248),(249,562985690569449504),(286,391835709717291015),(410,125352782274665),(446,1026889992393908309),(960,562985690770677785),(1137,562985691710226461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x13c0c480910bb9 0x1400581030026 0x1ae4001c0070006 0x1e00185fe800b) (w 0x1e003800900ad 0x1aaa005c00307be 0x3c002800b06fa 0xc36f400b8006)) (q (w 0x6a002c0050196 0xec008861d027a 0xf7c00480350166 0x1600580050006) (w 0xcd4000c0010d71 0x3c00180050d56 0x1b72002c0030dba 0xc0028681001a))) (q (q (w 0x2600186aa800b 0x1e0048003000d 0x238c3c08227003d 0x7cc11e80310c3a) (w 0x2ec006868100ca 0xc35c86990dae 0xc00386dd000a 0x2003c0030d56)) (q (w 0x1436286dd0922 0x78003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h81 h91 h92 h100 h108 h112 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1068 85),(R u37 Z2278 37),Z3941⟩,⟨(R u100 Z185 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R Z4078 u127 127)⟩,⟨(R u15 Z517 15),Z1557,(R (R Z3183 u58 58) u190 190),(R u15 Z517 15)⟩,⟨(R u112 Z818 112),(R u37 Z1885 37),Z3641,(R u112 Z818 112)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R Z2353 u48 48),Z3983⟩,⟨(R Z405 u104 104),(R u21 Z1458 21),(R u37 (R u21 Z2720 21) 37),(R Z4117 u115 115)⟩,⟨Z602,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3323,Z602⟩,⟨Z901,(R u37 Z1911 37),Z3746,Z901⟩⟩,⟨⟨(R u1 Z91 1),Z1180,(R u15 Z2395 15),Z4021⟩,⟨Z471,Z1513,Z2823,(R Z4145 u124 124)⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z3449,Z678⟩,⟨Z943,(R u37 Z1971 37),Z3854,Z943⟩⟩,⟨⟨Z149,Z1222,Z2548,(R Z4043 u115 115)⟩,⟨Z496,Z1536,(R u57 Z2928 57),Z496⟩,⟨(R (R u15 Z748 15) u143 143),Z1785,Z3524,(R (R u15 Z748 15) u143 143)⟩,⟨Z1027,Z2135,(R Z3917 u127 127),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1080 21),(R u37 Z2290 37),Z3947⟩,⟨Z262,Z1331,Z2647,(R Z4084 u107 107)⟩,⟨(R u15 Z530 15),(R u15 Z1569 15),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u15 Z530 15)⟩,⟨(R u112 Z823 112),(R u101 Z1891 101),Z3649,(R u112 Z823 112)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1133 21),Z2362,Z3995⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),Z2770,Z4122⟩,⟨(R (R Z615 u92 92) u108 108),Z1646,Z3351,(R (R Z615 u92 92) u108 108)⟩,⟨Z920,(R Z1931 u166 166),Z3765,Z920⟩⟩,⟨⟨(R u1 Z103 1),Z1190,(R u15 Z2401 15),(R Z4027 u115 115)⟩,⟨Z475,Z1517,(R u120 Z2842 120),(R Z4149 u115 115)⟩,⟨Z689,Z1732,Z3493,Z689⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),Z3872,(R u91 Z967 91)⟩⟩,⟨⟨(R Z163 u36 36),(R u120 Z1227 120),(R (R Z2562 u58 58) u178 178),Z4048⟩,⟨Z500,Z1540,(R u57 Z3112 57),Z500⟩,⟨(R u15 Z780 15),(R (R Z1817 u107 107) u115 115),Z3559,(R u15 Z780 15)⟩,⟨(R Z1040 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3923,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1102 u150 150),Z2329,Z3953⟩,⟨(R u15 Z308 15),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2662,Z4093⟩,⟨Z565,Z1606,(R (R (R Z3233 u59 59) u64 64) u191 191),Z565⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z3665,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R u112 Z2369 112),Z4005⟩,⟨(R (R Z455 u89 89) u105 105),Z1500,(R u120 Z2790 120),(R Z4127 u107 107)⟩,⟨(R u15 Z621 15),(R Z1656 u128 128),Z3380,(R u15 Z621 15)⟩,⟨Z925,(R u101 Z1941 101),Z3811,Z925⟩⟩,⟨⟨(R u65 Z117 65),Z1199,(R u112 (R (R Z2483 u104 104) u108 108) 112),Z4032⟩,⟨Z480,Z1521,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R Z4157 u124 124)⟩,⟨Z719,(R u100 Z1750 100),Z3500,Z719⟩,⟨Z989,(R u101 Z2000 101),Z3903,Z989⟩⟩,⟨⟨(R u100 Z176 100),(R u57 Z1254 57),(R (R Z2588 u113 113) u122 122),Z4068⟩,⟨Z504,Z1544,Z3158,Z504⟩,⟨Z788,(R (R u100 Z1867 100) u104 104),Z3599,Z788⟩,⟨(R u21 Z1050 21),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3930 u107 107),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1107 85),Z2346,(R Z3958 u124 124)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1449 21),(R u120 (R u100 Z2692 100) 120),(R Z4101 u127 127)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3318,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z896,Z1905,Z3689,Z896⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2374,(R Z4015 u127 127)⟩,⟨Z463,Z1507,(R u120 Z2794 120),(R (R Z4132 u107 107) u127 127)⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),Z3412,(R (R Z668 u69 69) u79 79)⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3821,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1216,(R u57 Z2490 57),Z4037⟩,⟨Z489,Z1529,(R u57 Z2924 57),(R Z4161 u127 127)⟩,⟨(R u15 Z731 15),(R u100 Z1754 100),Z3517,(R u15 Z731 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2074 57),Z3910,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z181,Z1294,Z2600,Z4073⟩,⟨Z510,Z1548,Z3178,Z510⟩,⟨(R Z803 u48 48),(R u37 Z1873 37),Z3632,(R Z803 u48 48)⟩,⟨(R u85 Z1060 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3935,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z2284 37),Z3943⟩,⟨(R u100 Z186 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),Z4081⟩,⟨(R u15 Z519 15),(R u15 Z1561 15),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z519 15)⟩,⟨(R u112 Z819 112),(R u37 (R Z1888 u5 5) 37),Z3642,(R u112 Z819 112)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1112 85),(R u112 Z2356 112),Z3987⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),(R u101 (R u85 Z2736 85) 101),Z4118⟩,⟨(R Z612 u92 92),Z1634,Z3325,(R Z612 u92 92)⟩,⟨Z904,(R u37 Z1912 37),Z3747,Z904⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R u15 Z2398 15),Z4023⟩,⟨Z472,Z1514,Z2824,Z4146⟩,⟨Z683,(R u101 (R u65 Z1698 65) 101),Z3475,Z683⟩,⟨Z946,(R u37 Z1972 37),Z3866,Z946⟩⟩,⟨⟨Z152,(R u120 Z1223 120),Z2551,Z4044⟩,⟨Z497,Z1537,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z497⟩,⟨Z777,(R Z1787 u36 36),Z3525,Z777⟩,⟨(R Z1036 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3918,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1081 21),(R Z2299 u173 173),Z3948⟩,⟨(R Z272 u5 5),(R (R Z1335 u89 89) u92 92),Z2649,Z4088⟩,⟨(R u91 Z541 91),(R u15 Z1573 15),(R (R Z3209 u122 122) u125 125),(R u91 Z541 91)⟩,⟨(R Z824 u79 79),(R u101 Z1892 101),Z3651,(R Z824 u79 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R u112 Z2366 112),(R Z3997 u107 107)⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2771,(R Z4123 u127 127)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1653 u92 92),Z3352,(R (R Z616 u92 92) u108 108)⟩,⟨Z921,(R u101 Z1936 101),Z3769,Z921⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R u15 Z2402 15),Z4028⟩,⟨Z477,Z1518,(R (R Z2858 u115 115) u127 127),(R (R Z4151 u115 115) u124 124)⟩,⟨Z690,(R Z1734 u36 36),Z3495,Z690⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z3895,(R u91 Z970 91)⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1228 120),(R (R Z2563 u58 58) u178 178),(R Z4049 u127 127)⟩,⟨Z501,Z1541,(R u57 Z3117 57),Z501⟩,⟨(R u15 Z782 15),(R u100 Z1854 100),Z3560,(R u15 Z782 15)⟩,⟨(R Z1041 u92 92),Z2161,Z3925,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1103 85),Z2335,(R Z3954 u115 115)⟩,⟨(R u15 Z317 15),(R u91 Z1384 91),(R u120 (R u100 Z2685 100) 120),(R Z4098 u124 124)⟩,⟨Z566,Z1608,(R (R (R Z3234 u59 59) u64 64) u191 191),Z566⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z3666,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1145 21),(R u112 Z2370 112),Z4006⟩,⟨Z459,Z1501,(R u120 Z2791 120),(R Z4128 u107 107)⟩,⟨(R u15 Z622 15),(R (R Z1657 u92 92) u128 128),Z3385,(R u15 Z622 15)⟩,⟨Z929,(R Z1957 u104 104),Z3816,Z929⟩⟩,⟨⟨(R u65 Z118 65),(R Z1205 u56 56),(R (R u112 (R Z2485 u104 104) 112) u128 128),(R Z4033 u127 127)⟩,⟨Z481,Z1524,(R (R u120 (R Z2910 u104 104) 120) u128 128),Z4158⟩,⟨Z723,(R u100 Z1751 100),Z3501,Z723⟩,⟨Z990,(R (R (R Z2032 u36 36) u48 48) u56 56),Z3904,Z990⟩⟩,⟨⟨(R u100 Z177 100),(R Z1256 u27 27),(R (R Z2589 u113 113) u122 122),(R Z4069 u107 107)⟩,⟨Z505,Z1545,Z3166,Z505⟩,⟨Z789,(R (R u100 Z1868 100) u108 108),Z3602,Z789⟩,⟨(R u21 Z1052 21),(R (R Z2169 u108 108) u122 122),Z3932,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1108 85),Z2347,Z3959⟩,⟨(R Z377 u136 136),(R u21 Z1452 21),(R u37 (R u21 Z2710 21) 37),(R Z4102 u127 127)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3319,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z897,(R u37 Z1906 37),Z3742,Z897⟩⟩,⟨⟨Z87,(R u85 Z1168 85),Z2380,Z4017⟩,⟨Z466,Z1510,(R u120 Z2795 120),(R Z4141 u115 115)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),Z3415,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z934 u81 81),(R u37 Z1961 37),Z3823,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1217 120),Z2511,Z4039⟩,⟨Z491,Z1530,(R u57 Z2925 57),(R Z4165 u124 124)⟩,⟨(R u15 Z734 15),Z1763,Z3519,(R u15 Z734 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2076 57),(R Z3911 u115 115),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z182 100),Z1296,Z2606,Z4074⟩,⟨Z512,Z1550,(R (R (R Z3179 u58 58) u64 64) u190 190),Z512⟩,⟨Z815,(R u37 Z1875 37),Z3635,Z815⟩,⟨(R u85 Z1062 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3937 u124 124),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1077 21),(R u37 Z2285 37),Z3944⟩,⟨(R u100 Z187 100),(R (R Z1313 u58 58) u154 154),(R (R Z2618 u59 59) u179 179),Z4082⟩,⟨Z521,Z1562,(R (R (R Z3205 u122 122) u125 125) u128 128),Z521⟩,⟨(R u112 Z821 112),(R u101 Z1889 101),Z3644,(R u112 Z821 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1130 21),(R u112 Z2358 112),Z3989⟩,⟨(R u1 Z414 1),(R u21 Z1464 21),(R u101 (R u85 Z2742 85) 101),Z4119⟩,⟨(R Z613 u108 108),Z1635,Z3327,(R Z613 u108 108)⟩,⟨Z906,(R u37 Z1913 37),Z3749,Z906⟩⟩,⟨⟨(R u1 Z101 1),Z1187,Z2399,(R Z4024 u107 107)⟩,⟨Z473,Z1515,(R Z2829 u56 56),(R Z4147 u127 127)⟩,⟨Z684,Z1712,Z3488,Z684⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),Z3868,(R Z957 u27 27)⟩⟩,⟨⟨Z155,Z1225,Z2557,Z4045⟩,⟨Z498,Z1538,(R u57 Z3106 57),Z498⟩,⟨(R u15 Z778 15),(R Z1788 u36 36),Z3546,(R u15 Z778 15)⟩,⟨(R Z1037 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3920,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R u101 Z2304 101),Z3950⟩,⟨Z288,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2651,(R Z4090 u115 115)⟩,⟨(R u91 Z546 91),(R u91 Z1580 91),(R (R Z3210 u122 122) u128 128),(R u91 Z546 91)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3661,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R u112 Z2367 112),Z4001⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R Z2776 u56 56),(R Z4125 u107 107)⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1654 u92 92) u128 128),Z3353,(R (R Z617 u92 92) u108 108)⟩,⟨Z923,(R u101 Z1937 101),Z3773,Z923⟩⟩,⟨⟨(R u65 Z115 65),Z1194,(R (R (R Z2434 u79 79) u107 107) u127 127),Z4029⟩,⟨Z478,Z1519,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z4152 u115 115)⟩,⟨(R Z692 u142 142),(R Z1735 u36 36),Z3496,(R Z692 u142 142)⟩,⟨(R u91 Z979 91),(R u101 Z1998 101),Z3896,(R u91 Z979 91)⟩⟩,⟨⟨Z172,(R u57 Z1242 57),(R (R Z2565 u58 58) u178 178),Z4065⟩,⟨Z502,Z1542,(R u57 Z3118 57),Z502⟩,⟨(R u15 Z783 15),(R (R (R u100 Z1865 100) u104 104) u108 108),Z3561,(R u15 Z783 15)⟩,⟨(R u21 Z1044 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3927,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),Z2336,Z3955⟩,⟨(R Z323 u5 5),(R u123 (R u91 Z1387 91) 123),(R u120 Z2686 120),Z4099⟩,⟨Z567,Z1620,(R (R (R Z3236 u59 59) u64 64) u191 191),Z567⟩,⟨Z883,(R u101 Z1901 101),Z3668,Z883⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R u112 Z2371 112),(R Z4011 u124 124)⟩,⟨Z460,Z1503,(R u120 Z2792 120),(R (R Z4130 u107 107) u124 124)⟩,⟨(R Z643 u5 5),(R (R Z1658 u92 92) u128 128),Z3388,(R Z643 u5 5)⟩,⟨(R Z930 u81 81),Z1958,Z3817,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),Z1213,(R (R u112 (R (R Z2486 u104 104) u108 108) 112) u128 128),Z4035⟩,⟨Z484,Z1525,(R (R u120 (R Z2911 u104 104) 120) u128 128),Z4159⟩,⟨(R u15 Z725 15),(R u100 Z1752 100),Z3505,(R u15 Z725 15)⟩,⟨Z992,(R u57 Z2067 57),Z3907,Z992⟩⟩,⟨⟨Z178,Z1288,(R Z2590 u113 113),Z4071⟩,⟨Z506,Z1546,Z3167,Z506⟩,⟨Z791,(R (R (R u100 Z1869 100) u104 104) u108 108),Z3604,Z791⟩,⟨(R u21 Z1057 21),Z2188,(R Z3933 u115 115),(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2348,(R Z3960 u127 127)⟩,⟨(R Z403 u104 104),(R u21 Z1455 21),(R u37 (R u21 Z2716 21) 37),(R Z4114 u107 107)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1630 u64 64) u160 160),Z3321,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z898,(R u37 Z1907 37),Z3743,Z898⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2382,Z4019⟩,⟨Z469,Z1511,Z2804,Z4142⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z3417,Z671⟩,⟨Z936,(R u37 Z1969 37),Z3824,Z936⟩⟩,⟨⟨Z141,Z1219,Z2541,(R Z4040 u107 107)⟩,⟨Z492,Z1532,(R u57 Z2926 57),(R (R Z4166 u124 124) u127 127)⟩,⟨(R u15 Z736 15),Z1765,Z3521,(R u15 Z736 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2080 57),(R Z3915 u124 124),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z183 100),Z1305,Z2610,(R Z4076 u124 124)⟩,⟨(R u15 Z513 15),Z1553,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z513 15)⟩,⟨(R u112 Z816 112),(R u37 Z1876 37),Z3637,(R u112 Z816 112)⟩,⟨(R u85 Z1064 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3938,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1078 21),(R u37 Z2287 37),Z3946⟩,⟨Z188,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R Z4083 u107 107)⟩,⟨(R u15 Z525 15),(R u15 Z1563 15),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u15 Z525 15)⟩,⟨(R u112 Z822 112),(R u101 Z1890 101),Z3645,(R u112 Z822 112)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1131 21),(R u112 Z2359 112),Z3990⟩,⟨(R u1 Z420 1),(R Z1470 u157 157),Z2753,(R Z4121 u124 124)⟩,⟨(R (R Z614 u92 92) u108 108),Z1640,Z3328,(R (R Z614 u92 92) u108 108)⟩,⟨Z908,(R u37 Z1914 37),Z3756,Z908⟩⟩,⟨⟨(R u1 Z102 1),Z1188,(R u15 Z2400 15),Z4026⟩,⟨Z474,Z1516,(R Z2830 u56 56),(R Z4148 u115 115)⟩,⟨Z687,Z1729,Z3491,Z687⟩,⟨(R Z962 u27 27),(R Z1983 u167 167),Z3871,(R Z962 u27 27)⟩⟩,⟨⟨Z158,(R u120 Z1226 120),Z2560,(R Z4047 u124 124)⟩,⟨Z499,Z1539,(R u57 Z3111 57),Z499⟩,⟨(R u15 Z779 15),(R u100 Z1798 100),Z3557,(R u15 Z779 15)⟩,⟨(R Z1039 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3922,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),(R u101 Z2311 101),(R Z3951 u107 107)⟩,⟨(R Z298 u69 69),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2656,Z4091⟩,⟨(R (R Z560 u79 79) u107 107),(R u91 Z1584 91),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z560 u79 79) u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z3663,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R u112 Z2368 112),(R Z4003 u115 115)⟩,⟨(R u65 Z443 65),(R (R Z1496 u89 89) u125 125),(R Z2777 u56 56),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u15 Z619 15),(R (R Z1655 u92 92) u128 128),Z3359,(R u15 Z619 15)⟩,⟨Z924,(R u101 Z1939 101),Z3810,Z924⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R (R u112 (R (R Z2482 u104 104) u108 108) 112) u128 128),(R Z4031 u124 124)⟩,⟨Z479,Z1520,(R u120 (R Z2908 u104 104) 120),(R (R Z4153 u115 115) u127 127)⟩,⟨Z718,(R u100 Z1749 100),Z3498,Z718⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1999 101),Z3901,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R (R Z2567 u58 58) u178 178),Z4066⟩,⟨Z503,Z1543,Z3129,Z503⟩,⟨(R u15 Z785 15),(R (R (R u100 Z1866 100) u104 104) u108 108),Z3598,(R u15 Z785 15)⟩,⟨(R u21 Z1048 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3929,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),Z2339,Z3956⟩,⟨Z345,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u100 Z2689 100),Z4100⟩,⟨Z576,(R (R Z1627 u28 28) u160 160),Z3317,Z576⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z3670,Z894⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),Z2373,Z4013⟩,⟨Z462,Z1504,(R u120 Z2793 120),(R Z4131 u107 107)⟩,⟨(R (R Z666 u69 69) u79 79),Z1659,Z3390,(R (R Z666 u69 69) u79 79)⟩,⟨(R Z931 u81 81),(R u37 Z1959 37),Z3820,(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1215 120),(R (R u112 (R (R Z2487 u104 104) u108 108) 112) u128 128),Z4036⟩,⟨Z488,Z1527,(R u57 Z2923 57),(R Z4160 u127 127)⟩,⟨(R u15 Z728 15),(R u100 Z1753 100),Z3506,(R u15 Z728 15)⟩,⟨Z1001,(R u57 Z2070 57),(R Z3908 u107 107),Z1001⟩⟩,⟨⟨(R u100 Z180 100),Z1293,(R (R Z2591 u113 113) u122 122),(R Z4072 u115 115)⟩,⟨Z507,Z1547,Z3168,Z507⟩,⟨Z794,(R (R (R u100 Z1870 100) u104 104) u108 108),Z3613,Z794⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3934,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1110 85),Z2349,Z3981⟩,⟨(R Z404 u104 104),(R u21 Z1456 21),(R u37 (R u21 Z2719 21) 37),Z4116⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3322,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z899,(R u37 Z1910 37),Z3745,Z899⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),Z2394,Z4020⟩,⟨Z470,Z1512,Z2806,Z4143⟩,⟨Z677,(R u37 (R u1 Z1678 1) 37),Z3418,Z677⟩,⟨Z942,(R u37 Z1970 37),Z3825,Z942⟩⟩,⟨⟨Z146,(R u120 Z1221 120),Z2547,Z4042⟩,⟨Z495,Z1533,(R u57 Z2927 57),(R Z4167 u127 127)⟩,⟨(R (R u15 Z745 15) u143 143),Z1782,Z3522,(R (R u15 Z745 15) u143 143)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2117,Z3916,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2613,Z4077⟩,⟨Z516,(R u15 Z1556 15),(R (R (R Z3181 u58 58) u64 64) u190 190),Z516⟩,⟨Z817,(R u37 Z1879 37),Z3639,Z817⟩,⟨(R u85 Z1066 85),Z2276,(R Z3939 u127 127),(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

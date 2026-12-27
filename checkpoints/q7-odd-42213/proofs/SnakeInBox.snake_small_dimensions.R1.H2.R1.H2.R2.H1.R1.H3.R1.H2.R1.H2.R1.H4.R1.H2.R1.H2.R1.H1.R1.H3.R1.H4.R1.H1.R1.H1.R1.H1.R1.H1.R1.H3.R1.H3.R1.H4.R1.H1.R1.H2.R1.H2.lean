import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2755148 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 5839167571) (lf 3277079)) (node (lf 113811198713999) (lf 12550824091) (lf 2072781) (lf 3391821)) (node (lf 50029859676187) (lf 811075) (lf 7047258185) (lf 100065222246416)) (node (lf 98967590576260) (lf 647245) (lf 16712114405) (lf 117659824472116))) (node (node (node (lf 10000375941) (lf 138553766936676) (lf 10000375941) (lf 10000375941)) (lf 12953460881) (lf 186922681647172) (lf 3309861)) (node (lf 10109185075051814371347) (lf 139101174472891) (lf 14966972575) (lf 3211615)) (node (lf 34636831121431) (lf 125907840344261) (lf 15906676941) (lf 100066027552796)) (node (lf 127005875298439) (lf 7315496973) (lf 25233924200) (lf 12214689846))) (node (node (lf 13355835527) (lf 169328817643570) (lf 8191327264458147414166) (lf 3375413)) (node (lf 3691175955) (lf 35738356211759) (lf 59930162274341) (lf 3309933)) (node (lf 2214846481) (lf 56630687948871) (lf 16040960209) (lf 105563719991326)) (node (lf 1532079) (lf 7449862223) (lf 16980549821) (lf 12885934144))) (node (node (lf 15944059559941) (lf 16711606453) (lf 1794139) (lf 3178821)) (node (lf 118208171532423) (lf 105015642808479) (lf 13208337187768711561254) (lf 3539321)) (node (lf 303139) (lf 1646665) (lf 2056437) (lf 1597475)) (node (lf 11611185293) (lf 14027448521) (lf 3195139) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 14228111444) (lf 1204359) (lf 1204359)) (lf 4362477615) (lf 5839151123) (lf 3473689)) (node (lf 927837190414786694) (lf 33539064504349) (lf 1135026967093543068) (lf 3375445)) (node (lf 120407194837147) (lf 1859779) (lf 876643) (lf 109960827043856)) (node (lf 1368103) (lf 1794253) (lf 16980549845) (lf 15772057652))) (node (node (node (lf 13221666949) (lf 136354877866086) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 14564368533) (lf 3457321)) (node (lf 14161240211) (lf 106115557138589) (lf 1826977) (lf 3375461)) (node (lf 52231030431771) (lf 125907571875973) (lf 15906480301) (lf 109961632350236)) (node (lf 7046750245) (lf 1679557) (lf 8389615707) (lf 12214845494))) (node (node (lf 1122313) (lf 12148056213) (lf 9076798001593970114710) (lf 3506485)) (node (lf 5838725143) (lf 34638576148511) (lf 13134568224772871192612) (lf 3342703)) (node (lf 4362346513) (lf 118211393167559) (lf 130857723101360) (lf 116558836432926)) (node (lf 3288703013) (lf 14027448463) (lf 8523735103) (lf 14228676692))) (node (node (lf 9887797121271134814221) (lf 16644489396) (lf 1827035) (lf 3211591)) (node (lf 963857191810515078) (lf 4362575905) (lf 1108016365720846502) (lf 3416479)) (node (lf 1351717) (lf 12101532526851584983048) (lf 2056439) (lf 15301640227)) (node (lf 15906218125) (lf 14027448465) (lf 3293443) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 4362477585) (lf 14295916691) (lf 3391773)) (node (lf 82209907429036952849072136) (lf 35738221977629) (lf 69825364418639) (lf 3490133)) (node (lf 981871590655615122) (lf 55531042054213) (lf 1925347) (lf 126453501706256)) (node (lf 3691307015) (lf 1925327) (lf 16443416757) (lf 105565330604086))) (node (node (node (lf 2617434119) (lf 16644923512) (lf 2617434119) (lf 2617434119)) (lf 92484965266054652776169490) (lf 52232641372183) (lf 3244331)) (node (lf 117110136283283) (lf 139101174472861) (lf 122060287901856) (lf 3539301)) (node (lf 8191075032088930599054) (lf 7822338331541218279556) (lf 69826438291535) (lf 126454307012636)) (node (lf 1333122666856742920) (lf 1679501) (lf 16980598971) (lf 116561118134336))) (node (node (lf 73733) (lf 1396149973036711958) (lf 14564384969) (lf 3473719)) (node (lf 47832446984211) (lf 69823216607263) (lf 1099008066820260004) (lf 3506547)) (node (lf 106113677910161) (lf 118210990497927) (lf 1007715) (lf 10604077086)) (node (lf 7315365933) (lf 16040845519) (lf 14093884496544365527102) (lf 15302418532))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 16846119067) (lf 3457353)) (node (lf 153933775552520) (lf 12953559217) (lf 66527500755045) (lf 3408255)) (node (lf 6778429477) (lf 114912455614601) (lf 2056419) (lf 16912449571)) (node (lf 4228259887) (lf 1712333) (lf 3514795) (lf 13422649416)))) (node (node (node (node (lf 9463472261) (lf 126459138850916) (lf 9463472261) (lf 9463472261)) (lf 11879702673) (lf 8043744303020015894674) (lf 3359007)) (node (lf 7674638256168252850316) (lf 68723570810909) (lf 14967070935) (lf 3473751)) (node (lf 1279055281669775372) (lf 55531042021381) (lf 68726792429613) (lf 138548129792016)) (node (lf 56628540137479) (lf 1679437) (lf 16577781975) (lf 116560447045686))) (node (node (node (lf 11208302727) (lf 1925246) (lf 11208302727) (lf 11208302727)) (lf 12550856883) (lf 1540282755446259734) (lf 3391789)) (node (lf 810733704834072708) (lf 9298023808194401697948) (lf 15504023779) (lf 3506535)) (node (lf 1318945) (lf 47834058006599) (lf 16040911023) (lf 10470015004)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 8389615677) (lf 12885778496))) (node (node (lf 4899086345) (lf 12819292311) (lf 16711885013) (lf 3408193)) (node (lf 100615985488019) (lf 106115691372719) (lf 1099008066820014244) (lf 3408249)) (node (lf 10805813393) (lf 127008023044231) (lf 811059) (lf 10604232734)) (node (lf 12685025453) (lf 1712209) (lf 8389599297) (lf 1597547))) (node (node (lf 43432789811215) (lf 12685107355) (lf 14698586269) (lf 3195211)) (node (lf 18790744072) (lf 1597507) (lf 8121032807) (lf 85771570872336)) (node (lf 88255274414894044026257412) (lf 936859236700815496) (lf 1859763) (lf 12080144436)) (node (lf 11879702695) (lf 14027399313) (lf 3195149) (lf 13422805064))))) (node (node (node (node (node (lf 1106053) (lf 15772319828) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 6107603027) (lf 3375385)) (node (lf 96217938911367) (lf 16845856923) (lf 1679517) (lf 3178833)) (node (lf 10404369013426501156891) (lf 1614019) (lf 8121032777) (lf 105562780467216)) (node (lf 125356406571173) (lf 12175328519692063703106) (lf 16712114389) (lf 125356405981236))) (node (node (node (lf 11074117765) (lf 15301853284) (lf 11074117765) (lf 11074117765)) (lf 864788446912544912) (lf 186922681647172) (lf 3211559)) (node (lf 10134659219) (lf 103916399665309) (lf 1004422578034032798) (lf 3318163)) (node (lf 52229017165847) (lf 112713432342661) (lf 15906676909) (lf 105563585773596)) (node (lf 100067236438150) (lf 12249124497688531337228) (lf 136905708437720) (lf 15772074038))) (node (node (lf 11208417415) (lf 169328347856932) (lf 9076798002144061571222) (lf 3391797)) (node (lf 5838659603) (lf 35738356211743) (lf 13134568226422340206660) (lf 3342701)) (node (lf 4362346527) (lf 56630687883271) (lf 16040960177) (lf 10603749406)) (node (lf 1925295) (lf 14027448519) (lf 16980484285) (lf 13422362691))) (node (node (lf 24740957921293) (lf 16711688375) (lf 6376087635) (lf 3227973)) (node (lf 118209782210711) (lf 864796144299327662) (lf 135805726941383) (lf 3187075)) (node (lf 319523) (lf 40136939708425) (lf 2007267) (lf 13422362659)) (node (lf 15906218149) (lf 114912858284177) (lf 3227907) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 6107586579) (lf 3490073)) (node (lf 1187857) (lf 68723570860085) (lf 1826911) (lf 3391829)) (node (lf 120409073885339) (lf 1613893) (lf 1007723) (lf 116557896908816)) (node (lf 3691372583) (lf 1925325) (lf 16980549813) (lf 136351522422836))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 14295802005) (lf 3506473)) (node (lf 7748434236364146507923) (lf 139101174472885) (lf 1777873) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 139104127590573) (lf 116558702215196)) (node (lf 7046750217) (lf 15906480325) (lf 8389615675) (lf 12885450816))) (node (node (lf 73735) (lf 9002857884217955877012) (lf 14564384981) (lf 3522869)) (node (lf 3691175943) (lf 69823216705591) (lf 13134568226422339960868) (lf 3482023)) (node (lf 88521357631633) (lf 127007486189767) (lf 130857723101360) (lf 117658348077086)) (node (lf 7315267629) (lf 14966972615) (lf 8523604031) (lf 14362001475))) (node (node (lf 95118293082253) (lf 16644571318) (lf 1794259) (lf 3227975)) (node (lf 963870385950048390) (lf 11806208975238779502624) (lf 1071983720075411622) (lf 3441021)) (node (lf 3557138469) (lf 12101532530700077023240) (lf 2023651) (lf 15435874339)) (node (lf 8707709976289488437388) (lf 14027432137) (lf 3326211) (lf 117661166649416)))) (node (node (node (node (lf 4630618117) (lf 136353804124246) (lf 4630618117) (lf 4630618117)) (lf 11215908654132681342992) (lf 14698602707) (lf 3440925)) (node (lf 97317584773257) (lf 68723839311925) (lf 69825364418591) (lf 3539285)) (node (lf 981886983818403986) (lf 46734143692805) (lf 2056427) (lf 9664552976)) (node (lf 6912663591) (lf 1794243) (lf 16712130791) (lf 12214362166))) (node (node (node (lf 4764917767) (lf 16912449643) (lf 4764917767) (lf 4764917767)) (lf 12282405043) (lf 1540282755446358086) (lf 3260715)) (node (lf 99516339626117) (lf 103915996946589) (lf 1859683) (lf 3359079)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 69826438291503) (lf 10469859356)) (node (lf 1333122667527847944) (lf 15906480269) (lf 16846119099) (lf 117660629778496))) (node (node (lf 4899020805) (lf 1396146124410372118) (lf 16711885015) (lf 3506487)) (node (lf 47832447049751) (lf 96114251527134608856825886) (lf 1062975421309026468) (lf 3539315)) (node (lf 10805829777) (lf 127007083520135) (lf 1007699) (lf 15771877406)) (node (lf 7315234829) (lf 14966972559) (lf 8523849849) (lf 15435874371))) (node (node (lf 918828892453707908) (lf 4094124083) (lf 1794261) (lf 3490121)) (node (lf 18790744086) (lf 12953559201) (lf 57731273498697) (lf 3506559)) (node (lf 6778298373) (lf 119311039013061) (lf 2056403) (lf 1032227)) (node (lf 7449485359) (lf 14027432081) (lf 3522821) (lf 15772221512)))) (node (node (node (node (lf 10000343173) (lf 15301697636) (lf 10000343173) (lf 10000343173)) (lf 106114751766673) (lf 1744981) (lf 3440927)) (node (lf 7674638256168252850312) (lf 68723570745373) (lf 14967070879) (lf 3490135)) (node (lf 10537312397) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 9664708624)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 16577781943) (lf 117659958689846))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 12617996332616565440534) (lf 3440943)) (node (lf 954848892909928580) (lf 9298010295745849426076) (lf 1053968771944571074) (lf 3539303)) (node (lf 2214846493) (lf 56630151028807) (lf 16040714415) (lf 10603487262)) (node (lf 1433773) (lf 7449747535) (lf 1711436586065690684) (lf 15772155968))) (node (node (lf 598025) (lf 12282290327) (lf 136903762026697) (lf 3440961)) (node (lf 118208171532435) (lf 106115691372703) (lf 1892455) (lf 3449251)) (node (lf 12953329821) (lf 7896134315035445444742) (lf 679987) (lf 12080021539)) (node (lf 11879686285) (lf 44535388905489) (lf 211114555015232) (lf 1925315))) (node (node (lf 87420906365063) (lf 16845873339) (lf 1745101) (lf 3244363)) (node (lf 1269787) (lf 565315) (lf 7047274569) (lf 86871082516496)) (node (lf 99517413499013) (lf 972888033719779464) (lf 1728691) (lf 13087703092)) (node (lf 16040468655) (lf 14027399313) (lf 3244301) (lf 117661971955796))))) (node (node (node (node (node (lf 1204357) (lf 136353669906516) (lf 1204357) (lf 1204357)) (lf 8781505959783715618958) (lf 5704933395) (lf 3408153)) (node (lf 113810124955783) (lf 9224227824150620029082) (lf 2072733) (lf 3211601)) (node (lf 87421711769747) (lf 1630403) (lf 893035) (lf 9664225296)) (node (lf 125355869642884) (lf 1695949) (lf 16712114357) (lf 126455917625396))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 22817710148) (lf 3375401)) (node (lf 10403094675) (lf 139100906021045) (lf 1827033) (lf 3514795)) (node (lf 52231030448159) (lf 125908377215173) (lf 16980484301) (lf 10469531676)) (node (lf 126455515504774) (lf 14027432133) (lf 2056315) (lf 136351656640566))) (node (node (lf 13355901063) (lf 169328817643556) (lf 9076770979996205891734) (lf 3424565)) (node (lf 2080563207) (lf 69823350956087) (lf 13134568226422340206628) (lf 3244399)) (node (lf 2214830097) (lf 98531217785703672605851654) (lf 15973843152) (lf 13087522846)) (node (lf 128655344124076) (lf 14966989007) (lf 1139548161054703804) (lf 13423370312))) (node (node (lf 42333143965709) (lf 16711688373) (lf 6376087579) (lf 3293509)) (node (lf 118209782145159) (lf 1581121) (lf 131407143297191) (lf 3219847)) (node (lf 417827) (lf 57729259970569) (lf 2007251) (lf 14227767331)) (node (lf 12684992653) (lf 1712335) (lf 3252619) (lf 1032259)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 4362477613) (lf 14430150867) (lf 3522841)) (node (lf 44533509398541) (lf 68723570860061) (lf 69825364451415) (lf 3424597)) (node (lf 120407194820755) (lf 46734412161093) (lf 1941739) (lf 117657408552976)) (node (lf 3154436103) (lf 1695939) (lf 16443547861) (lf 138550545711156))) (node (node (node (lf 1105927) (lf 15436071014) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 9002984002601856041108) (lf 3522857)) (node (lf 99516339626131) (lf 106115557073053) (lf 1777825) (lf 3457381)) (node (lf 86441664369572614550765582) (lf 125907840311429) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 7046733833) (lf 13758931085) (lf 8255135803) (lf 13087801408))) (node (node (lf 4899020807) (lf 1499191) (lf 119311441764553) (lf 3359031)) (node (lf 5838659591) (lf 69823216672815) (lf 134706081079493) (lf 3359091)) (node (lf 106113677910173) (lf 113812943986823) (lf 15973613744) (lf 125354929586206)) (node (lf 4094009381) (lf 16040714439) (lf 69827243532351) (lf 14362894422))) (node (node (lf 112710479126669) (lf 16644571316) (lf 1794203) (lf 3342663)) (node (lf 2214780937) (lf 12953575601) (lf 1108012517094375590) (lf 3539325)) (node (lf 6778363941) (lf 12101532530700077006856) (lf 2023635) (lf 1925155)) (node (lf 1433647) (lf 14027432137) (lf 3350935) (lf 125357748158536)))) (node (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 14430134419) (lf 3490077)) (node (lf 7674566190327676371080) (lf 33538661785629) (lf 69825364353055) (lf 3359063)) (node (lf 1286173) (lf 55530236715013) (lf 1941613) (lf 15771762704)) (node (lf 6912532487) (lf 1925339) (lf 16712130775) (lf 13087719478))) (node (node (node (lf 4765048839) (lf 16913358972) (lf 4765048839) (lf 4765048839)) (lf 12550840499) (lf 1540282755446358038) (lf 3309867)) (node (lf 117110136348821) (lf 139100905971885) (lf 6913040483) (lf 3408231)) (node (lf 8191210140627843104910) (lf 8412670172895966150788) (lf 13503584176538449985582) (lf 136349911810076)) (node (lf 1333122667527831560) (lf 1695823) (lf 1135045110511911098) (lf 125357211287616))) (node (node (lf 139273) (lf 1396149973036613654) (lf 136903762043081) (lf 3522871)) (node (lf 47832446984199) (lf 106115691405495) (lf 1099004218327990436) (lf 3252619)) (node (lf 12953329823) (lf 127008023109831) (lf 1007667) (lf 136350046027806)) (node (lf 90673421238059478307602444) (lf 16040714383) (lf 8523849793) (lf 15436636262))) (node (node (lf 17043571204103) (lf 8254890043) (lf 2072795) (lf 3539273)) (node (lf 18790662152) (lf 12953460897) (lf 7047274597) (lf 3539327)) (node (lf 55528357404677) (lf 972891882211819716) (lf 2056371) (lf 100067638165556)) (node (lf 7449600047) (lf 14027432081) (lf 3547567) (lf 136352864600136)))) (node (node (node (node (lf 11074084997) (lf 15772450916) (lf 11074084997) (lf 11074084997)) (lf 12953460909) (lf 186922681647172) (lf 3490079)) (node (lf 7674638256168252833928) (lf 106115557187765) (lf 14967038159) (lf 3539287)) (node (lf 6936696433977169445004) (lf 97926681115943859833552900) (lf 13429788191944845393964) (lf 86871887822876)) (node (lf 127005875364007) (lf 7315529805) (lf 16577650871) (lf 125356540198966))) (node (node (node (lf 10134610055) (lf 16644030584) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 122609976533143) (lf 3178801)) (node (lf 1237015) (lf 9298023808193998979228) (lf 1876069) (lf 3178861)) (node (lf 18144022470673) (lf 56630687899719) (lf 131407143362735) (lf 98966650126366)) (node (lf 1532077) (lf 6375989319) (lf 16980599021) (lf 136352327729216))) (node (node (lf 110510650499205) (lf 9076653868811560468630) (lf 16711885001) (lf 3506497)) (node (lf 118209782145171) (lf 106115691307167) (lf 13208364209916567371846) (lf 3473785)) (node (lf 12953329809) (lf 8486430125394151096454) (lf 1666398938913718322) (lf 12214255651)) (node (lf 15906250925) (lf 1513254010252525584) (lf 3162371) (lf 16643981379))) (node (node (lf 96217938927759) (lf 12819325083) (lf 2072789) (lf 3293515)) (node (lf 17044376608787) (lf 581699) (lf 66527500738633) (lf 9663963152)) (node (lf 125906229502117) (lf 972891882211819656) (lf 9224480056518695862450) (lf 109963242962996)) (node (lf 12819226791) (lf 1712273) (lf 3457297) (lf 125358553464916))))) (node (node (node (node (node (lf 1597573) (lf 138552693194836) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 6107619411) (lf 3424537)) (node (lf 113811198828687) (lf 1548349) (lf 14295867549) (lf 3244369)) (node (lf 102815008792731) (lf 1728707) (lf 909419) (lf 13087408144)) (node (lf 125356406513796) (lf 1679555) (lf 16980549861) (lf 12080472116))) (node (node (node (lf 11074183301) (lf 15772467302) (lf 11074183301) (lf 11074183301)) (lf 3691421747) (lf 14564368581) (lf 3408169)) (node (lf 10403111059) (lf 106115557138605) (lf 1827025) (lf 3342691)) (node (lf 17044242358287) (lf 117111478853765) (lf 16980484269) (lf 13087506460)) (node (lf 2617548809) (lf 1712333) (lf 8523849851) (lf 138550679928886))) (node (node (lf 13356032135) (lf 12685058213) (lf 9076798002144061472918) (lf 3473717)) (node (lf 3691241495) (lf 69823350956063) (lf 13134550210374361710628) (lf 3285391)) (node (lf 4362346525) (lf 98531217821735768159698950) (lf 15973843120) (lf 109961766567966)) (node (lf 1417261) (lf 16040730831) (lf 8523735135) (lf 14227767363))) (node (node (lf 9887797121270329483268) (lf 12886393012) (lf 12765696389844703002650) (lf 3342661)) (node (lf 819742003734659206) (lf 4362575921) (lf 1108016365720846534) (lf 3391869)) (node (lf 811043) (lf 12101424440460528091144) (lf 2007219) (lf 14362001443)) (node (lf 15906349229) (lf 14027448465) (lf 3260675) (lf 1597566)))) (node (node (node (node (lf 106662426886276) (lf 14362173526) (lf 106662426886276) (lf 106662426886276)) (lf 3288702993) (lf 14698586323) (lf 3293467)) (node (lf 44533509529617) (lf 35738221977645) (lf 69825364451359) (lf 3473749)) (node (lf 120409073901723) (lf 55530505183301) (lf 1958123) (lf 125353990062096)) (node (lf 6912598055) (lf 1794255) (lf 16443547829) (lf 12080627764))) (node (node (node (lf 4764803079) (lf 16643981419) (lf 4764803079) (lf 4764803079)) (lf 3691405331) (lf 1761367) (lf 3162411)) (node (lf 117108525670547) (lf 139101174472877) (lf 1712289) (lf 3506533)) (node (lf 7010483411371519295630) (lf 125908377182341) (lf 1957999) (lf 125354795368476)) (node (lf 1333122667527847972) (lf 1941709) (lf 16980599003) (lf 109964048269376))) (node (node (lf 1140924421) (lf 1396149973036711974) (lf 136903762043093) (lf 3408183)) (node (lf 5838921751) (lf 69823216672799) (lf 1099008066820260036) (lf 3391859)) (node (lf 10805829789) (lf 127008023060679) (lf 15839396016) (lf 126454441230366)) (node (lf 7315234853) (lf 13893165199) (lf 69826438225983) (lf 15301640259))) (node (node (lf 95118293049477) (lf 1531963) (lf 14698569883) (lf 3408201)) (node (lf 153933775552520) (lf 12953575585) (lf 1108016365720617126) (lf 3383707)) (node (lf 3557072901) (lf 114912455614661) (lf 2023603) (lf 16643981347)) (node (lf 3288719399) (lf 114912724066449) (lf 3416479) (lf 126457259802696)))) (node (node (node (node (lf 9592613182895642705925) (lf 14362329174) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12953460911) (lf 14698569875) (lf 3522845)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 12913288357382577569822) (lf 3408215)) (node (lf 1279055281669775386) (lf 55531042086981) (lf 68726792429645) (lf 136349106503696)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 16712130743) (lf 109963377180726))) (node (node (node (lf 10134560903) (lf 1032299) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 1540278906820018198) (lf 3326251)) (node (lf 117110136283269) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 8191210140627843072142) (lf 1630279) (lf 16040911055) (lf 138548935098396)) (node (lf 876603) (lf 5436465223) (lf 2072701) (lf 126456722931776))) (node (node (lf 4899086345) (lf 12819292327) (lf 14564368585) (lf 3277119)) (node (lf 84023517546408279781031942) (lf 106115691405471) (lf 9003074083391570215076) (lf 3375481)) (node (lf 106113677893777) (lf 118211393151111) (lf 811091) (lf 138549069316126)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 8523817025) (lf 1925187))) (node (node (lf 25840603766799) (lf 12819341499) (lf 1794205) (lf 3162443)) (node (lf 153933775552520) (lf 869299194305052832) (lf 66527500755017) (lf 3309953)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 1859795) (lf 105565196386356)) (node (lf 91277957943850287122137102) (lf 1712329) (lf 3383707) (lf 138551887888456)))) (node (node (node (node (lf 13221568645) (lf 136354743648356) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 22817710162) (lf 3178789)) (node (lf 5570224147) (lf 106115557187741) (lf 14967038111) (lf 3391835)) (node (lf 1302559) (lf 117111747322053) (lf 16980484325) (lf 98966515908636)) (node (lf 127005338427527) (lf 7315497029) (lf 2039929) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 16912466044) (lf 11208351879) (lf 11208351879)) (lf 1387141674136125476) (lf 9076798002144061571270) (lf 3277107)) (node (lf 2080563219) (lf 1564735) (lf 57731139018789) (lf 3244397)) (node (lf 35736342749213) (lf 47833655336967) (lf 1076488969238724782) (lf 100066161770526)) (node (lf 1925293) (lf 7449731143) (lf 16980598973) (lf 138551351017536))) (node (node (lf 79174032212100) (lf 12953510069) (lf 1117012018962530504) (lf 3547567)) (node (lf 100615985488007) (lf 105015911309471) (lf 13208364209916567371814) (lf 3506553)) (node (lf 864779649745649808) (lf 8486466157489704943750) (lf 2023669) (lf 12885426211)) (node (lf 12684992677) (lf 14027448521) (lf 3187075) (lf 16644595832))) (node (node (lf 113810124972175) (lf 16845889723) (lf 1745053) (lf 3342667)) (node (lf 32437673631771) (lf 680003) (lf 8121032805) (lf 98965710602256)) (node (lf 125906229436549) (lf 972891882211803272) (lf 16980582645) (lf 116560312827956)) (node (lf 11745419407) (lf 1728595) (lf 3358995) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d2420c33d0865 0x1ba435548438802 0x17dc34a8438908b 0x902423c0f70c06) (w 0x1bbc34a4849844e 0x2136377864c9097 0x3cc128884f8c06 0x1ba43734851844e)) (q (w 0x134c2b184d88dcf 0xb340c5824e89a7 0x178c2f286310372 0x33c07944d98002) (w 0x2156425860290a7 0x215e02b80f7086a 0x2166250849b072d 0x94242dc55b0869))) (q (q (w 0x217e069885d844e 0x472430c401083d 0x111a431c105015a 0xd24220c4410ada) (w 0xc9c2164447893a 0x902433c0b710cb 0x147c3c148698522 0x162c41d486b8f1a)) (q (w 0x5543ab486d8b0a 0xb740e2486f8f7e 0x1ba4308487185ae 0x1a5437786888c23) (w 0x1d540aa87bc90e7 0x21de374865890eb 0x1b362fb86cd0ab9 0x168a43cc5830b45)))) (q (q (q (w 0x1b6c322487b8b26 0x1adc36586988c8b 0x21f642686408d33 0x1a2a43fc557098d) (w 0x147c26748818dd2 0xbac43b86429107 0x22161a7844490ef 0x110a346c6db0d19)) (q (w 0xd442204887893e 0x222e1fb837c9113 0xbac32d86450489 0x2236326824e8cb7) (w 0x205a447c2270485 0x15fc3c648918b2a 0x17c430a48938b0a 0x15fc2c488048be3))) (q (q (w 0x18d4351867c8c2b 0x18da44ac1b90706 0x1b6231bc1b90bda 0x131a44bc6430dd2) (w 0xe941be48998ab2 0x1ba4321489b86f6 0x1f7e3ef800e913b 0x227e34886a50c91)) (q (w 0x89c450c4210486 0x1ab4365868e9147 0x229e2638421114b 0x1b62348c6a50d21) (w 0x1bbc35948a99102 0x22b628f85449157 0x14fa31ac6350371 0xeac2a248af879a))))) (q (q (q (q (w 0x11a41d483969163 0x3a459c4b10796 0x191437547458e8a 0x22d6162824e8c8b) (w 0x22de32186e90c4d 0x195421d85f50d39 0x22ee19284d49173 0x90245ec5b30af9)) (q (w 0x116c2d148bf8ab6 0x230e36a85e29183 0x712462c0010c62 0x19ea463c2a5056a) (w 0x230e1c180011186 0x19ba464c227047d 0x93a337c68b0dd2 0x5c426348cb844e))) (q (q (w 0x4c413e82e2919b 0x17b42f542e3826e 0x17b611b80aa8bd7 0x1aac20e85570985) (w 0x15f2355c5ef0d16 0x1a9434d48cf8472 0x1eba468c6530d37 0x168a469c7b50622)) (q (w 0x148426748d58b02 0x2366200843291af 0x7762a681dd0a89 0x236e2c1844f0b45) (w 0x23762a281dd0a59 0x94a46fc1f90345 0x1a9433948e191a2 0x18362fa860c8ce7)))) (q (q (q (w 0xc4420e48e381f2 0x1a3634686ea91cb 0x178e2f285e30001 0x1c6a2f2c5f71119) (w 0x160426746eb80aa 0x10943378366911b 0x239e30280f886cf 0x107a474c2630f51)) (q (w 0x23b612188eb8ab6 0xda2477c3d90a89 0x41c09948f18a02 0x22f620988bc91e7) (w 0x1e0a478c05b11e1 0x3ca47ac77d0622 0xc443cb48f7817a 0x17d431648f98f3a))) (q (q (w 0x19562fa86548c5b 0x223c2fac5f50c95 0x1fb247dc6930c97 0x6e247ec3190626) (w 0x18c40dc48c5918a 0x23fe2ac824e8c63 0xe0a480c05b06d1 0xa740e2467b8cf6)) (q (w 0x240e28f84d0853b 0x190e32186e90c09 0x2142482c8450c4d 0x19c2483c0c7059e) (w 0x242630486718d96 0x1092485c66f0841 0x1342486c5ef0d16 0x31c12a490f8a56)))))) (q (q (q (q (q (w 0x244e42780f69223 0x248ac8810c09 0x1efa2eec5df0bba 0xb3c48845df84c6) (w 0x224c0b88820922f 0x1a2c20f49198b02 0x1b2c31445ef8bde 0x10da345c6090c53)) (q (w 0x1004067885310aa 0x247647084369237 0x3ca48fc5f50485 0x107a490c41f122a) (w 0x5941214923922a 0x105c2be492582c2 0x24a602a870c924f 0x1ed2495c30b0839))) (q (q (w 0x24b60b4817109aa 0x181a497c1711015 0x8e414246078db6 0x24c616182548db7) (w 0x1e6a499c4011241 0x1cfa49ac7b304c6 0x1a2420f49378192 0x1a5634a85f71273)) (q (w 0x94a49dc6430485 0x12407b493d844e 0x250619784d4927f 0x250e0b885010361) (w 0x17de2fb864d04a5 0x1812326c06b0131 0x3da4a2c1170c22 0x16c4a149099212)))) (q (q (q (w 0x2bc08280aa928f 0x252e37786249293 0x110a4a6c0a50261 0xa042be494f881a) (w 0x7fc04442818506 0x254614c87228507 0xa724a9c8d1086d 0x6f415e429d854e)) (q (w 0x21f412041bd8572 0xae642780f2854f 0x246a15ec47f0e71 0x10342164955828e) (w 0x90c2ac84c492af 0x256e02d81b292b3 0x257621b855709b9 0x257e07f81011129))) (q (q (w 0x25862c984b909d9 0x10fa337c66f06d9 0x126421f4963893a 0x105422249658826) (w 0x1f7a4b3c59d01ba 0x2f4078496981ba 0x25ae34a884281e3 0x25b602d80550e11)) (q (w 0x1dfc4b5c40112d5 0xab40e2496f8b06 0x234c210429f853e 0x14c42998894855b) (w 0x25c61fb837e8a63 0x13a24b9c02b0309 0x21cc21b49758972 0x21ce200833d10c2))))) (q (q (q (q (w 0x108c346c68d0b75 0x229645284c292ef 0x1cf24bcc101022d 0x21663bd878910b2) (w 0x108235bc6cb0d6d 0x25ee1b0840111ea 0x12c24bec3e50961 0x1274258497f893e)) (q (w 0x252c359498187ca 0x1d403b88c48d67 0x4ac09680ff01fa 0x124c3ab494b827a) (w 0x108a4c1c815107e 0x1b2c3564985913e 0x62419b84ec8d5b 0x262619b84e0930f))) (q (q (w 0x253a4c5c1070509 0x13e43f7494f8896 0x147c2e2498d8a06 0x26462e98806931f) (w 0x15324c9c03b09d9 0x17ac000499587ee 0x464031895e8bd7 0xa6c4cbc13d022e)) (q (w 0x4ac03c807712be 0x4f4309861b025a 0x1e62cc84ec80ef 0x174c3d4412d8972) (w 0x186e03e81368c27 0xda24ccc4b509bd 0x9ec2be499b9216 0x267e25a84e0933b)))) (q (q (q (w 0x1fc1eb49a1867a 0x269619281849347 0x133a4d3c3630841 0x7124d4c5210642) (w 0x135a4d5c2af0542 0x70415d49ad8972 0x12e427342bb8376 0x26c610b89aa935f)) (q (w 0x20824d9c57109ad 0xa0a4dac7f70622 0x144c2da4283807e 0x14fe287853e8b6b) (w 0xd721afc30506bd 0xc2425d435d860a 0xd6e182835a8977 0xcd220cc3070831))) (q (q (w 0xc0c19843358606 0xcce18183328663 0x14b2223c451088d 0x143c457452d8a1a) (w 0x236e2ca88da915f 0x147248cc57f1231 0x141428d451d8a0a 0x66e0b1819a8a37)) (q (w 0xc72118c1650461 0xbf41a3431d85f6 0xd1617e8344868f 0xc6a29ac5070a69) (w 0x142425b431b85f6 0x5e60b08178896f 0x243a45dc58d1175 0x16344a0490f8b0e))))))) (q (q (q (q (q (q (w 0x13ce27989a09283 0x22ca4d0c0d31261 0x141c29848b38606 0x25be2c2896e8a63) (w 0x226cc16109b1 0x178400045e98bd2 0x62f380008bc3 0x28200bc5f3002d)) (q (w 0x18bc0dc40a18bfe 0x6e631981b88bcf 0x7da0eac63903a9 0x18fc11841f78c76) (w 0x17ce33b83828463 0xe0a2ffc6790705 0x19fc1c1462f8cfa 0xe8e34083a28707))) (q (q (w 0x12da233c69f08cd 0x1b3c2ae44b78d4e 0x18e6369855c8c67 0x18622aec6d10ab9) (w 0x1bbc05046198dde 0x75637481d48143 0x119a1d1c6e90745 0x1ba431944678dd2)) (q (w 0x17f636585fc8c67 0x1872305c6a50c15 0x197c30b461d8d4a 0x5e32f80168c2f) (w 0x17ca2f3c6e30bcd 0x1b942fc45f38dc6 0x178637285e08bf3 0x198a2ffc6e50bfd)))) (q (q (q (w 0x1b54335463b8daa 0x636380008c7f 0x183a0dcc6c70371 0x1a8c332460f8d46) (w 0x17a635185e88cbf 0x3a317c6a30c5d 0xe3400746638fb6 0xc1e183800e871b)) (q (w 0x3a181c303001d 0x1f6400746658ec2 0xbe617c800e8cd7 0x3a182c305001d) (w 0xe1c00743098612 0xe4e1c9800e870f 0x3a33bc7d1001d 0x1f2400746798f8a))) (q (q (w 0x19fe3d6800e8cfb 0x3a340c7e3001d 0x1f34007469f8fce 0x1a963ca800e8d47) (w 0x3a353c7d5001d 0x1c1c00746c78ef6 0x3e393800e8d97 0xe5a006c00d072d)) (q (w 0x2c1cb4007800e 0xe5e0b384b68017 0x1cda25bc17112b1 0x1fb2367c2910526) (w 0x2312368c50309fe 0x9040b7822b0452 0xc941bf46d3848a 0x343ef46d587ee))))) (q (q (q (q (w 0x1b8e41880070016 0x942372c59b09d9 0xb3c42f46e98caa 0x1c1e44b82408ddf) (w 0x14140e5839f1129 0x178a393c4c5098e 0x10d421c8409067e 0x1941ed83a28ec3)) (q (w 0x1fe21d1c517061e 0x208a1edc8230622 0x20fa3bdc7f909fa 0xc6a3cac5d90bae) (w 0x100c46146618cc2 0x245421247ad880a 0x23123e4c0f90f8b 0x7123e6c18f032a))) (q (q (w 0x27210dc21b042a 0x3042f147d18092 0x1f660c989988fab 0x1f6e0b18161035d) (w 0x8dc20a80db0155 0x1802055c0ad020a 0x94206bc0d70002 0x1f8e0608601845e)) (q (w 0x23da3f3c25f0f49 0xb6c3ac485f8272 0x156c12848978f52 0x2204426841f118b) (w 0x31c07986050c06 0x25661d6807291ef 0x13824dbc0c701ed 0x3433f49b98326)))) (q (q (q (w 0xdb24ddc0070016 0x94a4dec05b0622 0x2c34f49bf8322 0x1f524e0c839000e) (w 0x39434f47d58196 0x271606382509387 0x195a444c0e11111 0x6e613882d30372)) (q (w 0x1f7a169c59110cd 0x25a232bc0db01c2 0xbec20e486781ca 0x1af428e496985fe) (w 0xbda4e3c5050be6 0x179c31e49c990e2 0x17cc34142138426 0x16641a7843e8be7))) (q (q (w 0x1a0e0e5851c8c7b 0x23c24e5c05101f1 0x231a4e6c2fd05f6 0x13824e7c50f0402) (w 0x97c3d449d18ab2 0x7c40f7825493a7 0x58c0b081b093ab 0x276601984e093af)) (q (w 0x26660f981ef1331 0x168426286ad0db9 0xc5c3d649db896a 0x27764b4841f084a) (w 0x1cda1e0c3c109b9 0x27624efc2ab0552 0x238c37049d98062 0x1b7c2d049e18b42)))))) (q (q (q (q (q (w 0x183437049e38c16 0x279e2d080f713cb 0x1c6c3ac81511391 0xd3c03c49c99072) (w 0x130a03cc7f9105a 0x15407c49e9896a 0x27b602d81b093d7 0x27be31486dd0b41)) (q (w 0x21c24f8c25f0ebd 0xd3c27349f38a4e 0x27de02d836a93eb 0x3e24fcc02b0605) (w 0x27c20f49fb80b6 0x340058676813f 0x1440da49fd800e 0x69c12949ff82e6))) (q (q (w 0x280e30580f29403 0x6d2502c0b70d01 0x1b7a345c0f90d16 0x85c0e24a078ce6) (w 0x282e071825c9413 0x1aaa3ddc7bb1375 0x6ca355c39b073a 0x88438049bb93de)) (q (w 0x2836110871a8e03 0x13ba507c0c704a5 0x183407944ef8ad6 0x31c508c5a10dc2) (w 0x285602d89e09427 0x1b762d086b70db9 0xfa603f83e90131 0x146a50bc00d0609)))) (q (q (q (w 0x153a50cc62f0d82 0x13a24f9c2f713e6 0x1a8a50dc539033a 0x204400680070016) (w 0xd440728444943b 0x1acc0d94a1f8b3a 0x131c48281b08d67 0x1fd2482c4b50326)) (q (w 0x149c2a74a2193f6 0x27ce0a889f29447 0x952512c1930361 0x54417b4a279226) (w 0xfec4f94a298442 0xefc27049f38442 0x64c25a84f50fb2 0x1134206863c877f))) (q (q (w 0x3dc42789168c7b 0xd3c1be4a2b818e 0x26264558988945b 0x28be21683a90665) (w 0x1712518c0050162 0x149c2e24a338b62 0x39a51ac1c5118e 0x28de221843f008a)) (q (w 0x27e20c6c18d0365 0x1c1994a398016 0x28ee32a86ba8667 0x1f222f2c5e50c49) (w 0x344e04a3d8622 0x1acc27049c19072 0x1ace27a84b50326 0x282251fc60b01dd))))) (q (q (q (q (w 0x19a41a34a09843a 0xd241a88a168cd3 0x29060588304942f 0xdfa521c40d05a5) (w 0x92a191c3ef0646 0xcd41bd43ef846a 0x8040d14a459136 0xc8a523c4ed09ce)) (q (w 0xfec1be432380ba 0x12ee28884ba9493 0x292e1be801f06e9 0x10b2526c33506e9) (w 0x3942204a4f8162 0x10541834a5186a2 0x86403e809894a7 0x295e19b837c94ab))) (q (q (w 0x130a52cc0c70e95 0x1f1a52dc30f0a2e 0x197c3604a5d92d2 0x6660cc825294bf) (w 0xeee1dd83b709b9 0x137604d80190131 0x1092498c0c71261 0x640394a618632)) (q (w 0x12c200cc0990136 0x29962508a6387be 0x841d8811b00e5 0x8604a809b03b6) (w 0x10b20edc3cb06bd 0x147c0c24a678b06 0x25da534c5c503c6 0xda24bbc5510aae)))) (q (q (q (w 0xe44c94a6b8622 0x29b6290854e9327 0x11c10084e50349 0x29be06988428403) (w 0x13424d2c3271349 0x1342538c52302fa 0x12e44464a738972 0x29de206844494eb)) (q (w 0x138253cc3110849 0x3ec08b4a7b8d32 0x212c455895c94fb 0x29fe0fc81a492bb) (w 0x29da540c3f70a9d 0xfdc2584a7781ca 0x107a542c4511507 0x33c21b446388c6))) (q (q (w 0x2a2642686d6950f 0x1604545c4b90af9 0x280e5018648951b 0x2a1a3e2c7c501e5) (w 0x902547c2ff05fa 0x23da548c41f113e 0x174c3f24a938276 0x2a5e36b85a0952b)) (q (w 0x139a54cca870f95 0x16644fa4a9b8696 0x3400382f893eb 0x1f5c1d383e505f3) (w 0x26164c28240953b 0x4da54fc47d0f8d 0x263a1e4c4b10792 0xaa40894aa18b0e)))))))) (q (q (q (q (q (q (q (w 0x140c1b44aa384f2 0x602552c2fb05fa 0x16644424aa783c6 0xc0417e89b8910b) (w 0x2aae192842c9553 0x2aa254aca950fc1 0x13c42d086d71156 0x19cc4e64aa98f9e)) (q (w 0x1f3c27e85a10dbe 0x2ab64258a86939b 0x1f92526ca4b1499 0x1ba434e4aaf8bae) (w 0x2ac655787aa8dd3 0xc0417f85a50d99 0x33c0a387c48b4b 0x2ace1f384b08f8b))) (q (q (w 0x90c55ac5f50d61 0x16542278442956f 0x2aee16287e49573 0x2712443c453110d) (w 0x18cc3274abd844e 0xbec17f8984957f 0x25564aa8724930b 0x2a3a560c3a90859)) (q (w 0x1f1c4b486891096 0x2b162ea87e09587 0x2a62563c0cf0875 0x2a6617f82fd08a6) (w 0x2b1e17f82fd158d 0x2972564c2cf1579 0x5c455b4acb88b2 0x1a5c4408aca956f)))) (q (q (q (w 0x114c2d14a999532 0x10fc02284429597 0x2b3e1ab8440959b 0x15fc568c5950b45) (w 0xf14209800a95a7 0xdf444d84450882 0xe4021859508aa 0x226e2ca8aca878b)) (q (w 0x160c2c089931489 0xc1a985a30ac6 0x2b0c3e54a458b26 0x171412384d09587) (w 0x12144aa87aa95ab 0x255654f82fd04ca 0x2aaa54fc05701ed 0xd5c2244aab8b1a))) (q (q (w 0x2b6614c824095af 0x2b3256dc5030b41 0x222256ec5690ae6 0x281c5524889893e) (w 0x2b62503c5030b42 0x115c5614aa5844e 0x2b6a561c79308a2 0x2b7e3e188810db2)) (q (w 0x2a1c42586d715b5 0x2b7c52e844b0f96 0x1f0c3c982ff05fa 0x1645034ac39586) (w 0x2a760058a9c940f 0x1f4a56fc4ff0b41 0x27343e18aa90c7a 0x212c52e8a8f0f96))))) (q (q (q (q (w 0x168436c86d71102 0x1e4c27f84bd0952 0x17142d88a088c7b 0x1f8428f82ab0a9e) (w 0x2abc3d587e50ba6 0x12bc31e87cf0b1e 0x174c3f0463d8fae 0x2732554c5b1139b)) (q (w 0xa742c78aa9131e 0x1f943eb8a09042e 0xbe600582f8931f 0x153c2a683af07a2) (w 0x129c4c784690fae 0x1f0c5038704894f 0x129c25883f707fa 0x28ca253c63d1586))) (q (q (w 0x1f5c54e498f8a3e 0x281e1d389cd87ca 0xbe2253c4a71561 0x122c21987cb1302) (w 0x11cc23d8a070962 0x1b5c440884b14ba 0x129c3e78adf0db2 0xbfc3eb82fd0c7a)) (q (w 0x1f5c17c44a79586 0x18f62088aaa85f3 0x1682503c4b909a9 0x13fc3e748a99152) (w 0x1b642d085a51542 0xbfc21086891102 0x1f1c3bc822705f6 0x26122d2c793094e)))) (q (q (q (w 0x1e4c11385a5050e 0x16963e384a70ef2 0x261434485b90d99 0xbfc2d287e10842) (w 0x1e4c113830105f6 0x129e3e384a70ef2 0x169624c849d05f1 0x129e253847d1529)) (q (w 0x26122dcc34b06e9 0x1f84392c7250532 0x1bba3e7c4810906 0x1f1a377c0d31172) (w 0x1e4c113847b0f9e 0x2a3c56887ca8f9f 0x1f1c21186891096 0x1f3c3bc858508f6))) (q (q (w 0x1f743c982fb05fe 0xb141284423894e 0xbe423b87248f9f 0x1f8446e82270a6e) (w 0x15fc2c087790f8e 0x164c2d185850b06 0x1bbc3a147258fae 0xbf424d86ef8fca)) (q (w 0x1bba3ebc48b05fe 0xbf43eb82f90942 0x16943e5848b05fe 0x195455d825485f3) (w 0x64c0678ac70d3a 0xbe43bc82650f56 0xbe624585a50f96 0x1f943e589551589)))))) (q (q (q (q (q (w 0x161413287ab1136 0x283c06389128b4b 0x554382874300aa 0x4e4133819302ba) (w 0x16943c98779044e 0x1c943e982f90962 0x1e4c25387dd0846 0x11cc1b387c685f3)) (q (w 0xf6402d82fb05fa 0xbe41fb87c305f2 0xbe41f882f9139a 0x1e4c25387dd1532) (w 0x291c1e284ec85f3 0x3d21b3c34f0b2a 0xc941ba43c5922a 0x129e15f825c8847))) (q (q (w 0x133a2d2c4130885 0x15942bb84d5154e 0x1c162c388828ddf 0x1342392c59d04b9) (w 0xeac19a47438a46 0x151a3bcc3751496 0x1e4e28f8aa11362 0x19f23e9c85b04a5)) (q (w 0x200c0058007001a 0x110c1ac8a528faf 0xd7a441c5990882 0xdd41bf83cd0076) (w 0xa421583349173 0xcf40d3836892ab 0x166c467498589e6 0xb2c1668894919f)))) (q (q (q (w 0x273622c88789363 0xac529c3a90661 0x147c2678a5d89a2 0x273454ac4b9151f) (w 0x164c2bf85a308ba 0x2a7601581809533 0x25321f1c3e31345 0x9f4089494d8146)) (q (w 0xf7c1f5800a84fb 0x2aa642d82509347 0x2abe425884d019e 0x26fa558c13b01e5) (w 0x18d42f480d581aa 0xcdc52486fc937f 0x6c427082110092 0x194431486b70fb6))) (q (q (w 0x1dcc3b588b509ea 0x5940b185a30b26 0x1d7c2c2816702c2 0x1174130875d04ca) (w 0x58c19e84e08fb7 0x58c4f64a4982ce 0x174c3b749ed82c2 0x290e2268a429577)) (q (w 0x59c0b08311098d 0x2b162e987729587 0x107a4bac19d12e9 0x175c3b94ac79152) (w 0x27c4130876f15a3 0x2b8628f8a7293e3 0x2a5a45ac8b50ee5 0x2a241294a97909a))))) (q (q (q (q (w 0x5940b18ae38b42 0x2c006866495cb 0x11f43b24665800e 0xd3c270876a95cf) (w 0x114424f8441066e 0x31c45587670e76 0x2b9436b80bd019e 0x1d740b381630b42)) (q (w 0x18b44f6473b93e2 0x1cec3b185a10dc2 0x71410b8a808e77 0x15c42d884d102fa) (w 0x162c3b6851f0b8a 0x1d8c568875f0556 0x1da24f6c73b0a06 0x1cee39d89ed09fe))) (q (q (w 0x27b639d82650edd 0x133c240817f0661 0x12e428f89cd09a2 0x14043b587690b26) (w 0x1dbc2c5876309f6 0x15a45504ad18e76 0x11743ed85a30ed2 0x1cec3b7858b15a2)) (q (w 0x1da42b5890295a3 0x91c22e87db0b46 0x162c39d876f15a2 0x1dac57087688fb7) (w 0x1f6c3b184fb0a02 0x1f6e2c58ad1048e 0x6c4312884d1169 0x1f6c0b0816502c6)))) (q (q (q (w 0x27c43ae89ed0ebe 0x1d9c09c891a8fb7 0x1d942ca83371166 0x11f42d1837d06fe) (w 0x1d8c37e845d07f2 0x1f6c024805b00aa 0x162c4f8875d0eda 0x94a37ec73b0ede)) (q (w 0x238421a473b819e 0x22d60be890e8fb7 0x2386206844d1555 0xcc2481c5851135) (w 0x1004319490f8756 0x2aaa4f6c16702ca 0x1d8c3b488bb0492 0x1d8a568c4fb09ea))) (q (q (w 0x292419b80491116 0x1dac56884e113ae 0x27342b5856d0b26 0x169c4f6876508b2) (w 0x193c37e877102ce 0x94c32886b70c52 0x1d744818767019e 0x1dcc0b2816313e2)) (q (w 0x1bf456287709207 0x1dba37ec9030ede 0x51407c4903958a 0x27b627c85a093af) (w 0x1d6a4f8c3cd06b5 0x5840b286fd0486 0x240a562c89d1493 0x165c4e6490384c6))))))) (q (q (q (q (q (q (w 0x1d7c2ec876f15a3 0x1d72481c7651206 0x5940b189030e76 0x168a39dcac50c9e) (w 0x1a4420f490388ba 0x10044928649158b 0x1cee37e875b0e76 0x218434985f51491)) (q (w 0x1cee39d877115ce 0x25d2492c42714e9 0x140456149758b36 0x1dc42ea87729493) (w 0x114c3b34ac38afe 0x16542d18ae18e76 0x2b0e561873b0ece 0xdea572c8db0ec9))) (q (q (w 0x13841858049066e 0x1dac27a84c70362 0x1da4524876306ce 0x2b842d185630b02) (w 0x191c45586290d5a 0x98c3ae888f0c82 0x59c0b0876d02c6 0x1d7c39d87670b2a)) (q (w 0x2b9437e875b1586 0x19920b1c73b0ece 0xf1c29f41678eda 0x25fa1e3c5470a9e) (w 0xac198466587fa 0x14941f8854e8ebb 0x149c29d81c49493 0x59c1f2854f0a9a)))) (q (q (q (w 0x175c3af8a091492 0x16c40b1876f0eda 0xdfc3b14a498b5e 0x4e407c804906ca) (w 0x182c39d87671302 0x1d6c0b282430c92 0xc2c1f281610dfa 0x1da429b879286cb)) (q (w 0x1d8c27b84fd0ed6 0x59c212836508a2 0x120423e84750eca 0x29242d085d70ebe) (w 0x1a4439d87670eda 0x90c44e86d90c92 0x1d6c0b281630ede 0x1dc43b981610dfa))) (q (q (w 0x5840b18aba82c3 0x58e0ef84d082c3 0xe5a0b0c1610ee5 0xea44aa41658602) (w 0xc062068ab882cf 0x1b521b2c4511111 0x13c44cf439788ae 0x1bf62ca88868dab)) (q (w 0x2a3239dc587131d 0x167453b475b8b26 0x1d8e27889da8ebf 0x26f23b2c5911461) (w 0x162c51a47678a02 0x1dae27a89048ed3 0x1f62275c4ef09d5 0x10443b244ef89ea))))) (q (q (q (q (w 0x13e427f88188ecb 0x1dbe25a88cc8edb 0x16823b8c00d1471 0x17940d747078e0e) (w 0x64c27a899903ea 0x227412141f589de 0x17960b882270c4e 0xc6c2d484050c71)) (q (w 0xd8c1cf86830bd2 0x131c26287270022 0x6bc017864b0d62 0x197c35e85e50362) (w 0x93417c86350bce 0x64c27a84e1077e 0x5c411381f5096a 0x7d60b084ef0a0e))) (q (q (w 0x102e2d6840b0c71 0x16ac18d87ad0c71 0xe7c33d89c70c76 0x100c330468382c2) (w 0x16b420586390bba 0xe7c0e581f50d06 0x1ac426384c506c6 0xefc12682f90c96)) (q (w 0xbc0d784ef0a0e 0x64c27a84e10362 0x1b321b1c161096a 0x5dc12143bf82ca) (w 0x149c10f854e8817 0x16b644f82448a0f 0x171414385dd883e 0x1a0e067896a8cc3)))) (q (q (q (w 0x1342358c4850e45 0x1c9e28f8aa10ae2 0x19c43568985098d 0x2394344868f1156) (w 0x1f4a3b9c4b50802 0x2a1a3c9c84d1096 0x16c19e80f510aa 0x100434a47d3819e)) (q (w 0xc2c09c87c88fb3 0xdf41ba84b10092 0x210c19b848b07ee 0x1ebc22e87d9150e) (w 0x1e4406784010fa6 0x1f6623e87b104c2 0x18144408a990559 0x11743d7805b01ea))) (q (q (w 0x1f643db85930b46 0x1e442bf8401019e 0xab6130847d0f62 0x15fc156889b0f65) (w 0x10240618436855b 0x2ad426347d9867a 0x215442148878486 0x9cc127485581e6)) (q (w 0x23fc26f427184e2 0x22260f981f104e7 0x27f2466c0cf01e9 0x30c21a48ff903a) (w 0x30c1a088c2920b 0x230e0b088430866 0x125e2ff86a1092d 0x29022ffc33d086d)))))) (q (q (q (q (q (w 0x8bc12940b7816e 0x7240bc46a181a2 0x2b7c3c986d682f3 0x174c4e04955819e) (w 0x263e2e98838930b 0x2c003800d0d95 0x211425b47158e2a 0xdc01d84409333)) (q (w 0x16641a78964933f 0xb3c0698254937b 0x276e0a98130938f 0x2252336c66d0689) (w 0x27f60b0848d0922 0x3da518c2290481 0x252a51ac0c90286 0x5844af494b82c2))) (q (q (w 0x1de0b0807692bf 0x14c24cbc161132d 0x584369453182c2 0x1f360b087cc8da7) (w 0x1782000c1610001 0x5843d645e182c2 0x17ae0b085ea8f5b 0x17a22f1c1610bc5)) (q (w 0x58431a45e982c2 0x18de0b086368c6b 0x179a318c1610c61 0x5843b045e782c2) (w 0x27760b089dc8ec3 0x225206bc16101ad 0x584109489582c2 0x6e60b081b88427)))) (q (q (q (w 0x26c23eac1610fa9 0x5844df49b182c2 0x26fe07186fc82c3 0x28e63ce84f10f3d) (w 0x1b12520c5771175 0x75c2a446c58bc6 0x164c4164a4983c6 0x2a36067885494ef)) (q (w 0x2a6629283ed0a89 0xbda55cc5eb0705 0x156426f415782ae 0x195455dc8ab04a6) (w 0x110a561c6e10dae 0x2b8620a859d01ba 0xfdc572c51f0a9d 0x2ba60b8824295cf))) (q (q (w 0x2bae441835d0881 0x50c576c0c910a9 0x6ec0e082b695df 0x2bc61868ab88383) (w 0x2bce11380cf04a1 0x2bd624980c90869 0x23b2563c401158d 0x1b8436c85f51102)) (q (w 0x2bde2e9883491db 0x143428783f70a89 0x144c2c385c495f3 0x1d742684afb8a1a) (w 0x1444286838b099e 0x2bfe0b881b495fb 0x143c274804709cd 0x2a5c1274b018a22))))) (q (q (q (q (w 0x19ec31f8344952f 0x144c2c585c4868b 0x64c54b45138a1a 0x64c4654a97844e) (w 0x2c160a080f89607 0x2bec47f817111d9 0x2bee1ca83910716 0x2a72488c1931221)) (q (w 0x160444684d104ca 0x2c1e288850d037e 0x2bf2584c14101ed 0x14342674afd95f2) (w 0x259c3314b0b8a22 0x1e8c50e844b0ebe 0xda40c98337067a 0x1b7c31686730366))) (q (q (w 0xe441c585a10dc2 0xcbc3f98059072a 0x2bf4585830b064a 0xe441108715040e) (w 0x20c427c838b072a 0x2f407a4059960e 0x161c4c788348717 0x166583883100b2)) (q (w 0x20721c8c60d01e9 0x64c4aa405980b2 0x198e0c981b2872b 0x200c3c48afb0b41) (w 0x13d457b847d0a26 0x144e17880591072 0x22ac58185c909dd 0x6bc2e4c625109a)))) (q (q (q (w 0x6ba3afc19302e2 0x1e240c981710bca 0x81c13182650f46 0x144c418805909ea) (w 0x2c0413188de80b3 0x164c288850f09d2 0x68a289c059104e 0x10c09b45e58386)) (q (w 0x1d4c0aa85e5007e 0x33c3c945e58916 0x1e2628189f68ea7 0x1792401c5131062) (w 0x1b5c32a8793122e 0x204406785a10dc2 0x6242cd85990f46 0x20e428884eb09ce))) (q (q (w 0x143c1768059104e 0x144c41887f30a06 0x19cc477880280b3 0x143c28685a10dbe) (w 0x144c41887f30a06 0x16657c8059066e 0xcc2288c5eb0cd9 0x5a426845138052)) (q (w 0x134454e84ce8bcb 0x1e8e06884348cdb 0x1fce022804105c5 0x33c401c8c5150d) (w 0x1b5c42586e10caa 0x207603980949023 0x7360e681d10989 0x15123afc4f50ebd))))))))) (q (q (q (q (q (q (q (q (w 0x88c286850f07fa 0x16602c81c3037e 0x6fe114822b0f99 0x93a0e1c3110edd) (w 0x1b5c32a88ab13a2 0x209e0c985a10dc2 0x20c60a180c9108d 0x1b2241ac05b0369)) (q (w 0x1dca364c5350c6e 0x143c2a3477389f6 0x17fa02cc0590a1a 0x1a44430450d9096) (w 0x5c411f450f8c92 0x2316020835c9073 0x602477c7d50c61 0x8a411f498f804e))) (q (q (w 0xf6419b89f693a3 0x2be6246843295ef 0x138257dc5e70d79 0x8340da4afd8f9a) (w 0x17cc1ee4b0182da 0x8ec06c89488be7 0xc6426349498822 0xd0c36a4b0782e6)) (q (w 0x6442f14b0b832a 0x3342f54b0d8c62 0x5ac3694b0f8186 0x2c4e1fe854a9623) (w 0x3d243fc31110fd 0x10da58ac04b019a 0x2c5e58785eb0686 0x1b3258cc3170839)))) (q (q (q (w 0x6de28581b70462 0x19ec46183410781 0x100400085e3036e 0x2182000c8ab1096) (w 0xfdc1bc41b79102 0x6d40f7819a8463 0x120c3dd419b8362 0x121439043c188ee)) (q (w 0x2c6e02580f49187 0x1efa58ec25f0f4d 0x5e40d94b1f8ba6 0xa4412241798362) (w 0x175c39c4b2182e2 0x9140e8851c9647 0x1e342e9878e83a3 0xac615882f68a3b))) (q (q (w 0xdd2592c5d70eed 0x8b431a4b2787ee 0xc4c19c8ab89653 0x9d613a86cc9657) (w 0x1b32596c1a109d9 0x66a366c50b0a12 0x175c58f419b8c46 0x2c7e10586308c47)) (q (w 0x7460b881d1096d 0x12de113816b09b1 0x1e3226cc52b09ad 0x83c58f4b2f8ba6) (w 0x2cc6242872e963f 0x134a599c4850e51 0xa2c4e84b358a3e 0x2cde1558aa093a3))))) (q (q (q (q (w 0x2caa4e9c9d30f1d 0x137a595c30d067e 0x1240d947cd8f9a 0x5ac14a82449673) (w 0x64c2e683be852b 0x146a1dfc25304a2 0x34430045cd873e 0x180625c84ce81a3)) (q (w 0x22ca0e2c0590389 0x16443848b380b2 0xa7602c829c90e3 0x237214fc059053d) (w 0x1644d548dd80b2 0x231e02c88c69357 0x86a003c059000d 0x164005421b80b2))) (q (q (w 0x3602c800c8017 0x1da24f9c05913e5 0x164199476980b2 0x282602c8a088667) (w 0xd9a50bc059142d 0x1644d1436780b2 0x16602c87709347 0x9d23b8c1c90425)) (q (w 0x1c3634275845a 0x225416484968d8f 0x3435242c99362 0x2cf64d18b3b800e) (w 0x1c59fc00d0d01 0x2d061f583df1346 0x2d0e1f583df1381 0x1c006800b0d4d)))) (q (q (q (w 0x1b1e00586c6968b 0xa1c2dd4b47801a 0x2d2e25a84c49693 0x2cfe003800b167d) (w 0x2ac25a6c4b5098d 0x55439f4ab18192 0x2d4609d8a10969f 0xfe42584b538192)) (q (w 0xb8416f81c496ab 0x2d662b3898a96af 0x153c5adc1fb118d 0x14941f68a990b8a) (w 0x2c0074a998b16 0x119a007c007001a 0x2c59d44678b52 0x2cee16a81c48b53))) (q (q (w 0x7125aec2bf026d 0x2cea5afc5c50b62 0xc4c5784b3b85b2 0x2d864408b1895e3) (w 0x2d8e5ab88f30389 0x1a325b2ca0905ed 0x1f7a346c41f0532 0x13ca5b3c0df01b2)) (q (w 0x4d2279c5ff0d32 0x13a20fec1ff03fa 0x11dc37146998a72 0x12c424183e516d3) (w 0xf9c1f986e296d7 0x2db648a885287e7 0x248253dca7b150d 0x51c5b64b6f828e)))))) (q (q (q (q (q (w 0x1cd45b6c401083e 0x2dce25086e296e3 0x193a5bac53b0a95 0x22044954b77836e) (w 0xe461c8869c9257 0x13542688029121d 0x11dc241800c921f 0x2296452841c96f3)) (q (w 0x20a201ac03504a9 0x121438f4b7b89d6 0x17543de4b7d828e 0x2da62418b6896ff) (w 0x2e06290832109a5 0x1ef45c1c5d51079 0x2dc62428b70970b 0x1b1a5c3c1451241))) (q (q (w 0x1b1e241847716f2 0x2d1a095c0fb0255 0xd125c4c4750902 0x210c21b8491005e) (w 0x1004302869701ea 0x13602680f4805f 0xdec1bf83c306bd 0x2e362488af09717)) (q (w 0x13525c7c50f1091 0x21a25c8c55f0ad6 0x94a434c41f113e 0x37c340489f8312) (w 0x2bec28d4b9381b2 0x2bee2ea883a8a37 0x9725cac3e50dc5 0x12845b442e185c2)))) (q (q (q (w 0xa1c4244b6b96d6 0x2e661f6854e972f 0x2a0a5cdc5d50f5d 0x50c0794b9d88ba) (w 0x2e862458b9c973f 0x1a4a5d1c5d50f51 0x3244904ba591c6 0x12419b8378974f)) (q (w 0x2eae5bb8af29753 0x21460a182c310a1 0x2ae25d6c5230a9d 0x108255cc3430682) (w 0x1ba44214baf802a 0x2ec60a380f88dd3 0x1b8a5d9c4850e69 0x1f3a5dac4750902))) (q (q (w 0x21a439a47cf844e 0x124c5774869890a 0x2ede34c81c495df 0x2d5c12e85790472) (w 0x51c46145798b36 0x5962f581649773 0xcdc34ac69511b1 0x2eee24085a891b3)) (q (w 0x29925cfc0c9173d 0x11d449087bb0272 0x25ac24987410902 0xd8a5dec40108ba) (w 0x221c32083191156 0x5c425a85c90486 0x5bc25b4bbf844e 0x5c418888a0896f))))) (q (q (q (q (w 0x195413a84b69783 0x5bc0b286930d12 0x1a4c2fa82410486 0x21c40994165844e) (w 0x8e011811c84eb 0x1dda461c5971185 0x27c452342ad855a 0x227442281d093e3)) (q (w 0x2f042ac88a683a3 0x23e43cb81711787 0x10043418bc58f3a 0x1344240875c978f) (w 0x12e43aec51f14ea 0x106c22e8bc71793 0x2c640174bc78afe 0x223c324889d0d22))) (q (q (w 0x33c20081711782 0x18dc1df402f844e 0x223c07a816b0c06 0x1fb45bb850f00b6) (w 0x2eac16582cd005e 0x123420080cf044e 0x2f2417c8401178a 0x15fc20d8bc708ba)) (q (w 0x2c662bf85a309b6 0x223c30681a701e9 0x210c28787db0d3a 0x1f6e20080cf044e) (w 0x180a5e0c3911085 0x69c31b80f5077e 0xb34129888f02d6 0x2eac5bb850f0596)))) (q (q (q (w 0xefe20080cf044e 0x2f0e0b883111785 0x1f6a58cc2631631 0x2efc01743bf877e) (w 0x299423a8b3c978b 0x2d3c39f84810962 0x2f1e2bf8902967b 0x2f0c3cb8bbf0fdd)) (q (w 0xcf42008694977f 0x17fa5e5c7970d2b 0xefc5e543918722 0x12442468af08bff) (w 0x30c4cd85ff1797 0xcf402d8391019a 0xefc3cf85ff8f2e 0x2c642008bc7177e))) (q (q (w 0x124c5e04b1985f2 0x2bc25e6c0c9177f 0x98c58c4bcf85f6 0x16c1e2897a9633) (w 0x12f43ba877d019e 0x2d7412a43c584ca 0x291c0c48043007e 0x212c21b833712c2)) (q (w 0x122c3018155109a 0x2f345e080f50e7a 0x1e0c067805b0972 0x99420087750efa) (w 0x33c27943c5878a 0x1e143ba877d0326 0x1dd43e9877c89e7 0xf141328b5d8f0a))))))) (q (q (q (q (q (q (w 0x98c58c8401178e 0x13441578a9c9633 0x147c157caa1111a 0x12345e24a9d8f3a) (w 0x1aba5e2c3bf0d06 0x198428a84c5158a 0x1e7c3ce8171096a 0x2b1617c8401178a)) (q (w 0x2f165a78a650e7d 0x2f1459e849b0b51 0x4ec42a4b3d8e7e 0x2cf25e2c0c90926) (w 0x10042ff4b3d8902 0x2cf22ffc2f9077e 0x1e7c5e285ff08ba 0x2b1425e83bf1186))) (q (q (w 0x165c2c985690afe 0x4e425845ff9632 0x1a0c49083df0916 0x117406784011712) (w 0x9943c184f30d07 0x13ce2cb85930802 0x1ba624982cf0dd1 0x2d72341c2650d05)) (q (w 0x13cc3418b370802 0x13ce2cb85930ad2 0x165c27982650ee9 0x1b4a279c5ff1632) (w 0x9943c745ff852a 0x1dd2461c4f30d07 0x1fe2562c26504c6 0x10044118bc31206)))) (q (q (q (w 0xcdc48d4b198afe 0x20b40dc8961024a 0x5ac0c481930316 0x143c5bb888f04a6) (w 0x2eac58c8b8f0fb6 0x49627980cf044e 0x6e60b8850f0489 0x230c279812511d1)) (q (w 0x89c5bb8252824b 0x64c34188c3819e 0x4942cb8a770f52 0x6dc302412589e6) (w 0x1a0e2fa824489e7 0x10045e189030f5d 0x90a58cc1250afe 0xc2c595892d0456))) (q (q (w 0x212c25c8421086e 0x181430187b71102 0x25ac24680f50722 0x1ed43d584010a1e) (w 0x95c09b492d80b6 0x1c0c3db807f12c2 0x4e40a28337067a 0x183442580f90866)) (q (w 0x1eec34986890942 0x12043588475083e 0x15fc48187af0802 0x24b405e83bf0f22) (w 0x1ebc02d8bcd0e82 0x15fc58c87b51206 0x2bc44cd46b1824a 0x1ac4248848d0862))))) (q (q (q (q (w 0x16c49680cd0186 0x100458c89030f5e 0x1f0409287ab0afe 0x1ac609282ad024a) (w 0x1e440c988c30559 0x1ac42c985970f6e 0x98c3d04125824a 0x280444746b1819e)) (q (w 0x180c320864f01ea 0x1e8411386cd0c66 0x1004284850b04c6 0x1ee435882650f0e) (w 0x13aa092c1250a17 0xcd41bc46b18a6e 0x262c0e243358072 0x223c25f84208d9b))) (q (q (w 0x1a7434b85f51102 0x12fe20080cf1086 0xbe25f848d005d 0xbc25fc45d0f2d) (w 0xf12496c2f90a02 0x2f221e2c78508ba 0xefc3cf879d08ba 0xf14496857f0836)) (q (w 0x15fc13182650b46 0x11743be43c5824a 0x13d427d84bf077e 0x98c13285a3078a) (w 0x3d21dfc1250afe 0x6a444743c58c86 0x1ea4496c8c30a1e 0x1e3c09283bf04c6)))) (q (q (q (w 0x1eba1dfc3bf04ca 0x15fc3ae4a018a02 0x1ed420d875d8972 0x4942d1845d1402) (w 0x1eda500c3bf0afe 0x11743d78a0109f6 0x4942bf85a3077e 0x9940178784877f)) (q (w 0x164c0928a770f3e 0x13d41df859705f2 0x15fc54e402f824a 0x9942cb856b0ad2) (w 0x1e0c43582ae9403 0x15fc2db8a01125a 0xbc132856b0ad2 0x1eba017c3bf024a))) (q (q (w 0x1edc3e08873177a 0xbc3c880cf0b26 0xbe28583bf0b2e 0x2822092c5370a99) (w 0x712157c2f71316 0x34c37443bf8106 0x12e42c38a8e8a17 0x7e60fc84ea8dd3)) (q (w 0x1352435c501103d 0x13b2194c32902fe 0x13fc59840438086 0x1641f0854e9403) (w 0x133c2d78a090642 0x1ba43684a8f89a2 0x1cec2b88a8e953b 0x2a3e28f85871542)))))) (q (q (q (q (q (w 0x2a3c1508a091501 0x2c663b68af18a3e 0x2a3c59bc4ff1045 0x208a5aeca9d167b) (w 0x14e427f85470a3e 0x2d741508a091356 0x2e3e27f878296bb 0x1fe25deca8f0ed9)) (q (w 0x294c2674b3d967a 0x1d1c547874c94a7 0x4640328996978f 0x182c4eb8734932f) (w 0x6d43aa862b020e 0x1c5c1428055179a 0x282411085b10472 0x2a025e4c20705da))) (q (q (w 0x3e25e8cb3b0a4e 0x2f560a28bd39246 0x2f343aa81070e6a 0x8e438b828500aa) (w 0xbb450482210b62 0x2f5e11e82690802 0x56c39a8bc510e9 0x2f5c5e882f697b3)) (q (w 0x1fd45ec823d04d2 0x2f46017883d005e 0x1d544f98b870e2d 0x10042428735178a) (w 0xbc12f87a5019e 0xbc5e8878b0fea 0x1b325e8c02f107a 0x1b362cd825d033a)))) (q (q (q (w 0x2f2439d8171103d 0xbdc134878b1412 0x275a5e4c75505b6 0x3245e44bd780aa) (w 0xbc1348bd912d6 0x2f6e2c3881e9793 0x1982461c1931185 0x16fc2e185c102e2)) (q (w 0x10045048ae7103e 0x2f44155878b0542 0x1e722e0c02f0fea 0x1cba5e8c797151e) (w 0x16c411c86cd17aa 0x1c3c504821d00aa 0x55416d89f305ee 0x13fc5de8a8f178e))) (q (q (w 0x13e454e87ee8d9b 0x3245e886cd153b 0x106c4b580bd019e 0x2f5656384ff0802) (w 0x2f763be8a8f171d 0x2f425efc25f17a1 0x2e1c500492d925a 0x2a3c5e389f30e1e)) (q (w 0x2d74500c4930802 0x2f5420d8a9d177a 0x1b325e3cac709fe 0x124c4968bc7017a) (w 0x106c54e8bbd16ba 0x2f5456384ff0802 0x13fc5008bd48d9b 0x21c45b2492d958e))))) (q (q (q (q (w 0x12e445a873b02aa 0x13e43f786d10e8e 0x24b40678bde9403 0x2f5427f84931402) (w 0x2cf456386cd17ba 0x14e44ca46cd958e 0x106c54e8b191412 0x1b3415089ab158e)) (q (w 0x1c00586788d9b 0x3245a7492d801a 0x13c44164a01819e 0x170636685c0953b) (w 0x2f0a366c6430489 0x7b42ff4b198a02 0x1a7414389ab0bea 0x1cd406684331792))) (q (q (w 0xcf41c884fb16d6 0x2c6440f86e91052 0x1d5441787dd0802 0x1e2c5ec805b179a) (w 0x106c2e0836108be 0x30c5e5802f085e 0xe4427d899b019a 0x106c3748829067a)) (q (w 0x16c3ee882f06c2 0x17043c58b19103e 0xf2259ec02f0802 0x140c56343c98942) (w 0x2cf62e08b3d16bb 0x2dae067805b1781 0x120425884751729 0x2dac245849310ea)))) (q (q (q (w 0x10bc20d836108be 0x28225b5c5c1005e 0x2dac3f34b958e76 0x17045ae802f167a) (w 0x1f9c017883c8fcf 0x1eea2e0c5c116ba 0x2a842a385af0a6e 0x133c0ef81d70752)) (q (w 0x147c25c84d10cda 0x13e43da87b70b0e 0xd2c35847e789fe 0x1ef43f38ac68d63) (w 0x4923f3c5c1005e 0x13fc563412587c2 0x2cf62e0802f0f7a 0x1eec29c83e10a89))) (q (q (w 0x2a8439d85af038a 0xdbc0fc4b5d8a3e 0x231c29c85450a8e 0x22d4267832116ba) (w 0x13e43d787b70972 0x1ed428f858b0a06 0x17043de8ac7167a 0x240a017c7e7005e)) (q (w 0x14dc4e041f98b26 0x107c14885ac86df 0x14dc54d45c19666 0x2a6e22e87f88fcf) (w 0x11743f681710b81 0xbc2bf84010b46 0xbc17282670b2e 0x2cf62cb89028b83)))))))) (q (q (q (q (q (q (q (w 0x17043be82670afe 0x2d2a2e0c02f05ca 0x2d763568b4b89ea 0x9b25b5c53b0a89) (w 0x17045dec02f05ca 0x2f0e0eb854e8b83 0xdce33684d106e6 0x21ec52e84b914ea)) (q (w 0x19b25e3c4b914ea 0x15a42b58aa102c6 0x22320b1c51f0b0e 0x58c481437386e6) (w 0x276c4b64bc98b0e 0x7b429f83d5017a 0x151407980f901f6 0xa440a381170bfe))) (q (q (w 0x2ccc3a384ab094a 0x2c545e487f10f86 0x18342fa8617173e 0x2f1c200841f0d26) (w 0x58c2d1841b0a3e 0x185e2e0802f0b0e 0x58c30b89030ef9 0x13422e0c5c10b0e)) (q (w 0x134230bc66d1786 0x2ef25e1c66d03ae 0x8a457e45c18b82 0x286c0e24bbd8456) (w 0x2f2e2b885b11793 0x2cc443081471749 0x2c625d2c05b005e 0x3345c64b198802)))) (q (q (q (w 0x2cac20084370866 0x170458c8ba4971b 0x18345be80f8974b 0x16c017897b0d26) (w 0x22324bdc5c1174a 0x15fc550857114ba 0xf5404a4a5d8a3e 0xcc4012801f000e)) (q (w 0x764111816909a6 0x7042a2854f0cc2 0x11d424284ab095a 0xbc17284010902) (w 0x58c2bf85a30a3e 0xd8420d8a5d0b7e 0x1cf45ab8136812b 0x2f341ea81d9017a))) (q (q (w 0x1e3c2a2854f0722 0x12ac25684a500b6 0x15fc2d184011712 0x297404a878504ce) (w 0x25ec28f8163178e 0xd8401782e50836 0x91204ac57f0b82 0x107c34985f50bca)) (q (w 0x15c424287350522 0x161c01784011542 0x70658c881f0a3e 0x20a427d833d15f9) (w 0x5ac0b788ab14e6 0x8a4330868902d2 0x16fc20f85590456 0x1f74417840110d2))))) (q (q (q (q (w 0x207c28f8587005e 0x2543c581c11632 0x52434540958b82 0x234421a41c180aa) (w 0x17063168b388723 0xb8213bc277056d 0x119408142b7833a 0xb8655786028207)) (q (w 0xada11fc16b047d 0x11bc20c42b78b36 0x233c14280a98152 0x944ac44658472) (w 0x179622889bc88df 0x1dba330c58110f5 0x1604481476f89ea 0xca62c7832890d3))) (q (q (w 0x1eb2468c59b1435 0x13e433147ad85fe 0x70e28081c28cc7 0xd12288c2fd0a21) (w 0xbf4595434585fa 0x256617e8ab89207 0x2222428c0c710a1 0x5c41b14889832e)) (q (w 0xdce2c0837286c7 0x2523b9c3110ee5 0x15fc0fc497b84c2 0x233250dc7f9137b) (w 0x2bf63068ab980b6 0xf6c2108b198d26 0x1ea450d83610802 0x139c4e78a5c9657)))) (q (q (q (w 0x212c543833712c2 0xd842c98ab90c06 0x106c3d48b2b0972 0x2544bd8a1b0802) (w 0x286e19b8374939f 0x51c3e2891b0616 0xbc1fb84850e72 0x171254dc7f91536)) (q (w 0xfdc2b4854516b6 0x2cae28f886915ce 0x20b43d487d31535 0x273e4e7897b0802) (w 0x254dc9bd0f2d 0xc6418b884b15f2 0xcdc06180cd0d12 0x1de4490841f114a))) (q (q (w 0x100420d85c50a2a 0x2dac2d44af9896a 0x2be446384750b86 0xfdc2d185691532) (w 0x51c17c823d0afe 0x1e7401784850e42 0x2b5254cc79d09ea 0x2cac54c4ad58a3e)) (q (w 0x2a6c3cf84bf0afe 0xd41a24a998f2e 0xc5c301848d109a 0x1f144298a8d077a) (w 0x33c16281471236 0xd641288190e62 0x210c48dc1391741 0x194c305869b10a6)))))) (q (q (q (q (q (w 0x121401a819304aa 0x2cac067802f058a 0xd654c857f137a 0x33c01a8b6f1665) (w 0x25ec0178a990802 0x3e201ac095139e 0x2394349860d1772 0x29ca4bdc05b0f3a)) (q (w 0x25ec28f8a5d048e 0x25ee1b0857f0836 0x266e1b088f91335 0x51c546c30b0f91) (w 0x1214123872109a6 0x13ec4cd851f14ba 0x9844bd879f067a 0xbc1b084010836))) (q (q (w 0x2584412497b80b6 0x108419b89031036 0x9540688a870312 0x2204426884b11ca) (w 0x2f043028603091a 0xb140678ab90fa6 0xbc200805b12f6 0xd604a89cf006a)) (q (w 0x1f4e1f0853b0a99 0x20960a4805701f1 0xd8a481cb5d0c8d 0x25c24bdc8ab0c52) (w 0x2dca4cdc0490616 0x11940e249cf8936 0x22d44638bcb16ae 0x162c25c859b056e)))) (q (q (q (w 0x2a6e4148a998466 0x4940ee83e30445 0x129437185370696 0x8cc15b848108ea) (w 0x12452b422387ee 0x12044e784b0856f 0x14544638b5e87c7 0xc2c23788a514aa)) (q (w 0x1c5c11881530a0e 0x10cc0248055066e 0x1a24306884b01f2 0x162c200841f0d26) (w 0xd404a848507ee 0x88c41484b509ea 0x215405e87a505ca 0x20f40178aef0eaa))) (q (q (w 0x2f4a118c035012a 0xf8c0a9871700aa 0x100457787550462 0xd41fb883d005e) (w 0xf8e0a38bb28463 0x138418b81a7114d 0x3e425a84f50002 0x183445588291396)) (q (w 0x10c434986890446 0x107c05e80c3019a 0xb943ee84011242 0x1e9404a823d005e) (w 0x1c5c0a984b1006a 0x1a4c30680f900aa 0x122c1fb8401083e 0x8c42498755091a))))) (q (q (q (q (w 0xd441e802f07c6 0x7142b888b48003 0x7ec463873b1542 0x2b9c28f82238a8a) (w 0xd41fb8001103e 0xf8c4fd4001812a 0x2394349860d0463 0x43fa802f0802)) (q (w 0x2f454d43e3806a 0x106c21784351082 0x2e341b4446f8802 0x16c19e84fb0fb2) (w 0x5fc5b38a988fb3 0x12343ec882914e6 0x1d54425867108de 0x8c457786030c12))) (q (q (w 0x1f74417841b085e 0x20f404a858b005e 0x147c00087f50f4a 0x601a83e3103e) (w 0x2565ab861b16c5 0xd40008b71005d 0xfac1ef80068003 0x8c651d84e0806b)) (q (w 0x180a1f1c14701e5 0x5bc121446f8bee 0x1ac446f81248bef 0x88e1118ae68c37) (w 0x1a1a1c3430875 0x71221dc0030c36 0x156448e453b8a76 0x271a3ecc0cf14f6)))) (q (q (q (w 0xe4624980d30722 0x2b1c01785d7166d 0x2f2c56a48558002 0x162c2cd84b9116a) (w 0x22d627c882c914b 0x22944c683f70445 0x9b456388550a3e 0x167c01782e504d6)) (q (w 0x77c336402f8002 0x208a111c4b914e6 0x175c3c7426d953a 0x37e06f869e8cdb) (w 0x1e0a3a2c00d0e89 0x121439548558a02 0x266644e8998914b 0xdca4fdc9bd1009))) (q (q (w 0xdce25c887b0a3e 0x153251dc2630f31 0x27cc11089ab0a72 0xac611082b093e7) (w 0x1c2a52bc07d1355 0xac439549f393e6 0x13fc4cc42b18e16 0x128403f81369333)) (q (w 0x11d424087d694f7 0x2a6e25c88ba9533 0x2a7606480550df5 0x2262577c47d1149) (w 0x5de0bb840b062a 0x230218ac23904b9 0x8842a6440b8b26 0x2c00683029133))))))) (q (q (q (q (q (q (w 0x66a57cc32f0656 0x5ac0b0419b8bc2 0x2cae0a286fe82c3 0x93417c822702c1) (w 0x24de067893682c3 0x232a3d1c4090f45 0x91259cc2cd0316 0x227457448b7916e)) (q (w 0x7d645581f496b7 0x89c5adcb5b0c9d 0x13e40c98ae296bb 0x8f41344ae3844e) (w 0x9025afc24d04d3 0x180c44e884b10b6 0x88a42dc0f30c0a 0x32442d42238a3e))) (q (q (w 0x2dbe2ab843296c7 0x1b5c32a884b1551 0x1682554c5a10dc2 0x15c3fa4ac39586) (w 0x17d45744b718e2e 0x5c455b8b4a96e7 0x98c3ce4ab7844e 0x84c02785e296fb)) (q (w 0x2ce40e582cb0c62 0x232c0d886a101aa 0x1d7c27a8b5d156e 0xbe411381930b92) (w 0x99a027c171049a 0x1b3407c4b8d849a 0xdaa5d2c2911743 0x147c492436b9212)))) (q (q (q (w 0x8c22c4c58910f6 0x8c648e82530aae 0x8c244fc89f09d9 0x912118c7d90ab6) (w 0xf442a547d9956a 0x26ac5048b749213 0x24761f282a18542 0x2aa2492c05b1469)) (q (w 0x2aa624980d3059e 0x2a7a55ac3e106f9 0x89c3834a9f828a 0x8c606782309773) (w 0xcf41184bc78326 0x28c05c42318326 0xa9e1538af2979b 0x28d655786031469))) (q (q (w 0x5c449dc93b1571 0x5c45d24bd1844e 0x2d741294bd3828e 0x152a5aec2270326) (w 0x14045e34bd58a7e 0xcf4017847d0ffa 0x2f7612f877e97b3 0x2a641f284a10961)) (q (w 0x2aa43a4815508be 0x10bc402880909fa 0x11f401787e90ffa 0x20145a98aee97bf) (w 0x9125f0c02f08fa 0x55416d82f7050e 0x6d41038be10e92 0x1b842fa862d02e2))))) (q (q (q (q (w 0xbc23e88050b42 0x1e6402d8bdd17c3 0x20143fe84fd17be 0x2f7e23e802f0fd2) (w 0x1ec45f1c5d71011 0xbc4028bdf17cb 0x149c2a54bdf88fa 0x9945e8877e8a4f)) (q (w 0xbc3fe847d005e 0x8f41334bd188fa 0x28d25f4c24d17cf 0x200a5f5c2c50926) (w 0x13ac426884b066e 0x289c07b81890c06 0x14dc54c4803819e 0x200c0a388a497db))) (q (q (w 0x2f643ff805b17da 0x20245e887b1058a 0x11f40178bdf0fd2 0x11f45ef8a3b114b) (w 0x124c4184bd1805e 0x16c5e98aee9063 0x1ff43f48bd10f62 0x1dfa5e8c02f08fa)) (q (w 0x22943cc8bd104c2 0x22965ef802f08fa 0x8c25e8c4fb0461 0x11f401787e90a06) (w 0x2f41e48a988463 0x18340aa82db01ea 0x2b6c5a986e10e92 0xbc3f4805b0a06)))) (q (q (q (w 0x8c43cc845f08fa 0x121439586e90ffe 0x11f440288a5085e 0x11f44028be5005e) (w 0x247454c4231805e 0xbc452851f14ba 0x1d225ecc23108fa 0x12b409a805b1062)) (q (w 0x58c13b82790b46 0x1ffc46381c5067a 0x14dc0fd83d507a2 0xf942a7854503b2) (w 0x29742428a991012 0x22942c387e90a3e 0xbc5ec87b10462 0x200402741d988fa))) (q (q (w 0x13e23e802f05ca 0x8c61ca85c709dd 0x186c1a5808507ad 0x128411887ff17da) (w 0x1d2436b88ab1532 0xfdc27f8aa90b42 0xbc40487fd03b2 0x1dfa042c24d08fa)) (q (w 0x27ec13287ff009e 0x1ff40ec8085100a 0x13e23e802f1012 0xbdc58b820713fd) (w 0x156c11586c3050e 0x744122815505b6 0x1cac5a9874915d2 0x1dbc3b1839f090a)))))) (q (q (q (q (q (w 0x201427f87c70b6e 0xbc0b8884504c6 0x2ac4158408588fa 0x57428387491676) (w 0x2f8402a870b13e6 0x1b641fb80850ffe 0x1b842fa862d0c1a 0x13fc2d086d71096)) (q (w 0x13c3cc8263100a 0x11f401787fd03b2 0xbc027879917ba 0x13e0ec8af108fa) (w 0x216017847d17ca 0x14bc19b87790a89 0x194435b84ef09c2 0xb141fb80cf04aa))) (q (q (w 0x13d425a81931012 0x20144fd845d0ffe 0x13c3d881d9010a 0x8c6017847d0ffa) (w 0x21430a8b3d1009 0xbc0ec82310f32 0x2b540b1408588fa 0x201443485690ad6)) (q (w 0x1ec4042858717c6 0x76423e802f009e 0x6ec10c8018809f 0x2640f28018810b) (w 0x8c610c81c483b3 0x9de17e82ff0865 0x212158c051161d 0x10c444f408580fa)))) (q (q (q (w 0x36406f42fd866e 0x20b427b87f881bf 0x10c619e890085ff 0xdd22e3c3cf0135) (w 0x2412361c37f0076 0x4ec07b47638812 0xb5436d48318192 0x5e0b980168db7)) (q (w 0x229a44fc00d0609 0x140418888870ab6 0x160c46048a582e2 0x1c006866a914f) (w 0x112c21f49058016 0x167456549f3881a 0x98c3dc49fb8afe 0x27ec41985d51553))) (q (q (w 0x4dc52b8a2893f7 0x1d44389849f05b6 0x1214399813b028a 0x3e407a8139017a) (w 0x2b6c02d86e10c1a 0x126448247138fe2 0x11442408a851302 0x24141a48a4a8ea3)) (q (w 0x2b8423a84810cd6 0x11443a884a914a2 0x20cc3dc871307ee 0x27ec41785d30bae) (w 0x1c4e0718a7a8cd7 0x10fa3a8c537135d 0x19ac41b49058aca 0x107a335c7a1101e))))) (q (q (q (q (w 0x220414388bf917e 0x62c58649af913a 0x19e1d0806693f7 0x201c41083970fed) (w 0xeec1dc8b6e8743 0xeee2b08b588773 0x295e2b4856f1315 0xa6412086450b75)) (q (w 0x2b2e2af84428c8b 0x278256ac04f0ff5 0x4ec50a4b0d828a 0x2c3e3be873d0e3e) (w 0x185258bc50313c1 0x2472000c8130002 0x10fa30acaa10a3e 0x7bc0da491d8692))) (q (q (w 0x7be0b8805b1286 0xc6c54281391395 0x179c32f81ef0fd2 0xe7c0e886bd0d82) (w 0xa542ac8229098e 0x17d4422899915d2 0x1b8436c860d0c5a 0x127427f81710b42)) (q (w 0x1dfc4028aef1532 0x98c23e87fb0ffa 0x97c126866b0b6e 0x15cc30a41d1809e) (w 0x2a6424e8349087e 0x29ea0f7c59d08a2 0x2f4385874905b6 0x3d409c81450276)))) (q (q (q (w 0x18345778a9913c2 0x140c02d85a10dc2 0x20120f7c1ef0fd2 0x13c3fd81ef04c6) (w 0x152a0e8c47d03a2 0x88c54741ef879a 0x1fac406880b0b0e 0x168456d84f909fe)) (q (w 0x8a6017860b0dbe 0x202c1cfc22115c9 0x28cc10d461589fe 0xfe41cf465f85e2) (w 0x154386805b0fd6 0x204c12f822901f2 0xe7e0e8802f04c6 0x185435ec8ed0b41))) (q (q (w 0x1c3402d87eb07f2 0x204c11480f900aa 0x1e041cf892f04c6 0x8a60e8802f04be) (w 0xbdc14388eb0e0d 0x23b449785870cbe 0x4e42d086d91102 0xe7e01781450e1a)) (q (w 0x204c1cf83fd0c29 0x1c343a582db04c6 0x121439681450276 0x744017825f0f02) (w 0x147c40542298452 0xe7a30ac4ff073f 0x97c3c086d91332 0x74401782290a2a)))))))))) (q (q (q (q (w 0x74401786150b42 0x98c40942298452 0x8a60e8802f0452 0xe7e24e84511239) (w 0x2f3c44a820b0319 0xe7c14487f5061a 0xffc20284030482 0x18a414a841f0ab6)) (q (w 0x1814304889d1102 0xed40a280f90f92 0x1f742428bb50e6a 0x19ac12f878b00aa) (w 0x167412681d1005e 0x63611482630e2e 0x100c31786f70bb5 0x18141868881083e))) (q (q (w 0x82e02d80f90f92 0x1d54144c2db0e25 0x11443fa820b0276 0x1cd41da849d0962) (w 0x5741f98485176a 0x11d417285b7031a 0x9340e8802f0cd6 0x63611482630fba)) (q (w 0x29445708a4b060d 0x11441ef8349073e 0x20a2105c49d0b3a 0x82c3fa84fb0dd2) (w 0x6340e8841b176a 0x1fd4435822904c6 0x98c0c68bb50416 0xa243a6418d8452)))) (q (q (w 0x4e40a2813b0e1e 0x1092144c72f13c2 0x5c435e43f39152 0xa221f9c3f311ea) (w 0xa261f987ed00b6 0xa222edc8a914f1 0x8a40e8825f0da2 0xfca144c485031a)) (q (w 0x120414488ff04be 0x63436881d108ea 0xfce4b689e08513 0x38c0a28a7b0dfd) (w 0x2c3c4f0815505b6 0x1df438f850300b6 0x12140c682291712 0x61584be)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139547061610004600),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(11,15975335268779036835845),(12,515044718053547161499015979150),(16,7674566192526900969608),(17,56825601668094157741260933),(23,16979255381),(26,119860794826885),(33,9076838540037124710535),(38,153936527015943),(39,2072663),(44,981897982156251301),(51,9887945740058032709636),(59,571695147764778931615472001036682401071121),(60,8338896686504523645000),(66,62871669679760696973426833),(74,549700692145356836058130727057),(79,186922681163795),(80,15237379927543069720595),(84,117661972979867),(85,968373436358566035),(91,959376134184804486),(104,1396163717401862163),(106,1396163716932059143),(107,212945636025492529259076435972),(111,824246153117728894),(120,153941761589256),(129,10404391531424638009371),(146,127007486189744),(149,86443915016481287933517846),(150,1040457422433992870),(171,7121298999746992775313),(176,51509734987502575441508606129532452868),(177,139104798679220),(178,464166252124781137684787648650135115808774),(179,15302434965),(187,107605761608481293115760645),(188,732948758679150146554211401732),(198,139101174423672),(204,11437445226701466550279),(205,49183545467200384353816668648668971012),(219,27985109077),(220,454911396824973365),(222,1135012671898681500),(223,262474420603564631530274086916),(224,468410098595954705),(225,13134545706773861965877),(226,12483674284),(230,13134550210374361653293),(232,139101174423636),(234,126034501461787381667758092),(236,515044718533180521813973803150),(237,1035950524204638342),(238,15973613741),(247,1062963875161890992),(250,124825391359385098349092908),(251,126941269622481847775969294),(252,136905574113481),(254,8191142590481790394522),(256,16040648871),(261,118211393167543),(265,32038895664264827462058000),(269,106115355779217),(273,9335151506615074005172),(276,139102583791799),(280,102266461061265),(287,1387141674136125485),(308,16644489269),(310,1035953267077488745),(312,1396149423549374502),(313,886458763938104537795170590758),(314,67102504206531478592635030),(315,188022797295683),(318,981889732597473426),(320,9076897086833086128283),(321,113260906021007),(324,1139536063473655991),(330,169328347815965),(334,106115557138606),(335,106115557081245),(336,9335115465172194959549),(339,3210012724991399206962),(342,1139547607807819828),(343,619028357324096065914090545309),(344,1842020080779714569),(347,972891882210779145),(348,20871118870),(349,1135011022027219100),(350,14295220252),(356,17614197995915266153719024705901805612),(361,7969952822025367494789),(368,1265563178176593975),(369,549703412597448901392638066830),(380,1491011),(382,6288156113455150677474847945580594),(383,1035937873914699881),(384,1121518367436087446),(385,108311694327940),(386,109411205955716),(387,116008275722372),(388,124804368744580),(394,9076653871010919268502),(397,11953868503918762827780),(398,11953940565911115702276),(401,972890232943943813),(404,1031448572972146821),(408,954875284611965060),(409,8412697195593711812805),(410,4624914339080907654771709064568964),(417,103366958029716177836752903),(418,262474119257666047147497807878),(419,12027736550504854511622),(429,963883583378350214),(430,1035941177416278150),(431,1035945575865442438),(433,886454532439467932373360197636),(434,118210990170247),(435,9187519004480523280566),(437,31435023117833409923301384),(439,1076487319165960318),(441,76473745668179320697856180),(449,15053020595190753755202),(451,112709740839044),(453,18791718920),(454,113809252466820),(456,4685864852973475381279),(457,120406322233476),(458,4464575992130976800823),(459,125908377215112),(463,1108003719927685321),(464,9297771570875368898632),(465,126035128835749417312296977),(476,886468435123296013549608493126),(477,9039760383413524357277),(479,837764099362381959),(480,113262583849024),(482,20736819208),(483,129757808558254),(484,7969925789429735350422),(493,1026930674659663941),(497,153935990202390),(500,7637744768021773295756),(503,9002857887516692086932),(505,900799098432323616),(517,1121530463137734857),(524,981902380739747986),(529,8449581680390435315910),(536,12101532543345400291396),(541,8523377658936256020613),(544,999917878962077846),(547,118211393167510),(561,186923352809557),(562,41543324348218522390642658449754120375),(563,15385147559110341443610),(567,1265541735216627734),(587,311992929939422357805041467422),(595,9076622340864584368191),(603,51510160965148391581760664216128339974),(605,15436906723),(607,1121515616441270326),(617,129757741613220),(620,76473561133181838197891236),(622,7674638256168252850309),(629,130857387475110),(631,1612349146651205687),(633,18858303573),(643,139102180974737),(645,4685864854622742921247),(646,15237474523479968129046),(647,20737351765),(648,30830486416546749686530052),(649,954875284611965077),(653,32947139744644019507281964),(654,138550545686580),(659,1139541561568526509),(662,1135037413527748780),(664,314470321470415540720478142508),(666,1648386740299874350),(669,131405532577964),(671,131407076245678),(686,1927607717301207090),(700,8523220015354763010198),(708,1139547610426417365),(722,9076798003793396162710),(724,981897982156128310),(726,187470759501860),(730,138555311210682),(732,8523368653936427344068),(736,1950133962177642534),(739,62871780468320326447669384),(740,10957937993567776989237),(742,1639370194458026028),(749,544992736295166025),(750,382851052330197028),(751,1135044007576961088),(752,1769950938648330244),(753,1787965337157812228),(754,127008291610825),(755,1751958533056086060),(756,1823994134176776196),(757,1842008532686258180),(758,7748447747163028619411),(759,27985092690),(760,3514653),(761,32039854998555396720312336),(762,3547445),(763,169328347856901),(764,3219725),(766,3481873),(767,762603103169254499858438660102),(768,1099008066954502340),(771,3449113),(773,3514649),(774,3547417),(775,3318043),(776,3416349),(777,100063947726902),(778,1139520669841023028),(779,9003074083391570313396),(780,3383583),(781,1040445326866432134),(782,3514655),(785,138551351042169),(788,3481897),(790,3547433),(791,14942340130748496445506),(792,1783483730447679532),(793,1878068121400131634),(794,1819512527466643500),(795,1842030525603495980),(796,1945622115810689074),(797,3252549),(798,8449581680389965119635),(799,3252551),(801,2531609),(802,4612235516959112183837),(805,238047958835236),(806,62870636653085369849487502),(810,3547447),(811,9150553421901131186296),(813,19647332235247981995261984),(816,136904701681880),(817,10921017483819506597896),(818,972895727750733969),(820,14462706768234515324934),(821,7181353014),(822,98964167204916),(823,12581147876616525348872),(824,3481929),(825,3514697),(827,1026900988382969956),(828,900800198816596040),(829,14610298737421724516418),(830,954843394345042004),(831,864771401797632064),(832,1134987379439861884),(833,238048294379556),(837,468400751941779464),(838,37783433354946641343717405),(840,3514709),(842,463922444504834121),(844,1108012517094187174),(845,3514711),(847,80273342496894),(848,1396163716931960851),(849,963850593599782998),(850,819735405523927094),(851,1035908187637710950),(853,15385052987366054699085),(854,3481957),(856,127007486189734),(857,3800484181233130405896),(859,3481959),(862,544992735221162020),(865,972891882211803271),(866,1652857348336697348),(867,113261778542644),(868,38085258972469627871150124),(869,657604719426961424),(870,154485410668580),(871,1134992872366907445),(872,125357748330601),(873,762603103169254499858438782982),(874,13208413748962578186278),(877,9224241334949502181530),(878,24093073512),(881,1117012568181407864),(882,1040455772025577638),(883,3416445),(884,1139537714687410376),(885,9664708617),(887,1031440326299385988),(894,1121514518809403542),(896,869294795519344656),(898,139103590695108),(899,544992733543440434),(906,981897982155816976),(914,7932955736241568268438),(915,1139544861512794276),(925,139103590383803),(929,1099004218327802020),(930,65894058146376852752597022),(936,1108012517295775942),(937,1860038328989442086),(941,9224493560170953719986),(942,9335174024613211046088),(943,4685936921012873895984),(944,983027757818548728225922727940),(945,188022797295635),(946,8412688192242479177875),(947,1477236208819634249),(948,1139548157161939118),(949,3800484180133618679816),(950,126459139006569),(951,1603338098971279413),(952,32038895664264827462000656),(953,463926292795531337),(956,71637267500358471861739718),(957,1026930674659958889),(964,1477247203600310342),(969,15237433991081509568534),(970,16912425025),(977,1540282755446136851),(982,32039670540121858879045636),(989,981897982156210240),(994,3210116312181546344477),(996,46733807845384),(998,487302628465918862921509003409571105095684),(999,11437553318590417379350),(1000,7674638256168252833801),(1001,113812943798447),(1002,1787965339640979460),(1003,981901280825409620),(1004,196266852524068),(1005,423386199433338933),(1007,1116972980930379896),(1009,170428463505427),(1011,1108012517094449353),(1017,549705528586604144961552375943),(1025,71939609054679745840807944),(1032,1697904892972613687),(1038,4219246329085289787507094672441476),(1042,153936527368209),(1043,4464580496828504981559),(1048,1261055726500159496),(1050,1333122669205651492),(1052,1387164214594281522),(1056,12618036868861838114889),(1057,1540282755446382614),(1058,3416421),(1059,3468379737510031573000),(1060,169328817659957),(1061,3383639),(1062,3383607),(1063,2547993),(1064,35737819324447),(1065,153937466810400),(1066,1026919678134001716),(1067,28412966863747914834034705),(1068,1004414879169675294),(1069,3468379732013882802198),(1070,1396149973036736534),(1071,18791800983),(1072,22817726549),(1073,56826191963905616159858828),(1074,73752444949314405024301189),(1075,9150553435095270719608),(1076,136905708314825),(1078,134702322122872),(1079,1134995625105424414),(1080,106115691282591),(1081,463918596079820822),(1082,1116981226327506974),(1083,11400380605617169367072),(1084,136905708208341),(1085,136905574113496),(1086,2548021),(1087,107598235323379625314820132),(1088,3416405),(1089,8523395679932774531204),(1090,8523368657784919367830),(1091,31435797993673398306619428),(1092,108210298305266000844955695),(1093,118760746303624),(1094,1121526064957112516),(1095,169328482099236),(1096,136905774579798),(1097,136905640345652),(1098,262470492037476332793191841836),(1099,869299739899117598),(1100,130855843930257),(1101,16712106199),(1102,3416373),(1103,8043708269824144621700),(1104,3136315825087020679204),(1105,3136315825087154921508),(1106,454917444139032629),(1107,136905708183753),(1109,3383655),(1110,139104194699472),(1111,131407076188334),(1112,130855844028613),(1113,972891882077593760),(1114,126452293902441),(1115,163281503690788),(1116,72241804197143180798927044),(1117,1031448573777617060),(1118,74357940935341591244529842),(1119,1531393203801391157),(1120,1121531563521777865),(1121,463918596079673397),(1122,1035941177416278159),(1123,139100905971886),(1124,1387141674270367780),(1125,1396149973036736550),(1126,153937466810376),(1127,75566866777478066511241399),(1128,127008761110703),(1129,8412616123095850721344),(1130,136905708314840),(1131,1099004218328064196),(1132,896268008732401746),(1133,16711868629),(1134,1135037963283595468),(1135,100067437764742),(1136,1031442526463664276),(1137,29058400264),(1138,1531279404348096585),(1139,27917549576),(1140,136902150701110),(1142,207263646523428),(1143,262463237744594295481530769412),(1144,1477236208014245956),(1145,67102393593621030745907350),(1147,382840056878202911),(1148,8412616117598292582454),(1149,187470423957540),(1150,1026930671908069381),(1151,1026940575633997924),(1152,1477237857281687620),(1153,1391671665398423588),(1154,9076901588234093125830),(1155,571987392802848799),(1156,1062972121566273712),(1157,180875367694404),(1158,27985092676),(1159,73752924623208216073109653),(1160,1396172513494884383),(1161,170976205783048),(1162,2793753),(1163,1396185707164516383),(1164,136905640345637),(1165,136902687318049),(1167,238047824592932),(1168,46734747369494),(1169,18858287186),(1170,1261055729319026719),(1171,75566940623001157109170323),(1172,117657408552969),(1173,229261395533906),(1174,981897982156275784),(1175,1026938368556441637),(1176,1396151622304055327),(1177,47834460323862),(1178,1121513960731312182),(1179,100066162040855),(1180,27649548370),(1181,3210062261838386970660),(1182,1396146124611698710),(1183,153940822065174),(1184,1031448573777313925),(1186,1265544482787663898),(1187,1333121019938250790),(1188,959367336615452819),(1189,389300641935207681905832873525591345864708),(1190,8191075032088595030158),(1191,1108007568553975958),(1192,7084252354570109820981),(1193,1400667318371532822),(1194,4464566981082961338406),(1195,9002984003701568995476),(1196,262474421489161483201370275844),(1197,1333122669205651494),(1198,124825649627337670324174870),(1199,2150128559605231334346751075393563),(1200,1121523316177813670),(1201,9076770979996205965510),(1202,1108005919353659590),(1203,972895730301067411),(1204,22817710147),(1205,51682885672982),(1206,13422952457),(1207,9187581982298947878934),(1208,118760746287240),(1209,125357547421861),(1210,1071983720276615343),(1211,4612172461618674303036),(1212,10478160494420612603933),(1213,1052373858783932617113202999300),(1214,122060287893664),(1215,972895730971967647),(1216,118761685901472),(1217,1135024764445753439),(1218,981897982155661433),(1219,1108012517093335079),(1220,15237906878391454023718),(1221,75564874335441879278280861),(1222,126457259958377),(1223,98967590576277),(1224,1135023662853726292),(1225,1108012517093875847),(1226,15973556400),(1227,47189743978921096183509525336506474513),(1229,118760745246729),(1230,74357940935336641697374386),(1231,999917878961578119),(1232,11437373174605322436639),(1233,119860794826887),(1234,959377234770362533),(1235,12544168821175697858569),(1236,1099004218328064201),(1237,139101174472878),(1238,9003074084491283169444),(1239,229260858662965),(1240,2576128490155799620174094440783916),(1241,9261364533069014925476),(1242,9298185943824139460677),(1243,1261038134381240328),(1244,13208337187768711561271),(1245,544992732738011144),(1246,139104932913353),(1247,1121514518809600159),(1248,119860593524862),(1249,7932924193449842868350),(1250,1396149973036711967),(1251,11437553330685045162015),(1252,58337607564905673344139280),(1254,16712122581),(1255,1117015316825890936),(1256,1387177408666705956),(1257,106111328239668),(1258,1396146124343336982),(1259,153933574184968),(1260,13208337187768711176199),(1261,8191070525740255682702),(1262,102762605831897403118108676),(1263,869298644079050780),(1264,66527433064456),(1265,18858582120),(1266,3088665),(1267,544992731664138248),(1268,13134568226422474448964),(1269,18790744081),(1270,25233924199),(1271,19932323944),(1272,609138741169542762574323826822),(1273,1108007568553976006),(1274,1071983720075550921),(1275,1477237857751474246),(1276,108312969494662),(1277,262463237744594294381683556356),(1278,2576128491667288936085707345477676),(1279,1333122671084699653),(1280,869294794445873175),(1281,20736901142),(1282,76170185763930494244798588),(1283,1099005318040944804),(1284,12953534641),(1285,74356870862035935812698271),(1286,106114751381520),(1287,1396146124410372127),(1288,66527433064470),(1289,544992733207724063),(1290,66527433400352),(1291,8043748802220925706372),(1292,269902968788186869195566759980),(1293,972891882211803207),(1294,981902380337037398),(1295,7969961829224622252167),(1296,1261144248528338976),(1297,139102180999341),(1298,10920940922625841201160),(1299,2287643984012358369288),(1300,869299194304913553),(1301,4685720713594600153096),(1302,8523368657784785150088),(1303,604183655912936430039030988932),(1304,169328817692725),(1306,28412966787180675398361096),(1307,609133602681357536392912289938),(1308,8486529194685113376822),(1309,1121512868400496694),(1310,454910296507809800),(1311,235847391821832),(1312,1031441426817818788),(1313,968391031363379333),(1314,1121523315305422983),(1315,9076838540037124964486),(1316,130855843766437),(1317,972891882211819653),(1318,68916741666351189388239046),(1319,73752444949314404689027219),(1321,73753182891143744275939460),(1322,7674633752569565028492),(1323,9113547359708362563741),(1324,963857187447693335),(1325,107599010100150317097787465),(1326,9335174023512558469308),(1327,2990405),(1328,186923755413509),(1329,999917878425231520),(1330,972891332455694495),(1331,9187451443338951557268),(1332,9335178535356912148612),(1333,99135754586077220420763656),(1334,125908041703600),(1335,12617996332616766644255),(1336,1099004218327867565),(1337,1099008066954502308),(1338,1121526065091354820),(1339,136905774579814),(1340,186923755413577),(1341,7637807818416556523665),(1342,1279107510351167517),(1343,126455716831366),(1344,15839338672),(1345,122060287844512),(1346,122060220735648),(1347,1540278906820018231),(1348,3088695),(1349,75566940623003906559590578),(1350,108307599851528),(1351,1139536613296578748),(1352,382851052330197042),(1353,382840056878194717),(1354,9335151506615074193608),(1355,4464580496827968053301),(1356,139102449680468),(1357,1040457422299799716),(1358,711647911800397833),(1359,1261048029784490001),(1360,139105000005820),(1361,8043649714781443809426),(1362,1387177408398270493),(1363,130304208838788),(1364,136901479456832),(1365,8449581680390569533588),(1366,1860034480363323447),(1367,1860038328989499447),(1368,153937466613789),(1369,999917878424895633),(1370,972891332456005768),(1371,486445391383289909),(1372,153937466957879),(1373,1022632168259496368033604354070),(1374,1396149973036736543),(1375,1400686560898859058),(1376,9002984002601856114836),(1377,36574064795469738422878230),(1378,136902150111284),(1379,66527433515093),(1380,1396185707164639263),(1381,9039904513996642467990),(1382,9076798002144061571207),(1383,8191327264457945694343),(1384,16711852215),(1385,139104932790487),(1386,139102583947348),(1387,74357129229057803783684231),(1388,1387177408264028189),(1389,25233924169),(1390,1130525566757953671),(1391,25233924197),(1392,999917878961954963),(1393,544992183452082198),(1395,139103590490288),(1396,169331569106994),(1397,549710667369995835210221011076),(1398,423386199433150495),(1399,16979230748),(1400,139103590490305),(1401,1396163717401862197),(1402,1540300897388216351),(1403,1477295590098141257),(1404,1031444175731146949),(1405,1135043454063018049),(1406,238050106482743),(1407,10920940921526195453960),(1408,10920940921527000735752),(1409,1396172513494884405),(1410,153933708402696),(1411,13134550210374361849861),(1412,1261024939570503688),(1413,13208413748962578325511),(1414,544992731462770696),(1416,762603103169254499858438725638),(1417,130857722839185),(1418,18791194631),(1419,66525352689672),(1420,187472571605047),(1421,18790662151),(1422,1135013221117165622),(1423,1783483730447704081),(1424,1387164214929825821),(1425,85770027671580),(1426,864790093025452084),(1427,118760746303684),(1428,14905446623357811671084),(1429,810727101253820445),(1430,9076838540037124972679),(1431,1135006070667681844),(1432,139103522553884),(1433,139101643276316),(1434,139103590449316),(1435,125352782274665),(1436,1396185707164639279),(1437,106115691372716),(1439,1135026966690889852),(1440,1135026966892191868),(1441,119860794826878),(1442,1035947774888738918),(1443,981897982156111924),(1444,1711471770639220844),(1445,1603340847884836900),(1446,13134550211474074664996),(1447,869294794445602846),(1448,544992731597086742),(1449,544992735355199517),(1450,999917878022242449),(1451,105015642783903),(1453,170980836548658),(1454,463926290647785494),(1455,16643448885),(1456,1878056575655624781),(1457,3468379732013882802207),(1458,869299194305134752),(1459,9150409306713055330424),(1460,136353267556472),(1461,129756332417199),(1462,391859901187940381),(1464,1117002668415320073),(1465,238051045842994),(1466,1062963875161702575),(1467,20871569493),(1468,13825712275),(1469,9150657026134043983974),(1470,1121521664493649974),(1471,1116998269227999352),(1472,125907840344228),(1473,136347831435329),(1474,136352327770232),(1475,382851050249568273),(1476,139102046814260),(1477,69521204585161854402232454),(1478,12886376503),(1479,1026919679208005684),(1480,135805055565988),(1481,9297983259302731743356),(1482,1139536612759666865),(1483,169337474703413),(1484,129756131041456),(1485,900825487114215496),(1486,136904097472672),(1487,153937466892319),(1488,270245117116547080),(1489,100063947268150),(1490,2398315440155849367560),(1491,391859902328602655),(1492,936859236565573641),(1493,391859900986613813),(1494,125908041466029),(1495,1531270608053379077),(1496,153935990202376),(1497,139104864895004),(1498,139104865599608),(1499,9076838540036319576230),(1500,544992733543456821),(1501,1139530566318080054),(1502,487301963811353673864000347708434151735300),(1503,4685864854621132079112),(1504,423386199433068552),(1505,9003074083391570084017),(1506,572004987136368669),(1507,468430991934406711),(1508,9076838540036319666348),(1509,9335183040058936975532),(1510,810733704968315012),(1511,262470492295739760873408970758),(1512,56630687899703),(1513,454899300049330184),(1514,8707899145068238733486),(1515,18790719505),(1517,1139547061609234532),(1523,12886392885),(1524,12885352501),(1525,4685864843627626487816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755148,get4 s2755148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec0a0821b0df1 0xc412e80d70472 0x278407a81b30312 0x1684370860d049a) (w 0x8844b6465f840e 0x1c1c14382f70cbe 0x25a420f855b080a 0x1b64476888102de)) (q (w 0x1d1a32fc9ef0b42 0x3d402d87290276 0x168450886e10c1a 0x1bde05e80e30d83) (w 0x12741f385c70891 0x12402d82ed125a 0x107c1ff89e107e6 0x197c2d086d91102))) (q (q (w 0x120430a859d0dee 0xbc242822908ea 0x1d3a2e3c1d1031a 0x2cec4ec852b135a) (w 0xb6c2c3824d01ae 0x3c1da8bce81af 0x35c09d80c51666 0xc2c2ab84030b8e)) (q (w 0x25a4212841f013e 0x2204455816902de 0x1b0436c86d711da 0x1bdc32f82db0b42) (w 0x1674126866b08ea 0x1214240818d0452 0x18540e8802f0512 0x35e374898c813f)))) (q (q (q (w 0x27c09c815d07e5 0x63420d828901ae 0x1274531409f83a2 0x15458440d788a2) (w 0xc0c50b8b26831b 0x1144005800d000e 0x11d4105848103a3 0x202a04fc229013e)) (q (w 0x1f5a114c81309fe 0x10fa144ca1d005e 0x2c1ae43f38aee 0xfc45a345c78786) (w 0x185624e8ab287e3 0x2a122afc55f1209 0x39a32fc49f02aa 0x114459346c1893e))) (q (q (w 0x111636084448def 0x11d450b83030ded 0x12744cf837c8d83 0x285c36089a30016) (w 0x1b06240845108ea 0x111a37cc00d000e 0x39a383c0d710be 0x244c56447138006)) (q (w 0x11f43bf87990e92 0x5d60ba84c490bf 0x8fa04dc15d0135 0x11fc13e423f852e) (w 0x15ec21f44c588da 0x175c34f486b8ade 0x1e6c01787989153 0x23b62ea880691d7))))) (q (q (q (q (w 0x23b247ac2630f61 0x202413187b1009e 0x101c246884091db 0x24162ea87b09083) (w 0x2392153c227054d 0x1e02489c8a50aae 0x2a9c446491d809e 0x2e724a1c58109aa)) (q (w 0x101420f49998272 0x19044bd86469347 0x23ec489497b844e 0x5544bf48fb82e2) (w 0x272e0a489ea935b 0x167407182db04b9 0x1654229843e93d7 0x112c2c6842c93df))) (q (q (w 0x294602d80f49467 0x2392531c593148d 0x2ace2008ab9122a 0x20ea572c4991599) (w 0x2aac46e4b0f809e 0x15b42cb8267016e 0x16dc22e82e51182 0x27041a683cd0b06)) (q (w 0x2306239847b1686 0x2a4259ec34b1499 0x21fc20e4a918532 0x1d4243fc881108a) (w 0x22442d14b5986aa 0xf845244b6f8b06 0x1c6a5ecc05906de 0x12402a837f07f6)))) (q (q (q (w 0x75c0f183c697bb 0x2f443fc41d78376 0x10b40eb89a517bf 0x21e42b6859314ee) (w 0x1ea41248b6f0b06 0x160c43d487984c2 0x1e3c22c887896df 0x1f0243cc83d1012)) (q (w 0x2f4453b4be184c6 0x2f964e68be39122 0x11fc39c81471749 0x2f943d482630f82) (w 0x61a5d2c16900b6 0x23041ba8a4b064a 0x20fc2398b4308b2 0x8f45d287f908fa))) (q (q (w 0x1d640aa8a649183 0x20b41138193141e 0x98c0fc884d0f52 0xa643e082450c82) (w 0x270439c883f1182 0x11ec239847f08fa 0x5a422c8ba50ff2 0x64c49e48c18b06)) (q (w 0x2306460883c927b 0x1bba49dc2271275 0x190c07b4ba5864a 0x2e965d28aaa97cb) (w 0x1a7a5f6c03506fd 0x21e25f7c0db01c2 0x39a43cc8091182 0x2fbc051859d006e)))))) (q (q (q (q (q (w 0x2d0c223839f06ee 0x11ec2398a171382 0x2702226c44d081a 0x230624e849908f6) (w 0x11325a1c5030ff1 0x20244708325004e 0x1ea417f8bb8889b 0x20fc57088830532)) (q (w 0x11f439c80b9179a 0x10a43c788c108fe 0x21e44048249004e 0x11ec2e342ff889a) (w 0x279a570c4b108e6 0x1ce409d8bb980b6 0xac5f7875908fe 0x16342168b43017a))) (q (q (w 0x103422687f905fe 0x11025e6c80910f2 0x24025f8c3cd07a2 0xcdc2d086df0ce6) (w 0x2d0c5e688c10882 0x1634206842d0616 0x11343fc82ff1012 0x16c51242ff90f2)) (q (w 0x230606e89c2889b 0xbfa021c043148d 0x258a17fc8090896 0x1a480c59906aa) (w 0x270e23d896388e6 0x1ce2512c4731381 0x2fbc3ac847f16a2 0x29225a8c0bd166e)))) (q (q (q (w 0x157c0c183c3079a 0x270c216849d0b22 0x112c5a8802b004e 0x12745654b51881a) (w 0x103401389c3085a 0x127456749c38896 0x11cc05889c10d3e 0x61c2c8842d08f6)) (q (w 0x270e225840d1386 0x1fe43d4805b0ed5 0x110c1a8882d0b3a 0x1621a8c4411106) (w 0xd4424e849908f6 0x10340b480b10d3e 0x61c185844b1046 0x21e45a889c30056))) (q (q (w 0x1621a8c80905fe 0x2b045178473088e 0xac0c3859106a2 0x21e45a8844b1386) (w 0x16617f8809081a 0x293a0c3c4b5110d 0x1e543e042ff8b22 0x1dae25c86e486a3)) (q (w 0xaf4441c2990489 0x1fe456d86e10bea 0x60c0c0801d072e 0x60e3c7816903be) (w 0x12e400e899300bd 0x28a459b83970b36 0x1d6444b87f9116a 0x1b645588adb0b42))))) (q (q (q (q (w 0x220c324889d0c16 0x934027883f02d2 0x20fc0c1878f057a 0x202412f8817009e) (w 0xbfa0c1c05910f2 0x7455349938822 0xc941cb858d0c02 0x2b6c2d087f9166e)) (q (w 0x2b8c416864b0dc2 0x192e06781690f1e 0x2c9c290834b1449 0x12e422b8325099e) (w 0x22d42818b370ff2 0x12c24e1c5910b42 0x4e43ac89c10936 0x2c9c07b88310696))) (q (q (w 0x115c1fb873917ba 0x133c512c52108fe 0x2cdc3fc84b9064a 0x164406788b50a06) (w 0x192c4e186e10c1a 0x104422b82fe945f 0x14d2527c32505ff 0x2b0c4ea80510d8a)) (q (w 0xd0435081af0362 0xd060678bc70326 0xd044168a250c01 0xc94527869f005a) (w 0x33c0b487e502fe 0x2c9a29ac591102e 0x27561a986c588ae 0x10d421b83bd0689)))) (q (q (q (w 0x155c28b8461068b 0xc7c26384cb17b2 0xb40c289d50616 0xd840b488370006) (w 0xd12016c4db1046 0x155c28b846101aa 0x131c2658bd90ab2 0x5a418589a5063e)) (q (w 0x1a7a1a2c4db06c2 0x25c20bdc17b05fe 0x5ec0c2801d08ae 0x20fc41b802d068a) (w 0x208c42280cf009e 0x1b5c4258a2f0a6a 0x1954306862d0db2 0x205c32589c30dc2))) (q (q (w 0x20b45858340805b 0x1f9429a8823005a 0x18b4306865502d2 0x270c36b88ab0dc2) (w 0xb640b8a2f0c96 0x18340168ab90ff1 0x205c32589c30dc2 0x16440481830f52)) (q (w 0x140c41a402d90f2 0x13c016835082f7 0xb643c8059102e 0x61a02cc39b0639) (w 0x12642d2418382e2 0xbfe2ec883c830f 0x2c9a18ec581140d 0x156c3464341869e))))))) (q (q (q (q (q (q (w 0x154c32243458aaa 0x2b4a230c3451522 0x15fc5ed44cb88aa 0x16962948b988a6b) (w 0x192e50b8349000d 0x212c3a989870871 0x17543c74879819e 0x26962ea8776930f)) (q (w 0x8bc3508409157d 0x27561f4853e9387 0x2e22503c0030171 0xf941f84a179302) (w 0x28962298ad287e3 0x28be3c6891d0f1a 0x2caa527c13b1455 0x12145c4871f0c2a))) (q (q (w 0x26043634aa78272 0x28bc4c387768d8f 0x26de09d89b6930f 0x61c1f889ad0e7a) (w 0x199437f4abf8b2a 0x4e409d81450e7a 0x199655f80bd01ee 0x23da363c15b0d8d)) (q (w 0x4ec3c786ff859e 0x26b423d873d0efe 0x1b1c38f83f1168e 0x2bdc25843f19302) (w 0xfc424c841313de 0x160c53c877e87e3 0x1266330887b0f06 0x1e1448882cf0f1d)))) (q (q (q (w 0xfc40aa873d0932 0x180c42686051102 0x1c7c33286090ce2 0x261c562805b0d8e) (w 0x114c2ca88d487e3 0x138415b80ee8933 0x194432986b70c16 0x1cf409d8917018e)) (q (w 0x1c7c3be83f7135a 0x64c27a86c707e2 0x12643c184b5158a 0x293215bc78508a6) (w 0xcdc332c3750752 0x11741fb8ac5178e 0x2b12363c78309ea 0x1b1e363877d17a2))) (q (q (w 0x1e043c285830b02 0x7744c7471f856e 0x1dfc29788bb1556 0x1a6c37a88430ba2) (w 0x124c48b86530caa 0x216237ac0cf059e 0x1cf40aa8b9d1352 0x28bc2d383f70dea)) (q (w 0x15b42b5845d158a 0x2f443be819310d2 0x1e043c2871f158a 0x1b1c3c046f5856e) (w 0x21640aa8b9c8d8f 0x1aec32a89c70e7a 0x11ec46e852f09de 0x1bd43c183f70d8e))))) (q (q (q (q (w 0x2b140c98bd10efa 0x28bc2db82b70f02 0x38c4a742b78f0a 0x85c29f46c78b3a) (w 0xa7c17b46f58a8a 0x2a605482808e3f 0x102a3c1c22d13f5 0x33c562440b8b06)) (q (w 0x1bd637a854e90b3 0x139c274804711bd 0x23de4b7887a91bf 0x11743be8ab91589) (w 0x210c34e860d11ee 0xadc2c989cd0efe 0x1e2c42c878b0f1e 0x1df442a83f090b3))) (q (q (w 0x98c43d856306ce 0x1e3c15b84530cc2 0x11c42da43f18f16 0x2182238c2810afa) (w 0x1dfc56285b59632 0x5545ce89cd0efa 0x216424584930e7a 0xadc2c983f10f02)) (q (w 0x29b215bc78b0f1e 0xb5418a43f187da 0x26ac5ca43158b3a 0x16645ac4855842e) (w 0x23de290860090b3 0x11222e3c5c70881 0x285a4b7c0e30b3a 0x12be48e84ab095e)))) (q (q (q (w 0x4ca4c3c5030ef9 0x14724c7c0e3029a 0xadc4d244af895e 0x1e2c4d2ca2f056f) (w 0x10fa257c78f095e 0x113e2ca844f081a 0x6624d5c5230c01 0x19b43c5419993b2)) (q (w 0x28bc5c7878a8cdb 0x12bc2a749c78b6e 0x285e57389c6895f 0x2f0c27c84b90f09) (w 0x1e2c4e385870a3e 0x1e1650b85b7145e 0x15ac48e839f1711 0x147c2c38bc30aee))) (q (q (w 0x762257c51f095e 0x76610a815100fa 0xfac4d68a130e79 0x1dd42288aa70f0a) (w 0x28bc3c5891d013e 0x192c1f5cb250b6e 0x28bc3c5891d08ea 0x1e2a39ec78f0b6e)) (q (w 0xfae2db8a2f07d6 0x12bc1f5847d1499 0x247422883f70e7a 0x8840ab43eb8f1e) (w 0x7960f2807282af 0xada257c2211625 0xade1f5878d0ba6 0x1aca1f5c47d165d)))))) (q (q (q (q (q (w 0x88404e46b38422 0x1cf62cf89a4813b 0xcc23c2c009140d 0xee21d6c025075a) (w 0xa0c09743b9876e 0x247611c810704ba 0x1624d2c96d01e9 0x73c26085cd14be)) (q (w 0x4418d4015802a 0x2fc06285e2839f 0xd3405b8aaa817f 0x2de43484230ada) (w 0x13062cd83531659 0x178e2c784b914e1 0x9722f6c25b0bd9 0x166c0ce89750406))) (q (q (w 0x344d4835a8407 0x12e437283cd138f 0x105c20a80090b1e 0x285e3f3800c940f) (w 0x135426883ab0662 0x12e42cd8465048e 0x10442b980050b1e 0x13a220bc417082a)) (q (w 0x166c20b8257140e 0x3744e344178972 0x1b94274825d079a 0x15f413f85b30012) (w 0x166c25c8233082e 0xeac50b49c78b1e 0x92448784d509a2 0x16cc4e385ed0162)))) (q (q (q (w 0x166c20b857d0502 0xa062c782330972 0x12e40ce8a710389 0x1d0a20bc2810b1e) (w 0x28c10181c50492 0x12e4140858f0466 0x13440f3824a8493 0x2edc0f3c58f02fa)) (q (w 0x166c14084170492 0x20fa124c2330972 0x2672140c83b0c46 0xe3c12581c50832) (w 0x13441ad890f0a46 0x163c001817f0652 0x130428f8a52882f 0x1a8a2f6c4b90b1e))) (q (q (w 0x9242f6867d005e 0x1d0e2e988088bdb 0x1a7a4cec5d50ff1 0xd6c37249c78ba6) (w 0x231c0ce89750a7a 0x5fc194890f0496 0x8cc25c85ed0006 0x105c18245ed8b1e)) (q (w 0x13a427389750342 0x92411984b90b36 0x243c2608302882f 0x5f40f384d50052) (w 0x9242c782330972 0x15f4235841883cf 0x1b94022825d04fe 0x8cc25c859b0342))))) (q (q (q (q (w 0x1f7a4bac2490b1e 0x1a041308a078ba6 0x9244ba869f142f 0x17b60f381c50bda) (w 0x14dc2be846b000d 0x243c196824b04f6 0x17b40bf832909aa 0x8cc25c859b038a)) (q (w 0x17b60f384170b1e 0x114182832906b5 0x67429e82030dca 0x92411984b90bda) (w 0x163c5384203882e 0x2be446b800a882f 0x97413f857d081e 0x8cc272835b008a))) (q (q (w 0x234420b81c50b1e 0x14dc2cd82030972 0xb4503868084bb 0xc0a13fc1a102fe) (w 0x9fa272c4d51282 0x139420d851f04c2 0x92412e84ed0342 0x166c10184b90b1e)) (q (w 0x68427289f9099e 0x163c25c825d09da 0x9762cd82030492 0x684182817f09c9) (w 0x163c25c84e909ce 0x6862cd82030492 0x133c2a0845706e9 0x13041948325060a)))) (q (q (q (w 0x12e410181a104ba 0xdba0d0c2490b1e 0xe4c5e584e7142e 0x5fc0be8305070e) (w 0x10342be824909ca 0x166c25c82330342 0xd6459642038b1e 0x14dc003425d8b36)) (q (w 0x285a13fc303065a 0x5fc1c3836f0a3e 0x22f413f84d5099e 0x139c0ce81e7038a) (w 0x163c119859b09da 0x68412e82030492 0x22f45e4427f8972 0x5fc26a832d000e))) (q (q (w 0x8cc2cd81e7060a 0x97410182490b1e 0x68413f83550972 0x5f415a824a8343) (w 0x26743fb41e78b1e 0x9260a1871c8407 0x9fe2c7817d09b1 0x25e03f83e7012d)) (q (w 0xcb6402802f1025 0x13662c683251355 0x10ec358834b0669 0x185219ac61b151e) (w 0x1834429443b82ba 0x163454544e58dc2 0x11cc23d86e289db 0x33c4a982548a7b)))))))) (q (q (q (q (q (q (q (w 0x7fc0d145418802 0x13ac1eb859b007e 0x41c09a43d789ce 0x62bf800089cf) (w 0x2a622bec57f10f5 0x74c03345ed88fa 0x185624f86c680cf 0x2b9230dc15314f5)) (q (w 0x160446b46c78826 0x108e22d84228e3b 0x28ca1a0c4510681 0x16745054853881a) (w 0x88e2c3822291af 0x10c2487c4fd14d5 0xb6c4c7443189f6 0xd8e113836292a7))) (q (q (w 0xdca04ac14b0129 0xe1459e43738afe 0x113627d844c92eb 0x60a43fc31110fd) (w 0x9dc3b0418389ea 0x70610881c084ef 0x208209ec13d132d 0x2332278c82b09e2)) (q (w 0x17bc56386050356 0x10041138b7704a6 0x2ea421b41ab819e 0x1a5c302840101ea) (w 0xd4631183508bdf 0x6ae3c781ab0f51 0x260c2bc821d1759 0x1a5c21b8433017a)))) (q (q (q (w 0xcdc31185d3036e 0x1004017842f0ed6 0x24743ab457987ee 0x275c07a87370192) (w 0x1c642cd82f500aa 0x2cec302825b005e 0x134c00e805e8ec3 0x2204210830b06f2)) (q (w 0x8741108a090ec2 0x188c2a2854f0402 0x1f9c26083f70802 0xbc2bc84b90b36) (w 0xa7c08586da8983 0x13342f7410b8b66 0x11ac09988cf017a 0x21bc3ab849b021e))) (q (q (w 0x2cec08587371562 0x6dc30286230bae 0x148c59f81c50b66 0xfdc01784c10a42) (w 0x12e42cd87e711a2 0x6a4350410f8ba6 0x3542fa888f02ca 0x2b1c11386930caa)) (q (w 0xbe426d84bd0802 0x1e3408787a71066 0x100420f85d3005e 0x14bc110899481ab) (w 0x6342e8871902cb 0x2abc34d86030de6 0xb3c3df88430aaa 0xbc2eb84930a16))))) (q (q (q (q (w 0xaa404241a9819e 0x88451483f1053a 0x12841a583d6810b 0x23da0dbc3f70a6e) (w 0x54c0fe429f8642 0x1a0402f81a3021a 0x126c27583790072 0x21410b80888347)) (q (w 0x5544388135132a 0xd4c1828281021a 0x126c1fb859f0346 0x6dc2c7829f167e) (w 0x105c19481a90eae 0x43c3d380d50972 0x138c4934085805e 0x2332086c353060a))) (q (q (w 0x68e200841f122a 0x4341bc81fd8092 0x14e40e282350b66 0xa7c59f83f7010a) (w 0x6a43ab81b70b1e 0x35425c84170652 0x216017810f0f4e 0x1c643df886f0139)) (q (w 0x1cdc03980550f8a 0xfdc0fe84770346 0x2cfc042830b005e 0x1e9c0d48757036e) (w 0xca420b810f005e 0x3542c7829f0972 0x63450640858ba6 0x18344d087c1132a)))) (q (q (q (w 0x29bc069869d0caa 0x1ea40c4848b0eb2 0xd2c35883d7036e 0x12e41fb836f1382) (w 0x89c548409d810a 0x20fc3d4878f0e72 0x27414f858f0906 0x2760428401005e)) (q (w 0x1ce420f82990b59 0x120c069c83f0f1e 0x1f9c4e08b8102d2 0xbc04e81a10b36) (w 0x27604284b90802 0x2eb206ac3451521 0x1f0408581c51412 0x20fc1fb859f05fe))) (q (q (w 0x27425c88d1005e 0x275c506410d810a 0x145430681ad1502 0x3543e0869301a6) (w 0x43439c85d9083e 0x2b1c20081a10f1e 0x34e0178085107e 0x1f0438d8a0d0fa1)) (q (w 0x51c0a28073119a 0x105c194860d0272 0x33c0d586931242 0x1ea425c840110c2) (w 0x2741c483f70e72 0x27423b808501a6 0x216067893280e7 0x20b204ec5d31169)))))) (q (q (q (q (q (w 0x13e441540d38ba6 0x4360178ac700e6 0x2b1c27c80731059 0x2082039c10d0ba6) (w 0x22c446e410d89fe 0x1cc59b8ac6821f 0xfdc1d7854e8347 0x68c2e9810c8353)) (q (w 0x1ce0398ac7005e 0x174c0d1c5030fed 0x2d0c563802f00e6 0x7420d5c073158e) (w 0xd0442c85e50642 0x202c01787fc835b 0x7f60678b7c836f 0x11cc0898aa307dd))) (q (q (w 0x6ac3d942818b22 0x2a8217fc7bd0f62 0x161c28f83219366 0xd4e2318496868b) (w 0x6c44bd8011110d 0x89c0c985c91192 0x27721b7c171096a 0x258432487ed0d22)) (q (w 0xcdc1de87ef111e 0x10d40c48193034e 0x21344258253150e 0x14458a82270802) (w 0x33c3f884f301ea 0x3d21c4c4011272 0x9943be43ef80a2 0x1ebc0d587f50712)))) (q (q (q (w 0x105e1d3897e8713 0x118e24f88510ead 0x2e740a78b7901cd 0x15942218acd073e) (w 0x212436784530b2a 0x2f43e7864f113a 0x118c44d85650886 0x20fc2298595049a)) (q (w 0x118e48c889a8887 0x20aa1d3c3a70961 0x24545284497869e 0x21e417e8a868983) (w 0x100447242fd9096 0x138e23f8736899b 0x13ae161805b1469 0x2bfa285c87b1055))) (q (q (w 0x120c39b45798a02 0x126c2508147167e 0x13ac301875701ee 0xb14067805b155e) (w 0x1cda275c48b107e 0x2f4428545ad828e 0x21ea285c8070b06 0x2eac5e8882b1126)) (q (w 0xb8a285c50b058a 0x10c4b0807b033e 0x52419b8719148e 0x1a6c07b8a870272) (w 0x33c172824d0c16 0x1fca021c4b90b26 0x183407b86990272 0xf34543835b0d3a))))) (q (q (q (q (w 0x6244b084e9066e 0x12e4021865304aa 0xb14172824d085e 0x2fac3ab8593019e) (w 0x10c55988208087 0x2f4402d84011056 0xd842858459100e 0x67e41f804389d6)) (q (w 0x2282171c47b167d 0xb8a1adc8a50ab2 0xf4446e44eb88e6 0x10c46d88148a17) (w 0x14bc46e4043907e 0x2cfa2ecc4bd09de 0x208405b85e588e6 0x95432886b70bb2))) (q (q (w 0x20ac162819308f6 0x33c43d83f7107e 0x1fdc13384590b06 0x10e12682e50086) (w 0x10c05bc89b1029 0xef41a940438b06 0x1f3c4218437062e 0x212c34888511146)) (q (w 0x192420080cf109a 0x110c44788150c82 0x160444989191042 0x10c40387e11066) (w 0x122c4cc80f686a7 0x1a6c1be88430092 0x150432983370c16 0xb140c980cf04aa)))) (q (q (q (w 0xfdc41f882b102a 0x11741a9887b1136 0x2da07bc043100e 0x2de07b87f7033e) (w 0x160444988fb1041 0x201c07b87f7016e 0x105c2e340438086 0x1d5c437849f135a)) (q (w 0x1efc05e80c7030e 0x18a4231844c816f 0x89c05b82530ca2 0x165422982650f1a) (w 0x1efc1b08bd1102a 0x2de0c984db0086 0x194402886b706c5 0x5c42e482530362))) (q (q (w 0x1e34410822709ea 0x3de1328869107e 0x64c02187bf0b2a 0x28ba0cfc0b70fee) (w 0x3dc3df435384ca 0x2dc3fb81930086 0x94c113835281ef 0xd8e0c980430f7e)) (q (w 0x2aac192801b1285 0x20843fb88070742 0x1e341138b5b16ee 0x15ac2b6836304ca) (w 0x1efc0cf881501ee 0x2dc3fb845d0086 0x61c5a089ac81ef 0x31c40a87570b2a))))))) (q (q (q (q (q (q (w 0x117407b80bd019e 0x10c3df80b70fee 0x19042008aac816f 0xd9c4478337102a) (w 0x158c48c880714c6 0x7e42058a4506a6 0x10c3df824d08ba 0x201a07bc0b71056)) (q (w 0xd4c41088fb16de 0x20ac02187bf0cc2 0x67e07b87f7016e 0x2ddc30184b905f9) (w 0x89c47d8a511042 0xd4c20080cf0b26 0x114c22c8815100e 0x20ac07b87f7033e))) (q (q (w 0x10e02187bf016e 0x1e9c05bc261145d 0x242c21840f78086 0x12445e7419f8802) (w 0x3340618695091a 0x20fc17ec19f10e6 0x114c40a88331056 0x185a1a9c459100e)) (q (w 0xff423b8b3f0a42 0xd4c25c8581047a 0x2521b1c7f701ee 0x14dc0ee84e904b6) (w 0xd8c1f384a10b2e 0x50c38c87370eae 0x10c3d38149028e 0x2563fb83530972)))) (q (q (q (w 0x3e20eec5df0f4d 0x77404a835389e6 0x20543fb805b0086 0x25622c880708a6) (w 0x20844da817106b5 0x201c20080f7012a 0x1fdc2298459102a 0x1a4c2ac891e812b)) (q (w 0x3de0b88913114a 0x1fdc02187a7016e 0x2f4c27140b79042 0x208402d82610f1a) (w 0x2dc40385df0fee 0x25446a80430f4e 0x25602187a70b2e 0x220407a899b0841))) (q (q (w 0x10dc34e86970c1a 0x20545258401066e 0xfdc05e80e31726 0x11742cb88a7100e) (w 0x2de02187a7012a 0x1740eec8b312e1 0xd6e1fb8a4b02a6 0x98c3df89231395)) (q (w 0x2dc37e88150802 0x201c22e85a30aca 0x10c3d38597114e 0x122c46c4363812a) (w 0x1c640a98b9d0cca 0x1bf440a840106c6 0x229c40383f7016e 0x165c2d1856510d2))))) (q (q (q (q (w 0x25422e80430f4e 0x196c06e84a6816f 0x8041038681102a 0x1514540803b16c6) (w 0xebc19189710d9e 0xf2c59f88b30906 0x2e7423486650916 0x9843c6886907ee)) (q (w 0x168c48c8567114e 0x2dc3ab81430b2e 0x1e9c22e82630f7e 0x125a191c0950086) (w 0x2a0428a87791696 0x20fc16382eb040e 0x182c32c8b9f102a 0x191c324889d0d5a))) (q (q (w 0xfdc39b86cf1642 0x208445382610f1a 0x165c2d1891910d2 0x1efc05b87570286) (w 0x10c3d3845d04c6 0x5641914363812a 0x2c1c5de415986c6 0x227442288ab15d2)) (q (w 0x13d40da86270c4a 0xcdc1a7882b096a 0x1a02191c7e11066 0xa3c19189671496) (w 0x287c41f82c70cb6 0x201c130878d07ee 0x15944348821114e 0x50c2cb85a31232)))) (q (q (q (w 0x84402a80b70eae 0x98c3df81590e32 0x25402187a708ba 0x20542008ba682b3) (w 0x2dc3ab814302b2 0x229c13188070f7e 0x25402187a70b2e 0x25619788528087)) (q (w 0x1a04169817f1481 0x201a05bc3251326 0x10c41d81ab072e 0x21742e5883e82b3) (w 0x212c05b84390f1a 0xec4668603109a 0x115c06781590092 0x10c41d81ab100e))) (q (q (w 0x20fa05bc337102a 0x212c4ae84390b9e 0x13c42d086d71022 0x33c26d8337016e) (w 0x2de40a80431076 0x201a0acc2cf0ead 0x10c41d81ab08e6 0x279c024888a851f)) (q (w 0x115c06784b10272 0x136c27881ab100e 0xc8e1fb80431076 0xc7c08783d1167d) (w 0xfdc147832306ea 0x20ec0d5880708ae 0x2d041ba428f8086 0x2dc147832508e6)))))) (q (q (q (q (q (w 0x20ec0d5880708ae 0x20ea05bc8150086 0x25ea147c0430356 0xec404c43198632) (w 0xc8e0d68814863f 0x13b2197c3f70345 0x2cfc11c85b3081e 0x166c46887e7038a)) (q (w 0x163414f84d90972 0x115c2dc8b3e86c7 0xc9414f832f08e6 0x43414788070b1a) (w 0xc8c27c882b0346 0x4340d184f91056 0x201c1478322821b 0x18940d841a386c6))) (q (q (w 0xde424580490f26 0xf8429b83d70312 0x5a406785e50d62 0x163454d8325053e) (w 0x6b440a828f100e 0x12e408681a30f4e 0x163414f85e48347 0xd2c40a828f100e)) (q (w 0x2f3a0d1c1a3069e 0x109420f8403080a 0xc8e16789c4853f 0x1f22197cb070f59) (w 0x12143964363828e 0x1abc348842486f3 0xba44bb43a18622 0xba61888a5b073a)))) (q (q (q (w 0x17e42f08069002d 0x5e17483dd0d0a 0xde2034c5d5102d 0x183402d80f9028e) (w 0x1b62174c069102a 0x9944098adf121a 0x1a4c21243798622 0xcba174c31105d2)) (q (w 0xcbe280855714b6 0x1e0417483790f65 0xac407c42e981ee 0xecc29642b181e6) (w 0x87c11841e983d2 0xde639e878e8463 0x15dc377801d1175 0xec62c68a72873b))) (q (q (w 0x7aa1d9c3790cd9 0x148c2a443bd875a 0x1016064843887af 0xecc3bb809f0a39) (w 0x27d21d9c3790f16 0xadc3c743f387e6 0x136065804c856f 0x18344408443853e)) (q (w 0x118e2d086e10db2 0x1e1c5c483b5130e 0xadc3be83b30eea 0x2cbc1bc878b0efe) (w 0xfac1bc878b0f1e 0xade1bc878b0f1e 0xde602b814113cd 0x17121d9c3cf1189))))) (q (q (q (q (w 0x120450e42a18542 0x884494866287d7 0xa7415b4497840e 0x244454489ec853b) (w 0x136623e87fa894f 0x8a41118af11319 0x212444e86d90b42 0x1e6c11e859f050e)) (q (w 0x2a5c4064223813e 0x1fac54a82bf0a06 0x2154578847d05ee 0x88c04f879b0b0e) (w 0x2b7c5b986e08447 0x1e6c11382231016 0x156c0cc4223813e 0x20344ee841f096a))) (q (q (w 0x298414483b5024a 0x1e6c40784750902 0x1fec17487eb013e 0x120419a8288824b) (w 0x49424b880d08ea 0x18b444088ab07ee 0x1b6436b87eb0caa 0x8a456f82e90dc2)) (q (w 0xaac04f879b1016 0x4962cf847d0ff6 0xf942a583d10961 0x117c2d784810512) (w 0x147c42a8af11542 0xadc155847d024a 0x174c3d988150446 0x4962cf88170bae)))) (q (q (q (w 0x1d2c09c86ff102d 0x27c3cd812502aa 0x18c0ea412589b2 0x14640e6816d041e) (w 0x174c40b4063908a 0x902092c125102a 0x666113829110ee 0x205a0e6c47507d5)) (q (w 0x75609287b30bae 0x1fea107c2ab056d 0x2c4502422385d2 0xba606789e68557) (w 0x131c33383810635 0x69c2ab85eb0a22 0xe5421a87a30872 0x12c02d80cf12aa))) (q (q (w 0x178c43841a780a2 0xcd611087188637 0x20545e880b70fed 0x4ec5098756816f) (w 0x138c58e810d0eae 0xe5653284ea8703 0x122c25843eb88ae 0x212c38c81a707f2)) (q (w 0x1b6436b8055108a 0x68c4108adf13ce 0x4343f0841b08ae 0x2ee43fb41a3819e) (w 0x20ac40a80cf0346 0x68e58e810d016e 0x208456f8afd0dc1 0x20720d3c815163a))))))))) (q (q (q (q (q (q (q (q (w 0x3ac0be817f006e 0x186c09a80a70502 0x1fc1f384a1070a 0x12c421481a70636) (w 0x45412684a107ce 0x2c7405b882b0702 0x138c0d181450e32 0xfac3fb40a789d6)) (q (w 0x2382053c381014e 0x10602083b30556 0x131457080b10c79 0x166402081370262) (w 0x127c225894f0882 0x1a0415580948083 0x10602080db01c2 0x198c38c8207012d))) (q (q (w 0x279c316882b028a 0xccc02d86e11202 0x2b7c239801f004a 0x290c4ab8ac10fee) (w 0x36c07086810556 0x112c2068591017a 0x1b7436a401f9042 0x166419b882b0326)) (q (w 0x208400f894f0882 0x29c225849f0082 0x138c58e810d0702 0x7c09c8a10803f) (w 0x31c4374025821a 0x2c7400f82e5004a 0x7c132883a803f 0xd3c22883f2803f)))) (q (q (q (w 0x17543da40258b32 0x25602787ea8083 0x201a04bc22f0f05 0xada053c815051e) (w 0x98c52340b784ca 0x29140fc834f0ac6 0x60a09ac59508ba 0x60e1138ae90632)) (q (w 0x208a0d1c0550425 0x64c45d825316b6 0x20b40168227019e 0x69e20d87a9102e) (w 0x2aac45d80271285 0x68a117c45b064a 0x14140e58b3904e2 0x17245ad836f0362))) (q (q (w 0x5c427a8ab70ebe 0xaba0d1c193044e 0x208a0e5c5670ac2 0x9c640487a90306) (w 0xa061138b5b1605 0xf1a155c2630f2d 0xbb443882dd0a46 0x2b6432189d6855f)) (q (w 0xc661d786f485bb 0x22cc0ed803b12e1 0x230c404403b87ee 0xc6e4348a771122) (w 0x122c40487db102d 0x9c44164333973a 0xc6c3328333069e 0x1fe422e824d07ee))))) (q (q (q (q (w 0x236c2b581a68637 0xc6c3fc840b114e 0xc6e47480b7049a 0x16a421983a91435) (w 0x24dc3448a651096 0xcce200896b083e 0x35c09a83190b51 0xc665ce846907ee)) (q (w 0xcce23d83330f31 0x1e6442f842311b9 0x1c04024814115da 0x1cfc49b854d06fa) (w 0x16a453283d10796 0x11a418c89350666 0x12fc1fb8b9d0916 0x98c18d823d05ca))) (q (q (w 0x68c5a24319816e 0x108c08783d111fe 0x102c23e803b06ea 0x2e7422e83f708d2) (w 0x50409582848667 0x1c2c2b4856f0c3a 0xbc450488690ca6 0xb3c56482ed0442)) (q (w 0xf443a4854d11ba 0x122c4b587d714ca 0x2e7422e83f708d2 0x58c526412b819e) (w 0x44de85a30076 0x167c17283330256 0x2e741fb845d047a 0x5145f28ad88077)))) (q (q (q (w 0x8844b5870b0e56 0x10c4b8854f0092 0x11ec24183a9075e 0x89c067803b0902) (w 0x11741fb8b9d0916 0x51453e82848077 0x1c342b085670be2 0xbc4504887b0c92)) (q (w 0xa6456c82ed0442 0x10c396854f0dea 0xe142408483075e 0x2c22095c45d07ee) (w 0x124329870d0c16 0xdf40638ac90442 0xf441e5874b0a9a 0xec0958a1d14ca))) (q (q (w 0x11741fb8469044e 0xebc325403b973a 0x4d446d86650dea 0x11a401d80d70932) (w 0xc6422e83f7173a 0x1faa01dc31b016e 0x116422987e90712 0x11fc394412b85ca)) (q (w 0x94c327889d15b2 0x13c3f787f70326 0xe243f4858310f6 0xec0958227019e) (w 0x1ca209ac2e5016e 0x25b423b80ef028a 0xff449680bd0e12 0x1d1c4d684170dfa)))))) (q (q (q (q (q (w 0x1924426860b1592 0x15943f68ae90c82 0x1fac44d84991302 0x2dc113812b026a) (w 0xec155803b0636 0x89c5018ad88077 0x2b243fc412b818e 0x31c0798603109a)) (q (w 0x25b416e41358272 0x5340a887290e12 0x1e5c11381350e8e 0x1faa09ac03b04c6) (w 0x1fdc2bf804f1136 0x156c4904135826a 0x60c4de880c8557 0x106c01788eb1016))) (q (q (w 0x2b5218cc2630996 0xc66265831908fa 0xc6618c82f3151d 0x2a0439685150c89) (w 0x224411385a702b6 0x24ca18dc5950f36 0xa9a199ca010272 0x1cac3a48299059e)) (q (w 0x1e64404815b02aa 0x29c18d82a78666 0x15ac2b68595045e 0x98c11e82f510d2) (w 0xa9e153803a845f 0xec09a8319045d 0x2b240aa874a845f 0x90c320884d102e)))) (q (q (q (w 0xa9c3cd892f044e 0x8bc09a8319014e 0x240c44142a78076 0x56c54087210a2a) (w 0x1e9c18dc79f02e2 0x9c2199c2f50f3a 0x28fa138c2e50346 0x1c4432480c700aa)) (q (w 0x5540ae8ae90e9e 0xdbe11381391032 0x1d3456c887d141d 0x9c40ad81550e5e) (w 0x158c1b3836f0326 0x89c22a85950b46 0x20840c1882a84e3 0xd9c1998271100e))) (q (q (w 0x165422a85a30ac6 0xec09a8319054e 0x1cc2138c263045e 0x56c39787210346) (w 0x12ec0d382e50532 0xa9e13188db0816 0x208441581a30f4d 0x2b240aa874e8667)) (q (w 0x68c41c8641109a 0x2b621b7c22705ca 0x56c327872f113a 0x7f440c819304a6) (w 0x69c113836f1016 0x98c46d840b0976 0xc6c3ce41fd854e 0x98c20582f503fa))))) (q (q (q (q (w 0x98c25d81a70666 0x8bc138840b11b6 0x4d401d82e50632 0xd341ba403b816e) (w 0x4cc1e9812e826b 0x69e12f82b6825f 0x11e023803906ed 0x15320fec34f1495)) (q (w 0x8be1fb820b0a7e 0x9c624e89f30911 0x1c153c3af0a95 0xbb422381870a7e) (w 0x7f42ce825905b2 0x8ba18cc3f708a2 0x8be1fb845103fa 0x260418dc483000d))) (q (q (w 0x2842199c15b08ee 0x434508409d813a 0x61c05e809f013a 0x7f42ce81a9000e) (w 0xbdc09c83f708a2 0x8bc22883330576 0x27618c825f013e 0xe141c7834904e1)) (q (w 0xc5421e8a4a821b 0xbd45048a7f0962 0x4340fe8003013a 0x16741fb84510666) (w 0x8742d2409d813e 0x205c039802c821b 0x13fc3fe40738ba6 0x1cc5c082290356)))) (q (q (q (w 0xa640b886828353 0x168439587fd0dc2 0x1cc5c0422f8356 0x120c0d481d5045e) (w 0x1ce04f809d014e 0x6a60ea81ab0e85 0x1ce23d8073034d 0x1532117c34b164d)) (q (w 0x76c1e684b105ea 0x258c117800307ee 0x115c5258457064e 0x11a4258422f87ee) (w 0x6a60d480a684bf 0x1cc1178271813e 0x1caa039c03b013a 0x2cfa04ec72d0356))) (q (q (w 0xc5604f822f930a 0xf2c3628325021d 0xfdc04f84b107a2 0x2a744f0431988ae) (w 0x1684370860d01e6 0x237429b876c864f 0xdd41a6805e8667 0xc9c1998325072e)) (q (w 0x4e422b83f7013e 0xc6418a815502ba 0x9c42398271062a 0x1a0218ac07303aa) (w 0x61c3254319938e 0x167422880dd12ce 0x1b1c223800a864f 0xcce2ce845101ca))))))) (q (q (q (q (q (q (w 0xccc04f83270631 0x11a18ac073062a 0x3941fb87250752 0x11e2288a1f0af6) (w 0xb64504852917a9 0x11c18cc2d51676 0xc62023c38507ee 0x8041534319870a)) (q (w 0xc64392896714fe 0x8ec06e83f708a2 0x11e26d8047070e 0x80604f80d31055) (w 0x15ec18180390e49 0x22141a08a2d12ce 0x43459d8201069e 0xe1a01cc45107ee))) (q (q (w 0x11c01c80e501ba 0x11e23d82708073 0x11a04dc2210135 0xe603983150072) (w 0x11e3fb85d30ff1 0xada01cc039013e 0x21542a740738ed2 0xed449640e58a3e)) (q (w 0x80600d838c821b 0x1d7211dc04f1015 0x115447542718b12 0x9c6330827108b6) (w 0x1e42153c8df0a99 0xc663d483158baa 0x1c82199c2710f4e 0x14dc34685a908ee)))) (q (q (q (w 0x185c1538515075e 0x99456284b90956 0x164c3d485a70666 0x100413887a70b02) (w 0x11643cc84530f36 0xe942a742718cc2 0xcce5e1802b0662 0x1d721a6c581111a)) (q (w 0xdbe0d0858906e6 0x192430589250405 0x80c14982448407 0x17543ac420380d2) (w 0x2efa101c2b70406 0x1d043d980c900b6 0x80c3d887af0f82 0x1c1e787508407))) (q (q (w 0x11921b9c47709ce 0xdcc0de84890b66 0x68425c84ad094a 0x1174229820316ae) (w 0x1c742918169038a 0x164c53a831d1286 0x234413181a10b02 0x11641b780430972)) (q (w 0x80e19984d0837b 0x1c8a18ec5d51011 0x1ec43a087b3178a 0x11ac3ad43338baa) (w 0x9ec08e43738b66 0xdcc20c8489119e 0x8e400280a9095a 0x14840e285130662))))) (q (q (q (q (w 0x114c1d682030a46 0x6842c0859308ba 0x6f41b784b911a2 0x2a6138866108b2) (w 0x1fec08ec0f70fd5 0x3dc3d741bd9016 0x1cba101c7b50f62 0x208211cc72901ee)) (q (w 0x1fc326427181ee 0x1754021427b843e 0xdce13082b686df 0x1fea18dc4770635) (w 0x1754101438191da 0x47608e880a8713 0x164c4e680a90711 0x98c1e3c261056e))) (q (q (w 0xf2c358831a8797 0x3dc3a343cb84b6 0xfae2008b86879f 0x175439189350e06) (w 0x3a41ad890504c6 0xf1c1fb845d03fa 0x164c4e682630796 0x3a60018005017a)) (q (w 0x1614075c89b01d5 0x3aa0fec003000a 0xea075c003000a 0x99e15b826701ee) (w 0x99a0eec3f703b9 0x3a43ce879903fa 0x3a62c989cd0152 0xe04027811d056d)))) (q (q (q (w 0x26f444d80eb04c2 0x2a407480430afe 0x1ea4074c593139a 0x7f607b87f881d7) (w 0x7e41c0835b9046 0x273405483c79136 0x98415b80e90b26 0x143c40b43cb81d6)) (q (w 0x3dc1498079048a 0x136c131825b0f82 0x5c42c989cd1012 0x10c4118261056e) (w 0x3ac1e585630afe 0x2e7a03cc0a901d2 0xec3e082930d9a 0x5c440b875901ee))) (q (q (w 0x208c40488c101be 0x2734054857f0086 0x98415b80790b26 0x2a413082b7078e) (w 0x37e3d48593139a 0x3a618a826504cd 0x1e64054879d01be 0x164c4e688eb0086)) (q (w 0x15fc074804281d7 0x1e6406f80eb1136 0x2a43ce8593139a 0x3645bc833281d3) (w 0x3660228263060a 0x19dc33e80f70cf1 0x14dc06c80dd069e 0x1b942748043008a)))))) (q (q (q (q (q (w 0x273405485630afe 0xadc06f80790b26 0x37a022c25b04c2 0x98c13082b70712) (w 0x164c4e6804503f2 0x13c0de40798152 0x1e402140d9856e 0x11444d81f901b2)) (q (w 0x9842c989cd0152 0x17541ad404581d2 0x364101804300f3 0x164c4e680a90702) (w 0x3661318261056e 0x6e414c83c10e45 0xadc2ea87b1126a 0x164c4e683f712ea))) (q (q (w 0x11744de80430152 0x26f402180a90082 0x100414985dc81bb 0x202440b87c102e2) (w 0x26f402180dd1046 0x164c4e680a901b2 0x3661318261056e 0xc7206ec3cf0e99)) (q (w 0x10c442820300f2 0x226c2298ad30aca 0x273402280a901b2 0x98c13082b70b26) (w 0xec18c8042808b 0x1e60228361137a 0x1e643cb80f7056d 0x1e42c9879d139a)))) (q (q (q (w 0x5a06cc0450152 0x23c43b380c30672 0x209407c80f51602 0x18343168671162a) (w 0x13341d086930d1e 0x1e7402d83630a02 0x1e6c475804305f2 0x1614132889b0f22)) (q (w 0x1e43cb88f901b2 0x273402287990152 0x2543fb40178b26 0x1e62c2887a808b) (w 0x205c3fc85b5002d 0x1c6a04ac07908ba 0x3d409c805516aa 0x1fe4279808508ba))) (q (q (w 0x33c3ed848b0b6a 0x5c04a82b7102e 0xc1988942810b 0x2a62b1887a812b) (w 0x7f441184990109 0x161444d80848187 0xd9a061c0c3056e 0x115400b824d0152)) (q (w 0x92a042c0850186 0x2732054c2370162 0x21440480b18b26 0xa9a061c5d5010b) (w 0x5c12685930956 0x95206cc6610972 0x93417c8251012e 0x1e603c82b6812f))))) (q (q (q (q (w 0xc1206fc23b1041 0x292a074c31b16f2 0x33c52c4035806a 0x7e6003830681d7) (w 0x17b20fec2231015 0x30c02142238a6e 0x1ec422987fb009e 0x16d43d7423b80f2)) (q (w 0x1e400b80c308ba 0x114c3d9423b8476 0x9860fe87ea84b7 0x1e411d80c304b5) (w 0x11743ae82608477 0x8ec021804f08a6 0x99403c845900f2 0x2c0fc4079856e))) (q (q (w 0x16dc22e804483f3 0x11640de404588a6 0x1e4027804506c2 0x1141b0875c8477) (w 0x114c11d85890476 0x194c30580f4808b 0x96e4278a508477 0x27ec3ea826184a6)) (q (w 0x89c12682f90c62 0x99e49189a484cb 0x96e063825b1591 0x5a022c0450af9) (w 0xec03c823d171a 0xec3d742a786c2 0x105c21d87d68633 0x1d243858453030e)))) (q (q (q (w 0x37218ec7b10ff6 0x145453a811d0dfa 0x154c1ff830b0c8a 0x51c18e8a91084a) (w 0x3e405e80c70272 0xa9c2c982dd01ea 0x2b6432486910c16 0x1e411380450086)) (q (w 0x15403340dd802e 0x3b43ea81190bf6 0x17c414c824d05f2 0x19e1138ad90c92) (w 0xf8c469805b0075 0x191428a8a7500ce 0x10942a9830b0022 0x1a4430582a71522))) (q (q (w 0x1e41138ad90c92 0x16c3f44011802e 0x10c15380dd0022 0x11645b78011808a) (w 0xd3426840118022 0x16041538079047a 0xf0c47f40678972 0x127c20b897f0882)) (q (w 0x37605e80c70e9a 0x240421d83ff04cd 0x3b424188fe81db 0xa9c00b80f701ba) (w 0x56c229847700f2 0x1e401d82a70472 0x374229866081bb 0x240424187d681bb)))))))) (q (q (q (q (q (q (w 0x11dc23f889b0aca 0x2dbc39540ed88a6 0x37606e845301da 0xf02061c0c30e45) (w 0x21ec2b289010baa 0x11402180c308a6 0x46008808501ba 0x443f580b103f9)) (q (w 0x148404a40c3854e 0x12e406c806713e2 0x9342c980b10186 0xa9c03c823d002e) (w 0x4a408140118022 0x58413b84090142 0x18d4307893b02de 0x62c579884b0c62))) (q (q (w 0x89c067884d04a6 0x2561e28ad880cf 0x10da022c0450085 0x1a5c34880f5134e) (w 0x18e4319855d0c1a 0x14244e688010802 0x5c06782270b26 0x5a050c01100f2)) (q (w 0x19a058c0111572 0xb2c1138ad9047e 0x180c44e884d15e6 0x5c03c80b10c0a) (w 0x11404285a70142 0xec5cd40118022 0x21402282a70022 0x6ec2968a808023)))) (q (q (q (w 0x293446e88af03f6 0x11f4021401787ee 0x16544b240458baa 0x1e611884dc80cf) (w 0xe7a042c2a9056d 0x262a050c595081a 0x2c6154823505ae 0xde2029c05301e9)) (q (w 0x21f455240c3818e 0x216436840d9957a 0x2d415b40dd931a 0x3b611b82b6816b) (w 0xada081c5611365 0x92c15b411d8566 0x58643182b68253 0xada05cc23d0171))) (q (q (w 0x2b415b40b38166 0x8c62c282b6815b 0xada11bc58b056d 0x8cc15b424b8b1e) (w 0x8d611a82b68467 0xada133c2a3056d 0x5f415b4277854a 0x5fe0bf82b682fb)) (q (w 0xada0c0c23d0301 0xad415b4247848e 0xa9643682b68547 0xaea153c8c7056d) (w 0x2ac15b42a9847a 0xace3b282b68157 0xada15ac2d3056d 0x8f437742bb93be))))) (q (q (q (q (w 0x58e11e816285a7 0xada16ec329056d 0x68415b431d9326 0x79e0f382b68343) (w 0xada194c23d0f09 0x8f41ce427f84fe 0x2a605482b68667 0xada11ec23d1749)) (q (w 0x178c15b401f803e 0x2c605882b6869b 0x1ffa15bc1d51025 0x2c6a1b1c8050022) (w 0x3b409443678196 0x21c413e809903c2 0x186c03f89db05da 0x9f60b5824483c3))) (q (q (w 0x7b612281ed1621 0x25a1bcc05713ad 0x2e5c49a4097838e 0x168a0e3c0b705ca) (w 0xd8452e8163084e 0x62cf8001016e 0x89c1298b3911dd 0xe062ab84de82c7)) (q (w 0x2ba440580010075 0x2dc1728935044e 0x5a41a24001838e 0xe76226803a8713) (w 0x2a8428f85711119 0x2ba440581c70002 0xb9449a80b7044e 0x71e1c0841e8003)))) (q (q (q (w 0xe06327889d0001 0xe7632386290739 0x203417289350002 0xb2c25b40018022) (w 0x32c00083a1902e 0xe0446582530182 0x2dc11387cb101e 0x203417289350326)) (q (w 0xe7440640018022 0xe0617289350022 0xe762a783a509a5 0x30406583a10701) (w 0x190442688cb04a6 0x2dc11387cb101e 0x203417289350326 0xb2c40b43818022))) (q (q (w 0x8fc40781f10c62 0x89c00088150702 0x7c61728935016e 0xbda1cec5210739) (w 0x137c43885511692 0x153c29785150a46 0x13ec0c983d90a9a 0x534008880d0076)) (q (w 0x20541c08ad90e5a 0x24d405b82270002 0x1adc32786e705ca 0x16ac2dd43a58ca2) (w 0x7cc17b8631050e 0x12cc29184df10e2 0xc2c2e684d509a6 0x19c435b83a506da)))))) (q (q (q (q (w 0x2c0c32786510dce 0x5bc3ea86bf03e2 0x64c3e5880f02d2 0x4440684fb047e) (w 0x3ac0a6803b00b6 0x20541c08ad90e5a 0x24d405b82270002 0x81c2c084bd05ca)) (q (w 0x2dc11383810486 0x90a0f8c2e5126a 0xb9449a82270702 0x213446583a1016e) (w 0x203c0f881b30c4a 0x13ec05b81930f96 0xec02d8011101a 0xb9449a80cb0182))) (q (q (w 0x27440fa86248197 0x64c405892f128e 0x9820f8c227047e 0x7c40658193044e) (w 0x24d400088150702 0x2dc008880d05ca 0x8ec12940018076 0x232c16581628197)) (q (w 0x11340b1c16f02d6 0x1904323884d0c52 0x2c003874483e3 0xd8c017880c83e7) (w 0x5a4143812883eb 0x99c09442618b76 0x35c5b44267846a 0x7660ec829c8703)))) (q (q (q (w 0x1e9a1d0c49d0a79 0x2f9455243a58c26 0x174c44587390092 0x222a1e0c4b10272) (w 0x194c30583c5927e 0x20fc39b8ac90276 0x3621e0c3c10eae 0xf041d240d9859e)) (q (w 0x1d5406c883a8783 0xf043d28735107a 0x211413084c881b3 0x2f415c42618dce) (w 0x119a15cc13b088e 0x65c4af8895091e 0x94448b855b045a 0x98428c85170572))) (q (q (w 0x36443583b505f2 0x2f42af842d0616 0x192c1ef849d081a 0x11fc39a882f08a2) (w 0x28c470881f096a 0xb3c23e883b0b4e 0x20f422380db0eaa 0x11cc00680a10f4a)) (w 0xcbc47b064e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136903560536150),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(8,2040039),(10,490938544308133925),(11,76170813164935020925255881),(12,515044718053547161499015979150),(15,1135024217038749748),(16,7674566192526900969608),(17,56825601668094157741260933),(18,1071983719807115465),(22,11073994836),(23,16979255381),(26,981903479513071749),(28,106115153993800),(29,16711688264),(32,1026926276680589412),(33,16913473660),(34,136903492886593),(35,138551887863880),(38,153936527286279),(39,2072663),(41,153936527015941),(44,11953940565911451246596),(49,1032479775533247791200620224529),(51,1121516718235771078),(52,117656133484609),(57,1139548157161881652),(59,571695147764778931615472001036682401071121),(60,7674683292164526555269),(66,106115556941876),(74,4611924736697375571976),(75,93698134070998913597489156),(77,936854835097092232),(78,963886878959804444),(79,16980123831),(80,1121514519011123401),(83,138552828133500),(84,9002970478055991173172),(85,968361341596360756),(86,86321663205428),(88,9224241334397867106356),(89,86321663090740),(90,117108525670452),(91,16711688244),(92,702643465285042229),(95,1787965338030366724),(97,4464580480334823677969),(101,247725469846388744),(104,1396163717401862163),(105,126452226793574),(106,4612172453921891459101),(107,118211393167520),(108,2810231492013302485338872574740709059993182230),(110,968387732760895593),(111,125358687879268),(114,139103590547649),(116,113263053611142),(117,117658347823127),(118,12013690932),(120,153941761589256),(123,55531042054197),(129,1130533264211607716),(133,8080543201829485658269),(134,981896882375221320),(135,1135037963283595461),(142,103915459944500),(146,117660697174102),(148,9002857882567748780084),(149,4611933745546099154973),(150,1040457422433992870),(151,7637807818416556556438),(154,7969930302377963323527),(158,5760466794301891623963565037428753),(171,869299194304897169),(172,9297870651718048931895),(176,56825417196149820548546612),(177,767561211662715546355712180261),(178,110513871790191),(179,15302434965),(186,107598382910851810972770309),(187,107605761608481293115760645),(188,732948758679150146554211401732),(189,1333132015054487588),(190,125905692565556),(191,125905155432500),(192,94569074032693),(193,463926292661067829),(195,1108005919353659542),(198,153933708443665),(203,126038449754154017984807015),(204,19647332212729983858376733),(205,49183545467200384353816668648668971012),(207,463918596079820868),(208,127008962437172),(209,4685936921013477892149),(211,12953509940),(212,138552828133497),(213,8120885333),(214,127008962699465),(219,1139536064413335652),(220,454911396824973365),(222,8412679184493467844661),(223,262474420603564631530274086916),(224,57178967015441),(225,13134545706773861965877),(226,12483674284),(227,108211405136932574159609894),(229,74053827750395782869803165),(230,139102583898198),(231,11953868503918762827785),(232,981902930092851401),(234,14362288214),(235,15436456101),(236,515044718680813020649050218548),(237,1035950524204638342),(238,972888033786593416),(240,182602757314757382010145519639649217531186190220402740),(242,918838238302544004),(243,9335083923479846879284),(244,138554371768461),(246,93093744948170093207396358),(247,1062963875161890992),(248,6267579036338679225455442695462950),(249,981897982155931678),(250,9335088446873300566118),(251,126941269622481847775969294),(252,981900731069595794),(254,1026938377012428873),(256,932327046280978566),(257,8412670170696606285877),(261,118211393167543),(263,139101174472756),(265,32038895664264827462058000),(269,106115355779217),(273,139104261824596),(276,1117018066275606614),(279,1135026966690889849),(280,16712114228),(281,12282388532),(282,12550823988),(283,16980549684),(284,8412616103304641290268),(285,20871036936),(286,69218973125754594259927093),(287,1387177408264028205),(291,12684927028),(292,711654507393851420),(293,16443547700),(301,571997288541888543),(302,1040455773166428295),(303,120411020460192),(306,2150116174764266495434846963384324),(307,9002853371271070253108),(308,16644489269),(310,1035953267077488745),(312,9298185902040080261173),(313,886458763938104537795170590758),(314,67102504206531478592635030),(315,139100906020916),(317,62871780351217939976003729),(318,169328817643565),(319,9335083949869669654580),(320,463926291117563957),(321,113260906021007),(324,9335034403677772824780),(327,138546787311701),(330,169328347815965),(334,106115557081140),(335,12544263398417475641350),(336,76473782561670215486791873),(337,139100905906228),(338,134698496884788),(339,139100905914420),(340,1135011021691519029),(341,46732666994710),(342,1139547607807819828),(343,1035953821330170015),(344,1842126185061433376),(345,8412688192242478899252),(346,7969952822025367101492),(347,16644751446),(349,869298640253255708),(350,14295220252),(356,17614197995915266153719024705901805612),(361,1031440326298992693),(366,1031448572971753524),(368,1265563178176593975),(369,1135026967160668284),(372,4464580488031405080584),(380,1491011),(382,4685950432913415381065),(383,1117010369560707136),(384,1121518367436087446),(385,108311694327940),(386,109411205955716),(387,116008275722372),(388,124804368744580),(394,864791192537112630),(396,136902620020800),(397,13825712261),(398,972894630654926900),(399,7674768869354546274446),(400,76473561164708684857049252),(401,1396185707164614687),(403,968386083561070739),(404,85771907293237),(406,1139547059529613432),(407,7220847335950076860936111992152070),(408,954875284611965060),(409,69218862436282955969142837),(410,1135013220848730128),(416,127008023060676),(417,103366958029716177836752903),(418,1139536612960993444),(419,12027736550504854511622),(422,127008962355252),(424,16913006713),(425,47834460323848),(429,1026930674659663925),(430,1035941177416278150),(431,1035945575865442438),(433,116556286443604),(434,118210990170247),(435,18790932487),(437,31435023117833409923301384),(439,138555176247361),(441,16711606324),(444,153936527073297),(448,9150553444991479554168),(449,15053020595190753755202),(451,112709740839044),(452,1139536612960993317),(453,18791718920),(454,113809252466820),(456,4685864852973475381279),(457,120406322233476),(458,76170296588538712820015228),(459,125908377215112),(462,125907840139428),(463,1108003719927685321),(464,1117015317564530808),(465,126035128835749417312296977),(466,138550679904310),(467,122060287877280),(470,116561655931021),(472,1062976521022120100),(473,126457260597391),(476,108211478896886720404004943),(477,9039760383413524357277),(478,584371778990724007074964283556),(479,837764099362381959),(482,10331149569311067340822),(484,7969925789429735350422),(491,1071982619355644077),(493,1026930674659663941),(500,7637744768021773295756),(501,391859898771750929),(503,18790662149),(504,125907840344240),(514,1540282755446259743),(523,972895730770641055),(536,1477237308465422404),(541,972895730905129105),(544,999917878962077846),(545,102769025321353052179472439),(546,4990024949045759508900084981055622),(547,118211393167510),(550,1333122119449894948),(551,1121518367436087494),(560,563009332753899549),(561,36573917221507254685605943),(567,1265541735216627734),(568,76171403532808471092543643),(588,16711983319),(595,544992183921860639),(599,130857722978449),(608,22884720662),(613,139104932782281),(617,129757741613220),(626,207263780757536),(627,67102393593621030745907342),(629,138552760975484),(631,1612349146651205687),(643,139102180974737),(645,9298185956474161324236),(646,15237474523479968129046),(649,954875284611965077),(653,32947139744644019507281964),(659,1139541561568526509),(664,314470321470415540720478142508),(666,139104663568484),(669,131405532577964),(670,136353737719928),(671,131407076245678),(672,3210116313280856645670),(687,1103503968993730758),(700,10920927395334150553608),(726,1134992876326363169),(730,47834460659767),(736,1950133962177642534),(749,544992736295166025),(752,1769950938648330244),(755,1751958533056086060),(756,1823994134176776196),(757,1842008532686258180),(758,16980230228),(760,3514653),(761,32039854998555396720312336),(762,3547445),(763,169328347856901),(766,3481873),(767,762603103169254499858438660102),(768,1099008066954502340),(771,3449113),(773,3514649),(774,3547417),(776,3416349),(778,118211795673247),(780,3383583),(781,932349587141869713),(788,3481897),(790,3547433),(791,14942340130748496445506),(794,1819512527466643500),(795,1842030525603495980),(797,3252549),(799,3252551),(805,981902929958609095),(806,62870636653085369849487502),(810,3547447),(811,9150553421901131186296),(815,118210990448799),(817,10921017483819506597896),(818,8412688191693260398790),(820,14462706768234515324934),(821,7181353014),(823,12581147876616525348872),(824,3481929),(825,3514697),(827,1026900988382969956),(828,900800198816596040),(829,14610298737421724516418),(830,954843394345042004),(831,864771401797632064),(832,1134987379439861884),(837,468400751941779464),(844,1108012517094187174),(845,3514711),(847,80273342496894),(848,1396163716931960851),(849,963850593599782998),(850,819735405523927094),(851,1035908187637710950),(853,15385052987366054699085),(854,3481957),(856,127007486189734),(857,31133566412667302313074696),(859,3481959),(862,544992735221162020),(864,1139528916714799236),(865,972891882211803271),(867,1108005919353659527),(868,38085258972469627871150124),(869,657604719426961424),(872,125357748330601),(873,762603103169254499858438782982),(881,1117012568181407864),(883,3416445),(884,1139537714687410376),(885,9664708617),(890,1062975969856962753),(891,118210990489796),(892,9335034404227125969097),(895,572003885611483167),(898,139103590695108),(899,153946057990345),(905,819742003734659205),(906,981897982155816976),(911,7121298993149788815517),(914,7932955736241568268438),(915,1139544861512794276),(925,139103590383803),(936,1108012517295775942),(937,1860038328989442086),(945,188022797295635),(947,1477236208819634249),(949,1040457421293019302),(950,126459139006569),(951,1603338098971279413),(952,32038895664264827462000656),(953,463926292795531337),(957,1026930674659958889),(964,1477247203600310342),(970,16912425025),(982,32039670540121858879045636),(989,981897982156210240),(996,46733807845384),(998,487302628465918862921509003409571105095684),(1001,113812943798447),(1003,981901280825409620),(1004,196266852524068),(1007,1116972980930379896),(1009,170428463505427),(1011,1108012517094449353),(1025,71939609054679745840807944),(1042,153936527368209),(1043,4464580496828504981559),(1048,1261055726500159496),(1050,1333122669205651492),(1056,12618144960200965808201),(1057,1540282755446382614),(1058,3416421),(1059,3468379737510031573000),(1060,169328817659957),(1061,3383639),(1062,3383607),(1066,139103590424753),(1067,28412966863747914834034705),(1068,127008962699471),(1069,3468379732013882802198),(1072,22817726549),(1074,73752444949314405024301189),(1075,9150553435095270719608),(1076,136905708314825),(1077,999917878962077875),(1079,1134995625105424414),(1080,106115691282591),(1081,463918596079820822),(1082,1116981226327506974),(1086,2548021),(1087,15385052987366054633508),(1088,3416405),(1089,1387177408263913501),(1092,108210298305266000844955695),(1093,118760746303624),(1094,1121526064957112516),(1095,169328482099236),(1096,136905774579798),(1098,262470492037476332793191841836),(1099,869299739899117598),(1100,130855843930257),(1101,16712106199),(1102,3416373),(1103,8043708269824144621700),(1107,136905708183753),(1108,657599221734514753),(1109,3383655),(1110,139104194699472),(1111,131407076188334),(1115,163281503690788),(1116,72241804197143180798927044),(1118,74357940935341591244529842),(1119,1531393203801391157),(1128,127008761110703),(1131,7932955736241568268447),(1133,16711868629),(1134,1135037963283595468),(1137,29058400264),(1138,1531279404348096585),(1139,27917549576),(1141,1139528367697477686),(1145,67102393593621030745907350),(1146,1121512867729408064),(1148,8412616117598292582454),(1150,1026930671908069381),(1151,1026940575633997924),(1152,1040450275608510671),(1155,571987392802848799),(1156,1062972121566273712),(1159,99136381775375726545518600),(1160,1396172513494884383),(1163,1396185707164516383),(1165,136902687318049),(1166,40877939517238254298639882952757133456),(1169,18858287186),(1173,229261395533906),(1174,981897982156275784),(1176,1396151622304055327),(1179,100066162040855),(1182,1396172513025105942),(1184,1031448573777313925),(1186,1265544482787663898),(1187,1333121019938250790),(1188,959367336615452819),(1189,389300641935207681905832873525591345864708),(1190,8191075032088595030158),(1191,1108007568553975958),(1192,7084252354570109820981),(1193,67103315957858958371430554),(1196,262474421489161483201370275844),(1197,1333122669205651494),(1199,2150128559605231334346751075393563),(1204,22817710147),(1205,51682885672982),(1206,13422952457),(1207,8191322758108935544991),(1208,118760746287240),(1209,125357547421861),(1212,10478160494420612603933),(1214,122060287893664),(1216,118761685901472),(1220,15237906878391454023718),(1222,126457259958377),(1224,1135023662853726292),(1231,999917878961578119),(1233,22817710099),(1236,1099004218328064201),(1238,972895730972237983),(1239,229260858662965),(1240,2576128490155799620174094440783916),(1242,9298185943824139460677),(1243,1261038134314115080),(1244,13208337187768711561271),(1245,544992732738011144),(1247,1121514518809600159),(1248,119860593524862),(1249,4501446954581060010003),(1250,1396149973036711967),(1251,657599221734547577),(1252,58337607564905673344139280),(1254,16712122581),(1255,1117015316825890936),(1257,106111328239668),(1258,591804858507077240831853338764),(1260,13208337187768711176199),(1262,102762605831897403118108676),(1264,66527433064456),(1265,18858582120),(1266,3088665),(1267,544992731664138248),(1268,13134568226422474448964),(1269,7932969247040450379935),(1270,25233924199),(1271,1121518367436062918),(1275,1477237857751474246),(1277,262463237744594294381683556356),(1278,2576128491667288936085707345477676),(1279,1333122671084699653),(1280,869294794445873175),(1284,12953534641),(1286,106114751381520),(1287,1396146124410372127),(1288,66527433064470),(1289,544992733207724063),(1290,66527433400352),(1292,269902968788186869195566759980),(1296,1261144248528338976),(1297,139102180999341),(1298,16980582615),(1299,2287643984012358369288),(1300,869299194304913553),(1301,4685720713594600153096),(1304,169328817692725),(1307,609133602681357536392912289938),(1308,8486529194685113376822),(1309,1121512868400496694),(1310,454910296507809800),(1316,130855843766437),(1319,4685720713594533027848),(1320,18791079958),(1322,7674633752569565028492),(1323,9113547359708362563741),(1326,9335174023512558469308),(1328,186923755413509),(1330,972891332455694495),(1331,9187451443338951557268),(1332,9335178535356912148612),(1339,136905774579814),(1340,186923755413577),(1344,15839338672),(1345,122060287844512),(1346,122060220735648),(1350,108307599851528),(1351,1139536613296578748),(1352,4612068869479248314397),(1353,382840056878194717),(1357,1040457422299799716),(1359,1261048029784490001),(1360,139105000005820),(1362,1387177408398270493),(1364,136901479456832),(1365,8449581680390569533588),(1367,1860038328989499447),(1369,454911396825079863),(1370,972891332456005768),(1372,153937466957879),(1373,1022632168259496368033604354070),(1377,36574064795469738422878230),(1379,66527433515093),(1384,16711852215),(1386,139102583947348),(1387,74357129229057803783684231),(1388,1387177408264028189),(1389,25233924169),(1390,1130525566757953671),(1391,25233924197),(1395,139103590490288),(1396,169331569106994),(1397,549710667369995835210221011076),(1399,16979230748),(1400,139103590490305),(1402,1540300897388216351),(1405,1135043454063018049),(1410,153933708402696),(1414,544992731462770696),(1415,136347764326487),(1419,66525352689672),(1423,1783483730447704081),(1424,1387164214929825821),(1425,85770027671580),(1427,118760746303684),(1428,14905446623357811671084),(1432,139103522553884),(1433,139101643276316),(1434,139103590449316),(1437,106115691372716),(1439,1135026966690889852),(1442,1035947774888738918),(1445,1603340847884836900),(1446,13134550211474074664996),(1447,869294794445602846),(1449,544992735355199517),(1451,105015642783903),(1454,463926290647785494),(1455,16643448885),(1456,1878056575655624781),(1458,869299194305134752),(1459,9150409306713055330424),(1460,136353267556472),(1461,129756332417199),(1462,391859901187940381),(1464,1117002668415320073),(1466,1062963875161702575),(1469,9150657026134043983974),(1470,1121521664493649974),(1471,1116998269227999352),(1473,136347831435329),(1474,136352327770232),(1477,69521204585161854402232454),(1480,135805055565988),(1488,270245117116547080),(1489,100063947268150),(1495,1531270608053379077),(1496,153935990202376),(1497,139104864895004),(1498,139104865599608),(1501,1139530566318080054),(1504,423386199433068552),(1507,468430991934406711),(1512,56630687899703),(1515,18790719505),(1519,900789201619574839),(1520,136901479612480),(1521,1121532105357598775),(1523,12886392885),(1524,12885352501),(1526,8043753304170949574789),(1527,968361341193584766),(1528,1076479072627450006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11440cb86050789 0x1cd409d80bd0c96 0x111c06d875508fe 0x11ec239800d0142) (w 0x2a42e9802c832f 0x9ac00f84b105e6 0x36c2af80d90836 0x2841ef849d017a)) (q (w 0x114423f83270c96 0x11cc0068447032e 0x20a200fc47d08f6 0x11f400f882b01a6) (w 0x3422889010142 0x7e206847b08e6 0x10ac1bb899f0401 0x39c01b888a8143))) (q (q (w 0x11441a48447003e 0xde206839f0b3a 0x103405088650719 0xdc1b283490abe) (w 0x12741fb801f08a2 0x7c117853c803f 0x11f4239847b11b6 0x11d4240864a803f)) (q (w 0x286118889a806f 0xea42ba85130251 0x83c5508a8f068a 0x18543d340a98496) (w 0x34e4038757102a 0x1eea06cc02f051d 0x1cd206dc64b156a 0x220445f409d813a)))) (q (q (q (w 0x26045da4197913a 0x78e0f181808403 0x2e444468a67004e 0x1eca013c56b0ada) (w 0x4409422f8002 0x9863d9823183aa 0xa3e555801b00bd 0x78a15cc325164d)) (q (w 0x15ac5c884cf003a 0xbce1cb83250b1a 0x12c4199815d051d 0xe5c1fb832503b6) (w 0x1f9c00e889e851f 0x153200ec4b91536 0xd42193c4b10126 0x11f4179801d051e))) (q (q (w 0xae41cb847308f6 0x6c1998aaa803b 0x7c00e42f3864a 0xf345248180803b) (w 0x2e2c1af837105e6 0x60600f82b9064a 0xae40c0834b0a79 0xa3c5c24181803a)) (q (w 0x60454d8b351076 0x7c00e82b9064a 0xc9401388a6803b 0xca411e401d803a) (w 0xb4a001c01d0006 0xf8409a401d864a 0xfec02f40278016 0x4d6182837b06ea))))) (q (q (q (q (w 0x9c00e8aab015e 0xc94001848708f2 0x741798bec803b 0xe192800308f2) (w 0xc94001831d0269 0x9c1f686c2803b 0xb742bb82b4804f 0xc94013801c815f)) (q (w 0xe2398003015e 0x7649b80eb0f35 0x752001c4570005 0x103c0fc4027809e) (w 0x69c3de40af8822 0x6240c98b7a81d7 0x6065b582a6826b 0xc7a0fcc04f1025))) (q (q (w 0xa740ec821500fa 0x63c2ff415182a2 0x1fc00d8020831f 0x860be81288037) (w 0x114c03386c706b9 0x12541c140678b2a 0xe3c0334215891e 0xedc48740678022)) (q (w 0x284c5dd423d86da 0x11d404f87070276 0x1db42d086e10c1a 0xa3e1858af10682) (w 0x1bfc3cb805b162d 0x16c3cb42b58276 0xae609d89e11426 0xa3e04f828f0569)))) (q (q (q (w 0xad62cf809f04d1 0x8dc295817d0641 0x1d341fe80e485a7 0xb4c43840e58df6) (w 0xed422142d3841e 0xb4c47c881b11fe 0xc2c514848108ea 0x83c1888361013e)) (q (w 0x215416982f685e7 0x83c179870f05a7 0x39415a83110616 0x4e40a286e10c1a) (w 0x140c18889e10b42 0xb4a072c28f00b6 0x4344ee42b5841e 0x18341b3848108ea))) (q (q (w 0x1fb447e8adf0dc2 0x1fc43cb8269056a 0x27c18581550cbe 0x12040f9410d8b3e) (w 0x2b7c370860d0e0e 0x1d1c57884750e9a 0x436072828f021a 0x11d406b84811381)) (q (w 0x4960178124851f 0x15a42b984a9087d 0x11d437c42d38b8a 0x160028712863b) (w 0x1b04004805f06f9 0x111c21d89ad000a 0x149418e834907be 0xa82004c451049a)))))) (q (q (q (q (q (w 0x35c2af82d30b7e 0x11441a483df093a 0x120418e40098012 0x13c11840098012) (w 0x2004c00900bf 0x623e832d009e 0x2f4118c4c1083d 0xf0c4f7844107fe)) (q (w 0xa86229849d135a 0x9a20b1c163111d 0x6000824d0932 0xa843a6825b06b5) (w 0x6dc3fe881f0fda 0x623e80090002 0x423e80f71009 0xd8a12dc0090fea))) (q (q (w 0x423e80f716ba 0x60c3f742a1818e 0xf220c1c0110fd2 0xa0422980bd057e) (w 0x1d240aa8ad516ba 0x60c07b82a106c6 0x11f4004800104b6 0x42cf8b5e8003)) (q (w 0x60e2cf82688003 0xbc3f58a2504d1 0x2423e87e9049a 0x2d12150c50304b7) (w 0x11d4169c6e30022 0xc7e44d881e863b 0x120418e43218a6a 0x96c150831d89f6)))) (q (q (q (w 0x45da425b8002 0x1f5c07b88fe8543 0x126423e84810002 0x17c150803b08ea) (w 0xa8623a87d680bf 0xc2c18883450ced 0x24b4003800d0016 0xa1c0b48475084a)) (q (w 0x40048849111e 0x1b6444086e10bea 0xa8402f825b0b42 0x623e80010902) (w 0x1fa202fc5030fd1 0x201402f89e314a2 0x96e0048001016e 0x2a415a817f0661))) (q (q (w 0xa8602f85a08153 0xbdc111852710e1 0x20d422682070ffe 0xa84370862d00be) (w 0x1f5c1f280090fd2 0x11d410781550902 0x201412d80c70e92 0x288a111c001016e)) (q (w 0x6ca15ac87105da 0x2d94103826f13f6 0x5cc0b682b505ee 0xf9405487fd0446) (w 0x17c400824d05f2 0x16c23a87d70182 0x120415086e10c5a 0x31c3a48155041e))))) (q (q (q (q (w 0x2dc40287e904b6 0x44a02fc0090002 0x7844a6813105ae 0x11f402f40a98c36) (w 0x207c51e87f480bf 0x4c609d86fe8227 0x127400789c103e6 0x1204242847500be)) (q (w 0x340738aea8447 0x1532073c00b000e 0x7bc21f425b97e2 0xbd453485690b7a) (w 0x105411b820f0252 0xbd412d40ed81da 0x407680a304b7 0x88c073898107ca))) (q (q (w 0x93400484750902 0x21ac53481288147 0x2ec1c68add06ae 0x411b820f0146) (w 0x39c242805f0836 0x2423a84810446 0x1412d40a3849a 0x39c1f289810146)) (q (w 0x11d4004824d0446 0x140c58640058902 0x3c496871512da 0x26b44c083fd176a) (w 0x405b800502aa 0x120424284750012 0x1d54098883c800b 0x5145d940a38e6a)))) (q (q (q (w 0x2dc3fa805b0226 0x5fc32b80a281cf 0x15cc2de844909ae 0x2a842b482370ae2) (w 0x20a41c4844c8147 0x109418580a306aa 0x220431484a5176a 0x51407c86050c12)) (q (w 0x1410784850e6a 0x1c5c07387f500b6 0x24000805f016e 0x20a442c831c8147) (w 0x1fd427d85010642 0x6404081c481cf 0xef413f4019870a 0x16c410d801902fa))) (q (q (w 0x8dc10785c50ae2 0x21c454987548033 0x6c0884081857e 0x6e1c780a50176) (w 0x4ec3aa865703c1 0x4a40b4817f0d16 0x86c11a82850036 0x14ac04082f7040e)) (q (w 0x121439a80190b7a 0x83c1c7849d07ce 0x1fd402d805f0836 0x2dc07380a302ba) (w 0x2ed40048001046e 0x2a200cc001016e 0x1d5407a807f017a 0x1cd4349813b0c1a))))))) (q (q (q (q (q (q (w 0x12942558bb5084a 0xc44089848508ea 0x28c0ae8019103e 0x8dc10787f500b6) (w 0x2402f8001016e 0x118c02f4019800a 0x6e1da80190a06 0x20dc39980e50849)) (q (w 0x168436c88810036 0x17c24280190a06 0x1ca408684248037 0x1682040c4850ff2) (w 0x20444086d901ba 0x6402f80090036 0x1c5417984248037 0x5140f9860d1102))) (q (q (w 0x278415c86e10db2 0x3c02d85030b42 0x120423a801b125a 0x24000824d090a) (w 0xcb2004c05f0032 0x106c0048125016e 0xcb2004c00100be 0x2f440fa400f804e)) (q (w 0x11f419681fd0022 0x1e6a00dc0270033 0x7d2013c7990356 0x13d427f82290022) (w 0xb945f4405f836e 0x7341f281808103 0x28e2bf851f0e4e 0x2962e181810399)))) (q (q (q (w 0x1aec10385c106fd 0x4a4270854d02ce 0x19940528337079a 0xfdc2d1856f039a) (w 0x17c25a87eb08ba 0x20405181b70032 0x167c008880d0afe 0x141c4b9897080bf)) (q (w 0x1c3422e8ae707ee 0x81c10880490fd6 0x20340d781b1089a 0x1892051c1690022) (w 0x17c05186651312 0x12d40c980090f66 0x44406880b09ea 0x643f583f708ba))) (q (q (w 0x14ea00cc47d0b3e 0x6040eb88ad0e76 0x734040805f07ca 0x1ecc00c851f08fa) (w 0x4440681930012 0x1cb43028bb08033 0x16c1438485032e 0x11740de87eb14ba)) (q (w 0xdcc4e685a30ff6 0x27c3d985970afe 0x2e8200cc0190f36 0x8f4197405180a2) (w 0x140c1ed8823083a 0x13dc413405f906e 0x28e27c8ac68103 0x2960b888b70af1))))) (q (q (q (q (w 0x922054c21d03d5 0x6ac38540bb828e 0x1d6206ec70d0e2e 0x1d52072c1430bae) (w 0x51c39a40e78286 0x3b40a38b2281db 0x43624280f986e6 0x1ac10f83e916d1)) (q (w 0x139c03c411196ae 0x273c30d807f16ce 0x4441fe848316d2 0xdcc09c87950e2e) (w 0x1e6086814901f2 0xdcc03c80e501cd 0x3961fb88ac80f3 0x19fa073c47f0e41))) (q (q (w 0x175434f40f99152 0x44623e8680821b 0x44414481d11259 0x1a041c683870726) (w 0x1c1407b86768227 0x19f418183090226 0x27ba089c6810222 0x16541b98453088a)) (q (w 0xa24092c307060a 0xe341c386810726 0x62088c1130222 0xff404d4143809e) (w 0x59e282851a8137 0x5420bfc5051431 0x2140ec4151810a 0x6be16f891c8303)))) (q (q (q (w 0xc9a0dbc14d0395 0x13f411e41bd87fa 0x1a0400480f88397 0x1f7a07cc1110fbe) (w 0x19fa088c1111152 0x3e43528111034e 0x8b410940f98226 0x19540618931141e)) (q (w 0x3e2088c5a10dc2 0x174c07c4113938e 0x44c24c87de839b 0x22340f184d483a3) (w 0x271c3ef41d78b02 0xec086867e83b3 0x1f7a0f0c0f9021b 0x227436c81e10b42))) (q (q (w 0xec35e87de83c3 0x78412282930cfe 0x3e427a817101ee 0x7460e8867683c3) (w 0xd0433c41e183c2 0x784353830301ee 0x236c33e41d183a2 0x7343ef41d183a2)) (q (w 0x1f7a0e6c69f03a2 0x15b42d141d18226 0x744181858314ce 0x15e205cc47f0172) (w 0x11640ec41d1840e 0x1a8a05cc0f90172 0x2e433e81cd0356 0xdd40ed81bc8357)))))) (q (q (q (q (q (w 0xfdc22e837f1172 0xec33f81c10d96 0x3dc0b884f50cf2 0x4435381d70cee) (w 0x2e433e81ab0fbe 0x2e61848303039a 0x1a9c07c8bd10219 0x2e41b940f98022)) (q (w 0x3e63ef80f90d4a 0x1f7c07c81250d45 0x43608980f98172 0x1532089c1e90a95) (w 0xf9429b8a9f066a 0x11cc23f8b3f0e6e 0x11fc2d687bf08f6 0x2cfa092c9911056))) (q (q (w 0x11ec12f84b107a6 0x15438c815d0136 0x26e1fb84570092 0x20c43ab886f0729) (w 0x2b7c370860d0136 0x115c23f88210e6e 0xb9421780a70006 0x279a04dc0431076)) (q (w 0x16c28180cf0272 0x69c3d3809b0fee 0x6ae021883b102a 0x1cdc4f3813b0ead) (w 0x6ac258847f0942 0x140c06780a707ca 0x1e9c04d87f700b6 0x10c41d8815034e)))) (q (q (q (w 0x6ae17180a68137 0x6aa0dec9e3153d 0x26e053809b08e6 0x20ec06c89e30249) (w 0x49640a80cf0086 0x10c41d879510dd 0x6943a888208357 0x7fc01f828301ee)) (q (w 0xb6c0d389eb026e 0x1674021883b06a2 0x10bc06980e30356 0x1d5c3d3849f0af6) (w 0x6ae24d813281a7 0x54c04c807f09d5 0x268c2f4407f814e 0x7364bc87348133))) (q (q (w 0x75e417803b0f71 0x1efc3d984cb0f5d 0x1c07c41d98076 0x2a14033800d0016) (w 0x114c2cf83a71302 0x148419584d280cf 0x1ee03d81a483b7 0xa020f0c49f04e9)) (q (w 0x66a0d1c1a3058a 0x3d411581bf0062 0x18340b88ae902ee 0x16c36c88450bea) (w 0xc6370862d128e 0x45a025c04b0365 0x3e209fc13f12be 0x4dc0828107077e))))) (q (q (q (q (w 0xa2c51840f98266 0x15e02b8b0c820b 0x11220bbc3c303dd 0x176a0f1c1771212) (w 0x64c13941e989fa 0x1b5c45586e10caa 0x2c006810c83d7 0x120423a8007800e)) (q (w 0x1ce40a38a148017 0x175c3fc8503090a 0x2fbc049815e801b 0x1214223837d006a) (w 0x22b40fd853f115e 0x6b4573828f08ea 0x754006845107ee 0x362eb82e5009e))) (q (q (w 0x1dec01ac5db1045 0x2842049c5d70ff2 0x9b40058447017a 0x34049828f0272) (w 0x13c0ea85d71012 0x7ce1a7866483df 0x24c22883f703de 0x7542eb8809001a)) (q (w 0x155c4ec400d809e 0x24e20f829f14a2 0x1ec4004809f0f31 0x2204455809283df) (w 0x1b8436c86d70c1a 0x1edc049c4f70b42 0x340f787b90f5e 0x1e7a0fac00b076a)))) (q (q (q (w 0x27c33587970126 0x2c1da81f50012 0x7d600681ef009e 0x7a63d781e90f69) (w 0x1b443cb85db0f39 0x1ba40f48009013e 0x7a600681ef03ea 0x36c37b80491519)) (q (w 0x1204228847503de 0x2c06b8139006e 0x3402781d503d2 0x127429b8024801b) (w 0x2bc451c8a10804b 0x940068009013e 0x111c06b80bd0272 0x13c0ea81e90016))) (q (q (w 0xff438c400d88fa 0x36e0068350804b 0x1d5a0f4ca1310dd 0x7d641587a7094e) (w 0x29420fec271100d 0x83e41589ed13ca 0x86e4158bd10f4d 0x1a111c15b0e3d)) (q (w 0x340d4422988f6 0x344c888088353 0x11e00680468457 0x105c2398981000d) (w 0xe9211ec44b02aa 0x30c38c4249801a 0x284c3ac425b8eae 0xff40a8426d8ba6)))))))) (q (q (q (q (q (q (q (w 0xbdc15d8b0d0e32 0x245c103886f0eae 0x20fc41581930cc6 0x1b84316865505ca) (w 0x92402d800d0b42 0x36c0c18047131a 0x9c619d89b884df 0x20b420f80930aae)) (q (w 0x8ac13785d3106e 0x1b5c45586d91102 0x9244c680470b42 0x18d45d785e88127) (w 0x14cc0e4855b045a 0x198c12782550066 0x64c226808103d6 0x18b441f88331056))) (q (q (w 0x19543f186d91102 0xce02d85a10dc2 0x22240e4822d0d91 0x7ac331824f0676) (w 0x20b40c9844d0102 0x16c01985d3106e 0x8ac17c8093057e 0x22ac370862d0caa)) (q (w 0x11c00685a10dae 0x7d2019c249131a 0x6f2040c83f02b2 0x293c3ab4093818e) (w 0x75423f823d0e6e 0x20fc415821b0326 0x16c0198249001a 0x1d620acc0db008e)))) (q (q (q (w 0x8f444481c90222 0x22ac0ea89bb089a 0x2f440c986550c5a 0x20dc41686e10dae) (w 0x16c0ac85d30b42 0x92406d8047131a 0xa1c0f640338066 0x884088c1570446)) (q (w 0x50409d87190e6e 0x1f403d4159818a 0x25bc2bd80d313d6 0x1d5c24f81370766) (w 0x285405e813902b2 0x263406d800d041e 0x9340d4842f0cd6 0x25a437085f50066))) (q (q (w 0x8ac56d86d91102 0x44439c407b808e 0x50409d871b141a 0xffc20f407d818a) (w 0x127c09b83b312de 0x2f409c807d0eb2 0x1ec52889e10ba6 0x19ac4c680db00b6)) (q (w 0xcc12681a9085e 0x25a437085f50c1a 0x8ac56d86d91102 0xf5429f407b808e) (w 0x1f61fe84af0c9a 0x50409d87190e6e 0x20842918a1505de 0x3441587570386))))) (q (q (q (q (w 0x2b6c36c8845131a 0x2cec16c80470456 0x1ec16a8a0905b6 0x1ce2069c0db0066) (w 0x50409d871b00fa 0x208c09c88970a46 0x34c07b89e10ba6 0xb5459d8a0900b6)) (q (w 0x36c115807b05b2 0xcc126898d008e 0x2604239822880f7 0x4e450a407d8896) (w 0x15e40b7805881a7 0xac431d808f02f6 0xee41c1867b0be6 0x210421887890736))) (q (q (w 0x34c03e81d5067a 0x212c455867300b6 0x1b5c36f860d0c5a 0x20cc41585a10dc2) (w 0x11c006883f0fc2 0x16603d841b131a 0x220c2aa80150b75 0x11fc39c829915b2)) (q (w 0x75419e84310f12 0x20b403d841b00fa 0x1b842fa80590ba6 0x1b7c33986d90dce) (w 0x34c023898d0b42 0xcc0d3898d008e 0x1284003401581b6 0x120c003403388e6)))) (q (q (q (w 0x2244d78a2880b3 0x5643ab849f026e 0x1ee05e88330fc2 0x148c0a080250a9d) (w 0xb5459d87571412 0x234412e807b05b6 0x18342fa8a510306 0x12e442c86e10db2)) (q (w 0x34c0fe8adb142a 0x36c0d4822b0a06 0x960068047002a 0x136c2d0812509c9) (w 0x3441f8047002a 0x95c111407b83aa 0x208425c876b11a2 0xcfc110819b02e2))) (q (q (w 0x14c3b18719066e 0x124c0c684050e6e 0x136c06d8b530192 0x75402d87e1002a) (w 0x212c370862d0c1a 0x1ec3d38adb0dae 0x9441f80d300fa 0x14e00680470a06)) (q (w 0x21c041831b0171 0x88c29c819d040a 0x792041c2db1292 0x1fc25c81db1282) (w 0x1c64410816907fa 0xde414a8031048a 0xbdc14380830e6e 0x183403e88330fc2)))))) (q (q (q (q (q (w 0x1e9c16d86e10bea 0xec42a184e880ff 0x20840b481890972 0x81c0e8817b0366) (w 0x166c029875700fe 0x1b8403d862d0f4e 0x16c0698adb00fa 0x36c00680250a06)) (q (w 0x1c6a012c047002a 0x238a029c37907fa 0x27dc38d86750282 0x153c19b83d907fa) (w 0x2cec12b8523025a 0x93402d8223112e 0x14a03dc4b911a2 0x14540cb854f0c0a))) (q (q (w 0x1ec39c829908c2 0x6a411580f71046 0x942e9801501b6 0x14e0c180470a06) (w 0x11c40d5407b88fe 0x12e40ed80af000e 0x208c05e861b0b1a 0x225c3ac871b044a)) (q (w 0x2b6414a803101ea 0x1ec39c8b5306f2 0x2b6c370860d0bea 0x106c03e802d03aa) (w 0x1f9406d800d00a6 0x140c01285d3106e 0x166c126804700b6 0x162016c0150306)))) (q (q (q (w 0x2c3439c40318216 0x3dc41188590062 0x140c00a81a90456 0x282410b804700b6) (w 0xb401285d3141a 0xaf2018c0db0306 0x2b6c370860d06f2 0x36c0168a0d0062)) (q (w 0x9602380250ba6 0x16c012813913c1 0xba2012c0470a06 0x1eb2016c1d5024a) (w 0x21fc0e586ab02e6 0x26d43b383670842 0x2084419805b0a06 0x136c01640319102))) (q (q (w 0x11c02d8503002a 0x8aa016c00d107e 0x1b8430686d90062 0x1f42d086df0ce6) (w 0x340d38249005a 0x11c06d80250a06 0x4b41ac80e88063 0x1d5c48b818900a7)) (q (w 0x1cdc15d82f710e2 0x16642c834d107e 0x153c290846d0911 0x2f41fe875703c2) (w 0x278407a87190276 0xd3402c8115161a 0x195402d80150062 0x1f42d086e10c1a))))) (q (q (q (q (w 0x340d38249005a 0x11c06d80250a06 0x3d405e81e08063 0x96c5868737020e) (w 0x88410e8a090e32 0x1684370860d0062 0x140c0d38249005a 0x36c012804700b6)) (q (w 0x940d3402d801a 0x24c124403181b6 0x21bc39b87190062 0x34016815b02ba) (w 0x11c28180db05ca 0x208c42c8052805b 0x9542ad818911ca 0xc615f80c7138a))) (q (q (w 0x1d64438834d0069 0x5403e822b0062 0x220437086550492 0x174c0d385a10db2) (w 0x36c0128503005a 0x2ae40ea4031808e 0x21417b8031006b 0x1b8430682490e72)) (q (w 0xb42e981a70b42 0x11c06d80250a06 0x272412384d48063 0x12e4125834d0616) (w 0xd9c02f84250276 0x16c00a8b0d13c2 0x1b8430682490ba6 0x19cc36c88451102)))) (q (q (q (w 0x140c01685a10dbe 0x5602380db004a 0x54404807d0069 0x1b8430682490062) (w 0xb42e981a70b42 0x11c06d80250a06 0x6a45f781e0802b 0xeec13380b50166)) (q (w 0x85c14e8a09020e 0x18b4103817b02d2 0x1d6443885a10dc2 0x11c2818a0d0186) (w 0x87401281a70492 0xb42e980db002a 0xc402b87388063 0x11c2818015141a))) (q (q (w 0x5601685d301b6 0x1d6438d80c313a5 0x174c00a815502ba 0x11c0128503005a) (w 0x115c541401581b6 0x97c1d78006804b 0x1bd2016c45101ae 0x97c00383a90682)) (q (w 0x6a422880d7005a 0xc606d801507ee 0xc12f850b000d 0xc422b847b004a) (w 0xc600a800d07ee 0xd641f89070ead 0x174c3ac812b0e71 0x5540ad8139006a))))))) (q (q (q (q (q (q (w 0x3401c82490062 0xc606d801506c2 0xe412482e503d1 0x4e400a8361001a) (w 0x6a432f826d01b6 0x541b080390492 0x1c6a01ac0db0272 0xb430684af031a)) (q (w 0x2b0c01a86e10a5e 0x31c0c984f913da 0x2042e98759105a 0x9240d4865f07ee) (w 0x541b0800d0072 0x6b40f9403581b6 0x6a41fb8451006a 0xf442514035802a))) (q (q (w 0x12c412f88dd0066 0x1bac4f3404788f6 0x13fc023813902ba 0x174c1248823019e) (w 0xfdc001809b0072 0xd400f845703aa 0x36c00a83610062 0x7fc0d2400d801a)) (q (w 0x92c08e8020802b 0xc611a88bc8043 0x2a200ac03f0029 0x8fa01ac52300d6) (w 0x38456b4039844e 0x14e1498950807f 0x15e0b887d90edd 0x148452a853f0a89)))) (q (q (q (w 0x1660a583f500da 0x9f202fc19303e1 0x27c3d2406d852e 0x254c134407b8012) (w 0xb440fb407f8212 0xb6c13440818a62 0x2c7c04840839452 0x18407780bf024e)) (q (w 0x14f2043c0ff00aa 0x2c12044c44b0876 0x1c92048c71716e2 0xecc4b7857b002a) (w 0x111c0c38006802b 0x6fc0d9409388a2 0xb4424a894a8137 0x184032816702fe))) (q (q (w 0x1b408285bb0202 0x1b9c30c81170232 0x18143018611113a 0x1862d3829901de) (w 0x18405e83a1129d 0x20ec3ee882f097a 0x9a42ce805b00f6 0x1c5c09c823d0eaa)) (q (w 0x1f40ad87350112 0x23404340658f7a 0x182c2f881170232 0x220c32386490bfa) (w 0xa6402d8171014a 0x207c032883c810f 0x56c38b8735010e 0x1f404487550272))))) (q (q (q (q (w 0x20ec3ee882f047a 0x1963fa87bd00f6 0x71400381df0739 0x4cc154827908da) (w 0x127c16d80830c36 0x4ec38b87550442 0x28841bc80bd0272 0xa640cb860514a2)) (q (w 0x1ef403d883b022a 0x201407b881f04d2 0x52041c7f500ca 0x120c09b86e310b2) (w 0x127c16d80e300fe 0x201407b881f04d2 0x1cd40ad87f500ca 0x2da203fc7bd0106))) (q (q (w 0x2cec224852302ee 0x56c2ce82f704b2 0x1d40ca8080810f 0x21643d688951052) (w 0x85c08586e3076a 0x120c04382071412 0x100c1ff87dd105e 0x1d424e8b6880eb)) (q (w 0x1b4082841f050e 0xc3444e8881032e 0x1f2430286070626 0x20ec04581410122) (w 0x207c134805b00f6 0x1fd4032880501ee 0x1d543de80830e6a 0x5a401a407580fe)))) (q (q (q (w 0x156c0ab82431676 0x22040cb841f050e 0x14cc3694035913a 0x1a4c2fa85d100da) (w 0xed442c829f1052 0x1b62d387dd105e 0x174459d852f07ad 0x2da4036828702ae)) (q (w 0x288406281230242 0xd430286f114a2 0x1d438b83fd0442 0x1ef403d883b0b4e) (w 0x201407b881f04d2 0x20c39a87f500ca 0xd641e807f0eaa 0x31c552887d1279))) (q (q (w 0x2f402a806080cb 0x14840ae80930e2e 0x1f7441786f5005a 0x167425e813b07ee) (w 0x20a403287a50416 0x20ec32f8755035a 0x20f401a87bd00f6 0x14c400987cc80c3)) (q (w 0x4e3b784f5096a 0x145c00981f31051 0x20bc2d385bb0a32 0xfdc228801f0fba) (w 0x1ec41d87350532 0x3fc07e883d103e 0x1bb408b8119039a 0x17d445586ad0be2)))))) (q (q (q (q (q (w 0x220c32086470c92 0x4ec030881f02e2 0x1ec41d87350532 0xd43de865f0eaa) (w 0x1960ad838080c3 0xd63de803500c2 0x20ea030c83d0baa 0x18441d406d9706)) (q (w 0x28840cb860480c3 0x11f40304075900a 0x1cd4076829100ea 0xd40368485006a) (w 0x1b41058bb480db 0x1e94162819880ff 0x1cd4573807f040e 0x1b441e803501da))) (q (q (w 0x1fc01b866480ff 0x1b4228801f07ee 0x20f457d848500c2 0x5409b4035806a) (w 0x3fc07e8012802b 0x45c08c81d30202 0x22ac35685f11696 0x19043238649062e)) (q (w 0x4e0b8824500ae 0x109200ac0e30029 0x64c0b140378cde 0x71a030c5f50caa) (w 0x1840c986930d76 0x9340028be680c3 0x51c0cb88e6800b 0x304132406d8522)))) (q (q (q (w 0x14cc01c81050bee 0x64c030805f0196 0x4a01cc05b044e 0x3dc3ff405f8522) (w 0x1fe00880619032 0x20607b81a31011 0x20e5be80f71475 0x206c41180390ff9)) (q (w 0x20417c8a250086 0x20c01d807f049a 0xec24c807f09f6 0x3c201cc03511b6) (w 0x12a432483010c16 0x4e4391807f9106 0x1f423e804308fe 0x12643da820302e2))) (q (q (w 0xd401c87af00b6 0x20618987c88073 0x1fe440480f71045 0xe402280348107) (w 0x11fc03f8738810f 0x11f40b881390086 0x1fe4411805b00fa 0x1fe01a8499010e)) (q (w 0x21e3fe806d1661 0x17c40a9813f0e91 0x19241da89810e16 0xc3c104820d0422) (w 0x15c0528b210bda 0x3dc3e38aef0522 0x143358061010e 0x44217805b08a6))))) (q (q (q (q (w 0x54c3a340058932 0x2c0a3805f1302 0x1fc43e184850472 0x114c3f680110fde) (w 0x22745908b3280bf 0x1c2410881b50c4e 0x5c427a805f12da 0x143f787ed0fd2)) (q (w 0x20c1b784990022 0xe401a849900fe 0x14c09d8012800b 0x1d0424187ab0e46) (w 0x1ed400b8be7137e 0x226c24c87b10aca 0x7643db87c1003e 0x132c008842f03ae))) (q (q (w 0x141b0803b08aa 0x81c5404013806a 0x2d2c0248515036a 0xc2c31486ad12e2) (w 0x13d412280570c8e 0x1754416882302e2 0x4c02182930932 0x1422a84cb0022)) (q (w 0x2c3c4094005806a 0x156c2864013800a 0x1ec3de40358c06 0x25401a80f48073) (w 0x143fa881300b6 0xd423f8734806b 0xd641480391076 0x14f201cc3fd0a9d)))) (q (q (q (w 0x10dc40f83370ea2 0x2b64441855b02e2 0x14409804f1076 0x180c4258605113a) (w 0x16c23f873501ea 0x1fd401a82690b36 0x20142008230806b 0x143fa8813006a)) (q (w 0x41c09781ae806b 0x53416d82211412 0x5144a28378809f 0x186c097871701f6) (w 0x11fc39a82990a7a 0x47c43a807b1076 0x1e9416d80bd0fea 0x144098035019e))) (q (q (w 0x63c27040578f7a 0x1a4c2ac86b50bea 0xa644308a91032e 0x1cd202fc0d90802) (w 0xf2427d805f16d2 0x1f74414833d10ea 0x2f43fa811f105e 0x33c3d282db019a)) (q (w 0x20143de8813006a 0x17e002805708be 0x51438b82210071 0xa6406a80750a2a) (w 0x204c40280d90802 0x13c1114039800a 0x12e446880390e6a 0x17c2cd80f7103e))))))))) (q (q (q (q (q (q (q (q (w 0x1e9416d8057100a 0x1fd401a80bd019e 0xd63de80051026 0xfdc0018457008d) (w 0x115c532853c8073 0x8845eb8716808f 0x1a4c28a860d1502 0x1ec41d886101aa)) (q (w 0x15e00288130802 0x207c1f887d30dc5 0xbdc11182870372 0x3d202fc0051026) (w 0x15402780bd1246 0x2824178871714ae 0x1cd423b805f0442 0x201420082db00ae))) (q (q (w 0x21d40028813008e 0x1ef408f803504d2 0x216c249883c806b 0x1d54064813b0532) (w 0x20ec0028813006a 0x25aa023c7bd00f6 0x201441e80c90926 0x204c023873508fe)) (q (w 0xd601a8755000a 0x20f401a85d50025 0xd643880f88027 0x11e50482ed11e5) (w 0x13e3de85d5161d 0x15e00880cf0f3d 0x2052028c16f00a1 0x2f7c416405f8032)))) (q (q (q (w 0x1edc131879e80c3 0x224443440758022 0x175402f407f9016 0x4c002822e810f) (w 0x21e0028013010e 0x21e0438005102d 0x90202cc059000d 0x5ac44e86290136)) (q (w 0x70402886050c12 0x13ec0a48211104a 0x140a1405180b6 0x7741be408b8026) (w 0x2460a18042811b 0x1e7a045c08b06dd 0x4c00887b70002 0x2f4423e88ea8003))) (q (q (w 0x604380050002 0x2543ff847f0e61 0x1e7c02b82270b6a 0x21c000821b00b6) (w 0x12c2000c0130022 0x124c1ec8459169e 0x211c1b587990916 0xcf427d805b10e6)) (q (w 0x25f4003405797a2 0x116423d84730066 0x1c1a98798800f 0x1402b8a01003a) (w 0x4c0438bd100b6 0x1cfc09d80e6803b 0x1e62003c139000e 0x1e8400e800705fa))))) (q (q (q (q (w 0x21c0008bd10f22 0xec5f340018026 0x60098001000f 0x600082e517cd) (w 0x400980111059 0x745e887a8803b 0x4c0038001010e 0x412680748003)) (q (w 0x2b4400040078026 0x27542a3401d8026 0x6ec10f852300d6 0x1ae045801280af) (w 0xbf2017c02f03dd 0x4c00388f51552 0x1e00e80870002 0x5c0dc848300a5))) (q (q (w 0x1ec422e88690f6a 0x44003803b0f5e 0x29c00980010b2e 0x740028087005e) (w 0x2f84000400580d6 0x20b2003c013000a 0x760098011000a 0x42cb89cd1011)) (q (w 0x162029c0050026 0x15c23b8b570c36 0x1d64028814f0e36 0x4441b80830e72) (w 0xd8400280010026 0x1c06c82930836 0xbec43980c9017a 0x1b400e8087033e)))) (q (q (q (w 0x76003805b00a6 0x1fe40dc88691045 0x1400980010b2e 0x21c06c8293003a) (w 0xd7a000c053000e 0x2002c3750d86 0x127c00a4001801a 0x4e5ab88d6800f)) (q (w 0x563f580d90fd1 0x76012847b0065 0x96071859d0125 0x82c019c1fb0a7d) (w 0xc6000803080a3 0x11f400688db1075 0x3441d81f900a7 0x1fdc1b9821a80af))) (q (q (w 0x15c02f80110006 0x1cea02cc00100a6 0x50a035c00104ee 0x14e02c805700a6) (w 0x62c59440578baa 0x14a02cc25504a2 0x28aa036c00d1706 0x8f403e87550272)) (q (w 0x17543de819300b6 0xc029883d0fea 0x14f203ac00d1026 0x112c03a88291202) (w 0x1d60068813081a 0x1c5c1fe81811451 0x124c17089b68107 0xcdc09a4087859e)))))) (q (q (q (q (q (w 0x200c2e588470ea6 0x14dc29e408b819e 0x2a7c04586028127 0x20a4067805b028a) (w 0x21c4049808317a2 0x1ef41a680870eaa 0x20a423f87350baa 0x1fd402d807517a2)) (q (w 0x400680530006 0x1d6006883d08f6 0xbe431782c900b1 0x40d34059849a) (w 0x1e9403680ea8107 0x1b6000800d00ea 0x1a402940758932 0x1d4130406980ea))) (q (q (w 0xc030406980d2 0x1a402b806d0022 0x1d64268aba80af 0x14e02b8ba300a5) (w 0xc645e880b70f6d 0x403680110006 0x1e42001c05300d2 0x1b40298003016e)) (q (w 0xdcc03640038002 0xdca001c0010006 0xaac23740538002 0x405b405781e6) (w 0x17e06c805e80d3 0x4a2036c00d1009 0x40b0408b8002 0x25600082368127)))) (q (q (q (w 0x8ca04dc0010495 0x411a409f8002 0x2be000817c814b 0xa9205ac0010545) (w 0x414e40b78002 0x2fe00082a68173 0x1ca055c0010155 0x415940738002)) (q (w 0x31600082ac8187 0xb72064c00102f1 0x40f340cb8002 0x34e00081a0819b) (w 0x2b206ac0010699 0x405840ad8002 0x21600080848163 0x542059c0010165))) (q (q (w 0x405040d78002 0x1e600080788143 0x20f2000c0010041 0x2cc0864021801a) (w 0xb9424c826a8167 0x29c0a1832c81b3 0x36400685d50006 0x193c495837481b7)) (q (w 0x33c2a08255066e 0x29944e040e18802 0xb0c3ac814f08ee 0x64c5b6873901c2) (w 0x20242b58a771352 0x20f422e886900fe 0xc04d84bd07ee 0x44030881680ff))))) (q (q (q (q (w 0x3406d807f107a 0x35c514407f81b2 0xea430040d787fa 0x1240ae808c81b3) (w 0x4ec0c680ef0e2e 0x194c30580650e6a 0x1d540c980c7122e 0xfdc228865f1052)) (q (w 0x245a024c499035a 0x64c02d80c70476 0x1fc3de80490fea 0x2032c499001a) (w 0x2bc29180a90236 0x89402382f710e2 0x21412a824f017a 0xfc3714001893e))) (q (q (w 0x4342b5857708ee 0x2a41d6806f09ae 0x81c17b88710a46 0x26c22681b302d2) (w 0x13ec0c9805b0006 0x2ac04284990fea 0x11a01fc49f0906 0x415f82f70716)) (q (w 0x1894315884d0c16 0x1fd402d8085007e 0x127c0c984990092 0x51444487708003) (w 0x22ac510844d0366 0x1a4c344860d0c5a 0x93c2ad822d083e 0x13ec0c9805b105e)))) (q (q (q (w 0x1884064403f8fea 0x10941b383130132 0x194c44086290c16 0x1be02d864f0ca2) (w 0x187c0a280810191 0x6cc0e485e70426 0x13ec0c9805b089a 0x155c138829e8103)) (q (w 0x22ac305841f06ce 0x189c312862b1102 0xfc16582cd0102 0x21d4000873500de) (w 0x64c27d80650eaa 0x1fd441782f9097a 0x201403f87bd0092 0x624c8003001a))) (q (q (w 0x1264414885916d1 0x150c06c82d28093 0x2e40e282f70062 0x12e404d869909d2) (w 0x20a42cc885901aa 0x2f402b40318932 0x1c5c1418145026e 0x21c4018818901ae)) (q (w 0x4c43aa8875093e 0x35442c80490e6a 0x1fc3de80011052 0x1264001800d100a) (w 0x624c800d107a 0xc6402b891b12d5 0x1ecc067819317a2 0xc600187b105fe))))))) (q (q (q (q (q (q (w 0xd4273803d0219 0x26a403889cf0126 0x87405885710196 0x21417b8a291412) (w 0x35c38b40358136 0xd601a809d07d6 0xe443aa8875055e 0x204c40280cf0802)) (q (w 0xc00683610076 0x204c5e887f48093 0x64c024806900af 0x400684db0062) (w 0x4417f403180fe 0x59438b40498f6e 0x180c379818d0ba2 0x124c57a8aaf0d36))) (q (q (w 0xd2032c0cf059e 0x1943aa887510e2 0x20a4067840101aa 0x169c1b0803b1026) (w 0xd8c0248009014e 0x226201ac00d0006 0x174438b852f07fa 0x1a6c30186f3031a)) (q (w 0xb3c2498af5155e 0x16d43fa4065819e 0x1a400183631026 0xc0188049006a) (w 0xc603f8001001a 0x1f045e8803b1079 0x1fc0188261001a 0x1a441e40358002)))) (q (q (q (w 0xc401a804900df 0xc03f8001001a 0x126400687a48003 0x1a43c840318002) (w 0x1e9c3d285d5006b 0xc01888eb004e 0x600087a90002 0x3d2013c0431075)) (q (w 0x1a441440318182 0x14c40240498f6e 0x1c60008003001a 0x2b9a003cb57000d) (w 0x406980e500a2 0x15cc1f281e280a3 0x42ce8aa10016 0xc344af407f8a3e))) (q (q (w 0x2c2128117076a 0x19ac104820d05ce 0x1cd43ee824d085e 0x181444086110fea) (w 0x14403884851442 0x40a038c00100f2 0x2a8404580818a26 0x20d414381690902)) (q (w 0x26c163807105d6 0x13ec28f809f0006 0x18a406988290fea 0x2884305865d0c12) (w 0x1c6000807900a2 0x1c5c05a8153000d 0x34c103821100fe 0x202003c00101c6))))) (q (q (q (q (w 0x6ec06680730902 0x20d40c481690026 0x1c43aa800712b6 0x288427d86090c52) (w 0x147c028806b0fea 0xc00688291076 0x403c80d3013e 0x3441e85d50042)) (q (w 0x1c0298000800f 0x20b4051883c800f 0xc036800101a6 0xc00780a68027) (w 0xada001c5d5000e 0x14c00380030026 0x20c3de40038002 0x14c0018001001a))) (q (q (w 0x2b405940018002 0xa6c14686368007 0x3e00080de800f 0xc7a009c0230309) (w 0x44058095001a 0x3a011c0011042 0x102007c023085e 0x3c006881f00d2)) (q (w 0xf945ba400f8002 0x86405f800b0b86 0x12040124023817e 0x2dc44d826a804b) (w 0x260138009049a 0x3b4020c05b1479 0x3400440518fea 0x1ae06287bc8013)))) (q (q (q (w 0x22a005c4470015 0x192c1bb802b0052 0x114423a83f70902 0x2c433805d0046) (w 0x1144100848502be 0x27c01380b71136 0x2dc44d87a5004a 0x144402400b804e)) (q (w 0x23e43e44023801e 0x1e5c3cc802580b6 0x2ec23e802300a6 0xb940058027090a) (w 0x4e401240298002 0x14c03387970f32 0x127c242847d0046 0x9c172800b0052))) (q (q (w 0x1a403d400b8002 0x9c004800b00d6 0x644094009801a 0x2600680270012) (w 0x1c5c0ae802d095d 0x182c277818d0a5e 0x244432886530d6e 0x197c3aa80c707ee)) (q (w 0x2c0f980488017 0x1ef432f8755059e 0x7c22883f70baa 0x1754004400b8002) (w 0x62c003813c8033 0x1dc48b8495042a 0x181c30883a3109a 0xbe407786050c06)))))) (q (q (q (q (q (w 0xb3c063805b049a 0x1f439a87170272 0x3c417847f0112 0x2392003c7550fea) (w 0x220442683230ab6 0x31c07a86050c06 0x16c3aa8007100a 0x2c3fa80190f7a)) (q (w 0x1e006800f0012 0x19a2011c0410fe9 0x27fc0d985e10326 0x1c5a012c24d05f2) (w 0x21c4012808f04f6 0xda405e804705ee 0x19c407a8031009a 0x1a4c347860d0c5a))) (q (q (w 0xc4402d8425006e 0x2da41f283b5010a 0x20143fa802302aa 0xf72012c49f047a) (w 0x104c34384890732 0x16641a384490c7e 0x12405e8337076e 0xfc07a804d06d2)) (q (w 0x19543068671057e 0x1c5c349868f01ae 0x1cd40a28a79006e 0x20141888023004a) (w 0x16c003849f047a 0x2c3fa80190f7a 0x242db800d001e 0x20c5bf40078142)))) (q (q (q (w 0x3400387a50012 0x1a402983148017 0x1e00380090016 0x7c22883f703e5) (w 0x140427a87f50092 0x2400680010baa 0x1e0508007001e 0x344098019045d)) (q (w 0x25c4384007800e 0x2d32004c0d7057e 0x17a40b981b1039e 0x2e31b86350cce) (w 0xe200cc2e504d5 0x1ef4003807b085e 0x21a011c00d0032 0x8c0ae871700aa))) (q (q (w 0x1cd43aa87a5000e 0x3400c87bd08fe 0x1fd402d80868047 0x1c23f87350046) (w 0x8e00687550f4a 0x8c402840100c9 0x169c3d280070eaa 0x643de807b1076)) (q (w 0x180c55c4023801a 0x1fd400387a5155e 0x1ef40118155003a 0x5d2012c00d0032) (w 0x1642f585590a32 0x21341c180d104a2 0x62c0c888450746 0x2a7c51386050c06))))) (q (q (q (q (w 0x16c28080cf028a 0xfa429b8112804f 0x1c5c1fe82210a7a 0x94248848d004e) (w 0x20ec3ee882f001e 0x11fc39a87f500f6 0x55400e80571052 0x1e9400c87bd0046)) (q (w 0x40068007085e 0xe8c03189b0804b 0x18142ab84070672 0x51454f8857108e) (w 0x3c2808007019e 0x44c52a402780b6 0x88451480b90a72 0xa6000815507fa))) (q (q (w 0xa438b85cb004d 0x1cd44148025057e 0x7423f87f500ae 0x1e943ee882f085e) (w 0x55403d883b000e 0x3400c87bd0046 0x20a43588b68803b 0x195412a81890326)) (q (w 0x9606788430d3a 0x22045b08a6112b1 0x64c4e182550c9e 0x33c25a84f5178e) (w 0x14dc46e40278802 0x120c5b480271052 0x20bc0038025091a 0x1ec41d85a70f4a)))) (q (q (q (w 0x201400780190f7a 0x41fb800d003a 0x4009808a804b 0x11c01e84e68027) (w 0x4c0018bc10916 0x87402a80a5020e 0x28a417b80dd1412 0x2140aa842f036e)) (q (w 0x9455987f48007 0x33c0078003057e 0x643de80230f4a 0x1c006801d100a) (w 0x1c5c1f780088007 0x1a4c1f586550c1a 0x2014001873510c2 0x643de8023003a))) (q (q (w 0x20bc00387a5019e 0x20c0274003801a 0xe003800d0006 0x6c4754009808a) (w 0x10bc04840138002 0x2a0200cc003000e 0x141d5810f0066 0x16dc002c017070a)) (q (w 0x10bc22e83f70032 0x240018011000e 0x4c00a40198002 0x2400c85d50086) (w 0x260018007085e 0x156c4fe83430015 0x5b428b82cd0596 0x2d344f4825504a6)))))))) (q (q (q (q (w 0x189435486550d36 0x1d418586bb0d72 0x270c29788b909de 0x64c06788dd0b4e) (w 0x11ec02184b509ea 0x75c03587b70f22 0x3c1b083f70076 0x167c0088007085e)) (q (w 0x116420d800905f2 0x1eda007c0010006 0x4e0088bd100d2 0x1c0078319006a) (w 0x12007c0090006 0x4008845d07ee 0x140098318800b 0x24217800f005e))) (q (q (w 0x2401a80070006 0xe00180530006 0x12c00540058042 0x153c11682c1040e) (w 0x145c350825304aa 0x130c32a816d0a2a 0x1aec31286a9169a 0x22e427780750616)) (q (w 0x11ec02188dd0a5e 0x13d425a819308fa 0x4401d882d0f82 0x1ea4067800d107a) (w 0x115c41187e5106e 0x1fe400f881707ee 0x20f2003c0030002 0x1c004c00d00a6)))) (q (q (q (w 0x1e00188090006 0x103422c84a9146d 0x1c6c19b86b28017 0x2c24f8153089e) (w 0x184061881700fa 0x445f18459105a 0xd843d4800d107a 0x4001882300b6)) (q (w 0xc00388090012 0x1f04006806e800f 0x1ea2003c003000e 0x106c003400980a6) (w 0x3605080048017 0x208a007c003102e 0x1ce2009c0030002 0x117400b8b6d0906))) (q (q (w 0x3402f85b70022 0x1c0018005001e 0x1a000c0010016 0x43fc40078ee6) (w 0xc0078013000e 0xc0028011105a 0xc00480048003 0x1a400187c10002)) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h112 h116 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755148 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R u57 Z2067 57),Z3427⟩,⟨Z336,(R u85 Z1490 85),(R u112 (R u110 Z2369 110) 112),Z3672⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),(R u20 Z2663 20),Z3902⟩,⟨(R (R Z930 u81 81) u84 84),(R u37 Z1873 37),(R u121 Z2974 121),Z4040⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1228 120),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3495⟩,⟨(R Z429 u10 10),Z1530,(R u112 Z2417 112),Z3752⟩,⟨Z730,Z1750,(R u120 Z2791 120),Z3945⟩,⟨Z982,(R u37 Z1915 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2218,Z3563⟩,⟨(R u12 Z515 12),Z1558,Z2560,Z3816⟩,⟨(R u12 Z782 12),Z1782,(R u120 Z2888 120),Z3966⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R u110 Z3203 110),(R Z4078 u127 127)⟩⟩,⟨⟨Z258,(R u92 Z1424 92),Z2276,Z3632⟩,⟨Z556,Z1596,(R Z2618 u59 59),Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R u121 Z2931 121),Z3990⟩,⟨(R u85 Z1108 85),(R u120 Z2043 120),Z3319,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1187 20),(R u57 Z2080 57),Z3436⟩,⟨(R Z349 u69 69),Z1506,(R u110 Z2380 110),Z3707⟩,⟨Z648,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3906⟩,⟨Z936,(R u101 Z1891 101),(R u121 Z2978 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),(R u110 Z2156 110),Z3512⟩,⟨(R u65 Z450 65),Z1538,(R u112 (R u110 Z2465 110) 112),Z3775⟩,⟨Z740,Z1754,(R u120 Z2795 120),Z3949⟩,⟨(R u20 Z993 20),(R u110 (R u101 Z1936 101) 110),(R u57 Z3111 57),(R Z4064 u127 127)⟩⟩,⟨⟨Z141,(R u92 Z1328 92),Z2222,Z3569⟩,⟨(R u12 Z519 12),Z1565,(R Z2566 u58 58),Z3825⟩,⟨(R u12 Z794 12),Z1796,(R u120 (R Z2908 u116 116) 120),Z3970⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),(R u64 Z3220 64),Z4082⟩⟩,⟨⟨(R Z271 u5 5),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 (R u101 Z2304 101) 110),Z3644⟩,⟨(R Z560 u76 76),(R u64 Z1622 64),(R Z2642 u116 116),Z3875⟩,⟨Z883,(R Z1842 u44 44),(R u121 Z2935 121),Z4001⟩,⟨(R u85 Z1112 85),(R u120 Z2047 120),Z3325,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z1199 20),(R u121 Z2100 121),Z3452⟩,⟨Z378,Z1512,Z2399,Z3713⟩,⟨(R Z666 u69 69),Z1726,(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨(R u20 Z944 20),(R u101 Z1896 101),(R u121 Z2982 121),Z4050⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1256,Z2188,Z3521⟩,⟨Z495,Z1542,(R (R u112 Z2486 112) u128 128),Z3783⟩,⟨Z772,Z1760,Z2823,Z3954⟩,⟨(R (R u20 Z1013 20) u28 28),(R u110 (R u101 Z1940 101) 110),(R u121 Z3138 121),Z4068⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z1364 u28 28) u59 59),(R u112 Z2254 112),Z3577⟩,⟨Z528,Z1573,(R Z2589 u116 116),Z3840⟩,⟨Z811,Z1800,(R u57 Z2923 57),Z3975⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),(R Z3237 u59 59),Z4088⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),(R u101 Z2322 101),Z3656⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),(R u92 Z1643 92),Z2649,Z3882⟩,⟨(R u20 Z898 20),Z1851,(R u121 Z2939 121),Z4013⟩,⟨(R u21 Z1131 21),(R u120 (R u112 Z2051 112) 120),Z3337,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4141,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1218 120),Z2112,Z3460⟩,⟨Z403,Z1519,(R u112 Z2409 112),Z3721⟩,⟨(R (R Z697 u10 10) u46 46),Z1732,Z2771,Z3916⟩,⟨Z956,Z1905,(R u121 Z3039 121),Z4054⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4161 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3528⟩,⟨(R Z506 u76 76),Z1549,(R u121 Z2516 121),Z3791⟩,⟨Z777,Z1770,(R u120 Z2839 120),(R Z3960 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u64 Z3162 64),Z4073⟩⟩,⟨⟨(R u20 Z160 20),(R u92 Z1373 92),(R u112 Z2261 112),Z3615⟩,⟨Z550,Z1584,(R Z2593 u116 116),Z3859⟩,⟨(R u112 Z818 112),Z1811,(R u57 Z2927 57),(R Z3980 u127 127)⟩,⟨(R u85 Z1104 85),Z2011,(R u64 Z3277 64),Z4093⟩⟩,⟨⟨Z309,(R u85 Z1481 85),(R u110 Z2362 110),Z3663⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1659,(R u20 Z2656 20),Z3896⟩,⟨Z908,(R Z1867 u116 116),(R u121 Z2943 121),Z4036⟩,⟨(R u85 Z1156 85),(R u112 Z2055 112),Z3373,(R Z4113 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),Z3432⟩,⟨Z343,(R u85 Z1493 85),(R u112 (R u110 Z2370 110) 112),Z3689⟩,⟨(R Z642 u5 5),(R u101 (R u65 Z1692 65) 101),(R u20 Z2667 20),Z3903⟩,⟨(R (R Z931 u81 81) u84 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2975 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1229 u84 84),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3500⟩,⟨(R u65 Z434 65),Z1532,(R Z2434 u127 127),Z3756⟩,⟨Z731,Z1751,(R u120 Z2792 120),Z3946⟩,⟨(R (R Z983 u81 81) u84 84),(R Z1931 u46 46),(R (R Z3099 u116 116) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2219,Z3564⟩,⟨(R u12 Z516 12),Z1559,(R Z2562 u58 58),Z3817⟩,⟨(R u12 Z783 12),Z1785,(R u120 Z2889 120),Z3967⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u110 Z3204 110),Z4079⟩⟩,⟨⟨Z261,(R u92 Z1427 92),(R u37 Z2287 37),Z3635⟩,⟨Z557,(R Z1601 u127 127),Z2637,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,(R u121 Z2932 121),Z3993⟩,⟨(R u85 Z1109 85),Z2044,Z3321,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1188 20),(R u57 Z2083 57),Z3437⟩,⟨Z353,Z1507,Z2382,Z3708⟩,⟨Z654,Z1712,(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨(R u20 Z941 20),(R u101 Z1892 101),(R u121 Z2979 121),Z4047⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),(R u110 Z2161 110),Z3514⟩,⟨Z455,Z1539,(R u112 (R u110 Z2472 110) 112),Z3776⟩,⟨Z747,Z1755,Z2797,Z3950⟩,⟨(R u20 Z999 20),(R u101 Z1937 101),(R u57 Z3112 57),Z4065⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z1339,(R u112 Z2250 112),Z3570⟩,⟨(R u12 Z520 12),Z1566,(R Z2567 u58 58),Z3830⟩,⟨Z805,Z1797,(R (R u120 Z2909 120) u128 128),Z3971⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u64 Z3221 64),Z4083⟩⟩,⟨⟨Z287,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u110 (R u101 Z2307 101) 110),Z3645⟩,⟨(R Z562 u76 76),(R Z1627 u28 28),(R Z2643 u116 116),Z3876⟩,⟨(R u20 Z894 20),(R Z1843 u44 44),(R u121 Z2936 121),Z4003⟩,⟨Z1128,(R u112 Z2048 112),Z3327,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1206 u56 56),(R u121 Z2102 121),Z3454⟩,⟨Z396,Z1513,Z2401,Z3715⟩,⟨(R Z669 u69 69),Z1727,(R u101 (R u85 Z2746 85) 101),Z3912⟩,⟨(R u20 Z945 20),(R u101 Z1898 101),(R u121 Z3027 121),Z4051⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),Z3522⟩,⟨Z502,Z1543,Z2488,Z3784⟩,⟨Z773,Z1761,Z2824,Z3955⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z1941 101),(R u121 Z3150 121),Z4069⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1365 u28 28) u59 59),(R u112 Z2255 112),Z3578⟩,⟨Z531,Z1577,(R Z2590 u116 116),Z3841⟩,⟨(R u112 Z812 112),Z1801,(R u57 Z2924 57),Z3976⟩,⟨(R u21 Z1086 21),(R u101 Z1999 101),(R u64 Z3265 64),Z4089⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1452 21),(R u112 (R u110 Z2356 110) 112),Z3658⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u92 Z1644 92),Z2650,Z3885⟩,⟨(R u20 Z899 20),Z1855,(R u121 Z2940 121),(R Z4015 u127 127)⟩,⟨(R u21 Z1133 21),(R u112 Z2052 112),Z3338,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1222,Z2117,Z3463⟩,⟨Z404,Z1520,(R u112 Z2412 112),Z3722⟩,⟨(R u110 Z715 110),Z1734,(R Z2776 u56 56),(R Z3917 u127 127)⟩,⟨Z962,(R u37 Z1906 37),(R u121 Z3040 121),Z4055⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1277 121),(R Z2196 u59 59),Z3539⟩,⟨(R Z507 u76 76),Z1551,(R Z2537 u81 81),Z3792⟩,⟨(R u12 Z778 12),Z1771,(R u120 Z2842 120),Z3961⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R (R Z3183 u46 46) u58 58),Z4074⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R u92 Z1375 92),Z2263,Z3616⟩,⟨Z551,Z1585,Z2594,Z3861⟩,⟨(R u112 Z819 112),Z1813,(R u57 Z2928 57),Z3983⟩,⟨(R u85 Z1105 85),Z2024,(R u64 (R (R Z3290 u48 48) u56 56) 64),Z4094⟩⟩,⟨⟨Z331,(R u85 Z1482 85),(R u112 (R u110 Z2366 110) 112),Z3665⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u20 Z2657 20),Z3897⟩,⟨Z926,(R Z1868 u116 116),(R u121 Z2944 121),Z4037⟩,⟨(R u85 Z1159 85),(R u120 Z2056 120),Z3375,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4121,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1180,(R u57 Z2074 57),Z3433⟩,⟨Z344,Z1496,(R u112 (R u110 Z2371 110) 112),Z3690⟩,⟨Z645,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨(R (R Z932 u81 81) u84 84),(R u101 Z1889 101),(R u121 Z2976 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3508⟩,⟨(R u65 Z437 65),Z1533,(R u112 (R u110 Z2462 110) 112),Z3763⟩,⟨Z734,Z1752,(R u120 Z2793 120),Z3947⟩,⟨(R (R Z985 u81 81) u84 84),(R u101 Z1932 101),Z3105,Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2220,Z3566⟩,⟨(R u12 Z517 12),Z1560,(R Z2563 u58 58),Z3821⟩,⟨(R u12 Z788 12),Z1788,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3968⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R Z3206 u128 128),Z4080⟩⟩,⟨⟨Z262,(R u92 Z1433 92),(R u37 Z2291 37),Z3639⟩,⟨Z558,Z1606,Z2639,Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),Z1834,(R u121 Z2933 121),Z3995⟩,⟨(R u85 Z1110 85),(R u120 (R u112 Z2045 112) 120),Z3322,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1193 20),(R u121 Z2093 121),Z3439⟩,⟨Z369,Z1510,Z2394,Z3710⟩,⟨Z657,Z1723,(R u101 (R u85 Z2736 85) 101),Z3908⟩,⟨(R u20 Z942 20),(R u101 Z1894 101),(R u121 Z2980 121),Z4048⟩⟩,⟨⟨⟨Z88,(R Z4153 u127 127),Z88,Z88⟩,(R u57 Z1248 57),Z2167,Z3515⟩,⟨Z491,Z1540,(R u112 (R u110 Z2474 110) 112),Z3780⟩,⟨Z749,Z1757,Z2804,Z3951⟩,⟨(R u20 Z1005 20),(R u101 Z1938 101),(R u57 Z3124 57),Z4066⟩⟩,⟨⟨(R u12 Z150 12),Z1341,Z2251,Z3572⟩,⟨(R u12 Z521 12),Z1571,Z2584,Z3833⟩,⟨Z806,Z1798,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3973⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),Z3227,Z4084⟩⟩,⟨⟨Z288,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u110 (R u101 Z2311 101) 110),Z3651⟩,⟨(R u12 Z570 12),(R u92 Z1637 92),(R Z2644 u116 116),Z3879⟩,⟨(R u20 Z896 20),(R Z1844 u44 44),(R u121 Z2937 121),Z4006⟩,⟨Z1129,(R u120 Z2049 120),Z3328,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,(R u121 Z2106 121),Z3456⟩,⟨Z401,Z1517,Z2402,Z3716⟩,⟨Z671,Z1728,Z2753,Z3913⟩,⟨(R u20 Z946 20),(R u101 Z1901 101),(R u121 Z3028 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨Z504,Z1544,(R u57 Z2490 57),Z3786⟩,⟨Z774,Z1763,(R Z2830 u56 56),Z3958⟩,⟨(R (R u20 Z1015 20) u28 28),Z1958,(R Z3155 u127 127),Z4071⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z1366 u28 28) u59 59),Z2257,Z3579⟩,⟨Z532,Z1580,(R Z2591 u116 116),Z3854⟩,⟨(R u112 Z813 112),Z1808,(R u57 Z2925 57),Z3978⟩,⟨Z1102,(R u101 Z2000 101),(R u64 Z3268 64),Z4090⟩⟩,⟨⟨Z305,(R u21 Z1456 21),(R u112 (R u110 Z2358 110) 112),Z3660⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u92 Z1649 92),(R u20 Z2651 20),Z3886⟩,⟨Z902,(R Z1865 u116 116),(R u121 Z2941 121),Z4034⟩,⟨(R u21 Z1144 21),(R u120 Z2053 120),Z3339,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1223 120),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3465⟩,⟨Z405,Z1527,(R u112 Z2413 112),Z3724⟩,⟨Z718,Z1737,(R Z2777 u56 56),Z3940⟩,⟨Z980,(R u37 Z1908 37),(R u121 Z3041 121),Z4057⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4166 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,Z2214,Z3545⟩,⟨Z512,Z1552,Z2541,Z3810⟩,⟨Z779,Z1773,Z2851,Z3964⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R u110 Z3192 110),Z4076⟩⟩,⟨⟨Z180,Z1393,(R u112 Z2266 112),Z3618⟩,⟨Z554,Z1587,(R Z2615 u59 59),Z3862⟩,⟨(R u112 Z823 112),Z1814,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩,⟨(R u85 Z1106 85),(R (R Z2035 u48 48) u56 56),Z3317,Z4097⟩⟩,⟨⟨Z334,(R u85 Z1487 85),(R u112 (R u110 Z2367 110) 112),Z3668⟩,⟨Z619,(R u37 (R u1 Z1672 1) 37),Z2661,Z3898⟩,⟨Z927,(R Z1869 u116 116),(R u121 Z2945 121),Z4038⟩,⟨(R u85 Z1166 85),(R u120 (R u112 Z2057 112) 120),Z3395,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u57 Z2076 57),Z3434⟩,⟨Z346,Z1500,(R u110 Z2373 110),Z3691⟩,⟨Z647,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨(R (R Z933 u81 81) u84 84),(R u101 Z1890 101),(R u121 Z2977 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4149,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1239 57),(R u110 Z2154 110),Z3509⟩,⟨(R u65 Z443 65),Z1537,(R u112 (R u110 Z2463 110) 112),Z3774⟩,⟨Z735,Z1753,(R u120 Z2794 120),Z3948⟩,⟨(R u20 Z992 20),(R u110 (R u101 Z1933 101) 110),(R u57 Z3106 57),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1325 92),Z2221,Z3568⟩,⟨(R u12 Z518 12),Z1563,(R Z2565 u58 58),Z3823⟩,⟨(R u12 Z789 12),Z1791,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3969⟩,⟨Z1076,(R u101 Z1987 101),(R u64 Z3219 64),Z4081⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R (R Z1441 u76 76) u84 84) 92),(R Z2299 u46 46),Z3641⟩,⟨(R Z559 u76 76),(R u64 Z1621 64),(R Z2641 u116 116),Z3874⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),(R u121 Z2934 121),Z3997⟩,⟨(R u85 Z1111 85),(R u112 Z2046 112),Z3323,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4127,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u20 Z1194 20),(R u121 Z2096 121),Z3447⟩,⟨Z373,Z1511,Z2398,Z3712⟩,⟨Z660,Z1724,(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨(R u20 Z943 20),(R u101 Z1895 101),(R u121 Z2981 121),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1251 57),Z2170,Z3517⟩,⟨Z492,Z1541,(R u112 (R u110 Z2476 110) 112),Z3782⟩,⟨Z771,Z1758,Z2806,Z3953⟩,⟨(R (R u20 Z1011 20) u28 28),(R u110 (R u101 Z1939 101) 110),(R u121 Z3137 121),Z4067⟩⟩,⟨⟨(R u20 Z153 20),(R (R Z1363 u28 28) u59 59),Z2252,Z3574⟩,⟨(R u12 Z522 12),Z1572,(R Z2588 u116 116),Z3835⟩,⟨(R u112 Z807 112),Z1799,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3974⟩,⟨(R u21 Z1083 21),(R u101 Z1997 101),Z3231,Z4087⟩⟩,⟨⟨Z290,Z1447,(R u101 Z2320 101),Z3653⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u92 Z1638 92),(R Z2645 u116 116),Z3881⟩,⟨(R u20 Z897 20),Z1845,(R u121 Z2938 121),Z4011⟩,⟨(R u21 Z1130 21),Z2050,Z3331,Z4107⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4132 u127 127),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u120 Z1217 120),(R u121 Z2109 121),Z3458⟩,⟨Z402,Z1518,(R Z2406 u48 48),Z3718⟩,⟨(R (R Z694 u10 10) u46 46),Z1729,Z2770,Z3915⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),(R u121 Z3029 121),Z4053⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4160 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨Z505,Z1547,Z2511,Z3789⟩,⟨Z775,Z1765,(R u120 Z2838 120),Z3959⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),Z3158,Z4072⟩⟩,⟨⟨(R u12 Z159 12),(R u92 Z1372 92),(R u112 Z2260 112),Z3610⟩,⟨Z538,Z1582,Z2592,Z3858⟩,⟨Z817,Z1809,(R u57 Z2926 57),Z3979⟩,⟨(R u85 Z1103 85),Z2009,(R u64 Z3271 64),Z4092⟩⟩,⟨⟨Z308,(R u85 Z1475 85),(R u112 (R u110 Z2359 110) 112),Z3661⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R Z1656 u128 128),Z2655,Z3891⟩,⟨Z903,Z1866,(R u121 Z2942 121),Z4035⟩,⟨Z1154,(R u120 (R u112 Z2054 112) 120),Z3341,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4145,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1224 120),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3488⟩,⟨(R u1 Z421 1),Z1529,(R u112 Z2415 112),Z3735⟩,⟨Z724,Z1749,(R u120 Z2790 120),Z3944⟩,⟨Z981,(R u37 Z1911 37),Z3052,Z4058⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4167 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1310 u28 28) u58 58),Z2217,Z3559⟩,⟨(R u12 Z513 12),Z1553,Z2557,Z3813⟩,⟨Z780,Z1774,(R Z2858 u127 127),Z3965⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),(R u110 Z3194 110),Z4077⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u92 Z1421 92),(R Z2273 u76 76),Z3620⟩,⟨Z555,Z1591,(R Z2616 u59 59),Z3863⟩,⟨(R Z824 u76 76),Z1817,(R u121 Z2930 121),Z3987⟩,⟨(R u85 Z1107 85),(R u112 Z2042 112),Z3318,Z4098⟩⟩,⟨⟨Z335,(R u85 Z1488 85),(R u112 (R u110 Z2368 110) 112),Z3670⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),(R u20 Z2662 20),Z3901⟩,⟨Z929,(R Z1870 u116 116),(R u121 Z2973 121),Z4039⟩,⟨(R u85 Z1167 85),Z2064,Z3401,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
